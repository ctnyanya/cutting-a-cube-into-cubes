import Defs

/-!
# No cube is tilted

If finitely many cubes (possibly rotated) fill a box without overlapping, then every cube is parallel to the box.

Idea: among all vertices of tilted cubes, take a vertex `v` with the smallest coordinate sum. Near `v`, the box and
the cubes parallel to it are unions of octants, so the tilted cubes fill whole octants. An octant other than the
positive one contains points with a smaller coordinate sum, so only the positive octant is left. A cube with
vertex `v` that lies in the positive octant near `v` is parallel to the box.
-/

namespace CubeCut

open Set Filter Topology

/-- The closed cube with lowest corner `l` and side `s`, parallel to the axes. -/
def slab (l : Fin 3 → ℝ) (s : ℝ) : Set E3 := {x | ∀ n, l n ≤ x n ∧ x n ≤ l n + s}

/-- A cube with vertex `v`, edge directions `u` and side `s`. -/
def cubeAt (v : E3) (u : OrthonormalBasis (Fin 3) ℝ E3) (s : ℝ) : Set E3 :=
  {x | ∀ i, 0 ≤ inner ℝ (u i) (x - v) ∧ inner ℝ (u i) (x - v) ≤ s}

/-- Every cube has a vertex and three edge directions. -/
theorem IsCube.exists_cubeAt {s : ℝ} {K : Set E3} (h : IsCube s K) :
    ∃ v u, K = cubeAt v u s := by
  obtain ⟨f, rfl⟩ := h
  let g := f.toRealAffineIsometryEquiv
  have hg : ∀ x, f x = g x := fun x => rfl
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨f 0, e.map g.linearIsometryEquiv, ?_⟩
  have key : ∀ y i, inner ℝ (e.map g.linearIsometryEquiv i) (f y - f 0) = y i := by
    intro y i
    have : f y - f 0 = g.linearIsometryEquiv y := by
      rw [hg, hg]
      have := g.map_vsub y 0
      simpa using this.symm
    rw [this, OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_map]
    simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [key]
    simp only [box, mem_ofPred_eq] at hy
    fin_cases i
    exacts [hy.1, hy.2.1, hy.2.2]
  · intro hx
    refine ⟨f.symm x, ?_, by simp⟩
    have h' : ∀ i, 0 ≤ (f.symm x) i ∧ (f.symm x) i ≤ s := by
      intro i
      have := hx i
      rw [← f.apply_symm_apply x, key] at this
      simpa using this
    exact ⟨h' 0, h' 1, h' 2⟩

/-- Coordinate sum. -/
def csum (x : E3) : ℝ := x 0 + x 1 + x 2

theorem csum_add (x y : E3) : csum (x + y) = csum x + csum y := by simp [csum]; ring

theorem csum_smul (t : ℝ) (x : E3) : csum (t • x) = t * csum x := by simp [csum]; ring

/-- Move the marked vertex to the vertex with the smallest coordinate sum. -/
theorem exists_low_vertex (v : E3) (u : OrthonormalBasis (Fin 3) ℝ E3) (s : ℝ) :
    ∃ v' u', cubeAt v u s = cubeAt v' u' s ∧ ∀ x ∈ cubeAt v' u' s, csum v' ≤ csum x := by
  classical
  let ε : Fin 3 → ℝ := fun i => if csum (u i) < 0 then -1 else 1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := by intro i; by_cases h : csum (u i) < 0 <;> simp [ε, h]
  have hnn : ∀ i, 0 ≤ ε i * csum (u i) := by
    intro i; by_cases h : csum (u i) < 0
    · simp [ε, h]; exact h.le
    · simp [ε, h]; exact not_lt.1 h
  let v' : E3 := v + ∑ i, (if csum (u i) < 0 then s else 0) • u i
  have horth : Orthonormal ℝ (fun i => ε i • u i) := by
    constructor
    · intro i; rw [norm_smul, u.orthonormal.1 i]; rcases hε i with h | h <;> simp [h]
    · intro i j hij; simp [inner_smul_left, inner_smul_right, u.orthonormal.2 hij]
  let u' : OrthonormalBasis (Fin 3) ℝ E3 := OrthonormalBasis.mk horth (by
    have := (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)).span_eq
    rw [coe_basisOfLinearIndependentOfCardEqFinrank] at this
    exact this.ge)
  have hu' : ∀ i, u' i = ε i • u i := fun i => by simp [u']
  have hin : ∀ x i, inner ℝ (u' i) (x - v') =
      ε i * (inner ℝ (u i) (x - v) - (if csum (u i) < 0 then s else 0)) := by
    intro x i
    have h1 : x - v' = (x - v) - ∑ j, (if csum (u j) < 0 then s else 0) • u j := by
      simp only [v']; abel
    rw [hu', h1, inner_sub_right, real_inner_smul_left, real_inner_smul_left, inner_sum]
    have : ∑ j, inner ℝ (u i) ((if csum (u j) < 0 then s else 0) • u j) =
        (if csum (u i) < 0 then s else 0) := by
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, u.orthonormal.1 i]; simp
      · intro j _ hj; rw [real_inner_smul_right, u.orthonormal.2 hj.symm, mul_zero]
      · simp
    rw [this]; ring
  refine ⟨v', u', ?_, ?_⟩
  · ext x
    refine forall_congr' fun i => ?_
    rw [hin]
    by_cases h : csum (u i) < 0
    · simp only [ε, h, ite_true]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · simp only [ε, h, ite_false]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · intro x hx
    have h1 : x = v' + ∑ i, inner ℝ (u' i) (x - v') • u' i := by
      have h0 := u'.sum_repr' (x - v')
      exact (add_sub_cancel v' x).symm.trans (congrArg (v' + ·) h0.symm)
    have h2 : csum x = csum v' + ∑ i, inner ℝ (u' i) (x - v') * csum (u' i) := by
      conv_lhs => rw [h1]
      rw [csum_add]; congr 1
      simp only [Fin.sum_univ_three, csum_add, csum_smul]
    rw [h2]
    have : 0 ≤ ∑ i, inner ℝ (u' i) (x - v') * csum (u' i) := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hx i).1 ?_
      rw [hu', csum_smul]; exact hnn i
    linarith

/-- If all edge directions have non-negative coordinates, the cube is parallel to the axes. -/
theorem cubeAt_eq_slab (v : E3) (u : OrthonormalBasis (Fin 3) ℝ E3) (s : ℝ)
    (h : ∀ i n, 0 ≤ u i n) : ∃ l, cubeAt v u s = slab l s := by
  have hprod : ∀ i j, i ≠ j → ∀ n, u i n * u j n = 0 := by
    intro i j hij n
    have h0 : ∑ n, u i n * u j n = 0 := by
      have : inner ℝ (u i) (u j) = 0 := u.orthonormal.2 hij
      rw [PiLp.inner_apply] at this
      simpa [mul_comm] using this
    exact (Finset.sum_eq_zero_iff_of_nonneg fun n _ => mul_nonneg (h i n) (h j n)).1 h0 n
      (Finset.mem_univ _)
  have hpos : ∀ i, ∃ n, u i n ≠ 0 := by
    intro i
    by_contra hc
    push Not at hc
    have : u i = 0 := by ext n; simpa using hc n
    exact u.orthonormal.ne_zero i this
  choose σ hσ using hpos
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    rcases mul_eq_zero.1 (hprod i j hne (σ i)) with h1 | h1
    · exact hσ i h1
    · rw [hij] at h1; exact hσ j h1
  have hsurj : Function.Surjective σ := Finite.surjective_of_injective hinj
  have hzero : ∀ i n, n ≠ σ i → u i n = 0 := by
    intro i n hn
    obtain ⟨j, rfl⟩ := hsurj n
    have hij : i ≠ j := by rintro rfl; exact hn rfl
    exact (mul_eq_zero.1 (hprod i j hij (σ j))).resolve_right (hσ j)
  have hone : ∀ i, u i (σ i) = 1 := by
    intro i
    have h1 : ∑ n, u i n * u i n = 1 := by
      have := real_inner_self_eq_norm_sq (u i)
      rw [u.orthonormal.1 i, PiLp.inner_apply] at this
      simpa [pow_two] using this
    rw [Finset.sum_eq_single (σ i) (fun n _ hn => by rw [hzero i n hn, mul_zero]) (by simp)] at h1
    nlinarith [h i (σ i)]
  have hin : ∀ i x, inner ℝ (u i) x = x (σ i) := by
    intro i x
    rw [PiLp.inner_apply, Finset.sum_eq_single (σ i) (fun n _ hn => by simp [hzero i n hn]) (by simp)]
    simp [hone i]
  refine ⟨fun n => v n, ?_⟩
  ext x
  simp only [cubeAt, slab, mem_ofPred_eq, hin]
  constructor
  · intro hx n
    obtain ⟨i, rfl⟩ := hsurj n
    have := hx i
    simp at this
    constructor <;> linarith [this.1, this.2]
  · intro hx i
    have := hx (σ i)
    simp
    constructor <;> linarith [this.1, this.2]

/-- For a point near a corner: if `v + τ e` is in the closed interval, then `v + τ d` is in the open one,
provided that `d` and `e` have the same sign. -/
theorem eventually_germ {l h v d e : ℝ} (hde : 0 < d * e) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), (l ≤ v + τ * e ∧ v + τ * e ≤ h) → (l < v + τ * d ∧ v + τ * d < h) := by
  have cont : ∀ c : ℝ, Tendsto (fun τ : ℝ => v + τ * c) (𝓝[>] 0) (𝓝 v) := by
    intro c
    have : Continuous fun τ : ℝ => v + τ * c := by fun_prop
    have := this.tendsto 0
    simp at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), l ≤ v + τ * e → l < v + τ * d := by
    rcases lt_trichotomy l v with hl | hl | hl
    · filter_upwards [(cont d).eventually (lt_mem_nhds hl)] with τ hτ _ using hτ
    · filter_upwards [self_mem_nhdsWithin] with τ hτ hh
      have hτ : 0 < τ := hτ
      have he : 0 ≤ e := by
        have : 0 ≤ τ * e := by linarith
        exact nonneg_of_mul_nonneg_right this hτ
      have hd : 0 < d := by
        by_contra hd; nlinarith [not_lt.1 hd]
      nlinarith
    · filter_upwards [(cont e).eventually (gt_mem_nhds hl)] with τ hτ hh
      linarith
  have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), v + τ * e ≤ h → v + τ * d < h := by
    rcases lt_trichotomy v h with hl | hl | hl
    · filter_upwards [(cont d).eventually (gt_mem_nhds hl)] with τ hτ _ using hτ
    · filter_upwards [self_mem_nhdsWithin] with τ hτ hh
      have hτ : 0 < τ := hτ
      have he : e ≤ 0 := by
        by_contra he
        nlinarith [not_le.1 he]
      have hd : d < 0 := by
        by_contra hd; nlinarith [not_lt.1 hd]
      nlinarith
    · filter_upwards [(cont e).eventually (lt_mem_nhds hl)] with τ hτ hh
      linarith
  filter_upwards [h1, h2] with τ a b hh using ⟨a hh.1, b hh.2⟩

/-- A direction pointing into the cube, with no zero coordinate and with a negative `m`-th coordinate. -/
theorem exists_direction (u : OrthonormalBasis (Fin 3) ℝ E3) {j m : Fin 3} (h : u j m < 0) :
    ∃ d : E3, (∀ i, 0 < inner ℝ (u i) d) ∧ (∀ n, d n ≠ 0) ∧ d m < 0 := by
  have hin : ∀ i i', inner ℝ (u i) (u i') = if i = i' then (1 : ℝ) else 0 := by
    intro i i'
    have := orthonormal_iff_ite.1 u.orthonormal i i'
    simpa using this
  -- first step: into the interior
  obtain ⟨d₀, hd₀, hm₀⟩ : ∃ d : E3, (∀ i, 0 < inner ℝ (u i) d) ∧ d m < 0 := by
    have hc : Continuous fun δ : ℝ => (u j + δ • ∑ i, u i) m := by
      have : (fun δ : ℝ => (u j + δ • ∑ i, u i) m) = fun δ => u j m + δ * (∑ i, u i) m := by
        ext δ; simp
      rw [this]; fun_prop
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (u j + δ • ∑ i, u i) m < 0 := by
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)
    obtain ⟨δ, hδ1, hδ2⟩ := (h1.and self_mem_nhdsWithin).exists
    have hδ2 : 0 < δ := hδ2
    refine ⟨u j + δ • ∑ i, u i, fun i => ?_, hδ1⟩
    rw [inner_add_right, real_inner_smul_right, inner_sum]
    simp only [hin, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    split_ifs <;> linarith
  -- second step: avoid zero coordinates
  let o : E3 := WithLp.toLp 2 fun _ => 1
  have ho : ∀ n, o n = 1 := fun n => rfl
  have h1 : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < inner ℝ (u i) (d₀ + η • o) := by
    intro i
    have hc : Continuous fun η : ℝ => inner ℝ (u i) (d₀ + η • o) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (hd₀ i))
  have hc : ∀ n, Tendsto (fun η : ℝ => (d₀ + η • o) n) (𝓝[>] 0) (𝓝 (d₀ n)) := by
    intro n
    have hc : Continuous fun η : ℝ => d₀ n + η * 1 := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr fun η => ?_
    simp [ho]
  have h2 : ∀ n, ∀ᶠ η in 𝓝[>] (0 : ℝ), (d₀ + η • o) n ≠ 0 := by
    intro n
    by_cases hn : d₀ n = 0
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      simp [ho, hn, hη.ne']
    · exact (hc n).eventually_ne hn
  have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (d₀ + η • o) m < 0 := (hc m).eventually (gt_mem_nhds hm₀)
  obtain ⟨η, ha, hb, hc⟩ := ((eventually_all.2 h1).and ((eventually_all.2 h2).and h3)).exists
  exact ⟨_, ha, hb, hc⟩

/-- **No tilted cubes.** If finitely many cubes with positive sides fill a box and their interiors are disjoint,
then all of them are parallel to the box. -/
theorem all_straight {ι : Type*} [Finite ι] (K : ι → Set E3) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (hK : ∀ i, IsCube (s i) (K i)) {a b c : ℝ} (hU : (⋃ i, K i) = box a b c)
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (K i)) (interior (K j))) :
    ∀ i, ∃ l, K i = slab l (s i) := by
  classical
  have hlow : ∀ i, ∃ v u, K i = cubeAt v u (s i) ∧ ∀ x ∈ K i, csum v ≤ csum x := by
    intro i
    obtain ⟨v, u, h⟩ := (hK i).exists_cubeAt
    obtain ⟨v', u', h1, h2⟩ := exists_low_vertex v u (s i)
    exact ⟨v', u', h.trans h1, by rw [h, h1]; exact h2⟩
  choose v u hKu hmin using hlow
  by_contra hcon
  push Not at hcon
  -- the tilted cube with the lowest vertex
  obtain ⟨i₀, hi₀, hbest⟩ := Set.exists_min_image {i | ∀ l, K i ≠ slab l (s i)} (fun i => csum (v i))
    (Set.toFinite _) hcon
  -- it has an edge direction with a negative coordinate
  obtain ⟨j, m, hjm⟩ : ∃ j m, u i₀ j m < 0 := by
    by_contra h
    push Not at h
    obtain ⟨l, hl⟩ := cubeAt_eq_slab (v i₀) (u i₀) (s i₀) h
    exact hi₀ l ((hKu i₀).trans hl)
  obtain ⟨d, hd1, hd2, hdm⟩ := exists_direction (u i₀) hjm
  -- a direction in the same octant that decreases the coordinate sum
  let e : E3 := WithLp.toLp 2 fun n => SignType.sign (d n) * (if n = m then 3 else 1 : ℝ)
  have he : ∀ n, e n = SignType.sign (d n) * (if n = m then 3 else 1 : ℝ) := fun n => rfl
  have hde : ∀ n, 0 < d n * e n := by
    intro n
    rw [he]
    have h3 : (0 : ℝ) < if n = m then 3 else 1 := by split_ifs <;> norm_num
    rcases lt_or_gt_of_ne (hd2 n) with h | h
    · rw [sign_neg h]; simp only [SignType.coe_neg, SignType.coe_one]; nlinarith
    · rw [sign_pos h]; simp only [SignType.coe_one]; nlinarith
  have hesum : csum e < 0 := by
    have hle : ∀ n, n ≠ m → e n ≤ 1 := by
      intro n hn
      rw [he, ite_eq_right hn, mul_one]
      rcases lt_or_gt_of_ne (hd2 n) with h | h
      · rw [sign_neg h]; norm_num
      · rw [sign_pos h]; norm_num
    have hm : e m = -3 := by rw [he, ite_eq_left rfl, sign_neg hdm]; norm_num
    have : csum e = ∑ n, e n := by simp [csum, Fin.sum_univ_three]
    rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), hm]
    have : ∑ n ∈ Finset.univ.erase m, e n ≤ ∑ n ∈ Finset.univ.erase m, (1 : ℝ) :=
      Finset.sum_le_sum fun n hn => hle n (Finset.ne_of_mem_erase hn)
    have hc : (Finset.univ.erase m).card = 2 := by simp
    have h2 : (2 : ℕ) • (1 : ℝ) = 2 := by norm_num
    rw [Finset.sum_const, hc, h2] at this
    linarith
  have hcoord : ∀ (τ : ℝ) (y : E3) n, (v i₀ + τ • y) n = v i₀ n + τ * y n := by intro τ y n; simp
  -- small steps along `d` stay in the interior of the cube
  have hint : ∀ᶠ τ in 𝓝[>] (0 : ℝ), v i₀ + τ • d ∈ interior (K i₀) := by
    have hopen : IsOpen {x : E3 | ∀ i, 0 < inner ℝ (u i₀ i) (x - v i₀) ∧
        inner ℝ (u i₀ i) (x - v i₀) < s i₀} := by
      simp only [ofPred_forall]
      refine isOpen_iInter_of_finite fun i => ?_
      have hc : Continuous fun x : E3 => inner ℝ (u i₀ i) (x - v i₀) := by fun_prop
      exact (isOpen_lt continuous_const hc).and (isOpen_lt hc continuous_const)
    have hsub : {x : E3 | ∀ i, 0 < inner ℝ (u i₀ i) (x - v i₀) ∧
        inner ℝ (u i₀ i) (x - v i₀) < s i₀} ⊆ K i₀ := by
      intro x hx
      rw [hKu i₀]
      exact fun i => ⟨(hx i).1.le, (hx i).2.le⟩
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i, 0 < τ * inner ℝ (u i₀ i) d ∧
        τ * inner ℝ (u i₀ i) d < s i₀ := by
      refine eventually_all.2 fun i => ?_
      have hc : Continuous fun τ : ℝ => τ * inner ℝ (u i₀ i) d := by fun_prop
      have ht := hc.tendsto 0
      simp only [zero_mul] at ht
      filter_upwards [self_mem_nhdsWithin,
        (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (hs i₀))] with τ h1 h2
      exact ⟨mul_pos h1 (hd1 i), h2⟩
    filter_upwards [hev] with τ hτ
    refine interior_maximal hsub hopen fun i => ?_
    rw [add_sub_cancel_left, real_inner_smul_right]
    exact hτ i
  -- the box looks the same in the directions `d` and `e`
  have hbox : ∀ᶠ τ in 𝓝[>] (0 : ℝ), v i₀ + τ • d ∈ box a b c → v i₀ + τ • e ∈ box a b c := by
    have h : ∀ n (r : ℝ), ∀ᶠ τ in 𝓝[>] (0 : ℝ), (0 ≤ v i₀ n + τ * d n ∧ v i₀ n + τ * d n ≤ r) →
        (0 < v i₀ n + τ * e n ∧ v i₀ n + τ * e n < r) := fun n r =>
      eventually_germ (by rw [mul_comm]; exact hde n)
    filter_upwards [h 0 a, h 1 b, h 2 c] with τ h0 h1 h2 hx
    simp only [box, mem_ofPred_eq, hcoord] at hx ⊢
    have a0 := h0 hx.1; have a1 := h1 hx.2.1; have a2 := h2 hx.2.2
    exact ⟨⟨a0.1.le, a0.2.le⟩, ⟨a1.1.le, a1.2.le⟩, ⟨a2.1.le, a2.2.le⟩⟩
  -- so do all cubes parallel to the axes
  have hstraight : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ i l, K i = slab l (s i) →
      v i₀ + τ • e ∈ K i → v i₀ + τ • d ∈ interior (K i) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : ∃ l, K i = slab l (s i)
    · obtain ⟨l, hl⟩ := hi
      have h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ n, (l n ≤ v i₀ n + τ * e n ∧ v i₀ n + τ * e n ≤ l n + s i) →
          (l n < v i₀ n + τ * d n ∧ v i₀ n + τ * d n < l n + s i) :=
        eventually_all.2 fun n => eventually_germ (hde n)
      filter_upwards [h] with τ hτ _ _ hx
      have hopen : IsOpen {x : E3 | ∀ n, l n < x n ∧ x n < l n + s i} := by
        simp only [ofPred_forall]
        refine isOpen_iInter_of_finite fun n => ?_
        have hc : Continuous fun x : E3 => x n := by fun_prop
        exact (isOpen_lt continuous_const hc).and (isOpen_lt hc continuous_const)
      have hsub : {x : E3 | ∀ n, l n < x n ∧ x n < l n + s i} ⊆ K i := by
        intro x hx; rw [hl]; exact fun n => ⟨(hx n).1.le, (hx n).2.le⟩
      refine interior_maximal hsub hopen fun n => ?_
      rw [hl] at hx
      have := hx n
      rw [hcoord] at this ⊢
      exact hτ n this
    · exact Eventually.of_forall fun τ l hl => absurd ⟨l, hl⟩ hi
  obtain ⟨τ, ⟨h1, h2⟩, h3, hτ⟩ :=
    ((hint.and hbox).and (hstraight.and self_mem_nhdsWithin)).exists
  have hτ : 0 < τ := hτ
  have hmem : v i₀ + τ • e ∈ ⋃ i, K i := by
    rw [hU]; apply h2; rw [← hU]; exact mem_iUnion.2 ⟨i₀, interior_subset h1⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  by_cases hst : ∃ l, K i = slab l (s i)
  · obtain ⟨l, hl⟩ := hst
    have hne : i₀ ≠ i := by rintro rfl; exact hi₀ l hl
    exact Set.disjoint_left.1 (hdisj i₀ i hne) h1 (h3 i l hl hi)
  · push Not at hst
    have h4 := hbest i hst
    have h5 := hmin i _ hi
    rw [csum_add, csum_smul] at h5
    nlinarith

end CubeCut
