import Checker
import Straight

/-!
# From real positions to the integer grid

Take a shifted copy of the integer grid inside the big cube, with the shift chosen so that no grid point lies on the
boundary of a small cube. A real cutting then becomes a cutting of the integer grid with the same number of cubes and the
same sides. Conversely, every cutting of the integer grid is a real cutting.
-/

namespace CubeCut

open Set

theorem interior_slab (l : Fin 3 → ℝ) (s : ℝ) :
    interior (slab l s) = {x | ∀ n, l n < x n ∧ x n < l n + s} := by
  apply Subset.antisymm
  · intro x hx n
    have hop : IsOpenMap (EuclideanSpace.proj n : E3 →L[ℝ] ℝ) := by
      refine ContinuousLinearMap.isOpenMap _ fun r => ⟨EuclideanSpace.single n r, by simp⟩
    have hsub : slab l s ⊆ (EuclideanSpace.proj n : E3 →L[ℝ] ℝ) ⁻¹' Icc (l n) (l n + s) :=
      fun y hy => hy n
    have h := interior_mono hsub hx
    rw [← hop.preimage_interior_eq_interior_preimage (EuclideanSpace.proj n : E3 →L[ℝ] ℝ).continuous,
      interior_Icc] at h
    exact h
  · refine interior_maximal (fun x hx n => ⟨(hx n).1.le, (hx n).2.le⟩) ?_
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun n => ?_
    have hc : Continuous fun x : E3 => x n := by fun_prop
    exact (isOpen_lt continuous_const hc).and (isOpen_lt hc continuous_const)

/-- An interval of length `s` contains exactly `s` consecutive grid points. -/
theorem mem_interval_iff {l θ : ℝ} (hl : 0 ≤ l) (h1 : θ < 1) (hgen : ∀ z : ℤ, l ≠ z + θ)
    (s x : ℕ) :
    (l ≤ x + θ ∧ x + θ ≤ l + s) ↔ (⌈l - θ⌉₊ ≤ x ∧ x < ⌈l - θ⌉₊ + s) := by
  refine and_congr ?_ ?_
  · rw [Nat.ceil_le]; constructor <;> intro h <;> linarith
  · rcases lt_or_ge x s with hx | hx
    · have : (x : ℝ) + 1 ≤ s := by exact_mod_cast hx
      exact ⟨fun _ => by omega, fun _ => by linarith⟩
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx
      have h2 : s + y < ⌈l - θ⌉₊ + s ↔ (y : ℝ) < l - θ := by
        rw [← Nat.lt_ceil]; omega
      rw [h2]
      push_cast
      constructor
      · intro h
        have := hgen y
        push_cast at this
        exact lt_of_le_of_ne (by linarith) (fun h' => this (by linarith))
      · intro h; linarith

/-- An axis-parallel cube is a cube. -/
theorem isCube_slab (l : Fin 3 → ℝ) (s : ℝ) : IsCube s (slab l s) := by
  refine ⟨IsometryEquiv.addLeft (WithLp.toLp 2 l), ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨x - WithLp.toLp 2 l, ?_, by simp⟩
    have h : ∀ n, 0 ≤ (x - WithLp.toLp 2 l) n ∧ (x - WithLp.toLp 2 l) n ≤ s := by
      intro n
      have := hx n
      simp only [PiLp.sub_apply]
      constructor <;> linarith [this.1, this.2]
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨y, hy, rfl⟩ n
    have h : 0 ≤ y n ∧ y n ≤ s := by
      fin_cases n
      exacts [hy.1, hy.2.1, hy.2.2]
    simp only [IsometryEquiv.addLeft_apply, PiLp.add_apply]
    constructor <;> linarith [h.1, h.2]

/-- A real cutting gives a cutting of the integer grid with the same number of cubes, and the gcd of the sides is still 1. -/
theorem IsCut.exists_tiling {n k : ℕ} (hn : 1 ≤ n) (h : IsCut n k) :
    ∃ S : Finset Tile, IsTiling n S ∧ S.card = k ∧ S.gcd Tile.s = 1 := by
  classical
  obtain ⟨s, K, hs, hK, hU, hd, hg⟩ := h
  have hs0 : ∀ i, (0 : ℝ) < s i := fun i => by exact_mod_cast (hs i).1
  choose l hl using all_straight K (fun i => (s i : ℝ)) hs0 hK hU hd
  obtain ⟨θ, hθ, hnm⟩ := (Set.Ioo_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
    (Set.finite_range fun i : Fin k × Fin 3 => Int.fract (l i.1 i.2))
  obtain ⟨h0, h1⟩ := hθ
  have hgen : ∀ i m (z : ℤ), l i m ≠ z + θ := fun i m z hz => hnm ⟨(i, m), by
    simp only
    rw [hz, Int.fract_intCast_add, Int.fract_eq_self]
    exact ⟨h0.le, h1⟩⟩
  have hsub : ∀ i, slab (l i) (s i) ⊆ box n n n := fun i => by
    rw [← hU, ← hl i]; exact subset_iUnion K i
  have hlow : ∀ i, WithLp.toLp 2 (l i) ∈ box n n n := fun i =>
    hsub i fun m => ⟨le_refl _, by have := hs0 i; simp only; linarith⟩
  have hhigh : ∀ i, WithLp.toLp 2 (fun m => l i m + (s i : ℝ)) ∈ box n n n := fun i =>
    hsub i fun m => ⟨by have := hs0 i; simp only; linarith, le_refl _⟩
  have hl0 : ∀ i m, 0 ≤ l i m := by
    intro i m
    have := hlow i
    fin_cases m
    exacts [this.1.1, this.2.1.1, this.2.2.1]
  have hl1 : ∀ i m, l i m + s i ≤ n := by
    intro i m
    have := hhigh i
    fin_cases m
    exacts [this.1.2, this.2.1.2, this.2.2.2]
  have hiff : ∀ i m (x : ℕ), (l i m ≤ x + θ ∧ x + θ ≤ l i m + s i) ↔
      (⌈l i m - θ⌉₊ ≤ x ∧ x < ⌈l i m - θ⌉₊ + s i) := fun i m x =>
    mem_interval_iff (hl0 i m) h1 (hgen i m) (s i) x
  have hin : ∀ i m, ⌈l i m - θ⌉₊ + s i ≤ n := by
    intro i m
    have := (hs i).1
    have h2 := ((hiff i m (⌈l i m - θ⌉₊ + s i - 1)).2 ⟨by omega, by omega⟩).2
    have h3 : ((⌈l i m - θ⌉₊ + s i - 1 : ℕ) : ℝ) < n := by linarith [hl1 i m]
    have h4 : ⌈l i m - θ⌉₊ + s i - 1 < n := by exact_mod_cast h3
    omega
  let pt : ℕ → ℕ → ℕ → E3 := fun x y z => WithLp.toLp 2 ![x + θ, y + θ, z + θ]
  let T : Fin k → Tile := fun i => ⟨s i, ⌈l i 0 - θ⌉₊, ⌈l i 1 - θ⌉₊, ⌈l i 2 - θ⌉₊⟩
  have hpt : ∀ i x y z, pt x y z ∈ slab (l i) (s i) ↔ (T i).Mem x y z := by
    intro i x y z
    unfold Tile.Mem
    rw [← hiff, ← hiff, ← hiff]
    simp only [slab, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    rfl
  have hptint : ∀ i x y z, pt x y z ∈ slab (l i) (s i) → pt x y z ∈ interior (slab (l i) (s i)) := by
    intro i x y z h
    rw [interior_slab]
    intro m
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (pt x y z) m = w + θ := by
      fin_cases m
      exacts [⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩]
    have := h m
    rw [hw] at this ⊢
    refine ⟨lt_of_le_of_ne this.1 ?_, lt_of_le_of_ne this.2 ?_⟩
    · have := hgen i m w; push_cast at this; exact this
    · intro h'
      apply hgen i m ((w : ℤ) - s i)
      push_cast
      linarith
  have hptbox : ∀ x < n, ∀ y < n, ∀ z < n, pt x y z ∈ box n n n := by
    have e : ∀ x < n, (0 : ℝ) ≤ x + θ ∧ (x : ℝ) + θ ≤ n := by
      intro x hx
      have : (x : ℝ) + 1 ≤ n := by exact_mod_cast hx
      have : (0 : ℝ) ≤ x := by positivity
      constructor <;> linarith
    exact fun x hx y hy z hz => ⟨e x hx, e y hy, e z hz⟩
  -- every cell lies in exactly one cube
  have huniq : ∀ i j x y z, (T i).Mem x y z → (T j).Mem x y z → i = j := by
    intro i j x y z hi hj
    by_contra hne
    have := hd i j hne
    rw [hl i, hl j] at this
    exact Set.disjoint_left.1 this (hptint i x y z ((hpt i x y z).2 hi)) (hptint j x y z ((hpt j x y z).2 hj))
  have hinj : Function.Injective T := by
    intro i j hij
    have hi : (T i).Mem (T i).x (T i).y (T i).z := by
      have : 1 ≤ (T i).s := (hs i).1
      unfold Tile.Mem; omega
    exact huniq i j _ _ _ hi (by rw [← hij]; exact hi)
  refine ⟨Finset.univ.image T, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨(hs i).1, (hs i).2, hin i 0, hin i 1, hin i 2⟩
  · intro x hx y hy z hz
    have hmem := hptbox x hx y hy z hz
    rw [← hU] at hmem
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    rw [hl i, hpt] at hi
    refine ⟨T i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩, ?_⟩
    rintro u ⟨hu, hum⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    rw [huniq j i x y z hum hi]
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · rw [Finset.gcd_image]; exact hg

/-- A cutting of the integer grid is a real cutting. -/
theorem IsTiling.isCut {n : ℕ} (hn : 1 ≤ n) {S : Finset Tile} (h : IsTiling n S) (hg : S.gcd Tile.s = 1) :
    IsCut n S.card := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  let l : Tile → Fin 3 → ℝ := fun t => ![t.x, t.y, t.z]
  have hb : ∀ i, InBox n (e i).1 := fun i => h.inBox _ (e i).2
  refine ⟨fun i => (e i).1.s, fun i => slab (l (e i).1) (e i).1.s, fun i => ⟨(hb i).pos, (hb i).lt⟩,
    fun i => isCube_slab _ _, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · refine iUnion_subset fun i => fun x hx => ?_
      obtain ⟨-, -, b1, b2, b3⟩ := hb i
      have h1 : ((e i).1.x : ℝ) + (e i).1.s ≤ n := by exact_mod_cast b1
      have h2 : ((e i).1.y : ℝ) + (e i).1.s ≤ n := by exact_mod_cast b2
      have h3 : ((e i).1.z : ℝ) + (e i).1.s ≤ n := by exact_mod_cast b3
      have x0 : ((e i).1.x : ℝ) ≤ x 0 ∧ x 0 ≤ (e i).1.x + (e i).1.s := hx 0
      have x1 : ((e i).1.y : ℝ) ≤ x 1 ∧ x 1 ≤ (e i).1.y + (e i).1.s := hx 1
      have x2 : ((e i).1.z : ℝ) ≤ x 2 ∧ x 2 ≤ (e i).1.z + (e i).1.s := hx 2
      have p0 : (0 : ℝ) ≤ (e i).1.x := by positivity
      have p1 : (0 : ℝ) ≤ (e i).1.y := by positivity
      have p2 : (0 : ℝ) ≤ (e i).1.z := by positivity
      exact ⟨⟨by linarith [x0.1], by linarith [x0.2]⟩, ⟨by linarith [x1.1], by linarith [x1.2]⟩,
        ⟨by linarith [x2.1], by linarith [x2.2]⟩⟩
    · intro x hx
      have cell : ∀ {r : ℝ}, 0 ≤ r → r ≤ n → ∃ m < n, (m : ℝ) ≤ r ∧ r ≤ m + 1 := by
        intro r h0 hr
        rcases lt_or_ge ⌊r⌋₊ n with h | h
        · exact ⟨_, h, Nat.floor_le h0, (Nat.lt_floor_add_one r).le⟩
        · have h' : (n : ℝ) ≤ r := (Nat.le_floor_iff h0).1 h
          have hN' : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
          exact ⟨n - 1, by omega, by rw [hN']; linarith, by rw [hN']; linarith⟩
      obtain ⟨n0, hn0, a0, b0⟩ := cell hx.1.1 hx.1.2
      obtain ⟨n1, hn1, a1, b1⟩ := cell hx.2.1.1 hx.2.1.2
      obtain ⟨n2, hn2, a2, b2⟩ := cell hx.2.2.1 hx.2.2.2
      obtain ⟨t, ⟨ht, h0, h1, h2⟩, -⟩ := h.cover n0 hn0 n1 hn1 n2 hn2
      refine mem_iUnion.2 ⟨e.symm ⟨t, ht⟩, ?_⟩
      simp only [Equiv.apply_symm_apply]
      have conv : ∀ {P m : ℕ} {r : ℝ}, (m : ℝ) ≤ r → r ≤ m + 1 → P ≤ m ∧ m < P + t.s →
          (P : ℝ) ≤ r ∧ r ≤ P + t.s := by
        intro P m r ha hb h
        have e1 : (P : ℝ) ≤ m := by exact_mod_cast h.1
        have e2 : (m : ℝ) + 1 ≤ P + t.s := by exact_mod_cast h.2
        constructor <;> linarith
      intro m
      fin_cases m
      exacts [conv a0 b0 h0, conv a1 b1 h1, conv a2 b2 h2]
  · intro i j hne
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [interior_slab] at hx hx'
    have hap := h.sep (e i).2 (e j).2 fun hh => hne (e.injective (Subtype.ext hh))
    have conv : ∀ {P Q a b : ℕ} {r : ℝ}, (P : ℝ) < r → r < Q + b → P < Q + b := by
      intro P Q a b r h1 h2
      have : (P : ℝ) < Q + b := h1.trans h2
      exact_mod_cast this
    have x0 := hx 0; have x1 := hx 1; have x2 := hx 2
    have y0 := hx' 0; have y1 := hx' 1; have y2 := hx' 2
    have c0 := conv (a := 0) x0.1 y0.2; have d0 := conv (a := 0) y0.1 x0.2
    have c1 := conv (a := 0) x1.1 y1.2; have d1 := conv (a := 0) y1.1 x1.2
    have c2 := conv (a := 0) x2.1 y2.2; have d2 := conv (a := 0) y2.1 x2.2
    unfold Tile.Apart at hap
    omega
  · rw [← hg]
    show Finset.univ.gcd (Tile.s ∘ fun i => (e i).1) = _
    rw [← Finset.gcd_image]
    congr 1
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro ht; exact ⟨e.symm ⟨t, ht⟩, by simp⟩

/-! ## Checking a given cutting -/

def apartb (t u : Tile) : Bool :=
  Nat.ble (t.x + t.s) u.x || (Nat.ble (u.x + u.s) t.x || (Nat.ble (t.y + t.s) u.y ||
    (Nat.ble (u.y + u.s) t.y || (Nat.ble (t.z + t.s) u.z || Nat.ble (u.z + u.s) t.z))))

theorem apartb_spec {t u : Tile} (h : apartb t u = true) : t.Apart u := by
  simp only [apartb, Bool.or_eq_true, Nat.ble_eq] at h
  unfold Tile.Apart; omega

def apartAll : List Tile → Bool
  | [] => true
  | t :: P => (P.all (apartb t)) && apartAll P

/-- Only the cubes of side ≥ 2 are listed, the other cells are filled with unit cubes, and there are `k` cubes in total. -/
def cutOk (n k : ℕ) (P : List Tile) : Bool :=
  apartAll P && (P.all (fun t => Nat.ble 2 t.s && (Nat.blt t.s n && (Nat.ble (t.x + t.s) n &&
      (Nat.ble (t.y + t.s) n && Nat.ble (t.z + t.s) n)))) &&
    (Nat.beq (k + lsum (fun t => t.s ^ 3) P) (n ^ 3 + P.length) &&
      (Nat.blt (lsum (fun t => t.s ^ 3) P) (n ^ 3) || Nat.beq (P.foldr (fun t g => Nat.gcd t.s g) 0) 1)))

theorem apart_symm {t u : Tile} (h : t.Apart u) : u.Apart t := by unfold Tile.Apart at *; omega

theorem apartAll_spec : ∀ {P : List Tile}, apartAll P = true → (∀ t ∈ P, 1 ≤ t.s) →
    (∀ t ∈ P, ∀ u ∈ P, t ≠ u → t.Apart u) ∧ P.Nodup
  | [], _, _ => ⟨by simp, List.nodup_nil⟩
  | t :: P, h, hs => by
    simp only [apartAll, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := apartAll_spec h2 fun u hu => hs u (List.mem_cons_of_mem _ hu)
    refine ⟨?_, List.nodup_cons.2 ⟨fun hm => ?_, h4⟩⟩
    · intro a ha b hb hne
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hne
      · exact apartb_spec (h1 b hb')
      · exact apart_symm (apartb_spec (h1 a ha'))
      · exact h3 a ha' b hb' hne
    · exact (apartb_spec (h1 t hm)).ne (hs t (List.mem_cons_self)) rfl

theorem lsum_toFinset {f : Tile → ℕ} : ∀ {P : List Tile}, P.Nodup → lsum f P = ∑ t ∈ P.toFinset, f t
  | [], _ => rfl
  | t :: P, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [lsum, List.toFinset_cons, Finset.sum_insert (by simpa using h1), lsum_toFinset h2]

theorem dvd_foldr {P : List Tile} {d : ℕ} (h : ∀ t ∈ P, d ∣ t.s) :
    d ∣ P.foldr (fun t g => Nat.gcd t.s g) 0 := by
  induction P with
  | nil => simp
  | cons t P ih =>
    exact Nat.dvd_gcd (h t List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem cut_of_ok {n k : ℕ} (hn : 2 ≤ n) {P : List Tile} (h : cutOk n k P = true) : IsCut n k := by
  classical
  simp only [cutOk, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := apartAll_spec h1 fun t ht => by have := (h2 t ht).1; omega
  have hT : IsTiling n (fill n P.toFinset) := fill_isTiling hn (fun t ht => by
      obtain ⟨a, b, c, d, e⟩ := h2 t (List.mem_toFinset.1 ht)
      exact ⟨by omega, b, c, d, e⟩)
    (fun t ht u hu hne => h5 t (List.mem_toFinset.1 ht) u (List.mem_toFinset.1 hu) hne)
  have hF : (fill n P.toFinset).filter (fun t => 2 ≤ t.s) = P.toFinset := by
    ext t
    rw [Finset.mem_filter, mem_fill]
    constructor
    · rintro ⟨h1 | ⟨h1, -⟩, h2⟩
      · exact h1
      · omega
    · intro h1; exact ⟨Or.inl h1, (h2 t (List.mem_toFinset.1 h1)).1⟩
  have hc := hT.card_eq
  rw [hF, ← lsum_toFinset (f := fun t => t.s ^ 3) h6, List.toFinset_card_of_nodup h6] at hc
  have hk : (fill n P.toFinset).card = k := by omega
  rw [← hk]
  refine hT.isCut (by omega) ?_
  rcases h4 with h4 | h4
  · -- there is a unit cube
    have : ∃ t ∈ fill n P.toFinset, t.s = 1 := by
      by_contra hcon
      push Not at hcon
      have hall : fill n P.toFinset = P.toFinset := by
        refine Eq.trans (Eq.symm (Finset.filter_true_of_mem fun u hu => ?_)) hF
        have := hcon u hu
        have := (hT.inBox u hu).pos
        omega
      have hv := hT.volume
      rw [hall, ← lsum_toFinset (f := fun t => t.s ^ 3) h6] at hv
      omega
    obtain ⟨t, ht, h1⟩ := this
    have := Finset.gcd_dvd (f := Tile.s) ht
    rw [h1] at this
    exact Nat.dvd_one.1 this
  · refine Nat.dvd_one.1 (h4 ▸ dvd_foldr fun t ht => ?_)
    exact Finset.gcd_dvd (f := Tile.s) (mem_fill.2 (Or.inl (List.mem_toFinset.2 ht)))

/-- **Main step.** If the certificate and the cutting both pass their checks, the minimum is determined. -/
theorem isLeast_of_claim {n k : ℕ} {ps : List ℕ} {P : List Tile} (hn : 2 ≤ n)
    (hp : ∀ p ∈ ps, 2 ≤ p) (hc : Claim n k ps []) (hcut : cutOk n k P = true) :
    IsLeast {m | IsCut n m} k := by
  refine ⟨cut_of_ok hn hcut, fun m hm => ?_⟩
  obtain ⟨S, hS, rfl, hg⟩ := IsCut.exists_tiling (by omega) hm
  refine lower_of_claim hn hp hc hS fun p hq => ?_
  by_contra hcon
  push Not at hcon
  have := Finset.dvd_gcd (f := Tile.s) hcon
  rw [hg] at this
  have := Nat.dvd_one.1 this
  have := hp p hq
  omega

end CubeCut
