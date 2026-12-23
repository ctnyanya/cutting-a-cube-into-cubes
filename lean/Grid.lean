import Mathlib

/-!
# Cuttings of the integer grid

A `Tile` is a small cube with side `s` and lowest corner `(x,y,z)`. `IsTiling n S` says that the cubes in the finite set `S`,
all with sides between 1 and n-1, cover every cell of `n × n × n` exactly once.
-/

namespace CubeCut

open Finset

structure Tile where
  s : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
deriving DecidableEq

namespace Tile

/-- The cube `t` covers the cell `(a,b,c)`. -/
def Mem (t : Tile) (a b c : ℕ) : Prop :=
  (t.x ≤ a ∧ a < t.x + t.s) ∧ (t.y ≤ b ∧ b < t.y + t.s) ∧ (t.z ≤ c ∧ c < t.z + t.s)

instance (t : Tile) (a b c : ℕ) : Decidable (t.Mem a b c) := by unfold Mem; infer_instance

/-- Separated along some axis. -/
def Apart (t u : Tile) : Prop :=
  (t.x + t.s ≤ u.x ∨ u.x + u.s ≤ t.x) ∨ (t.y + t.s ≤ u.y ∨ u.y + u.s ≤ t.y) ∨
    (t.z + t.s ≤ u.z ∨ u.z + u.s ≤ t.z)

theorem Apart.not_mem {t u : Tile} (h : t.Apart u) {a b c : ℕ} (h1 : t.Mem a b c) (h2 : u.Mem a b c) :
    False := by
  unfold Apart at h; unfold Mem at h1 h2; omega

/-- Total weight of the cells covered by a cube. -/
def sum (w : ℕ → ℕ → ℕ → ℕ) (t : Tile) : ℕ :=
  ∑ a ∈ Ico t.x (t.x + t.s), ∑ b ∈ Ico t.y (t.y + t.s), ∑ c ∈ Ico t.z (t.z + t.s), w a b c

theorem sum_one (t : Tile) : t.sum (fun _ _ _ => 1) = t.s ^ 3 := by simp [sum]; ring

end Tile

open Tile

/-- Inside `n × n × n`, with side between 1 and `n - 1`. -/
structure InBox (n : ℕ) (t : Tile) : Prop where
  pos : 1 ≤ t.s
  lt : t.s < n
  hx : t.x + t.s ≤ n
  hy : t.y + t.s ≤ n
  hz : t.z + t.s ≤ n

/-- `S` is a cutting of `n × n × n`. -/
structure IsTiling (n : ℕ) (S : Finset Tile) : Prop where
  inBox : ∀ t ∈ S, InBox n t
  cover : ∀ a < n, ∀ b < n, ∀ c < n, ∃! t, t ∈ S ∧ t.Mem a b c

variable {n : ℕ} {S : Finset Tile}

/-- Summing over cells = summing over cubes. -/
theorem IsTiling.sum_eq (h : IsTiling n S) (w : ℕ → ℕ → ℕ → ℕ) :
    ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, w a b c = ∑ t ∈ S, t.sum w := by
  have key : ∀ t ∈ S, t.sum w =
      ∑ a ∈ range n, ∑ b ∈ range n, ∑ c ∈ range n, if t.Mem a b c then w a b c else 0 := by
    intro t ht
    have hb := h.inBox t ht
    have e : ∀ {l : ℕ}, l + t.s ≤ n → Ico l (l + t.s) = (range n).filter (fun a => l ≤ a ∧ a < l + t.s) := by
      intro l hl; ext a; simp only [mem_Ico, mem_filter, mem_range]; omega
    unfold Tile.sum
    rw [e hb.hx, e hb.hy, e hb.hz, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : t.x ≤ a ∧ a < t.x + t.s
    · rw [ite_eq_left ha, sum_filter]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb' : t.y ≤ b ∧ b < t.y + t.s
      · rw [ite_eq_left hb', sum_filter]
        refine sum_congr rfl fun c _ => ?_
        simp only [Mem, ha, hb', true_and, and_self]
      · rw [ite_eq_right hb']; symm; refine sum_eq_zero fun c _ => ite_eq_right fun hm => hb' hm.2.1
    · rw [ite_eq_right ha]; symm
      refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ite_eq_right fun hm => ha hm.1
  rw [sum_congr rfl key]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨t, ht, hu⟩ := h.cover a (mem_range.1 ha) b (mem_range.1 hb) c (mem_range.1 hc)
  rw [sum_eq_single t (fun u hu' hne => ite_eq_right fun hm => hne (hu u ⟨hu', hm⟩)) (fun hn => absurd ht.1 hn),
    ite_eq_left ht.2]

theorem IsTiling.volume (h : IsTiling n S) : ∑ t ∈ S, t.s ^ 3 = n ^ 3 := by
  have := h.sum_eq (fun _ _ _ => 1)
  simp only [Tile.sum_one] at this
  rw [← this]; simp; ring

/-- Two different cubes of one cutting are separated along some axis. -/
theorem IsTiling.sep (h : IsTiling n S) {t u : Tile} (ht : t ∈ S) (hu : u ∈ S) (hne : t ≠ u) : t.Apart u := by
  by_contra hs
  have b1 := h.inBox t ht
  have b2 := h.inBox u hu
  obtain ⟨h1, h2, h3, h4, h5⟩ := b1
  obtain ⟨g1, g2, g3, g4, g5⟩ := b2
  unfold Apart at hs
  have m1 : t.Mem (max t.x u.x) (max t.y u.y) (max t.z u.z) := by unfold Mem; omega
  have m2 : u.Mem (max t.x u.x) (max t.y u.y) (max t.z u.z) := by unfold Mem; omega
  exact hne ((h.cover _ (by omega) _ (by omega) _ (by omega)).unique ⟨ht, m1⟩ ⟨hu, m2⟩)

/-! ## Filling up with unit cubes -/

/-- Fill the cells not covered by `P` with unit cubes. -/
def fill (n : ℕ) (P : Finset Tile) : Finset Tile :=
  P ∪ (((range n ×ˢ range n ×ˢ range n).filter fun q => ∀ t ∈ P, ¬ t.Mem q.1 q.2.1 q.2.2).image
    fun q => ⟨1, q.1, q.2.1, q.2.2⟩)

theorem mem_fill {P : Finset Tile} {t : Tile} : t ∈ fill n P ↔
    t ∈ P ∨ (t.s = 1 ∧ t.x < n ∧ t.y < n ∧ t.z < n ∧ ∀ u ∈ P, ¬ u.Mem t.x t.y t.z) := by
  unfold fill
  simp only [mem_union, mem_image, mem_filter, mem_product, mem_range, Prod.exists]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, b, c, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩; exact ⟨rfl, h1, h2, h3, h4⟩
  · obtain ⟨s, x, y, z⟩ := t
    rintro ⟨h0, h1, h2, h3, h4⟩
    simp only at h0; subst h0
    exact ⟨x, y, z, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩

theorem fill_isTiling (hn : 2 ≤ n) {P : Finset Tile} (hb : ∀ t ∈ P, InBox n t)
    (hs : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → t.Apart u) : IsTiling n (fill n P) := by
  constructor
  · intro t ht
    rcases mem_fill.1 ht with h | ⟨h0, h1, h2, h3, -⟩
    · exact hb t h
    · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro a ha b hb' c hc
    by_cases h : ∃ t ∈ P, t.Mem a b c
    · obtain ⟨t, ht, hm⟩ := h
      refine ⟨t, ⟨mem_fill.2 (Or.inl ht), hm⟩, ?_⟩
      rintro u ⟨hu, hum⟩
      rcases mem_fill.1 hu with hu | ⟨h0, -, -, -, h4⟩
      · by_contra hne; exact (hs u hu t ht hne).not_mem hum hm
      · exfalso; refine h4 t ht ?_
        unfold Mem at hum hm ⊢; omega
    · push Not at h
      refine ⟨⟨1, a, b, c⟩, ⟨mem_fill.2 (Or.inr ⟨rfl, ha, hb', hc, h⟩), by unfold Mem; simp⟩, ?_⟩
      rintro ⟨s, x, y, z⟩ ⟨hu, hum⟩
      rcases mem_fill.1 hu with hu | ⟨h0, -⟩
      · exact absurd hum (h _ hu)
      · simp only at h0; subst h0
        unfold Mem at hum; simp only at hum
        simp only [Tile.mk.injEq, true_and]; omega

/-! ## Pushing to the walls -/

/-- If the distance to a wall is exactly 1, move to that wall. -/
def push (n s v : ℕ) : ℕ := if v = 1 then 0 else if v ≠ 0 ∧ v + s + 1 = n then v + 1 else v

/-- A coordinate is "normal" if the distance to neither wall is exactly 1 (no condition for sides 1 and `n-1`). -/
def okv (n s v : ℕ) : Prop := s = 1 ∨ s + 1 = n ∨ (v ≠ 1 ∧ v + s + 1 ≠ n)

instance (n s v : ℕ) : Decidable (okv n s v) := by unfold okv; infer_instance

def Ok (n : ℕ) (t : Tile) : Prop := okv n t.s t.x ∧ okv n t.s t.y ∧ okv n t.s t.z

def pushT (n : ℕ) (t : Tile) : Tile := ⟨t.s, push n t.s t.x, push n t.s t.y, push n t.s t.z⟩

theorem push_ok (n s v : ℕ) (h : v + s ≤ n) (_hs : 2 ≤ s) : okv n s (push n s v) ∧ push n s v + s ≤ n := by
  unfold okv push; split_ifs <;> omega

theorem push_sep {n s v s' v' : ℕ} (hs : 2 ≤ s) (hs' : 2 ≤ s') (_h1 : v + s ≤ n) (h2 : v' + s' ≤ n)
    (h : v + s ≤ v') : push n s v + s ≤ push n s' v' := by
  unfold push; split_ifs <;> omega

theorem pushT_sep {t u : Tile} (ht : InBox n t) (hu : InBox n u) (h2 : 2 ≤ t.s) (h2' : 2 ≤ u.s)
    (h : t.Apart u) : (pushT n t).Apart (pushT n u) := by
  unfold Apart pushT at *
  simp only
  rcases h with (h | h) | (h | h) | (h | h)
  · exact Or.inl (Or.inl (push_sep h2 h2' ht.hx hu.hx h))
  · exact Or.inl (Or.inr (push_sep h2' h2 hu.hx ht.hx h))
  · exact Or.inr (Or.inl (Or.inl (push_sep h2 h2' ht.hy hu.hy h)))
  · exact Or.inr (Or.inl (Or.inr (push_sep h2' h2 hu.hy ht.hy h)))
  · exact Or.inr (Or.inr (Or.inl (push_sep h2 h2' ht.hz hu.hz h)))
  · exact Or.inr (Or.inr (Or.inr (push_sep h2' h2 hu.hz ht.hz h)))

theorem Tile.Apart.ne {t u : Tile} (h : t.Apart u) (ht : 1 ≤ t.s) : t ≠ u := by
  rintro rfl; unfold Apart at h; omega

/-- In a cutting into `k` cubes, the cubes of side ≥ 2 determine `k`. -/
theorem IsTiling.card_eq (h : IsTiling n S) :
    S.card + ∑ t ∈ S.filter (fun t => 2 ≤ t.s), t.s ^ 3 = n ^ 3 + (S.filter fun t => 2 ≤ t.s).card := by
  have e1 := h.volume
  rw [← sum_filter_add_sum_filter_not S (fun t => 2 ≤ t.s)] at e1
  have e2 : ∑ t ∈ S.filter (fun t => ¬ 2 ≤ t.s), t.s ^ 3 = (S.filter fun t => ¬ 2 ≤ t.s).card := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun t ht => ?_
    have h1 := (mem_filter.1 ht).2
    have h2 := (h.inBox t (mem_filter.1 ht).1).pos
    have : t.s = 1 := by omega
    rw [this]; rfl
  have e3 := card_filter_add_card_filter_not (s := S) (fun t => 2 ≤ t.s)
  omega

/-- **Pushing lemma.** Every cutting can be replaced by one with the same number of cubes in which every cube is normal.
If the old cutting has a cube whose side is not divisible by `p`, so does the new one. -/
theorem IsTiling.normalize (hn : 2 ≤ n) (h : IsTiling n S) :
    ∃ S', IsTiling n S' ∧ (∀ t ∈ S', Ok n t) ∧ S'.card = S.card ∧
      ∀ p, 2 ≤ p → (∃ t ∈ S, ¬ p ∣ t.s) → ∃ t ∈ S', ¬ p ∣ t.s := by
  classical
  set B := S.filter fun t => 2 ≤ t.s with hB
  have hBS : ∀ t ∈ B, t ∈ S ∧ 2 ≤ t.s := fun t ht => mem_filter.1 ht
  have sep : ∀ t ∈ B, ∀ u ∈ B, t ≠ u → (pushT n t).Apart (pushT n u) := fun t ht u hu hne =>
    pushT_sep (h.inBox t (hBS t ht).1) (h.inBox u (hBS u hu).1) (hBS t ht).2 (hBS u hu).2
      (h.sep (hBS t ht).1 (hBS u hu).1 hne)
  have inj : Set.InjOn (pushT n) B := by
    intro t ht u hu e
    by_contra hne
    exact (sep t ht u hu hne).ne (by have := (hBS t ht).2; show 1 ≤ t.s; omega) e
  set P := B.image (pushT n) with hP
  have hPb : ∀ t ∈ P, InBox n t ∧ Ok n t ∧ 2 ≤ t.s := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    have b := h.inBox u (hBS u hu).1
    have s2 := (hBS u hu).2
    have a1 := push_ok n u.s u.x b.hx s2
    have a2 := push_ok n u.s u.y b.hy s2
    have a3 := push_ok n u.s u.z b.hz s2
    exact ⟨⟨b.pos, b.lt, a1.2, a2.2, a3.2⟩, ⟨a1.1, a2.1, a3.1⟩, s2⟩
  have hT : IsTiling n (fill n P) := fill_isTiling hn (fun t ht => (hPb t ht).1) (by
    intro t ht u hu hne
    obtain ⟨t, ht', rfl⟩ := mem_image.1 ht
    obtain ⟨u, hu', rfl⟩ := mem_image.1 hu
    exact sep t ht' u hu' (fun e => hne (e ▸ rfl)))
  have hF : (fill n P).filter (fun t => 2 ≤ t.s) = P := by
    ext t
    rw [mem_filter, mem_fill]
    constructor
    · rintro ⟨h1 | ⟨h1, -⟩, h2⟩
      · exact h1
      · omega
    · intro h1; exact ⟨Or.inl h1, (hPb t h1).2.2⟩
  have hcard : P.card = B.card := card_image_of_injOn inj
  have hsum : ∑ t ∈ P, t.s ^ 3 = ∑ t ∈ B, t.s ^ 3 := by rw [hP, sum_image inj]; rfl
  have c1 := h.card_eq
  have c2 := hT.card_eq
  rw [hF, hcard, hsum] at c2
  rw [← hB] at c1
  refine ⟨fill n P, hT, ?_, by omega, ?_⟩
  · intro t ht
    rcases mem_fill.1 ht with h1 | ⟨h1, -⟩
    · exact (hPb t h1).2.1
    · exact ⟨Or.inl h1, Or.inl h1, Or.inl h1⟩
  · rintro p hp ⟨t, ht, hd⟩
    by_cases h2 : 2 ≤ t.s
    · exact ⟨pushT n t, mem_fill.2 (Or.inl (mem_image_of_mem _ (mem_filter.2 ⟨ht, h2⟩))), hd⟩
    · -- `t` is a unit cube, so the larger cubes do not fill the box, and the new cutting has a unit cube too
      by_contra hc
      push Not at hc
      have hall : fill n P = P := by
        refine Eq.trans (Eq.symm (filter_true_of_mem fun u hu => ?_)) hF
        have := hc u hu
        have h1 := (hT.inBox u hu).pos
        have := Nat.le_of_dvd (by omega) this
        omega
      have hlt : B.card < S.card := card_lt_card ⟨filter_subset _ _, fun hs => h2 (hBS t (hs ht)).2⟩
      rw [hall] at c2
      omega

end CubeCut
