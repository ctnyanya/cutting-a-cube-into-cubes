import Grid

/-!
# The eight-cube lemma

Let `p` divide `n`. In a cutting, the number of cubes whose side is not divisible by `p` is either 0 or at least 8.

Idea: along any line parallel to an axis, the sides of the cubes it passes through add up to `n`, so the line cannot meet
exactly one such cube. Take the leftmost and the rightmost layer that meet such cubes; no such cube meets both. In each layer
take the front and the back line, and on each line the two ends. Each step at least doubles the number,
so there are at least 2 × 2 × 2 of them.
-/

namespace CubeCut

open Finset Tile

variable {n : ℕ} {S : Finset Tile}

/-- Doubling: if for every cube of `Q` there is another one in `Q` separated from it in a given direction, then there are two
positions `X0` and `X1` such that each meets some cube of `Q` and no cube of `Q` meets both. -/
theorem double (Q : Finset Tile) (lo : Tile → ℕ) (hQ : Q.Nonempty) (hs : ∀ t ∈ Q, 1 ≤ t.s)
    (other : ∀ t ∈ Q, ∃ u ∈ Q, lo t + t.s ≤ lo u ∨ lo u + u.s ≤ lo t) :
    ∃ X0 X1, (∃ t ∈ Q, lo t ≤ X0 ∧ X0 < lo t + t.s) ∧ (∃ t ∈ Q, lo t ≤ X1 ∧ X1 < lo t + t.s) ∧
      ∀ t ∈ Q, ¬ ((lo t ≤ X0 ∧ X0 < lo t + t.s) ∧ (lo t ≤ X1 ∧ X1 < lo t + t.s)) := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image Q lo hQ
  obtain ⟨b, hb, hmax⟩ := exists_max_image Q (fun t => lo t + t.s) hQ
  have := hs a ha
  have := hs b hb
  refine ⟨lo a, lo b + b.s - 1, ⟨a, ha, by omega⟩, ⟨b, hb, by omega⟩, ?_⟩
  rintro t ht ⟨h1, h2⟩
  obtain ⟨u, hu, h3⟩ := other t ht
  have := hmin u hu
  have := hmax u hu
  have := hs u hu
  omega

/-- Two parts without common elements. -/
theorem card_two {Q : Finset Tile} {p q : Tile → Prop} [DecidablePred p] [DecidablePred q] {m : ℕ}
    (h1 : m ≤ (Q.filter p).card) (h2 : m ≤ (Q.filter q).card) (hd : ∀ t ∈ Q, ¬ (p t ∧ q t)) :
    2 * m ≤ Q.card := by
  have hdisj : Disjoint (Q.filter p) (Q.filter q) := by
    rw [disjoint_filter]; exact fun t ht hp hq => hd t ht ⟨hp, hq⟩
  have := card_le_card (union_subset (filter_subset p Q) (filter_subset q Q))
  rw [card_union_of_disjoint hdisj] at this
  omega

theorem sum_interval {n l s : ℕ} (h : l + s ≤ n) :
    ∑ a ∈ range n, (if l ≤ a ∧ a < l + s then 1 else 0) = s := by
  rw [← sum_filter, ← card_eq_sum_ones]
  have : (range n).filter (fun a => l ≤ a ∧ a < l + s) = Ico l (l + s) := by
    ext a; simp only [mem_Ico, mem_filter, mem_range]; omega
  rw [this]; simp

/-- The argument for one line, stated abstractly: `L` is the set of cubes met by the line and every position is covered exactly
once, so the sides add up to `n`. Hence if the side of `t` is not divisible by `p`, there is another such cube. -/
theorem line_other (L : Finset Tile) (lo : Tile → ℕ) (hin : ∀ t ∈ L, lo t + t.s ≤ n)
    (hc : ∀ a < n, ∃! t, t ∈ L ∧ (lo t ≤ a ∧ a < lo t + t.s)) {p : ℕ} (hp : p ∣ n)
    {t : Tile} (ht : t ∈ L) (hs : 1 ≤ t.s) (hd : ¬ p ∣ t.s) :
    ∃ u ∈ L, ¬ p ∣ u.s ∧ (lo t + t.s ≤ lo u ∨ lo u + u.s ≤ lo t) := by
  have hsum : ∑ t ∈ L, t.s = n := by
    have h1 : ∑ t ∈ L, t.s = ∑ t ∈ L, ∑ a ∈ range n, (if lo t ≤ a ∧ a < lo t + t.s then 1 else 0) :=
      sum_congr rfl fun t ht => (sum_interval (hin t ht)).symm
    rw [h1, sum_comm]
    have h2 : ∀ a ∈ range n, ∑ t ∈ L, (if lo t ≤ a ∧ a < lo t + t.s then 1 else 0) = 1 := by
      intro a ha
      obtain ⟨u, hu, huu⟩ := hc a (mem_range.1 ha)
      rw [sum_eq_single u (fun v hv hne => ite_eq_right fun hm => hne (huu v ⟨hv, hm⟩))
        (fun hn => absurd hu.1 hn), ite_eq_left hu.2]
    rw [sum_congr rfl h2]; simp
  by_contra hcon
  push Not at hcon
  apply hd
  have h3 : p ∣ ∑ u ∈ L.erase t, u.s := by
    refine dvd_sum fun u hu => ?_
    by_contra hud
    obtain ⟨hne, huL⟩ := mem_erase.1 hu
    have h4 := hcon u huL hud
    have h5 := hin u huL
    have h6 := hin t ht
    have h7 : 1 ≤ u.s := by
      rcases Nat.eq_zero_or_pos u.s with h | h
      · rw [h] at hud; exact absurd (dvd_zero p) hud
      · exact h
    have m1 := hc (max (lo t) (lo u)) (by omega)
    exact hne (m1.unique ⟨huL, by omega⟩ ⟨ht, by omega⟩)
  have h4 := add_sum_erase L (fun u => u.s) ht
  rw [hsum] at h4
  exact (Nat.dvd_add_left h3).1 (h4 ▸ hp)

theorem IsTiling.eight (h : IsTiling n S) {p : ℕ} (hp : p ∣ n) (hex : ∃ t ∈ S, ¬ p ∣ t.s) :
    8 ≤ (S.filter fun t => ¬ p ∣ t.s).card := by
  classical
  set B := S.filter fun t => ¬ p ∣ t.s with hB
  have hBS : ∀ t ∈ B, t ∈ S ∧ ¬ p ∣ t.s := fun t ht => mem_filter.1 ht
  have pos : ∀ t ∈ B, 1 ≤ t.s := fun t ht => (h.inBox t (hBS t ht).1).pos
  -- "there is another one" in each of the three directions
  have ox : ∀ t ∈ B, ∀ b c, (t.y ≤ b ∧ b < t.y + t.s) → (t.z ≤ c ∧ c < t.z + t.s) →
      ∃ u ∈ B, (u.y ≤ b ∧ b < u.y + u.s) ∧ (u.z ≤ c ∧ c < u.z + u.s) ∧
        (t.x + t.s ≤ u.x ∨ u.x + u.s ≤ t.x) := by
    intro t ht b c hb hc
    have b1 := h.inBox t (hBS t ht).1
    have := b1.hy; have := b1.hz
    obtain ⟨u, hu, hd, h1⟩ := line_other
      (S.filter fun u => (u.y ≤ b ∧ b < u.y + u.s) ∧ (u.z ≤ c ∧ c < u.z + u.s)) (fun t => t.x)
      (fun u hu => (h.inBox u (mem_filter.1 hu).1).hx) (by
        intro a ha
        obtain ⟨u, ⟨hu, hm⟩, huu⟩ := h.cover a ha b (by omega) c (by omega)
        exact ⟨u, ⟨mem_filter.2 ⟨hu, hm.2.1, hm.2.2⟩, hm.1⟩, fun v hv =>
          huu v ⟨(mem_filter.1 hv.1).1, hv.2, (mem_filter.1 hv.1).2⟩⟩)
      hp (mem_filter.2 ⟨(hBS t ht).1, hb, hc⟩) (pos t ht) (hBS t ht).2
    exact ⟨u, mem_filter.2 ⟨(mem_filter.1 hu).1, hd⟩, (mem_filter.1 hu).2.1, (mem_filter.1 hu).2.2, h1⟩
  have oy : ∀ t ∈ B, ∀ a c, (t.x ≤ a ∧ a < t.x + t.s) → (t.z ≤ c ∧ c < t.z + t.s) →
      ∃ u ∈ B, (u.x ≤ a ∧ a < u.x + u.s) ∧ (u.z ≤ c ∧ c < u.z + u.s) ∧
        (t.y + t.s ≤ u.y ∨ u.y + u.s ≤ t.y) := by
    intro t ht a c ha hc
    have b1 := h.inBox t (hBS t ht).1
    have := b1.hx; have := b1.hz
    obtain ⟨u, hu, hd, h1⟩ := line_other
      (S.filter fun u => (u.x ≤ a ∧ a < u.x + u.s) ∧ (u.z ≤ c ∧ c < u.z + u.s)) (fun t => t.y)
      (fun u hu => (h.inBox u (mem_filter.1 hu).1).hy) (by
        intro b hb
        obtain ⟨u, ⟨hu, hm⟩, huu⟩ := h.cover a (by omega) b hb c (by omega)
        exact ⟨u, ⟨mem_filter.2 ⟨hu, hm.1, hm.2.2⟩, hm.2.1⟩, fun v hv =>
          huu v ⟨(mem_filter.1 hv.1).1, (mem_filter.1 hv.1).2.1, hv.2, (mem_filter.1 hv.1).2.2⟩⟩)
      hp (mem_filter.2 ⟨(hBS t ht).1, ha, hc⟩) (pos t ht) (hBS t ht).2
    exact ⟨u, mem_filter.2 ⟨(mem_filter.1 hu).1, hd⟩, (mem_filter.1 hu).2.1, (mem_filter.1 hu).2.2, h1⟩
  have oz : ∀ t ∈ B, ∀ a b, (t.x ≤ a ∧ a < t.x + t.s) → (t.y ≤ b ∧ b < t.y + t.s) →
      ∃ u ∈ B, (u.x ≤ a ∧ a < u.x + u.s) ∧ (u.y ≤ b ∧ b < u.y + u.s) ∧
        (t.z + t.s ≤ u.z ∨ u.z + u.s ≤ t.z) := by
    intro t ht a b ha hb
    have b1 := h.inBox t (hBS t ht).1
    have := b1.hx; have := b1.hy
    obtain ⟨u, hu, hd, h1⟩ := line_other
      (S.filter fun u => (u.x ≤ a ∧ a < u.x + u.s) ∧ (u.y ≤ b ∧ b < u.y + u.s)) (fun t => t.z)
      (fun u hu => (h.inBox u (mem_filter.1 hu).1).hz) (by
        intro c hc
        obtain ⟨u, ⟨hu, hm⟩, huu⟩ := h.cover a (by omega) b (by omega) c hc
        exact ⟨u, ⟨mem_filter.2 ⟨hu, hm.1, hm.2.1⟩, hm.2.2⟩, fun v hv =>
          huu v ⟨(mem_filter.1 hv.1).1, (mem_filter.1 hv.1).2.1, (mem_filter.1 hv.1).2.2, hv.2⟩⟩)
      hp (mem_filter.2 ⟨(hBS t ht).1, ha, hb⟩) (pos t ht) (hBS t ht).2
    exact ⟨u, mem_filter.2 ⟨(mem_filter.1 hu).1, hd⟩, (mem_filter.1 hu).2.1, (mem_filter.1 hu).2.2, h1⟩
  -- at least 2 cubes on a line
  have two : ∀ a b, (∃ t ∈ B, (t.x ≤ a ∧ a < t.x + t.s) ∧ (t.y ≤ b ∧ b < t.y + t.s)) →
      2 ≤ ((B.filter fun t => t.x ≤ a ∧ a < t.x + t.s).filter fun t => t.y ≤ b ∧ b < t.y + t.s).card := by
    rintro a b ⟨t, ht, h1, h2⟩
    obtain ⟨u, hu, h3, h4, h5⟩ := oz t ht a b h1 h2
    refine one_lt_card.2 ⟨t, ?_, u, ?_, ?_⟩
    · simp only [mem_filter]; exact ⟨⟨ht, h1⟩, h2⟩
    · simp only [mem_filter]; exact ⟨⟨hu, h3⟩, h4⟩
    · rintro rfl; have := pos t ht; omega
  -- at least 4 cubes in a layer
  have four : ∀ a, (∃ t ∈ B, t.x ≤ a ∧ a < t.x + t.s) →
      4 ≤ (B.filter fun t => t.x ≤ a ∧ a < t.x + t.s).card := by
    rintro a ⟨t, ht, h1⟩
    obtain ⟨Y0, Y1, ⟨t0, ht0, g0⟩, ⟨t1, ht1, g1⟩, hd⟩ := double (B.filter fun t => t.x ≤ a ∧ a < t.x + t.s)
      (fun t => t.y) ⟨t, mem_filter.2 ⟨ht, h1⟩⟩ (fun t ht => pos t (mem_filter.1 ht).1) (by
        intro t ht
        obtain ⟨htB, hta⟩ := mem_filter.1 ht
        obtain ⟨u, hu, h3, -, h5⟩ := oy t htB a t.z hta ⟨le_rfl, by have := pos t htB; omega⟩
        exact ⟨u, mem_filter.2 ⟨hu, h3⟩, h5⟩)
    have c0 := two a Y0 ⟨t0, (mem_filter.1 ht0).1, (mem_filter.1 ht0).2, g0⟩
    have c1 := two a Y1 ⟨t1, (mem_filter.1 ht1).1, (mem_filter.1 ht1).2, g1⟩
    exact card_two c0 c1 hd
  obtain ⟨t, ht, hdt⟩ := hex
  obtain ⟨X0, X1, h0, h1, hd⟩ := double B (fun t => t.x) ⟨t, mem_filter.2 ⟨ht, hdt⟩⟩ pos (by
    intro t ht
    have := pos t ht
    obtain ⟨u, hu, -, -, h5⟩ := ox t ht t.y t.z ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
    exact ⟨u, hu, h5⟩)
  exact card_two (four X0 h0) (four X1 h1) hd

end CubeCut
