import Eight

/-!
# The certificate checker and its correctness

A certificate is a list of lemmas. Each lemma says: "a cutting that contains the cubes in `F` has at least `UB` cubes."
The reason is a table `w` of integer weights: every admissible cube covers enough weight, but the total weight is limited.
Earlier lemmas may be used to exclude some cubes.
The last lemma has an empty `F`. It is the statement we want.

This file proves that whenever the checker `stepOk` accepts a lemma, the lemma is true (`stepOk_sound`).
-/

namespace CubeCut

open Finset Tile

/-! ## Symmetries -/

/-- Reflection in the x direction. -/
def refl (n : ℕ) (t : Tile) : Tile := if t.x + t.s ≤ n then ⟨t.s, n - t.s - t.x, t.y, t.z⟩ else t
def swap1 (t : Tile) : Tile := ⟨t.s, t.y, t.x, t.z⟩
def swap2 (t : Tile) : Tile := ⟨t.s, t.x, t.z, t.y⟩

/-- The three basic symmetries, numbered 0, 1 and anything else. -/
def gen (n : ℕ) : ℕ → Tile → Tile
  | 0, t => refl n t
  | 1, t => swap1 t
  | _, t => swap2 t

/-- Apply a list of basic symmetries. -/
def act (n : ℕ) (g : List ℕ) (t : Tile) : Tile := g.foldr (gen n) t

theorem gen_gen (n i : ℕ) (t : Tile) : gen n i (gen n i t) = t := by
  obtain ⟨s, x, y, z⟩ := t
  match i with
  | 0 =>
    simp only [gen, refl]
    by_cases h : x + s ≤ n
    · have h' : n - s - x + s ≤ n := by omega
      simp only [h, h', ite_true, Tile.mk.injEq, and_true, true_and]; omega
    · simp only [h, ite_false]
  | 1 => rfl
  | (_ + 2) => rfl

theorem gen_s (n i : ℕ) (t : Tile) : (gen n i t).s = t.s := by
  match i with
  | 0 => simp only [gen, refl]; split_ifs <;> rfl
  | 1 => rfl
  | (_ + 2) => rfl

/-- A cutting that satisfies all conditions: every cube is normal, and for each `p` in `ps` some side is not divisible by `p`. -/
structure Good (n : ℕ) (ps : List ℕ) (S : Finset Tile) : Prop where
  tiling : IsTiling n S
  ok : ∀ t ∈ S, Ok n t
  nd : ∀ p ∈ ps, ∃ t ∈ S, ¬ p ∣ t.s

variable {n : ℕ} {ps : List ℕ} {S : Finset Tile}

theorem Good.image (h : Good n ps S) (i : ℕ) : Good n ps (S.image (gen n i)) := by
  have inv : ∀ t, t ∈ S.image (gen n i) ↔ gen n i t ∈ S := by
    intro t
    rw [mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; rwa [gen_gen]
    · intro h; exact ⟨_, h, gen_gen n i t⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    have b := h.tiling.inBox _ ((inv t).1 ht)
    have e := gen_s n i t
    obtain ⟨b1, b2, b3, b4, b5⟩ := b
    rw [e] at b1 b2 b3 b4 b5
    match i with
    | 0 =>
      simp only [gen, refl] at b3 b4 b5
      split_ifs at b3 b4 b5 with hx
      · exact ⟨b1, b2, hx, b4, b5⟩
      · exact ⟨b1, b2, b3, b4, b5⟩
    | 1 => exact ⟨b1, b2, b4, b3, b5⟩
    | (_ + 2) => exact ⟨b1, b2, b3, b5, b4⟩
  · intro a ha b hb c hc
    match i with
    | 0 =>
      obtain ⟨t, ⟨ht, hm⟩, hu⟩ := h.tiling.cover (n - 1 - a) (by omega) b hb c hc
      have key : ∀ t, InBox n t → ((gen n 0 t).Mem a b c ↔ t.Mem (n - 1 - a) b c) := by
        intro t bt
        have h1 := bt.hx
        simp only [gen, refl, h1, ite_true, Mem]
        omega
      refine ⟨gen n 0 t, ⟨mem_image_of_mem _ ht, (key t (h.tiling.inBox t ht)).2 hm⟩, ?_⟩
      rintro u ⟨hu1, hu2⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu1
      rw [hu v ⟨hv, (key v (h.tiling.inBox v hv)).1 hu2⟩]
    | 1 =>
      obtain ⟨t, ⟨ht, hm⟩, hu⟩ := h.tiling.cover b hb a ha c hc
      refine ⟨gen n 1 t, ⟨mem_image_of_mem _ ht, ⟨hm.2.1, hm.1, hm.2.2⟩⟩, ?_⟩
      rintro u ⟨hu1, hu2⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu1
      rw [hu v ⟨hv, ⟨hu2.2.1, hu2.1, hu2.2.2⟩⟩]
    | (j + 2) =>
      obtain ⟨t, ⟨ht, hm⟩, hu⟩ := h.tiling.cover a ha c hc b hb
      refine ⟨gen n (j + 2) t, ⟨mem_image_of_mem _ ht, ⟨hm.1, hm.2.2, hm.2.1⟩⟩, ?_⟩
      rintro u ⟨hu1, hu2⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hu1
      rw [hu v ⟨hv, ⟨hu2.1, hu2.2.2, hu2.2.1⟩⟩]
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    have o := h.ok u hu
    have bx := (h.tiling.inBox u hu).hx
    match i with
    | 0 =>
      simp only [gen, refl, bx, ite_true, Ok, okv] at o ⊢
      omega
    | 1 => exact ⟨o.2.1, o.1, o.2.2⟩
    | (_ + 2) => exact ⟨o.1, o.2.2, o.2.1⟩
  · intro p hp
    obtain ⟨t, ht, hd⟩ := h.nd p hp
    exact ⟨gen n i t, mem_image_of_mem _ ht, by rwa [gen_s]⟩

theorem card_image_gen (n i : ℕ) (S : Finset Tile) : (S.image (gen n i)).card = S.card :=
  card_image_of_injective _ fun t u h => by
    have := congrArg (gen n i) h; rwa [gen_gen, gen_gen] at this

/-- The lemma `Claim F`: a cutting that contains `F` has at least `UB` cubes. -/
def Claim (n UB : ℕ) (ps : List ℕ) (F : List Tile) : Prop :=
  ∀ S, Good n ps S → (∀ t ∈ F, t ∈ S) → UB ≤ S.card

theorem Claim.sym {UB : ℕ} {F : List Tile} (h : Claim n UB ps F) (g : List ℕ) :
    ∀ S, Good n ps S → (∀ t ∈ F, act n g t ∈ S) → UB ≤ S.card := by
  induction g with
  | nil => exact fun S hS hF => h S hS hF
  | cons i g ih =>
    intro S hS hF
    rw [← card_image_gen n i S]
    refine ih _ (hS.image i) fun t ht => ?_
    have := hF t ht
    rw [← gen_gen n i (act n g t)]
    exact mem_image_of_mem _ this

/-! ## Standard position: reflect towards the nearer wall, then sort the coordinates -/

def flip1 (n : ℕ) (t : Tile) : Tile := if Nat.blt (n - t.s - t.x) t.x then refl n t else t
def rot (t : Tile) : Tile := ⟨t.s, t.y, t.z, t.x⟩
def ord1 (t : Tile) : Tile := if Nat.blt t.y t.x then swap1 t else t
def ord2 (t : Tile) : Tile := if Nat.blt t.z t.y then swap2 t else t

def canon (n : ℕ) (t : Tile) : Tile :=
  ord1 (ord2 (ord1 (rot (flip1 n (rot (flip1 n (rot (flip1 n t))))))))

/-- `t` is obtained from `u` by a symmetry. -/
def Rel (n : ℕ) (u t : Tile) : Prop := ∃ g, act n g u = t

theorem Rel.refl (n : ℕ) (t : Tile) : Rel n t t := ⟨[], rfl⟩

theorem Rel.trans {n : ℕ} {a b c : Tile} : Rel n a b → Rel n b c → Rel n a c := by
  rintro ⟨g, rfl⟩ ⟨h, rfl⟩
  exact ⟨h ++ g, by simp [act, List.foldr_append]⟩

theorem Rel.gen (n i : ℕ) (t : Tile) : Rel n (gen n i t) t := ⟨[i], gen_gen n i t⟩

theorem rel_flip1 (n : ℕ) (t : Tile) : Rel n (flip1 n t) t := by
  unfold flip1; split_ifs
  exacts [Rel.gen n 0 t, Rel.refl n t]

theorem rel_ord1 (n : ℕ) (t : Tile) : Rel n (ord1 t) t := by
  unfold ord1; split_ifs
  exacts [Rel.gen n 1 t, Rel.refl n t]

theorem rel_ord2 (n : ℕ) (t : Tile) : Rel n (ord2 t) t := by
  unfold ord2; split_ifs
  exacts [Rel.gen n 2 t, Rel.refl n t]

theorem rel_rot (n : ℕ) (t : Tile) : Rel n (rot t) t :=
  (show Rel n (swap2 (swap1 t)) (swap1 t) from Rel.gen n 2 _).trans (Rel.gen n 1 t)

theorem rel_canon (n : ℕ) (t : Tile) : Rel n (canon n t) t :=
  (rel_ord1 n _).trans <| (rel_ord2 n _).trans <| (rel_ord1 n _).trans <|
  (rel_rot n _).trans <| (rel_flip1 n _).trans <| (rel_rot n _).trans <| (rel_flip1 n _).trans <|
  (rel_rot n _).trans (rel_flip1 n t)

/-! ## The checker -/

/-! ### Packing the weights into one large integer

The weight of cell number `i` is digit number `i` of the integer `X` in base `2^b`. As long as no carries occur, shifting and
adding computes the total weight for all positions at once. -/

/-- Digit number `i` of `X` in base `2^b`. -/
def dig (b X i : ℕ) : ℕ := Nat.shiftRight X (b * i) % 2 ^ b

/-- Replace each digit by the sum of `s` digits that start there and are `st` apart. -/
def win (b st : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, X => X + win b st s (Nat.shiftRight X (b * st))

theorem dig_shift (b X k i : ℕ) : dig b (Nat.shiftRight X (b * k)) i = dig b X (i + k) := by
  unfold dig
  have e : ∀ X m, Nat.shiftRight X m = X / 2 ^ m := fun X m => Nat.shiftRight_eq_div_pow X m
  rw [e, e, e, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add, Nat.add_comm]

theorem dig_zero (b X : ℕ) : dig b X 0 = X % 2 ^ b := by unfold dig; rfl

theorem dig_succ (b X i : ℕ) : dig b X (i + 1) = dig b (X / 2 ^ b) i := by
  rw [← dig_shift b X 1 i, Nat.mul_one]
  congr 1; exact Nat.shiftRight_eq_div_pow X b

theorem dig_add (b : ℕ) (i : ℕ) : ∀ X Y, (∀ j, dig b X j + dig b Y j < 2 ^ b) →
    dig b (X + Y) i = dig b X i + dig b Y i := by
  induction i with
  | zero =>
    intro X Y h
    have := h 0
    rw [dig_zero, dig_zero] at this
    rw [dig_zero, dig_zero, dig_zero, Nat.add_mod_of_add_mod_lt this]
  | succ i ih =>
    intro X Y h
    have h0 := h 0
    rw [dig_zero, dig_zero] at h0
    rw [dig_succ, dig_succ, dig_succ]
    have : (X + Y) / 2 ^ b = X / 2 ^ b + Y / 2 ^ b := by
      rw [Nat.add_div (by positivity), ite_eq_right (by omega), Nat.add_zero]
    rw [this]
    refine ih _ _ fun j => ?_
    rw [← dig_succ, ← dig_succ]; exact h (j + 1)

theorem dig_win (b st A : ℕ) : ∀ (s X : ℕ), (∀ j, dig b X j ≤ A) → s * A < 2 ^ b → ∀ i,
    dig b (win b st s X) i = ∑ k ∈ range s, dig b X (i + k * st)
  | 0, X, _, _, i => by
    simp [win, dig]
  | s + 1, X, h, hA, i => by
    have h' : ∀ j, dig b (Nat.shiftRight X (b * st)) j ≤ A := fun j => by rw [dig_shift]; exact h _
    have hA' : s * A < 2 ^ b := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ s)) hA
    have ih := dig_win b st A s _ h' hA'
    rw [win, dig_add, ih, sum_range_succ', Nat.zero_mul, Nat.add_zero, Nat.add_comm]
    · congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [dig_shift]; congr 1; ring
    · intro j
      rw [ih]
      have h1 := h j
      have h2 : ∑ k ∈ range s, dig b (Nat.shiftRight X (b * st)) (j + k * st) ≤ s * A := by
        refine (sum_le_card_nsmul _ _ A fun k _ => h' _).trans ?_
        simp
      have : (s + 1) * A = s * A + A := by ring
      omega

/-- Every digit is small (below `2^b` even after multiplying by `n^3`), and all digits from `k` on are 0. -/
def small (b m : ℕ) : ℕ → ℕ → Bool
  | 0, X => Nat.beq X 0
  | k + 1, X => Nat.blt (m * (X % 2 ^ b)) (2 ^ b) && small b m k (Nat.shiftRight X b)

theorem small_spec (b m : ℕ) : ∀ k X, small b m k X = true → ∀ i, m * dig b X i < 2 ^ b
  | 0, X, h, i => by
    simp only [small, Nat.beq_eq] at h
    simp [h, dig]
  | k + 1, X, h, i => by
    simp only [small, Bool.and_eq_true, Nat.blt_eq] at h
    match i with
    | 0 => rw [dig_zero]; exact h.1
    | i + 1 =>
      have := small_spec b m k _ h.2 i
      rw [dig_succ, ← show Nat.shiftRight X b = X / 2 ^ b from Nat.shiftRight_eq_div_pow X b]; exact this

/-- The total weights of the cubes of side `s` at all positions, packed into one integer. -/
def win3 (n b W s : ℕ) : ℕ := win b 1 s (win b n s (win b (n * n) s W))

/-- The weight of the cell `(a,b,c)`. -/
def wt (n b W : ℕ) (x y z : ℕ) : ℕ := dig b W ((x * n + y) * n + z)

theorem win3_spec {n b W : ℕ} (hn : 0 < n) (h : ∀ i, n ^ 3 * dig b W i < 2 ^ b) (t : Tile) (hs : t.s ≤ n) :
    dig b (win3 n b W t.s) ((t.x * n + t.y) * n + t.z) = t.sum (wt n b W) := by
  obtain ⟨s, x, y, z⟩ := t
  simp only at hs ⊢
  set A := (2 ^ b - 1) / n ^ 3 with hA
  have hn3 : 0 < n ^ 3 := by positivity
  have hAn : n ^ 3 * A < 2 ^ b := by
    have h1 := Nat.mul_div_le (2 ^ b - 1) (n ^ 3)
    have h2 : 0 < 2 ^ b := by positivity
    rw [← hA] at h1; omega
  have hd : ∀ i, dig b W i ≤ A := fun i => by
    rw [hA, Nat.le_div_iff_mul_le hn3, Nat.mul_comm]; have := h i; omega
  have hs3 : s * (s * (s * A)) < 2 ^ b := by
    have h1 : s ^ 3 * A ≤ n ^ 3 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 3)
    have h2 : s * (s * (s * A)) = s ^ 3 * A := by ring
    omega
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp [win3, win, dig, Tile.sum]
  have hle : ∀ m, m ≤ s * m := fun m => Nat.le_mul_of_pos_left m hs0
  have b1 : s * A < 2 ^ b := by have := hle (s * A); have := hle (s * (s * A)); omega
  have b2 : s * (s * A) < 2 ^ b := by have := hle (s * (s * A)); omega
  have e1 := dig_win b (n * n) A s W hd b1
  have d1 : ∀ i, dig b (win b (n * n) s W) i ≤ s * A := fun i => by
    rw [e1]; refine (sum_le_card_nsmul _ _ A fun k _ => hd _).trans ?_; simp
  have e2 := dig_win b n (s * A) s _ d1 b2
  have d2 : ∀ i, dig b (win b n s (win b (n * n) s W)) i ≤ s * (s * A) := fun i => by
    rw [e2]; refine (sum_le_card_nsmul _ _ (s * A) fun k _ => d1 _).trans ?_; simp
  have e3 := dig_win b 1 (s * (s * A)) s _ d2 hs3
  unfold win3 Tile.sum wt
  rw [e3]
  simp only [e2, e1, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [sum_comm]
  conv_lhs => enter [2, j]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  congr 1; ring

/-- Extra weight from the eight-cube lemma: a cube of side `s` gets `m * (s^3 - [p ∤ s])` for each `p`. -/
def extra : List ℕ → List ℕ → ℕ → ℕ
  | p :: ps, m :: ms, s => m * (if Nat.beq (s % p) 0 then s ^ 3 else s ^ 3 - 1) + extra ps ms s
  | _, _, _ => 0

/-- Upper bound for the total extra weight. -/
def extraTot (n : ℕ) : List ℕ → List ℕ → ℕ
  | _ :: ps, m :: ms => m * (n ^ 3 - 8) + extraTot n ps ms
  | _, _ => 0

structure Step where
  F : List Tile
  D : ℕ
  M : ℕ
  mu : List ℕ
  /-- number of bits per cell in the weight table -/
  b : ℕ
  W : ℕ
  /-- cubes that are excluded by a lemma with several cubes: `(t, number of the lemma, symmetry)` -/
  hints : List (Tile × ℕ × List ℕ)

def cost (st : Step) (s : ℕ) : ℕ := st.D * (s ^ 3 - 1) + st.M * s ^ 3
/-- `X` is the packed table for the side `t.s`. -/
def score (n : ℕ) (ps : List ℕ) (st : Step) (X : ℕ) (t : Tile) : ℕ :=
  dig st.b X ((t.x * n + t.y) * n + t.z) + extra ps st.mu t.s

def teq (t u : Tile) : Bool := Nat.beq t.s u.s && (Nat.beq t.x u.x && (Nat.beq t.y u.y && Nat.beq t.z u.z))

theorem teq_iff {t u : Tile} (h : teq t u = true) : t = u := by
  obtain ⟨a, b, c, d⟩ := t; obtain ⟨a', b', c', d'⟩ := u
  simp only [teq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

/-- Two cubes have a common cell. -/
def meet (t u : Tile) : Bool :=
  Nat.blt t.x (u.x + u.s) && (Nat.blt u.x (t.x + t.s) && (Nat.blt t.y (u.y + u.s) && (Nat.blt u.y (t.y + t.s) &&
    (Nat.blt t.z (u.z + u.s) && Nat.blt u.z (t.z + t.s)))))

def okb (n s v : ℕ) : Bool := Nat.beq s 1 || (Nat.beq (s + 1) n || !(Nat.beq v 1 || Nat.beq (v + s + 1) n))

/-- The admissible coordinates for a cube of side `s`. -/
def poss (n s : ℕ) : List ℕ := (List.range (n - s + 1)).filter (okb n s)

/-- Check `f` for all admissible cubes. -/
def allS (n s : ℕ) (f : Tile → Bool) : Bool :=
  (poss n s).all fun x => (poss n s).all fun y => (poss n s).all fun z => f ⟨s, x, y, z⟩

def allT (n : ℕ) (X : ℕ → ℕ) (f : ℕ → Tile → Bool) : Bool :=
  (List.range (n - 1)).all fun k => allS n (k + 1) (f (X (k + 1)))

/-- Exclude `t` by an earlier lemma with several cubes. -/
def hintOk (n : ℕ) (F : List Tile) (mult : List (List Tile)) (t : Tile) (h : Tile × ℕ × List ℕ) : Bool :=
  teq t h.1 && match mult[h.2.1]? with
    | some G => G.all fun u => (t :: F).any (teq (act n h.2.2 u))
    | none => false

def tileOk (n : ℕ) (ps : List ℕ) (st : Step) (sg : List Tile) (mult : List (List Tile)) (X : ℕ) (t : Tile) : Bool :=
  Nat.ble (cost st t.s) (score n ps st X t) || (st.F.any (meet t) ||
    (sg.any (teq (canon n t)) || st.hints.any (hintOk n st.F mult t)))

def pairOk : List Tile → Bool
  | [] => true
  | t :: F => (F.all fun u => !(teq t u)) && pairOk F

def lsum (f : Tile → ℕ) : List Tile → ℕ
  | [] => 0
  | t :: F => f t + lsum f F

def stepOk (n UB : ℕ) (ps : List ℕ) (st : Step) (sg : List Tile) (mult : List (List Tile)) : Bool :=
  (small st.b (n ^ 3) (n ^ 3) st.W && (pairOk st.F && st.F.all fun t => Nat.ble t.s n)) &&
    (Nat.blt (dig st.b (win3 n st.b st.W n) 0 + extraTot n ps st.mu + lsum (fun t => cost st t.s) st.F)
        (st.D * (n ^ 3 - UB + 1) + st.M * n ^ 3 + lsum (fun t => score n ps st (win3 n st.b st.W t.s) t) st.F) &&
      allT n (win3 n st.b st.W) (tileOk n ps st sg mult))

/-! ## Correctness -/

theorem okb_iff {n s v : ℕ} : okb n s v = true ↔ okv n s v := by
  simp only [okb, okv, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Nat.beq_eq]
  constructor
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨fun h => by simp [h] at h1, fun h => by simp [h] at h2⟩)
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h),
        Bool.eq_false_iff.2 fun h => h2 (Nat.eq_of_beq_eq_true h)⟩)

theorem allT_spec {X : ℕ → ℕ} {f : ℕ → Tile → Bool} (h : allT n X f = true) {t : Tile} (hb : InBox n t)
    (ho : Ok n t) : f (X t.s) t = true := by
  obtain ⟨s, x, y, z⟩ := t
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  simp only at h1 h2 h3 h4 h5
  have mem : ∀ v, v + s ≤ n → okv n s v → v ∈ poss n s := fun v hv hk => by
    simp only [poss, List.mem_filter, List.mem_range, okb_iff]; exact ⟨by omega, hk⟩
  simp only [allT, allS, List.all_eq_true] at h
  have := h (s - 1) (List.mem_range.2 (by omega))
  rw [Nat.sub_add_cancel h1] at this
  exact this x (mem x h3 ho.1) y (mem y h4 ho.2.1) z (mem z h5 ho.2.2)

theorem meet_spec {t u : Tile} (h : meet t u = true) (hs : t.Apart u) : False := by
  simp only [meet, Bool.and_eq_true, Nat.blt_eq] at h
  unfold Apart at hs; omega

theorem extra_sum (hS : IsTiling n S) (ps ms : List ℕ) (hp : ∀ p ∈ ps, p ∣ n)
    (hnd : ∀ p ∈ ps, ∃ t ∈ S, ¬ p ∣ t.s) : ∑ t ∈ S, extra ps ms t.s ≤ extraTot n ps ms := by
  induction ps generalizing ms with
  | nil => simp [extra, extraTot]
  | cons p ps ih =>
    match ms with
    | [] => simp [extra, extraTot]
    | m :: ms =>
      simp only [extra, extraTot, sum_add_distrib, ← mul_sum]
      refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_)
        (ih ms (fun q hq => hp q (List.mem_cons_of_mem _ hq)) (fun q hq => hnd q (List.mem_cons_of_mem _ hq)))
      have h8 := hS.eight (hp p List.mem_cons_self) (hnd p List.mem_cons_self)
      have hv := hS.volume
      have e : ∑ t ∈ S, (if Nat.beq (t.s % p) 0 then t.s ^ 3 else t.s ^ 3 - 1) +
          (S.filter fun t => ¬ p ∣ t.s).card = ∑ t ∈ S, t.s ^ 3 := by
        rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun t ht => ?_
        have h1 : 1 ≤ t.s ^ 3 := Nat.one_le_pow _ _ (hS.inBox t ht).pos
        by_cases hd : p ∣ t.s
        · have : Nat.beq (t.s % p) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd
          simp [this, hd]
        · have : ¬ Nat.beq (t.s % p) 0 = true := by
            rw [Nat.beq_eq]; exact fun h => hd (Nat.dvd_of_mod_eq_zero h)
          simp only [this, hd, not_false_eq_true, ite_true]
          simp; omega
      omega

theorem lsum_eq {f : Tile → ℕ} : ∀ {F : List Tile}, pairOk F = true → lsum f F = ∑ t ∈ F.toFinset, f t
  | [], _ => rfl
  | t :: F, h => by
    simp only [pairOk, Bool.and_eq_true, List.all_eq_true] at h
    have hn : t ∉ F.toFinset := by
      intro hm
      have := h.1 t (List.mem_toFinset.1 hm)
      simp [teq] at this
    rw [lsum, List.toFinset_cons, sum_insert hn, lsum_eq h.2]

/-- **The weight argument.** If a lemma passes the check, it is true. -/
theorem stepOk_sound {UB : ℕ} {st : Step} {sg : List Tile} {mult : List (List Tile)} (hn : 0 < n)
    (hUB : UB ≤ n ^ 3) (hp : ∀ p ∈ ps, p ∣ n) (h : stepOk n UB ps st sg mult = true)
    (hsg : ∀ t ∈ sg, Claim n UB ps [t]) (hmu : ∀ F ∈ mult, Claim n UB ps F) : Claim n UB ps st.F := by
  classical
  intro S hS hF
  simp only [stepOk, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hsm, hpair, hFn⟩, htot, hall⟩ := h
  by_contra hlt
  have hdig := small_spec _ _ _ _ hsm
  set sc : Tile → ℕ := fun t => score n ps st (win3 n st.b st.W t.s) t with hsc
  -- every cube not in F covers enough weight
  have good : ∀ t ∈ S \ st.F.toFinset, cost st t.s ≤ sc t := by
    intro t ht
    obtain ⟨htS, htF⟩ := mem_sdiff.1 ht
    have := allT_spec hall (hS.tiling.inBox t htS) (hS.ok t htS)
    simp only [tileOk, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true] at this
    rcases this with h1 | ⟨u, hu, h1⟩ | ⟨u, hu, h1⟩ | ⟨q, hq, h1⟩
    · exact h1
    · refine (meet_spec h1 (hS.tiling.sep htS (hF u hu) ?_)).elim
      rintro rfl; exact htF (List.mem_toFinset.2 hu)
    · obtain ⟨g, hg⟩ := rel_canon n t
      refine absurd ((hsg u hu).sym g S hS ?_) hlt
      intro v hv
      rw [List.mem_singleton.1 hv, ← teq_iff h1, hg]; exact htS
    · exfalso
      simp only [hintOk, Bool.and_eq_true] at h1
      obtain ⟨-, h2⟩ := h1
      split at h2
      · rename_i G hG
        refine hlt ((hmu G (List.mem_of_getElem? hG)).sym q.2.2 S hS ?_)
        intro v hv
        have h3 := (List.all_eq_true.1 h2) v hv
        obtain ⟨w, hw, h4⟩ := List.any_eq_true.1 h3
        rw [teq_iff h4]
        rcases List.mem_cons.1 hw with rfl | hw
        · exact htS
        · exact hF w hw
      · exact absurd h2 (by simp)
  have hFS : st.F.toFinset ⊆ S := fun t ht => hF t (List.mem_toFinset.1 ht)
  -- total weight
  have e1 : ∑ t ∈ S, sc t ≤ dig st.b (win3 n st.b st.W n) 0 + extraTot n ps st.mu := by
    simp only [hsc, score]
    rw [sum_add_distrib]
    refine Nat.add_le_add (le_of_eq ?_) (extra_sum hS.tiling ps st.mu hp hS.nd)
    have h0 := win3_spec hn hdig ⟨n, 0, 0, 0⟩ le_rfl
    simp only [Nat.zero_mul, Nat.add_zero] at h0
    rw [h0, Tile.sum]
    simp only [Nat.zero_add, ← range_eq_Ico]
    rw [hS.tiling.sum_eq]
    exact sum_congr rfl fun t ht => win3_spec hn hdig t (hS.tiling.inBox t ht).lt.le
  -- total cost
  have e2 : ∑ t ∈ S, cost st t.s + st.D * S.card = st.D * n ^ 3 + st.M * n ^ 3 := by
    unfold cost
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hS.tiling.volume]
    have : ∑ t ∈ S, (t.s ^ 3 - 1) + S.card = n ^ 3 := by
      rw [← hS.tiling.volume, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun t ht => Nat.sub_add_cancel (Nat.one_le_pow _ _ (hS.tiling.inBox t ht).pos)
    rw [← this]; ring
  have e3 := sum_sdiff (f := fun t => cost st t.s) hFS
  have e4 := sum_sdiff (f := sc) hFS
  have e5 := sum_le_sum good
  rw [lsum_eq hpair, lsum_eq hpair] at htot
  have e6 : st.D * (n ^ 3 - UB + 1) + st.D * S.card ≤ st.D * n ^ 3 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Once the last lemma (with empty `F`) is reached, we have a lower bound for all cuttings. -/
theorem lower_of_claim {UB : ℕ} (hn : 2 ≤ n) 
    (hp : ∀ p ∈ ps, 2 ≤ p) (h : Claim n UB ps []) (hS : IsTiling n S)
    (hnd : ∀ p ∈ ps, ∃ t ∈ S, ¬ p ∣ t.s) : UB ≤ S.card := by
  obtain ⟨S', h1, h2, h3, h4⟩ := hS.normalize hn
  rw [← h3]
  exact h S' ⟨h1, h2, fun p hq => h4 p (hp p hq) (hnd p hq)⟩ (by simp)

end CubeCut
