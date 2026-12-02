import Std

namespace Halin

/- Four leaf colors, with the last two requiring distance three. -/
inductive Color | ordinaryA | ordinaryB | specialX | specialY deriving DecidableEq
abbrev Pair := Color × Color
def far (a b : Color) : Prop := a ≠ b ∨ a = .ordinaryA ∨ a = .ordinaryB

def scan (s : Pair) : List Color → Prop
  | [] => True
  | c :: w => s.2 ≠ c ∧ far s.1 c ∧ scan (s.2, c) w

def ending (s : Pair) : List Color → Pair
  | [] => s
  | c :: w => ending (s.2, c) w

def legal : List Color → Prop
  | [] | [_] => True
  | a :: b :: w => a ≠ b ∧ scan (a,b) w

def seam (s t : Pair) : Prop :=
  s.2 ≠ t.1 ∧ far s.1 t.1 ∧ far s.2 t.2

theorem scan_append (s : Pair) (u v : List Color) :
    scan s (u ++ v) ↔ scan s u ∧ scan (ending s u) v := by
  induction u generalizing s with
  | nil => simp [scan, ending]
  | cons c u ih => simp [scan, ending, ih, and_assoc]

/-- Joining two words each of length at least two has just three cross tests. -/
theorem glue (a b c d : Color) (u v : List Color) :
    legal ((a :: b :: u) ++ (c :: d :: v)) ↔
      legal (a :: b :: u) ∧ seam (ending (a,b) u) (c,d) ∧ legal (c :: d :: v) := by
  simp [legal, scan_append, scan, seam, and_assoc, and_left_comm]

/-- Appending the first two letters checks every window straddling the cut. -/
theorem cyclic_seam (a b : Color) (u : List Color) :
    legal ((a :: b :: u) ++ [a,b]) ↔
      legal (a :: b :: u) ∧ seam (ending (a,b) u) (a,b) := by
  simp [legal, scan_append, scan, seam, and_assoc, and_comm, and_left_comm]

theorem ending_distinct (s : Pair) (w : List Color) :
    s.1 ≠ s.2 → scan s w → (ending s w).1 ≠ (ending s w).2 := by
  induction w generalizing s with
  | nil => exact fun h _ => h
  | cons v w ih =>
    intro _ h
    exact ih (s.2,v) h.1 h.2.2

/-- The old 12-state diagonal test and actual cyclic validity agree. -/
theorem cyclic_iff_diagonal (a b : Color) (w : List Color) :
    legal ((a :: b :: w) ++ [a,b]) ↔
      ∃ s : Pair, s.1 ≠ s.2 ∧ scan s (a :: b :: w) ∧ ending s (a :: b :: w) = s := by
  rw [cyclic_seam]
  constructor
  · rintro ⟨⟨hne, hw⟩, hseam⟩
    exact ⟨ending (a,b) w, ending_distinct (a,b) w hne hw,
      ⟨hseam.1, hseam.2.1, hne, hseam.2.2, hw⟩, rfl⟩
  · rintro ⟨s, _, hs, he⟩
    change ending (a,b) w = s at he
    subst s
    exact ⟨⟨hs.2.2.1, hs.2.2.2.2⟩, hs.1, hs.2.1, hs.2.2.2.1⟩

/- A lower-bound induction over plane branches with two or three ordered children.
   none denotes a direct leaf; some p denotes an internal child's profile. -/
inductive Branch | leaf | two (u v : Branch) | three (u v w : Branch)

section Induction
variable {P : Type} (included : P → P → Prop) (family : P → Prop)
variable (two : Option P → Option P → P) (three : Option P → Option P → Option P → P)

def Below (x y : Option P) : Prop :=
  match x,y with
  | none, none => True
  | some p, some r => included p r
  | _, _ => False

def Candidate (x : Option P) : Prop :=
  match x with
  | none => True
  | some p => family p

def eval : Branch → Option P
  | .leaf => none
  | .two a b => some (two (eval a) (eval b))
  | .three a b c => some (three (eval a) (eval b) (eval c))

theorem lift_closure
    (trans : ∀ {p q r}, included p q → included q r → included p r)
    (mon2 : ∀ {i j u v}, Below included i u → Below included j v →
      included (two i j) (two u v))
    (mon3 : ∀ {i j k u v w}, Below included i u → Below included j v →
      Below included k w → included (three i j k) (three u v w))
    (closed2 : ∀ i j, Candidate family i → Candidate family j →
      ∃ p, family p ∧ included p (two i j))
    (closed3 : ∀ i j k, Candidate family i → Candidate family j → Candidate family k →
      ∃ p, family p ∧ included p (three i j k)) (t : Branch) :
    ∃ x, Candidate family x ∧ Below included x (eval two three t) := by
  induction t with
  | leaf => exact ⟨none, trivial, trivial⟩
  | two u v ihu ihv =>
    obtain ⟨i, hi, h1⟩ := ihu
    obtain ⟨j, hj, h2⟩ := ihv
    obtain ⟨p, hp, h⟩ := closed2 i j hi hj
    exact ⟨some p, hp, trans h (mon2 h1 h2)⟩
  | three u v w ihu ihv ihw =>
    obtain ⟨i, hi, h1⟩ := ihu
    obtain ⟨j, hj, h2⟩ := ihv
    obtain ⟨k, hk, h3⟩ := ihw
    obtain ⟨p, hp, h⟩ := closed3 i j k hi hj hk
    exact ⟨some p, hp, trans h (mon3 h1 h2 h3)⟩
end Induction

/- Interval insertion for an arbitrary palette of size k. Rotate the injection
   i ↦ i; only two of three candidate rotations can be excluded by the ends. -/
private def rot (k s i : Nat) := if s+i < k then s+i else s+i-k

private theorem rot_lt {k s i : Nat} (hs : s < k) (hi : i < k) : rot k s i < k := by
  unfold rot
  split <;> omega

private theorem rot_inj {k s i j : Nat} (_hs : s < k) (hi : i < k) (hj : j < k)
    (h : rot k s i = rot k s j) : i = j := by
  unfold rot at h
  split at h <;> split at h <;> omega

private theorem rot_comm (k s i : Nat) : rot k s i = rot k i s := by
  simp [rot, Nat.add_comm]

private theorem choose_three {p q r l x y z t : Nat}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (p ≠ l ∧ x ≠ t) ∨ (q ≠ l ∧ y ≠ t) ∨ (r ≠ l ∧ z ≠ t) := by
  omega

theorem interval_extension {k m : Nat} (hk : 3 ≤ k) (hm : 0 < m) (hsize : m ≤ k)
    (left right : Nat) :
    ∃ f : Nat → Nat, (∀ i < m, f i < k) ∧
      (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ f 0 ≠ left ∧ f (m-1) ≠ right := by
  have last : m-1 < k := by omega
  have diff (i j : Nat) (hi : i < k) (hj : j < k) (hne : i ≠ j) :
      rot k i (m-1) ≠ rot k j (m-1) := by
    rw [rot_comm k i _, rot_comm k j _]
    exact fun h => hne (rot_inj last hi hj h)
  have opt := @choose_three 0 1 2 left (rot k 0 (m-1)) (rot k 1 (m-1)) (rot k 2 (m-1)) right
    (by decide) (by decide) (by decide) (diff 0 1 (by omega) (by omega) (by decide))
    (diff 0 2 (by omega) (by omega) (by decide)) (diff 1 2 (by omega) (by omega) (by decide))
  have build (s : Nat) (hs : s < k) (hleft : s ≠ left) (hright : rot k s (m-1) ≠ right) :
      ∃ f : Nat → Nat, (∀ i < m, f i < k) ∧
        (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ f 0 ≠ left ∧ f (m-1) ≠ right := by
    refine ⟨rot k s, ?_, ?_, ?_, hright⟩
    · intro i hi
      exact rot_lt hs (by omega)
    · intro i hi j hj h
      exact rot_inj hs (by omega) (by omega) h
    · simpa [rot, hs] using hleft
  rcases opt with h | h | h
  · exact build 0 (by omega) h.1 h.2
  · exact build 1 (by omega) h.1 h.2
  · exact build 2 (by omega) h.1 h.2

#print axioms glue
#print axioms cyclic_iff_diagonal
#print axioms lift_closure
#print axioms interval_extension
end Halin
