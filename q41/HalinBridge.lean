import Std

namespace HalinQ41

/- Leaves and internal vertices of the characteristic tree form disjoint types.
   No planarity axiom is necessary to classify paths of at most three edges. -/
namespace Paths
variable {L H : Type} (parent : L → H) (rim : L → L → Prop) (tree : H → H → Prop)

def edge : Sum L H → Sum L H → Prop
  | .inl x, .inl y => rim x y
  | .inl x, .inr h => parent x = h
  | .inr h, .inl x => h = parent x
  | .inr h, .inr k => tree h k

inductive Risk (x y : L) : Prop
  | rim1 (h : rim x y)
  | rim2 (a : L) (h : rim x a) (j : rim a y)
  | rim3 (a b : L) (h : rim x a) (j : rim a b) (k : rim b y)
  | siblings (h : parent x = parent y)
  | neighbors (h : tree (parent x) (parent y))
  | leftShortcut (a : L) (h : parent x = parent a) (j : rim a y)
  | rightShortcut (a : L) (h : rim x a) (j : parent a = parent y)

theorem classify {x y : L}
    (h : edge parent rim tree (.inl x) (.inl y) ∨
      (∃ a, edge parent rim tree (.inl x) a ∧ edge parent rim tree a (.inl y)) ∨
      (∃ a b, edge parent rim tree (.inl x) a ∧ edge parent rim tree a b ∧
        edge parent rim tree b (.inl y))) :
    Risk parent rim tree x y := by
  rcases h with h | ⟨a, e, f⟩ | ⟨a, b, e, f, g⟩
  · exact .rim1 h
  · cases a with
    | inl u => exact .rim2 u e f
    | inr a => exact .siblings (Eq.trans e f)
  · cases a with
    | inl u =>
      cases b with
      | inl v => exact .rim3 u v e f g
      | inr b => exact .rightShortcut u e (Eq.trans f g)
    | inr a =>
      cases b with
      | inl v => exact .leftShortcut v (Eq.trans e f) g
      | inr b =>
        change parent x = a at e
        change b = parent y at g
        subst a
        subst b
        exact .neighbors f

end Paths

theorem guard_iff (right gap left : Nat) :
    3 - min 2 right - gap ≤ min 2 left ↔
      4 ≤ min 2 right + gap + 1 + min 2 left := by omega

/- The verifier checks inclusions of relations on 48 states. This generic
   theorem lifts such finite checks to unbounded finite ordered trees. -/
namespace Certificate
variable {S : Type}
abbrev Rel (S : Type) := S → S → Prop
def Sub (a b : Rel S) := ∀ i j, a i j → b i j

inductive Below : Option (Rel S) → Option (Rel S) → Prop
  | leaf : Below none none
  | branch {a b} (h : Sub a b) : Below (some a) (some b)

def admiss (C : Rel S → Prop) : Option (Rel S) → Prop
  | none => True
  | some r => C r

inductive Pointwise (r : α → β → Prop) : List α → List β → Prop
  | nil : Pointwise r [] []
  | cons {a b xs ys} : r a b → Pointwise r xs ys → Pointwise r (a::xs) (b::ys)

inductive Plane where
  | leaf
  | two (a b : Plane)
  | three (a b c : Plane)
  | four (a b c d : Plane)

abbrev Operator (S : Type) := List (Option (Rel S)) → Rel S

def eval (op : Operator S) : Plane → Option (Rel S)
  | .leaf => none
  | .two a b => some (op [eval op a,eval op b])
  | .three a b c => some (op [eval op a,eval op b,eval op c])
  | .four a b c d => some (op [eval op a,eval op b,eval op c,eval op d])

def Certified (C : Rel S → Prop) (m : Option (Rel S)) :=
  ∃ b, admiss C b ∧ Below b m

theorem lift_tree (op : Operator S) (C : Rel S → Prop)
    (mono : ∀ l h, Pointwise Below l h → Sub (op l) (op h))
    (closed : ∀ l : List (Option (Rel S)), 2 ≤ l.length → l.length ≤ 4 →
      (∀ x ∈ l, admiss C x) → ∃ b, C b ∧ Sub b (op l))
    (t : Plane) : Certified C (eval op t) := by
  have step (l h : List (Option (Rel S))) (n : 2 ≤ l.length) (m : l.length ≤ 4)
      (good : ∀ x ∈ l, admiss C x) (pw : Pointwise Below l h) :
      Certified C (some (op h)) := by
    obtain ⟨b,hb,hs⟩ := closed l n m good
    exact ⟨some b,hb,.branch (fun i j hij => mono l h pw i j (hs i j hij))⟩
  induction t with
  | leaf => exact ⟨none,True.intro,.leaf⟩
  | two a b ia ib =>
    obtain ⟨x, hx, sx⟩ := ia
    obtain ⟨y, hy, sy⟩ := ib
    apply step [x,y] _ (by change 2 ≤ 2; decide) (by change 2 ≤ 4; decide) _ (.cons sx (.cons sy .nil))
    simpa using And.intro hx hy
  | three a b c ia ib ic =>
    obtain ⟨x,hx,sx⟩ := ia
    obtain ⟨y,hy,sy⟩ := ib
    obtain ⟨z,hz,sz⟩ := ic
    apply step [x,y,z] _ (by change 2 ≤ 3; decide) (by change 3 ≤ 4; decide) _ (.cons sx (.cons sy (.cons sz .nil)))
    simpa using And.intro hx (And.intro hy hz)
  | four a b c d ia ib ic id =>
    obtain ⟨x,hx,sx⟩ := ia
    obtain ⟨y,hy,sy⟩ := ib
    obtain ⟨z,hz,sz⟩ := ic
    obtain ⟨w,hw,sw⟩ := id
    apply step [x,y,z,w] _ (by change 2 ≤ 4; decide) (by change 4 ≤ 4; decide) _
      (.cons sx (.cons sy (.cons sz (.cons sw .nil))))
    simpa using And.intro hx (And.intro hy (And.intro hz hw))

theorem close_root {C : Rel S → Prop} {actual : Rel S} (hc : Certified C (some actual))
    (root : Rel S → Rel S) (mono : ∀ a b, Sub a b → Sub (root a) (root b))
    (checked : ∀ b, C b → ∃ s, root b s s) : ∃ s, root actual s s := by
  obtain ⟨b,hb,hs⟩ := hc
  cases hs with
  | branch incl =>
    obtain ⟨s,loop⟩ := checked _ hb
    exact ⟨s,mono _ _ incl s s loop⟩

end Certificate

#print axioms Paths.classify
#print axioms guard_iff
#print axioms Certificate.lift_tree
#print axioms Certificate.close_root
end HalinQ41
