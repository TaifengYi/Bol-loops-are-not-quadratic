module

public import Std
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic

/-!
# Table distances for Bol and Moufang loops

Drápal asked for a positive quadratic isomorphism threshold in each class. The Bol
minimum distance is linear along the powers of two exhibited below. Moufang loops
have a uniform threshold of 1/28. The table distance counts ordered discrepancies
on a shared labeled finite carrier. The isomorphism may permute those labels.
-/

@[expose] public section
namespace BolDistance

/-- A loop has a two-sided identity and each left or right division problem has a unique solution. -/
def IsLoop {α : Type} (op : α → α → α) : Prop :=
  (∃ e, (∀ x, op e x = x) ∧ (∀ x, op x e = x)) ∧
  (∀ x z, ∃ y, op x y = z ∧ ∀ t, op x t = z → t = y) ∧
  (∀ y z, ∃ x, op x y = z ∧ ∀ t, op t y = z → t = x)

/-- A left Bol loop satisfies x (y (x z)) = (x (y x)) z. -/
def IsLeftBol {α : Type} (op : α → α → α) : Prop :=
  IsLoop op ∧ ∀ x y z, op x (op y (op x z)) = op (op x (op y x)) z

/-- A right Bol loop satisfies ((z x) y) x = z ((x y) x). -/
def IsRightBol {α : Type} (op : α → α → α) : Prop :=
  IsLoop op ∧ ∀ x y z, op (op (op z x) y) x = op z (op (op x y) x)

/-- The multiplication associates on every ordered triple. -/
def AssociativeOp {α : Type} (op : α → α → α) : Prop :=
  ∀ x y z, op (op x y) z = op x (op y z)

/-- A flexible multiplication satisfies (xy)x = x(yx) for every x and y. -/
def FlexibleOp {α : Type} (op : α → α → α) : Prop :=
  ∀ x y, op (op x y) x = op x (op y x)

/-- An isomorphism is a bijection of the carrier preserving multiplication. -/
def Isomorphic {α : Type} (f g : α → α → α) : Prop :=
  ∃ φ : α → α, (∀ x y, φ x = φ y → x = y) ∧ (∀ y, ∃ x, φ x = y) ∧
    ∀ x y, φ (f x y) = g (φ x) (φ y)

/-- A finite carrier is listed exactly once, in any order. -/
def IsEnumeration {α : Type} (xs : List α) : Prop :=
  xs.Nodup ∧ ∀ a, a ∈ xs

/-- Number of ordered pairs in the listed square at which the two products disagree. -/
def tableDistance {α : Type} [DecidableEq α] (xs : List α) (f g : α → α → α) : Nat :=
  (xs.map fun x => xs.countP (fun y => decide (f x y ≠ g x y))).foldr Nat.add 0

/-- Two nonisomorphic operations in the given class on one enumerated type of order n,
whose multiplication tables differ in exactly n ordered cells. -/
def ExactPair (C : {A : Type} → (A → A → A) → Prop) (n : ℕ) : Prop :=
  ∃ (A : Type) (eqA : DecidableEq A) (xs : List A) (f g : A → A → A),
    IsEnumeration xs ∧ xs.length = n ∧ C f ∧ C g ∧ ¬ Isomorphic f g ∧
      @tableDistance A eqA xs f g = n

/-- Drápal's quadraticity condition. One positive real constant works for all finite
carriers and all pairs of operations in the class, with strict table-distance bound. -/
def Quadratic (C : {A : Type} → (A → A → A) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (A : Type) (eqA : DecidableEq A) (xs : List A) (f g : A → A → A),
    IsEnumeration xs → C f → C g →
      ((@tableDistance A eqA xs f g : ℕ) : ℝ) < c * (xs.length : ℝ) ^ 2 → Isomorphic f g

/-- At each order 2^(m+1), m ≥ 2, some nonisomorphic left Bol loops differ in exactly
as many table entries as there are elements. -/
theorem leftBol_exact_distance (m : ℕ) (hm : 2 ≤ m) :
    ExactPair (@IsLeftBol) (2 ^ (m + 1)) := by
  sorry

/-- From order 16 on, both members of the left Bol pair can be nonassociative. -/
theorem proper_leftBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsLeftBol f ∧ ¬ AssociativeOp f) (2 ^ (m + 1)) := by
  sorry

/-- The same exact-distance family for the right Bol identity. -/
theorem rightBol_exact_distance (m : ℕ) (hm : 2 ≤ m) :
    ExactPair (@IsRightBol) (2 ^ (m + 1)) := by
  sorry

/-- At each such order from 16 on, both right Bol loops can be nonassociative. -/
theorem proper_rightBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsRightBol f ∧ ¬ AssociativeOp f) (2 ^ (m + 1)) := by
  sorry

/-- No positive real quadraticity constant works for left Bol loops, even when both
multiplications are required to be nonassociative. -/
theorem leftBol_not_quadratic :
    ¬ Quadratic (@IsLeftBol) ∧ ¬ Quadratic (fun f => IsLeftBol f ∧ ¬ AssociativeOp f) := by
  sorry

/-- No positive real quadraticity constant works for right Bol loops, even when both
multiplications are required to be nonassociative. -/
theorem rightBol_not_quadratic :
    ¬ Quadratic (@IsRightBol) ∧ ¬ Quadratic (fun f => IsRightBol f ∧ ¬ AssociativeOp f) := by
  sorry

/-- Distinct left Bol multiplications on one finite carrier differ in at least its order. -/
theorem leftBol_distance_lower_bound {A : Type} [DecidableEq A] (xs : List A)
    (f g : A → A → A) (enum : IsEnumeration xs) (hf : IsLeftBol f) (hg : IsLeftBol g)
    (hne : f ≠ g) : xs.length ≤ tableDistance xs f g := by
  sorry

/-- The same lower bound for distinct right Bol multiplications. -/
theorem rightBol_distance_lower_bound {A : Type} [DecidableEq A] (xs : List A)
    (f g : A → A → A) (enum : IsEnumeration xs) (hf : IsRightBol f) (hg : IsRightBol g)
    (hne : f ≠ g) : xs.length ≤ tableDistance xs f g := by
  sorry

end BolDistance

namespace MoufangDistance

/-- A loop has an identity and bijective left and right translations.
The last field is the middle Moufang identity (xy)(zx) = (x(yz))x. -/
structure IsMoufang {A : Type} (f : A → A → A) : Prop where
  identity : ∃ e, ∀ a, f e a = a ∧ f a e = a
  left_bij : ∀ a, Function.Bijective (f a)
  right_bij : ∀ a, Function.Bijective (fun x => f x a)
  moufang : ∀ x y z, f (f x y) (f z x) = f (f x (f y z)) x

/-- Count ordered pairs of labels on which the operations differ. -/
def tableDistance {A : Type} [Fintype A] [DecidableEq A] (f g : A → A → A) : ℕ :=
  ∑ x, (Finset.univ.filter (fun y => f x y ≠ g x y)).card

/-- Let f and g be Moufang multiplications on one finite set. If their table distance d
satisfies 28d < n² at order n, some bijection preserves multiplication. -/
theorem moufang_isomorphic_of_close_tables {A : Type} [Fintype A] [DecidableEq A]
    (f g : A → A → A) (hf : IsMoufang f) (hg : IsMoufang g)
    (small : 28 * tableDistance f g < Fintype.card A ^ 2) :
    ∃ φ : A ≃ A, ∀ x y, φ (f x y) = g (φ x) (φ y) := by sorry

/-- Drápal's quadraticity condition holds for all finite Moufang loops, with a
single positive real constant independent of the size of the underlying set. -/
theorem moufang_quadratic : BolDistance.Quadratic (@IsMoufang) := by sorry

end MoufangDistance

namespace BolDistance

/-- For each m ≥ 3, both members of the sharp left Bol pair can fail flexibility
and the Moufang loop axioms. -/
theorem inflexible_leftBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsLeftBol f ∧ ¬ FlexibleOp f ∧ ¬ MoufangDistance.IsMoufang f)
      (2 ^ (m + 1)) := by sorry

/-- For each m ≥ 3, both members of the sharp right Bol pair can fail flexibility
and the Moufang loop axioms. -/
theorem inflexible_rightBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsRightBol f ∧ ¬ FlexibleOp f ∧ ¬ MoufangDistance.IsMoufang f)
      (2 ^ (m + 1)) := by sorry

end BolDistance
