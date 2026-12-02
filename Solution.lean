module

public import Counting
public import Sharp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
namespace BolDistance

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

private theorem rightBol_opposite {A : Type} {f : A → A → A} (hf : IsLeftBol f) :
    IsRightBol (fun x y => f y x) := by
  obtain ⟨⟨⟨e, hel, her⟩, hl, hr⟩, bol⟩ := hf
  exact ⟨⟨⟨e, her, hel⟩, hr, hl⟩, bol⟩

private theorem nonassoc_opposite {A : Type} {f : A → A → A} (hf : ¬ AssociativeOp f) :
    ¬ AssociativeOp (fun x y => f y x) :=
  fun h => hf (fun x y z => (h z y x).symm)

private theorem transpose_pair {C D : {A : Type} → (A → A → A) → Prop} {n : ℕ}
    (dual : ∀ {A : Type} (f : A → A → A), C f → D (fun x y => f y x))
    (pair : ExactPair (@C) n) : ExactPair (@D) n := by
  obtain ⟨A, inst, xs, f, g, enum, sz, hf, hg, noniso, dist⟩ := pair
  let _ : DecidableEq A := inst
  refine ⟨A, inst, xs, (fun x y => f y x), (fun x y => g y x), enum, sz,
    dual f hf, dual g hg, ?_, (tableDistance_transpose xs f g).trans dist⟩
  rintro ⟨φ, inj, surj, hom⟩
  exact noniso ⟨φ, inj, surj, fun x y => hom y x⟩

private theorem not_quadratic_of_exact {C : {A : Type} → (A → A → A) → Prop}
    (pairs : ∀ m : ℕ, 3 ≤ m → ExactPair (@C) (2 ^ (m + 1))) : ¬ Quadratic (@C) := by
  rintro ⟨c, hc, threshold⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let N : ℕ := 2 ^ (k + 3 + 1)
  have hkN : k < N := Nat.lt_trans (by omega : k < k + 3 + 1) Nat.lt_two_pow_self
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkN)
  have hNc : 1 < (N : ℝ) * c := (div_lt_iff₀ hc).mp (hk.trans (Nat.cast_lt.mpr hkN))
  have close : (N : ℝ) < c * (N : ℝ) ^ 2 := calc
    (N : ℝ) = 1 * (N : ℝ) := (one_mul _).symm
    _ < ((N : ℝ) * c) * (N : ℝ) := mul_lt_mul_of_pos_right hNc hN
    _ = c * (N : ℝ) ^ 2 := by rw [pow_two, mul_comm (N : ℝ) c, mul_assoc]
  obtain ⟨A, inst, xs, f, g, enum, size, hf, hg, noniso, dist⟩ := pairs (k + 3) (by omega)
  exact noniso (threshold A inst xs f g enum hf hg (by rw [dist, size]; exact close))

/-- At each order 2^(m+1), m ≥ 2, some nonisomorphic left Bol loops differ in exactly
as many table entries as there are elements. -/
theorem leftBol_exact_distance (m : ℕ) (hm : 2 ≤ m) :
    ExactPair (@IsLeftBol) (2 ^ (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let j := k + 1
  exact ⟨Q j, inferInstance, loopEnum j, _, _, loopEnum_isEnumeration j, loopEnum_length j,
    base_leftBol, single_leftBol, base_single_not_isomorphic,
    (distance_zero_single j).trans (loopEnum_length j)⟩

/-- At each such order from 16 on, both left Bol loops can be nonassociative. -/
theorem proper_leftBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsLeftBol f ∧ ¬ AssociativeOp f) (2 ^ (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  let j := k + 2
  exact ⟨Q j, inferInstance, loopEnum j, _, _, loopEnum_isEnumeration j, loopEnum_length j,
    ⟨single_leftBol, single_not_associative⟩, ⟨double_leftBol, double_not_associative⟩,
    single_double_not_isomorphic, (distance_single_double (k + 1)).trans (loopEnum_length j)⟩

/-- The same exact-distance family for the right Bol identity. -/
theorem rightBol_exact_distance (m : ℕ) (hm : 2 ≤ m) :
    ExactPair (@IsRightBol) (2 ^ (m + 1)) :=
  transpose_pair (fun _ h => rightBol_opposite h) (leftBol_exact_distance m hm)

/-- At each such order from 16 on, both right Bol loops can be nonassociative. -/
theorem proper_rightBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsRightBol f ∧ ¬ AssociativeOp f) (2 ^ (m + 1)) :=
  transpose_pair (C := fun f => IsLeftBol f ∧ ¬ AssociativeOp f)
    (fun _ h => ⟨rightBol_opposite h.1, nonassoc_opposite h.2⟩) (proper_leftBol_exact_distance m hm)

/-- No positive real quadraticity constant works for left Bol loops, even when both
multiplications are required to be nonassociative. -/
theorem leftBol_not_quadratic :
    ¬ Quadratic (@IsLeftBol) ∧ ¬ Quadratic (fun f => IsLeftBol f ∧ ¬ AssociativeOp f) :=
  ⟨not_quadratic_of_exact (fun m hm => leftBol_exact_distance m (by omega)),
   not_quadratic_of_exact proper_leftBol_exact_distance⟩

/-- No positive real quadraticity constant works for right Bol loops, even when both
multiplications are required to be nonassociative. -/
theorem rightBol_not_quadratic :
    ¬ Quadratic (@IsRightBol) ∧ ¬ Quadratic (fun f => IsRightBol f ∧ ¬ AssociativeOp f) :=
  ⟨not_quadratic_of_exact (fun m hm => rightBol_exact_distance m (by omega)),
   not_quadratic_of_exact proper_rightBol_exact_distance⟩

/-- Distinct left Bol multiplications on one finite carrier differ in at least its order. -/
theorem leftBol_distance_lower_bound {A : Type} [DecidableEq A] (xs : List A)
    (f g : A → A → A) (enum : IsEnumeration xs) (hf : IsLeftBol f) (hg : IsLeftBol g)
    (hne : f ≠ g) : xs.length ≤ tableDistance xs f g :=
  sharp_left_bound xs f g enum hf hg hne

private theorem leftBol_opposite {A : Type} {f : A → A → A} (hf : IsRightBol f) :
    IsLeftBol (fun x y => f y x) := by
  obtain ⟨⟨⟨e, hel, her⟩, hl, hr⟩, bol⟩ := hf
  exact ⟨⟨⟨e, her, hel⟩, hr, hl⟩, bol⟩

/-- The same lower bound for distinct right Bol multiplications. -/
theorem rightBol_distance_lower_bound {A : Type} [DecidableEq A] (xs : List A)
    (f g : A → A → A) (enum : IsEnumeration xs) (hf : IsRightBol f) (hg : IsRightBol g)
    (hne : f ≠ g) : xs.length ≤ tableDistance xs f g := by
  rw [← tableDistance_transpose]
  apply sharp_left_bound xs _ _ enum (leftBol_opposite hf) (leftBol_opposite hg)
  exact fun h => hne (funext fun x => funext fun y => congrFun (congrFun h y) x)

end BolDistance
