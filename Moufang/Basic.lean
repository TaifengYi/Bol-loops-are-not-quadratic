module

public import Mathlib.InformationTheory.Hamming

@[expose] public section
namespace MoufangDistance

/-- A loop has an identity and bijective left and right translations.
The last field is the middle Moufang identity (xy)(zx) = (x(yz))x. -/
structure IsMoufang {A : Type} (f : A → A → A) : Prop where
  identity : ∃ e, ∀ a, f e a = a ∧ f a e = a
  left_bij : ∀ a, Function.Bijective (f a)
  right_bij : ∀ a, Function.Bijective (fun x => f x a)
  moufang : ∀ x y z, f (f x y) (f z x) = f (f x (f y z)) x

variable {A : Type} [Fintype A] [DecidableEq A]

def errL (f g : A → A → A) (a b : A) : ℕ := hammingDist (f a) (g b)
def errR (f g : A → A → A) (a b : A) : ℕ := hammingDist (fun x => f x a) (fun x => g x b)
def cost (f g : A → A → A) (a b : A) : ℕ := errL f g a b + errR f g a b

/-- The number of ordered pairs on the shared labeled carrier on which the products disagree. -/
def tableDistance (f g : A → A → A) : ℕ :=
  ∑ x, (Finset.univ.filter (fun y => f x y ≠ g x y)).card

end MoufangDistance
