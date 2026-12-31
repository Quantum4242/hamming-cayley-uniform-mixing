import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! Finite-fibre quadruple identity over an arbitrary commutative semiring.
No assumption of independence, eigenvalues, or time is needed. -/
noncomputable section
open scoped BigOperators
open Finset Classical
namespace RelationKernel

variable {H G R : Type*} [Fintype H] [Fintype G]
variable [DecidableEq H] [DecidableEq G]
variable [AddCommGroup H] [AddCommGroup G] [CommSemiring R]

def fiberSum (π : H →+ G) (f : H → R) (g : G) : R :=
  ∑ h : {h : H // π h = g}, f h.val

def fiberEquiv (π : H →+ G) (x : H) : π.ker ≃ {h : H // π h = π x} where
  toFun u := ⟨x + u.val, by
    rw [map_add, show π u.val = 0 from u.property, add_zero]⟩
  invFun y := ⟨y.val - x, by
    change π (y.val - x) = 0
    rw [map_sub, y.property, sub_self]⟩
  left_inv u := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

theorem kernel_translate (π : H →+ G) (f : H → R) (x : H) :
    fiberSum π f (π x) = ∑ u : π.ker, f (x+u.val) := by
  unfold fiberSum
  symm
  apply Fintype.sum_equiv (fiberEquiv π x)
  intro u
  rfl

def fiberSigmaEquiv (π : H →+ G) : (Σ g : G, {h : H // π h = g}) ≃ H where
  toFun z := z.2.val
  invFun x := ⟨π x, ⟨x,rfl⟩⟩
  left_inv z := by
    rcases z with ⟨g, ⟨x,hx⟩⟩
    subst g
    rfl
  right_inv x := rfl

theorem fiber_partition (π : H →+ G) (f : H → R) :
    ∑ g : G, fiberSum π f g = ∑ x : H, f x := by
  unfold fiberSum
  calc
    _ = ∑ z : (Σ g : G, {h : H // π h = g}), f z.2.val :=
      (Fintype.sum_sigma (fun z : (Σ g : G, {h : H // π h = g}) => f z.2.val)).symm
    _ = _ := Fintype.sum_equiv (fiberSigmaEquiv π) _ _ (fun z => rfl)

theorem fiber_weighted (π : H →+ G) (f : H → R) (w : G → R) :
    ∑ g : G, fiberSum π f g * w g = ∑ x : H, f x * w (π x) := by
  rw [← fiber_partition π (fun x => f x * w (π x))]
  apply Finset.sum_congr rfl
  intro g hg
  unfold fiberSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  change f x.val * w g = f x.val * w (π x.val)
  rw [x.property]

/-- The four points in a common fibre are uniquely described by an anchor and
three kernel differences. This proves the full two-time joint enumerator identity. -/
theorem quadruple (π : H →+ G) (a b c d : H → R) :
    (∑ g : G, fiberSum π a g * fiberSum π b g *
      fiberSum π c g * fiberSum π d g) =
    ∑ x : H, ∑ u : π.ker, ∑ v : π.ker, ∑ w : π.ker,
      a x * b (x+u.val) * c (x+v.val) * d (x+w.val) := by
  simp_rw [mul_assoc]
  rw [fiber_weighted π a (fun g => fiberSum π b g * (fiberSum π c g * fiberSum π d g))]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [kernel_translate π]
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]

#print axioms kernel_translate
#print axioms fiber_partition
#print axioms fiber_weighted
#print axioms quadruple
end RelationKernel
