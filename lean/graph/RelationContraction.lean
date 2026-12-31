import RelationKernel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The complete local-table contraction. All coordinate orders may differ.
The coefficient ring can be a Laurent polynomial ring or the complex numbers. -/
noncomputable section
open scoped BigOperators
open Finset Classical
namespace RelationKernel
variable {ι G R : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
variable [∀ i,AddCommGroup (H i)]
variable [Fintype G] [DecidableEq G] [AddCommGroup G] [CommSemiring R]

def prodFun (f : ∀ i, H i → R) (x : ∀ i, H i) : R :=
  ∏ i, f i (x i)

def localTable (a b c d : ∀ i, H i → R) (i : ι) (u v w : H i) : R :=
  ∑ x : H i, a i x * b i (x+u) * c i (x+v) * d i (x+w)

def jointTable (π : (∀ i,H i) →+ G) (a b c d : ∀ i,H i→R) : R :=
  ∑ u : π.ker, ∑ v : π.ker, ∑ w : π.ker,
    ∏ i, localTable a b c d i (u.val i) (v.val i) (w.val i)

/-- The relation-only joint enumerator, for arbitrary product phase kernels. -/
theorem jointTable_identity (π : (∀ i,H i) →+ G) (a b c d : ∀ i,H i→R) :
    (∑ g : G, fiberSum π (prodFun a) g * fiberSum π (prodFun b) g *
      fiberSum π (prodFun c) g * fiberSum π (prodFun d) g) =
    jointTable π a b c d := by
  rw [quadruple]
  unfold jointTable
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  unfold prodFun localTable
  simp_rw [← Finset.prod_mul_distrib, Pi.add_apply]
  rw [Fintype.prod_sum]

#print axioms jointTable_identity
end RelationKernel
