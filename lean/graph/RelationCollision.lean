import RelationContraction
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact collision polynomial equals the centered probability Gram.
This is a physical probability statement for any normalized fibre-pushed
product kernels, not a test of a single coordinate. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace RelationKernel

variable {ι G : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
variable [∀ i,AddCommGroup (H i)]
variable [Fintype G] [DecidableEq G] [AddCommGroup G]

def prob (π : (∀ i,H i) →+ G) (a : ∀ i,H i→ℂ) (g : G) : ℝ :=
  Complex.normSq (fiberSum π (prodFun a) g)

def cFun (a : ∀ i,H i→ℂ) (i : ι) (q:H i) := conj (a i q)

theorem conj_product_fiber (π : (∀ i,H i) →+ G) (a : ∀ i,H i→ℂ) (g : G) :
    conj (fiberSum π (prodFun a) g) = fiberSum π (prodFun (cFun a)) g := by
  simp [fiberSum,prodFun,cFun,map_sum,map_prod]

theorem cast_prob (π : (∀ i,H i) →+ G) (a : ∀ i,H i→ℂ) (g : G) :
    (prob π a g : ℂ) = fiberSum π (prodFun a) g * fiberSum π (prodFun (cFun a)) g := by
  rw [← conj_product_fiber, Complex.mul_conj]
  rfl

def jointCollision (π : (∀ i,H i) →+ G) (a b : ∀ i,H i→ℂ) : ℂ :=
  (Fintype.card G : ℂ) * jointTable π a (cFun a) b (cFun b) - 1

theorem jointCollision_prob (π : (∀ i,H i) →+ G) (a b : ∀ i,H i→ℂ) :
    jointCollision π a b =
    (((Fintype.card G : ℝ) * ∑ g : G, prob π a g * prob π b g) - 1 : ℝ) := by
  unfold jointCollision
  rw [← jointTable_identity]
  push_cast
  simp only [cast_prob,mul_assoc]

def centeredGram (p q : G → ℝ) : ℝ :=
  (Fintype.card G:ℝ) * ∑ g : G, (p g - 1/(Fintype.card G:ℝ)) *
    (q g - 1/(Fintype.card G:ℝ))

theorem centeredGram_eq (p q : G→ℝ) (hp : ∑ g,p g = 1) (hq : ∑ g,q g = 1) :
    centeredGram p q = (Fintype.card G:ℝ)*∑ g,p g*q g - 1 := by
  have hn : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold centeredGram
  simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at *
  simp only [hp,hq,one_mul,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  <;> ring

theorem centeredGram_diag_iff (p : G→ℝ) :
    centeredGram p p = 0 ↔ ∀ g,p g = 1/(Fintype.card G:ℝ) := by
  have hn : (Fintype.card G:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold centeredGram
  rw [mul_eq_zero,or_iff_right hn,Finset.sum_eq_zero_iff_of_nonneg]
  · simp [mul_self_eq_zero,sub_eq_zero]
  · intro g hg
    exact mul_self_nonneg _

theorem jointCollision_centered (π : (∀ i,H i) →+ G) (a b : ∀ i,H i→ℂ)
    (ha : ∑ g,prob π a g=1) (hb : ∑ g,prob π b g=1) :
    jointCollision π a b = (centeredGram (prob π a) (prob π b):ℂ) := by
  rw [jointCollision_prob,centeredGram_eq _ _ ha hb]

theorem jointCollision_uniform_iff (π : (∀ i,H i) →+ G) (a : ∀ i,H i→ℂ)
    (ha : ∑ g,prob π a g=1) :
    jointCollision π a a = 0 ↔ ∀ g,prob π a g=1/(Fintype.card G:ℝ) := by
  rw [jointCollision_centered π a a ha ha,Complex.ofReal_eq_zero,centeredGram_diag_iff]

#print axioms conj_product_fiber
#print axioms cast_prob
#print axioms jointCollision_prob
#print axioms centeredGram_eq
#print axioms centeredGram_diag_iff
#print axioms jointCollision_centered
#print axioms jointCollision_uniform_iff
end RelationKernel
