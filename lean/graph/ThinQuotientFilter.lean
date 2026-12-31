import CayleyCorrelationLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Character filtering a cut of order-four directions via a length-m relation
code. Coefficients are explicit polynomials in the physical clock. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace ThinQuotient
open NaturalClock

def cutCoeff (t : ℝ) (j : Fin 4) : ℂ :=
  if j=0 then (Real.cos (2*t):ℂ)^2
  else if j=2 then -(Real.sin (2*t):ℂ)^2
  else -Complex.I*(Real.cos (2*t):ℂ)*(Real.sin (2*t):ℂ)

theorem local_cut_factor (t : ℝ) (z : ℂ) (hz : z^4=1) :
    Complex.exp (-2*Complex.I*(t:ℂ)*(z+conj z)) =
      ∑ j:Fin 4, cutCoeff t j*z^j.val := by
  have hc := Complex.sin_sq_add_cos_sq (2*(t:ℂ))
  have hi2 : Complex.I^2=-1 := Complex.I_sq
  have hi3 : Complex.I^3=-Complex.I := by rw [pow_succ,hi2]; ring
  have hni2 : (-Complex.I)^2=-1 := by rw [neg_sq,hi2]
  have hni3 : (-Complex.I)^3=Complex.I := by rw [pow_succ,hni2]; ring
  simp [Fin.sum_univ_succ, cutCoeff]
  rcases roots_four z hz with h|h|h|h <;> rw [h]
  · rw [map_one,show -(2*Complex.I*(t:ℂ)*(1+1))=(-(2*(2*(t:ℂ))))*Complex.I by ring,
      Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.cos_two_mul,Complex.sin_two_mul]
    linear_combination hc
  · simp only [map_neg,map_one]
    rw [show -(2*Complex.I*(t:ℂ)*(-1+-1))=(2*(2*(t:ℂ)))*Complex.I by ring,
      Complex.exp_mul_I,Complex.cos_two_mul,Complex.sin_two_mul]
    linear_combination hc
  · rw [Complex.conj_I,show Complex.I+-Complex.I=0 by ring,mul_zero,neg_zero,Complex.exp_zero]
    rw [hi2,hi3]
    linear_combination -hc
  · rw [map_neg,Complex.conj_I,show -Complex.I+- -Complex.I=0 by ring,mul_zero,neg_zero,Complex.exp_zero]
    rw [hni2,hni3]
    linear_combination -hc

variable {G J : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype J] [DecidableEq J]
variable (b : G → G → ℂ)
variable (badd : ∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm : ∀ x y,b x y=b y x)
variable (bunit : ∀ x y,b x y*conj (b x y)=1)
variable (bsum : ∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4 : ∀ x:G,(x+x)+(x+x)=0)

def relationValue (s : J→G) (u : J→Fin 4) : G := ∑ j, (u j).val • s j

def relationCoeff (t : ℝ) (u : J→Fin 4) : ℂ := ∏ j,cutCoeff t (u j)

include badd bsymm bunit in
theorem character_relation_product (s : J→G) (u : J→Fin 4) (x:G) :
    (∏ j,b x (s j)^(u j).val)=b x (relationValue s u) := by
  have hbzero : b x 0=1 := by rw [bsymm,layer_bzero b badd bunit]
  have hbadd (g h:G) : b x (g+h)=b x g*b x h := by
    rw [bsymm,badd,bsymm g,bsymm h]
  have hn (n:ℕ) (g:G) : b x (n • g)=b x g^n := by
    induction n with
    | zero => simp [hbzero]
    | succ n ih => rw [succ_nsmul,hbadd,ih,pow_succ]
  simp_rw [← hn]
  unfold relationValue
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp [hbzero]
  | insert j t hj ih => rw [Finset.prod_insert hj,Finset.sum_insert hj,hbadd,ih]

include badd bsymm bunit bsum h4 in
theorem relation_filter (s : J→G) (t : ℝ) :
    (∑ x:G,∏ j, Complex.exp (-2*Complex.I*(t:ℂ)*(b x (s j)+conj (b x (s j))))) =
      (Fintype.card G:ℂ) * ∑ u:J→Fin 4, if relationValue s u=0 then relationCoeff t u else 0 := by
  classical
  have hl (x:G) (j:J) := local_cut_factor t _ (layer_root4 b badd bunit h4 x (s j))
  simp_rw [hl]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, character_relation_product b badd bsymm bunit]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.mul_sum]
  have hchar : (∑ x:G,b x (relationValue s u)) =
      if relationValue s u=0 then (Fintype.card G:ℂ) else 0 := by
    rw [Finset.sum_congr rfl (fun x _ => bsymm x (relationValue s u)),bsum]
  rw [hchar]
  by_cases h:relationValue s u=0 <;> simp [h,relationCoeff,mul_comm]

#print axioms local_cut_factor
#print axioms character_relation_product
#print axioms relation_filter
end ThinQuotient
