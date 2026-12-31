import WalshPermutationReadout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Nonnegative eight-row forcing identity. This is the analytic endpoint for the
fully occupied singleton-incidence case of the three-bit even-multiplicity proof. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock

def evenRowCost (t:ℝ) := 7*(Real.cos (4*t))^2*(1-(Real.sin (4*t))^2*(Real.cos (8*t))^2)

theorem evenRowCost_nonnegative (t:ℝ) : 0≤evenRowCost t := by
  unfold evenRowCost
  have h1 : (Real.sin (4*t))^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (4*t),sq_nonneg (Real.cos (4*t))]
  have h2 : (Real.cos (8*t))^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (8*t),sq_nonneg (Real.sin (8*t))]
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num : (0:ℝ)≤1)
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)

theorem evenRowCost_zero (t:ℝ) : evenRowCost t=0 ↔ Real.cos (4*t)=0 := by
  constructor
  · intro hz
    unfold evenRowCost at hz
    by_contra hc
    have h1 : (Real.sin (4*t))^2 < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (4*t),sq_pos_of_ne_zero hc]
    have h2 : (Real.cos (8*t))^2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (8*t),sq_nonneg (Real.sin (8*t))]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.sin (4*t)))
    have h4 : (Real.sin (4*t))^2*(Real.cos (8*t))^2<1 := by linarith
    have hh := mul_pos (mul_pos (by norm_num : (0:ℝ)<7) (sq_pos_of_ne_zero hc)) (sub_pos.mpr h4)
    linarith
  · intro h; simp [evenRowCost,h]

theorem evenRowCost_trig (t:ℝ) :
    ‖((Complex.exp (↑(28*t)*Complex.I)+7*Complex.exp (↑(-4*t)*Complex.I))/8:ℂ)‖^2+
    7*(Real.cos (4*t))^2-1=evenRowCost t := by
  have hval : ‖((Complex.exp (↑(28*t)*Complex.I)+7*Complex.exp (↑(-4*t)*Complex.I))/8:ℂ)‖^2 =
      (50+14*Real.cos (32*t))/64 := by
    rw [Complex.sq_norm,Complex.normSq_div,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.exp_re,Complex.exp_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    norm_num
    norm_num
    have h₁ := Real.sin_sq_add_cos_sq (28*t)
    have h₂ := Real.sin_sq_add_cos_sq (-4*t)
    have h₃ := Real.cos_sub (28*t) (-4*t)
    rw [show 28*t- -4*t=32*t by ring] at h₃
    rw [show (-4:ℝ)*t= -(4*t) by ring,Real.sin_neg,Real.cos_neg] at h₂ h₃
    nlinarith only [h₁,h₂,h₃]
  rw [hval]
  have h₄ := Real.cos_two_mul (16*t)
  have h₅ := Real.cos_two_mul (8*t)
  have h₆ := Real.cos_two_mul (4*t)
  rw [show 2*(16*t)=32*t by ring] at h₄
  rw [show 2*(8*t)=16*t by ring] at h₅
  rw [show 2*(4*t)=8*t by ring] at h₆
  rw [h₄,h₅]
  unfold evenRowCost
  rw [show Real.sin (4*t)^2=1-Real.cos (4*t)^2 by linarith [Real.sin_sq_add_cos_sq (4*t)],h₆]
  ring

#print axioms evenRowCost_nonnegative
#print axioms evenRowCost_zero
#print axioms evenRowCost_trig
end NaturalClock
