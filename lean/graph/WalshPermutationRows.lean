import WalshPermutationMarginal
import WalshPermutationParity
import WalshPermutationLock

/-! Actual all-time high-row norms for empty and singleton rows. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

theorem walsh_high_empty {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (a:Bit d) (ha:∀ p,walshCoeff S a p=0) :
    ‖walshHigh (SwitchCorrelation.physicalPhase ch S t) a 0‖^2=1 := by
  have he (h:Bit d) : SwitchCorrelation.physicalPhase ch S t (walshJoin a h)=
       SwitchCorrelation.physicalPhase ch S t (walshJoin a 0) := by
    unfold SwitchCorrelation.physicalPhase
    rw [walsh_lam S hs a h,walsh_lam S hs a 0]
    simp [ha]
  unfold walshHigh
  have hz (h:Bit d): ch h 0=1 := by simp [ch]
  simp_rw [he,hz,mul_one,Finset.sum_const,nsmul_eq_mul]
  have hc : (Fintype.card (Bit d):ℂ)=(2:ℂ)^d := by simp [ZMod.card,Fintype.card_fun]
  rw [Finset.card_univ,hc,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero d (by norm_num : (2:ℂ)≠0)),one_mul,
    walsh_phase_unit S hs]
  norm_num

theorem walsh_singleton_phase {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (a p:Bit d) (B:ℤ) (hp:∀ q,walshCoeff S a q=if q=p then B else 0) (h:Bit d) :
    SwitchCorrelation.physicalPhase ch S t (walshJoin a h) =
      SwitchCorrelation.physicalPhase ch S t (walshJoin a 0) *
        Complex.exp (Complex.I*(t:ℂ)*2*(B:ℂ)*(ch p h-1)) := by
  classical
  unfold SwitchCorrelation.physicalPhase
  have hh (x:Bit d) : (∑ q:Bit d,(walshCoeff S a q:ℂ)*ch q x)=(B:ℂ)*ch p x := by
    rw [Finset.sum_eq_single p]
    · simp [hp]
    · intro q hq hneq; simp [hp,hneq]
    · simp
  rw [walsh_lam S hs a h,walsh_lam S hs a 0,hh,hh]
  have h0 : ch p 0=1 := by simp [ch]
  rw [h0,mul_one,← Complex.exp_add]
  congr 1
  ring

theorem walsh_singleton_high {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (a p:Bit d) (B:ℤ) (hp0:p≠0)
    (hp:∀ q,walshCoeff S a q=if q=p then B else 0) :
    ‖walshHigh (SwitchCorrelation.physicalPhase ch S t) a 0‖^2 =
      (Real.cos (2*t*(B:ℝ)))^2 := by
  classical
  let z:=Complex.exp (Complex.I*(t:ℂ)*(-4)*(B:ℂ))
  let f:=SwitchCorrelation.physicalPhase ch S t (walshJoin a 0)
  have hh (h:Bit d) : Complex.exp (Complex.I*(t:ℂ)*2*(B:ℂ)*(ch p h-1)) =
      (1+z)/2 + ch p h*(1-z)/2 := by
    rcases walsh_binary_pm p h with h1|h1
    · rw [h1]; simp; ring
    · rw [h1,show Complex.I*(t:ℂ)*2*(B:ℂ)*(-1-1)=Complex.I*(t:ℂ)*(-4)*(B:ℂ) by ring]
      change z=_
      ring
  have hf : walshHigh (SwitchCorrelation.physicalPhase ch S t) a 0 = f*((1+z)/2) := by
    unfold walshHigh
    have hz (h:Bit d): ch h 0=1 := by simp [ch]
    simp_rw [hz,mul_one]
    have hj : (∑ h:Bit d,SwitchCorrelation.physicalPhase ch S t (walshJoin a h))=
      ∑ h:Bit d,f*((1+z)/2+ch p h*(1-z)/2) := by
      apply Finset.sum_congr rfl
      intro h hm
      rw [walsh_singleton_phase S hs t a p B hp h]
      rw [show SwitchCorrelation.physicalPhase ch S t (walshJoin a 0)=f by rfl]
      congr 1
      exact hh h
    rw [hj]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    simp_rw [div_eq_mul_inv,←Finset.sum_mul,vector_sum,if_neg hp0,zero_mul,add_zero]
    have hc : (Fintype.card (Bit d):ℂ)=(2:ℂ)^d := by simp [ZMod.card,Fintype.card_fun]
    rw [Finset.card_univ,hc]
    have hne : (2:ℂ)^d≠0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [hf,norm_mul,show ‖f‖=1 from walsh_phase_unit S hs t _,one_mul]
  rw [Complex.sq_norm,Complex.normSq_div,Complex.normSq_apply]
  unfold z
  simp only [Complex.add_re,Complex.add_im,Complex.exp_re,Complex.exp_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im]
  norm_num
  have hc : (-4:ℝ)*t*(B:ℝ)= -(2*(2*t*(B:ℝ))) := by ring
  rw [show t*4*(B:ℝ)=2*(2*t*(B:ℝ)) by ring]
  have h₁ := Real.sin_sq_add_cos_sq (2*(2*t*(B:ℝ)))
  nlinarith only [h₁,Real.cos_two_mul (2*t*(B:ℝ))]

#print axioms walsh_high_empty
#print axioms walsh_singleton_phase
#print axioms walsh_singleton_high
end NaturalClock
