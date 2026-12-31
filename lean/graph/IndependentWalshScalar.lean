import BasisParityReadout
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

/-! Scalar and product identities for the exact independent-direction spectrum. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh

def phaseR (t E:ℝ) : ℂ := Complex.exp (Complex.I * ((t*E:ℝ):ℂ))

theorem phase_norm (t E:ℝ) : ‖phaseR t E‖=1 := by
  simp [phaseR,Complex.norm_exp,Complex.mul_re]

theorem phase_mul (t E F:ℝ) : phaseR t (E+F)=phaseR t E * phaseR t F := by
  unfold phaseR
  rw [mul_add,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_neg (t E:ℝ) : phaseR t (-E)=conj (phaseR t E) := by
  rw [phaseR,phaseR,←Complex.exp_conj]
  simp [mul_neg,map_mul,Complex.conj_I]

theorem phase_corr (t E F:ℝ) : phaseR t E*conj (phaseR t F)=phaseR t (E-F) := by
  rw [← phase_neg,← phase_mul,sub_eq_add_neg]

theorem phase_re (t E:ℝ) : (phaseR t E).re=Real.cos (t*E) := by
  unfold phaseR
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

theorem phase_neg_of_cos (t E:ℝ) (h:Real.cos (2*t*E)= -1) :
    phaseR t (-E)= -phaseR t E := by
  have he : phaseR t (E+E)= -1 := by
    have hRe : (phaseR t (E+E)).re= -1 := by rw [phase_re,show t*(E+E)=2*t*E by ring,h]
    apply (unit_re_gap_zero (phaseR t (E+E)) ?_).mp
    · rw [hRe]; norm_num
    · rw [Complex.mul_conj, ← Complex.sq_norm, phase_norm]
      norm_num
  have hh := phase_mul t E (-E)
  simp only [add_neg_cancel,phaseR,mul_zero,Complex.ofReal_zero,Complex.exp_zero] at hh
  rw [phase_mul] at he
  apply mul_left_cancel₀ (show phaseR t E≠0 from fun h0=>by
    have h1:=phase_norm t E; simp [h0] at h1)
  rw [mul_neg,he]
  -- scalar unit inverse
  unfold phaseR
  rw [←Complex.exp_add]
  simp only [mul_neg,Complex.ofReal_neg,mul_neg,add_neg_cancel,Complex.exp_zero]
  norm_num

theorem phase_exp_odd (t:ℝ) (w:ℤ) (h:Real.cos (4*t*(w:ℝ))= -1) :
    phaseR t (-2*(w:ℝ))= -phaseR t (2*(w:ℝ)) := by
  rw [neg_mul]
  exact phase_neg_of_cos t (2*(w:ℝ)) (by convert h using 2 <;> ring)

-- Reusable exact high-bit sector decomposition after simultaneous odd-clock saturation.
variable {d k:ℕ}

def signedSpectrum (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (a h:V 2 d) (b:V 2 k) : ℤ :=
  D a b + 2*∑ i : Fin d, if a i=0 then bsign (h i)*W i a b else 0

def lowPhase (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (t:ℝ) (a:V 2 d) (b:V 2 k) : ℂ :=
  phaseR t ((D a b:ℝ)+2*∑ i : Fin d, if a i=0 then (W i a b:ℝ) else 0)

theorem phase_sum (t:ℝ) {ι:Type*} (s:Finset ι) (E:ι→ℝ) :
    phaseR t (∑ i∈s,E i)=∏ i∈s,phaseR t (E i) := by
  induction s using Finset.induction_on with
  | empty => simp [phaseR]
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,phase_mul,ih]

theorem phase_factor (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (t:ℝ) (ht:∀ i a b, a i=0 → Real.cos (4*t*(W i a b:ℝ))= -1)
    (a h:V 2 d) (b:V 2 k) :
    phaseR t (signedSpectrum D W a h b:ℝ)=lowPhase D W t a b * ch (1+a) h := by
  unfold signedSpectrum lowPhase
  push_cast
  rw [show (2:ℝ)*(∑ i:Fin d,if a i=0 then (bsign (h i):ℝ)*(W i a b:ℝ) else 0) =
    ∑ i:Fin d, if a i=0 then 2*(bsign (h i):ℝ)*(W i a b:ℝ) else 0 by
      simp_rw [mul_sum,mul_ite,mul_zero,mul_assoc],
    show (2:ℝ)*(∑ i:Fin d,if a i=0 then (W i a b:ℝ) else 0)=
      ∑ i:Fin d,if a i=0 then 2*(W i a b:ℝ) else 0 by simp_rw [mul_sum,mul_ite,mul_zero]]
  rw [phase_mul,phase_mul,phase_sum,phase_sum,ch,mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Pi.add_apply,Pi.one_apply]
  rcases (show a i=0 ∨ a i=1 from by generalize a i = v; fin_cases v; exact Or.inl rfl; exact Or.inr rfl) with ha|ha
  · rw [if_pos ha,if_pos ha,ha,add_zero,one_mul,←bsign_char]
    rcases (show h i=0 ∨ h i=1 from by generalize h i = v; fin_cases v; exact Or.inl rfl; exact Or.inr rfl) with hh|hh
    · simp [hh,bsign]
    · simp only [hh,bsign,show (1:ZMod 2)≠0 by decide,ite_false,Int.cast_neg,Int.cast_one,mul_neg,mul_one,neg_mul]
      exact phase_neg_of_cos t (2*(W i a b:ℝ)) (by convert ht i a b ha using 2 <;> ring)
  · have hn : (1:ZMod 2)+1=0 := by decide
    simp [ha,hn,phaseR]

#print axioms phase_norm
#print axioms phase_mul
#print axioms phase_neg
#print axioms phase_corr
#print axioms phase_re
#print axioms phase_neg_of_cos
#print axioms phase_exp_odd
#print axioms phase_sum
#print axioms phase_factor
end NaturalClock.IndependentWalsh
