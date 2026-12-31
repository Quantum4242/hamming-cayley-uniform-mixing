import IndependentWalshScalar
import IndependentWalshCoordinates
import IndependentWalshArithmetic
import StructuralBorelCore

/-! Saturated autocorrelations at actual graph translations. The spectral
model is the independent-direction integer spectrum; a separate graph bridge
supplies its equality with the adjacency spectrum. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
open SwitchCorrelation RelationKernel

variable {d k:ℕ}
def ebit (i:Fin d):V 2 d:=Pi.single i 1

theorem add_ebit_same (a:V 2 d) (i:Fin d) : (a+ebit i) i=a i+1 := by simp [ebit]
theorem add_ebit_other (a:V 2 d) (i j:Fin d) (h:j≠i) : (a+ebit i) j=a j := by
  simp [ebit,Pi.single_eq_of_ne h]

theorem bsign_add_one (x:ZMod 2) : bsign (x+1)= -bsign x := by
  fin_cases x <;> decide

theorem spectrum_flip (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (a h:V 2 d) (b:V 2 k) (i:Fin d) :
    signedSpectrum D W a (h+ebit i) b - signedSpectrum D W a h b =
      if a i=0 then -4*bsign (h i)*W i a b else 0 := by
  unfold signedSpectrum
  rw [show D a b+2*(∑ j:Fin d,if a j=0 then bsign ((h+ebit i) j)*W j a b else 0)-
      (D a b+2*(∑ j:Fin d,if a j=0 then bsign (h j)*W j a b else 0)) =
      2*(∑ j:Fin d,((if a j=0 then bsign ((h+ebit i) j)*W j a b else 0)-
        (if a j=0 then bsign (h j)*W j a b else 0))) by rw [Finset.sum_sub_distrib]; ring]
  rw [Finset.sum_eq_single i]
  · rw [add_ebit_same,bsign_add_one]
    by_cases ha:a i=0 <;> simp [ha] <;> ring
  · intro j hj hji; rw [add_ebit_other _ _ _ hji]; ring
  · simp

def lockSummand (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d)
    (a:V 2 d) (b:V 2 k):ℝ :=
  if a i=0 then Real.cos (4*t*(W i a b:ℝ)) else 1

theorem spectrum_flip_corr (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (t:ℝ) (a h:V 2 d) (b:V 2 k) (i:Fin d) :
    (phaseR t (signedSpectrum D W a (h+ebit i) b:ℝ)*
    conj (phaseR t (signedSpectrum D W a h b:ℝ))).re=lockSummand W t i a b := by
  rw [phase_corr,phase_re,←Int.cast_sub,spectrum_flip]
  unfold lockSummand
  by_cases ha:a i=0
  · rw [if_pos ha,if_pos ha]
    rcases (show h i=0 ∨ h i=1 from by generalize h i = v; fin_cases v; exact Or.inl rfl; exact Or.inr rfl) with hh|hh
    · simp [hh,bsign]; congr 1; ring
    · have hn : (1:ZMod 2) ≠ 0 := by decide
      simp [hh,bsign,hn]; congr 1; ring
  · simp [ha]

theorem bitPair_nonneg (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d)
    (a:V 2 d) (b:V 2 k) : 0≤lockSummand W t i a b+lockSummand W t i (a+ebit i) b := by
  unfold lockSummand
  rw [add_ebit_same]
  rcases (show a i=0 ∨ a i=1 from by generalize a i = v; fin_cases v; exact Or.inl rfl; exact Or.inr rfl) with ha|ha
  · simp [ha]; linarith [Real.neg_one_le_cos (4*t*(W i a b:ℝ))]
  · have hh:(1:ZMod 2)+1=0 := by decide
    simp [ha,hh]; linarith [Real.neg_one_le_cos (4*t*(W i (a+ebit i) b:ℝ))]

theorem bitPair_zero_iff (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d)
    (a:V 2 d) (b:V 2 k) : lockSummand W t i a b+lockSummand W t i (a+ebit i) b=0 ↔
      (a i=0→Real.cos (4*t*(W i a b:ℝ))= -1) ∧
      ((a+ebit i) i=0→Real.cos (4*t*(W i (a+ebit i) b:ℝ))= -1) := by
  unfold lockSummand
  rw [add_ebit_same]
  rcases (show a i=0 ∨ a i=1 from by generalize a i = v; fin_cases v; exact Or.inl rfl; exact Or.inr rfl) with ha|ha
  · simp [ha]; constructor <;> intro h <;> linarith
  · have hh:(1:ZMod 2)+1=0 := by decide
    simp [ha,hh]; constructor <;> intro h <;> linarith

def lockCost (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d) :ℝ :=
  ∑ a:V 2 d, ∑ b:V 2 k, lockSummand W t i a b

theorem paired_cost (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d) :
    2*lockCost W t i=(∑ a:V 2 d,∑ b:V 2 k,
      (lockSummand W t i a b+lockSummand W t i (a+ebit i) b)) := by
  unfold lockCost
  simp_rw [Finset.sum_add_distrib]
  have he:=Fintype.sum_equiv (Equiv.addRight (ebit i))
    (fun a:V 2 d=>∑ b:V 2 k,lockSummand W t i (a+ebit i) b)
    (fun a:V 2 d=>∑ b:V 2 k,lockSummand W t i a b) (fun _=>rfl)
  rw [he]
  ring

theorem lockCost_nonneg (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d) : 0≤lockCost W t i := by
  have hh : 0≤2*lockCost W t i := by
    rw [paired_cost]
    exact Finset.sum_nonneg fun a _=>Finset.sum_nonneg fun b _=>bitPair_nonneg W t i a b
  linarith

theorem lockCost_zero (W:Fin d→V 2 d→V 2 k→ℤ) (t:ℝ) (i:Fin d):
    lockCost W t i=0 ↔ ∀ a b, a i=0→Real.cos (4*t*(W i a b:ℝ))= -1 := by
  rw [show lockCost W t i=0 ↔ 2*lockCost W t i=0 by constructor <;> intro h <;> linarith,paired_cost]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _=>Finset.sum_nonneg fun b _=>bitPair_nonneg W t i a b)]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro h a b ha
    have hh:=h a
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _=>bitPair_nonneg W t i a b)] at hh
    exact ((bitPair_zero_iff W t i a b).mp (hh b (Finset.mem_univ b))).1 ha
  · intro h a
    apply Finset.sum_eq_zero_iff_of_nonneg (fun b _=>bitPair_nonneg W t i a b) |>.mpr
    intro b _
    exact (bitPair_zero_iff W t i a b).mpr ⟨h a b,h (a+ebit i) b⟩

theorem physicalCorr_basis (S:Finset (M4 d k)) (D:V 2 d→V 2 k→ℤ)
    (W:Fin d→V 2 d→V 2 k→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ))
    (t:ℝ) (i:Fin d) :
    (physicalCorr mixedB S t (double (ebit i),0)).re =
      (Fintype.card (V 2 d):ℝ)*lockCost W t i := by
  unfold physicalCorr correlation
  rw [←Fintype.sum_equiv (tripleEquiv (d:=d) (k:=k))
    (fun x=>physicalPhase mixedB S t (tripleEquiv x+(double (ebit i),0))*
      conj (physicalPhase mixedB S t (tripleEquiv x)))
    (fun x=>physicalPhase mixedB S t (x+(double (ebit i),0))*conj (physicalPhase mixedB S t x))
    (fun _=>rfl)]
  simp only [Complex.re_sum,Fintype.sum_prod_type]
  have hh (a h:V 2 d) (b:V 2 k): (physicalPhase mixedB S t
      (tripleEquiv ((a,h),b)+(double (ebit i),0))*
      conj (physicalPhase mixedB S t (tripleEquiv ((a,h),b)))).re = lockSummand W t i a b := by
    change (physicalPhase mixedB S t (charLabel a h b+(double (ebit i),0))*
      conj (physicalPhase mixedB S t (charLabel a h b))).re=_
    rw [charLabel_add_double]
    unfold physicalPhase
    rw [hlam,hlam]
    simp_rw [show ∀ e:ℤ, Complex.exp (Complex.I*(t:ℂ)*(e:ℂ))=phaseR t (e:ℝ) by
      intro e; unfold phaseR; push_cast; congr 1; ring]
    exact spectrum_flip_corr D W t a h b i
  simp_rw [hh,Finset.sum_const]
  simp only [Finset.card_univ,nsmul_eq_mul]
  unfold lockCost
  rw [Finset.mul_sum]

#print axioms spectrum_flip
#print axioms spectrum_flip_corr
#print axioms paired_cost
#print axioms lockCost_nonneg
#print axioms lockCost_zero
#print axioms physicalCorr_basis
end NaturalClock.IndependentWalsh
