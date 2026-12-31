import ExponentFourGraph
import RelationFiniteLaw

/-! Dual Fourier readout for an actual finite random observation law.
Uses the ordinary graph matrix exponential and is valid at arbitrary real
times, not only natural clocks. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace SwitchCorrelation
open NaturalClock RelationKernel
variable {G J:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype J]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*conj (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)

def physicalPhase (S:Finset G) (t:ℝ) (a:G) : ℂ :=
  Complex.exp (Complex.I*(t:ℂ)*CayleyPhysical.lam b S a)
def physicalCorr (S:Finset G) (t:ℝ) (e:G) : ℂ :=
  correlation (physicalPhase b S t) e

include badd bsymm bunit bsum in
theorem physical_fourier_readout (S:Finset G) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:ℝ) (z:G) :
    ((Fintype.card G:ℂ)^2)*(cayleyProb S t (-z):ℂ) =
      fourierEnergy b (physicalPhase b S t) z := by
  classical
  have hBR (a x y:G) : b a (x+y)=b a x*b a y := by
    rw [bsymm a (x+y),badd,bsymm x a,bsymm y a]
  have hBneg (a x:G) : b a (-x)=b (-a) x := by
    rw [bsymm a (-x),layer_bneg b badd bunit,layer_bneg b badd bunit,bsymm x a]
  unfold cayleyProb
  rw [ordinary_cayley_adj S h0 hs,
    CayleyPhysical.evolution_entry b hBR bsymm hBneg bsum S t 0 (-z)]
  have hp (k:G) : Complex.exp (Complex.I*(t:ℂ)*CayleyPhysical.lam b S k) = physicalPhase b S t k := rfl
  simp_rw [CayleyPhysical.F,CayleyPhysical.G,neg_neg,hp,
    bsymm _ 0,layer_bzero b badd bunit,one_mul]
  have hh (k:G) : physicalPhase b S t k*((Fintype.card G:ℂ)⁻¹*b k z) =
    (Fintype.card G:ℂ)⁻¹*(physicalPhase b S t k*b k z) := by ring
  simp_rw [hh,← Finset.mul_sum]
  unfold fourierEnergy energy
  rw [Complex.mul_conj,← Complex.sq_norm,norm_mul,mul_pow,norm_inv,Complex.norm_natCast]
  push_cast
  have hn:(Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

include badd bsymm bunit bsum in
theorem physical_corr_readout (S:Finset G) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:ℝ) (e:G) :
    physicalCorr b S t e =
      (Fintype.card G:ℂ)*∑ z:G,(cayleyProb S t (-z):ℂ)*b (-e) z := by
  have hb : ∀ x,∑ y,b x y=(@ite ℂ (x=0) (Classical.propDecidable _) (Fintype.card G:ℂ) 0) := by
    intro x; by_cases h:x=0 <;> simpa [h] using bsum x
  have he := fourier_inversion b badd bsymm hb (physicalCorr b S t) e
  simp_rw [physicalCorr,← fourierEnergy_corr b badd bunit] at he
  simp_rw [← physical_fourier_readout b badd bsymm bunit bsum S h0 hs t] at he
  have hn:(Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have he' : (Fintype.card G:ℂ)^2*(∑ z:G,(cayleyProb S t (-z):ℂ)*b (-e) z)
    = (Fintype.card G:ℂ)*physicalCorr b S t e := by
    rw [Finset.mul_sum]
    simpa only [mul_assoc,physicalCorr] using he
  apply mul_left_cancel₀ hn
  linear_combination -he'

include badd bsymm bunit bsum in
theorem finite_mixture_iff_corr (S:Finset G) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:J→ℝ) (w:J→ℝ) (hw:∑ j,w j=1) :
    (∀ x y:G, ∑ j,w j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) (t j) x y‖^2 =
      (Fintype.card G:ℝ)⁻¹) ↔
      ∀ e:G,e≠0 → ∑ j,(w j:ℂ)*physicalCorr b S (t j) e=0 := by
  classical
  have hn:(Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hc (z:G) :
      (∑ j,(w j:ℂ)*fourierEnergy b (physicalPhase b S (t j)) z) =
      (Fintype.card G:ℂ)^2*(∑ j,(w j:ℂ)*(cayleyProb S (t j) (-z):ℂ)) := by
    simp_rw [← physical_fourier_readout b badd bsymm bunit bsum S h0 hs]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsum (z:G) : (∑ j,(w j:ℂ)*fourierEnergy b (physicalPhase b S (t j)) z) =
      ∑ e,(∑ j,(w j:ℂ)*physicalCorr b S (t j) e)*b e z := by
    simp_rw [fourierEnergy_corr b badd bunit,physicalCorr,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  have hzero (u:ℝ):physicalCorr b S u 0=(Fintype.card G:ℂ) := by
    rw [physical_corr_readout b badd bsymm bunit bsum S h0 hs]
    simp only [neg_zero,layer_bzero b badd bunit,mul_one]
    have hm : ∑ z:G,cayleyProb S u (-z)=1 := by
      rw [← Fintype.sum_equiv (Equiv.neg G) (fun z:G=>cayleyProb S u z)
        (fun z:G=>cayleyProb S u (-z)) (fun z=>by simp)]
      simp_rw [cayleyProb,ordinary_cayley_adj S h0 hs,←Complex.normSq_eq_norm_sq]
      exact RelationKernel.cayley_mass S hs u 0
    rw [← Complex.ofReal_sum,hm,Complex.ofReal_one,mul_one]
  have hwc:(∑ j,(w j:ℂ))=1 := by exact_mod_cast hw
  constructor
  · intro h e he
    have ht (z:G): (∑ j,(w j:ℂ)*(cayleyProb S (t j) (-z):ℂ)) =
        (Fintype.card G:ℂ)⁻¹ := by
      have hr : ∑ j,w j*cayleyProb S (t j) (-z)=(Fintype.card G:ℝ)⁻¹ := h 0 (-z)
      simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast] using congrArg Complex.ofReal hr
    have hh (z:G): (∑ j,(w j:ℂ)*fourierEnergy b (physicalPhase b S (t j)) z) =
        (Fintype.card G:ℂ) := by
      rw [hc,ht]; field_simp
    have hb : ∀ x,∑ y,b x y=(@ite ℂ (x=0) (Classical.propDecidable _) (Fintype.card G:ℂ) 0) := by
      intro x; by_cases h:x=0 <;> simpa [h] using bsum x
    have hi := fourier_inversion b badd bsymm hb
      (fun e=>∑ j,(w j:ℂ)*physicalCorr b S (t j) e) e
    simp_rw [← hsum,hh,← Finset.mul_sum,bsum,neg_eq_zero,if_neg he,mul_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hn
  · intro h x y
    have hz (z:G) : ∑ j,(w j:ℂ)*fourierEnergy b (physicalPhase b S (t j)) z =
        (Fintype.card G:ℂ) := by
      rw [hsum,Finset.sum_eq_single (0:G)]
      · simp_rw [hzero,← Finset.sum_mul,hwc,one_mul,layer_bzero b badd bunit,mul_one]
      · intro e he hne
        rw [h e hne,zero_mul]
      · simp
    have hh := (hc (-(y-x))).symm.trans (hz (-(y-x)))
    rw [show -( -(y-x))=y-x by abel] at hh
    have hr : ∑ j,(w j:ℂ)*(cayleyProb S (t j) (y-x):ℂ) =
        (Fintype.card G:ℂ)⁻¹ := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hn)
      rw [hh]
      field_simp
    have ho : ∑ j,w j*cayleyProb S (t j) (y-x) =
        (Fintype.card G:ℝ)⁻¹ := by
      apply Complex.ofReal_injective
      push_cast
      exact hr
    unfold cayleyProb at ho
    rw [Finset.sum_congr rfl (fun j _ => congrArg (fun z:ℂ=>w j*‖z‖^2)
      (ordinary_translation S h0 hs (t j) x y))]
    exact ho

#print axioms physical_fourier_readout
#print axioms physical_corr_readout
#print axioms finite_mixture_iff_corr
end SwitchCorrelation
