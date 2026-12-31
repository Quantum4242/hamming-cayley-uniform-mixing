import WalshPermutationClock
import WalshPermutationMarginal
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! An omitted permutation sector cannot be filled by any random law
supported on the same odd dyadic clocks, including non-discrete laws. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

theorem walsh_missing_amplitude {d:ℕ} (f:V 4 d→ℂ) (F:Bit d→Bit d)
    (hphase:∀ a h,f (walshJoin a h)=f (walshJoin a 0)*ch (F a) h)
    (v:Bit d) (hv:∀ a,F a≠v) (y:Bit d) :
    walshAmplitude f (walshJoin v y)=0 := by
  classical
  have hh (a:Bit d) : (∑ h:Bit d,f (walshJoin a h)*ch h v)=0 := by
    have hz : F a+v≠0 := by
      intro h
      have he : v+v=0 := by funext i; change v i+v i=0; generalize v i=z; fin_cases z <;> decide
      have hh' : F a=v := by calc
        F a=F a+(v+v) := by rw [he,add_zero]
        _=(F a+v)+v := by abel
        _=v := by rw [h,zero_add]
      exact hv a hh'
    calc
      _ = ∑ h:Bit d,f (walshJoin a 0)*ch (F a+v) h := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [hphase a h,ch_symm h v,ch_add_left]; ring
      _ = _ := by rw [←Finset.mul_sum,vector_sum,if_neg hz,mul_zero]
  rw [walsh_split]
  simp_rw [hh,mul_zero,Finset.sum_const_zero]

theorem walsh_dyadic_missing {d:ℕ} (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (r:ℕ) (k:ℤ) (n:Bit d→Bit d→ℤ)
    (hn:∀ a p,walshCoeff S a p=(2:ℤ)^r*n a p) (v:Bit d)
    (hv:∀ a,walshMap n a≠v) (y:Bit d) :
    cayleyProb S (walshClock r k) (-walshJoin v y)=0 := by
  classical
  have hmiss := walsh_missing_amplitude (SwitchCorrelation.physicalPhase ch S (walshClock r k))
    (walshMap n) (walsh_graph_clock_phase S hs r k n hn) v hv y
  have hb (x:V 4 d) : (∑ y:V 4 d,ch x y)=if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum]; simp [ZMod.card]
  have hr := SwitchCorrelation.physical_fourier_readout (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb
    S h0 hs (walshClock r k) (walshJoin v y)
  unfold fourierEnergy energy at hr
  rw [show (∑ a,SwitchCorrelation.physicalPhase ch S (walshClock r k) a*ch a (walshJoin v y))=
    walshAmplitude (SwitchCorrelation.physicalPhase ch S (walshClock r k)) (walshJoin v y) by rfl,hmiss,zero_mul] at hr
  have hc : (Fintype.card (V 4 d):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  exact_mod_cast (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hc)

theorem walsh_dyadic_borel_iff {d:ℕ} (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (r:ℕ) (n:Bit d→Bit d→ℤ)
    (hn:∀ a p,walshCoeff S a p=(2:ℤ)^r*n a p)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (ht:∀ᵐ t ∂μ,∃ k:ℤ,t=walshClock r k) :
    (∀ x y:V 4 d,(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t x y‖^2 ∂μ)
      =(Fintype.card (V 4 d):ℝ)⁻¹) ↔ Function.Bijective (walshMap n) := by
  classical
  constructor
  · intro h
    have hf : Function.Surjective (walshMap n) := by
      intro v
      by_contra! hn'
      have ha : ∀ᵐ t ∂μ,cayleyProb S t (-walshJoin v 0)=0 := by
        filter_upwards [ht] with t htt
        obtain ⟨k,rfl⟩:=htt
        exact walsh_dyadic_missing S h0 hs r k n hn v hn' 0
      have hz := integral_congr_ae ha
      change (∫ t,cayleyProb S t (-walshJoin v 0) ∂μ)=(∫ _t:ℝ, (0:ℝ) ∂μ) at hz
      rw [integral_const,smul_zero] at hz
      have hh : (∫ t,cayleyProb S t (-walshJoin v 0) ∂μ)=(Fintype.card (V 4 d):ℝ)⁻¹ :=
        h 0 (-walshJoin v 0)
      rw [hh] at hz
      exact (by positivity : (0:ℝ)<(Fintype.card (V 4 d):ℝ)⁻¹).ne' hz
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hf,rfl⟩
  · intro h x y
    have ha : ∀ᵐ t ∂μ,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t x y‖^2 =
        (Fintype.card (V 4 d):ℝ)⁻¹ := by
      filter_upwards [ht] with t htt
      obtain ⟨k,rfl⟩:=htt
      exact (walsh_graph_dyadic_classification S h0 hs r k n hn).mpr h x y
    rw [integral_congr_ae ha,integral_const]
    simp

#print axioms walsh_missing_amplitude
#print axioms walsh_dyadic_missing
#print axioms walsh_dyadic_borel_iff
end NaturalClock
