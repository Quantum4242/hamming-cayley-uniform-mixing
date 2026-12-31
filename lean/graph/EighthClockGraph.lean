import EighthClockBorel
import MixedCayley

/-! Endpoints for arbitrary ordinary Cayley graphs on Z4^d × Z2^k.
All spectral data are extracted from the connection set, with no
candidate spectrum, supplied parity partitions, or time-rationality assumption. -/
noncomputable section
open Finset Classical NaturalClock BentFourier SwitchCorrelation RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d k:ℕ}

def canonicalDisplacement (S:Finset (M4 d k)) : M4 d k :=
  displacement (pairReps S) (involReps S)

theorem mixed_odd_eighth_borel_iff (S:Finset (M4 d k))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) :
    (∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ,SwitchClockLogic.locked t) ∧
      (∀ x y:M4 d k,(∫ t,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t x y‖^2 ∂μ)=
        (Fintype.card (M4 d k):ℝ)⁻¹)) ↔
    (∀ e:M4 d k,e≠0 → mixedB e (canonicalDisplacement S)=1 →
      physicalCorr mixedB S (Real.pi/8) e=0) := by
  have he:=connections_eq S hs
  have hh:=odd_eighth_borel_iff (G:=M4 d k) mixedB mixed_add mixed_symm mixed_unit
    (by intro x; simpa using mixed_sum x) mixed_exp4 (pairReps S) (involReps S)
    (pair_disjoint S) (invol_disjoint S) (by rwa [he]) (by rwa [he])
  rw [he] at hh
  exact hh

theorem mixed_two_clock_profiles (S:Finset (M4 d k)) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (ht:SwitchClockLogic.locked t) :
    (∀ e:M4 d k, physicalCorr mixedB S t e=physicalCorr mixedB S (Real.pi/8) e) ∨
    (∀ e:M4 d k, physicalCorr mixedB S t e=
      mixedB e (canonicalDisplacement S)*physicalCorr mixedB S (Real.pi/8) e) := by
  have he:=connections_eq S hs
  have hh:=odd_eighth_corr mixedB mixed_add mixed_symm mixed_unit mixed_exp4
    (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S) (by rwa [he]) t ht
  rwa [he] at hh

theorem mixed_instantaneous_corr_iff (S:Finset (M4 d k)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:ℝ) :
    (∀ x y:M4 d k,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t x y‖^2 =
        (Fintype.card (M4 d k):ℝ)⁻¹) ↔
      (∀ e:M4 d k,e≠0→physicalCorr mixedB S t e=0) := by
  have hh:=finite_mixture_iff_corr (G:=M4 d k) (J:=Unit) mixedB mixed_add mixed_symm
    mixed_unit (by intro x; simpa using mixed_sum x) S h0 hs (fun _=>t) (fun _=>1) (by simp)
  simpa using hh

theorem mixed_odd_eighth_instantaneous_iff (S:Finset (M4 d k)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:ℝ) (ht:SwitchClockLogic.locked t) :
    (∀ x y:M4 d k,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t x y‖^2 =
        (Fintype.card (M4 d k):ℝ)⁻¹) ↔
    (∀ x y:M4 d k,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) (Real.pi/8) x y‖^2 =
        (Fintype.card (M4 d k):ℝ)⁻¹) := by
  rw [mixed_instantaneous_corr_iff S h0 hs,mixed_instantaneous_corr_iff S h0 hs]
  rcases mixed_two_clock_profiles S hs t ht with h|h
  · simp_rw [h]
  · simp_rw [h]
    have hn (e:M4 d k):mixedB e (canonicalDisplacement S)≠0 := by
      intro hc; have hu:=mixed_unit e (canonicalDisplacement S); rw [hc,zero_mul] at hu; exact zero_ne_one hu
    simp only [mul_eq_zero,hn,false_or]

#print axioms mixed_odd_eighth_borel_iff
#print axioms mixed_two_clock_profiles
#print axioms mixed_odd_eighth_instantaneous_iff
end EighthClock
