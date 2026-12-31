import DoubleGramQ2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Literal binary matrix determinants for the two Gram maps. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators Matrix
namespace NaturalClock

def outerGram {ι:Type*} {d:ℕ} (S:Finset ι) (v:ι→V 2 d) :
    Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun i j => ∑ s∈S,v s i*v s j

theorem outerGram_mulVec {ι:Type*} {d:ℕ} (S:Finset ι) (v:ι→V 2 d) (a:V 2 d) :
    (outerGram S v).mulVec a = ∑ s∈S, dot a (v s) • v s := by
  funext i
  simp only [Matrix.mulVec, dotProduct,outerGram,dot,Matrix.of_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem gram_det_iff {ι:Type*} {d:ℕ} (S:Finset ι) (v:ι→V 2 d) :
    Function.Injective (fun a:V 2 d => ∑ s∈S,dot a (v s) • v s) ↔
      (outerGram S v).det≠0 := by
  have h : (fun a:V 2 d => ∑ s∈S,dot a (v s) • v s)=
      (outerGram S v).mulVec := by funext a; exact (outerGram_mulVec S v a).symm
  rw [h,Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

theorem Q2_double_Gram_det {d k:ℕ} (S:Finset (M4 d k)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) (Real.pi/4) i j‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
      (outerGram (pairReps S) (fun s=>low s.1)).det≠0 ∧
      (outerGram (involReps S) (fun r=>r.val.2)).det≠0 := by
  rw [Q2_double_Gram S h0 hs]
  exact and_congr (gram_det_iff _ _) (gram_det_iff _ _)

#print axioms outerGram_mulVec
#print axioms gram_det_iff
#print axioms Q2_double_Gram_det
end NaturalClock
