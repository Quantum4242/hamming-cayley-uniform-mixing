import DoubleGramMatrix

/-! Every positive odd multiple of π/4 has exactly the same double Gram test. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*conj (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

theorem pow_odd_of_sq_one (z:ℂ) (h:z^2=1) (m:ℕ) (hm:Odd m) : z^m=z := by
  obtain ⟨k,rfl⟩ := hm
  rw [pow_add,pow_mul,h,one_pow,pow_one,one_mul]

include badd bsymm bunit bsum h4 in
theorem fullPhase_odd_flat_iff (P:Finset G) (I:Finset (TT G)) (m:ℕ) (hm:Odd m) :
    (∀ z,fourierEnergy b (fun x=>fullPhase b P I x ^ m) z=(Fintype.card G:ℂ)) ↔
      Function.Injective (derivativeMap b badd bunit h4 P I) := by
  classical
  have hb : ∀ x,∑ y,b x y=(@ite ℂ (x=0) (Classical.propDecidable _) (Fintype.card G:ℂ) 0) := by
    intro x
    by_cases h:x=0 <;> simpa [h] using bsum x
  apply layered_flat_iff b badd bsymm bunit hb twoTorsion _
    (fun t=>fullAlpha b P I t ^ m) (fun x=>fullPhase b P I x ^ m)
  · intro x
    rw [map_pow,← mul_pow,fullPhase_unit b badd bsymm bunit h4,one_pow]
  · intro t
    rw [map_pow,← mul_pow,fullAlpha_unit,one_pow]
  · intro t x
    rw [phase_derivative b badd bsymm bunit h4, mul_pow,mul_pow,
      pow_odd_of_sq_one _ (layer_root2 b badd bunit _ x) _ hm]
  · exact layer_separates b badd bsymm hb h4

include badd bsymm bunit bsum h4 in
theorem exponent_four_graph_odd (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I) (hs:∀ x∈connections P I,-x∈connections P I)
    (m:ℕ) (hm:Odd m) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set G)).adjMatrix ℂ) (m*(Real.pi/4)) i j‖^2=
      (Fintype.card G:ℝ)⁻¹) ↔
      Function.Injective (derivativeMap b badd bunit h4 P I) := by
  have hphase (x:G) : Complex.exp (Complex.I*((m*(Real.pi/4):ℝ):ℂ) *
      CayleyPhysical.lam b (connections P I) x)=fullPhase b P I x ^ m := by
    rw [← phase_lam b badd bsymm bunit P I hp hi,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  exact
    (ordinary_uniform_iff_fourier b badd bsymm bunit bsum (connections P I) _
      (fun x=>fullPhase b P I x ^ m) hphase h0 hs).trans
      (fullPhase_odd_flat_iff b badd bsymm bunit bsum h4 P I m hm)

theorem mixed_graph_Q2_odd {d k:ℕ} (S:Finset (M4 d k)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (m:ℕ) (hm:Odd m) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) (m*(Real.pi/4)) i j‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
      Function.Injective (derivativeMap mixedB mixed_add mixed_unit mixed_exp4
        (pairReps S) (involReps S)) := by
  have he := connections_eq S hs
  have h := exponent_four_graph_odd mixedB mixed_add mixed_symm mixed_unit
    (by intro a; by_cases hz:a=0 <;> simpa [hz] using mixed_sum a) mixed_exp4
    (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S)
    (by rw [he]; exact h0) (by rw [he]; exact hs) m hm
  have hA : (SimpleGraph.addCayley (↑(connections (pairReps S) (involReps S)):Set (M4 d k))).adjMatrix ℂ =
      (SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ := by
    ext i j
    simp only [SimpleGraph.adjMatrix_apply]
    have hh : (SimpleGraph.addCayley (↑(connections (pairReps S) (involReps S)):Set (M4 d k))).Adj i j ↔
        (SimpleGraph.addCayley (↑S:Set (M4 d k))).Adj i j := by rw [he]
    by_cases h' : (SimpleGraph.addCayley (↑S:Set (M4 d k))).Adj i j
    · rw [ite_eq_left (hh.mpr h'),ite_eq_left h']
    · rw [ite_eq_right (fun h'' => h' (hh.mp h'')),ite_eq_right h']
  rw [← hA]
  exact h

theorem Q2_double_Gram_odd {d k:ℕ} (S:Finset (M4 d k)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (m:ℕ) (hm:Odd m) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) (m*(Real.pi/4)) i j‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
      (outerGram (pairReps S) (fun s=>low s.1)).det≠0 ∧
      (outerGram (involReps S) (fun r=>r.val.2)).det≠0 :=
  (mixed_graph_Q2_odd S h0 hs m hm).trans ((derivative_iff_double_gram (pairReps S) (involReps S)).trans
    (and_congr (gram_det_iff _ _) (gram_det_iff _ _)))

#print axioms pow_odd_of_sq_one
#print axioms fullPhase_odd_flat_iff
#print axioms exponent_four_graph_odd
#print axioms mixed_graph_Q2_odd
#print axioms Q2_double_Gram_odd
end NaturalClock
