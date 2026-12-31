import RelationLaurentTable
import RelationLaurentEval

/-! The algebraic Laurent targets of the actual ordinary Cayley graph,
for all real times, and automatic independent integral gap coordinates.
The two-variable-set expression uses disjoint independent clocks. -/
noncomputable section
open Finset Classical Complex
open scoped BigOperators ComplexConjugate
namespace RelationKernel
open RelationLaurentEval

variable {ι G ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (orders:ι→ℕ) [∀ i,NeZero (orders i)]
variable (S:∀ i,Finset (ZMod (orders i)))
variable (π:CyclicProduct orders→+G)

def torusAmp (w:∀ i,ZMod (orders i)→ν→ℤ) (z:ν→Circle) :=
  phaseAmp orders (fun i k=>(wordPhase z (w i k):ℂ))

theorem torusAmp_time (β:ν→ℝ) (w:∀ i,ZMod (orders i)→ν→ℤ)
    (hw:∀ i k,gapLambda orders S i k=(gapFreq β (w i k):ℂ)) (t:ℝ) :
    torusAmp orders w (timePhase β t)=gapAmp orders S t := by
  have he (i:ι) (k:ZMod (orders i)) :
      (wordPhase (timePhase β t) (w i k):ℂ)=Complex.exp (Complex.I*(t:ℂ)*gapLambda orders S i k) := by
    rw [wordPhase_time,Circle.coe_exp,hw,Complex.ofReal_mul]
    unfold freq gapFreq
    congr 1
    ring
  unfold torusAmp gapAmp
  simp_rw [he]

theorem eval_probLaurent (w:∀ i,ZMod (orders i)→ν→ℤ) (z:ν→Circle) (g:G) :
    eval z (probLaurent orders π w g)=(prob π (torusAmp orders w z) g:ℂ) :=
  map_probLaurent orders π (eval z).toRingHom (fun v=>(wordPhase z v:ℂ))
    (fun v c=>by simp [eval_single,ca_algebraMap]) (wordPhase_neg_coe z) w g

theorem eval_collisionLaurent (w:∀ i,ZMod (orders i)→ν→ℤ) (z:ν→Circle) :
    eval z (collisionLaurent orders π w w)=
      jointCollision π (torusAmp orders w z) (torusAmp orders w z) :=
  map_collisionLaurent orders π (eval z).toRingHom (fun v=>(wordPhase z v:ℂ))
    (fun v c=>by simp [eval_single,ca_algebraMap]) (wordPhase_neg_coe z) w w

def leftWord (a:ν→ℤ) : (ν⊕ν)→ℤ := Sum.elim a 0
def rightWord (a:ν→ℤ) : (ν⊕ν)→ℤ := Sum.elim 0 a

theorem wordPhase_left (z z':ν→Circle) (a:ν→ℤ) :
    wordPhase (Sum.elim z z') (leftWord a)=wordPhase z a := by
  simp [wordPhase,leftWord,Fintype.prod_sum_type]

theorem wordPhase_right (z z':ν→Circle) (a:ν→ℤ) :
    wordPhase (Sum.elim z z') (rightWord a)=wordPhase z' a := by
  simp [wordPhase,rightWord,Fintype.prod_sum_type]

def jointLaurent (w:∀ i,ZMod (orders i)→ν→ℤ) : RelLaurent ((ν⊕ν)→ℤ) :=
  collisionLaurent orders π (fun i k=>leftWord (w i k)) (fun i k=>rightWord (w i k))

theorem eval_jointLaurent (w:∀ i,ZMod (orders i)→ν→ℤ) (z z':ν→Circle) :
    eval (Sum.elim z z') (jointLaurent orders π w)=
    jointCollision π (torusAmp orders w z) (torusAmp orders w z') := by
  unfold jointLaurent
  change (eval (Sum.elim z z')).toRingHom _ = _
  rw [map_collisionLaurent orders π (eval (Sum.elim z z')).toRingHom
    (fun v=>(wordPhase (Sum.elim z z') v:ℂ))
    (fun v c=>by simp [eval_single,ca_algebraMap]) (wordPhase_neg_coe _)]
  simp [wordPhase_left,wordPhase_right,torusAmp]

/-- No additional graph hypotheses beyond the ordinary Cayley convention;
these words are linear coordinates of the actual local spectral gaps. -/
theorem cayley_laurent_at_time (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:ν→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (t:ℝ) :
    eval (timePhase β t) (collisionLaurent (orbitOrders C) (orbitMap C) w w)=0 ↔
    ∀ x y:G, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 =
    1/(Fintype.card G:ℝ) := by
  rw [eval_collisionLaurent,torusAmp_time _ _ _ _ hw,every_cayley_gap_criterion C h0 hs]

theorem cayley_laurent_two_time (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:ν→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (t u:ℝ) :
    eval (Sum.elim (timePhase β t) (timePhase β u))
      (jointLaurent (orbitOrders C) (orbitMap C) w)=
    (centeredGram (cayleyProb C t) (cayleyProb C u):ℂ) := by
  rw [eval_jointLaurent,torusAmp_time _ _ _ _ hw,torusAmp_time _ _ _ _ hw,
    every_cayley_gap_Gram C h0 hs]

/-- Coordinate existence is proved, not supplied by the caller; the scalar
polynomial uses only the cyclic source and its relation kernel. -/
theorem every_cayley_laurent (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C) :
    ∃ d:ℕ, 0<d ∧ ∃ b:Fin d→RA,
    ∃ w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→Fin d→ℤ,
    LinearIndependent ℚ (fun i=>(b i:ℝ)) ∧
    (∀ t:ℝ,
      eval (timePhase (fun i=>(b i:ℝ)) t)
        (collisionLaurent (orbitOrders C) (orbitMap C) w w)=0 ↔
      ∀ x y:G, ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 =
      1/(Fintype.card G:ℝ)) ∧
    (∀ t u:ℝ, eval (Sum.elim (timePhase (fun i=>(b i:ℝ)) t)
          (timePhase (fun i=>(b i:ℝ)) u))
        (jointLaurent (orbitOrders C) (orbitMap C) w)=
      (centeredGram (cayleyProb C t) (cayleyProb C u):ℂ)) := by
  obtain ⟨d,hd,b,w,hb,hw⟩ := local_gap_coordinates (orbitOrders C) (orbitSteps C)
    (orbitSteps_symm C)
  exact ⟨d,hd,b,w,hb,cayley_laurent_at_time C h0 hs _ w hw,
    cayley_laurent_two_time C h0 hs _ w hw⟩

#print axioms torusAmp_time
#print axioms eval_probLaurent
#print axioms eval_collisionLaurent
#print axioms eval_jointLaurent
#print axioms cayley_laurent_at_time
#print axioms cayley_laurent_two_time
#print axioms every_cayley_laurent
end RelationKernel
