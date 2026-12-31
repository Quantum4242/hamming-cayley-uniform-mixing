import RelationFiniteLaw

/-! Removing the local scalar energy offsets preserves the entire two-time
collision kernel, not only the zeros of its diagonal. -/
noncomputable section
open Finset Classical AddChar ZMod BentFourier
open scoped BigOperators ComplexConjugate
namespace RelationKernel
variable {ι G : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ι → Type*} [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
variable [∀ i,AddCommGroup (H i)]
variable [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem fiber_scaled (π : (∀ i,H i) →+ G) (a : ∀ i,H i→ℂ) (c : ι→ℂ)
    (g:G) :
    fiberSum π (prodFun fun i x => c i * a i x) g =
      (∏ i,c i)*fiberSum π (prodFun a) g := by
  unfold fiberSum prodFun
  simp only [Finset.prod_mul_distrib,Finset.mul_sum]

theorem prob_scaled (π : (∀ i,H i) →+ G) (a : ∀ i,H i→ℂ) (c : ι→ℂ)
    (hc:∀ i,Complex.normSq (c i)=1) (g:G) :
    prob π (fun i x => c i * a i x) g=prob π a g := by
  rw [prob,fiber_scaled,map_mul,map_prod]
  simp [hc,prob]

theorem jointCollision_scaled (π : (∀ i,H i) →+ G) (a b : ∀ i,H i→ℂ)
    (c d : ι→ℂ) (hc:∀ i,Complex.normSq (c i)=1)
    (hd:∀ i,Complex.normSq (d i)=1) :
    jointCollision π (fun i x=>c i*a i x) (fun i x=>d i*b i x)=
      jointCollision π a b := by
  simp_rw [jointCollision_prob,prob_scaled π a c hc,prob_scaled π b d hd]

variable (orders : ι→ℕ) [∀ i,NeZero (orders i)]
variable (S : ∀ i,Finset (ZMod (orders i)))

def phaseAmp (z : ∀ i,ZMod (orders i)→ℂ) (i : ι) (x : ZMod (orders i)) : ℂ :=
  ∑ k : ZMod (orders i), z i k * ((orders i:ℂ)⁻¹ * chi (k*(-x)))

def gapLambda (i:ι) (k:ZMod (orders i)) : ℂ :=
  localLambda orders S i k - localLambda orders S i 0

def gapAmp (t:ℝ) := phaseAmp orders
  (fun i k => Complex.exp (Complex.I*(t:ℂ)*gapLambda orders S i k))

def anchorPhase (t:ℝ) (i:ι) : ℂ :=
  Complex.exp (Complex.I*(t:ℂ)*localLambda orders S i 0)

theorem localLambda_zero (i:ι) : localLambda orders S i 0=(S i).card := by
  simp [localLambda]

theorem anchorPhase_unit (t:ℝ) (i:ι) : Complex.normSq (anchorPhase orders S t i)=1 := by
  rw [anchorPhase,localLambda_zero,Complex.normSq_eq_norm_sq,Complex.norm_exp]
  have h : (Complex.I*(t:ℂ)*((S i).card:ℂ)).re=0 := by
    simp [Complex.mul_re]
  rw [h,Real.exp_zero,one_pow]

theorem localAmp_gap (t:ℝ) (i:ι) (x:ZMod (orders i)) :
    localAmp orders S t i x=anchorPhase orders S t i*gapAmp orders S t i x := by
  unfold localAmp anchorPhase gapAmp phaseAmp gapLambda
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only

  have he : Complex.I*(t:ℂ)*localLambda orders S i 0 +
      Complex.I*(t:ℂ)*(localLambda orders S i k - localLambda orders S i 0) =
      Complex.I*(t:ℂ)*localLambda orders S i k := by ring
  rw [← he,Complex.exp_add]
  ring

theorem joint_gap (π : CyclicProduct orders →+ G) (t u : ℝ) :
    jointCollision π (localAmp orders S t) (localAmp orders S u)=
    jointCollision π (gapAmp orders S t) (gapAmp orders S u) := by
  have he (v:ℝ) : localAmp orders S v =
      fun i x => anchorPhase orders S v i * gapAmp orders S v i x := by
    funext i x; exact localAmp_gap orders S v i x
  rw [he t,he u]
  exact jointCollision_scaled π _ _ _ _ (anchorPhase_unit orders S t) (anchorPhase_unit orders S u)

theorem every_cayley_gap_criterion (C:Finset G) (h0:0∉C)
    (hs:∀ x∈C,-x∈C) (t:ℝ) :
    jointCollision (orbitMap C) (gapAmp (orbitOrders C) (orbitSteps C) t)
      (gapAmp (orbitOrders C) (orbitSteps C) t)=0 ↔
    ∀ x y:G, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 =
    1/(Fintype.card G:ℝ) := by
  rw [← joint_gap, every_cayley_joint_criterion C h0 hs]

theorem every_cayley_gap_Gram (C:Finset G) (h0:0∉C)
    (hs:∀ x∈C,-x∈C) (t u:ℝ) :
    jointCollision (orbitMap C) (gapAmp (orbitOrders C) (orbitSteps C) t)
      (gapAmp (orbitOrders C) (orbitSteps C) u)=
    (centeredGram (cayleyProb C t) (cayleyProb C u):ℂ) := by
  rw [← joint_gap, every_cayley_joint_Gram C h0 hs]

#print axioms fiber_scaled
#print axioms prob_scaled
#print axioms jointCollision_scaled
#print axioms anchorPhase_unit
#print axioms localAmp_gap
#print axioms joint_gap
#print axioms every_cayley_gap_criterion
#print axioms every_cayley_gap_Gram
end RelationKernel
