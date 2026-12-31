import IndependentWalshConstruction

/-! Actual earliest positive mixing-time expression, and the small-dimensional
singleton construction completing sharpness even when r=0. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge AddChar
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
variable {d:ℕ}

def singleAxisRep (i:Fin d):M4 d 0 := (lift (ebit i),0)
def singleAxisReps (d:ℕ):Finset (M4 d 0) := Finset.univ.image singleAxisRep

theorem singleAxisRep_low (i:Fin d):low (singleAxisRep i).1=ebit i:=low_lift _
theorem singleAxisRep_coord (i:Fin d):(singleAxisRep i).1 i=1 := by
  change liftBit (ebit i i)=1
  simp [ebit,liftBit,show (1:ZMod 2)≠0 by decide]

theorem singleAxisReps_direction (d:ℕ):
    ∀ s∈singleAxisReps d,∃ i:Fin d,low s.1=ebit i := by
  intro s hs
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hs
  exact ⟨i,singleAxisRep_low i⟩

theorem singleAxisReps_disjoint (d:ℕ):
    Disjoint (singleAxisReps d) ((singleAxisReps d).image Neg.neg) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨t,ht,he⟩:=Finset.mem_image.mp ht
  have hs' : s∈(Finset.univ:Finset (Fin d)).image singleAxisRep := hs
  have ht' : t∈(Finset.univ:Finset (Fin d)).image singleAxisRep := ht
  obtain ⟨i,_,his⟩:=Finset.mem_image.mp hs'
  obtain ⟨j,_,hjt⟩:=Finset.mem_image.mp ht'
  have he' : -singleAxisRep j=singleAxisRep i := by rw [his,hjt]; exact he
  have h := congrArg (fun x:M4 d 0=>low x.1) he'
  change low (-(singleAxisRep j).1)=low (singleAxisRep i).1 at h
  rw [map_neg,binary_neg_eq,singleAxisRep_low,singleAxisRep_low] at h
  have hh:=ebit_inj h
  subst j
  have hcoord:=congrArg (fun x:M4 d 0=>x.1 i) he'
  change -(singleAxisRep i).1 i=(singleAxisRep i).1 i at hcoord
  rw [singleAxisRep_coord] at hcoord
  exact (by decide : -(1:ZMod 4)≠1) hcoord

theorem singleAxis_fiber (i:Fin d):
    axisFiber (singleAxisReps d) i={singleAxisRep i} := by
  ext s
  constructor
  · intro hs
    obtain ⟨hmem,hlo⟩:=Finset.mem_filter.mp hs
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hmem
    rw [singleAxisRep_low] at hlo
    have h:=ebit_inj hlo
    subst j
    simp
  · intro hs
    rw [Finset.mem_singleton.mp hs]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,singleAxisRep_low i⟩

theorem singleAxis_walsh (i:Fin d) (a:V 2 d) (b:V 2 0) (ha:a i=0):
    basisOffsetWalsh (singleAxisReps d) i a b=1 := by
  unfold basisOffsetWalsh
  change (∑ s∈axisFiber (singleAxisReps d) i,signedChar (mixedB (charLabel a 0 b) s))=1
  rw [singleAxis_fiber,Finset.sum_singleton]
  have hb : mixedB (charLabel a 0 b) (singleAxisRep i)=1 := by
    unfold mixedB charLabel singleAxisRep
    simp only [map_zero,add_zero]
    change ch (lift a) (lift (ebit i))*ch b 0=1
    rw [lift_axis_char i a ha]
    simp [BentFourier.ch]
  simp [hb,signedChar]

theorem singleAxis_clock (d:ℕ):allAxisClocks (singleAxisReps d) (Real.pi/4) := by
  intro i a b ha
  rw [singleAxis_walsh i a b ha]
  push_cast
  rw [show (4:ℝ)*(Real.pi/4)*1=Real.pi by ring,Real.cos_pi]

theorem singleton_construct_actual (d:ℕ):
    ∃ P:Finset (M4 d 0),Disjoint P (P.image Neg.neg) ∧
      (∀ s∈P,∃ i:Fin d,low s.1=ebit i) ∧
      (∀ x y:M4 d 0, ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(connections P ∅):Set (M4 d 0))).adjMatrix ℂ)
        (Real.pi/4) x y‖^2=(Fintype.card (M4 d 0):ℝ)⁻¹) := by
  let P:=singleAxisReps d
  refine ⟨P,singleAxisReps_disjoint d,singleAxisReps_direction d,?_⟩
  exact (pure_axis_ium_iff P ∅ (singleAxisReps_disjoint d) (by simp)
    (singleAxisReps_direction d) (pairOnly_nonzero P (singleAxisReps_direction d))
    (pairOnly_symm P) _).mpr (singleAxis_clock d)

theorem fastest_clock_bound (P:Finset (M4 d 0))
    (hp:Disjoint P (P.image Neg.neg)) (i:Fin d) (s₀:M4 d 0)
    (hs₀:s₀∈P) (haxis:low s₀.1=ebit i)
    (t:ℝ) (ht:0<t) (hclock:allAxisClocks P t):
    Real.pi/(4*(2:ℝ)^((d-3)/2))≤t := by
  obtain ⟨r,hr,hg,hiff⟩:=axis_dyadic_clock P hp i s₀ hs₀ haxis
  obtain ⟨⟨j,hj⟩,hcompat⟩:=(hiff t).mp hclock
  have hrle : r≤(d-3)/2 := by
    by_cases hr0:r=0
    · simp [hr0]
    · have hb:=sharp_obstruction_axis P hp i r (Nat.pos_of_ne_zero hr0) hcompat hg
      omega
  have hpow : (2:ℝ)^r ≤ (2:ℝ)^((d-3)/2) :=
    pow_le_pow_right₀ (by norm_num) hrle
  have hj0:0≤j := by
    rw [hj] at ht
    have hden : 0<4*(2:ℝ)^r := by positivity
    have hnum : 0<(2*(j:ℝ)+1)*Real.pi := ((div_pos_iff.mp ht).resolve_right (fun h=>not_lt_of_ge hden.le h.2)).1
    have hsign : 0<2*(j:ℝ)+1 := pos_of_mul_pos_left hnum Real.pi_pos.le
    by_contra hh
    have hi:j≤ -1 := by omega
    exact (by nlinarith [show (j:ℝ)≤ -1 by exact_mod_cast hi] : False)
  rw [hj]
  calc
    _ ≤ Real.pi/(4*(2:ℝ)^r) := div_le_div_of_nonneg_left Real.pi_pos.le
      (by positivity) (by linarith)
    _≤_ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hjr:0≤(j:ℝ) := by exact_mod_cast hj0
      nlinarith [mul_nonneg hjr Real.pi_pos.le]

theorem fastest_clock_attained (d:ℕ):
    ∃ P:Finset (M4 d 0),Disjoint P (P.image Neg.neg) ∧
      (∀ s∈P,∃ i:Fin d,low s.1=ebit i) ∧
      (∀ x y:M4 d 0, ‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(connections P ∅):Set (M4 d 0))).adjMatrix ℂ)
        (Real.pi/(4*(2:ℝ)^((d-3)/2))) x y‖^2=(Fintype.card (M4 d 0):ℝ)⁻¹) := by
  by_cases hz:(d-3)/2=0
  · simpa [hz] using singleton_construct_actual d
  · exact bent_construct_actual _ (by omega)

#print axioms singleAxisReps_direction
#print axioms singleAxisReps_disjoint
#print axioms singleAxis_walsh
#print axioms singleton_construct_actual
#print axioms fastest_clock_bound
#print axioms fastest_clock_attained
end NaturalClock.IndependentWalsh
