import WalshPermutationBlockProduct
import WalshPermutationCoeffUnique

/-! All-time clock rigidity of the arbitrarily large all-direction completed
block graphs. The two low rows are inherited from the explicit seed; Fourier
coefficient uniqueness transfers their exact formulas to literal graph input. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

def seedEmpty : Bit 3 := bitOne+bitTwo+bitThree

def seedRowConst (a:Bit 3) : ℂ := ∑ r∈involReps baseEvenThree,ch (walshLift a) r.val

theorem seed_empty_lam (h:Bit 3) :
    CayleyPhysical.lam ch baseEvenThree (walshJoin seedEmpty h)=seedRowConst seedEmpty := by
  rw [walsh_lam baseEvenThree baseEven_symm]
  simp_rw [baseEvenCoeff_eq,seedEmpty,baseEven_rows.1]
  simp [seedRowConst,seedEmpty]

theorem seed_single_lam (h:Bit 3) :
    CayleyPhysical.lam ch baseEvenThree (walshJoin bitOne h)=seedRowConst bitOne+4*ch bitTwo h := by
  classical
  rw [walsh_lam baseEvenThree baseEven_symm]
  have he : (∑ p:Bit 3,(walshCoeff baseEvenThree bitOne p:ℂ)*ch p h)=2*ch bitTwo h := by
    rw [Finset.sum_eq_single bitTwo]
    · rw [baseEvenCoeff_eq,baseEven_rows.2]; simp
    · intro p _ hp; rw [baseEvenCoeff_eq,baseEven_rows.2]; simp [hp]
    · simp
  rw [he]
  unfold seedRowConst
  ring

def blockEmptyLow (b:ℕ) : Bit (b*3) :=
  blockPack (fun _ : Fin b=>seedEmpty)

def blockSingleLow {b:ℕ} (k:Fin b) : Bit (b*3) :=
  blockPack (fun j:Fin b=>if j=k then bitOne else seedEmpty)

theorem block_empty_lam {b:ℕ} (h:Bit (b*3)) :
    CayleyPhysical.lam ch (baseBlockConn b) (walshJoin (blockEmptyLow b) h)=
      ∑ _k:Fin b,seedRowConst seedEmpty := by
  rw [baseBlockConn_lam]
  simp_rw [blockRead_join,blockEmptyLow,blockRead_pack,seed_empty_lam]

theorem block_single_lam {b:ℕ} (k:Fin b) (h:Bit (b*3)) :
    CayleyPhysical.lam ch (baseBlockConn b) (walshJoin (blockSingleLow k) h)=
      (∑ j:Fin b,seedRowConst (if j=k then bitOne else seedEmpty))+
      4*ch (blockEmbed k bitTwo) h := by
  classical
  rw [baseBlockConn_lam]
  simp_rw [blockRead_join,blockSingleLow,blockRead_pack]
  have he (j:Fin b) : CayleyPhysical.lam ch baseEvenThree
      (walshJoin (if j=k then bitOne else seedEmpty) (blockRead h j))=
      seedRowConst (if j=k then bitOne else seedEmpty)+
        (if j=k then 4*ch bitTwo (blockRead h j) else 0) := by
    by_cases hj:j=k
    · simp [hj,seed_single_lam]
    · simp [hj,seed_empty_lam]
  simp_rw [he,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [ch_symm bitTwo, ch_symm (blockEmbed k bitTwo), blockEmbed_ch]
  · intro j _ hj; simp [hj]
  · simp

theorem baseBlock_hasWitness {b:ℕ} (hb:0<b) :
    hasEighthWitness (baseBlockConn b) := by
  let k:Fin b := ⟨0,hb⟩
  let a:=blockEmptyLow b
  let j:=blockSingleLow k
  let p:Bit (b*3):=blockEmbed k bitTwo
  have ha0 : a≠0 := by
    intro he
    have hh:=congrArg (fun x=>blockRead x k) he
    dsimp [a,blockEmptyLow] at hh
    rw [blockRead_pack,blockRead_zero] at hh
    exact (by decide : seedEmpty≠0) hh
  have hj0 : j≠0 := by
    intro he
    have hh:=congrArg (fun x=>blockRead x k) he
    dsimp [j,blockSingleLow] at hh
    rw [blockRead_pack,blockRead_zero] at hh
    simp only [ite_true] at hh
    exact (by decide : bitOne≠0) hh
  have haj : a≠j := by
    intro he
    have hh:=congrArg (fun x=>blockRead x k) he
    dsimp [a,j,blockEmptyLow,blockSingleLow] at hh
    simp_rw [blockRead_pack,ite_true] at hh
    exact (by decide : seedEmpty≠bitOne) hh
  have hp0 : p≠0 := by
    intro he
    have hh:=congrArg (fun x=>blockRead x k) he
    dsimp [p] at hh
    simp only [blockEmbed_read,ite_true,blockRead_zero] at hh
    exact (by decide : bitTwo≠0) hh
  refine ⟨a,j,p,2,ha0,hj0,haj,hp0,?_,Or.inl rfl,?_⟩
  · refine walsh_coeff_unique (baseBlockConn b) (baseBlockConn_symm b) a
      (∑ _k:Fin b,seedRowConst seedEmpty) (fun _=>0) rfl ?_
    intro h
    rw [block_empty_lam]; simp
  · refine walsh_coeff_unique (baseBlockConn b) (baseBlockConn_symm b) j
      (∑ i:Fin b,seedRowConst (if i=k then bitOne else seedEmpty))
      (fun q=>if q=p then 2 else 0) (by simp [hp0.symm]) ?_
    intro h
    rw [block_single_lam]
    have he : (∑ q:Bit (b*3),(if q=p then (2:ℂ) else 0)*ch q h)=2*ch p h := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    push_cast
    rw [he]; change _ = _; ring

theorem completedBlock_all_time_ium {b:ℕ} (hb:0<b) (t:ℝ) :
    (∀ i j:V 4 (b*3), ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(completedParity (baseBlockConn b)):Set (V 4 (b*3)))).adjMatrix ℂ)
      t i j‖^2=(Fintype.card (V 4 (b*3)):ℝ)⁻¹) ↔
    ∃ k:ℤ,t=walshClock 1 k := by
  constructor
  · intro h
    have hz : parityClockCost (completedParity (baseBlockConn b)) t=0 := by
      unfold parityClockCost
      have he : ∀ g:V 4 (b*3),cayleyProb (completedParity (baseBlockConn b)) t g=
          (Fintype.card (V 4 (b*3)):ℝ)⁻¹ := h 0
      simp_rw [he,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      simp only [ZMod.card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      have hc: (4:ℝ)^(b*3)=((2:ℝ)^(b*3))^2 := by
        calc
          _ = ((2:ℝ)^2)^(b*3) := by norm_num
          _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; omega
      rw [hc]
      have hne : (2:ℝ)^(b*3)≠0 := by positivity
      field_simp; ring
    have hle := completedParity_cost_lower (baseBlockConn b) (baseBlockConn_zero b)
      (baseBlockConn_symm b) (baseBlock_hasWitness hb) t
    rw [hz] at hle
    have hcos : Real.cos (4*t)=0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hl : SwitchClockLogic.locked t := by
      unfold SwitchClockLogic.locked
      rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul,hcos]
      norm_num
    obtain ⟨k,hk⟩ := (SwitchClockLogic.locked_iff_eighth t).mp hl
    exact ⟨k,by norm_num [walshClock]; exact hk⟩
  · rintro ⟨k,rfl⟩
    exact (completedBlock_all_direction b hb).2 k

theorem completedBlock_all_borel {b:ℕ} (hb:0<b) (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ i j:V 4 (b*3),(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(completedParity (baseBlockConn b)):Set (V 4 (b*3)))).adjMatrix ℂ)
      t i j‖^2 ∂μ)=(Fintype.card (V 4 (b*3)):ℝ)⁻¹) ↔
      (∀ᵐ t ∂μ,∃ k:ℤ,t=walshClock 1 k) := by
  constructor
  · intro h
    exact completedParity_forces_eighth (baseBlockConn b) (baseBlockConn_zero b)
      (baseBlockConn_symm b) (baseBlock_hasWitness hb) μ (h 0)
  · intro h i j
    have ha : ∀ᵐ t ∂μ,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(completedParity (baseBlockConn b)):Set (V 4 (b*3)))).adjMatrix ℂ)
      t i j‖^2=(Fintype.card (V 4 (b*3)):ℝ)⁻¹ := by
      filter_upwards [h] with t ht
      exact (completedBlock_all_time_ium hb t).mpr ht i j
    rw [integral_congr_ae ha,integral_const]
    simp

#print axioms seed_empty_lam
#print axioms seed_single_lam
#print axioms block_empty_lam
#print axioms block_single_lam
#print axioms baseBlock_hasWitness
#print axioms completedBlock_all_time_ium
#print axioms completedBlock_all_borel
end NaturalClock
