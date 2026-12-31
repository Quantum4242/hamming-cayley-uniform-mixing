import WalshPermutationBaseThree

/-! Unbounded products of the six-direction three-bit seed, represented
on literal Z4^(3b) coordinates. No assumed product graph spectral data. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

def blockRead {q b:ℕ} (x:V q (b*3)) (i:Fin b) : V q 3 :=
  fun j=>x (finProdFinEquiv (i,j))

def blockPack {q b:ℕ} (x:Fin b→V q 3) : V q (b*3) :=
  fun k=>x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem blockRead_pack {q b:ℕ} (x:Fin b→V q 3) (i:Fin b) :
    blockRead (blockPack x) i=x i := by
  funext j; simp [blockRead,blockPack]

theorem blockPack_read {q b:ℕ} (x:V q (b*3)) :
    blockPack (blockRead x)=x := by
  funext k
  change x (finProdFinEquiv ((finProdFinEquiv.symm k).1,(finProdFinEquiv.symm k).2))=x k
  rw [show ((finProdFinEquiv.symm k).1,(finProdFinEquiv.symm k).2)=finProdFinEquiv.symm k from rfl,Equiv.apply_symm_apply]

theorem blockRead_inj {q b:ℕ} : Function.Injective (blockRead (q:=q) (b:=b)) := by
  intro x y h
  rw [←blockPack_read x,←blockPack_read y,h]

theorem blockRead_zero {q b:ℕ} (i:Fin b) : blockRead (0:V q (b*3)) i=0 := rfl

theorem blockRead_neg {q b:ℕ} (x:V q (b*3)) (i:Fin b) :
    blockRead (-x) i= -blockRead x i := rfl

theorem blockRead_join {b:ℕ} (a h:Bit (b*3)) (i:Fin b) :
    blockRead (walshJoin a h) i=walshJoin (blockRead a i) (blockRead h i) := rfl

theorem blockRead_ch {q b:ℕ} [NeZero q] (x y:V q (b*3)) :
    ch x y=∏ i:Fin b,ch (blockRead x i) (blockRead y i) := by
  unfold ch
  rw [←Fintype.prod_equiv finProdFinEquiv
      (fun p:Fin b×Fin 3=>chi (x (finProdFinEquiv p)*y (finProdFinEquiv p)))
      (fun k=>chi (x k*y k)) (fun _=>rfl),Fintype.prod_prod_type]
  rfl

def blockEmbed {q b:ℕ} (i:Fin b) (s:V q 3) : V q (b*3) :=
  blockPack (Pi.single i s)

theorem blockEmbed_read {q b:ℕ} (i j:Fin b) (s:V q 3) :
    blockRead (blockEmbed i s) j=if j=i then s else 0 := by
  rw [blockEmbed,blockRead_pack,Pi.single_apply]

theorem blockEmbed_inj {q b:ℕ} (i:Fin b) :
    Function.Injective (blockEmbed (q:=q) i) := by
  intro x y h
  have he:=congrArg (fun z=>blockRead z i) h
  simpa [blockEmbed_read] using he

theorem blockEmbed_neg {q b:ℕ} (i:Fin b) (s:V q 3) :
    -blockEmbed i s=blockEmbed i (-s) := by
  apply blockRead_inj
  funext j
  rw [blockRead_neg,blockEmbed_read,blockEmbed_read]
  split_ifs <;> simp

theorem blockEmbed_ch {q b:ℕ} [NeZero q] (x:V q (b*3)) (k:Fin b) (s:V q 3) :
    ch x (blockEmbed k s)=ch (blockRead x k) s := by
  rw [blockRead_ch]
  rw [Finset.prod_eq_single k]
  · simp [blockEmbed_read]
  · intro i hi hne; simp [blockEmbed_read,hne,ch]
  · simp

def baseBlockConn (b:ℕ) : Finset (V 4 (b*3)) :=
  Finset.univ.biUnion (fun k:Fin b=>baseEvenThree.image (blockEmbed k))

theorem baseBlockConn_zero (b:ℕ) : 0∉baseBlockConn b := by
  intro h
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp h
  obtain ⟨s,hs,he⟩:=Finset.mem_image.mp hk
  have hz:=congrArg (fun z=>blockRead z k) he
  simp only [blockEmbed_read,ite_true,blockRead_zero] at hz
  exact baseEven_zero (hz ▸ hs)

theorem baseBlockConn_symm (b:ℕ) : ∀ x∈baseBlockConn b,-x∈baseBlockConn b := by
  intro x hx
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hk
  exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr
    ⟨-s,baseEven_symm _ hs,(blockEmbed_neg k s).symm⟩⟩

theorem baseBlockConn_disjoint {b:ℕ} {k j:Fin b} (hne:k≠j) :
    Disjoint (baseEvenThree.image (blockEmbed k)) (baseEvenThree.image (blockEmbed j)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,hs,he⟩:=Finset.mem_image.mp hx
  obtain ⟨u,hu,he'⟩:=Finset.mem_image.mp hy
  have hh:=congrArg (fun z=>blockRead z k) (he.trans he'.symm)
  simp only [blockEmbed_read,ite_true,if_neg hne] at hh
  exact baseEven_zero (hh ▸ hs)

theorem baseBlockConn_lam {b:ℕ} (x:V 4 (b*3)) :
    CayleyPhysical.lam ch (baseBlockConn b) x =
      ∑ k:Fin b,CayleyPhysical.lam ch baseEvenThree (blockRead x k) := by
  classical
  unfold CayleyPhysical.lam baseBlockConn
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_image (blockEmbed_inj k).injOn]
    simp_rw [blockEmbed_ch]
  · intro k hk j hj hne
    exact baseBlockConn_disjoint hne

theorem baseBlockConn_phase {b:ℕ} (t:ℝ) (x:V 4 (b*3)) :
    SwitchCorrelation.physicalPhase ch (baseBlockConn b) t x =
      ∏ k:Fin b,SwitchCorrelation.physicalPhase ch baseEvenThree t (blockRead x k) := by
  unfold SwitchCorrelation.physicalPhase
  rw [baseBlockConn_lam,Finset.mul_sum,Complex.exp_sum]

def baseBlockPermutation {b:ℕ} (a:Bit (b*3)) : Bit (b*3) :=
    blockPack (fun k=>walshEvenMap baseEvenThree (blockRead a k))

theorem baseBlockPermutation_bijective (b:ℕ) :
    Function.Bijective (baseBlockPermutation (b:=b)) := by
  have hi : Function.Injective (baseBlockPermutation (b:=b)) := by
    intro a c h
    apply blockRead_inj
    funext k
    have he:=congrArg (fun x=>blockRead x k) h
    unfold baseBlockPermutation at he
    simp_rw [blockRead_pack] at he
    exact baseEven_perm.1 he
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩

theorem baseBlock_clock_phase {b:ℕ} (k:ℤ) (a h:Bit (b*3)) :
    SwitchCorrelation.physicalPhase ch (baseBlockConn b) (walshClock 1 k) (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch (baseBlockConn b) (walshClock 1 k) (walshJoin a 0)*
        ch (baseBlockPermutation a) h := by
  rw [baseBlockConn_phase]
  simp_rw [blockRead_join]
  have hprod : (∏ j:Fin b,SwitchCorrelation.physicalPhase ch baseEvenThree (walshClock 1 k)
      (walshJoin (blockRead a j) (blockRead h j)))=
      ∏ j:Fin b,SwitchCorrelation.physicalPhase ch baseEvenThree (walshClock 1 k)
      (walshJoin (blockRead a j) 0)*ch (walshEvenMap baseEvenThree (blockRead a j)) (blockRead h j) := by
    apply Finset.prod_congr rfl
    intro j hj
    exact walsh_graph_clock_phase baseEvenThree baseEven_symm 1 k
      _ (walsh_even_div_two baseEvenThree baseEven_multiplicity_even) _ _
  rw [hprod]
  rw [Finset.prod_mul_distrib]
  -- only the amplitude product is rewritten at the base-zero high label
  have he :
    SwitchCorrelation.physicalPhase ch (baseBlockConn b) (walshClock 1 k) (walshJoin a 0)=
      ∏ j:Fin b,SwitchCorrelation.physicalPhase ch baseEvenThree (walshClock 1 k)
        (walshJoin (blockRead a j) 0) := by
    rw [baseBlockConn_phase]; simp_rw [blockRead_join,blockRead_zero]
  rw [he,blockRead_ch,baseBlockPermutation]
  simp_rw [blockRead_pack]

theorem completedBlock_all_direction (b:ℕ) (hb:0<b) :
    (∀ p:Bit (b*3),p≠0→∃ x∈completedParity (baseBlockConn b),low x=p) ∧
    ∀ k:ℤ,∀ i j:V 4 (b*3), ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(completedParity (baseBlockConn b)):Set (V 4 (b*3)))).adjMatrix ℂ)
      (walshClock 1 k) i j‖^2=(Fintype.card (V 4 (b*3)):ℝ)⁻¹ := by
  refine ⟨fun p hp=>completedParity_every_nonzero _ p hp,?_⟩
  intro k
  exact (completedParity_preserves_permutation (baseBlockConn b) (baseBlockConn_zero b)
    (baseBlockConn_symm b) 1 k (by omega) _ (baseBlock_clock_phase k)).mpr (baseBlockPermutation_bijective b)

#print axioms blockRead_ch
#print axioms blockEmbed_ch
#print axioms baseBlockConn_lam
#print axioms baseBlockConn_phase
#print axioms baseBlockPermutation_bijective
#print axioms baseBlock_clock_phase
#print axioms completedBlock_all_direction
end NaturalClock
