import WalshPermutationIncidenceLocal

/-! Actual ordinary graph to four-offset local incidence bridge. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators
namespace NaturalClock
set_option maxHeartbeats 500000

def walshFiber (S:Finset (V 4 3)) (p:Bit 3) : Finset (V 4 3) :=
  (pairReps S).filter (fun x=>low x=p)

def walshOffset (x:V 4 3) : Bit 3 := ((walshJoinEquiv 3).symm x).2

def walshOffsets (S:Finset (V 4 3)) (p:Bit 3) : Finset (Bit 3) :=
  (walshFiber S p).image walshOffset

theorem walshOffset_join {x:V 4 3} {p:Bit 3} (hp:low x=p) :
    walshJoin p (walshOffset x)=x := by
  have h := (walshJoinEquiv 3).apply_symm_apply x
  change walshJoin (((walshJoinEquiv 3).symm x).1) (walshOffset x)=x at h
  have hh:=congrArg low h
  rw [walshLow_join,hp] at hh
  rw [←hh,h]

theorem walshOffset_injOn (S:Finset (V 4 3)) (p:Bit 3) :
    Set.InjOn walshOffset (↑(walshFiber S p):Set (V 4 3)) := by
  intro x hx y hy he
  have hxp : low x=p := (Finset.mem_filter.mp hx).2
  have hyp : low y=p := (Finset.mem_filter.mp hy).2
  rw [←walshOffset_join hxp,←walshOffset_join hyp,he]

theorem walshJoin_neg_offset (p h:Bit 3) :
    walshJoin p (h+p)= -walshJoin p h := by
  apply eq_neg_of_add_eq_zero_left
  unfold walshJoin
  rw [map_add]
  have hd : double p=walshLift p+walshLift p := by
    simpa only [walshLift_low] using (double_low (walshLift p))
  have hh : h+h=0 := by
    funext i; change h i+h i=0; generalize h i=z; fin_cases z <;> decide
  have hh' : double h+double h=0 := by rw [←map_add,hh,map_zero]
  rw [hd]
  calc
    _ = ((walshLift p+walshLift p)+(walshLift p+walshLift p))+
      (double h+double h) := by abel
    _ = 0 := by rw [walsh_exp4,hh',add_zero]

theorem walshOffsets_no_pair (S:Finset (V 4 3)) (p h:Bit 3)
    (hh:h∈walshOffsets S p) : h+p∉walshOffsets S p := by
  intro hh'
  obtain ⟨x,hx,hex⟩:=Finset.mem_image.mp hh
  obtain ⟨y,hy,hey⟩:=Finset.mem_image.mp hh'
  have hxp:low x=p := (Finset.mem_filter.mp hx).2
  have hyp:low y=p := (Finset.mem_filter.mp hy).2
  have hxy : y= -x := by
    rw [←walshOffset_join hyp,hey,walshJoin_neg_offset,←hex,walshOffset_join hxp]
  have hx':x∈pairReps S := (Finset.mem_filter.mp hx).1
  have hy':y∈pairReps S := (Finset.mem_filter.mp hy).1
  exact Finset.disjoint_left.mp (pair_disjoint S) hy'
    (Finset.mem_image.mpr ⟨x,hx',hxy.symm⟩)

theorem walshOffsets_card (S:Finset (V 4 3)) (p:Bit 3) :
    (walshOffsets S p).card=walshMultiplicity S p := by
  unfold walshOffsets walshMultiplicity walshFiber
  exact Finset.card_image_of_injOn (walshOffset_injOn S p)

theorem walshFiber_zero (S:Finset (V 4 3)) : walshFiber S 0=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hl : low x=0 := (Finset.mem_filter.mp hx).2
  have hx':x∈pairReps S := (Finset.mem_filter.mp hx).1
  have he : x+x=0 := by rw [←double_low,hl,map_zero]
  have hn : -x=x := (eq_neg_of_add_eq_zero_left he).symm
  have hh := (Finset.mem_filter.mp hx').2
  rw [hn] at hh
  exact (lt_irrefl _) hh

theorem walshCoeff_zero_direction (S:Finset (V 4 3)) (a:Bit 3) :
    walshCoeff S a 0=0 := by
  unfold walshCoeff
  change (∑ x∈walshFiber S 0,walshSign (ch (walshLift a) x))=0
  rw [walshFiber_zero]; simp

theorem walshCoeff_local (S:Finset (V 4 3)) (a p:Bit 3) :
    walshCoeff S a p=localSigned p (walshOffsets S p) a := by
  unfold localSigned walshOffsets
  rw [Finset.sum_image (walshOffset_injOn S p)]
  unfold walshCoeff
  apply Finset.sum_congr rfl
  intro x hx
  have he:low x=p := (Finset.mem_filter.mp hx).2
  rw [offsetWord_join,walshOffset_join he,walshSign_computable]

def walshColumn (S:Finset (V 4 3)) (p:Bit 3) : Finset (Bit 3) :=
  Finset.univ.filter (fun a=>a≠0∧walshCoeff S a p≠0)

theorem walshColumn_zero (S:Finset (V 4 3)) :
    walshColumn S 0=∅ := by
  simp [walshColumn,walshCoeff_zero_direction]

theorem walshColumn_local (S:Finset (V 4 3)) (p:Bit 3) :
    walshColumn S p=localActive p (walshOffsets S p) := by
  ext a
  simp [walshColumn,localActive,walshCoeff_local]

theorem walsh_local_geometry (S:Finset (V 4 3)) (p:Bit 3) (hp:p≠0)
    (h:Even (walshMultiplicity S p)) :
    (walshMultiplicity S p≤4 ∧
      (walshColumn S p).card=(if walshMultiplicity S p=2 then 1 else 0) ∧
      ∀ a:Bit 3,a∈walshColumn S p → walshCoeff S a p=2 ∨ walshCoeff S a p= -2) := by
  have he : (walshOffsets S p).card%2=0 := by
    rw [walshOffsets_card]
    obtain ⟨k,hk⟩:=h
    omega
  have hh := local_four_offset_geometry p (walshOffsets S p)
      ⟨hp,fun x hx=>walshOffsets_no_pair S p x hx,he⟩
  rw [←walshColumn_local,walshOffsets_card] at hh
  simpa only [←walshCoeff_local] using hh

theorem walshCoeff_zero_row (S:Finset (V 4 3)) (p:Bit 3) :
    walshCoeff S 0 p=(walshMultiplicity S p:ℤ) := by
  rw [walshCoeff_local,localSigned_zero_row,walshOffsets_card]

#print axioms walshOffset_join
#print axioms walshOffset_injOn
#print axioms walshJoin_neg_offset
#print axioms walshOffsets_no_pair
#print axioms walshCoeff_zero_direction
#print axioms walshCoeff_local
#print axioms walsh_local_geometry
#print axioms walshCoeff_zero_row
end NaturalClock
