import WalshPermutationLaw
import WalshPermutationRows

/-! Completing all absent nonzero directions by whole parity fibres.
This avoids choosing small subspaces at each direction: the full fibre
has spectral support only in the zero low row. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

def fullParityFiber {d:ℕ} (p:Bit d) : Finset (V 4 d) :=
  Finset.univ.filter (fun x=>low x=p)

theorem fullParityFiber_image {d:ℕ} (p:Bit d) :
    fullParityFiber p = Finset.univ.image (fun h:Bit d=>walshJoin p h) := by
  classical
  ext x
  constructor
  · intro hx
    have he : low x=p := (Finset.mem_filter.mp hx).2
    obtain ⟨q,hq⟩ := (walshJoinEquiv d).surjective x
    change walshJoin q.1 q.2=x at hq
    have hp:=congrArg low hq
    rw [walshLow_join,he] at hp
    exact Finset.mem_image.mpr ⟨q.2,Finset.mem_univ _,by rw [←hp,hq]⟩
  · intro hx
    obtain ⟨h,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,walshLow_join _ _⟩

theorem fullParityFiber_lam {d:ℕ} (p a h:Bit d) :
    CayleyPhysical.lam ch (fullParityFiber p) (walshJoin a h) =
        if a=0 then (2:ℂ)^d*ch h p else 0 := by
  classical
  unfold CayleyPhysical.lam
  rw [fullParityFiber_image,Finset.sum_image]
  · simp_rw [walsh_ch_join]
    -- Move the h-dependent but y-independent factor out of the sum.
    have he (y:Bit d) : ch (walshLift a) (walshLift p)*ch a y*ch h p=
      ch (walshLift a) (walshLift p)*ch h p*ch a y := by ring
    -- Undo any rearrangement introduced by simp before the factoring step.
    calc
      _ = (ch (walshLift a) (walshLift p)*ch h p)*(∑ y:Bit d,ch a y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y hy; ring
      _ = _ := by
        rw [vector_sum]
        by_cases ha:a=0
        · subst a; have hl : walshLift (0:Bit d)=0 := by funext i; rfl
          rw [hl]
          have hh:ch (0:V 4 d) (walshLift p)=1 := by simp [ch]
          simp [hh,mul_comm]
        · simp [ha]
  · intro x _ y _ he
    have hh : (p,x)=(p,y) := walshJoin_inj he
    exact congrArg Prod.snd hh

def missingParity {d:ℕ} (S:Finset (V 4 d)) : Finset (Bit d) :=
    Finset.univ.filter (fun p=>p≠0∧∀ x∈S,low x≠p)

def completedParity {d:ℕ} (S:Finset (V 4 d)) : Finset (V 4 d) :=
    S ∪ (missingParity S).biUnion fullParityFiber

theorem completedParity_zero_free {d:ℕ} (S:Finset (V 4 d)) (h0:0∉S) :
    0∉completedParity S := by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · exact h0 h
  · obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp h
    have hn := (Finset.mem_filter.mp hp).2.1
    have he := (Finset.mem_filter.mp hx).2
    rw [map_zero] at he
    exact hn he.symm

theorem low_neg_same {d:ℕ} (x:V 4 d) : low (-x)=low x := by
  rw [map_neg]
  funext i
  change -(low x i)=low x i
  generalize low x i=z
  fin_cases z <;> rfl

theorem completedParity_symm {d:ℕ} (S:Finset (V 4 d))
    (hs:∀ x∈S,-x∈S) : ∀ x∈completedParity S,-x∈completedParity S := by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_union_left _ (hs _ h)
  · obtain ⟨p,hp,hx'⟩:=Finset.mem_biUnion.mp h
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [low_neg_same]; exact (Finset.mem_filter.mp hx').2⟩⟩

theorem completedParity_every_nonzero {d:ℕ} (S:Finset (V 4 d)) (p:Bit d) (hp:p≠0) :
    ∃ x∈completedParity S,low x=p := by
  classical
  by_cases h:∃ x∈S,low x=p
  · obtain ⟨x,hx,he⟩:=h; exact ⟨x,Finset.mem_union_left _ hx,he⟩
  · have hp' : p∈missingParity S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,
      fun x hx he=>h ⟨x,hx,he⟩⟩
    refine ⟨walshJoin p 0,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp',?_⟩),
      walshLow_join p 0⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,walshLow_join p 0⟩

theorem completedParity_lam {d:ℕ} (S:Finset (V 4 d)) (a h:Bit d) :
    CayleyPhysical.lam ch (completedParity S) (walshJoin a h) =
        CayleyPhysical.lam ch S (walshJoin a h) +
          ∑ p∈missingParity S,if a=0 then (2:ℂ)^d*ch h p else 0 := by
  classical
  have hd : Disjoint S ((missingParity S).biUnion fullParityFiber) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨p,hp,he⟩:=Finset.mem_biUnion.mp hx'
    exact (Finset.mem_filter.mp hp).2.2 x hx ((Finset.mem_filter.mp he).2)
  have hdd : (missingParity S:Set (Bit d)).PairwiseDisjoint fullParityFiber := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro x hxp hxq
    exact hpq (((Finset.mem_filter.mp hxp).2).symm.trans (Finset.mem_filter.mp hxq).2)
  unfold completedParity CayleyPhysical.lam
  rw [Finset.sum_union hd,Finset.sum_biUnion hdd]
  change CayleyPhysical.lam ch S (walshJoin a h)+
    ∑ p∈missingParity S,CayleyPhysical.lam ch (fullParityFiber p) (walshJoin a h)=_
  simp_rw [fullParityFiber_lam]
  rfl

theorem completedParity_high_nonzero {d:ℕ} (S:Finset (V 4 d)) (a h:Bit d) (ha:a≠0)
    (t:ℝ) :
    SwitchCorrelation.physicalPhase ch (completedParity S) t (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch S t (walshJoin a h) := by
  unfold SwitchCorrelation.physicalPhase
  rw [completedParity_lam]
  simp [ha]

theorem completedParity_marginal_nonzero {d:ℕ} (S:Finset (V 4 d)) (a v:Bit d) (ha:a≠0)
    (t:ℝ) :
    walshHigh (SwitchCorrelation.physicalPhase ch (completedParity S) t) a v=
      walshHigh (SwitchCorrelation.physicalPhase ch S t) a v := by
  unfold walshHigh
  simp_rw [completedParity_high_nonzero S a _ ha t]

#print axioms fullParityFiber_image
#print axioms fullParityFiber_lam
#print axioms completedParity_zero_free
#print axioms completedParity_symm
#print axioms completedParity_every_nonzero
#print axioms completedParity_lam
#print axioms completedParity_high_nonzero
#print axioms completedParity_marginal_nonzero
end NaturalClock
