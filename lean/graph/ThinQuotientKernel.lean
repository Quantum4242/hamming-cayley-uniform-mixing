import ThinQuotientPhysical
import DoubleGramQ2

/-! Actual mod-two projection identifies the zero relation kernel for an
independent cut, and restricts the kernel of a circuit cut to its constant
even words and at most two all-odd words. -/
noncomputable section
open Classical Finset BentFourier
open scoped BigOperators
namespace ThinQuotient
open NaturalClock

variable {J:Type*} [Fintype J]
variable {d k:ℕ}

def parityMask (u:J→Fin 4) : J→ZMod 2 := fun j=>((u j).val:ZMod 2)

def halfMask (u:J→Fin 4) : J→ZMod 2 := fun j=>if u j=2 then 1 else 0

def binaryRelation (s:J→M4 d k) (v:J→ZMod 2) : V 2 d :=
    ∑ j, v j • low (s j).1

def independentParity (s:J→M4 d k) : Prop :=
  ∀ v:J→ZMod 2, binaryRelation s v=0→v=0

def circuitParity (s:J→M4 d k) : Prop :=
  (∀ v:J→ZMod 2, binaryRelation s v=0→v=0 ∨ v=1) ∧ binaryRelation s 1=0

theorem relation_projection (s:J→M4 d k) (u:J→Fin 4) :
    low (relationValue s u).1 = binaryRelation s (parityMask u) := by
  unfold relationValue binaryRelation parityMask
  rw [Prod.fst_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  funext i
  change lowScalar ((u j).val • (s j).1 i) = ((u j).val:ZMod 2)*lowScalar ((s j).1 i)
  generalize hu:u j=z
  generalize hx:(s j).1 i=x
  fin_cases z <;> fin_cases x <;> rfl

theorem relation_double (s:J→M4 d k) (u:J→Fin 4)
    (hu:parityMask u=0) :
    (relationValue s u).1 = double (binaryRelation s (halfMask u)) := by
  unfold relationValue binaryRelation halfMask
  rw [Prod.fst_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  funext i
  have h0:=congrFun hu j
  change ((u j).val:ZMod 2)=0 at h0
  change (u j).val • (s j).1 i =
      doubleScalar ((if u j=2 then 1 else 0)*lowScalar ((s j).1 i))
  generalize hz:u j=z at *
  generalize hx:(s j).1 i=x
  fin_cases z
  · fin_cases x <;> rfl
  · exact False.elim ((show (1:ZMod 2)≠0 by decide) h0)
  · fin_cases x <;> rfl
  · exact False.elim ((show (1:ZMod 2)≠0 by decide) h0)

theorem zero_parity_even (u:J→Fin 4) (hu:parityMask u=0) (j:J) :
    u j=0 ∨ u j=2 := by
  have hh:=congrFun hu j
  change ((u j).val:ZMod 2)=0 at hh
  generalize hz:u j=z at *
  fin_cases z
  · exact Or.inl rfl
  · exact False.elim ((show (1:ZMod 2)≠0 by decide) hh)
  · exact Or.inr rfl
  · exact False.elim ((show (1:ZMod 2)≠0 by decide) hh)

theorem one_parity_odd (u:J→Fin 4) (hu:parityMask u=1) (j:J) :
    u j=1 ∨ u j=3 := by
  have hh:=congrFun hu j
  change ((u j).val:ZMod 2)=1 at hh
  generalize hz:u j=z at *
  fin_cases z
  · exact False.elim ((show (0:ZMod 2)≠1 by decide) hh)
  · exact Or.inl rfl
  · exact False.elim ((show (0:ZMod 2)≠1 by decide) hh)
  · exact Or.inr rfl

theorem even_mask_zero (u:J→Fin 4) (hp:parityMask u=0) (hh:halfMask u=0) : u=0 := by
  funext j
  rcases zero_parity_even u hp j with hj|hj
  · exact hj
  · have h:=congrFun hh j
    simp [halfMask,hj] at h

theorem even_mask_one (u:J→Fin 4) (hp:parityMask u=0) (hh:halfMask u=1) : u=fun _=>2 := by
  funext j
  rcases zero_parity_even u hp j with hj|hj
  · have h:=congrFun hh j
    simp [halfMask,hj] at h
  · exact hj

theorem independent_relation_zero (s:J→M4 d k) (h:independentParity s) (u:J→Fin 4)
    (hu:relationValue s u=0) : u=0 := by
  have hp:=relation_projection s u
  rw [hu] at hp
  simp only [Prod.fst_zero,map_zero] at hp
  have hv:=h _ hp.symm
  have hd:=relation_double s u hv
  rw [hu] at hd
  simp only [Prod.fst_zero] at hd
  have hh : binaryRelation s (halfMask u)=0 := double_inj (by rw [← hd,map_zero])
  exact even_mask_zero u hv (h _ hh)

theorem circuit_even_relation (s:J→M4 d k) (h:circuitParity s) (u:J→Fin 4)
    (hu:relationValue s u=0) (hp:parityMask u=0) : u=0 ∨ u=fun _=>2 := by
  have hd:=relation_double s u hp
  rw [hu] at hd
  simp only [Prod.fst_zero] at hd
  have hh : binaryRelation s (halfMask u)=0 := double_inj (by rw [← hd,map_zero])
  rcases h.1 _ hh with hh|hh
  · exact Or.inl (even_mask_zero u hp hh)
  · exact Or.inr (even_mask_one u hp hh)

theorem circuit_relation_shape (s:J→M4 d k) (h:circuitParity s) (u:J→Fin 4)
    (hu:relationValue s u=0) :
    u=0 ∨ u=(fun _=>2) ∨ ∀ j, u j=1 ∨ u j=3 := by
  have hp:=relation_projection s u
  rw [hu] at hp
  simp only [Prod.fst_zero,map_zero] at hp
  rcases h.1 _ hp.symm with hv|hv
  · rcases circuit_even_relation s h u hu hv with hzero|htwo
    · exact Or.inl hzero
    · exact Or.inr (Or.inl htwo)
  · exact Or.inr (Or.inr (one_parity_odd u hv))

theorem relation_zero_word (s:J→M4 d k) : relationValue s 0=0 := by
  unfold relationValue; simp

theorem circuit_double_word (s:J→M4 d k) (h:circuitParity s) :
    relationValue s (fun _=>2)=0 := by
  have hq : parityMask (fun _ : J=> (2:Fin 4))=0 := by funext j; change (2:ZMod 2)=0; decide
  have hh : halfMask (fun _ : J=>(2:Fin 4))=1 := by funext j; simp [halfMask]
  apply Prod.ext
  · rw [relation_double s _ hq,hh,h.2,map_zero]
    rfl
  · unfold relationValue
    rw [Prod.snd_sum]
    apply Finset.sum_eq_zero
    intro j hj
    change (2*1:ℕ) • (s j).2=0
    funext i
    change (2:ℕ) • (s j).2 i=0
    generalize hx:(s j).2 i=x
    fin_cases x <;> rfl

#print axioms relation_projection
#print axioms relation_double
#print axioms zero_parity_even
#print axioms one_parity_odd
#print axioms even_mask_zero
#print axioms even_mask_one
#print axioms independent_relation_zero
#print axioms circuit_even_relation
#print axioms circuit_relation_shape
#print axioms relation_zero_word
#print axioms circuit_double_word
end ThinQuotient
