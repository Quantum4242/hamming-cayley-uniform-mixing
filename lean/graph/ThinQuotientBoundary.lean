import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! The boundary-two-times-r combinatorial argument, after putting a binary
self-dual row code in systematic form [I|D]. No finite graph enumeration:
a single row or a pair of intersecting rows yields a small/4-divisible
support-minimal codeword. -/
noncomputable section
open Classical Finset
open scoped BigOperators
namespace ThinQuotient

variable {J : Type*} [Fintype J] [DecidableEq J]

def rightSymm (A B:Finset J) : Finset J := (A \ B) ∪ (B \ A)

theorem rightSymm_card (A B:Finset J) :
    (rightSymm A B).card + 2*(A∩B).card=A.card+B.card := by
  have h1:=Finset.card_sdiff_add_card_inter A B
  have h2:=Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at h2
  unfold rightSymm
  rw [Finset.card_union_of_disjoint (by
    apply Finset.disjoint_left.mpr
    intro x hA hB
    exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1)]
  omega

theorem intersecting_rows (R:J→Finset J) [Nonempty J] (hR:∀ j,2≤(R j).card) :
    ∃ i j, i≠j ∧ (R i∩R j).Nonempty := by
  by_contra! h
  have hd : ((Finset.univ : Finset J):Set J).PairwiseDisjoint R := by
    intro i _ j _ hij
    change Disjoint (R i) (R j)
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact h i j hij
  have hc := Finset.card_biUnion hd
  have hupper : (Finset.univ.biUnion R).card ≤ Fintype.card J :=
    Finset.card_le_univ _
  have hlower : 2*Fintype.card J ≤ ∑ j:J,(R j).card := by
    calc
      _ = ∑ _j:J,(2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hR j)
  have hpos : 0 < Fintype.card J := Fintype.card_pos
  omega

-- A systematic codeword keeps its information support on the left and
-- the parity of the corresponding right rows on the right.
def rightWord (R:J→Finset J) (U:Finset J) : Finset J :=
  Finset.univ.filter (fun x => (U.filter (fun i => x ∈ R i)).card % 2=1)

theorem rightWord_single (R:J→Finset J) (i:J) : rightWord R {i}=R i := by
  ext x
  by_cases h : x ∈ R i <;> simp [rightWord,Finset.filter_singleton,h]

theorem rightWord_pair (R:J→Finset J) (i j:J) (hij:i≠j) :
    rightWord R {i,j}=rightSymm (R i) (R j) := by
  ext x
  by_cases hi : x ∈ R i <;> by_cases hj : x ∈ R j <;>
    simp [rightWord,rightSymm,Finset.filter_insert,Finset.filter_singleton,hi,hj,hij]

def minimalWord (R:J→Finset J) (U:Finset J) : Prop :=
  U.Nonempty ∧ ∀ W:Finset J, W.Nonempty → W⊆U → rightWord R W⊆rightWord R U → W=U

theorem minimal_single (R:J→Finset J) (i:J) : minimalWord R {i} := by
  refine ⟨by simp, ?_⟩
  intro W hw hsub _
  obtain ⟨j,hj⟩:=hw
  have hji : j=i := Finset.mem_singleton.mp (hsub hj)
  rw [hji] at hj
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hj)

theorem minimal_intersecting_pair (R:J→Finset J) (i j:J) (hij:i≠j)
    (hI:(R i∩R j).Nonempty) : minimalWord R {i,j} := by
  refine ⟨by simp, ?_⟩
  intro W hw hsub hright
  obtain ⟨x,hx⟩ := hI
  have hxI := Finset.mem_inter.mp hx
  by_cases hi:i∈W <;> by_cases hj:j∈W
  · apply Finset.Subset.antisymm hsub
    simpa using Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  · have hw' : W={i} := by
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hi)
      intro y hy
      rcases Finset.mem_insert.mp (hsub hy) with hy'|hy'
      · simpa using hy'
      · have hyj:=Finset.mem_singleton.mp hy'
        exact (hj (hyj ▸ hy)).elim
    rw [hw',rightWord_single,rightWord_pair R i j hij] at hright
    have hh := hright hxI.1
    simp [rightSymm,hxI.1,hxI.2] at hh
  · have hw' : W={j} := by
      apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hj)
      intro y hy
      rcases Finset.mem_insert.mp (hsub hy) with hy'|hy'
      · exact (hi (hy' ▸ hy)).elim
      · exact hy'
    rw [hw',rightWord_single,rightWord_pair R i j hij] at hright
    have hh := hright hxI.2
    simp [rightSymm,hxI.1,hxI.2] at hh
  · obtain ⟨y,hy⟩ := hw
    rcases Finset.mem_insert.mp (hsub hy) with hy'|hy'
    · exact (hi (hy' ▸ hy)).elim
    · have hyj:=Finset.mem_singleton.mp hy'
      exact (hj (hyj ▸ hy)).elim

/-- Orthogonality of systematic rows is precisely odd right row cardinality and
even right pair intersection. It yields a support-minimal codeword of weight
two or a positive multiple of four. -/
theorem systematic_obstructing_word (R:J→Finset J) [Nonempty J]
    (hodd:∀ i, (R i).card % 2=1)
    (heven:∀ i j, i≠j→(R i∩R j).card % 2=0) :
    ∃ U:Finset J, minimalWord R U ∧
      (U.card+(rightWord R U).card=2 ∨ (U.card+(rightWord R U).card)%4=0) := by
  by_cases h : ∃ i, (R i).card=1 ∨ ((R i).card+1)%4=0
  · obtain ⟨i,hi⟩:=h
    refine ⟨{i},minimal_single R i,?_⟩
    rw [rightWord_single]
    rcases hi with hi|hi
    · exact Or.inl (by simp [hi])
    · exact Or.inr (by simpa [Nat.add_comm] using hi)
  · push_neg at h
    have h2 (i:J) : 2≤(R i).card := by have ho:=hodd i; have hh:=(h i).1; omega
    have hmod (i:J): (R i).card % 4=1 := by
      have ho:=hodd i; have hh:=(h i).2; omega
    obtain ⟨i,j,hij,hI⟩:=intersecting_rows R h2
    refine ⟨{i,j},minimal_intersecting_pair R i j hij hI,Or.inr ?_⟩
    rw [rightWord_pair R i j hij]
    have hc:=rightSymm_card (R i) (R j)
    have hi:=hmod i
    have hj:=hmod j
    have he:=heven i j hij
    have hn : i ∉ ({j}:Finset J) := by simpa using hij
    rw [Finset.card_insert_of_notMem hn,Finset.card_singleton]
    omega

#print axioms rightSymm_card
#print axioms intersecting_rows
#print axioms rightWord_single
#print axioms rightWord_pair
#print axioms minimal_single
#print axioms minimal_intersecting_pair
#print axioms systematic_obstructing_word
end ThinQuotient
