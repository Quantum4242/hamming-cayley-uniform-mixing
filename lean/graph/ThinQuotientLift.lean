import ThinQuotientBasis
import ThinQuotientGramLock

/-! Lifting a projected cut through any binary linear map cannot create a
new relation. A projected circuit lifts to a circuit or to independent
columns, and the same support size is retained. -/
noncomputable section
open Classical Finset BentFourier Module
open scoped BigOperators
namespace ThinQuotient
open NaturalClock

variable {J:Type*} [Fintype J] [DecidableEq J] {d k:ℕ}
variable {W:Type*} [AddCommGroup W] [Module (ZMod 2) W]

def supportExtend (v:J→ZMod 2) (u:(maskSupport v)→ZMod 2) : J→ZMod 2 :=
  fun j => if h:j∈maskSupport v then u ⟨j,h⟩ else 0

theorem supportExtend_on (v:J→ZMod 2) (u:(maskSupport v)→ZMod 2) :
    supportedOn (supportExtend v u) v := by
  intro j hj; simp [supportExtend,maskSupport,hj]

theorem extend_reads (v:J→ZMod 2) (u:(maskSupport v)→ZMod 2) (j:maskSupport v) :
    supportExtend v u j.val=u j := by
  simp [supportExtend,j.property]

theorem extend_relation (s:J→M4 d k) (ρ:V 2 d→ₗ[ZMod 2] W)
    (v:J→ZMod 2) (u:(maskSupport v)→ZMod 2)
    (hu:binaryRelation (fun j:maskSupport v=>s j.val) u=0) :
    familyRel (fun j=>ρ (low (s j).1)) (supportExtend v u) := by
  unfold familyRel
  have hh : ∑ j:J,supportExtend v u j • ρ (low (s j).1) =
      ∑ j:maskSupport v,u j • ρ (low (s j.val).1) := by
    rw [← Finset.sum_subset (Finset.subset_univ (maskSupport v))
      (fun j _ hj=>by simp [supportExtend,hj])]
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    rw [extend_reads]
  rw [hh]
  simp_rw [← map_smul]
  rw [← map_sum]
  change ρ (binaryRelation (fun j:maskSupport v=>s j.val) u)=0
  rw [hu,map_zero]

theorem extend_zero_restrict (v:J→ZMod 2) (u:(maskSupport v)→ZMod 2)
    (h:supportExtend v u=0) : u=0 := by
  funext j
  have hh:=congrFun h j.val
  rwa [extend_reads] at hh

theorem extend_mask_restrict (v:J→ZMod 2) (u:(maskSupport v)→ZMod 2)
    (h:supportExtend v u=v) : u=1 := by
  funext j
  have hh:=congrFun h j.val
  rw [extend_reads] at hh
  exact hh.trans (Finset.mem_filter.mp j.property).2

theorem independent_lift (s:J→M4 d k) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2)
    (h:familyIndependent (fun j=>ρ (low (s j).1)) l) :
    independentParity (fun j:maskSupport (familyCut (fun j=>ρ (low (s j).1)) l)=>s j.val) := by
  intro u hu
  let v:=familyCut (fun j=>ρ (low (s j).1)) l
  apply extend_zero_restrict v u
  exact h _ (extend_relation s ρ v u hu) (supportExtend_on v u)

theorem circuit_lift (s:J→M4 d k) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2)
    (h:familyCircuit (fun j=>ρ (low (s j).1)) l) :
    independentParity (fun j:maskSupport (familyCut (fun j=>ρ (low (s j).1)) l)=>s j.val) ∨
    circuitParity (fun j:maskSupport (familyCut (fun j=>ρ (low (s j).1)) l)=>s j.val) := by
  let v:=familyCut (fun j=>ρ (low (s j).1)) l
  let p:=fun j:maskSupport v=>s j.val
  have hh : ∀ u,binaryRelation p u=0→u=0 ∨ u=1 := by
    intro u hu
    rcases h.2 _ (extend_relation s ρ v u hu) (supportExtend_on v u) with h0|h1
    · exact Or.inl (extend_zero_restrict v u h0)
    · exact Or.inr (extend_mask_restrict v u h1)
  change independentParity p ∨ circuitParity p
  by_cases h1:binaryRelation p 1=0
  · exact Or.inr ⟨hh,h1⟩
  · left
    intro u hu
    rcases hh u hu with h0|h'
    · exact h0
    · exact (h1 (h' ▸ hu)).elim

theorem parity_equiv_relation {A B:Type*} [Fintype A] [Fintype B]
    (e:A≃B) (s:B→M4 d k) (u:A→ZMod 2) :
    binaryRelation (s∘e) u = binaryRelation s (u∘e.symm) := by
  unfold binaryRelation
  exact Fintype.sum_equiv e _ _ (fun j=>by simp)

theorem independent_equiv {A B:Type*} [Fintype A] [Fintype B]
    (e:A≃B) (s:B→M4 d k) (h:independentParity s) :
    independentParity (s∘e) := by
  intro u hu
  have hh := h (u∘e.symm) (by rwa [← parity_equiv_relation e s u])
  funext i
  have hh':=(congrFun hh (e i))
  simpa using hh'

theorem circuit_equiv {A B:Type*} [Fintype A] [Fintype B]
    (e:A≃B) (s:B→M4 d k) (h:circuitParity s) :
    circuitParity (s∘e) := by
  refine ⟨?_,?_⟩
  · intro u hu
    rcases h.1 (u∘e.symm) (by rwa [← parity_equiv_relation e s u]) with hh|hh
    · left; funext i; simpa using congrFun hh (e i)
    · right; funext i; simpa using congrFun hh (e i)
  · rw [parity_equiv_relation]
    exact h.2

#print axioms independent_lift
#print axioms circuit_lift
#print axioms independent_equiv
#print axioms circuit_equiv
end ThinQuotient
