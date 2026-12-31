import ThinQuotientSystematicCut

/-! Reindexing of systematic columns; allows an arbitrary selected basis
and complement with at most as many columns. -/
noncomputable section
open Classical Finset
open scoped BigOperators
namespace ThinQuotient

variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def transposeReindex (D:X→Y→ZMod 2) (e:X≃Y) : X→X→ZMod 2 := fun i j=>D i (e j)

theorem right_reindex (D:X→Y→ZMod 2) (e:X≃Y) (x:X→ZMod 2) (j:X) :
    systRight (transposeReindex D e) x j=systRight D x (e j) := rfl

theorem left_reindex (D:X→Y→ZMod 2) (e:X≃Y) (y:Y→ZMod 2) :
    systLeft (transposeReindex D e) (fun j=>y (e j))=systLeft D y := by
  funext i
  unfold systLeft transposeReindex
  exact Fintype.sum_equiv e _ _ (fun _=>rfl)

theorem allDependent_reindex (D:X→Y→ZMod 2) (e:X≃Y) (h:allDependent D) :
    allDependent (transposeReindex D e) := by
  intro x hx
  obtain ⟨y,hy,hr,hl⟩:=h x hx
  refine ⟨fun j=>y (e j),?_,fun j hj=>hr (e j) hj,?_⟩
  · intro hzero
    apply hy
    funext j
    obtain ⟨l,rfl⟩:=e.surjective j
    exact congrFun hzero l
  · intro i hi
    rw [left_reindex]
    exact hl i hi

def reindexWord (e:X≃Y) (u:X⊕Y→ZMod 2) : X⊕X→ZMod 2 :=
  Sum.elim (fun i=>u (.inl i)) (fun j=>u (.inr (e j)))

theorem reindexWord_injective (e:X≃Y) :
    Function.Injective (reindexWord e) := by
  intro u v h
  funext i
  cases i with
  | inl i=>exact congrFun h (.inl i)
  | inr j=>
    obtain ⟨i,rfl⟩:=e.surjective j
    exact congrFun h (.inr i)

theorem reindexWord_zero (e:X≃Y) : reindexWord e 0=0 := by
  funext i; cases i <;> rfl

theorem cut_reindex_eq (D:X→Y→ZMod 2) (e:X≃Y) (x:X→ZMod 2) :
    reindexWord e (systCut D x)=systCut (transposeReindex D e) x := by
  funext i; cases i <;> rfl

theorem rel_reindex (D:X→Y→ZMod 2) (e:X≃Y) (u:X⊕Y→ZMod 2) :
    systRel (transposeReindex D e) (reindexWord e u) ↔ systRel D u := by
  unfold systRel reindexWord
  have h := left_reindex D e (fun j=>u (.inr j))
  simpa only [Sum.elim_inl,Sum.elim_inr,h]

theorem support_reindex (e:X≃Y) (u v:X⊕Y→ZMod 2) :
    supportedOn (reindexWord e u) (reindexWord e v) ↔ supportedOn u v := by
  constructor
  · intro h j hj
    cases j with
    | inl i=> exact h (.inl i) hj
    | inr j=> obtain ⟨i,rfl⟩:=e.surjective j; exact h (.inr i) hj
  · intro h j hj
    cases j with
    | inl i=>exact h (.inl i) hj
    | inr i=>exact h (.inr (e i)) hj

theorem circuit_reindex (D:X→Y→ZMod 2) (e:X≃Y) (x:X→ZMod 2)
    (h:circuitCut (transposeReindex D e) x) :
    circuitCut D x := by
  refine ⟨?_,?_⟩
  · apply (rel_reindex D e _).mp
    rw [cut_reindex_eq]
    exact h.1
  · intro u hr hs
    have hr':systRel (transposeReindex D e) (reindexWord e u):=(rel_reindex D e u).mpr hr
    have hs':supportedOn (reindexWord e u) (systCut (transposeReindex D e) x):=by
      rw [← cut_reindex_eq]
      exact (support_reindex e u _).mpr hs
    rcases h.2 _ hr' hs' with h0|hc
    · left; apply reindexWord_injective e; rw [h0,reindexWord_zero]
    · right; apply reindexWord_injective e; rw [hc,cut_reindex_eq]

theorem right_card_reindex (D:X→Y→ZMod 2) (e:X≃Y) (x:X→ZMod 2) :
    (maskSupport (systRight (transposeReindex D e) x)).card =
      (maskSupport (systRight D x)).card := by
  have hh:(maskSupport (systRight (transposeReindex D e) x)).map e.toEmbedding =
      maskSupport (systRight D x) := by
    ext j
    obtain ⟨i,rfl⟩:=e.surjective j
    simp [maskSupport,right_reindex,Finset.mem_filter]
    change i ∈ (Finset.univ.filter (fun i=>systRight D x (e i)=1)) ↔ _
    rw [Finset.mem_filter]
    simp
  rw [← hh,Finset.card_map]

theorem syst_dichotomy (D:X→Y→ZMod 2) [Nonempty X]
    (hcard:Fintype.card Y≤Fintype.card X) :
    ∃ x:X→ZMod 2,x≠0 ∧
      (independentCut D x ∨ (circuitCut D x ∧
        ((maskSupport x).card+(maskSupport (systRight D x)).card=2 ∨
         ((maskSupport x).card+(maskSupport (systRight D x)).card)%4=0))) := by
  by_cases hd : allDependent D
  · let e:=Fintype.equivOfCardEq (right_same_card D hd hcard)
    obtain ⟨x,hx,hc,hw⟩:=systematic_minimal_circuit (transposeReindex D e)
      (allDependent_reindex D e hd)
    rw [right_card_reindex D e x] at hw
    exact ⟨x,hx,Or.inr ⟨circuit_reindex D e x hc,hw⟩⟩
  · obtain ⟨x,hx,hi⟩:=not_all_dependent_cut D hd
    exact ⟨x,hx,Or.inl hi⟩

#print axioms syst_dichotomy
#print axioms circuit_reindex
end ThinQuotient
