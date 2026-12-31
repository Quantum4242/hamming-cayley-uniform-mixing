import ThinQuotientSystematic

/-! Binary cut and relation masks for systematic [I | D] columns.
This closes the bridge from the abstract row-code minimum-support argument
to actual independent/circuit cut witnesses. -/
noncomputable section
open Classical Finset
open scoped BigOperators
namespace ThinQuotient

variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def maskSupport {A:Type*} [Fintype A] [DecidableEq A] (x:A→ZMod 2) :
    Finset A := Finset.univ.filter (fun i=>x i=1)

def maskOf {A:Type*} [DecidableEq A] (U:Finset A) : A→ZMod 2 :=
  fun i=>if i∈U then 1 else 0

def supportedOn {A:Type*} (u v:A→ZMod 2) : Prop := ∀ i,v i=0→u i=0

def systCut (D:X→Y→ZMod 2) (x:X→ZMod 2) : X⊕Y→ZMod 2 :=
    Sum.elim x (systRight D x)

def systRel (D:X→Y→ZMod 2) (u:X⊕Y→ZMod 2) : Prop :=
    ∀ i,u (.inl i)=systLeft D (fun j=>u (.inr j)) i

def independentCut (D:X→Y→ZMod 2) (x:X→ZMod 2) : Prop :=
    ∀ u,systRel D u→supportedOn u (systCut D x)→u=0

def circuitCut (D:X→Y→ZMod 2) (x:X→ZMod 2) : Prop :=
    systRel D (systCut D x) ∧
      ∀ u,systRel D u→supportedOn u (systCut D x)→u=0 ∨ u=systCut D x

theorem masks_support_eq {A:Type*} [Fintype A] [DecidableEq A] (u v:A→ZMod 2) :
    supportedOn u v ↔ maskSupport u ⊆ maskSupport v := by
  constructor
  · intro h i hi
    have hu : u i=1 := (Finset.mem_filter.mp hi).2
    rcases zmod2_cases (v i) with hv|hv
    · have hh:=h i hv; rw [hu] at hh; exact (one_ne_zero hh).elim
    · simp [maskSupport,hv]
  · intro h i hv
    rcases zmod2_cases (u i) with hu|hu
    · exact hu
    · have hh:=h (show i∈maskSupport u by simp [maskSupport,hu])
      have hv':v i=1:=(Finset.mem_filter.mp hh).2
      rw [hv] at hv'; exact (zero_ne_one hv').elim

theorem mask_of_support {A:Type*} [Fintype A] [DecidableEq A] (u:A→ZMod 2) :
    maskOf (maskSupport u)=u := by
  funext i
  rcases zmod2_cases (u i) with h|h <;> simp [maskOf,maskSupport,h]

theorem mask_support_of {A:Type*} [Fintype A] [DecidableEq A] (U:Finset A) :
    maskSupport (maskOf U)=U := by
  ext i; by_cases hi:i∈U <;> simp [maskOf,maskSupport,hi]

theorem mask_nonempty_iff {A:Type*} [Fintype A] [DecidableEq A] (u:A→ZMod 2) :
    (maskSupport u).Nonempty ↔ u≠0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    simp [maskSupport,h] at hi
  · intro hn
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hn
    rw [← mask_of_support u,h]
    funext i; simp [maskOf]

theorem zero_left_if_zero_right (D:X→Y→ZMod 2) (u:X⊕Y→ZMod 2)
    (h:systRel D u) (hz:(fun j=>u (.inr j))=0) : u=0 := by
  funext j; cases j with
  | inl i => rw [h i,hz]; simp [systLeft]
  | inr j => exact congrFun hz j

theorem not_all_dependent_cut (D:X→Y→ZMod 2) (h:¬allDependent D) :
    ∃ x:X→ZMod 2,x≠0 ∧ independentCut D x := by
  unfold allDependent at h
  push_neg at h
  obtain ⟨x,hx,h⟩:=h
  refine ⟨x,hx,?_⟩
  intro u hr hs
  let y:Y→ZMod 2 := fun j=>u (.inr j)
  have hy:y=0 := by
    by_contra hy
    obtain ⟨i,hi,hne⟩:=h y hy (fun j hz=>hs (.inr j) hz)
    apply hne
    rw [← hr i]
    exact hs (.inl i) hi
  exact zero_left_if_zero_right D u hr hy

theorem syst_left_right_identity (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) (x:X→ZMod 2) :
    systLeft D (systRight D x)=x := by
  funext i
  unfold systLeft systRight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (l:X) : ∑ j,D i j*(x l*D l j) = x l*∑ j,D i j*D l j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _; ring
  simp_rw [hh,systematic_orthogonality D h hcard]
  simp [unitVec]

theorem syst_right_left_identity (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) (y:Y→ZMod 2) :
    systRight D (systLeft D y)=y := by
  obtain ⟨x,rfl⟩:=right_surjective D h hcard y
  rw [syst_left_right_identity D h hcard]

theorem all_dependent_rel_word (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) (u:X⊕Y→ZMod 2)
    (hu:systRel D u) :
    u=systCut D (fun i=>u (.inl i)) := by
  have hh:(fun i=>u (.inl i))=systLeft D (fun j=>u (.inr j)) := funext hu
  funext z; cases z with
  | inl i=>rfl
  | inr j=>
    change u (.inr j)=systRight D (fun i=>u (.inl i)) j
    rw [hh,syst_right_left_identity D h hcard]

theorem all_dependent_cut_rel (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) (x:X→ZMod 2) :
    systRel D (systCut D x) := by
  intro i
  change x i=systLeft D (systRight D x) i
  rw [syst_left_right_identity D h hcard]

theorem bit_sum_count {A:Type*} [Fintype A] [DecidableEq A] (f:A→ZMod 2) :
    ∑ j,f j = ((maskSupport f).card:ZMod 2) := by
  have hh (j:A):f j=if f j=1 then 1 else 0 := by
    rcases zmod2_cases (f j) with h|h <;> simp [h]
  rw [Finset.sum_congr rfl (fun j _=>hh j),← Finset.sum_filter]
  simp [maskSupport]

theorem zmod2_cast_iff_one (n:ℕ) : (n:ZMod 2)=1 ↔ n%2=1 := by
  constructor
  · intro h
    have hh:=congrArg ZMod.val h
    change n%2=1 at hh
    exact hh
  · intro h
    apply ZMod.val_injective
    change n%2=1
    exact h

theorem zmod2_cast_iff_zero (n:ℕ) : (n:ZMod 2)=0 ↔ n%2=0 := by
  constructor
  · intro h
    have hh:=congrArg ZMod.val h
    simpa [ZMod.val_natCast] using hh
  · intro h
    apply ZMod.val_injective
    simpa [ZMod.val_natCast] using h

variable {X' :Type*} [Fintype X'] [DecidableEq X']

def rowSet (D:X'→X'→ZMod 2) (i:X') : Finset X' := maskSupport (D i)

theorem right_mask_word (D:X'→X'→ZMod 2) (U:Finset X') :
    maskSupport (systRight D (maskOf U))=rightWord (rowSet D) U := by
  ext j
  have hsum : systRight D (maskOf U) j=
    (((U.filter fun i=>j∈rowSet D i).card):ZMod 2) := by
    unfold systRight
    rw [bit_sum_count]
    congr 2
    ext i
    by_cases h:i∈U <;> simp [maskSupport,maskOf,rowSet,h]
  simp [maskSupport,rightWord,hsum,zmod2_cast_iff_one]

theorem row_orthogonality_sizes (D:X'→X'→ZMod 2) (ho:∀ i l:X', (∑ j,D l j*D i j)=unitVec i l) :
    (∀ i,(rowSet D i).card%2=1) ∧ ∀ i l,i≠l→((rowSet D i)∩(rowSet D l)).card%2=0 := by
  have hh (i l:X') : maskSupport (fun j=>D l j*D i j) = rowSet D i∩rowSet D l := by
    ext j
    rcases zmod2_cases (D l j) with h1|h1 <;> rcases zmod2_cases (D i j) with h2|h2 <;> simp [maskSupport,rowSet,h1,h2]
  have hs (i l:X') := bit_sum_count (fun j=>D l j*D i j)
  constructor
  · intro i
    have h:=hs i i
    rw [ho,hh,Finset.inter_self] at h
    simp [unitVec] at h
    exact (zmod2_cast_iff_one _).mp h.symm
  · intro i l hil
    have h:=hs i l
    rw [ho,hh] at h
    simp [unitVec,Ne.symm hil] at h
    exact (zmod2_cast_iff_zero _).mp h.symm

theorem systematic_minimal_circuit (D:X'→X'→ZMod 2) [Nonempty X']
    (h:allDependent D) :
    ∃ x:X'→ZMod 2,x≠0 ∧ circuitCut D x ∧
      ((maskSupport x).card+(maskSupport (systRight D x)).card=2 ∨
       ((maskSupport x).card+(maskSupport (systRight D x)).card)%4=0) := by
  have hcard:Fintype.card X'≤Fintype.card X':=le_rfl
  obtain ⟨hodd,heven⟩:=row_orthogonality_sizes D (systematic_orthogonality D h hcard)
  obtain ⟨U,hU,hweight⟩:=systematic_obstructing_word (rowSet D) hodd heven
  let x:=maskOf U
  have hx:x≠0 := (mask_nonempty_iff x).mp (by rw [show maskSupport x=U from mask_support_of U]; exact hU.1)
  refine ⟨x,hx,⟨all_dependent_cut_rel D h hcard x,?_⟩,?_⟩
  · intro u hr hs
    by_cases h0:u=0
    · exact Or.inl h0
    · right
      have huword:=all_dependent_rel_word D h hcard u hr
      let w:X'→ZMod 2:=fun i=>u (.inl i)
      have hw:w≠0 := by
        intro hzero
        apply h0
        rw [huword]
        change systCut D w=0
        rw [hzero]
        funext j; cases j <;> simp [systCut,systRight]
      have hwL : supportedOn w x := fun i hi=>hs (.inl i) hi
      have hwR : supportedOn (systRight D w) (systRight D x) := by
        intro j hj
        have hh:=hs (.inr j) hj
        rw [huword] at hh; exact hh
      let W:=maskSupport w
      have hW : W.Nonempty := (mask_nonempty_iff w).mpr hw
      have hWL : W⊆U := by
        have hh:maskSupport w⊆maskSupport x:=(masks_support_eq w x).mp hwL
        rw [show maskSupport x=U from mask_support_of U] at hh
        exact hh
      have hWR : rightWord (rowSet D) W⊆rightWord (rowSet D) U := by
        rw [← right_mask_word D W,← right_mask_word D U,show maskOf W=w from mask_of_support w]
        exact (masks_support_eq _ _).mp hwR
      have hWU:=hU.2 W hW hWL hWR
      have hh:w=x := by rw [← mask_of_support w,show maskSupport w=U from hWU]
      exact huword.trans (congrArg (systCut D) hh)
  · rw [show maskSupport x=U from mask_support_of U,right_mask_word D U]
    exact hweight

#print axioms masks_support_eq
#print axioms not_all_dependent_cut
#print axioms syst_left_right_identity
#print axioms all_dependent_rel_word
#print axioms row_orthogonality_sizes
#print axioms systematic_minimal_circuit
end ThinQuotient
