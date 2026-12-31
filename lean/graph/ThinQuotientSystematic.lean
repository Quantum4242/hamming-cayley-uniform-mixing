import ThinQuotientBoundary
import Mathlib.Data.ZMod.Basic

/-! Direct linear-algebra proof of the thin-boundary dichotomy in systematic
coordinates, avoiding a search over bases. A cut with left information x has
right information Dᵀx. A dependent cut has a nonzero right relation y
supported in Dᵀx and with Dy supported in x. -/
noncomputable section
open Classical Finset
open scoped BigOperators
namespace ThinQuotient

variable {X Y:Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def systRight (D:X→Y→ZMod 2) (x:X→ZMod 2) : Y→ZMod 2 := fun j => ∑ i,x i*D i j
def systLeft (D:X→Y→ZMod 2) (y:Y→ZMod 2) : X→ZMod 2 := fun i => ∑ j,D i j*y j

def unitVec {A:Type*} [DecidableEq A] (i:A) : A→ZMod 2 := fun j=>if j=i then 1 else 0

def allDependent (D:X→Y→ZMod 2) : Prop :=
  ∀ x:X→ZMod 2, x≠0 → ∃ y:Y→ZMod 2, y≠0 ∧
    (∀ j,systRight D x j=0→y j=0) ∧
    (∀ i,x i=0→systLeft D y i=0)

theorem unit_ne_zero {A:Type*} [DecidableEq A] (i:A) : unitVec i≠0 := by
  intro h; have h' := congrFun h i; simp [unitVec] at h'

theorem zmod2_cases (z:ZMod 2) : z=0 ∨ z=1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem binary_of_support_unit {A:Type*} [DecidableEq A] (z:A→ZMod 2) (i:A)
    (hn:z≠0) (hz:∀ j,j≠i→z j=0) : z=unitVec i := by
  have hi:z i=1 := by
    rcases (zmod2_cases (z i)) with hi|hi
    · exfalso; apply hn; funext j; by_cases h:j=i <;> simp [h,hi,hz]
    · exact hi
  funext j
  by_cases h:j=i <;> simp [unitVec,h,hi,hz]

theorem right_sub (D:X→Y→ZMod 2) (x z:X→ZMod 2) :
    systRight D (x-z)=systRight D x-systRight D z := by
  funext j
  simp [systRight,sub_mul,Finset.sum_sub_distrib]

theorem left_sub (D:X→Y→ZMod 2) (y z:Y→ZMod 2) :
    systLeft D (y-z)=systLeft D y-systLeft D z := by
  funext i
  simp [systLeft,mul_sub,Finset.sum_sub_distrib]

theorem right_injective (D:X→Y→ZMod 2) (h:allDependent D) :
    Function.Injective (systRight D) := by
  intro x z hz
  by_contra hne
  have hsub:x-z≠0 := sub_ne_zero.mpr hne
  obtain ⟨y,hy,hs,_⟩:=h (x-z) hsub
  apply hy; funext j
  apply hs j
  rw [right_sub,hz,sub_self]
  rfl

theorem right_same_card (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) :
    Fintype.card X=Fintype.card Y := by
  have hh:=Fintype.card_le_of_injective _ (right_injective D h)
  simp only [Fintype.card_fun,ZMod.card] at hh
  exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh) hcard

theorem right_surjective (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) :
    Function.Surjective (systRight D) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨right_injective D h,?_⟩).2
  simp [right_same_card D h hcard]

theorem dot_dual (D:X→Y→ZMod 2) (x:X→ZMod 2) (y:Y→ZMod 2) :
    ∑ i,x i*systLeft D y i = ∑ j,systRight D x j*y j := by
  unfold systLeft systRight
  simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem left_injective (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) :
    Function.Injective (systLeft D) := by
  intro y z hz
  have hn : systLeft D (y-z)=0 := by rw [left_sub,hz,sub_self]
  have he : y-z=0 := by
    funext j
    obtain ⟨x,hx⟩:=right_surjective D h hcard (unitVec j)
    have hh:=dot_dual D x (y-z)
    rw [hn,hx] at hh
    simpa [unitVec] using hh.symm
  exact sub_eq_zero.mp he

theorem left_surjective (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) :
    Function.Surjective (systLeft D) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨left_injective D h hcard,?_⟩).2
  simp [right_same_card D h hcard]

theorem right_unit_value (D:X→Y→ZMod 2) (i:X) (j:Y) :
    systRight D (unitVec i) j=D i j := by simp [systRight,unitVec]

theorem left_unit_value (D:X→Y→ZMod 2) (i:X) (j:Y) :
    systLeft D (unitVec j) i=D i j := by simp [systLeft,unitVec]

theorem row_preimages (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) (i:X) :
    ∃ y:Y→ZMod 2, systLeft D y=unitVec i ∧ ∀ j,D i j=0→y j=0 := by
  obtain ⟨y,hy,hr,hl⟩:=h (unitVec i) (unit_ne_zero i)
  have hly : systLeft D y≠0 := by
    intro hz; apply hy; apply left_injective D h hcard
    rw [hz]
    funext i
    simp [systLeft]
  have hh:=binary_of_support_unit _ i hly (fun j hj=>hl j (by simp [unitVec,hj]))
  exact ⟨y,hh,fun j hz=>hr j (by rwa [right_unit_value])⟩

theorem col_preimage_support (D:X→Y→ZMod 2) (h:allDependent D)
    (j:Y) (x:X→ZMod 2) (hx:systRight D x=unitVec j) :
    ∀ i,x i=0→D i j=0 := by
  have hnx:x≠0 := by intro he; apply unit_ne_zero j; rw [← hx,he]; funext l; simp [systRight]
  obtain ⟨y,hy,hr,hl⟩:=h x hnx
  have hyy:=binary_of_support_unit y j hy (fun l hl=>hr l (by simp [hx,unitVec,hl]))
  intro i hi
  specialize hl i hi
  rwa [hyy,left_unit_value] at hl

theorem systematic_orthogonal_columns (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) :
    ∀ i:X,systLeft D (systRight D (unitVec i))=unitVec i := by
  intro i
  obtain ⟨y,hy,hs⟩:=row_preimages D h hcard i
  suffices hyy:y=systRight D (unitVec i) by rwa [← hyy]
  funext j
  rw [right_unit_value]
  obtain ⟨x,hx⟩:=right_surjective D h hcard (unitVec j)
  have hd:=dot_dual D x y
  rw [hy,hx] at hd
  have hxy:x i=y j := by simpa [unitVec] using hd
  have h1 : D i j=0→y j=0 := hs j
  have h2:y j=0→D i j=0 := by
    intro hz; exact col_preimage_support D h j x hx i (hxy.trans hz)
  rcases (zmod2_cases (y j)) with hz|hz
  · exact hz.trans (h2 hz).symm
  · rcases (zmod2_cases (D i j)) with hd|hd
    · have hcontr := h1 hd
      rw [hz] at hcontr; exact (one_ne_zero hcontr).elim
    · exact hz.trans hd.symm

theorem systematic_orthogonality (D:X→Y→ZMod 2) (h:allDependent D)
    (hcard:Fintype.card Y≤Fintype.card X) :
    ∀ i l:X, (∑ j,D l j*D i j)=unitVec i l := by
  intro i l
  have hh := congrFun (systematic_orthogonal_columns D h hcard i) l
  simpa [systLeft,right_unit_value] using hh

#print axioms right_injective
#print axioms right_same_card
#print axioms right_surjective
#print axioms dot_dual
#print axioms left_injective
#print axioms left_surjective
#print axioms systematic_orthogonal_columns
#print axioms systematic_orthogonality
end ThinQuotient
