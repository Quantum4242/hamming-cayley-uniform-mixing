import WalshPermutationEvenThree
import WalshPermutationPaddingLock

/-! An explicit six-direction three-bit seed. The exact finite calculation
checks one fixed 64-vertex graph, not a search through graph families. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators
namespace NaturalClock
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

theorem walsh_scalar_sign_neg (z:ZMod 4) : scalarSign4 (-z)=scalarSign4 z := by
  fin_cases z <;> rfl

theorem walsh_dot_neg {d:ℕ} (a x:V 4 d) : dot a (-x)= -dot a x := by
  unfold dot
  simp [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem walsh_full_class_eq (S:Finset (V 4 3)) (hs:∀ x∈S,-x∈S) (p:Bit 3) (hp:p≠0) :
    S.filter (fun x=>low x=p) = walshFiber S p ∪ (walshFiber S p).image Neg.neg := by
  classical
  ext x
  constructor
  · intro hx
    have hxs:= (Finset.mem_filter.mp hx).1
    have hxl:= (Finset.mem_filter.mp hx).2
    have hx' : x∈connections (pairReps S) (involReps S) := by
      rw [connections_eq S hs]; exact hxs
    rcases Finset.mem_union.mp hx' with hx'|hx'
    · rcases Finset.mem_union.mp hx' with hx'|hx'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx',hxl⟩)
      · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx'
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨y,Finset.mem_filter.mpr ⟨hy,by simpa only [low_neg_same] using hxl⟩,rfl⟩)
    · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hx'
      exact False.elim (hp (hxl.symm.trans (walsh_torsion_low r)))
  · intro hx
    rcases Finset.mem_union.mp hx with hx|hx
    · have hx':=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx'.1).1,hx'.2⟩
    · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      have hy':=Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hs y (Finset.mem_filter.mp hy'.1).1,by
        rw [low_neg_same]; exact hy'.2⟩

theorem walsh_full_class_double (S:Finset (V 4 3)) (hs:∀ x∈S,-x∈S) (a p:Bit 3)
    (hp:p≠0) :
    2*walshCoeff S a p =
      ∑ x∈S.filter (fun x=>low x=p),scalarSign4 (dot (walshLift a) x) := by
  classical
  rw [walsh_full_class_eq S hs p hp]
  have hd : Disjoint (walshFiber S p) ((walshFiber S p).image Neg.neg) :=
    (pair_disjoint S).mono (Finset.filter_subset _ _) (Finset.image_subset_image (Finset.filter_subset _ _))
  rw [Finset.sum_union hd,Finset.sum_image neg_injective.injOn]
  simp_rw [walsh_dot_neg,walsh_scalar_sign_neg]
  unfold walshCoeff
  change 2*(∑ x∈walshFiber S p,walshSign (ch (walshLift a) x))=_
  simp_rw [walshSign_computable]
  ring

def bitOne : Bit 3 := ![1,0,0]
def bitTwo : Bit 3 := ![0,1,0]
def bitThree : Bit 3 := ![0,0,1]
def baseDirections : Finset (Bit 3×Bit 3) :=
    {(bitTwo,bitThree),(bitThree,bitOne),(bitOne,bitTwo),
     (bitOne+bitTwo,bitThree),(bitOne+bitThree,bitTwo),(bitTwo+bitThree,bitOne)}

def baseEvenThree : Finset (V 4 3) :=
    baseDirections.biUnion (fun pu=>
      {offsetWord pu.1 0,offsetWord pu.1 pu.2,offsetWord pu.1 pu.1,
        offsetWord pu.1 (pu.2+pu.1)})

def baseEvenCoeff (a p:Bit 3) : ℤ :=
    (∑ x∈baseEvenThree.filter (fun x=>low x=p),scalarSign4 (dot (walshLift a) x))/2

theorem baseEven_zero : 0∉baseEvenThree := by decide

theorem baseEven_symm : ∀ x∈baseEvenThree,-x∈baseEvenThree := by decide

theorem baseEven_no_involutions : ∀ x∈baseEvenThree,low x≠0 := by decide

theorem baseEvenCoeff_eq (a p:Bit 3) : walshCoeff baseEvenThree a p=baseEvenCoeff a p := by
  by_cases hp:p=0
  · subst p
    rw [walshCoeff_zero_direction]
    have he : baseEvenThree.filter (fun x=>low x=0)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact baseEven_no_involutions x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    simp [baseEvenCoeff,he]
  · unfold baseEvenCoeff
    rw [←walsh_full_class_double baseEvenThree baseEven_symm a p hp]
    omega

theorem baseEven_coeff_even : ∀ a p:Bit 3,baseEvenCoeff a p%2=0 := by decide

theorem baseEven_multiplicity_even : ∀ p,Even (walshMultiplicity baseEvenThree p) := by
  intro p
  have he := baseEvenCoeff_eq 0 p
  rw [walshCoeff_zero_row] at he
  have hh := baseEven_coeff_even 0 p
  rw [←he] at hh
  rw [Nat.even_iff]
  omega

def baseEvenPermutation (a:Bit 3) : Bit 3 := walshMap (fun a p=>baseEvenCoeff a p/2) a

theorem baseEven_map_inj : ∀ a b:Bit 3,baseEvenPermutation a=baseEvenPermutation b → a=b := by decide

theorem baseEven_perm : Function.Bijective (walshEvenMap baseEvenThree) := by
  have he : walshEvenMap baseEvenThree=baseEvenPermutation := by
    funext a
    unfold walshEvenMap baseEvenPermutation walshMap
    simp_rw [baseEvenCoeff_eq]
  rw [he]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨baseEven_map_inj,rfl⟩

theorem baseEven_rows :
    (∀ p:Bit 3,baseEvenCoeff (bitOne+bitTwo+bitThree) p=0) ∧
    (∀ p:Bit 3,baseEvenCoeff bitOne p=if p=bitTwo then 2 else 0) := by decide

theorem baseEven_witness : hasEighthWitness baseEvenThree := by
  refine ⟨bitOne+bitTwo+bitThree,bitOne,bitTwo,2,by decide,by decide,by decide,by decide,?_,Or.inl rfl,?_⟩
  · intro q; rw [baseEvenCoeff_eq]; exact baseEven_rows.1 q
  · intro q; rw [baseEvenCoeff_eq]; exact baseEven_rows.2 q

theorem baseEven_clock_all (k:ℤ) :
    ∀ i j:V 4 3, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑baseEvenThree:Set (V 4 3))).adjMatrix ℂ)
      (walshClock 1 k) i j‖^2=(Fintype.card (V 4 3):ℝ)⁻¹ :=
  (walsh_even_three_all_time_ium baseEvenThree baseEven_zero baseEven_symm
    baseEven_multiplicity_even _).mpr ⟨⟨k,rfl⟩,baseEven_perm⟩

#print axioms walsh_full_class_double
#print axioms baseEven_zero
#print axioms baseEven_symm
#print axioms baseEvenCoeff_eq
#print axioms baseEven_multiplicity_even
#print axioms baseEven_perm
#print axioms baseEven_witness
#print axioms baseEven_clock_all
end NaturalClock
