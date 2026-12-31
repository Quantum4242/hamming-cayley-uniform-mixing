import RelationPhysical
import Mathlib.GroupTheory.OrderOfElement

/-! A canonical inverse-orbit presentation exists for every ordinary
inverse-closed zero-free finite abelian Cayley connection set. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace RelationKernel

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def orbitReps (S : Finset G) : Finset G :=
  S.filter fun g => Fintype.equivFin G g ≤ Fintype.equivFin G (-g)

abbrev OrbitIdx (S : Finset G) := ↥(orbitReps S)
abbrev orbitOrders (S : Finset G) (i : OrbitIdx S) : ℕ := addOrderOf i.val

instance orbitOrdersNZ (S : Finset G) (i : OrbitIdx S) : NeZero (orbitOrders S i) :=
  ⟨Nat.ne_of_gt (addOrderOf_pos i.val)⟩

theorem rep_mem (S:Finset G) (i:OrbitIdx S) : i.val∈S :=
  (mem_filter.mp i.property).1
theorem rep_min (S:Finset G) (i:OrbitIdx S) :
    Fintype.equivFin G i.val ≤ Fintype.equivFin G (-i.val) :=
  (mem_filter.mp i.property).2

theorem rep_sign_unique (S : Finset G) (i j : OrbitIdx S)
    (h : i.val=j.val ∨ i.val= -j.val) : i=j := by
  apply Subtype.ext
  rcases h with h|h
  · exact h
  · apply (Fintype.equivFin G).injective
    have hi := rep_min S i
    have hj := rep_min S j
    rw [h,neg_neg] at hi
    rw [h]
    exact le_antisymm hi hj

def zHom (g:G) : ZMod (addOrderOf g) →+ G :=
  ZMod.lift (addOrderOf g) ⟨
    { toFun := fun z : ℤ => z • g
      map_zero' := by simp
      map_add' := by
        intro a b
        simp [add_zsmul] }, by
      change (↑(addOrderOf g):ℤ) • g = 0
      simpa only [natCast_zsmul] using addOrderOf_nsmul_eq_zero g⟩

theorem zHom_one (g:G) : zHom g 1=g := by
  unfold zHom
  rw [← Int.cast_one, ZMod.lift_coe]
  simp

theorem zHom_injective (g:G) : Function.Injective (zHom g) := by
  unfold zHom
  rw [ZMod.lift_injective]
  intro m hm
  change m • g=0 at hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm)

def orbitMap (S:Finset G) : CyclicProduct (orbitOrders S) →+ G where
  toFun x := ∑ i, zHom i.val (x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

def orbitSteps (S:Finset G) (i : OrbitIdx S) : Finset (ZMod (orbitOrders S i)) := {1,-1}

theorem orbitSteps_zero (S:Finset G) (h0:0∉S) (i:OrbitIdx S) :
    0∉orbitSteps S i := by
  have hn : (1:ZMod (orbitOrders S i))≠0 := by
    intro h
    have he := ZMod.one_eq_zero_iff.mp h
    change addOrderOf i.val=1 at he
    exact h0 ((AddMonoid.addOrderOf_eq_one_iff.mp he) ▸ rep_mem S i)
  simp [orbitSteps,hn,Ne.symm hn]

theorem orbitSteps_symm (S:Finset G) (i:OrbitIdx S) (x:ZMod (orbitOrders S i))
    (hx:x∈orbitSteps S i) : -x∈orbitSteps S i := by
  simp [orbitSteps] at hx ⊢
  rcases hx with h|h <;> simp [h]

theorem orbitMap_axis (S:Finset G) (i:OrbitIdx S) (z:ZMod (orbitOrders S i)) :
    orbitMap S (axisC (orbitOrders S) i z)=zHom i.val z := by
  change (∑ j,zHom j.val ((axisC (orbitOrders S) i z) j))=_
  rw [Finset.sum_eq_single i]
  · simp [axisC]
  · intro j hj hji
    simp [axisC,Function.update_of_ne hji]
  · simp

theorem orbitMap_sign (S:Finset G) (i:OrbitIdx S) (z:ZMod (orbitOrders S i))
    (hz:z∈orbitSteps S i) :
    orbitMap S (axisC (orbitOrders S) i z)=i.val ∨
      orbitMap S (axisC (orbitOrders S) i z)= -i.val := by
  rw [orbitMap_axis]
  simp [orbitSteps] at hz
  rcases hz with h|h
  · left; rw [h,zHom_one]
  · right; rw [h,map_neg,zHom_one]

theorem orbitMap_inj (S : Finset G) :
    Set.InjOn (orbitMap S) ↑(sourceDirections (orbitOrders S) (orbitSteps S)) := by
  intro x hx y hy he
  obtain ⟨⟨i,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨j,w⟩,hw,rfl⟩ := Finset.mem_image.mp hy
  have hi := orbitMap_sign S i z (Finset.mem_sigma.mp hz).2
  have hj := orbitMap_sign S j w (Finset.mem_sigma.mp hw).2
  have hrep : i=j := by
    apply rep_sign_unique S
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · left; rw [hi,hj] at he; exact he
    · right; rw [hi,hj] at he; exact he
    · right; rw [hi,hj] at he; simpa using congrArg Neg.neg he
    · left; rw [hi,hj] at he; simpa using congrArg Neg.neg he
  subst j
  rw [orbitMap_axis,orbitMap_axis] at he
  rw [zHom_injective _ he]

theorem orbit_target_eq (S : Finset G) (hs:∀ x∈S,-x∈S) :
    targetDirs (orbitOrders S) (orbitMap S) (orbitSteps S)=S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨i,z⟩,hz,rfl⟩ := Finset.mem_image.mp hy
    rcases orbitMap_sign S i z (Finset.mem_sigma.mp hz).2 with h|h
    · rw [h]; exact rep_mem S i
    · rw [h]; exact hs _ (rep_mem S i)
  · intro hx
    rcases le_total (Fintype.equivFin G x) (Fintype.equivFin G (-x)) with h|h
    · let i : OrbitIdx S := ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
      refine Finset.mem_image.mpr ⟨axisC (orbitOrders S) i 1,?_,?_⟩
      · exact Finset.mem_image.mpr ⟨⟨i,1⟩,Finset.mem_sigma.mpr ⟨mem_univ _,by simp [orbitSteps]⟩,rfl⟩
      · rw [orbitMap_axis,zHom_one]
    · let i : OrbitIdx S := ⟨-x,mem_filter.mpr ⟨hs _ hx,by simpa using h⟩⟩
      refine Finset.mem_image.mpr ⟨axisC (orbitOrders S) i (-1),?_,?_⟩
      · exact Finset.mem_image.mpr ⟨⟨i,-1⟩,Finset.mem_sigma.mpr ⟨mem_univ _,by simp [orbitSteps]⟩,rfl⟩
      · rw [orbitMap_axis,map_neg,zHom_one]
        exact neg_neg x

theorem orbitMap_surj (S:Finset G) (hs:∀ x∈S,-x∈S)
    (hgen : AddSubgroup.closure (↑S:Set G)=⊤) : Function.Surjective (orbitMap S) := by
  intro y
  apply AddMonoidHom.mem_range.mp
  have hl : AddSubgroup.closure (↑S:Set G) ≤ (orbitMap S).range := by
    rw [AddSubgroup.closure_le]
    intro x hx
    have hm : x∈targetDirs (orbitOrders S) (orbitMap S) (orbitSteps S) := by simpa [orbit_target_eq S hs] using hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hm
    exact AddMonoidHom.mem_range.mpr ⟨z,rfl⟩
  exact hl (by rw [hgen]; trivial)

/-- Arbitrary finite abelian ordinary Cayley graph, all real times. There is
no user-supplied quotient presentation or phase-flatness hypothesis. -/
theorem every_cayley_joint_criterion (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S) (t:ℝ) :
    jointCollision (orbitMap S) (localAmp (orbitOrders S) (orbitSteps S) t)
      (localAmp (orbitOrders S) (orbitSteps S) t)=0 ↔
    ∀ x y:G, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) t x y‖^2 =
    1/(Fintype.card G:ℝ) := by
  have h := actual_joint_uniform_iff (orbitOrders S) (orbitMap S) (orbitSteps S)
    (orbitSteps_zero S h0) (orbitSteps_symm S) (orbitMap_inj S)
    (by rw [orbit_target_eq S hs]; exact h0) t
  rw [orbit_target_eq S hs] at h
  exact h

#print axioms zHom_injective
#print axioms orbitMap_inj
#print axioms orbit_target_eq
#print axioms orbitMap_surj
#print axioms every_cayley_joint_criterion
end RelationKernel
