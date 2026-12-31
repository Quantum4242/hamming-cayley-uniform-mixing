import IndependentWalshDyadic

/-! Lift an arbitrary binary basis change to an automorphism of the
quaternary character group. Kernel triviality by two successive reductions,
avoiding determinant or Smith normal form. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
variable {d k:ℕ}

theorem low_smul (a:ZMod 4) (x:V 4 d): low (a • x)=lowScalar a • low x := by
  funext i
  change lowScalar (a*x i)=lowScalar a*lowScalar (x i)
  exact map_mul (ZMod.castHom (by decide:2∣4) (ZMod 2)) a (x i)

theorem sum_ebits (a:V 2 d): (∑ i:Fin d,a i • ebit i)=a := by
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [ebit]
  · intro i hi hij
    simp [ebit,Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

def liftBasisHom (E:V 2 d ≃ₗ[ZMod 2] V 2 d): V 4 d →+ V 4 d where
  toFun x:=∑ i:Fin d,x i • lift (E (ebit i))
  map_zero' := by simp
  map_add' x y := by
    simp_rw [Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem low_liftBasisHom (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (x:V 4 d):
    low (liftBasisHom E x)=E (low x) := by
  unfold liftBasisHom
  change low (∑ i:Fin d,x i • lift (E (ebit i)))=_
  rw [map_sum]
  simp_rw [low_smul,low_lift]
  rw [←sum_ebits (low x),map_sum]
  simp_rw [map_smul]
  rfl

theorem liftBasisHom_double (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (x:V 2 d):
    liftBasisHom E (double x)=double (E x) := by
  have h:double x=lift x+lift x:=by rw [←double_low,low_lift]
  rw [h,map_add,←double_low,low_liftBasisHom,low_lift]

theorem liftBasisHom_inj (E:V 2 d ≃ₗ[ZMod 2] V 2 d):
    Function.Injective (liftBasisHom E) := by
  intro x y he
  apply sub_eq_zero.mp
  let z:=x-y
  have hz : liftBasisHom E z=0 := by simp [z,he]
  have hlow : low z=0 := by
    apply E.injective
    rw [←low_liftBasisHom,hz,map_zero,map_zero]
  have hdouble : double (half z)=z:=double_half z hlow
  have h := liftBasisHom_double E (half z)
  rw [hdouble,hz] at h
  have hhalf : half z=0 := by
    apply E.injective
    apply double_inj
    rw [← h,map_zero,map_zero]
  change z=0
  rw [←hdouble,hhalf,map_zero]

def basisLift (E:V 2 d ≃ₗ[ZMod 2] V 2 d):V 4 d ≃+ V 4 d :=
  AddEquiv.ofBijective (liftBasisHom E)
    ⟨liftBasisHom_inj E,Finite.surjective_of_injective (liftBasisHom_inj E)⟩

theorem low_basisLift (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (x:V 4 d):
    low (basisLift E x)=E (low x) := low_liftBasisHom E x

theorem low_basisLift_symm (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (x:V 4 d):
    low ((basisLift E).symm x)=E.symm (low x) := by
  apply E.injective
  rw [LinearEquiv.apply_symm_apply,←low_basisLift,(basisLift E).apply_symm_apply]

def mixedBasisLift (E:V 2 d ≃ₗ[ZMod 2] V 2 d):M4 d k ≃+ M4 d k :=
  AddEquiv.prodCongr (basisLift E) (AddEquiv.refl _)

theorem low_mixedBasisLift_symm (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (x:M4 d k):
    low (((mixedBasisLift E).symm x).1)=E.symm (low x.1) :=
  low_basisLift_symm E x.1

#print axioms low_smul
#print axioms sum_ebits
#print axioms low_liftBasisHom
#print axioms liftBasisHom_double
#print axioms liftBasisHom_inj
#print axioms basisLift
#print axioms low_basisLift_symm
#print axioms low_mixedBasisLift_symm
end NaturalClock.IndependentWalsh
