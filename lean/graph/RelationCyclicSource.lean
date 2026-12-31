import CayleyQuotient
import RelationCollision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Fourier product source with an arbitrary family of cyclic orders and
arbitrary local nonzero connection sets. This strictly contains Hamming
sources and K2/C4 mixtures. -/
noncomputable section
open Finset Classical AddChar ZMod BentFourier
open scoped BigOperators
namespace RelationKernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (orders : ι → ℕ) [∀ i,NeZero (orders i)]

abbrev CyclicProduct := ∀ i, ZMod (orders i)

def axisC (i : ι) (z : ZMod (orders i)) : CyclicProduct orders :=
  Function.update 0 i z

def sourceDirections (S : ∀ i, Finset (ZMod (orders i))) : Finset (CyclicProduct orders) :=
  (Finset.univ.sigma S).image (fun z => axisC orders z.1 z.2)

theorem axisC_inj (S : ∀ i, Finset (ZMod (orders i))) (h0 : ∀ i,0∉S i) :
    Set.InjOn (fun z : Σ i,ZMod (orders i) => axisC orders z.1 z.2)
      ↑(Finset.univ.sigma S) := by
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
  have hi : i=j := by
    by_contra hne
    have he := congrFun h i
    simp [axisC,Function.update_of_ne hne] at he
    exact h0 i (he ▸ (Finset.mem_sigma.mp hx).2)
  subst j
  have he := congrFun h i
  have hxy : x=y := by simpa [axisC] using he
  subst y
  rfl

theorem source_zero (S : ∀ i, Finset (ZMod (orders i))) (h0 : ∀ i,0∉S i) :
    0∉sourceDirections orders S := by
  intro h
  obtain ⟨⟨i,x⟩,hx,he⟩ := Finset.mem_image.mp h
  have hxy : x=0 := by simpa [axisC] using congrFun he i
  exact h0 i (hxy ▸ (Finset.mem_sigma.mp hx).2)

theorem axisC_neg (i : ι) (z : ZMod (orders i)) :
    -axisC orders i z = axisC orders i (-z) := by
  funext j
  by_cases h:j=i
  · subst j
    simp [axisC]
  · simp [axisC,Function.update_of_ne h]

theorem source_symm (S : ∀ i, Finset (ZMod (orders i))) (hs : ∀ i x, x∈S i → -x∈S i) :
    ∀ x, x∈sourceDirections orders S → -x∈sourceDirections orders S := by
  intro x hx
  obtain ⟨⟨i,z⟩,hz,rfl⟩ := Finset.mem_image.mp hx
  rw [axisC_neg]
  exact Finset.mem_image.mpr ⟨⟨i,-z⟩,Finset.mem_sigma.mpr ⟨mem_univ _,hs i z (Finset.mem_sigma.mp hz).2⟩,rfl⟩

def cyclicB (a x : CyclicProduct orders) : ℂ := ∏ i, chi (a i*x i)

theorem cyclicB_add (a x y : CyclicProduct orders) :
    cyclicB orders a (x+y) = cyclicB orders a x * cyclicB orders a y := by
  unfold cyclicB
  simp_rw [Pi.add_apply,mul_add,map_add_eq_mul,Finset.prod_mul_distrib]

theorem cyclicB_symm (a x : CyclicProduct orders) :
    cyclicB orders a x=cyclicB orders x a := by
  unfold cyclicB
  simp_rw [mul_comm]

theorem cyclicB_neg (a x : CyclicProduct orders) :
    cyclicB orders a (-x)=cyclicB orders (-a) x := by
  unfold cyclicB
  simp_rw [Pi.neg_apply,mul_neg,neg_mul]

theorem cyclicB_sum (a : CyclicProduct orders) :
    ∑ x,cyclicB orders a x = if a=0 then (Fintype.card (CyclicProduct orders):ℂ) else 0 := by
  unfold cyclicB
  rw [← Fintype.prod_sum (fun i (x : ZMod (orders i)) => chi (a i*x))]
  simp_rw [scalar_sum]
  by_cases h:a=0
  · subst a
    simp [Fintype.card_pi,ZMod.card,Nat.cast_prod]
  · rw [if_neg h]
    have hex : ∃ i,a i≠0 := by
      by_contra! hh
      apply h
      funext i
      exact hh i
    obtain ⟨i,hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem cyclicB_axis (a : CyclicProduct orders) (i : ι) (z : ZMod (orders i)) :
    cyclicB orders a (axisC orders i z)=chi (a i*z) := by
  unfold cyclicB
  rw [Finset.prod_eq_single i]
  · simp [axisC]
  · intro j hj hji
    simp [axisC,Function.update_of_ne hji]
  · simp

def localLambda (S : ∀ i,Finset (ZMod (orders i))) (i : ι) (a : ZMod (orders i)) : ℂ :=
  ∑ z∈S i, chi (a*z)

theorem source_spectrum (S : ∀ i,Finset (ZMod (orders i))) (h0:∀ i,0∉S i)
    (a : CyclicProduct orders) :
    CayleyPhysical.lam (cyclicB orders) (sourceDirections orders S) a =
      ∑ i,localLambda orders S i (a i) := by
  unfold CayleyPhysical.lam sourceDirections localLambda
  rw [Finset.sum_image (axisC_inj orders S h0),Finset.sum_sigma]
  simp_rw [cyclicB_axis]

def localAmp (S : ∀ i,Finset (ZMod (orders i))) (t : ℝ) (i : ι) (x : ZMod (orders i)) : ℂ :=
  ∑ k : ZMod (orders i), Complex.exp (Complex.I*(t:ℂ)*localLambda orders S i k) *
    ((orders i:ℂ)⁻¹ * chi (k*(-x)))

theorem source_evolution (S : ∀ i,Finset (ZMod (orders i))) (h0:∀ i,0∉S i)
    (t : ℝ) (x : CyclicProduct orders) :
    CyclePilotMatrix.evolution (CayleyPhysical.adj (sourceDirections orders S)) t 0 x =
      prodFun (localAmp orders S t) x := by
  rw [CayleyPhysical.evolution_entry (cyclicB orders) (cyclicB_add orders)
    (cyclicB_symm orders) (cyclicB_neg orders) (cyclicB_sum orders)]
  simp_rw [CayleyPhysical.F,CayleyPhysical.G,source_spectrum orders S h0]
  have h (k : CyclicProduct orders) :
      cyclicB orders k 0 * Complex.exp (Complex.I*(t:ℂ)*∑ i,localLambda orders S i (k i)) *
        ((Fintype.card (CyclicProduct orders):ℂ)⁻¹ * cyclicB orders k (-x)) =
      ∏ i, Complex.exp (Complex.I*(t:ℂ)*localLambda orders S i (k i)) *
        ((orders i:ℂ)⁻¹ * chi (k i*(-x i))) := by
    simp only [cyclicB,Pi.zero_apply,mul_zero,map_zero_eq_one,Finset.prod_const_one,one_mul,
      Pi.neg_apply,Fintype.card_pi,ZMod.card,Nat.cast_prod]
    rw [Finset.mul_sum,Complex.exp_sum]
    simp [Finset.prod_mul_distrib,Finset.prod_inv_distrib,mul_assoc]
  simp_rw [h]
  unfold prodFun localAmp
  rw [Fintype.prod_sum]

#print axioms axisC_inj
#print axioms source_zero
#print axioms source_symm
#print axioms cyclicB_sum
#print axioms source_spectrum
#print axioms source_evolution
end RelationKernel
