import ExponentFourLayer

/-! Product phase and intrinsic layer flatness for arbitrary connection pairs. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock
variable {G:Type*} [Fintype G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*conj (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

def fullPhase (P:Finset G) (I:Finset (TT G)) (x:G) : ℂ :=
  (∏ s∈P,pairPhase (b x s))*(∏ r∈I,involPhase (b x r.val))
def fullAlpha (P:Finset G) (I:Finset (TT G)) (t:TT G) : ℂ :=
  (∏ s∈P,pairAlpha b t s)*(∏ r∈I,involAlpha b t r)

include badd bunit in
theorem layer_bsumprod {ι:Type*} (s:Finset ι) (f:ι→TT G) (x:G) :
    b (∑ i∈s,f i : TT G).val x = ∏ i∈s,b (f i).val x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.prod_empty]
    exact layer_bzero b badd bunit x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    change b ((f a).val+(∑ i∈s,f i:TT G).val) x=_
    rw [badd,ih]

include badd bsymm bunit h4 in
theorem phase_derivative (P:Finset G) (I:Finset (TT G)) (x:G) (t:TT G) :
    fullPhase b P I (x+t.val)=
      fullPhase b P I x*fullAlpha b P I t*
        b (derivativeMap b badd bunit h4 P I t).val x := by
  unfold fullPhase fullAlpha
  simp_rw [pair_derivative b badd bsymm bunit h4,
    invol_derivative b badd bsymm bunit,Finset.prod_mul_distrib]
  have hm : b (derivativeMap b badd bunit h4 P I t).val x =
      (∏ s∈P,b (pairTerm b badd bunit h4 s t).val x) *
      (∏ r∈I,b (involTerm b badd bunit r t).val x) := by
    change b ((∑ s∈P,pairTerm b badd bunit h4 s t : TT G).val+
      (∑ r∈I,involTerm b badd bunit r t : TT G).val) x=_
    rw [badd,layer_bsumprod b badd bunit,layer_bsumprod b badd bunit]
  rw [hm]
  ring

theorem unit_prod {ι:Type*} (s:Finset ι) (f:ι→ℂ)
    (h:∀ i∈s,f i*conj (f i)=1) :
    (∏ i∈s,f i)*conj (∏ i∈s,f i)=1 := by
  rw [map_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one h

include badd bsymm bunit h4 in
theorem fullPhase_unit (P:Finset G) (I:Finset (TT G)) (x:G) :
    fullPhase b P I x*conj (fullPhase b P I x)=1 := by
  unfold fullPhase
  rw [map_mul]
  have hp := unit_prod P (fun s => pairPhase (b x s))
    (fun s _ => pairPhase_unit _ (layer_root4 b badd bunit h4 x s))
  have hi := unit_prod I (fun r => involPhase (b x r.val))
    (fun r _ => involPhase_unit _ (by rw [bsymm];exact layer_root2 b badd bunit r x))
  linear_combination (∏ r∈I,involPhase (b x r.val))*conj (∏ r∈I,involPhase (b x r.val))*hp + hi

theorem fullAlpha_unit (P:Finset G) (I:Finset (TT G)) (t:TT G) :
    fullAlpha b P I t*conj (fullAlpha b P I t)=1 := by
  unfold fullAlpha
  rw [map_mul]
  have hp := unit_prod P (pairAlpha b t) (by
    intro s hs
    unfold pairAlpha
    split <;> simp)
  have hi := unit_prod I (involAlpha b t) (by
    intro r hr
    unfold involAlpha
    split <;> simp [← pow_two,Complex.I_sq])
  linear_combination (∏ r∈I,involAlpha b t r)*conj (∏ r∈I,involAlpha b t r)*hp+hi

include badd bsymm bsum h4 in
theorem layer_separates (h:G) (ht:h∉twoTorsion) :
    ∃ t:TT G,b t.val h≠1 := by
  classical
  have hn : h+h≠0 := ht
  have hne : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  by_contra! hh
  have hs := bsum (h+h)
  rw [ite_eq_right hn] at hs
  have hterm (x:G) : b (h+h) x=1 := by
    have h := hh (twice h4 x)
    change b (x+x) _ =1 at h
    rw [badd,bsymm x _] at h
    rw [badd,h]
  simp_rw [hterm] at hs
  exact hne (by simpa using hs)

include badd bsymm bunit bsum h4 in
theorem fullPhase_flat_iff (P:Finset G) (I:Finset (TT G)) :
    (∀ z,fourierEnergy b (fullPhase b P I) z=(Fintype.card G:ℂ)) ↔
      Function.Injective (derivativeMap b badd bunit h4 P I) := by
  apply layered_flat_iff b badd bsymm bunit bsum twoTorsion _
    (fullAlpha b P I) (fullPhase b P I)
    (fullPhase_unit b badd bsymm bunit h4 P I) (fullAlpha_unit b P I)
    (fun t x => phase_derivative b badd bsymm bunit h4 P I x t)
  exact layer_separates b badd bsymm bsum h4

#print axioms phase_derivative
#print axioms fullPhase_unit
#print axioms fullAlpha_unit
#print axioms layer_separates
#print axioms fullPhase_flat_iff
end NaturalClock
