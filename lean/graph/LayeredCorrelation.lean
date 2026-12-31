import Q1Complete

/-! General finite phase autocorrelation with a layer of character derivatives.
    A single nondegenerate derivative pairing on two-torsion suffices;
    no enumeration of frequency sectors or square-root signs. -/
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

def correlation (f:G→ℂ) (h:G) : ℂ := ∑ x,f (x+h)*conj (f x)

def fourierEnergy (f:G→ℂ) (z:G) : ℂ :=
  energy (fun x => f x*b x z)

include badd bunit in
theorem fourierEnergy_corr (f:G→ℂ) (z:G) :
    fourierEnergy b f z=∑ h,correlation f h*b h z := by
  unfold fourierEnergy
  rw [energy_correlation]
  have hh (h y:G) :
      f (h+y)*b (h+y) z*conj (f y*b y z) =
        (f (y+h)*conj (f y))*b h z := by
    rw [badd,map_mul,add_comm h y]
    calc
      _ = (f (y+h)*conj (f y))*b h z*(b y z*conj (b y z)) := by ring
      _ = _ := by rw [bunit,mul_one]
  simp_rw [hh,← Finset.sum_mul,correlation]

include badd bsymm bsum in
theorem fourier_inversion (c:G→ℂ) (k:G) :
    (∑ z : G,(∑ h : G,c h*b h z)*b (-k) z) =
      (Fintype.card G:ℂ)*c k := by
  classical
  simp_rw [Finset.sum_mul,mul_assoc,← badd]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,bsum,← sub_eq_add_neg,sub_eq_zero]
  simp [mul_comm]

include badd bunit bsymm bsum in
theorem flat_iff_corr (f:G→ℂ) (hf:∀ x,f x*conj (f x)=1) :
    (∀ z,fourierEnergy b f z=(Fintype.card G:ℂ)) ↔
      ∀ h≠0,correlation f h=0 := by
  classical
  have hc0 : correlation f 0=(Fintype.card G:ℂ) := by simp [correlation,hf]
  have hn : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h k hk
    have he := fourier_inversion b badd bsymm bsum (correlation f) k
    simp_rw [← fourierEnergy_corr b badd bunit f,h,← Finset.mul_sum,bsum] at he
    simp [hk,hn] at he
    exact he
  · intro h z
    rw [fourierEnergy_corr b badd bunit]
    rw [Finset.sum_eq_single (0:G)]
    · rw [hc0]
      have h0 := badd 0 0 z
      simp only [zero_add] at h0
      have hb : b 0 z=1 := by
        have hu := bunit 0 z
        have hn' : b 0 z≠0 := by intro he; simp [he] at hu
        apply mul_left_cancel₀ hn'
        simpa [mul_one] using h0.symm
      rw [hb,mul_one]
    · intro h' hh hn'
      rw [h h' hn',zero_mul]
    · simp

variable (T:AddSubgroup G) [Fintype T] (L:T→+T) (α:T→ℂ)
variable (f:G→ℂ)
variable (hf:∀ x,f x*conj (f x)=1)
variable (hα:∀ t, α t*conj (α t)=1)
variable (hder:∀ (t:T) (x:G), f (x+t.val)=f x*α t*b (L t).val x)

include hf hder bsum in
theorem corr_layer (t:T) :
    correlation f t.val=α t*(if L t=0 then (Fintype.card G:ℂ) else 0) := by
  unfold correlation
  have hh (x:G) : f (x+t.val)*conj (f x)=α t*b (L t).val x := by
    rw [hder]
    calc
      _=(f x*conj (f x))*(α t*b (L t).val x) := by ring
      _=_ := by rw [hf,one_mul]
  simp_rw [hh,← Finset.mul_sum,bsum]
  split_ifs <;> simp_all

include hder hα badd bsymm bunit in
theorem corr_transport (t:T) (h:G) :
    correlation f h=b (L t).val h*correlation f h := by
  classical
  have hh (x:G) :
      f ((x+t.val)+h)*conj (f (x+t.val)) =
        b (L t).val h*(f (x+h)*conj (f x)) := by
    rw [show x+t.val+h=x+h+t.val by abel,hder t (x+h),hder t x,map_mul,map_mul]
    rw [bsymm (L t).val (x+h),badd,bsymm x _,bsymm h _]
    calc
      _ = (α t*conj (α t))*(b (L t).val x*conj (b (L t).val x))*
          (b (L t).val h*(f (x+h)*conj (f x))) := by ring
      _ = _ := by rw [hα,bunit,one_mul,one_mul]
  unfold correlation
  rw [Finset.mul_sum]
  simp_rw [← hh]
  exact (Fintype.sum_equiv (Equiv.addRight t.val)
    (fun x:G => f (x+t.val+h)*conj (f (x+t.val)))
    (fun x:G => f (x+h)*conj (f x)) (fun _ => rfl)).symm

include hf hα hder badd bsymm bunit bsum in
theorem layered_flat_iff
    (hsep:∀ h:G,h∉T→∃ t:T,b t.val h≠1) :
    (∀ z,fourierEnergy b f z=(Fintype.card G:ℂ)) ↔ Function.Injective L := by
  rw [flat_iff_corr b badd bsymm bunit bsum f hf]
  have hn : (Fintype.card G:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h
    intro x y hxy
    apply sub_eq_zero.mp
    let t := x-y
    have ht : L t=0 := by simp [t,hxy]
    change t=0
    by_contra hne
    have hh := h t.val (fun h0 => hne (Subtype.ext h0))
    rw [corr_layer b bsum T L α f hf hder t,ite_eq_left ht] at hh
    have hnα : α t≠0 := by intro ha; have hu:=hα t; simp [ha] at hu
    exact (mul_ne_zero hnα hn) hh
  · intro h h' hn'
    by_cases ht : h'∈T
    · let t:T := ⟨h',ht⟩
      have hne : L t≠0 := fun hz => hn' (congrArg Subtype.val (h (hz.trans (map_zero L).symm)))
      exact (corr_layer b bsum T L α f hf hder t).trans (by simp [hne])
    · obtain ⟨u,hu⟩ := hsep h' ht
      obtain ⟨t,ht'⟩ := Finite.surjective_of_injective h u
      have hc := corr_transport b badd bsymm bunit T L α f hα hder t h'
      rw [ht'] at hc
      have hz : (b u.val h'-1)*correlation f h'=0 := by
        rw [sub_mul,one_mul,← hc,sub_self]
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu)

#print axioms fourierEnergy_corr
#print axioms fourier_inversion
#print axioms flat_iff_corr
#print axioms corr_layer
#print axioms corr_transport
#print axioms layered_flat_iff
end NaturalClock
