import IndependentWalshCoordinates
import IndependentWalshScalar
import IndependentWalshLock

/-! Integer spectral decomposition for ordinary inverse-pair connection sets
whose distinct nonzero projected directions are coordinate axes. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
variable {d k:ℕ}

def signedChar (z:ℂ):ℤ := if z=1 then 1 else -1

theorem signedChar_of_square_one (z:ℂ) (hz:z^2=1) : (signedChar z:ℂ)=z := by
  rcases roots_two z hz with h|h <;> norm_num [h,signedChar]

theorem char_ebit (a:V 2 d) (i:Fin d) : ch a (ebit i)=(bsign (a i):ℂ) := by
  rw [bsign_char]
  unfold ch
  rw [Finset.prod_eq_single i]
  · simp [ebit,Pi.single_eq_same]
  · intro j hj hji
    simp [ebit,Pi.single_eq_of_ne hji]
  · simp

theorem label_high_split (a h:V 2 d) (b:V 2 k) (s:M4 d k):
    mixedB (charLabel a h b) s=mixedB (charLabel a 0 b) s*ch h (low s.1) := by
  rw [mixed_label_factor,mixed_label_factor]
  have h0 : ch (0:V 2 d) (low s.1)=1 := by simp [BentFourier.ch]
  rw [h0]
  ring

theorem low_lift (a:V 2 d) : low (lift a)=a := by
  funext i
  have he:=scalar_low_encode (a i) 0
  simpa only [doubleScalar,map_zero,add_zero,low,lift,AddMonoidHom.coe_mk,ZeroHom.coe_mk] using he

theorem double_base (a:V 2 d) (b:V 2 k):
    charLabel a 0 b+charLabel a 0 b=(double a,0) := by
  apply Prod.ext
  · simp only [charLabel,Prod.fst_add,map_zero,add_zero]
    rw [←double_low,low_lift]
  · funext i
    change b i+b i=0
    generalize b i=z
    fin_cases z <;> rfl

theorem base_square (a:V 2 d) (b:V 2 k) (s:M4 d k) (i:Fin d)
    (hs:low s.1=ebit i): mixedB (charLabel a 0 b) s ^ 2=(bsign (a i):ℂ) := by
  rw [pow_two,←mixed_add,double_base]
  change ch (double a) s.1*ch (0:V 2 k) s.2=_
  rw [ch_double,hs,char_ebit]
  simp [BentFourier.ch]

theorem pair_term (a h:V 2 d) (b:V 2 k) (s:M4 d k) (i:Fin d)
    (hs:low s.1=ebit i):
    mixedB (charLabel a h b) s+mixedB (charLabel a h b) (-s) =
      if a i=0 then (2:ℂ)*(bsign (h i):ℂ)*(signedChar (mixedB (charLabel a 0 b) s):ℂ)
      else 0 := by
  rw [mixed_symm _ (-s),layer_bneg mixedB mixed_add mixed_unit,mixed_symm s _,
      label_high_split,hs,char_ebit]
  let z:=mixedB (charLabel a 0 b) s
  let w:ℂ := (bsign (h i):ℂ)
  change z*w+conj (z*w)=if a i=0 then 2*w*(signedChar z:ℂ) else 0
  have hw : w=1 ∨ w= -1 := by unfold w bsign; split <;> simp
  have hwconj : conj w=w := by rcases hw with he|he <;> simp [he]
  have hsq:=base_square a b s i hs
  change z^2=(bsign (a i):ℂ) at hsq
  have hunit : z*conj z=1:=mixed_unit _ _
  rw [map_mul,hwconj,←add_mul]
  by_cases ha:a i=0
  · rw [if_pos ha]
    rw [bsign,if_pos ha,Int.cast_one] at hsq
    have hc:=signedChar_of_square_one z hsq
    rw [hc]
    rcases roots_two z hsq with he|he <;> rw [he] <;> norm_num <;> ring
  · rw [if_neg ha]
    simp [ha,bsign] at hsq
    have hn : z≠0 := fun hz=>by simp [hz] at hunit
    have hzz : z+conj z=0 := by
      apply mul_left_cancel₀ hn
      rw [mul_add,←pow_two,hsq,hunit,mul_zero]
      norm_num
    rw [hzz,zero_mul]

theorem torsion_low_zero (r:TT (M4 d k)): low r.val.1=0 := by
  apply double_inj
  rw [double_low,map_zero]
  exact congrArg Prod.fst r.property

theorem invol_term (a h:V 2 d) (b:V 2 k) (r:TT (M4 d k)):
    mixedB (charLabel a h b) r.val=(signedChar (mixedB (charLabel a 0 b) r.val):ℂ) := by
  rw [label_high_split,torsion_low_zero]
  simp only [show ch h 0=1 by simp [BentFourier.ch],mul_one]
  exact (signedChar_of_square_one _ (by rw [mixed_symm];exact layer_root2 mixedB mixed_add mixed_unit r _)).symm

def basisOffsetWalsh (P:Finset (M4 d k)) (i:Fin d) (a:V 2 d) (b:V 2 k):ℤ :=
  ∑ s∈P.filter (fun s=>low s.1=ebit i), signedChar (mixedB (charLabel a 0 b) s)
def involSpectrum (I:Finset (TT (M4 d k))) (a:V 2 d) (b:V 2 k):ℤ :=
  ∑ r∈I,signedChar (mixedB (charLabel a 0 b) r.val)

theorem ebit_inj : Function.Injective (ebit (d:=d)) := by
  intro i j h
  by_contra hne
  have he:=congrFun h i
  simp [ebit,Pi.single_eq_of_ne hne] at he

theorem basis_spectrum (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hd:∀ s∈P,∃ i:Fin d,low s.1=ebit i)
    (a h:V 2 d) (b:V 2 k):
    CayleyPhysical.lam mixedB (connections P I) (charLabel a h b)=
      (signedSpectrum (involSpectrum I) (basisOffsetWalsh P) a h b:ℂ) := by
  classical
  rw [lam_connections mixedB P I hp hi]
  have hIe : (∑ r∈I,mixedB (charLabel a h b) r.val)=
      ∑ r∈I,(signedChar (mixedB (charLabel a 0 b) r.val):ℂ) :=
    Finset.sum_congr rfl (fun r _=>invol_term a h b r)
  rw [hIe]
  unfold signedSpectrum involSpectrum basisOffsetWalsh
  push_cast
  -- partition by the unique projected direction
  let F := fun s:M4 d k=>mixedB (charLabel a h b) s+mixedB (charLabel a h b) (-s)
  have hpart : ∑ s∈P,F s=∑ i:Fin d, ∑ s∈P.filter (fun s=>low s.1=ebit i),F s := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨j,hj⟩:=hd s hs
    rw [Finset.sum_eq_single j,if_pos hj]
    · intro l hl hlj
      exact if_neg (fun he=>hlj (ebit_inj (he.symm.trans hj)))
    · simp
  change (∑ s∈P,F s)+_=_
  rw [hpart]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  by_cases ha:a i=0
  · rw [if_pos ha]
    calc
      _ = ∑ s∈P.filter (fun s=>low s.1=ebit i),
        2*(bsign (h i):ℂ)*(signedChar (mixedB (charLabel a 0 b) s):ℂ) := by
          apply Finset.sum_congr rfl
          intro s hs
          simp [F,pair_term a h b s i (Finset.mem_filter.mp hs).2,ha]
      _ = _ := by rw [←Finset.mul_sum]; ring
  · rw [if_neg ha,mul_zero]
    apply Finset.sum_eq_zero
    intro s hs
    simp [F,pair_term a h b s i (Finset.mem_filter.mp hs).2,ha]

#print axioms signedChar_of_square_one
#print axioms char_ebit
#print axioms label_high_split
#print axioms low_lift
#print axioms double_base
#print axioms base_square
#print axioms pair_term
#print axioms torsion_low_zero
#print axioms invol_term
#print axioms ebit_inj
#print axioms basis_spectrum
end NaturalClock.IndependentWalsh
