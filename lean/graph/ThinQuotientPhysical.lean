import ThinQuotientFilter

/-! Actual Cayley correlation reduction to the order-four inverse pairs that
cross a binary parity cut. The remaining inverse pairs and every involution
cancel for every real time. -/
noncomputable section
set_option maxHeartbeats 1000000
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace ThinQuotient
open NaturalClock SwitchCorrelation

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (badd:∀ x y z,b (x+y) z=b x z*b y z)
variable (bsymm:∀ x y,b x y=b y x)
variable (bunit:∀ x y,b x y*conj (b x y)=1)
variable (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

def cutPairs (P:Finset G) (e:G) : Finset G := P.filter (fun s => b e s = -1)

include badd bsymm bunit in
theorem spectrum_real (S:Finset G) (hs:∀ x∈S,-x∈S) (a:G) :
    conj (CayleyPhysical.lam b S a)=CayleyPhysical.lam b S a := by
  unfold CayleyPhysical.lam
  rw [map_sum]
  have hn (s:G):conj (b a s)=b a (-s) := by
    rw [bsymm a (-s),layer_bneg b badd bunit,bsymm s a]
  simp_rw [hn]
  apply Finset.sum_bij' (fun x _ => -x) (fun x _ => -x)
  all_goals try (intro x hx; first | exact hs x hx | simp)

include badd bsymm bunit in
theorem spectral_shift_cut (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (e:TT G) (he:∀ r∈I,b e.val r.val=1) (a:G) :
    CayleyPhysical.lam b (connections P I) (a+e.val) -
      CayleyPhysical.lam b (connections P I) a =
      ∑ s∈cutPairs b P e.val, -2*(b a s+conj (b a s)) := by
  simp_rw [lam_connections b P I hp hi,badd]
  have hn (s:G) : b a (-s)=conj (b a s) := by
    rw [bsymm a (-s),layer_bneg b badd bunit,bsymm s a]
  have hen (s:G): b e.val (-s)=b e.val s := by
    rcases roots_two _ (layer_root2 b badd bunit e s) with h|h <;>
      rw [bsymm e.val (-s),layer_bneg b badd bunit,bsymm s e.val,h] <;> simp
  simp_rw [hn,hen]
  have hI : (∑ r∈I,b a r.val * b e.val r.val)=∑ r∈I,b a r.val := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [he r hr,mul_one]
  rw [hI]
  rw [add_sub_add_right_eq_sub]
  -- Distribute the difference across the pair sum.
  rw [← Finset.sum_sub_distrib]
  rw [cutPairs,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  rcases roots_two _ (layer_root2 b badd bunit e s) with h|h <;> rw [h] <;> norm_num <;> ring

include badd bsymm bunit in
theorem physical_corr_cut (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT G) (he:∀ r∈I,b e.val r.val=1) (t:ℝ) :
    physicalCorr b (connections P I) t e.val =
      ∑ a:G,∏ s∈cutPairs b P e.val,
        Complex.exp (-2*Complex.I*(t:ℂ)*(b a s+conj (b a s))) := by
  classical
  unfold physicalCorr NaturalClock.correlation physicalPhase
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Complex.exp_conj, map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,
    spectrum_real b badd bsymm bunit _ hs,← Complex.exp_add]
  have h1 : Complex.I*(t:ℂ)*CayleyPhysical.lam b (connections P I) (a+e.val)+
      -Complex.I*(t:ℂ)*CayleyPhysical.lam b (connections P I) a =
      Complex.I*(t:ℂ)*(CayleyPhysical.lam b (connections P I) (a+e.val)-
      CayleyPhysical.lam b (connections P I) a) := by ring
  rw [h1,spectral_shift_cut b badd bsymm bunit P I hp hi e he a,Finset.mul_sum,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro s hs
  congr 1
  ring

include badd bsymm bunit bsum h4 in
theorem physical_relation_cut (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT G) (he:∀ r∈I,b e.val r.val=1) (t:ℝ) :
    physicalCorr b (connections P I) t e.val =
      (Fintype.card G:ℂ) * ∑ u : (cutPairs b P e.val)→Fin 4,
        if relationValue (fun j : cutPairs b P e.val => j.val) u=0 then relationCoeff t u else 0 := by
  rw [physical_corr_cut b badd bsymm bunit P I hp hi hs e he]
  have hh (a:G) :
      (∏ s∈cutPairs b P e.val,Complex.exp (-2*Complex.I*(t:ℂ)*(b a s+conj (b a s)))) =
      ∏ j:cutPairs b P e.val,Complex.exp (-2*Complex.I*(t:ℂ)*(b a j.val+conj (b a j.val))) := by
    exact (Finset.prod_coe_sort (s:=cutPairs b P e.val) (f:=fun s:G=>Complex.exp (-2*Complex.I*(t:ℂ)*(b a s+conj (b a s))))).symm
  simp_rw [hh]
  exact relation_filter b badd bsymm bunit bsum h4 (fun j : cutPairs b P e.val => j.val) t

#print axioms spectrum_real
#print axioms spectral_shift_cut
#print axioms physical_corr_cut
#print axioms physical_relation_cut
end ThinQuotient
