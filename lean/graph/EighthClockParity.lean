import EighthClockTranslation

/-! Arbitrary exponent-four Cayley graphs: two odd-eighth probability
profiles and the retained displacement condition for Borel random laws. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (ba:∀ x y z,b (x+y) z=b x z*b y z)
variable (bs:∀ x y,b x y=b y x)
variable (bu:∀ x y,b x y*conj (b x y)=1)
variable (bo:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

include ba bs bu in
theorem lam_neg (S:Finset G) (hs:∀ x∈S,-x∈S) (x:G) :
    CayleyPhysical.lam b S (-x)=CayleyPhysical.lam b S x := by
  unfold CayleyPhysical.lam
  have h : ∀ s:G,b (-x) s=b x (-s) := by
    intro s; rw [layer_bneg b ba bu,bs x (-s),layer_bneg b ba bu,bs s x]
  simp_rw [h]
  have hn:S.image Neg.neg=S := by
    ext z; constructor
    · rintro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact hs y hy
    · intro hz; exact mem_image.mpr ⟨-z,hs z hz,neg_neg _⟩
  rw [← sum_image (f:=fun y=>b x y) neg_injective.injOn,hn]

include ba bs bu in
theorem lam_real (S:Finset G) (hs:∀ x∈S,-x∈S) (x:G) :
    conj (CayleyPhysical.lam b S x)=CayleyPhysical.lam b S x := by
  calc
    conj (CayleyPhysical.lam b S x)=CayleyPhysical.lam b S (-x) := by
      unfold CayleyPhysical.lam
      rw [map_sum]
      apply sum_congr rfl
      intro y _
      exact (layer_bneg b ba bu x y).symm
    _ = _ := lam_neg b ba bs bu S hs x

include ba bs bu in
theorem corr_even (S:Finset G) (hs:∀ x∈S,-x∈S) (t:ℝ) (e:G) :
    physicalCorr b S (-t) e=physicalCorr b S t e := by
  have hn (x:G) : physicalPhase b S t (-x)=physicalPhase b S t x := by
    unfold physicalPhase; rw [lam_neg b ba bs bu S hs]
  have hc (x:G) : physicalPhase b S (-t) x=conj (physicalPhase b S t x) := by
    unfold physicalPhase
    rw [←Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,lam_real b ba bs bu S hs]
    push_cast; congr 1; ring
  unfold physicalCorr correlation
  simp_rw [hc,Complex.conj_conj]
  let E : G ≃ G := (Equiv.addRight e).trans (Equiv.neg G)
  apply (Fintype.sum_equiv E _ _ ?_)
  intro x
  change conj (physicalPhase b S t (x+e))*physicalPhase b S t x=
      physicalPhase b S t (-(x+e)+e)*conj (physicalPhase b S t (-(x+e)))
  rw [show -(x+e)+e= -x by abel,hn,hn]
  ring

variable (P:Finset G) (I:Finset (TT G))
variable (hp:Disjoint P (P.image Neg.neg))
variable (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
variable (hs:∀ x∈connections P I,-x∈connections P I)

include ba bs bu h4 hp hi in
theorem corr_pi_period (t:ℝ) (e:G) :
    physicalCorr b (connections P I) (t+Real.pi) e=physicalCorr b (connections P I) t e := by
  rw [show t+Real.pi=t+Real.pi/2+Real.pi/2 by ring,
    half_shift_corr b ba bs bu h4 P I hp hi,
    half_shift_corr b ba bs bu h4 P I hp hi,← mul_assoc,←pow_two]
  have h : b e (displacement P I)^2=1 := by
    rw [bs e _,pow_two,← ba,displacement_torsion b ba bs bu h4 P I,layer_bzero b ba bu]
  rw [h,one_mul]

include ba bs bu h4 hp hi in
theorem corr_pi_int_period (t:ℝ) (e:G) (k:ℤ) :
    physicalCorr b (connections P I) (t+(k:ℝ)*Real.pi) e=
      physicalCorr b (connections P I) t e := by
  have hh : Function.Periodic (fun t:ℝ=>physicalCorr b (connections P I) t e) Real.pi :=
    fun t=>corr_pi_period b ba bs bu h4 P I hp hi t e
  exact hh.int_mul k t

include ba bs bu h4 hp hi hs in
theorem odd_eighth_corr (t:ℝ) (ht:SwitchClockLogic.locked t) :
    (∀ e:G,physicalCorr b (connections P I) t e=physicalCorr b (connections P I) (Real.pi/8) e) ∨
    (∀ e:G,physicalCorr b (connections P I) t e=
       b e (displacement P I)*physicalCorr b (connections P I) (Real.pi/8) e) := by
  obtain ⟨k,hk⟩:=SwitchClockLogic.locked_iff_eighth t |>.mp ht
  let l:ℤ:=k/4
  have hk' : k=k%4+4*l := by dsimp [l]; omega
  have hbase : t=(2*((k%4:ℤ):ℝ)+1)*Real.pi/8+(l:ℝ)*Real.pi := by
    rw [hk]
    have hc : (k:ℝ)=((k%4:ℤ):ℝ)+4*(l:ℝ) := by exact_mod_cast hk'
    rw [hc]; ring
  have hh (e:G) := corr_pi_int_period b ba bs bu h4 P I hp hi ((2*((k%4:ℤ):ℝ)+1)*Real.pi/8) e l
  have hr:k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases hr with h|h|h|h
  · left; intro e; rw [hbase,hh,h]; push_cast; ring_nf
  · right; intro e; rw [hbase,hh,h]
    norm_num
    rw [show 3*Real.pi/8= -(Real.pi/8)+Real.pi/2 by ring,
      half_shift_corr b ba bs bu h4 P I hp hi,corr_even b ba bs bu _ hs]
  · right; intro e; rw [hbase,hh,h]
    norm_num
    rw [show 5*Real.pi/8=Real.pi/8+Real.pi/2 by ring,
      half_shift_corr b ba bs bu h4 P I hp hi]
  · left; intro e; rw [hbase,hh,h]
    norm_num
    rw [show 7*Real.pi/8= -(Real.pi/8)+Real.pi by ring,
      corr_pi_period b ba bs bu h4 P I hp hi,corr_even b ba bs bu _ hs]

#print axioms corr_even
#print axioms corr_pi_int_period
#print axioms odd_eighth_corr
end EighthClock
