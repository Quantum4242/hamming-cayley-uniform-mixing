import CayleyCorrelationLaw
import SwitchClockLogic

/-! Translation of physical Fourier correlations at the half-period.
This uses the literal exponent-four Cayley adjacency, with arbitrary
inverse-pair and involution connections, not a fixed finite seed. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock

variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (b:G→G→ℂ)
variable (ba:∀ x y z,b (x+y) z=b x z*b y z)
variable (bs:∀ x y,b x y=b y x)
variable (bu:∀ x y,b x y*conj (b x y)=1)
variable (h4:∀ x:G,(x+x)+(x+x)=0)

def displacement (P:Finset G) (I:Finset (TT G)) : G :=
  (∑ s∈P,(s+s))+(∑ r∈I,r.val)

def globalFactor (P:Finset G) (I:Finset (TT G)) : ℂ :=
  (-1)^P.card*Complex.I^I.card

theorem globalFactor_unit (P:Finset G) (I:Finset (TT G)) :
    globalFactor P I * conj (globalFactor P I)=1 := by
  unfold globalFactor
  rw [Complex.mul_conj,← Complex.sq_norm,norm_mul,norm_pow,norm_pow]
  simp

theorem half_pair (z:ℂ) (hz:z^4=1) :
    Complex.exp (Complex.I*((Real.pi/2:ℝ):ℂ)*(z+conj z))= -z^2 := by
  have hh: Complex.I*((Real.pi/2:ℝ):ℂ)=2*clockC := by
    unfold clockC; push_cast; ring
  rw [hh,show 2*clockC*(z+conj z)=2*(clockC*(z+conj z)) by ring,
    two_mul,Complex.exp_add,← pow_two]
  change pairPhase z ^ 2 = -z^2
  rcases roots_four z hz with h|h|h|h <;> rw [h] <;>
    simp [pair_one,pair_negone,pair_I,pair_negI,Complex.I_sq]

theorem half_involution (z:ℂ) (hz:z^2=1) :
    Complex.exp (Complex.I*((Real.pi/2:ℝ):ℂ)*z)=Complex.I*z := by
  have hh: Complex.I*((Real.pi/2:ℝ):ℂ)=2*clockC := by
    unfold clockC; push_cast; ring
  rw [hh]
  rcases roots_two z hz with h|h <;> rw [h]
  · simp [exp_clock_double]
  · rw [show 2*clockC*(-1)= -2*clockC by ring,exp_clock_negdouble]; ring

include ba bs bu in
theorem bicharacter_sum {X:Type*} (s:Finset X) (f:X→G) (x:G) :
    b x (∑ y∈s,f y)=∏ y∈s,b x (f y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bs x 0,layer_bzero b ba bu]
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,bs x _,ba,bs (f a) x,bs (∑ y∈s,f y) x,ih]

include ba bs bu h4 in
theorem half_phase (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val)) (x:G) :
    physicalPhase b (connections P I) (Real.pi/2) x =
      globalFactor P I*b x (displacement P I) := by
  unfold physicalPhase
  rw [lam_connections b P I hp hi,mul_add,Complex.exp_add,Finset.mul_sum,
    Finset.mul_sum,Complex.exp_sum,Complex.exp_sum]
  have hneg (s:G) : b x (-s)=conj (b x s) := by
    rw [bs x (-s),layer_bneg b ba bu,bs s x]
  simp_rw [hneg,half_pair _ (layer_root4 b ba bu h4 x _)]
  have hinv (r:TT G): (b x r.val)^2=1 := by rw [bs x r.val]; exact layer_root2 b ba bu r x
  simp_rw [half_involution _ (hinv _)]
  have hp2 (s:G) : b x (s+s)=(b x s)^2 := by rw [bs x _,ba,bs s x,pow_two]
  unfold globalFactor displacement
  rw [bs x _,ba,bs _ x,bs (∑ r∈I,r.val) x]
  rw [bicharacter_sum b ba bs bu,bicharacter_sum b ba bs bu]
  have hn (s:G) : -(b x s)^2=(-1:ℂ)*(b x s)^2 := by ring
  simp_rw [hp2,hn,Finset.prod_mul_distrib,Finset.prod_const]
  ring

include ba bs bu h4 in
theorem displacement_torsion (P:Finset G) (I:Finset (TT G)) :
    displacement P I+displacement P I=0 := by
  unfold displacement
  have hp : (∑ s∈P,(s+s))+(∑ s∈P,(s+s))=0 := by
    rw [← Finset.sum_add_distrib]; simp [h4]
  have hi : (∑ r∈I,r.val)+(∑ r∈I,r.val)=0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero (fun r _=>r.property)
  rw [show (∑ s∈P,(s+s))+(∑ r∈I,r.val)+((∑ s∈P,(s+s))+(∑ r∈I,r.val))=
    ((∑ s∈P,(s+s))+(∑ s∈P,(s+s)))+((∑ r∈I,r.val)+(∑ r∈I,r.val)) by abel,hp,hi,zero_add]

theorem phase_time_add (S:Finset G) (t u:ℝ) (x:G) :
    physicalPhase b S (t+u) x = physicalPhase b S t x * physicalPhase b S u x := by
  unfold physicalPhase
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

include ba bs bu h4 in
theorem half_shift_corr (P:Finset G) (I:Finset (TT G))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val)) (t:ℝ) (e:G) :
    physicalCorr b (connections P I) (t+Real.pi/2) e =
      b e (displacement P I)*physicalCorr b (connections P I) t e := by
  unfold physicalCorr correlation
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [phase_time_add,phase_time_add,half_phase b ba bs bu h4 P I hp hi,
    half_phase b ba bs bu h4 P I hp hi,ba,map_mul,map_mul]
  calc
    _ = b e (displacement P I) *
        (physicalPhase b (connections P I) t (x+e)*conj (physicalPhase b (connections P I) t x)) *
        (globalFactor P I*conj (globalFactor P I)) *
        (b x (displacement P I)*conj (b x (displacement P I))) := by ring
    _ = _ := by rw [globalFactor_unit,bu,mul_one,mul_one]

#print axioms half_phase
#print axioms displacement_torsion
#print axioms half_shift_corr
end EighthClock
