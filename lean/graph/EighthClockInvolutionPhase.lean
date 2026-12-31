import EighthClockRankOneGraph
import InvolutionMomentXor

/-! Adding any ordinary involution subset changes only a low-row phase.
The integer phase difference is exactly the moment used for the inverse
design, modulo four. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 700000

def invCount (I:Finset (Bit d)) (a:Bit d) : ℤ :=
  ∑ r∈I,bitInt (dot a r)

def addInvolution (S:Finset (V 4 d)) (I:Finset (Bit d)) : Finset (V 4 d) :=
  S ∪ I.image double

def invPhase (I:Finset (Bit d)) (a:Bit d) : ℂ :=
  Complex.exp (Complex.I*((Real.pi/8:ℝ):ℂ)*((I.card:ℂ)-2*(invCount I a:ℂ)))

theorem invCount_mod (I:Finset (Bit d)) (a:Bit d) :
    (invCount I a:ZMod 4)=Moment.phaseMoment I a := by
  unfold invCount Moment.phaseMoment
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  change (bitInt (dot a r):ZMod 4)=Moment.bitLift (dot a r)
  by_cases h:dot a r=0 <;> simp [bitInt,Moment.bitLift,h]

theorem invSign_sum (I:Finset (Bit d)) (a:Bit d) :
    ∑ r∈I,ch a r=(I.card:ℂ)-2*(invCount I a:ℂ) := by
  unfold invCount;push_cast
  have hh (r:Bit d):ch a r=1-2*(bitInt (dot a r):ℂ) := by
    rw [walshBinary_cast];by_cases h:dot a r=0 <;> simp [bsign,bitInt,h] <;> ring
  simp_rw [hh,Finset.sum_sub_distrib,←Finset.mul_sum]
  simp

theorem invPhase_unit (I:Finset (Bit d)) (a:Bit d) :
    invPhase I a*conj (invPhase I a)=1 := by
  unfold invPhase
  rw [Complex.mul_conj,←Complex.sq_norm,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]

theorem involution_phase_scaling (S:Finset (V 4 d)) (I:Finset (Bit d))
    (hd:Disjoint S (I.image double)) (a h:Bit d) :
    physicalPhase ch (addInvolution S I) (Real.pi/8) (walshJoin a h)=
      physicalPhase ch S (Real.pi/8) (walshJoin a h)*invPhase I a := by
  unfold physicalPhase addInvolution CayleyPhysical.lam
  rw [Finset.sum_union hd,Finset.sum_image (double_inj (d:=d)).injOn]
  simp_rw [walsh_ch_double,walshLow_join]
  rw [invSign_sum,mul_add,Complex.exp_add]
  rfl

theorem lowRow_inv_scaling (S:Finset (V 4 d)) (I:Finset (Bit d))
    (hd:Disjoint S (I.image double)) (a v:Bit d) :
    lowRow (physicalPhase ch (addInvolution S I) (Real.pi/8)) v a=
      lowRow (physicalPhase ch S (Real.pi/8)) v a*invPhase I a := by
  unfold lowRow walshHigh
  simp_rw [involution_phase_scaling S I hd]
  -- isolate the common factor of the row
  have hh (h:Bit d):physicalPhase ch S (Real.pi/8) (walshJoin a h)*invPhase I a*ch h v=
      physicalPhase ch S (Real.pi/8) (walshJoin a h)*ch h v*invPhase I a:=by ring
  -- the right-hand multiplication distributes over the sum
  simp_rw [hh,←Finset.sum_mul]
  ring

def eighthRoot (j:ℤ) : ℂ := Complex.exp (Complex.I*(Real.pi:ℂ)/4*(j:ℂ))

theorem eighthRoot_add (i j:ℤ) : eighthRoot (i+j)=eighthRoot i*eighthRoot j := by
  unfold eighthRoot;rw [←Complex.exp_add];congr 1;push_cast;ring

theorem invPhase_pair_ratio (I:Finset (Bit d)) (a b:Bit d) :
    invPhase I b*conj (invPhase I a)=eighthRoot (-(invCount I b-invCount I a)) := by
  unfold invPhase eighthRoot
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp only [map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal,Complex.conj_natCast,map_intCast,map_ofNat]
  push_cast
  ring

theorem eighthRoot_real_zero_iff (j:ℤ) : (eighthRoot j).re=0 ↔ (j:ZMod 4)=2 := by
  have he : (eighthRoot j).re=Real.cos ((j:ℝ)*Real.pi/4) := by
    unfold eighthRoot
    rw [show Complex.I*(Real.pi:ℂ)/4*(j:ℂ)=(((j:ℝ)*Real.pi/4:ℝ):ℂ)*Complex.I by push_cast;ring,Complex.exp_re]
    simp [Complex.mul_re,Complex.mul_im]
  rw [he,Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    have hpi:Real.pi≠0:=Real.pi_ne_zero
    have hh: ((j:ℝ)-(4*(k:ℝ)+2))*Real.pi=0 := by linear_combination 4*hk
    have hj:(j:ℝ)=4*(k:ℝ)+2 := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hpi)
    have hj':j=4*k+2 := by exact_mod_cast hj
    rw [hj'];push_cast
    rw [show (4:ZMod 4)=0 by decide];simp
  · intro h
    have hd: (4:ℤ)∣j-2 := ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mp (by push_cast;rw [h];norm_num)
    obtain ⟨k,hk⟩:=hd
    have hj:j=4*k+2:=by omega
    refine ⟨k,?_⟩
    rw [hj];push_cast;ring

theorem pair_phase_update (S:Finset (V 4 d)) (I:Finset (Bit d))
    (hd:Disjoint S (I.image double)) (a b v:Bit d) (j:ℤ)
    (hbase:lowRow (physicalPhase ch S (Real.pi/8)) v b*conj (lowRow (physicalPhase ch S (Real.pi/8)) v a)
        =(1/2:ℂ)*eighthRoot j):
    (lowRow (physicalPhase ch (addInvolution S I) (Real.pi/8)) v b*
      conj (lowRow (physicalPhase ch (addInvolution S I) (Real.pi/8)) v a)).re=0 ↔
    (j:ZMod 4)-(Moment.phaseMoment I b-Moment.phaseMoment I a)=2 := by
  rw [lowRow_inv_scaling S I hd,lowRow_inv_scaling S I hd,map_mul]
  rw [show lowRow (physicalPhase ch S (Real.pi/8)) v b*invPhase I b*
      (conj (lowRow (physicalPhase ch S (Real.pi/8)) v a)*conj (invPhase I a))=
      (lowRow (physicalPhase ch S (Real.pi/8)) v b*conj (lowRow (physicalPhase ch S (Real.pi/8)) v a))*
      (invPhase I b*conj (invPhase I a)) by ring,hbase,invPhase_pair_ratio,mul_assoc,←eighthRoot_add]
  have he (z:ℂ):((1/2:ℂ)*z).re=1/2*z.re:=by simp [Complex.mul_re]
  rw [he,mul_eq_zero,eighthRoot_real_zero_iff]
  norm_num
  push_cast
  rw [invCount_mod,invCount_mod]
  ring_nf

#print axioms invCount_mod
#print axioms lowRow_inv_scaling
#print axioms invPhase_pair_ratio
#print axioms eighthRoot_real_zero_iff
#print axioms pair_phase_update
end EighthClock
