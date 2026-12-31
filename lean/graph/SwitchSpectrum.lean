import SwitchIntegerBase
import CayleyCorrelationLaw

/-! Literal simple graph, perfect Fourier pairing, and exact spectral gap formula. -/
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Finset Classical AddChar Complex
open scoped BigOperators ComplexConjugate
namespace SwitchIntegerData
open SwitchCorrelation

def b (a s:G) : ℂ := ZMod.stdAddChar (dot a s)
theorem b_symm (a s:G) : b a s=b s a := by
  unfold b dot
  congr 1
  ring
theorem b_add (a e s:G) : b (a+e) s=b a s*b e s := by
  have h : dot (a+e) s=dot a s+dot e s := by unfold dot; simp only [Prod.fst_add,Prod.snd_add]; ring
  rw [b,b,b,h,map_add_eq_mul]
theorem b_unit (a s:G) : b a s*conj (b a s)=1 := by
  unfold b
  rw [Complex.mul_conj,←Complex.sq_norm]
  simp [ZMod.stdAddChar_apply]
theorem b_sum (a:G) : ∑ s:G,b a s=if a=0 then (Fintype.card G:ℂ) else 0 := by
  rcases a with ⟨x,y,z⟩
  have hp : (∑ s:G,b (x,y,z) s) =
      (∑ i:ZMod 4,ZMod.stdAddChar (x*i)) *
      (∑ j:ZMod 4,ZMod.stdAddChar (y*j)) *
      (∑ k:ZMod 4,ZMod.stdAddChar (z*k)) := by
    simp only [b,dot,Fintype.sum_prod_type,map_add_eq_mul,Finset.sum_mul,Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
  rw [hp,BentFourier.scalar_sum,BentFourier.scalar_sum,BentFourier.scalar_sum]
  by_cases hx:x=0 <;> by_cases hy:y=0 <;> by_cases hz:z=0 <;>
    norm_num [hx,hy,hz,Fintype.card_prod,ZMod.card,Prod.ext_iff]

theorem chi1 : ZMod.stdAddChar (1:ZMod 4)=Complex.I := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
  change Complex.exp (2*(Real.pi:ℂ)*Complex.I*((1:ZMod 4).val:ℂ)/4)=Complex.I
  rw [show (1:ZMod 4).val=1 by decide]
  push_cast
  rw [show 2*(Real.pi:ℂ)*Complex.I*1/4=(Real.pi:ℂ)/2*Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I
theorem chi2 : ZMod.stdAddChar (2:ZMod 4)=(-1:ℂ) := by
  rw [show (2:ZMod 4)=1+1 by decide,map_add_eq_mul,chi1,←pow_two,Complex.I_sq]
theorem chi3 : ZMod.stdAddChar (3:ZMod 4)= -Complex.I := by
  rw [show (3:ZMod 4)=2+1 by decide,map_add_eq_mul,chi2,chi1,neg_one_mul]
theorem chi_pair (z:ZMod 4) : ZMod.stdAddChar z+ZMod.stdAddChar (-z) =
    (2*(realRoot z):ℤ) := by
  have hh : ∀ z:ZMod 4,z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by decide
  rcases hh z with h|h|h|h <;> rw [h] <;>
    simp [realRoot,chi1,chi2,chi3,show -(1:ZMod 4)=3 by decide,
      show -(2:ZMod 4)=2 by decide,show -(3:ZMod 4)=1 by decide,
      show (1:ZMod 4)≠0 by decide,show (1:ZMod 4)≠2 by decide,
      show (2:ZMod 4)≠0 by decide,show (3:ZMod 4)≠0 by decide,
      show (3:ZMod 4)≠2 by decide] <;> norm_num

theorem dot_neg (a s:G) : dot a (-s)= -dot a s := by unfold dot; simp only [Prod.fst_neg,Prod.snd_neg]; ring

def iv (r:R) : G := (((2*((r.val+1)%2):ℕ):ZMod 4),
  ((2*(((r.val+1)/2)%2):ℕ):ZMod 4), ((2*((r.val+1)/4):ℕ):ZMod 4))
def sgn (a:G) (r:R) : ℤ := realRoot (dot a (iv r))
def base : Finset G := reps∪reps.image Neg.neg
def conn (I:Finset R) : Finset G := base ∪ I.image iv

theorem rep_disjoint : Disjoint reps (reps.image Neg.neg) := by decide
theorem iv_inj : Function.Injective iv := by decide
theorem iv_disj : Disjoint base (univ.image iv) := by decide
theorem iv_neg : ∀ r:R,-iv r=iv r := by decide
theorem iv_nonzero : ∀ r:R, iv r≠0 := by decide
theorem base_nonzero : 0∉base := by decide
theorem conn_nonzero (I:Finset R) : 0∉conn I := by
  intro h
  rcases Finset.mem_union.mp h with hh|hh
  · exact base_nonzero hh
  · obtain ⟨r,_,hr⟩:=Finset.mem_image.mp hh
    exact iv_nonzero r hr
theorem conn_symm (I:Finset R) : ∀ x∈conn I,-x∈conn I := by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · rcases Finset.mem_union.mp h with h'|h'
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,h',rfl⟩))
    · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h'
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa using hy))
  · obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,hr,(iv_neg r).symm⟩)

theorem iv_dot_even : ∀ (a:G) (r:R), dot a (iv r)=0 ∨ dot a (iv r)=2 := by decide
theorem iv_char (a:G) (r:R) : b a (iv r)=(sgn a r:ℂ) := by
  rcases iv_dot_even a r with h|h <;> simp [b,sgn,h,realRoot,chi2,show (2:ZMod 4)≠0 by decide]
theorem lam_exact (I:Finset R) (a:G) :
    CayleyPhysical.lam b (conn I) a = ((2*fastHalf a+∑ r∈I,sgn a r:ℤ):ℂ) := by
  have hdi : Disjoint base (I.image iv) := iv_disj.mono_right (Finset.image_subset_image (Finset.subset_univ _))
  unfold CayleyPhysical.lam conn
  rw [Finset.sum_union hdi,Finset.sum_image iv_inj.injOn]
  unfold base
  rw [Finset.sum_union rep_disjoint,Finset.sum_image neg_injective.injOn,← Finset.sum_add_distrib]
  have hpair (s:G):b a s+b a (-s)=((2*realRoot (dot a s):ℤ):ℂ) := by
    unfold b;rw [dot_neg];exact chi_pair _
  simp_rw [hpair,iv_char]
  push_cast
  rw [← Finset.mul_sum,←level_verified]
  simp [baseHalf]

theorem dot_add (a e s:G) : dot (a+e) s=dot a s+dot e s := by
  unfold dot; simp only [Prod.fst_add,Prod.snd_add]; ring
theorem iv_even_zero : ∀ (e:G) (r:R), evenD e=true → dot e (iv r)=0 := by decide
theorem sgn_add_even (a e:G) (r:R) (he:evenD e=true) : sgn (a+e) r=sgn a r := by
  simp [sgn,dot_add,iv_even_zero e r he]
theorem sign_pm (a:G) (r:R): sgn a r=1 ∨ sgn a r= -1 := by
  rcases iv_dot_even a r with h|h <;>
    simp [sgn,realRoot,h,show (2:ZMod 4)≠0 by decide]
def delta (I:Finset R) (a e:G) : ℤ := gap a e + ∑ r∈I,(sgn (a+e) r-sgn a r)/2
theorem half_sign (a e:G) (r:R):
    2*((sgn (a+e) r-sgn a r)/2) = sgn (a+e) r-sgn a r := by
  rcases sign_pm (a+e) r with h1|h1 <;> rcases sign_pm a r with h2|h2 <;>
    norm_num [h1,h2]

theorem phase_corr_exact (I:Finset R) (t:ℝ) (e:G) :
    physicalCorr b (conn I) t e =
    ∑ a:G, Complex.exp (Complex.I*(2*t:ℝ)*(delta I a e:ℂ)) := by
  unfold physicalCorr NaturalClock.correlation physicalPhase
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Complex.exp_conj,← Complex.exp_add,lam_exact,lam_exact]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_intCast]
  have hd : ((2*delta I a e:ℤ):ℂ) =
      ((2*fastHalf (a+e)+∑ r∈I,sgn (a+e) r:ℤ):ℂ) -
      ((2*fastHalf a+∑ r∈I,sgn a r:ℤ):ℂ) := by
    rw [← Int.cast_sub]
    congr 1
    unfold delta gap
    rw [mul_add,Finset.mul_sum]
    simp_rw [half_sign,Finset.sum_sub_distrib]
    ring
  push_cast at hd ⊢
  linear_combination Complex.I*(t:ℂ)*(-hd)

theorem delta_even (I:Finset R) (a e:G) (he:evenD e=true) :
    delta I a e=gap a e := by
  unfold delta
  simp [sgn_add_even a e _ he]

#print axioms b_sum
#print axioms conn_symm
#print axioms lam_exact
#print axioms phase_corr_exact
end SwitchIntegerData
