import BasisParityReadout
import QuaternaryBits
import BentCayleyBridge
import CayleyCorrelationLaw

/-! Actual low–high binary Walsh reduction for an arbitrary permutation of low rows.
The phase-factor test is independent of the choice of inverse-pair directions. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock

abbrev Bit (d:ℕ) := V 2 d

def walshLift {d:ℕ} (a:Bit d) : V 4 d := fun i => (a i).val

def walshJoin {d:ℕ} (a h:Bit d) : V 4 d := walshLift a + double h

theorem walshLow_join {d:ℕ} (a h:Bit d) : low (walshJoin a h)=a := by
  rw [walshJoin,map_add,low_double,add_zero]
  funext i
  change lowScalar ((a i).val : ZMod 4)=a i
  generalize a i=z
  fin_cases z <;> rfl

theorem walshJoin_inj {d:ℕ} : Function.Injective (fun p:Bit d×Bit d=>walshJoin p.1 p.2) := by
  intro p q hp
  have hh : p.1=q.1 := by simpa only [walshLow_join] using congrArg low hp
  apply Prod.ext hh
  apply double_inj
  exact add_left_cancel (by simpa only [walshJoin,hh] using hp)

def walshJoinEquiv (d:ℕ) : (Bit d×Bit d) ≃ V 4 d :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨walshJoin_inj, by simp [Fintype.card_prod,Fintype.card_fun,ZMod.card,←mul_pow]⟩)

theorem walsh_ch_double {d:ℕ} (x:V 4 d) (y:Bit d) : ch x (double y)=ch (low x) y := by
  unfold ch
  apply Finset.prod_congr rfl
  intro i hi
  change chi (x i*doubleScalar (y i))=chi (lowScalar (x i)*y i)
  generalize x i=a
  generalize y i=b
  have h (z:ZMod 4) (w:ZMod 2) (he:(z.val:ℝ)/4=(w.val:ℝ)/2) : chi z=chi w := by
    simp only [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    change Complex.exp (2*(Real.pi:ℂ)*Complex.I*(z.val:ℂ)/4)=
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(w.val:ℂ)/2)
    have hc := congrArg Complex.ofReal he
    simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] at hc
    rw [mul_div_assoc,mul_div_assoc,hc]
  apply h
  have he : (a*doubleScalar b).val = 2*(lowScalar a*b).val := by
    fin_cases a <;> fin_cases b <;> decide
  rw [he]; push_cast; ring

theorem walsh_ch_join {d:ℕ} (a h v y:Bit d) :
    ch (walshJoin a h) (walshJoin v y)=
      ch (walshLift a) (walshLift v)*ch a y*ch h v := by
  rw [show walshJoin v y=walshLift v+double y by rfl,ch_add_right,walsh_ch_double,walshLow_join]
  rw [show ch (walshJoin a h) (walshLift v)=
    ch (walshLift a) (walshLift v)*ch h v by
    unfold walshJoin; rw [ch_add_left,ch_symm (double h),walsh_ch_double];
    have hh : low (walshLift v)=v := by simpa [walshJoin] using walshLow_join v 0
    rw [hh,ch_symm v h]]
  ring

def walshAmplitude {d:ℕ} (f:V 4 d→ℂ) (z:V 4 d) : ℂ :=
  ∑ x, f x*ch x z

theorem walsh_split {d:ℕ} (f:V 4 d→ℂ) (v y:Bit d) :
    walshAmplitude f (walshJoin v y)=
      ∑ a:Bit d, ch (walshLift a) (walshLift v)*ch a y*
        (∑ h:Bit d,f (walshJoin a h)*ch h v) := by
  unfold walshAmplitude
  rw [← Fintype.sum_equiv (walshJoinEquiv d)
      (fun p=>f (walshJoin p.1 p.2)*ch (walshJoin p.1 p.2) (walshJoin v y))
      _ (fun p=>rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [walsh_ch_join]
  ring

-- General row reduction: for a fixed clock every normalized high transform
-- is a singleton, with label dictated by its (possibly dependent) directions.
theorem walsh_permutation_iff {d:ℕ} (f:V 4 d→ℂ) (F:Bit d→Bit d)
    (hunit:∀ a, ‖f (walshJoin a 0)‖=1)
    (hphase:∀ a h, f (walshJoin a h)=f (walshJoin a 0)*ch (F a) h) :
    (∀ z, ‖walshAmplitude f z‖=(2:ℝ)^d) ↔ Function.Bijective F := by
  classical
  have hh (a v:Bit d) :
      (∑ h:Bit d, f (walshJoin a h)*ch h v)=
        if F a+v=0 then (2:ℂ)^d*f (walshJoin a 0) else 0 := by
    calc
      _ = ∑ h:Bit d, f (walshJoin a 0)*ch (F a+v) h := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [hphase a h,ch_symm h v,ch_add_left]
        ring
      _ = _ := by rw [← Finset.mul_sum,vector_sum]; split_ifs <;> ring
  have hb (x:Bit d) : x+x=0 := by
    funext i; change x i+x i=0; generalize x i=z; fin_cases z <;> decide
  have hzero (a v:Bit d) : F a+v=0 ↔ F a=v := by
    constructor
    · intro h; calc F a=F a+(v+v) := by rw [hb,add_zero]
                     _=(F a+v)+v := by abel
                     _=v := by rw [h,zero_add]
    · intro h; rw [h,hb]
  constructor
  · intro h
    have hs : Function.Surjective F := by
      intro v
      by_contra! hn
      have he := h (walshJoin v 0)
      rw [walsh_split] at he
      have hf (a:Bit d) : (∑ h:Bit d,f (walshJoin a h)*ch h v)=0 := by
        rw [hh,if_neg (fun hz=>hn a ((hzero a v).mp hz))]
      simp_rw [hf,mul_zero,Finset.sum_const_zero,norm_zero] at he
      exact (by positivity : (0:ℝ)<2^d).ne' he.symm
    exact (Fintype.bijective_iff_surjective_and_card F).mpr ⟨hs,rfl⟩
  · intro h z
    obtain ⟨p,rfl⟩ := (walshJoinEquiv d).surjective z
    change ‖walshAmplitude f (walshJoin p.1 p.2)‖=(2:ℝ)^d
    obtain ⟨a,ha⟩ := h.2 p.1
    rw [walsh_split,Finset.sum_eq_single a]
    · rw [hh,if_pos ((hzero _ _).mpr ha)]
      simp [norm_mul,ch_norm,hunit]
    · intro a' ha' hneq
      rw [hh,if_neg (fun he=>hneq (h.1 (((hzero _ _).mp he).trans ha.symm))),mul_zero]
    · simp

#print axioms walshJoin_inj
#print axioms walshJoinEquiv
#print axioms walsh_ch_double
#print axioms walsh_ch_join
#print axioms walsh_split
#print axioms walsh_permutation_iff
end NaturalClock
