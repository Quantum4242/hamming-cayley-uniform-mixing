import WalshPermutationClock

/-! Divisibility in the even-multiplicity case is intrinsic to the
inverse-pair counts, and needs no Fourier computation or graph enumeration. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators
namespace NaturalClock

def walshMultiplicity {d:ℕ} (S:Finset (V 4 d)) (p:Bit d) : ℕ :=
  ((pairReps S).filter (fun x=>low x=p)).card

theorem walshLift_low {d:ℕ} (a:Bit d) : low (walshLift a)=a := by
  simpa [walshJoin] using walshLow_join a 0

theorem walsh_ch_sq {d:ℕ} (a:Bit d) (x:V 4 d) :
    ch (walshLift a) x ^2=ch a (low x) := by
  rw [pow_two,←ch_add_left,←double_low,ch_symm (double (low (walshLift a))),
    walsh_ch_double,walshLift_low,ch_symm]

theorem walshSign_mod2 {d:ℕ} (a:Bit d) (x:V 4 d) :
    (walshSign (ch (walshLift a) x):ZMod 2)=1+dot a (low x) := by
  by_cases h:dot a (low x)=0
  · have hz : ch (walshLift a) x ^2=1 := by rw [walsh_ch_sq,walshBinary_cast,h]; norm_num [bsign]
    rcases roots_two _ hz with he|he
    · rw [he,h]; norm_num [walshSign]
    · rw [he,h]; norm_num [walshSign]; decide
  · have hb : dot a (low x)=1 := by
      generalize dot a (low x)=z at *
      fin_cases z
      · exact False.elim (h rfl)
      · rfl
    have hz : ch (walshLift a) x ^2= -1 := by rw [walsh_ch_sq,walshBinary_cast,hb]; norm_num [bsign]
    have h1 : ch (walshLift a) x≠1 := by intro he; rw [he] at hz; norm_num at hz
    have h2 : ch (walshLift a) x≠ -1 := by intro he; rw [he] at hz; norm_num at hz
    rw [hb]
    simp [walshSign,h1,h2]
    decide

theorem walshCoeff_mod2 {d:ℕ} (S:Finset (V 4 d)) (a p:Bit d) :
    (walshCoeff S a p:ZMod 2)=(walshMultiplicity S p:ZMod 2)*(1+dot a p) := by
  unfold walshCoeff walshMultiplicity
  push_cast
  simp_rw [walshSign_mod2]
  have he : (∑ x∈(pairReps S).filter (fun x=>low x=p),(1+dot a (low x)))=
      ∑ x∈(pairReps S).filter (fun x=>low x=p),(1+dot a p) := by
    apply Finset.sum_congr rfl
    intro x hx; rw [(Finset.mem_filter.mp hx).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]

theorem walsh_even_multiplicity {d:ℕ} (S:Finset (V 4 d))
    (h:∀ p, Even (walshMultiplicity S p)) :
    ∀ a p,∃ n:ℤ,walshCoeff S a p=2*n := by
  intro a p
  have hz : (walshCoeff S a p:ZMod 2)=0 := by
    rw [walshCoeff_mod2]
    obtain ⟨x,hx⟩:=h p
    rw [hx]
    push_cast
    rw [show (x:ZMod 2)+(x:ZMod 2)=0 by
      generalize (x:ZMod 2)=z; fin_cases z <;> decide]
    simp
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mp hz

#print axioms walsh_ch_sq
#print axioms walshSign_mod2
#print axioms walshCoeff_mod2
#print axioms walsh_even_multiplicity
end NaturalClock
