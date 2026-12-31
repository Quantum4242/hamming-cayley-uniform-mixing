import SurvivorCount

/-! Q1 for q=4 via the low/torsion code, independent of Smith normal form. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators ComplexConjugate
namespace NaturalClock
variable {d:ℕ} (C:AddSubgroup (V 4 d)) [Fintype C]

theorem low_torsion_card_le :
    Fintype.card (lowCode C) ≤ Fintype.card (torsionCode C) := by
  simpa only [Nat.card_eq_fintype_card] using AddSubgroup.card_le_of_le (low_le_torsion C)

theorem low_torsion_eq_of_card
    (h : Fintype.card (lowCode C)=Fintype.card (torsionCode C)) :
    lowCode C=torsionCode C := by
  apply le_antisymm (low_le_torsion C)
  intro t ht
  by_contra hnot
  let f : lowCode C → torsionCode C := fun x => ⟨x.val,low_le_torsion C x.property⟩
  have hi : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun t : torsionCode C => t.val) hxy)
  have hn : ¬Function.Surjective f := by
    intro hs
    obtain ⟨x,hx⟩ := hs ⟨t,ht⟩
    have he : x.val=t := congrArg Subtype.val hx
    exact hnot (he ▸ x.property)
  exact (Nat.ne_of_lt (Fintype.card_lt_of_injective_not_surjective f hi hn)) h

def quaternaryCriterion : Prop :=
  lowCode C=torsionCode C ∧ Fintype.card (orthRad (lowCode C))=1

theorem survivor_eq_good (he : lowCode C=torsionCode C) (v:V 4 d) (b:lowCode C) :
    survivor C v b ↔ good (lowCode C) (1+low v) b := by
  have hh : 1+b.val+low v=1+low v+b.val := by abel
  constructor
  · intro hs t
    exact hh ▸ hs ⟨t.val, he ▸ t.property⟩
  · intro hs t
    exact hh.symm ▸ hs ⟨t.val, he.symm ▸ t.property⟩

theorem survivorSum_eq_good (he : lowCode C=torsionCode C) (v:V 4 d) :
    survivorSum C v =
      ∑ b ∈ goodSet (lowCode C) (1+low v), qsign ((chooseLift C b).val+v) := by
  classical
  unfold survivorSum goodSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h : survivor C v b
  · rw [ite_eq_left h, ite_eq_left ((survivor_eq_good C he v b).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((survivor_eq_good C he v b).mpr h'))]

theorem survivorSquare_iff (he : lowCode C=torsionCode C) (v:V 4 d) :
    (survivorSum C v)^2=1 ↔ Fintype.card (orthRad (lowCode C))=1 := by
  rw [survivorSum_eq_good C he v]
  constructor
  · intro h
    by_contra hn
    have hd := orthRad_even (lowCode C) hn
    have hp : 2∣(goodSet (lowCode C) (1+low v)).card := by
      rcases good_count_dichotomy (lowCode C) (1+low v) with hz|hr
      · simp [hz]
      · rw [hr]; exact hd
    have hcast := signed_count_mod2 (goodSet (lowCode C) (1+low v))
      (fun b => qsign ((chooseLift C b).val+v)) (fun b hb => qsign_pm _)
    have hz : ((goodSet (lowCode C) (1+low v)).card:ZMod 2)=0 := by
      obtain ⟨k,hk⟩ := hp
      rw [hk,Nat.cast_mul]
      change (0:ZMod 2)* (k:ZMod 2)=0
      simp
    rw [hz] at hcast
    have hsq := congrArg (fun z:ℤ => (z:ZMod 2)) h
    push_cast at hsq
    rw [Int.cast_sum] at hcast
    rw [hcast] at hsq
    exact (by decide : (0:ZMod 2)^2≠1) hsq
  · intro hr
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (good_count_one (lowCode C) (1+low v) hr)
    rw [hb,Finset.sum_singleton]
    rcases qsign_pm ((chooseLift C b).val+v) with hp|hm
    · rw [hp]; norm_num
    · rw [hm]; norm_num

theorem signedCoset_sq_iff (v:V 4 d) :
    (signedCoset C v)^2=(Fintype.card C:ℤ) ↔ quaternaryCriterion C := by
  have hT : 0<(Fintype.card (torsionCode C):ℤ) := by exact_mod_cast Fintype.card_pos
  have hB : 0<(Fintype.card (lowCode C):ℤ) := by exact_mod_cast Fintype.card_pos
  have hTn := ne_of_gt hT
  have hc : (Fintype.card (torsionCode C):ℤ)*(Fintype.card (lowCode C):ℤ) =
      (Fintype.card C:ℤ) := by exact_mod_cast code_factor_card C
  rw [signedCoset_factor]
  constructor
  · intro h
    have hh : (Fintype.card (torsionCode C):ℤ) * ((Fintype.card (torsionCode C):ℤ) *
        (survivorSum C v)^2) = (Fintype.card (torsionCode C):ℤ)*(Fintype.card (lowCode C):ℤ) := by
      rw [hc,← h]
      ring
    have he := mul_left_cancel₀ hTn hh
    have hn : survivorSum C v≠0 := by
      intro hz
      rw [hz,zero_pow (by decide : 2≠0),mul_zero] at he
      exact (ne_of_gt hB) he.symm
    have hp : 1≤(survivorSum C v)^2 := by
      rcases lt_or_gt_of_ne hn with hneg|hpos <;> nlinarith
    have hle : (Fintype.card (torsionCode C):ℤ) ≤ Fintype.card (lowCode C) := by
      have hmul := mul_le_mul_of_nonneg_left hp (le_of_lt hT)
      rw [mul_one,he] at hmul
      exact hmul
    have hcEq : Fintype.card (lowCode C)=Fintype.card (torsionCode C) :=
      le_antisymm (low_torsion_card_le C) (by exact_mod_cast hle)
    have hBT := low_torsion_eq_of_card C hcEq
    have hsq : (survivorSum C v)^2=1 := by
      rw [hcEq] at he
      apply mul_left_cancel₀ hTn
      simpa using he
    exact ⟨hBT,(survivorSquare_iff C hBT v).mp hsq⟩
  · rintro ⟨he,hr⟩
    have hh := (survivorSquare_iff C he v).mpr hr
    rw [← hc, mul_pow, hh, mul_one]
    have hn : Fintype.card (lowCode C)=Fintype.card (torsionCode C) := by
      -- transport the finite cardinal independently of the Fintype instance.
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,he]
    rw [hn,pow_two]

theorem quaternary_energy (v:V 4 d) :
    energy (cosetPhase C (hammingPhase (-1)) v)=((signedCoset C v)^2:ℤ) := by
  unfold energy cosetPhase signedCoset
  simp_rw [← qsign_phase,← Int.cast_sum,map_intCast,← Int.cast_mul,pow_two]

variable {W:Type*} [Fintype W] [DecidableEq W] [AddCommGroup W]

theorem quaternary_Q1 (π : V 4 d →+ W)
    (hπ : Function.Surjective π) (hm:minDistanceThree π) :
    (uniformAt π (Real.pi/4) ↔ quaternaryCriterion π.ker) ∧
      (uniformAt π (Real.pi/4) ↔ uniformReturn π (Real.pi/4)) := by
  have hentry (v:V 4 d) :
      ‖CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) (Real.pi/4) 0 (π v)‖^2 =
      (Fintype.card W:ℝ)⁻¹ ↔ quaternaryCriterion π.ker := by
    rw [quotient_probability_iff π hπ (ham_inj_of_distance π hm)
      (ham_nonzero_image_of_distance π hm) _ quaternaryScale (-1)
      quaternary_scalar quaternaryScale_norm v,quaternary_energy]
    exact (by
      rw [← Int.cast_natCast, Int.cast_inj]
      exact signedCoset_sq_iff π.ker v)
  have hr : uniformReturn π (Real.pi/4) ↔ quaternaryCriterion π.ker := by
    simpa [uniformReturn] using hentry 0
  have hg : uniformAt π (Real.pi/4) ↔ quaternaryCriterion π.ker := by
    constructor
    · intro h
      exact hr.mp (h 0 0)
    · intro h x y
      rw [quotient_translation π hm (Real.pi/4) x y]
      obtain ⟨v,hv⟩ := hπ (y-x)
      rw [← hv]
      exact (hentry v).mpr h
  exact ⟨hg,hg.trans hr.symm⟩

#print axioms low_torsion_eq_of_card
#print axioms survivorSum_eq_good
#print axioms survivorSquare_iff
#print axioms signedCoset_sq_iff
#print axioms quaternary_energy
#print axioms quaternary_Q1
end NaturalClock
