import QuaternaryBits

/-! Code fiber elimination without Smith normal form.
    The low code is contained in the binary torsion code, and the exact
    signed coset sum is a torsion-cardinality multiple. -/
noncomputable section
open Finset Classical BentFourier AddChar
open scoped BigOperators
namespace NaturalClock
variable {d:ℕ} (C : AddSubgroup (V 4 d)) [Fintype C]

def lowCode : AddSubgroup (V 2 d) := C.map low
def torsionCode : AddSubgroup (V 2 d) := C.comap double
instance lowCodeFintype : Fintype (lowCode C) := Fintype.ofFinite _
instance torsionCodeFintype : Fintype (torsionCode C) := Fintype.ofFinite _

def lowRestrict : C →+ lowCode C where
  toFun x := ⟨low x.val, AddSubgroup.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  map_zero' := Subtype.ext (map_zero low)
  map_add' x y := Subtype.ext (map_add low x.val y.val)

theorem lowRestrict_surj : Function.Surjective (lowRestrict C) := by
  intro y
  obtain ⟨x,hx,he⟩ := AddSubgroup.mem_map.mp y.property
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

def torsionEmbed (t:torsionCode C) : (lowRestrict C).ker :=
  ⟨⟨double t.val,t.property⟩,by
    apply AddMonoidHom.mem_ker.mpr
    exact Subtype.ext (low_double t.val)⟩

theorem torsionEmbed_bijective : Function.Bijective (torsionEmbed C) := by
  constructor
  · intro a b h
    apply Subtype.ext
    exact double_inj (congrArg (fun x : (lowRestrict C).ker => (x.val.val)) h)
  · intro x
    have h0 : low x.val.val=0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)
    have hh := double_half x.val.val h0
    refine ⟨⟨half x.val.val, ?_⟩,?_⟩
    · change double (half x.val.val)∈C
      rw [hh]
      exact x.val.property
    · apply Subtype.ext; apply Subtype.ext
      exact hh

def torsionEquiv : torsionCode C ≃ (lowRestrict C).ker :=
  Equiv.ofBijective _ (torsionEmbed_bijective C)

theorem low_le_torsion : lowCode C ≤ torsionCode C := by
  intro b hb
  obtain ⟨x,hx,rfl⟩ := AddSubgroup.mem_map.mp hb
  change double (low x)∈C
  rw [double_low]
  exact C.add_mem hx hx

theorem code_factor_card :
    Fintype.card (torsionCode C) * Fintype.card (lowCode C) = Fintype.card C := by
  rw [Fintype.card_congr (torsionEquiv C)]
  exact kernel_card _ (lowRestrict_surj C)

theorem dot_add_l (a b c : V 2 d) : dot (a+b) c=dot a c+dot b c := by
  simp [dot,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem dot_add_r (a b c : V 2 d) : dot a (b+c)=dot a b+dot a c := by
  simp [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem dot_symm (a b:V 2 d) : dot a b=dot b a := by
  simp only [dot,mul_comm]

theorem dot_zero_r (a:V 2 d) : dot a 0=0 := by
  simp [dot]

theorem bsign_sum_subgroup (T:AddSubgroup (V 2 d)) [Fintype T] (a:V 2 d) :
    (∑ t:T, bsign (dot a t.val)) =
      if ∀ t:T, dot a t.val=0 then (Fintype.card T : ℤ) else 0 := by
  have hh (x y:T) : chi (dot a (x+y).val)=chi (dot a x.val)*chi (dot a y.val) := by
    change chi (dot a (x.val+y.val))=_
    rw [dot_add_r]
    exact map_add_eq_mul ZMod.stdAddChar _ _
  have he := character_sum (fun t:T => chi (dot a t.val)) hh
  simp only [chi_eq_one_iff] at he
  simp_rw [← bsign_char] at he
  rw [← Int.cast_sum] at he
  split_ifs with h
  · rw [ite_eq_left h] at he
    exact_mod_cast he
  · rw [ite_eq_right h] at he
    exact_mod_cast he

def chooseLift (b:lowCode C) : C := Classical.choose (lowRestrict_surj C b)
theorem lift_eq (b:lowCode C) : lowRestrict C (chooseLift C b)=b :=
  Classical.choose_spec (lowRestrict_surj C b)

def codeFiberEquiv (b:lowCode C) : torsionCode C ≃ {x:C // lowRestrict C x=b} :=
  (torsionEquiv C).trans ((fiberEquiv (lowRestrict C) (chooseLift C b)).trans
    (Equiv.subtypeEquivRight (fun x => by rw [lift_eq])))

theorem codeFiberEquiv_val (b:lowCode C) (t:torsionCode C) :
    ((codeFiberEquiv C b t).val.val)=double t.val+(chooseLift C b).val := rfl

def signedCoset (v:V 4 d) : ℤ := ∑ x:C, qsign (x.val+v)

def survivor (v:V 4 d) (b:lowCode C) : Prop :=
  ∀ t:torsionCode C, dot (1+b.val+low v) t.val=0

def survivorSum (v:V 4 d) : ℤ :=
  ∑ b:lowCode C, if survivor C v b then qsign ((chooseLift C b).val+v) else 0

theorem signedCoset_factor (v:V 4 d) :
    signedCoset C v = (Fintype.card (torsionCode C) : ℤ) * survivorSum C v := by
  classical
  letI (b:lowCode C) : Fintype {x:C // lowRestrict C x=b} := Fintype.ofFinite _
  unfold signedCoset survivorSum
  have hσ := Fintype.sum_equiv (Equiv.sigmaFiberEquiv (lowRestrict C)).symm
    (fun x:C => qsign (x.val+v))
    (fun x:Σ b:lowCode C, {x:C // lowRestrict C x=b} => qsign (x.2.val.val+v))
    (fun x => rfl)
  rw [hσ,Fintype.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have he := Fintype.sum_equiv (codeFiberEquiv C b)
    (fun t:torsionCode C => qsign (double t.val+(chooseLift C b).val+v))
    (fun x:{x:C // lowRestrict C x=b} => qsign (x.val.val+v))
    (fun t => by rw [codeFiberEquiv_val])
  rw [← he]
  have hL : low (chooseLift C b).val=b.val := congrArg Subtype.val (lift_eq C b)
  have hshift (t:torsionCode C) :
    qsign (double t.val+(chooseLift C b).val+v) =
    qsign ((chooseLift C b).val+v) * bsign (dot (1+b.val+low v) t.val) := by
    rw [show double t.val+(chooseLift C b).val+v =
      ((chooseLift C b).val+v)+double t.val by abel, qsign_shift,map_add,hL]
    congr 2
    abel
  simp_rw [hshift,← Finset.mul_sum,bsign_sum_subgroup]
  by_cases h : survivor C v b
  · have h' : ∀ t:torsionCode C, dot (1+b.val+low v) t.val=0 := h
    rw [ite_eq_left h',ite_eq_left h]
    ring
  · have h' : ¬∀ t:torsionCode C, dot (1+b.val+low v) t.val=0 := h
    rw [ite_eq_right h',ite_eq_right h]
    ring

#print axioms torsionEmbed_bijective
#print axioms low_le_torsion
#print axioms code_factor_card
#print axioms bsign_sum_subgroup
#print axioms codeFiberEquiv_val
#print axioms signedCoset_factor
end NaturalClock
