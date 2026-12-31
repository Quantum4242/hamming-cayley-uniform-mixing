import MixedCayley

/-! Explicit binary coordinates of the intrinsic two-torsion derivative. -/
noncomputable section
open Finset Classical BentFourier AddChar
open scoped BigOperators
namespace NaturalClock
variable {d k:ℕ}

theorem binary_double_zero {n:ℕ} (x:V 2 n) : x+x=0 := by
  funext i
  change x i+x i=0
  generalize x i=z
  fin_cases z <;> decide

def mixedEmbed : (V 2 d×V 2 k) →+ TT (M4 d k) where
  toFun x := ⟨(double x.1,x.2),by
    apply Prod.ext
    · change double x.1+double x.1=0
      rw [← map_add,binary_double_zero,map_zero]
    · exact binary_double_zero x.2⟩
  map_zero' := by apply Subtype.ext; exact Prod.ext (map_zero double) rfl
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (map_add double x.1 y.1) rfl

theorem torsion_low_zero (r:TT (M4 d k)) : low r.val.1=0 := by
  have h : r.val.1+r.val.1=0 := congrArg Prod.fst r.property
  apply double_inj
  rw [double_low,h,map_zero]

theorem mixedEmbed_bij : Function.Bijective (mixedEmbed (d:=d) (k:=k)) := by
  constructor
  · intro x y h
    exact Prod.ext (double_inj (congrArg (fun z:TT (M4 d k)=>z.val.1) h))
      (congrArg (fun z:TT (M4 d k)=>z.val.2) h)
  · intro r
    refine ⟨(half r.val.1,r.val.2),?_⟩
    apply Subtype.ext
    exact Prod.ext (double_half _ (torsion_low_zero r)) rfl

def torsionCoords : TT (M4 d k) ≃+ (V 2 d×V 2 k) :=
  (AddEquiv.ofBijective mixedEmbed mixedEmbed_bij).symm

theorem coords_embed (a:V 2 d×V 2 k) : torsionCoords (mixedEmbed a)=a :=
  (AddEquiv.ofBijective mixedEmbed mixedEmbed_bij).symm_apply_apply a

theorem embed_coords (r:TT (M4 d k)) : mixedEmbed (torsionCoords r)=r :=
  (AddEquiv.ofBijective mixedEmbed mixedEmbed_bij).apply_symm_apply r

theorem coords_twice (s:M4 d k) : torsionCoords (twice mixed_exp4 s)=(low s.1,0) := by
  apply (mixedEmbed_bij (d:=d) (k:=k)).1
  rw [embed_coords]
  apply Subtype.ext
  exact Prod.ext (double_low s.1).symm (binary_double_zero s.2)

theorem coords_bit (r:TT (M4 d k)) (z:ZMod 2) :
    torsionCoords (bitAction r z)=z • torsionCoords r := by
  fin_cases z
  · change torsionCoords 0=(0:ZMod 2) • torsionCoords r
    simp
  · change torsionCoords r=(1:ZMod 2) • torsionCoords r
    simp

theorem coords_snd (r:TT (M4 d k)) : (torsionCoords r).2=r.val.2 := by
  exact congrArg (fun a:TT (M4 d k) => a.val.2) (embed_coords r)

theorem chi_four_double (x:ZMod 2) (y:ZMod 4) :
    chi (doubleScalar x*y)=chi (x*lowScalar y) := by
  have h4 : chi (2:ZMod 4)=(-1:ℂ) := by
    change ZMod.stdAddChar (2:ZMod 4) = -1
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    change Complex.exp (2*(Real.pi:ℂ)*Complex.I*((2:ZMod 4).val:ℂ)/4)= -1
    rw [show (2:ZMod 4).val=2 by decide]
    push_cast
    rw [show 2*(Real.pi:ℂ)*Complex.I*2/4=(Real.pi:ℂ)*Complex.I by ring]
    exact Complex.exp_pi_mul_I
  have h2 : chi (1:ZMod 2)=(-1:ℂ) := by
    have h:=binaryPair_char (1:ZMod 2) 1
    change (-1:ℂ)=chi (1:ZMod 2) at h
    exact h.symm
  fin_cases x <;> fin_cases y <;>
    first
    | change chi (0:ZMod 4)=chi (0:ZMod 2); simp
    | change chi (2:ZMod 4)=chi (1:ZMod 2); rw [h4,h2]

theorem mixedEmbed_character (a:V 2 d×V 2 k) (s:M4 d k) :
    mixedB (mixedEmbed a).val s=chi (dot a.1 (low s.1)+dot a.2 s.2) := by
  change (∏ i:Fin d, chi (doubleScalar (a.1 i)*s.1 i))*
      (∏ j:Fin k,chi (a.2 j*s.2 j))=_
  simp_rw [chi_four_double]
  rw [char_mul_sum,char_mul_sum]
  exact (map_add_eq_mul (ZMod.stdAddChar (N:=2)) _ _).symm

theorem flip_mixedEmbed (a:V 2 d×V 2 k) (s:M4 d k) :
    flipBit mixedB mixed_add mixed_unit s (mixedEmbed a)=
      dot a.1 (low s.1)+dot a.2 s.2 := by
  change (if mixedB (mixedEmbed a).val s=1 then 0 else 1)=_
  rw [mixedEmbed_character]
  have h (z:ZMod 2) : (if chi z=1 then (0:ZMod 2) else 1)=z := by
    fin_cases z
    · change (if chi (0:ZMod 2)=1 then 0 else 1)=0
      simp
    · change (if chi (1:ZMod 2)=1 then 0 else 1)=1
      have hne : chi (1:ZMod 2)≠1 := fun h => (by decide : (1:ZMod 2)≠0) ((chi_eq_one_iff 1).mp h)
      rw [ite_eq_right hne]
  exact h _

#print axioms mixedEmbed_bij
#print axioms coords_twice
#print axioms coords_bit
#print axioms chi_four_double
#print axioms flip_mixedEmbed
end NaturalClock
