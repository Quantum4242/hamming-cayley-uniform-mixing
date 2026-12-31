import BentCayleyBridge
import Mathlib.Tactic.FieldSimp

/-! Hamming Cayley spectral readout from the frozen QWM-07 Fourier interface. -/
noncomputable section
open Finset BentFourier BentCayleyBridge AddChar ZMod Classical
open scoped BigOperators
namespace NaturalClock
variable {q d : ℕ} [NeZero q]

def axis (i : Fin d) (z : ZMod q) : V q d := fun j => if j=i then z else 0

def hamDirections : Finset (V q d) :=
  Finset.univ.image (fun x : Fin d × {z : ZMod q // z≠0} => axis (q:=q) x.1 x.2.val)

theorem axis_inj : Function.Injective
    (fun x : Fin d × {z : ZMod q // z≠0} => axis (q:=q) x.1 x.2.val) := by
  intro x y h
  have hi : x.1=y.1 := by
    by_contra hn
    have he := congrFun h x.1
    simp [axis,hn] at he
    exact x.2.property he
  have hz : x.2=y.2 := by
    apply Subtype.ext
    have he := congrFun h x.1
    simpa [axis,hi] using he
  exact Prod.ext hi hz

theorem ch_axis (a : V q d) (i : Fin d) (z : ZMod q) :
    ch a (axis i z) = chi (a i*z) := by
  unfold ch
  rw [Finset.prod_eq_single i]
  · simp [axis]
  · intro j hj hji
    simp [axis,hji]
  · simp

theorem sum_scalar_nonzero (a : ZMod q) :
    ∑ z : {z : ZMod q // z≠0}, chi (a*z.val) =
      (if a=0 then (q:ℂ) else 0)-1 := by
  classical
  have h : (∑ z ∈ Finset.univ.erase (0 : ZMod q), chi (a*z)) =
      ∑ z : {z : ZMod q // z≠0}, chi (a*z.val) :=
    Finset.sum_subtype _ (by simp) _
  rw [← h]
  have he := Finset.sum_erase_add (s:=Finset.univ) (f:=fun z : ZMod q => chi (a*z))
    (Finset.mem_univ 0)
  simp only [mul_zero,map_zero_eq_one] at he
  rw [scalar_sum] at he
  exact eq_sub_of_add_eq he

theorem ham_spectrum (a : V q d) :
    CayleyPhysical.lam ch hamDirections a =
      ∑ i : Fin d, ((if a i=0 then (q:ℂ) else 0)-1) := by
  unfold CayleyPhysical.lam hamDirections
  rw [Finset.sum_image (axis_inj (q:=q) (d:=d)).injOn,
    Fintype.sum_prod_type]
  simp_rw [ch_axis,sum_scalar_nonzero]

def scalarStep (q : ℕ) [NeZero q] (t : ℝ) (x : ZMod q) : ℂ :=
  ∑ z : ZMod q, Complex.exp
    (Complex.I * (t:ℂ) * ((if z=0 then (q:ℂ) else 0)-1)) * chi (z*(-x))

theorem scalarStep_formula (t : ℝ) (x : ZMod q) :
    scalarStep q t x =
      Complex.exp (-(Complex.I * (t:ℂ))) *
        ((if x=0 then (q:ℂ) else 0) + (Complex.exp (Complex.I*(t:ℂ)*(q:ℂ))-1)) := by
  unfold scalarStep
  have h (z : ZMod q) :
      Complex.exp (Complex.I * (t:ℂ) * ((if z=0 then (q:ℂ) else 0)-1)) * chi (z*(-x)) =
        Complex.exp (-(Complex.I*(t:ℂ))) *
          (chi ((-x)*z) + if z=0 then Complex.exp (Complex.I*(t:ℂ)*(q:ℂ))-1 else 0) := by
    by_cases hz : z=0
    · subst z
      simp only [ite_true,zero_mul,mul_zero,map_zero_eq_one]
      rw [show Complex.I*(t:ℂ)*((q:ℂ)-1) =
        -(Complex.I*(t:ℂ))+(Complex.I*(t:ℂ)*(q:ℂ)) by ring,Complex.exp_add]
      ring
    · simp [hz, mul_neg_one, mul_comm z]
  simp_rw [h, ← Finset.mul_sum, Finset.sum_add_distrib, scalar_sum]
  simp

theorem ham_evolution (t : ℝ) (x : V q d) :
    CyclePilotMatrix.evolution (CayleyPhysical.adj hamDirections) t (0:V q d) x =
      ((q:ℂ)^d)⁻¹ * ∏ i : Fin d, scalarStep q t (x i) := by
  rw [CayleyPhysical.evolution_entry (W:=V q d) ch ch_add_right ch_symm ch_neg
    (by simpa [Fintype.card_fun,ZMod.card] using (vector_sum (p:=q) (n:=d)))
    hamDirections t 0 x]
  simp_rw [CayleyPhysical.F,CayleyPhysical.G,ham_spectrum]
  have hh (a : V q d) :
    ch a 0 * Complex.exp (Complex.I*(t:ℂ)* ∑ i : Fin d, ((if a i=0 then (q:ℂ) else 0)-1)) *
      ((Fintype.card (V q d) : ℂ)⁻¹ * ch a (-x)) =
    ((q:ℂ)^d)⁻¹ * ∏ i : Fin d,
      (Complex.exp (Complex.I*(t:ℂ)*((if a i=0 then (q:ℂ) else 0)-1)) * chi (a i*(-x i))) := by
    simp only [ch,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
      Pi.zero_apply,mul_zero,map_zero_eq_one,Finset.prod_const_one,one_mul,Pi.neg_apply]
    rw [Finset.mul_sum,Complex.exp_sum,Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl (fun a _ => hh a), ← Finset.mul_sum]
  congr 1
  unfold scalarStep
  rw [Fintype.prod_sum]

#print axioms ham_spectrum
#print axioms scalarStep_formula
#print axioms ham_evolution
end NaturalClock
