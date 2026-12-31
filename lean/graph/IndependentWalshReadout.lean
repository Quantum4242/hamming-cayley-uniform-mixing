import IndependentWalshSpectrum

/-! Actual Fourier readout after saturation. Binary-factor residual criterion,
with no residual obstruction when k=0. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
open SwitchCorrelation RelationKernel
variable {d k:ℕ}

theorem physicalPhase_basis (S:Finset (M4 d k)) (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ)) (t:ℝ) (a h:V 2 d) (b:V 2 k):
    physicalPhase mixedB S t (charLabel a h b)=phaseR t (signedSpectrum D W a h b:ℝ) := by
  unfold physicalPhase phaseR
  rw [hlam]
  push_cast
  ring_nf

theorem locked_fourier (S:Finset (M4 d k)) (D:V 2 d→V 2 k→ℤ)
    (W:Fin d→V 2 d→V 2 k→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ))
    (t:ℝ) (ht:∀ i a b,a i=0 → Real.cos (4*t*(W i a b:ℝ))= -1)
    (z:M4 d k):
    (∑ x:M4 d k,physicalPhase mixedB S t x*mixedB x z)=
      (2:ℂ)^d*ch (lift (-1-low z.1)) z.1*
        (∑ b:V 2 k,lowPhase D W t (-1-low z.1) b*ch b z.2) := by
  rw [←Fintype.sum_equiv (tripleEquiv (d:=d) (k:=k))
    (fun x=>physicalPhase mixedB S t (tripleEquiv x)*mixedB (tripleEquiv x) z)
    (fun x=>physicalPhase mixedB S t x*mixedB x z) (fun _=>rfl)]
  simp only [Fintype.sum_prod_type]
  have he (a h:V 2 d) (b:V 2 k):
      physicalPhase mixedB S t (tripleEquiv ((a,h),b))*mixedB (tripleEquiv ((a,h),b)) z=
      (ch (lift a) z.1*lowPhase D W t a b*ch b z.2)*ch (a+1+low z.1) h := by
    change physicalPhase mixedB S t (charLabel a h b)*mixedB (charLabel a h b) z=_
    rw [physicalPhase_basis S D W hlam,phase_factor D W t ht,mixed_label_factor,
      ch_symm h (low z.1),ch_add_left (a+1) (low z.1) h,add_comm a 1]
    ring
  simp_rw [he]
  have hh : (∑ a:V 2 d,∑ h:V 2 d,∑ b:V 2 k,
      (ch (lift a) z.1*lowPhase D W t a b*ch b z.2)*ch (a+1+low z.1) h)=
      ∑ a:V 2 d,∑ b:V 2 k,∑ h:V 2 d,
      (ch (lift a) z.1*lowPhase D W t a b*ch b z.2)*ch (a+1+low z.1) h := by
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  rw [hh,basis_binary_readout]
  simp_rw [mul_assoc,←Finset.mul_sum]

theorem locked_energy (S:Finset (M4 d k)) (D:V 2 d→V 2 k→ℤ)
    (W:Fin d→V 2 d→V 2 k→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ))
    (t:ℝ) (ht:∀ i a b,a i=0 → Real.cos (4*t*(W i a b:ℝ))= -1)
    (z:M4 d k):
    fourierEnergy mixedB (physicalPhase mixedB S t) z=
      ((2:ℝ)^(2*d)*‖∑ b:V 2 k,lowPhase D W t (-1-low z.1) b*ch b z.2‖^2:ℝ) := by
  unfold fourierEnergy energy
  rw [locked_fourier S D W hlam t ht z,Complex.mul_conj,←Complex.sq_norm]
  congr 1
  rw [norm_mul,norm_mul,ch_norm,mul_one,norm_pow]
  norm_num
  rw [mul_pow,←pow_mul,Nat.mul_comm d 2]

theorem locked_residual_iff (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (D:V 2 d→V 2 k→ℤ) (W:Fin d→V 2 d→V 2 k→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ))
    (t:ℝ) (ht:∀ i a b,a i=0 → Real.cos (4*t*(W i a b:ℝ))= -1):
    (∀ x y:M4 d k, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
    ∀ a y, ‖∑ b:V 2 k, lowPhase D W t a b*ch b y‖^2=(2:ℝ)^k := by
  rw [ordinary_uniform_iff_fourier mixedB mixed_add mixed_symm mixed_unit mixed_sum S t
    (physicalPhase mixedB S t) (fun _=>rfl) h0 hs]
  simp_rw [locked_energy S D W hlam t ht]
  have hc: (Fintype.card (M4 d k):ℂ)=(((2:ℝ)^(2*d)*(2:ℝ)^k:ℝ):ℂ) := by
    simp [Fintype.card_prod,Fintype.card_fun,ZMod.card,pow_mul]
    norm_num
  rw [show (Fintype.card (M4 d k):ℂ)=_ from hc]
  simp only [Complex.ofReal_inj]
  have hn : (2:ℝ)^(2*d) ≠0 := by positivity
  simp_rw [mul_right_inj' hn]
  constructor
  · intro h a y
    let x:=lift (-1-a)
    have hlow : low x= -1-a:=low_lift _
    have he: -1-low x=a := by rw [hlow]; abel
    simpa [he] using h (x,y)
  · intro h z
    exact h (-1-low z.1) z.2

theorem locked_pure_uniform (S:Finset (M4 d 0)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (D:V 2 d→V 2 0→ℤ) (W:Fin d→V 2 d→V 2 0→ℤ)
    (hlam:∀ a h b,CayleyPhysical.lam mixedB S (charLabel a h b)=
      (signedSpectrum D W a h b:ℂ))
    (t:ℝ) (ht:∀ i a b,a i=0 → Real.cos (4*t*(W i a b:ℝ))= -1):
    ∀ x y:M4 d 0, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d 0))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d 0):ℝ)⁻¹ := by
  apply (locked_residual_iff S h0 hs D W hlam t ht).mpr
  intro a y
  haveI : Unique (V 2 0) := ⟨⟨0⟩,fun x=>by funext i; exact Fin.elim0 i⟩
  simp only [Fintype.sum_unique,pow_zero,norm_mul,ch_norm,mul_one]
  unfold lowPhase
  rw [phase_norm]
  norm_num

#print axioms physicalPhase_basis
#print axioms locked_fourier
#print axioms locked_energy
#print axioms locked_residual_iff
#print axioms locked_pure_uniform
end NaturalClock.IndependentWalsh
