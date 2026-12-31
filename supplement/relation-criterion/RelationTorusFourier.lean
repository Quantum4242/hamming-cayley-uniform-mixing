import RelationLaurentPhysical

/-! Normalization on the entire phase torus, not merely physical clock times.
Local Fourier inverse autocorrelation contracts over the relation kernel.
-/
noncomputable section
open Finset Classical AddChar ZMod BentFourier Complex
open scoped BigOperators ComplexConjugate
namespace RelationKernel

theorem scalar_phase_autocorr {n:ℕ} [NeZero n]
    (z : ZMod n → ℂ) (hz : ∀ k, z k * conj (z k) = 1) (h : ZMod n) :
    (∑ x : ZMod n,
      (∑ k : ZMod n, z k * ((n:ℂ)⁻¹ * chi (k*(-x)))) *
      conj (∑ l : ZMod n, z l * ((n:ℂ)⁻¹ * chi (l*(-(x+h)))))) =
    if h = 0 then 1 else 0 := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hterm (x k l : ZMod n) :
      (z k * ((n:ℂ)⁻¹ * chi (k*(-x)))) *
        conj (z l * ((n:ℂ)⁻¹ * chi (l*(-(x+h))))) =
      (z k * conj (z l) * ((n:ℂ)⁻¹ * (n:ℂ)⁻¹ * chi (l*h))) * chi ((l-k)*x) := by
    simp only [map_mul, map_inv₀, map_natCast, conj_chi]
    rw [show -(l * -(x+h)) = l*x+l*h by ring,
      show k * -x = -(k*x) by ring]
    rw [show (l-k)*x = -(k*x)+l*x by ring]
    simp only [map_add_eq_mul]
    ring
  simp_rw [map_sum,Finset.sum_mul_sum,hterm]
  let f (x k l : ZMod n) := (z k * conj (z l) * ((n:ℂ)⁻¹ * (n:ℂ)⁻¹ * chi (l*h))) * chi ((l-k)*x)
  change (∑ x, ∑ k, ∑ l, f x k l) = _
  have hreorder : (∑ x, ∑ k, ∑ l, f x k l) = ∑ k, ∑ l, ∑ x, f x k l := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
  rw [hreorder]
  unfold f
  simp_rw [← Finset.mul_sum,scalar_sum,sub_eq_zero,mul_ite,mul_zero]
  simp_rw [Finset.sum_ite_eq' Finset.univ]
  simp_rw [hz,one_mul]
  have hterm₂ (k:ZMod n) :
      (n:ℂ)⁻¹ * (n:ℂ)⁻¹ * chi (k*h) * (n:ℂ) = (n:ℂ)⁻¹ * chi (h*k) := by
    rw [mul_comm h k]
    field_simp
  simp only [mem_univ,ite_true,hterm₂]
  rw [← Finset.mul_sum, scalar_sum]
  split_ifs <;> simp [hn]

variable {ι G : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype G] [DecidableEq G] [AddCommGroup G]
variable (orders:ι→ℕ) [∀ i,NeZero (orders i)]
variable (π:CyclicProduct orders→+G)

omit [Fintype ι] [DecidableEq ι] in
theorem local_phase_autocorr (z : ∀ i,ZMod (orders i)→ℂ)
    (hz : ∀ i k,z i k * conj (z i k)=1) (i:ι) (h:ZMod (orders i)) :
    (∑ x : ZMod (orders i), phaseAmp orders z i x *
      conj (phaseAmp orders z i (x+h))) = if h=0 then 1 else 0 := by
  exact scalar_phase_autocorr (z i) (hz i) h

theorem product_phase_autocorr (z : ∀ i,ZMod (orders i)→ℂ)
    (hz : ∀ i k,z i k * conj (z i k)=1) (h:CyclicProduct orders) :
    (∑ x : CyclicProduct orders, prodFun (phaseAmp orders z) x *
      conj (prodFun (phaseAmp orders z) (x+h))) = if h=0 then 1 else 0 := by
  unfold prodFun
  simp_rw [map_prod, ← Finset.prod_mul_distrib,Pi.add_apply]
  rw [← Fintype.prod_sum (fun i (x:ZMod (orders i)) => phaseAmp orders z i x *
    conj (phaseAmp orders z i (x+h i)))]
  simp_rw [local_phase_autocorr orders z hz]
  split_ifs with hh
  · simp [hh]
  · have hex : ∃ i,h i≠0 := by
      by_contra! hcontra
      exact hh (funext hcontra)
    obtain ⟨i,hi⟩ := hex
    exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem phase_prob_mass (z : ∀ i,ZMod (orders i)→ℂ)
    (hz : ∀ i k,z i k * conj (z i k)=1) :
    ∑ g:G, prob π (phaseAmp orders z) g = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp_rw [cast_prob]
  rw [fiber_weighted]
  simp_rw [kernel_translate]
  have hconj (y : CyclicProduct orders) :
      prodFun (cFun (phaseAmp orders z)) y =
        conj (prodFun (phaseAmp orders z) y) := by
    simp [prodFun,cFun,map_prod]
  simp_rw [hconj,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [product_phase_autocorr orders z hz]
  have hzero : ∀ u : π.ker, u.val=0 ↔ u=0 := by
    intro u
    constructor
    · exact fun h => Subtype.ext h
    · rintro rfl
      rfl
  simp [hzero]

variable {ν : Type*} [Fintype ν]
open RelationLaurentEval

theorem torus_prob_mass (w : ∀ i,ZMod (orders i)→ν→ℤ) (z : ν→Circle) :
    ∑ g:G, prob π (torusAmp orders w z) g = 1 := by
  apply phase_prob_mass orders π
  intro i k
  rw [Complex.mul_conj,Circle.normSq_coe]
  simp

theorem torus_collision_centered (w : ∀ i,ZMod (orders i)→ν→ℤ) (z z' : ν→Circle) :
    eval (Sum.elim z z') (jointLaurent orders π w) =
      (centeredGram (prob π (torusAmp orders w z)) (prob π (torusAmp orders w z')) : ℂ) := by
  rw [eval_jointLaurent]
  exact jointCollision_centered π _ _ (torus_prob_mass orders π w z) (torus_prob_mass orders π w z')

theorem torus_collision_uniform_iff (w : ∀ i,ZMod (orders i)→ν→ℤ) (z : ν→Circle) :
    eval z (collisionLaurent orders π w w) = 0 ↔
      ∀ g:G, prob π (torusAmp orders w z) g = 1/(Fintype.card G:ℝ) := by
  rw [eval_collisionLaurent]
  exact jointCollision_uniform_iff π _ (torus_prob_mass orders π w z)

#print axioms scalar_phase_autocorr
#print axioms product_phase_autocorr
#print axioms phase_prob_mass
#print axioms torus_prob_mass
#print axioms torus_collision_centered
#print axioms torus_collision_uniform_iff
end RelationKernel
