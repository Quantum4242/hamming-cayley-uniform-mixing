import RelationAlgebraicGaps

/-! Reused integral coordinate construction from QWM-06 v1.0.0
(reproduction/src/CyclePilotSpectralInput.lean), isolated here to avoid
bringing in the entire decision dependency stack. The only adaptation is
the namespace/frequency name; the rational spanning and denominator proof
is unchanged. See https://github.com/Quantum4242/quantum-uniform-mixing-decidability/blob/v1.0.0/reproduction/src/CyclePilotSpectralInput.lean -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace RelationKernel

def gapFreq {I:Type*} [Fintype I] (b:I→ℝ) (w:I→ℤ) : ℝ :=
  ∑ i,(w i:ℝ)*b i

theorem clear_denominators {J : Type*} [Fintype J] (q : J → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : J → ℤ, ∀ j, (a j : ℚ) = (D : ℚ) * q j := by
  classical
  let D := ∏ j, (q j).den
  have hD : 0 < D := Finset.prod_pos (fun j _ => Nat.pos_of_ne_zero (q j).den_nz)
  have hex (j : J) : ∃ a : ℤ, (a : ℚ) = (D : ℚ) * q j := by
    have hd : (q j).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (mem_univ j)
    obtain ⟨e,he⟩ := hd
    refine ⟨(e : ℤ) * (q j).num, ?_⟩
    rw [he, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hn : ((q j).den : ℚ) ≠ 0 := by exact_mod_cast (q j).den_nz
    calc
      _ = ((q j).den : ℚ) * (e : ℚ) * ((q j).num / ((q j).den : ℚ)) := by field_simp
      _ = _ := by rw [Rat.num_div_den] 
  choose a ha using hex
  exact ⟨D,hD,a,ha⟩

theorem integral_frequency_coordinates {n : Type*} [Fintype n]
    (l : n → RA) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : Fin d → RA, ∃ w : n → Fin d → ℤ,
      LinearIndependent ℚ (fun i => (b i : ℝ)) ∧
      ∀ j, (l j : ℝ) = gapFreq (fun i => (b i : ℝ)) (w j) := by
  classical
  let S : Submodule ℚ RA := Submodule.span ℚ (insert 1 (Set.range l))
  let : FiniteDimensional ℚ S := FiniteDimensional.span_of_finite ℚ
    (Set.finite_insert.mpr (Set.finite_range l))
  let oneS : S := ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
  have hone : oneS ≠ 0 := by intro h; exact one_ne_zero (congrArg Subtype.val h)
  let : Nontrivial S := ⟨⟨oneS,0,hone⟩⟩
  let d := Module.finrank ℚ S
  have hd : 0 < d := Module.finrank_pos_iff.mpr inferInstance
  let B := Module.finBasis ℚ S
  let x : n → S := fun j => ⟨l j, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  let q : n × Fin d → ℚ := fun ji => B.repr (x ji.1) ji.2
  obtain ⟨D,hD,a,ha⟩ := clear_denominators q
  let v : Fin d → RA := fun i => B i
  let b : Fin d → RA := fun i => v i / (D : RA)
  let w : n → Fin d → ℤ := fun j i => a (j,i)
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  let f : S →ₗ[ℚ] ℝ := (algebraicClosure ℚ ℝ).val.toLinearMap.comp S.subtype
  have hfinj : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hv : LinearIndependent ℚ (fun i => (v i : ℝ)) :=
    B.linearIndependent.map' f (LinearMap.ker_eq_bot_of_injective hfinj)
  have hscaled := hv.map' (LinearMap.mulRight ℚ ((D : ℝ)⁻¹))
    (LinearMap.ker_eq_bot_of_injective (mul_left_injective₀ (inv_ne_zero hDreal)))
  refine ⟨d,hd,b,w,?_,?_⟩
  · convert hscaled using 1
    funext i
    change ((v i / (D : RA) : RA) : ℝ) = (v i : ℝ) * (D : ℝ)⁻¹
    simp [div_eq_mul_inv]
  · intro j
    have hs := congrArg f (B.sum_repr (x j))
    simp only [map_sum, map_smul] at hs
    have hs' : (∑ i, (q (j,i) : ℝ) * (v i : ℝ)) = (l j : ℝ) := hs
    rw [← hs', gapFreq]
    apply sum_congr rfl
    intro i _
    have hi := congrArg (fun r : ℚ => (r : ℝ)) (ha (j,i))
    push_cast at hi
    change (q (j,i) : ℝ) * (v i : ℝ) = (a (j,i) : ℝ) * ((v i / (D : RA) : RA) : ℝ)
    rw [hi]
    change (q (j,i) : ℝ) * (v i : ℝ) = ((D : ℝ) * (q (j,i) : ℝ)) * ((v i : ℝ) / (D : ℝ))
    field_simp





variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (orders:ι→ℕ) [∀ i,NeZero (orders i)]
variable (S:∀ i,Finset (ZMod (orders i)))

theorem local_gap_coordinates (hs:∀ i x,x∈S i → -x∈S i) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : Fin d → RA,
    ∃ w : ∀ i,ZMod (orders i) → Fin d → ℤ,
      LinearIndependent ℚ (fun j => (b j:ℝ)) ∧
      ∀ i k, gapLambda orders S i k =
        (gapFreq (fun j => (b j:ℝ)) (w i k):ℂ) := by
  obtain ⟨d,hd,b,w,hb,hw⟩ := integral_frequency_coordinates
    (fun ik : Σ i,ZMod (orders i) => gapReal orders S hs ik.1 ik.2)
  refine ⟨d,hd,b,fun i k=>w ⟨i,k⟩,hb,?_⟩
  intro i k
  rw [← gapReal_coe orders S hs i k,hw ⟨i,k⟩]

#print axioms clear_denominators
#print axioms integral_frequency_coordinates
#print axioms local_gap_coordinates
end RelationKernel

