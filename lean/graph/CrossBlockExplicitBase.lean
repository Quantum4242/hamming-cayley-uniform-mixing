import CrossBlockContraction

/-! Fixed one-block identities used in an unbounded interacting family.
Finite certificates below inspect only 64 fixed characters of one seed. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation SwitchProduct SwitchIntegerData SwitchClockLogic
open scoped BigOperators ComplexConjugate
namespace CrossBlock

def Ibase : Finset R := {0,5}
def xbit : G := (2,0,0)

theorem Ibase_instant : Instant (mc Ibase) (nc Ibase) := Or.inl ⟨by decide,by decide⟩

theorem block_uniform_corr (t:ℝ) (ht:locked t) (e:G) (hne:e≠0) :
    physicalCorr b (conn Ibase) t e=0 := by
  have hi:UniformAt Ibase t := (switch_instantaneous_iff _ _).mpr ⟨ht,Ibase_instant⟩
  have h:=finite_mixture_iff_corr (G:=G) (J:=Unit) b b_add b_symm b_unit bsum_for
    (conn Ibase) (conn_nonzero _) (conn_symm _) (fun _=>t) (fun _=>1) (by simp)
  have hh : ∀ e:G,e≠0→physicalCorr b (conn Ibase) t e=0 := by
    apply (by simpa [UniformAt,one_div] using h :
      UniformAt Ibase t ↔ ∀ e:G,e≠0→physicalCorr b (conn Ibase) t e=0).mp
    exact hi
  exact hh _ hne

theorem base_level_mod4 : ∀ a:G,(2*fastHalf a+∑ r∈Ibase,sgn a r)%4=0 := by decide

theorem base_half_phase (a:G) : physicalPhase b (conn Ibase) (Real.pi/2) a=1 := by
  unfold physicalPhase
  rw [lam_exact]
  let q : ℤ := (2*fastHalf a+∑ r∈Ibase,sgn a r)/4
  have hq : 2*fastHalf a+∑ r∈Ibase,sgn a r = 4*q := by
    dsimp [q]
    have hh:=base_level_mod4 a
    omega
  rw [hq]
  push_cast
  rw [show Complex.I*((Real.pi:ℂ)/2)*(4*(q:ℂ))=(q:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_int_mul]
  simp [Complex.exp_two_pi_mul_I]

def wCount (e:G) (j:Fin 8) : ℤ :=
  ((univ.filter fun a:G=>dot a xbit=0 ∧ delta Ibase a e%8=j.val).card:ℤ) -
  ((univ.filter fun a:G=>dot a xbit=2 ∧ delta Ibase a e%8=j.val).card:ℤ)

def wReduced (e:G) (j:Fin 4) : ℤ :=
  wCount e ⟨j.val,by omega⟩-wCount e ⟨j.val+4,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem weighted_local_table :
    (∀ j:Fin 4,wReduced xbit j=if j=0 then -32 else 0) ∧
    (∀ j:Fin 4,wReduced EE j=if j=2 then -32 else 0) := by decide

theorem xbit_char (a:G) :
    b a xbit=if dot a xbit=0 then 1 else -1 := by
  have hh:∀ a:G,dot a xbit=0∨dot a xbit=2 := by decide
  rcases hh a with hz|hz <;> simp [b,hz,chi2,show (2:ZMod 4)≠0 by decide]

def weightedBlock (t:ℝ) (e:G) : ℂ :=
  ∑ a:G,b a xbit * (physicalPhase b (conn Ibase) t (a+e)*conj (physicalPhase b (conn Ibase) t a))

theorem weighted_atom (t:ℝ) (a e:G) :
    physicalPhase b (conn Ibase) t (a+e)*conj (physicalPhase b (conn Ibase) t a)=root t ^ delta Ibase a e := by
  rw [root_pow]
  unfold physicalPhase
  rw [← Complex.exp_conj,← Complex.exp_add,lam_exact,lam_exact]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_intCast]
  have hd : ((2*delta Ibase a e:ℤ):ℂ) =
      ((2*fastHalf (a+e)+∑ r∈Ibase,sgn (a+e) r:ℤ):ℂ) -
      ((2*fastHalf a+∑ r∈Ibase,sgn a r:ℤ):ℂ) := by
    rw [← Int.cast_sub]
    congr 1
    unfold delta gap
    rw [mul_add,Finset.mul_sum]
    simp_rw [half_sign,Finset.sum_sub_distrib]
    ring
  push_cast at hd ⊢
  linear_combination Complex.I*(t:ℂ)*(-hd)

theorem weighted_hist (t:ℝ) (e:G) (ht:locked t) :
    weightedBlock t e=∑ j:Fin 4,(wReduced e j:ℂ)*root t ^ j.val := by
  classical
  unfold weightedBlock
  simp_rw [weighted_atom,xbit_char,power_res _ (root_eight ht)]
  have he:∀ a:G,dot a xbit≠0→dot a xbit=2 := by decide
  have hsplit :
      (∑ a:G,(if dot a xbit=0 then (1:ℂ) else -1)*root t ^ (residue (delta Ibase a e)).val)
       = (∑ a∈univ.filter (fun a:G=>dot a xbit=0),root t ^ (residue (delta Ibase a e)).val) -
         ∑ a∈univ.filter (fun a:G=>dot a xbit=2),root t ^ (residue (delta Ibase a e)).val := by
    simp_rw [Finset.sum_filter]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha:dot a xbit=0
    · simp [ha,show (0:ZMod 4)≠2 by decide]
    · simp [he a ha,show (2:ZMod 4)≠0 by decide]
  rw [hsplit]
  rw [fiber_hist _ univ (fun a=>residue (delta Ibase a e)) (fun j=>root t ^ j.val) (by simp)]
  rw [fiber_hist _ univ (fun a=>residue (delta Ibase a e)) (fun j=>root t ^ j.val) (by simp)]
  rw [←Finset.sum_sub_distrib]
  have hh (j:Fin 8) :
      (((univ.filter (fun a:G=>dot a xbit=0)).filter
         (fun a=>residue (delta Ibase a e)=j)).card:ℂ)*root t^j.val -
      (((univ.filter (fun a:G=>dot a xbit=2)).filter
         (fun a=>residue (delta Ibase a e)=j)).card:ℂ)*root t^j.val
      = (wCount e j:ℂ)*root t^j.val := by
    unfold wCount
    push_cast
    simp only [Finset.filter_filter,res_eq]
    ring
  simp_rw [hh]
  rw [Fin.sum_univ_add (a:=4) (b:=4)]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold wReduced
  push_cast
  have h0 : Fin.castAdd 4 j = (⟨j.val,by omega⟩:Fin 8) := by rfl
  have h4 : Fin.natAdd 4 j = (⟨j.val+4,by omega⟩:Fin 8) := by apply Fin.ext; simp [Nat.add_comm]
  rw [h0,h4]
  change (wCount e _ : ℂ)*root t^j.val+(wCount e _:ℂ)*root t^(j.val+4)=_
  rw [pow_add,root_four ht]
  ring

theorem weighted_nonzero (t:ℝ) (ht:locked t) :
    weightedBlock t xbit≠0 ∧ weightedBlock t EE≠0 := by
  rw [weighted_hist t xbit ht,weighted_hist t EE ht]
  simp_rw [weighted_local_table.1,weighted_local_table.2]
  constructor
  · norm_num [Fin.sum_univ_four]
  · simp [Fin.sum_univ_four,root_ne]

#print axioms Ibase_instant
#print axioms block_uniform_corr
#print axioms base_half_phase
#print axioms weighted_local_table
#print axioms weighted_hist
#print axioms weighted_nonzero
end CrossBlock
