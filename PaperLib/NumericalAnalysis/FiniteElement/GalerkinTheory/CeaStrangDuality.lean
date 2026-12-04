module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert

/-!
# Abstract Finite Element Error Theory: Céa, Strang, and Aubin–Nitsche

This module develops a unified abstract finite element error theory in the namespace
`NumericalAnalysis.GalerkinFEM`, extending the Lax–Milgram and Galerkin foundations of
`Mathlib.Analysis.InnerProductSpace.LaxMilgram`, `TauCeti.Analysis.InnerProductSpace.LaxMilgram`,
and `PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert` (and its upstream `Galerkin`
module):

1. **Energy norm, discrete well-posedness, and Galerkin orthogonality**: the energy seminorm/norm
   `energyNorm a v = √(a v v)` and its equivalence with the ambient norm, discrete Galerkin
   existence, uniqueness, and stability on closed subspaces, and abstract Galerkin orthogonality
   `galerkin_orthogonality`.
2. **Céa's lemma and exact symmetric energy-norm projection**: quasi-optimality
   `cea_quasiOptimality` (`‖u - u_h‖ ≤ (M / α) * infDist u V_h`), the energy-norm Pythagorean
   identity `energyNorm_pythagoras`, exact energy-norm best approximation
   `energyNorm_galerkin_bestApprox` (`‖u - u_h‖_a = ⨅ v_h ∈ V_h, ‖u - v_h‖_a`), and the sharper
   symmetric bound `cea_symmetric_sqrt_ratio` (`‖u - u_h‖ ≤ √(M / α) * infDist u V_h`).
3. **Strang's first lemma (variational crimes with quadrature and form perturbations)**:
   pointwise (`strang_first_lemma_pointwise`) and infimum (`strang_first_lemma`) error bounds
   in terms of the dual norms of `a - a_h` and `f - f_h` on `V_h`, together with the exact
   supremum characterization `opNorm_strongDual_eq_sSup`.
4. **Strang's second lemma (nonconforming finite elements)**: error control on an ambient broken
   space `X` containing `V_cont` and a nonconforming discrete space `V_h` (without `V_h ≤ V_cont`)
   via `strang_second_nonconforming_lemma`.
5. **Abstract Aubin–Nitsche pivot-space duality**: the adjoint approximation factor
   `adjointApproxFactor`, the sharp supremum duality bound `aubin_nitsche_pivot_l2_bound`,
   combined Céa + Aubin–Nitsche superlinear estimates, and a mesh-rate bridge.
6. **Non-vacuity and separation witnesses**: explicit finite-dimensional witnesses for symmetric
   energy-norm projection, genuinely nonconforming Strang's second lemma (`¬ V_h ≤ V_cont`), and
   Aubin–Nitsche pivot duality.

## Main declarations

* `NumericalAnalysis.GalerkinFEM.energyNorm`, `NumericalAnalysis.GalerkinFEM.energyNorm_equivalence`
* `NumericalAnalysis.GalerkinFEM.discrete_galerkin_wellPosed`,
  `NumericalAnalysis.GalerkinFEM.galerkin_orthogonality`
* `NumericalAnalysis.GalerkinFEM.cea_quasiOptimality`,
  `NumericalAnalysis.GalerkinFEM.energyNorm_galerkin_bestApprox`,
  `NumericalAnalysis.GalerkinFEM.cea_symmetric_sqrt_ratio`
* `NumericalAnalysis.GalerkinFEM.opNorm_strongDual_eq_sSup`,
  `NumericalAnalysis.GalerkinFEM.strang_first_lemma_pointwise`,
  `NumericalAnalysis.GalerkinFEM.strang_first_lemma`
* `NumericalAnalysis.GalerkinFEM.strang_second_nonconforming_pointwise`,
  `NumericalAnalysis.GalerkinFEM.strang_second_nonconforming_lemma`
* `NumericalAnalysis.GalerkinFEM.adjointApproxFactor`,
  `NumericalAnalysis.GalerkinFEM.aubin_nitsche_pivot_l2_bound`,
  `NumericalAnalysis.GalerkinFEM.aubin_nitsche_combined_cea_bound`,
  `NumericalAnalysis.GalerkinFEM.aubin_nitsche_combined_symmetric_bound`
* `NumericalAnalysis.GalerkinFEM.exists_symmetric_energy_projection_witness`,
  `NumericalAnalysis.GalerkinFEM.exists_nonconforming_strang_second_witness`,
  `NumericalAnalysis.GalerkinFEM.exists_aubin_nitsche_pivot_witness`
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NumericalAnalysis.GalerkinFEM

/-! ### 1. Energy Norm, Discrete Well-Posedness, and Galerkin Orthogonality -/

section EnergyNorm

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **energy norm** `‖v‖_a := √(a v v)` induced by a positive semidefinite (in particular,
coercive) continuous bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ`. -/
def energyNorm (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : ℝ :=
  Real.sqrt (a v v)

/-- Definitional unfolding of `NumericalAnalysis.GalerkinFEM.energyNorm`. -/
theorem energyNorm_def (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    energyNorm a v = Real.sqrt (a v v) := by
  rfl

/-- The energy norm is always nonnegative. -/
@[simp]
theorem energyNorm_nonneg (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    0 ≤ energyNorm a v :=
  Real.sqrt_nonneg _

/-- Evaluating `energyNorm` at `0` yields `0`. -/
@[simp, grind =]
theorem energyNorm_zero (a : V →L[ℝ] V →L[ℝ] ℝ) :
    energyNorm a 0 = 0 := by
  simp [energyNorm_def]

/-- Squaring `energyNorm a v` recovers `a v v` whenever `0 ≤ a v v`. -/
theorem energyNorm_sq {a : V →L[ℝ] V →L[ℝ] ℝ} {v : V} (hpos : 0 ≤ a v v) :
    (energyNorm a v) ^ 2 = a v v :=
  Real.sq_sqrt hpos

/-- Symmetry of `energyNorm` under negation: `energyNorm a (-v) = energyNorm a v`. -/
@[simp, grind =]
theorem energyNorm_neg (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) :
    energyNorm a (-v) = energyNorm a v := by
  simp [energyNorm_def]

/-- Positive homogeneity of `energyNorm`: `energyNorm a (c • v) = |c| * energyNorm a v`. -/
theorem energyNorm_smul (a : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (v : V) :
    energyNorm a (c • v) = |c| * energyNorm a v := by
  rw [energyNorm_def, energyNorm_def, map_smul, map_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- **Norm equivalence for `energyNorm`**: if `a` is `α`-coercive (`0 < α`) and `M`-bounded
(`0 ≤ M`), then `√α * ‖v‖ ≤ ‖v‖_a ≤ √M * ‖v‖` for all `v : V`. -/
theorem energyNorm_equivalence {a : V →L[ℝ] V →L[ℝ] ℝ} {α M : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖) (v : V) :
    Real.sqrt α * ‖v‖ ≤ energyNorm a v ∧ energyNorm a v ≤ Real.sqrt M * ‖v‖ := by
  constructor
  · have h1 : Real.sqrt (α * ‖v‖ ^ 2) ≤ Real.sqrt (a v v) := Real.sqrt_le_sqrt (hcoer v)
    rw [Real.sqrt_mul hα.le, Real.sqrt_sq (norm_nonneg v)] at h1
    exact h1
  · have h2 : a v v ≤ M * ‖v‖ ^ 2 := by
      calc a v v ≤ |a v v| := le_abs_self _
        _ ≤ M * ‖v‖ * ‖v‖ := hbdd v v
        _ = M * ‖v‖ ^ 2 := by ring
    have h3 : Real.sqrt (a v v) ≤ Real.sqrt (M * ‖v‖ ^ 2) := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_mul hM, Real.sqrt_sq (norm_nonneg v)] at h3
    exact h3

/-- Definiteness of `energyNorm` for a coercive bilinear form on a normed space:
`energyNorm a v = 0 ↔ v = 0`. -/
theorem energyNorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E →L[ℝ] E →L[ℝ] ℝ} (ha : IsCoercive a) (v : E) :
    energyNorm a v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    by_contra hne
    obtain ⟨α, hα, hcoer⟩ := ha
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne
    have hpos : 0 < a v v := lt_of_lt_of_le (by positivity) (hcoer v)
    have hsq : (energyNorm a v) ^ 2 = a v v := energyNorm_sq hpos.le
    rw [hv, zero_pow two_ne_zero] at hsq
    linarith
  · rintro rfl
    exact energyNorm_zero a

end EnergyNorm

section WellPosednessAndOrthogonality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Discrete Galerkin well-posedness**: for an `α`-coercive continuous bilinear form `a` on a
real inner product space `V`, a complete (hence closed) subspace `V_h ≤ V`, and a continuous linear
functional `f : StrongDual ℝ V`, there exists a unique discrete solution `u_h ∈ V_h` solving
`a u_h v_h = f v_h` for all `v_h ∈ V_h`, satisfying the stability bound `‖u_h‖ ≤ ‖f‖ / α`. -/
theorem discrete_galerkin_wellPosed {a : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (V_h : Submodule ℝ V) [CompleteSpace V_h] (f : StrongDual ℝ V) :
    (∃! u_h : V, u_h ∈ V_h ∧ ∀ v_h ∈ V_h, a u_h v_h = f v_h) ∧
      ∀ u_h : V, u_h ∈ V_h → (∀ v_h ∈ V_h, a u_h v_h = f v_h) → ‖u_h‖ ≤ ‖f‖ / α := by
  have ha : IsCoercive a := ⟨α, hα, fun v ↦ by simpa [sq, mul_assoc] using hcoer v⟩
  refine ⟨ha.existsUnique_mem_forall_eq V_h f, fun u_h hu_mem hu_eq ↦ ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg u_h) with h0 | hpos
  · rw [← h0]
    exact div_nonneg (norm_nonneg f) hα.le
  · have h1 : α * ‖u_h‖ * ‖u_h‖ ≤ ‖f‖ * ‖u_h‖ := by
      calc α * ‖u_h‖ * ‖u_h‖ = α * ‖u_h‖ ^ 2 := by ring
        _ ≤ a u_h u_h := hcoer u_h
        _ = f u_h := hu_eq u_h hu_mem
        _ ≤ |f u_h| := le_abs_self _
        _ ≤ ‖f‖ * ‖u_h‖ := by simpa only [Real.norm_eq_abs] using f.le_opNorm u_h
    have h2 : α * ‖u_h‖ ≤ ‖f‖ := le_of_mul_le_mul_right h1 hpos
    rw [le_div_iff₀ hα, mul_comm]
    exact h2

/-- Closed-subspace version of `discrete_galerkin_wellPosed` on a complete Hilbert space `V`. -/
theorem discrete_galerkin_wellPosed_of_isClosed [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    {V_h : Submodule ℝ V} (hclosed : IsClosed (V_h : Set V)) (f : StrongDual ℝ V) :
    (∃! u_h : V, u_h ∈ V_h ∧ ∀ v_h ∈ V_h, a u_h v_h = f v_h) ∧
      ∀ u_h : V, u_h ∈ V_h → (∀ v_h ∈ V_h, a u_h v_h = f v_h) → ‖u_h‖ ≤ ‖f‖ / α := by
  have : CompleteSpace V_h := hclosed.completeSpace_coe
  exact discrete_galerkin_wellPosed hα hcoer V_h f

/-- **Galerkin orthogonality**: if `u : V` solves the continuous variational problem
`a u v = f v` (`∀ v : V`) and `u_h : V` solves the conforming discrete problem
`a u_h v_h = f v_h` (`∀ v_h ∈ V_h`), then the error `u - u_h` is left `a`-orthogonal to `V_h`:
`a (u - u_h) v_h = 0` for all `v_h ∈ V_h`. -/
theorem galerkin_orthogonality {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E →L[ℝ] E →L[ℝ] ℝ} {f : StrongDual ℝ E} {V_h : Submodule ℝ E} {u u_h : E}
    (hu : ∀ v : E, a u v = f v) (hu_h : ∀ v_h ∈ V_h, a u_h v_h = f v_h)
    {v_h : E} (hv_h : v_h ∈ V_h) :
    a (u - u_h) v_h = 0 := by
  rw [map_sub, sub_apply, hu v_h, hu_h v_h hv_h, sub_self]

/-- Specialization of `galerkin_orthogonality` to the Lax–Milgram continuous solution
`ha.solutionOfFunctional f` and discrete Galerkin solution `ha.galerkinSolution V_h f`. -/
theorem galerkin_orthogonality_of_isCoercive [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (ha : IsCoercive a) (V_h : Submodule ℝ V) [CompleteSpace V_h] (f : StrongDual ℝ V)
    {v_h : V} (hv_h : v_h ∈ V_h) :
    a (ha.solutionOfFunctional f - ha.galerkinSolution V_h f) v_h = 0 :=
  galerkin_orthogonality (ha.apply_solutionOfFunctional_eq f)
    (fun _ hw ↦ ha.apply_galerkinSolution_eq V_h f hw) hv_h

end WellPosednessAndOrthogonality

/-! ### 2. Céa's Quasi-Optimality Lemma and Symmetric Energy-Norm Best Approximation -/

section CeaLemma

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma le_mul_infDist_sub {d C : ℝ} (hC : 0 ≤ C) (x : V) (W : Submodule ℝ V)
    (h : ∀ w ∈ W, d ≤ C * ‖x - w‖) :
    d ≤ C * Metric.infDist x (W : Set V) := by
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · simpa using h 0 W.zero_mem
  · rw [← div_le_iff₀' hCpos, Metric.le_infDist ⟨0, W.zero_mem⟩]
    intro w hw
    rw [div_le_iff₀' hCpos, dist_eq_norm]
    exact h w hw

/-- Characterization of `Metric.infDist u (V_h : Set V)` as the indexed infimum
`⨅ v_h : V_h, ‖u - (v_h : V)‖`. -/
theorem infDist_eq_iInf_norm_sub (u : V) (V_h : Submodule ℝ V) :
    Metric.infDist u (V_h : Set V) = ⨅ v_h : V_h, ‖u - (v_h : V)‖ := by
  have : Nonempty V_h := ⟨0⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun v_h ↦ ?_
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem v_h.2
  · rw [Metric.le_infDist ⟨0, V_h.zero_mem⟩]
    intro w hw
    rw [dist_eq_norm]
    exact ciInf_le (f := fun v_h : V_h ↦ ‖u - (v_h : V)‖)
      ⟨0, fun _ ⟨_, hv⟩ ↦ hv ▸ norm_nonneg _⟩ ⟨w, hw⟩

/-- **Céa's quasi-optimality lemma**: if `a : V →L[ℝ] V →L[ℝ] ℝ` is `α`-coercive (`α > 0`) and
`M`-bounded (`M ≥ 0`), and `u_h ∈ V_h` satisfies Galerkin orthogonality
`a (u - u_h) v_h = 0` for all `v_h ∈ V_h`, then
`‖u - u_h‖ ≤ (M / α) * Metric.infDist u V_h`. -/
theorem cea_quasiOptimality {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    {α M : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) :
    ‖u - u_h‖ ≤ (M / α) * Metric.infDist u (V_h : Set V) := by
  refine le_mul_infDist_sub (div_nonneg hM hα.le) u V_h fun v_h hv_h ↦ ?_
  set e : V := u - u_h
  rcases eq_or_lt_of_le (norm_nonneg e) with he | he
  · rw [← he]
    exact mul_nonneg (div_nonneg hM hα.le) (norm_nonneg _)
  · have hdiff_mem : u_h - v_h ∈ V_h := V_h.sub_mem hu_h_mem hv_h
    have heq : a e e = a e (u - v_h) := by
      have hsplit : e = (u - v_h) - (u_h - v_h) := by simp [e]
      nth_rw 2 [hsplit]
      rw [map_sub, horth (u_h - v_h) hdiff_mem, sub_zero]
    have h1 : α * ‖e‖ * ‖e‖ ≤ M * ‖u - v_h‖ * ‖e‖ := by
      calc α * ‖e‖ * ‖e‖ = α * ‖e‖ ^ 2 := by ring
        _ ≤ a e e := hcoer e
        _ = a e (u - v_h) := heq
        _ ≤ |a e (u - v_h)| := le_abs_self _
        _ ≤ M * ‖e‖ * ‖u - v_h‖ := hbdd e (u - v_h)
        _ = M * ‖u - v_h‖ * ‖e‖ := by ring
    have h2 : α * ‖e‖ ≤ M * ‖u - v_h‖ := le_of_mul_le_mul_right h1 he
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    linarith

/-- Variational-equation form of `cea_quasiOptimality` directly from continuous and discrete
variational solutions `u` and `u_h ∈ V_h`. -/
theorem cea_quasiOptimality_of_solutions {a : V →L[ℝ] V →L[ℝ] ℝ} {f : StrongDual ℝ V}
    {V_h : Submodule ℝ V} {α M : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    {u u_h : V} (hu : ∀ v : V, a u v = f v)
    (hu_h_mem : u_h ∈ V_h) (hu_h : ∀ v_h ∈ V_h, a u_h v_h = f v_h) :
    ‖u - u_h‖ ≤ (M / α) * Metric.infDist u (V_h : Set V) :=
  cea_quasiOptimality hα hcoer hM hbdd hu_h_mem fun _ hv ↦
    galerkin_orthogonality hu hu_h hv

/-- **Energy-norm Pythagorean identity**: for a symmetric positive semidefinite bilinear form `a`
and Galerkin-orthogonal approximation `u_h ∈ V_h`,
`‖u - v_h‖_a ^ 2 = ‖u - u_h‖_a ^ 2 + ‖u_h - v_h‖_a ^ 2` for every `v_h ∈ V_h`. -/
theorem energyNorm_pythagoras {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    (hsym : ∀ x y : V, a x y = a y x) (hpos : ∀ v : V, 0 ≤ a v v)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) {v_h : V} (hv_h : v_h ∈ V_h) :
    (energyNorm a (u - v_h)) ^ 2 =
      (energyNorm a (u - u_h)) ^ 2 + (energyNorm a (u_h - v_h)) ^ 2 := by
  rw [energyNorm_sq (hpos _), energyNorm_sq (hpos _), energyNorm_sq (hpos _)]
  have hmem : u_h - v_h ∈ V_h := V_h.sub_mem hu_h_mem hv_h
  have h1 : a (u - u_h) (u_h - v_h) = 0 := horth (u_h - v_h) hmem
  have h2 : a (u_h - v_h) (u - u_h) = 0 := by rw [hsym, h1]
  have hsplit : u - v_h = (u - u_h) + (u_h - v_h) := by abel
  rw [hsplit]
  simp only [map_add, add_apply, h1, h2]
  ring

/-- **Pointwise energy-norm best approximation**: for a symmetric positive semidefinite form `a`,
the Galerkin approximation `u_h ∈ V_h` minimizes `energyNorm a (u - v_h)` over `V_h`. -/
theorem energyNorm_sub_le {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    (hsym : ∀ x y : V, a x y = a y x) (hpos : ∀ v : V, 0 ≤ a v v)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) {v_h : V} (hv_h : v_h ∈ V_h) :
    energyNorm a (u - u_h) ≤ energyNorm a (u - v_h) := by
  have hpyth := energyNorm_pythagoras hsym hpos hu_h_mem horth hv_h
  have hsq : (energyNorm a (u - u_h)) ^ 2 ≤ (energyNorm a (u - v_h)) ^ 2 := by
    nlinarith [sq_nonneg (energyNorm a (u_h - v_h))]
  exact (sq_le_sq₀ (energyNorm_nonneg a _) (energyNorm_nonneg a _)).mp hsq

/-- **Exact energy-norm projection**: for a symmetric positive semidefinite form `a` and
Galerkin-orthogonal `u_h ∈ V_h`, the energy error equals the exact best-approximation infimum
`‖u - u_h‖_a = ⨅ v_h : V_h, ‖u - v_h‖_a`. -/
theorem energyNorm_galerkin_bestApprox {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    (hsym : ∀ x y : V, a x y = a y x) (hpos : ∀ v : V, 0 ≤ a v v)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) :
    energyNorm a (u - u_h) = ⨅ v_h : V_h, energyNorm a (u - (v_h : V)) := by
  have : Nonempty V_h := ⟨0⟩
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun v_h ↦ energyNorm_sub_le hsym hpos hu_h_mem horth v_h.2
  · exact ciInf_le (f := fun v_h : V_h ↦ energyNorm a (u - (v_h : V)))
      ⟨0, fun _ ⟨_, hv⟩ ↦ hv ▸ energyNorm_nonneg a _⟩ ⟨u_h, hu_h_mem⟩

/-- **Symmetric Céa lemma (`√(M / α)` improvement)**: when `a` is symmetric, `α`-coercive (`α > 0`),
and `M`-bounded (`M ≥ 0`), Galerkin orthogonality yields
`‖u - u_h‖ ≤ √(M / α) * Metric.infDist u V_h`. -/
theorem cea_symmetric_sqrt_ratio {a : V →L[ℝ] V →L[ℝ] ℝ} {V_h : Submodule ℝ V}
    (hsym : ∀ x y : V, a x y = a y x)
    {α M : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) :
    ‖u - u_h‖ ≤ Real.sqrt (M / α) * Metric.infDist u (V_h : Set V) := by
  have hpos : ∀ v : V, 0 ≤ a v v := fun v ↦ (mul_nonneg hα.le (sq_nonneg ‖v‖)).trans (hcoer v)
  refine le_mul_infDist_sub (Real.sqrt_nonneg _) u V_h fun v_h hv_h ↦ ?_
  have heq_l := (energyNorm_equivalence hα hcoer hM hbdd (u - u_h)).1
  have heq_r := (energyNorm_equivalence hα hcoer hM hbdd (u - v_h)).2
  have hbest := energyNorm_sub_le hsym hpos hu_h_mem horth hv_h
  have hchain : Real.sqrt α * ‖u - u_h‖ ≤ Real.sqrt M * ‖u - v_h‖ :=
    heq_l.trans (hbest.trans heq_r)
  have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  rw [Real.sqrt_div hM, div_mul_eq_mul_div, le_div_iff₀ hsqrtα]
  linarith

/-- Variational-equation form of `cea_symmetric_sqrt_ratio`. -/
theorem cea_symmetric_sqrt_ratio_of_solutions {a : V →L[ℝ] V →L[ℝ] ℝ} {f : StrongDual ℝ V}
    {V_h : Submodule ℝ V} (hsym : ∀ x y : V, a x y = a y x)
    {α M : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    {u u_h : V} (hu : ∀ v : V, a u v = f v)
    (hu_h_mem : u_h ∈ V_h) (hu_h : ∀ v_h ∈ V_h, a u_h v_h = f v_h) :
    ‖u - u_h‖ ≤ Real.sqrt (M / α) * Metric.infDist u (V_h : Set V) :=
  cea_symmetric_sqrt_ratio hsym hα hcoer hM hbdd hu_h_mem fun _ hv ↦
    galerkin_orthogonality hu hu_h hv

end CeaLemma

/-! ### 3. Strang's First Lemma (Perturbed Bilinear Form and Quadrature) -/

section StrangFirst

/-- On a nontrivial real normed space `W`, the operator norm of a continuous linear functional
`ℓ : StrongDual ℝ W` equals `sup_{w ≠ 0} |ℓ w| / ‖w‖`. -/
theorem opNorm_strongDual_eq_sSup {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Nontrivial W] (ℓ : StrongDual ℝ W) :
    ‖ℓ‖ = sSup ((fun w : {w : W // w ≠ 0} ↦ |ℓ w.1| / ‖w.1‖) '' Set.univ) := by
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hne : ((fun w : {w : W // w ≠ 0} ↦ |ℓ w.1| / ‖w.1‖) '' Set.univ).Nonempty :=
    ⟨|ℓ w₀| / ‖w₀‖, ⟨⟨w₀, hw₀⟩, Set.mem_univ _, rfl⟩⟩
  have hbdd : BddAbove ((fun w : {w : W // w ≠ 0} ↦ |ℓ w.1| / ‖w.1‖) '' Set.univ) := by
    refine ⟨‖ℓ‖, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr w.2)]
    simpa only [Real.norm_eq_abs] using ℓ.le_opNorm w.1
  refine le_antisymm ?_ ?_
  · refine ℓ.opNorm_le_bound ?_ fun w ↦ ?_
    · exact le_trans (div_nonneg (abs_nonneg _) (norm_nonneg _))
        (le_csSup hbdd ⟨⟨w₀, hw₀⟩, Set.mem_univ _, rfl⟩)
    · by_cases hw : w = 0
      · simp [hw]
      · have hmem : |ℓ w| / ‖w‖ ≤
            sSup ((fun x : {x : W // x ≠ 0} ↦ |ℓ x.1| / ‖x.1‖) '' Set.univ) :=
          le_csSup hbdd ⟨⟨w, hw⟩, Set.mem_univ _, rfl⟩
        rw [div_le_iff₀ (norm_pos_iff.mpr hw)] at hmem
        simpa only [Real.norm_eq_abs] using hmem
  · refine csSup_le hne ?_
    rintro _ ⟨w, -, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr w.2)]
    simpa only [Real.norm_eq_abs] using ℓ.le_opNorm w.1

private def toBilinLinearMap {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) :
    E →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
  (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Strang's first lemma (pointwise form)** for a perturbed discrete bilinear form `a_h` and
quadrature functional `f_h` on a conforming subspace `V_h ≤ V`: for every `v_h : V_h`,
`‖u - u_h‖ ≤ (1 + M / α_h) * ‖u - v_h‖ + (1 / α_h) * ‖(a|_{V_h} - a_h) v_h‖`
`+ (1 / α_h) * ‖f|_{V_h} - f_h‖`. -/
theorem strang_first_lemma_pointwise {V_h : Submodule ℝ V}
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ) (f_h : StrongDual ℝ V_h)
    {M α_h : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ (x : V) (w_h : V_h), |a x w_h| ≤ M * ‖x‖ * ‖(w_h : V)‖)
    (hα : 0 < α_h)
    (hcoer : ∀ w_h : V_h, α_h * ‖(w_h : V)‖ ^ 2 ≤ a_h w_h w_h)
    {u : V} (hu : ∀ w_h : V_h, a u w_h = f w_h)
    {u_h : V_h} (hu_h : ∀ w_h : V_h, a_h u_h w_h = f_h w_h)
    (v_h : V_h) :
    ‖u - (u_h : V)‖ ≤
      (1 + M / α_h) * ‖u - (v_h : V)‖ +
        (1 / α_h) * ‖(a.bilinearComp V_h.subtypeL V_h.subtypeL - a_h) v_h‖ +
        (1 / α_h) * ‖f.comp V_h.subtypeL - f_h‖ := by
  let δ_a : ℝ := ‖(a.bilinearComp V_h.subtypeL V_h.subtypeL - a_h) v_h‖
  let δ_f : ℝ := ‖f.comp V_h.subtypeL - f_h‖
  have hδa : ∀ z : V_h, |a v_h z - a_h v_h z| ≤ δ_a * ‖(z : V)‖ := fun z ↦ by
    have h := ((a.bilinearComp V_h.subtypeL V_h.subtypeL - a_h) v_h).le_opNorm z
    simpa only [δ_a, sub_apply, ContinuousLinearMap.bilinearComp_apply,
      Submodule.subtypeL_apply, Real.norm_eq_abs, Submodule.norm_coe] using h
  have hδf : ∀ z : V_h, |f z - f_h z| ≤ δ_f * ‖(z : V)‖ := fun z ↦ by
    have h := (f.comp V_h.subtypeL - f_h).le_opNorm z
    simpa only [δ_f, sub_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Real.norm_eq_abs, Submodule.norm_coe] using h
  have hlin := LinearMap.norm_sub_le_strang_first
    (a := toBilinLinearMap a) (ℓ := f.toLinearMap)
    (a_h := toBilinLinearMap a_h) (ℓ_h := f_h.toLinearMap)
    hM hbdd hα hcoer hu hu_h v_h (norm_nonneg _) hδa (norm_nonneg _) hδf
  have hrew : (δ_a + δ_f) / α_h = (1 / α_h) * δ_a + (1 / α_h) * δ_f := by ring
  linarith

/-- **Strang's first lemma (infimum form)**: under uniform discrete `α_h`-coercivity of `a_h` on
`V_h` and `M`-boundedness of `a`, the conforming finite element error with perturbed bilinear form
`a_h` and quadrature functional `f_h` satisfies the infimum bound over `v_h : V_h` controlling
approximation error plus the bilinear-form and right-hand-side consistency dual norms. -/
theorem strang_first_lemma {V_h : Submodule ℝ V}
    (a : V →L[ℝ] V →L[ℝ] ℝ) (f : StrongDual ℝ V)
    (a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ) (f_h : StrongDual ℝ V_h)
    {M α_h : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ (x : V) (w_h : V_h), |a x w_h| ≤ M * ‖x‖ * ‖(w_h : V)‖)
    (hα : 0 < α_h)
    (hcoer : ∀ w_h : V_h, α_h * ‖(w_h : V)‖ ^ 2 ≤ a_h w_h w_h)
    {u : V} (hu : ∀ w_h : V_h, a u w_h = f w_h)
    {u_h : V_h} (hu_h : ∀ w_h : V_h, a_h u_h w_h = f_h w_h) :
    ‖u - (u_h : V)‖ ≤
      (⨅ v_h : V_h,
        ((1 + M / α_h) * ‖u - (v_h : V)‖ +
          (1 / α_h) * ‖(a.bilinearComp V_h.subtypeL V_h.subtypeL - a_h) v_h‖)) +
        (1 / α_h) * ‖f.comp V_h.subtypeL - f_h‖ := by
  have : Nonempty V_h := ⟨0⟩
  have hsub : ‖u - (u_h : V)‖ - (1 / α_h) * ‖f.comp V_h.subtypeL - f_h‖ ≤
      ⨅ v_h : V_h,
        ((1 + M / α_h) * ‖u - (v_h : V)‖ +
          (1 / α_h) * ‖(a.bilinearComp V_h.subtypeL V_h.subtypeL - a_h) v_h‖) := by
    refine le_ciInf fun v_h ↦ ?_
    linarith [strang_first_lemma_pointwise a f a_h f_h hM hbdd hα hcoer hu hu_h v_h]
  linarith

end StrangFirst

/-! ### 4. Strang's Second Lemma (Nonconforming Finite Element Methods) -/

section StrangSecond

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Strang's second lemma (pointwise form)** for nonconforming discretizations where the discrete
space `V_h ≤ X` need not lie in the continuous solution space `V_cont ≤ X`, working on the broken
sum space `V_cont ⊔ V_h` with discrete bilinear form `a_h : X →L[ℝ] X →L[ℝ] ℝ`:
`‖u - u_h‖ ≤ (1 + M / α_h) * ‖u - v_h‖ + (1 / α_h) * ‖(a_h u)|_{V_h} - f_h‖`. -/
theorem strang_second_nonconforming_pointwise {V_cont V_h : Submodule ℝ X}
    (a_h : X →L[ℝ] X →L[ℝ] ℝ) (f_h : StrongDual ℝ V_h)
    {M α_h : ℝ} (hα : 0 < α_h)
    (hcoer : ∀ w_h : V_h, α_h * ‖(w_h : X)‖ ^ 2 ≤ a_h w_h w_h)
    (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ V_cont ⊔ V_h, ∀ w_h : V_h, |a_h x w_h| ≤ M * ‖x‖ * ‖(w_h : X)‖)
    {u : X} (hu : u ∈ V_cont)
    {u_h : V_h} (hu_h : ∀ w_h : V_h, a_h u_h w_h = f_h w_h)
    (v_h : V_h) :
    ‖u - (u_h : X)‖ ≤
      (1 + M / α_h) * ‖u - (v_h : X)‖ +
        (1 / α_h) * ‖(a_h u).comp V_h.subtypeL - f_h‖ := by
  let δ_nc : ℝ := ‖(a_h u).comp V_h.subtypeL - f_h‖
  have hbdd_u : ∀ w z : V_h, |a_h (u - w) z| ≤ M * ‖u - (w : X)‖ * ‖(z : X)‖ := fun w z ↦
    hbdd (u - w) (Submodule.sub_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right w.2)) z
  have hδ : ∀ z : V_h, |a_h u z - f_h z| ≤ δ_nc * ‖(z : X)‖ := fun z ↦ by
    have h := ((a_h u).comp V_h.subtypeL - f_h).le_opNorm z
    simpa only [δ_nc, sub_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Real.norm_eq_abs, Submodule.norm_coe] using h
  have hlin := LinearMap.norm_sub_le_strang_second
    (a_h := toBilinLinearMap a_h) (ℓ_h := f_h.toLinearMap)
    hα hcoer hM hbdd_u hu_h (norm_nonneg _) hδ v_h
  have hrew : δ_nc / α_h = (1 / α_h) * δ_nc := by ring
  linarith

/-- **Strang's second lemma (nonconforming infimum form)**: for a nonconforming discrete space
`V_h ≤ X` (with no requirement `V_h ≤ V_cont`) and broken-space bilinear form `a_h` bounded on
`(V_cont ⊔ V_h) × V_h` and `α_h`-coercive on `V_h`,
`‖u - u_h‖ ≤ (1 + M / α_h) * Metric.infDist u V_h + (1 / α_h) * ‖(a_h u)|_{V_h} - f_h‖`. -/
theorem strang_second_nonconforming_lemma {V_cont V_h : Submodule ℝ X}
    (a_h : X →L[ℝ] X →L[ℝ] ℝ) (f_h : StrongDual ℝ V_h)
    {M α_h : ℝ} (hα : 0 < α_h)
    (hcoer : ∀ w_h : V_h, α_h * ‖(w_h : X)‖ ^ 2 ≤ a_h w_h w_h)
    (hM : 0 ≤ M)
    (hbdd : ∀ x ∈ V_cont ⊔ V_h, ∀ w_h : V_h, |a_h x w_h| ≤ M * ‖x‖ * ‖(w_h : X)‖)
    {u : X} (hu : u ∈ V_cont)
    {u_h : V_h} (hu_h : ∀ w_h : V_h, a_h u_h w_h = f_h w_h) :
    ‖u - (u_h : X)‖ ≤
      (1 + M / α_h) * Metric.infDist u (V_h : Set X) +
        (1 / α_h) * ‖(a_h u).comp V_h.subtypeL - f_h‖ := by
  have hC : 0 ≤ 1 + M / α_h := by positivity
  have hsub : ‖u - (u_h : X)‖ - (1 / α_h) * ‖(a_h u).comp V_h.subtypeL - f_h‖ ≤
      (1 + M / α_h) * Metric.infDist u (V_h : Set X) := by
    refine le_mul_infDist_sub hC u V_h fun v_h hv_h ↦ ?_
    linarith [strang_second_nonconforming_pointwise a_h f_h hα hcoer hM hbdd hu hu_h ⟨v_h, hv_h⟩]
  linarith

end StrangSecond

/-! ### 5. Abstract Aubin–Nitsche Duality Lemma in a Hilbert Pivot Triple -/

section AubinNitsche

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Aubin–Nitsche adjoint approximation factor**
`sup_{g ∈ H \ {0}} (inf_{w_h ∈ V_h} ‖φ_g - w_h‖_V / ‖g‖_H)`, where
`φ_g = ha.adjointDualSolution ι g` solves `a v φ_g = ⟪g, ι v⟫_H` for all `v : V`. -/
def adjointApproxFactor {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) : ℝ :=
  sSup ((fun g : {g : H // g ≠ 0} ↦
    Metric.infDist (ha.adjointDualSolution ι g.1) (V_h : Set V) / ‖g.1‖) '' Set.univ)

/-- Definitional unfolding of `NumericalAnalysis.GalerkinFEM.adjointApproxFactor`. -/
theorem adjointApproxFactor_def {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) :
    adjointApproxFactor ha ι V_h =
      sSup ((fun g : {g : H // g ≠ 0} ↦
        Metric.infDist (ha.adjointDualSolution ι g.1) (V_h : Set V) / ‖g.1‖) '' Set.univ) := by
  rfl

private lemma bddAbove_adjointApprox_set {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) :
    BddAbove ((fun g : {g : H // g ≠ 0} ↦
      Metric.infDist (ha.adjointDualSolution ι g.1) (V_h : Set V) / ‖g.1‖) '' Set.univ) := by
  refine ⟨‖ha.adjointDualSolution ι‖, ?_⟩
  rintro _ ⟨g, -, rfl⟩
  rw [div_le_iff₀ (norm_pos_iff.mpr g.2)]
  calc Metric.infDist (ha.adjointDualSolution ι g.1) (V_h : Set V)
      ≤ dist (ha.adjointDualSolution ι g.1) 0 := Metric.infDist_le_dist_of_mem V_h.zero_mem
    _ = ‖ha.adjointDualSolution ι g.1‖ := dist_zero_right _
    _ ≤ ‖ha.adjointDualSolution ι‖ * ‖g.1‖ := (ha.adjointDualSolution ι).le_opNorm g.1

private lemma adjointApproxFactor_of_subsingleton [Subsingleton H] {a : V →L[ℝ] V →L[ℝ] ℝ}
    (ha : IsCoercive a) (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) :
    adjointApproxFactor ha ι V_h = 0 := by
  rw [adjointApproxFactor_def]
  have hempty : ((fun g : {g : H // g ≠ 0} ↦
      Metric.infDist (ha.adjointDualSolution ι g.1) (V_h : Set V) / ‖g.1‖) '' Set.univ) = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro g
    exact False.elim (g.2 (Subsingleton.elim g.1 0))
  rw [hempty, Real.sSup_empty]

/-- The Aubin–Nitsche adjoint approximation factor is nonnegative. -/
@[simp]
theorem adjointApproxFactor_nonneg {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) :
    0 ≤ adjointApproxFactor ha ι V_h := by
  by_cases hH : Nontrivial H
  · obtain ⟨g₀, hg₀⟩ := exists_ne (0 : H)
    rw [adjointApproxFactor_def]
    exact le_trans (div_nonneg Metric.infDist_nonneg (norm_nonneg _))
      (le_csSup (bddAbove_adjointApprox_set ha ι V_h) ⟨⟨g₀, hg₀⟩, Set.mem_univ _, rfl⟩)
  · rw [not_nontrivial_iff_subsingleton] at hH
    rw [adjointApproxFactor_of_subsingleton]

/-- Upper bound `adjointApproxFactor ha ι V_h ≤ ‖ha.adjointDualSolution ι‖`. -/
theorem adjointApproxFactor_le_opNorm {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) :
    adjointApproxFactor ha ι V_h ≤ ‖ha.adjointDualSolution ι‖ := by
  by_cases hH : Nontrivial H
  · obtain ⟨g₀, hg₀⟩ := exists_ne (0 : H)
    rw [adjointApproxFactor_def]
    refine csSup_le ⟨_, ⟨⟨g₀, hg₀⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨g, -, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr g.2)]
    calc Metric.infDist (ha.adjointDualSolution ι g.1) (V_h : Set V)
        ≤ dist (ha.adjointDualSolution ι g.1) 0 := Metric.infDist_le_dist_of_mem V_h.zero_mem
      _ = ‖ha.adjointDualSolution ι g.1‖ := dist_zero_right _
      _ ≤ ‖ha.adjointDualSolution ι‖ * ‖g.1‖ := (ha.adjointDualSolution ι).le_opNorm g.1
  · rw [not_nontrivial_iff_subsingleton] at hH
    rw [adjointApproxFactor_of_subsingleton]
    exact norm_nonneg _

/-- Any uniform adjoint regularity-approximation bound `∀ g, infDist φ_g V_h ≤ σ * ‖g‖` (`σ ≥ 0`)
dominates `adjointApproxFactor ha ι V_h`. -/
theorem adjointApproxFactor_le_of_forall {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) {σ : ℝ} (hσ : 0 ≤ σ)
    (hadj : ∀ g : H, Metric.infDist (ha.adjointDualSolution ι g) (V_h : Set V) ≤ σ * ‖g‖) :
    adjointApproxFactor ha ι V_h ≤ σ := by
  by_cases hH : Nontrivial H
  · obtain ⟨g₀, hg₀⟩ := exists_ne (0 : H)
    rw [adjointApproxFactor_def]
    refine csSup_le ⟨_, ⟨⟨g₀, hg₀⟩, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨g, -, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.mpr g.2)]
    exact hadj g.1
  · rw [not_nontrivial_iff_subsingleton] at hH
    rw [adjointApproxFactor_of_subsingleton]
    exact hσ

/-- **Abstract Aubin–Nitsche duality lemma** in a Hilbert pivot triple `V ↪ H`:
for a coercive `M`-bounded bilinear form `a`, continuous embedding `ι : V →L[ℝ] H`, subspace
`V_h ≤ V`, and Galerkin-orthogonal error `u - u_h` (`∀ v_h ∈ V_h, a (u - u_h) v_h = 0`),
`‖ι (u - u_h)‖_H ≤ M * ‖u - u_h‖_V * sup_{g ∈ H \ {0}} (inf_{w_h ∈ V_h} ‖φ_g - w_h‖_V / ‖g‖_H)`. -/
theorem aubin_nitsche_pivot_l2_bound {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    {u u_h : V} (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) :
    ‖ι (u - u_h)‖ ≤ M * ‖u - u_h‖ * adjointApproxFactor ha ι V_h := by
  let e : V := u - u_h
  let g : H := ι e
  change ‖g‖ ≤ M * ‖e‖ * adjointApproxFactor ha ι V_h
  by_cases hg0 : g = 0
  · rw [hg0, norm_zero]
    exact mul_nonneg (mul_nonneg hM (norm_nonneg e)) (adjointApproxFactor_nonneg ha ι V_h)
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hpair : ∀ w_h ∈ V_h, ‖g‖ * ‖g‖ ≤
        M * ‖e‖ * ‖ha.adjointDualSolution ι g - w_h‖ := fun w_h hw_h ↦ by
      have hid : ⟪g, ι e⟫_ℝ = a e (ha.adjointDualSolution ι g - w_h) := by
        rw [(a e).map_sub, ha.apply_adjointDualSolution_eq ι g e, horth w_h hw_h, sub_zero]
      calc ‖g‖ * ‖g‖ = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_mul_norm g).symm
        _ = a e (ha.adjointDualSolution ι g - w_h) := hid
        _ ≤ |a e (ha.adjointDualSolution ι g - w_h)| := le_abs_self _
        _ ≤ M * ‖e‖ * ‖ha.adjointDualSolution ι g - w_h‖ := hbdd e _
    have hinf : ‖g‖ * ‖g‖ ≤
        M * ‖e‖ * Metric.infDist (ha.adjointDualSolution ι g) (V_h : Set V) :=
      le_mul_infDist_sub (mul_nonneg hM (norm_nonneg e)) (ha.adjointDualSolution ι g) V_h hpair
    have hsup : Metric.infDist (ha.adjointDualSolution ι g) (V_h : Set V) / ‖g‖ ≤
        adjointApproxFactor ha ι V_h :=
      le_csSup (bddAbove_adjointApprox_set ha ι V_h) ⟨⟨g, hg0⟩, Set.mem_univ _, rfl⟩
    have hsup_mul : Metric.infDist (ha.adjointDualSolution ι g) (V_h : Set V) ≤
        adjointApproxFactor ha ι V_h * ‖g‖ := (div_le_iff₀ hg_pos).mp hsup
    have hsq : ‖g‖ * ‖g‖ ≤ (M * ‖e‖ * adjointApproxFactor ha ι V_h) * ‖g‖ := by
      calc ‖g‖ * ‖g‖ ≤ M * ‖e‖ * Metric.infDist (ha.adjointDualSolution ι g) (V_h : Set V) := hinf
        _ ≤ M * ‖e‖ * (adjointApproxFactor ha ι V_h * ‖g‖) :=
            mul_le_mul_of_nonneg_left hsup_mul (mul_nonneg hM (norm_nonneg e))
        _ = (M * ‖e‖ * adjointApproxFactor ha ι V_h) * ‖g‖ := by ring
    exact le_of_mul_le_mul_right hsq hg_pos

/-- **Combined Céa and Aubin–Nitsche superlinear pivot-space bound**:
`‖ι (u - u_h)‖_H ≤ (M ^ 2 / α) * Metric.infDist u V_h * adjointApproxFactor ha ι V_h`. -/
theorem aubin_nitsche_combined_cea_bound {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) {α M : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) :
    ‖ι (u - u_h)‖ ≤
      (M ^ 2 / α) * Metric.infDist u (V_h : Set V) * adjointApproxFactor ha ι V_h := by
  calc ‖ι (u - u_h)‖
      ≤ M * ‖u - u_h‖ * adjointApproxFactor ha ι V_h :=
        aubin_nitsche_pivot_l2_bound ha ι V_h hM hbdd horth
    _ ≤ M * ((M / α) * Metric.infDist u (V_h : Set V)) * adjointApproxFactor ha ι V_h := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cea_quasiOptimality hα hcoer hM hbdd hu_h_mem horth) hM)
          (adjointApproxFactor_nonneg ha ι V_h)
    _ = (M ^ 2 / α) * Metric.infDist u (V_h : Set V) * adjointApproxFactor ha ι V_h := by ring

/-- **Combined symmetric Céa and Aubin–Nitsche bound**: when `a` is symmetric,
`‖ι (u - u_h)‖_H ≤ M * √(M / α) * Metric.infDist u V_h * adjointApproxFactor ha ι V_h`. -/
theorem aubin_nitsche_combined_symmetric_bound {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) (hsym : ∀ x y : V, a x y = a y x) {α M : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0) :
    ‖ι (u - u_h)‖ ≤
      M * Real.sqrt (M / α) * Metric.infDist u (V_h : Set V) * adjointApproxFactor ha ι V_h := by
  calc ‖ι (u - u_h)‖
      ≤ M * ‖u - u_h‖ * adjointApproxFactor ha ι V_h :=
        aubin_nitsche_pivot_l2_bound ha ι V_h hM hbdd horth
    _ ≤ M * (Real.sqrt (M / α) * Metric.infDist u (V_h : Set V)) *
          adjointApproxFactor ha ι V_h := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (cea_symmetric_sqrt_ratio hsym hα hcoer hM hbdd hu_h_mem horth) hM)
          (adjointApproxFactor_nonneg ha ι V_h)
    _ = M * Real.sqrt (M / α) * Metric.infDist u (V_h : Set V) *
          adjointApproxFactor ha ι V_h := by ring

/-- **Mesh-rate bridge** linking `aubin_nitsche_combined_cea_bound` to the Bramble–Hilbert
`O(h)` primal and `O(h^2)` pivot-space convergence rates. -/
theorem aubin_nitsche_mesh_rate_bridge {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (ι : V →L[ℝ] H) (V_h : Submodule ℝ V) {α M C_int C_adj h u_reg : ℝ}
    (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v)
    (hM : 0 ≤ M) (hbdd : ∀ x y : V, |a x y| ≤ M * ‖x‖ * ‖y‖)
    (hCadj : 0 ≤ C_adj * h)
    {u u_h : V} (hu_h_mem : u_h ∈ V_h)
    (horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0)
    (hint : Metric.infDist u (V_h : Set V) ≤ C_int * h * u_reg)
    (hadj : ∀ g : H, Metric.infDist (ha.adjointDualSolution ι g) (V_h : Set V) ≤
      (C_adj * h) * ‖g‖) :
    ‖u - u_h‖ ≤ (M / α) * C_int * h * u_reg ∧
      ‖ι (u - u_h)‖ ≤ (M ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg := by
  have hCint : 0 ≤ C_int * h * u_reg := Metric.infDist_nonneg.trans hint
  constructor
  · calc ‖u - u_h‖ ≤ (M / α) * Metric.infDist u (V_h : Set V) :=
          cea_quasiOptimality hα hcoer hM hbdd hu_h_mem horth
      _ ≤ (M / α) * (C_int * h * u_reg) :=
          mul_le_mul_of_nonneg_left hint (div_nonneg hM hα.le)
      _ = (M / α) * C_int * h * u_reg := by ring
  · have hfac : adjointApproxFactor ha ι V_h ≤ C_adj * h :=
      adjointApproxFactor_le_of_forall ha ι V_h hCadj hadj
    calc ‖ι (u - u_h)‖
        ≤ (M ^ 2 / α) * Metric.infDist u (V_h : Set V) * adjointApproxFactor ha ι V_h :=
          aubin_nitsche_combined_cea_bound ha ι V_h hα hcoer hM hbdd hu_h_mem horth
      _ ≤ (M ^ 2 / α) * (C_int * h * u_reg) * (C_adj * h) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hint (div_nonneg (sq_nonneg M) hα.le))
            hfac (adjointApproxFactor_nonneg ha ι V_h)
            (mul_nonneg (div_nonneg (sq_nonneg M) hα.le) hCint)
      _ = (M ^ 2 / α) * C_int * C_adj * h ^ 2 * u_reg := by ring

end AubinNitsche

/-! ### 6. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-degenerate witness for `energyNorm` and `energyNorm_galerkin_bestApprox` on
`EuclideanSpace ℝ (Fin 2)`: the diagonal anisotropic form `a(x, y) = x 0 * y 0 + 4 * x 1 * y 1`
satisfies `α = 1`, `M = 4`, projects `u = (1, 1)` onto `V_h = ℝ ∙ e₀` with `u_h = (1, 0)`, and
attains strictly positive exact energy error `energyNorm a (u - u_h) = 2`. -/
theorem exists_symmetric_energy_projection_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (u u_h : EuclideanSpace ℝ (Fin 2)),
      (∀ x y, a x y = a y x) ∧
      (∀ v, 1 * ‖v‖ ^ 2 ≤ a v v) ∧
      (∀ x y, |a x y| ≤ 4 * ‖x‖ * ‖y‖) ∧
      u_h ∈ V_h ∧
      (∀ v_h ∈ V_h, a (u - u_h) v_h = 0) ∧
      energyNorm a (u - u_h) = 2 ∧
      energyNorm a (u - u_h) =
        ⨅ v_h : V_h, energyNorm a (u - (v_h : EuclideanSpace ℝ (Fin 2))) := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    p0.smulRight p0 + (4 : ℝ) • p1.smulRight p1
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e0
  let u : EuclideanSpace ℝ (Fin 2) := e0 + e1
  let u_h : EuclideanSpace ℝ (Fin 2) := e0
  have ha_apply : ∀ x y, a x y = x 0 * y 0 + 4 * (x 1 * y 1) := fun x y ↦ by
    simp [a, p0, p1]
  have hsym : ∀ x y, a x y = a y x := fun x y ↦ by rw [ha_apply, ha_apply]; ring
  have hcoer : ∀ v, 1 * ‖v‖ ^ 2 ≤ a v v := fun v ↦ by
    rw [ha_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 1)]
  have hbdd : ∀ x y, |a x y| ≤ 4 * ‖x‖ * ‖y‖ := fun x y ↦ by
    rw [ha_apply]
    have hx : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hy : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hsq : (x 0 * y 0 + 4 * (x 1 * y 1)) ^ 2 ≤ (4 * ‖x‖ * ‖y‖) ^ 2 := by
      have hcalc : (4 * ‖x‖ * ‖y‖) ^ 2 = 16 * (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
        rw [hx, hy]; ring
      rw [hcalc]
      nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0), sq_nonneg (x 0 * y 0 - 4 * x 1 * y 1),
        sq_nonneg (x 0 * y 0), sq_nonneg (x 0 * y 1), sq_nonneg (x 1 * y 0)]
    have hnonneg : 0 ≤ 4 * ‖x‖ * ‖y‖ := by positivity
    rw [← sq_le_sq₀ (abs_nonneg _) hnonneg, sq_abs]
    exact hsq
  have hu_h_mem : u_h ∈ V_h := Submodule.mem_span_singleton_self e0
  have horth : ∀ v_h ∈ V_h, a (u - u_h) v_h = 0 := by
    intro v_h hv_h
    rcases Submodule.mem_span_singleton.mp hv_h with ⟨c, rfl⟩
    rw [ha_apply]
    simp [u, u_h, e0, e1]
  have henergy : energyNorm a (u - u_h) = 2 := by
    rw [energyNorm_def, ha_apply]
    have hval : (u - u_h) 0 * (u - u_h) 0 + 4 * ((u - u_h) 1 * (u - u_h) 1) = 4 := by
      simp [u, u_h, e0, e1]
    rw [hval, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : ∀ v, 0 ≤ a v v := fun v ↦ (by positivity : (0 : ℝ) ≤ 1 * ‖v‖ ^ 2).trans (hcoer v)
  exact ⟨a, V_h, u, u_h, hsym, hcoer, hbdd, hu_h_mem, horth, henergy,
    energyNorm_galerkin_bestApprox hsym hpos hu_h_mem horth⟩

/-- Genuine nonconforming witness for `strang_second_nonconforming_lemma` on
`EuclideanSpace ℝ (Fin 2)`: `V_cont = ℝ ∙ e₀` and `V_h = ℝ ∙ e₁` satisfy `¬ V_h ≤ V_cont`, the
identity bilinear form `a_h(x, y) = ⟪x, y⟫` is `1`-coercive and `1`-bounded, and for `u = e₀` and
`f_h(w_h) = w_h 1` the consistency defect `‖(a_h u)|_{V_h} - f_h‖ = 1` is strictly positive while
the nonconforming error satisfies Strang's second bound. -/
theorem exists_nonconforming_strang_second_witness :
    ∃ (V_cont V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (a_h : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (f_h : StrongDual ℝ V_h)
      (u : EuclideanSpace ℝ (Fin 2)) (u_h : V_h),
      ¬ V_h ≤ V_cont ∧
      u ∈ V_cont ∧
      (∀ w_h : V_h, 1 * ‖(w_h : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ a_h w_h w_h) ∧
      (∀ x ∈ V_cont ⊔ V_h, ∀ w_h : V_h,
        |a_h x w_h| ≤ 1 * ‖x‖ * ‖(w_h : EuclideanSpace ℝ (Fin 2))‖) ∧
      (∀ w_h : V_h, a_h u_h w_h = f_h w_h) ∧
      0 < ‖(a_h u).comp V_h.subtypeL - f_h‖ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let V_cont : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e0
  let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e1
  let a_h : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  let f_h : StrongDual ℝ V_h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp V_h.subtypeL
  let u : EuclideanSpace ℝ (Fin 2) := e0
  let u_h : V_h := ⟨e1, Submodule.mem_span_singleton_self e1⟩
  refine ⟨V_cont, V_h, a_h, f_h, u, u_h, ?_, Submodule.mem_span_singleton_self e0, ?_, ?_, ?_, ?_⟩
  · intro hle
    have hmem : e1 ∈ V_cont := hle (Submodule.mem_span_singleton_self e1)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h1 := congrFun (congrArg WithLp.ofLp hc) (1 : Fin 2)
    simp [e0, e1] at h1
  · intro w_h
    change 1 * ‖(w_h : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ ⟪(w_h : EuclideanSpace ℝ (Fin 2)), w_h⟫_ℝ
    rw [real_inner_self_eq_norm_sq, one_mul]
  · intro x _ w_h
    change |⟪x, (w_h : EuclideanSpace ℝ (Fin 2))⟫_ℝ| ≤
      1 * ‖x‖ * ‖(w_h : EuclideanSpace ℝ (Fin 2))‖
    rw [one_mul]
    exact abs_real_inner_le_norm x w_h
  · intro w_h
    rcases Submodule.mem_span_singleton.mp w_h.2 with ⟨c, hc⟩
    change ⟪e1, (w_h : EuclideanSpace ℝ (Fin 2))⟫_ℝ = (w_h : EuclideanSpace ℝ (Fin 2)) 1
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have he1 : ‖e1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e1]
    rw [he1, mul_one]
    simp [e1]
  · have hne : (a_h u).comp V_h.subtypeL - f_h ≠ 0 := by
      intro hzero
      have heval := congrArg (fun ℓ : StrongDual ℝ V_h ↦ ℓ u_h) hzero
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, zero_apply] at heval
      have ha_zero : a_h u u_h = 0 := by
        change ⟪e0, e1⟫_ℝ = 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [e0, e1]
      have hf_one : f_h u_h = 1 := by simp [f_h, u_h, e1]
      linarith
    exact norm_pos_iff.mpr hne

/-- Non-degenerate witness for `adjointApproxFactor` and `aubin_nitsche_pivot_l2_bound` on
`V = H = EuclideanSpace ℝ (Fin 2)` with `a = inner` (`M = 1`), `ι = id`, and `V_h = ℝ ∙ e₀`:
`adjointApproxFactor = 1` and `aubin_nitsche_pivot_l2_bound` is attained sharply at `u = e₁`,
`u_h = 0` with `‖ι (u - u_h)‖ = 1 = 1 * ‖u - u_h‖ * adjointApproxFactor ha ι V_h`. -/
theorem exists_aubin_nitsche_pivot_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (ha : IsCoercive a)
      (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (u u_h : EuclideanSpace ℝ (Fin 2)),
      (∀ x y, |a x y| ≤ 1 * ‖x‖ * ‖y‖) ∧
      u_h ∈ V_h ∧
      (∀ v_h ∈ V_h, a (u - u_h) v_h = 0) ∧
      ‖ι (u - u_h)‖ = 1 ∧
      adjointApproxFactor ha ι V_h = 1 ∧
      ‖ι (u - u_h)‖ = 1 * ‖u - u_h‖ * adjointApproxFactor ha ι V_h := by
  let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearMap
  have ha : IsCoercive a := ⟨1, one_pos, fun v ↦ by
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ
    rw [real_inner_self_eq_norm_mul_norm, one_mul]⟩
  have ha_bdd : ∀ x y : EuclideanSpace ℝ (Fin 2), |a x y| ≤ 1 * ‖x‖ * ‖y‖ := fun x y ↦ by
    change |⟪x, y⟫_ℝ| ≤ 1 * ‖x‖ * ‖y‖
    rw [one_mul]
    exact abs_real_inner_le_norm x y
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e0
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e1]
  have hadj_id : ∀ g : EuclideanSpace ℝ (Fin 2), ha.adjointDualSolution ι g = g := fun g ↦ by
    symm
    refine ha.eq_adjointDualSolution ι fun v ↦ ?_
    change ⟪v, g⟫_ℝ = ⟪g, v⟫_ℝ
    exact real_inner_comm g v
  have hfac : adjointApproxFactor ha ι V_h = 1 := by
    refine le_antisymm ?_ ?_
    · refine adjointApproxFactor_le_of_forall ha ι V_h zero_le_one fun g ↦ ?_
      rw [hadj_id g, one_mul]
      simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem V_h.zero_mem
    · have he1_ne : e1 ≠ 0 := by
        intro h
        have h1 := congrFun (congrArg WithLp.ofLp h) (1 : Fin 2)
        simp [e1] at h1
      have hmem := le_csSup (bddAbove_adjointApprox_set ha ι V_h)
        ⟨⟨e1, he1_ne⟩, Set.mem_univ _, rfl⟩
      dsimp only at hmem
      rw [hadj_id e1, he1_norm, div_one,
        ContinuousLinearMap.infDist_single_one_span_single_zero] at hmem
      exact hmem
  have herr_norm : ‖ι (e1 - 0)‖ = 1 := by
    change ‖e1 - 0‖ = 1
    rw [sub_zero, he1_norm]
  refine ⟨a, ha, ι, V_h, e1, 0, ha_bdd, V_h.zero_mem, ?_, herr_norm, hfac, ?_⟩
  · intro v_h hv_h
    rcases Submodule.mem_span_singleton.mp hv_h with ⟨c, rfl⟩
    change ⟪e1 - 0, c • e0⟫_ℝ = 0
    rw [sub_zero, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [e0, e1]
  · rw [herr_norm, hfac, sub_zero, he1_norm]
    ring

end Witnesses

end NumericalAnalysis.GalerkinFEM

end
