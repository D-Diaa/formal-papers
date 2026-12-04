module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CoupledWellPosedness

import PaperLib.Meta.Megatheorem

/-!
# Maximal Continuation, Glued Regular Solutions, and Moment–Gradient Propagation

Maximal-interval gluing, finite-time continuation alternative, pointwise ODE and symmetry laws,
conservation, tempered-weight moment differentiation, and weighted $L^2$-gradient Grönwall bounds
along the canonical maximal regular trajectory `(maximalParabolicSolution, maximalODESolution)` on
`[0, maximalExistenceHorizon)` for coupled nonlocal divergence-form parabolic–ODE Cauchy problems.

## Main declarations

- `TauCeti.PDE.maximalExistenceHorizon_pos`,
  `TauCeti.PDE.exists_regular_gt_of_lt_maximalExistenceHorizon`,
  `TauCeti.PDE.maximalSolution_agrees_with_regular`,
  `TauCeti.PDE.maximalSolution_isRegular_on_lt`,
  `TauCeti.PDE.maximalSolution_isRegular_of_lt_top`,
  `TauCeti.PDE.isRegular_maximalSolution_iff_le_maximalExistenceHorizon`: canonical maximal
  existence horizon, uniqueness agreement, and finite-horizon gluing.
- `TauCeti.PDE.not_hasPrecompactParabolicODETrajectoryOn_of_maximalExistenceHorizon_lt_top`,
  `TauCeti.PDE.maximalExistenceHorizon_eq_top_of_precompact_on_finite`,
  `TauCeti.PDE.maximalExistenceHorizon_eq_top_iff_forall_regular`: finite-time blow-up /
  precompactness continuation alternative and global existence characterizations.
- `TauCeti.PDE.maximalODESolution_mem_domain`,
  `TauCeti.PDE.maximalParabolicSolution_mem_initialSpace`,
  `TauCeti.PDE.maximalParabolicSolution_nonneg_ae`,
  `TauCeti.PDE.hasDerivAt_maximalODESolution`,
  `TauCeti.PDE.deriv_maximalODESolution_eq`,
  `TauCeti.PDE.maximalParabolicSolution_rotational_symmetry`: pointwise domain membership,
  initial-space regularity, nonnegativity, ODE evolution law, and $\mathrm{O}(d)$ symmetry.
- `TauCeti.PDE.maximalParabolicSolution_mass_conservation`,
  `TauCeti.PDE.maximalParabolicSolution_l2_eLpNorm_le`,
  `TauCeti.PDE.maximalParabolicSolution_l2_norm_le`,
  `TauCeti.PDE.maximalParabolicSolution_memWeightedSpaceL`,
  `TauCeti.PDE.maximalParabolicSolution_moment_continuousOn`,
  `TauCeti.PDE.maximalParabolicSolution_moment_hasDerivAt_weak`,
  `TauCeti.PDE.maximalParabolicSolution_moment_hasDerivAt_div`,
  `TauCeti.PDE.maximalParabolicSolution_memLp_weighted_gradient`,
  `TauCeti.PDE.maximalParabolicSolution_weighted_gradient_gronwall`,
  `TauCeti.PDE.maximalParabolicSolution_weighted_gradient_gronwall_of_norm_rpow`,
  `TauCeti.PDE.maximalParabolicSolution_h1_gradient_gronwall`: $L^1$ mass conservation, $L^2$
  dissipation, weighted moment testing, and weighted $L^2$-gradient Grönwall bounds on
  `[0, maximalExistenceHorizon)`.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Canonical Maximal Horizon and Glued Maximal Regular Solution -/

section GluedMaximalSolution

variable {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
  {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}

/-- Positivity of the maximal existence horizon for every admissible coupled parabolic–ODE system
and admissible initial data. -/
theorem maximalExistenceHorizon_pos
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀) :
    0 < maximalExistenceHorizon U A B u₀ y₀ := by
  obtain ⟨T_loc, hT_loc, u, y, hsol⟩ := exists_local_regular_parabolicODE_solution hsys hinit
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hT_loc)
    (ofReal_le_maximalExistenceHorizon_of_isRegular U A B u₀ y₀ hsol)

/-- Every real time strictly below `maximalExistenceHorizon` is covered by a regular coupled
parabolic–ODE solution on some finite horizon `[0, T)` with `T > t`. -/
theorem exists_regular_gt_of_lt_maximalExistenceHorizon
    {t : ℝ} (ht : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    ∃ T > t, ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y :=
  (hasCoveringRegularSolutionAt_iff U A B u₀ y₀ t).mp
    ((lt_maximalExistenceHorizon_iff_exists_regular U A B u₀ y₀ t).mp ht)

/-- Agreement of the canonical glued maximal trajectory `(maximalParabolicSolution,
maximalODESolution)` with any regular coupled parabolic–ODE solution `(u, y)` on `[0, T)`:
pointwise equality for the ODE component and almost-everywhere equality for the parabolic profile
on all of `[0, T)`. -/
theorem maximalSolution_agrees_with_regular
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    (∀ t ∈ Set.Ico 0 T, maximalODESolution U A B u₀ y₀ t = y t) ∧
      ∀ t ∈ Set.Ico 0 T, maximalParabolicSolution U A B u₀ y₀ t =ᵐ[volume] u t := by
  have hpoint : ∀ t ∈ Set.Ico 0 T,
      maximalODESolution U A B u₀ y₀ t = y t ∧
        maximalParabolicSolution U A B u₀ y₀ t =ᵐ[volume] u t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 := isRegularParabolicODESolutionOn_iff.mp hsol
      exact ⟨by rw [maximalODESolution_zero, h0.2.1],
        EventuallyEq.of_eq (by rw [maximalParabolicSolution_zero, h0.2.2.1])⟩
    · have hcov : HasCoveringRegularSolutionAt U A B u₀ y₀ t :=
        (hasCoveringRegularSolutionAt_iff U A B u₀ y₀ t).mpr ⟨T, ht.2, u, y, hsol⟩
      obtain ⟨Tc, htTc, uc, yc, hsolc, huc, hyc⟩ :=
        exists_covering_regular_eq_maximalSolution_of_pos U A B u₀ y₀ ht_pos hcov
      obtain ⟨hy_eq, hu_eq⟩ := regular_parabolicODE_solution_unique_on_min hsys hinit hsolc hsol
      refine ⟨hyc.trans (hy_eq t ⟨ht_pos.le, lt_min htTc ht.2⟩), ?_⟩
      rw [huc]
      exact hu_eq t ⟨ht_pos, lt_min htTc ht.2⟩
  exact ⟨fun t ht ↦ (hpoint t ht).1, fun t ht ↦ (hpoint t ht).2⟩

/-- For every finite positive horizon `T` strictly below `maximalExistenceHorizon`, the canonical
glued pair `(maximalParabolicSolution, maximalODESolution)` is a regular coupled parabolic–ODE
solution on `[0, T)`. -/
theorem maximalSolution_isRegular_on_lt
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hT : 0 < T) (hT_lt : ENNReal.ofReal T < maximalExistenceHorizon U A B u₀ y₀) :
    IsRegularParabolicODESolutionOn U A B u₀ y₀ T
      (maximalParabolicSolution U A B u₀ y₀) (maximalODESolution U A B u₀ y₀) := by
  obtain ⟨T₁, hTT₁, u₁, y₁, hsol₁⟩ := exists_regular_gt_of_lt_maximalExistenceHorizon hT_lt
  have hres := hsol₁.mono hT hTT₁.le
  obtain ⟨hy, hu⟩ := maximalSolution_agrees_with_regular hsys hinit hres
  exact hres.congr_ae (isAdmissibleParabolicODESystem_iff.mp hsys).2.2.2
    (maximalParabolicSolution_zero U A B u₀ y₀)
    (fun t ht ↦ (hy t ht).symm) (fun t ht ↦ (hu t ⟨ht.1.le, ht.2⟩).symm)

private lemma integrableOn_of_subset_of_sdiff_eq_zero {f : ℝ → ℝ} {s t : Set ℝ}
    (hst : s ⊆ t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : IntegrableOn f s volume) (hzero : ∀ x ∈ t \ s, f x = 0) :
    IntegrableOn f t volume := by
  have hdiff : IntegrableOn f (t \ s) volume :=
    (integrableOn_zero (μ := volume) (s := t \ s)).congr_fun
      (fun x hx ↦ (hzero x hx).symm) (ht.diff hs)
  simpa [Set.union_sdiff_cancel hst] using hf.union hdiff

/-- Whenever `maximalExistenceHorizon` is finite, the canonical glued pair
`(maximalParabolicSolution, maximalODESolution)` is a regular coupled parabolic–ODE solution on the
entire maximal interval `[0, maximalExistenceHorizon.toReal)`. -/
theorem maximalSolution_isRegular_of_lt_top
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hfin : maximalExistenceHorizon U A B u₀ y₀ < ⊤) :
    IsRegularParabolicODESolutionOn U A B u₀ y₀
      (maximalExistenceHorizon U A B u₀ y₀).toReal
      (maximalParabolicSolution U A B u₀ y₀) (maximalODESolution U A B u₀ y₀) := by
  set Tmax := (maximalExistenceHorizon U A B u₀ y₀).toReal
  set umax := maximalParabolicSolution U A B u₀ y₀
  set ymax := maximalODESolution U A B u₀ y₀
  have hTmax_pos : 0 < Tmax :=
    ENNReal.toReal_pos (maximalExistenceHorizon_pos hsys hinit).ne' hfin.ne
  have hreg : ∀ S : ℝ, 0 < S → S < Tmax →
      IsRegularParabolicODESolutionOn U A B u₀ y₀ S umax ymax := fun S hS hST ↦ by
    refine maximalSolution_isRegular_on_lt hsys hinit hS ?_
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hTmax_pos).mpr hST
  have hmid : ∀ {t : ℝ}, 0 ≤ t → t < Tmax →
      IsRegularParabolicODESolutionOn U A B u₀ y₀ ((t + Tmax) / 2) umax ymax :=
    fun {t} ht0 htT ↦ hreg ((t + Tmax) / 2) (by linarith) (by linarith)
  have hhalf := isRegularParabolicODESolutionOn_iff.mp
    (hreg (Tmax / 2) (half_pos hTmax_pos) (half_lt_self hTmax_pos))
  rw [isRegularParabolicODESolutionOn_iff]
  refine ⟨hTmax_pos, maximalODESolution_zero U A B u₀ y₀, maximalParabolicSolution_zero U A B u₀ y₀,
    fun t ht ↦ (isRegularParabolicODESolutionOn_iff.mp (hmid ht.1 ht.2)).2.2.2.1 t
      ⟨ht.1, by linarith [ht.2]⟩,
    fun t ht ↦ ((isRegularParabolicODESolutionOn_iff.mp (hmid ht.1.le ht.2)).2.2.2.2.1.contDiffAt
      (isOpen_Ioo.mem_nhds ⟨ht.1, by linarith [ht.2]⟩)).contDiffWithinAt,
    hhalf.2.2.2.2.2.1,
    fun t ht ↦ (isRegularParabolicODESolutionOn_iff.mp (hmid ht.1.le ht.2)).2.2.2.2.2.2.1 t
      ⟨ht.1, by linarith [ht.2]⟩,
    fun t ht ↦ (isRegularParabolicODESolutionOn_iff.mp (hmid ht.1.le ht.2)).2.2.2.2.2.2.2.1 t
      ⟨ht.1, by linarith [ht.2]⟩,
    fun t₀ ht₀ ↦ (isRegularParabolicODESolutionOn_iff.mp (hmid ht₀.1.le ht₀.2)).2.2.2.2.2.2.2.2.1 t₀
      ⟨ht₀.1, by linarith [ht₀.2]⟩,
    hhalf.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [isWeakParabolicDivSolutionOn_iff]
  refine ⟨fun t ht ↦ (isWeakParabolicDivSolutionOn_iff.mp
      (isRegularParabolicODESolutionOn_iff.mp (hmid ht.1.le ht.2)).2.2.2.2.2.2.2.2.2.2).1 t
      ⟨ht.1, by linarith [ht.2]⟩, fun ψ hψ ↦ ?_⟩
  obtain ⟨t₁, t₂, R, ht₁, ht₁₂, ht₂, _, hsupp⟩ := hψ.exists_compact_cylinder hTmax_pos
  set T₁ := (t₂ + Tmax) / 2 with hT₁_def
  have hT₁_pos : 0 < T₁ := by linarith
  have hT₁_lt : T₁ < Tmax := by linarith
  have hψ₁ : IsSpacetimeTestFunctionOn T₁ ψ := by
    rw [isSpacetimeTestFunctionOn_iff] at hψ ⊢
    refine ⟨hψ.1, hψ.2.1, fun p hp ↦ ⟨⟨?_, ?_⟩, trivial⟩⟩
    · exact lt_of_lt_of_le ht₁ (hsupp hp).1.1
    · exact lt_of_le_of_lt (hsupp hp).1.2 (by linarith)
  have hweak₁ := isWeakParabolicDivSolutionOn_iff.mp
    (isRegularParabolicODESolutionOn_iff.mp (hreg T₁ hT₁_pos hT₁_lt)).2.2.2.2.2.2.2.2.2.2
  obtain ⟨hint₁, hint₂, hid⟩ := hweak₁.2 ψ hψ₁
  have hsub : Set.Ioo 0 T₁ ⊆ Set.Ioo 0 Tmax := Set.Ioo_subset_Ioo_right hT₁_lt.le
  have hzero₁ : ∀ t ∈ Set.Ioo 0 Tmax \ Set.Ioo 0 T₁,
      (∫ v, umax t v * deriv (fun s ↦ ψ (s, v)) t) = 0 := fun t ht ↦ by
    simp [hψ₁.deriv_time_eq_zero_of_notMem_Ioo ht.2]
  have hzero₂ : ∀ t ∈ Set.Ioo 0 Tmax \ Set.Ioo 0 T₁,
      (∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A (ymax t) v).toEuclideanLin (wholeSpaceWeakGradient (umax t) v))) = 0 :=
    fun t ht ↦ by simp [hψ₁.gradient_space_eq_zero_of_notMem_Ioo ht.2]
  refine ⟨integrableOn_of_subset_of_sdiff_eq_zero hsub measurableSet_Ioo measurableSet_Ioo
      hint₁ hzero₁,
    integrableOn_of_subset_of_sdiff_eq_zero hsub measurableSet_Ioo measurableSet_Ioo
      hint₂ hzero₂, ?_⟩
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      (Eventually.of_forall hzero₁),
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      (Eventually.of_forall hzero₂)]
  exact hid

/-- Finite-horizon characterization of the canonical glued maximal trajectory: for `T > 0`,
`(maximalParabolicSolution, maximalODESolution)` is a regular coupled parabolic–ODE solution on
`[0, T)` if and only if `ENNReal.ofReal T ≤ maximalExistenceHorizon`. -/
theorem isRegular_maximalSolution_iff_le_maximalExistenceHorizon
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀) (hT : 0 < T) :
    IsRegularParabolicODESolutionOn U A B u₀ y₀ T
        (maximalParabolicSolution U A B u₀ y₀) (maximalODESolution U A B u₀ y₀) ↔
      ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀ := by
  refine ⟨ofReal_le_maximalExistenceHorizon_of_isRegular U A B u₀ y₀, fun hle ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact maximalSolution_isRegular_on_lt hsys hinit hT hlt
  · have hfin : maximalExistenceHorizon U A B u₀ y₀ < ⊤ := heq ▸ ENNReal.ofReal_lt_top
    have hTeq : (maximalExistenceHorizon U A B u₀ y₀).toReal = T := by
      rw [← heq, ENNReal.toReal_ofReal hT.le]
    simpa only [hTeq] using maximalSolution_isRegular_of_lt_top hsys hinit hfin

private lemma exists_horizon_maximalSolution_isRegular
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    {t : ℝ} (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    ∃ T : ℝ, 0 < T ∧ t < T ∧
      IsRegularParabolicODESolutionOn U A B u₀ y₀ T
        (maximalParabolicSolution U A B u₀ y₀) (maximalODESolution U A B u₀ y₀) := by
  obtain ⟨T, htT, _, _, hsol⟩ := exists_regular_gt_of_lt_maximalExistenceHorizon ht_lt
  have hT : 0 < T := (isRegularParabolicODESolutionOn_iff.mp hsol).1
  exact ⟨T, hT, htT,
    (isRegular_maximalSolution_iff_le_maximalExistenceHorizon hsys hinit hT).mpr
      (ofReal_le_maximalExistenceHorizon_of_isRegular U A B u₀ y₀ hsol)⟩

end GluedMaximalSolution

/-! ### 2. Maximal Continuation Alternative and Global Existence Criterion -/

section ContinuationAlternative

variable {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}

/-- Finite-time blow-up alternative: if the maximal existence horizon is finite, the canonical
maximal trajectory cannot be precompact in `U` on `[0, maximalExistenceHorizon.toReal)`. -/
theorem not_hasPrecompactParabolicODETrajectoryOn_of_maximalExistenceHorizon_lt_top
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hfin : maximalExistenceHorizon U A B u₀ y₀ < ⊤) :
    ¬HasPrecompactParabolicODETrajectoryOn U
      (maximalExistenceHorizon U A B u₀ y₀).toReal
      (maximalParabolicSolution U A B u₀ y₀) (maximalODESolution U A B u₀ y₀) := by
  intro hpre
  have hsol := maximalSolution_isRegular_of_lt_top hsys hinit hfin
  obtain ⟨T', hT'_gt, _, _, hsol', _, _⟩ :=
    exists_regular_parabolicODE_continuation_of_precompact hsys hinit hsol hpre
  have hT'_pos : 0 < T' := (isRegularParabolicODESolutionOn_iff.mp hsol').1
  have hle := ofReal_le_maximalExistenceHorizon_of_isRegular U A B u₀ y₀ hsol'
  have hlt : maximalExistenceHorizon U A B u₀ y₀ < ENNReal.ofReal T' := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hT'_pos).mpr hT'_gt
  exact not_lt_of_ge hle hlt

/-- Global existence criterion: if finiteness of `maximalExistenceHorizon` implies precompactness
of the maximal trajectory in `U` on `[0, maximalExistenceHorizon.toReal)`, then
`maximalExistenceHorizon = ⊤`. -/
theorem maximalExistenceHorizon_eq_top_of_precompact_on_finite
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hpre : maximalExistenceHorizon U A B u₀ y₀ < ⊤ →
      HasPrecompactParabolicODETrajectoryOn U
        (maximalExistenceHorizon U A B u₀ y₀).toReal
        (maximalParabolicSolution U A B u₀ y₀) (maximalODESolution U A B u₀ y₀)) :
    maximalExistenceHorizon U A B u₀ y₀ = ⊤ := by
  by_contra hne
  have hfin : maximalExistenceHorizon U A B u₀ y₀ < ⊤ := lt_top_iff_ne_top.mpr hne
  exact not_hasPrecompactParabolicODETrajectoryOn_of_maximalExistenceHorizon_lt_top
    hsys hinit hfin (hpre hfin)

/-- Global existence characterization: `maximalExistenceHorizon = ⊤` if and only if the canonical
glued pair `(maximalParabolicSolution, maximalODESolution)` is a regular coupled parabolic–ODE
solution on `[0, T)` for every finite `T > 0`. -/
theorem maximalExistenceHorizon_eq_top_iff_forall_regular
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀) :
    maximalExistenceHorizon U A B u₀ y₀ = ⊤ ↔
      ∀ T > 0, IsRegularParabolicODESolutionOn U A B u₀ y₀ T
        (maximalParabolicSolution U A B u₀ y₀) (maximalODESolution U A B u₀ y₀) :=
  ⟨fun htop _ hT ↦ maximalSolution_isRegular_on_lt hsys hinit hT (htop ▸ ENNReal.ofReal_lt_top),
    fun hall ↦ maximalExistenceHorizon_eq_top_of_forall_regular U A B u₀ y₀
      fun T hT ↦ ⟨_, _, hall T hT⟩⟩

end ContinuationAlternative

/-! ### 3. Pointwise Evolution, ODE Law, and Rotational Symmetry -/

section PointwiseEvolution

variable {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}

/-- The canonical maximal ODE trajectory remains in the parameter domain `U` at every time
`0 ≤ t` strictly below `maximalExistenceHorizon`. -/
theorem maximalODESolution_mem_domain
    {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    maximalODESolution U A B u₀ y₀ t ∈ U := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · obtain ⟨_, _, _, y, hsol⟩ := exists_regular_gt_of_lt_maximalExistenceHorizon ht_lt
    have h0 := isRegularParabolicODESolutionOn_iff.mp hsol
    rw [maximalODESolution_zero, ← h0.2.1]
    exact h0.2.2.2.1 0 ⟨le_rfl, h0.1⟩
  · have hcov := (lt_maximalExistenceHorizon_iff_exists_regular U A B u₀ y₀ t).mp ht_lt
    obtain ⟨T, htT, _, y, hsol, _, hy⟩ :=
      exists_covering_regular_eq_maximalSolution_of_pos U A B u₀ y₀ ht_pos hcov
    rw [hy]
    exact (isRegularParabolicODESolutionOn_iff.mp hsol).2.2.2.1 t ⟨ht, htT⟩

/-- The canonical maximal parabolic profile lies in `MemParabolicInitialSpace` at every time
`0 ≤ t` strictly below `maximalExistenceHorizon` whenever `MemParabolicInitialSpace u₀`. -/
theorem maximalParabolicSolution_mem_initialSpace
    (hu₀ : MemParabolicInitialSpace u₀) {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    MemParabolicInitialSpace (maximalParabolicSolution U A B u₀ y₀ t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rwa [maximalParabolicSolution_zero]
  · have hcov := (lt_maximalExistenceHorizon_iff_exists_regular U A B u₀ y₀ t).mp ht_lt
    obtain ⟨T, htT, u, _, hsol, hu, _⟩ :=
      exists_covering_regular_eq_maximalSolution_of_pos U A B u₀ y₀ ht_pos hcov
    rw [hu]
    exact ((isRegularParabolicODESolutionOn_iff.mp hsol).2.2.2.2.2.2.2.1 t ⟨ht_pos, htT⟩).1

/-- The canonical maximal parabolic profile is nonnegative almost everywhere at every time
`0 ≤ t` strictly below `maximalExistenceHorizon` whenever `u₀ ≥ 0` almost everywhere. -/
theorem maximalParabolicSolution_nonneg_ae
    (hu₀ : ∀ᵐ v ∂volume, 0 ≤ u₀ v) {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    ∀ᵐ v ∂volume, 0 ≤ maximalParabolicSolution U A B u₀ y₀ t v := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rwa [maximalParabolicSolution_zero]
  · have hcov := (lt_maximalExistenceHorizon_iff_exists_regular U A B u₀ y₀ t).mp ht_lt
    obtain ⟨T, htT, u, _, hsol, hu, _⟩ :=
      exists_covering_regular_eq_maximalSolution_of_pos U A B u₀ y₀ ht_pos hcov
    rw [hu]
    exact ((isRegularParabolicODESolutionOn_iff.mp hsol).2.2.2.2.2.2.2.1 t ⟨ht_pos, htT⟩).2

/-- Differentiability and pointwise ODE evolution law
`HasDerivAt y_max (B (u_max t) (y_max t)) t` at every positive time `0 < t` strictly below
`maximalExistenceHorizon`. -/
theorem hasDerivAt_maximalODESolution
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    {t : ℝ} (ht : 0 < t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    HasDerivAt (maximalODESolution U A B u₀ y₀)
      (B (maximalParabolicSolution U A B u₀ y₀ t) (maximalODESolution U A B u₀ y₀ t)) t := by
  obtain ⟨_, _, htT, hsol⟩ := exists_horizon_maximalSolution_isRegular hsys hinit ht_lt
  have hreg := isRegularParabolicODESolutionOn_iff.mp hsol
  have hdiff : DifferentiableAt ℝ (maximalODESolution U A B u₀ y₀) t :=
    (hreg.2.2.2.2.1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ⟨ht, htT⟩)
  rw [← hreg.2.2.2.2.2.2.1 t ⟨ht, htT⟩]
  exact hdiff.hasDerivAt

/-- Pointwise ODE evolution law `deriv y_max t = B (u_max t) (y_max t)` at every positive time
`0 < t` strictly below `maximalExistenceHorizon`. -/
theorem deriv_maximalODESolution_eq
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    {t : ℝ} (ht : 0 < t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    deriv (maximalODESolution U A B u₀ y₀) t =
      B (maximalParabolicSolution U A B u₀ y₀ t) (maximalODESolution U A B u₀ y₀ t) :=
  (hasDerivAt_maximalODESolution hsys hinit ht ht_lt).deriv

/-- Preservation of $\mathrm{O}(d)$ rotational symmetry along the canonical maximal parabolic
solution at every time `0 ≤ t` strictly below `maximalExistenceHorizon`. -/
theorem maximalParabolicSolution_rotational_symmetry
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsym : IsRotationallySymmetricParabolicODE U A B)
    (hu₀_sym : IsRotationallyInvariantProfile u₀)
    {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    ∃ w : EuclideanSpace ℝ (Fin d) → ℝ,
      IsRotationallyInvariantProfile w ∧
        maximalParabolicSolution U A B u₀ y₀ t =ᵐ[volume] w := by
  obtain ⟨_, _, htT, hsol⟩ := exists_horizon_maximalSolution_isRegular hsys hinit ht_lt
  exact regular_parabolicODE_solution_rotational_symmetry hsys hinit hsym hu₀_sym hsol ⟨ht, htT⟩

end PointwiseEvolution

/-! ### 4. Maximal Conservation, Moment Testing, and Weighted Gradient Propagation -/

section MaximalConservationAndMoments

variable {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
  {T γ : ℝ} {χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- $L^1$ mass conservation along the canonical maximal parabolic solution on
`[0, maximalExistenceHorizon)`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_mass_conservation
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    ∫ v, maximalParabolicSolution U A B u₀ y₀ t v = ∫ v, u₀ v := by
  obtain ⟨_, _, htT, hsol⟩ := exists_horizon_maximalSolution_isRegular hsys hinit ht_lt
  exact regular_parabolicODE_mass_conservation hsys hinit hsol ⟨ht, htT⟩

/-- Extended $L^2$ energy dissipation (`eLpNorm`) along the canonical maximal parabolic solution
on `[0, maximalExistenceHorizon)`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_l2_eLpNorm_le
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    eLpNorm (maximalParabolicSolution U A B u₀ y₀ t) 2 volume ≤ eLpNorm u₀ 2 volume := by
  obtain ⟨_, _, htT, hsol⟩ := exists_horizon_maximalSolution_isRegular hsys hinit ht_lt
  exact regular_parabolicODE_l2_eLpNorm_le hsys hinit hsol ⟨ht, htT⟩

/-- Real $L^2$ energy dissipation along the canonical maximal parabolic solution on
`[0, maximalExistenceHorizon)`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_l2_norm_le
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    (eLpNorm (maximalParabolicSolution U A B u₀ y₀ t) 2 volume).toReal ≤
      (eLpNorm u₀ 2 volume).toReal := by
  obtain ⟨_, _, htT, hsol⟩ := exists_horizon_maximalSolution_isRegular hsys hinit ht_lt
  exact regular_parabolicODE_l2_norm_le hsys hinit hsol ⟨ht, htT⟩

/-- Propagation of weighted moment membership `MemWeightedSpaceL γ` along the canonical maximal
parabolic solution on `[0, maximalExistenceHorizon)`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_memWeightedSpaceL
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hγ : 0 ≤ γ) (hu₀ : MemWeightedSpaceL γ u₀) {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    MemWeightedSpaceL γ (maximalParabolicSolution U A B u₀ y₀ t) := by
  obtain ⟨_, _, htT, hsol⟩ := exists_horizon_maximalSolution_isRegular hsys hinit ht_lt
  exact regular_parabolicODE_memWeightedSpaceL hsys hinit hsol hγ hu₀ ⟨ht, htT⟩

/-- Continuity on `[0, T)` of the tested moment `t ↦ ∫ v, χ t v * u_max t v` along the canonical
maximal solution for every finite positive horizon `ENNReal.ofReal T ≤ maximalExistenceHorizon`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_moment_continuousOn
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hT : 0 < T) (hT_le : ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀)
    (hu₀ : MemWeightedSpaceL γ u₀)
    (hχ : IsTemperedMomentWeightOn A (maximalODESolution U A B u₀ y₀) T γ χ) :
    ContinuousOn (fun t ↦ ∫ v, χ t v * maximalParabolicSolution U A B u₀ y₀ t v)
      (Set.Ico 0 T) :=
  regular_parabolicODE_moment_continuousOn hsys hinit
    ((isRegular_maximalSolution_iff_le_maximalExistenceHorizon hsys hinit hT).mpr hT_le) hu₀ hχ

/-- Weak-form moment differentiation at `t ∈ (0, T)` along the canonical maximal solution for every
finite horizon `ENNReal.ofReal T ≤ maximalExistenceHorizon`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_moment_hasDerivAt_weak
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hT_le : ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀)
    (hu₀ : MemWeightedSpaceL γ u₀)
    (hχ : IsTemperedMomentWeightOn A (maximalODESolution U A B u₀ y₀) T γ χ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ v, χ s v * maximalParabolicSolution U A B u₀ y₀ s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * maximalParabolicSolution U A B u₀ y₀ t v) -
        ∫ v, inner ℝ (gradient (χ t) v)
          ((A (maximalODESolution U A B u₀ y₀ t) v).toEuclideanLin
            (wholeSpaceWeakGradient (maximalParabolicSolution U A B u₀ y₀ t) v))) t :=
  regular_parabolicODE_moment_hasDerivAt_weak hsys hinit
    ((isRegular_maximalSolution_iff_le_maximalExistenceHorizon hsys hinit
      (ht.1.trans ht.2)).mpr hT_le) hu₀ hχ ht

/-- Divergence-form moment differentiation at `t ∈ (0, T)` along the canonical maximal solution for
every finite horizon `ENNReal.ofReal T ≤ maximalExistenceHorizon`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_moment_hasDerivAt_div
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hT_le : ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀)
    (hu₀ : MemWeightedSpaceL γ u₀)
    (hχ : IsTemperedMomentWeightOn A (maximalODESolution U A B u₀ y₀) T γ χ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ ∫ v, χ s v * maximalParabolicSolution U A B u₀ y₀ s v)
      ((∫ v, deriv (fun s ↦ χ s v) t * maximalParabolicSolution U A B u₀ y₀ t v) +
        ∫ v, pointwiseDiv (fun w ↦
            (A (maximalODESolution U A B u₀ y₀ t) w).toEuclideanLin (gradient (χ t) w)) v *
          maximalParabolicSolution U A B u₀ y₀ t v) t :=
  regular_parabolicODE_moment_hasDerivAt_div hsys hinit
    ((isRegular_maximalSolution_iff_le_maximalExistenceHorizon hsys hinit
      (ht.1.trans ht.2)).mpr hT_le) hu₀ hχ ht

/-- Propagation of Japanese-bracket weighted $L^2$-gradient regularity along the canonical maximal
parabolic solution on `[0, maximalExistenceHorizon)`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_memLp_weighted_gradient
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hγ : 0 ≤ γ)
    (hgrad₀ : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v) 2 volume)
    {t : ℝ} (ht : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀) :
    MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) •
      wholeSpaceWeakGradient (maximalParabolicSolution U A B u₀ y₀ t) v) 2 volume := by
  obtain ⟨_, _, htT, hsol⟩ := exists_horizon_maximalSolution_isRegular hsys hinit ht_lt
  exact regular_parabolicODE_memLp_weighted_gradient hsys hinit hsol hγ hgrad₀ ⟨ht, htT⟩

/-- Exponential Grönwall bound for the Japanese-bracket weighted $L^2$-gradient along the canonical
maximal solution on every finite positive horizon `ENNReal.ofReal T ≤ maximalExistenceHorizon` and
compact parameter subset `K ⊆ U`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_weighted_gradient_gronwall
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hT : 0 < T) (hT_le : ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀)
    (hγ : 0 ≤ γ)
    (hgrad₀ : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v) 2 volume)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T,
      (∀ s ∈ Set.Icc 0 t, maximalODESolution U A B u₀ y₀ s ∈ K) →
      ∫ v, japaneseBracket v ^ γ *
          ‖wholeSpaceWeakGradient (maximalParabolicSolution U A B u₀ y₀ t) v‖ ^ 2 ≤
        Real.exp (C_K * t) *
          ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2 :=
  regular_parabolicODE_weighted_gradient_gronwall hsys hinit
    ((isRegular_maximalSolution_iff_le_maximalExistenceHorizon hsys hinit hT).mpr hT_le)
    hγ hgrad₀ hKU hK

/-- Exponential Grönwall bound for the Japanese-bracket weighted $L^2$-gradient along the canonical
maximal solution under the equivalent homogeneous-weight hypothesis
$\|\cdot\|^{\gamma/2} \nabla_v u_0 \in L^2$. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_weighted_gradient_gronwall_of_norm_rpow
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hT : 0 < T) (hT_le : ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀)
    (hγ : 0 ≤ γ)
    (hgrad₀ : MemLp (fun v ↦ ‖v‖ ^ (γ / 2) • wholeSpaceWeakGradient u₀ v) 2 volume)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T,
      (∀ s ∈ Set.Icc 0 t, maximalODESolution U A B u₀ y₀ s ∈ K) →
      ∫ v, japaneseBracket v ^ γ *
          ‖wholeSpaceWeakGradient (maximalParabolicSolution U A B u₀ y₀ t) v‖ ^ 2 ≤
        Real.exp (C_K * t) *
          ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2 :=
  regular_parabolicODE_weighted_gradient_gronwall_of_norm_rpow hsys hinit
    ((isRegular_maximalSolution_iff_le_maximalExistenceHorizon hsys hinit hT).mpr hT_le)
    hγ hgrad₀ hKU hK

/-- Unweighted $H^1$ gradient Grönwall bound ($\gamma = 0$) along the canonical maximal solution on
every finite positive horizon `ENNReal.ofReal T ≤ maximalExistenceHorizon` and compact parameter
subset `K ⊆ U`. -/
@[megatheorem_corollary]
theorem maximalParabolicSolution_h1_gradient_gronwall
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hT : 0 < T) (hT_le : ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T,
      (∀ s ∈ Set.Icc 0 t, maximalODESolution U A B u₀ y₀ s ∈ K) →
      ∫ v, ‖wholeSpaceWeakGradient (maximalParabolicSolution U A B u₀ y₀ t) v‖ ^ 2 ≤
        Real.exp (C_K * t) * ∫ v, ‖wholeSpaceWeakGradient u₀ v‖ ^ 2 :=
  regular_parabolicODE_h1_gradient_gronwall hsys hinit
    ((isRegular_maximalSolution_iff_le_maximalExistenceHorizon hsys hinit hT).mpr hT_le)
    hKU hK

end MaximalConservationAndMoments

end TauCeti.PDE
