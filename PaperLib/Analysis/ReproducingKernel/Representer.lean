module

public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel

/-!
# Non-Convex Representer Theorems on Inner Product and Reproducing Kernel Hilbert Spaces

General finite-sample Schölkopf–Herbrich–Smola representer theorems for arbitrary (possibly
non-convex or discontinuous) empirical loss functionals `L : (ι → 𝕜) → ℝ` over any `[RCLike 𝕜]`
inner product space `H`, together with scalar reproducing kernel Hilbert space (`RKHS 𝕜 H X 𝕜`)
point-evaluation specializations and concrete non-vacuity and sharpness witnesses.

## Main declarations

- Projection invariance and strict contraction (`RKHS`):
  `RKHS.instHasOrthogonalProjectionSpanRange`, `RKHS.inner_starProjection_span_range`,
  `RKHS.norm_starProjection_span_range_le`, `RKHS.norm_starProjection_span_range_lt`.
- Unregularized non-convex representer theory (`RKHS`): `RKHS.range_evalInner_eq`,
  `RKHS.bddBelow_range_evalInner_iff`, `RKHS.sInf_range_evalInner_eq`,
  `RKHS.exists_isMinOn_evalInner_iff`, `RKHS.isMinOn_evalInner_sum_smul`,
  `RKHS.isMinOn_evalInner_starProjection`.
- Generalized Schölkopf–Herbrich–Smola regularized representer theorems (`RKHS`):
  `RKHS.isMinOn_evalInner_add_starProjection`, `RKHS.mem_span_of_isMinOn_evalInner_add`,
  `RKHS.exists_eq_sum_smul_of_isMinOn_evalInner_add`, `RKHS.bddBelow_range_evalInner_add_iff`,
  `RKHS.sInf_range_evalInner_add_eq`, `RKHS.exists_isMinOn_evalInner_add_iff`,
  `RKHS.isMinOn_evalInner_add_sum_smul`.
- Scalar RKHS point-evaluation specializations (`RKHS`): `RKHS.inner_scalarKer_scalarKer`,
  `RKHS.sum_smul_scalarKer_apply`, `RKHS.norm_sum_smul_scalarKer_sq`, `RKHS.range_rkhs_eval_eq`,
  `RKHS.bddBelow_range_rkhs_eval_iff`, `RKHS.sInf_range_rkhs_eval_eq`,
  `RKHS.exists_isMinOn_rkhs_eval_iff`, `RKHS.isMinOn_rkhs_eval_sum_scalarKer`,
  `RKHS.isMinOn_rkhs_eval_starProjection`, `RKHS.mem_span_scalarKer_of_isMinOn_rkhs_eval_add`,
  `RKHS.exists_eq_sum_scalarKer_of_isMinOn_rkhs_eval_add`,
  `RKHS.bddBelow_range_rkhs_eval_add_iff`, `RKHS.sInf_range_rkhs_eval_add_eq`,
  `RKHS.exists_isMinOn_rkhs_eval_add_iff`, `RKHS.isMinOn_rkhs_eval_add_sum_scalarKer`.
- Non-vacuity and sharpness witnesses (`RKHS`):
  `RKHS.nonconvex_representer_witness_euclidean`,
  `RKHS.non_strictMono_representer_counterexample_euclidean`,
  `RKHS.rkhs_representer_and_sharpness_witness`.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace RKHS

/-! ### Orthogonal projection onto finite spans -/

section SpanProjection

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The span of a finite family `g : ι → H` in an inner product space is finite-dimensional over
`𝕜`, hence complete and admits an orthogonal projection (`Submodule.starProjection`). -/
scoped instance instHasOrthogonalProjectionSpanRange [Finite ι] (g : ι → H) :
    (Submodule.span 𝕜 (Set.range g)).HasOrthogonalProjection := by
  have : FiniteDimensional 𝕜 ↥(Submodule.span 𝕜 (Set.range g)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range g)
  have : CompleteSpace ↥(Submodule.span 𝕜 (Set.range g)) := FiniteDimensional.completeSpace 𝕜 _
  infer_instance

/-- Orthogonal projection onto `Submodule.span 𝕜 (Set.range g)` preserves inner products with each
generator `g i`. -/
theorem inner_starProjection_span_range [Finite ι] (g : ι → H) (f : H) (i : ι) :
    ⟪g i, (Submodule.span 𝕜 (Set.range g)).starProjection f⟫_𝕜 = ⟪g i, f⟫_𝕜 :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K := Submodule.span 𝕜 (Set.range g))
    ⟨g i, Submodule.subset_span ⟨i, rfl⟩⟩ f

/-- Orthogonal projection onto `Submodule.span 𝕜 (Set.range g)` is norm non-increasing. -/
theorem norm_starProjection_span_range_le [Finite ι] (g : ι → H) (f : H) :
    ‖(Submodule.span 𝕜 (Set.range g)).starProjection f‖ ≤ ‖f‖ :=
  Submodule.norm_starProjection_apply_le _ f

/-- Orthogonal projection onto `Submodule.span 𝕜 (Set.range g)` strictly decreases the norm of
any vector lying outside `Submodule.span 𝕜 (Set.range g)`. -/
theorem norm_starProjection_span_range_lt [Finite ι] {g : ι → H} {f : H}
    (hf : f ∉ Submodule.span 𝕜 (Set.range g)) :
    ‖(Submodule.span 𝕜 (Set.range g)).starProjection f‖ < ‖f‖ := by
  refine lt_of_le_of_ne (norm_starProjection_span_range_le g f) fun heq ↦ hf ?_
  exact (Submodule.mem_iff_norm_starProjection _ f).mpr heq

end SpanProjection

private lemma inner_sum_smul (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype ι] (g : ι → H) (w : ι → 𝕜) (i : ι) :
    ⟪g i, ∑ j, w j • g j⟫_𝕜 = ∑ j, w j * ⟪g i, g j⟫_𝕜 := by
  simp only [inner_sum, inner_smul_right]

private lemma exists_weights_evalInner_eq (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι] (g : ι → H) (f : H) :
    ∃ w : ι → 𝕜, (∑ j, w j • g j = (Submodule.span 𝕜 (Set.range g)).starProjection f) ∧
      (∀ i, ⟪g i, f⟫_𝕜 = ∑ j, w j * ⟪g i, g j⟫_𝕜) := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp
    ((Submodule.span 𝕜 (Set.range g)).starProjection_apply_mem f)
  refine ⟨w, hw, fun i ↦ ?_⟩
  rw [← inner_starProjection_span_range g f i, ← hw, inner_sum_smul]

/-! ### Unregularized non-convex representer theorems -/

section Unregularized

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Unregularized range equality**: for an arbitrary functional `L : (ι → 𝕜) → ℝ` and finite
family `g : ι → H`, the values `L (fun i ↦ ⟪g i, f⟫_𝕜)` over `H` coincide with the values
`L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜)` over `ι → 𝕜`. -/
theorem range_evalInner_eq [Fintype ι] (g : ι → H) (L : (ι → 𝕜) → ℝ) :
    Set.range (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)) =
      Set.range (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜)) := by
  ext y
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨w, _, hw⟩ := exists_weights_evalInner_eq 𝕜 g f
    exact ⟨w, congrArg L (funext fun i ↦ (hw i).symm)⟩
  · rintro ⟨w, rfl⟩
    refine ⟨∑ j, w j • g j, congrArg L (funext fun i ↦ inner_sum_smul 𝕜 g w i)⟩

/-- Equivalence of lower boundedness between the infinite-dimensional unregularized problem and
its finite-dimensional kernel-Gram reduction. -/
theorem bddBelow_range_evalInner_iff [Fintype ι] (g : ι → H) (L : (ι → 𝕜) → ℝ) :
    BddBelow (Set.range (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜))) ↔
      BddBelow (Set.range (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜))) := by
  rw [range_evalInner_eq]

/-- **Unregularized infimum equality**: when bounded below, the global infimum of
`f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)` over `H` equals that of `w ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜)`
over `ι → 𝕜`. -/
theorem sInf_range_evalInner_eq [Fintype ι] (g : ι → H) (L : (ι → 𝕜) → ℝ)
    (hbdd : BddBelow (Set.range (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)))) :
    sInf (Set.range (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜))) =
      sInf (Set.range (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜))) := by
  have hbdd' := (bddBelow_range_evalInner_iff g L).mp hbdd
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    exact csInf_le hbdd (by rw [range_evalInner_eq g L]; exact ⟨w, rfl⟩)
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    exact csInf_le hbdd' (by rw [← range_evalInner_eq g L]; exact ⟨f, rfl⟩)

/-- **Unregularized synthesis**: any global minimizer `w : ι → 𝕜` of the finite-dimensional
problem `w ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜)` synthesizes a global minimizer
`∑ j, w j • g j` of `f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)` over `H`. -/
theorem isMinOn_evalInner_sum_smul [Fintype ι] {g : ι → H} {L : (ι → 𝕜) → ℝ} {w : ι → 𝕜}
    (hw : IsMinOn (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜)) Set.univ w) :
    IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)) Set.univ (∑ j, w j • g j) := by
  intro f _
  obtain ⟨w', _, hw'⟩ := exists_weights_evalInner_eq 𝕜 g f
  change L (fun i ↦ ⟪g i, ∑ j, w j • g j⟫_𝕜) ≤ L (fun i ↦ ⟪g i, f⟫_𝕜)
  simp_rw [inner_sum_smul, hw']
  exact hw (Set.mem_univ w')

/-- **Unregularized representer equivalence**: for an arbitrary functional `L : (ι → 𝕜) → ℝ`, a
global minimizer over `H` exists if and only if a global minimizer over `ι → 𝕜` exists. -/
theorem exists_isMinOn_evalInner_iff [Fintype ι] (g : ι → H) (L : (ι → 𝕜) → ℝ) :
    (∃ f : H, IsMinOn (fun f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)) Set.univ f) ↔
      (∃ w : ι → 𝕜, IsMinOn (fun w ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜)) Set.univ w) := by
  refine ⟨?_, fun ⟨w, hw⟩ ↦ ⟨∑ j, w j • g j, isMinOn_evalInner_sum_smul hw⟩⟩
  rintro ⟨f, hf⟩
  obtain ⟨w, _, hw⟩ := exists_weights_evalInner_eq 𝕜 g f
  refine ⟨w, fun w' _ ↦ ?_⟩
  change L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) ≤ L (fun i ↦ ∑ j, w' j * ⟪g i, g j⟫_𝕜)
  have h1 : (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) = fun i ↦ ⟪g i, f⟫_𝕜 := funext fun i ↦ (hw i).symm
  have h2 : (fun i ↦ ∑ j, w' j * ⟪g i, g j⟫_𝕜) = fun i ↦ ⟪g i, ∑ j, w' j • g j⟫_𝕜 :=
    funext fun i ↦ (inner_sum_smul 𝕜 g w' i).symm
  rw [h1, h2]
  exact hf (Set.mem_univ _)

/-- **Projection of an unregularized minimizer**: if `f₀ : H` minimizes
`f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)` globally over `H`, then its orthogonal projection onto
`Submodule.span 𝕜 (Set.range g)` is also a global minimizer (and belongs to the span). -/
theorem isMinOn_evalInner_starProjection [Finite ι] {g : ι → H} {L : (ι → 𝕜) → ℝ} {f₀ : H}
    (hf₀ : IsMinOn (fun f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)) Set.univ f₀) :
    IsMinOn (fun f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜)) Set.univ
      ((Submodule.span 𝕜 (Set.range g)).starProjection f₀) := by
  intro f _
  change L (fun i ↦ ⟪g i, (Submodule.span 𝕜 (Set.range g)).starProjection f₀⟫_𝕜) ≤
    L (fun i ↦ ⟪g i, f⟫_𝕜)
  simp_rw [inner_starProjection_span_range]
  exact hf₀ (Set.mem_univ f)

end Unregularized

/-! ### Generalized Schölkopf–Herbrich–Smola regularized representer theorems -/

section Regularized

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Monotone projection preservation**: for an arbitrary functional `L : (ι → 𝕜) → ℝ` and a
non-decreasing penalty `ψ` on `[0, ∞)`, orthogonally projecting any global minimizer `f₀` of
`f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖` onto `Submodule.span 𝕜 (Set.range g)` yields another global
minimizer lying in the span. -/
theorem isMinOn_evalInner_add_starProjection [Finite ι] {g : ι → H} {L : (ι → 𝕜) → ℝ}
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0)) {f₀ : H}
    (hf₀ : IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖) Set.univ f₀) :
    IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖) Set.univ
      ((Submodule.span 𝕜 (Set.range g)).starProjection f₀) := by
  intro f _
  let f₁ := (Submodule.span 𝕜 (Set.range g)).starProjection f₀
  have hloss : L (fun i ↦ ⟪g i, f₁⟫_𝕜) = L (fun i ↦ ⟪g i, f₀⟫_𝕜) :=
    congrArg L (funext fun i ↦ inner_starProjection_span_range g f₀ i)
  have hpen : ψ ‖f₁‖ ≤ ψ ‖f₀‖ :=
    hψ (norm_nonneg _) (norm_nonneg _) (norm_starProjection_span_range_le g f₀)
  calc
    L (fun i ↦ ⟪g i, f₁⟫_𝕜) + ψ ‖f₁‖ ≤ L (fun i ↦ ⟪g i, f₀⟫_𝕜) + ψ ‖f₀‖ := by linarith
    _ ≤ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖ := hf₀ (Set.mem_univ f)

/-- **Generalized Schölkopf–Herbrich–Smola Non-Convex Representer Theorem**: for an arbitrary
functional `L : (ι → 𝕜) → ℝ` and any strictly increasing penalty `ψ` on `[0, ∞)`, every global
minimizer `f₀ : H` of `f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖` belongs to
`Submodule.span 𝕜 (Set.range g)`. -/
theorem mem_span_of_isMinOn_evalInner_add [Finite ι] {g : ι → H} {L : (ι → 𝕜) → ℝ}
    {ψ : ℝ → ℝ} (hψ : StrictMonoOn ψ (Set.Ici 0)) {f₀ : H}
    (hf₀ : IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖) Set.univ f₀) :
    f₀ ∈ Submodule.span 𝕜 (Set.range g) := by
  by_contra hnot
  let f₁ := (Submodule.span 𝕜 (Set.range g)).starProjection f₀
  have hloss : L (fun i ↦ ⟪g i, f₁⟫_𝕜) = L (fun i ↦ ⟪g i, f₀⟫_𝕜) :=
    congrArg L (funext fun i ↦ inner_starProjection_span_range g f₀ i)
  have hpen : ψ ‖f₁‖ < ψ ‖f₀‖ :=
    hψ (norm_nonneg _) (norm_nonneg _) (norm_starProjection_span_range_lt hnot)
  have hmin := hf₀ (Set.mem_univ f₁)
  change L (fun i ↦ ⟪g i, f₀⟫_𝕜) + ψ ‖f₀‖ ≤ L (fun i ↦ ⟪g i, f₁⟫_𝕜) + ψ ‖f₁‖ at hmin
  linarith

/-- **Finite-sum representation of regularized non-convex minimizers**: under the hypotheses of
`mem_span_of_isMinOn_evalInner_add` with `[Fintype ι]`, every global minimizer `f₀ : H` has the
representation `f₀ = ∑ j, w j • g j` for some `w : ι → 𝕜`. -/
theorem exists_eq_sum_smul_of_isMinOn_evalInner_add [Fintype ι] {g : ι → H} {L : (ι → 𝕜) → ℝ}
    {ψ : ℝ → ℝ} (hψ : StrictMonoOn ψ (Set.Ici 0)) {f₀ : H}
    (hf₀ : IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖) Set.univ f₀) :
    ∃ w : ι → 𝕜, f₀ = ∑ j, w j • g j := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp
    (mem_span_of_isMinOn_evalInner_add hψ hf₀)
  exact ⟨w, hw.symm⟩

/-- Equivalence of lower boundedness between the infinite-dimensional regularized problem and its
finite-dimensional reduction over `ι → 𝕜`, for any non-decreasing penalty `ψ` on `[0, ∞)`. -/
theorem bddBelow_range_evalInner_add_iff [Fintype ι] (g : ι → H) (L : (ι → 𝕜) → ℝ)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0)) :
    BddBelow (Set.range (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖)) ↔
      BddBelow (Set.range
        (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖)) := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hmem := hM ⟨∑ j, w j • g j, rfl⟩
    simpa only [inner_sum_smul] using hmem
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨f, rfl⟩
    obtain ⟨w, hw_eq, hw_inner⟩ := exists_weights_evalInner_eq 𝕜 g f
    have hMw := hM ⟨w, rfl⟩
    dsimp only at hMw
    have hloss : (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) = fun i ↦ ⟪g i, f⟫_𝕜 :=
      funext fun i ↦ (hw_inner i).symm
    have hpen : ψ ‖∑ j, w j • g j‖ ≤ ψ ‖f‖ := by
      rw [hw_eq]
      exact hψ (norm_nonneg _) (norm_nonneg _) (norm_starProjection_span_range_le g f)
    rw [hloss] at hMw
    linarith

/-- **Regularized infimum equality**: when bounded below and `ψ` is non-decreasing on `[0, ∞)`,
the global infimum of `f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖` over `H` equals that of
`w ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖` over `ι → 𝕜`. -/
theorem sInf_range_evalInner_add_eq [Fintype ι] (g : ι → H) (L : (ι → 𝕜) → ℝ)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0))
    (hbdd : BddBelow (Set.range (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖))) :
    sInf (Set.range (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖)) =
      sInf (Set.range
        (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖)) := by
  have hbdd' := (bddBelow_range_evalInner_add_iff g L hψ).mp hbdd
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    refine csInf_le hbdd ⟨∑ j, w j • g j, ?_⟩
    simp_rw [inner_sum_smul]
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨w, hw_eq, hw_inner⟩ := exists_weights_evalInner_eq 𝕜 g f
    have hle := csInf_le hbdd' ⟨w, rfl⟩
    dsimp only at hle
    have hloss : (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) = fun i ↦ ⟪g i, f⟫_𝕜 :=
      funext fun i ↦ (hw_inner i).symm
    have hpen : ψ ‖∑ j, w j • g j‖ ≤ ψ ‖f‖ := by
      rw [hw_eq]
      exact hψ (norm_nonneg _) (norm_nonneg _) (norm_starProjection_span_range_le g f)
    rw [hloss] at hle
    linarith

/-- **Regularized synthesis**: for any non-decreasing penalty `ψ` on `[0, ∞)`, a global minimizer
`w : ι → 𝕜` of the finite-dimensional objective synthesizes a global minimizer `∑ j, w j • g j`
of `f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖` over `H`. -/
theorem isMinOn_evalInner_add_sum_smul [Fintype ι] {g : ι → H} {L : (ι → 𝕜) → ℝ}
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0)) {w : ι → 𝕜}
    (hw : IsMinOn
      (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖) Set.univ w) :
    IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖) Set.univ (∑ j, w j • g j) := by
  intro f _
  obtain ⟨w', hw'_eq, hw'_inner⟩ := exists_weights_evalInner_eq 𝕜 g f
  change L (fun i ↦ ⟪g i, ∑ j, w j • g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖ ≤
    L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖
  have hmin : L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖ ≤
      L (fun i ↦ ∑ j, w' j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w' j • g j‖ :=
    hw (Set.mem_univ w')
  have hloss : (fun i ↦ ∑ j, w' j * ⟪g i, g j⟫_𝕜) = fun i ↦ ⟪g i, f⟫_𝕜 :=
    funext fun i ↦ (hw'_inner i).symm
  have hpen : ψ ‖∑ j, w' j • g j‖ ≤ ψ ‖f‖ := by
    rw [hw'_eq]
    exact hψ (norm_nonneg _) (norm_nonneg _) (norm_starProjection_span_range_le g f)
  simp_rw [inner_sum_smul]
  rw [hloss] at hmin
  linarith

/-- **Regularized finite-dimensional reduction equivalence**: for an arbitrary functional
`L : (ι → 𝕜) → ℝ` and any non-decreasing penalty `ψ` on `[0, ∞)`, a global minimizer of
`f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖` over `H` exists if and only if a global minimizer of
`w ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖` over `ι → 𝕜` exists. -/
theorem exists_isMinOn_evalInner_add_iff [Fintype ι] (g : ι → H) (L : (ι → 𝕜) → ℝ)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0)) :
    (∃ f : H, IsMinOn (fun f ↦ L (fun i ↦ ⟪g i, f⟫_𝕜) + ψ ‖f‖) Set.univ f) ↔
      (∃ w : ι → 𝕜, IsMinOn
        (fun w ↦ L (fun i ↦ ∑ j, w j * ⟪g i, g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖) Set.univ w) := by
  refine ⟨?_, fun ⟨w, hw⟩ ↦ ⟨∑ j, w j • g j, isMinOn_evalInner_add_sum_smul hψ hw⟩⟩
  rintro ⟨f₀, hf₀⟩
  have hproj := isMinOn_evalInner_add_starProjection hψ hf₀
  obtain ⟨w, hw_eq, _⟩ := exists_weights_evalInner_eq 𝕜 g f₀
  rw [← hw_eq] at hproj
  refine ⟨w, fun w' _ ↦ ?_⟩
  have hmin : L (fun i ↦ ⟪g i, ∑ j, w j • g j⟫_𝕜) + ψ ‖∑ j, w j • g j‖ ≤
      L (fun i ↦ ⟪g i, ∑ j, w' j • g j⟫_𝕜) + ψ ‖∑ j, w' j • g j‖ :=
    hproj (Set.mem_univ (∑ j, w' j • g j))
  simp only [inner_sum_smul] at hmin
  exact hmin

end Regularized

/-! ### Scalar RKHS point-evaluation specializations -/

section RKHSSpecialization

variable {𝕜 X H ι : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- Kernel Gram inner product identity `⟪scalarKer H x, scalarKer H y⟫_𝕜 = RKHS.kernel H x y 1`. -/
theorem inner_scalarKer_scalarKer (x y : X) :
    ⟪scalarKer H x, scalarKer H y⟫_𝕜 = RKHS.kernel H x y 1 := by
  rw [inner_scalarKer_left, scalarKer_apply]

/-- Pointwise evaluation of a finite linear combination of scalar reproducing kernels. -/
theorem sum_smul_scalarKer_apply [Fintype ι] (x : ι → X) (w : ι → 𝕜) (z : X) :
    (∑ j, w j • scalarKer H (x j)) z = ∑ j, w j * RKHS.kernel H z (x j) 1 := by
  rw [← inner_scalarKer_left z (∑ j, w j • scalarKer H (x j)), inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, inner_scalarKer_scalarKer]

/-- Squared RKHS norm of a finite kernel expansion in terms of the kernel Gram matrix. -/
theorem norm_sum_smul_scalarKer_sq [Fintype ι] (x : ι → X) (w : ι → 𝕜) :
    ‖∑ j, w j • scalarKer H (x j)‖ ^ 2 =
      RCLike.re (∑ i, ∑ j, conj (w i) * w j * RKHS.kernel H (x i) (x j) 1) := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_scalarKer_scalarKer, mul_assoc]

/-- **Unregularized RKHS range equality**: for an arbitrary empirical loss `L : (ι → 𝕜) → ℝ`
and sample nodes `x : ι → X`, the range of `f ↦ L (fun i ↦ f (x i))` over `H` equals the range
of `w ↦ L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1)` over `ι → 𝕜`. -/
theorem range_rkhs_eval_eq [Fintype ι] (x : ι → X) (L : (ι → 𝕜) → ℝ) :
    Set.range (fun f : H ↦ L (fun i ↦ f (x i))) =
      Set.range (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1)) := by
  have h := range_evalInner_eq (fun i ↦ scalarKer H (x i)) L
  simpa only [inner_scalarKer_left, inner_scalarKer_scalarKer] using
    (by simp_rw [inner_scalarKer_scalarKer, inner_scalarKer_left] at h; exact h)

/-- Equivalence of lower boundedness for unregularized scalar RKHS empirical risk. -/
theorem bddBelow_range_rkhs_eval_iff [Fintype ι] (x : ι → X) (L : (ι → 𝕜) → ℝ) :
    BddBelow (Set.range (fun f : H ↦ L (fun i ↦ f (x i)))) ↔
      BddBelow
        (Set.range (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1))) := by
  rw [range_rkhs_eval_eq]

/-- **Unregularized RKHS infimum equality**: when bounded below, the infimum of
`f ↦ L (fun i ↦ f (x i))` over `H` equals the infimum of its kernel-Gram parameterization over
`ι → 𝕜`. -/
theorem sInf_range_rkhs_eval_eq [Fintype ι] (x : ι → X) (L : (ι → 𝕜) → ℝ)
    (hbdd : BddBelow (Set.range (fun f : H ↦ L (fun i ↦ f (x i))))) :
    sInf (Set.range (fun f : H ↦ L (fun i ↦ f (x i)))) =
      sInf (Set.range (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1))) := by
  have h := sInf_range_evalInner_eq (fun i ↦ scalarKer H (x i)) L
    (by simpa only [inner_scalarKer_left])
  simp_rw [inner_scalarKer_scalarKer, inner_scalarKer_left] at h
  exact h

/-- **Unregularized RKHS synthesis**: any global minimizer `w : ι → 𝕜` of the kernel-Gram
problem synthesizes a global minimizer `∑ j, w j • scalarKer H (x j)` of
`f ↦ L (fun i ↦ f (x i))` over `H`. -/
theorem isMinOn_rkhs_eval_sum_scalarKer [Fintype ι] {x : ι → X} {L : (ι → 𝕜) → ℝ} {w : ι → 𝕜}
    (hw : IsMinOn
      (fun w : ι → 𝕜 ↦ L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1)) Set.univ w) :
    IsMinOn (fun f : H ↦ L (fun i ↦ f (x i))) Set.univ (∑ j, w j • scalarKer H (x j)) := by
  have h := isMinOn_evalInner_sum_smul (𝕜 := 𝕜) (g := fun i ↦ scalarKer H (x i))
    (by simp_rw [inner_scalarKer_scalarKer]; exact hw)
  simp_rw [inner_scalarKer_left] at h
  exact h

/-- **Unregularized RKHS representer equivalence**: for an arbitrary empirical loss
`L : (ι → 𝕜) → ℝ` and nodes `x : ι → X`, `f ↦ L (fun i ↦ f (x i))` attains a global minimum on
`H` if and only if `w ↦ L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1)` attains a global
minimum on `ι → 𝕜`. -/
theorem exists_isMinOn_rkhs_eval_iff [Fintype ι] (x : ι → X) (L : (ι → 𝕜) → ℝ) :
    (∃ f : H, IsMinOn (fun f ↦ L (fun i ↦ f (x i))) Set.univ f) ↔
      (∃ w : ι → 𝕜, IsMinOn
        (fun w ↦ L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1)) Set.univ w) := by
  have h := exists_isMinOn_evalInner_iff (fun i ↦ scalarKer H (x i)) L
  simp_rw [inner_scalarKer_scalarKer, inner_scalarKer_left] at h
  exact h

/-- **Projection of an unregularized RKHS minimizer**: if `f₀ : H` minimizes
`f ↦ L (fun i ↦ f (x i))` over `H`, then its orthogonal projection onto the kernel span
`Submodule.span 𝕜 (Set.range fun i ↦ scalarKer H (x i))` is also a global minimizer. -/
theorem isMinOn_rkhs_eval_starProjection [Finite ι] {x : ι → X} {L : (ι → 𝕜) → ℝ} {f₀ : H}
    (hf₀ : IsMinOn (fun f : H ↦ L (fun i ↦ f (x i))) Set.univ f₀) :
    IsMinOn (fun f : H ↦ L (fun i ↦ f (x i))) Set.univ
      ((Submodule.span 𝕜 (Set.range fun i ↦ scalarKer H (x i))).starProjection f₀) := by
  have h := isMinOn_evalInner_starProjection (𝕜 := 𝕜) (g := fun i ↦ scalarKer H (x i))
    (by simp_rw [inner_scalarKer_left]; exact hf₀)
  simp_rw [inner_scalarKer_left] at h
  exact h

/-- **Schölkopf–Herbrich–Smola RKHS Representer Theorem (span membership)**: for an arbitrary
empirical loss `L : (ι → 𝕜) → ℝ`, sample nodes `x : ι → X`, and strictly increasing regularizer
`ψ` on `[0, ∞)`, every global minimizer `f₀ : H` of `f ↦ L (fun i ↦ f (x i)) + ψ ‖f‖` lies in
`Submodule.span 𝕜 (Set.range fun i ↦ scalarKer H (x i))`. -/
theorem mem_span_scalarKer_of_isMinOn_rkhs_eval_add [Finite ι] {x : ι → X} {L : (ι → 𝕜) → ℝ}
    {ψ : ℝ → ℝ} (hψ : StrictMonoOn ψ (Set.Ici 0)) {f₀ : H}
    (hf₀ : IsMinOn (fun f : H ↦ L (fun i ↦ f (x i)) + ψ ‖f‖) Set.univ f₀) :
    f₀ ∈ Submodule.span 𝕜 (Set.range fun i ↦ scalarKer H (x i)) :=
  mem_span_of_isMinOn_evalInner_add hψ (g := fun i ↦ scalarKer H (x i))
    (by simpa only [inner_scalarKer_left] using hf₀)

/-- **Schölkopf–Herbrich–Smola RKHS Representer Theorem (kernel expansion)**: under the
hypotheses of `mem_span_scalarKer_of_isMinOn_rkhs_eval_add` with `[Fintype ι]`, every global
minimizer `f₀ : H` takes the finite kernel expansion `f₀ = ∑ j, w j • scalarKer H (x j)`. -/
theorem exists_eq_sum_scalarKer_of_isMinOn_rkhs_eval_add [Fintype ι] {x : ι → X}
    {L : (ι → 𝕜) → ℝ} {ψ : ℝ → ℝ} (hψ : StrictMonoOn ψ (Set.Ici 0)) {f₀ : H}
    (hf₀ : IsMinOn (fun f : H ↦ L (fun i ↦ f (x i)) + ψ ‖f‖) Set.univ f₀) :
    ∃ w : ι → 𝕜, f₀ = ∑ j, w j • scalarKer H (x j) :=
  exists_eq_sum_smul_of_isMinOn_evalInner_add hψ (g := fun i ↦ scalarKer H (x i))
    (by simpa only [inner_scalarKer_left] using hf₀)

/-- Equivalence of lower boundedness for regularized scalar RKHS empirical risk with a
non-decreasing penalty `ψ` on `[0, ∞)`. -/
theorem bddBelow_range_rkhs_eval_add_iff [Fintype ι] (x : ι → X) (L : (ι → 𝕜) → ℝ)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0)) :
    BddBelow (Set.range (fun f : H ↦ L (fun i ↦ f (x i)) + ψ ‖f‖)) ↔
      BddBelow (Set.range (fun w : ι → 𝕜 ↦
        L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1) +
          ψ ‖∑ j, w j • scalarKer H (x j)‖)) := by
  have h := bddBelow_range_evalInner_add_iff (fun i ↦ scalarKer H (x i)) L hψ
  simp_rw [inner_scalarKer_scalarKer, inner_scalarKer_left] at h
  exact h

/-- **Regularized RKHS infimum equality**: when bounded below and `ψ` is non-decreasing on
`[0, ∞)`, the global infimum of `f ↦ L (fun i ↦ f (x i)) + ψ ‖f‖` over `H` equals that of its
finite-dimensional kernel reduction over `ι → 𝕜`. -/
theorem sInf_range_rkhs_eval_add_eq [Fintype ι] (x : ι → X) (L : (ι → 𝕜) → ℝ)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0))
    (hbdd : BddBelow (Set.range (fun f : H ↦ L (fun i ↦ f (x i)) + ψ ‖f‖))) :
    sInf (Set.range (fun f : H ↦ L (fun i ↦ f (x i)) + ψ ‖f‖)) =
      sInf (Set.range (fun w : ι → 𝕜 ↦
        L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1) +
          ψ ‖∑ j, w j • scalarKer H (x j)‖)) := by
  have h := sInf_range_evalInner_add_eq (fun i ↦ scalarKer H (x i)) L hψ
    (by simpa only [inner_scalarKer_left])
  simp_rw [inner_scalarKer_scalarKer, inner_scalarKer_left] at h
  exact h

/-- **Regularized RKHS synthesis**: for any non-decreasing penalty `ψ` on `[0, ∞)`, a global
minimizer `w : ι → 𝕜` of the finite-dimensional kernel problem synthesizes a global minimizer
`∑ j, w j • scalarKer H (x j)` of `f ↦ L (fun i ↦ f (x i)) + ψ ‖f‖` over `H`. -/
theorem isMinOn_rkhs_eval_add_sum_scalarKer [Fintype ι] {x : ι → X} {L : (ι → 𝕜) → ℝ}
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0)) {w : ι → 𝕜}
    (hw : IsMinOn (fun w : ι → 𝕜 ↦
      L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1) + ψ ‖∑ j, w j • scalarKer H (x j)‖)
      Set.univ w) :
    IsMinOn (fun f : H ↦ L (fun i ↦ f (x i)) + ψ ‖f‖) Set.univ
      (∑ j, w j • scalarKer H (x j)) := by
  have h := isMinOn_evalInner_add_sum_smul (𝕜 := 𝕜) (g := fun i ↦ scalarKer H (x i)) hψ
    (by simp_rw [inner_scalarKer_scalarKer]; exact hw)
  simp_rw [inner_scalarKer_left] at h
  exact h

/-- **Regularized RKHS finite-dimensional reduction equivalence**: for an arbitrary empirical loss
`L : (ι → 𝕜) → ℝ`, sample nodes `x : ι → X`, and non-decreasing penalty `ψ` on `[0, ∞)`, a
global minimizer of `f ↦ L (fun i ↦ f (x i)) + ψ ‖f‖` over `H` exists if and only if a global
minimizer of the finite-dimensional kernel problem over `ι → 𝕜` exists. -/
theorem exists_isMinOn_rkhs_eval_add_iff [Fintype ι] (x : ι → X) (L : (ι → 𝕜) → ℝ)
    {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Set.Ici 0)) :
    (∃ f : H, IsMinOn (fun f ↦ L (fun i ↦ f (x i)) + ψ ‖f‖) Set.univ f) ↔
      (∃ w : ι → 𝕜, IsMinOn (fun w ↦
        L (fun i ↦ ∑ j, w j * RKHS.kernel H (x i) (x j) 1) + ψ ‖∑ j, w j • scalarKer H (x j)‖)
        Set.univ w) := by
  have h := exists_isMinOn_evalInner_add_iff (fun i ↦ scalarKer H (x i)) L hψ
  simp_rw [inner_scalarKer_scalarKer, inner_scalarKer_left] at h
  exact h

end RKHSSpecialization

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive non-convex witness**: on `EuclideanSpace ℝ (Fin 2)` with `g 0 = e₀`, the
non-convex double-well loss `L t = (t 0 ^ 2 - 1) ^ 2` regularized by the strictly increasing
penalty `ψ r = r ^ 2` attains global minima at both `±(√2)⁻¹ • e₀`, which are nonzero,
non-unique, and lie in `Submodule.span ℝ (Set.range g)`. -/
theorem nonconvex_representer_witness_euclidean :
    let H := EuclideanSpace ℝ (Fin 2)
    let e₀ : H := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let g : Fin 1 → H := fun _ ↦ e₀
    let L : (Fin 1 → ℝ) → ℝ := fun t ↦ (t 0 ^ 2 - 1) ^ 2
    let ψ : ℝ → ℝ := fun r ↦ r ^ 2
    let f₀ : H := (Real.sqrt 2)⁻¹ • e₀
    f₀ ≠ 0 ∧ f₀ ≠ -f₀ ∧ ¬ ConvexOn ℝ Set.univ L ∧ StrictMonoOn ψ (Set.Ici 0) ∧
      IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖) Set.univ f₀ ∧
      IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖) Set.univ (-f₀) ∧
      f₀ ∈ Submodule.span ℝ (Set.range g) := by
  intro H e₀ g L ψ f₀
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    simp only [f₀, norm_smul, he₀_norm, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero,
      inv_eq_zero] at hnorm
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hf₀_ne_neg : f₀ ≠ -f₀ := fun h ↦ by
    have h2 : (2 : ℝ) • f₀ = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact hf₀_ne ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hL_not_conv : ¬ ConvexOn ℝ Set.univ L := by
    intro hconv
    have hmid := @hconv.2 (fun _ ↦ (1 : ℝ)) (Set.mem_univ _) (fun _ ↦ (-1 : ℝ)) (Set.mem_univ _)
      (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    have h0 : (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (1 : ℝ)) + (1 / 2 : ℝ) • (fun _ ↦ (-1 : ℝ)) = 0 := by
      ext i; simp
    rw [h0] at hmid
    simp [L] at hmid
    norm_num at hmid
  have hψ_mono : StrictMonoOn ψ (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [ψ]
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    nlinarith
  have hcs : ∀ f : H, ⟪e₀, f⟫_ℝ ^ 2 ≤ ‖f‖ ^ 2 := fun f ↦ by
    have h1 := abs_real_inner_le_norm e₀ f
    rw [he₀_norm, one_mul] at h1
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hval_f₀ : L (fun i ↦ ⟪g i, f₀⟫_ℝ) + ψ ‖f₀‖ = 3 / 4 := by
    have hinner : ⟪e₀, f₀⟫_ℝ = (Real.sqrt 2)⁻¹ := by
      rw [show f₀ = (Real.sqrt 2)⁻¹ • e₀ by rfl, inner_smul_right,
        real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
    have hnorm : ‖f₀‖ = (Real.sqrt 2)⁻¹ := by
      rw [show f₀ = (Real.sqrt 2)⁻¹ • e₀ by rfl, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    dsimp only [L, ψ, g]
    rw [hinner, hnorm, hsq]
    norm_num
  have hval_neg : L (fun i ↦ ⟪g i, -f₀⟫_ℝ) + ψ ‖-f₀‖ = 3 / 4 := by
    dsimp only [L, ψ, g]
    simp only [inner_neg_right, neg_sq, norm_neg]
    exact hval_f₀
  have hmin_f₀ : IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖) Set.univ f₀ := by
    intro f _
    change L (fun i ↦ ⟪g i, f₀⟫_ℝ) + ψ ‖f₀‖ ≤ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖
    rw [hval_f₀]
    dsimp only [L, ψ, g]
    have h1 := hcs f
    nlinarith [sq_nonneg (⟪e₀, f⟫_ℝ ^ 2 - 1 / 2)]
  have hmin_neg : IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖) Set.univ (-f₀) := by
    intro f _
    change L (fun i ↦ ⟪g i, -f₀⟫_ℝ) + ψ ‖-f₀‖ ≤ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖
    rw [hval_neg, ← hval_f₀]
    exact hmin_f₀ (Set.mem_univ f)
  exact ⟨hf₀_ne, hf₀_ne_neg, hL_not_conv, hψ_mono, hmin_f₀, hmin_neg,
    mem_span_of_isMinOn_evalInner_add hψ_mono hmin_f₀⟩

/-- **Negative sharpness witness**: when strict monotonicity fails (`ψ = 0`), a global minimizer
need not lie in `Submodule.span ℝ (Set.range g)`: on `EuclideanSpace ℝ (Fin 2)`, `e₁` minimizes
`f ↦ ⟪e₀, f⟫_ℝ ^ 2` while `e₁ ∉ Submodule.span ℝ (Set.range (fun _ : Fin 1 ↦ e₀))`. -/
theorem non_strictMono_representer_counterexample_euclidean :
    let H := EuclideanSpace ℝ (Fin 2)
    let e₀ : H := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let e₁ : H := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let g : Fin 1 → H := fun _ ↦ e₀
    let L : (Fin 1 → ℝ) → ℝ := fun t ↦ t 0 ^ 2
    let ψ : ℝ → ℝ := fun _ ↦ 0
    MonotoneOn ψ (Set.Ici 0) ∧ ¬ StrictMonoOn ψ (Set.Ici 0) ∧
      IsMinOn (fun f : H ↦ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖) Set.univ e₁ ∧
      e₁ ∉ Submodule.span ℝ (Set.range g) := by
  intro H e₀ e₁ g L ψ
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide)
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
  refine ⟨fun _ _ _ _ _ ↦ le_rfl, fun hsm ↦ ?_, fun f _ ↦ ?_, fun hmem ↦ ?_⟩
  · have hlt := hsm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show (1 : ℝ) ∈ Set.Ici 0 by simp)
      zero_lt_one
    simp [ψ] at hlt
  · change L (fun i ↦ ⟪g i, e₁⟫_ℝ) + ψ ‖e₁‖ ≤ L (fun i ↦ ⟪g i, f⟫_ℝ) + ψ ‖f‖
    simp only [L, ψ, g, horth, zero_pow two_ne_zero, add_zero]
    exact sq_nonneg _
  · obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    have h0 : ⟪e₁, ∑ i, w i • g i⟫_ℝ = 0 := by
      rw [Fin.sum_univ_one, inner_smul_right]
      dsimp only [g]
      rw [real_inner_comm, horth, mul_zero]
    rw [hw, real_inner_self_eq_norm_sq, he₁_norm, one_pow] at h0
    norm_num at h0

/-- **RKHS non-vacuity and sharpness witness**: on the rank-two scalar RKHS `H1` over `Fin 2`
generated by the identity kernel `outerKernel ℝ δ₀ + outerKernel ℝ δ₁`, for node `x 0 = 0`, the
non-convex double-well regularized problem attains a nonzero global minimum in the span of
`scalarKer H1 0`, whereas the unregularized (`ψ = 0`) problem attains its minimum at
`scalarKer H1 1 ∉ Submodule.span ℝ (Set.range fun i ↦ scalarKer H1 (x i))`. -/
theorem rkhs_representer_and_sharpness_witness :
    let δ₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let δ₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    let K : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) := outerKernel ℝ δ₀ + outerKernel ℝ δ₁
    have hK : K.PosSemidef := (posSemidef_outerKernel ℝ δ₀).add (posSemidef_outerKernel ℝ δ₁)
    let _ : Fact K.PosSemidef := ⟨hK⟩
    let H1 := OfKernel K
    let x : Fin 1 → Fin 2 := fun _ ↦ 0
    let Lreg : (Fin 1 → ℝ) → ℝ := fun t ↦ (t 0 ^ 2 - 1) ^ 2
    let Lunreg : (Fin 1 → ℝ) → ℝ := fun t ↦ t 0 ^ 2
    let ψ : ℝ → ℝ := fun r ↦ r ^ 2
    let f₀ : H1 := (Real.sqrt 2)⁻¹ • scalarKer H1 0
    f₀ ≠ 0 ∧ IsMinOn (fun f : H1 ↦ Lreg (fun i ↦ f (x i)) + ψ ‖f‖) Set.univ f₀ ∧
      f₀ ∈ Submodule.span ℝ (Set.range fun i ↦ scalarKer H1 (x i)) ∧
      IsMinOn (fun f : H1 ↦ Lunreg (fun i ↦ f (x i))) Set.univ (scalarKer H1 1) ∧
      scalarKer H1 1 ∉ Submodule.span ℝ (Set.range fun i ↦ scalarKer H1 (x i)) := by
  intro δ₀ δ₁ K hK _ H1 x Lreg Lunreg ψ f₀
  have hker_inner : ∀ a b : Fin 2, ⟪scalarKer H1 a, scalarKer H1 b⟫_ℝ = K a b 1 := fun a b ↦ by
    rw [inner_scalarKer_scalarKer, OfKernel.kernel_ofKernel]
  have hK00 : K 0 0 1 = 1 := by simp [K, δ₀, δ₁]
  have hK01 : K 0 1 1 = 0 := by simp [K, δ₀, δ₁]
  have hK11 : K 1 1 1 = 1 := by simp [K, δ₀, δ₁]
  have hnorm0 : ‖scalarKer H1 0‖ = 1 := by
    have hsq : ‖scalarKer H1 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hker_inner, hK00]
    nlinarith [norm_nonneg (scalarKer H1 0)]
  have hnorm1 : ‖scalarKer H1 1‖ = 1 := by
    have hsq : ‖scalarKer H1 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hker_inner, hK11]
    nlinarith [norm_nonneg (scalarKer H1 1)]
  have horth : ⟪scalarKer H1 0, scalarKer H1 1⟫_ℝ = 0 := by
    rw [hker_inner, hK01]
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    simp only [f₀, norm_smul, hnorm0, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero,
      inv_eq_zero] at hnorm
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hψ_mono : StrictMonoOn ψ (Set.Ici 0) := fun a ha b _ hab ↦ by
    dsimp only [ψ]; have : 0 ≤ a := ha; nlinarith
  have hval_f₀ : Lreg (fun i ↦ f₀ (x i)) + ψ ‖f₀‖ = 3 / 4 := by
    have hfx : f₀ 0 = (Real.sqrt 2)⁻¹ := by
      rw [← inner_scalarKer_left 0 f₀, show f₀ = (Real.sqrt 2)⁻¹ • scalarKer H1 0 by rfl,
        inner_smul_right, real_inner_self_eq_norm_sq, hnorm0, one_pow, mul_one]
    have hnf : ‖f₀‖ = (Real.sqrt 2)⁻¹ := by
      rw [show f₀ = (Real.sqrt 2)⁻¹ • scalarKer H1 0 by rfl, norm_smul, hnorm0, mul_one,
        Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    dsimp only [Lreg, ψ, x]
    rw [hfx, hnf, hsq]
    norm_num
  have hmin_f₀ : IsMinOn (fun f : H1 ↦ Lreg (fun i ↦ f (x i)) + ψ ‖f‖) Set.univ f₀ := by
    intro f _
    change Lreg (fun i ↦ f₀ (x i)) + ψ ‖f₀‖ ≤ Lreg (fun i ↦ f (x i)) + ψ ‖f‖
    rw [hval_f₀]
    have hcs : f 0 ^ 2 ≤ ‖f‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm (scalarKer H1 0) f
      rw [inner_scalarKer_left, hnorm0, one_mul] at h1
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    dsimp only [Lreg, ψ, x]
    nlinarith [sq_nonneg (f 0 ^ 2 - 1 / 2)]
  have hmin_unreg : IsMinOn (fun f : H1 ↦ Lunreg (fun i ↦ f (x i))) Set.univ (scalarKer H1 1) := by
    intro f _
    change Lunreg (fun i ↦ (scalarKer H1 1) (x i)) ≤ Lunreg (fun i ↦ f (x i))
    have hval0 : (scalarKer H1 1) 0 = 0 := by rw [← inner_scalarKer_left, horth]
    dsimp only [Lunreg, x]
    rw [hval0, zero_pow two_ne_zero]
    exact sq_nonneg _
  refine ⟨hf₀_ne, hmin_f₀, mem_span_scalarKer_of_isMinOn_rkhs_eval_add hψ_mono hmin_f₀,
    hmin_unreg, fun hmem ↦ ?_⟩
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have h0 : ⟪scalarKer H1 1, ∑ i, w i • scalarKer H1 (x i)⟫_ℝ = 0 := by
    rw [Fin.sum_univ_one, inner_smul_right]
    dsimp only [x]
    rw [real_inner_comm, horth, mul_zero]
  rw [hw, real_inner_self_eq_norm_sq, hnorm1, one_pow] at h0
  norm_num at h0

end Witnesses

end RKHS
