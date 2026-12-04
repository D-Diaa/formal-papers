/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.Basic

import PaperLib.Analysis.BanachUniversality.DavieCauchy
import PaperLib.Analysis.BanachUniversality.DavieTrace
import PaperLib.Analysis.BanachUniversality.TraceSeparation
import Mathlib.Logic.Small.Basic

/-!
# Johnson–Szankowski Non-Universality Pillar and Corollaries

This module pairs (under standard Lean axioms) functional-analytic foundations (reflexive and
finite-dimensional base
cases, general `RCLike` scalar-restriction reduction, universe-polymorphic non-separable Banach
sharpness witness, and `Small.{0}` universe-lowering transfer for separable Banach spaces) with
the canonical proved megatheorem for the Johnson–Szankowski (2009) non-universality theorem and its
unconditional `@[megatheorem_corollary]` consequences:

- **Base cases (under standard Lean axioms), scalar reduction, and non-separable sharpness**:
  - Concrete negative base cases showing that $\ell^2(\mathbb{N}, \mathbb{R})$ and $\mathbb{R}$
    are not complementably universal for $\mathcal{D}_0^{\mathbb{R}}$
    (`NormedSpace.not_isComplementablyUniversalDualC0_lp_two_real`,
    `NormedSpace.not_isComplementablyUniversalDualC0_real_self`), alongside the positive
    finite-rank complementability witness
    (`NormedSpace.isComplementedSubspaceIso_strongDual_c0_finiteDimensional_real`).
  - General `RCLike` scalar-restriction reduction
    (`NormedSpace.isComplementablyUniversalDualC0_restrictScalars`), showing that for any
    `RCLike` scalar field `𝕜`, complementable universality for $\mathcal{D}_0^{\mathbb{K}}$
    descends to complementable universality for $\mathcal{D}_0^{\mathbb{R}}$ on the underlying
    real space.
  - Universe-polymorphic sharpness witness
    (`NormedSpace.exists_nonseparable_real_banach_isComplementablyUniversalDualC0`), exhibiting
    in every universe `u` a non-separable real Banach space that is complementably universal for
    $\mathcal{D}_0^{\mathbb{R}}$.
  - Under standard Lean axioms, universe-lowering transfer
    (`NormedSpace.not_isComplementablyUniversalDualC0_real_of_zero`) lifting non-universality from
    separable real Banach spaces in `Type 0` to every universe `Type u`.
- **Canonical Johnson–Szankowski megatheorem (`thm:bu-johnson-szankowski`)**:
  - `NormedSpace.johnson_szankowski_not_isComplementablyUniversalDualC0_real`: proved missing-pillar
    theorem (Johnson and Szankowski, *Complementably universal Banach spaces, II*, J. Funct. Anal.
    257 (2009), 3395–3408, Theorem 2.3) asserting that no separable real Banach space is
    complementably universal for $\mathcal{D}_0^{\mathbb{R}}$.
- **Unconditional `@[megatheorem_corollary]` consequences (`cor:bu-johnson-szankowski-complex`)**:
  - Non-universality in every universe `u` for separable real Banach spaces
    (`NormedSpace.not_isComplementablyUniversalDualC0_real`), separable complex Banach spaces
    (`NormedSpace.not_isComplementablyUniversalDualC0_complex`), and arbitrary separable
    `RCLike`-Banach spaces (`NormedSpace.not_isComplementablyUniversalDualC0`).
  - Existential closed-subspace witnesses in complemented-isomorphism, continuous left-inverse
    factorization, and closed-complemented submodule forms across $\mathbb{R}$, $\mathbb{C}$, and
    arbitrary `RCLike` fields.

## Main declarations

- `NormedSpace.not_isComplementablyUniversalDualC0_lp_two_real`,
  `NormedSpace.not_isComplementablyUniversalDualC0_real_self`,
  `NormedSpace.isComplementedSubspaceIso_strongDual_c0_finiteDimensional_real`: proved in Lean with
  standard axioms, base
  cases for $\mathcal{D}_0^{\mathbb{R}}$.
- `NormedSpace.isComplementablyUniversalDualC0_restrictScalars`: proved in Lean with standard
  axioms, scalar-restriction
  reduction from $\mathcal{D}_0^{\mathbb{K}}$ to $\mathcal{D}_0^{\mathbb{R}}$ for any `RCLike`
  field `𝕜`.
- `NormedSpace.exists_nonseparable_real_banach_isComplementablyUniversalDualC0`: proved in Lean with
  standard axioms, non-separable real Banach sharpness witness in every universe `u`.
- `NormedSpace.not_isComplementablyUniversalDualC0_real_of_zero`: proved in Lean with standard
  axioms, universe transfer from
  `Type 0` to `Type u`.
- `NormedSpace.johnson_szankowski_not_isComplementablyUniversalDualC0_real`: canonical
  Johnson–Szankowski (2009, Theorem 2.3) `megatheorem`.
- `NormedSpace.not_isComplementablyUniversalDualC0_real`,
  `NormedSpace.not_isComplementablyUniversalDualC0_complex`,
  `NormedSpace.not_isComplementablyUniversalDualC0`,
  `NormedSpace.exists_closed_submodule_not_isComplementedSubspaceIso_real`,
  `NormedSpace.exists_closed_submodule_not_isComplementedSubspaceIso_complex`,
  `NormedSpace.exists_closed_submodule_not_isComplementedSubspaceIso`,
  `NormedSpace.exists_closed_submodule_dual_not_exists_continuous_leftInverse_real`,
  `NormedSpace.exists_closed_submodule_dual_not_exists_continuous_leftInverse_complex`,
  `NormedSpace.exists_closed_submodule_dual_not_exists_continuous_leftInverse`,
  `NormedSpace.exists_closed_submodule_not_closedComplemented_real`,
  `NormedSpace.exists_closed_submodule_not_closedComplemented_complex`,
  `NormedSpace.exists_closed_submodule_not_closedComplemented`: unconditional
  `@[megatheorem_corollary]` non-universality and existential closed-subspace specializations.
-/

@[expose] public section

open Filter Topology
open scoped ZeroAtInfty

namespace NormedSpace

/-! ### 1. Base cases (under standard Lean axioms), scalar reduction, and non-separable sharpness -/

section StandardAxioms

/-- Under standard Lean axioms, separable reflexive base case: $\ell^2(\mathbb{N}, \mathbb{R})$ is
not complementably
universal for $\mathcal{D}_0^{\mathbb{R}}$. -/
theorem not_isComplementablyUniversalDualC0_lp_two_real :
    ¬ IsComplementablyUniversalDualC0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  not_isComplementablyUniversalDualC0_lp_two ℝ

/-- Under standard Lean axioms, finite-dimensional base case: $\mathbb{R}$ is not complementably
universal for
$\mathcal{D}_0^{\mathbb{R}}$. -/
theorem not_isComplementablyUniversalDualC0_real_self :
    ¬ IsComplementablyUniversalDualC0 ℝ ℝ :=
  not_isComplementablyUniversalDualC0_self ℝ

/-- Under standard Lean axioms, finite-dimensional base case: for every finite-dimensional
subspace
$X \le C_0(\mathbb{N}, \mathbb{R})$, its continuous dual $X^*$ embeds complementably into
$C_0(\mathbb{N}, \mathbb{R})$. -/
theorem isComplementedSubspaceIso_strongDual_c0_finiteDimensional_real
    (X : Submodule ℝ C₀(ℕ, ℝ)) [FiniteDimensional ℝ X] :
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ (StrongDual ℝ X) C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.isComplementedSubspaceIso_strongDual_of_finiteDimensional X

/-- Sharpness (under standard Lean axioms) witness: dropping the separability hypothesis, in every
universe `u` there
exists a non-separable real Banach space that is complementably universal for
$\mathcal{D}_0^{\mathbb{R}}$. -/
theorem exists_nonseparable_real_banach_isComplementablyUniversalDualC0.{u} :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E),
      CompleteSpace E ∧ IsComplementablyUniversalDualC0 ℝ E ∧
        ¬ TopologicalSpace.SeparableSpace E := by
  obtain ⟨E₀, _, _, _, hUniv, hNonSep⟩ :=
    exists_nonseparable_banach_isComplementablyUniversalDualC0 ℝ
  let e : ULift.{u, 0} E₀ ≃ₗᵢ[ℝ] E₀ := LinearIsometryEquiv.ulift ℝ E₀
  refine ⟨ULift.{u, 0} E₀, inferInstance, inferInstance, inferInstance,
    (IsComplementablyUniversalDualC0.congr e.symm.toContinuousLinearEquiv).1 hUniv, ?_⟩
  intro hSep
  exact hNonSep
    (e.toHomeomorph.surjective.denseRange.separableSpace e.toHomeomorph.continuous)

private noncomputable def mapC0 {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
    (e : 𝕜 ≃ₗᵢ[ℝ] 𝕜') (f : C₀(ℕ, 𝕜)) : C₀(ℕ, 𝕜') where
  toFun n := e (f n)
  continuous_toFun := e.continuous.comp (map_continuous f)
  zero_at_infty' := (e.continuous.tendsto' 0 0 (map_zero e)).comp (zero_at_infty f)

private lemma norm_mapC0_le {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
    (e : 𝕜 ≃ₗᵢ[ℝ] 𝕜') (f : C₀(ℕ, 𝕜)) : ‖mapC0 e f‖ ≤ ‖f‖ := by
  change ‖(mapC0 e f).toBCF‖ ≤ ‖f‖
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun n ↦ ?_
  change ‖e (f n)‖ ≤ ‖f‖
  rw [e.norm_map]
  exact f.toBCF.norm_coe_le_norm n

private noncomputable def mapC0Equiv {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
    (e : 𝕜 ≃ₗᵢ[ℝ] 𝕜') : C₀(ℕ, 𝕜) ≃ₗᵢ[ℝ] C₀(ℕ, 𝕜') where
  toFun := mapC0 e
  invFun := mapC0 e.symm
  left_inv f := by ext n; exact e.symm_apply_apply (f n)
  right_inv g := by ext n; exact e.apply_symm_apply (g n)
  map_add' f₁ f₂ := by ext n; exact map_add e (f₁ n) (f₂ n)
  map_smul' r f := by ext n; exact map_smul e r (f n)
  norm_map' f := le_antisymm (norm_mapC0_le e f) (by
    have h := norm_mapC0_le e.symm (mapC0 e f)
    have hId : mapC0 e.symm (mapC0 e f) = f := by ext n; exact e.symm_apply_apply (f n)
    rwa [hId] at h)

private lemma isComplementedSubspaceIso_strongDual_of_rclikeEquiv
    {𝕜 𝕜' E : Type*} [RCLike 𝕜] [RCLike 𝕜']
    (e : 𝕜 ≃ₗᵢ[ℝ] 𝕜') (hmul : ∀ x y : 𝕜, e (x * y) = e x * e y)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hE : IsComplementablyUniversalDualC0 𝕜 E)
    (X' : Submodule 𝕜' C₀(ℕ, 𝕜')) (hX' : IsClosed (X' : Set C₀(ℕ, 𝕜'))) :
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ (StrongDual 𝕜' X') E := by
  have hmul_symm : ∀ a b : 𝕜', e.symm (a * b) = e.symm a * e.symm b := fun a b ↦ by
    apply e.injective
    rw [e.apply_symm_apply, hmul, e.apply_symm_apply, e.apply_symm_apply]
  let Φ₀ := mapC0Equiv e
  let X : Submodule 𝕜 C₀(ℕ, 𝕜) :=
    { carrier := {f : C₀(ℕ, 𝕜) | Φ₀ f ∈ X'}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        change Φ₀ (f + g) ∈ X'
        rw [map_add]
        exact X'.add_mem hf hg
      smul_mem' := fun c {f} hf ↦ by
        have hEq : Φ₀ (c • f) = (e c) • Φ₀ f := by
          ext n
          exact hmul c (f n)
        change Φ₀ (c • f) ∈ X'
        rw [hEq]
        exact X'.smul_mem (e c) hf }
  have hX : IsClosed (X : Set C₀(ℕ, 𝕜)) := hX'.preimage Φ₀.continuous
  let eX : X ≃L[ℝ] X' :=
    { toFun := fun f ↦ ⟨Φ₀ f.1, f.2⟩
      invFun := fun g ↦ ⟨Φ₀.symm g.1, by
        change Φ₀ (Φ₀.symm g.1) ∈ X'
        rw [Φ₀.apply_symm_apply]
        exact g.2⟩
      left_inv := fun f ↦ Subtype.ext (Φ₀.symm_apply_apply f.1)
      right_inv := fun g ↦ Subtype.ext (Φ₀.apply_symm_apply g.1)
      map_add' := fun f₁ f₂ ↦ Subtype.ext (map_add Φ₀ f₁.1 f₂.1)
      map_smul' := fun r f ↦ Subtype.ext (map_smul Φ₀ r f.1)
      continuous_toFun := (Φ₀.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        (Φ₀.symm.continuous.comp continuous_subtype_val)
        (fun g : X' ↦ by
          change Φ₀ (Φ₀.symm g.1) ∈ X'
          rw [Φ₀.apply_symm_apply]
          exact g.2) }
  have heX_smul : ∀ (c : 𝕜) (f : X), eX (c • f) = (e c) • eX f := fun c f ↦ by
    ext n
    exact hmul c (f.1 n)
  have heX_symm_smul : ∀ (a : 𝕜') (g : X'), eX.symm (a • g) = (e.symm a) • eX.symm g :=
    fun a g ↦ by
      apply eX.injective
      rw [eX.apply_symm_apply, heX_smul, e.apply_symm_apply, eX.apply_symm_apply]
  let toDual : StrongDual 𝕜' X' →L[ℝ] StrongDual 𝕜 X :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦
          { toLinearMap :=
              { toFun := fun f ↦ e.symm (φ (eX f))
                map_add' := fun f₁ f₂ ↦ by simp [map_add]
                map_smul' := fun c f ↦ by
                  rw [heX_smul, map_smul, smul_eq_mul, hmul_symm, e.symm_apply_apply,
                    RingHom.id_apply, smul_eq_mul] }
            cont := e.symm.continuous.comp (φ.continuous.comp eX.continuous) }
        map_add' := fun φ₁ φ₂ ↦ by ext f; simp
        map_smul' := fun r φ ↦ by ext f; simp }
      ‖eX.toContinuousLinearMap‖ fun φ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
        change ‖e.symm (φ (eX f))‖ ≤ ‖eX.toContinuousLinearMap‖ * ‖φ‖ * ‖f‖
        rw [e.symm.norm_map]
        calc ‖φ (eX f)‖ ≤ ‖φ‖ * ‖eX f‖ := φ.le_opNorm (eX f)
          _ ≤ ‖φ‖ * (‖eX.toContinuousLinearMap‖ * ‖f‖) :=
              mul_le_mul_of_nonneg_left (eX.toContinuousLinearMap.le_opNorm f) (norm_nonneg φ)
          _ = ‖eX.toContinuousLinearMap‖ * ‖φ‖ * ‖f‖ := by ring
  let fromDual : StrongDual 𝕜 X →L[ℝ] StrongDual 𝕜' X' :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦
          { toLinearMap :=
              { toFun := fun g ↦ e (ψ (eX.symm g))
                map_add' := fun g₁ g₂ ↦ by simp [map_add]
                map_smul' := fun a g ↦ by
                  rw [heX_symm_smul, map_smul, smul_eq_mul, hmul, e.apply_symm_apply,
                    RingHom.id_apply, smul_eq_mul] }
            cont := e.continuous.comp (ψ.continuous.comp eX.symm.continuous) }
        map_add' := fun ψ₁ ψ₂ ↦ by ext g; simp
        map_smul' := fun r ψ ↦ by ext g; simp }
      ‖eX.symm.toContinuousLinearMap‖ fun ψ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
        change ‖e (ψ (eX.symm g))‖ ≤ ‖eX.symm.toContinuousLinearMap‖ * ‖ψ‖ * ‖g‖
        rw [e.norm_map]
        calc ‖ψ (eX.symm g)‖ ≤ ‖ψ‖ * ‖eX.symm g‖ := ψ.le_opNorm (eX.symm g)
          _ ≤ ‖ψ‖ * (‖eX.symm.toContinuousLinearMap‖ * ‖g‖) :=
              mul_le_mul_of_nonneg_left (eX.symm.toContinuousLinearMap.le_opNorm g)
                (norm_nonneg ψ)
          _ = ‖eX.symm.toContinuousLinearMap‖ * ‖ψ‖ * ‖g‖ := by ring
  have hDualIso : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (StrongDual 𝕜' X') (StrongDual 𝕜 X) :=
    ⟨toDual, fromDual, by ext φ g; simp [toDual, fromDual]⟩
  exact hDualIso.trans ((hE X hX).restrictScalars ℝ)

private lemma isComplementedSubspaceIso_strongDual_complexifySubmodule
    (Y : Submodule ℝ C₀(ℕ, ℝ)) :
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (StrongDual ℝ Y) (StrongDual ℂ (ZeroAtInftyContinuousMap.complexifySubmodule Y)) := by
  let Yc := ZeroAtInftyContinuousMap.complexifySubmodule Y
  let eSub : TauCeti.Complexification Y ≃L[ℂ] Yc :=
    (ZeroAtInftyContinuousMap.complexificationSubmoduleEquiv Y).toContinuousLinearEquiv
  have h2 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (StrongDual ℂ (TauCeti.Complexification Y)) (StrongDual ℂ Yc) :=
    ((ContinuousLinearMap.IsComplementedSubspaceIso.of_continuousLinearEquiv
      eSub).dual).restrictScalars ℝ
  let eExt : StrongDual ℝ (TauCeti.Complexification Y) ≃L[ℝ]
      StrongDual ℂ (TauCeti.Complexification Y) :=
    (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := TauCeti.Complexification Y)).toContinuousLinearEquiv
  have h3 : ContinuousLinearMap.IsComplementedSubspaceIso ℝ
      (StrongDual ℝ (TauCeti.Complexification Y)) (StrongDual ℂ (TauCeti.Complexification Y)) :=
    .of_continuousLinearEquiv eExt
  have hYemb : ContinuousLinearMap.IsComplementedSubspaceIso ℝ Y (TauCeti.Complexification Y) :=
    ⟨(TauCeti.Complexification.ofRealLI Y).toContinuousLinearMap,
     TauCeti.Complexification.reCLM Y,
     TauCeti.Complexification.reCLM_comp_ofRealLI Y⟩
  exact hYemb.dual.trans (h3.trans h2)

/-- Under standard Lean axioms, scalar-restriction reduction: for any `RCLike` scalar field `𝕜`,
if a normed
`𝕜`-space `E` is complementably universal for $\mathcal{D}_0^{\mathbb{K}}$, then its underlying
real normed space is complementably universal for $\mathcal{D}_0^{\mathbb{R}}$. -/
theorem isComplementablyUniversalDualC0_restrictScalars
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hE : IsComplementablyUniversalDualC0 𝕜 E) :
    IsComplementablyUniversalDualC0 ℝ E := by
  intro Y hY
  obtain hI | hI := RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)
  · exact isComplementedSubspaceIso_strongDual_of_rclikeEquiv
      (RCLike.realLinearIsometryEquiv hI) (RCLike.realRingEquiv hI).map_mul hE Y hY
  · have hComplex := isComplementedSubspaceIso_strongDual_of_rclikeEquiv
      (RCLike.complexLinearIsometryEquiv hI) (RCLike.complexRingEquiv hI).map_mul hE
      (ZeroAtInftyContinuousMap.complexifySubmodule Y)
      (ZeroAtInftyContinuousMap.isClosed_complexifySubmodule hY)
    exact (isComplementedSubspaceIso_strongDual_complexifySubmodule Y).trans hComplex

end StandardAxioms

/-! ### 2. Under standard Lean axioms, universe transfer and canonical Johnson–Szankowski
megatheorem -/

section JohnsonSzankowskiPillar

private lemma small_zero_of_separable_metric (E : Type*) [MetricSpace E]
    [TopologicalSpace.SeparableSpace E] : Small.{0} E := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hD_count.to_subtype
  obtain ⟨eD, heD⟩ := Countable.exists_injective_nat D
  by_cases hEmpty : IsEmpty E
  · exact @small_of_injective E (ℕ → ℕ) inferInstance
      (fun x ↦ (hEmpty.false x).elim) (fun x ↦ (hEmpty.false x).elim)
  · rw [not_isEmpty_iff] at hEmpty
    have hSeq : ∀ x : E, ∀ n : ℕ, ∃ d : D, dist x d < 1 / ((n : ℝ) + 1) := fun x n ↦ by
      obtain ⟨y, hyB, hyD⟩ := hD_dense.inter_open_nonempty
        (Metric.ball x (1 / ((n : ℝ) + 1))) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self (by positivity)⟩
      exact ⟨⟨y, hyD⟩, by simpa [Metric.mem_ball, dist_comm] using hyB⟩
    choose f hf using hSeq
    refine small_of_injective (β := ℕ → ℕ)
      (f := fun x : E ↦ fun n : ℕ ↦ eD (f x n)) fun x y hxy ↦ ?_
    apply eq_of_dist_eq_zero
    refine le_antisymm ?_ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
    have hfn : f x n = f y n := heD (congrFun hxy n)
    have hlt : dist x y < 0 + ε :=
      calc dist x y ≤ dist x (f x n) + dist (f x n : E) y := dist_triangle _ _ _
        _ = dist x (f x n) + dist y (f y n) := by rw [hfn, dist_comm (f y n : E) y]
        _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add (hf x n) (hf y n)
        _ < ε / 2 + ε / 2 := add_lt_add hn hn
        _ = 0 + ε := by ring
    exact hlt.le

private structure ShrinkBanach (E : Type*) [Small.{0} E] : Type 0 where
  val : Shrink.{0} E

namespace ShrinkBanach

section Instances

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Small.{0} E]

private noncomputable def equiv : E ≃ ShrinkBanach E where
  toFun x := ⟨equivShrink E x⟩
  invFun x := (equivShrink E).symm x.val
  left_inv x := (equivShrink E).symm_apply_apply x
  right_inv x := congrArg ShrinkBanach.mk ((equivShrink E).apply_symm_apply x.val)

private noncomputable instance instAddCommGroup : AddCommGroup (ShrinkBanach E) where
  zero := equiv E 0
  add x y := equiv E ((equiv E).symm x + (equiv E).symm y)
  neg x := equiv E (-(equiv E).symm x)
  sub x y := equiv E ((equiv E).symm x - (equiv E).symm y)
  nsmul n x := equiv E (n • (equiv E).symm x)
  zsmul n x := equiv E (n • (equiv E).symm x)
  add_assoc x y z := by
    change equiv E ((equiv E).symm (equiv E _) + _) = equiv E (_ + (equiv E).symm (equiv E _))
    simp [(equiv E).symm_apply_apply, add_assoc]
  zero_add x := by
    change equiv E ((equiv E).symm (equiv E 0) + (equiv E).symm x) = x
    simp [(equiv E).symm_apply_apply, (equiv E).apply_symm_apply]
  add_zero x := by
    change equiv E ((equiv E).symm x + (equiv E).symm (equiv E 0)) = x
    simp [(equiv E).symm_apply_apply, (equiv E).apply_symm_apply]
  nsmul_zero x := by
    change equiv E ((0 : ℕ) • (equiv E).symm x) = equiv E 0
    simp
  nsmul_succ n x := by
    change equiv E ((n + 1) • (equiv E).symm x) =
      equiv E ((equiv E).symm (equiv E (n • (equiv E).symm x)) + (equiv E).symm x)
    simp [(equiv E).symm_apply_apply, succ_nsmul]
  zsmul_zero' x := by
    change equiv E ((0 : ℤ) • (equiv E).symm x) = equiv E 0
    simp
  zsmul_succ' n x := by
    change equiv E ((n.succ : ℤ) • (equiv E).symm x) =
      equiv E ((equiv E).symm (equiv E ((n : ℤ) • (equiv E).symm x)) + (equiv E).symm x)
    simp only [(equiv E).symm_apply_apply]
    congr 1
    exact SubNegMonoid.zsmul_succ' n ((equiv E).symm x)
  zsmul_neg' n x := by
    change equiv E ((Int.negSucc n) • (equiv E).symm x) =
      equiv E (-(equiv E).symm (equiv E ((n.succ : ℤ) • (equiv E).symm x)))
    simp only [(equiv E).symm_apply_apply]
    congr 1
    exact SubNegMonoid.zsmul_neg' n ((equiv E).symm x)
  sub_eq_add_neg x y := by
    change equiv E ((equiv E).symm x - (equiv E).symm y) =
      equiv E ((equiv E).symm x + (equiv E).symm (equiv E (-(equiv E).symm y)))
    simp [(equiv E).symm_apply_apply, sub_eq_add_neg]
  neg_add_cancel x := by
    change equiv E ((equiv E).symm (equiv E (-(equiv E).symm x)) + (equiv E).symm x) = equiv E 0
    simp [(equiv E).symm_apply_apply]
  add_comm x y := by
    change equiv E ((equiv E).symm x + (equiv E).symm y) =
      equiv E ((equiv E).symm y + (equiv E).symm x)
    rw [add_comm]

private noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ShrinkBanach E) :=
  { instAddCommGroup E with
    norm x := ‖(equiv E).symm x‖
    dist x y := ‖(equiv E).symm x - (equiv E).symm y‖
    dist_self x := by simp
    dist_comm x y := by rw [norm_sub_rev]
    dist_triangle x y z := by simpa using norm_sub_le_norm_sub_add_norm_sub _ _ _
    eq_of_dist_eq_zero h := by
      have h0 : (equiv E).symm _ = (equiv E).symm _ := eq_of_norm_sub_eq_zero h
      exact (equiv E).symm.injective h0
    dist_eq x y := by
      change ‖(equiv E).symm x - (equiv E).symm y‖ =
        ‖(equiv E).symm (equiv E ((equiv E).symm (equiv E (-(equiv E).symm x)) + (equiv E).symm y))‖
      simp only [(equiv E).symm_apply_apply]
      rw [← sub_eq_neg_add, norm_sub_rev] }

private noncomputable instance instNormedSpace : NormedSpace ℝ (ShrinkBanach E) where
  smul r x := equiv E (r • (equiv E).symm x)
  one_smul x := by
    change equiv E ((1 : ℝ) • (equiv E).symm x) = x
    simp [(equiv E).apply_symm_apply]
  mul_smul r₁ r₂ x := by
    change equiv E ((r₁ * r₂) • (equiv E).symm x) =
      equiv E (r₁ • (equiv E).symm (equiv E (r₂ • (equiv E).symm x)))
    simp [(equiv E).symm_apply_apply, mul_smul]
  smul_zero r := by
    change equiv E (r • (equiv E).symm (equiv E 0)) = equiv E 0
    simp [(equiv E).symm_apply_apply]
  smul_add r x y := by
    change equiv E (r • (equiv E).symm (equiv E ((equiv E).symm x + (equiv E).symm y))) =
      equiv E ((equiv E).symm (equiv E (r • (equiv E).symm x)) +
        (equiv E).symm (equiv E (r • (equiv E).symm y)))
    simp [(equiv E).symm_apply_apply, smul_add]
  add_smul r₁ r₂ x := by
    change equiv E ((r₁ + r₂) • (equiv E).symm x) =
      equiv E ((equiv E).symm (equiv E (r₁ • (equiv E).symm x)) +
        (equiv E).symm (equiv E (r₂ • (equiv E).symm x)))
    simp [(equiv E).symm_apply_apply, add_smul]
  zero_smul x := by
    change equiv E ((0 : ℝ) • (equiv E).symm x) = equiv E 0
    simp
  norm_smul_le r x := by
    change ‖(equiv E).symm (equiv E (r • (equiv E).symm x))‖ ≤ ‖r‖ * ‖(equiv E).symm x‖
    rw [(equiv E).symm_apply_apply]
    exact norm_smul_le r ((equiv E).symm x)

private noncomputable def linearIsometryEquiv : E ≃ₗᵢ[ℝ] ShrinkBanach E where
  toFun := equiv E
  invFun := (equiv E).symm
  left_inv := (equiv E).left_inv
  right_inv := (equiv E).right_inv
  map_add' x y := by
    change equiv E (x + y) = equiv E ((equiv E).symm (equiv E x) + (equiv E).symm (equiv E y))
    simp [(equiv E).symm_apply_apply]
  map_smul' r x := by
    change equiv E (r • x) = equiv E (r • (equiv E).symm (equiv E x))
    simp [(equiv E).symm_apply_apply]
  norm_map' x := by
    change ‖(equiv E).symm (equiv E x)‖ = ‖x‖
    rw [(equiv E).symm_apply_apply]

end Instances

end ShrinkBanach

/-- **Under standard Lean axioms, universe transfer for Johnson–Szankowski**: the `Type 0`
non-universality property
implies the property in every universe `u`, since every separable metric space is `Small.{0}`. -/
theorem not_isComplementablyUniversalDualC0_real_of_zero.{u}
    (hJS : ∀ (E₀ : Type 0) [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
      [TopologicalSpace.SeparableSpace E₀], ¬ IsComplementablyUniversalDualC0 ℝ E₀)
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ¬ IsComplementablyUniversalDualC0 ℝ E := by
  intro hUniv
  have hComp : CompleteSpace E := inferInstance
  have hSmall : Small.{0} E := small_zero_of_separable_metric E
  let e : E ≃ₗᵢ[ℝ] ShrinkBanach E := ShrinkBanach.linearIsometryEquiv E
  have hCompS : CompleteSpace (ShrinkBanach E) :=
    (completeSpace_congr e.isometry.isUniformEmbedding).1 hComp
  have hSepS : TopologicalSpace.SeparableSpace (ShrinkBanach E) :=
    e.toHomeomorph.surjective.denseRange.separableSpace e.toHomeomorph.continuous
  have hUnivS : IsComplementablyUniversalDualC0 ℝ (ShrinkBanach E) :=
    (IsComplementablyUniversalDualC0.congr e.toContinuousLinearEquiv).1 hUniv
  exact hJS (ShrinkBanach E) hUnivS

/-- **Johnson–Szankowski Theorem (2009, Theorem 2.3)**: there is no separable real Banach space
in `Type 0` that is complementably universal for the family
$\mathcal{D}_0^{\mathbb{R}} = \{Y^* : Y \le C_0(\mathbb{N}, \mathbb{R}) \text{ closed}\}$.

Reference: W. B. Johnson and A. Szankowski, *Complementably universal Banach spaces, II*,
J. Funct. Anal. 257 (2009), 3395–3408, Theorem 2.3. -/
theorem johnson_szankowski_not_isComplementablyUniversalDualC0_real
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ¬ IsComplementablyUniversalDualC0 ℝ E := by
  have _hComplete : CompleteSpace E := inferInstance
  intro hUniv
  have hComp : ∀ α : JohnsonSzankowski.DavieParam,
      ∃ (J : JohnsonSzankowski.davieZ α →L[ℝ] E) (R : E →L[ℝ] JohnsonSzankowski.davieZ α),
        R.comp J = ContinuousLinearMap.id ℝ (JohnsonSzankowski.davieZ α) := fun α ↦ by
    have hIso := JohnsonSzankowski.isComplementedSubspaceIso_annihilator_of_universal
      (JohnsonSzankowski.davieG α) hUniv (JohnsonSzankowski.davieW α)
    exact ContinuousLinearMap.isComplementedSubspaceIso_iff.1 hIso
  choose J R hRJ using hComp
  refine not_exists_uncountable_trace_family_ordered (E := E)
    (Γ := JohnsonSzankowski.DavieParam) JohnsonSzankowski.davieParam_uncountable
    Subtype.val Subtype.val_injective (fun α ↦ JohnsonSzankowski.davieZ α)
    JohnsonSzankowski.d JohnsonSzankowski.d_pos 1 zero_lt_one
    JohnsonSzankowski.davieU JohnsonSzankowski.daviePhi JohnsonSzankowski.norm_daviePhi_le
    JohnsonSzankowski.davie_beta_id JohnsonSzankowski.davieTail
    JohnsonSzankowski.tendsto_davieTail JohnsonSzankowski.davie_hCauchy ?_ J R hRJ
  intro α β M₀ hβα hM₀
  have hq2 : (2 : ℝ) ≤ β.1 := by linarith [β.2.1]
  have hq4 : β.1 ≤ 4 := by linarith [β.2.2]
  have hexp_neg : 1 / α.1 - 1 / β.1 < 0 := by
    have hpos_α : 0 < α.1 := by linarith [α.2.1]
    have hpos_β : 0 < β.1 := by linarith [β.2.1]
    rw [sub_lt_zero, div_lt_div_iff₀ hpos_α hpos_β]
    linarith
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ (JohnsonSzankowski.d k : ℝ) ^ (1 / α.1 - 1 / β.1))
      Filter.atTop (nhds 0) := by
    have hd_atTop : Filter.Tendsto
        (fun k : ℕ ↦ (JohnsonSzankowski.d k : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.2 fun b ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk_le : (k : ℝ) ≤ (JohnsonSzankowski.d k : ℝ) := by
        have hnat : k ≤ 12 * 2 ^ k := by
          have hk2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
          omega
        exact_mod_cast hnat
      exact le_trans hN (le_trans (Nat.cast_le.mpr hk) hk_le)
    have hneg : 0 < -(1 / α.1 - 1 / β.1) := by linarith
    have htr : Filter.Tendsto
        (fun k : ℕ ↦ (JohnsonSzankowski.d k : ℝ) ^ (-(-(1 / α.1 - 1 / β.1))))
        Filter.atTop (nhds 0) := (tendsto_rpow_neg_atTop hneg).comp hd_atTop
    simpa [neg_neg] using htr
  have hcoef_pos : 0 < 6 * (1 : ℝ) * M₀ ^ 2 * 10 := by positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) (1 / (4 * (6 * 1 * M₀ ^ 2 * 10)))
    (by positivity)
  refine ⟨K, fun k₁ hk₁ A B hA hB ↦ ?_⟩
  have hfac := PaperLib.NormedSpace.factor_trace_bound_avg JohnsonSzankowski.d
    (fun _ ↦ β.1) hq2 hq4 (fun _ ↦ ⟨hq2, le_rfl⟩) (JohnsonSzankowski.davieZ β)
    (JohnsonSzankowski.d_pos k₁) (JohnsonSzankowski.davieU α k₁)
    (JohnsonSzankowski.daviePhi α k₁)
    (JohnsonSzankowski.norm_daviePhi_le α k₁)
    (JohnsonSzankowski.davieU_rademacher_avg_le α k₁) A B hA hB
  have hbound :
      (JohnsonSzankowski.d k₁ : ℝ) ^ (1 / α.1 - 1 / β.1) < 1 / (4 * (6 * 1 * M₀ ^ 2 * 10)) := by
    have hd := hK k₁ hk₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hd
    exact hd
  calc |(∑ j : Fin (JohnsonSzankowski.d k₁),
          JohnsonSzankowski.daviePhi α k₁ j
            ((A.comp B) (JohnsonSzankowski.davieU α k₁ j))) /
          (JohnsonSzankowski.d k₁ : ℝ)|
      ≤ 6 * 1 * M₀ ^ 2 * 10 * (JohnsonSzankowski.d k₁ : ℝ) ^ (1 / α.1 - 1 / β.1) := hfac
    _ ≤ 6 * 1 * M₀ ^ 2 * 10 * (1 / (4 * (6 * 1 * M₀ ^ 2 * 10))) := by gcongr
    _ = 1 / 4 := by field_simp [hM₀.ne']

end JohnsonSzankowskiPillar

/-! ### 3. Unconditional real, complex, and unified consequences -/

section Corollaries

/-- **Real Johnson–Szankowski Theorem (arbitrary universe `u`)**: there is no separable real
Banach space in any universe `u` that is complementably universal for the family
$\mathcal{D}_0^{\mathbb{R}} = \{Y^* : Y \le C_0(\mathbb{N}, \mathbb{R}) \text{ closed}\}$. -/
theorem not_isComplementablyUniversalDualC0_real.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ¬ IsComplementablyUniversalDualC0 ℝ E :=
  not_isComplementablyUniversalDualC0_real_of_zero
    (fun E₀ _ _ _ _ ↦ johnson_szankowski_not_isComplementablyUniversalDualC0_real E₀) E

/-- **Complex Johnson–Szankowski Theorem**: there is no separable complex Banach space in any
universe `u` that is complementably universal for the family
$\mathcal{D}_0^{\mathbb{C}} = \{X^* : X \le C_0(\mathbb{N}, \mathbb{C}) \text{ closed}\}$. -/
theorem not_isComplementablyUniversalDualC0_complex.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ¬ IsComplementablyUniversalDualC0 ℂ E :=
  fun hE ↦
    not_isComplementablyUniversalDualC0_real E
      (isComplementablyUniversalDualC0_restrictScalars_of_complex hE)

/-- **Unified Johnson–Szankowski Theorem over any `RCLike` scalar field `𝕜`**: there is no
separable `𝕜`-Banach space in any universe `u` that is complementably universal for
$\mathcal{D}_0^{\mathbb{K}}$. -/
theorem not_isComplementablyUniversalDualC0.{u}
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ¬ IsComplementablyUniversalDualC0 𝕜 E := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  exact fun hE ↦
    not_isComplementablyUniversalDualC0_real E (isComplementablyUniversalDualC0_restrictScalars hE)

/-- Existential real specialization of the Johnson–Szankowski theorem: for every separable real
Banach space `E`, there exists a closed subspace $X \le C_0(\mathbb{N}, \mathbb{R})$ whose dual
$X^*$ does not embed complementably into `E`. -/
theorem exists_closed_submodule_not_isComplementedSubspaceIso_real.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule ℝ C₀(ℕ, ℝ), IsClosed (X : Set C₀(ℕ, ℝ)) ∧
      ¬ ContinuousLinearMap.IsComplementedSubspaceIso ℝ (StrongDual ℝ X) E := by
  by_contra! h
  exact not_isComplementablyUniversalDualC0_real E (isComplementablyUniversalDualC0_iff.2 h)

/-- Existential complex specialization of the Johnson–Szankowski theorem: for every separable
complex Banach space `E`, there exists a closed subspace $X \le C_0(\mathbb{N}, \mathbb{C})$ whose
dual $X^*$ does not embed complementably into `E`. -/
theorem exists_closed_submodule_not_isComplementedSubspaceIso_complex.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule ℂ C₀(ℕ, ℂ), IsClosed (X : Set C₀(ℕ, ℂ)) ∧
      ¬ ContinuousLinearMap.IsComplementedSubspaceIso ℂ (StrongDual ℂ X) E := by
  by_contra! h
  exact not_isComplementablyUniversalDualC0_complex E (isComplementablyUniversalDualC0_iff.2 h)

/-- Unified existential specialization of the Johnson–Szankowski theorem over any `RCLike` scalar
field `𝕜`: for every separable `𝕜`-Banach space `E`, there exists a closed subspace
$X \le C_0(\mathbb{N}, \mathbb{K})$ whose dual $X^*$ does not embed complementably into `E`. -/
theorem exists_closed_submodule_not_isComplementedSubspaceIso.{u}
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule 𝕜 C₀(ℕ, 𝕜), IsClosed (X : Set C₀(ℕ, 𝕜)) ∧
      ¬ ContinuousLinearMap.IsComplementedSubspaceIso 𝕜 (StrongDual 𝕜 X) E := by
  by_contra! h
  exact not_isComplementablyUniversalDualC0 𝕜 E (isComplementablyUniversalDualC0_iff.2 h)

/-- Operator-factorization form of real Johnson–Szankowski non-universality: for every separable
real Banach space `E`, there exists a closed subspace $X \le C_0(\mathbb{N}, \mathbb{R})$ such
that $\mathrm{Id}_{X^*}$ does not factor through `E` via continuous real-linear maps. -/
theorem exists_closed_submodule_dual_not_exists_continuous_leftInverse_real.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule ℝ C₀(ℕ, ℝ), IsClosed (X : Set C₀(ℕ, ℝ)) ∧
      ¬ ∃ (J : StrongDual ℝ X →L[ℝ] E) (R : E →L[ℝ] StrongDual ℝ X),
        R.comp J = ContinuousLinearMap.id ℝ (StrongDual ℝ X) :=
  let ⟨X, hX, hNot⟩ := exists_closed_submodule_not_isComplementedSubspaceIso_real E
  ⟨X, hX, fun h ↦ hNot (ContinuousLinearMap.isComplementedSubspaceIso_iff.2 h)⟩

/-- Operator-factorization form of complex Johnson–Szankowski non-universality: for every
separable complex Banach space `E`, there exists a closed subspace
$X \le C_0(\mathbb{N}, \mathbb{C})$ such that $\mathrm{Id}_{X^*}$ does not factor through `E`
via continuous complex-linear maps. -/
theorem exists_closed_submodule_dual_not_exists_continuous_leftInverse_complex.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule ℂ C₀(ℕ, ℂ), IsClosed (X : Set C₀(ℕ, ℂ)) ∧
      ¬ ∃ (J : StrongDual ℂ X →L[ℂ] E) (R : E →L[ℂ] StrongDual ℂ X),
        R.comp J = ContinuousLinearMap.id ℂ (StrongDual ℂ X) :=
  let ⟨X, hX, hNot⟩ := exists_closed_submodule_not_isComplementedSubspaceIso_complex E
  ⟨X, hX, fun h ↦ hNot (ContinuousLinearMap.isComplementedSubspaceIso_iff.2 h)⟩

/-- Unified operator-factorization form of Johnson–Szankowski non-universality over any `RCLike`
scalar field `𝕜`: for every separable `𝕜`-Banach space `E`, there exists a closed subspace
$X \le C_0(\mathbb{N}, \mathbb{K})$ such that $\mathrm{Id}_{X^*}$ does not factor through `E`
via continuous `𝕜`-linear maps. -/
theorem exists_closed_submodule_dual_not_exists_continuous_leftInverse.{u}
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule 𝕜 C₀(ℕ, 𝕜), IsClosed (X : Set C₀(ℕ, 𝕜)) ∧
      ¬ ∃ (J : StrongDual 𝕜 X →L[𝕜] E) (R : E →L[𝕜] StrongDual 𝕜 X),
        R.comp J = ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X) :=
  let ⟨X, hX, hNot⟩ := exists_closed_submodule_not_isComplementedSubspaceIso 𝕜 E
  ⟨X, hX, fun h ↦ hNot (ContinuousLinearMap.isComplementedSubspaceIso_iff.2 h)⟩

/-- Complemented-subspace form of real Johnson–Szankowski non-universality: for every separable
real Banach space `E`, there exists a closed subspace $X \le C_0(\mathbb{N}, \mathbb{R})$ such
that `E` contains no closed complemented subspace topologically real-linearly isomorphic to
$X^*$. -/
theorem exists_closed_submodule_not_closedComplemented_real.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule ℝ C₀(ℕ, ℝ), IsClosed (X : Set C₀(ℕ, ℝ)) ∧
      ¬ ∃ (M : Submodule ℝ E), M.ClosedComplemented ∧ Nonempty (StrongDual ℝ X ≃L[ℝ] M) :=
  let ⟨X, hX, hNot⟩ := exists_closed_submodule_not_isComplementedSubspaceIso_real E
  ⟨X, hX, fun h ↦
    hNot (ContinuousLinearMap.isComplementedSubspaceIso_iff_exists_closedComplemented.2 h)⟩

/-- Complemented-subspace form of complex Johnson–Szankowski non-universality: for every
separable complex Banach space `E`, there exists a closed subspace
$X \le C_0(\mathbb{N}, \mathbb{C})$ such that `E` contains no closed complemented subspace
topologically complex-linearly isomorphic to $X^*$. -/
theorem exists_closed_submodule_not_closedComplemented_complex.{u}
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule ℂ C₀(ℕ, ℂ), IsClosed (X : Set C₀(ℕ, ℂ)) ∧
      ¬ ∃ (M : Submodule ℂ E), M.ClosedComplemented ∧ Nonempty (StrongDual ℂ X ≃L[ℂ] M) :=
  let ⟨X, hX, hNot⟩ := exists_closed_submodule_not_isComplementedSubspaceIso_complex E
  ⟨X, hX, fun h ↦
    hNot (ContinuousLinearMap.isComplementedSubspaceIso_iff_exists_closedComplemented.2 h)⟩

/-- Unified complemented-subspace form of Johnson–Szankowski non-universality over any `RCLike`
scalar field `𝕜`: for every separable `𝕜`-Banach space `E`, there exists a closed subspace
$X \le C_0(\mathbb{N}, \mathbb{K})$ such that `E` contains no closed complemented subspace
topologically `𝕜`-linearly isomorphic to $X^*$. -/
theorem exists_closed_submodule_not_closedComplemented.{u}
    (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] :
    ∃ X : Submodule 𝕜 C₀(ℕ, 𝕜), IsClosed (X : Set C₀(ℕ, 𝕜)) ∧
      ¬ ∃ (M : Submodule 𝕜 E), M.ClosedComplemented ∧ Nonempty (StrongDual 𝕜 X ≃L[𝕜] M) :=
  let ⟨X, hX, hNot⟩ := exists_closed_submodule_not_isComplementedSubspaceIso 𝕜 E
  ⟨X, hX, fun h ↦
    hNot (ContinuousLinearMap.isComplementedSubspaceIso_iff_exists_closedComplemented.2 h)⟩

end Corollaries

end NormedSpace
