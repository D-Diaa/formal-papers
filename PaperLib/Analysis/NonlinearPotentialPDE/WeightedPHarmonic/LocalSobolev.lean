/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Local Scalar and Covariant Sobolev Spaces and Weak Weighted `p`-Harmonic Functions

On an arbitrary smooth boundaryless Riemannian manifold $(M, g)$ (possibly noncompact, modeled on an
arbitrary boundaryless model with corners `I : ModelWithCorners ℝ E H`), this module develops:

1. **Local scalar Sobolev space $W^{1,p}_{\mathrm{loc}}(\Omega)$**
   (`TauCeti.Manifold.HasLocalWeakMGradientLp`): measurability, compact $L^p$ integrability, and
   the distributional integration-by-parts identity
   $\int_\Omega u\,\mathrm{div}\,X\,dV = -\int_\Omega \langle g, X\rangle\,dV$ against smooth
   compactly supported vector fields $X$ with $\mathrm{supp}(X) \subseteq \Omega$, together with
   $C^1$ consistency (`of_contMDiffOn_one`), a.e. congruence (`congr_ae`), scalar scaling
   (`smul_const`), and a.e. uniqueness (`ae_eq`).
2. **Weak weighted $p$-harmonic functions** (`TauCeti.Manifold.IsWeakWeightedPHarmonic`):
   functions $w \in W^{1,p}_{\mathrm{loc}}(\Omega)$ solving
   $\int_\Omega \lVert \nabla w\rVert^{p-2} \langle \nabla w, \nabla \varphi\rangle e^{-h}\,dV = 0$
   for all $\varphi \in C^\infty_c(\Omega)$, together with constant solutions and zero-weight
   specialization.
3. **Intrinsic local $W^{1,2}_{\mathrm{loc}}(\Omega)$ covariant derivative for vector fields**
   (`TauCeti.Manifold.HasLocalWeakCovariantDerivL2`): $L^2_{\mathrm{loc}}(\Omega)$ regularity of a
   tangent vector field $V$ and a weak covariant derivative endomorphism $T$, together with $C^1$
   consistency (`of_contMDiffOn_one`), $L^2_{\mathrm{loc}}$ dominated convergence
   (`of_tendsto_dominated`), a.e. uniqueness (`ae_eq`), scalar scaling (`smul_const`), and a.e.
   congruence (`congr_ae`).

## Main declarations

* `TauCeti.Manifold.HasLocalWeakMGradientLp`, `TauCeti.Manifold.hasLocalWeakMGradientLp_def`,
  `TauCeti.Manifold.hasLocalWeakMGradientLp_zero`,
  `TauCeti.Manifold.HasLocalWeakMGradientLp.of_contMDiffOn_one`,
  `TauCeti.Manifold.HasLocalWeakMGradientLp.congr_ae`,
  `TauCeti.Manifold.HasLocalWeakMGradientLp.smul_const`,
  `TauCeti.Manifold.HasLocalWeakMGradientLp.ae_eq`,
  `TauCeti.Manifold.exists_not_hasLocalWeakMGradientLp_euclidean`
* `TauCeti.Manifold.IsWeakWeightedPHarmonic`, `TauCeti.Manifold.isWeakWeightedPHarmonic_def`,
  `TauCeti.Manifold.isWeakWeightedPHarmonic_zero`,
  `TauCeti.Manifold.isWeakWeightedPHarmonic_const`,
  `TauCeti.Manifold.isWeakWeightedPHarmonic_zero_weight_iff`,
  `TauCeti.Manifold.IsWeakWeightedPHarmonic.congr_ae`,
  `TauCeti.Manifold.exists_not_isWeakWeightedPHarmonic_euclidean`
* `TauCeti.Manifold.HasLocalWeakCovariantDerivL2`,
  `TauCeti.Manifold.hasLocalWeakCovariantDerivL2_def`,
  `TauCeti.Manifold.hasLocalWeakCovariantDerivL2_zero`,
  `TauCeti.Manifold.HasLocalWeakCovariantDerivL2.of_contMDiffOn_one`,
  `TauCeti.Manifold.HasLocalWeakCovariantDerivL2.of_tendsto_dominated`,
  `TauCeti.Manifold.HasLocalWeakCovariantDerivL2.ae_eq`,
  `TauCeti.Manifold.HasLocalWeakCovariantDerivL2.smul_const`,
  `TauCeti.Manifold.HasLocalWeakCovariantDerivL2.congr_ae`,
  `TauCeti.Manifold.exists_not_hasLocalWeakCovariantDerivL2_euclidean`
-/

public section

noncomputable section

open Bundle FiberBundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold

namespace TauCeti.Manifold

section LocalSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instManifoldZeroAddOne_wph : IsManifold I (0 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOneAddOne_wph : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_wph : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldAddOne_wph : IsManifold I ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemOne_wph :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemZero_wph :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (∞ : ℕ∞ω))

/-- Local $W^{1,p}_{\mathrm{loc}}(\Omega)$ weak gradient predicate on a subset $\Omega \subseteq M$:
$u$ and $\lVert g\rVert$ are $\mu\llcorner\Omega$-measurable, $|u|^p$ and $\lVert g\rVert^p$ are
integrable on every compact subset $K \subseteq \Omega$, and the distributional integration-by-parts
identity $\int_\Omega u\,\mathrm{div}\,X\,dV = -\int_\Omega \langle g, X\rangle\,dV$ holds for
every smooth vector field $X$ compactly supported in $\Omega$. -/
def HasLocalWeakMGradientLp (p : ℝ) (Ω : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace I x) : Prop :=
  AEStronglyMeasurable u ((TauCeti.riemannianVolume I M).restrict Ω) ∧
    AEStronglyMeasurable (fun x ↦ ‖g x‖) ((TauCeti.riemannianVolume I M).restrict Ω) ∧
    (∀ K ⊆ Ω, IsCompact K →
      IntegrableOn (fun x ↦ |u x| ^ p) K (TauCeti.riemannianVolume I M) ∧
        IntegrableOn (fun x ↦ ‖g x‖ ^ p) K (TauCeti.riemannianVolume I M)) ∧
    ∀ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) →
      HasCompactSupport (β := E) X → tsupport (α := E) X ⊆ Ω →
      AEStronglyMeasurable (fun x ↦ inner ℝ (g x) (X x))
          ((TauCeti.riemannianVolume I M).restrict Ω) ∧
        ∫ x in Ω, u x * divergence I X x ∂TauCeti.riemannianVolume I M =
          -∫ x in Ω, inner ℝ (g x) (X x) ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `TauCeti.Manifold.HasLocalWeakMGradientLp`. -/
theorem hasLocalWeakMGradientLp_def (p : ℝ) (Ω : Set M) (u : M → ℝ)
    (g : (x : M) → TangentSpace I x) :
    HasLocalWeakMGradientLp I p Ω u g ↔
      AEStronglyMeasurable u ((TauCeti.riemannianVolume I M).restrict Ω) ∧
        AEStronglyMeasurable (fun x ↦ ‖g x‖) ((TauCeti.riemannianVolume I M).restrict Ω) ∧
        (∀ K ⊆ Ω, IsCompact K →
          IntegrableOn (fun x ↦ |u x| ^ p) K (TauCeti.riemannianVolume I M) ∧
            IntegrableOn (fun x ↦ ‖g x‖ ^ p) K (TauCeti.riemannianVolume I M)) ∧
        ∀ X : (x : M) → TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) →
          HasCompactSupport (β := E) X → tsupport (α := E) X ⊆ Ω →
          AEStronglyMeasurable (fun x ↦ inner ℝ (g x) (X x))
              ((TauCeti.riemannianVolume I M).restrict Ω) ∧
            ∫ x in Ω, u x * divergence I X x ∂TauCeti.riemannianVolume I M =
              -∫ x in Ω, inner ℝ (g x) (X x) ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- The zero function has zero local weak $W^{1,p}_{\mathrm{loc}}(\Omega)$ gradient for all
exponents $p \in \mathbb{R}$ and subsets $\Omega \subseteq M$. -/
@[simp]
theorem hasLocalWeakMGradientLp_zero (p : ℝ) (Ω : Set M) :
    HasLocalWeakMGradientLp I p Ω 0 0 := by
  refine ⟨aestronglyMeasurable_const, by simpa using aestronglyMeasurable_const,
    fun K _ hK ↦ ⟨by simpa only [Pi.zero_apply, abs_zero] using
        integrableOn_const (C := (0 : ℝ) ^ p) hK.measure_lt_top.ne,
      by simpa only [Pi.zero_apply, norm_zero] using
        integrableOn_const (C := (0 : ℝ) ^ p) hK.measure_lt_top.ne⟩,
    fun X _ _ _ ↦ ⟨by simpa using aestronglyMeasurable_const, by simp⟩⟩

variable {I}

/-- A function integrable on a compact set `K ⊆ Ω` and vanishing outside `K` is integrable on
`Ω`. -/
theorem integrableOn_of_compact_zero_off [T2Space M] {Ω K : Set M} (hΩ : IsOpen Ω)
    (hKc : IsCompact K) {f : M → ℝ} (hfK : IntegrableOn f K (TauCeti.riemannianVolume I M))
    (hzero : ∀ x ∉ K, f x = 0) :
    IntegrableOn f Ω (TauCeti.riemannianVolume I M) := by
  refine (hfK.integrable_indicator hKc.isClosed.measurableSet).integrableOn.congr_fun
    (fun x _ ↦ ?_) hΩ.measurableSet
  by_cases hx : x ∈ K
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, hzero x hx]

/-- Any function continuous on an open set `Ω` is `riemannianVolume`-integrable on every compact
subset `K ⊆ Ω`. -/
theorem integrableOn_of_continuousOn_compact [T2Space M] {f : M → ℝ}
    {Ω K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hf : ContinuousOn f Ω) :
    IntegrableOn f K (TauCeti.riemannianVolume I M) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKΩ)
  exact (integrableOn_const (C := max C 0) hK.measure_lt_top.ne).mono'
    ((hf.mono hKΩ).aestronglyMeasurable hK.measurableSet)
    ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ (hC x hx).trans (le_max_left _ _))

private lemma integrableOn_rpow_of_continuousOn [T2Space M] {p : ℝ} (hp : 0 ≤ p) {f : M → ℝ}
    {Ω K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hf : ContinuousOn f Ω) :
    IntegrableOn (fun x ↦ |f x| ^ p) K (TauCeti.riemannianVolume I M) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [Real.rpow_zero]; exact integrableOn_const hK.measure_lt_top.ne
  · exact integrableOn_of_continuousOn_compact (I := I) hK hKΩ
      (hf.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le)

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private lemma isOpen_support_section {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) : IsOpen {x | X x ≠ 0} := by
  have hnorm : Continuous (fun x ↦ ‖X x‖) :=
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp hX.continuous
  have heq : {x | X x ≠ 0} = (fun x ↦ ‖X x‖) ⁻¹' {0}ᶜ := by ext x; simp
  rw [heq]; exact isOpen_compl_iff.mpr (isClosed_singleton.preimage hnorm)

/-- Any $C^1$ function on an open subset $\Omega \subseteq M$ has `mgradient I u` as its local
weak $W^{1,p}_{\mathrm{loc}}(\Omega)$ gradient for all $p \ge 0$. -/
theorem HasLocalWeakMGradientLp.of_contMDiffOn_one [I.Boundaryless] [T2Space M]
    {p : ℝ} (hp : 0 ≤ p) {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) :
    HasLocalWeakMGradientLp I p Ω u (mgradient I u) := by
  classical
  have hgrad_cont : ContinuousOn (fun x ↦ (⟨x, mgradient I u x⟩ : TangentBundle I M)) Ω :=
    fun x hx ↦ (contMDiffAt_mgradient (I := I) (n := 0)
      (by simpa using hu.contMDiffAt (hΩ.mem_nhds hx))).continuousAt.continuousWithinAt
  have hgnorm_cont : ContinuousOn (fun x ↦ ‖mgradient I u x‖) Ω :=
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn hgrad_cont
  refine ⟨hu.continuousOn.aestronglyMeasurable hΩ.measurableSet,
    hgnorm_cont.aestronglyMeasurable hΩ.measurableSet,
    fun K hKΩ hK ↦ ⟨integrableOn_rpow_of_continuousOn hp hK hKΩ hu.continuousOn,
      by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        integrableOn_rpow_of_continuousOn hp hK hKΩ hgnorm_cont⟩,
    fun X hX hXc hXsub ↦ ⟨(hgrad_cont.inner_bundle hX.continuous.continuousOn).aestronglyMeasurable
      hΩ.measurableSet, ?_⟩⟩
  obtain ⟨ρ, hρ_cd, -, hρ_supp, hρ_one⟩ :=
    (isClosed_tsupport (α := E) X).exists_contMDiff_tsupport_subset_eq_one_iff (I := I) hΩ hXsub
  let u' : M → ℝ := fun x ↦ if x ∈ Ω then ρ x * u x else 0
  have hu'_eq_mul : ∀ x, u' x = ρ x * u x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · simp [u', hx]
    · simp [u', image_eq_zero_of_notMem_tsupport fun h ↦ hx (hρ_supp h)]
  have hu'_cd : ContMDiff I 𝓘(ℝ) 1 u' := fun x ↦ by
    by_cases hxρ : x ∈ tsupport ρ
    · exact (((hρ_cd.of_le (by simp)).contMDiffAt.mul
        (hu.contMDiffAt (hΩ.mem_nhds (hρ_supp hxρ)))).congr_of_eventuallyEq
        (Eventually.of_forall hu'_eq_mul))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hxρ] with y hy
      rw [hu'_eq_mul, image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hibp := TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right
    hu'_cd (hX.of_le (by simp)) hXc
  have hL_eq : ∫ x in Ω, u x * divergence I X x ∂TauCeti.riemannianVolume I M =
      ∫ x, u' x * divergence I X x ∂TauCeti.riemannianVolume I M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [divergence_eq_zero_of_notMem_tsupport I fun h ↦ hx (hXsub h), mul_zero]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hxX : x ∈ tsupport (α := E) X
    · simp [u', hXsub hxX, (hρ_one x).mp hxX]
    · rw [divergence_eq_zero_of_notMem_tsupport I hxX, mul_zero, mul_zero]
  have hR_eq : ∫ x in Ω, inner ℝ (mgradient I u x) (X x) ∂TauCeti.riemannianVolume I M =
      ∫ x, mvfderiv I u' x (X x) ∂TauCeti.riemannianVolume I M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) fun h ↦ hx (hXsub h)
      simp [hX0]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
    by_cases hx0 : X x = 0
    · rw [hx0, inner_zero_right, map_zero]
    · have hev : u' =ᶠ[𝓝 x] u := by
        filter_upwards [(isOpen_support_section hX).mem_nhds hx0] with y hy
        have hy_ts := subset_tsupport (α := E) X hy
        simp [u', hXsub hy_ts, (hρ_one y).mp hy_ts]
      rw [inner_mgradient, hev.mvfderiv_eq]
  rw [hL_eq, hR_eq, hibp]

/-- Congruence of `HasLocalWeakMGradientLp` under $\mu\llcorner\Omega$-a.e. equal functions and
gradient fields. -/
theorem HasLocalWeakMGradientLp.congr_ae {p : ℝ} {Ω : Set M} {u u' : M → ℝ}
    {g g' : (x : M) → TangentSpace I x} (h : HasLocalWeakMGradientLp I p Ω u g)
    (hu : u' =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] u)
    (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, g' x = g x) :
    HasLocalWeakMGradientLp I p Ω u' g' := by
  refine ⟨h.1.congr hu.symm, h.2.1.congr (hg.mono fun x hx ↦ by dsimp only; rw [hx]),
    fun K hKΩ hK ↦ ?_, fun X hX hXc hXsub ↦ ?_⟩
  · have huK := ae_restrict_of_ae_restrict_of_subset hKΩ hu
    have hgK := ae_restrict_of_ae_restrict_of_subset hKΩ hg
    exact ⟨(h.2.2.1 K hKΩ hK).1.congr (huK.mono fun x hx ↦ by dsimp only; rw [hx]),
      (h.2.2.1 K hKΩ hK).2.congr (hgK.mono fun x hx ↦ by dsimp only; rw [hx])⟩
  · have hspec := h.2.2.2 X hX hXc hXsub
    refine ⟨hspec.1.congr (hg.mono fun x hx ↦ by dsimp only; rw [hx]), ?_⟩
    have hL : ∫ x in Ω, u' x * divergence I X x ∂TauCeti.riemannianVolume I M =
        ∫ x in Ω, u x * divergence I X x ∂TauCeti.riemannianVolume I M :=
      integral_congr_ae (hu.mono fun x hx ↦ by dsimp only; rw [hx])
    have hR : ∫ x in Ω, inner ℝ (g' x) (X x) ∂TauCeti.riemannianVolume I M =
        ∫ x in Ω, inner ℝ (g x) (X x) ∂TauCeti.riemannianVolume I M :=
      integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hL, hR, hspec.2]

/-- Scalar multiplication by a constant preserves `HasLocalWeakMGradientLp`. -/
theorem HasLocalWeakMGradientLp.smul_const {p : ℝ} {Ω : Set M} {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (h : HasLocalWeakMGradientLp I p Ω u g) (c : ℝ) :
    HasLocalWeakMGradientLp I p Ω (fun x ↦ c * u x) (fun x ↦ c • g x) := by
  have hnorm_eq : (fun x ↦ ‖c • g x‖) = fun x ↦ |c| * ‖g x‖ := by
    funext x; rw [norm_smul, Real.norm_eq_abs]
  refine ⟨h.1.const_mul c, by rw [hnorm_eq]; exact h.2.1.const_mul |c|,
    fun K hKΩ hK ↦ ⟨?_, ?_⟩, fun X hX hXc hXsub ↦ ?_⟩
  · have heq : (fun x ↦ |c * u x| ^ p) = fun x ↦ |c| ^ p * |u x| ^ p := by
      funext x; rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    rw [heq]; exact (h.2.2.1 K hKΩ hK).1.const_mul (|c| ^ p)
  · have heq : (fun x ↦ ‖c • g x‖ ^ p) = fun x ↦ |c| ^ p * ‖g x‖ ^ p := by
      funext x; rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
    rw [heq]; exact (h.2.2.1 K hKΩ hK).2.const_mul (|c| ^ p)
  · have hspec := h.2.2.2 X hX hXc hXsub
    refine ⟨(hspec.1.const_mul c).congr (Eventually.of_forall fun x ↦ by
        simp [real_inner_smul_left]), ?_⟩
    have hL : ∫ x in Ω, (c * u x) * divergence I X x ∂TauCeti.riemannianVolume I M =
        c * ∫ x in Ω, u x * divergence I X x ∂TauCeti.riemannianVolume I M := by
      simp_rw [mul_assoc]; exact integral_const_mul c _
    have hR : ∫ x in Ω, inner ℝ (c • g x) (X x) ∂TauCeti.riemannianVolume I M =
        c * ∫ x in Ω, inner ℝ (g x) (X x) ∂TauCeti.riemannianVolume I M := by
      simp_rw [real_inner_smul_left]; exact integral_const_mul c _
    rw [hL, hR, hspec.2, mul_neg]

/-- Elementary $L^p$ domination bound `t ≤ 1 + t ^ p` for `1 ≤ p` and `0 ≤ t`. -/
theorem norm_le_one_add_rpow {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    t ≤ 1 + t ^ p := by
  rcases le_or_gt t 1 with hle | hgt
  · linarith [Real.rpow_nonneg ht p]
  · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ p := Real.rpow_le_rpow_of_exponent_le hgt.le hp
      _ ≤ 1 + t ^ p := le_add_of_nonneg_left zero_le_one

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- Every open cover of an arbitrary set `Ω` in a second-countable manifold admits a countable
subcover indexed by points of `Ω`. -/
theorem countable_open_cover_of_sigmaCompact (I : ModelWithCorners ℝ E H)
    {Ω : Set M} {W : M → Set M} (hWopen : ∀ x ∈ Ω, IsOpen (W x)) (hxW : ∀ x ∈ Ω, x ∈ W x) :
    ∃ t : Set M, t.Countable ∧ t ⊆ Ω ∧ Ω ⊆ ⋃ x ∈ t, W x := by
  let _ := I.secondCountableTopology
  let _ := ChartedSpace.secondCountable_of_sigmaCompact H M
  let _ : TopologicalSpace ↥Ω := instTopologicalSpaceSubtype
  have _ : LindelofSpace ↥Ω := inferInstance
  obtain ⟨s, hsc, hcov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : ↥Ω ↦ Subtype.val ⁻¹' W x.1) fun x ↦
      ((hWopen x.1 x.2).preimage continuous_subtype_val).mem_nhds (hxW x.1 x.2)
  refine ⟨Subtype.val '' s, hsc.image Subtype.val, by rintro _ ⟨x, -, rfl⟩; exact x.2,
    fun y hy ↦ ?_⟩
  have hy' : (⟨y, hy⟩ : ↥Ω) ∈ ⋃ x ∈ s, (Subtype.val ⁻¹' W x.1 : Set ↥Ω) := by rw [hcov]; trivial
  obtain ⟨x, hxs, hxy⟩ := Set.mem_iUnion₂.mp hy'
  exact Set.mem_iUnion₂.mpr ⟨x.1, Set.mem_image_of_mem Subtype.val hxs, hxy⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- Given a compact subset `K` of an open set `Ω`, there exists a smooth cutoff function `χ`
compactly supported in `Ω` with `χ = 1` on `K`. -/
theorem exists_compact_cutoff_of_compact_subset_open [T2Space M]
    {Ω K : Set M} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ y ∈ K, χ y = 1 := by
  classical
  let _ := I.locallyCompactSpace
  let _ := ChartedSpace.locallyCompactSpace H M
  have hpt : ∀ x : M, ∃ Kx : Set M, IsCompact Kx ∧ (x ∈ Ω → x ∈ interior Kx ∧ Kx ⊆ Ω) :=
    fun x ↦ if hx : x ∈ Ω then
      let ⟨Kx, hKc, hxint, hKsub⟩ := exists_compact_subset hΩ hx
      ⟨Kx, hKc, fun _ ↦ ⟨hxint, hKsub⟩⟩
    else ⟨∅, isCompact_empty, fun h ↦ (hx h).elim⟩
  choose Kx hKxc hKx_spec using hpt
  obtain ⟨I₀, hI₀K, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ interior (Kx x)) fun x hx ↦
    interior_mem_nhds.mpr (mem_interior_iff_mem_nhds.mp (hKx_spec x (hKΩ hx)).1)
  let K' : Set M := ⋃ x ∈ I₀, Kx x
  have hK'c : IsCompact K' := I₀.isCompact_biUnion fun x _ ↦ hKxc x
  have hK'Ω : K' ⊆ Ω := Set.iUnion₂_subset fun x hx ↦ (hKx_spec x (hKΩ (hI₀K x hx))).2
  have hKint : K ⊆ interior K' := hcov.trans <| Set.iUnion₂_subset fun x hx ↦
    interior_mono (Set.subset_biUnion_of_mem hx)
  obtain ⟨χ, hχcd, -, hχsupp, hχone⟩ :=
    hK.isClosed.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) isOpen_interior hKint
  exact ⟨χ, hχcd, HasCompactSupport.of_support_subset_isCompact hK'c
    ((subset_tsupport χ).trans (hχsupp.trans interior_subset)),
    hχsupp.trans (interior_subset.trans hK'Ω), fun y hy ↦ (hχone y).mp hy⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] in
/-- Any point `x ∈ Ω` in an open set admits a compact neighborhood `K ⊆ Ω` together with a smooth
cutoff `χ` compactly supported in `Ω` and equal to `1` on `K`. -/
theorem exists_compact_nhds_cutoff [T2Space M]
    {Ω : Set M} (hΩ : IsOpen Ω) {x : M} (hx : x ∈ Ω) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ Ω ∧
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
        ∀ y ∈ K, χ y = 1 := by
  let _ := I.locallyCompactSpace
  let _ := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hKc, hxint, hKΩ⟩ := exists_compact_subset hΩ hx
  obtain ⟨χ, hχcd, hχc, hχsupp, hχone⟩ :=
    exists_compact_cutoff_of_compact_subset_open (I := I) hΩ hKc hKΩ
  exact ⟨K, hKc, mem_interior_iff_mem_nhds.mp hxint, hKΩ, χ, hχcd, hχc, hχsupp, hχone⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Every open set `Ω ⊆ M` is covered by countably many open sets `W x ⊆ Ω`, each equipped with a
globally smooth compactly supported family of tangent vector fields `O x i` (`tsupport ⊆ Ω`) that
form an orthonormal basis of `TangentSpace I y` at every `y ∈ W x`. -/
theorem exists_countable_smooth_orthonormal_cover [T2Space M]
    {Ω : Set M} (hΩ : IsOpen Ω) :
    ∃ (t : Set M) (W : M → Set M)
      (O : M → Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y),
      t.Countable ∧ Ω = ⋃ x ∈ t, W x ∧
      (∀ x ∈ t, IsOpen (W x) ∧ W x ⊆ Ω ∧
        (∀ i, ContMDiff I I.tangent ∞ (T% (O x i)) ∧
          HasCompactSupport (β := E) (O x i) ∧ tsupport (α := E) (O x i) ⊆ Ω) ∧
        ∀ y ∈ W x, ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y),
          ∀ i, b i = O x i y) := by
  let _ := I.locallyCompactSpace
  let _ := ChartedSpace.locallyCompactSpace H M
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hpt : ∀ x : M, ∃ (Wx : Set M) (Ox : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y),
      IsOpen Wx ∧ (x ∈ Ω → x ∈ Wx ∧ Wx ⊆ Ω ∧
        (∀ i, ContMDiff I I.tangent ∞ (T% (Ox i)) ∧
          HasCompactSupport (β := E) (Ox i) ∧ tsupport (α := E) (Ox i) ⊆ Ω) ∧
        ∀ y ∈ Wx, ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y),
          ∀ i, b i = Ox i y) := fun x ↦ by
    by_cases hx : x ∈ Ω
    · obtain ⟨U, hUo, hxU, u, hu_fr, hu_or⟩ :=
        TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := (∞ : ℕ∞ω))
          (F := E) (V := fun y : M ↦ TangentSpace I y) x
      obtain ⟨K, hKc, hxK, hKsub⟩ := exists_compact_subset (hΩ.inter hUo) ⟨hx, hxU⟩
      obtain ⟨χ, hχcd, hχc, hχsupp, hχone⟩ :=
        exists_compact_cutoff_of_compact_subset_open (I := I) (hΩ.inter hUo) hKc hKsub
      let Ox : Fin (Module.finrank ℝ E) → (y : M) → TangentSpace I y :=
        fun i y ↦ χ y • u i y
      refine ⟨interior K, Ox, isOpen_interior, fun _ ↦ ⟨hxK,
        interior_subset.trans (hKsub.trans inter_subset_left), fun i ↦ ?_, fun y hy ↦ ?_⟩⟩
      · refine ⟨hχcd.contMDiffOn.smul_section_of_tsupport (hΩ.inter hUo) hχsupp
          ((hu_fr.contMDiffOn i).mono inter_subset_right),
          hχc.of_isClosed_subset (isClosed_tsupport (α := E) (Ox i))
            (tsupport_smul_subset_left _ _),
          (tsupport_smul_subset_left _ _).trans (hχsupp.trans inter_subset_left)⟩
      · have hyU : y ∈ U := (hKsub (interior_subset hy)).2
        let b_lin : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
          Module.Basis.mk (hu_fr.linearIndependent hyU) (hu_fr.generating hyU)
        refine ⟨b_lin.toOrthonormalBasis (by simpa [b_lin] using hu_or y hyU), fun i ↦ ?_⟩
        simp [b_lin, Ox, hχone y (interior_subset hy)]
    · exact ⟨∅, fun _ _ ↦ 0, isOpen_empty, fun h ↦ (hx h).elim⟩
  choose W O hWopen hWspec using hpt
  obtain ⟨t, htc, htΩ, hcov⟩ := countable_open_cover_of_sigmaCompact I
    (fun x _ ↦ hWopen x) (fun x hx ↦ (hWspec x hx).1)
  exact ⟨t, W, O, htc, Subset.antisymm hcov
    (Set.iUnion₂_subset fun x hx ↦ (hWspec x (htΩ hx)).2.1),
    fun x hx ↦ ⟨hWopen x, (hWspec x (htΩ hx)).2.1, (hWspec x (htΩ hx)).2.2.1,
      (hWspec x (htΩ hx)).2.2.2⟩⟩

private lemma integrableOn_inner_compact_of_hasLocalWeakMGradientLp [T2Space M]
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ}
    {g : (x : M) → TangentSpace I x} (hg : HasLocalWeakMGradientLp I p Ω u g)
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    {K : Set M} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    IntegrableOn (fun y ↦ inner ℝ (g y) (X y)) K (TauCeti.riemannianVolume I M) := by
  obtain ⟨χ, hχcd, hχc, hχsupp, hχone⟩ :=
    exists_compact_cutoff_of_compact_subset_open (I := I) hΩ hKc hKΩ
  let χX : (y : M) → TangentSpace I y := fun y ↦ χ y • X y
  have hχX_c : HasCompactSupport (β := E) χX :=
    hχc.of_isClosed_subset (isClosed_tsupport (α := E) χX) (tsupport_smul_subset_left _ _)
  have hsm : AEStronglyMeasurable (fun y ↦ inner ℝ (g y) (X y))
      ((TauCeti.riemannianVolume I M).restrict K) :=
    (((hg.2.2.2 χX (hχcd.smul_section hX) hχX_c
      ((tsupport_smul_subset_left _ _).trans hχsupp)).1).mono_measure
      (Measure.restrict_mono hKΩ le_rfl)).congr
      ((ae_restrict_mem hKc.measurableSet).mono fun y hy ↦ by
        dsimp only [χX]; rw [hχone y hy, one_smul])
  have hX_norm : Continuous (fun y : M ↦ ‖X y‖) :=
    (TauCeti.continuous_norm_bundle E (fun y : M ↦ TangentSpace I y)).comp hX.continuous
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hX_norm.continuousOn
  have hbd : IntegrableOn (fun y ↦ (1 + ‖g y‖ ^ p) * max C 0) K
      (TauCeti.riemannianVolume I M) :=
    ((integrableOn_const (C := (1 : ℝ)) hKc.measure_lt_top.ne).add
      (hg.2.2.1 K hKΩ hKc).2).mul_const (max C 0)
  refine hbd.mono' hsm ((ae_restrict_mem hKc.measurableSet).mono fun y hy ↦ ?_)
  rw [Real.norm_eq_abs]
  have hXle : ‖X y‖ ≤ max C 0 := by
    have := hC y hy; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  exact (abs_real_inner_le_norm (g y) (X y)).trans
    (mul_le_mul (norm_le_one_add_rpow hp (norm_nonneg _)) hXle (norm_nonneg _)
      (by linarith [Real.rpow_nonneg (norm_nonneg (g y)) p]))

/-- Almost-everywhere uniqueness of local weak $W^{1,p}_{\mathrm{loc}}(\Omega)$ gradients on any
open subset $\Omega \subseteq M$ for $1 \le p$. -/
theorem HasLocalWeakMGradientLp.ae_eq [T2Space M]
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ}
    {g₁ g₂ : (x : M) → TangentSpace I x}
    (h₁ : HasLocalWeakMGradientLp I p Ω u g₁)
    (h₂ : HasLocalWeakMGradientLp I p Ω u g₂) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, g₁ x = g₂ x := by
  let μ := TauCeti.riemannianVolume I M
  have hzero_field : ∀ (X : (x : M) → TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      ∀ᵐ x ∂μ.restrict Ω, inner ℝ (g₁ x) (X x) = inner ℝ (g₂ x) (X x) := fun X hX ↦ by
    let f : M → ℝ := fun x ↦ inner ℝ (g₁ x) (X x) - inner ℝ (g₂ x) (X x)
    have hloc : LocallyIntegrableOn f Ω μ := fun x hx ↦ by
      obtain ⟨K, hKc, hKnhds, hKΩ, -⟩ := exists_compact_nhds_cutoff (I := I) hΩ hx
      exact ⟨K, nhdsWithin_le_nhds hKnhds,
        (integrableOn_inner_compact_of_hasLocalWeakMGradientLp hp hΩ h₁ hX hKc hKΩ).sub
          (integrableOn_inner_compact_of_hasLocalWeakMGradientLp hp hΩ h₂ hX hKc hKΩ)⟩
    have hae0 : ∀ᵐ x ∂μ, x ∈ Ω → f x = 0 :=
      hΩ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hloc fun φ hφ hφc hφsub ↦ by
        let φX : (x : M) → TangentSpace I x := fun x ↦ φ x • X x
        have hφX_cd : ContMDiff I I.tangent ∞ (T% φX) := hφ.smul_section hX
        have hφX_c : HasCompactSupport (β := E) φX :=
          hφc.of_isClosed_subset (isClosed_tsupport (α := E) φX) (tsupport_smul_subset_left _ _)
        have hφX_sub : tsupport (α := E) φX ⊆ Ω := (tsupport_smul_subset_left _ _).trans hφsub
        have h_eq : ∫ x in Ω, inner ℝ (g₁ x) (φX x) ∂μ =
            ∫ x in Ω, inner ℝ (g₂ x) (φX x) ∂μ := by
          linarith [(h₁.2.2.2 φX hφX_cd hφX_c hφX_sub).2, (h₂.2.2.2 φX hφX_cd hφX_c hφX_sub).2]
        have h_ind : ∀ g' : (x : M) → TangentSpace I x, HasLocalWeakMGradientLp I p Ω u g' →
            IntegrableOn (fun x ↦ inner ℝ (g' x) (φX x)) Ω μ := fun g' hg' ↦
          integrableOn_of_compact_zero_off hΩ hφc
            (integrableOn_inner_compact_of_hasLocalWeakMGradientLp hp hΩ hg' hφX_cd hφc hφsub)
            fun x hx ↦ by simp [φX, image_eq_zero_of_notMem_tsupport hx]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsub h), zero_smul]) |>.symm,
          show ∫ x in Ω, φ x • f x ∂μ =
            ∫ x in Ω, inner ℝ (g₁ x) (φX x) ∂μ - ∫ x in Ω, inner ℝ (g₂ x) (φX x) ∂μ by
              rw [← integral_sub (h_ind g₁ h₁) (h_ind g₂ h₂)]
              exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
                dsimp only [f, φX, smul_eq_mul]
                rw [real_inner_smul_right, real_inner_smul_right, mul_sub],
          h_eq, sub_self]
    rw [ae_restrict_iff' hΩ.measurableSet]
    exact hae0.mono fun x hx hΩx ↦ sub_eq_zero.mp (hx hΩx)
  obtain ⟨t, W, O, htc, hcov, hW⟩ := exists_countable_smooth_orthonormal_cover (I := I) hΩ
  have hall_ae : ∀ᵐ y ∂μ.restrict Ω, ∀ x ∈ t, ∀ i,
      inner ℝ (g₁ y) (O x i y) = inner ℝ (g₂ y) (O x i y) :=
    (ae_ball_iff htc).mpr fun x hx ↦ ae_all_iff.mpr fun i ↦
      hzero_field (O x i) ((hW x hx).2.2.1 i).1
  filter_upwards [hall_ae, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
  obtain ⟨x, hxt, hyW⟩ := Set.mem_iUnion₂.mp (hcov.subset hyΩ)
  obtain ⟨b, hb⟩ := (hW x hxt).2.2.2 y hyW
  refine InnerProductSpace.ext_inner_right_basis b.toBasis fun i ↦ ?_
  simpa only [OrthonormalBasis.coe_toBasis, hb i] using hy x hxt i

section WeakWeightedPHarmonic

variable (I)

/-- A function $w : M \to \mathbb{R}$ is a **weak weighted $p$-harmonic function** on
$\Omega \subseteq M$ with weight $e^{-h}$ if $w$ admits a local weak
$W^{1,p}_{\mathrm{loc}}(\Omega)$ gradient $g$ satisfying
$\int_\Omega \lVert g\rVert^{p-2} \langle g, \nabla\varphi\rangle e^{-h}\,dV = 0$
for every smooth $\varphi : M \to \mathbb{R}$ compactly supported in $\Omega$. -/
def IsWeakWeightedPHarmonic (h : M → ℝ) (p : ℝ) (Ω : Set M) (w : M → ℝ) : Prop :=
  ∃ g : (x : M) → TangentSpace I x, HasLocalWeakMGradientLp I p Ω w g ∧
    ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, ‖g x‖ ^ (p - 2) * inner ℝ (g x) (mgradient I φ x) * Real.exp (-h x)
        ∂TauCeti.riemannianVolume I M = 0

/-- Definitional unfolding of `TauCeti.Manifold.IsWeakWeightedPHarmonic`. -/
theorem isWeakWeightedPHarmonic_def (h : M → ℝ) (p : ℝ) (Ω : Set M) (w : M → ℝ) :
    IsWeakWeightedPHarmonic I h p Ω w ↔
      ∃ g : (x : M) → TangentSpace I x, HasLocalWeakMGradientLp I p Ω w g ∧
        ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ x in Ω, ‖g x‖ ^ (p - 2) * inner ℝ (g x) (mgradient I φ x) * Real.exp (-h x)
            ∂TauCeti.riemannianVolume I M = 0 :=
  Iff.rfl

/-- The zero function is weak weighted $p$-harmonic for every potential $h$, exponent $p$, and
subset $\Omega \subseteq M$. -/
@[simp]
theorem isWeakWeightedPHarmonic_zero (h : M → ℝ) (p : ℝ) (Ω : Set M) :
    IsWeakWeightedPHarmonic I h p Ω 0 :=
  ⟨0, hasLocalWeakMGradientLp_zero I p Ω, fun _ _ _ _ ↦ by simp⟩

/-- Every constant function is weak weighted $p$-harmonic for every weight potential $h$, exponent
$p \ge 0$, and open set $\Omega \subseteq M$. -/
theorem isWeakWeightedPHarmonic_const [I.Boundaryless] [T2Space M]
    (h : M → ℝ) {p : ℝ} (hp : 0 ≤ p) {Ω : Set M} (hΩ : IsOpen Ω) (c : ℝ) :
    IsWeakWeightedPHarmonic I h p Ω (fun _ ↦ c) := by
  refine ⟨0, ?_, fun _ _ _ _ ↦ by simp⟩
  simpa only [mgradient_const] using
    HasLocalWeakMGradientLp.of_contMDiffOn_one (I := I) hp hΩ (contMDiffOn_const (c := c))

/-- For the zero potential $h \equiv 0$, `IsWeakWeightedPHarmonic` reduces to the unweighted weak
$p$-harmonic equation $\int_\Omega \lVert g\rVert^{p-2} \langle g, \nabla\varphi\rangle\,dV = 0$. -/
theorem isWeakWeightedPHarmonic_zero_weight_iff (p : ℝ) (Ω : Set M) (w : M → ℝ) :
    IsWeakWeightedPHarmonic I (fun _ ↦ 0) p Ω w ↔
      ∃ g : (x : M) → TangentSpace I x, HasLocalWeakMGradientLp I p Ω w g ∧
        ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ x in Ω, ‖g x‖ ^ (p - 2) * inner ℝ (g x) (mgradient I φ x)
            ∂TauCeti.riemannianVolume I M = 0 := by
  simp [IsWeakWeightedPHarmonic]

/-- Congruence of `IsWeakWeightedPHarmonic` under $\mu\llcorner\Omega$-a.e. equal functions. -/
theorem IsWeakWeightedPHarmonic.congr_ae
    {h : M → ℝ} {p : ℝ} {Ω : Set M} {w w' : M → ℝ}
    (hw : IsWeakWeightedPHarmonic I h p Ω w)
    (hww' : w' =ᵐ[(TauCeti.riemannianVolume I M).restrict Ω] w) :
    IsWeakWeightedPHarmonic I h p Ω w' :=
  let ⟨g, hg, heq⟩ := hw
  ⟨g, hg.congr_ae hww' EventuallyEq.rfl, heq⟩

/-- Intrinsic local $W^{1,2}_{\mathrm{loc}}(\Omega)$ covariant derivative predicate for a tangent
vector field $V$ on $\Omega \subseteq M$: $\lVert V\rVert$ and the fiberwise Hilbert--Schmidt
squared norm of $T$ are $\mu\llcorner\Omega$-measurable and locally integrable on compact subsets of
$\Omega$, and $\int_\Omega \langle T(X), Y\rangle\,dV =
-\int_\Omega (\langle V, \nabla_X Y\rangle + \langle V, Y\rangle\,\mathrm{div}\,X)\,dV$ for all
smooth vector fields $X, Y$ with $X$ compactly supported in $\Omega$. -/
def HasLocalWeakCovariantDerivL2 (Ω : Set M) (V : (x : M) → TangentSpace I x)
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) : Prop :=
  AEStronglyMeasurable (fun x ↦ ‖V x‖) ((TauCeti.riemannianVolume I M).restrict Ω) ∧
    AEStronglyMeasurable
      (fun x ↦ let b := stdOrthonormalBasis ℝ (TangentSpace I x);
        ∑ i, ∑ j, inner ℝ (T x (b i)) (b j) ^ 2)
      ((TauCeti.riemannianVolume I M).restrict Ω) ∧
    (∀ K ⊆ Ω, IsCompact K →
      IntegrableOn (fun x ↦ ‖V x‖ ^ 2) K (TauCeti.riemannianVolume I M) ∧
        IntegrableOn
          (fun x ↦ let b := stdOrthonormalBasis ℝ (TangentSpace I x);
            ∑ i, ∑ j, inner ℝ (T x (b i)) (b j) ^ 2)
          K (TauCeti.riemannianVolume I M)) ∧
    ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      HasCompactSupport (β := E) X → tsupport (α := E) X ⊆ Ω →
      AEStronglyMeasurable (fun x ↦ inner ℝ (V x) (Y x))
          ((TauCeti.riemannianVolume I M).restrict Ω) ∧
        AEStronglyMeasurable (fun x ↦ inner ℝ (T x (X x)) (Y x))
          ((TauCeti.riemannianVolume I M).restrict Ω) ∧
        ∫ x in Ω, inner ℝ (T x (X x)) (Y x) ∂TauCeti.riemannianVolume I M =
          -∫ x in Ω, (inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
            inner ℝ (V x) (Y x) * divergence I X x) ∂TauCeti.riemannianVolume I M

/-- Definitional unfolding of `TauCeti.Manifold.HasLocalWeakCovariantDerivL2`. -/
theorem hasLocalWeakCovariantDerivL2_def (Ω : Set M) (V : (x : M) → TangentSpace I x)
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    HasLocalWeakCovariantDerivL2 I Ω V T ↔
      AEStronglyMeasurable (fun x ↦ ‖V x‖) ((TauCeti.riemannianVolume I M).restrict Ω) ∧
        AEStronglyMeasurable
          (fun x ↦ let b := stdOrthonormalBasis ℝ (TangentSpace I x);
            ∑ i, ∑ j, inner ℝ (T x (b i)) (b j) ^ 2)
          ((TauCeti.riemannianVolume I M).restrict Ω) ∧
        (∀ K ⊆ Ω, IsCompact K →
          IntegrableOn (fun x ↦ ‖V x‖ ^ 2) K (TauCeti.riemannianVolume I M) ∧
            IntegrableOn
              (fun x ↦ let b := stdOrthonormalBasis ℝ (TangentSpace I x);
                ∑ i, ∑ j, inner ℝ (T x (b i)) (b j) ^ 2)
              K (TauCeti.riemannianVolume I M)) ∧
        ∀ X Y : (x : M) → TangentSpace I x,
          ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
          HasCompactSupport (β := E) X → tsupport (α := E) X ⊆ Ω →
          AEStronglyMeasurable (fun x ↦ inner ℝ (V x) (Y x))
              ((TauCeti.riemannianVolume I M).restrict Ω) ∧
            AEStronglyMeasurable (fun x ↦ inner ℝ (T x (X x)) (Y x))
              ((TauCeti.riemannianVolume I M).restrict Ω) ∧
            ∫ x in Ω, inner ℝ (T x (X x)) (Y x) ∂TauCeti.riemannianVolume I M =
              -∫ x in Ω, (inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
                inner ℝ (V x) (Y x) * divergence I X x) ∂TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- The zero vector field has zero local weak $W^{1,2}_{\mathrm{loc}}(\Omega)$ covariant derivative
on every subset $\Omega \subseteq M$. -/
@[simp]
theorem hasLocalWeakCovariantDerivL2_zero (Ω : Set M) :
    HasLocalWeakCovariantDerivL2 I Ω 0 0 := by
  refine ⟨by simpa using aestronglyMeasurable_const,
    by simpa using aestronglyMeasurable_const,
    fun K _ hK ↦ ⟨by simp, by simp⟩,
    fun X Y _ _ _ _ ↦ ⟨by simpa using aestronglyMeasurable_const,
      by simpa using aestronglyMeasurable_const, by simp⟩⟩

end WeakWeightedPHarmonic

section HilbertSchmidtHelpers

omit [FiniteDimensional ℝ E] [TopologicalSpace H] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private def hsNormSq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) : ℝ :=
  let b := stdOrthonormalBasis ℝ F
  ∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2

private lemma hsNormSq_nonneg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) : 0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hsNormSq_eq_sum_orthonormalBasis {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]
    (b' : OrthonormalBasis ι ℝ F) (A : F →ₗ[ℝ] F) :
    hsNormSq A = ∑ i, ∑ j, inner ℝ (A (b' i)) (b' j) ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  calc hsNormSq A
      = ∑ i, ‖A (b i)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ b.sum_sq_inner_left (A (b i))
    _ = ∑ i, ∑ j, inner ℝ (A (b i)) (b' j) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (b'.sum_sq_inner_left (A (b i))).symm
    _ = ∑ j, ∑ i, inner ℝ (LinearMap.adjoint A (b' j)) (b i) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [LinearMap.adjoint_inner_left, real_inner_comm]
    _ = ∑ j, ‖LinearMap.adjoint A (b' j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ b.sum_sq_inner_left _
    _ = ∑ j, ∑ i, inner ℝ (LinearMap.adjoint A (b' j)) (b' i) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (b'.sum_sq_inner_left _).symm
    _ = ∑ i, ∑ j, inner ℝ (A (b' i)) (b' j) ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [LinearMap.adjoint_inner_left, real_inner_comm]

private lemma norm_apply_sq_le_hsNormSq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : F →ₗ[ℝ] F) (v : F) :
    ‖A v‖ ^ 2 ≤ hsNormSq A * ‖v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ F
  rw [← b.sum_sq_inner_left (A v)]
  calc ∑ j, inner ℝ (A v) (b j) ^ 2
      ≤ ∑ j, (∑ i, inner ℝ (A (b i)) (b j) ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hnorm : ‖LinearMap.adjoint A (b j)‖ ^ 2 = ∑ i, inner ℝ (A (b i)) (b j) ^ 2 := by
          rw [← b.sum_sq_inner_left (LinearMap.adjoint A (b j))]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.adjoint_inner_left, real_inner_comm]
        rw [← LinearMap.adjoint_inner_right, ← hnorm, mul_comm, ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
          (mul_pow _ _ 2)
    _ = (∑ j, ∑ i, inner ℝ (A (b i)) (b j) ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = hsNormSq A * ‖v‖ ^ 2 := by rw [hsNormSq, Finset.sum_comm]

end HilbertSchmidtHelpers

/-- Any $C^1$ tangent vector field on an open subset $\Omega \subseteq M$ has its Levi-Civita
covariant derivative as its local weak $W^{1,2}_{\mathrm{loc}}(\Omega)$ covariant derivative. -/
theorem HasLocalWeakCovariantDerivL2.of_contMDiffOn_one [I.Boundaryless] [T2Space M]
    {Ω : Set M} (hΩ : IsOpen Ω) {V : (x : M) → TangentSpace I x}
    (hV : ContMDiffOn I I.tangent 1 (T% V) Ω) :
    HasLocalWeakCovariantDerivL2 I Ω V
      (fun x ↦ ((CovariantDerivative.leviCivitaConnection I M) V x).toLinearMap) := by
  classical
  let T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    fun x ↦ ((CovariantDerivative.leviCivitaConnection I M) V x).toLinearMap
  have hV_norm : ContinuousOn (fun x ↦ ‖V x‖) Ω :=
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp_continuousOn
      hV.continuousOn
  have hT_cd : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
        ((CovariantDerivative.leviCivitaConnection I M) V y)) Ω :=
    CovariantDerivative.contMDiffOn_leviCivitaConnection (I := I) (M := M)
      (n := 0) (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω)) hΩ (by simp) (by simp) (by simpa using hV)
  have hhs_cont : ContinuousOn (fun x ↦ hsNormSq (T x)) Ω := by
    intro x₀ hx₀
    let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    obtain ⟨U, hUo, hx₀U, u, hu_frame, hu_ortho⟩ :=
      TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := (1 : ℕ∞ω))
        (F := E) (V := fun x : M ↦ TangentSpace I x) x₀
    have hsum_cont : ContinuousOn
        (fun x ↦ ∑ i, ∑ j,
          inner ℝ (((CovariantDerivative.leviCivitaConnection I M) V x) (u i x)) (u j x) ^ 2)
        (Ω ∩ U) :=
      continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (((hT_cd.continuousOn.mono inter_subset_left).clm_bundle_apply
          (((hu_frame.contMDiffOn i).continuousOn).mono inter_subset_right)).inner_bundle
          (((hu_frame.contMDiffOn j).continuousOn).mono inter_subset_right)).pow 2
    have heq : EqOn (fun x ↦ hsNormSq (T x))
        (fun x ↦ ∑ i, ∑ j,
          inner ℝ (((CovariantDerivative.leviCivitaConnection I M) V x) (u i x)) (u j x) ^ 2)
        (Ω ∩ U) := fun x hx ↦ by
      let b_lin : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
        Module.Basis.mk (hu_frame.linearIndependent hx.2) (hu_frame.generating hx.2)
      let b' := b_lin.toOrthonormalBasis (by simpa [b_lin] using hu_ortho x hx.2)
      simpa [T, b', b_lin] using hsNormSq_eq_sum_orthonormalBasis b' (T x)
    exact ((hsum_cont.congr heq).continuousAt ((hΩ.inter hUo).mem_nhds ⟨hx₀, hx₀U⟩))
      |>.continuousWithinAt
  refine ⟨hV_norm.aestronglyMeasurable hΩ.measurableSet,
    hhs_cont.aestronglyMeasurable hΩ.measurableSet,
    fun K hKΩ hK ↦ ⟨integrableOn_of_continuousOn_compact (I := I) hK hKΩ (hV_norm.pow 2),
      integrableOn_of_continuousOn_compact (I := I) hK hKΩ hhs_cont⟩,
    fun X Y hX hY hXc hXsub ↦ ?_⟩
  have hVY_cont : ContinuousOn (fun x ↦ inner ℝ (V x) (Y x)) Ω :=
    hV.continuousOn.inner_bundle hY.continuous.continuousOn
  have hTXY_cont : ContinuousOn (fun x ↦ inner ℝ (T x (X x)) (Y x)) Ω :=
    (hT_cd.continuousOn.clm_bundle_apply hX.continuous.continuousOn).inner_bundle
      hY.continuous.continuousOn
  refine ⟨hVY_cont.aestronglyMeasurable hΩ.measurableSet,
    hTXY_cont.aestronglyMeasurable hΩ.measurableSet, ?_⟩
  obtain ⟨ρ, hρ_cd, -, hρ_supp, hρ_one⟩ :=
    (isClosed_tsupport (α := E) X).exists_contMDiff_tsupport_subset_eq_one_iff (I := I) hΩ hXsub
  have hρV : ContMDiff I I.tangent 1 (T% ((ρ : M → ℝ) • V)) :=
    (hρ_cd.of_le (by simp)).contMDiffOn.smul_section_of_tsupport hΩ hρ_supp hV
  have hX1 : ContMDiff I I.tangent 1 (T% X) := hX.of_le (by simp)
  have hY1 : ContMDiff I I.tangent 1 (T% Y) := hY.of_le (by simp)
  have hf_cd : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ inner ℝ (ρ x • V x) (Y x)) :=
    ContMDiff.inner_bundle (IB := I) (n := 1) (F := E) (E := fun x : M ↦ TangentSpace I x) hρV hY1
  let W : (x : M) → TangentSpace I x := (fun z ↦ inner ℝ (ρ z • V z) (Y z)) • X
  have hdiv0 : ∫ x, divergence I W x ∂TauCeti.riemannianVolume I M = 0 :=
    TauCeti.Manifold.integral_divergence_eq_zero (hf_cd.smul_section hX1)
      (hXc.of_isClosed_subset (isClosed_tsupport (α := E) W)
        (tsupport_smul_subset_right (fun x ↦ inner ℝ (ρ x • V x) (Y x)) X))
  have hdiv_pt : ∀ x, divergence I W x =
      inner ℝ (T x (X x)) (Y x) +
        (inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
          inner ℝ (V x) (Y x) * divergence I X x) := fun x ↦ by
    rw [divergence_smul_function I (fun z ↦ inner ℝ (ρ z • V z) (Y z)) X x
      ((hf_cd x).mdifferentiableAt one_ne_zero) ((hX1 x).mdifferentiableAt one_ne_zero)]
    by_cases hx0 : X x = 0
    · by_cases hxts : x ∈ tsupport (α := E) X
      · rw [(hρ_one x).mp hxts, one_smul, hx0, map_zero, map_zero, map_zero, inner_zero_left,
          inner_zero_right, add_zero, zero_add, zero_add]
      · rw [hx0, divergence_eq_zero_of_notMem_tsupport I hxts, mul_zero, mul_zero,
          map_zero, map_zero, map_zero, inner_zero_left, inner_zero_right, add_zero, add_zero]
    · have hV_md : MDifferentiableAt I I.tangent (T% V) x :=
        ((hV.contMDiffAt (hΩ.mem_nhds (hXsub (subset_tsupport (α := E) X hx0))))
          |>.mdifferentiableAt one_ne_zero)
      have hev_inner : (fun z ↦ inner ℝ (ρ z • V z) (Y z)) =ᶠ[𝓝 x]
          fun z ↦ inner ℝ (V z) (Y z) := by
        filter_upwards [(isOpen_support_section hX).mem_nhds hx0] with z hz
        rw [(hρ_one z).mp (subset_tsupport (α := E) X hz), one_smul]
      rw [hev_inner.mvfderiv_eq]
      change inner ℝ (ρ x • V x) (Y x) * divergence I X x +
          mvfderiv I (fun z ↦ inner ℝ (V z) (Y z)) x (X x) = _
      rw [(CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I (M := M))
        |>.isMetricCompatible.mvfderiv_inner_eq X hV_md ((hY1 x).mdifferentiableAt one_ne_zero),
        (hρ_one x).mp (subset_tsupport (α := E) X hx0), one_smul]
      dsimp only [T, ContinuousLinearMap.coe_coe]; ring
  have hint_L : IntegrableOn (fun x ↦ inner ℝ (T x (X x)) (Y x)) Ω
      (TauCeti.riemannianVolume I M) :=
    integrableOn_of_compact_zero_off hΩ hXc
      (integrableOn_of_continuousOn_compact (I := I) hXc hXsub hTXY_cont) fun x hx ↦ by
        have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
        simp [hX0]
  have hint_R : IntegrableOn
      (fun x ↦ inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
        inner ℝ (V x) (Y x) * divergence I X x) Ω (TauCeti.riemannianVolume I M) := by
    have hdivX_cd : ContMDiff I 𝓘(ℝ) ∞ (divergence I X) :=
      contMDiff_divergence (I := I) (n := (∞ : ℕ∞ω)) (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω))
        (by simp) (by simp) (by simpa using hX)
    have hcovY_cd : ContMDiff I I.tangent ∞
        (T% (fun x ↦ (CovariantDerivative.leviCivitaConnection I M) Y x (X x))) :=
      (CovariantDerivative.leviCivitaConnection I M).contMDiff_apply hX (by simpa using hY)
    exact integrableOn_of_compact_zero_off hΩ hXc
      (integrableOn_of_continuousOn_compact (I := I) hXc hXsub
        ((hV.continuousOn.inner_bundle hcovY_cd.continuous.continuousOn).add
          (hVY_cont.mul hdivX_cd.continuous.continuousOn)))
      fun x hx ↦ by
        have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
        simp [hX0, divergence_eq_zero_of_notMem_tsupport I hx]
  have hdiv_Ω : ∫ x in Ω, divergence I W x ∂TauCeti.riemannianVolume I M = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      divergence_eq_zero_of_notMem_tsupport (X := W) I fun h ↦
        hx (hXsub (tsupport_smul_subset_right (fun x ↦ inner ℝ (ρ x • V x) (Y x)) X h)),
      hdiv0]
  have hsum_int : ∫ x in Ω, divergence I W x ∂TauCeti.riemannianVolume I M =
      ∫ x in Ω, inner ℝ (T x (X x)) (Y x) ∂TauCeti.riemannianVolume I M +
        ∫ x in Ω, (inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
          inner ℝ (V x) (Y x) * divergence I X x) ∂TauCeti.riemannianVolume I M := by
    rw [← integral_add hint_L hint_R]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ hdiv_pt x
  linarith

/-- Dominated pointwise convergence in $L^2_{\mathrm{loc}}(\Omega)$ preserves
`HasLocalWeakCovariantDerivL2`. -/
theorem HasLocalWeakCovariantDerivL2.of_tendsto_dominated [T2Space M]
    {Ω : Set M} (hΩ : IsOpen Ω)
    {Vseq : ℕ → (x : M) → TangentSpace I x}
    {Tseq : ℕ → (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {V : (x : M) → TangentSpace I x}
    {T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {gV gT : M → ℝ}
    (hseq : ∀ k, HasLocalWeakCovariantDerivL2 I Ω (Vseq k) (Tseq k))
    (hgV : ∀ K ⊆ Ω, IsCompact K →
      IntegrableOn (fun x ↦ gV x ^ 2) K (TauCeti.riemannianVolume I M))
    (hgT : ∀ K ⊆ Ω, IsCompact K →
      IntegrableOn (fun x ↦ gT x ^ 2) K (TauCeti.riemannianVolume I M))
    (hbdV : ∀ k, ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, ‖Vseq k x‖ ≤ gV x)
    (hbdT : ∀ k, ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω,
      (let b := stdOrthonormalBasis ℝ (TangentSpace I x);
        ∑ i, ∑ j, inner ℝ (Tseq k x (b i)) (b j) ^ 2) ≤ gT x ^ 2)
    (hlimV : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω,
      Tendsto (fun k ↦ Vseq k x) atTop (𝓝 (V x)))
    (hlimT : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω,
      ∀ v w : TangentSpace I x,
        Tendsto (fun k ↦ inner ℝ (Tseq k x v) w) atTop (𝓝 (inner ℝ (T x v) w))) :
    HasLocalWeakCovariantDerivL2 I Ω V T := by
  let μ := TauCeti.riemannianVolume I M
  have hlim_normV : ∀ᵐ x ∂μ.restrict Ω, Tendsto (fun k ↦ ‖Vseq k x‖) atTop (𝓝 ‖V x‖) :=
    hlimV.mono fun x hx ↦ hx.norm
  have hlim_hs : ∀ᵐ x ∂μ.restrict Ω,
      Tendsto (fun k ↦ hsNormSq (Tseq k x)) atTop (𝓝 (hsNormSq (T x))) :=
    hlimT.mono fun x hx ↦ tendsto_finsetSum _ fun i _ ↦
      tendsto_finsetSum _ fun j _ ↦ (hx _ _).pow 2
  have hm_normV : AEStronglyMeasurable (fun x ↦ ‖V x‖) (μ.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hseq k).1) hlim_normV
  have hm_hs : AEStronglyMeasurable (fun x ↦ hsNormSq (T x)) (μ.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hseq k).2.1) hlim_hs
  have hbdT' : ∀ k, ∀ᵐ x ∂μ.restrict Ω, hsNormSq (Tseq k x) ≤ gT x ^ 2 := hbdT
  have hbdV_lim : ∀ᵐ x ∂μ.restrict Ω, ‖V x‖ ^ 2 ≤ gV x ^ 2 := by
    filter_upwards [ae_all_iff.mpr hbdV, hlim_normV] with x hall hlim
    exact pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto' hlim hall) 2
  have hbdT_lim : ∀ᵐ x ∂μ.restrict Ω, hsNormSq (T x) ≤ gT x ^ 2 := by
    filter_upwards [ae_all_iff.mpr hbdT', hlim_hs] with x hall hlim
    exact le_of_tendsto' hlim hall
  refine ⟨hm_normV, hm_hs, fun K hKΩ hK ↦ ?_, fun X Y hX hY hXc hXsub ↦ ?_⟩
  · refine ⟨(hgV K hKΩ hK).mono' ((hm_normV.pow 2).mono_measure (Measure.restrict_mono hKΩ le_rfl))
        ((ae_restrict_of_ae_restrict_of_subset hKΩ hbdV_lim).mono fun x hx ↦ by
          rwa [Real.norm_of_nonneg (sq_nonneg _)]),
      (hgT K hKΩ hK).mono' (hm_hs.mono_measure (Measure.restrict_mono hKΩ le_rfl))
        ((ae_restrict_of_ae_restrict_of_subset hKΩ hbdT_lim).mono fun x hx ↦ by
          change ‖hsNormSq (T x)‖ ≤ gT x ^ 2; rwa [Real.norm_of_nonneg (hsNormSq_nonneg _)])⟩
  · refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ ((hseq k).2.2.2 X Y hX hY hXc hXsub).1)
        (hlimV.mono fun x hx ↦ hx.inner tendsto_const_nhds),
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ ((hseq k).2.2.2 X Y hX hY hXc hXsub).2.1)
        (hlimT.mono fun x hx ↦ hx (X x) (Y x)), ?_⟩
    let K : Set M := tsupport (α := E) X
    have habs_int : ∀ g : M → ℝ, IntegrableOn (fun x ↦ g x ^ 2) K μ →
        IntegrableOn (fun x ↦ |g x|) K μ := fun g hg_sq ↦
      ((integrableOn_const (C := (1 : ℝ)) hXc.measure_lt_top.ne).add hg_sq).mono'
        ((Real.continuous_sqrt.comp_aestronglyMeasurable hg_sq.aestronglyMeasurable).congr
          (Eventually.of_forall fun x ↦ Real.sqrt_sq_eq_abs (g x)))
        (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (abs_nonneg _)]
          nlinarith [sq_abs (g x), sq_nonneg (|g x| - 1)])
    have hX_norm : Continuous (fun x ↦ ‖X x‖) :=
      (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp hX.continuous
    have hY_norm : Continuous (fun x ↦ ‖Y x‖) :=
      (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp hY.continuous
    have hdivX_cd : ContMDiff I 𝓘(ℝ) ∞ (divergence I X) :=
      contMDiff_divergence (I := I) (n := (∞ : ℕ∞ω)) (m := (∞ : ℕ∞ω)) (k := (∞ : ℕ∞ω))
        (by simp) (by simp) (by simpa using hX)
    have hcovY_cd : ContMDiff I I.tangent ∞
        (T% (fun x ↦ (CovariantDerivative.leviCivitaConnection I M) Y x (X x))) :=
      (CovariantDerivative.leviCivitaConnection I M).contMDiff_apply hX (by simpa using hY)
    have hcovY_norm : Continuous (fun x ↦
        ‖(CovariantDerivative.leviCivitaConnection I M) Y x (X x)‖) :=
      (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp hcovY_cd.continuous
    obtain ⟨CX, hCX⟩ := hXc.exists_bound_of_continuousOn (hX_norm.mul hY_norm).continuousOn
    obtain ⟨CY, hCY⟩ := hXc.exists_bound_of_continuousOn
      (hcovY_norm.add (hY_norm.mul hdivX_cd.continuous.norm)).continuousOn
    let bL : M → ℝ := K.indicator (fun x ↦ max CX 0 * |gT x|)
    let bR : M → ℝ := K.indicator (fun x ↦ max CY 0 * |gV x|)
    have hbL_int : Integrable bL (μ.restrict Ω) :=
      (IntegrableOn.integrable_indicator ((habs_int gT (hgT K hXsub hXc)).const_mul (max CX 0))
        hXc.isClosed.measurableSet).integrableOn
    have hbR_int : Integrable bR (μ.restrict Ω) :=
      (IntegrableOn.integrable_indicator ((habs_int gV (hgV K hXsub hXc)).const_mul (max CY 0))
        hXc.isClosed.measurableSet).integrableOn
    have hL_tendsto : Tendsto (fun k ↦ ∫ x in Ω, inner ℝ (Tseq k x (X x)) (Y x) ∂μ) atTop
        (𝓝 (∫ x in Ω, inner ℝ (T x (X x)) (Y x) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence bL
        (fun k ↦ ((hseq k).2.2.2 X Y hX hY hXc hXsub).2.1) hbL_int (fun k ↦ ?_)
        (hlimT.mono fun x hx ↦ hx (X x) (Y x))
      filter_upwards [hbdT' k] with x hTk
      by_cases hxK : x ∈ K
      · simp only [bL, Set.indicator_of_mem hxK, Real.norm_eq_abs]
        have hsq : ‖Tseq k x (X x)‖ ^ 2 ≤ (|gT x| * ‖X x‖) ^ 2 := by
          rw [mul_pow, sq_abs]
          exact (norm_apply_sq_le_hsNormSq (Tseq k x) (X x)).trans
            (mul_le_mul_of_nonneg_right hTk (sq_nonneg _))
        have h2 : ‖Tseq k x (X x)‖ ≤ |gT x| * ‖X x‖ := le_of_sq_le_sq hsq (by positivity)
        have h3 : ‖X x‖ * ‖Y x‖ ≤ max CX 0 := by
          have := hCX x hxK; dsimp only [Pi.mul_apply] at this
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at this
          exact this.trans (le_max_left _ _)
        calc |inner ℝ (Tseq k x (X x)) (Y x)|
            ≤ (|gT x| * ‖X x‖) * ‖Y x‖ :=
              (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          _ = (‖X x‖ * ‖Y x‖) * |gT x| := by ring
          _ ≤ max CX 0 * |gT x| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      · have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hxK
        simp [bL, Set.indicator_of_notMem hxK, hX0]
    have hR_tendsto : Tendsto
        (fun k ↦ -∫ x in Ω,
          (inner ℝ (Vseq k x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
            inner ℝ (Vseq k x) (Y x) * divergence I X x) ∂μ) atTop
        (𝓝 (-∫ x in Ω,
          (inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
            inner ℝ (V x) (Y x) * divergence I X x) ∂μ)) := by
      refine Filter.Tendsto.neg <| tendsto_integral_of_dominated_convergence bR
        (fun k ↦ (((hseq k).2.2.2 X _ hX hcovY_cd hXc hXsub).1).add
          ((((hseq k).2.2.2 X Y hX hY hXc hXsub).1).mul
            (hdivX_cd.continuous.continuousOn.aestronglyMeasurable hΩ.measurableSet)))
        hbR_int (fun k ↦ ?_)
        (hlimV.mono fun x hx ↦
          (hx.inner tendsto_const_nhds).add ((hx.inner tendsto_const_nhds).mul tendsto_const_nhds))
      filter_upwards [hbdV k] with x hVk
      by_cases hxK : x ∈ K
      · simp only [bR, Set.indicator_of_mem hxK]
        have h1 : ‖inner ℝ (Vseq k x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
            inner ℝ (Vseq k x) (Y x) * divergence I X x‖ ≤
            ‖Vseq k x‖ * (‖(CovariantDerivative.leviCivitaConnection I M) Y x (X x)‖ +
              ‖Y x‖ * ‖divergence I X x‖) := by
          refine (norm_add_le _ _).trans ?_
          have ha : ‖inner ℝ (Vseq k x)
              ((CovariantDerivative.leviCivitaConnection I M) Y x (X x))‖ ≤
              ‖Vseq k x‖ * ‖(CovariantDerivative.leviCivitaConnection I M) Y x (X x)‖ := by
            rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
          have hb : ‖inner ℝ (Vseq k x) (Y x) * divergence I X x‖ ≤
              ‖Vseq k x‖ * (‖Y x‖ * ‖divergence I X x‖) := by
            rw [norm_mul, Real.norm_eq_abs, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          linarith
        have h2 : ‖(CovariantDerivative.leviCivitaConnection I M) Y x (X x)‖ +
            ‖Y x‖ * ‖divergence I X x‖ ≤ max CY 0 := by
          have := hCY x hxK; dsimp only [Pi.add_apply, Pi.mul_apply] at this
          rw [Real.norm_of_nonneg (by positivity)] at this
          exact this.trans (le_max_left _ _)
        exact (h1.trans (mul_le_mul (hVk.trans (le_abs_self _)) h2 (by positivity)
          (abs_nonneg _))).trans_eq (mul_comm _ _)
      · have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hxK
        simp [bR, Set.indicator_of_notMem hxK, hX0, divergence_eq_zero_of_notMem_tsupport I hxK]
    exact tendsto_nhds_unique hL_tendsto
      (hR_tendsto.congr fun k ↦ ((hseq k).2.2.2 X Y hX hY hXc hXsub).2.2.symm)

private lemma integrableOn_inner_cov_compact [T2Space M]
    {Ω : Set M} (hΩ : IsOpen Ω) {V : (x : M) → TangentSpace I x}
    {T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (hT : HasLocalWeakCovariantDerivL2 I Ω V T)
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hY : ContMDiff I I.tangent ∞ (T% Y))
    {K : Set M} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) :
    IntegrableOn (fun x ↦ inner ℝ (T x (X x)) (Y x)) K (TauCeti.riemannianVolume I M) := by
  obtain ⟨χ, hχcd, hχc, hχsupp, hχone⟩ :=
    exists_compact_cutoff_of_compact_subset_open (I := I) hΩ hKc hKΩ
  let χX : (x : M) → TangentSpace I x := fun x ↦ χ x • X x
  have hχX_c : HasCompactSupport (β := E) χX :=
    hχc.of_isClosed_subset (isClosed_tsupport (α := E) χX) (tsupport_smul_subset_left _ _)
  have hsm : AEStronglyMeasurable (fun x ↦ inner ℝ (T x (X x)) (Y x))
      ((TauCeti.riemannianVolume I M).restrict K) :=
    (((hT.2.2.2 χX Y (hχcd.smul_section hX) hY hχX_c
      ((tsupport_smul_subset_left _ _).trans hχsupp)).2.1).mono_measure
      (Measure.restrict_mono hKΩ le_rfl)).congr
      ((ae_restrict_mem hKc.measurableSet).mono fun x hx ↦ by
        dsimp only [χX]; rw [hχone x hx, one_smul])
  have hXY_norm : Continuous (fun x : M ↦ ‖X x‖ * ‖Y x‖) :=
    ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp hX.continuous).mul
      ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp hY.continuous)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hXY_norm.continuousOn
  have hbd : IntegrableOn (fun x ↦ (1 + hsNormSq (T x)) * max C 0) K
      (TauCeti.riemannianVolume I M) :=
    ((integrableOn_const (C := (1 : ℝ)) hKc.measure_lt_top.ne).add
      (hT.2.2.1 K hKΩ hKc).2).mul_const (max C 0)
  refine hbd.mono' hsm ((ae_restrict_mem hKc.measurableSet).mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs]
  have hXY_le : ‖X x‖ * ‖Y x‖ ≤ max C 0 := by
    have := hC x hx
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at this
    exact this.trans (le_max_left _ _)
  have hsq : ‖T x (X x)‖ ^ 2 ≤ ((1 + hsNormSq (T x)) * ‖X x‖) ^ 2 := by
    rw [mul_pow]
    exact (norm_apply_sq_le_hsNormSq (T x) (X x)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [hsNormSq_nonneg (T x), sq_nonneg (hsNormSq (T x))])
        (sq_nonneg _))
  have hT_le : ‖T x (X x)‖ ≤ (1 + hsNormSq (T x)) * ‖X x‖ :=
    le_of_sq_le_sq hsq (mul_nonneg (by linarith [hsNormSq_nonneg (T x)]) (norm_nonneg _))
  calc |inner ℝ (T x (X x)) (Y x)|
      ≤ ((1 + hsNormSq (T x)) * ‖X x‖) * ‖Y x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hT_le (norm_nonneg _))
    _ = (1 + hsNormSq (T x)) * (‖X x‖ * ‖Y x‖) := mul_assoc _ _ _
    _ ≤ (1 + hsNormSq (T x)) * max C 0 :=
        mul_le_mul_of_nonneg_left hXY_le (by linarith [hsNormSq_nonneg (T x)])

/-- Almost-everywhere uniqueness of local weak $W^{1,2}_{\mathrm{loc}}(\Omega)$ covariant
derivatives on any open subset $\Omega \subseteq M$. -/
theorem HasLocalWeakCovariantDerivL2.ae_eq [T2Space M]
    {Ω : Set M} (hΩ : IsOpen Ω) {V : (x : M) → TangentSpace I x}
    {T₁ T₂ : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (h₁ : HasLocalWeakCovariantDerivL2 I Ω V T₁)
    (h₂ : HasLocalWeakCovariantDerivL2 I Ω V T₂) :
    ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, T₁ x = T₂ x := by
  let μ := TauCeti.riemannianVolume I M
  have hzero_pair : ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ∀ᵐ x ∂μ.restrict Ω, inner ℝ (T₁ x (X x)) (Y x) = inner ℝ (T₂ x (X x)) (Y x) :=
    fun X Y hX hY ↦ by
      let f : M → ℝ := fun x ↦ inner ℝ (T₁ x (X x)) (Y x) - inner ℝ (T₂ x (X x)) (Y x)
      have hloc : LocallyIntegrableOn f Ω μ := fun x hx ↦ by
        obtain ⟨K, hKc, hKnhds, hKΩ, -⟩ := exists_compact_nhds_cutoff (I := I) hΩ hx
        exact ⟨K, nhdsWithin_le_nhds hKnhds,
          (integrableOn_inner_cov_compact hΩ h₁ hX hY hKc hKΩ).sub
            (integrableOn_inner_cov_compact hΩ h₂ hX hY hKc hKΩ)⟩
      have hae0 : ∀ᵐ x ∂μ, x ∈ Ω → f x = 0 :=
        hΩ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hloc fun φ hφ hφc hφsub ↦ by
          let φX : (x : M) → TangentSpace I x := fun x ↦ φ x • X x
          have hφX_cd : ContMDiff I I.tangent ∞ (T% φX) := hφ.smul_section hX
          have hφX_c : HasCompactSupport (β := E) φX :=
            hφc.of_isClosed_subset (isClosed_tsupport (α := E) φX) (tsupport_smul_subset_left _ _)
          have hφX_sub : tsupport (α := E) φX ⊆ Ω := (tsupport_smul_subset_left _ _).trans hφsub
          have h_eq : ∫ x in Ω, inner ℝ (T₁ x (φX x)) (Y x) ∂μ =
              ∫ x in Ω, inner ℝ (T₂ x (φX x)) (Y x) ∂μ := by
            linarith [(h₁.2.2.2 φX Y hφX_cd hY hφX_c hφX_sub).2.2,
              (h₂.2.2.2 φX Y hφX_cd hY hφX_c hφX_sub).2.2]
          have h_ind : ∀ (T' : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x),
              HasLocalWeakCovariantDerivL2 I Ω V T' →
              IntegrableOn (fun x ↦ inner ℝ (T' x (φX x)) (Y x)) Ω μ := fun T' hT' ↦
            integrableOn_of_compact_zero_off hΩ hφc
              (integrableOn_inner_cov_compact hΩ hT' hφX_cd hY hφc hφsub) fun x hx ↦ by
                simp [φX, image_eq_zero_of_notMem_tsupport hx]
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx ↦ by
              rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsub h), zero_smul]) |>.symm,
            show ∫ x in Ω, φ x • f x ∂μ =
              ∫ x in Ω, inner ℝ (T₁ x (φX x)) (Y x) ∂μ -
                ∫ x in Ω, inner ℝ (T₂ x (φX x)) (Y x) ∂μ by
                rw [← integral_sub (h_ind T₁ h₁) (h_ind T₂ h₂)]
                exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
                  dsimp only [f, φX, smul_eq_mul]
                  rw [map_smul, real_inner_smul_left, map_smul, real_inner_smul_left, mul_sub],
            h_eq, sub_self]
      rw [ae_restrict_iff' hΩ.measurableSet]
      exact hae0.mono fun x hx hΩx ↦ sub_eq_zero.mp (hx hΩx)
  obtain ⟨t, W, O, htc, hcov, hW⟩ := exists_countable_smooth_orthonormal_cover (I := I) hΩ
  have hall_ae : ∀ᵐ y ∂μ.restrict Ω, ∀ x ∈ t, ∀ i j,
      inner ℝ (T₁ y (O x i y)) (O x j y) = inner ℝ (T₂ y (O x i y)) (O x j y) :=
    (ae_ball_iff htc).mpr fun x hx ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      hzero_pair (O x i) (O x j) ((hW x hx).2.2.1 i).1 ((hW x hx).2.2.1 j).1
  filter_upwards [hall_ae, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
  obtain ⟨x, hxt, hyW⟩ := Set.mem_iUnion₂.mp (hcov.subset hyΩ)
  obtain ⟨b, hb⟩ := (hW x hxt).2.2.2 y hyW
  refine b.toBasis.ext fun i ↦ InnerProductSpace.ext_inner_right_basis b.toBasis fun j ↦ ?_
  simpa only [OrthonormalBasis.coe_toBasis, hb i, hb j] using hy x hxt i j

/-- Scalar multiplication by a constant preserves `HasLocalWeakCovariantDerivL2`. -/
theorem HasLocalWeakCovariantDerivL2.smul_const {Ω : Set M}
    {V : (x : M) → TangentSpace I x}
    {T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (h : HasLocalWeakCovariantDerivL2 I Ω V T) (c : ℝ) :
    HasLocalWeakCovariantDerivL2 I Ω (fun x ↦ c • V x) (fun x ↦ c • T x) := by
  have hnorm_eq : (fun x ↦ ‖c • V x‖) = fun x ↦ |c| * ‖V x‖ := by
    funext x; rw [norm_smul, Real.norm_eq_abs]
  have hhs_eq : (fun x ↦ hsNormSq (c • T x)) = fun x ↦ c ^ 2 * hsNormSq (T x) := by
    funext x; dsimp only [hsNormSq]
    simp_rw [LinearMap.smul_apply, real_inner_smul_left, mul_pow, ← Finset.mul_sum]
  refine ⟨by rw [hnorm_eq]; exact h.1.const_mul |c|,
    by change AEStronglyMeasurable (fun x ↦ hsNormSq (c • T x)) _; rw [hhs_eq]; exact
      h.2.1.const_mul (c ^ 2),
    fun K hKΩ hK ↦ ⟨?_, ?_⟩, fun X Y hX hY hXc hXsub ↦ ?_⟩
  · have heq : (fun x ↦ ‖c • V x‖ ^ 2) = fun x ↦ c ^ 2 * ‖V x‖ ^ 2 := by
      funext x; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [heq]; exact (h.2.2.1 K hKΩ hK).1.const_mul (c ^ 2)
  · change IntegrableOn (fun x ↦ hsNormSq (c • T x)) K _
    rw [hhs_eq]; exact (h.2.2.1 K hKΩ hK).2.const_mul (c ^ 2)
  · have hspec := h.2.2.2 X Y hX hY hXc hXsub
    refine ⟨(hspec.1.const_mul c).congr (Eventually.of_forall fun x ↦ by
        simp [real_inner_smul_left]),
      (hspec.2.1.const_mul c).congr (Eventually.of_forall fun x ↦ by
        simp [LinearMap.smul_apply, real_inner_smul_left]), ?_⟩
    have hL : ∫ x in Ω, inner ℝ ((c • T x) (X x)) (Y x) ∂TauCeti.riemannianVolume I M =
        c * ∫ x in Ω, inner ℝ (T x (X x)) (Y x) ∂TauCeti.riemannianVolume I M := by
      simp_rw [LinearMap.smul_apply, real_inner_smul_left]; exact integral_const_mul c _
    have hR : ∫ x in Ω, (inner ℝ (c • V x)
          ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
          inner ℝ (c • V x) (Y x) * divergence I X x) ∂TauCeti.riemannianVolume I M =
        c * ∫ x in Ω, (inner ℝ (V x)
          ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
          inner ℝ (V x) (Y x) * divergence I X x) ∂TauCeti.riemannianVolume I M := by
      rw [show (fun x ↦ inner ℝ (c • V x)
            ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
            inner ℝ (c • V x) (Y x) * divergence I X x) =
          fun x ↦ c * (inner ℝ (V x)
            ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
            inner ℝ (V x) (Y x) * divergence I X x) by
        funext x; rw [real_inner_smul_left, real_inner_smul_left]; ring, integral_const_mul]
    rw [hL, hR, hspec.2.2, mul_neg]

/-- Congruence of `HasLocalWeakCovariantDerivL2` under $\mu\llcorner\Omega$-a.e. equal vector
fields and covariant derivatives. -/
theorem HasLocalWeakCovariantDerivL2.congr_ae {Ω : Set M}
    {V V' : (x : M) → TangentSpace I x}
    {T T' : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    (h : HasLocalWeakCovariantDerivL2 I Ω V T)
    (hV : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, V' x = V x)
    (hT : ∀ᵐ x ∂(TauCeti.riemannianVolume I M).restrict Ω, T' x = T x) :
    HasLocalWeakCovariantDerivL2 I Ω V' T' := by
  refine ⟨h.1.congr (hV.mono fun x hx ↦ by dsimp only; rw [hx]),
    h.2.1.congr (hT.mono fun x hx ↦ by dsimp only; rw [hx]),
    fun K hKΩ hK ↦ ?_, fun X Y hX hY hXc hXsub ↦ ?_⟩
  · have hVK := ae_restrict_of_ae_restrict_of_subset hKΩ hV
    have hTK := ae_restrict_of_ae_restrict_of_subset hKΩ hT
    exact ⟨(h.2.2.1 K hKΩ hK).1.congr (hVK.mono fun x hx ↦ by dsimp only; rw [hx]),
      (h.2.2.1 K hKΩ hK).2.congr (hTK.mono fun x hx ↦ by dsimp only; rw [hx])⟩
  · have hspec := h.2.2.2 X Y hX hY hXc hXsub
    refine ⟨hspec.1.congr (hV.mono fun x hx ↦ by dsimp only; rw [hx]),
      hspec.2.1.congr (hT.mono fun x hx ↦ by dsimp only; rw [hx]), ?_⟩
    have hL : ∫ x in Ω, inner ℝ (T' x (X x)) (Y x) ∂TauCeti.riemannianVolume I M =
        ∫ x in Ω, inner ℝ (T x (X x)) (Y x) ∂TauCeti.riemannianVolume I M :=
      integral_congr_ae (hT.mono fun x hx ↦ by dsimp only; rw [hx])
    have hR : ∫ x in Ω, (inner ℝ (V' x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
          inner ℝ (V' x) (Y x) * divergence I X x) ∂TauCeti.riemannianVolume I M =
        ∫ x in Ω, (inner ℝ (V x) ((CovariantDerivative.leviCivitaConnection I M) Y x (X x)) +
          inner ℝ (V x) (Y x) * divergence I X x) ∂TauCeti.riemannianVolume I M :=
      integral_congr_ae (hV.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hL, hR, hspec.2.2]

end LocalSobolev

section NegativeWitnesses

open Metric

/-- Borel measurable space on `ℝ²` for local negative witnesses. -/
local instance instMeasurableSpaceEuclideanTwo : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) :=
  borel (EuclideanSpace ℝ (Fin 2))

local instance : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩

/-- Euclidean Riemannian bundle structure on `ℝ²` for local negative witnesses. -/
local instance instRiemannianBundleEuclideanTwo :
    RiemannianBundle (fun x : EuclideanSpace ℝ (Fin 2) ↦
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  ⟨(riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).toRiemannianMetric⟩

local instance :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (EuclideanSpace ℝ (Fin 2)) :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 (EuclideanSpace ℝ (Fin 2)) :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance :
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := (∞ : ℕ∞ω))

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)`: the zero function does not have the
nonzero constant vector field `e₀` as its local weak `W^{1,2}_{loc}` gradient on `ball 0 1`. -/
theorem exists_not_hasLocalWeakMGradientLp_euclidean :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : (x : EuclideanSpace ℝ (Fin 2)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      IsOpen Ω ∧ ¬ HasLocalWeakMGradientLp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 Ω u g := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E2 := ball (0 : E2) 1
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨Ω, 0, (fun _ ↦ (e0 : E2)), isOpen_ball, fun hweak ↦ ?_⟩
  have hae := HasLocalWeakMGradientLp.ae_eq (I := 𝓘(ℝ, E2)) (by norm_num : (1 : ℝ) ≤ 2)
    isOpen_ball hweak (hasLocalWeakMGradientLp_zero (I := 𝓘(ℝ, E2)) 2 Ω)
  rw [ae_iff] at hae
  have hmeas_zero : ((TauCeti.riemannianVolume 𝓘(ℝ, E2) E2).restrict Ω) Set.univ = 0 := by
    rw [← hae]; congr 1; ext z
    simp only [Set.mem_univ, true_iff]
    intro h0
    have h00 : e0 0 = (0 : E2) 0 := congrArg (fun v : E2 ↦ v 0) h0
    simp [e0] at h00
  rw [Measure.restrict_apply_univ] at hmeas_zero
  exact (isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne' hmeas_zero

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)`: `w(z) = ‖z‖²` is strictly
subharmonic and therefore not weak weighted `2`-harmonic on `ball 0 1` with `h = 0`. -/
theorem exists_not_isWeakWeightedPHarmonic_euclidean :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen Ω ∧ ¬ IsWeakWeightedPHarmonic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 2 Ω w := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E2 := ball (0 : E2) 1
  let w : E2 → ℝ := fun z ↦ ‖z‖ ^ 2
  refine ⟨Ω, w, isOpen_ball, fun hw ↦ ?_⟩
  have hw_eq : w = fun z ↦ ⟪z, z⟫_ℝ := funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
  have hw_cd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ w := by
    rw [hw_eq]
    exact (contDiff_id.inner ℝ contDiff_id).contMDiff
  have hgrad_w : ∀ z : E2, mgradient 𝓘(ℝ, E2) w z = (2 : ℝ) • z := fun z ↦ by
    have h1 : mgradient 𝓘(ℝ, E2) w z = gradient w z := mgradient_eq_gradient_of_eq rfl w z
    have hfd : HasFDerivAt w (innerSL ℝ ((2 : ℝ) • z)) z := by
      rw [hw_eq]
      refine ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [real_inner_comm, two_mul]
    have hg : gradient w z = (2 : ℝ) • z := by
      rw [gradient, hfd.fderiv]
      exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply ((2 : ℝ) • z)
    rw [h1, hg]
  rw [isWeakWeightedPHarmonic_def] at hw
  obtain ⟨g, hg_weak, hg_pde⟩ := hw
  have hae : ∀ᵐ z ∂(TauCeti.riemannianVolume 𝓘(ℝ, E2) E2).restrict Ω,
      g z = mgradient 𝓘(ℝ, E2) w z :=
    HasLocalWeakMGradientLp.ae_eq (I := 𝓘(ℝ, E2)) (by norm_num : (1 : ℝ) ≤ 2)
      isOpen_ball hg_weak
      (HasLocalWeakMGradientLp.of_contMDiffOn_one (I := 𝓘(ℝ, E2)) zero_le_two isOpen_ball
        (hw_cd.of_le (by simp)).contMDiffOn)
  let φ : E2 → ℝ := fun z ↦ Real.smoothTransition (2 - 4 * ‖z‖ ^ 2)
  have hφ_cd : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ φ := by
    have hsq : ContDiff ℝ ∞ (fun z : E2 ↦ 2 - 4 * ‖z‖ ^ 2) := by
      rw [show (fun z : E2 ↦ 2 - 4 * ‖z‖ ^ 2) = fun z ↦ 2 - 4 * ⟪z, z⟫_ℝ from
        funext fun z ↦ by rw [real_inner_self_eq_norm_sq]]
      exact contDiff_const.sub (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))
    exact (Real.smoothTransition.contDiff.comp hsq).contMDiff
  have hφ_zero : ∀ z ∉ closedBall (0 : E2) (3 / 4), φ z = 0 := fun z hz ↦ by
    have hnorm : 3 / 4 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg z]
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall 0 (3 / 4)) hφ_zero
  have hφ_supp : tsupport φ ⊆ Ω :=
    (closure_minimal (Function.support_subset_iff'.mpr hφ_zero) isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num))
  have h_test := hg_pde φ hφ_cd hφc hφ_supp
  let X : (z : E2) → TangentSpace 𝓘(ℝ, E2) z := fun z ↦ ((2 : ℝ) • z : E2)
  have h_ae_int : ∫ z in Ω, ‖g z‖ ^ ((2 : ℝ) - 2) *
        inner ℝ (g z) (mgradient 𝓘(ℝ, E2) φ z) * Real.exp (-(0 : E2 → ℝ) z)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 =
      ∫ z in Ω, inner ℝ (mgradient 𝓘(ℝ, E2) φ z) (X z)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 := by
    refine integral_congr_ae (hae.mono fun z hz ↦ ?_)
    dsimp only
    rw [hz, hgrad_w z, sub_self, Real.rpow_zero, one_mul, Pi.zero_apply, neg_zero, Real.exp_zero,
      mul_one, real_inner_comm]
  have hX_cd : ContMDiff 𝓘(ℝ, E2) (𝓘(ℝ, E2).tangent) 1 (T% X) :=
    contMDiff_vectorSpace_iff_contDiff.2 (contDiff_id.const_smul (2 : ℝ))
  have hibp := TauCeti.Manifold.integral_mul_divergence (I := 𝓘(ℝ, E2)) (f := φ) (X := X)
    (hφ_cd.of_le (by simp)) hφc hX_cd
  have hdivX : ∀ z : E2, divergence 𝓘(ℝ, E2) X z = 4 := fun z ↦ by
    have htr := TauCeti.Manifold.divergence_eq_trace_fderiv_model_space
      (F := E2) (V := X) (x := z) ((differentiableAt_id).const_smul (2 : ℝ))
    have hfd : fderiv ℝ (fun y : E2 ↦ (2 : ℝ) • y) z =
        (2 : ℝ) • ContinuousLinearMap.id ℝ E2 :=
      ((hasFDerivAt_id z).const_smul (2 : ℝ)).fderiv
    change divergence 𝓘(ℝ, E2) X z = 4
    rw [htr, hfd]
    change LinearMap.trace ℝ E2 ((2 : ℝ) • LinearMap.id) = 4
    rw [LinearMap.map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]
    norm_num
  have hcut : ∫ z in Ω, inner ℝ (mgradient 𝓘(ℝ, E2) φ z) (X z)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 =
      ∫ z, mvfderiv 𝓘(ℝ, E2) φ z (X z) ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      have hmg0 : mgradient 𝓘(ℝ, E2) φ z = 0 := mgradient_eq_zero_iff.mpr
        ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hz (hφ_supp h)).mvfderiv_eq.trans
          mvfderiv_zero)
      simp [hmg0]]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact inner_mgradient (f := φ) (X z)
  have hint_zero : ∫ z, φ z ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 = 0 := by
    have h1 : ∫ z, φ z * divergence 𝓘(ℝ, E2) X z ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 = 0 := by
      have h0 : ∫ z, mvfderiv 𝓘(ℝ, E2) φ z (X z) ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 = 0 := by
        linarith [h_test, h_ae_int, hcut]
      linarith [hibp, h0]
    simp_rw [hdivX, integral_mul_const] at h1
    linarith
  have hφ_int : Integrable φ (TauCeti.riemannianVolume 𝓘(ℝ, E2) E2) :=
    hφ_cd.continuous.integrable_of_hasCompactSupport hφc
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ Real.smoothTransition.nonneg _
  have hball_one : ∀ z ∈ ball (0 : E2) (1 / 2), (1 : ℝ) ≤ φ z := fun z hz ↦ by
    have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hge : 1 ≤ 2 - 4 * ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [show φ z = 1 from Real.smoothTransition.one_of_one_le hge]
  have hvol_pos : 0 < (TauCeti.riemannianVolume 𝓘(ℝ, E2) E2).real (ball (0 : E2) (1 / 2)) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr (by norm_num))).ne'
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : E2) (1 / 2)).measure_lt_top).ne
  have hball_int : ∫ z in ball (0 : E2) (1 / 2), (1 : ℝ)
        ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 ≤
      ∫ z, φ z ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 := by
    have h_mono1 : ∫ z in ball (0 : E2) (1 / 2), (1 : ℝ) ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 ≤
        ∫ z in ball (0 : E2) (1 / 2), φ z ∂TauCeti.riemannianVolume 𝓘(ℝ, E2) E2 :=
      setIntegral_mono_on
        (integrableOn_const (isCompact_closedBall 0 (1 / 2)).measure_lt_top.ne |> fun h ↦
          h.mono_set Metric.ball_subset_closedBall)
        hφ_int.integrableOn Metric.isOpen_ball.measurableSet hball_one
    exact h_mono1.trans (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
  rw [setIntegral_const, smul_eq_mul, mul_one, hint_zero] at hball_int
  linarith

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin 2)`: the zero vector field does not have
the identity linear map as its local weak `W^{1,2}_{loc}` covariant derivative on `ball 0 1`. -/
theorem exists_not_hasLocalWeakCovariantDerivL2_euclidean :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (V : (x : EuclideanSpace ℝ (Fin 2)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
      (T : (x : EuclideanSpace ℝ (Fin 2)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      IsOpen Ω ∧ ¬ HasLocalWeakCovariantDerivL2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Ω V T := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E2 := ball (0 : E2) 1
  let e0 : E2 := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨Ω, 0, (fun _ ↦ LinearMap.id), isOpen_ball, fun hcov ↦ ?_⟩
  have hae := HasLocalWeakCovariantDerivL2.ae_eq (I := 𝓘(ℝ, E2))
    isOpen_ball hcov (hasLocalWeakCovariantDerivL2_zero (I := 𝓘(ℝ, E2)) Ω)
  rw [ae_iff] at hae
  have hmeas_zero : ((TauCeti.riemannianVolume 𝓘(ℝ, E2) E2).restrict Ω) Set.univ = 0 := by
    rw [← hae]; congr 1; ext z
    simp only [Set.mem_univ, true_iff]
    intro h0
    have hid := congrArg (fun L : TangentSpace 𝓘(ℝ, E2) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, E2) z ↦
      L (e0 : TangentSpace 𝓘(ℝ, E2) z)) h0
    change e0 = (0 : E2) at hid
    have h00 : e0 0 = (0 : E2) 0 := congrArg (fun v : E2 ↦ v 0) hid
    simp [e0] at h00
  rw [Measure.restrict_apply_univ] at hmeas_zero
  exact (isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne' hmeas_zero

end NegativeWitnesses

end TauCeti.Manifold

end
