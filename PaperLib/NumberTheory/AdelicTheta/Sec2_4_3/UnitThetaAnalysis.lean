/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.ClassGroup
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.LatticeBound
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.LocalRing
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.MellinBounds
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.SchwartzBruhat
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.ThetaFunction
public import PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.UnitTheta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure

/-!
# Analytic Properties, Mellin FTC, `L¹` Tail Operators, and Sharpness for `S`-Unit Theta Series

This module complements `PaperLib.NumberTheory.AdelicTheta.Sec2_4_3.UnitTheta` with the full
analytic, differential, and `L¹(J_{K, S}, μ_{K, S})` operator theory of the `S`-unit theta series
$$\Theta_{K, S}^\times(f)(g) = \sum_{u \in \mathcal{O}_{K, S}^\times} f(g_\infty u, g_S u)$$
and its character-twisted averages $\Theta_{K, S, \omega}^\times(f)(g)$, together with a concrete
positive-rank instantiation on `K = ℚ`, `S = {v₂}` proving both non-vacuity and strict sharpness
of the growth exponent `ε > 0`.

## Main declarations

- **Pure Lie derivative along the canonical `1`-parameter section**:
  `lieDerivArchCLM`, `lieDerivArchCLM_apply`, `eulerDerivArchCLM_eq_id_add_lieDerivArchCLM`,
  `hasDerivAt_rpow_eval_arch_pure`, `sLocalLieDerivLM`, `sLocalLieDeriv`, `sLocalLieDeriv_apply`,
  `sLocalLieDeriv_mem_level`, `sLocalEulerDeriv_eq_id_add_sLocalLieDeriv`.
- **Continuity, radial Lie differentiation, and Mellin FTC inequalities**:
  `continuous_sLocalUnitTheta`, `continuous_sLocalUnitThetaClass`,
  `hasDerivAt_sLocalUnitTheta_section`, `tendsto_rpow_smul_sLocalUnitTheta_section_zero`,
  `norm_sLocalUnitTheta_mul_rpow_le_integral_Ioi`,
  `hasDerivAt_sLocalUnitThetaChar_section`,
  `norm_sLocalUnitThetaChar_mul_rpow_le_integral_Ioi`.
- **Weighted `L¹(J_{K, S}, μ_{K, S})` full and tail operators and Montel uniformity**:
  `unitThetaWeightedFull`, `unitThetaWeightedTail`, `memLp_one_unitThetaWeightedFull`,
  `memLp_one_unitThetaWeightedTail`, `unitThetaFullL1CLM`, `norm_unitThetaFullL1CLM_eq`,
  `bddAbove_unitThetaFullL1CLM_of_isVonNBounded`, `unitThetaTailL1CLM`,
  `norm_unitThetaTailL1CLM_eq`, `bddAbove_unitThetaTailL1CLM_of_isVonNBounded`.
- **Positive-rank non-vacuity and sharpness of `ε > 0` on `(ℚ, {v₂})`**:
  `ratTwoPlace`, `rat_two_unitTheta_lower_bound`, `not_isBigO_one_sLocalUnitTheta_rat_two`,
  `rat_two_unitTheta_positive_rank_nonvacuity`.

## Source correspondence

Reusable analytic and functional-analytic theory of `S`-unit theta series on `𝔸_{K, S}ˣ`,
matching the radial Lie derivative identity `(t ∂_t) Φ(f)(τ(t) g) = Φ(∂_{γ_τ} f)(τ(t) g)`, the
multiplicative FTC bounds for both untwisted and character-twisted theta functions, continuous
weighted `L¹` tail operators on the strict Montel LF-space `SLocalSchwartz K S`, and sharpness of
`ε > 0` via the unbounded logarithmic growth of the `{2}`-unit theta series over `ℚ`.
-/

public section
noncomputable section

open Asymptotics Filter IsDedekindDomain MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set Topology
open scoped NNReal SchwartzMap

namespace NumberField.AdelicTheta.Sec243

attribute [local instance] Classical.propDecidable

private abbrev SUnitGrp (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) := (S : Set (HeightOneSpectrum (𝓞 K))).unit K

/-! ### Section 1: Pure Lie derivative along the canonical `1`-parameter section -/

section LieDerivative

variable (K : Type*) [Field K] [NumberField K]

/-- The pure archimedean Lie derivative `d⁻¹ • ∑ i, x_i ∂_i` (`d = [K : ℚ]`) along the canonical
radial `1`-parameter subgroup `t ↦ t^(1/d)` on `𝓢(mixedSpace K, ℂ)`. -/
def lieDerivArchCLM : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  ((Module.finrank ℚ K : ℂ)⁻¹) • radialDerivCLM K

/-- Pointwise formula for `lieDerivArchCLM K`. -/
theorem lieDerivArchCLM_apply (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    lieDerivArchCLM K f x = ((Module.finrank ℚ K : ℝ)⁻¹ : ℝ) • fderiv ℝ f x x := by
  simp only [lieDerivArchCLM, _root_.smul_apply, radialDerivCLM_apply,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The Euler derivative `eulerDerivArchCLM K` equals `id + lieDerivArchCLM K`. -/
theorem eulerDerivArchCLM_eq_id_add_lieDerivArchCLM :
    eulerDerivArchCLM K = ContinuousLinearMap.id ℂ _ + lieDerivArchCLM K := by
  ext f x
  change eulerDerivArchCLM K f x = f x + lieDerivArchCLM K f x
  rw [eulerDerivArchCLM_apply, lieDerivArchCLM_apply]

/-- Pure radial derivative identity: for `t > 0`,
`d/dt [f (t^(1/d) • x)] = t⁻¹ • (lieDerivArchCLM K f) (t^(1/d) • x)` where `d = [K : ℚ]`. -/
theorem hasDerivAt_rpow_eval_arch_pure (f : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ f ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) • x))
      (t⁻¹ • lieDerivArchCLM K f ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) • x)) t := by
  set d : ℝ := (Module.finrank ℚ K : ℝ)
  have hsmul : HasDerivAt (fun s : ℝ ↦ (s ^ d⁻¹) • x) ((d⁻¹ * t ^ (d⁻¹ - 1)) • x) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).smul_const x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f ((s ^ d⁻¹) • x))
      (fderiv ℝ f ((t ^ d⁻¹) • x) ((d⁻¹ * t ^ (d⁻¹ - 1)) • x)) t :=
    f.differentiableAt.hasFDerivAt.comp_hasDerivAt t hsmul
  refine hcomp.congr_deriv ?_
  rw [lieDerivArchCLM_apply, smul_smul]
  have hpow : d⁻¹ * t ^ (d⁻¹ - 1) = (t⁻¹ * d⁻¹) * t ^ d⁻¹ := by
    calc d⁻¹ * t ^ (d⁻¹ - 1) = d⁻¹ * (t ^ d⁻¹ * t ^ (-1 : ℝ)) := by
          rw [← Real.rpow_add ht, sub_eq_add_neg]
      _ = (t⁻¹ * d⁻¹) * t ^ d⁻¹ := by rw [Real.rpow_neg_one]; ring
  rw [hpow, mul_smul, map_smul]

variable (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- Underlying `ℂ`-linear endomorphism of `sLocalLieDeriv K S`. -/
def sLocalLieDerivLM : SLocalSchwartz K S →ₗ[ℂ] SLocalSchwartz K S where
  toFun f :=
    { toFun := fun y ↦ lieDerivArchCLM K (f.toFun y)
      exists_level := by
        obtain ⟨n, hs, hi⟩ := f.exists_level
        exact ⟨n, fun y hy ↦ by simp [hs y hy], fun y h hh ↦ by simp [hi y h hh]⟩ }
  map_add' f g := by
    ext y x
    change lieDerivArchCLM K (f.toFun y + g.toFun y) x =
      (lieDerivArchCLM K (f.toFun y) + lieDerivArchCLM K (g.toFun y)) x
    rw [map_add]
  map_smul' c f := by
    ext y x
    change lieDerivArchCLM K (c • f.toFun y) x = (c • lieDerivArchCLM K (f.toFun y)) x
    rw [map_smul]

/-- The continuous pure Lie derivative operator `∂_{γ_τ}` on `SLocalSchwartz K S`, acting
coordinatewise on the archimedean component by `lieDerivArchCLM K`. -/
def sLocalLieDeriv : SLocalSchwartz K S →L[ℂ] SLocalSchwartz K S where
  toLinearMap := sLocalLieDerivLM K S
  cont := by
    change @Continuous (SLocalSchwartz K S) (SLocalSchwartz K S)
      (TauCeti.finalLocallyConvexTopology fun n : ℕ ↦ (sLocalLevelEmbed K S n).restrictScalars ℝ)
      inferInstance (sLocalLieDerivLM K S)
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro n
    rw [show (sLocalLieDerivLM K S : SLocalSchwartz K S → SLocalSchwartz K S) ∘
        (sLocalLevelEmbed K S n).restrictScalars ℝ =
        fun g ↦ sLocalLevelEmbed K S n (fun q ↦ lieDerivArchCLM K (g q)) by
      funext g; ext y x
      change lieDerivArchCLM K ((sLocalLevelEmbed K S n g).toFun y) x =
        (sLocalLevelEmbed K S n (fun q ↦ lieDerivArchCLM K (g q))).toFun y x
      rw [sLocalLevelEmbed_apply_toFun, sLocalLevelEmbed_apply_toFun]; split_ifs <;> simp]
    exact (continuous_sLocalLevelEmbed K S n).comp
      (continuous_pi fun q ↦ (lieDerivArchCLM K).continuous.comp (continuous_apply q))

@[simp]
theorem sLocalLieDeriv_apply (f : SLocalSchwartz K S) (y : SLocalFiniteRing K S) :
    (sLocalLieDeriv K S f).toFun y = lieDerivArchCLM K (f.toFun y) := by
  rw [sLocalLieDeriv, ContinuousLinearMap.coe_mk', sLocalLieDerivLM]; rfl

/-- The Euler derivative `sLocalEulerDeriv K S` equals `id + sLocalLieDeriv K S`. -/
theorem sLocalEulerDeriv_eq_id_add_sLocalLieDeriv :
    sLocalEulerDeriv K S = ContinuousLinearMap.id ℂ _ + sLocalLieDeriv K S := by
  ext f y x
  change eulerDerivArchCLM K (f.toFun y) x = f.toFun y x + lieDerivArchCLM K (f.toFun y) x
  rw [eulerDerivArchCLM_eq_id_add_lieDerivArchCLM]; rfl

variable {K S}

/-- `sLocalLieDeriv K S` preserves every level subspace `SLocalSchwartzLevel K S n`. -/
theorem sLocalLieDeriv_mem_level {f : SLocalSchwartz K S} {n : ℕ}
    (hf : f ∈ SLocalSchwartzLevel K S n) :
    sLocalLieDeriv K S f ∈ SLocalSchwartzLevel K S n :=
  ⟨fun y hy ↦ by simp [hf.1 y hy], fun y h hh ↦ by simp [hf.2 y h hh]⟩

end LieDerivative

/-! ### Section 2: Continuity, radial Lie differentiation, and Mellin FTC for `sLocalUnitTheta` -/

section UnitThetaDifferentiation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma continuous_toFun_eval_of_level' {n : ℕ} (f : SLocalSchwartzLevel K S n) :
    Continuous fun p : mixedSpace K × SLocalFiniteRing K S ↦ f.1.toFun p.2 p.1 := by
  rw [continuous_iff_continuousAt]; intro ⟨x₀, y₀⟩
  have hUopen : IsOpen {y : SLocalFiniteRing K S | y - y₀ ∈ sLocalCompactSubgroup K S n} :=
    (isOpen_sLocalCompactSubgroup K S n).preimage (continuous_id.sub continuous_const)
  have hconst : ∀ y ∈ {y : SLocalFiniteRing K S | y - y₀ ∈ sLocalCompactSubgroup K S n},
      f.1.toFun y = f.1.toFun y₀ := fun y hy ↦ by
    rw [show y = y₀ + (y - y₀) by abel, f.2.2 y₀ _ hy]
  refine ((f.1.toFun y₀).continuous.continuousAt.comp continuous_fst.continuousAt).congr ?_
  filter_upwards [(isOpen_univ.prod hUopen).mem_nhds ⟨Set.mem_univ x₀, by simp⟩] with p hp
  exact (congrFun (congrArg DFunLike.coe (hconst p.2 hp.2)) p.1).symm

private lemma continuous_sLocalUnitSummand (f : SLocalSchwartz K S) (u : SUnitGrp K S) :
    Continuous fun g : SLocalIdeleGroup K S ↦ sLocalUnitSummand K S f g u := by
  obtain ⟨n, hn⟩ := f.exists_level
  have harch : Continuous fun g : SLocalIdeleGroup K S ↦
      InfiniteAdeleRing.ringEquiv_mixedSpace K (g : SLocalAdeleRing K S).1 *
        NumberField.mixedEmbedding K ((u : Kˣ) : K) :=
    ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
      (continuous_fst.comp Units.continuous_val)).mul continuous_const
  have hfin : Continuous fun g : SLocalIdeleGroup K S ↦
      (fun v : S ↦ (g : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K)) :=
    continuous_pi fun v ↦
      (((continuous_apply v).comp continuous_snd).comp Units.continuous_val).mul continuous_const
  refine ((continuous_toFun_eval_of_level' ⟨f, hn⟩).comp (harch.prodMk hfin)).congr fun g ↦ ?_
  dsimp only [Function.comp_def]
  rw [sLocalUnitSummand_def, SLocalSchwartz.evalAt_apply]

private def sBoundedUnitToBounded (M : ℕ)
    (u : {u : SUnitGrp K S // ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M}) :
    {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} :=
  ⟨((u.1 : Kˣ) : K), u.2, (u.1 : Kˣ).ne_zero⟩

private lemma sBoundedUnitToBounded_injective (M : ℕ) :
    Function.Injective (sBoundedUnitToBounded (K := K) (S := S) M) := fun _ _ h ↦
  Subtype.ext (Subtype.ext (Units.ext (congrArg Subtype.val h)))

private lemma summable_unit_majorant_ext {M : ℕ} (C : ℝ)
    {w : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ} (hw : Summable w) :
    Summable fun u : SUnitGrp K S ↦
      if h : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M then
        C * w ⟨((u : Kˣ) : K), h, (u : Kˣ).ne_zero⟩
      else 0 := by
  let F : SUnitGrp K S → ℝ := fun u ↦
    if h : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M then
      C * w ⟨((u : Kˣ) : K), h, (u : Kˣ).ne_zero⟩
    else 0
  have hvan : ∀ u : SUnitGrp K S,
      u ∉ Set.range (Subtype.val :
        {u : SUnitGrp K S // ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M} → SUnitGrp K S) →
      F u = 0 := fun u hn ↦ dite_eq_right fun hm ↦ hn ⟨⟨u, hm⟩, rfl⟩
  have hcomp : Summable (F ∘ (Subtype.val :
      {u : SUnitGrp K S // ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M} → SUnitGrp K S)) := by
    refine ((hw.mul_left C).comp_injective
      (sBoundedUnitToBounded_injective (K := K) (S := S) M)).congr fun u ↦ ?_
    change C * w (sBoundedUnitToBounded M u) = F u.1
    dsimp only [F, sBoundedUnitToBounded]
    rw [dite_eq_left u.2]
  exact (Subtype.val_injective.summable_iff hvan).mp hcomp

private lemma unit_weierstrass_dom_step {n M : ℕ} (fL : SLocalSchwartzLevel K S n)
    (g₁ : sLocalIdeleNormOne K S) {c t₀ t : ℝ} (ht_ge : t₀ ≤ t)
    (ha : ∀ x, c * ‖x‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace K
      (g₁.1 : SLocalAdeleRing K S).1 * x‖)
    (hM : ∀ α : K, α ∈ SIntegers K S →
      (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) α) ∈ sLocalCompactBall K S n →
      α ∈ sIntegerBoundedSet K S M)
    {w : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0} → ℝ}
    (hw_nn : ∀ α, 0 ≤ w α)
    (hw_bd : ∀ (φ : 𝓢(mixedSpace K, ℂ)) (a : mixedSpace K), (∀ x, c * ‖x‖ ≤ ‖a * x‖) →
      ∀ {s : ℝ}, t₀ ≤ s → ∀ α : {α : K // α ∈ sIntegerBoundedSet K S M ∧ α ≠ 0},
        ‖φ ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) • (a * mixedEmbedding K α.1))‖ ≤
          SchwartzMap.seminorm ℝ (Module.finrank ℚ K + 1) 0 φ * w α)
    (u : SUnitGrp K S) :
    ‖fL.1.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K))
      ((t ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K ((u : Kˣ) : K)))‖ ≤
      if h : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M then
        levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL *
          w ⟨((u : Kˣ) : K), h, (u : Kˣ).ne_zero⟩
      else 0 := by
  by_cases hmem : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M
  · rw [dite_eq_left hmem]
    exact (hw_bd _ _ ha ht_ge ⟨_, hmem, (u : Kˣ).ne_zero⟩).trans (mul_le_mul_of_nonneg_right
      (seminorm_toFun_le_levelSchwartzSeminorm (Module.finrank ℚ K + 1) fL _) (hw_nn _))
  · rw [dite_eq_right hmem, fL.2.1 _ fun hball ↦
      hmem (hM ((u : Kˣ) : K) (fun v hv ↦ (u.2 v hv).le) hball), zero_apply, norm_zero]

private lemma sLocalUnitSummand_section_mul_eq (f : SLocalSchwartz K S) (t : ℝ≥0ˣ)
    (g₁ : sLocalIdeleNormOne K S) (u : SUnitGrp K S) :
    sLocalUnitSummand K S f (sLocalNormSection K S t * g₁.1) u =
      f.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
          algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K))
        ((((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
          (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
            NumberField.mixedEmbedding K ((u : Kˣ) : K))) := by
  rw [sLocalUnitSummand_def, SLocalSchwartz.evalAt_apply]
  have hfin : (fun v : S ↦
        (((sLocalNormSection K S t * g₁.1 : SLocalIdeleGroup K S) :
          SLocalAdeleRing K S).2 v) *
          algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K)) =
      fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K) := by
    funext v
    change (sLocalNormSection K S t : SLocalAdeleRing K S).2 v *
        (g₁.1 : SLocalAdeleRing K S).2 v * _ = _
    rw [sLocalNormSection_snd_apply, one_mul]
  have harch : InfiniteAdeleRing.ringEquiv_mixedSpace K
        (((sLocalNormSection K S t * g₁.1 : SLocalIdeleGroup K S) :
          SLocalAdeleRing K S).1) *
        NumberField.mixedEmbedding K ((u : Kˣ) : K) =
      (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K ((u : Kˣ) : K)) := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((sLocalNormSection K S t : SLocalAdeleRing K S).1 * (g₁.1 : SLocalAdeleRing K S).1) * _ = _
    rw [ringEquiv_mixedSpace_sLocalNormSection_mul, smul_mul_assoc]
  rw [hfin, harch]

/-- For every `f : SLocalSchwartz K S`, the `S`-unit theta series `sLocalUnitTheta K S f` is
continuous on `SLocalIdeleGroup K S`. -/
theorem continuous_sLocalUnitTheta (f : SLocalSchwartz K S) :
    Continuous (sLocalUnitTheta K S f) := by
  obtain ⟨n, hn⟩ := f.exists_level
  let fL : SLocalSchwartzLevel K S n := ⟨f, hn⟩
  rw [show sLocalUnitTheta K S f =
      fun g : SLocalIdeleGroup K S ↦ ∑' u : SUnitGrp K S, sLocalUnitSummand K S f g u from
    funext fun g ↦ sLocalUnitTheta_def K S f g]
  rw [continuous_iff_continuousAt]; intro g₀
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds g₀
  let E : Set (sLocalIdeleNormOne K S) :=
    (fun g : SLocalIdeleGroup K S ↦ (sLocalNormOneProdEquiv K S g).1) '' V
  have hE_comp : IsCompact E :=
    hV_comp.image (continuous_fst.comp (sLocalNormOneProdEquiv K S).continuous)
  have hnormR_cont : Continuous fun g : SLocalIdeleGroup K S ↦
      ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp <| Units.continuous_val.comp (continuous_sLocalIdeleNorm K S)
  obtain ⟨g_min, _, hg_min⟩ :=
    hV_comp.exists_isMinOn ⟨g₀, mem_of_mem_nhds hV_nhds⟩ hnormR_cont.continuousOn
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE_comp
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE_comp n
  obtain ⟨w, hw_sum, hw_nn, hw_bd⟩ :=
    exists_sInteger_schwartz_weierstrass_majorant S M hc (sLocalIdeleNorm_pos g_min)
  refine (continuousOn_tsum (fun u ↦ (continuous_sLocalUnitSummand f u).continuousOn)
    (summable_unit_majorant_ext (levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) fL) hw_sum)
    fun u g hgV ↦ ?_).continuousAt hV_nhds
  let g₁ : sLocalIdeleNormOne K S := (sLocalNormOneProdEquiv K S g).1
  have hg_eq : g = sLocalNormSection K S (sLocalIdeleNorm K S g) * g₁.1 := by
    rw [coe_sLocalNormOneProdEquiv_fst, mul_comm, inv_mul_cancel_right]
  rw [hg_eq, sLocalUnitSummand_section_mul_eq]
  exact unit_weierstrass_dom_step fL g₁ (hg_min hgV)
    (fun x ↦ ((hbounds g₁ ⟨g, hgV, rfl⟩).2.2 x).1) (hM g₁ ⟨g, hgV, rfl⟩) hw_nn hw_bd u

/-- For every `f : SLocalSchwartz K S`, the descended `S`-unit theta function
`sLocalUnitThetaClass K S f` is continuous on `SLocalIdeleClassGroup K S`. -/
theorem continuous_sLocalUnitThetaClass (f : SLocalSchwartz K S) :
    Continuous (sLocalUnitThetaClass K S f) := by
  refine (QuotientGroup.isQuotientMap_mk (sUnitSubgroup K S)).continuous_iff.mpr ?_
  exact (continuous_sLocalUnitTheta f).congr fun g ↦ (sLocalUnitThetaClass_mk K S f g).symm

/-- **Radial Lie differentiation of `sLocalUnitTheta` along the canonical `1`-parameter section**:
for every `f : SLocalSchwartz K S`, `g₁ : sLocalIdeleNormOne K S`, and `t > 0`,
`d/dt [Θ^×_{K, S}(f)(s(t) g₁)] = t⁻¹ • Θ^×_{K, S}(sLocalLieDeriv f)(s(t) g₁)`. -/
theorem hasDerivAt_sLocalUnitTheta_section (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ sLocalUnitTheta K S f (sLocalNormSection K S (posRealOfPos s) * g₁.1))
      (t⁻¹ • sLocalUnitTheta K S (sLocalLieDeriv K S f)
        (sLocalNormSection K S (posRealOfPos t) * g₁.1)) t := by
  obtain ⟨n, hn⟩ := f.exists_level
  let Df : SLocalSchwartz K S := sLocalLieDeriv K S f
  let DfL : SLocalSchwartzLevel K S n := ⟨Df, sLocalLieDeriv_mem_level hn⟩
  let I : Set ℝ := Set.Ioo (t / 2) (t + 1)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have ht₀ : 0 < t / 2 := half_pos ht
  have hE : IsCompact ({g₁} : Set (sLocalIdeleNormOne K S)) := isCompact_singleton
  obtain ⟨c, _, hc, _, hbounds⟩ := exists_bounds_of_isCompact_sLocalIdeleNormOne hE
  obtain ⟨M, hM⟩ := exists_sIntegerBoundedSet_of_isCompact_sLocalIdeleNormOne hE n
  obtain ⟨w, hw_sum, hw_nn, hw_bd⟩ :=
    exists_sInteger_schwartz_weierstrass_majorant S M hc ht₀
  let G (u : SUnitGrp K S) (s : ℝ) : ℂ :=
    f.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K))
      ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K ((u : Kˣ) : K)))
  let G' (u : SUnitGrp K S) (s : ℝ) : ℂ :=
    s⁻¹ • Df.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
        algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K))
      ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) •
        (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
          NumberField.mixedEmbedding K ((u : Kˣ) : K)))
  have hderiv : ∀ u s, s ∈ I → HasDerivAt (G u) (G' u s) s := fun u s hs ↦ by
    simpa only [G, G', Df, sLocalLieDeriv_apply] using
      hasDerivAt_rpow_eval_arch_pure K _ _ (ht₀.trans hs.1)
  have hdom : ∀ u s, s ∈ I → ‖G' u s‖ ≤
      if h : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M then
        ((t / 2)⁻¹ * levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) DfL) *
          w ⟨((u : Kˣ) : K), h, (u : Kˣ).ne_zero⟩
      else 0 := fun u s hs ↦ by
    have hs_pos : 0 < s := ht₀.trans hs.1
    have hinv_le : s⁻¹ ≤ (t / 2)⁻¹ := inv_anti₀ ht₀ hs.1.le
    have hstep := unit_weierstrass_dom_step DfL g₁ hs.1.le
      (fun x ↦ ((hbounds g₁ (Set.mem_singleton g₁)).2.2 x).1) (hM g₁ (Set.mem_singleton g₁))
      hw_nn hw_bd u
    dsimp only [G']
    rw [_root_.norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    by_cases hmem : ((u : Kˣ) : K) ∈ sIntegerBoundedSet K S M
    · rw [dite_eq_left hmem] at hstep ⊢
      calc s⁻¹ * ‖Df.toFun _ _‖
          ≤ (t / 2)⁻¹ * (levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) DfL *
              w ⟨((u : Kˣ) : K), hmem, (u : Kˣ).ne_zero⟩) :=
            mul_le_mul hinv_le hstep (norm_nonneg _) (inv_nonneg.mpr ht₀.le)
        _ = ((t / 2)⁻¹ * levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) DfL) *
              w ⟨((u : Kˣ) : K), hmem, (u : Kˣ).ne_zero⟩ := by ring
    · rw [dite_eq_right hmem] at hstep ⊢
      have h0 : ‖Df.toFun (fun v : S ↦ (g₁.1 : SLocalAdeleRing K S).2 v *
            algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K))
          ((s ^ (Module.finrank ℚ K : ℝ)⁻¹) •
            (InfiniteAdeleRing.ringEquiv_mixedSpace K (g₁.1 : SLocalAdeleRing K S).1 *
              NumberField.mixedEmbedding K ((u : Kˣ) : K)))‖ = 0 :=
        le_antisymm hstep (norm_nonneg _)
      rw [h0, mul_zero]
  have hG0 : Summable fun u ↦ G u t :=
    (summable_sLocalUnitSummand K S f
      (sLocalNormSection K S (posRealOfPos t) * g₁.1)).congr fun u ↦ by
      dsimp only [G]; rw [sLocalUnitSummand_section_mul_eq, coe_posRealOfPos ht]
  have htsum_deriv : HasDerivAt (fun s ↦ ∑' u, G u s) (∑' u, G' u t) t :=
    hasDerivAt_tsum_of_isPreconnected
      (summable_unit_majorant_ext
        ((t / 2)⁻¹ * levelSchwartzSeminorm K S n (Module.finrank ℚ K + 1) DfL) hw_sum)
      isOpen_Ioo isPreconnected_Ioo hderiv hdom htI hG0 htI
  have heq_ev :
      (fun s : ℝ ↦ sLocalUnitTheta K S f (sLocalNormSection K S (posRealOfPos s) * g₁.1))
        =ᶠ[𝓝 t] fun s : ℝ ↦ ∑' u, G u s := by
    filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
    have hs_pos : 0 < s := ht₀.trans hs.1
    rw [sLocalUnitTheta_def]
    exact tsum_congr fun u ↦ by rw [sLocalUnitSummand_section_mul_eq, coe_posRealOfPos hs_pos]
  have hval : (∑' u, G' u t) =
      t⁻¹ • sLocalUnitTheta K S Df (sLocalNormSection K S (posRealOfPos t) * g₁.1) := by
    rw [sLocalUnitTheta_def, ← (summable_sLocalUnitSummand K S Df _).tsum_const_smul t⁻¹]
    exact tsum_congr fun u ↦ by
      dsimp only [G']; rw [sLocalUnitSummand_section_mul_eq, coe_posRealOfPos ht]
  exact (htsum_deriv.congr_of_eventuallyEq heq_ev).congr_deriv hval

/-- Rapid decay at `∞` along every ray `s(x) g₁` for `sLocalUnitTheta`. -/
theorem tendsto_rpow_smul_sLocalUnitTheta_section_zero (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) (ε : ℝ) :
    Tendsto
      (fun x : ℝ ↦ (x ^ ε : ℝ) •
        sLocalUnitTheta K S f (sLocalNormSection K S (posRealOfPos x) * g₁.1))
      atTop (𝓝 0) := by
  obtain ⟨n, hn⟩ := f.exists_level
  refine tendsto_rpow_smul_zero_of_rapid_decay fun N ↦ ?_
  obtain ⟨C, _, hC⟩ := exists_sLocalUnitTheta_level_large_t_bound K S n N
  exact ⟨C * levelSchwartzSeminorm K S n
    ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) ⟨f, hn⟩,
    fun x hx ↦ hC ⟨f, hn⟩ g₁ x hx⟩

/-- Radial multiplicative FTC inequality for the `S`-unit theta series: for every
`f : SLocalSchwartz K S`, `g₁ : sLocalIdeleNormOne K S`, `ε > 0`, and `t > 0`,
`‖Θ^×_{K, S}(f)(s(t) g₁)‖ * t ^ ε` is bounded by the `(0, ∞)` Mellin `L¹`-integrals of
`Θ^×_{K, S}(sLocalLieDeriv f)` and `Θ^×_{K, S}(f)`. -/
theorem norm_sLocalUnitTheta_mul_rpow_le_integral_Ioi (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ‖sLocalUnitTheta K S f (sLocalNormSection K S (posRealOfPos t) * g₁.1)‖ * t ^ ε ≤
      (∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalUnitTheta K S (sLocalLieDeriv K S f)
          (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1)) +
      ε * ∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalUnitTheta K S f
          (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ * x ^ (ε - 1) := by
  obtain ⟨n, hn⟩ := f.exists_level
  obtain ⟨_, _, hbound⟩ := exists_sLocalUnitTheta_level_integral_Ioi_bound K S n hε
  exact norm_mul_rpow_le_integral_Ioi_of_hasDerivAt hε
    (fun x hx ↦ hasDerivAt_sLocalUnitTheta_section f g₁ hx)
    (tendsto_rpow_smul_sLocalUnitTheta_section_zero f g₁ ε)
    (hbound ⟨sLocalLieDeriv K S f, sLocalLieDeriv_mem_level hn⟩ g₁).1
    (hbound ⟨f, hn⟩ g₁).1 ht

private lemma sLocalUnitThetaClass_incl_mk_mul_section (f : SLocalSchwartz K S)
    (g₁ : sLocalIdeleNormOne K S) (t : ℝ≥0ˣ) :
    sLocalUnitThetaClass K S f
        (sLocalNormOneInclusion K S (QuotientGroup.mk g₁) * sLocalClassNormSection K S t) =
      sLocalUnitTheta K S f (sLocalNormSection K S t * g₁.1) := by
  rw [sLocalNormOneInclusion_mk, sLocalClassNormSection_apply]
  change sLocalUnitThetaClass K S f
      (QuotientGroup.mk' (sUnitSubgroup K S) g₁.1 *
        QuotientGroup.mk' (sUnitSubgroup K S) (sLocalNormSection K S t)) = _
  rw [← map_mul, mul_comm]
  exact sLocalUnitThetaClass_mk K S f _

/-- **Radial Lie differentiation of the character-twisted `S`-unit theta function** along the
canonical `1`-parameter section `t ↦ s(t)`: for every `ω : J_{K, S}¹ →ₜ* ℂˣ`,
`f : SLocalSchwartz K S`, and `t > 0`,
`d/dt [Θ^×_{K, S, ω}(f)(s(t))] = t⁻¹ • Θ^×_{K, S, ω}(sLocalLieDeriv f)(s(t))`. -/
theorem hasDerivAt_sLocalUnitThetaChar_section (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ)
    (f : SLocalSchwartz K S) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ ↦ sLocalUnitThetaChar K S ω f (sLocalNormSection K S (posRealOfPos s)))
      (t⁻¹ • sLocalUnitThetaChar K S ω (sLocalLieDeriv K S f)
        (sLocalNormSection K S (posRealOfPos t))) t := by
  let Df : SLocalSchwartz K S := sLocalLieDeriv K S f
  let F : ℝ → SLocalNormOneClassGroup K S → ℂ := fun s h ↦
    sLocalUnitThetaClass K S f
      (sLocalNormOneInclusion K S h * QuotientGroup.mk (sLocalNormSection K S (posRealOfPos s))) *
      (ω h : ℂ)
  let F' : ℝ → SLocalNormOneClassGroup K S → ℂ := fun s h ↦
    s⁻¹ • (sLocalUnitThetaClass K S Df
      (sLocalNormOneInclusion K S h * QuotientGroup.mk (sLocalNormSection K S (posRealOfPos s))) *
      (ω h : ℂ))
  let I : Set ℝ := Set.Ioo (t / 2) (t + 1)
  have htI : t ∈ I := ⟨by linarith, by linarith⟩
  have ht₀ : 0 < t / 2 := half_pos ht
  have hcont_F (s : ℝ) : Continuous (F s) :=
    ((continuous_sLocalUnitThetaClass f).comp
      ((sLocalNormOneInclusion K S).continuous.mul continuous_const)).mul
      (Units.continuous_val.comp ω.continuous)
  have hcont_F' (s : ℝ) : Continuous (F' s) :=
    (((continuous_sLocalUnitThetaClass Df).comp
      ((sLocalNormOneInclusion K S).continuous.mul continuous_const)).mul
      (Units.continuous_val.comp ω.continuous)).const_smul s⁻¹
  obtain ⟨C, _, hC⟩ := sLocalUnitTheta_mul_rpow_le Df one_pos
  let B : ℝ := (t / 2)⁻¹ * (C * (t / 2)⁻¹)
  have hbound : ∀ᵐ h ∂(sLocalNormOneHaar K S), ∀ s ∈ I, ‖F' s h‖ ≤ B :=
    Filter.Eventually.of_forall fun h s hs ↦ by
      have hs0 : 0 < s := ht₀.trans hs.1
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective h
      have harg : sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
            QuotientGroup.mk (sLocalNormSection K S (posRealOfPos s)) =
          QuotientGroup.mk (sLocalNormSection K S (posRealOfPos s) * g₁.1) := by
        rw [sLocalNormOneInclusion_mk]
        change QuotientGroup.mk' (sUnitSubgroup K S) _ * QuotientGroup.mk' (sUnitSubgroup K S) _ =
          QuotientGroup.mk' (sUnitSubgroup K S) _
        rw [← map_mul, mul_comm]
      have hnorm_g : ((sLocalIdeleNorm K S
          (sLocalNormSection K S (posRealOfPos s) * g₁.1) : ℝ≥0) : ℝ) = s := by
        rw [map_mul, sLocalIdeleNorm_sLocalNormSection, mem_sLocalIdeleNormOne_iff.mp g₁.2,
          mul_one, coe_posRealOfPos hs0]
      have hC_nn : 0 ≤ C := (mul_nonneg (norm_nonneg _) hs0.le).trans
        ((hC (sLocalNormSection K S (posRealOfPos s) * g₁.1)).trans_eq'
          (by rw [hnorm_g, Real.rpow_one]))
      have hC1 : ‖sLocalUnitTheta K S Df (sLocalNormSection K S (posRealOfPos s) * g₁.1)‖ ≤
          C * s⁻¹ := by
        have h1 := hC (sLocalNormSection K S (posRealOfPos s) * g₁.1)
        rw [hnorm_g, Real.rpow_one] at h1
        exact (le_mul_inv_iff₀ hs0).mpr h1
      have hinv_le : s⁻¹ ≤ (t / 2)⁻¹ := inv_anti₀ ht₀ hs.1.le
      dsimp only [F', B]
      rw [harg, sLocalUnitThetaClass_mk, _root_.norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs0.le), norm_mul,
        norm_sLocalNormOneChar_eq_one ω _, mul_one]
      calc s⁻¹ * ‖sLocalUnitTheta K S Df (sLocalNormSection K S (posRealOfPos s) * g₁.1)‖
          ≤ s⁻¹ * (C * s⁻¹) := mul_le_mul_of_nonneg_left hC1 (inv_nonneg.mpr hs0.le)
        _ ≤ (t / 2)⁻¹ * (C * (t / 2)⁻¹) :=
            mul_le_mul hinv_le (mul_le_mul_of_nonneg_left hinv_le hC_nn)
              (mul_nonneg hC_nn (inv_nonneg.mpr hs0.le)) (inv_nonneg.mpr ht₀.le)
  have hdiff : ∀ᵐ h ∂(sLocalNormOneHaar K S), ∀ s ∈ I, HasDerivAt (F · h) (F' s h) s :=
    Filter.Eventually.of_forall fun h s hs ↦ by
      have hs0 : 0 < s := ht₀.trans hs.1
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective h
      have hF_eq : (fun x : ℝ ↦ F x (QuotientGroup.mk g₁)) =
          fun x : ℝ ↦ sLocalUnitTheta K S f (sLocalNormSection K S (posRealOfPos x) * g₁.1) *
            (ω (QuotientGroup.mk g₁) : ℂ) := by
        funext x; dsimp only [F]
        rw [← sLocalClassNormSection_apply, sLocalUnitThetaClass_incl_mk_mul_section]
      have hF'_eq : F' s (QuotientGroup.mk g₁) =
          (s⁻¹ • sLocalUnitTheta K S Df (sLocalNormSection K S (posRealOfPos s) * g₁.1)) *
            (ω (QuotientGroup.mk g₁) : ℂ) := by
        dsimp only [F']
        rw [← sLocalClassNormSection_apply, sLocalUnitThetaClass_incl_mk_mul_section,
          smul_mul_assoc]
      rw [hF_eq, hF'_eq]
      exact (hasDerivAt_sLocalUnitTheta_section f g₁ hs0).mul_const _
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sLocalNormOneHaar K S)
    (isOpen_Ioo.mem_nhds htI)
    (Filter.Eventually.of_forall fun s ↦ (hcont_F s).aestronglyMeasurable)
    ((hcont_F t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont_F' t).aestronglyMeasurable hbound (integrable_const B) hdiff).2
  have hmain' : HasDerivAt
      (fun s : ℝ ↦ sLocalUnitThetaChar K S ω f (sLocalNormSection K S (posRealOfPos s)))
      (∫ h : SLocalNormOneClassGroup K S, F' t h ∂(sLocalNormOneHaar K S)) t := by
    refine hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    exact sLocalUnitThetaChar_def K S ω f (sLocalNormSection K S (posRealOfPos s))
  have hval : ∫ h : SLocalNormOneClassGroup K S, F' t h ∂(sLocalNormOneHaar K S) =
      t⁻¹ • sLocalUnitThetaChar K S ω Df (sLocalNormSection K S (posRealOfPos t)) := by
    simp only [F', integral_smul, sLocalUnitThetaChar_def]
  exact hmain'.congr_deriv hval

/-- Radial multiplicative FTC inequality for the character-twisted `S`-unit theta function along
the canonical `1`-parameter section `t ↦ s(t)`. -/
theorem norm_sLocalUnitThetaChar_mul_rpow_le_integral_Ioi
    (ω : SLocalNormOneClassGroup K S →ₜ* ℂˣ) (f : SLocalSchwartz K S)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ‖sLocalUnitThetaChar K S ω f (sLocalNormSection K S (posRealOfPos t))‖ * t ^ ε ≤
      (∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalUnitThetaChar K S ω (sLocalLieDeriv K S f)
          (sLocalNormSection K S (posRealOfPos x))‖ * x ^ (ε - 1)) +
      ε * ∫ x in Set.Ioi (0 : ℝ),
        ‖sLocalUnitThetaChar K S ω f
          (sLocalNormSection K S (posRealOfPos x))‖ * x ^ (ε - 1) := by
  obtain ⟨n, hn⟩ := f.exists_level
  have hcont_ray (g : SLocalSchwartz K S) :
      ContinuousOn (fun x : ℝ ↦ sLocalUnitThetaChar K S ω g
        (sLocalNormSection K S (posRealOfPos x))) (Set.Ioi 0) := by
    refine ContinuousOn.congr ?_ (fun _ _ ↦ rfl)
    intro x hx
    exact (hasDerivAt_sLocalUnitThetaChar_section ω g
      (mem_Ioi.mp hx)).continuousAt.continuousWithinAt
  have hint_ray (g : SLocalSchwartz K S) (hg : g ∈ SLocalSchwartzLevel K S n) :
      IntegrableOn (fun x : ℝ ↦ (x ^ (ε - 1) : ℝ) •
        sLocalUnitThetaChar K S ω g (sLocalNormSection K S (posRealOfPos x)))
        (Set.Ioi 0) volume := by
    set N : ℕ := Nat.floor ε + 1
    have hN : ε < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one ε
    obtain ⟨C₁, _, hsmall⟩ := exists_sLocalUnitTheta_level_small_t_bound K S n hε
    obtain ⟨C₂, _, hlarge⟩ := exists_sLocalUnitTheta_level_large_t_bound K S n N
    let A₁ : ℝ := C₁ * (levelSchwartzSeminorm K S n 0 ⟨g, hg⟩ +
      levelSchwartzSeminorm K S n 1 ⟨g, hg⟩)
    let A₂ : ℝ := C₂ * levelSchwartzSeminorm K S n
      ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) ⟨g, hg⟩
    refine integrableOn_Ioi_rpow_sub_one_of_rpow_bounds (C₁ := A₁) (C₂ := A₂)
      one_pos (half_lt_self hε) hN
      ((hcont_ray g).aestronglyMeasurable measurableSet_Ioi)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [Real.rpow_neg hx.1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx.1 _)]
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hx.1 _)).mp <|
        norm_sLocalUnitThetaChar_le_of_forall_le K S ω g (t := posRealOfPos x)
          (fun g₁ ↦ (le_div_iff₀ (Real.rpow_pos_of_pos hx.1 _)).mpr
            (hsmall ⟨g, hg⟩ g₁ x hx.1 hx.2))
          (sLocalIdeleNorm_sLocalNormSection K S _)
    · exact norm_sLocalUnitThetaChar_le_of_forall_le K S ω g (t := posRealOfPos x)
        (fun g₁ ↦ hlarge ⟨g, hg⟩ g₁ x (mem_Ioi.mp hx).le)
        (sLocalIdeleNorm_sLocalNormSection K S _)
  have htop : Tendsto (fun x : ℝ ↦ (x ^ ε : ℝ) •
      sLocalUnitThetaChar K S ω f (sLocalNormSection K S (posRealOfPos x))) atTop (𝓝 0) := by
    refine tendsto_rpow_smul_zero_of_rapid_decay fun N ↦ ?_
    obtain ⟨C, _, hC⟩ := exists_sLocalUnitTheta_level_large_t_bound K S n N
    refine ⟨C * levelSchwartzSeminorm K S n
      ((N + 1) * Module.finrank ℚ K + Module.finrank ℚ K + 1) ⟨f, hn⟩, fun x hx ↦ ?_⟩
    exact norm_sLocalUnitThetaChar_le_of_forall_le K S ω f (t := posRealOfPos x)
      (fun g₁ ↦ hC ⟨f, hn⟩ g₁ x hx) (sLocalIdeleNorm_sLocalNormSection K S _)
  exact norm_mul_rpow_le_integral_Ioi_of_hasDerivAt hε
    (fun x hx ↦ hasDerivAt_sLocalUnitThetaChar_section ω f hx) htop
    (hint_ray (sLocalLieDeriv K S f) (sLocalLieDeriv_mem_level hn))
    (hint_ray f hn) ht

end UnitThetaDifferentiation

/-! ### Section 3: Weighted `L¹(J_{K, S}, μ_{K, S})` operators and Montel uniformity -/

section UnitThetaL1Operators

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The globally weighted `S`-unit theta function `c ↦ |c|_{K, S}^ε • Θ^×_{K, S}(f)(c)` on
`J_{K, S}`. -/
def unitThetaWeightedFull (ε : ℝ) (f : SLocalSchwartz K S) (c : SLocalIdeleClassGroup K S) : ℂ :=
  ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε • sLocalUnitThetaClass K S f c

/-- The weighted tail function `c ↦ 1_{|c| ≥ T} |c|_{K, S}^ε • Θ^×_{K, S}(f)(c)` on `J_{K, S}`. -/
def unitThetaWeightedTail (T ε : ℝ) (f : SLocalSchwartz K S)
    (c : SLocalIdeleClassGroup K S) : ℂ :=
  if T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) then
    unitThetaWeightedFull K S ε f c
  else 0

variable {K S}

private lemma continuous_classNorm_real :
    Continuous fun c : SLocalIdeleClassGroup K S ↦ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) :=
  NNReal.continuous_coe.comp <| Units.continuous_val.comp (continuous_sLocalIdeleClassNorm K S)

private lemma continuous_unitThetaWeightedFull (ε : ℝ) (f : SLocalSchwartz K S) :
    Continuous (unitThetaWeightedFull K S ε f) :=
  ((continuous_classNorm_real (K := K) (S := S)).rpow_const fun c ↦
    Or.inl (sLocalIdeleClassNorm_pos c).ne').smul (continuous_sLocalUnitThetaClass f)

private lemma measurable_unitThetaWeightedTail (T ε : ℝ) (f : SLocalSchwartz K S) :
    Measurable (unitThetaWeightedTail K S T ε f) :=
  Measurable.ite (isClosed_le continuous_const continuous_classNorm_real).measurableSet
    (continuous_unitThetaWeightedFull ε f).measurable measurable_const

private lemma classNorm_incl_mul_section_pos (c₁ : SLocalNormOneClassGroup K S)
    {x : ℝ} (hx : 0 < x) :
    ((sLocalIdeleClassNorm K S
      (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x)) : ℝ≥0) : ℝ) =
      x := by
  rw [map_mul, sLocalIdeleClassNorm_sLocalNormOneInclusion,
    sLocalIdeleClassNorm_sLocalClassNormSection, one_mul, coe_posRealOfPos hx]

private lemma integrable_unitThetaWeightedFull {ε : ℝ} (hε : 0 < ε) (f : SLocalSchwartz K S) :
    Integrable (unitThetaWeightedFull K S ε f) (sLocalClassMeasure K S) := by
  obtain ⟨n, hn⟩ := f.exists_level
  let fL : SLocalSchwartzLevel K S n := ⟨f, hn⟩
  obtain ⟨C, _, hbound⟩ := exists_sLocalUnitTheta_level_integral_Ioi_bound K S n hε
  rw [integrable_sLocalClassMeasure_iff_prod]
  have hcont_prod : Continuous fun p : SLocalNormOneClassGroup K S × ℝ≥0ˣ ↦
      unitThetaWeightedFull K S ε f
        (sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2) :=
    (continuous_unitThetaWeightedFull ε f).comp <|
      ((sLocalNormOneInclusion K S).continuous.comp continuous_fst).mul
        ((sLocalClassNormSection K S).continuous.comp continuous_snd)
  rw [integrable_prod_iff hcont_prod.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun c₁ ↦ ?_, ?_⟩
  · rw [integrable_posRealHaar_iff]
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
    refine (hbound fL g₁).1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := mem_Ioi.mp hx
    dsimp only
    rw [unitThetaWeightedFull, classNorm_incl_mul_section_pos _ hx0,
      sLocalUnitThetaClass_incl_mk_mul_section, smul_smul]
    congr 1; rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]; ring_nf
  · have hmeas_int : Measurable fun p : SLocalNormOneClassGroup K S × ℝ ↦
        ‖sLocalUnitThetaClass K S f
          (sLocalNormOneInclusion K S p.1 *
            sLocalClassNormSection K S (posRealExpHomeomorph (Real.log p.2)))‖ * p.2 ^ (ε - 1) := by
      have hpos : Measurable fun x : ℝ ↦ posRealExpHomeomorph (Real.log x) :=
        posRealExpHomeomorph.continuous.measurable.comp Real.measurable_log
      have hmul : Measurable fun p : SLocalNormOneClassGroup K S × ℝ ↦
          sLocalNormOneInclusion K S p.1 *
            sLocalClassNormSection K S (posRealExpHomeomorph (Real.log p.2)) :=
        ((sLocalNormOneInclusion K S).continuous.measurable.comp measurable_fst).mul
          ((sLocalClassNormSection K S).continuous.measurable.comp (hpos.comp measurable_snd))
      exact ((continuous_sLocalUnitThetaClass f).measurable.comp hmul).norm.mul
        (measurable_snd.pow_const (ε - 1))
    have hsm : StronglyMeasurable fun c₁ : SLocalNormOneClassGroup K S ↦
        ∫ x in Set.Ioi (0 : ℝ),
          ‖sLocalUnitThetaClass K S f
            (sLocalNormOneInclusion K S c₁ *
              sLocalClassNormSection K S (posRealExpHomeomorph (Real.log x)))‖ * x ^ (ε - 1) :=
      hmeas_int.stronglyMeasurable.integral_prod_right'
    have hfun_eq : (fun c₁ : SLocalNormOneClassGroup K S ↦
        ∫ t : ℝ≥0ˣ, ‖unitThetaWeightedFull K S ε f
          (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S t)‖ ∂posRealHaar) =
        fun c₁ : SLocalNormOneClassGroup K S ↦
          ∫ x in Set.Ioi (0 : ℝ),
            ‖sLocalUnitThetaClass K S f
              (sLocalNormOneInclusion K S c₁ *
                sLocalClassNormSection K S (posRealExpHomeomorph (Real.log x)))‖ * x ^ (ε - 1) := by
      funext c₁; rw [integral_posRealHaar]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [unitThetaWeightedFull, classNorm_incl_mul_section_pos c₁ hx0, smul_eq_mul,
        _root_.norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), ← Real.exp_log hx0,
        posRealOfPos_exp, Real.exp_log hx0]
      calc x⁻¹ * (x ^ ε * ‖sLocalUnitThetaClass K S f _‖)
          = ‖sLocalUnitThetaClass K S f _‖ * (x ^ (-1 : ℝ) * x ^ ε) := by
            rw [Real.rpow_neg_one]; ring
        _ = ‖sLocalUnitThetaClass K S f _‖ * x ^ (ε - 1) := by
            rw [← Real.rpow_add hx0]; ring_nf
    let M : ℝ := C * (levelSchwartzSeminorm K S n 0 fL + levelSchwartzSeminorm K S n 1 fL +
      levelSchwartzSeminorm K S n
        ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) fL)
    refine Integrable.of_bound (hfun_eq ▸ hsm.aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun c₁ ↦ ?_)
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
    have hcongr : (∫ t : ℝ≥0ˣ, ‖unitThetaWeightedFull K S ε f
          (sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
            sLocalClassNormSection K S t)‖ ∂posRealHaar) =
        ∫ x in Set.Ioi (0 : ℝ),
          ‖sLocalUnitTheta K S fL.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
            x ^ (ε - 1) := by
      rw [integral_posRealHaar]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [unitThetaWeightedFull, classNorm_incl_mul_section_pos _ hx0,
        sLocalUnitThetaClass_incl_mk_mul_section, smul_eq_mul, _root_.norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc x⁻¹ * (x ^ ε * ‖sLocalUnitTheta K S fL.1 _‖)
          = ‖sLocalUnitTheta K S fL.1 _‖ * (x ^ (-1 : ℝ) * x ^ ε) := by
            rw [Real.rpow_neg_one]; ring
        _ = ‖sLocalUnitTheta K S fL.1 _‖ * x ^ (ε - 1) := by
            rw [← Real.rpow_add hx0]; ring_nf
    rw [hcongr, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mem_Ioi.mp hx).le _))]
    exact (hbound fL g₁).2

private lemma integrable_unitThetaWeightedTail {T ε : ℝ} (hε : 0 < ε) (f : SLocalSchwartz K S) :
    Integrable (unitThetaWeightedTail K S T ε f) (sLocalClassMeasure K S) := by
  refine (integrable_unitThetaWeightedFull hε f).mono
    (measurable_unitThetaWeightedTail T ε f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun c ↦ ?_)
  change ‖unitThetaWeightedTail K S T ε f c‖ ≤ ‖unitThetaWeightedFull K S ε f c‖
  dsimp only [unitThetaWeightedTail]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

/-- For `ε > 0` and any `f : SLocalSchwartz K S`, the globally weighted `S`-unit theta function
`unitThetaWeightedFull K S ε f` belongs to `L¹(J_{K, S}, μ_{K, S})`. -/
theorem memLp_one_unitThetaWeightedFull {ε : ℝ} (hε : 0 < ε) (f : SLocalSchwartz K S) :
    MemLp (unitThetaWeightedFull K S ε f) 1 (sLocalClassMeasure K S) :=
  memLp_one_iff_integrable.mpr (integrable_unitThetaWeightedFull hε f)

/-- For `T > 0`, `ε > 0`, and any `f : SLocalSchwartz K S`, the weighted tail function
`unitThetaWeightedTail K S T ε f` belongs to `L¹(J_{K, S}, μ_{K, S})`. -/
theorem memLp_one_unitThetaWeightedTail {T ε : ℝ} (_hT : 0 < T) (hε : 0 < ε)
    (f : SLocalSchwartz K S) :
    MemLp (unitThetaWeightedTail K S T ε f) 1 (sLocalClassMeasure K S) :=
  memLp_one_iff_integrable.mpr (integrable_unitThetaWeightedTail hε f)

private lemma integral_norm_unitThetaWeightedFull_level_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ f : SLocalSchwartzLevel K S n,
      ∫ c, ‖unitThetaWeightedFull K S ε f.1 c‖ ∂(sLocalClassMeasure K S) ≤
        C * (levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f +
          levelSchwartzSeminorm K S n
            ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f) := by
  obtain ⟨C, hC, hbound⟩ := exists_sLocalUnitTheta_level_integral_Ioi_bound K S n hε
  refine ⟨C, hC, fun f ↦ ?_⟩
  rw [integral_sLocalClassMeasure (integrable_unitThetaWeightedFull hε f.1).norm]
  let M : ℝ := C * (levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f +
    levelSchwartzSeminorm K S n
      ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f)
  have hle_pt : ∀ c₁ : SLocalNormOneClassGroup K S,
      (∫ x in Set.Ioi (0 : ℝ), x⁻¹ • ‖unitThetaWeightedFull K S ε f.1
        (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖) ≤ M := by
    intro c₁; obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective c₁
    have heq : (∫ x in Set.Ioi (0 : ℝ), x⁻¹ • ‖unitThetaWeightedFull K S ε f.1
          (sLocalNormOneInclusion K S (QuotientGroup.mk g₁) *
            sLocalClassNormSection K S (posRealOfPos x))‖) =
        ∫ x in Set.Ioi (0 : ℝ),
          ‖sLocalUnitTheta K S f.1 (sLocalNormSection K S (posRealOfPos x) * g₁.1)‖ *
            x ^ (ε - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [unitThetaWeightedFull, classNorm_incl_mul_section_pos _ hx0,
        sLocalUnitThetaClass_incl_mk_mul_section, smul_eq_mul, _root_.norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      calc x⁻¹ * (x ^ ε * ‖sLocalUnitTheta K S f.1 _‖)
          = ‖sLocalUnitTheta K S f.1 _‖ * (x ^ (-1 : ℝ) * x ^ ε) := by
            rw [Real.rpow_neg_one]; ring
        _ = ‖sLocalUnitTheta K S f.1 _‖ * x ^ (ε - 1) := by
            rw [← Real.rpow_add hx0]; ring_nf
    rw [heq]; exact (hbound f g₁).2
  have hint_outer : Integrable
      (fun c₁ : SLocalNormOneClassGroup K S ↦
        ∫ x in Set.Ioi (0 : ℝ), x⁻¹ • ‖unitThetaWeightedFull K S ε f.1
          (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖)
      (sLocalNormOneHaar K S) := by
    have hprod := (integrable_sLocalClassMeasure_iff_prod _).mp
      (integrable_unitThetaWeightedFull hε f.1).norm
    have hint1 := (integrable_prod_iff hprod.aestronglyMeasurable).mp hprod |>.2
    refine hint1.congr (Filter.Eventually.of_forall fun c₁ ↦ ?_)
    dsimp only; rw [integral_posRealHaar]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), smul_eq_mul]
  calc ∫ c₁, (∫ x in Set.Ioi (0 : ℝ), x⁻¹ • ‖unitThetaWeightedFull K S ε f.1
          (sLocalNormOneInclusion K S c₁ * sLocalClassNormSection K S (posRealOfPos x))‖)
        ∂(sLocalNormOneHaar K S)
      ≤ ∫ _c₁ : SLocalNormOneClassGroup K S, M ∂(sLocalNormOneHaar K S) :=
        integral_mono hint_outer (integrable_const M) hle_pt
    _ = M := by rw [integral_const, probReal_univ, one_smul]

private def unitThetaFullL1LM {ε : ℝ} (hε : 0 < ε) :
    SLocalSchwartz K S →ₗ[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) where
  toFun f := (memLp_one_unitThetaWeightedFull hε f).toLp (unitThetaWeightedFull K S ε f)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_one_unitThetaWeightedFull hε (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_one_unitThetaWeightedFull hε f₁).toLp _)
        ((memLp_one_unitThetaWeightedFull hε f₂).toLp _),
      (memLp_one_unitThetaWeightedFull hε f₁).coeFn_toLp,
      (memLp_one_unitThetaWeightedFull hε f₂).coeFn_toLp] with c hc12 hadd hc1 hc2
    rw [hc12, hadd, Pi.add_apply, hc1, hc2, unitThetaWeightedFull, unitThetaWeightedFull,
      unitThetaWeightedFull, sLocalUnitThetaClass_add, smul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_one_unitThetaWeightedFull hε (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_one_unitThetaWeightedFull hε f).toLp _),
      (memLp_one_unitThetaWeightedFull hε f).coeFn_toLp] with c hca hsm hc
    rw [hca, RingHom.id_apply, hsm, Pi.smul_apply, hc, unitThetaWeightedFull,
      unitThetaWeightedFull, sLocalUnitThetaClass_smul, smul_eq_mul, Complex.real_smul,
      Complex.real_smul]
    ring

private def unitThetaTailL1LM {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    SLocalSchwartz K S →ₗ[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) where
  toFun f := (memLp_one_unitThetaWeightedTail hT hε f).toLp (unitThetaWeightedTail K S T ε f)
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_one_unitThetaWeightedTail hT hε (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_one_unitThetaWeightedTail hT hε f₁).toLp _)
        ((memLp_one_unitThetaWeightedTail hT hε f₂).toLp _),
      (memLp_one_unitThetaWeightedTail hT hε f₁).coeFn_toLp,
      (memLp_one_unitThetaWeightedTail hT hε f₂).coeFn_toLp] with c hc12 hadd hc1 hc2
    rw [hc12, hadd, Pi.add_apply, hc1, hc2]
    simp only [unitThetaWeightedTail, unitThetaWeightedFull]
    split_ifs
    · rw [sLocalUnitThetaClass_add, smul_add]
    · simp
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_one_unitThetaWeightedTail hT hε (a • f)).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_one_unitThetaWeightedTail hT hε f).toLp _),
      (memLp_one_unitThetaWeightedTail hT hε f).coeFn_toLp] with c hca hsm hc
    rw [hca, RingHom.id_apply, hsm, Pi.smul_apply, hc]
    simp only [unitThetaWeightedTail, unitThetaWeightedFull]
    split_ifs
    · rw [sLocalUnitThetaClass_smul, smul_eq_mul, Complex.real_smul, Complex.real_smul]; ring
    · simp

private lemma norm_unitThetaFullL1LM_eq {ε : ℝ} (hε : 0 < ε) (f : SLocalSchwartz K S) :
    ‖unitThetaFullL1LM hε f‖ =
      ∫ c, ‖sLocalUnitThetaClass K S f c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε
        ∂(sLocalClassMeasure K S) := by
  rw [unitThetaFullL1LM, LinearMap.coe_mk, AddHom.coe_mk, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one_unitThetaWeightedFull hε f).coeFn_toLp] with c hc
  rw [hc, unitThetaWeightedFull, _root_.norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleClassNorm_pos c).le _), mul_comm]

private lemma norm_unitThetaTailL1LM_eq {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (f : SLocalSchwartz K S) :
    ‖unitThetaTailL1LM hT hε f‖ =
      ∫ c in {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)},
        ‖sLocalUnitThetaClass K S f c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε
        ∂(sLocalClassMeasure K S) := by
  have hind : (fun c : SLocalIdeleClassGroup K S ↦ ‖unitThetaWeightedTail K S T ε f c‖) =
      Set.indicator {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)}
        (fun c ↦ ‖sLocalUnitThetaClass K S f c‖ *
          ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε) := by
    funext c
    by_cases hc : T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)
    · rw [Set.indicator_of_mem hc, unitThetaWeightedTail, ite_eq_left hc, unitThetaWeightedFull,
        _root_.norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleClassNorm_pos c).le _),
        mul_comm]
    · rw [Set.indicator_of_notMem hc, unitThetaWeightedTail, ite_eq_right hc, norm_zero]
  rw [← integral_indicator (isClosed_le continuous_const continuous_classNorm_real).measurableSet,
    ← hind, unitThetaTailL1LM, LinearMap.coe_mk, AddHom.coe_mk, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_one_unitThetaWeightedTail hT hε f).coeFn_toLp] with c hc
  rw [hc]

private lemma continuous_of_level_norm_le {ε : ℝ}
    (L : SLocalSchwartz K S →ₗ[ℂ] Lp ℂ 1 (sLocalClassMeasure K S))
    (hbound : ∀ n : ℕ, ∃ C ≥ 0, ∀ f : SLocalSchwartzLevel K S n,
      ‖L f.1‖ ≤ C * (levelSchwartzSeminorm K S n 0 f + levelSchwartzSeminorm K S n 1 f +
        levelSchwartzSeminorm K S n
          ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) f)) :
    Continuous L := by
  have htop := topologicalSpace_eq_finalLocallyConvexTopology_level K S
  change @Continuous (SLocalSchwartz K S) (Lp ℂ 1 (sLocalClassMeasure K S))
    (instUniformSpaceSLocalSchwartz K S).toTopologicalSpace inferInstance L
  rw [htop, TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
  intro n
  let Ln : SLocalSchwartzLevel K S n →ₗ[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) :=
    L.comp (SLocalSchwartzLevel K S n).subtype
  change Continuous Ln
  refine continuous_of_continuousAt_zero Ln.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  obtain ⟨C, _, hC⟩ := hbound n
  let p : SLocalSchwartzLevel K S n → ℝ := fun g ↦
    C * (levelSchwartzSeminorm K S n 0 g + levelSchwartzSeminorm K S n 1 g +
      levelSchwartzSeminorm K S n
        ((Nat.floor ε + 2) * Module.finrank ℚ K + Module.finrank ℚ K + 1) g)
  have hp_cont : Continuous p :=
    continuous_const.mul <|
      ((continuous_levelSchwartzSeminorm n 0).add
        (continuous_levelSchwartzSeminorm n 1)).add (continuous_levelSchwartzSeminorm n _)
  have hp0 : p 0 = 0 := by
    dsimp only [p]
    rw [levelSchwartzSeminorm_zero, levelSchwartzSeminorm_zero, levelSchwartzSeminorm_zero]; ring
  exact squeeze_zero_norm (fun g ↦ hC g) (hp0 ▸ hp_cont.tendsto 0)

variable (K S) in
/-- The continuous `ℂ`-linear weighted global `L¹` operator
`f ↦ (c ↦ |c|_{K, S}^ε Θ^×_{K, S}(f)(c))` from the strict LF-space `SLocalSchwartz K S` into
`L¹(J_{K, S}, μ_{K, S})`. -/
def unitThetaFullL1CLM {ε : ℝ} (hε : 0 < ε) :
    SLocalSchwartz K S →L[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) where
  toLinearMap := unitThetaFullL1LM hε
  cont := continuous_of_level_norm_le (ε := ε) (unitThetaFullL1LM hε) fun n ↦ by
    obtain ⟨C, hC, hle⟩ :=
      integral_norm_unitThetaWeightedFull_level_le (K := K) (S := S) (n := n) hε
    refine ⟨C, hC, fun f ↦ ?_⟩
    rw [norm_unitThetaFullL1LM_eq]
    have heq : (∫ c, ‖sLocalUnitThetaClass K S f.1 c‖ *
          ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε ∂(sLocalClassMeasure K S)) =
        ∫ c, ‖unitThetaWeightedFull K S ε f.1 c‖ ∂(sLocalClassMeasure K S) := by
      refine integral_congr_ae <| Filter.Eventually.of_forall fun c ↦ ?_
      change _ = ‖((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε • sLocalUnitThetaClass K S f.1 c‖
      rw [_root_.norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (sLocalIdeleClassNorm_pos c).le _), mul_comm]
    rw [heq]; exact hle f

/-- Exact `L¹`-norm formula for `unitThetaFullL1CLM K S hε f`. -/
theorem norm_unitThetaFullL1CLM_eq {ε : ℝ} (hε : 0 < ε) (f : SLocalSchwartz K S) :
    ‖unitThetaFullL1CLM K S hε f‖ =
      ∫ c, ‖sLocalUnitThetaClass K S f c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε
        ∂(sLocalClassMeasure K S) :=
  norm_unitThetaFullL1LM_eq hε f

/-- Uniform global `L¹`-norm boundedness of `unitThetaFullL1CLM` on every von Neumann bounded
family `B ⊆ SLocalSchwartz K S`. -/
theorem bddAbove_unitThetaFullL1CLM_of_isVonNBounded {ε : ℝ} (hε : 0 < ε)
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C ≥ 0, ∀ f ∈ B, ‖unitThetaFullL1CLM K S hε f‖ ≤ C :=
  bddAbove_norm_image_of_isVonNBounded_clm (unitThetaFullL1CLM K S hε) hB

variable (K S) in
/-- The continuous `ℂ`-linear weighted tail operator
`f ↦ (c ↦ 1_{|c| ≥ T} |c|_{K, S}^ε Θ^×_{K, S}(f)(c))` from the strict LF-space
`SLocalSchwartz K S` into `L¹(J_{K, S}, μ_{K, S})`. -/
def unitThetaTailL1CLM {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    SLocalSchwartz K S →L[ℂ] Lp ℂ 1 (sLocalClassMeasure K S) where
  toLinearMap := unitThetaTailL1LM hT hε
  cont := continuous_of_level_norm_le (ε := ε) (unitThetaTailL1LM hT hε) fun n ↦ by
    obtain ⟨C, hC, hle⟩ :=
      integral_norm_unitThetaWeightedFull_level_le (K := K) (S := S) (n := n) hε
    refine ⟨C, hC, fun f ↦ ?_⟩
    have htail_le : ‖unitThetaTailL1LM hT hε f.1‖ ≤
        ∫ c, ‖unitThetaWeightedFull K S ε f.1 c‖ ∂(sLocalClassMeasure K S) := by
      rw [unitThetaTailL1LM, LinearMap.coe_mk, AddHom.coe_mk, L1.norm_eq_integral_norm]
      have hint_t := (integrable_unitThetaWeightedTail (T := T) hε f.1).norm
      have hcongr : ∫ c, ‖(memLp_one_unitThetaWeightedTail hT hε f.1).toLp
            (unitThetaWeightedTail K S T ε f.1) c‖ ∂(sLocalClassMeasure K S) =
          ∫ c, ‖unitThetaWeightedTail K S T ε f.1 c‖ ∂(sLocalClassMeasure K S) := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_one_unitThetaWeightedTail hT hε f.1).coeFn_toLp] with c hc
        rw [hc]
      rw [hcongr]
      refine integral_mono hint_t (integrable_unitThetaWeightedFull hε f.1).norm fun c ↦ ?_
      change ‖unitThetaWeightedTail K S T ε f.1 c‖ ≤ ‖unitThetaWeightedFull K S ε f.1 c‖
      dsimp only [unitThetaWeightedTail]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    exact htail_le.trans (hle f)

/-- Exact `L¹`-norm formula for `unitThetaTailL1CLM K S hT hε f`. -/
theorem norm_unitThetaTailL1CLM_eq {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (f : SLocalSchwartz K S) :
    ‖unitThetaTailL1CLM K S hT hε f‖ =
      ∫ c in {c | T ≤ ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ)},
        ‖sLocalUnitThetaClass K S f c‖ * ((sLocalIdeleClassNorm K S c : ℝ≥0) : ℝ) ^ ε
        ∂(sLocalClassMeasure K S) :=
  norm_unitThetaTailL1LM_eq hT hε f

/-- Uniform `L¹`-norm boundedness of `unitThetaTailL1CLM` on every von Neumann bounded family
`B ⊆ SLocalSchwartz K S`. -/
theorem bddAbove_unitThetaTailL1CLM_of_isVonNBounded {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {B : Set (SLocalSchwartz K S)} (hB : Bornology.IsVonNBounded ℂ B) :
    ∃ C ≥ 0, ∀ f ∈ B, ‖unitThetaTailL1CLM K S hT hε f‖ ≤ C :=
  bddAbove_norm_image_of_isVonNBounded_clm (unitThetaTailL1CLM K S hT hε) hB

end UnitThetaL1Operators

/-! ### Section 4: Positive-rank non-vacuity and sharpness of `ε > 0` on `(ℚ, {v₂})` -/

section PositiveRankSharpness

/-- The `2`-adic height-one prime of `𝓞 ℚ`. -/
def ratTwoPlace : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

private def ratTwoUnit :
    (({ratTwoPlace} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ :=
  ⟨Units.mk0 (2 : ℚ) two_ne_zero, fun v hv ↦ by
    have hvne : v ≠ ratTwoPlace := by
      simpa only [Finset.coe_singleton, Set.mem_singleton_iff] using hv
    have hpne : ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : Nat.Primes) : ℕ) ≠ 2 := by
      intro h2
      apply hvne
      have heq : Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v = ⟨2, Nat.prime_two⟩ :=
        Subtype.ext h2
      simpa [ratTwoPlace] using congrArg (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm heq
    change HeightOneSpectrum.valuation ℚ v (2 : ℚ) = 1
    rw [Rat.HeightOneSpectrum.valuation_eq_one_iff_padicValRat_eq_zero
      v (by norm_num : (2 : ℚ) ≠ 0)]
    have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    have : Fact ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v :
        Nat.Primes) : ℕ).Prime :=
      ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v).2⟩
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat, Nat.cast_eq_zero]
    exact multiplicity_primes hpne⟩

private lemma ratTwoUnit_pow_val (k : ℕ) :
    (((ratTwoUnit ^ k : (({ratTwoPlace} : Finset (HeightOneSpectrum (𝓞 ℚ))) :
      Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ) : ℚˣ) : ℚ) = (2 : ℚ) ^ k := by
  change (((ratTwoUnit : ℚˣ) ^ k : ℚˣ) : ℚ) = (2 : ℚ) ^ k
  rw [Units.val_pow_eq_pow_val]; rfl

private lemma ratTwoUnit_pow_injective :
    Function.Injective (fun k : ℕ ↦ ratTwoUnit ^ k) := fun k₁ k₂ h ↦ by
  have hval : (2 : ℚ) ^ k₁ = (2 : ℚ) ^ k₂ := by
    rw [← ratTwoUnit_pow_val k₁, ← ratTwoUnit_pow_val k₂]
    exact congrArg (fun u : SUnitGrp ℚ {ratTwoPlace} ↦ ((u : ℚˣ) : ℚ)) h
  exact Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast hval)

private lemma ratTwo_summand_re_nonneg (g : SLocalIdeleGroup ℚ {ratTwoPlace})
    (u : SUnitGrp ℚ {ratTwoPlace}) :
    0 ≤ (sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g u).re := by
  rw [sLocalUnitSummand_def, SLocalSchwartz.evalAt_apply]
  change 0 ≤ ((if _ ∈ sLocalCompactSubgroup ℚ {ratTwoPlace} 0 then
    TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one) else 0) _).re
  split_ifs
  · rw [TauCeti.LFunctions.archGaussianSchwartz_apply]
    exact (TauCeti.LFunctions.archGaussian_re_pos _ _).le
  · simp

private lemma ratTwo_finAct_pow_mem (t : ℝ) (k : ℕ) :
    (fun v : ({ratTwoPlace} : Finset (HeightOneSpectrum (𝓞 ℚ))) ↦
      ((sLocalNormSection ℚ {ratTwoPlace} (posRealOfPos t) :
          SLocalAdeleRing ℚ {ratTwoPlace}).2 v) *
        (2 : v.1.adicCompletion ℚ) ^ k) ∈
      sLocalCompactSubgroup ℚ {ratTwoPlace} 0 := by
  intro v
  change Valued.v (((sLocalNormSection ℚ {ratTwoPlace} (posRealOfPos t) :
          SLocalAdeleRing ℚ {ratTwoPlace}).2 v) *
        (2 : v.1.adicCompletion ℚ) ^ k) ≤
    WithZero.exp (-(0 : ℤ))
  rw [sLocalNormSection_snd_apply, one_mul, neg_zero, WithZero.exp_zero, map_pow]
  have h2 : Valued.v (2 : v.1.adicCompletion ℚ) ≤ 1 := by
    rw [show (2 : v.1.adicCompletion ℚ) = 1 + 1 by norm_num]
    exact (Valued.v.map_add 1 1).trans (by simp)
  exact pow_le_one' h2 k

/-- **Explicit linear-in-`log(t⁻¹)` lower bound on `(ℚ, {v₂})`**: for every `N : ℕ`, the Gaussian
`{v₂}`-unit theta series evaluated at `g = s(2⁻ᴺ)` (of `{v₂}`-local idele norm `2⁻ᴺ`) has real
part at least `(N + 1) * exp (-π)`. -/
theorem rat_two_unitTheta_lower_bound (N : ℕ) :
    ((N + 1 : ℕ) : ℝ) * Real.exp (-Real.pi) ≤
      (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace})
        (sLocalNormSection ℚ {ratTwoPlace} (posRealOfPos (((2 : ℝ) ^ N)⁻¹)))).re := by
  set t : ℝ := ((2 : ℝ) ^ N)⁻¹
  have ht0 : 0 < t := by positivity
  let g : SLocalIdeleGroup ℚ {ratTwoPlace} := sLocalNormSection ℚ {ratTwoPlace} (posRealOfPos t)
  have hsum := summable_sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g
  have hre_sum := Complex.reCLM.summable hsum
  have hre_eq : (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g).re =
      ∑' u : SUnitGrp ℚ {ratTwoPlace},
        (sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g u).re := by
    rw [sLocalUnitTheta_def]
    exact Complex.reCLM.map_tsum hsum
  let J : Finset (SUnitGrp ℚ {ratTwoPlace}) :=
    (Finset.range (N + 1)).image (fun k : ℕ ↦ ratTwoUnit ^ k)
  have hterm : ∀ k ∈ Finset.range (N + 1),
      Real.exp (-Real.pi) ≤
        (sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g
          (ratTwoUnit ^ k)).re := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hval : sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g
          (ratTwoUnit ^ k) =
        TauCeti.LFunctions.archGaussian (K := ℚ) 1
          ((t : ℝ) • mixedEmbedding ℚ ((2 : ℚ) ^ k)) := by
      rw [sLocalUnitSummand_def, SLocalSchwartz.evalAt_apply, ratTwoUnit_pow_val k]
      simp_rw [map_pow, map_ofNat]
      have hgauss : (gaussianSLocalSchwartz ℚ {ratTwoPlace}).toFun
          (fun v : ({ratTwoPlace} : Finset (HeightOneSpectrum (𝓞 ℚ))) ↦
            (g : SLocalAdeleRing ℚ {ratTwoPlace}).2 v * (2 : v.1.adicCompletion ℚ) ^ k) =
          TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one) := by
        change (if _ ∈ sLocalCompactSubgroup ℚ {ratTwoPlace} 0 then
          TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one) else 0) = _
        exact ite_eq_left (ratTwo_finAct_pow_mem t k)
      have harch : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
          (g : SLocalAdeleRing ℚ {ratTwoPlace}).1 * (2 : mixedSpace ℚ) ^ k =
          t • mixedEmbedding ℚ ((2 : ℚ) ^ k) := by
        have hfst : InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
            (g : SLocalAdeleRing ℚ {ratTwoPlace}).1 =
            t • (1 : mixedSpace ℚ) := by
          have hmul := ringEquiv_mixedSpace_sLocalNormSection_mul (K := ℚ) {ratTwoPlace}
            (posRealOfPos t) 1
          change InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
              ((sLocalNormSection ℚ {ratTwoPlace} (posRealOfPos t) :
                  SLocalAdeleRing ℚ {ratTwoPlace}).1 * 1) = _ at hmul
          rw [mul_one, map_one, coe_posRealOfPos ht0, Module.finrank_self, Nat.cast_one,
            inv_one, Real.rpow_one] at hmul
          exact hmul
        rw [hfst, smul_mul_assoc, one_mul, map_pow, map_ofNat]
      calc ((gaussianSLocalSchwartz ℚ {ratTwoPlace}).toFun
              (fun v : ({ratTwoPlace} : Finset (HeightOneSpectrum (𝓞 ℚ))) ↦
                (g : SLocalAdeleRing ℚ {ratTwoPlace}).2 v * (2 : v.1.adicCompletion ℚ) ^ k))
            (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
              (g : SLocalAdeleRing ℚ {ratTwoPlace}).1 * (2 : mixedSpace ℚ) ^ k)
          = (TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one))
              (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
                (g : SLocalAdeleRing ℚ {ratTwoPlace}).1 * (2 : mixedSpace ℚ) ^ k) :=
              congrFun (congrArg DFunLike.coe hgauss) _
        _ = (TauCeti.LFunctions.archGaussianSchwartz (K := ℚ) 1 (fun _ ↦ zero_lt_one))
              (t • mixedEmbedding ℚ ((2 : ℚ) ^ k)) := congrArg _ harch
        _ = TauCeti.LFunctions.archGaussian (K := ℚ) 1 (t • mixedEmbedding ℚ ((2 : ℚ) ^ k)) :=
              TauCeti.LFunctions.archGaussianSchwartz_apply _ _ _
        _ = TauCeti.LFunctions.archGaussian (K := ℚ) 1 (t • (2 : mixedSpace ℚ) ^ k) := by
              rw [map_pow, map_ofNat]
    rw [hval, TauCeti.LFunctions.archGaussian_apply, Complex.ofReal_re]
    refine Real.exp_le_exp.mpr ?_
    have hsum_le : ∑ w : InfinitePlace ℚ,
        (1 : realSpace ℚ) w * normAtPlace w (t • mixedEmbedding ℚ ((2 : ℚ) ^ k)) ^ 2 ≤ 1 := by
      rw [Fintype.sum_subsingleton _ Rat.infinitePlace, Pi.one_apply, one_mul,
        normAtPlace_smul, normAtPlace_apply, abs_of_pos ht0]
      have hrat : Rat.infinitePlace ((2 : ℚ) ^ k) = (2 : ℝ) ^ k := by
        rw [Rat.infinitePlace_apply, abs_of_nonneg (by positivity)]
        norm_cast
      rw [hrat]
      have hle1 : t * (2 : ℝ) ^ k ≤ 1 := by
        dsimp only [t]
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact pow_le_pow_right₀ (by norm_num) hkN
      exact pow_le_one₀ (mul_nonneg ht0.le (by positivity)) hle1
    nlinarith [Real.pi_pos]
  rw [hre_eq]
  calc ((N + 1 : ℕ) : ℝ) * Real.exp (-Real.pi)
      = ∑ _k ∈ Finset.range (N + 1), Real.exp (-Real.pi) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g
            (ratTwoUnit ^ k)).re := Finset.sum_le_sum hterm
    _ = ∑ u ∈ J,
          (sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g u).re := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ ratTwoUnit_pow_injective h]
    _ ≤ ∑' u : SUnitGrp ℚ {ratTwoPlace},
          (sLocalUnitSummand ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g u).re :=
        hre_sum.sum_le_tsum J fun u _ ↦ ratTwo_summand_re_nonneg g u

/-- **Sharpness of `ε > 0` for `S`-unit theta growth**: on `K = ℚ` with `S = {v₂}` (where the
`S`-unit rank is `1`), the Gaussian `{v₂}`-unit theta series is unbounded along `|g|_{ℚ, {v₂}} → 0⁺`
and therefore is NOT `O(1)` as `|g|_{ℚ, {v₂}} → 0⁺`. -/
theorem not_isBigO_one_sLocalUnitTheta_rat_two :
    ¬ (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace})
        =O[Filter.comap (fun g ↦ ((sLocalIdeleNorm ℚ {ratTwoPlace} g : ℝ≥0) : ℝ)) (𝓝[>] 0)]
        (fun _ ↦ (1 : ℝ))) := by
  intro hbig
  rw [isBigO_iff] at hbig
  obtain ⟨C, hEv⟩ := hbig
  rw [Filter.eventually_comap, eventually_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hEv
  obtain ⟨U, hU, hball⟩ := hEv
  obtain ⟨δ, hδ, hUball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (δ⁻¹)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max C 0 / Real.exp (-Real.pi))
  let N : ℕ := max N₁ N₂
  have hpow_gt : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast Nat.lt_two_pow_self (n := N)
  have h2N_gt : δ⁻¹ < (2 : ℝ) ^ N :=
    lt_trans hN₁ (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left N₁ N₂)) hpow_gt)
  set t : ℝ := ((2 : ℝ) ^ N)⁻¹
  have ht0 : 0 < t := by positivity
  have ht_lt_δ : t < δ := by
    have := inv_strictAnti₀ (inv_pos.mpr hδ) h2N_gt
    rwa [inv_inv] at this
  let g : SLocalIdeleGroup ℚ {ratTwoPlace} :=
    sLocalNormSection ℚ {ratTwoPlace} (posRealOfPos t)
  have hnorm_g : ((sLocalIdeleNorm ℚ {ratTwoPlace} g : ℝ≥0) : ℝ) = t := by
    rw [sLocalIdeleNorm_sLocalNormSection, coe_posRealOfPos ht0]
  have htU : t ∈ U :=
    hUball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht_lt_δ)
  have hbound := hball ⟨htU, ht0⟩ g hnorm_g
  rw [norm_one, mul_one] at hbound
  have hlow := rat_two_unitTheta_lower_bound N
  have hre_le : (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g).re ≤
      ‖sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g‖ :=
    Complex.re_le_norm _
  have hN2_le : max C 0 < ((N + 1 : ℕ) : ℝ) * Real.exp (-Real.pi) := by
    have h1 : max C 0 / Real.exp (-Real.pi) < ((N + 1 : ℕ) : ℝ) := by
      have : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right N₁ N₂)
      push_cast; linarith
    exact (div_lt_iff₀ (Real.exp_pos _)).mp h1
  linarith [le_max_left C 0]

/-- **Positive-rank non-vacuity and sharpness witness on `(ℚ, {v₂})`**: the `{v₂}`-unit group has
positive rank `1`, the Gaussian `{v₂}`-unit theta series is strictly positive at `g = 1`, its
weighted `L¹` tail operator at `(T, ε) = (1/2, 1/2)` has strictly positive norm, it satisfies the
`|g|^{1/2}` uniform growth bound with a strictly positive constant, and it is genuinely unbounded
at `ε = 0` as `|g|_{ℚ, {v₂}} → 0⁺`. -/
theorem rat_two_unitTheta_positive_rank_nonvacuity :
    NumberField.Units.rank ℚ + ({ratTwoPlace} : Finset (HeightOneSpectrum (𝓞 ℚ))).card = 1 ∧
      0 < (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) 1).re ∧
      0 < ‖unitThetaTailL1CLM ℚ {ratTwoPlace} (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (gaussianSLocalSchwartz ℚ {ratTwoPlace})‖ ∧
      ¬ (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace})
        =O[Filter.comap (fun g ↦ ((sLocalIdeleNorm ℚ {ratTwoPlace} g : ℝ≥0) : ℝ)) (𝓝[>] 0)]
        (fun _ ↦ (1 : ℝ))) ∧
      ∃ C > (0 : ℝ), ∀ g : SLocalIdeleGroup ℚ {ratTwoPlace},
        ‖sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) g‖ *
          ((sLocalIdeleNorm ℚ {ratTwoPlace} g : ℝ≥0) : ℝ) ^ (1 / 2 : ℝ) ≤ C := by
  have hrank : NumberField.Units.rank ℚ +
      ({ratTwoPlace} : Finset (HeightOneSpectrum (𝓞 ℚ))).card = 1 := by
    rw [Finset.card_singleton, NumberField.Units.rank]
    have hcard : Fintype.card (InfinitePlace ℚ) = 1 := Fintype.card_unique
    omega
  have hlow0 : Real.exp (-Real.pi) ≤
      (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) 1).re := by
    have h := rat_two_unitTheta_lower_bound 0
    have hs1 : sLocalNormSection ℚ {ratTwoPlace} (posRealOfPos (((2 : ℝ) ^ 0)⁻¹)) = 1 := by
      have : posRealOfPos (((2 : ℝ) ^ 0)⁻¹) = 1 := by
        apply Units.ext; apply NNReal.eq; rw [coe_posRealOfPos (by norm_num)]; norm_num
      rw [this, map_one]
    simpa [hs1] using h
  have hpos : 0 < (sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) 1).re :=
    (Real.exp_pos _).trans_le hlow0
  have hne : sLocalUnitTheta ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) 1 ≠ 0 :=
    fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos
  have hT : (0 : ℝ) < 1 / 2 := by norm_num
  have htail_pos :
      0 < ‖unitThetaTailL1CLM ℚ {ratTwoPlace} hT hT (gaussianSLocalSchwartz ℚ {ratTwoPlace})‖ := by
    rw [unitThetaTailL1CLM, ContinuousLinearMap.coe_mk', unitThetaTailL1LM, LinearMap.coe_mk,
      AddHom.coe_mk, L1.norm_eq_integral_norm]
    have hcongr : ∫ c, ‖(memLp_one_unitThetaWeightedTail hT hT
          (gaussianSLocalSchwartz ℚ {ratTwoPlace})).toLp _ c‖
          ∂(sLocalClassMeasure ℚ {ratTwoPlace}) =
        ∫ c, ‖unitThetaWeightedTail ℚ {ratTwoPlace} (1 / 2) (1 / 2)
          (gaussianSLocalSchwartz ℚ {ratTwoPlace}) c‖ ∂(sLocalClassMeasure ℚ {ratTwoPlace}) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_one_unitThetaWeightedTail hT hT
        (gaussianSLocalSchwartz ℚ {ratTwoPlace})).coeFn_toLp] with c hc
      rw [hc]
    rw [hcongr, integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _)
      (integrable_unitThetaWeightedTail (T := 1 / 2) hT _).norm]
    let U : Set (SLocalIdeleClassGroup ℚ {ratTwoPlace}) :=
      {c | (1 / 2 : ℝ) < ((sLocalIdeleClassNorm ℚ {ratTwoPlace} c : ℝ≥0) : ℝ)} ∩
      {c | 0 < ‖sLocalUnitThetaClass ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace}) c‖}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const continuous_classNorm_real).inter
        (isOpen_lt continuous_const
          (continuous_norm.comp (continuous_sLocalUnitThetaClass _)))
    have h1U : (1 : SLocalIdeleClassGroup ℚ {ratTwoPlace}) ∈ U := by
      refine ⟨?_, ?_⟩
      · change (1 / 2 : ℝ) < ((sLocalIdeleClassNorm ℚ {ratTwoPlace} 1 : ℝ≥0) : ℝ)
        rw [map_one, Units.val_one, NNReal.coe_one]; norm_num
      · change 0 < ‖sLocalUnitThetaClass ℚ {ratTwoPlace} (gaussianSLocalSchwartz ℚ {ratTwoPlace})
          (QuotientGroup.mk 1)‖
        rw [sLocalUnitThetaClass_mk]
        exact norm_pos_iff.mpr hne
    have hUsub : U ⊆ Function.support (fun c : SLocalIdeleClassGroup ℚ {ratTwoPlace} ↦
        ‖unitThetaWeightedTail ℚ {ratTwoPlace} (1 / 2) (1 / 2)
          (gaussianSLocalSchwartz ℚ {ratTwoPlace}) c‖) := by
      intro c hc
      rw [Function.mem_support, ne_eq, norm_eq_zero, unitThetaWeightedTail, ite_eq_left hc.1.le,
        unitThetaWeightedFull]
      exact smul_ne_zero (Real.rpow_pos_of_pos (sLocalIdeleClassNorm_pos c) _).ne'
        (norm_pos_iff.mp hc.2)
    exact (hUopen.measure_pos (sLocalClassMeasure ℚ {ratTwoPlace}) ⟨1, h1U⟩).trans_le
      (measure_mono hUsub)
  obtain ⟨C, _, hC⟩ :=
    sLocalUnitTheta_mul_rpow_le (gaussianSLocalSchwartz ℚ {ratTwoPlace}) hT
  have hCpos : 0 < C := by
    have h1 := hC 1
    rw [map_one, Units.val_one, NNReal.coe_one, Real.one_rpow, mul_one] at h1
    exact (norm_pos_iff.mpr hne).trans_le h1
  exact ⟨hrank, hpos, htail_pos, not_isBigO_one_sLocalUnitTheta_rat_two, C, hCpos, hC⟩

end PositiveRankSharpness

end NumberField.AdelicTheta.Sec243
