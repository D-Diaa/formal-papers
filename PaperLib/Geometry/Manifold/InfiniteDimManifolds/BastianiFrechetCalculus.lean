/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.BastianiCalculus
public import PaperLib.Geometry.Lie.FrechetLieGroup
public import Mathlib.LinearAlgebra.Alternating.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bastiani–Fréchet Differential Calculus, Differential Forms, and Contraction

Universe-polymorphic Michal–Bastiani directional differential calculus in locally convex and Fréchet
topological vector spaces: canonical directional derivatives, fundamental theorem of calculus for
curves and line segments, mean value constancy on convex sets, Schwarz symmetry of second
directional derivatives, smooth Fréchet-valued differential forms `BastianiDiff.FrechetForm`,
and the interior product (contraction) calculus `BastianiDiff.interiorProduct`, proved under
standard Lean axioms.

## Main declarations

- `BastianiDiff.bastianiDeriv`, `BastianiDiff.bastianiDeriv_def`,
  `BastianiDiff.HasDirectionalDerivAt.bastianiDeriv`,
  `BastianiDiff.ContDiffOn.contDiffOnNat_bastianiDeriv`,
  `BastianiDiff.ContDiffOn.contDiffOn_top_bastianiDeriv`,
  `BastianiDiff.ContDiffOn.hasDirectionalDerivAt_bastianiDeriv`: canonical directional derivative
  operator and its higher Michal–Bastiani regularity.
- `BastianiDiff.frechetIntervalIntegral_deriv`,
  `BastianiDiff.frechet_fundamental_theorem_of_calculus`,
  `BastianiDiff.frechet_fundamental_theorem_of_calculus_of_continuous`,
  `BastianiDiff.bastiani_eq_const_of_deriv_zero`: fundamental theorem of calculus and mean value
  constancy on convex sets.
- `BastianiDiff.bastiani_schwarz_symmetry_deriv`, `BastianiDiff.bastiani_schwarz_symmetry`,
  `BastianiDiff.bastiani_schwarz_symmetry_contDiffOn`: Schwarz symmetry of mixed second directional
  derivatives.
- `BastianiDiff.FrechetForm`, `BastianiDiff.interiorProduct`,
  `BastianiDiff.frechetForm_interiorProduct_witness`: smooth Fréchet-valued differential $k$-forms,
  contraction calculus, and a symplectic area form witness.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff unitInterval

namespace BastianiDiff

/-- Every real Fréchet space is Hausdorff. -/
scoped instance instT2SpaceOfIsFrechetSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [h : IsFrechetSpace ℝ E] : T2Space E :=
  h.t2Space

/-- Every real Fréchet space has a uniform additive group structure. -/
scoped instance instIsUniformAddGroupOfIsFrechetSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [h : IsFrechetSpace ℝ E] : IsUniformAddGroup E :=
  h.isUniformAddGroup

/-- Every real Fréchet space is complete. -/
scoped instance instCompleteSpaceOfIsFrechetSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [h : IsFrechetSpace ℝ E] : CompleteSpace E :=
  h.completeSpace

/-! ### Canonical directional derivative, FTC, mean value theorem, and Schwarz symmetry -/

section CanonicalDerivAndFTC

private theorem hasDerivAt_iff_tendsto_slope {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {g : ℝ → F} {w : F} {t₀ : ℝ} :
    HasDerivAt g w t₀ ↔ Tendsto (fun h : ℝ ↦ h⁻¹ • (g (t₀ + h) - g t₀)) (𝓝[≠] 0) (𝓝 w) := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have hzero : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
      g t - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t - t₀) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero]
  have hshift : 𝓝 t₀ = Filter.map (fun h : ℝ ↦ t₀ + h) (𝓝 0) := by simp
  rw [hshift, Filter.tendsto_map'_iff]; dsimp only [Function.comp_def]
  have hprin : Tendsto (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀))) (𝓝 0) (𝓝 0) ↔
      Tendsto (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀)))
      (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_inf_principal_nhds_iff_of_forall_eq fun h hh ↦ by
      have hh0 : h = 0 := by simpa using hh
      simp [hh0]).symm
  rw [hprin]
  have hcongr : (fun h : ℝ ↦ (t₀ + h - t₀)⁻¹ •
        (g (t₀ + h) - g t₀ - ContinuousLinearMap.toSpanSingleton ℝ w (t₀ + h - t₀))) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ ↦ h⁻¹ • (g (t₀ + h) - g t₀) - w) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh0 : h ≠ 0)
    simp [add_sub_cancel_left, smul_sub, inv_smul_smul₀ hh0]
  rw [tendsto_congr' hcongr]; exact ⟨fun h ↦ by simpa using h.add (tendsto_const_nhds (x := w)),
    fun h ↦ by simpa [sub_eq_add_neg] using h.sub (tendsto_const_nhds (x := w))⟩

private theorem clm_comp_hasDerivAt {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    (L : F →L[ℝ] G) {g : ℝ → F} {w : F} {t₀ : ℝ}
    (hg : HasDerivAt g w t₀) : HasDerivAt (fun t ↦ L (g t)) (L w) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  exact ((L.continuous.tendsto w).comp hg).congr fun h ↦ by simp [map_sub]

private theorem hasDerivAt_affine_segment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {f : E → F} {df : E → E →L[ℝ] F} {x v : E}
    {θ : ℝ} (hdf : HasDirectionalDerivAt f (df (x + θ • v)) (x + θ • v)) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (df (x + θ • v) v) θ := by
  rw [hasDerivAt_iff_tendsto_slope]
  exact (hasDirectionalDerivAt_iff_tendsto.mp hdf v).congr fun h ↦ by rw [add_smul, ← add_assoc]

private theorem hasDerivAt_congr_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {g₁ g₂ : ℝ → F} {w : F} {t₀ : ℝ} (h : ∀ t, g₁ t = g₂ t) (hg : HasDerivAt g₁ w t₀) :
    HasDerivAt g₂ w t₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  exact hg.congr fun τ ↦ by simp [h]

/-- Canonical directional derivative operator `bastianiDeriv f x : E →L[ℝ] F` of `f` at `x`,
choosing a continuous linear operator witnessing `HasDirectionalDerivAt f L x` when one exists
and `0` otherwise. -/
@[expose]
noncomputable def bastianiDeriv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] (f : E → F) (x : E) : E →L[ℝ] F := by
  classical
  exact if h : ∃ L : E →L[ℝ] F, HasDirectionalDerivAt f L x then h.choose else 0

/-- Definitional characterization of `bastianiDeriv`. -/
theorem bastianiDeriv_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousSMul ℝ F] (f : E → F) (x : E) :
    bastianiDeriv f x = by
      classical
      exact if h : ∃ L : E →L[ℝ] F, HasDirectionalDerivAt f L x then h.choose else 0 :=
  rfl

/-- On a Hausdorff topological vector space `F`, `bastianiDeriv f x` equals any witness `L` of
`HasDirectionalDerivAt f L x`. -/
theorem HasDirectionalDerivAt.bastianiDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (hf : HasDirectionalDerivAt f L x) :
    bastianiDeriv f x = L := by
  classical
  rw [bastianiDeriv_def]
  split_ifs with h
  · exact h.choose_spec.unique hf
  · exact absurd ⟨L, hf⟩ h

/-- If `f : E → F` is `ContDiffOn (m + 1) f U` on an open set `U`, then its canonical directional
derivative evaluation `(x, v) ↦ bastianiDeriv f x v` is `ContDiffOnNat m` on `U ×ˢ Set.univ`. -/
theorem ContDiffOn.contDiffOnNat_bastianiDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {m : ℕ} {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ((m + 1 : ℕ) : ℕ∞) f U) :
    ContDiffOnNat m (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (U ×ˢ Set.univ) := by
  obtain ⟨_, df, hdf, hsmooth⟩ := contDiffOnNat_succ.mp ((contDiffOn_nat_iff (m := m + 1)).mp hf)
  refine (contDiffOn_nat_iff (m := m)).mp
    (((contDiffOn_nat_iff (m := m)).mpr hsmooth).congr (hU.prod isOpen_univ) fun p hp ↦ ?_)
  rw [(hdf p.1 hp.1).bastianiDeriv]

/-- If `f : E → F` is `ContDiffOn ⊤ f U` on an open set `U`, then `(x, v) ↦ bastianiDeriv f x v`
is `ContDiffOn ⊤` on `U ×ˢ Set.univ`. -/
theorem ContDiffOn.contDiffOn_top_bastianiDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ⊤ f U) :
    ContDiffOn ⊤ (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
  contDiffOn_top_iff.mpr fun m ↦ (hf.of_le le_top).contDiffOnNat_bastianiDeriv (m := m) hU

/-- If `f : E → F` is `ContDiffOn 1 f U`, then `f` has directional derivative `bastianiDeriv f x`
at every `x ∈ U`. -/
theorem ContDiffOn.hasDirectionalDerivAt_bastianiDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {f : E → F} {U : Set E} (hf : ContDiffOn 1 f U) {x : E} (hx : x ∈ U) :
    HasDirectionalDerivAt f (bastianiDeriv f x) x := by
  obtain ⟨_, df, hdf, _⟩ := contDiffOn_one_iff.mp hf
  rw [(hdf x hx).bastianiDeriv]
  exact hdf x hx

/-- **Fundamental theorem of calculus for curves in Fréchet spaces**: if `γ, γ' : ℝ → F` into a
real Fréchet space `F` satisfy `Continuous γ'` and `HasDerivAt γ (γ' s) s` for all `s : ℝ`, then
`FrechetLie.frechetIntervalIntegral ⟨γ', hγ'_cont⟩ t = γ t - γ 0`. -/
theorem frechetIntervalIntegral_deriv {F : Type*}
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {γ γ' : ℝ → F} (hγ'_cont : Continuous γ') (hγ : ∀ t : ℝ, HasDerivAt γ (γ' t) t) (t : ℝ) :
    FrechetLie.frechetIntervalIntegral ⟨γ', hγ'_cont⟩ t = γ t - γ 0 := by
  refine (FrechetLie.eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_).symm
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ π (γ r)) (π (γ' s)) s :=
    fun s _ ↦ clm_comp_hasDerivAt π (hγ s)
  have hint : IntervalIntegrable (fun s ↦ π (γ' s)) volume 0 t :=
    (π.continuous.comp hγ'_cont).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [π, map_sub] using hftc.symm

/-- **Fundamental theorem of calculus on segments in Fréchet spaces**: if `f : E → F` into a real
Fréchet space `F` has directional derivatives `df y` on `U` with `(y, w) ↦ df y w` continuous on
`U ×ˢ Set.univ`, and the segment `{x + t • v | t ∈ [0, 1]}` lies in `U`, then `f (x + v) - f x`
equals the unit-interval Fréchet integral of `t ↦ df (x + t • v) v`. -/
theorem frechet_fundamental_theorem_of_calculus {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {f : E → F} {df : E → E →L[ℝ] F} {U : Set E}
    (hf : ∀ y ∈ U, HasDirectionalDerivAt f (df y) y)
    (hdf : ContinuousOn (fun p : E × E ↦ df p.1 p.2) (U ×ˢ Set.univ))
    {x v : E} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ U) :
    f (x + v) - f x = FrechetLie.frechetIntervalIntegral
      (FrechetLie.extendUnitInterval
        ⟨fun t : unitInterval ↦ df (x + (t : ℝ) • v) v,
          (hdf.comp
            ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
              continuous_const).continuousOn
            fun t ht ↦ ⟨hseg t ht, trivial⟩).comp_continuous
            continuous_subtype_val fun t ↦ t.2⟩) 1 := by
  let u : C(unitInterval, F) :=
    ⟨fun t : unitInterval ↦ df (x + (t : ℝ) • v) v,
      (hdf.comp
        ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const).continuousOn
        fun t ht ↦ ⟨hseg t ht, trivial⟩).comp_continuous
        continuous_subtype_val fun t ↦ t.2⟩
  refine FrechetLie.eq_frechetIntervalIntegral_of_toLocalCompletion fun q hq ↦ ?_
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ π (f (x + s • v))) (π (FrechetLie.extendUnitInterval u t)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [FrechetLie.extendUnitInterval_apply_mem u ht]
    exact clm_comp_hasDerivAt π (hasDerivAt_affine_segment (hf _ (hseg t ht)))
  have hint : IntervalIntegrable (fun t : ℝ ↦ π (FrechetLie.extendUnitInterval u t)) volume 0 1 :=
    (π.continuous.comp (FrechetLie.extendUnitInterval u).continuous).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [π, map_sub] using hftc.symm

/-- Global-curve variant of the Fréchet fundamental theorem of calculus when `t ↦ df (x + t • v) v`
is continuous on all of `ℝ`. -/
theorem frechet_fundamental_theorem_of_calculus_of_continuous {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {f : E → F} {df : E → E →L[ℝ] F} {x v : E}
    (hf : ∀ t : ℝ, HasDirectionalDerivAt f (df (x + t • v)) (x + t • v))
    (hcont : Continuous (fun t : ℝ ↦ df (x + t • v) v)) :
    f (x + v) - f x =
      FrechetLie.frechetIntervalIntegral ⟨fun t : ℝ ↦ df (x + t • v) v, hcont⟩ 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (df (x + t • v) v) t :=
    fun t ↦ hasDerivAt_affine_segment (hf t)
  simpa using (frechetIntervalIntegral_deriv hcont hderiv 1).symm

/-- **Mean value constancy on convex sets**: if `U ⊆ E` is convex and `f : E → F` into a real
Fréchet space `F` has zero directional derivative everywhere on `U`, then `f` is constant on `U`. -/
theorem bastiani_eq_const_of_deriv_zero {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {f : E → F} {U : Set E} (hU : Convex ℝ U)
    (hf : ∀ z ∈ U, HasDirectionalDerivAt f 0 z) :
    ∀ x ∈ U, ∀ y ∈ U, f x = f y := by
  intro x hx y hy
  by_contra hne
  obtain ⟨⟨q, hq⟩, hne_q⟩ :=
    (PolynormableSpace.withSeminorms ℝ F).separating_of_T1 _ (sub_ne_zero.mpr hne)
  apply hne_q
  rw [← q.norm_toLocalCompletion, map_sub, norm_eq_zero, sub_eq_zero]
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ π (f (x + s • (y - x)))) (0 : q.LocalCompletion) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h0 := clm_comp_hasDerivAt π
      (hasDerivAt_affine_segment (df := fun _ ↦ 0) (hf _ (hU.add_smul_sub_mem hx hy ht)))
    simpa [π] using h0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
  exact (sub_eq_zero.mp hftc.symm).symm

end CanonicalDerivAndFTC

section SchwarzSymmetry

private theorem continuousAt_eval_dir {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {DΦ : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] B} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hDΦ : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ DΦ r.1 r.2) (W ×ˢ Set.univ))
    {p : ℝ × ℝ} (hp : p ∈ W) (u : ℝ × ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ DΦ q u) p := by
  have hmap : Continuous (fun q : ℝ × ℝ ↦ (q, u)) := continuous_id.prodMk continuous_const
  exact (hDΦ.comp hmap.continuousOn fun q hq ↦ ⟨hq, trivial⟩).continuousAt (hW.mem_nhds hp)

private theorem bastiani_contDiffOn_one_prod_real_hasFDerivAt {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Φ : ℝ × ℝ → B} {DΦ : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] B} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hΦ : ∀ p ∈ W, HasDirectionalDerivAt Φ (DΦ p) p)
    (hDΦ : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ DΦ r.1 r.2) (W ×ˢ Set.univ)) :
    (∀ p ∈ W, HasFDerivAt Φ (DΦ p) p) ∧ _root_.ContDiffOn ℝ 1 Φ W := by
  have hfderiv : ∀ p ∈ W, HasFDerivAt Φ (DΦ p) p := by
    rintro p hp
    rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hW p hp
    obtain ⟨δ₁, hδ₁, hball_c1⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_eval_dir hW hDΦ hp (1, 0)) (ε / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, hball_c2⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_eval_dir hW hDΦ hp (0, 1)) (ε / 3) (by positivity)
    refine ⟨min r₁ (min δ₁ δ₂), lt_min hr₁ (lt_min hδ₁ hδ₂), fun x' hx' ↦ ?_⟩
    rw [dist_zero_right]
    rcases eq_or_ne x' p with rfl | hxp
    · simpa using hε
    · set h : ℝ × ℝ := x' - p
      have hx'_eq : x' = p + h := (add_sub_cancel p x').symm
      have hh : ‖h‖ < min r₁ (min δ₁ δ₂) := by simpa [h, dist_eq_norm] using hx'
      have hhr₁ : ‖h‖ < r₁ := lt_of_lt_of_le hh (min_le_left _ _)
      have hhδ₁ : ‖h‖ < δ₁ := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _))
      have hhδ₂ : ‖h‖ < δ₂ := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _))
      have hh1_le : |h.1| ≤ ‖h‖ := Real.norm_eq_abs h.1 ▸ norm_fst_le h
      have hh2_le : |h.2| ≤ ‖h‖ := Real.norm_eq_abs h.2 ▸ norm_snd_le h
      let γ₁ : ℝ → B := fun θ ↦ Φ (p.1 + θ * h.1, p.2) - θ • h.1 • DΦ p (1, 0)
      have hγ₁_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt γ₁ (h.1 • (DΦ (p.1 + θ * h.1, p.2) (1, 0) - DΦ p (1, 0))) θ := by
        intro θ hθ
        rw [uIcc_of_le zero_le_one] at hθ
        have hmem : (p.1 + θ * h.1, p.2) ∈ W := by
          refine hball₁ (mem_ball_iff_norm.mpr ?_)
          have hsub : (p.1 + θ * h.1, p.2) - p = (θ * h.1, 0) := by
            rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
          rw [hsub, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _),
            abs_mul, abs_of_nonneg hθ.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt (hh1_le.trans_lt hhr₁)
        have h1 : HasDerivAt (fun τ : ℝ ↦ Φ (p.1 + τ * h.1, p.2))
            (h.1 • DΦ (p.1 + θ * h.1, p.2) (1, 0)) θ := by
          rw [hasDerivAt_iff_tendsto_slope]
          have hdir := hasDirectionalDerivAt_iff_tendsto.mp (hΦ _ hmem) (h.1, 0)
          have hlin : DΦ (p.1 + θ * h.1, p.2) (h.1, 0) =
              h.1 • DΦ (p.1 + θ * h.1, p.2) (1, 0) := by
            rw [← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
          rw [hlin] at hdir
          refine hdir.congr fun τ ↦ ?_
          rw [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, add_assoc, add_mul, mul_comm τ h.1,
            smul_zero, add_zero]
        have h2 : HasDerivAt (fun τ : ℝ ↦ τ • h.1 • DΦ p (1, 0)) (h.1 • DΦ p (1, 0)) θ := by
          simpa using (hasDerivAt_id θ).smul_const (h.1 • DΦ p (1, 0))
        rw [smul_sub]
        convert h1.sub h2 using 1
      have hγ₁_cont : ContinuousOn
          (fun θ : ℝ ↦ h.1 • (DΦ (p.1 + θ * h.1, p.2) (1, 0) - DΦ p (1, 0))) (Set.uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        have hmap : Continuous
            (fun θ : ℝ ↦ ((p.1 + θ * h.1, p.2), ((1 : ℝ), (0 : ℝ)))) := by fun_prop
        refine continuousOn_const.smul
          ((hDΦ.comp hmap.continuousOn fun θ hθ ↦ ⟨hball₁ (mem_ball_iff_norm.mpr ?_),
            trivial⟩).sub continuousOn_const)
        have hsub : (p.1 + θ * h.1, p.2) - p = (θ * h.1, 0) := by
          rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
        rw [hsub, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _),
          abs_mul, abs_of_nonneg hθ.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt (hh1_le.trans_lt hhr₁)
      have hbound₁ : ‖Φ (p.1 + h.1, p.2) - Φ p - h.1 • DΦ p (1, 0)‖ ≤ (ε / 3) * ‖h‖ := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ₁_deriv
          hγ₁_cont.intervalIntegrable
        have hdiff : Φ (p.1 + h.1, p.2) - Φ p - h.1 • DΦ p (1, 0) = γ₁ 1 - γ₁ 0 := by
          simp only [γ₁, one_mul, one_smul, zero_mul, zero_smul, add_zero, sub_zero]
          abel
        rw [hdiff, ← hftc]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖h‖ * (ε / 3))
          fun θ hθ ↦ ?_).trans_eq (by simp [mul_comm])
        rw [uIoc_of_le zero_le_one] at hθ
        have hdist : dist (p.1 + θ * h.1, p.2) p < δ₁ := by
          rw [dist_eq_norm]
          have hsub : (p.1 + θ * h.1, p.2) - p = (θ * h.1, 0) := by
            rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
          rw [hsub, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _),
            abs_mul, abs_of_nonneg hθ.1.le]
          exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt (hh1_le.trans_lt hhδ₁)
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        exact mul_le_mul hh1_le (hball_c1 hdist).le (dist_nonneg) (by positivity)
      let γ₂ : ℝ → B := fun θ ↦ Φ (p.1 + h.1, p.2 + θ * h.2) - θ • h.2 • DΦ p (0, 1)
      have hγ₂_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt γ₂ (h.2 • (DΦ (p.1 + h.1, p.2 + θ * h.2) (0, 1) - DΦ p (0, 1))) θ := by
        intro θ hθ
        rw [uIcc_of_le zero_le_one] at hθ
        have hmem : (p.1 + h.1, p.2 + θ * h.2) ∈ W := by
          refine hball₁ (mem_ball_iff_norm.mpr ?_)
          have hsub : (p.1 + h.1, p.2 + θ * h.2) - p = (h.1, θ * h.2) := by
            rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
          rw [hsub, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hθ.1]
          exact (max_le hh1_le ((mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans hh2_le)).trans_lt
            hhr₁
        have h1 : HasDerivAt (fun τ : ℝ ↦ Φ (p.1 + h.1, p.2 + τ * h.2))
            (h.2 • DΦ (p.1 + h.1, p.2 + θ * h.2) (0, 1)) θ := by
          rw [hasDerivAt_iff_tendsto_slope]
          have hdir := hasDirectionalDerivAt_iff_tendsto.mp (hΦ _ hmem) (0, h.2)
          have hlin : DΦ (p.1 + h.1, p.2 + θ * h.2) (0, h.2) =
              h.2 • DΦ (p.1 + h.1, p.2 + θ * h.2) (0, 1) := by
            rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
          rw [hlin] at hdir
          refine hdir.congr fun τ ↦ ?_
          rw [Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, smul_eq_mul, add_assoc, add_mul,
            mul_comm τ h.2]
        have h2 : HasDerivAt (fun τ : ℝ ↦ τ • h.2 • DΦ p (0, 1)) (h.2 • DΦ p (0, 1)) θ := by
          simpa using (hasDerivAt_id θ).smul_const (h.2 • DΦ p (0, 1))
        rw [smul_sub]
        convert h1.sub h2 using 1
      have hγ₂_cont : ContinuousOn
          (fun θ : ℝ ↦ h.2 • (DΦ (p.1 + h.1, p.2 + θ * h.2) (0, 1) - DΦ p (0, 1)))
          (Set.uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        have hmap : Continuous
            (fun θ : ℝ ↦ ((p.1 + h.1, p.2 + θ * h.2), ((0 : ℝ), (1 : ℝ)))) := by fun_prop
        refine continuousOn_const.smul
          ((hDΦ.comp hmap.continuousOn fun θ hθ ↦ ⟨hball₁ (mem_ball_iff_norm.mpr ?_),
            trivial⟩).sub continuousOn_const)
        have hsub : (p.1 + h.1, p.2 + θ * h.2) - p = (h.1, θ * h.2) := by
          rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
        rw [hsub, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ.1]
        exact (max_le hh1_le ((mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans hh2_le)).trans_lt
          hhr₁
      have hbound₂ : ‖Φ (p.1 + h.1, p.2 + h.2) - Φ (p.1 + h.1, p.2) - h.2 • DΦ p (0, 1)‖ ≤
          (ε / 3) * ‖h‖ := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ₂_deriv
          hγ₂_cont.intervalIntegrable
        have hdiff : Φ (p.1 + h.1, p.2 + h.2) - Φ (p.1 + h.1, p.2) - h.2 • DΦ p (0, 1) =
            γ₂ 1 - γ₂ 0 := by
          simp only [γ₂, one_mul, one_smul, zero_mul, zero_smul, add_zero, sub_zero]
          abel
        rw [hdiff, ← hftc]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖h‖ * (ε / 3))
          fun θ hθ ↦ ?_).trans_eq (by simp [mul_comm])
        rw [uIoc_of_le zero_le_one] at hθ
        have hdist : dist (p.1 + h.1, p.2 + θ * h.2) p < δ₂ := by
          rw [dist_eq_norm]
          have hsub : (p.1 + h.1, p.2 + θ * h.2) - p = (h.1, θ * h.2) := by
            rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
          rw [hsub, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg hθ.1.le]
          exact (max_le hh1_le ((mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans hh2_le)).trans_lt
            hhδ₂
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        exact mul_le_mul hh2_le (hball_c2 hdist).le (dist_nonneg) (by positivity)
      have hsplit : Φ x' - Φ p - DΦ p (x' - p) =
          (Φ (p.1 + h.1, p.2 + h.2) - Φ (p.1 + h.1, p.2) - h.2 • DΦ p (0, 1)) +
          (Φ (p.1 + h.1, p.2) - Φ p - h.1 • DΦ p (1, 0)) := by
        have hp_add : p + h = (p.1 + h.1, p.2 + h.2) := Prod.ext rfl rfl
        have hh_decomp : h = h.1 • (1, 0) + h.2 • (0, 1) :=
          Prod.ext (by simp) (by simp)
        have hD : DΦ p h = h.1 • DΦ p (1, 0) + h.2 • DΦ p (0, 1) := by
          conv_lhs => rw [hh_decomp]
          rw [map_add, map_smul, map_smul]
        rw [hx'_eq, add_sub_cancel_left, hp_add, hD]
        abel
      have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
      have hle : ‖h‖⁻¹ * ‖Φ x' - Φ p - DΦ p (x' - p)‖ ≤ 2 * ε / 3 := by
        rw [inv_mul_le_iff₀ hnorm_pos, hsplit]
        exact (norm_add_le _ _).trans (by linarith [hbound₁, hbound₂])
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
  refine ⟨hfderiv, (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (0 : ℕ∞)) hW).mpr ?_⟩
  refine ⟨fun p hp ↦ (hfderiv p hp).differentiableAt.differentiableWithinAt,
    fun h0 ↦ absurd h0 (by decide), ?_⟩
  change _root_.ContDiffOn ℝ 0 (fderiv ℝ Φ) W
  rw [_root_.contDiffOn_zero]
  have hcongr : Set.EqOn (fderiv ℝ Φ) DΦ W := fun p hp ↦ (hfderiv p hp).fderiv
  rw [continuousOn_congr hcongr, Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ₁, hδ₁, hball_c1⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_eval_dir hW hDΦ hp (1, 0)) (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hball_c2⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_eval_dir hW hDΦ hp (0, 1)) (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q _ hq ↦ ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans_lt
    (by linarith : 2 * ε / 3 < ε)
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := Prod.ext (by simp) (by simp)
  have hsub : (DΦ q - DΦ p) v =
      v.1 • (DΦ q (1, 0) - DΦ p (1, 0)) + v.2 • (DΦ q (0, 1) - DΦ p (0, 1)) := by
    rw [sub_apply]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_sub]
    abel
  rw [hsub]
  have hv1 : |v.1| ≤ ‖v‖ := Real.norm_eq_abs v.1 ▸ norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := Real.norm_eq_abs v.2 ▸ norm_snd_le v
  have hc1q : ‖DΦ q (1, 0) - DΦ p (1, 0)‖ ≤ ε / 3 :=
    (dist_eq_norm (DΦ q (1, 0)) (DΦ p (1, 0)) ▸
      hball_c1 (lt_of_lt_of_le hq (min_le_left _ _))).le
  have hc2q : ‖DΦ q (0, 1) - DΦ p (0, 1)‖ ≤ ε / 3 :=
    (dist_eq_norm (DΦ q (0, 1)) (DΦ p (0, 1)) ▸
      hball_c2 (lt_of_lt_of_le hq (min_le_right _ _))).le
  calc ‖v.1 • (DΦ q (1, 0) - DΦ p (1, 0)) + v.2 • (DΦ q (0, 1) - DΦ p (0, 1))‖
      ≤ |v.1| * ‖DΦ q (1, 0) - DΦ p (1, 0)‖ + |v.2| * ‖DΦ q (0, 1) - DΦ p (0, 1)‖ :=
        (norm_add_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])
    _ ≤ ‖v‖ * (ε / 3) + ‖v‖ * (ε / 3) :=
        add_le_add (mul_le_mul hv1 hc1q (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hv2 hc2q (norm_nonneg _) (norm_nonneg _))
    _ = (2 * ε / 3) * ‖v‖ := by ring

/-- **Schwarz symmetry of second directional derivatives in Fréchet spaces**: if `f : E → F` into a
real Fréchet space `F` has directional derivatives `df y` on an open set `U` and `(y, u) ↦ df y u`
is Bastiani $C^1$ on `U ×ˢ Set.univ`, then for any `x ∈ U` and `v w : E`, the second directional
derivatives along `(v, w)` and `(w, v)` coincide. -/
theorem bastiani_schwarz_symmetry_deriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {f : E → F} {df : E → E →L[ℝ] F} {U : Set E} (hU : IsOpen U)
    (hf : ∀ y ∈ U, HasDirectionalDerivAt f (df y) y)
    (hdf : ContDiffOn 1 (fun p : E × E ↦ df p.1 p.2) (U ×ˢ Set.univ))
    {x : E} (hx : x ∈ U) (v w : E) {z₁ z₂ : F}
    (hz₁ : HasDerivAt (fun t : ℝ ↦ df (x + t • w) v) z₁ 0)
    (hz₂ : HasDerivAt (fun t : ℝ ↦ df (x + t • v) w) z₂ 0) :
    z₁ = z₂ := by
  obtain ⟨_, d2f, hd2f, hd2f_cont⟩ := contDiffOn_one_iff.mp hdf
  by_contra hne
  obtain ⟨⟨q, hq⟩, hne_q⟩ :=
    (PolynormableSpace.withSeminorms ℝ F).separating_of_T1 _ (sub_ne_zero.mpr hne)
  apply hne_q
  rw [← q.norm_toLocalCompletion, map_sub, norm_eq_zero, sub_eq_zero]
  let π : F →L[ℝ] q.LocalCompletion := ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq⟩
  let A : (ℝ × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hA : ∀ s t : ℝ, A (s, t) = s • v + t • w := fun s t ↦ by simp [A]
  let W : Set (ℝ × ℝ) := {p : ℝ × ℝ | x + A p ∈ U}
  have hW_open : IsOpen W := hU.preimage (continuous_const.add A.continuous)
  have h00 : (0 : ℝ × ℝ) ∈ W := by simp [W, hx]
  let g : ℝ × ℝ → q.LocalCompletion := fun p ↦ π (f (x + A p))
  let Dg : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] q.LocalCompletion :=
    fun p ↦ (π.comp (df (x + A p))).comp A
  have hg_dir : ∀ p ∈ W, HasDirectionalDerivAt g (Dg p) p := by
    intro p hp
    rw [hasDirectionalDerivAt_iff]
    intro u
    have h1 := hasDerivAt_affine_segment (x := x + A p) (v := A u) (θ := 0) (df := df)
      (by simpa using hf (x + A p) hp)
    have h2 : (fun t : ℝ ↦ f (x + A p + t • A u)) = (fun t : ℝ ↦ f (x + A (p + t • u))) := by
      ext t; rw [map_add, map_smul, add_assoc]
    rw [h2] at h1
    simpa [g, Dg] using clm_comp_hasDerivAt π h1
  have hDg_cont : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ Dg r.1 r.2) (W ×ˢ Set.univ) := by
    have hcont_df : ContinuousOn (fun p : E × E ↦ df p.1 p.2) (U ×ˢ Set.univ) :=
      (contDiffOn_one_iff.mp hdf).1
    have hmap : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ (x + A r.1, A r.2))
        (W ×ˢ Set.univ) := by fun_prop
    exact π.continuous.comp_continuousOn (hcont_df.comp hmap fun r hr ↦ ⟨hr.1, trivial⟩)
  obtain ⟨hg_fderiv, _⟩ := bastiani_contDiffOn_one_prod_real_hasFDerivAt hW_open hg_dir hDg_cont
  let g₁ : ℝ × ℝ → q.LocalCompletion := fun p ↦ π (df (x + A p) v)
  let Dg₁ : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] q.LocalCompletion :=
    fun p ↦ (π.comp ((d2f (x + A p, v)).comp (ContinuousLinearMap.inl ℝ E E))).comp A
  have hg₁_dir : ∀ p ∈ W, HasDirectionalDerivAt g₁ (Dg₁ p) p := by
    intro p hp
    rw [hasDirectionalDerivAt_iff]
    intro u
    have hdir := (hd2f (x + A p, v) ⟨hp, trivial⟩).hasDerivAt (A u, 0)
    have h1 : HasDerivAt (fun t : ℝ ↦ df (x + A (p + t • u)) v)
        (d2f (x + A p, v) (A u, 0)) 0 := by
      refine hasDerivAt_congr_tvs (fun t ↦ ?_) hdir
      simp [map_add, map_smul, add_assoc]
    simpa [g₁, Dg₁] using clm_comp_hasDerivAt π h1
  have hDg₁_cont : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ Dg₁ r.1 r.2) (W ×ˢ Set.univ) := by
    have hmap : ContinuousOn
        (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((x + A r.1, v), (A r.2, (0 : E)))) (W ×ˢ Set.univ) := by
      fun_prop
    exact π.continuous.comp_continuousOn
      (hd2f_cont.comp hmap fun r hr ↦ ⟨⟨hr.1, trivial⟩, trivial⟩)
  obtain ⟨hg₁_fderiv, hg₁_c1⟩ :=
    bastiani_contDiffOn_one_prod_real_hasFDerivAt hW_open hg₁_dir hDg₁_cont
  let g₂ : ℝ × ℝ → q.LocalCompletion := fun p ↦ π (df (x + A p) w)
  let Dg₂ : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] q.LocalCompletion :=
    fun p ↦ (π.comp ((d2f (x + A p, w)).comp (ContinuousLinearMap.inl ℝ E E))).comp A
  have hg₂_dir : ∀ p ∈ W, HasDirectionalDerivAt g₂ (Dg₂ p) p := by
    intro p hp
    rw [hasDirectionalDerivAt_iff]
    intro u
    have hdir := (hd2f (x + A p, w) ⟨hp, trivial⟩).hasDerivAt (A u, 0)
    have h1 : HasDerivAt (fun t : ℝ ↦ df (x + A (p + t • u)) w)
        (d2f (x + A p, w) (A u, 0)) 0 := by
      refine hasDerivAt_congr_tvs (fun t ↦ ?_) hdir
      simp [map_add, map_smul, add_assoc]
    simpa [g₂, Dg₂] using clm_comp_hasDerivAt π h1
  have hDg₂_cont : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ Dg₂ r.1 r.2) (W ×ˢ Set.univ) := by
    have hmap : ContinuousOn
        (fun r : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((x + A r.1, w), (A r.2, (0 : E)))) (W ×ˢ Set.univ) := by
      fun_prop
    exact π.continuous.comp_continuousOn
      (hd2f_cont.comp hmap fun r hr ↦ ⟨⟨hr.1, trivial⟩, trivial⟩)
  obtain ⟨hg₂_fderiv, hg₂_c1⟩ :=
    bastiani_contDiffOn_one_prod_real_hasFDerivAt hW_open hg₂_dir hDg₂_cont
  let L₁ : q.LocalCompletion →L[ℝ] (ℝ × ℝ) →L[ℝ] q.LocalCompletion :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) q.LocalCompletion (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ : q.LocalCompletion →L[ℝ] (ℝ × ℝ) →L[ℝ] q.LocalCompletion :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) q.LocalCompletion (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hfderiv_c1 : _root_.ContDiffOn ℝ 1 (fderiv ℝ g) W := by
    have hsm : _root_.ContDiffOn ℝ 1 (fun p ↦ L₁ (g₁ p) + L₂ (g₂ p)) W :=
      (L₁.contDiff.comp_contDiffOn hg₁_c1).add (L₂.contDiff.comp_contDiffOn hg₂_c1)
    refine hsm.congr fun p hp ↦ ?_
    rw [(hg_fderiv p hp).fderiv]
    exact ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ by simp [L₁, L₂, Dg, g₁, g₂, hA]
  have hg_c2 : _root_.ContDiffOn ℝ 2 g W :=
    (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ∞)) hW_open).mpr
      ⟨fun p hp ↦ (hg_fderiv p hp).differentiableAt.differentiableWithinAt,
        fun h0 ↦ absurd h0 (by decide), hfderiv_c1⟩
  have hsymm := (hg_c2.contDiffAt (hW_open.mem_nhds h00)).isSymmSndFDerivAt (n := 2) (by simp)
  have hdiff_fg : DifferentiableAt ℝ (fderiv ℝ g) (0, 0) :=
    (hfderiv_c1.differentiableOn (by simp)).differentiableAt (hW_open.mem_nhds h00)
  have h12 : fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) = π z₂ := by
    have hev : (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1)) =ᶠ[𝓝 (0, 0)] g₂ := by
      filter_upwards [hW_open.mem_nhds h00] with p hp
      rw [(hg_fderiv p hp).fderiv]
      simp [Dg, g₂, hA]
    have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1)) (Dg₂ (0, 0)) (0, 0) :=
      (hg₂_fderiv (0, 0) h00).congr_of_eventuallyEq hev
    have hclm : fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) =
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1)) (0, 0) (1, 0) := by
      simp [fderiv_clm_apply hdiff_fg]
    rw [hclm, hfd.fderiv]
    have hz2_pi := clm_comp_hasDerivAt π hz₂
    have hdg2_pi : HasDerivAt (fun t : ℝ ↦ π (df (x + t • v) w)) (Dg₂ (0, 0) (1, 0)) 0 := by
      have hdir := (hg₂_dir (0, 0) h00).hasDerivAt (1, 0)
      refine hdir.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [g₂, hA]
    exact hdg2_pi.unique hz2_pi
  have h21 : fderiv ℝ (fderiv ℝ g) (0, 0) (0, 1) (1, 0) = π z₁ := by
    have hev : (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0)) =ᶠ[𝓝 (0, 0)] g₁ := by
      filter_upwards [hW_open.mem_nhds h00] with p hp
      rw [(hg_fderiv p hp).fderiv]
      simp [Dg, g₁, hA]
    have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0)) (Dg₁ (0, 0)) (0, 0) :=
      (hg₁_fderiv (0, 0) h00).congr_of_eventuallyEq hev
    have hclm : fderiv ℝ (fderiv ℝ g) (0, 0) (0, 1) (1, 0) =
        fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0)) (0, 0) (0, 1) := by
      simp [fderiv_clm_apply hdiff_fg]
    rw [hclm, hfd.fderiv]
    have hz1_pi := clm_comp_hasDerivAt π hz₁
    have hdg1_pi : HasDerivAt (fun t : ℝ ↦ π (df (x + t • w) v)) (Dg₁ (0, 0) (0, 1)) 0 := by
      have hdir := (hg₁_dir (0, 0) h00).hasDerivAt (0, 1)
      refine hdir.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [g₁, hA]
    exact hdg1_pi.unique hz1_pi
  have hsymm_eval : fderiv ℝ (fderiv ℝ g) (0, 0) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ g) (0, 0) (0, 1) (1, 0) :=
    hsymm (1, 0) (0, 1)
  rw [h12, h21] at hsymm_eval
  exact hsymm_eval.symm

/-- **Schwarz symmetry for Bastiani $C^2$ maps**: if `f : E → F` into a real Fréchet space `F`
is Bastiani $C^2$ on an open set `U` (witnessed by `df` and `d2f`), then `d2f (x, v) (w, 0) =
d2f (x, w) (v, 0)` for all `x ∈ U` and `v w : E`. -/
theorem bastiani_schwarz_symmetry {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {f : E → F} {df : E → E →L[ℝ] F} {d2f : (E × E) → (E × E) →L[ℝ] F} {U : Set E}
    (hU : IsOpen U) (hf : ∀ y ∈ U, HasDirectionalDerivAt f (df y) y)
    (hdf_cont : ContinuousOn (fun p : E × E ↦ df p.1 p.2) (U ×ˢ Set.univ))
    (hd2f : ∀ p ∈ U ×ˢ Set.univ, HasDirectionalDerivAt (fun q : E × E ↦ df q.1 q.2) (d2f p) p)
    (hd2f_cont : ContinuousOn (fun r : (E × E) × (E × E) ↦ d2f r.1 r.2)
      ((U ×ˢ Set.univ) ×ˢ Set.univ))
    {x : E} (hx : x ∈ U) (v w : E) :
    d2f (x, v) (w, 0) = d2f (x, w) (v, 0) := by
  have hdf_c1 : ContDiffOn 1 (fun p : E × E ↦ df p.1 p.2) (U ×ˢ Set.univ) :=
    contDiffOn_one_iff.mpr ⟨hdf_cont, d2f, hd2f, hd2f_cont⟩
  exact bastiani_schwarz_symmetry_deriv hU hf hdf_c1 hx v w
    (hasDerivAt_congr_tvs (fun t ↦ by simp) ((hd2f (x, v) ⟨hx, trivial⟩).hasDerivAt (w, 0)))
    (hasDerivAt_congr_tvs (fun t ↦ by simp) ((hd2f (x, w) ⟨hx, trivial⟩).hasDerivAt (v, 0)))

/-- **Schwarz symmetry for `ContDiffOn 2` maps**: if `f : E → F` into a real Fréchet space `F`
is Bastiani $C^2$ on an open set `U`, then its iterated canonical directional derivative at any
`x ∈ U` is symmetric in `v, w : E`. -/
theorem bastiani_schwarz_symmetry_contDiffOn {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn 2 f U)
    {x : E} (hx : x ∈ U) (v w : E) :
    bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (x, v) (w, 0) =
      bastianiDeriv (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (x, w) (v, 0) := by
  have hdf1 : ContDiffOn 1 (fun p : E × E ↦ bastianiDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
    contDiffOn_nat_iff.mpr (hf.contDiffOnNat_bastianiDeriv (m := 1) hU)
  have hd1 : ∀ y ∈ U, HasDirectionalDerivAt f (bastianiDeriv f y) y :=
    fun _ hy ↦ (hf.of_le (by decide)).hasDirectionalDerivAt_bastianiDeriv hy
  have hd2_v :=
    (hdf1.hasDirectionalDerivAt_bastianiDeriv (x := (x, v)) ⟨hx, trivial⟩).hasDerivAt (w, 0)
  have hd2_w :=
    (hdf1.hasDirectionalDerivAt_bastianiDeriv (x := (x, w)) ⟨hx, trivial⟩).hasDerivAt (v, 0)
  exact bastiani_schwarz_symmetry_deriv hU hd1 hdf1 hx v w
    (hasDerivAt_congr_tvs (fun _ ↦ by simp) hd2_v)
    (hasDerivAt_congr_tvs (fun _ ↦ by simp) hd2_w)

end SchwarzSymmetry

/-! ### Fréchet differential forms and interior product -/

section FrechetForms

/-- A smooth Fréchet-valued differential `k`-form on `U : Set E`, consisting of an alternating
multilinear map `α x : E [⋀^Fin k]→ₗ[ℝ] F` at each `x : E` whose uncurried evaluation
`(x, v) ↦ α x v` is Michal–Bastiani $C^\infty$ on `U ×ˢ Set.univ`. -/
structure FrechetForm (E F : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    (U : Set E) (k : ℕ) where
  /-- Pointwise alternating multilinear map at `x : E`. -/
  toFun : E → E [⋀^Fin k]→ₗ[ℝ] F
  /-- Joint Bastiani $C^\infty$ regularity of `(x, v) ↦ toFun x v` on `U ×ˢ Set.univ`. -/
  contDiffOn : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦ toFun p.1 p.2) (U ×ˢ Set.univ)

section FormAlgebra

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
  {U : Set E} {k : ℕ}

/-- Coercion from a smooth `FrechetForm` to its underlying family of alternating maps. -/
instance : CoeFun (FrechetForm E F U k) (fun _ ↦ E → E [⋀^Fin k]→ₗ[ℝ] F) :=
  ⟨FrechetForm.toFun⟩

/-- Extensionality for `FrechetForm` via pointwise alternating maps. -/
@[ext]
theorem FrechetForm.ext {α₁ α₂ : FrechetForm E F U k} (h : ∀ x : E, α₁ x = α₂ x) :
    α₁ = α₂ := by
  cases α₁; cases α₂; congr 1; exact funext h

/-- Definitional evaluation of `FrechetForm.mk` on a point `x : E`. -/
@[simp]
theorem FrechetForm.mk_apply (f : E → E [⋀^Fin k]→ₗ[ℝ] F)
    (hf : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦ f p.1 p.2) (U ×ˢ Set.univ)) (x : E) :
    (⟨f, hf⟩ : FrechetForm E F U k) x = f x :=
  rfl

section AddGroupForms

variable [IsTopologicalAddGroup F]

/-- Pointwise zero `FrechetForm`. -/
instance : Zero (FrechetForm E F U k) :=
  ⟨⟨0, ContDiffOn.const (0 : F)⟩⟩

/-- Pointwise evaluation of the zero `FrechetForm`. -/
@[simp, grind =]
theorem FrechetForm.zero_apply (x : E) : (0 : FrechetForm E F U k) x = 0 :=
  rfl

/-- Pointwise addition of `FrechetForm`s. -/
instance : Add (FrechetForm E F U k) :=
  ⟨fun α₁ α₂ ↦ ⟨α₁.toFun + α₂.toFun, α₁.contDiffOn.add α₂.contDiffOn⟩⟩

/-- Pointwise evaluation of the sum of two `FrechetForm`s. -/
@[simp, grind =]
theorem FrechetForm.add_apply (α₁ α₂ : FrechetForm E F U k) (x : E) :
    (α₁ + α₂) x = α₁ x + α₂ x :=
  rfl

/-- Pointwise negation of a `FrechetForm`. -/
instance : Neg (FrechetForm E F U k) :=
  ⟨fun α ↦ ⟨-α.toFun, α.contDiffOn.neg⟩⟩

/-- Pointwise evaluation of the negation of a `FrechetForm`. -/
@[simp, grind =]
theorem FrechetForm.neg_apply (α : FrechetForm E F U k) (x : E) : (-α) x = -α x :=
  rfl

/-- Pointwise subtraction of `FrechetForm`s. -/
instance : Sub (FrechetForm E F U k) :=
  ⟨fun α₁ α₂ ↦ ⟨α₁.toFun - α₂.toFun, α₁.contDiffOn.sub α₂.contDiffOn⟩⟩

/-- Pointwise evaluation of the difference of two `FrechetForm`s. -/
@[simp, grind =]
theorem FrechetForm.sub_apply (α₁ α₂ : FrechetForm E F U k) (x : E) :
    (α₁ - α₂) x = α₁ x - α₂ x :=
  rfl

/-- Pointwise real scalar multiplication on `FrechetForm`. -/
instance : SMul ℝ (FrechetForm E F U k) :=
  ⟨fun r α ↦ ⟨r • α.toFun, α.contDiffOn.const_smul r⟩⟩

/-- Pointwise evaluation of a scalar multiple of a `FrechetForm`. -/
@[simp, grind =]
theorem FrechetForm.smul_apply (r : ℝ) (α : FrechetForm E F U k) (x : E) :
    (r • α) x = r • α x :=
  rfl

/-- Pointwise natural-number scalar multiplication on `FrechetForm`. -/
instance : SMul ℕ (FrechetForm E F U k) :=
  ⟨fun n α ↦ ⟨n • α.toFun,
    (by
      funext p
      exact (Nat.cast_smul_eq_nsmul ℝ n (α.toFun p.1 p.2)).symm :
        (fun p : E × (Fin k → E) ↦ (n • α.toFun) p.1 p.2) =
          fun p : E × (Fin k → E) ↦ (n : ℝ) • α.toFun p.1 p.2) ▸
      α.contDiffOn.const_smul (n : ℝ)⟩⟩

/-- Pointwise integer scalar multiplication on `FrechetForm`. -/
instance : SMul ℤ (FrechetForm E F U k) :=
  ⟨fun z α ↦ ⟨z • α.toFun,
    (by
      funext p
      exact (Int.cast_smul_eq_zsmul ℝ z (α.toFun p.1 p.2)).symm :
        (fun p : E × (Fin k → E) ↦ (z • α.toFun) p.1 p.2) =
          fun p : E × (Fin k → E) ↦ (z : ℝ) • α.toFun p.1 p.2) ▸
      α.contDiffOn.const_smul (z : ℝ)⟩⟩

/-- Additive commutative group structure on `FrechetForm E F U k`. -/
instance : AddCommGroup (FrechetForm E F U k) :=
  Function.Injective.addCommGroup FrechetForm.toFun
    (fun _ _ h ↦ FrechetForm.ext (congr_fun h)) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `FrechetForm E F U k`. -/
instance : Module ℝ (FrechetForm E F U k) :=
  Function.Injective.module ℝ
    { toFun := FrechetForm.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ FrechetForm.ext (congr_fun h)) (fun _ _ ↦ rfl)

end AddGroupForms

end FormAlgebra

section InteriorProduct

private def consFstCLM (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (k : ℕ) :
    E →L[ℝ] (Fin (k + 1) → E) where
  toFun y := Fin.cons y (0 : Fin k → E)
  map_add' _ _ := funext (Fin.cases rfl fun _ ↦ (add_zero 0).symm)
  map_smul' r _ := funext (Fin.cases rfl fun _ ↦ (smul_zero r).symm)
  cont := continuous_pi fun i ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) i

private def consTailCLM (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (k : ℕ) :
    (Fin k → E) →L[ℝ] (Fin (k + 1) → E) where
  toFun v := Fin.cons (0 : E) v
  map_add' _ _ := funext (Fin.cases (add_zero 0).symm fun _ ↦ rfl)
  map_smul' r _ := funext (Fin.cases (smul_zero r).symm fun _ ↦ rfl)
  cont := continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i

private theorem consFst_add_consTail {E : Type*} [AddCommGroup E] (k : ℕ) (y : E)
    (v : Fin k → E) :
    (Fin.cons y (0 : Fin k → E) : Fin (k + 1) → E) + Fin.cons (0 : E) v = Fin.cons y v := by
  ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i

/-- **Interior product (contraction)** $\iota_X \alpha$ of a `(k + 1)`-form `α` with a smooth
vector field `X` on an open set `U`, defined by
`(interiorProduct hU hX α) x v = α x (Fin.cons (X x) v)`. -/
@[expose]
noncomputable def interiorProduct {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [PolynormableSpace ℝ F] [ContinuousSMul ℝ F]
    {U : Set E} (hU : IsOpen U) {X : E → E} (hX : ContDiffOn ⊤ X U)
    {k : ℕ} (α : FrechetForm E F U (k + 1)) : FrechetForm E F U k where
  toFun x :=
    { toMultilinearMap := (α x).curryLeft (X x)
      map_eq_zero_of_eq' := fun v i j hv hij ↦
        (α x).map_eq_zero_of_eq (Fin.cons (X x) v) (i := i.succ) (j := j.succ)
          (by simpa using hv) (Fin.succ_inj.ne.mpr hij) }
  contDiffOn := by
    have hfst : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦ p.1) (U ×ˢ Set.univ) :=
      ContDiffOn.clm (ContinuousLinearMap.fst ℝ E (Fin k → E))
    have hXfst : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦ consFstCLM E k (X p.1))
        (U ×ˢ Set.univ) :=
      (hX.comp_clm (ContinuousLinearMap.fst ℝ E (Fin k → E))
        (fun p (hp : p ∈ U ×ˢ Set.univ) ↦ hp.1)).clm_comp (consFstCLM E k)
    have htail : ContDiffOn ⊤ (fun p : E × (Fin k → E) ↦ consTailCLM E k p.2)
        (U ×ˢ Set.univ) :=
      ContDiffOn.clm ((consTailCLM E k).comp (ContinuousLinearMap.snd ℝ E (Fin k → E)))
    have hmap : ContDiffOn ⊤
        (fun p : E × (Fin k → E) ↦ (p.1, consFstCLM E k (X p.1) + consTailCLM E k p.2))
        (U ×ˢ Set.univ) :=
      hfst.prodMk (hXfst.add htail)
    have hcomp := α.contDiffOn.comp hmap (hU.prod isOpen_univ) (hU.prod isOpen_univ)
      fun p (hp : p ∈ U ×ˢ Set.univ) ↦ ⟨hp.1, trivial⟩
    refine hcomp.congr (hU.prod isOpen_univ) fun ⟨x, v⟩ _ ↦ ?_
    change (α x) (Fin.cons (X x) v) =
      (α x) (Fin.cons (X x) (0 : Fin k → E) + Fin.cons (0 : E) v)
    congr 1
    exact (consFst_add_consTail k (X x) v).symm

section InteriorProductAPI

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [PolynormableSpace ℝ F] [ContinuousSMul ℝ F]
  {U : Set E} (hU : IsOpen U) {X Y : E → E}

/-- Definitional evaluation of `interiorProduct` on a tuple `v : Fin k → E`. -/
@[simp, grind =]
theorem interiorProduct_apply (hX : ContDiffOn ⊤ X U) {k : ℕ}
    (α : FrechetForm E F U (k + 1)) (x : E) (v : Fin k → E) :
    interiorProduct hU hX α x v = α x (Fin.cons (X x) v) :=
  rfl

/-- Interior product of the zero form vanishes. -/
@[simp, grind =]
theorem interiorProduct_zero (hX : ContDiffOn ⊤ X U) (k : ℕ) :
    interiorProduct hU hX (0 : FrechetForm E F U (k + 1)) = 0 := by
  ext x v; simp

/-- Additivity of `interiorProduct` in the differential form. -/
@[simp, grind =]
theorem interiorProduct_add (hX : ContDiffOn ⊤ X U) {k : ℕ}
    (α₁ α₂ : FrechetForm E F U (k + 1)) :
    interiorProduct hU hX (α₁ + α₂) = interiorProduct hU hX α₁ + interiorProduct hU hX α₂ := by
  ext x v; simp

/-- Negation compatibility of `interiorProduct` in the differential form. -/
@[simp, grind =]
theorem interiorProduct_neg (hX : ContDiffOn ⊤ X U) {k : ℕ}
    (α : FrechetForm E F U (k + 1)) :
    interiorProduct hU hX (-α) = -interiorProduct hU hX α := by
  ext x v; simp

/-- Subtraction compatibility of `interiorProduct` in the differential form. -/
@[simp, grind =]
theorem interiorProduct_sub (hX : ContDiffOn ⊤ X U) {k : ℕ}
    (α₁ α₂ : FrechetForm E F U (k + 1)) :
    interiorProduct hU hX (α₁ - α₂) = interiorProduct hU hX α₁ - interiorProduct hU hX α₂ := by
  ext x v; simp

/-- Scalar homogeneity of `interiorProduct` in the differential form. -/
@[simp, grind =]
theorem interiorProduct_smul (hX : ContDiffOn ⊤ X U) (r : ℝ) {k : ℕ}
    (α : FrechetForm E F U (k + 1)) :
    interiorProduct hU hX (r • α) = r • interiorProduct hU hX α := by
  ext x v; simp

/-- Interior product with the zero vector field vanishes. -/
@[simp]
theorem interiorProduct_zero_vectorField {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    interiorProduct hU (ContDiffOn.const (0 : E)) α = 0 := by
  ext x v
  exact (α x).map_coord_zero 0 rfl

/-- Additivity of `interiorProduct` in the vector field. -/
theorem interiorProduct_add_vectorField (hX : ContDiffOn ⊤ X U) (hY : ContDiffOn ⊤ Y U)
    {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    interiorProduct hU (hX.add hY) α = interiorProduct hU hX α + interiorProduct hU hY α := by
  ext x v
  exact DFunLike.congr_fun (map_add (α x).curryLeft (X x) (Y x)) v

/-- Negation compatibility of `interiorProduct` in the vector field. -/
theorem interiorProduct_neg_vectorField (hX : ContDiffOn ⊤ X U)
    {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    interiorProduct hU hX.neg α = -interiorProduct hU hX α := by
  ext x v
  exact DFunLike.congr_fun (map_neg (α x).curryLeft (X x)) v

/-- Scalar homogeneity of `interiorProduct` in the vector field. -/
theorem interiorProduct_smul_vectorField (r : ℝ) (hX : ContDiffOn ⊤ X U)
    {k : ℕ} (α : FrechetForm E F U (k + 1)) :
    interiorProduct hU (hX.const_smul r) α = r • interiorProduct hU hX α := by
  ext x v
  exact DFunLike.congr_fun (map_smul (α x).curryLeft r (X x)) v

/-- Repeated contraction $\iota_X \iota_X \alpha = 0$ vanishes identically. -/
@[simp]
theorem interiorProduct_self (hX : ContDiffOn ⊤ X U) {k : ℕ}
    (α : FrechetForm E F U (k + 2)) :
    interiorProduct hU hX (interiorProduct hU hX α) = 0 := by
  ext x v
  exact (α x).map_eq_zero_of_eq (Fin.cons (X x) (Fin.cons (X x) v))
    (i := 0) (j := 1) rfl Fin.zero_ne_one

/-- Anticommutativity of interior products: $\iota_X \iota_Y \alpha = -\iota_Y \iota_X \alpha$. -/
theorem interiorProduct_anticomm (hX : ContDiffOn ⊤ X U) (hY : ContDiffOn ⊤ Y U) {k : ℕ}
    (α : FrechetForm E F U (k + 2)) :
    interiorProduct hU hX (interiorProduct hU hY α) =
      -interiorProduct hU hY (interiorProduct hU hX α) := by
  ext x v
  have hswap : Fin.cons (Y x) (Fin.cons (X x) v) =
      Fin.cons (X x) (Fin.cons (Y x) v) ∘ Equiv.swap (0 : Fin (k + 2)) 1 := by
    ext i
    refine Fin.cases (by simp) (Fin.cases (by simp) fun j ↦ ?_) i
    have h0 : j.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
    have h1 : j.succ.succ ≠ (1 : Fin (k + 2)) :=
      Fin.succ_inj.ne.mpr (Fin.succ_ne_zero j)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  simp only [FrechetForm.neg_apply, neg_apply, interiorProduct_apply, hswap]
  exact (α x).map_swap (Fin.cons (X x) (Fin.cons (Y x) v)) Fin.zero_ne_one

end InteriorProductAPI

end InteriorProduct

end FrechetForms

/-! ### Non-degenerate witness on `ℝ × ℝ` -/

section Witness

/-- Non-degenerate witness of the standard symplectic area `2`-form
`η(u, v) = u.1 * v.2 - u.2 * v.1` on `ℝ × ℝ` and nontriviality of its interior product
with the coordinate vector field `(1, 0)`. -/
theorem frechetForm_interiorProduct_witness :
    ∃ (η : FrechetForm (ℝ × ℝ) ℝ Set.univ 2),
      η ≠ 0 ∧
      interiorProduct isOpen_univ (ContDiffOn.const ((1, 0) : ℝ × ℝ)) η ≠ 0 := by
  let alt : (ℝ × ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1
      map_update_add' := fun v i x y ↦ by
        fin_cases i <;> simp <;> ring
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · dsimp only [Fin.zero_eta, Fin.mk_one] at hv ⊢; rw [hv]; ring
        · dsimp only [Fin.zero_eta, Fin.mk_one] at hv ⊢; rw [hv]; ring
        · exact absurd rfl hij }
  let η : FrechetForm (ℝ × ℝ) ℝ Set.univ 2 :=
    ⟨fun _ ↦ alt, ContDiffOn.of_normed (isOpen_univ.prod isOpen_univ)
      (by
        have h : (fun p : (ℝ × ℝ) × (Fin 2 → ℝ × ℝ) ↦ alt p.2) =
            fun p ↦ (p.2 0).1 * (p.2 1).2 - (p.2 0).2 * (p.2 1).1 := rfl
        rw [h]
        fun_prop)⟩
  refine ⟨η, ?_, ?_⟩
  · intro h0
    have heval := DFunLike.congr_fun
      (congr_arg (fun α : FrechetForm (ℝ × ℝ) ℝ Set.univ 2 ↦ α 0) h0) ![(1, 0), (0, 1)]
    change (1 : ℝ) * 1 - 0 * 0 = 0 at heval
    norm_num at heval
  · intro h0
    have heval := DFunLike.congr_fun
      (congr_arg (fun α : FrechetForm (ℝ × ℝ) ℝ Set.univ 1 ↦ α 0) h0) ![(0, 1)]
    change (1 : ℝ) * 1 - 0 * 0 = 0 at heval
    norm_num at heval

end Witness

end BastianiDiff
