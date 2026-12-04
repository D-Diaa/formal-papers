module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.Frobenius

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Holomorphic Frobenius Integrability and Matrix Maurer--Cartan Equations

Complex-analytic local existence and uniqueness for Frobenius total differential equations
`D u x = f (x, u x)` on finite-dimensional complex normed spaces, together with matrix-valued
holomorphic 1-forms, their exterior derivative `Complex.matExtDeriv` and wedge commutator
`Complex.matWedge`, the equivalence between Frobenius integrability of `dR = R * Θ` (and
`dR = ω * R`) and the matrix Maurer--Cartan equations, preservation of complex orthogonality under
skew-symmetric differentials, local integration of skew-symmetric Maurer--Cartan forms into
`Matrix.orthogonalGroup n ℂ`, and non-abelian concrete witnesses in dimensions `2` and `3`.

Throughout the matrix sections, `Matrix n n ℂ` is equipped with `Matrix.Norms.Operator` and
`Matrix.linftyOpTopologicalSpace` (which is definitionally equal to the product matrix topology).

## Main declarations

- `Complex.exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt`,
  `Complex.exists_analyticAt_hasFDerivAt_of_analyticOnNhd`,
  `Complex.exists_analyticAt_hasFDerivAt_of_differentiableOn`: local holomorphic Frobenius
  existence.
- `Complex.eventuallyEq_analytic_of_eventually_hasFDerivAt`,
  `Complex.eqOn_of_isPreconnected_hasFDerivAt`,
  `Complex.eqOn_of_isPreconnected_hasFDerivAt_of_differentiableOn`: local germ uniqueness and
  connected open-domain uniqueness for holomorphic Frobenius solutions.
- `Complex.matExtDeriv`, `Complex.matExtDeriv_eq_extDeriv`, `Complex.matWedge`: matrix-valued
  exterior derivative and wedge commutator for 1-forms.
- `Complex.isFrobeniusIntegrableAt_of_maurerCartan`,
  `Complex.isFrobeniusIntegrableAt_mulLeft_iff_of_isUnit`,
  `Complex.isFrobeniusIntegrableAt_mulLeft_iff_of_mem_orthogonalGroup`,
  `Complex.isFrobeniusIntegrableAt_mulLeft_one_iff`,
  `Complex.isFrobeniusIntegrableAt_mulRight_iff_of_isUnit`: equivalence between Frobenius
  integrability and the matrix Maurer--Cartan equations `dΘ + Θ ∧ Θ = 0` and `dω - ω ∧ ω = 0`.
- `Complex.skew_of_orthogonal_hasFDerivAt`, `Complex.skew_right_of_orthogonal_hasFDerivAt`,
  `Complex.maurerCartan_of_orthogonal`, `Complex.maurerCartan_of_analyticAt_orthogonal`,
  `Complex.maurerCartan_right_of_orthogonal`: Cartan--Maurer forms of local `O_n(ℂ)`-valued maps
  are skew-symmetric and satisfy the Maurer--Cartan equation.
- `Complex.isOrthogonal_of_hasFDerivWithinAt_mul_skew`,
  `Complex.isOrthogonal_of_hasFDerivAt_mul_skew`,
  `Complex.isOrthogonal_of_hasFDerivAt_skew_mul`,
  `Complex.exists_analyticAt_orthogonal_of_maurerCartan_skew`: preservation of complex
  orthogonality and local analytic integration of skew-symmetric Maurer--Cartan forms into
  `Matrix.orthogonalGroup n ℂ`.
- `Complex.rotMat2`, `Complex.jMat2`, `Complex.rotMat2_mem_orthogonalGroup`,
  `Complex.rotMat2_eq_frobenius_sol`, `Complex.rotPlane12`, `Complex.rotPlane23`,
  `Complex.rotMat3Pair`, `Complex.rotMat3Pair_mem_orthogonalGroup`,
  `Complex.rotMat3Pair_maurerCartan`: concrete witnesses in dimensions `2` and `3`.
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### 1. Holomorphic Frobenius Theorem and Uniqueness -/

section HolomorphicFrobenius

universe u v

private noncomputable def restrictScalarsCLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] :
    (E →L[ℂ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).toContinuousLinearMap

private lemma isFrobeniusIntegrableAt_restrictScalars_iff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E × F → E →L[ℂ] F} {p : E × F} (hf : DifferentiableAt ℂ f p) :
    TauCeti.IsFrobeniusIntegrableAt (fun q ↦ (f q).restrictScalars ℝ) p ↔
      TauCeti.IsFrobeniusIntegrableAt f p := by
  have hR : HasFDerivAt (fun q ↦ (f q).restrictScalars ℝ)
      ((restrictScalarsCLM E F).comp ((fderiv ℂ f p).restrictScalars ℝ)) p :=
    (restrictScalarsCLM E F).hasFDerivAt.comp p (hf.hasFDerivAt.restrictScalars ℝ)
  rw [TauCeti.isFrobeniusIntegrableAt_iff, TauCeti.isFrobeniusIntegrableAt_iff]
  simp only [hR.fderiv, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap,
    restrictScalarsCLM, ContinuousLinearMap.coe_restrictScalarsIsometry]

private def uliftRealLIE (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ULift.{v} E ≃ₗᵢ[ℝ] E where
  toFun x := x.down
  invFun x := ULift.up x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private lemma exists_eventually_hasFDerivAt_real_of_isFrobeniusIntegrableAt
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E × F → E →L[ℝ] F} {s : Set (E × F)} {x₀ : E} {y₀ : F}
    (hf : ContDiffOn ℝ ((1 : ℕ) + 1) f s) (hs : s ∈ 𝓝 (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p) :
    ∃ u : E → F, u x₀ = y₀ ∧ ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x := by
  let eE := uliftRealLIE.{u, v} E
  let eF := uliftRealLIE.{v, u} F
  have : FiniteDimensional ℝ (ULift.{v} E) := Module.Finite.equiv eE.symm.toLinearEquiv
  have : FiniteDimensional ℝ (ULift.{u} F) := Module.Finite.equiv eF.symm.toLinearEquiv
  let Φ : (E →L[ℝ] F) →L[ℝ] (ULift.{v} E →L[ℝ] ULift.{u} F) :=
    (ContinuousLinearMap.compL ℝ (ULift.{v} E) F (ULift.{u} F)
      eF.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ (ULift.{v} E) E F).flip eE.toContinuousLinearMap)
  let Ψ : ULift.{v} E × ULift.{u} F → E × F := fun p ↦ (eE p.1, eF p.2)
  let f' : ULift.{v} E × ULift.{u} F → ULift.{v} E →L[ℝ] ULift.{u} F :=
    fun p ↦ Φ (f (Ψ p))
  have hΨcont : Continuous Ψ :=
    (eE.continuous.comp continuous_fst).prodMk (eF.continuous.comp continuous_snd)
  have hΨcd : ContDiff ℝ ((1 : ℕ) + 1) Ψ :=
    (eE.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
      (eF.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hf' : ContDiffOn ℝ ((1 : ℕ) + 1) f' (Ψ ⁻¹' s) :=
    Φ.contDiff.comp_contDiffOn (hf.comp hΨcd.contDiffOn fun _ hx ↦ hx)
  have hΨ_tend : Tendsto Ψ (𝓝 (eE.symm x₀, eF.symm y₀)) (𝓝 (x₀, y₀)) :=
    hΨcont.continuousAt.tendsto
  have hs' : Ψ ⁻¹' s ∈ 𝓝 (eE.symm x₀, eF.symm y₀) := hΨ_tend hs
  obtain ⟨V, hV_sub, hV_open, hp₀V⟩ := _root_.mem_nhds_iff.mp hs
  have hdiff : ∀ᶠ q in 𝓝 (x₀, y₀), DifferentiableAt ℝ f q := by
    filter_upwards [hV_open.mem_nhds hp₀V] with q hq
    exact ((hf.mono hV_sub).differentiableOn (by simp) q hq).differentiableAt
      (hV_open.mem_nhds hq)
  have hint' : ∀ᶠ p in 𝓝 (eE.symm x₀, eF.symm y₀), TauCeti.IsFrobeniusIntegrableAt f' p := by
    filter_upwards [hΨ_tend.eventually (hdiff.and hint)] with p ⟨hdp, hp⟩
    have hDΨ : HasFDerivAt Ψ
        (eE.toContinuousLinearMap.prodMap eF.toContinuousLinearMap) p :=
      (eE.toContinuousLinearMap.hasFDerivAt.comp p hasFDerivAt_fst).prodMk
        (eF.toContinuousLinearMap.hasFDerivAt.comp p hasFDerivAt_snd)
    have hDf' : HasFDerivAt f' (Φ.comp ((fderiv ℝ f (Ψ p)).comp
        (eE.toContinuousLinearMap.prodMap eF.toContinuousLinearMap))) p :=
      Φ.hasFDerivAt.comp p (hdp.hasFDerivAt.comp p hDΨ)
    rw [TauCeti.isFrobeniusIntegrableAt_iff] at hp ⊢
    intro v' w'
    rw [hDf'.fderiv]
    exact congrArg ULift.up (hp v'.down w'.down)
  obtain ⟨u', hu'₀, -, hu'sol⟩ :=
    TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt (n := (1 : ℕ)) hf' hs' hint'
  refine ⟨fun x ↦ eF (u' (eE.symm x)), congrArg eF hu'₀, ?_⟩
  have heE_tend : Tendsto (fun x : E ↦ eE.symm x) (𝓝 x₀) (𝓝 (eE.symm x₀)) :=
    eE.symm.continuous.continuousAt.tendsto
  filter_upwards [heE_tend hu'sol] with x hx
  have hcomp := (eF.toContinuousLinearMap.hasFDerivAt.comp (eE.symm x) hx).comp x
    eE.symm.toContinuousLinearMap.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  rfl

/-- **Holomorphic local Frobenius theorem.** Let `E` and `F` be finite-dimensional complex normed
spaces and let `f : E × F → E →L[ℂ] F` be analytic at `(x₀, y₀)`. If `f` satisfies the complex
Frobenius integrability condition near `(x₀, y₀)`, then there exists a local holomorphic solution
`u : E → F` with `u x₀ = y₀`, `AnalyticAt ℂ u x₀`, and `HasFDerivAt u (f (x, u x)) x` near `x₀`. -/
theorem exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E × F → E →L[ℂ] F} {x₀ : E} {y₀ : F}
    (hf : AnalyticAt ℂ f (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p) :
    ∃ u : E → F, u x₀ = y₀ ∧ AnalyticAt ℂ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x := by
  have : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E
  have : FiniteDimensional ℝ F := Module.Finite.trans (R := ℝ) ℂ F
  have : CompleteSpace (E →L[ℂ] F) := FiniteDimensional.completeSpace ℂ (E →L[ℂ] F)
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  let fR : E × F → E →L[ℝ] F := fun p ↦ (f p).restrictScalars ℝ
  have hfR : ContDiffAt ℝ 2 fR (x₀, y₀) :=
    (restrictScalarsCLM E F).contDiff.contDiffAt.comp (x₀, y₀)
      ((hf.contDiffAt (n := (2 : ℕ))).restrict_scalars ℝ)
  obtain ⟨s, hs, hfs⟩ := hfR.contDiffOn (n := ((1 : ℕ) + 1 : ℕ∞)) le_rfl (by simp)
  have hdiff : ∀ᶠ p in 𝓝 (x₀, y₀), DifferentiableAt ℂ f p :=
    (AnalyticAt.eventually_analyticAt hf).mono fun _ h ↦ AnalyticAt.differentiableAt h
  have hintR : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt fR p := by
    filter_upwards [hint, hdiff] with p hp hfp
    exact (isFrobeniusIntegrableAt_restrictScalars_iff hfp).2 hp
  obtain ⟨u, hu₀, husol⟩ :=
    exists_eventually_hasFDerivAt_real_of_isFrobeniusIntegrableAt hfs hs hintR
  have husolC : ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x := by
    filter_upwards [husol] with x hx
    exact hasFDerivAt_of_restrictScalars ℝ hx rfl
  obtain ⟨V, hV_sub, hV_open, hx₀V⟩ := _root_.mem_nhds_iff.mp husolC
  have hu_diff : DifferentiableOn ℂ u V := fun x hx ↦
    (hV_sub hx).differentiableAt.differentiableWithinAt
  exact ⟨u, hu₀, hu_diff.analyticAt_of_finiteDimensional (hV_open.mem_nhds hx₀V), husolC⟩

/-- **Holomorphic local Frobenius theorem (neighborhood-analytic form).** Convenience version of
`Complex.exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt` taking
`AnalyticOnNhd ℂ f s` on a neighborhood `s ∈ 𝓝 (x₀, y₀)`. -/
theorem exists_analyticAt_hasFDerivAt_of_analyticOnNhd
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E × F → E →L[ℂ] F} {s : Set (E × F)} {x₀ : E} {y₀ : F}
    (hf : AnalyticOnNhd ℂ f s) (hs : s ∈ 𝓝 (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p) :
    ∃ u : E → F, u x₀ = y₀ ∧ AnalyticAt ℂ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x :=
  exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt (hf _ (mem_of_mem_nhds hs)) hint

/-- **Holomorphic local Frobenius theorem (differentiable-on-neighborhood form).** Let `E` and `F`
be finite-dimensional complex normed spaces and let `f : E × F → E →L[ℂ] F` be complex
differentiable on a neighborhood `s ∈ 𝓝 (x₀, y₀)`. If `f` is Frobenius integrable near `(x₀, y₀)`,
then there exists a local holomorphic solution `u` through `(x₀, y₀)`. -/
theorem exists_analyticAt_hasFDerivAt_of_differentiableOn
    {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E × F → E →L[ℂ] F} {s : Set (E × F)} {x₀ : E} {y₀ : F}
    (hf : DifferentiableOn ℂ f s) (hs : s ∈ 𝓝 (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p) :
    ∃ u : E → F, u x₀ = y₀ ∧ AnalyticAt ℂ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x := by
  have : CompleteSpace (E →L[ℂ] F) := FiniteDimensional.completeSpace ℂ (E →L[ℂ] F)
  exact exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt
    (hf.analyticAt_of_finiteDimensional hs) hint

/-- **Local germ uniqueness for holomorphic Frobenius solutions.** Two solutions of
`D u x = f (x, u x)` near `x₀` agreeing at `x₀`, with `f` analytic at `(x₀, u₁ x₀)`, agree on a
neighborhood of `x₀`. -/
theorem eventuallyEq_analytic_of_eventually_hasFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E × F → E →L[ℂ] F} {u₁ u₂ : E → F} {x₀ : E}
    (hf : AnalyticAt ℂ f (x₀, u₁ x₀))
    (hu₁ : ∀ᶠ x in 𝓝 x₀, HasFDerivAt u₁ (f (x, u₁ x)) x)
    (hu₂ : ∀ᶠ x in 𝓝 x₀, HasFDerivAt u₂ (f (x, u₂ x)) x) (h₀ : u₁ x₀ = u₂ x₀) :
    u₁ =ᶠ[𝓝 x₀] u₂ := by
  obtain ⟨K, s, hs, hflip⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfR : LipschitzOnWith K (fun q ↦ (f q).restrictScalars ℝ) s := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    simpa [dist_eq_norm, ← ContinuousLinearMap.restrictScalars_sub,
      ContinuousLinearMap.norm_restrictScalars] using hflip.dist_le_mul p hp q hq
  refine TauCeti.eventuallyEq_of_eventually_hasFDerivAt hs hfR ?_ ?_ h₀
  · filter_upwards [hu₁] with x hx using hx.restrictScalars ℝ
  · filter_upwards [hu₂] with x hx using hx.restrictScalars ℝ

/-- **Connected open-domain uniqueness for holomorphic Frobenius solutions.** If `f` is analytic
on `W`, `U` is open and preconnected, and two solutions `u₁, u₂` of `D u x = f (x, u x)` on `U`
with graphs in `W` agree at `x₀ ∈ U`, then `u₁` and `u₂` agree everywhere on `U`. -/
theorem eqOn_of_isPreconnected_hasFDerivAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {W : Set (E × F)} {U : Set E} {x₀ : E}
    {f : E × F → E →L[ℂ] F} {u₁ u₂ : E → F}
    (hf : AnalyticOnNhd ℂ f W)
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hx₀ : x₀ ∈ U)
    (hu₁ : ∀ x ∈ U, (x, u₁ x) ∈ W ∧ HasFDerivAt u₁ (f (x, u₁ x)) x)
    (hu₂ : ∀ x ∈ U, (x, u₂ x) ∈ W ∧ HasFDerivAt u₂ (f (x, u₂ x)) x)
    (h₀ : u₁ x₀ = u₂ x₀) :
    Set.EqOn u₁ u₂ U := by
  let S : Set E := {x ∈ U | u₁ =ᶠ[𝓝 x] u₂}
  have hev : ∀ x ∈ U, u₁ x = u₂ x → u₁ =ᶠ[𝓝 x] u₂ := fun x hx hxy ↦ by
    refine eventuallyEq_analytic_of_eventually_hasFDerivAt (hf _ (hu₁ x hx).1) ?_ ?_ hxy
    · filter_upwards [hU.mem_nhds hx] with y hy using (hu₁ y hy).2
    · filter_upwards [hU.mem_nhds hx] with y hy using (hu₂ y hy).2
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun x hx ↦
    inter_mem (hU.mem_nhds hx.1) hx.2.eventuallyEq_nhds
  have hUS_open : IsOpen (U \ S) := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    have hne : u₁ x ≠ u₂ x := fun hxy ↦ hx.2 ⟨hx.1, hev x hx.1 hxy⟩
    have hc₁ : ContinuousAt u₁ x := (hu₁ x hx.1).2.differentiableAt.continuousAt
    have hc₂ : ContinuousAt u₂ x := (hu₂ x hx.1).2.differentiableAt.continuousAt
    have hneq : ∀ᶠ y in 𝓝 x, u₁ y ≠ u₂ y := by
      filter_upwards [(hc₁.sub hc₂).tendsto.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))]
        with y hy
      exact sub_ne_zero.mp hy
    filter_upwards [hU.mem_nhds hx.1, hneq] with y hyU hyne
    exact ⟨hyU, fun hyS ↦ hyne hyS.2.eq_of_nhds⟩
  have hsub : U ⊆ S := hUconn.subset_left_of_subset_union hS_open hUS_open
    (Set.disjoint_left.mpr fun _ hx hnot ↦ hnot.2 hx)
    (fun x hxU ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      · exact Or.inr ⟨hxU, hxS⟩)
    ⟨x₀, hx₀, hx₀, hev x₀ hx₀ h₀⟩
  exact fun x hx ↦ (hsub hx).2.eq_of_nhds

/-- **Connected open-domain uniqueness (finite-dimensional `DifferentiableOn` form).** -/
theorem eqOn_of_isPreconnected_hasFDerivAt_of_differentiableOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {W : Set (E × F)} {U : Set E} {x₀ : E}
    {f : E × F → E →L[ℂ] F} {u₁ u₂ : E → F}
    (hW : IsOpen W) (hf : DifferentiableOn ℂ f W)
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hx₀ : x₀ ∈ U)
    (hu₁ : ∀ x ∈ U, (x, u₁ x) ∈ W ∧ HasFDerivAt u₁ (f (x, u₁ x)) x)
    (hu₂ : ∀ x ∈ U, (x, u₂ x) ∈ W ∧ HasFDerivAt u₂ (f (x, u₂ x)) x)
    (h₀ : u₁ x₀ = u₂ x₀) :
    Set.EqOn u₁ u₂ U := by
  have : CompleteSpace (E →L[ℂ] F) := FiniteDimensional.completeSpace ℂ (E →L[ℂ] F)
  exact eqOn_of_isPreconnected_hasFDerivAt
    (hf.analyticOnNhd_of_finiteDimensional hW) hU hUconn hx₀ hu₁ hu₂ h₀

end HolomorphicFrobenius

/-! ### 2. Matrix-Valued Holomorphic 1-Forms and Maurer--Cartan Equations -/

section MatrixForms

open scoped Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

section TransposeHelper

private noncomputable def transposeCLM (m : Type*) [Fintype m] :
    Matrix m m ℂ →L[ℂ] Matrix m m ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Aᵀ
      map_add' := fun _ _ ↦ Matrix.transpose_add _ _
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

@[simp]
private lemma transposeCLM_apply {m : Type*} [Fintype m] (A : Matrix m m ℂ) :
    transposeCLM m A = Aᵀ :=
  rfl

end TransposeHelper

section Operators

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n]

/-- The exterior derivative `dΘ(x)(v, w) = (D Θ)(x)(v)(w) - (D Θ)(x)(w)(v)` of a matrix-valued
1-form `Θ : E → E →L[ℂ] Matrix n n ℂ`. -/
@[expose]
noncomputable def matExtDeriv (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    Matrix n n ℂ :=
  fderiv ℂ Θ x v w - fderiv ℂ Θ x w v

theorem matExtDeriv_def (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matExtDeriv Θ x v w = fderiv ℂ Θ x v w - fderiv ℂ Θ x w v :=
  rfl

@[simp]
theorem matExtDeriv_self (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v : E) :
    matExtDeriv Θ x v v = 0 := by
  simp [matExtDeriv]

theorem matExtDeriv_swap (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matExtDeriv Θ x w v = -matExtDeriv Θ x v w := by
  simp [matExtDeriv, neg_sub]

@[simp]
theorem matExtDeriv_zero (x v w : E) :
    matExtDeriv (0 : E → E →L[ℂ] Matrix n n ℂ) x v w = 0 := by
  simp [matExtDeriv]

@[simp]
theorem matExtDeriv_const (L : E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matExtDeriv (fun _ ↦ L) x v w = 0 := by
  simp [matExtDeriv]

@[simp]
theorem matExtDeriv_neg (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matExtDeriv (-Θ) x v w = -matExtDeriv Θ x v w := by
  simp only [matExtDeriv, fderiv_neg, neg_apply]
  abel

@[simp]
theorem matExtDeriv_smul (c : ℂ) (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matExtDeriv (c • Θ) x v w = c • matExtDeriv Θ x v w := by
  simp only [matExtDeriv, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_sub]

theorem matExtDeriv_add {Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (h₁ : DifferentiableAt ℂ Θ₁ x) (h₂ : DifferentiableAt ℂ Θ₂ x) (v w : E) :
    matExtDeriv (Θ₁ + Θ₂) x v w = matExtDeriv Θ₁ x v w + matExtDeriv Θ₂ x v w := by
  simp only [matExtDeriv, fderiv_add h₁ h₂, add_apply]
  abel

theorem matExtDeriv_sub {Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (h₁ : DifferentiableAt ℂ Θ₁ x) (h₂ : DifferentiableAt ℂ Θ₂ x) (v w : E) :
    matExtDeriv (Θ₁ - Θ₂) x v w = matExtDeriv Θ₁ x v w - matExtDeriv Θ₂ x v w := by
  simp only [matExtDeriv, fderiv_sub h₁ h₂, sub_apply]
  abel

/-- `Complex.matExtDeriv` agrees with `extDeriv` upon identifying continuous linear maps
`E →L[ℂ] Matrix n n ℂ` with `1`-forms `E [⋀^Fin 1]→L[ℂ] Matrix n n ℂ` via
`ContinuousAlternatingMap.ofSubsingletonLIE`. -/
theorem matExtDeriv_eq_extDeriv (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matExtDeriv Θ x v w =
      extDeriv
        (fun y ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := E)
          (F := Matrix n n ℂ) (0 : Fin 1) (Θ y))
        x ![v, w] := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := E)
    (F := Matrix n n ℂ) (0 : Fin 1)).toContinuousLinearEquiv
  have hcomp : fderiv ℂ (fun y ↦ L (Θ y)) x = (L : _ →L[ℂ] _).comp (fderiv ℂ Θ x) := by
    by_cases hΘ : DifferentiableAt ℂ Θ x
    · exact (L.toContinuousLinearMap.hasFDerivAt.comp x hΘ.hasFDerivAt).fderiv
    · have hL : ¬ DifferentiableAt ℂ (fun y ↦ L (Θ y)) x := fun hd ↦ hΘ <| by
        simpa [Function.comp_def] using L.symm.toContinuousLinearMap.differentiableAt.comp x hd
      rw [fderiv_zero_of_not_differentiableAt hΘ, fderiv_zero_of_not_differentiableAt hL,
        ContinuousLinearMap.comp_zero]
  rw [TauCeti.extDeriv_apply_pair]
  change fderiv ℂ Θ x v w - fderiv ℂ Θ x w v =
    fderiv ℂ (fun y ↦ L (Θ y)) x v (fun _ ↦ w) - fderiv ℂ (fun y ↦ L (Θ y)) x w (fun _ ↦ v)
  rw [hcomp]
  simp [L]

/-- The matrix-product wedge `(Θ₁ ∧ Θ₂)(x)(v, w) = Θ₁(x)(v) * Θ₂(x)(w) - Θ₁(x)(w) * Θ₂(x)(v)` of
two matrix-valued 1-forms. When `Θ₁ = Θ₂ = Θ`, this is the commutator `[Θ(x)(v), Θ(x)(w)]`. -/
@[expose]
def matWedge (Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) : Matrix n n ℂ :=
  Θ₁ x v * Θ₂ x w - Θ₁ x w * Θ₂ x v

theorem matWedge_def (Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge Θ₁ Θ₂ x v w = Θ₁ x v * Θ₂ x w - Θ₁ x w * Θ₂ x v :=
  rfl

@[simp]
theorem matWedge_self_vec (Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v : E) :
    matWedge Θ₁ Θ₂ x v v = 0 := by
  simp [matWedge]

theorem matWedge_swap_self (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge Θ Θ x w v = -matWedge Θ Θ x v w := by
  simp [matWedge, neg_sub]

@[simp]
theorem matWedge_zero_left (Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge 0 Θ₂ x v w = 0 := by
  simp [matWedge]

@[simp]
theorem matWedge_zero_right (Θ₁ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge Θ₁ 0 x v w = 0 := by
  simp [matWedge]

@[simp]
theorem matWedge_neg_left (Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge (-Θ₁) Θ₂ x v w = -matWedge Θ₁ Θ₂ x v w := by
  simp only [matWedge, Pi.neg_apply, neg_apply, neg_mul]
  abel

@[simp]
theorem matWedge_neg_right (Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge Θ₁ (-Θ₂) x v w = -matWedge Θ₁ Θ₂ x v w := by
  simp only [matWedge, Pi.neg_apply, neg_apply, mul_neg]
  abel

theorem matWedge_neg_self (Θ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge (-Θ) (-Θ) x v w = matWedge Θ Θ x v w := by
  simp

theorem matWedge_add_left (Θ₁ Θ₂ Ψ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge (Θ₁ + Θ₂) Ψ x v w = matWedge Θ₁ Ψ x v w + matWedge Θ₂ Ψ x v w := by
  simp only [matWedge, Pi.add_apply, add_apply, add_mul]
  abel

theorem matWedge_add_right (Θ Ψ₁ Ψ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge Θ (Ψ₁ + Ψ₂) x v w = matWedge Θ Ψ₁ x v w + matWedge Θ Ψ₂ x v w := by
  simp only [matWedge, Pi.add_apply, add_apply, mul_add]
  abel

theorem matWedge_smul_left (c : ℂ) (Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge (c • Θ₁) Θ₂ x v w = c • matWedge Θ₁ Θ₂ x v w := by
  simp [matWedge, smul_mul_assoc, smul_sub]

theorem matWedge_smul_right (c : ℂ) (Θ₁ Θ₂ : E → E →L[ℂ] Matrix n n ℂ) (x v w : E) :
    matWedge Θ₁ (c • Θ₂) x v w = c • matWedge Θ₁ Θ₂ x v w := by
  simp [matWedge, mul_smul_comm, smul_sub]

end Operators

section MaurerCartanFrobenius

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n]

private lemma hasFDerivAt_mulLeft_comp {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hΘ : DifferentiableAt ℂ Θ x) (R : Matrix n n ℂ) :
    HasFDerivAt
      (fun p : E × Matrix n n ℂ ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1))
      (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ)
        (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) R) ∘L
          (fderiv ℂ Θ x ∘L ContinuousLinearMap.fst ℂ E (Matrix n n ℂ)) +
      (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ)).flip (Θ x) ∘L
        (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) ∘L ContinuousLinearMap.snd ℂ E (Matrix n n ℂ)))
      (x, R) := by
  have h1 : HasFDerivAt (fun p : E × Matrix n n ℂ ↦ ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2)
      (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) ∘L ContinuousLinearMap.snd ℂ E (Matrix n n ℂ))
      (x, R) :=
    (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).hasFDerivAt.comp (x, R) hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : E × Matrix n n ℂ ↦ Θ p.1)
      (fderiv ℂ Θ x ∘L ContinuousLinearMap.fst ℂ E (Matrix n n ℂ)) (x, R) :=
    hΘ.hasFDerivAt.comp (x, R) hasFDerivAt_fst
  have hc := (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ)
    (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
    (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) R, Θ x)
  refine (hc.comp (x, R) (h1.prodMk h2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v, B⟩ ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp [add_comm]

/-- Exact Fréchet derivative of the left-multiplication field `(x, R) ↦ R * Θ x` at `(x, R)`. -/
theorem fderiv_mulLeft_comp_apply {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hΘ : DifferentiableAt ℂ Θ x) (R B : Matrix n n ℂ) (v w : E) :
    fderiv ℂ (fun p : E × Matrix n n ℂ ↦
      (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1)) (x, R) (v, B) w =
      B * Θ x w + R * fderiv ℂ Θ x v w := by
  rw [(hasFDerivAt_mulLeft_comp hΘ R).fderiv]
  simp [add_comm]

/-- The Frobenius obstruction for `dR = R * Θ` equals `R * (dΘ + Θ ∧ Θ)`. -/
theorem fderiv_mulLeft_comp_sub_swap {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hΘ : DifferentiableAt ℂ Θ x) (R : Matrix n n ℂ) (v w : E) :
    let F : E × Matrix n n ℂ → E →L[ℂ] Matrix n n ℂ :=
      fun p ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1)
    fderiv ℂ F (x, R) (v, F (x, R) v) w - fderiv ℂ F (x, R) (w, F (x, R) w) v =
      R * (matExtDeriv Θ x v w + matWedge Θ Θ x v w) := by
  intro F
  have h1 : fderiv ℂ F (x, R) (v, F (x, R) v) w =
      (R * Θ x v) * Θ x w + R * fderiv ℂ Θ x v w :=
    fderiv_mulLeft_comp_apply hΘ R (F (x, R) v) v w
  have h2 : fderiv ℂ F (x, R) (w, F (x, R) w) v =
      (R * Θ x w) * Θ x v + R * fderiv ℂ Θ x w v :=
    fderiv_mulLeft_comp_apply hΘ R (F (x, R) w) w v
  rw [h1, h2, matExtDeriv_def, matWedge_def, mul_add, mul_sub, mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- **Maurer--Cartan implies Frobenius integrability (`dR = R * Θ`).** If `Θ` is differentiable at
`x` and satisfies `matExtDeriv Θ x v w + matWedge Θ Θ x v w = 0` for all `v, w`, then the system
`dR = R * Θ` is Frobenius integrable at `(x, R)` for every matrix `R`. -/
theorem isFrobeniusIntegrableAt_of_maurerCartan {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hΘ : DifferentiableAt ℂ Θ x) (R : Matrix n n ℂ)
    (hmc : ∀ v w : E, matExtDeriv Θ x v w + matWedge Θ Θ x v w = 0) :
    TauCeti.IsFrobeniusIntegrableAt
      (fun p : E × Matrix n n ℂ ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1))
      (x, R) := by
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  intro v w
  rw [← sub_eq_zero, fderiv_mulLeft_comp_sub_swap hΘ R v w, hmc v w, mul_zero]

/-- **Equivalence of Frobenius integrability and Maurer--Cartan at invertible matrices.** -/
theorem isFrobeniusIntegrableAt_mulLeft_iff_of_isUnit [DecidableEq n]
    {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E} (hΘ : DifferentiableAt ℂ Θ x)
    {R : Matrix n n ℂ} (hR : IsUnit R) :
    TauCeti.IsFrobeniusIntegrableAt
        (fun p : E × Matrix n n ℂ ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1))
        (x, R) ↔
      ∀ v w : E, matExtDeriv Θ x v w + matWedge Θ Θ x v w = 0 := by
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  refine ⟨fun hint v w ↦ ?_, fun hmc v w ↦ ?_⟩
  · have h := fderiv_mulLeft_comp_sub_swap hΘ R v w
    dsimp only at h
    rw [hint v w, sub_self] at h
    exact hR.mul_right_eq_zero.mp h.symm
  · rw [← sub_eq_zero, fderiv_mulLeft_comp_sub_swap hΘ R v w, hmc v w, mul_zero]

/-- **Equivalence of Frobenius integrability and Maurer--Cartan on `O_n(ℂ)`.** -/
theorem isFrobeniusIntegrableAt_mulLeft_iff_of_mem_orthogonalGroup [DecidableEq n]
    {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E} (hΘ : DifferentiableAt ℂ Θ x)
    {R : Matrix n n ℂ} (hR : R ∈ Matrix.orthogonalGroup n ℂ) :
    TauCeti.IsFrobeniusIntegrableAt
        (fun p : E × Matrix n n ℂ ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1))
        (x, R) ↔
      ∀ v w : E, matExtDeriv Θ x v w + matWedge Θ Θ x v w = 0 :=
  isFrobeniusIntegrableAt_mulLeft_iff_of_isUnit hΘ
    ⟨⟨R, Rᵀ, (Matrix.mem_orthogonalGroup_iff n ℂ).mp hR,
      (Matrix.mem_orthogonalGroup_iff' n ℂ).mp hR⟩, rfl⟩

/-- **Equivalence of Frobenius integrability and Maurer--Cartan at the identity matrix.** -/
theorem isFrobeniusIntegrableAt_mulLeft_one_iff [DecidableEq n]
    {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E} (hΘ : DifferentiableAt ℂ Θ x) :
    TauCeti.IsFrobeniusIntegrableAt
        (fun p : E × Matrix n n ℂ ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1))
        (x, (1 : Matrix n n ℂ)) ↔
      ∀ v w : E, matExtDeriv Θ x v w + matWedge Θ Θ x v w = 0 :=
  isFrobeniusIntegrableAt_mulLeft_iff_of_isUnit hΘ isUnit_one

private lemma hasFDerivAt_mulRight_comp {ω : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hω : DifferentiableAt ℂ ω x) (R : Matrix n n ℂ) :
    HasFDerivAt
      (fun p : E × Matrix n n ℂ ↦
        ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip p.2).comp (ω p.1))
      (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ)
        ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip R) ∘L
          (fderiv ℂ ω x ∘L ContinuousLinearMap.fst ℂ E (Matrix n n ℂ)) +
      (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ)).flip (ω x) ∘L
        ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip ∘L
          ContinuousLinearMap.snd ℂ E (Matrix n n ℂ)))
      (x, R) := by
  have h1 : HasFDerivAt
      (fun p : E × Matrix n n ℂ ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip p.2)
      ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip ∘L
        ContinuousLinearMap.snd ℂ E (Matrix n n ℂ))
      (x, R) :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip).hasFDerivAt.comp (x, R) hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : E × Matrix n n ℂ ↦ ω p.1)
      (fderiv ℂ ω x ∘L ContinuousLinearMap.fst ℂ E (Matrix n n ℂ)) (x, R) :=
    hω.hasFDerivAt.comp (x, R) hasFDerivAt_fst
  have hc := (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ)
    (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip R, ω x)
  refine (hc.comp (x, R) (h1.prodMk h2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v, B⟩ ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp [add_comm]

/-- The Frobenius obstruction for the right-multiplication equation `dR = ω * R` equals
`(dω - ω ∧ ω) * R`. -/
theorem fderiv_mulRight_comp_sub_swap {ω : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hω : DifferentiableAt ℂ ω x) (R : Matrix n n ℂ) (v w : E) :
    let G : E × Matrix n n ℂ → E →L[ℂ] Matrix n n ℂ :=
      fun p ↦ ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip p.2).comp (ω p.1)
    fderiv ℂ G (x, R) (v, G (x, R) v) w - fderiv ℂ G (x, R) (w, G (x, R) w) v =
      (matExtDeriv ω x v w - matWedge ω ω x v w) * R := by
  intro G
  have h1 : fderiv ℂ G (x, R) (v, G (x, R) v) w =
      ω x w * (ω x v * R) + fderiv ℂ ω x v w * R := by
    rw [(hasFDerivAt_mulRight_comp hω R).fderiv]
    simp [G, add_comm]
  have h2 : fderiv ℂ G (x, R) (w, G (x, R) w) v =
      ω x v * (ω x w * R) + fderiv ℂ ω x w v * R := by
    rw [(hasFDerivAt_mulRight_comp hω R).fderiv]
    simp [G, add_comm]
  rw [h1, h2, matExtDeriv_def, matWedge_def, sub_mul, sub_mul, sub_mul]
  simp only [Matrix.mul_assoc]
  abel

/-- **Equivalence of Frobenius integrability and `dω - ω ∧ ω = 0` for `dR = ω * R`.** -/
theorem isFrobeniusIntegrableAt_mulRight_iff_of_isUnit [DecidableEq n]
    {ω : E → E →L[ℂ] Matrix n n ℂ} {x : E} (hω : DifferentiableAt ℂ ω x)
    {R : Matrix n n ℂ} (hR : IsUnit R) :
    TauCeti.IsFrobeniusIntegrableAt
        (fun p : E × Matrix n n ℂ ↦
          ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip p.2).comp (ω p.1))
        (x, R) ↔
      ∀ v w : E, matExtDeriv ω x v w - matWedge ω ω x v w = 0 := by
  rw [TauCeti.isFrobeniusIntegrableAt_iff]
  constructor
  · intro hint v w
    have h := fderiv_mulRight_comp_sub_swap hω R v w
    dsimp only at h
    rw [hint v w, sub_self] at h
    exact hR.mul_left_eq_zero.mp h.symm
  · intro hmc v w
    rw [← sub_eq_zero, fderiv_mulRight_comp_sub_swap hω R v w, hmc v w, zero_mul]

/-- **Skew-symmetry of the Maurer--Cartan form of an `O_n(ℂ)`-valued map.** -/
theorem skew_of_orthogonal_hasFDerivAt [DecidableEq n] {R : E → Matrix n n ℂ} {x : E}
    (hR : DifferentiableAt ℂ R x) (horth : ∀ᶠ y in 𝓝 x, R y ∈ Matrix.orthogonalGroup n ℂ)
    (v : E) :
    ((R x)ᵀ * fderiv ℂ R x v)ᵀ = -((R x)ᵀ * fderiv ℂ R x v) := by
  have heq : (fun y ↦ (R y)ᵀ * R y) =ᶠ[𝓝 x] fun _ ↦ (1 : Matrix n n ℂ) := by
    filter_upwards [horth] with y hy
    exact (Matrix.mem_orthogonalGroup_iff' n ℂ).mp hy
  have hdT : HasFDerivAt (fun y ↦ (R y)ᵀ) ((transposeCLM n).comp (fderiv ℂ R x)) x :=
    (transposeCLM n).hasFDerivAt.comp x hR.hasFDerivAt
  have hprod :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
      ((R x)ᵀ, R x)).comp x (hdT.prodMk hR.hasFDerivAt)
  have h0 : HasFDerivAt (fun y ↦ (R y)ᵀ * R y) (0 : E →L[ℂ] Matrix n n ℂ) x :=
    (hasFDerivAt_const (1 : Matrix n n ℂ) x).congr_of_eventuallyEq heq
  have hv := congrArg (fun L : E →L[ℂ] Matrix n n ℂ ↦ L v) (hprod.unique h0)
  change (R x)ᵀ * fderiv ℂ R x v + (fderiv ℂ R x v)ᵀ * R x = 0 at hv
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [add_comm] at hv
  exact add_eq_zero_iff_eq_neg.mp hv

/-- **Skew-symmetry of the right-invariant Maurer--Cartan form `(dR) * Rᵀ`.** -/
theorem skew_right_of_orthogonal_hasFDerivAt [DecidableEq n] {R : E → Matrix n n ℂ} {x : E}
    (hR : DifferentiableAt ℂ R x) (horth : ∀ᶠ y in 𝓝 x, R y ∈ Matrix.orthogonalGroup n ℂ)
    (v : E) :
    (fderiv ℂ R x v * (R x)ᵀ)ᵀ = -(fderiv ℂ R x v * (R x)ᵀ) := by
  have heq : (fun y ↦ R y * (R y)ᵀ) =ᶠ[𝓝 x] fun _ ↦ (1 : Matrix n n ℂ) := by
    filter_upwards [horth] with y hy
    exact (Matrix.mem_orthogonalGroup_iff n ℂ).mp hy
  have hdT : HasFDerivAt (fun y ↦ (R y)ᵀ) ((transposeCLM n).comp (fderiv ℂ R x)) x :=
    (transposeCLM n).hasFDerivAt.comp x hR.hasFDerivAt
  have hprod :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
      (R x, (R x)ᵀ)).comp x (hR.hasFDerivAt.prodMk hdT)
  have h0 : HasFDerivAt (fun y ↦ R y * (R y)ᵀ) (0 : E →L[ℂ] Matrix n n ℂ) x :=
    (hasFDerivAt_const (1 : Matrix n n ℂ) x).congr_of_eventuallyEq heq
  have hv := congrArg (fun L : E →L[ℂ] Matrix n n ℂ ↦ L v) (hprod.unique h0)
  change R x * (fderiv ℂ R x v)ᵀ + fderiv ℂ R x v * (R x)ᵀ = 0 at hv
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact add_eq_zero_iff_eq_neg.mp hv

private lemma hasFDerivAt_leftMaurerCartan {R : E → Matrix n n ℂ} {x : E}
    (hR : ContDiffAt ℂ 2 R x) :
    let S₀ : E → E →L[ℂ] Matrix n n ℂ :=
      fun y ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R y)ᵀ).comp (fderiv ℂ R y)
    HasFDerivAt S₀
      ((ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ))
        (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)ᵀ) ∘L fderiv ℂ (fderiv ℂ R) x +
      ((ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ)).flip (fderiv ℂ R x)) ∘L
        (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) ∘L (transposeCLM n ∘L fderiv ℂ R x))) x := by
  have hdR1 : DifferentiableAt ℂ R x := hR.differentiableAt (by decide)
  have hdR2 : DifferentiableAt ℂ (fderiv ℂ R) x :=
    (hR.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R y)ᵀ)
      (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) ∘L (transposeCLM n ∘L fderiv ℂ R x)) x :=
    (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).hasFDerivAt.comp x
      ((transposeCLM n).hasFDerivAt.comp x hdR1.hasFDerivAt)
  have hc := (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ)
    (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
    (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)ᵀ, fderiv ℂ R x)
  refine (hc.comp x (h1.prodMk hdR2.hasFDerivAt)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp [add_comm]

/-- **Maurer--Cartan equation for `O_n(ℂ)`-valued maps (`dS + S ∧ S = 0`).** If `R` is `C²` at
`x`, takes values in `Matrix.orthogonalGroup n ℂ` near `x`, and `S y v = (R y)ᵀ * fderiv ℂ R y v`
near `x`, then `matExtDeriv S x v w + matWedge S S x v w = 0` for all `v, w`. -/
theorem maurerCartan_of_orthogonal [DecidableEq n]
    {R : E → Matrix n n ℂ} {S : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hR : ContDiffAt ℂ 2 R x) (horth : ∀ᶠ y in 𝓝 x, R y ∈ Matrix.orthogonalGroup n ℂ)
    (hS : ∀ᶠ y in 𝓝 x, ∀ v, S y v = (R y)ᵀ * fderiv ℂ R y v) (v w : E) :
    matExtDeriv S x v w + matWedge S S x v w = 0 := by
  let S₀ : E → E →L[ℂ] Matrix n n ℂ :=
    fun y ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R y)ᵀ).comp (fderiv ℂ R y)
  have hSS₀ : S =ᶠ[𝓝 x] S₀ := by
    filter_upwards [hS] with y hy
    exact ContinuousLinearMap.ext fun u ↦ hy u
  have hdR1 : DifferentiableAt ℂ R x := hR.differentiableAt (by decide)
  have hsymm : fderiv ℂ (fderiv ℂ R) x v w = fderiv ℂ (fderiv ℂ R) x w v :=
    (hR.isSymmSndFDerivAt (by simp)).eq v w
  have hS_at (u : E) : S x u = (R x)ᵀ * fderiv ℂ R x u := hS.self_of_nhds u
  have hRS (u : E) : fderiv ℂ R x u = R x * S x u := by
    rw [hS_at, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff n ℂ).mp horth.self_of_nhds,
      one_mul]
  have hskew (u : E) : (fderiv ℂ R x u)ᵀ = -(S x u) * (R x)ᵀ := by
    rw [hRS u, Matrix.transpose_mul]
    congr 1
    have hs := skew_of_orthogonal_hasFDerivAt hdR1 horth u
    simpa [hS_at u] using hs
  have hRR : (R x)ᵀ * R x = 1 := (Matrix.mem_orthogonalGroup_iff' n ℂ).mp horth.self_of_nhds
  have hfS (a b : E) :
      fderiv ℂ S x a b = -(S x a) * S x b + (R x)ᵀ * fderiv ℂ (fderiv ℂ R) x a b := by
    rw [hSS₀.fderiv_eq, (hasFDerivAt_leftMaurerCartan hR).fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', transposeCLM_apply]
    rw [hskew a, hRS b, add_comm]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R x)ᵀ (R x), hRR, one_mul]
  rw [matExtDeriv_def, matWedge_def, hfS v w, hfS w v, hsymm]
  simp only [neg_mul]
  abel

/-- **Analytic Maurer--Cartan theorem for `O_n(ℂ)`-valued maps.** Convenience variant of
`Complex.maurerCartan_of_orthogonal` taking `AnalyticAt ℂ R x`. -/
theorem maurerCartan_of_analyticAt_orthogonal [DecidableEq n] {R : E → Matrix n n ℂ}
    {S : E → E →L[ℂ] Matrix n n ℂ} {x : E} (hR : AnalyticAt ℂ R x)
    (horth : ∀ᶠ y in 𝓝 x, R y ∈ Matrix.orthogonalGroup n ℂ)
    (hS : ∀ᶠ y in 𝓝 x, ∀ v, S y v = (R y)ᵀ * fderiv ℂ R y v) (v w : E) :
    matExtDeriv S x v w + matWedge S S x v w = 0 :=
  maurerCartan_of_orthogonal (hR.contDiffAt (n := (2 : ℕ))) horth hS v w

private lemma hasFDerivAt_rightMaurerCartan {R : E → Matrix n n ℂ} {x : E}
    (hR : ContDiffAt ℂ 2 R x) :
    let ω₀ : E → E →L[ℂ] Matrix n n ℂ :=
      fun y ↦ ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R y)ᵀ).comp (fderiv ℂ R y)
    HasFDerivAt ω₀
      ((ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ))
        ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R x)ᵀ) ∘L fderiv ℂ (fderiv ℂ R) x +
      ((ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ)).flip (fderiv ℂ R x)) ∘L
        ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip ∘L (transposeCLM n ∘L fderiv ℂ R x)))
      x := by
  have hdR1 : DifferentiableAt ℂ R x := hR.differentiableAt (by decide)
  have hdR2 : DifferentiableAt ℂ (fderiv ℂ R) x :=
    (hR.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R y)ᵀ)
      ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip ∘L (transposeCLM n ∘L fderiv ℂ R x)) x :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip).hasFDerivAt.comp x
      ((transposeCLM n).hasFDerivAt.comp x hdR1.hasFDerivAt)
  have hc := (ContinuousLinearMap.compL ℂ E (Matrix n n ℂ)
    (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R x)ᵀ, fderiv ℂ R x)
  refine (hc.comp x (h1.prodMk hdR2.hasFDerivAt)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp [add_comm]

/-- **Right-invariant Maurer--Cartan equation for `O_n(ℂ)`-valued maps (`dω - ω ∧ ω = 0`).** If
`R` is `C²` at `x`, takes values in `Matrix.orthogonalGroup n ℂ` near `x`, and
`ω y v = fderiv ℂ R y v * (R y)ᵀ` near `x`, then `matExtDeriv ω x v w - matWedge ω ω x v w = 0`
for all `v, w`. -/
theorem maurerCartan_right_of_orthogonal [DecidableEq n]
    {R : E → Matrix n n ℂ} {ω : E → E →L[ℂ] Matrix n n ℂ}
    {x : E} (hR : ContDiffAt ℂ 2 R x) (horth : ∀ᶠ y in 𝓝 x, R y ∈ Matrix.orthogonalGroup n ℂ)
    (hω : ∀ᶠ y in 𝓝 x, ∀ v, ω y v = fderiv ℂ R y v * (R y)ᵀ) (v w : E) :
    matExtDeriv ω x v w - matWedge ω ω x v w = 0 := by
  let ω₀ : E → E →L[ℂ] Matrix n n ℂ :=
    fun y ↦ ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R y)ᵀ).comp (fderiv ℂ R y)
  have hωω₀ : ω =ᶠ[𝓝 x] ω₀ := by
    filter_upwards [hω] with y hy
    exact ContinuousLinearMap.ext fun u ↦ hy u
  have hdR1 : DifferentiableAt ℂ R x := hR.differentiableAt (by decide)
  have hsymm : fderiv ℂ (fderiv ℂ R) x v w = fderiv ℂ (fderiv ℂ R) x w v :=
    (hR.isSymmSndFDerivAt (by simp)).eq v w
  have hω_at (u : E) : ω x u = fderiv ℂ R x u * (R x)ᵀ := hω.self_of_nhds u
  have hωR (u : E) : fderiv ℂ R x u = ω x u * R x := by
    rw [hω_at, Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' n ℂ).mp horth.self_of_nhds,
      mul_one]
  have hskew (u : E) : (fderiv ℂ R x u)ᵀ = (R x)ᵀ * -(ω x u) := by
    rw [hωR u, Matrix.transpose_mul]
    congr 1
    have hs := skew_right_of_orthogonal_hasFDerivAt hdR1 horth u
    simpa [hω_at u] using hs
  have hRR : R x * (R x)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℂ).mp horth.self_of_nhds
  have hfω (a b : E) :
      fderiv ℂ ω x a b = -(ω x b * ω x a) + fderiv ℂ (fderiv ℂ R) x a b * (R x)ᵀ := by
    rw [hωω₀.fderiv_eq, (hasFDerivAt_rightMaurerCartan hR).fderiv]
    simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', transposeCLM_apply]
    rw [hωR b, hskew a, add_comm]
    congr 1
    rw [mul_neg, mul_neg, Matrix.mul_assoc (ω x b) (R x), ← Matrix.mul_assoc (R x) (R x)ᵀ, hRR,
      one_mul]
  rw [matExtDeriv_def, matWedge_def, hfω v w, hfω w v, hsymm]
  abel

end MaurerCartanFrobenius

/-! ### 3. Preservation of Complex Orthogonality and Concrete Witnesses -/

section OrthogonalityPreservation

variable {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n]

private lemma hasFDerivWithinAt_mul_transpose_zero
    {U : Set E} {R : E → Matrix n n ℂ} {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hskew : ∀ v, (Θ x v)ᵀ = -(Θ x v))
    (hR : HasFDerivWithinAt R ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)).comp (Θ x)) U x) :
    HasFDerivWithinAt (fun y ↦ R y * (R y)ᵀ) (0 : E →L[ℂ] Matrix n n ℂ) U x := by
  have hdT : HasFDerivWithinAt (fun y ↦ (R y)ᵀ)
      ((transposeCLM n).comp ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)).comp (Θ x)))
      U x :=
    (transposeCLM n).hasFDerivAt.comp_hasFDerivWithinAt x hR
  have hprod :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
      (R x, (R x)ᵀ)).comp_hasFDerivWithinAt x (hR.prodMk hdT)
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change R x * ((R x * Θ x v)ᵀ) + (R x * Θ x v) * (R x)ᵀ = 0
  rw [Matrix.transpose_mul, hskew v, neg_mul, mul_neg, Matrix.mul_assoc, neg_add_cancel]

private lemma hasFDerivWithinAt_transpose_mul_zero
    {U : Set E} {R : E → Matrix n n ℂ} {Θ : E → E →L[ℂ] Matrix n n ℂ} {x : E}
    (hskew : ∀ v, (Θ x v)ᵀ = -(Θ x v))
    (hR : HasFDerivWithinAt R
      (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R x)).comp (Θ x)) U x) :
    HasFDerivWithinAt (fun y ↦ (R y)ᵀ * R y) (0 : E →L[ℂ] Matrix n n ℂ) U x := by
  have hdT : HasFDerivWithinAt (fun y ↦ (R y)ᵀ)
      ((transposeCLM n).comp
        (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R x)).comp (Θ x))) U x :=
    (transposeCLM n).hasFDerivAt.comp_hasFDerivWithinAt x hR
  have hprod :=
    ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).isBoundedBilinearMap.hasFDerivAt
      ((R x)ᵀ, R x)).comp_hasFDerivWithinAt x (hdT.prodMk hR)
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change (R x)ᵀ * (Θ x v * R x) + (Θ x v * R x)ᵀ * R x = 0
  rw [Matrix.transpose_mul, hskew v, mul_neg, neg_mul, Matrix.mul_assoc, add_neg_cancel]

/-- **Preservation of complex orthogonality on convex sets (`dR = R * Θ`).** If `U` is convex,
`Θ` takes skew-symmetric matrix values on `U`, `R` satisfies
`HasFDerivWithinAt R ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)).comp (Θ x)) U x` on `U`,
and `R x₀ ∈ Matrix.orthogonalGroup n ℂ` at some `x₀ ∈ U`, then `R x ∈ Matrix.orthogonalGroup n ℂ`
for all `x ∈ U`. -/
theorem isOrthogonal_of_hasFDerivWithinAt_mul_skew [DecidableEq n]
    {U : Set E} {x₀ : E} {R : E → Matrix n n ℂ} {Θ : E → E →L[ℂ] Matrix n n ℂ}
    (hU : Convex ℝ U) (hx₀ : x₀ ∈ U)
    (hskew : ∀ x ∈ U, ∀ v, (Θ x v)ᵀ = -(Θ x v))
    (hR : ∀ x ∈ U,
      HasFDerivWithinAt R ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)).comp (Θ x)) U x)
    (h0 : R x₀ ∈ Matrix.orthogonalGroup n ℂ) :
    ∀ x ∈ U, R x ∈ Matrix.orthogonalGroup n ℂ := by
  have hQ0 : ∀ x ∈ U, HasFDerivWithinAt (fun y ↦ R y * (R y)ᵀ) (0 : E →L[ℝ] Matrix n n ℂ) U x :=
    fun x hx ↦ (hasFDerivWithinAt_mul_transpose_zero (hskew x hx) (hR x hx)).restrictScalars ℝ
  intro x hx
  have hnorm : ‖R x * (R x)ᵀ - R x₀ * (R x₀)ᵀ‖ ≤ (0 : ℝ) * ‖x - x₀‖ :=
    hU.norm_image_sub_le_of_norm_hasFDerivWithin_le hQ0 (fun _ _ ↦ by simp) hx₀ hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  rw [Matrix.mem_orthogonalGroup_iff, hnorm]
  exact (Matrix.mem_orthogonalGroup_iff n ℂ).mp h0

/-- **Preservation of complex orthogonality on connected open sets (`dR = R * Θ`).** If `U` is
open and preconnected, `Θ` takes skew-symmetric matrix values on `U`, `R` solves `dR = R * Θ` on
`U`, and `R x₀ ∈ Matrix.orthogonalGroup n ℂ` at some `x₀ ∈ U`, then
`R x ∈ Matrix.orthogonalGroup n ℂ` for all `x ∈ U`. -/
theorem isOrthogonal_of_hasFDerivAt_mul_skew [DecidableEq n]
    {U : Set E} {x₀ : E} {R : E → Matrix n n ℂ} {Θ : E → E →L[ℂ] Matrix n n ℂ}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hx₀ : x₀ ∈ U)
    (hskew : ∀ x ∈ U, ∀ v, (Θ x v)ᵀ = -(Θ x v))
    (hR : ∀ x ∈ U,
      HasFDerivAt R ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)).comp (Θ x)) x)
    (h0 : R x₀ ∈ Matrix.orthogonalGroup n ℂ) :
    ∀ x ∈ U, R x ∈ Matrix.orthogonalGroup n ℂ := by
  have hQ0 : ∀ x ∈ U, HasFDerivAt (fun y ↦ R y * (R y)ᵀ) (0 : E →L[ℝ] Matrix n n ℂ) x :=
    fun x hx ↦ (hasFDerivWithinAt_univ.mp
      (hasFDerivWithinAt_mul_transpose_zero (hskew x hx)
        (hR x hx).hasFDerivWithinAt)).restrictScalars ℝ
  intro x hx
  have hconst : R x * (R x)ᵀ = R x₀ * (R x₀)ᵀ :=
    hU.is_const_of_fderiv_eq_zero hUconn
      (fun y hy ↦ (hQ0 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hQ0 y hy).fderiv) hx hx₀
  rw [Matrix.mem_orthogonalGroup_iff, hconst]
  exact (Matrix.mem_orthogonalGroup_iff n ℂ).mp h0

/-- **Preservation of complex orthogonality on connected open sets (`dR = Θ * R`).** -/
theorem isOrthogonal_of_hasFDerivAt_skew_mul [DecidableEq n]
    {U : Set E} {x₀ : E} {R : E → Matrix n n ℂ} {Θ : E → E →L[ℂ] Matrix n n ℂ}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hx₀ : x₀ ∈ U)
    (hskew : ∀ x ∈ U, ∀ v, (Θ x v)ᵀ = -(Θ x v))
    (hR : ∀ x ∈ U,
      HasFDerivAt R (((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip (R x)).comp (Θ x)) x)
    (h0 : R x₀ ∈ Matrix.orthogonalGroup n ℂ) :
    ∀ x ∈ U, R x ∈ Matrix.orthogonalGroup n ℂ := by
  have hQ0 : ∀ x ∈ U, HasFDerivAt (fun y ↦ (R y)ᵀ * R y) (0 : E →L[ℝ] Matrix n n ℂ) x :=
    fun x hx ↦ (hasFDerivWithinAt_univ.mp
      (hasFDerivWithinAt_transpose_mul_zero (hskew x hx)
        (hR x hx).hasFDerivWithinAt)).restrictScalars ℝ
  intro x hx
  have hconst : (R x)ᵀ * R x = (R x₀)ᵀ * R x₀ :=
    hU.is_const_of_fderiv_eq_zero hUconn
      (fun y hy ↦ (hQ0 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hQ0 y hy).fderiv) hx hx₀
  rw [Matrix.mem_orthogonalGroup_iff', hconst]
  exact (Matrix.mem_orthogonalGroup_iff' n ℂ).mp h0

/-- **Local integration of skew-symmetric Maurer--Cartan forms into `O_n(ℂ)`.** Let `E` be a
finite-dimensional complex normed space, let `Θ : E → E →L[ℂ] Matrix n n ℂ` be analytic at `x₀`,
skew-symmetric near `x₀`, and satisfy the Maurer--Cartan equation `dΘ + Θ ∧ Θ = 0` near `x₀`.
For any initial matrix `R₀ ∈ Matrix.orthogonalGroup n ℂ`, there exists an analytic local map
`R : E → Matrix n n ℂ` with `R x₀ = R₀` solving `dR = R * Θ` and taking values in
`Matrix.orthogonalGroup n ℂ` on a neighborhood of `x₀`. -/
theorem exists_analyticAt_orthogonal_of_maurerCartan_skew [DecidableEq n]
    [FiniteDimensional ℂ E] {Θ : E → E →L[ℂ] Matrix n n ℂ} {x₀ : E} {R₀ : Matrix n n ℂ}
    (hΘ : AnalyticAt ℂ Θ x₀)
    (hskew : ∀ᶠ x in 𝓝 x₀, ∀ v, (Θ x v)ᵀ = -(Θ x v))
    (hmc : ∀ᶠ x in 𝓝 x₀, ∀ v w, matExtDeriv Θ x v w + matWedge Θ Θ x v w = 0)
    (h0 : R₀ ∈ Matrix.orthogonalGroup n ℂ) :
    ∃ R : E → Matrix n n ℂ, R x₀ = R₀ ∧ AnalyticAt ℂ R x₀ ∧
      ∀ᶠ x in 𝓝 x₀,
        HasFDerivAt R ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (R x)).comp (Θ x)) x ∧
          R x ∈ Matrix.orthogonalGroup n ℂ := by
  let F : E × Matrix n n ℂ → E →L[ℂ] Matrix n n ℂ :=
    fun p ↦ (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2).comp (Θ p.1)
  have hF : AnalyticAt ℂ F (x₀, R₀) := by
    have hm : AnalyticAt ℂ (fun p : E × Matrix n n ℂ ↦ ContinuousLinearMap.mul ℂ (Matrix n n ℂ) p.2)
        (x₀, R₀) :=
      ((ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).analyticAt R₀).comp analyticAt_snd
    have hΘp : AnalyticAt ℂ (fun p : E × Matrix n n ℂ ↦ Θ p.1) (x₀, R₀) :=
      hΘ.comp analyticAt_fst
    exact ((ContinuousLinearMap.compL ℂ E (Matrix n n ℂ) (Matrix n n ℂ)).analyticAt_bilinear
      (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) R₀, Θ x₀)).comp₂ hm hΘp
  have hint : ∀ᶠ p in 𝓝 (x₀, R₀), TauCeti.IsFrobeniusIntegrableAt F p := by
    have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ Θ x :=
      (AnalyticAt.eventually_analyticAt hΘ).mono fun _ h ↦ AnalyticAt.differentiableAt h
    filter_upwards [continuousAt_fst.eventually (hmc.and hdiff)] with p ⟨hpmc, hpΘ⟩
    exact isFrobeniusIntegrableAt_of_maurerCartan hpΘ p.2 hpmc
  obtain ⟨R, hR0, hRan, hRsol⟩ :=
    exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt hF hint
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hRsol.and hskew)
  have horth_ball : ∀ x ∈ Metric.ball x₀ r, R x ∈ Matrix.orthogonalGroup n ℂ :=
    isOrthogonal_of_hasFDerivAt_mul_skew Metric.isOpen_ball (convex_ball x₀ r).isPreconnected
      (Metric.mem_ball_self hr_pos) (fun x hx ↦ (hr_sub hx).2) (fun x hx ↦ (hr_sub hx).1)
      (hR0 ▸ h0)
  refine ⟨R, hR0, hRan, ?_⟩
  filter_upwards [hRsol, Metric.ball_mem_nhds x₀ hr_pos] with x hxsol hxball
  exact ⟨hxsol, horth_ball x hxball⟩

/-! ### 4. Concrete Non-Abelian Witnesses in Dimensions 2 and 3 -/

/-- The `2 × 2` complex rotation matrix `[[cos z, -sin z], [sin z, cos z]]`. -/
@[expose]
noncomputable def rotMat2 (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.cos z
    | 0, 1 => -Complex.sin z
    | 1, 0 => Complex.sin z
    | 1, 1 => Complex.cos z

@[simp]
theorem rotMat2_apply (z : ℂ) (i j : Fin 2) :
    rotMat2 z i j =
      match i, j with
      | 0, 0 => Complex.cos z
      | 0, 1 => -Complex.sin z
      | 1, 0 => Complex.sin z
      | 1, 1 => Complex.cos z :=
  rfl

@[simp]
theorem rotMat2_zero : rotMat2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The standard `2 × 2` skew-symmetric generator `[[0, -1], [1, 0]]`. -/
@[expose]
def jMat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

@[simp]
theorem jMat2_apply (i j : Fin 2) :
    jMat2 i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 :=
  rfl

@[simp]
theorem jMat2_transpose : jMat2ᵀ = -jMat2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma hasDerivAt_rotMat2 (z : ℂ) : HasDerivAt rotMat2 (rotMat2 z * jMat2) z := by
  have hpi : ∀ i j : Fin 2, HasDerivAt (fun w ↦ rotMat2 w i j) ((rotMat2 z * jMat2) i j) z := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotMat2_apply, jMat2_apply, Matrix.mul_apply, Fin.sum_univ_two,
        mul_zero, mul_neg, mul_one, zero_add, add_zero]
    · exact Complex.hasDerivAt_cos z
    · exact (Complex.hasDerivAt_sin z).neg
    · exact Complex.hasDerivAt_sin z
    · exact Complex.hasDerivAt_cos z
  exact hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hpi i j

/-- **Concrete `2 × 2` witness:** `Complex.rotMat2` solves `dR = R * (dz • jMat2)` everywhere on
`ℂ` and remains in `Matrix.orthogonalGroup (Fin 2) ℂ` by `isOrthogonal_of_hasFDerivAt_mul_skew`. -/
theorem rotMat2_mem_orthogonalGroup (z : ℂ) :
    rotMat2 z ∈ Matrix.orthogonalGroup (Fin 2) ℂ := by
  let Θ : ℂ → ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ (ContinuousLinearMap.id ℂ ℂ).smulRight jMat2
  have hskew : ∀ w ∈ (Set.univ : Set ℂ), ∀ v : ℂ, (Θ w v)ᵀ = -(Θ w v) := by
    intro _ _ v
    simp [Θ, Matrix.transpose_smul, jMat2_transpose]
  have hR : ∀ w ∈ (Set.univ : Set ℂ),
      HasFDerivAt rotMat2
        ((ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) (rotMat2 w)).comp (Θ w)) w := by
    intro w _
    refine (hasDerivAt_rotMat2 w).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [Θ]
  exact isOrthogonal_of_hasFDerivAt_mul_skew isOpen_univ isPreconnected_univ (Set.mem_univ 0)
    hskew hR (by simp) z (Set.mem_univ z)

/-- Concrete uniqueness witness for `Complex.rotMat2`: the analytic local Frobenius solution `u`
to `dR = R * (dz • jMat2)` with `u 0 = 1` agrees with `rotMat2` near `0`. -/
theorem rotMat2_eq_frobenius_sol :
    ∃ u : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      u 0 = 1 ∧ AnalyticAt ℂ u 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ),
        HasFDerivAt u
          ((ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) (u z)).comp
            ((ContinuousLinearMap.id ℂ ℂ).smulRight jMat2)) z) ∧
      u =ᶠ[𝓝 0] rotMat2 := by
  let Θ : ℂ → ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ (ContinuousLinearMap.id ℂ ℂ).smulRight jMat2
  let F : ℂ × Matrix (Fin 2) (Fin 2) ℂ → ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    fun p ↦ (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) p.2).comp (Θ p.1)
  have hΘ : Differentiable ℂ Θ := differentiable_const _
  have hint : ∀ᶠ p in 𝓝 ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ)),
      TauCeti.IsFrobeniusIntegrableAt F p := by
    refine Eventually.of_forall fun p ↦ isFrobeniusIntegrableAt_of_maurerCartan (hΘ p.1) p.2
      fun v w ↦ ?_
    simp [Θ, matExtDeriv, matWedge, smul_smul, mul_comm v w]
  have hF : AnalyticAt ℂ F ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hm : AnalyticAt ℂ
        (fun p : ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
          ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) p.2)
        ((0 : ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      ((ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).analyticAt _).comp analyticAt_snd
    exact ((ContinuousLinearMap.compL ℂ ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix (Fin 2) (Fin 2) ℂ)).analyticAt_bilinear _).comp₂ hm analyticAt_const
  obtain ⟨u, hu0, huan, husol⟩ :=
    exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt hF hint
  have hrot : ∀ᶠ z in 𝓝 (0 : ℂ), HasFDerivAt rotMat2 (F (z, rotMat2 z)) z := by
    refine Eventually.of_forall fun z ↦ (hasDerivAt_rotMat2 z).hasFDerivAt.congr_fderiv ?_
    ext v
    simp [F, Θ]
  refine ⟨u, hu0, huan, husol, ?_⟩
  exact eventuallyEq_analytic_of_eventually_hasFDerivAt (hu0 ▸ hF) husol hrot (by simp [hu0])

/-- Planar rotation in the `(0, 1)`-plane inside `Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def rotPlane12 (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => Complex.cos z
    | 0, 1 => -Complex.sin z
    | 1, 0 => Complex.sin z
    | 1, 1 => Complex.cos z
    | 2, 2 => 1
    | _, _ => 0

/-- Planar rotation in the `(1, 2)`-plane inside `Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def rotPlane23 (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => Complex.cos z
    | 1, 2 => -Complex.sin z
    | 2, 1 => Complex.sin z
    | 2, 2 => Complex.cos z
    | _, _ => 0

/-- A two-parameter non-abelian family `R₁₂(z₁) * R₂₃(z₂)` in `Matrix.orthogonalGroup (Fin 3) ℂ`. -/
noncomputable def rotMat3Pair (z : ℂ × ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  rotPlane12 z.1 * rotPlane23 z.2

@[simp]
theorem rotPlane12_zero : rotPlane12 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPlane12]

@[simp]
theorem rotPlane23_zero : rotPlane23 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotPlane23]

@[simp]
theorem rotMat3Pair_zero : rotMat3Pair (0, 0) = 1 := by
  simp [rotMat3Pair]

private lemma rotPlane12_mem_orthogonalGroup (z : ℂ) :
    rotPlane12 z ∈ Matrix.orthogonalGroup (Fin 3) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotPlane12, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> ring_nf <;>
    simp [Complex.cos_sq_add_sin_sq]

private lemma rotPlane23_mem_orthogonalGroup (z : ℂ) :
    rotPlane23 z ∈ Matrix.orthogonalGroup (Fin 3) ℂ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotPlane23, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> ring_nf <;>
    simp [Complex.cos_sq_add_sin_sq]

theorem rotMat3Pair_mem_orthogonalGroup (z : ℂ × ℂ) :
    rotMat3Pair z ∈ Matrix.orthogonalGroup (Fin 3) ℂ :=
  Submonoid.mul_mem _ (rotPlane12_mem_orthogonalGroup z.1) (rotPlane23_mem_orthogonalGroup z.2)

private lemma matrix_eq_sum_single3 (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A = ∑ i : Fin 3, ∑ j : Fin 3, A i j • Matrix.single i j (1 : ℂ) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.sum_apply, Matrix.single_apply, Fin.sum_univ_three]

private lemma analyticAt_rotPlane12 (z : ℂ) : AnalyticAt ℂ rotPlane12 z := by
  have heq : rotPlane12 = fun w ↦
      ∑ i : Fin 3, ∑ j : Fin 3, rotPlane12 w i j • Matrix.single i j (1 : ℂ) :=
    funext fun w ↦ matrix_eq_sum_single3 (rotPlane12 w)
  rw [heq]
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  refine AnalyticAt.fun_smul (E := ℂ) (F := Matrix (Fin 3) (Fin 3) ℂ) ?_ analyticAt_const
  fin_cases i <;> fin_cases j
  · exact Complex.analyticAt_cos
  · exact Complex.analyticAt_sin.neg
  · exact analyticAt_const
  · exact Complex.analyticAt_sin
  · exact Complex.analyticAt_cos
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const

private lemma analyticAt_rotPlane23 (z : ℂ) : AnalyticAt ℂ rotPlane23 z := by
  have heq : rotPlane23 = fun w ↦
      ∑ i : Fin 3, ∑ j : Fin 3, rotPlane23 w i j • Matrix.single i j (1 : ℂ) :=
    funext fun w ↦ matrix_eq_sum_single3 (rotPlane23 w)
  rw [heq]
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  refine AnalyticAt.fun_smul (E := ℂ) (F := Matrix (Fin 3) (Fin 3) ℂ) ?_ analyticAt_const
  fin_cases i <;> fin_cases j
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · exact Complex.analyticAt_cos
  · exact Complex.analyticAt_sin.neg
  · exact analyticAt_const
  · exact Complex.analyticAt_sin
  · exact Complex.analyticAt_cos

/-- **Non-abelian 3-dimensional Maurer--Cartan witness.** The Maurer--Cartan form
`S(z) := (rotMat3Pair z)ᵀ * D(rotMat3Pair)(z)` satisfies `matExtDeriv S + matWedge S S = 0` at
`(0, 0)` while having both `matWedge S S (0, 0) (1, 0) (0, 1) ≠ 0` and
`matExtDeriv S (0, 0) (1, 0) (0, 1) ≠ 0`. -/
theorem rotMat3Pair_maurerCartan :
    let S : ℂ × ℂ → (ℂ × ℂ) →L[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
      fun z ↦ (ContinuousLinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ) (rotMat3Pair z)ᵀ).comp
        (fderiv ℂ rotMat3Pair z)
    (∀ v w : ℂ × ℂ, matExtDeriv S (0, 0) v w + matWedge S S (0, 0) v w = 0) ∧
    matWedge S S (0, 0) (1, 0) (0, 1) ≠ 0 ∧
    matExtDeriv S (0, 0) (1, 0) (0, 1) ≠ 0 := by
  intro S
  have han : AnalyticAt ℂ rotMat3Pair ((0 : ℂ), (0 : ℂ)) :=
    ((analyticAt_rotPlane12 ((0 : ℂ), (0 : ℂ)).1).comp analyticAt_fst).mul
      ((analyticAt_rotPlane23 ((0 : ℂ), (0 : ℂ)).2).comp analyticAt_snd)
  have hmc : ∀ v w : ℂ × ℂ, matExtDeriv S (0, 0) v w + matWedge S S (0, 0) v w = 0 :=
    maurerCartan_of_analyticAt_orthogonal han (Eventually.of_forall rotMat3Pair_mem_orthogonalGroup)
      (Eventually.of_forall fun _ _ ↦ rfl)
  let J12 : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ match i.val, j.val with | 0, 1 => -1 | 1, 0 => 1 | _, _ => 0
  let J23 : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ match i.val, j.val with | 1, 2 => -1 | 2, 1 => 1 | _, _ => 0
  have hd12 : HasDerivAt rotPlane12 J12 0 := by
    refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [rotPlane12, J12]
    · simpa using Complex.hasDerivAt_cos 0
    · convert (Complex.hasDerivAt_sin 0).neg using 1
      simp
    · exact hasDerivAt_const 0 (0 : ℂ)
    · simpa using Complex.hasDerivAt_sin 0
    · simpa using Complex.hasDerivAt_cos 0
    · exact hasDerivAt_const 0 (0 : ℂ)
    · exact hasDerivAt_const 0 (0 : ℂ)
    · exact hasDerivAt_const 0 (0 : ℂ)
    · exact hasDerivAt_const 0 (1 : ℂ)
  have hd23 : HasDerivAt rotPlane23 J23 0 := by
    refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [rotPlane23, J23]
    · exact hasDerivAt_const 0 (1 : ℂ)
    · exact hasDerivAt_const 0 (0 : ℂ)
    · exact hasDerivAt_const 0 (0 : ℂ)
    · exact hasDerivAt_const 0 (0 : ℂ)
    · simpa using Complex.hasDerivAt_cos 0
    · convert (Complex.hasDerivAt_sin 0).neg using 1
      simp
    · exact hasDerivAt_const 0 (0 : ℂ)
    · simpa using Complex.hasDerivAt_sin 0
    · simpa using Complex.hasDerivAt_cos 0
  have hd1 := hd12.hasFDerivAt.comp ((0 : ℂ), (0 : ℂ))
    (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  have hd2 := hd23.hasFDerivAt.comp ((0 : ℂ), (0 : ℂ))
    (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  have hdPair : HasFDerivAt rotMat3Pair
      (((ContinuousLinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ)).isBoundedBilinearMap.deriv
        (rotPlane12 0, rotPlane23 0)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ J12 ∘L ContinuousLinearMap.fst ℂ ℂ ℂ).prod
          (ContinuousLinearMap.toSpanSingleton ℂ J23 ∘L ContinuousLinearMap.snd ℂ ℂ ℂ)))
      ((0 : ℂ), (0 : ℂ)) :=
    (((ContinuousLinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ)).isBoundedBilinearMap.hasFDerivAt
      (rotPlane12 0, rotPlane23 0)).comp ((0 : ℂ), (0 : ℂ))
      (hd1.prodMk hd2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hS10 : S (0, 0) (1, 0) = J12 := by
    dsimp only [S]
    rw [hdPair.fderiv]
    change (rotMat3Pair (0, 0))ᵀ *
      (rotPlane12 0 * ((0 : ℂ) • J23) + ((1 : ℂ) • J12) * rotPlane23 0) = J12
    simp only [rotMat3Pair_zero, Matrix.transpose_one, one_mul, rotPlane12_zero,
      rotPlane23_zero, zero_smul, one_smul, mul_zero, mul_one, zero_add]
  have hS01 : S (0, 0) (0, 1) = J23 := by
    dsimp only [S]
    rw [hdPair.fderiv]
    change (rotMat3Pair (0, 0))ᵀ *
      (rotPlane12 0 * ((1 : ℂ) • J23) + ((0 : ℂ) • J12) * rotPlane23 0) = J23
    simp only [rotMat3Pair_zero, Matrix.transpose_one, one_mul, rotPlane12_zero,
      rotPlane23_zero, zero_smul, one_smul, mul_one, add_zero]
  have hw_ne : matWedge S S (0, 0) (1, 0) (0, 1) ≠ 0 := by
    intro h0
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) h0
    simp [matWedge_def, hS10, hS01, J12, J23, Matrix.mul_apply, Fin.sum_univ_three] at h02
  have hd_ne : matExtDeriv S (0, 0) (1, 0) (0, 1) ≠ 0 := by
    intro h0
    have hsum := hmc (1, 0) (0, 1)
    rw [h0, zero_add] at hsum
    exact hw_ne hsum
  exact ⟨hmc, hw_ne, hd_ne⟩

end OrthogonalityPreservation

end MatrixForms

end Complex
