/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BVectorGeometry
public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarGeometry
public import PaperLib.Analysis.MicrolocalRadialPropagation.BoundaryGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PaperLib.Geometry.Riemannian.ProductVolume
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Collar-Product Riemannian Metrics and Volume Decomposition

Constructs (under standard Lean axioms) a smooth Riemannian metric on a compact manifold with
boundary $(X, \rho)$ that agrees on an inner collar $\{x \in X \mid \rho(x) < \delta\}$
($0 < \delta < \varepsilon$) with the pullback of a product metric $g_{\partial X} \oplus dt^2$
along a $\rho$-adapted collar diffeomorphism
$c : \{x \mid \rho(x) < \varepsilon\} \simeq_m^\infty \partial X \times [0, \varepsilon)$.

Identifies the Riemannian volume of the normal collar interval $[0, \delta)$ with Lebesgue measure
and combines this with product Riemannian volume and open isometric embedding pushforward to deduce
the exact Fubini integration formula on any inner collar $\{x \in X \mid \rho(x) < \delta\}$ with
$0 < \delta \le \varepsilon$.

## Main declarations

- `PaperLib.Analysis.MicrolocalRadialPropagation.NormalHalf`,
  `PaperLib.Analysis.MicrolocalRadialPropagation.normalIntervalMetric`: half-open normal collar
  interval `[0, ε)` and its standard Euclidean metric `dt^2`.
- `PaperLib.Analysis.MicrolocalRadialPropagation.IsCollarProductMetric`,
  `PaperLib.Analysis.MicrolocalRadialPropagation.IsCollarProductMetric.mono`: predicate stating
  that the metric on `X` is the pullback of the product metric `g_∂ ⊕ dt^2` on
  `{x | ρ x < δ}`, together with monotonicity in `δ`.
- `PaperLib.Analysis.MicrolocalRadialPropagation.exists_collarProductMetric`: existence of smooth
  metrics on `∂X` and `X` satisfying `IsCollarProductMetric c δ` for any `0 < δ < c.eps`.
- `PaperLib.Analysis.MicrolocalRadialPropagation.map_normalCoordVal_riemannianVolume`: pushforward
  of the Riemannian volume on `[0, δ)` to Lebesgue measure restricted to `[0, δ)`.
- `PaperLib.Analysis.MicrolocalRadialPropagation.collarSubOpens`,
  `PaperLib.Analysis.MicrolocalRadialPropagation.collarParam`,
  `PaperLib.Analysis.MicrolocalRadialPropagation.collarSubMap`: inner collar open set
  `{x | ρ x < δ}`, collar parametrization `∂X × [0, c.eps) → X`, and inner collar open isometric
  embedding `∂X × [0, δ) → X`.
- `PaperLib.Analysis.MicrolocalRadialPropagation.integral_collar_eq`: exact Fubini formula for
  Bochner-integrable functions supported in `{x | ρ x < δ}` (`0 < δ ≤ c.eps`).

## References

- Richard B. Melrose, *Transformation of boundary problems*, Acta Mathematica 147 (1981),
  149–236. DOI: `10.1007/bf02392873`.
- Rafe Mazzeo, *Elliptic theory of differential edge operators I*, Communications in Partial
  Differential Equations 16 (1991), 1615–1664. DOI: `10.1080/03605309108820815`.
- Richard B. Melrose, *The Atiyah-Patodi-Singer Index Theorem*, Research Notes in Mathematics 4,
  A K Peters / CRC Press, 1993. DOI: `10.1201/9781439864609`.
- Michael E. Taylor, *Partial Differential Equations II: Qualitative Studies of Linear Equations*,
  Applied Mathematical Sciences 116, Springer, 1996. DOI: `10.1007/978-1-4419-7052-7`.
-/

public section

noncomputable section

open Bundle FiberBundle MeasureTheory Microlocal Riemannian.Tensor Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold TauCeti

namespace PaperLib.Analysis.MicrolocalRadialPropagation

universe u

section NormalMetric

/-- Half-open normal collar interval `[0, ε)` as an open submanifold of `EuclideanHalfSpace 1`. -/
abbrev NormalHalf (ε : ℝ) := TauCeti.EuclideanHalfSpace.normalIioOpens ε

private def normalCoordProj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma normalIntervalForm_pos (v : EuclideanSpace ℝ (Fin 1)) (hv : v ≠ 0) :
    0 < normalCoordProj v * normalCoordProj v :=
  mul_self_pos.mpr fun h0 ↦ hv <| (EuclideanSpace.equiv (Fin 1) ℝ).injective <|
    funext fun i ↦ by fin_cases i; exact h0

private def normalIntervalFormAt {ε : ℝ} (t : NormalHalf ε) :
    TangentSpace (𝓡∂ 1) t →L[ℝ] TangentSpace (𝓡∂ 1) t →L[ℝ] ℝ :=
  normalCoordProj.smulRight normalCoordProj

/-- Standard Euclidean metric `dt^2` on the normal collar interval `[0, ε)`. -/
def normalIntervalMetric (ε : ℝ) :
    Bundle.ContMDiffRiemannianMetric (𝓡∂ 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun t : NormalHalf ε ↦ TangentSpace (𝓡∂ 1) t) where
  inner t := normalIntervalFormAt t
  symm _ v w := mul_comm (normalCoordProj v) (normalCoordProj w)
  pos _ v hv := normalIntervalForm_pos v hv
  isVonNBounded t := by
    let _ : NormedAddCommGroup (TangentSpace (𝓡∂ 1) t) :=
      inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 1)))
    let _ : NormedSpace ℝ (TangentSpace (𝓡∂ 1) t) :=
      inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin 1)))
    exact (normalIntervalFormAt t).isVonNBounded_setOf_lt_one_of_pos
      normalIntervalForm_pos
  contMDiff t₀ := by
    rw [contMDiffAt_section_iff]
    have hconst : ContMDiffAt (𝓡∂ 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∞
        (fun _ : NormalHalf ε ↦ normalCoordProj.smulRight normalCoordProj) t₀ := contMDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (EuclideanHalfSpace 1) t₀).open_source.mem_nhds
      (mem_chart_source (EuclideanHalfSpace 1) t₀)] with t ht
    ext v w
    rw [Bundle.trivializationAt_bilinearForm_apply ht]
    have htc : tangentCoordChange (𝓡∂ 1) t₀ t t = ContinuousLinearMap.id ℝ _ := by
      have hsymm : ∀ y ∈ (extChartAt (𝓡∂ 1) t).target, ((extChartAt (𝓡∂ 1) t).symm y).1.1 = y :=
        fun y hy ↦ (extChartAt (𝓡∂ 1) t).right_inv hy
      have heq : extChartAt (𝓡∂ 1) t₀ ∘ (extChartAt (𝓡∂ 1) t).symm =ᶠ[𝓝[range (𝓡∂ 1)]
          (extChartAt (𝓡∂ 1) t t)] id := by
        filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 1) t] with y hy
        exact hsymm y hy
      refine ContinuousLinearMap.ext fun u ↦ ?_
      change fderivWithin ℝ (extChartAt (𝓡∂ 1) t₀ ∘ (extChartAt (𝓡∂ 1) t).symm)
        (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) t t) u = u
      rw [heq.fderivWithin_eq (hsymm _ (mem_extChartAt_target t)),
        fderivWithin_id ((𝓡∂ 1).uniqueDiffOn _
          (extChartAt_target_subset_range t (mem_extChartAt_target t)))]
      rfl
    rw [htc]; rfl

@[simp]
lemma normalIntervalMetric_inner (ε : ℝ) (t : NormalHalf ε) (v w : TangentSpace (𝓡∂ 1) t) :
    (normalIntervalMetric ε).inner t v w = @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v w := by
  let v' : EuclideanSpace ℝ (Fin 1) := v
  let w' : EuclideanSpace ℝ (Fin 1) := w
  change normalCoordProj v' * normalCoordProj w' = @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v' w'
  simp [normalCoordProj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

end NormalMetric

section CollarProductMetric

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Predicate stating that the Riemannian metric on `X` agrees on `{x | ρ x < δ}` with the
pullback of the product metric `g_∂ ⊕ dt^2` along `c.toDiffeomorph`. -/
def IsCollarProductMetric (c : RhoCollar ρ) (δ : ℝ)
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] : Prop :=
  ∀ (x : c.collarOpens), ρ x.1 < δ →
    ∀ (v w : TangentSpace (𝓡∂ (n + 1)) x.1),
      ⟪v, w⟫_ℝ =
        ⟪(TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x v)).1,
          (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x w)).1⟫_ℝ +
          @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
            (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x v)).2
            (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x w)).2

/-- Monotonicity of `IsCollarProductMetric` under shrinking the inner collar radius. -/
lemma IsCollarProductMetric.mono {c : RhoCollar ρ}
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hc : IsCollarProductMetric c δ₂) :
    IsCollarProductMetric c δ₁ :=
  fun x hx ↦ hc x (lt_of_lt_of_le hx hδ)

private def collarBlend (δ ε t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - δ) / ((ε - δ) / 2))

private lemma contDiff_collarBlend (δ ε : ℝ) : ContDiff ℝ ∞ (collarBlend δ ε) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ((ε - δ) / 2)))

private lemma collarBlend_nonneg (δ ε t : ℝ) : 0 ≤ collarBlend δ ε t := by
  dsimp only [collarBlend]
  linarith [Real.smoothTransition.le_one ((t - δ) / ((ε - δ) / 2))]

private lemma collarBlend_le_one (δ ε t : ℝ) : collarBlend δ ε t ≤ 1 := by
  dsimp only [collarBlend]
  linarith [Real.smoothTransition.nonneg ((t - δ) / ((ε - δ) / 2))]

private lemma collarBlend_eq_one {δ ε t : ℝ} (hδε : δ < ε) (ht : t ≤ δ) :
    collarBlend δ ε t = 1 := by
  dsimp only [collarBlend]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)), sub_zero]

private lemma collarBlend_eq_zero {δ ε t : ℝ} (hδε : δ < ε) (ht : (δ + ε) / 2 ≤ t) :
    collarBlend δ ε t = 0 := by
  dsimp only [collarBlend]
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith)).mpr (by linarith)), sub_self]

private def collarExtendMap (c : RhoCollar ρ) (y₀ : ↥((𝓡∂ (n + 1)).boundary X)) (x : X) :
    ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf c.eps :=
  let _ := Classical.dec (x ∈ c.collarOpens)
  if hx : x ∈ c.collarOpens then c.toDiffeomorph ⟨x, hx⟩
  else (y₀, ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
    simpa [TauCeti.EuclideanHalfSpace.mem_normalIioOpens] using c.eps_pos⟩)

private lemma collarExtendMap_eq (c : RhoCollar ρ) (y₀ : ↥((𝓡∂ (n + 1)).boundary X))
    (x : c.collarOpens) : collarExtendMap c y₀ x.1 = c.toDiffeomorph x := by
  classical
  simp only [collarExtendMap, dite_eq_left x.2]

private lemma contMDiffAt_collarExtendMap
    (c : RhoCollar ρ) (y₀ : ↥((𝓡∂ (n + 1)).boundary X)) (x₀ : c.collarOpens) :
    ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (collarExtendMap c y₀) x₀.1 := by
  classical
  let g : X → c.collarOpens := fun x ↦ if hx : x ∈ c.collarOpens then ⟨x, hx⟩ else x₀
  have hg_at : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ g x₀.1 := by
    rw [← ContMDiffAt.subtypeVal_comp_iff c.collarOpens g x₀.1]
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [c.collarOpens.isOpen.mem_nhds x₀.2] with x hx
    have hx' : x ∈ c.collarOpens := hx
    simp only [Function.comp_apply, g, dite_eq_left hx', id_eq]
  have hgx₀ : g x₀.1 = x₀ := by simp only [g, dite_eq_left x₀.2]
  have hdiff_at : ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ c.toDiffeomorph (g x₀.1) := by
    rw [hgx₀]; exact c.toDiffeomorph.contMDiff x₀
  refine (hdiff_at.comp x₀.1 hg_at).congr_of_eventuallyEq ?_
  filter_upwards [c.collarOpens.isOpen.mem_nhds x₀.2] with x hx
  have hx' : x ∈ c.collarOpens := hx
  simpa only [Function.comp_apply, g, dite_eq_left hx'] using collarExtendMap_eq c y₀ ⟨x, hx'⟩

private lemma mfderiv_collarExtendMap
    (c : RhoCollar ρ) (y₀ : ↥((𝓡∂ (n + 1)).boundary X)) (x₀ : c.collarOpens) :
    mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x₀.1 = collarDeriv c x₀ := by
  have hf_at :=
    ((contMDiffAt_collarExtendMap c y₀ x₀).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      x₀ (hasMFDerivAt_opens_subtype_val (n := n) (U := c.collarOpens) x₀)
  have hfeq : collarExtendMap c y₀ ∘ (Subtype.val : c.collarOpens → X) = c.toDiffeomorph :=
    funext fun x ↦ collarExtendMap_eq c y₀ x
  rw [hfeq] at hf_at
  have hcomp_eq : (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x₀.1).comp
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x₀)) =
      mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x₀.1 := by ext v; rfl
  rw [hcomp_eq] at hf_at
  exact hf_at.mfderiv.symm

section BlendedMetric

variable [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)] (c : RhoCollar ρ)
  (gB : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y))
  (g₀ : Bundle.ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x))
  (y₀ : ↥((𝓡∂ (n + 1)).boundary X)) (δ : ℝ)

private def collarBlendedInner (x : X) :
    TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] TangentSpace (𝓡∂ (n + 1)) x →L[ℝ] ℝ :=
  let fCol := collarExtendMap c y₀
  let gProd := gB.prodTangentSpace (normalIntervalMetric c.eps)
  let df := mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) fCol x
  collarBlend δ c.eps (ρ x) •
      ((ContinuousLinearMap.precomp ℝ df).comp ((gProd.inner (fCol x)).comp df)) +
    (1 - collarBlend δ c.eps (ρ x)) • g₀.inner x

private lemma collarBlendedInner_pos (hδ_lt : δ < c.eps)
    (x : X) (v : TangentSpace (𝓡∂ (n + 1)) x) (hv : v ≠ 0) :
    0 < collarBlendedInner c gB g₀ y₀ δ x v v := by
  let fCol := collarExtendMap c y₀
  let gProd := gB.prodTangentSpace (normalIntervalMetric c.eps)
  change 0 < collarBlend δ c.eps (ρ x) *
      gProd.inner (fCol x) (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) fCol x v)
        (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) fCol x v) +
    (1 - collarBlend δ c.eps (ρ x)) * g₀.inner x v v
  by_cases hx : x ∈ c.collarOpens
  · have hinj : Function.Injective (collarDeriv c ⟨x, hx⟩) := fun v₁ v₂ h ↦ by
      have hcomp := collarDerivInv_comp_collarDeriv c ⟨x, hx⟩
      simpa [ContinuousLinearMap.ext_iff] using
        (congrArg (fun T : _ →L[ℝ] _ ↦ T v₁) hcomp).symm.trans
          ((congrArg (collarDerivInv c ⟨x, hx⟩) h).trans
            (congrArg (fun T : _ →L[ℝ] _ ↦ T v₂) hcomp))
    have hne : mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) fCol x v ≠ 0 := by
      rw [mfderiv_collarExtendMap c y₀ ⟨x, hx⟩]
      exact (map_ne_zero_iff (collarDeriv c ⟨x, hx⟩) hinj).mpr hv
    have hp1 : 0 < gProd.inner (fCol x) (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) fCol x v)
        (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) fCol x v) := gProd.pos _ _ hne
    have hp2 : 0 < g₀.inner x v v := g₀.pos x v hv
    have hη0 := collarBlend_nonneg δ c.eps (ρ x)
    have hη1 : 0 ≤ 1 - collarBlend δ c.eps (ρ x) := by linarith [collarBlend_le_one δ c.eps (ρ x)]
    rcases eq_or_lt_of_le hη0 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith
  · have hge : (δ + c.eps) / 2 ≤ ρ x := by
      have hnot : ¬ ρ x < c.eps := fun h ↦ hx (by
        change x ∈ (c.collarOpens : Set X); rw [c.collarOpens_eq]; exact h)
      linarith
    rw [collarBlend_eq_zero hδ_lt hge, zero_mul, sub_zero, one_mul, zero_add]
    exact g₀.pos x v hv

private lemma contMDiff_collarBlendedInner (hδ_lt : δ < c.eps) :
    ContMDiff (𝓡∂ (n + 1))
      ((𝓡∂ (n + 1)).prod 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) x
        (collarBlendedInner c gB g₀ y₀ δ x)) := by
  let gProd := gB.prodTangentSpace (normalIntervalMetric c.eps)
  intro x₀
  by_cases hx₀ : x₀ ∈ c.collarOpens
  · have hpull := gProd.contMDiffAt_pullback (contMDiffAt_collarExtendMap c y₀ ⟨x₀, hx₀⟩)
    have hη : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ collarBlend δ c.eps (ρ x)) x₀ :=
      ((contDiff_collarBlend δ c.eps).contMDiff.comp ρ.contMDiff) x₀
    have h1η : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ (fun x ↦ 1 - collarBlend δ c.eps (ρ x)) x₀ :=
      (contMDiffAt_const (c := (1 : ℝ))).sub hη
    rw [contMDiffAt_section_iff] at hpull ⊢
    have hsum := (hη.smul hpull).add (h1η.smul ((contMDiffAt_section_iff x₀).mp (g₀.contMDiff x₀)))
    refine hsum.congr_of_eventuallyEq ?_
    let tr := trivializationAt (Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
      (fun y : X ↦ TangentSpace (𝓡∂ (n + 1)) y →L[ℝ] TangentSpace (𝓡∂ (n + 1)) y →L[ℝ] ℝ) x₀
    filter_upwards [tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀)] with x hx
    have hlin := tr.linear ℝ hx
    change (tr ⟨x, collarBlendedInner c gB g₀ y₀ δ x⟩).2 = _
    dsimp only [collarBlendedInner]
    rw [hlin.map_add, hlin.map_smul, hlin.map_smul]
    rfl
  · have hgt : (δ + c.eps) / 2 < ρ x₀ := by
      have hnot : ¬ ρ x₀ < c.eps := fun h ↦ hx₀ (by
        change x₀ ∈ (c.collarOpens : Set X); rw [c.collarOpens_eq]; exact h)
      linarith
    refine (g₀.contMDiff x₀).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const ρ.contMDiff.continuous).mem_nhds hgt] with x hx
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    dsimp only [collarBlendedInner]
    rw [collarBlend_eq_zero hδ_lt hx.le, zero_smul, sub_zero, one_smul, zero_add]

private def collarBlendedMetric (hδ_lt : δ < c.eps) :
    Bundle.ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (Euc n)
      (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) where
  inner := collarBlendedInner c gB g₀ y₀ δ
  symm x v w := by
    let gProd := gB.prodTangentSpace (normalIntervalMetric c.eps)
    change collarBlend δ c.eps (ρ x) * gProd.inner _ _ _ +
        (1 - collarBlend δ c.eps (ρ x)) * g₀.inner x v w =
      collarBlend δ c.eps (ρ x) * gProd.inner _ _ _ +
        (1 - collarBlend δ c.eps (ρ x)) * g₀.inner x w v
    rw [gProd.symm, g₀.symm]
  pos := collarBlendedInner_pos c gB g₀ y₀ δ hδ_lt
  isVonNBounded x := by
    let _ : NormedAddCommGroup (TangentSpace (𝓡∂ (n + 1)) x) :=
      inferInstanceAs (NormedAddCommGroup (Euc n))
    let _ : NormedSpace ℝ (TangentSpace (𝓡∂ (n + 1)) x) :=
      inferInstanceAs (NormedSpace ℝ (Euc n))
    exact (collarBlendedInner c gB g₀ y₀ δ x).isVonNBounded_setOf_lt_one_of_pos
      (collarBlendedInner_pos c gB g₀ y₀ δ hδ_lt x)
  contMDiff := contMDiff_collarBlendedInner c gB g₀ y₀ δ hδ_lt

private lemma collarBlendedMetric_inner_eq (hδ_lt : δ < c.eps)
    (x : c.collarOpens) (hx : ρ x.1 < δ)
    (v w : TangentSpace (𝓡∂ (n + 1)) x.1) :
    (collarBlendedMetric c gB g₀ y₀ δ hδ_lt).inner x.1 v w =
      gB.inner (c.toDiffeomorph x).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x v)).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x w)).1 +
      @inner ℝ (EuclideanSpace ℝ (Fin 1)) _
        (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x v)).2
        (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x w)).2 := by
  let gProd := gB.prodTangentSpace (normalIntervalMetric c.eps)
  have h1 : (collarBlendedMetric c gB g₀ y₀ δ hδ_lt).inner x.1 v w =
      collarBlend δ c.eps (ρ x.1) *
        gProd.inner (collarExtendMap c y₀ x.1)
          (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 v)
          (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 w) +
      (1 - collarBlend δ c.eps (ρ x.1)) * g₀.inner x.1 v w := rfl
  have hinner_congr : ∀ {p₁ p₂ : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf c.eps}, p₁ = p₂ →
      ∀ (u₁ w₁ u₂ w₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)),
        u₁ = u₂ → w₁ = w₂ → gProd.inner p₁ u₁ w₁ = gProd.inner p₂ u₂ w₂ := by
    rintro p _ rfl u₁ w₁ _ _ rfl rfl; rfl
  have hv : (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 v :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) = collarDeriv c x v :=
    congrArg (fun L ↦ L v) (mfderiv_collarExtendMap c y₀ x)
  have hw : (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 w :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) = collarDeriv c x w :=
    congrArg (fun L ↦ L w) (mfderiv_collarExtendMap c y₀ x)
  have h3 := hinner_congr (collarExtendMap_eq c y₀ x) _ _ _ _ hv hw
  have h4 := gB.prodTangentSpace_inner (normalIntervalMetric c.eps) (c.toDiffeomorph x)
    (collarDeriv c x v) (collarDeriv c x w)
  have h5 := normalIntervalMetric_inner c.eps (c.toDiffeomorph x).2
    (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x v)).2
    (TauCeti.Manifold.tangentSpaceProdEquiv (c.toDiffeomorph x) (collarDeriv c x w)).2
  have hmid :
      collarBlend δ c.eps (ρ x.1) *
          gProd.inner (collarExtendMap c y₀ x.1)
            (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 v)
            (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 w) +
        (1 - collarBlend δ c.eps (ρ x.1)) * g₀.inner x.1 v w =
      gProd.inner (collarExtendMap c y₀ x.1)
        (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 v)
        (mfderiv (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (collarExtendMap c y₀) x.1 w) := by
    rw [collarBlend_eq_one hδ_lt hx.le]; ring
  exact h1.trans (hmid.trans (h3.trans (h4.trans (congrArg (_ + ·) h5))))

end BlendedMetric

/-- On every compact manifold with boundary `(X, ρ)` equipped with a `ρ`-adapted collar `c`,
for any inner collar radius `0 < δ < c.eps`, there exist smooth Riemannian metrics on `∂X` and `X`
satisfying `IsCollarProductMetric c δ`. -/
theorem exists_collarProductMetric [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
    (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt : δ < c.eps) :
    ∃ (gB : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y))
      (gX : Bundle.ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (Euc n)
        (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)),
      let _ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨gX.toRiemannianMetric⟩
      let _ : RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y) :=
        ⟨gB.toRiemannianMetric⟩
      IsCollarProductMetric c δ := by
  classical
  have _ := hδ_pos
  have hB_closed : IsClosed ((𝓡∂ (n + 1)).boundary X) := by
    have heq : (𝓡∂ (n + 1)).boundary X = ρ ⁻¹' {0} := by
      ext x; exact (hρ.eq_zero_iff x).symm
    rw [heq]; exact isClosed_singleton.preimage ρ.contMDiff.continuous
  let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) :=
    isCompact_iff_compactSpace.mp hB_closed.isCompact
  obtain ⟨g₀⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡∂ (n + 1)) (n := (⊤ : ℕ∞))
    (F := Euc n) (E := fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)
  obtain ⟨gB⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := 𝓡 n) (n := (⊤ : ℕ∞))
    (F := EuclideanSpace ℝ (Fin n))
    (E := fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)
  by_cases hBne : Nonempty ↥((𝓡∂ (n + 1)).boundary X)
  · obtain ⟨y₀⟩ := hBne
    refine ⟨gB, collarBlendedMetric c gB g₀ y₀ δ hδ_lt, ?_⟩
    intro _ _ x hx v w
    rw [(collarBlendedMetric c gB g₀ y₀ δ hδ_lt).inner_riemannianBundle x.1 v w,
      gB.inner_riemannianBundle]
    exact collarBlendedMetric_inner_eq c gB g₀ y₀ δ hδ_lt x hx v w
  · refine ⟨gB, g₀, ?_⟩
    intro _ _ x _ _ _
    exact False.elim (hBne ⟨(c.toDiffeomorph x).1⟩)

end CollarProductMetric

section NormalVolume

/-- Coordinate evaluation `t ↦ t.1 0` on the normal collar interval `[0, δ)`. -/
@[expose] def normalCoordVal {δ : ℝ} (t : NormalHalf δ) : ℝ := t.1.1 0

@[simp]
lemma normalCoordVal_apply {δ : ℝ} (t : NormalHalf δ) : normalCoordVal t = t.1.1 0 := rfl

private lemma continuous_normalCoordVal (δ : ℝ) :
    Continuous (normalCoordVal (δ := δ)) :=
  normalCoordProj.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

lemma measurable_normalCoordVal (δ : ℝ)
    [MeasurableSpace (NormalHalf δ)] [BorelSpace (NormalHalf δ)] :
    Measurable (normalCoordVal (δ := δ)) :=
  (continuous_normalCoordVal δ).measurable

/-- Under the standard metric `dt^2`, the Riemannian volume of `[0, δ)` pushes forward to
Lebesgue measure on `[0, δ)`. -/
theorem map_normalCoordVal_riemannianVolume {δ : ℝ} (hδ : 0 < δ)
    [SecondCountableTopology (NormalHalf δ)]
    [MeasurableSpace (NormalHalf δ)] [BorelSpace (NormalHalf δ)] :
    let _ : RiemannianBundle (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
      ⟨(normalIntervalMetric δ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
      ⟨(normalIntervalMetric δ).inner, (normalIntervalMetric δ).contMDiff, fun _ _ _ ↦ rfl⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
        (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ 1) (n := ∞)
    Measure.map (normalCoordVal (δ := δ))
      (TauCeti.riemannianVolume (𝓡∂ 1) (NormalHalf δ)) =
      volume.restrict (Ico (0 : ℝ) δ) := by
  intro _ _ _
  let t₀ : NormalHalf δ :=
    ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
      simpa [TauCeti.EuclideanHalfSpace.mem_normalIioOpens] using hδ⟩
  have hsrc : ∀ s : NormalHalf δ, s ∈ (chartAt (EuclideanHalfSpace 1) t₀).source := fun s ↦ by
    rw [TopologicalSpace.Opens.chartAt_eq]
    simp
  have hsrc_ext : ∀ s : NormalHalf δ, s ∈ (extChartAt (𝓡∂ 1) t₀).source := fun s ↦ by
    rw [extChartAt_source]; exact hsrc s
  have hsymm : ∀ (s : NormalHalf δ) (u : EuclideanSpace ℝ (Fin 1)),
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) t₀).symmL ℝ s u = u :=
    fun s u ↦ by
      rw [TangentBundle.symmL_trivializationAt_eq_core (hsrc s)]
      change fderivWithin ℝ (extChartAt (𝓡∂ 1) s ∘ (extChartAt (𝓡∂ 1) t₀).symm)
        (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) t₀ s) u = u
      have heq : extChartAt (𝓡∂ 1) s ∘ (extChartAt (𝓡∂ 1) t₀).symm =ᶠ[𝓝[range (𝓡∂ 1)]
          (extChartAt (𝓡∂ 1) t₀ s)] id := by
        filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ 1)
          ((extChartAt (𝓡∂ 1) t₀).map_source (hsrc_ext s))] with y hy
        exact (extChartAt (𝓡∂ 1) t₀).right_inv hy
      have hat : (extChartAt (𝓡∂ 1) s ∘ (extChartAt (𝓡∂ 1) t₀).symm) (extChartAt (𝓡∂ 1) t₀ s) =
          id (extChartAt (𝓡∂ 1) t₀ s) := by
        simp only [Function.comp_apply, id_eq, (extChartAt (𝓡∂ 1) t₀).left_inv (hsrc_ext s)]
        rfl
      rw [heq.fderivWithin_eq hat,
        fderivWithin_id ((𝓡∂ 1).uniqueDiffOn _
          (extChartAt_target_subset_range t₀ ((extChartAt (𝓡∂ 1) t₀).map_source (hsrc_ext s))))]
      rfl
  let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have hL_inner : ∀ v w : EuclideanSpace ℝ (Fin 1), ⟪L v, L w⟫_ℝ =
      ⟪(trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) t₀).symmL ℝ t₀ v,
        (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) t₀).symmL ℝ t₀ w⟫_ℝ :=
    fun v w ↦ by
      rw [hsymm t₀ v, hsymm t₀ w]
      let v' : TangentSpace (𝓡∂ 1) t₀ := v
      let w' : TangentSpace (𝓡∂ 1) t₀ := w
      change (L w) * (L v) = (normalIntervalMetric δ).inner t₀ v' w'
      rw [normalIntervalMetric_inner]
      simp [L, v', w', EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hhaar := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓡∂ 1) (M := NormalHalf δ) t₀ L hL_inner
  have hdens_const : ∀ t : NormalHalf δ,
      TauCeti.chartVolumeDensity (I := 𝓡∂ 1) t₀ t =
        TauCeti.chartVolumeDensity (I := 𝓡∂ 1) t₀ t₀ := fun t ↦ by
    have hgram : chartGramMatrix (I := 𝓡∂ 1) t₀ t = chartGramMatrix (I := 𝓡∂ 1) t₀ t₀ := by
      ext i j
      simp only [chartGramMatrix_apply, chartLocalFrame_eq_symmL]
      rw [hsymm t, hsymm t, hsymm t₀, hsymm t₀]
      rfl
    rw [TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def, hgram]
  have hpos : 0 < TauCeti.chartVolumeDensity (I := 𝓡∂ 1) t₀ t₀ :=
    TauCeti.chartVolumeDensity_pos (I := 𝓡∂ 1) t₀ (by simp)
  ext s hs
  rw [Measure.map_apply (measurable_normalCoordVal δ) hs, Measure.restrict_apply hs]
  have hsub : normalCoordVal ⁻¹' s ⊆ (chartAt (EuclideanHalfSpace 1) t₀).source :=
    fun t _ ↦ hsrc t
  rw [TauCeti.riemannianVolume_apply_of_subset hsub,
    TauCeti.chartRiemannianVolume_apply (I := 𝓡∂ 1) t₀
      (hs.preimage (measurable_normalCoordVal δ))]
  have him : extChartAt (𝓡∂ 1) t₀ '' (normalCoordVal ⁻¹' s ∩ (extChartAt (𝓡∂ 1) t₀).source) =
      L ⁻¹' (s ∩ Ico 0 δ) := by
    ext y
    constructor
    · rintro ⟨t, ⟨hts, _⟩, rfl⟩
      exact ⟨hts, t.1.2, TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp t.2⟩
    · rintro ⟨hys, hy0, hyd⟩
      let t : NormalHalf δ := ⟨⟨y, hy0⟩, TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mpr hyd⟩
      exact ⟨t, ⟨hys, hsrc_ext t⟩, rfl⟩
  rw [him]
  simp_rw [hdens_const]
  rw [setLIntegral_const]
  have hL_meas : @Measurable (EuclideanSpace ℝ (Fin 1)) ℝ (borel _) _ L :=
    L.continuous.borel_measurable
  rw [← @Measure.map_apply _ _ (borel _) _ _ _ hL_meas _ (hs.inter measurableSet_Ico),
    hhaar, smul_apply, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
  change ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ 1) t₀ t₀) *
      ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡∂ 1) t₀ t₀)⁻¹ *
      volume (s ∩ Ico 0 δ) = volume (s ∩ Ico 0 δ)
  rw [← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

end NormalVolume

section CollarVolume

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

/-- Inner collar open set `{x : X | ρ x < δ}` of radius `δ`. -/
def collarSubOpens (c : RhoCollar ρ) (δ : ℝ) : TopologicalSpace.Opens X :=
  let _ := c
  ⟨{x : X | ρ x < δ}, isOpen_lt ρ.contMDiff.continuous continuous_const⟩

@[simp]
lemma mem_collarSubOpens_iff (c : RhoCollar ρ) (δ : ℝ) {x : X} :
    x ∈ collarSubOpens c δ ↔ ρ x < δ := Iff.rfl

/-- Inclusion of `collarSubOpens c δ` into `c.collarOpens` when `δ ≤ c.eps`. -/
def collarSubToCollar (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps)
    (x : collarSubOpens c δ) : c.collarOpens :=
  ⟨x.1, by
    change x.1 ∈ (c.collarOpens : Set X)
    rw [c.collarOpens_eq]
    have hx : ρ x.1 < δ := x.2
    exact lt_of_lt_of_le hx hδ⟩

/-- Homeomorphism between the inner collar `{ρ < δ}` and `∂X × [0, δ)` when `δ ≤ c.eps`. -/
def collarSubHomeomorph (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps) :
    collarSubOpens c δ ≃ₜ ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf δ where
  toFun x :=
    let p := c.toDiffeomorph (collarSubToCollar c hδ x)
    (p.1, ⟨p.2.1, by
      rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens, c.snd_eq_rho (collarSubToCollar c hδ x)]
      exact x.2⟩)
  invFun p :=
    let q : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf c.eps :=
      (p.1, ⟨p.2.1, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens]
        have hlt := TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2
        exact lt_of_lt_of_le hlt hδ⟩)
    ⟨(c.toDiffeomorph.symm q).1, by
      have hrho := c.snd_eq_rho (c.toDiffeomorph.symm q)
      rw [c.toDiffeomorph.apply_symm_apply] at hrho
      change ρ (c.toDiffeomorph.symm q).1 < δ
      rw [← hrho]
      exact TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2⟩
  left_inv x := by
    ext
    dsimp only
    have heq : ((c.toDiffeomorph (collarSubToCollar c hδ x)).1,
        (⟨(c.toDiffeomorph (collarSubToCollar c hδ x)).2.1, _⟩ : NormalHalf c.eps)) =
        c.toDiffeomorph (collarSubToCollar c hδ x) := Prod.ext rfl (Subtype.ext rfl)
    rw [heq, c.toDiffeomorph.symm_apply_apply]
    rfl
  right_inv p := by
    let q : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf c.eps :=
      (p.1, ⟨p.2.1, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens]
        have hlt := TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2
        exact lt_of_lt_of_le hlt hδ⟩)
    have hq_mem : (c.toDiffeomorph.symm q).1 ∈ collarSubOpens c δ := by
      have hrho := c.snd_eq_rho (c.toDiffeomorph.symm q)
      rw [c.toDiffeomorph.apply_symm_apply] at hrho
      change ρ (c.toDiffeomorph.symm q).1 < δ
      rw [← hrho]
      exact TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2
    have hsub : collarSubToCollar c hδ ⟨(c.toDiffeomorph.symm q).1, hq_mem⟩ =
        c.toDiffeomorph.symm q := Subtype.ext rfl
    ext1
    · change (c.toDiffeomorph (collarSubToCollar c hδ ⟨(c.toDiffeomorph.symm q).1, hq_mem⟩)).1 =
        p.1
      rw [hsub, c.toDiffeomorph.apply_symm_apply]
    · ext1
      change (c.toDiffeomorph (collarSubToCollar c hδ ⟨(c.toDiffeomorph.symm q).1, hq_mem⟩)).2.1 =
        p.2.1
      rw [hsub, c.toDiffeomorph.apply_symm_apply]
  continuous_toFun := by
    have hc : Continuous (fun x : collarSubOpens c δ ↦
        c.toDiffeomorph (collarSubToCollar c hδ x)) :=
      c.toDiffeomorph.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (continuous_fst.comp hc).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp hc)).subtype_mk _)
  continuous_invFun := by
    have hq : Continuous (fun p : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf δ ↦
        (p.1, (⟨p.2.1, by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens]
          exact lt_of_lt_of_le (TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2) hδ⟩ :
          NormalHalf c.eps))) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    exact (continuous_subtype_val.comp (c.toDiffeomorph.symm.continuous.comp hq)).subtype_mk _

/-- Collar parametrization `(y, t) ↦ Φ⁻¹(y, t)` on `∂X × [0, c.eps)`. -/
def collarParam (c : RhoCollar ρ) (y : ↥((𝓡∂ (n + 1)).boundary X))
    {t : ℝ} (ht : t ∈ Ico 0 c.eps) : X :=
  (c.toDiffeomorph.symm (y, ⟨TauCeti.EuclideanHalfSpace.normalRay t, by
    rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
      TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
    exact ht.2⟩)).1

lemma collarParam_eq (c : RhoCollar ρ) (y : ↥((𝓡∂ (n + 1)).boundary X))
    {t : ℝ} (ht : t ∈ Ico 0 c.eps) :
    collarParam c y ht = (c.toDiffeomorph.symm (y, ⟨TauCeti.EuclideanHalfSpace.normalRay t, by
      rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
        TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
      exact ht.2⟩)).1 := by rfl

lemma rho_collarParam (c : RhoCollar ρ) (y : ↥((𝓡∂ (n + 1)).boundary X))
    {t : ℝ} (ht : t ∈ Ico 0 c.eps) :
    ρ (collarParam c y ht) = t := by
  have h := c.snd_eq_rho (c.toDiffeomorph.symm (y, ⟨TauCeti.EuclideanHalfSpace.normalRay t, by
    rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
      TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
    exact ht.2⟩))
  rw [c.toDiffeomorph.apply_symm_apply] at h
  dsimp only [collarParam]
  rw [← h]
  simp [TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]

lemma collarParam_zero (c : RhoCollar ρ) (hρ : IsSmoothBoundaryDefFun ρ)
    (y : ↥((𝓡∂ (n + 1)).boundary X)) :
    collarParam c y ⟨le_rfl, c.eps_pos⟩ = y.1 := by
  have h0 : ρ y.1 = 0 := (hρ.eq_zero_iff y.1).mpr y.2
  have hy_mem : y.1 ∈ c.collarOpens := by
    change y.1 ∈ (c.collarOpens : Set X)
    rw [c.collarOpens_eq]
    change ρ y.1 < c.eps
    rw [h0]
    exact c.eps_pos
  have h1 := c.apply_boundary y hy_mem
  have h2 := c.snd_eq_rho ⟨y.1, hy_mem⟩
  rw [h0] at h2
  have hp : c.toDiffeomorph ⟨y.1, hy_mem⟩ =
      (y, (⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
        exact c.eps_pos⟩ :
        NormalHalf c.eps)) := by
    refine Prod.ext h1 (Subtype.ext (Subtype.ext ?_))
    ext i
    fin_cases i
    simpa [TauCeti.EuclideanHalfSpace.normalRay_coe_apply] using h2
  change (c.toDiffeomorph.symm _).1 = y.1
  rw [← hp, c.toDiffeomorph.symm_apply_apply]

/-- Open isometric embedding of `∂X × [0, δ)` into `X` via the inverse collar when `δ ≤ c.eps`. -/
def collarSubMap (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps)
    (p : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf δ) : X :=
  ((collarSubHomeomorph c hδ).symm p).1

lemma range_collarSubMap (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps) :
    range (collarSubMap c hδ) = (collarSubOpens c δ : Set X) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ((collarSubHomeomorph c hδ).symm p).2
  · intro hx
    refine ⟨collarSubHomeomorph c hδ ⟨x, hx⟩, ?_⟩
    change ((collarSubHomeomorph c hδ).symm (collarSubHomeomorph c hδ ⟨x, hx⟩)).1 = x
    rw [(collarSubHomeomorph c hδ).symm_apply_apply]

lemma isOpenEmbedding_collarSubMap (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps) :
    Topology.IsOpenEmbedding (collarSubMap c hδ) :=
  (collarSubOpens c δ).isOpen.isOpenEmbedding_subtypeVal.comp
    (collarSubHomeomorph c hδ).symm.isOpenEmbedding

lemma contMDiff_collarSubMap (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) ∞ (collarSubMap c hδ) := by
  let inc : NormalHalf δ → NormalHalf c.eps := fun t ↦
    ⟨t.1, by
      rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens]
      exact lt_of_lt_of_le (TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp t.2) hδ⟩
  have hinc : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ inc := by
    rw [← ContMDiff.subtypeVal_comp_iff (NormalHalf c.eps) inc]
    exact contMDiff_subtype_val
  have hprod : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun p : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf δ ↦ (p.1, inc p.2)) :=
    contMDiff_fst.prodMk (hinc.comp contMDiff_snd)
  have heq : collarSubMap c hδ = (Subtype.val : c.collarOpens → X) ∘
      c.toDiffeomorph.symm ∘
        (fun p : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf δ ↦ (p.1, inc p.2)) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact contMDiff_subtype_val.comp (c.toDiffeomorph.symm.contMDiff.comp hprod)

lemma mfderiv_collarSubMap_inner (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps)
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
    (hc : IsCollarProductMetric c δ) :
    let _ : RiemannianBundle (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
      ⟨(normalIntervalMetric δ).toRiemannianMetric⟩
    ∀ (p : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf δ)
      (v w : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) p),
      ⟪mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (collarSubMap c hδ) p v,
        mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (collarSubMap c hδ) p w⟫_ℝ = ⟪v, w⟫_ℝ := by
  intro _ p v w
  let q : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf c.eps :=
    (p.1, ⟨p.2.1, by
      rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens]
      exact lt_of_lt_of_le (TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2) hδ⟩)
  let x : c.collarOpens := c.toDiffeomorph.symm q
  have hx_lt : ρ x.1 < δ := by
    have hrho := c.snd_eq_rho x
    rw [c.toDiffeomorph.apply_symm_apply] at hrho
    rw [← hrho]
    exact TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp p.2.2
  have hmf : ∀ z : TangentSpace ((𝓡 n).prod (𝓡∂ 1)) p,
      mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (collarSubMap c hδ) p z =
        collarDerivInv c x z := fun z ↦ by
    let inc : NormalHalf δ → NormalHalf c.eps := fun t ↦
      ⟨t.1, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens]
        exact lt_of_lt_of_le (TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp t.2) hδ⟩
    have hinc_smooth : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ inc := by
      rw [← ContMDiff.subtypeVal_comp_iff (NormalHalf c.eps) inc]
      exact contMDiff_subtype_val
    have hinc_diff : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) inc p.2 :=
      (hinc_smooth p.2).mdifferentiableAt (by simp)
    have hinc_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
        mfderiv (𝓡∂ 1) (𝓡∂ 1) inc p.2 u = u := fun u ↦ by
      have h1 := hasMFDerivAt_opens_subtype_val (n := 0) (X := EuclideanHalfSpace 1)
        (U := NormalHalf δ) p.2
      have h2 := hasMFDerivAt_opens_subtype_val (n := 0) (X := EuclideanHalfSpace 1)
        (U := NormalHalf c.eps) (inc p.2)
      have hcomp := h2.comp p.2 hinc_diff.hasMFDerivAt
      have heq : (Subtype.val : NormalHalf c.eps → EuclideanHalfSpace 1) ∘ inc = Subtype.val := rfl
      rw [heq] at hcomp
      have hu := hcomp.mfderiv.symm.trans h1.mfderiv
      exact DFunLike.congr_fun hu u
    have hprod_deriv := (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓡∂ 1) (x := p)).prodMk
      (hinc_diff.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓡∂ 1) (x := p)))
    have hsymm_deriv : HasMFDerivAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm q
        (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm q) :=
      (c.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp) q).hasMFDerivAt
    have hval_deriv : HasMFDerivAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (Subtype.val : c.collarOpens → X) x
        (ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ (n + 1)) x)) :=
      hasMFDerivAt_opens_subtype_val (n := n) (U := c.collarOpens) x
    have htot := hval_deriv.comp p (hsymm_deriv.comp p hprod_deriv)
    have hmap_eq : (Subtype.val : c.collarOpens → X) ∘ c.toDiffeomorph.symm ∘
        (fun y : ↥((𝓡∂ (n + 1)).boundary X) × NormalHalf δ ↦
          (y.1, (inc ∘ Prod.snd) y)) = collarSubMap c hδ := funext fun _ ↦ rfl
    rw [hmap_eq] at htot
    have hz : mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (collarSubMap c hδ) p z =
        mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm q
          (z.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) inc p.2 z.2) := DFunLike.congr_fun htot.mfderiv z
    have hprod_z : ((z.1, mfderiv (𝓡∂ 1) (𝓡∂ 1) inc p.2 z.2) :
        TangentSpace ((𝓡 n).prod (𝓡∂ 1)) q) = z := Prod.ext rfl (hinc_eq z.2)
    have hinv_eq : mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm q z =
        collarDerivInv c x z := by
      change mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm q z =
        mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) c.toDiffeomorph.symm (c.toDiffeomorph x) z
      rw [c.toDiffeomorph.apply_symm_apply]
    exact hz.trans ((congrArg (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1))
      c.toDiffeomorph.symm q) hprod_z).trans hinv_eq)
  let u₁ : TangentSpace (𝓡∂ (n + 1)) x.1 :=
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (collarSubMap c hδ) p v
  let u₂ : TangentSpace (𝓡∂ (n + 1)) x.1 :=
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (collarSubMap c hδ) p w
  have hu₁ : collarDeriv c x u₁ = v := by
    have h1 : u₁ = collarDerivInv c x v := hmf v
    rw [h1]
    exact DFunLike.congr_fun (collarDeriv_comp_collarDerivInv c x) v
  have hu₂ : collarDeriv c x u₂ = w := by
    have h2 : u₂ = collarDerivInv c x w := hmf w
    rw [h2]
    exact DFunLike.congr_fun (collarDeriv_comp_collarDerivInv c x) w
  have htr : ∀ (y₁ y₂ : ↥((𝓡∂ (n + 1)).boundary X)), y₁ = y₂ →
      ∀ (a b : EuclideanSpace ℝ (Fin n)),
        @inner ℝ (TangentSpace (𝓡 n) y₁) _ a b = @inner ℝ (TangentSpace (𝓡 n) y₂) _ a b := by
    rintro y _ rfl _ _; rfl
  have hpy : (c.toDiffeomorph x).1 = p.1 := congrArg Prod.fst (c.toDiffeomorph.apply_symm_apply q)
  change ⟪u₁, u₂⟫_ℝ = ⟪v, w⟫_ℝ
  rw [hc x hx_lt u₁ u₂, TauCeti.Manifold.inner_tangentSpace_prod p v w]
  congr 1
  · rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      hu₁, hu₂]
    exact htr (c.toDiffeomorph x).1 p.1 hpy v.1 w.1
  · rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      hu₁, hu₂]
    change @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ v.2 w.2 =
      (normalIntervalMetric δ).inner p.2 v.2 w.2
    exact (normalIntervalMetric_inner δ p.2 v.2 w.2).symm

/-- Exact pushforward of the product Riemannian volume on `∂X × [0, δ)` to the inner collar
`{ρ < δ}` of `X` when `δ ≤ c.eps`. -/
theorem map_collarSubMap_riemannianVolume (c : RhoCollar ρ) {δ : ℝ} (hδ : δ ≤ c.eps)
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology (NormalHalf δ)]
    [MeasurableSpace (NormalHalf δ)] [BorelSpace (NormalHalf δ)]
    [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
    (hc : IsCollarProductMetric c δ) :
    let _ : RiemannianBundle (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
      ⟨(normalIntervalMetric δ).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡∂ 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
      ⟨(normalIntervalMetric δ).inner, (normalIntervalMetric δ).contMDiff,
        fun _ _ _ ↦ rfl⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
        (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ 1) (n := ∞)
    Measure.map (collarSubMap c hδ)
        ((TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)).prod
          (TauCeti.riemannianVolume (𝓡∂ 1) (NormalHalf δ))) =
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X).restrict (collarSubOpens c δ : Set X) := by
  intro _ _ _
  rw [← PaperLib.Geometry.Riemannian.riemannianVolume_prod (I₁ := 𝓡 n) (I₂ := 𝓡∂ 1),
    ← range_collarSubMap c hδ]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (Euc n) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm
  exact PaperLib.Geometry.Riemannian.map_riemannianVolume_of_isOpenEmbedding
    (I' := (𝓡 n).prod (𝓡∂ 1)) (I := 𝓡∂ (n + 1))
    hdim (isOpenEmbedding_collarSubMap c hδ)
    ((contMDiff_collarSubMap c hδ).mdifferentiable (by simp))
    (mfderiv_collarSubMap_inner c hδ hc)

/-- Exact collar Fubini formula: for any `0 < δ ≤ c.eps` and any Bochner-integrable function
`F : X → E` vanishing outside `{x | ρ x < δ}`, integrating `F` against the Riemannian volume of `X`
equals the iterated integral over `∂X` and `(0, δ)`. -/
theorem integral_collar_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : RhoCollar ρ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ c.eps)
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
    (hc : IsCollarProductMetric c δ)
    {F : X → E} (hF_int : Integrable F (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X))
    (hF_supp : ∀ x : X, ¬ ρ x < δ → F x = 0) :
    ∫ x, F x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary X),
        (∫ t in Ioo (0 : ℝ) δ,
          if ht : t ∈ Ico (0 : ℝ) c.eps then F (collarParam c y ht) else 0)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X) := by
  let _ : SecondCountableTopology (EuclideanHalfSpace 1) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : EuclideanHalfSpace 1 →
      EuclideanSpace ℝ (Fin 1))).secondCountableTopology
  let _ : SecondCountableTopology (NormalHalf δ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : NormalHalf δ →
      EuclideanHalfSpace 1)).secondCountableTopology
  let _ : MeasurableSpace (NormalHalf δ) := borel (NormalHalf δ)
  let _ : BorelSpace (NormalHalf δ) := ⟨rfl⟩
  let _ : RiemannianBundle (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
    ⟨(normalIntervalMetric δ).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡∂ 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
    ⟨(normalIntervalMetric δ).inner, (normalIntervalMetric δ).contMDiff,
      fun _ _ _ ↦ rfl⟩
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun t : NormalHalf δ ↦ TangentSpace (𝓡∂ 1) t) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡∂ 1) (n := ∞)
  let μB := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)
  let μT := TauCeti.riemannianVolume (𝓡∂ 1) (NormalHalf δ)
  let _ : IsLocallyFiniteMeasure μB :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  let _ : IsLocallyFiniteMeasure μT :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ 1)
  have h1 : ∫ x, F x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X =
      ∫ x in (collarSubOpens c δ : Set X), F x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hF_supp x hx).symm
  rw [h1, ← map_collarSubMap_riemannianVolume c hδ_le hc]
  have hme := (isOpenEmbedding_collarSubMap c hδ_le).measurableEmbedding
  have hF_meas : AEStronglyMeasurable F (Measure.map (collarSubMap c hδ_le) (μB.prod μT)) := by
    rw [map_collarSubMap_riemannianVolume c hδ_le hc]
    exact hF_int.aestronglyMeasurable.restrict
  rw [integral_map hme.measurable.aemeasurable hF_meas]
  have hcomp_int : Integrable (fun p ↦ F (collarSubMap c hδ_le p)) (μB.prod μT) := by
    have hF_res : Integrable F (Measure.map (collarSubMap c hδ_le) (μB.prod μT)) := by
      rw [map_collarSubMap_riemannianVolume c hδ_le hc]
      exact hF_int.integrableOn
    exact (integrable_map_measure hF_res.aestronglyMeasurable hme.measurable.aemeasurable).mp hF_res
  rw [integral_prod _ hcomp_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hmapT : Measure.map (normalCoordVal (δ := δ)) μT = volume.restrict (Ico (0 : ℝ) δ) :=
    map_normalCoordVal_riemannianVolume hδ_pos
  let g : ℝ → E := fun t ↦ if ht : t ∈ Ico (0 : ℝ) c.eps then F (collarParam c y ht) else 0
  have hcomp_eq : ∀ t : NormalHalf δ,
      F (collarSubMap c hδ_le (y, t)) = g (normalCoordVal t) := fun t ↦ by
    have ht0 : 0 ≤ normalCoordVal t := t.1.2
    have htlt : normalCoordVal t < δ :=
      TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp t.2
    have htmem : normalCoordVal t ∈ Ico (0 : ℝ) c.eps := ⟨ht0, lt_of_lt_of_le htlt hδ_le⟩
    dsimp only [g]
    rw [dite_eq_left htmem]
    congr 1
    change (c.toDiffeomorph.symm _).1 = (c.toDiffeomorph.symm _).1
    congr 2
    refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
    ext i
    fin_cases i
    simp [normalCoordVal]
  simp_rw [hcomp_eq]
  have hme_nc : MeasurableEmbedding (normalCoordVal (δ := δ)) := by
    have hinj : Function.Injective (normalCoordVal (δ := δ)) :=
      fun t₁ t₂ h ↦ Subtype.ext (Subtype.ext (by ext i; fin_cases i; exact h))
    have hind : Topology.IsInducing (normalCoordVal (δ := δ)) := ⟨by
      have hcont : Continuous (normalCoordVal (δ := δ)) :=
        continuous_normalCoordVal δ
      refine le_antisymm hcont.le_induced ?_
      intro U hU
      rw [isOpen_induced_iff] at hU ⊢
      rcases hU with ⟨V, hV, rfl⟩
      rw [isOpen_induced_iff] at hV
      rcases hV with ⟨W, hW, rfl⟩
      refine ⟨(Subtype.val ∘ TauCeti.EuclideanHalfSpace.normalRay) ⁻¹' W,
        hW.preimage (continuous_subtype_val.comp TauCeti.EuclideanHalfSpace.continuous_normalRay),
        ?_⟩
      ext t
      have ht_eq : TauCeti.EuclideanHalfSpace.normalRay (normalCoordVal t) = t.1 := by
        ext i; fin_cases i; simp [normalCoordVal]
      simp only [mem_preimage, Function.comp_apply, ht_eq]⟩
    have hrange : range (normalCoordVal (δ := δ)) = Ico 0 δ := by
      ext t
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s.1.2, TauCeti.EuclideanHalfSpace.mem_normalIioOpens.mp s.2⟩
      · rintro ⟨ht0, htd⟩
        refine ⟨⟨TauCeti.EuclideanHalfSpace.normalRay t, ?_⟩, ?_⟩
        · rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht0]
          exact htd
        · simp [normalCoordVal, TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht0]
    exact (Topology.IsEmbedding.mk hind hinj).measurableEmbedding (hrange ▸ measurableSet_Ico)
  rw [← hme_nc.integral_map, hmapT, integral_Ico_eq_integral_Ioo]

end CollarVolume

end PaperLib.Analysis.MicrolocalRadialPropagation
