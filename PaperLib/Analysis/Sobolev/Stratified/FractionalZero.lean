module

public import PaperLib.Analysis.Sobolev.Stratified.FractionalSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Symmetries and Dirichlet Fractional Sobolev Subspaces on Stratified Carnot Groups

Establishes left-translation isometries, dilation scaling laws, local coordinate Lipschitz
estimates, smooth compactly supported embeddings, and the closed Dirichlet subspaces
$W_0^{s,p}(\Omega)$ and $X_0^{s,p}(\Omega)$ on a stratified Carnot group $G$.

## Main declarations

- `PaperLib.CarnotGroup.FracSobolev.leftTranslate`,
  `PaperLib.CarnotGroup.FracSobolev.toLp_leftTranslate_ae`,
  `PaperLib.CarnotGroup.FracSobolev.norm_toLp_leftTranslate`,
  `PaperLib.CarnotGroup.FracSobolev.gagliardoSeminorm_leftTranslate`: left-translation linear
  isometry equivalence on $W^{s,p}(G)$.
- `PaperLib.CarnotGroup.integral_abs_rpow_dilate`, `PaperLib.CarnotGroup.FracSobolev.dilate`,
  `PaperLib.CarnotGroup.FracSobolev.toLp_dilate_ae`,
  `PaperLib.CarnotGroup.FracSobolev.norm_toLp_dilate_rpow`,
  `PaperLib.CarnotGroup.FracSobolev.gagliardoSeminorm_dilate_rpow`: dilation operator and scaling
  laws on $W^{s,p}(G)$.
- `PaperLib.CarnotGroup.exists_lipschitzOn_coords_closedBall`,
  `PaperLib.CarnotGroup.exists_lipschitz_quasiNorm_of_isC1CompactSupport`,
  `PaperLib.CarnotGroup.memFracSobolev_of_isC1CompactSupport`,
  `PaperLib.CarnotGroup.memFracSobolev_of_isSmoothCompactSupport`: local Lipschitz continuity of
  global coordinates and fractional Sobolev membership of compactly supported $C^1$ and $C^\infty$
  functions.
- `PaperLib.CarnotGroup.FracSobolevZero`, `PaperLib.CarnotGroup.FracSobolevExtZero`,
  `PaperLib.CarnotGroup.exists_ne_zero_fracSobolevZero`,
  `PaperLib.CarnotGroup.exists_ne_zero_fracSobolevExtZero`: Dirichlet subspaces
  $W_0^{s,p}(\Omega)$ and $X_0^{s,p}(\Omega)$ with positive non-vacuity witnesses.
-/

public section

noncomputable section

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma ae_of_ae_restrict_univ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → Prop} (h : ∀ᵐ x ∂μ.restrict Set.univ, p x) : ∀ᵐ x ∂μ, p x := by
  rwa [Measure.restrict_univ] at h

private abbrev μR {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (Ω : Set G) : Measure G :=
  (HomogeneousGroup.haarMeasure G).restrict Ω

/-! ### 1. Left-Translation Isometry and Dilation Scaling on `G` -/

section Symmetries

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private theorem map_mul_left_univ_le (g : G) :
    Measure.map (fun x : G ↦ g * x) (μR (Set.univ : Set G)) ≤
      (1 : ℝ≥0∞) • μR (Set.univ : Set G) := by
  simp only [μR, Measure.restrict_univ, one_smul, Measure.IsMulLeftInvariant.map_mul_left_eq_self,
    le_rfl]

private theorem map_mul_left_prod_haar (g : G) :
    Measure.map (fun z : G × G ↦ (g * z.1, g * z.2))
      ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) =
      (μR (Set.univ : Set G)).prod (μR (Set.univ : Set G)) := by
  simp only [μR, Measure.restrict_univ]
  change Measure.map (Prod.map (fun x : G ↦ g * x) (fun y : G ↦ g * y)) _ = _
  rw [← Measure.map_prod_map _ _ (continuous_const_mul g).measurable
    (continuous_const_mul g).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self]

private theorem map_mul_left_prod_univ_le (g : G) :
    Measure.map (fun z : G × G ↦ (g * z.1, g * z.2))
      ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) ≤
      (1 : ℝ≥0∞) • ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) := by
  rw [one_smul, map_mul_left_prod_haar]

private abbrev leftTranslateFst (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : G) :
    Lp ℝ p (μR (Set.univ : Set G)) →L[ℝ] Lp ℝ p (μR (Set.univ : Set G)) :=
  Lp.compOfMapLeSmul ℝ (continuous_const_mul g).measurable (by simp) (map_mul_left_univ_le g)

private abbrev leftTranslateSnd (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : G) :
    Lp ℝ p ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) →L[ℝ]
      Lp ℝ p ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) :=
  Lp.compOfMapLeSmul ℝ ((continuous_const_mul g).comp continuous_fst |>.prodMk
    ((continuous_const_mul g).comp continuous_snd)).measurable (by simp)
    (map_mul_left_prod_univ_le g)

private def leftTranslateFun (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (g : G)
    (u : FracSobolev G N Set.univ p s) : FracSobolev G N Set.univ p s :=
  FracSobolev.mk (leftTranslateFst p g u.toLp) (leftTranslateSnd p g u.diffQuot) <| by
    change (leftTranslateSnd p g u.diffQuot : G × G → ℝ) =ᵐ[
      ((HomogeneousGroup.haarMeasure G).restrict Set.univ).prod
        ((HomogeneousGroup.haarMeasure G).restrict Set.univ)]
      gagliardoQuotient N s p.toReal (leftTranslateFst p g u.toLp)
    let μ := μR (Set.univ : Set G)
    have hf1 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (p := p) (E := ℝ)
      (continuous_const_mul g).measurable (by simp) (map_mul_left_univ_le g) u.toLp
    have hf2 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (p := p) (E := ℝ)
      ((continuous_const_mul g).comp continuous_fst |>.prodMk
        ((continuous_const_mul g).comp continuous_snd)).measurable (by simp)
      (map_mul_left_prod_univ_le g) u.diffQuot
    have hmp : MeasurePreserving (fun z : G × G ↦ (g * z.1, g * z.2)) (μ.prod μ) (μ.prod μ) :=
      ⟨((continuous_const_mul g).comp continuous_fst |>.prodMk
        ((continuous_const_mul g).comp continuous_snd)).measurable, map_mul_left_prod_haar g⟩
    filter_upwards [hf2, hmp.quasiMeasurePreserving.ae_eq_comp u.diffQuot_ae_eq,
      gagliardoQuotient_congr_ae (N := N) (s := s) (p := p.toReal) hf1] with z hz2 hzp hzq
    dsimp only [Function.comp_apply] at hz2 hzp
    rw [hz2, hzp, hzq]
    simp only [gagliardoQuotient_def, Function.comp_apply, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]

private theorem norm_leftTranslateFun_le (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (g : G)
    (u : FracSobolev G N Set.univ p s) : ‖leftTranslateFun N p s g u‖ ≤ ‖u‖ := by
  have h1 : ‖leftTranslateFst (G := G) p g‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simpa only [ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using
        Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) (continuous_const_mul g).measurable (by simp)
          (map_mul_left_univ_le g) f
  have h2 : ‖leftTranslateSnd (G := G) p g‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
      simpa only [ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using
        Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) ((continuous_const_mul g).comp continuous_fst |>.prodMk
          ((continuous_const_mul g).comp continuous_snd)).measurable (by simp)
          (map_mul_left_prod_univ_le g) f
  have hop : ‖(leftTranslateFst (G := G) p g).withLpProdMap p (leftTranslateSnd p g)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_withLpProdMap]; exact max_le h1 h2
  have htoLp : (leftTranslateFun N p s g u).toLp = leftTranslateFst p g u.toLp :=
    FracSobolev.toLp_mk _ _ _
  have hdiff : (leftTranslateFun N p s g u).diffQuot = leftTranslateSnd p g u.diffQuot :=
    FracSobolev.diffQuot_mk _ _ _
  rw [FracSobolev.norm_eq_withLp_prod_norm (leftTranslateFun N p s g u),
    FracSobolev.norm_eq_withLp_prod_norm u, htoLp, hdiff]
  have heq : WithLp.toLp p (leftTranslateFst p g u.toLp, leftTranslateSnd p g u.diffQuot) =
      ((leftTranslateFst p g).withLpProdMap p (leftTranslateSnd p g))
        (WithLp.toLp p (u.toLp, u.diffQuot)) := by
    simp [ContinuousLinearMap.withLpProdMap_apply]
  rw [heq]
  simpa only [one_mul] using ((leftTranslateFst p g).withLpProdMap p
    (leftTranslateSnd p g)).le_of_opNorm_le hop (WithLp.toLp p (u.toLp, u.diffQuot))

private theorem toLp_leftTranslateFun_eq (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (g : G)
    (u : FracSobolev G N Set.univ p s) :
    (leftTranslateFun N p s g u).toLp = leftTranslateFst p g u.toLp :=
  FracSobolev.toLp_mk _ _ _

private theorem toLp_leftTranslateFun_ae (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (g : G)
    (u : FracSobolev G N Set.univ p s) :
    ((leftTranslateFun N p s g u).toLp : G → ℝ) =ᵐ[μR (Set.univ : Set G)]
      fun x ↦ u.toLp (g * x) := by
  rw [toLp_leftTranslateFun_eq]
  exact Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (continuous_const_mul g).measurable (by simp)
    (map_mul_left_univ_le g) u.toLp

private theorem leftTranslateFun_add (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (g : G)
    (u v : FracSobolev G N Set.univ p s) :
    leftTranslateFun N p s g (u + v) = leftTranslateFun N p s g u + leftTranslateFun N p s g v := by
  refine FracSobolev.ext ?_
  simp only [toLp_leftTranslateFun_eq, FracSobolev.toLp_add, map_add]

private theorem leftTranslateFun_smul (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (g : G)
    (c : ℝ) (u : FracSobolev G N Set.univ p s) :
    leftTranslateFun N p s g (c • u) = c • leftTranslateFun N p s g u := by
  refine FracSobolev.ext ?_
  simp only [toLp_leftTranslateFun_eq, FracSobolev.toLp_smul, map_smul]

private theorem leftTranslateFun_comp (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) (g h : G)
    (u : FracSobolev G N Set.univ p s) :
    leftTranslateFun N p s g (leftTranslateFun N p s h u) =
      leftTranslateFun N p s (h * g) u := by
  refine FracSobolev.ext (Lp.ext ?_)
  have hmp : MeasurePreserving (fun x : G ↦ g * x) (μR (Set.univ : Set G))
      (μR (Set.univ : Set G)) :=
    ⟨(continuous_const_mul g).measurable, by
      simp only [μR, Measure.restrict_univ, Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  filter_upwards [toLp_leftTranslateFun_ae N p s g (leftTranslateFun N p s h u),
    hmp.quasiMeasurePreserving.ae_eq_comp (toLp_leftTranslateFun_ae N p s h u),
    toLp_leftTranslateFun_ae N p s (h * g) u] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2; rw [hx1, hx2, hx3, mul_assoc]

private theorem leftTranslateFun_one (N : G → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ)
    (u : FracSobolev G N Set.univ p s) : leftTranslateFun N p s 1 u = u := by
  refine FracSobolev.ext (Lp.ext ?_)
  filter_upwards [toLp_leftTranslateFun_ae N p s 1 u] with x hx; simpa using hx

/-- Left translation `u ↦ (x ↦ u (g * x))` as a linear isometry equivalence on
`FracSobolev G N Set.univ p s`. -/
def FracSobolev.leftTranslate {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (g : G) :
    FracSobolev G N Set.univ p s ≃ₗᵢ[ℝ] FracSobolev G N Set.univ p s where
  toFun := leftTranslateFun N p s g
  invFun := leftTranslateFun N p s g⁻¹
  left_inv u := by rw [leftTranslateFun_comp, mul_inv_cancel, leftTranslateFun_one]
  right_inv u := by rw [leftTranslateFun_comp, inv_mul_cancel, leftTranslateFun_one]
  map_add' := leftTranslateFun_add N p s g
  map_smul' := leftTranslateFun_smul N p s g
  norm_map' u := le_antisymm (norm_leftTranslateFun_le N p s g u) <| by
    calc ‖u‖ = ‖leftTranslateFun N p s g⁻¹ (leftTranslateFun N p s g u)‖ := by
          rw [leftTranslateFun_comp, mul_inv_cancel, leftTranslateFun_one]
      _ ≤ ‖leftTranslateFun N p s g u‖ := norm_leftTranslateFun_le N p s g⁻¹ _

@[simp] theorem FracSobolev.leftTranslate_one {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (u : FracSobolev G N Set.univ p s) : FracSobolev.leftTranslate (1 : G) u = u :=
  leftTranslateFun_one N p s u

@[simp] theorem FracSobolev.leftTranslate_symm {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ}
    (g : G) : (FracSobolev.leftTranslate (N := N) (p := p) (s := s) g).symm =
      FracSobolev.leftTranslate g⁻¹ := by ext u; rfl

/-- The `Lᵖ` representative of `FracSobolev.leftTranslate g u` agrees a.e. with
`fun x ↦ u.toLp (g * x)`. -/
theorem FracSobolev.toLp_leftTranslate_ae {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (g : G)
    (u : FracSobolev G N Set.univ p s) :
    ((FracSobolev.leftTranslate g u).toLp : G → ℝ) =ᵐ[HomogeneousGroup.haarMeasure G]
      fun x ↦ u.toLp (g * x) :=
  ae_of_ae_restrict_univ (toLp_leftTranslateFun_ae N p s g u)

/-- Left translation preserves the `Lᵖ(G)` norm of `u.toLp`. -/
theorem FracSobolev.norm_toLp_leftTranslate {N : G → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℝ} (g : G)
    (u : FracSobolev G N Set.univ p s) : ‖(FracSobolev.leftTranslate g u).toLp‖ = ‖u.toLp‖ := by
  have hle : ∀ (a : G) (v : FracSobolev G N Set.univ p s),
      ‖(leftTranslateFun N p s a v).toLp‖ ≤ ‖v.toLp‖ := fun a v ↦ by
    rw [toLp_leftTranslateFun_eq]
    simpa only [ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using
      Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) (continuous_const_mul a).measurable (by simp)
        (map_mul_left_univ_le a) v.toLp
  refine le_antisymm (hle g u) ?_
  calc ‖u.toLp‖ = ‖(leftTranslateFun N p s g⁻¹ (leftTranslateFun N p s g u)).toLp‖ := by
        rw [leftTranslateFun_comp, mul_inv_cancel, leftTranslateFun_one]
    _ ≤ ‖(FracSobolev.leftTranslate g u).toLp‖ := hle g⁻¹ _

/-- Left translation preserves the Gagliardo seminorm on `G` (`1 ≤ p < ∞`). -/
theorem FracSobolev.gagliardoSeminorm_leftTranslate {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (g : G) (u : FracSobolev G N Set.univ p s) :
    gagliardoSeminorm N s p.toReal Set.univ (FracSobolev.leftTranslate g u).toLp =
      gagliardoSeminorm N s p.toReal Set.univ u.toLp := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  have hnorm_eq : ‖FracSobolev.leftTranslate g u‖ ^ p.toReal = ‖u‖ ^ p.toReal := by
    rw [(FracSobolev.leftTranslate g).norm_map u]
  rw [FracSobolev.norm_rpow_eq_add hp, FracSobolev.norm_rpow_eq_add hp,
    FracSobolev.norm_toLp_leftTranslate g u] at hnorm_eq
  have h1 := congrArg (fun t : ℝ ↦ t ^ p.toReal⁻¹) (add_left_cancel hnorm_eq)
  rwa [← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _ _),
    ← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _ _),
    mul_inv_cancel₀ hpr.ne', Real.rpow_one, Real.rpow_one] at h1

private theorem map_dilation_univ_le {r : ℝ} (hr : 0 < r) :
    Measure.map (HomogeneousGroup.dilation r) (μR (Set.univ : Set G)) ≤
      ENNReal.ofReal (r ^ (-HomogeneousGroup.homDim G)) • μR (Set.univ : Set G) := by
  simp only [μR, Measure.restrict_univ, HomogeneousGroup.map_dilation_haarMeasure hr, le_rfl]

private theorem map_dilation_prod_univ_le {r : ℝ} (hr : 0 < r) :
    Measure.map
        (fun z : G × G ↦ (HomogeneousGroup.dilation r z.1, HomogeneousGroup.dilation r z.2))
        ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) ≤
      ENNReal.ofReal (r ^ (-(2 * HomogeneousGroup.homDim G))) •
        ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) := by
  simp only [μR, Measure.restrict_univ]
  change Measure.map (Prod.map (HomogeneousGroup.dilation r) (HomogeneousGroup.dilation r)) _ ≤ _
  rw [← Measure.map_prod_map _ _ (HomogeneousGroup.continuous_dilation r).measurable
    (HomogeneousGroup.continuous_dilation r).measurable,
    HomogeneousGroup.map_dilation_haarMeasure hr]
  let c : ℝ≥0∞ := ENNReal.ofReal (r ^ (-HomogeneousGroup.homDim G))
  let fs := (HomogeneousGroup.haarMeasure G).toFiniteSpanningSetsIn
  have hsf : SigmaFinite (c • HomogeneousGroup.haarMeasure G) :=
    ⟨⟨fs.set, fun _ ↦ mem_univ _, fun n ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fs.finite n),
      fs.spanning⟩⟩
  have heq : (c • HomogeneousGroup.haarMeasure G).prod (c • HomogeneousGroup.haarMeasure G) =
      ENNReal.ofReal (r ^ (-(2 * HomogeneousGroup.homDim G))) •
        ((HomogeneousGroup.haarMeasure G).prod (HomogeneousGroup.haarMeasure G)) := by
    refine Measure.prod_eq fun s t hs ht ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.prod_prod]
    rw [show ENNReal.ofReal (r ^ (-(2 * HomogeneousGroup.homDim G))) = c * c by
      dsimp only [c]; rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
      congr 2; ring]
    ring
  rw [heq]

private abbrev dilateFst (p : ℝ≥0∞) [Fact (1 ≤ p)] {r : ℝ} (hr : 0 < r) :
    Lp ℝ p (μR (Set.univ : Set G)) →L[ℝ] Lp ℝ p (μR (Set.univ : Set G)) :=
  Lp.compOfMapLeSmul ℝ (HomogeneousGroup.continuous_dilation r).measurable
    ENNReal.ofReal_ne_top (map_dilation_univ_le hr)

private abbrev dilateSnd (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Lp ℝ p ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) →L[ℝ]
      Lp ℝ p ((μR (Set.univ : Set G)).prod (μR (Set.univ : Set G))) :=
  (r ^ (HomogeneousGroup.homDim G / p.toReal + s)) •
    Lp.compOfMapLeSmul ℝ
      (((HomogeneousGroup.continuous_dilation r).comp continuous_fst).prodMk
        ((HomogeneousGroup.continuous_dilation r).comp continuous_snd)).measurable
      ENNReal.ofReal_ne_top (map_dilation_prod_univ_le hr)

/-- Dilation scaling of `∫ |f (δ_r x)| ^ r' ∂μ` on a Carnot group. -/
theorem integral_abs_rpow_dilate {r : ℝ} (hr : 0 < r) (r' : ℝ) (f : G → ℝ) :
    ∫ x : G, |f (HomogeneousGroup.dilation r x)| ^ r' ∂HomogeneousGroup.haarMeasure G =
      r ^ (-HomogeneousGroup.homDim G) *
        ∫ x : G, |f x| ^ r' ∂HomogeneousGroup.haarMeasure G := by
  simpa only [smul_eq_mul] using
    HomogeneousGroup.integral_comp_dilation (G := G) hr (fun x : G ↦ |f x| ^ r')

private def dilateFun {N : G → ℝ} [hN : HomogeneousGroup.IsQuasiNorm N] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : ℝ} (r : ℝ) (hr : 0 < r) (u : FracSobolev G N Set.univ p s) :
    FracSobolev G N Set.univ p s :=
  FracSobolev.mk (dilateFst p hr u.toLp) (dilateSnd p s hr u.diffQuot) <| by
    change (dilateSnd p s hr u.diffQuot : G × G → ℝ) =ᵐ[
      ((HomogeneousGroup.haarMeasure G).restrict Set.univ).prod
        ((HomogeneousGroup.haarMeasure G).restrict Set.univ)]
      gagliardoQuotient N s p.toReal (dilateFst p hr u.toLp)
    let μ := μR (Set.univ : Set G)
    have hf1 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (p := p) (E := ℝ)
      (HomogeneousGroup.continuous_dilation r).measurable ENNReal.ofReal_ne_top
      (map_dilation_univ_le hr) u.toLp
    have hT2 := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (p := p) (E := ℝ)
      (((HomogeneousGroup.continuous_dilation r).comp continuous_fst).prodMk
        ((HomogeneousGroup.continuous_dilation r).comp continuous_snd)).measurable
      ENNReal.ofReal_ne_top (map_dilation_prod_univ_le hr) u.diffQuot
    have hsm := Lp.coeFn_smul (r ^ (HomogeneousGroup.homDim G / p.toReal + s))
      (Lp.compOfMapLeSmul ℝ
        (((HomogeneousGroup.continuous_dilation r).comp continuous_fst).prodMk
          ((HomogeneousGroup.continuous_dilation r).comp continuous_snd)).measurable
        ENNReal.ofReal_ne_top (map_dilation_prod_univ_le hr) u.diffQuot)
    have hqmp : QuasiMeasurePreserving
        (fun z : G × G ↦ (HomogeneousGroup.dilation r z.1, HomogeneousGroup.dilation r z.2))
        (μ.prod μ) (μ.prod μ) :=
      .of_map_le_smul (((HomogeneousGroup.continuous_dilation r).comp continuous_fst).prodMk
        ((HomogeneousGroup.continuous_dilation r).comp continuous_snd)).measurable
        (map_dilation_prod_univ_le hr)
    filter_upwards [hsm, hT2, hqmp.ae_eq_comp u.diffQuot_ae_eq,
      gagliardoQuotient_congr_ae (N := N) (s := s) (p := p.toReal) hf1] with z hzs hzb hzp hzq
    dsimp only [Function.comp_apply] at hzb hzp
    rw [dilateSnd, FunLike.coe_smul, Pi.smul_apply, hzs, Pi.smul_apply, smul_eq_mul,
      hzb, hzp, hzq, gagliardoQuotient_def, gagliardoQuotient_def, Function.comp_apply,
      Function.comp_apply, ← HomogeneousGroup.dilation_inv hr, ← HomogeneousGroup.dilation_mul hr,
      hN.norm_dilation hr, Real.mul_rpow hr.le (hN.nonneg _)]
    have hrp : r ^ (HomogeneousGroup.homDim G / p.toReal + s) ≠ 0 :=
      (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hrp]

private theorem toLp_dilateFun_eq {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : ℝ} (r : ℝ) (hr : 0 < r) (u : FracSobolev G N Set.univ p s) :
    (dilateFun r hr u).toLp = dilateFst p hr u.toLp :=
  FracSobolev.toLp_mk _ _ _

/-- Dilation operator `u ↦ (x ↦ u (δ_r x))` as a linear map on `FracSobolev G N Set.univ p s`. -/
def FracSobolev.dilate {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : ℝ} (r : ℝ) (hr : 0 < r) :
    FracSobolev G N Set.univ p s →ₗ[ℝ] FracSobolev G N Set.univ p s where
  toFun := dilateFun r hr
  map_add' u v := FracSobolev.ext <| by
    simp only [toLp_dilateFun_eq, FracSobolev.toLp_add, map_add]
  map_smul' c u := FracSobolev.ext <| by
    simp only [toLp_dilateFun_eq, FracSobolev.toLp_smul, map_smul, RingHom.id_apply]

/-- The `Lᵖ` representative of `FracSobolev.dilate r hr u` agrees a.e. with
`fun x ↦ u.toLp (HomogeneousGroup.dilation r x)`. -/
theorem FracSobolev.toLp_dilate_ae {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : ℝ} (r : ℝ) (hr : 0 < r) (u : FracSobolev G N Set.univ p s) :
    ((FracSobolev.dilate r hr u).toLp : G → ℝ) =ᵐ[HomogeneousGroup.haarMeasure G]
      fun x ↦ u.toLp (HomogeneousGroup.dilation r x) := by
  have h : (FracSobolev.dilate r hr u).toLp = dilateFst p hr u.toLp := toLp_dilateFun_eq r hr u
  rw [h]
  exact ae_of_ae_restrict_univ <|
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (HomogeneousGroup.continuous_dilation r).measurable
      ENNReal.ofReal_ne_top (map_dilation_univ_le hr) u.toLp

/-- Dilation scaling of the `Lᵖ(G)` norm (`1 ≤ p < ∞`). -/
theorem FracSobolev.norm_toLp_dilate_rpow {N : G → ℝ} [HomogeneousGroup.IsQuasiNorm N]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (r : ℝ) (hr : 0 < r)
    (u : FracSobolev G N Set.univ p s) :
    ‖(FracSobolev.dilate r hr u).toLp‖ ^ p.toReal =
      r ^ (-HomogeneousGroup.homDim G) * ‖u.toLp‖ ^ p.toReal := by
  rw [FracSobolev.norm_toLp_rpow_eq_integral hp, FracSobolev.norm_toLp_rpow_eq_integral hp,
    setIntegral_univ, setIntegral_univ, ← integral_abs_rpow_dilate hr p.toReal u.toLp]
  exact integral_congr_ae ((FracSobolev.toLp_dilate_ae r hr u).mono fun x hx ↦ by
    dsimp only; rw [hx])

/-- Dilation scaling of the Gagliardo seminorm on `G` (`1 ≤ p < ∞`). -/
theorem FracSobolev.gagliardoSeminorm_dilate_rpow {N : G → ℝ} [hN : HomogeneousGroup.IsQuasiNorm N]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (r : ℝ) (hr : 0 < r)
    (u : FracSobolev G N Set.univ p s) :
    (gagliardoSeminorm N s p.toReal Set.univ (FracSobolev.dilate r hr u).toLp) ^ p.toReal =
      r ^ (p.toReal * s - HomogeneousGroup.homDim G) *
        (gagliardoSeminorm N s p.toReal Set.univ u.toLp) ^ p.toReal := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  have hcongr := gagliardoEnergy_congr_ae (N := N) (s := s) hpr
    (Lp.aestronglyMeasurable (FracSobolev.dilate r hr u).toLp).aemeasurable
    (by simpa only [Measure.restrict_univ] using FracSobolev.toLp_dilate_ae r hr u)
  rw [gagliardoSeminorm_rpow N s hpr Set.univ, gagliardoSeminorm_rpow N s hpr Set.univ, hcongr]
  have henergy :
      gagliardoEnergy N s p.toReal Set.univ (fun x ↦ u.toLp (HomogeneousGroup.dilation r x)) =
        ENNReal.ofReal (r ^ (p.toReal * s - HomogeneousGroup.homDim G)) *
          gagliardoEnergy N s p.toReal Set.univ u.toLp := by
    simp only [gagliardoEnergy_def, Measure.restrict_univ]
    have hinner : ∀ x : G,
        ∫⁻ y : G, ENNReal.ofReal (|u.toLp (HomogeneousGroup.dilation r x) -
              u.toLp (HomogeneousGroup.dilation r y)| ^ p.toReal /
            N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p.toReal * s))
          ∂HomogeneousGroup.haarMeasure G =
        ENNReal.ofReal (r ^ (p.toReal * s)) *
          ∫⁻ y : G, ENNReal.ofReal (|u.toLp (HomogeneousGroup.dilation r x) - u.toLp y| ^ p.toReal /
            N (y⁻¹ * HomogeneousGroup.dilation r x) ^ (HomogeneousGroup.homDim G + p.toReal * s))
            ∂HomogeneousGroup.haarMeasure G := fun x ↦ by
      have hpt : ∀ y : G,
          ENNReal.ofReal (|u.toLp (HomogeneousGroup.dilation r x) -
              u.toLp (HomogeneousGroup.dilation r y)| ^ p.toReal /
            N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p.toReal * s)) =
          ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G + p.toReal * s)) *
            ENNReal.ofReal (|u.toLp (HomogeneousGroup.dilation r x) -
                u.toLp (HomogeneousGroup.dilation r y)| ^ p.toReal /
              N ((HomogeneousGroup.dilation r y)⁻¹ * HomogeneousGroup.dilation r x) ^
                (HomogeneousGroup.homDim G + p.toReal * s)) := fun y ↦ by
        rw [← HomogeneousGroup.dilation_inv hr, ← HomogeneousGroup.dilation_mul hr,
          hN.norm_dilation hr, Real.mul_rpow hr.le (hN.nonneg _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 1
        have hrp : r ^ (HomogeneousGroup.homDim G + p.toReal * s) ≠ 0 :=
          (Real.rpow_pos_of_pos hr _).ne'
        field_simp [hrp]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        HomogeneousGroup.lintegral_comp_dilation hr
          (fun y ↦ ENNReal.ofReal (|u.toLp (HomogeneousGroup.dilation r x) - u.toLp y| ^ p.toReal /
            N (y⁻¹ * HomogeneousGroup.dilation r x) ^
              (HomogeneousGroup.homDim G + p.toReal * s))),
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
      congr 3; ring
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      HomogeneousGroup.lintegral_comp_dilation hr
        (fun x ↦ ∫⁻ y : G, ENNReal.ofReal (|u.toLp x - u.toLp y| ^ p.toReal /
            N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p.toReal * s))
          ∂HomogeneousGroup.haarMeasure G),
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
    congr 3
  rw [henergy, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

end Symmetries

/-! ### 2. Smooth Compactly Supported Functions, `FracSobolevZero`, and Witnesses -/

section SmoothCompactSupportAndZeroSpaces

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Local Lipschitz continuity of global coordinates with respect to the Carnot metric**: on
`closedBall 1 R`, there exists `L > 0` with `‖coords x - coords y‖ ≤ L * dist x y`. -/
theorem exists_lipschitzOn_coords_closedBall (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ closedBall (1 : G) R, ∀ y ∈ closedBall (1 : G) R,
      ‖HomogeneousGroup.coords x - HomogeneousGroup.coords y‖ ≤ L * dist x y := by
  let R' : ℝ := max R 1
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (1 : G) R').image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨K_s, hK_s⟩ := ((isCompact_sphere (1 : G) 1).image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let K' : ℝ := max K_s 1; have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K_s 1)
  obtain ⟨L₁, hLip₁⟩ := SmoothHomogeneousGroup.contDiff_mul_coords (G := G) |>.contDiffOn
    |>.exists_lipschitzOnWith (by simp)
      ((convex_closedBall 0 M').prod (convex_closedBall 0 K'))
      ((isCompact_closedBall 0 M').prod (isCompact_closedBall 0 K'))
  let L : ℝ := max ((L₁ : ℝ) * K' + 1) (2 * M' + 1)
  refine ⟨L, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun x hx y hy ↦ ?_⟩
  have hcx : HomogeneousGroup.coords x ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M' :=
    closedBall_subset_closedBall (le_max_left M 1)
      (hM ⟨x, mem_closedBall.mpr ((mem_closedBall.mp hx).trans (le_max_left R 1)), rfl⟩)
  have hcy : HomogeneousGroup.coords y ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M' :=
    closedBall_subset_closedBall (le_max_left M 1)
      (hM ⟨y, mem_closedBall.mpr ((mem_closedBall.mp hy).trans (le_max_left R 1)), rfl⟩)
  by_cases hd1 : dist x y ≤ 1
  · let z : G := x⁻¹ * y; have hhz : homNorm z = dist x y := (dist_eq_homNorm x y).symm
    have hcz : ‖HomogeneousGroup.coords z‖ ≤ K' * homNorm z := by
      by_cases hz1 : z = 1
      · simp [hz1]
      · have hnz_pos : 0 < homNorm z := homNorm_pos_iff.mpr hz1
        let z₀ : G := HomogeneousGroup.dilation (homNorm z)⁻¹ z
        have hcz₀ : ‖HomogeneousGroup.coords z₀‖ ≤ K' := by
          have hz₀_S : z₀ ∈ sphere (1 : G) 1 := by
            rw [mem_sphere, _root_.CarnotGroup.dist_one_right,
              homNorm_dilation (inv_pos.mpr hnz_pos).le, inv_mul_cancel₀ hnz_pos.ne']
          have hm := hK_s ⟨z₀, hz₀_S, rfl⟩
          rw [mem_closedBall, dist_zero_right] at hm
          exact hm.trans (le_max_left K_s 1)
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK'_pos.le hnz_pos.le)]
        intro i; obtain ⟨k, hk1, _, hwi⟩ := weights_mem_Icc (G := G) i
        have hpow_le : homNorm z ^ HomogeneousGroup.weights (G := G) i ≤ homNorm z := by
          rw [hwi, Real.rpow_natCast]; exact pow_le_of_le_one hnz_pos.le (hhz ▸ hd1) (by omega)
        calc ‖HomogeneousGroup.coords z i‖
          _ = ‖HomogeneousGroup.coords (HomogeneousGroup.dilation (homNorm z) z₀) i‖ := by
              rw [HomogeneousGroup.dilation_dilation_inv hnz_pos z]
          _ = homNorm z ^ HomogeneousGroup.weights (G := G) i * ‖HomogeneousGroup.coords z₀ i‖ := by
              rw [HomogeneousGroup.coords_dilation, norm_mul,
                Real.norm_of_nonneg (Real.rpow_nonneg hnz_pos.le _)]
          _ ≤ K' * homNorm z := by
              rw [mul_comm K']
              exact mul_le_mul hpow_le ((norm_le_pi_norm _ i).trans hcz₀)
                (norm_nonneg _) hnz_pos.le
    have hcz_mem : HomogeneousGroup.coords z ∈
        closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) K' := by
      rw [mem_closedBall, dist_zero_right]
      have hKmul : K' * homNorm z ≤ K' * 1 :=
        mul_le_mul_of_nonneg_left (hhz ▸ hd1) hK'_pos.le
      exact hcz.trans (by linarith)
    have hlip := hLip₁.dist_le_mul (x := (HomogeneousGroup.coords x, 0))
      ⟨hcx, mem_closedBall_self hK'_pos.le⟩
      (y := (HomogeneousGroup.coords x, HomogeneousGroup.coords z)) ⟨hcx, hcz_mem⟩
    have hpd : dist (HomogeneousGroup.coords x, (0 : Fin (HomogeneousGroup.dim G) → ℝ))
        (HomogeneousGroup.coords x, HomogeneousGroup.coords z) = ‖HomogeneousGroup.coords z‖ := by
      simp [Prod.dist_eq, dist_zero_left]
    simp only [Homeomorph.symm_apply_apply, HomogeneousGroup.coords_symm_zero, mul_one, z,
      mul_inv_cancel_left] at hlip
    rw [dist_eq_norm, hpd] at hlip
    calc ‖HomogeneousGroup.coords x - HomogeneousGroup.coords y‖
      _ ≤ (L₁ : ℝ) * ‖HomogeneousGroup.coords (x⁻¹ * y)‖ := hlip
      _ ≤ (L₁ : ℝ) * (K' * dist x y) := mul_le_mul_of_nonneg_left (hhz ▸ hcz) L₁.coe_nonneg
      _ = ((L₁ : ℝ) * K') * dist x y := by ring
      _ ≤ L * dist x y := mul_le_mul_of_nonneg_right
          ((by linarith : (L₁ : ℝ) * K' ≤ (L₁ : ℝ) * K' + 1).trans (le_max_left _ _)) dist_nonneg
  · push Not at hd1
    have hnx : ‖HomogeneousGroup.coords x‖ ≤ M' := by
      simpa [mem_closedBall, dist_zero_right] using hcx
    have hny : ‖HomogeneousGroup.coords y‖ ≤ M' := by
      simpa [mem_closedBall, dist_zero_right] using hcy
    calc ‖HomogeneousGroup.coords x - HomogeneousGroup.coords y‖
      _ ≤ ‖HomogeneousGroup.coords x‖ + ‖HomogeneousGroup.coords y‖ := norm_sub_le _ _
      _ ≤ 2 * M' := by linarith
      _ ≤ (2 * M' + 1) * dist x y := by nlinarith
      _ ≤ L * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Every compactly supported `C¹` function on `G` is globally Lipschitz with respect to any
homogeneous quasi-norm `N`. -/
theorem exists_lipschitz_quasiNorm_of_isC1CompactSupport (N : G → ℝ)
    [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G} {φ : G → ℝ} (hφ : IsC1CompactSupport Ω φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : G, |φ x - φ y| ≤ L * N (y⁻¹ * x) := by
  have hφ_raw := isC1CompactSupport_iff.mp hφ
  obtain ⟨R₀, hR₀⟩ := hφ_raw.2.1.isBounded.subset_closedBall (1 : G)
  let R : ℝ := max R₀ 1
  have hK_sub : tsupport φ ⊆ closedBall (1 : G) R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  obtain ⟨Mφ, hMφ⟩ := hφ_raw.2.1.exists_bound_of_continuous hφ.continuous
  let Mφ' : ℝ := max Mφ 0; have hMφ'_nn : 0 ≤ Mφ' := le_max_right _ _
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (1 : G) (R + 1)).image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let M' : ℝ := max M 1
  obtain ⟨Lφ, hLipφ⟩ := hφ_raw.1.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M') (isCompact_closedBall 0 M')
  obtain ⟨Lc, _, hLc⟩ := exists_lipschitzOn_coords_closedBall (G := G) (R + 1)
  obtain ⟨c₁, _, hc₁, _, hbi⟩ := exists_biLipschitz_of_isQuasiNorm (G := G) N
  let L_dist : ℝ := max ((Lφ : ℝ) * Lc) (2 * Mφ')
  have hL_dist_nn : 0 ≤ L_dist := le_max_of_le_right (by positivity)
  have hfar : ∀ a b : G, a ∈ closedBall (1 : G) R → b ∉ closedBall (1 : G) (R + 1) →
      |φ a - φ b| ≤ L_dist * dist a b := fun a b ha hb ↦ by
    have hd_gt : 1 < dist a b := by
      rw [mem_closedBall] at ha hb; push Not at hb
      linarith [dist_triangle b a 1, dist_comm b a]
    have hφa : |φ a| ≤ Mφ' := (Real.norm_eq_abs _ ▸ hMφ a).trans (le_max_left _ _)
    have hφb : |φ b| ≤ Mφ' := (Real.norm_eq_abs _ ▸ hMφ b).trans (le_max_left _ _)
    calc |φ a - φ b| ≤ |φ a| + |φ b| := abs_sub _ _
      _ ≤ 2 * Mφ' := by linarith
      _ ≤ (2 * Mφ') * dist a b := by nlinarith
      _ ≤ L_dist * dist a b := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  have hdist_lip : ∀ x y : G, |φ x - φ y| ≤ L_dist * dist x y := fun x y ↦ by
    by_cases hx : x ∈ closedBall (1 : G) (R + 1)
    · by_cases hy : y ∈ closedBall (1 : G) (R + 1)
      · have hd := hLipφ.dist_le_mul
          (x := HomogeneousGroup.coords x)
          (closedBall_subset_closedBall (le_max_left M 1) (hM ⟨x, hx, rfl⟩))
          (y := HomogeneousGroup.coords y)
          (closedBall_subset_closedBall (le_max_left M 1) (hM ⟨y, hy, rfl⟩))
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply, dist_eq_norm] at hd
        calc |φ x - φ y| ≤ (Lφ : ℝ) * ‖HomogeneousGroup.coords x - HomogeneousGroup.coords y‖ := hd
          _ ≤ (Lφ : ℝ) * (Lc * dist x y) := mul_le_mul_of_nonneg_left (hLc x hx y hy) Lφ.coe_nonneg
          _ = ((Lφ : ℝ) * Lc) * dist x y := by ring
          _ ≤ L_dist * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
      · by_cases hxR : x ∈ closedBall (1 : G) R
        · exact hfar x y hxR hy
        · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxR (hK_sub h),
            image_eq_zero_of_notMem_tsupport fun h ↦
              hy (closedBall_subset_closedBall (by linarith) (hK_sub h)), sub_self, abs_zero]
          exact mul_nonneg hL_dist_nn dist_nonneg
    · by_cases hyR : y ∈ closedBall (1 : G) R
      · simpa [abs_sub_comm, dist_comm] using hfar y x hyR hx
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦
            hx (closedBall_subset_closedBall (by linarith) (hK_sub h)),
          image_eq_zero_of_notMem_tsupport fun h ↦ hyR (hK_sub h), sub_self, abs_zero]
        exact mul_nonneg hL_dist_nn dist_nonneg
  refine ⟨L_dist / c₁, div_nonneg hL_dist_nn hc₁.le, fun x y ↦ ?_⟩
  calc |φ x - φ y|
    _ ≤ L_dist * homNorm (y⁻¹ * x) := by rw [← dist_eq_homNorm, dist_comm]; exact hdist_lip x y
    _ = L_dist / c₁ * (c₁ * homNorm (y⁻¹ * x)) := by field_simp [hc₁.ne']
    _ ≤ L_dist / c₁ * N (y⁻¹ * x) :=
        mul_le_mul_of_nonneg_left (hbi (y⁻¹ * x)).1 (div_nonneg hL_dist_nn hc₁.le)

/-- Every compactly supported `C¹` function belongs to `MemFracSobolev N s p Ω` for `0 < s < 1`
and `0 < p`. -/
theorem memFracSobolev_of_isC1CompactSupport (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) {D : Set G} (Ω : Set G) {φ : G → ℝ}
    (hφ : IsC1CompactSupport D φ) : MemFracSobolev N s p Ω φ := by
  have hφ_raw := isC1CompactSupport_iff.mp hφ
  rw [memFracSobolev_iff]
  refine ⟨(hφ.continuous.memLp_of_hasCompactSupport hφ_raw.2.1).mono_measure
      Measure.restrict_le_self,
    (gagliardoEnergy_mono N s p (subset_univ Ω) φ).trans_lt ?_⟩
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_quasiNorm_of_isC1CompactSupport N hφ
  obtain ⟨M₀, hM₀⟩ := hφ_raw.2.1.exists_bound_of_continuous hφ.continuous
  let M : ℝ := max M₀ 0; let K : Set G := tsupport φ; let Q : ℝ := HomogeneousGroup.homDim G
  have hK_meas : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  have hK_fin : HomogeneousGroup.haarMeasure G K < ⊤ := hφ_raw.2.1.measure_lt_top
  let g : G → ℝ≥0∞ := fun z ↦
    if N z = 0 then 0
    else if N z < 1 then ENNReal.ofReal (L ^ p * N z ^ (p - Q - p * s))
    else ENNReal.ofReal ((2 * M) ^ p * N z ^ (-(Q + p * s)))
  have hg_meas : Measurable g :=
    Measurable.ite (isClosed_eq hN.continuous_norm continuous_const).measurableSet measurable_const
      (Measurable.ite (isOpen_lt hN.continuous_norm continuous_const).measurableSet
        ((measurable_const.mul (hN.measurable.pow_const _)).ennreal_ofReal)
        ((measurable_const.mul (hN.measurable.pow_const _)).ennreal_ofReal))
  have hg_int_lt_top : ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G < ⊤ := by
    rw [HomogeneousGroup.lintegral_eq_polar N hg_meas]
    let σS : ℝ≥0∞ := HomogeneousGroup.unitSphereMeasure N (HomogeneousGroup.unitSphere N)
    have hσ_lt : σS < ⊤ := measure_lt_top _ _
    have hrad : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Q - 1)) *
          ∫⁻ ω in HomogeneousGroup.unitSphere N, g (HomogeneousGroup.dilation r ω)
            ∂HomogeneousGroup.unitSphereMeasure N =
        σS * ((Ioo (0 : ℝ) 1).indicator
            (fun r ↦ ENNReal.ofReal (L ^ p * r ^ (p * (1 - s) - 1))) r +
          (Ici (1 : ℝ)).indicator
            (fun r ↦ ENNReal.ofReal ((2 * M) ^ p * r ^ (-(p * s) - 1))) r) := by
      intro r hr; have hr0 : 0 < r := mem_Ioi.mp hr
      by_cases hr1 : r < 1
      · have hconst : ∀ ω ∈ HomogeneousGroup.unitSphere N,
            g (HomogeneousGroup.dilation r ω) = ENNReal.ofReal (L ^ p * r ^ (p - Q - p * s)) :=
          fun ω hω ↦ by
            have hNr : N (HomogeneousGroup.dilation r ω) = r := by
              rw [hN.norm_dilation hr0, HomogeneousGroup.mem_unitSphere_iff.mp hω, mul_one]
            simp [g, hNr, hr0.ne', hr1]
        rw [setLIntegral_congr_fun (HomogeneousGroup.measurableSet_unitSphere N) hconst,
          setLIntegral_const, indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr0, hr1⟩),
          indicator_of_notMem (show r ∉ Ici (1 : ℝ) from not_le.mpr hr1), add_zero,
          mul_comm _ σS, mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
        congr 2; rw [show r ^ (Q - 1) * (L ^ p * r ^ (p - Q - p * s)) =
          L ^ p * (r ^ (Q - 1) * r ^ (p - Q - p * s)) by ring, ← Real.rpow_add hr0]
        congr 2; ring
      · push Not at hr1
        have hconst : ∀ ω ∈ HomogeneousGroup.unitSphere N,
            g (HomogeneousGroup.dilation r ω) = ENNReal.ofReal ((2 * M) ^ p * r ^ (-(Q + p * s))) :=
          fun ω hω ↦ by
            have hNr : N (HomogeneousGroup.dilation r ω) = r := by
              rw [hN.norm_dilation hr0, HomogeneousGroup.mem_unitSphere_iff.mp hω, mul_one]
            simp [g, hNr, hr0.ne', not_lt.mpr hr1]
        have hnotIoo : r ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt.mpr hr1 h.2
        rw [setLIntegral_congr_fun (HomogeneousGroup.measurableSet_unitSphere N) hconst,
          setLIntegral_const, indicator_of_notMem hnotIoo,
          indicator_of_mem (show r ∈ Ici (1 : ℝ) from hr1), zero_add,
          mul_comm _ σS, mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
        congr 2; rw [show r ^ (Q - 1) * ((2 * M) ^ p * r ^ (-(Q + p * s))) =
          (2 * M) ^ p * (r ^ (Q - 1) * r ^ (-(Q + p * s))) by ring, ← Real.rpow_add hr0]
        congr 2; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hrad, lintegral_const_mul' _ _ hσ_lt.ne]
    refine ENNReal.mul_lt_top hσ_lt ?_
    have hm1 : Measurable ((Ioo (0 : ℝ) 1).indicator
        (fun r ↦ ENNReal.ofReal (L ^ p * r ^ (p * (1 - s) - 1)))) :=
      ((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal).indicator
        measurableSet_Ioo
    rw [lintegral_add_left hm1]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ hx.1),
        Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := (1 : ℝ)))]
      have hint : IntervalIntegrable (fun r : ℝ ↦ L ^ p * r ^ (p * (1 - s) - 1)) volume 0 1 :=
        (intervalIntegral.intervalIntegrable_rpow' (by nlinarith)).const_mul (L ^ p)
      rw [← ofReal_integral_eq_lintegral_ofReal hint.1 (ae_restrict_of_forall_mem measurableSet_Ioc
        fun r hr ↦ mul_nonneg (Real.rpow_nonneg hL p) (Real.rpow_nonneg hr.1.le _))]
      exact ENNReal.ofReal_lt_top
    · rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr (fun _ (hr : _ ∈ Ici (1 : ℝ)) ↦ zero_lt_one.trans_le hr),
        Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (1 : ℝ))).symm]
      have hint : IntegrableOn (fun r : ℝ ↦ (2 * M) ^ p * r ^ (-(p * s) - 1)) (Ioi (1 : ℝ))
          volume := (integrableOn_Ioi_rpow_of_lt (by nlinarith) zero_lt_one).const_mul ((2 * M) ^ p)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
        fun r hr ↦ mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) p)
          (Real.rpow_nonneg (zero_lt_one.trans hr).le _))]
      exact ENNReal.ofReal_lt_top
  have hpt_le : ∀ x y : G,
      ENNReal.ofReal (|φ x - φ y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)) ≤
        K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (y⁻¹ * x) +
          K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (y⁻¹ * x) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp [Real.zero_rpow hp.ne']
    · have hpos : 0 < N (y⁻¹ * x) := hN.pos_of_ne_one fun h ↦ hxy (inv_mul_eq_one.mp h).symm
      have hbd_g : ENNReal.ofReal (|φ x - φ y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)) ≤ g (y⁻¹ * x) := by
        dsimp only [g]; simp only [hpos.ne', ↓reduceIte]
        split_ifs with hlt
        · refine ENNReal.ofReal_le_ofReal ?_
          have h1 : |φ x - φ y| ^ p ≤ L ^ p * N (y⁻¹ * x) ^ p := by
            rw [← Real.mul_rpow hL hpos.le]
            exact Real.rpow_le_rpow (abs_nonneg _) (hLip x y) hp.le
          calc |φ x - φ y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)
            _ ≤ (L ^ p * N (y⁻¹ * x) ^ p) / N (y⁻¹ * x) ^ (Q + p * s) :=
                div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
            _ = L ^ p * N (y⁻¹ * x) ^ (p - Q - p * s) := by
                rw [mul_div_assoc, ← Real.rpow_sub hpos]; congr 2; ring
        · refine ENNReal.ofReal_le_ofReal ?_
          have hφx : |φ x| ≤ M := (Real.norm_eq_abs _ ▸ hM₀ x).trans (le_max_left _ _)
          have hφy : |φ y| ≤ M := (Real.norm_eq_abs _ ▸ hM₀ y).trans (le_max_left _ _)
          calc |φ x - φ y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)
            _ ≤ (2 * M) ^ p / N (y⁻¹ * x) ^ (Q + p * s) :=
                div_le_div_of_nonneg_right
                  (Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) hp.le)
                  (Real.rpow_nonneg hpos.le _)
            _ = (2 * M) ^ p * N (y⁻¹ * x) ^ (-(Q + p * s)) := by
                rw [Real.rpow_neg hpos.le, div_eq_mul_inv]
      by_cases hxK : x ∈ K
      · rw [indicator_of_mem hxK, one_mul]; exact hbd_g.trans le_self_add
      · by_cases hyK : y ∈ K
        · rw [indicator_of_mem hyK, one_mul]; exact hbd_g.trans le_add_self
        · simp [image_eq_zero_of_notMem_tsupport hxK, image_eq_zero_of_notMem_tsupport hyK,
            Real.zero_rpow hp.ne']
  have hshift_y : ∀ x : G, ∫⁻ y : G, g (y⁻¹ * x) ∂HomogeneousGroup.haarMeasure G =
      ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G := fun x ↦ by
    have heq : (fun y : G ↦ g (y⁻¹ * x)) = fun y ↦ g (x⁻¹ * y) := by
      ext y; simp only [g, ← hN.norm_inv (x⁻¹ * y), mul_inv_rev, inv_inv]
    rw [heq, lintegral_mul_left_eq_self]
  have hm_a : Measurable (fun p : G × G ↦
      K.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * g (p.2⁻¹ * p.1)) :=
    ((measurable_const.indicator hK_meas).comp measurable_fst).mul
      (hg_meas.comp (continuous_snd.inv.mul continuous_fst).measurable)
  have hm_b : Measurable (fun p : G × G ↦
      K.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * g (p.2⁻¹ * p.1)) :=
    ((measurable_const.indicator hK_meas).comp measurable_snd).mul
      (hg_meas.comp (continuous_snd.inv.mul continuous_fst).measurable)
  have hterm1 : ∫⁻ x : G, ∫⁻ y : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (y⁻¹ * x)
      ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G =
      HomogeneousGroup.haarMeasure G K * ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G := by
    have hin : ∀ x : G, ∫⁻ y : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (y⁻¹ * x)
        ∂HomogeneousGroup.haarMeasure G =
        K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G :=
      fun x ↦ by
        rw [lintegral_const_mul' (K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) (fun y ↦ g (y⁻¹ * x))
          (by by_cases hx : x ∈ K <;> simp [hx]), hshift_y]
    simp_rw [hin]
    rw [lintegral_mul_const _ (measurable_const.indicator hK_meas), lintegral_indicator hK_meas,
      setLIntegral_one]
  have hterm2 : ∫⁻ x : G, ∫⁻ y : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (y⁻¹ * x)
      ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G =
      HomogeneousGroup.haarMeasure G K * ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G := by
    rw [lintegral_lintegral_swap hm_b.aemeasurable]
    have hin : ∀ y : G, ∫⁻ x : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (y⁻¹ * x)
        ∂HomogeneousGroup.haarMeasure G =
        K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G :=
      fun y ↦ by
        rw [lintegral_const_mul' (K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) (fun x ↦ g (y⁻¹ * x))
          (by by_cases hy : y ∈ K <;> simp [hy]), lintegral_mul_left_eq_self]
    simp_rw [hin]
    rw [lintegral_mul_const _ (measurable_const.indicator hK_meas), lintegral_indicator hK_meas,
      setLIntegral_one]
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  calc ∫⁻ x : G, ∫⁻ y : G, ENNReal.ofReal (|φ x - φ y| ^ p / N (y⁻¹ * x) ^ (Q + p * s))
        ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G
    _ ≤ ∫⁻ x : G, ∫⁻ y : G, (K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (y⁻¹ * x) +
          K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (y⁻¹ * x))
        ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt_le x y
    _ = (∫⁻ x : G, ∫⁻ y : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G) +
        (∫⁻ x : G, ∫⁻ y : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (y⁻¹ * x)
          ∂HomogeneousGroup.haarMeasure G ∂HomogeneousGroup.haarMeasure G) := by
        have hadd : ∀ x : G,
            ∫⁻ y : G, (K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (y⁻¹ * x) +
              K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (y⁻¹ * x)) ∂HomogeneousGroup.haarMeasure G =
            (∫⁻ y : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * g (y⁻¹ * x)
              ∂HomogeneousGroup.haarMeasure G) +
            ∫⁻ y : G, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * g (y⁻¹ * x)
              ∂HomogeneousGroup.haarMeasure G := fun x ↦
          lintegral_add_left (hm_a.comp (measurable_const.prodMk measurable_id)) _
        simp_rw [hadd]
        exact lintegral_add_left (Measurable.lintegral_prod_right' hm_a) _
    _ = HomogeneousGroup.haarMeasure G K * ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G +
        HomogeneousGroup.haarMeasure G K * ∫⁻ z : G, g z ∂HomogeneousGroup.haarMeasure G := by
        rw [hterm1, hterm2]
    _ < ⊤ := ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top hK_fin hg_int_lt_top, ENNReal.mul_lt_top hK_fin hg_int_lt_top⟩

/-- Every smooth compactly supported function satisfies `MemFracSobolev` (`0 < s < 1`, `0 < p`). -/
theorem memFracSobolev_of_isSmoothCompactSupport (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hp : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) {D : Set G} (Ω : Set G) {φ : G → ℝ}
    (hφ : IsSmoothCompactSupport D φ) : MemFracSobolev N s p Ω φ :=
  memFracSobolev_of_isC1CompactSupport N hp hs0 hs1 Ω hφ.isC1CompactSupport

end SmoothCompactSupportAndZeroSpaces

section ZeroSubspaces

/-- The Dirichlet fractional Sobolev subspace $W_0^{s,p}(\Omega) \subseteq W^{s,p}(\Omega)$. -/
def FracSobolevZero (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (s : ℝ) : Submodule ℝ (FracSobolev G N Ω p s) :=
  (Submodule.span ℝ {u : FracSobolev G N Ω p s | ∃ φ : G → ℝ, IsSmoothCompactSupport Ω φ ∧
    (u.toLp : G → ℝ) =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] φ}).topologicalClosure

/-- The zero-extension fractional Sobolev subspace $X_0^{s,p}(\Omega) \subseteq W^{s,p}(G)$. -/
def FracSobolevExtZero (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (s : ℝ) : Submodule ℝ (FracSobolev G N Set.univ p s) :=
  (Submodule.span ℝ {u : FracSobolev G N Set.univ p s | ∃ φ : G → ℝ, IsSmoothCompactSupport Ω φ ∧
    (u.toLp : G → ℝ) =ᵐ[HomogeneousGroup.haarMeasure G] φ}).topologicalClosure

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

theorem fracSobolevZero_def (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    FracSobolevZero G N Ω p s =
      (Submodule.span ℝ {u : FracSobolev G N Ω p s | ∃ φ : G → ℝ,
        IsSmoothCompactSupport Ω φ ∧
        (u.toLp : G → ℝ) =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] φ}).topologicalClosure :=
  by rfl

theorem isClosed_fracSobolevZero (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    IsClosed (FracSobolevZero G N Ω p s : Set (FracSobolev G N Ω p s)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every smooth compactly supported function on `Ω` embeds into `FracSobolevZero G N Ω p s`. -/
theorem ofMemFracSobolev_mem_fracSobolevZero (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φ : G → ℝ} (hφ : IsSmoothCompactSupport Ω φ) :
    FracSobolev.ofMemFracSobolev hp
        (memFracSobolev_of_isSmoothCompactSupport N
          (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp)
          hs0 hs1 Ω hφ) ∈ FracSobolevZero G N Ω p s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨φ, hφ, FracSobolev.toLp_ofMemFracSobolev_ae (N := N) hp _⟩)

theorem fracSobolevExtZero_def (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    FracSobolevExtZero G N Ω p s =
      (Submodule.span ℝ {u : FracSobolev G N Set.univ p s | ∃ φ : G → ℝ,
        IsSmoothCompactSupport Ω φ ∧
        (u.toLp : G → ℝ) =ᵐ[HomogeneousGroup.haarMeasure G] φ}).topologicalClosure := by rfl

theorem isClosed_fracSobolevExtZero (N : G → ℝ) (Ω : Set G) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : ℝ) :
    IsClosed (FracSobolevExtZero G N Ω p s : Set (FracSobolev G N Set.univ p s)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every smooth compactly supported function on `Ω` embeds into `FracSobolevExtZero G N Ω p s`. -/
theorem ofMemFracSobolev_mem_fracSobolevExtZero (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φ : G → ℝ} (hφ : IsSmoothCompactSupport Ω φ) :
    FracSobolev.ofMemFracSobolev hp
        (memFracSobolev_of_isSmoothCompactSupport N
          (ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp)
          hs0 hs1 Set.univ hφ) ∈ FracSobolevExtZero G N Ω p s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, ae_of_ae_restrict_univ <|
    FracSobolev.toLp_ofMemFracSobolev_ae (N := N) hp _⟩)

private theorem exists_isSmoothCompactSupport_open_pos {Ω : Set G} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) : ∃ φ : G → ℝ, IsSmoothCompactSupport Ω φ ∧ ∃ x₀ ∈ Ω, 0 < φ x₀ := by
  obtain ⟨x₀, hx₀⟩ := hne
  let u₀ : Fin (HomogeneousGroup.dim G) → ℝ := HomogeneousGroup.coords x₀
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp
    (HomogeneousGroup.coords.isOpenMap Ω hΩ) u₀ (mem_image_of_mem _ hx₀)
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := ε / 4, rOut := ε / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let g : (Fin (HomogeneousGroup.dim G) → ℝ) → ℝ :=
    fun u ↦ ∏ i : Fin (HomogeneousGroup.dim G), b (u i - u₀ i)
  let φ : G → ℝ := fun x ↦ g (HomogeneousGroup.coords x)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hprod : ∀ s : Finset (Fin (HomogeneousGroup.dim G)),
        ContDiff ℝ (⊤ : ℕ∞)
          (fun u : Fin (HomogeneousGroup.dim G) → ℝ ↦ ∏ i ∈ s, b (u i - u₀ i)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (b.contDiff.comp
            (((contDiff_apply ℝ (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ) a).of_le le_top).sub
              contDiff_const)).mul ih
    exact hprod Finset.univ
  have hsupp_sub : Function.support g ⊆ closedBall u₀ (ε / 2) := fun u hu ↦ by
    rw [mem_closedBall, dist_pi_le_iff (by positivity)]; intro i
    have hbi : u i - u₀ i ∈ Function.support b := fun h0 ↦
      hu (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    rw [b.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hbi
    simpa [Real.dist_eq] using hbi.le
  have htsupp_φ : tsupport φ ⊆ Ω := by
    change tsupport (g ∘ HomogeneousGroup.coords) ⊆ Ω
    rw [tsupport_comp_eq_preimage g HomogeneousGroup.coords]; intro x hx
    obtain ⟨y, hyΩ, hyx⟩ := hball (closedBall_subset_ball (by linarith)
      (closure_minimal hsupp_sub isClosed_closedBall hx))
    exact HomogeneousGroup.coords.injective hyx ▸ hyΩ
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ (HomogeneousGroup.coords (G := G)).symm) := by
    rwa [show φ ∘ (HomogeneousGroup.coords (G := G)).symm = g by ext u; simp [φ]]
  have hφ_supp : HasCompactSupport φ :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall u₀ (ε / 2))
      hsupp_sub).comp_homeomorph HomogeneousGroup.coords
  refine ⟨φ, isSmoothCompactSupport_iff.mpr ⟨hφ_cd, hφ_supp, htsupp_φ⟩, x₀, hx₀, ?_⟩
  have h1 : φ x₀ = 1 := by
    simp [φ, g, u₀, b.one_of_mem_closedBall (mem_closedBall_self (by positivity))]
  linarith

/-- Positive non-vacuity witness for `FracSobolevZero G N Ω p s` on any nonempty open `Ω`. -/
theorem exists_ne_zero_fracSobolevZero (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : FracSobolev G N Ω p s, u ∈ FracSobolevZero G N Ω p s ∧ u ≠ 0 := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  obtain ⟨φ, hφ, x₀, hx₀, hφx₀⟩ := exists_isSmoothCompactSupport_open_pos (G := G) hΩ hne
  let u := FracSobolev.ofMemFracSobolev (N := N) hp
    (memFracSobolev_of_isSmoothCompactSupport N hpr hs0 hs1 Ω hφ)
  refine ⟨u, ofMemFracSobolev_mem_fracSobolevZero N hp hs0 hs1 hφ, fun hu0 ↦ ?_⟩
  have h0 : (u.toLp : G → ℝ) =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] (0 : G → ℝ) := by
    rw [hu0, FracSobolev.toLp_zero]; exact Lp.coeFn_zero ℝ p _
  have hφ0 : φ =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ω] (0 : G → ℝ) :=
    (FracSobolev.toLp_ofMemFracSobolev_ae (N := N) hp _).symm.trans h0
  have hpos : 0 < HomogeneousGroup.haarMeasure G ({x : G | 0 < φ x} ∩ Ω) :=
    ((isOpen_lt continuous_const hφ.continuous).inter hΩ).measure_pos _ ⟨x₀, hφx₀, hx₀⟩
  have hnull : HomogeneousGroup.haarMeasure G ({x : G | 0 < φ x} ∩ Ω) = 0 := by
    have hsub : {x : G | 0 < φ x} ∩ Ω ⊆ {x : G | φ x ≠ 0} ∩ Ω :=
      fun x hx ↦ ⟨hx.1.ne', hx.2⟩
    refine measure_mono_null hsub ?_
    rw [← Measure.restrict_apply' hΩ.measurableSet]
    exact ae_iff.1 hφ0
  exact hpos.ne' hnull

/-- Positive non-vacuity witness for `FracSobolevExtZero G N Ω p s` on any nonempty open `Ω`. -/
theorem exists_ne_zero_fracSobolevExtZero (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] {Ω : Set G}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : FracSobolev G N Set.univ p s, u ∈ FracSobolevExtZero G N Ω p s ∧ u ≠ 0 := by
  have hpr : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  obtain ⟨φ, hφ, x₀, _, hφx₀⟩ := exists_isSmoothCompactSupport_open_pos (G := G) hΩ hne
  let u := FracSobolev.ofMemFracSobolev (N := N) hp
    (memFracSobolev_of_isSmoothCompactSupport N hpr hs0 hs1 Set.univ hφ)
  refine ⟨u, ofMemFracSobolev_mem_fracSobolevExtZero N hp hs0 hs1 hφ, fun hu0 ↦ ?_⟩
  have h0 : (u.toLp : G → ℝ) =ᵐ[μR (Set.univ : Set G)] (0 : G → ℝ) := by
    rw [hu0, FracSobolev.toLp_zero]; exact Lp.coeFn_zero ℝ p _
  have hφ0 : φ =ᵐ[HomogeneousGroup.haarMeasure G] (0 : G → ℝ) := ae_of_ae_restrict_univ <|
    (FracSobolev.toLp_ofMemFracSobolev_ae (N := N) hp
      (memFracSobolev_of_isSmoothCompactSupport N hpr hs0 hs1 Set.univ hφ)).symm.trans h0
  have hpos : 0 < HomogeneousGroup.haarMeasure G {x : G | 0 < φ x} :=
    (isOpen_lt continuous_const hφ.continuous).measure_pos _ ⟨x₀, hφx₀⟩
  exact hpos.ne' (measure_mono_null (fun x (hx : 0 < φ x) ↦ hx.ne') (ae_iff.1 hφ0))

end ZeroSubspaces

end PaperLib.CarnotGroup
