module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.RegularLevel
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.TestFunctionLp.Representation
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Brezis Characterization, Ball Sobolev Scaling, and Smooth Open Sandwiches

Four Sobolev and BV results on finite-dimensional real inner product spaces `E` with an additive
Haar measure `μ`: (1) Brezis characterization of `W^{1,p}(Ω)` (`1 < p < ∞`) with quantitative
weak-gradient bounds; (2) Brezis coordinate characterization of `BV(Ω)` (`p = 1`) with total
variation bounds and sharpness witness `BV((-1, 1)) ⊄ W^{1,1}((-1, 1))`; (3) scale-invariant ball
`(q, p)`-Sobolev inequalities across all admissible finite exponents `1 / p - 1 / q ≤ 1 / N`; and
(4) smooth regular-level finite-perimeter open sandwiches for compact subsets inside open sets.

## Main declarations

* `Sobolev.abs_setIntegral_mul_fderiv_le_of_w1p`,
  `Sobolev.abs_setIntegral_mul_fderiv_le_norm_gradient_of_w1p`,
  `Sobolev.exists_w1p_value_ae_eq_of_forall_abs_setIntegral_fderiv_le`,
  `Sobolev.tfae_exists_w1p_value_ae_eq`, `Sobolev.exists_w1p_value_ae_eq_iff_basis_bound`,
  `Sobolev.exists_w1p_value_ae_eq_iff_forall_direction_bound`: `W^{1,p}(Ω)` (`1 < p < ∞`).
* `Sobolev.totalVariationOn_le_of_forall_abs_setIntegral_fderiv_le`,
  `Sobolev.memBV_of_forall_abs_setIntegral_fderiv_le`,
  `Sobolev.ofReal_abs_setIntegral_fderiv_le_totalVariationOn_mul`,
  `Sobolev.abs_setIntegral_fderiv_le_of_memBV`, `Sobolev.tfae_memBV`,
  `Sobolev.memBV_indicator_Ioi_zero_and_not_exists_w1p_one`: `BV(Ω)` at `p = 1` and sharpness.
* `Sobolev.exists_ball_sobolev_scaling_ineq`,
  `Sobolev.exists_ball_sobolev_scaling_rpow_ineq`: scale-invariant ball `(q, p)`-Sobolev.
* `Sobolev.exists_smooth_bounded_open_sandwich`: smooth regular-level open sandwiches.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Sobolev

/-! ### Shared directional test-function integral helpers -/

private lemma setIntegral_mul_fderiv_eq_integral_lineDeriv_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} {Ω : Opens E} (f : E → ℝ) (φ : 𝓓(Ω, ℝ)) (v : E) :
    ∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ =
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x v * f x ∂μ := by
  have hpt : ∀ x : E, f x * fderiv ℝ (φ : E → ℝ) x v =
      lineDeriv ℝ (φ : E → ℝ) x v * f x := fun x ↦ by
    rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, mul_comm]
  simp_rw [hpt, ← smul_eq_mul (α := ℝ)]
  exact setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ v

private lemma bddAbove_range_abs_testFunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    BddAbove (Set.range fun x : E ↦ |φ x|) :=
  let ⟨B, hB⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  ⟨B, by rintro _ ⟨x, rfl⟩; simpa [Real.norm_eq_abs] using hB x⟩

private lemma abs_le_iSup_abs_testFunction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (x : E) :
    |φ x| ≤ ⨆ y : E, |φ y| := le_ciSup (bddAbove_range_abs_testFunction φ) x

private lemma iSup_abs_testFunction_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    0 ≤ ⨆ y : E, |φ y| := (abs_nonneg (φ 0)).trans (abs_le_iSup_abs_testFunction φ 0)

/-! ### Section 1: Brezis Characterization of `W^{1,p}(Ω)` for `1 < p < ∞` -/

section BrezisW1p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]

/-- **Hölder integration-by-parts bound for `W^{1,p}(Ω)` functions.** If `u ∈ W^{1,p}(Ω)` agrees
almost everywhere on `Ω` with `f`, then for every direction `v : E` and test function
`φ ∈ 𝓓(Ω, ℝ)`, `|∫_Ω f · ∂_v φ dμ| ≤ ‖⟪∇u, v⟫‖_{L^p(Ω)} ‖φ‖_{L^q(Ω)}`. -/
theorem abs_setIntegral_mul_fderiv_le_of_w1p (u : W1p μ Ω p) {f : E → ℝ}
    (hf : (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] f) (v : E) (φ : 𝓓(Ω, ℝ)) :
    |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ| ≤
      (eLpNorm (fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ) p (μ.restrict Ω)).toReal *
        (eLpNorm (φ : E → ℝ) q (μ.restrict Ω)).toReal := by
  have hibp := (((W1p.hasWeakFDerivOn u).congr_ae hf).hasWeakLineDerivOn
    v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hrew : ∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ =
      -(∫ x in (Ω : Set E), ⟪W1p.gradient u x, v⟫_ℝ * (φ : E → ℝ) x ∂μ) := by
    rw [setIntegral_mul_fderiv_eq_integral_lineDeriv_mul]
    simp_rw [← smul_eq_mul (α := ℝ)]
    rw [hibp, ← setIntegral_smul_eq_integral_smul φ]
    congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [smul_eq_mul, mul_comm])
  have hgv_mem : MemLp (fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ) p (μ.restrict Ω) :=
    (Lp.memLp (W1p.gradient u)).inner_const v
  have hφ_mem : MemLp (φ : E → ℝ) q (μ.restrict Ω) := memLp_testFunction (mu := μ) q φ
  have hen : ‖∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ‖ₑ ≤
      eLpNorm (fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ) p (μ.restrict Ω) *
        eLpNorm (φ : E → ℝ) q (μ.restrict Ω) := by
    rw [hrew, eNorm_neg]; exact enorm_integral_mul_le (μ := μ.restrict Ω) (p := p) (q := q)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hgv_mem.eLpNorm_ne_top hφ_mem.eLpNorm_ne_top) hen
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hreal

/-- **Gradient-norm integration-by-parts bound for `W^{1,p}(Ω)` functions.** If `u ∈ W^{1,p}(Ω)`
agrees almost everywhere on `Ω` with `f`, then for every direction `v : E` and test function
`φ ∈ 𝓓(Ω, ℝ)`, `|∫_Ω f · ∂_v φ dμ| ≤ ‖v‖ ‖∇u‖_{L^p(Ω)} ‖φ‖_{L^q(Ω)}`. -/
theorem abs_setIntegral_mul_fderiv_le_norm_gradient_of_w1p (u : W1p μ Ω p) {f : E → ℝ}
    (hf : (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] f) (v : E) (φ : 𝓓(Ω, ℝ)) :
    |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ| ≤
      ‖v‖ * ‖W1p.gradient u‖ * (eLpNorm (φ : E → ℝ) q (μ.restrict Ω)).toReal := by
  refine (abs_setIntegral_mul_fderiv_le_of_w1p (p := p) (q := q) u hf v φ).trans ?_
  gcongr
  have hle : eLpNorm (fun x ↦ ⟪W1p.gradient u x, v⟫_ℝ) p (μ.restrict Ω) ≤
      ENNReal.ofReal ‖v‖ * eLpNorm (W1p.gradient u : E → E) p (μ.restrict Ω) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Lp.memLp (W1p.gradient u)).inner_const v).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm _ _) p
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (W1p.gradient u))) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg v), ← Lp.norm_def] at hreal

/-- **Quantitative Brezis characterization of `W^{1,p}(Ω)` for `1 < p < ∞`.** If `f ∈ L^p(Ω)`
satisfies the uniform `L^q(Ω)` directional integration-by-parts bound with constant `C ≥ 0` along
an orthonormal basis `e : OrthonormalBasis ι ℝ E`, then there exists `u ∈ W^{1,p}(Ω)` agreeing
almost everywhere on `Ω` with `f`, with coordinate weak-gradient bounds
`‖⟪∇u, e_i⟫‖_{L^p(Ω)} ≤ C` and full weak-gradient bound
`‖∇u‖_{L^p(Ω)} ≤ (Fintype.card ι) * C`. -/
theorem exists_w1p_value_ae_eq_of_forall_abs_setIntegral_fderiv_le
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : MemLp f p (μ.restrict Ω)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (i : ι) (φ : 𝓓(Ω, ℝ)),
      |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x (e i) ∂μ| ≤
        C * (eLpNorm (φ : E → ℝ) q (μ.restrict Ω)).toReal) :
    ∃ u : W1p μ Ω p,
      (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] f ∧
      HasWeakFDerivOn μ Ω f (fun x ↦ innerSL ℝ (W1p.gradient u x)) ∧
      MemLp (W1p.gradient u : E → E) p (μ.restrict Ω) ∧
      (∀ i : ι, eLpNorm (fun x ↦ ⟪W1p.gradient u x, e i⟫_ℝ) p (μ.restrict Ω) ≤ ENNReal.ofReal C) ∧
      eLpNorm (W1p.gradient u : E → E) p (μ.restrict Ω) ≤
        ENNReal.ofReal ((Fintype.card ι : ℝ) * C) := by
  classical
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  have hf_loc : LocallyIntegrableOn f Ω μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable Fact.out)
  have hcoord : ∀ i : ι, ∃ g : Lp ℝ p (μ.restrict Ω), ‖g‖ ≤ C ∧
      HasWeakLineDerivOn μ Ω f g (e i) := fun i ↦ by
    refine exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le_eLpNorm
      (p := p) (q := q) hq hq_top hf_loc (e i) hC fun φ ↦ ?_
    rw [← setIntegral_mul_fderiv_eq_integral_lineDeriv_mul,
      ← eLpNorm_restrict_eq_of_support_subset φ.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.tsupport_subset)]
    exact hbound i φ
  choose g hg_norm hg_weak using hcoord
  let G : E → E := fun x ↦ ∑ i : ι, (g i : E → ℝ) x • e i
  have hG_inner : ∀ (i : ι) (x : E), ⟪G x, e i⟫_ℝ = (g i : E → ℝ) x := fun i x ↦ by
    simp [G, sum_inner, real_inner_smul_left, e.inner_eq_ite]
  have hG_weak : HasWeakFDerivOn μ Ω f (fun x ↦ innerSL ℝ (G x)) :=
    e.toBasis.hasWeakFDerivOn_of_forall hf_loc fun i ↦ by
      have hfun : (fun x ↦ innerSL ℝ (G x) (e.toBasis i)) = (g i : E → ℝ) := funext fun x ↦ by
        rw [OrthonormalBasis.coe_toBasis, innerSL_apply_apply, hG_inner]
      rw [hfun]; simpa only [OrthonormalBasis.coe_toBasis] using hg_weak i
  have hG_eLpNorm : eLpNorm G p (μ.restrict Ω) ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * C) := by
    rw [show G = ∑ i : ι, fun x ↦ (g i : E → ℝ) x • e i by funext x; simp [G, Finset.sum_apply]]
    calc eLpNorm (∑ i : ι, fun x ↦ (g i : E → ℝ) x • e i) p (μ.restrict Ω)
        ≤ ∑ i : ι, eLpNorm (fun x ↦ (g i : E → ℝ) x • e i) p (μ.restrict Ω) :=
          eLpNorm_sum_le Fact.out
      _ ≤ ∑ _i : ι, ENNReal.ofReal C := Finset.sum_le_sum fun i _ ↦ by
          rw [eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable (g i)).smul_const (e i))
              (Lp.aestronglyMeasurable (g i))
              (ae_of_all _ fun x ↦ by rw [norm_smul, e.orthonormal.1 i, mul_one]),
            ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hg_norm i)
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * C) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hG_mem : MemLp G p (μ.restrict Ω) := memLp_iff.2 (hG_eLpNorm.trans_lt ENNReal.ofReal_lt_top)
  let u : W1p μ Ω p := W1p.mk (hf.toLp f) (hG_mem.toLp G) <|
    (hG_weak.congr_ae hf.coeFn_toLp.symm).congr_ae_deriv
      (hG_mem.coeFn_toLp.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hu_val : (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] f := by
    rw [W1p.value_mk]; exact hf.coeFn_toLp
  have hu_grad : (W1p.gradient u : E → E) =ᵐ[μ.restrict Ω] G := by
    rw [W1p.gradient_mk]; exact hG_mem.coeFn_toLp
  refine ⟨u, hu_val, (W1p.hasWeakFDerivOn u).congr_ae hu_val, Lp.memLp (W1p.gradient u),
    fun i ↦ ?_, by rwa [eLpNorm_congr_ae hu_grad]⟩
  have hae : (fun x ↦ ⟪W1p.gradient u x, e i⟫_ℝ) =ᵐ[μ.restrict Ω] (g i : E → ℝ) :=
    hu_grad.mono fun x hx ↦ by dsimp only; rw [hx, hG_inner]
  rw [eLpNorm_congr_ae hae, ← MeasureTheory.Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hg_norm i)

/-- **Brezis characterization of `W^{1,p}(Ω)` for `1 < p < ∞`.** For an `L^p(Ω)` function `f` and
an orthonormal basis `e : OrthonormalBasis ι ℝ E`, the following are equivalent:
1. `f` agrees almost everywhere on `Ω` with `W1p.value u` for some `u ∈ W^{1,p}(Ω)`.
2. There exists `C ≥ 0` bounding `|∫_Ω f · ∂_{e_i} φ dμ| ≤ C ‖φ‖_{L^q(Ω)}` for all `i : ι` and
   `φ ∈ 𝓓(Ω, ℝ)`.
3. For every direction `v : E`, there exists `C ≥ 0` bounding
   `|∫_Ω f · ∂_v φ dμ| ≤ C ‖φ‖_{L^q(Ω)}` for all `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem tfae_exists_w1p_value_ae_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : MemLp f p (μ.restrict Ω)) :
    List.TFAE [
      ∃ u : W1p μ Ω p, (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] f,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (φ : 𝓓(Ω, ℝ)),
        |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x (e i) ∂μ| ≤
          C * (eLpNorm (φ : E → ℝ) q (μ.restrict Ω)).toReal,
      ∀ v : E, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ),
        |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ| ≤
          C * (eLpNorm (φ : E → ℝ) q (μ.restrict Ω)).toReal
    ] := by
  tfae_have 1 → 3 := fun ⟨u, hu⟩ v ↦ ⟨‖v‖ * ‖W1p.gradient u‖, by positivity,
    abs_setIntegral_mul_fderiv_le_norm_gradient_of_w1p (p := p) (q := q) u hu v⟩
  tfae_have 3 → 2 := fun h3 ↦ by
    choose C hC_nonneg hC_bound using fun i : ι ↦ h3 (e i)
    refine ⟨∑ i : ι, C i, Finset.sum_nonneg fun i _ ↦ hC_nonneg i, fun i φ ↦
      (hC_bound i φ).trans <| mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hC_nonneg j) (Finset.mem_univ i)) ENNReal.toReal_nonneg⟩
  tfae_have 2 → 1 := fun ⟨C, hC, hbound⟩ ↦
    let ⟨u, hu, _, _, _, _⟩ := exists_w1p_value_ae_eq_of_forall_abs_setIntegral_fderiv_le
      (p := p) (q := q) hp hp_top e hf hC hbound
    ⟨u, hu⟩
  tfae_finish

/-- Equivalence between `W^{1,p}(Ω)` membership and uniform `L^q(Ω)` directional test bounds along
an orthonormal basis for `1 < p < ∞`. -/
theorem exists_w1p_value_ae_eq_iff_basis_bound
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : MemLp f p (μ.restrict Ω)) :
    (∃ u : W1p μ Ω p, (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] f) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (φ : 𝓓(Ω, ℝ)),
        |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x (e i) ∂μ| ≤
          C * (eLpNorm (φ : E → ℝ) q (μ.restrict Ω)).toReal :=
  (tfae_exists_w1p_value_ae_eq (p := p) (q := q) hp hp_top e hf).out 1 2

/-- Equivalence between `W^{1,p}(Ω)` membership and per-direction `L^q(Ω)` test bounds for
`1 < p < ∞`. -/
theorem exists_w1p_value_ae_eq_iff_forall_direction_bound
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    {f : E → ℝ} (hf : MemLp f p (μ.restrict Ω)) :
    (∃ u : W1p μ Ω p, (W1p.value u : E → ℝ) =ᵐ[μ.restrict Ω] f) ↔
      ∀ v : E, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ),
        |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ| ≤
          C * (eLpNorm (φ : E → ℝ) q (μ.restrict Ω)).toReal :=
  (tfae_exists_w1p_value_ae_eq (p := p) (q := q) hp hp_top (stdOrthonormalBasis ℝ E) hf).out 1 3

end BrezisW1p

/-! ### Section 2: Brezis Coordinate Characterization of `BV(Ω)` at `p = 1` -/

section BrezisBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}

/-- **Brezis coordinate total-variation bound at `p = 1`.** If `f` is locally integrable on `Ω` and
satisfies `|∫_Ω f · ∂_{e_i} φ dμ| ≤ C · sup_x |φ(x)|` along an orthonormal basis `e`, then its
total variation satisfies `totalVariationOn μ Ω f ≤ ENNReal.ofReal ((Fintype.card ι) * C)`. -/
theorem totalVariationOn_le_of_forall_abs_setIntegral_fderiv_le [OpensMeasurableSpace E]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : LocallyIntegrableOn f Ω μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (i : ι) (φ : 𝓓(Ω, ℝ)),
      |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x (e i) ∂μ| ≤ C * (⨆ x : E, |φ x|)) :
    totalVariationOn μ Ω f ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * C) := by
  refine totalVariationOn_le_iff.mpr fun Φ hΦ ↦ ?_
  let φ : ι → 𝓓(Ω, ℝ) := fun i ↦ TestFunction.postcompCLM (innerSL ℝ (e i)) Φ
  have hφ_apply (i : ι) (x : E) : (φ i : E → ℝ) x = ⟪e i, Φ x⟫_ℝ := by simp [φ]
  have hφ_le_one (i : ι) : (⨆ x : E, |(φ i : E → ℝ) x|) ≤ 1 := ciSup_le fun x ↦ by
    rw [hφ_apply]
    calc |⟪e i, Φ x⟫_ℝ| ≤ ‖e i‖ * ‖Φ x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := by rw [e.orthonormal.1 i]; gcongr; exact hΦ x
      _ = 1 := one_mul 1
  have hdiv (x : E) : TestFunction.divergenceCLM Φ x =
      ∑ i : ι, lineDeriv ℝ (φ i : E → ℝ) x (e i) := by
    rw [TestFunction.divergenceCLM_apply_eq_sum e.toBasis Φ x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (fun y ↦ e.toBasis.repr (Φ y) i) = (φ i : E → ℝ) := funext fun y ↦ by
      rw [hφ_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm]
    rw [hcoord, OrthonormalBasis.coe_toBasis]
  have hint : ∫ x, TestFunction.divergenceCLM Φ x * f x ∂μ =
      ∑ i : ι, ∫ x in (Ω : Set E), f x * fderiv ℝ (φ i : E → ℝ) x (e i) ∂μ := by
    rw [show (fun x ↦ TestFunction.divergenceCLM Φ x * f x) =
        fun x ↦ ∑ i : ι, lineDeriv ℝ (φ i : E → ℝ) x (e i) * f x by
        funext x; rw [hdiv x, Finset.sum_mul],
      integral_finsetSum Finset.univ fun i _ ↦ by
        simpa only [smul_eq_mul] using
          integrable_lineDeriv_smul_of_locallyIntegrableOn hf (φ i) (e i)]
    exact Finset.sum_congr rfl fun i _ ↦
      (setIntegral_mul_fderiv_eq_integral_lineDeriv_mul f (φ i) (e i)).symm
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ x, TestFunction.divergenceCLM Φ x * f x ∂μ
      ≤ |∫ x, TestFunction.divergenceCLM Φ x * f x ∂μ| := le_abs_self _
    _ ≤ ∑ i : ι, |∫ x in (Ω : Set E), f x * fderiv ℝ (φ i : E → ℝ) x (e i) ∂μ| := by
        rw [hint]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, C * (⨆ x : E, |(φ i : E → ℝ) x|) :=
        Finset.sum_le_sum fun i _ ↦ hbound i (φ i)
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right hC (hφ_le_one i)
    _ = (Fintype.card ι : ℝ) * C := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Brezis coordinate criterion for `MemBV μ Ω f`.** An integrable function on `Ω` satisfying
uniform `L^∞` directional integration-by-parts bounds along an orthonormal basis lies in `BV(Ω)`
with quantitative total variation bound `|Df|(Ω) ≤ (Fintype.card ι) * C`. -/
theorem memBV_of_forall_abs_setIntegral_fderiv_le [OpensMeasurableSpace E]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : IntegrableOn f Ω μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (i : ι) (φ : 𝓓(Ω, ℝ)),
      |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x (e i) ∂μ| ≤ C * (⨆ x : E, |φ x|)) :
    MemBV μ Ω f ∧ totalVariationOn μ Ω f ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * C) := by
  have htv := totalVariationOn_le_of_forall_abs_setIntegral_fderiv_le e hf.locallyIntegrableOn
    hC hbound
  exact ⟨memBV_iff.mpr ⟨hf, htv.trans_lt ENNReal.ofReal_lt_top⟩, htv⟩

/-- **Converse directional integration-by-parts bound by total variation.** For every direction `v`
with `‖v‖ ≤ 1` and every scalar test function `φ ∈ 𝓓(Ω, ℝ)`,
`ENNReal.ofReal |∫_Ω f · ∂_v φ dμ| ≤ totalVariationOn μ Ω f * ENNReal.ofReal (⨆ x, |φ x|)`. -/
theorem ofReal_abs_setIntegral_fderiv_le_totalVariationOn_mul
    (f : E → ℝ) {v : E} (hv : ‖v‖ ≤ 1) (φ : 𝓓(Ω, ℝ)) :
    ENNReal.ofReal |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ| ≤
      totalVariationOn μ Ω f * ENNReal.ofReal (⨆ x : E, |φ x|) := by
  let Φ : 𝓓(Ω, E) := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) φ
  have hΦ_bound : ∀ x : E, ‖Φ x‖ ≤ ⨆ y : E, |φ y| := fun x ↦ by
    rw [show Φ x = φ x • v by simp [Φ], norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (abs_le_iSup_abs_testFunction φ x)
  have hdiv : ∀ x : E, TestFunction.divergenceCLM Φ x = lineDeriv ℝ (φ : E → ℝ) x v := fun x ↦ by
    rw [TestFunction.divergenceCLM_postcompCLM_toSpanSingleton,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top]
  rw [setIntegral_mul_fderiv_eq_integral_lineDeriv_mul, mul_comm]
  simp_rw [← hdiv]
  exact ofReal_abs_integral_le_ofReal_mul_totalVariationOn Φ hΦ_bound

/-- **Real-valued converse bound for `MemBV μ Ω f`.** If `f ∈ BV(Ω)`, then for every `v` with
`‖v‖ ≤ 1` and every `φ ∈ 𝓓(Ω, ℝ)`,
`|∫_Ω f · ∂_v φ dμ| ≤ (totalVariationOn μ Ω f).toReal * (⨆ x, |φ x|)`. -/
theorem abs_setIntegral_fderiv_le_of_memBV {f : E → ℝ} (hf : MemBV μ Ω f)
    {v : E} (hv : ‖v‖ ≤ 1) (φ : 𝓓(Ω, ℝ)) :
    |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ| ≤
      (totalVariationOn μ Ω f).toReal * (⨆ x : E, |φ x|) := by
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.totalVariationOn_lt_top.ne ENNReal.ofReal_ne_top)
    (ofReal_abs_setIntegral_fderiv_le_totalVariationOn_mul (μ := μ) (Ω := Ω) f hv φ)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (iSup_abs_testFunction_nonneg φ)] at hreal

/-- **Brezis TFAE characterization of `BV(Ω)`.** For an integrable function `f` on `Ω` and an
orthonormal basis `e : OrthonormalBasis ι ℝ E`, membership in `BV(Ω)` is equivalent to uniform
`L^∞` directional test bounds along `e`, and to per-direction `L^∞` test bounds for all `v : E`. -/
theorem tfae_memBV [OpensMeasurableSpace E] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {f : E → ℝ} (hf : IntegrableOn f Ω μ) :
    List.TFAE [
      MemBV μ Ω f,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (φ : 𝓓(Ω, ℝ)),
        |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x (e i) ∂μ| ≤ C * (⨆ x : E, |φ x|),
      ∀ v : E, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ),
        |∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ| ≤ C * (⨆ x : E, |φ x|)
    ] := by
  tfae_have 1 → 3 := fun hbv v ↦ by
    by_cases hv0 : v = 0
    · exact ⟨0, le_rfl, fun φ ↦ by simp [hv0]⟩
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      refine ⟨‖v‖ * (totalVariationOn μ Ω f).toReal,
        mul_nonneg hvpos.le ENNReal.toReal_nonneg, fun φ ↦ ?_⟩
      have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have hscale : ∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x v ∂μ =
          ‖v‖ * ∫ x in (Ω : Set E), f x * fderiv ℝ (φ : E → ℝ) x (‖v‖⁻¹ • v) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [map_smul, smul_eq_mul]; field_simp [hvpos.ne']
      rw [hscale, abs_mul, abs_of_pos hvpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_setIntegral_fderiv_le_of_memBV hbv hunit φ) hvpos.le
  tfae_have 3 → 2 := fun h3 ↦ by
    choose C hC_nonneg hC_bound using fun i : ι ↦ h3 (e i)
    refine ⟨∑ i : ι, C i, Finset.sum_nonneg fun i _ ↦ hC_nonneg i, fun i φ ↦
      (hC_bound i φ).trans <| mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ ↦ hC_nonneg j) (Finset.mem_univ i))
        (iSup_abs_testFunction_nonneg φ)⟩
  tfae_have 2 → 1 := fun ⟨C, hC, hbound⟩ ↦
    (memBV_of_forall_abs_setIntegral_fderiv_le e hf hC hbound).1
  tfae_finish

/-- **Sharpness at `p = 1`: `BV((-1, 1)) ⊄ W^{1,1}((-1, 1))`.** On `Ω = (-1, 1) ⊆ ℝ`, the
Heaviside step function `(Set.Ioi 0).indicator 1` belongs to `BV(Ω)` but does not agree almost
everywhere on `Ω` with `W1p.value u` for any `u ∈ W^{1,1}(Ω)`. -/
theorem memBV_indicator_Ioi_zero_and_not_exists_w1p_one :
    MemBV volume (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) ((Set.Ioi (0 : ℝ)).indicator 1) ∧
      ¬ ∃ u : W1p volume (⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) 1,
        (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
          (Set.Ioi (0 : ℝ)).indicator 1 := by
  let Ω₁ : Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  have hae_ind : (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (Ω₁ : Set ℝ)]
      (Set.Ioo (0 : ℝ) 1).indicator 1 := by
    filter_upwards [ae_restrict_mem Ω₁.isOpen.measurableSet] with x hx
    by_cases hx0 : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx0),
        indicator_of_mem (show x ∈ Ioo (0 : ℝ) 1 from ⟨hx0, hx.2⟩)]
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx0),
        indicator_of_notMem (show x ∉ Ioo (0 : ℝ) 1 from fun h ↦ hx0 h.1)]
  refine ⟨memBV_iff.mpr ⟨(integrableOn_const (by simp : volume (Ioo (-1 : ℝ) 1) ≠ ⊤)).indicator
      measurableSet_Ioi, ?_⟩, ?_⟩
  · rw [totalVariationOn_congr_ae hae_ind]
    calc totalVariationOn volume Ω₁ ((Ioo (0 : ℝ) 1).indicator 1)
        ≤ totalVariationOn volume ⊤ ((Ioo (0 : ℝ) 1).indicator 1) := totalVariationOn_mono le_top
      _ = perimeter volume ⊤ (Ioo (0 : ℝ) 1) := perimeter_def.symm
      _ = 2 := TauCeti.Real.perimeter_Ioo zero_lt_one
      _ < ⊤ := by norm_num
  · rintro ⟨u, hu⟩
    have : IsFiniteMeasure (volume.restrict (Ω₁ : Set ℝ)) := ⟨by simp [Ω₁]⟩
    obtain ⟨w, hw_cont, hw_ae⟩ :=
      (show HasWeakLineDerivOn volume Ω₁ (W1p.value u) (W1p.gradient u) 1 by
        simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)).exists_continuousOn_ae_eq
        ((Lp.memLp (W1p.gradient u)).integrable le_rfl)
    have hwf := hw_ae.symm.trans hu
    have hleft_ae : w =ᵐ[volume.restrict (Icc (-1 : ℝ) 0)] fun _ ↦ (0 : ℝ) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right zero_le_one) hwf,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, indicator_of_notMem (not_lt.mpr hxI.2.le)]
    have hright_ae : w =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num)) hwf,
        ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, indicator_of_mem hxI.1, Pi.one_apply]
    have h0 := Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hleft_ae
      (hw_cont.mono (Icc_subset_Icc_right zero_le_one)) continuousOn_const ⟨by norm_num, le_rfl⟩
    have h1 := Measure.eqOn_Icc_of_ae_eq volume (by norm_num) hright_ae
      (hw_cont.mono (Icc_subset_Icc_left (by norm_num))) continuousOn_const ⟨le_rfl, zero_le_one⟩
    linarith

end BrezisBV

/-! ### Section 3: Scale-Invariant Ball `(q, p)`-Sobolev Inequalities -/

section BallSobolevScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma eLpNorm_smul_restrict_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ₀ : Measure α} {s : Set α} {c : ℝ≥0} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) (f : α → F) :
    eLpNorm f (ENNReal.ofReal r) (((c : ℝ≥0∞) • μ₀).restrict s) =
      ENNReal.ofReal ((c : ℝ) ^ (1 / r)) * eLpNorm f (ENNReal.ofReal r) (μ₀.restrict s) := by
  rw [Measure.restrict_smul, eLpNorm_smul_measure_of_ne_zero (ENNReal.coe_ne_zero.mpr hc),
    smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, ← one_div,
    ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc))]

private lemma memLp_of_smul_restrict {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ₀ : Measure α} {s : Set α} {c : ℝ≥0} (hc : c ≠ 0) {r : ℝ} (hr : 0 < r) {f : α → F}
    (hf : MemLp f (ENNReal.ofReal r) (((c : ℝ≥0∞) • μ₀).restrict s)) :
    MemLp f (ENNReal.ofReal r) (μ₀.restrict s) :=
  memLp_iff.2 (lt_top_iff_ne_top.2 fun htop ↦ by
    have h := eLpNorm_smul_restrict_eq (μ₀ := μ₀) (s := s) hc hr f
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)) _)).ne'] at h
    exact hf.eLpNorm_ne_top h)

private lemma toReal_eq_rpow_neg_mul_of_eLpNorm_eq {α β F G : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ₁ : Measure α} {μ₂ : Measure β} {c : ℝ≥0} (hc : 0 < c) {r : ℝ} {f : α → F} {g : β → G}
    (h : eLpNorm f (ENNReal.ofReal r) μ₁ =
      ENNReal.ofReal ((c : ℝ) ^ (1 / r)) * eLpNorm g (ENNReal.ofReal r) μ₂) :
    (eLpNorm g (ENNReal.ofReal r) μ₂).toReal =
      (c : ℝ) ^ (-(1 / r)) * (eLpNorm f (ENNReal.ofReal r) μ₁).toReal := by
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg c) _)] at h2
  rw [h2, ← mul_assoc, ← Real.rpow_add (NNReal.coe_pos.mpr hc), neg_add_cancel, Real.rpow_zero,
    one_mul]

private lemma rpow_add_le_two_rpow_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  calc (a + b) ^ q ≤ (2 * max a b) ^ q :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hq.le
    _ = 2 ^ q * (max a b) ^ q := Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
        gcongr; rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb q]

private lemma hasWeakFDerivOn_of_smul_measure {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] {ν : Measure F} {Ω : Opens F}
    {c : ℝ≥0} (hc : c ≠ 0) {u : F → ℝ} {U : F → F →L[ℝ] ℝ}
    (h : HasWeakFDerivOn ((c : ℝ≥0∞) • ν) Ω u U) :
    HasWeakFDerivOn ν Ω u U := hasWeakFDerivOn_iff.2 fun v ↦ by
  have hv := h.hasWeakLineDerivOn v
  have hloc : ∀ {w : F → ℝ}, LocallyIntegrableOn w Ω ((c : ℝ≥0∞) • ν) →
      LocallyIntegrableOn w Ω ν := fun hw x hx ↦ by
    obtain ⟨s, hs, hint⟩ := hw x hx; rw [IntegrableOn, Measure.restrict_smul] at hint
    exact ⟨s, hs, (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top).mp hint⟩
  refine hasWeakLineDerivOn_iff_testFunction.2
    ⟨inferInstance, hloc hv.locallyIntegrableOn, hloc hv.locallyIntegrableOn_deriv, fun φ ↦ ?_⟩
  have hibp := hv.integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal, ← smul_neg] at hibp
  exact smul_right_injective ℝ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)).ne' hibp

private lemma exists_unitBall_sobolev_eLpNorm_split
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : 1 / p - 1 / q ≤ 1 / (Module.finrank ℝ (WithLp 2 (ℝ × F)) : ℝ)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ C₀ : ℝ≥0, ∀ w : W1p volume
        ⟨Metric.ball (0 : WithLp 2 (ℝ × F)) 1, Metric.isOpen_ball⟩ (ENNReal.ofReal p),
      eLpNorm (W1p.value w) (ENNReal.ofReal q)
        (volume.restrict (Metric.ball (0 : WithLp 2 (ℝ × F)) 1)) ≤ C₀ * ‖w‖ₑ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  let S := WithLp 2 (ℝ × F)
  let B : Opens S := ⟨Metric.ball (0 : S) 1, Metric.isOpen_ball⟩
  have hLip : (B : Set S).IsLipschitzDomainWith (1 : ℝ≥0) :=
    isLipschitzDomainWith_ball (0 : S) zero_lt_one zero_lt_one
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hN_pos : (0 : ℝ) < Module.finrank ℝ S := Nat.cast_pos.2 Module.finrank_pos
  have hinv : ∀ {x : ℝ}, 0 < x → (ENNReal.ofReal x)⁻¹ = ENNReal.ofReal (1 / x) := fun hx ↦ by
    rw [one_div, ENNReal.ofReal_inv_of_pos hx]
  have hN_inv : (Module.finrank ℝ S : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (Module.finrank ℝ S : ℝ)) := by
    rw [← ENNReal.ofReal_natCast, hinv hN_pos]
  rcases lt_or_eq_of_le hexp with hlt | heq
  · refine W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
      (Ω := B) (p := ENNReal.ofReal p) (s := ENNReal.ofReal q)
      ENNReal.ofReal_ne_top ?_ hLip Metric.isBounded_ball
    rw [hinv hp_pos, hinv hq_pos, hN_inv, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  · refine W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
      (Ω := B) (p := ENNReal.ofReal p) (pstar := ENNReal.ofReal q) (q := ENNReal.ofReal q)
      ENNReal.ofReal_ne_top ?_ hLip Metric.isBounded_ball le_rfl
    rw [hinv hp_pos, hinv hq_pos, hN_inv, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; linarith

private lemma exists_unitBall_sobolev_real
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : 1 / p - 1 / q ≤ 1 / (Module.finrank ℝ E : ℝ)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ C : ℝ, 0 < C ∧ ∀ v : W1p μ ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩ (ENNReal.ofReal p),
      MemLp (W1p.value v) (ENNReal.ofReal q) (μ.restrict (Metric.ball (0 : E) 1)) ∧
        (eLpNorm (W1p.value v) (ENNReal.ofReal q) (μ.restrict (Metric.ball (0 : E) 1))).toReal ≤
          C * (‖W1p.value v‖ + ‖W1p.gradient v‖) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  let N := Module.finrank ℝ E; let E' := EuclideanSpace ℝ (Fin (N - 1))
  let S := WithLp 2 (ℝ × E')
  have hfin : Module.finrank ℝ S = N := by
    have : 1 ≤ N := Nat.succ_le_of_lt Module.finrank_pos
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E')).finrank_eq, Module.finrank_prod,
      Module.finrank_self, finrank_euclideanSpace_fin]; omega
  let e : S ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ S).repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin)).trans
      (stdOrthonormalBasis ℝ E).repr.symm)
  obtain ⟨C₀, hC₀⟩ := exists_unitBall_sobolev_eLpNorm_split (F := E') hp hq (by rwa [hfin])
  have : (μ.map e.symm).IsAddHaarMeasure := e.symm.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  let c : ℝ≥0 := Measure.addHaarScalarFactor (μ.map e.symm) volume
  have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map e.symm) volume
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hμS_eq : μ.map e.symm = (c : ℝ≥0∞) • (volume : Measure S) :=
    Measure.isAddLeftInvariant_eq_smul (μ.map e.symm) volume
  let ν : Measure S := (c : ℝ≥0∞) • volume
  have : ν.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul volume (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top
  have hmp : MeasurePreserving e ν μ := ⟨e.continuous.measurable, by
    change ((c : ℝ≥0∞) • (volume : Measure S)).map e = μ
    rw [← hμS_eq, Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
      show (e ∘ e.symm : E → E) = id from funext e.apply_symm_apply, Measure.map_id]⟩
  let B_S : Opens S := ⟨Metric.ball (0 : S) 1, Metric.isOpen_ball⟩
  let B₁ : Opens E := ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩
  have hpre : (B_S : Set S) = e ⁻¹' (B₁ : Set E) := by ext z; simp [B_S, B₁, dist_eq_norm]
  have hmp_res : MeasurePreserving e (ν.restrict (B_S : Set S)) (μ.restrict (B₁ : Set E)) :=
    hpre ▸ hmp.restrict_preimage measurableSet_ball
  have he_lip : LocallyLipschitzOn (B_S : Set S) e :=
    e.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have he_fderiv : ∀ x : S, fderiv ℝ (⇑e) x = (e : S →L[ℝ] E) := fun _ ↦
    (e : S →L[ℝ] E).hasFDerivAt.fderiv
  have he_fd : ∀ x ∈ (B_S : Set S), ‖fderiv ℝ e x‖ ≤ 1 := fun x _ ↦ by
    rw [he_fderiv x]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let C : ℝ := max 1 ((C₀ : ℝ) * (c : ℝ) ^ (1 / q - 1 / p))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v ↦ ?_⟩
  let w₁ : W1p ν B_S (ENNReal.ofReal p) :=
    W1p.compMeasurePreservingL (M := 1) hmp hpre he_lip he_fd v
  have hw₁_val : W1p.value w₁ =ᵐ[ν.restrict B_S] fun z ↦ W1p.value v (e z) :=
    W1p.value_compMeasurePreservingL_ae _ _ _ _ v
  have hw₁_grad : W1p.gradient w₁ =ᵐ[ν.restrict B_S] fun z ↦ e.symm (W1p.gradient v (e z)) := by
    filter_upwards [W1p.gradient_compMeasurePreservingL_ae (M := 1) hmp hpre he_lip he_fd v]
      with z hz
    rw [hz, he_fderiv z]
    exact congrArg (· (W1p.gradient v (e z))) (LinearIsometryEquiv.adjoint_eq_symm e)
  have hv_mem := memLp_of_smul_restrict hc_ne hp_pos (Lp.memLp (W1p.value w₁))
  have hg_mem := memLp_of_smul_restrict hc_ne hp_pos (Lp.memLp (W1p.gradient w₁))
  let w : W1p volume B_S (ENNReal.ofReal p) := W1p.mk (hv_mem.toLp _) (hg_mem.toLp _) <|
    ((hasWeakFDerivOn_of_smul_measure hc_ne (W1p.hasWeakFDerivOn w₁)).congr_ae
      hv_mem.coeFn_toLp.symm).congr_ae_deriv
      (hg_mem.coeFn_toLp.symm.mono fun _ hz ↦ by dsimp only; rw [hz])
  have hw_est : eLpNorm (W1p.value w) (ENNReal.ofReal q) (volume.restrict (B_S : Set S)) ≤
      C₀ * ‖w‖ₑ := hC₀ w
  have heLp_val : ∀ {r : ℝ}, 0 < r →
      eLpNorm (W1p.value v) (ENNReal.ofReal r) (μ.restrict (B₁ : Set E)) =
        ENNReal.ofReal ((c : ℝ) ^ (1 / r)) *
          eLpNorm (W1p.value w) (ENNReal.ofReal r) (volume.restrict (B_S : Set S)) :=
    fun {r} hr ↦ by
      rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.value v)) hmp_res]
      change eLpNorm (fun z ↦ W1p.value v (e z)) _ _ = _
      rw [eLpNorm_congr_ae hw₁_val.symm, eLpNorm_smul_restrict_eq hc_ne hr, W1p.value_mk,
        eLpNorm_congr_ae hv_mem.coeFn_toLp.symm]
  have heLp_grad : eLpNorm (W1p.gradient v) (ENNReal.ofReal p) (μ.restrict (B₁ : Set E)) =
      ENNReal.ofReal ((c : ℝ) ^ (1 / p)) *
        eLpNorm (W1p.gradient w) (ENNReal.ofReal p) (volume.restrict (B_S : Set S)) := by
    have hgm := (Lp.aestronglyMeasurable (W1p.gradient v)).comp_measurePreserving hmp_res
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.gradient v)) hmp_res,
      ← eLpNorm_congr_norm_ae (e.symm.continuous.comp_aestronglyMeasurable hgm) hgm
        (ae_of_all _ fun z ↦ e.symm.norm_map _)]
    change eLpNorm (fun z ↦ e.symm (W1p.gradient v (e z))) _ _ = _
    rw [eLpNorm_congr_ae hw₁_grad.symm, eLpNorm_smul_restrict_eq hc_ne hp_pos, W1p.gradient_mk,
      eLpNorm_congr_ae hg_mem.coeFn_toLp.symm]
  have hval_p : ‖W1p.value w‖ = (c : ℝ) ^ (-(1 / p)) * ‖W1p.value v‖ := by
    simpa only [Lp.norm_def] using toReal_eq_rpow_neg_mul_of_eLpNorm_eq hc_pos (heLp_val hp_pos)
  have hgrad_p : ‖W1p.gradient w‖ = (c : ℝ) ^ (-(1 / p)) * ‖W1p.gradient v‖ := by
    simpa only [Lp.norm_def] using toReal_eq_rpow_neg_mul_of_eLpNorm_eq hc_pos heLp_grad
  refine ⟨memLp_iff.2 (by
      change eLpNorm (W1p.value v) (ENNReal.ofReal q) (μ.restrict (B₁ : Set E)) < ⊤
      rw [heLp_val hq_pos]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hw_est.trans_lt (by finiteness))), ?_⟩
  have hw_real :
      (eLpNorm (W1p.value w) (ENNReal.ofReal q) (volume.restrict (B_S : Set S))).toReal ≤
        (C₀ : ℝ) * ‖w‖ := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (by finiteness) hw_est
  have hnorm_w : ‖w‖ ≤ (c : ℝ) ^ (-(1 / p)) * (‖W1p.value v‖ + ‖W1p.gradient v‖) :=
    (W1p.norm_le_norm_value_add_norm_gradient w).trans_eq (by rw [hval_p, hgrad_p, ← mul_add])
  change (eLpNorm (W1p.value v) (ENNReal.ofReal q) (μ.restrict (B₁ : Set E))).toReal ≤ _
  rw [heLp_val hq_pos, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (NNReal.coe_nonneg c) _)]
  calc (c : ℝ) ^ (1 / q) *
        (eLpNorm (W1p.value w) (ENNReal.ofReal q) (volume.restrict (B_S : Set S))).toReal
      ≤ (c : ℝ) ^ (1 / q) * ((C₀ : ℝ) * ((c : ℝ) ^ (-(1 / p)) *
          (‖W1p.value v‖ + ‖W1p.gradient v‖))) := by
        gcongr; exact hw_real.trans (mul_le_mul_of_nonneg_left hnorm_w (NNReal.coe_nonneg C₀))
    _ = ((C₀ : ℝ) * (c : ℝ) ^ (1 / q - 1 / p)) * (‖W1p.value v‖ + ‖W1p.gradient v‖) := by
        rw [Real.rpow_sub (NNReal.coe_pos.mpr hc_pos), Real.rpow_neg (NNReal.coe_nonneg c),
          div_eq_mul_inv]; ring
    _ ≤ C * (‖W1p.value v‖ + ‖W1p.gradient v‖) := by gcongr; exact le_max_right _ _

/-- **Scale-invariant ball `(q, p)`-Sobolev inequality across all admissible finite exponents.**
For any nontrivial finite-dimensional real inner product space `E` of dimension
`N = Module.finrank ℝ E ≥ 1`, any additive Haar measure `μ`, and finite exponents `1 ≤ p`, `1 ≤ q`
satisfying `1 / p - 1 / q ≤ 1 / N`, there exists `C > 0` independent of `x₀ : E` and `r > 0` such
that every `u ∈ W^{1,p}(B(x₀, r))` lies in `L^q(B(x₀, r))` and satisfies the scale-invariant
estimate `(r^(-N) ∫ |u|^q)^(1/q) ≤ C * ((r^(-N) ∫ |u|^p)^(1/p) + (r^(-(N - p)) ∫ ‖∇u‖^p)^(1/p))`. -/
theorem exists_ball_sobolev_scaling_ineq
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : 1 / p - 1 / q ≤ 1 / (Module.finrank ℝ E : ℝ)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∀ u : W1p μ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ (ENNReal.ofReal p),
        MemLp (W1p.value u) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ r)) ∧
          (r ^ (-(Module.finrank ℝ E : ℝ)) *
            ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ q ∂μ) ^ (1 / q) ≤
            C * ((r ^ (-(Module.finrank ℝ E : ℝ)) *
                  ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ p ∂μ) ^ (1 / p) +
              (r ^ (-((Module.finrank ℝ E : ℝ) - p)) *
                  ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ p ∂μ) ^ (1 / p)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  obtain ⟨C, hC_pos, hunit⟩ := exists_unitBall_sobolev_real (μ := μ) hp hq hexp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
  have hqE0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq_pos).ne'
  let N := Module.finrank ℝ E
  refine ⟨C, hC_pos, fun x₀ r hr u ↦ ?_⟩
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  let Φ : E → E := fun z ↦ x₀ + A z
  have hA_clm : (A : E →L[ℝ] E) = r • ContinuousLinearMap.id ℝ E := by
    ext z; simp [A, Units.smul_def]
  have hA_det : LinearMap.det (A : E →ₗ[ℝ] E) = r ^ N := by
    rw [show (A : E →ₗ[ℝ] E) = r • LinearMap.id by ext z; simp [A, Units.smul_def],
      LinearMap.det_smul, LinearMap.det_id, mul_one]
  have himg : Φ '' Metric.ball (0 : E) 1 = Metric.ball x₀ r :=
    (by rw [← Set.image_smul, ← Set.image_vadd, Set.image_image]; rfl :
      Φ '' Metric.ball (0 : E) 1 = x₀ +ᵥ r • Metric.ball (0 : E) 1).trans (affinity_unitBall hr x₀)
  have hfderiv : ∀ z : E, fderiv ℝ Φ z = r • ContinuousLinearMap.id ℝ E := fun z ↦ by
    rw [← hA_clm]; exact (A.hasFDerivAt.const_add x₀).fderiv
  have hint_ball : ∀ g : E → ℝ, ∫ x in Metric.ball x₀ r, g x ∂μ =
      r ^ N * ∫ z in Metric.ball (0 : E) 1, g (Φ z) ∂μ := fun g ↦ by
    rw [← himg, A.integral_image_affine x₀ g (Metric.ball (0 : E) 1) μ, hA_det,
      abs_of_pos (pow_pos hr N)]
    simp only [smul_eq_mul, integral_const_mul, Φ]
  have hdiff : DifferentiableOn ℝ Φ (Metric.ball (0 : E) 1) :=
    (A.differentiable.const_add x₀).differentiableOn
  have hinj : InjOn Φ (Metric.ball (0 : E) 1) := ((add_right_injective x₀).comp A.injective).injOn
  have hmaps : MapsTo Φ (Metric.ball (0 : E) 1) (Metric.ball x₀ r) := fun z hz ↦ by
    rw [← himg]; exact mem_image_of_mem Φ hz
  have hL : ∀ z ∈ Metric.ball (0 : E) 1, ‖fderiv ℝ Φ z‖ ≤ r := fun z _ ↦ by
    rw [hfderiv z, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hdet : ∀ z ∈ Metric.ball (0 : E) 1, r ^ N ≤ |(fderiv ℝ Φ z).det| := fun z _ ↦ by
    rw [hfderiv z, ← hA_clm]
    change r ^ N ≤ |LinearMap.det (A : E →ₗ[ℝ] E)|; rw [hA_det, abs_of_pos (pow_pos hr N)]
  let v : W1p μ ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩ (ENNReal.ofReal p) :=
    W1p.compL Φ ENNReal.ofReal_ne_top hdiff hinj hmaps hL (pow_pos hr N) hdet u
  obtain ⟨hv_mem_q, hv_est⟩ := hunit v
  have hval_ae : W1p.value v =ᵐ[μ.restrict (Metric.ball (0 : E) 1)]
      fun z ↦ W1p.value u (Φ z) := W1p.value_compL_ae _ _ _ _ _ _ _ _ u
  have hgrad_ae : W1p.gradient v =ᵐ[μ.restrict (Metric.ball (0 : E) 1)]
      fun z ↦ r • W1p.gradient u (Φ z) :=
    (W1p.gradient_compL_ae (U := ⟨Metric.ball (0 : E) 1, Metric.isOpen_ball⟩)
      Φ ENNReal.ofReal_ne_top hdiff hinj hmaps hL (pow_pos hr N) hdet u).mono fun z hz ↦ by
      dsimp only at hz ⊢
      rw [hz, hfderiv z, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
        ContinuousLinearMap.id_apply]
  have hu_int_q : IntegrableOn (fun x ↦ |W1p.value u x| ^ q) (Metric.ball x₀ r) μ := by
    have hiff := A.integrableOn_image_affine_iff x₀
      (fun x ↦ |W1p.value u x| ^ q) (Metric.ball (0 : E) 1) μ
    rw [show (fun x ↦ x₀ + A x) '' Metric.ball (0 : E) 1 = Metric.ball x₀ r from himg] at hiff
    exact hiff.2 ((hv_mem_q.integrable_norm_rpow hqE0 ENNReal.ofReal_ne_top).congr
      (hval_ae.mono fun z hz ↦ by
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le, hz, Φ]))
  have hu_asm : AEStronglyMeasurable (W1p.value u) (μ.restrict (Metric.ball x₀ r)) :=
    Lp.aestronglyMeasurable (W1p.value u)
  refine ⟨(integrable_norm_rpow_iff hu_asm hqE0 ENNReal.ofReal_ne_top).1 (by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using hu_int_q.integrable),
    ?_⟩
  have hpowN : r ^ (-(N : ℝ)) * r ^ N = 1 := by
    rw [← Real.rpow_natCast r N, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  have hv_asm : AEStronglyMeasurable (W1p.value v) (μ.restrict (Metric.ball (0 : E) 1)) :=
    Lp.aestronglyMeasurable (W1p.value v)
  have hvg_asm : AEStronglyMeasurable (W1p.gradient v) (μ.restrict (Metric.ball (0 : E) 1)) :=
    Lp.aestronglyMeasurable (W1p.gradient v)
  have hval_rpow : ∀ {s : ℝ}, 0 < s →
      (eLpNorm (W1p.value v) (ENNReal.ofReal s) (μ.restrict (Metric.ball (0 : E) 1))).toReal =
        (r ^ (-(N : ℝ)) * ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ s ∂μ) ^ (1 / s) :=
    fun {s} hs ↦ by
      rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hs).ne'
        ENNReal.ofReal_ne_top hv_asm, ENNReal.toReal_ofReal hs.le, one_div]
      congr 1; rw [hint_ball, ← mul_assoc, hpowN, one_mul]
      exact integral_congr_ae (hval_ae.mono fun z hz ↦ by simp only [Real.norm_eq_abs, hz])
  have hgrad_eq : ‖W1p.gradient v‖ =
      (r ^ (-((N : ℝ) - p)) * ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ p ∂μ) ^ (1 / p) := by
    rw [Lp.norm_def, toReal_eLpNorm]
    change lpNorm (W1p.gradient v) (ENNReal.ofReal p) (μ.restrict (Metric.ball (0 : E) 1)) = _
    rw [lpNorm_eq_integral_norm_rpow_toReal hpE0 ENNReal.ofReal_ne_top hvg_asm,
      ENNReal.toReal_ofReal hp_pos.le, one_div]
    congr 1
    have hcongr : ∫ z in Metric.ball (0 : E) 1, ‖W1p.gradient v z‖ ^ p ∂μ =
        r ^ p * ∫ z in Metric.ball (0 : E) 1, ‖W1p.gradient u (Φ z)‖ ^ p ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (hgrad_ae.mono fun z hz ↦ by
        dsimp only
        rw [hz, norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)])
    rw [hcongr, hint_ball, ← mul_assoc, ← Real.rpow_natCast r N, ← Real.rpow_add hr]
    congr 1; rw [show -((N : ℝ) - p) + (N : ℝ) = p by ring]
  have hp_eq : ‖W1p.value v‖ =
      (r ^ (-(N : ℝ)) * ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ p ∂μ) ^ (1 / p) := by
    rw [Lp.norm_def]; exact hval_rpow hp_pos
  rwa [hval_rpow hq_pos, hp_eq, hgrad_eq] at hv_est

/-- **`q`-th power scale-invariant ball `(q, p)`-Sobolev inequality.** Raising
`Sobolev.exists_ball_sobolev_scaling_ineq` to the `q`-th power yields a constant `C > 0`
independent of `x₀ : E` and `r > 0` such that
`r^(-N) ∫_{B(x₀, r)} |u|^q ≤ C * r^q * (r^(-N) ∫ ‖∇u‖^p)^(q/p) + C * (r^(-N) ∫ |u|^p)^(q/p)`. -/
theorem exists_ball_sobolev_scaling_rpow_ineq
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hexp : 1 / p - 1 / q ≤ 1 / (Module.finrank ℝ E : ℝ)) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) (r : ℝ), 0 < r →
      ∀ u : W1p μ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ (ENNReal.ofReal p),
        MemLp (W1p.value u) (ENNReal.ofReal q) (μ.restrict (Metric.ball x₀ r)) ∧
          r ^ (-(Module.finrank ℝ E : ℝ)) *
            ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ q ∂μ ≤
            C * r ^ q * (r ^ (-(Module.finrank ℝ E : ℝ)) *
                  ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ p ∂μ) ^ (q / p) +
              C * (r ^ (-(Module.finrank ℝ E : ℝ)) *
                  ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ p ∂μ) ^ (q / p) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  obtain ⟨C₁, hC₁_pos, hmain⟩ := exists_ball_sobolev_scaling_ineq (μ := μ) hp hq hexp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hq_pos : 0 < q := zero_lt_one.trans_le hq
  refine ⟨(2 * C₁) ^ q, Real.rpow_pos_of_pos (by positivity) q, fun x₀ r hr u ↦ ?_⟩
  obtain ⟨hmem, hest⟩ := hmain x₀ r hr u
  refine ⟨hmem, ?_⟩
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set Iq : ℝ := r ^ (-N) * ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ q ∂μ
  set Ip : ℝ := r ^ (-N) * ∫ x in Metric.ball x₀ r, |W1p.value u x| ^ p ∂μ
  set Ig : ℝ := r ^ (-N) * ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ p ∂μ
  have hnn : ∀ {g : E → ℝ}, (∀ x, 0 ≤ g x) → 0 ≤ r ^ (-N) * ∫ x in Metric.ball x₀ r, g x ∂μ :=
    fun hg ↦ mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg hg)
  have hIq0 : 0 ≤ Iq := hnn fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIp0 : 0 ≤ Ip := hnn fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIg0 : 0 ≤ Ig := hnn fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [show (r ^ (-(N - p)) * ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ p ∂μ) ^ (1 / p) =
      r * Ig ^ (1 / p) by
    rw [show r ^ (-(N - p)) * ∫ x in Metric.ball x₀ r, ‖W1p.gradient u x‖ ^ p ∂μ = r ^ p * Ig by
        simp only [Ig]; rw [← mul_assoc, ← Real.rpow_add hr]; congr 2; ring,
      Real.mul_rpow (Real.rpow_nonneg hr.le p) hIg0, ← Real.rpow_mul hr.le,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]] at hest
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hIq0 _) hest hq_pos.le
  rw [← Real.rpow_mul hIq0, one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hpow
  set a : ℝ := Ip ^ (1 / p); set b : ℝ := r * Ig ^ (1 / p)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hIp0 _
  have hb0 : 0 ≤ b := mul_nonneg hr.le (Real.rpow_nonneg hIg0 _)
  calc Iq ≤ (C₁ * (a + b)) ^ q := hpow
    _ = C₁ ^ q * (a + b) ^ q := Real.mul_rpow hC₁_pos.le (add_nonneg ha0 hb0)
    _ ≤ C₁ ^ q * (2 ^ q * (a ^ q + b ^ q)) := by
        gcongr; exact rpow_add_le_two_rpow_mul ha0 hb0 hq_pos
    _ = (2 * C₁) ^ q * r ^ q * Ig ^ (q / p) + (2 * C₁) ^ q * Ip ^ (q / p) := by
        rw [show a ^ q = Ip ^ (q / p) by simp only [a, ← Real.rpow_mul hIp0, one_div_mul_eq_div],
          show b ^ q = r ^ q * Ig ^ (q / p) by
            simp only [b, Real.mul_rpow hr.le (Real.rpow_nonneg hIg0 _),
              ← Real.rpow_mul hIg0, one_div_mul_eq_div],
          Real.mul_rpow zero_le_two hC₁_pos.le]; ring

end BallSobolevScaling

/-! ### Section 4: Smooth Bounded Open Sandwiches -/

section SmoothExhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Smooth bounded open sandwich.** For any compact subset `K` and open superset `U` of `E`,
there exists a bounded open set `V` with compact closure in `U`, containing `K`, of finite
perimeter `perimeter μ ⊤ V < ⊤`, cut out as a regular superlevel set `{x | t < η x}` (`0 < t < 1`)
of a smooth compactly supported function `η` with `tsupport η ⊆ U`. -/
theorem exists_smooth_bounded_open_sandwich
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (V : Opens E) (η : E → ℝ) (t : ℝ),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (V : Set E) = {x | t < η x} ∧ frontier (V : Set E) = {x | η x = t} ∧
      (∀ x, η x = t → Function.Surjective (fderiv ℝ η x)) ∧ IsCompact (closure (V : Set E)) ∧
      K ⊆ (V : Set E) ∧ closure (V : Set E) ⊆ U ∧ perimeter μ ⊤ (V : Set E) < ⊤ := by
  obtain ⟨η, hη_smooth, -, hη_one, hη_cpt, hη_tsupp⟩ := hK.exists_contDiff_cutoff hU hKU
  obtain ⟨t, ht, hreg, hcpt, hfront, hper⟩ :=
    hη_smooth.exists_mem_Ioo_isCompact_closure_perimeter_le (μ := μ) (Ω := ⊤)
      hη_cpt le_rfl zero_lt_one
  let V : Opens E := ⟨{x | t < η x}, isOpen_lt continuous_const hη_smooth.continuous⟩
  have hKV : K ⊆ (V : Set E) := fun x hx ↦ by
    change t < η x; rw [show η x = 1 from interior_subset (hη_one hx)]; exact ht.2
  have hVU : closure (V : Set E) ⊆ U :=
    (closure_minimal (fun x hx ↦ subset_tsupport η (ne_of_gt (lt_trans ht.1 hx)))
      (isClosed_tsupport η)).trans hη_tsupp
  have hper_lt : perimeter μ ⊤ (V : Set E) < ⊤ := by
    obtain ⟨L, hL⟩ := (hη_smooth.of_le (by simp)).lipschitzWith_of_hasCompactSupport hη_cpt
      one_ne_zero
    have hle : perimeter μ ⊤ (V : Set E) ≤ totalVariationOn μ ⊤ η := by
      simpa only [V, Opens.coe_mk, sub_zero, ENNReal.ofReal_one, div_one] using hper
    exact hle.trans_lt (hη_cpt.totalVariationOn_lt_top hL)
  exact ⟨V, η, t, ht, hη_smooth, hη_cpt, hη_tsupp, rfl, hfront, hreg, hcpt, hKV, hVU, hper_lt⟩

end SmoothExhaustion
end Sobolev
