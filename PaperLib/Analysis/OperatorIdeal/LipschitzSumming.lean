module

public import PaperLib.Analysis.OperatorIdeal.Factorable
public import PaperLib.Analysis.OperatorIdeal.IntegralOperator
public import PaperLib.Analysis.OperatorIdeal.LipschitzIdeal
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# Lipschitz $p$-Summing, $p$-Factorable, and $p$-Integral Operators

Develops the Lipschitz $p$-summing Banach Lipschitz ideal ($\Pi_p^{\mathrm{Lip}_0}$,
Farmer–Johnson 2009), the Lipschitz $p$-factorable gauge ($\Gamma_p^{\mathrm{Lip}_0}$,
Achour–Tiaiba 2024), and the Lipschitz $p$-integral gauge ($\mathcal{I}_p^{\mathrm{Lip}_0}$,
Achour–Rueda–Yahi 2017) between pointed metric / Banach spaces.

## Main declarations

* `NormedSpace.PointedLipschitz.weakLipLpNorm`: Lipschitz weak $\ell_p$ functional
  `sup_{‖g‖ ≤ 1} (∑ k, ‖g (x k) - g (y k)‖^p)^{1/p}` over `g ∈ B_{Lip_0(X, 𝕜)}`.
* `NormedSpace.PointedLipschitz.lipschitzSummingENorm`,
  `NormedSpace.BanachLipschitzIdeal.lipschitzSumming`: Farmer–Johnson Lipschitz $p$-summing gauge
  and Banach Lipschitz ideal $\Pi_p^{\mathrm{Lip}_0}$ ($1 \le p < \infty$), together with the
  weighted characterization `lipschitzSummingENorm_le_ofReal_iff_weighted` and the linear
  comparison `lipschitzSummingENorm_toPointedLipschitz_le_summingENorm`.
* `NormedSpace.PointedLipschitz.lipschitzFactorableENorm`: Lipschitz $p$-factorable gauge
  $\gamma_p^{\mathrm{Lip}_0}$, together with the ideal inequality `lipschitzFactorableENorm_comp_le`
  and linear composition comparison `lipschitzFactorableENorm_comp_toPointedLipschitz_le` and
  `lipschitzFactorableENorm_two_le_compPointedLipschitz`.
* `NormedSpace.PointedLipschitz.lipschitzIntegralENorm`: Lipschitz $p$-integral gauge
  $i_p^{\mathrm{Lip}_0}$ ($1 \le p \le \infty$), exponent antitonicity
  `lipschitzIntegralENorm_anti`, factorable domination
  `lipschitzFactorableENorm_le_lipschitzIntegralENorm`, and linear composition bound
  `lipschitzIntegralENorm_comp_toPointedLipschitz_le`.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

universe u v w

namespace NormedSpace

private lemma enorm_clm_le_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} (h : ‖T‖ ≤ 1) : ‖T‖ₑ ≤ 1 := by
  rw [← _root_.ofReal_norm]; exact ENNReal.ofReal_le_one.mpr h

private lemma enorm_comp_le {X Y F : Type*} [MetricSpace X] [Zero X]
    [NormedAddCommGroup Y] [SeminormedAddCommGroup F]
    (g : PointedLipschitz Y F) (f : PointedLipschitz X Y) :
    ‖g.comp f‖ₑ ≤ ‖g‖ₑ * ‖f‖ₑ := by
  rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg g)]
  exact ENNReal.ofReal_le_ofReal (PointedLipschitz.norm_comp_le g f)

private lemma enorm_toPointedLipschitz {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) : ‖T.toPointedLipschitz‖ₑ = ‖T‖ₑ := by
  rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ContinuousLinearMap.norm_toPointedLipschitz]

private lemma le_mul_sInf_of_forall_le {X c : ℝ≥0∞} {M : Set ℝ≥0∞}
    (h0 : c = 0 → X = 0) (htop : c ≠ ∞) (h : ∀ m ∈ M, X ≤ c * m) :
    X ≤ c * sInf M := by
  by_cases hc : c = 0
  · simp [h0 hc, hc]
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    have hlt : sInf M < c⁻¹ * r := by
      by_contra! hge
      have hmul : r ≤ c * sInf M := by
        calc r = (c * c⁻¹) * r := by rw [ENNReal.mul_inv_cancel hc htop, one_mul]
          _ = c * (c⁻¹ * r) := mul_assoc _ _ _
          _ ≤ c * sInf M := by gcongr
      exact hr.not_ge hmul
    obtain ⟨m, hmM, hmr⟩ := sInf_lt_iff.mp hlt
    calc X ≤ c * m := h m hmM
      _ ≤ c * (c⁻¹ * r) := by gcongr
      _ = (c * c⁻¹) * r := (mul_assoc _ _ _).symm
      _ = r := by rw [ENNReal.mul_inv_cancel hc htop, one_mul]

private def bidualMap {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) :
    StrongDual 𝕜 (StrongDual 𝕜 F) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F₀) :=
  let preA : StrongDual 𝕜 F₀ →L[𝕜] StrongDual 𝕜 F :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ.comp A
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
      ‖A‖ (fun ψ ↦ by rw [mul_comm]; exact ψ.opNorm_comp_le A)
  have hpre : ‖preA‖ ≤ ‖A‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  LinearMap.mkContinuous
    { toFun := fun Φ : StrongDual 𝕜 (StrongDual 𝕜 F) ↦ Φ.comp preA
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    ‖A‖ (fun Φ ↦ by
      calc ‖Φ.comp preA‖ ≤ ‖Φ‖ * ‖preA‖ := Φ.opNorm_comp_le preA
        _ ≤ ‖Φ‖ * ‖A‖ := by gcongr
        _ = ‖A‖ * ‖Φ‖ := mul_comm _ _)

private lemma enorm_bidualMap_le {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) : ‖bidualMap A‖ₑ ≤ ‖A‖ₑ := by
  rw [← _root_.ofReal_norm, ← _root_.ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((bidualMap A).opNorm_le_bound (norm_nonneg A) fun Φ ↦ ?_)
  let preA : StrongDual 𝕜 F₀ →L[𝕜] StrongDual 𝕜 F :=
    LinearMap.mkContinuous
      { toFun := fun ψ ↦ ψ.comp A
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
      ‖A‖ (fun ψ ↦ by rw [mul_comm]; exact ψ.opNorm_comp_le A)
  have hpre : ‖preA‖ ≤ ‖A‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  change ‖Φ.comp preA‖ ≤ ‖A‖ * ‖Φ‖
  calc ‖Φ.comp preA‖ ≤ ‖Φ‖ * ‖preA‖ := Φ.opNorm_comp_le preA
    _ ≤ ‖Φ‖ * ‖A‖ := by gcongr
    _ = ‖A‖ * ‖Φ‖ := mul_comm _ _

private lemma bidualMap_comp_inclusion {𝕜 : Type*} [RCLike 𝕜] {F F₀ : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
    (A : F →L[𝕜] F₀) :
    (bidualMap A).comp (inclusionInDoubleDual 𝕜 F) =
      (inclusionInDoubleDual 𝕜 F₀).comp A := by
  ext x ψ; rfl

namespace PointedLipschitz

/-! ### 1. Farmer–Johnson Lipschitz $p$-Summing Operators ($\Pi_p^{\mathrm{Lip}_0}$) -/

section LipschitzSumming

/-- The weak Lipschitz `ℓ_p` quantity
`sup_{g ∈ closedBall 0 1 ⊆ Lip_0(X, 𝕜)} (∑ k, ‖g (x k) - g (y k)‖^p)^(1/p)`. -/
def weakLipLpNorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ) {X : Type v} [MetricSpace X] [Zero X]
    {ι : Type*} [Fintype ι] (x y : ι → X) : ℝ :=
  sSup ((fun g : PointedLipschitz X 𝕜 ↦
    (∑ k : ι, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p)) '' Metric.closedBall 0 1)

theorem weakLipLpNorm_def {𝕜 : Type u} [RCLike 𝕜] (p : ℝ) {X : Type v} [MetricSpace X] [Zero X]
    {ι : Type*} [Fintype ι] (x y : ι → X) :
    weakLipLpNorm (𝕜 := 𝕜) p x y = sSup ((fun g : PointedLipschitz X 𝕜 ↦
      (∑ k : ι, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p)) '' Metric.closedBall 0 1) := by
  rfl

private lemma weakLipLpNorm_bddAbove {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} [MetricSpace X] [Zero X] {ι : Type*} [Fintype ι] (x y : ι → X) :
    BddAbove ((fun g : PointedLipschitz X 𝕜 ↦
      (∑ k : ι, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p)) '' Metric.closedBall 0 1) := by
  refine ⟨(∑ k : ι, dist (x k) (y k) ^ p) ^ (1 / p), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hg1 : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_le_sum fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le)
    (one_div_nonneg.2 hp.le)
  rw [← dist_eq_norm]
  exact (g.dist_apply_le_mul (x k) (y k)).trans (mul_le_of_le_one_left dist_nonneg hg1)

theorem weakLipLpNorm_nonneg {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} [MetricSpace X] [Zero X] {ι : Type*} [Fintype ι] (x y : ι → X) :
    0 ≤ weakLipLpNorm (𝕜 := 𝕜) p x y := by
  refine le_csSup (weakLipLpNorm_bddAbove hp x y) ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
  simp [hp.ne']

theorem rpow_sum_le_weakLipLpNorm {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} [MetricSpace X] [Zero X] {ι : Type*} [Fintype ι] (x y : ι → X)
    {g : PointedLipschitz X 𝕜} (hg : ‖g‖ ≤ 1) :
    (∑ k : ι, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) ≤ weakLipLpNorm (𝕜 := 𝕜) p x y :=
  le_csSup (weakLipLpNorm_bddAbove hp x y)
    ⟨g, by simpa [Metric.mem_closedBall, dist_zero_right] using hg, rfl⟩

theorem rpow_sum_le_norm_mul_weakLipLpNorm {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} [MetricSpace X] [Zero X] {ι : Type*} [Fintype ι] (x y : ι → X)
    (g : PointedLipschitz X 𝕜) :
    (∑ k : ι, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) ≤
      ‖g‖ * weakLipLpNorm (𝕜 := 𝕜) p x y := by
  by_cases hg : ‖g‖ = 0
  · have hg0 : g = 0 := norm_eq_zero.mp hg
    simp [hg0, hp.ne']
  · have hpos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg)
    let r : 𝕜 := (‖g‖ : 𝕜)
    have hr_norm : ‖r‖ = ‖g‖ := by rw [RCLike.norm_ofReal, abs_of_pos hpos]
    have hunit : ‖r⁻¹ • g‖ ≤ 1 := by simp [norm_smul, hr_norm, hpos.ne']
    have hle := rpow_sum_le_weakLipLpNorm hp x y hunit
    have hsum : (∑ k : ι, ‖(r⁻¹ • g) (x k) - (r⁻¹ • g) (y k)‖ ^ p) ^ (1 / p) =
        ‖g‖⁻¹ * (∑ k : ι, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) := by
      have hterm (k : ι) : ‖(r⁻¹ • g) (x k) - (r⁻¹ • g) (y k)‖ ^ p =
          ‖g‖⁻¹ ^ p * ‖g (x k) - g (y k)‖ ^ p := by
        simp only [smul_apply, ← smul_sub, norm_smul, norm_inv, hr_norm]
        exact Real.mul_rpow (inv_nonneg.2 hpos.le) (norm_nonneg _)
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (inv_nonneg.2 hpos.le) _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul (inv_nonneg.2 hpos.le), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hsum, inv_mul_le_iff₀ hpos] at hle
    exact hle

theorem weakLipLpNorm_le_iff {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} [MetricSpace X] [Zero X] {ι : Type*} [Fintype ι] {x y : ι → X} {C : ℝ} :
    weakLipLpNorm (𝕜 := 𝕜) p x y ≤ C ↔
      ∀ g : PointedLipschitz X 𝕜, ‖g‖ ≤ 1 →
        (∑ k : ι, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) ≤ C := by
  refine ⟨fun h g hg ↦ (rpow_sum_le_weakLipLpNorm hp x y hg).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hp.ne']⟩⟩ ?_
  rintro _ ⟨g, hg, rfl⟩
  exact h g (by simpa [Metric.mem_closedBall, dist_zero_right] using hg)

theorem weakLipLpNorm_comp_le {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X₀ X : Type*} [MetricSpace X₀] [Zero X₀] [NormedAddCommGroup X]
    (B : PointedLipschitz X₀ X) {ι : Type*} [Fintype ι] (x y : ι → X₀) :
    weakLipLpNorm (𝕜 := 𝕜) p (fun k ↦ B (x k)) (fun k ↦ B (y k)) ≤
      ‖B‖ * weakLipLpNorm (𝕜 := 𝕜) p x y := by
  by_cases hB : ‖B‖ = 0
  · have hB0 : B = 0 := norm_eq_zero.mp hB
    subst hB0
    simp only [zero_apply, norm_zero, zero_mul]
    rw [weakLipLpNorm_le_iff hp]; intro g _; simp [hp.ne']
  · rw [weakLipLpNorm_le_iff hp]
    intro g hg
    have hcomp := rpow_sum_le_norm_mul_weakLipLpNorm hp x y (g.comp B)
    have hnorm : ‖g.comp B‖ ≤ ‖B‖ :=
      (g.norm_comp_le B).trans (mul_le_of_le_one_left (norm_nonneg B) hg)
    calc (∑ k : ι, ‖g (B (x k)) - g (B (y k))‖ ^ p) ^ (1 / p)
        = (∑ k : ι, ‖(g.comp B) (x k) - (g.comp B) (y k)‖ ^ p) ^ (1 / p) := by
            simp only [comp_apply]
      _ ≤ ‖g.comp B‖ * weakLipLpNorm (𝕜 := 𝕜) p x y := hcomp
      _ ≤ ‖B‖ * weakLipLpNorm (𝕜 := 𝕜) p x y :=
          mul_le_mul_of_nonneg_right hnorm (weakLipLpNorm_nonneg hp x y)

theorem weakLipLpNorm_comp_equiv {𝕜 : Type u} [RCLike 𝕜] (p : ℝ)
    {X : Type v} [MetricSpace X] [Zero X] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (x y : ι → X) :
    weakLipLpNorm (𝕜 := 𝕜) p (x ∘ e) (y ∘ e) = weakLipLpNorm (𝕜 := 𝕜) p x y := by
  simp only [weakLipLpNorm_def, Function.comp_apply]
  congr 1; ext r; constructor <;> rintro ⟨g, hg, rfl⟩ <;> refine ⟨g, hg, ?_⟩
  · exact congrArg (· ^ (1 / p))
      (Fintype.sum_equiv e (fun k ↦ ‖g (x (e k)) - g (y (e k))‖ ^ p)
        (fun k ↦ ‖g (x k) - g (y k)‖ ^ p) fun _ ↦ rfl).symm
  · exact congrArg (· ^ (1 / p))
      (Fintype.sum_equiv e (fun k ↦ ‖g (x (e k)) - g (y (e k))‖ ^ p)
        (fun k ↦ ‖g (x k) - g (y k)‖ ^ p) fun _ ↦ rfl)

/-- Farmer–Johnson extended Lipschitz $p$-summing gauge `π_p^{Lip_0}(f) ∈ [0, ∞]`. -/
def lipschitzSummingENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] (f : PointedLipschitz X E) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (x : Fin N → X) (y : Fin N → X),
    ENNReal.ofReal ((∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p)) /
      ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y)

theorem lipschitzSummingENorm_def {𝕜 : Type u} [RCLike 𝕜] (p : ℝ)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] (f : PointedLipschitz X E) :
    f.lipschitzSummingENorm (𝕜 := 𝕜) p =
      ⨆ (N : ℕ) (x : Fin N → X) (y : Fin N → X),
        ENNReal.ofReal ((∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p)) /
          ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) := by
  rfl

theorem lipschitzSummingENorm_le_iff {𝕜 : Type u} [RCLike 𝕜] (p : ℝ)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] {f : PointedLipschitz X E}
    {C : ℝ≥0∞} (hC : C ≠ ∞) :
    f.lipschitzSummingENorm (𝕜 := 𝕜) p ≤ C ↔ ∀ (N : ℕ) (x y : Fin N → X),
      ENNReal.ofReal ((∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p)) ≤
        C * ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) := by
  simp only [lipschitzSummingENorm_def, iSup_le_iff]
  exact forall₃_congr fun N x y ↦
    ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl ENNReal.ofReal_ne_top)

theorem lipschitzSummingENorm_le_ofReal_iff {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] {f : PointedLipschitz X E}
    {C : ℝ} (hC : 0 ≤ C) :
    f.lipschitzSummingENorm (𝕜 := 𝕜) p ≤ ENNReal.ofReal C ↔ ∀ (N : ℕ) (x y : Fin N → X),
      (∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p) ≤
        C * weakLipLpNorm (𝕜 := 𝕜) p x y := by
  rw [lipschitzSummingENorm_le_iff p ENNReal.ofReal_ne_top]
  refine forall₃_congr fun N x y ↦ ?_
  rw [← ENNReal.ofReal_mul hC,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (weakLipLpNorm_nonneg hp x y))]

theorem rpow_sum_map_le_lipschitzSummingENorm_mul {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] (f : PointedLipschitz X E)
    {ι : Type*} [Fintype ι] (x y : ι → X) :
    ENNReal.ofReal ((∑ k : ι, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p)) ≤
      f.lipschitzSummingENorm (𝕜 := 𝕜) p * ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) := by
  rcases eq_or_ne (f.lipschitzSummingENorm (𝕜 := 𝕜) p) ∞ with htop | hfin
  · by_cases hzero : weakLipLpNorm (𝕜 := 𝕜) p x y = 0
    · by_contra! hgt
      rw [hzero, ENNReal.ofReal_zero, htop] at hgt
      have hzero_le : ∀ k : ι, ‖f (x k) - f (y k)‖ = 0 := fun k ↦ by
        let e : Fin 1 → X := fun _ ↦ x k
        let e' : Fin 1 → X := fun _ ↦ y k
        have hweak0 : weakLipLpNorm (𝕜 := 𝕜) p e e' = 0 := by
          refine le_antisymm ?_ (weakLipLpNorm_nonneg hp e e')
          rw [weakLipLpNorm_le_iff hp]
          intro g hg
          have hgk := rpow_sum_le_weakLipLpNorm hp x y hg
          rw [hzero] at hgk
          have hk0 : ‖g (x k) - g (y k)‖ ^ p = 0 := by
            have hsum0 : ∑ j : ι, ‖g (x j) - g (y j)‖ ^ p = 0 := by
              by_contra hne
              have hpos : 0 < (∑ j : ι, ‖g (x j) - g (y j)‖ ^ p) ^ (1 / p) :=
                Real.rpow_pos_of_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (Ne.symm hne)) _
              linarith
            exact le_antisymm ((Finset.single_le_sum (fun _ _ ↦ by positivity)
              (Finset.mem_univ k)).trans hsum0.le) (by positivity)
          simp [e, e', hk0, hp.ne']
        by_contra hfk
        have hpos : 0 < ‖f (x k) - f (y k)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfk)
        let g : PointedLipschitz X 𝕜 := PointedLipschitz.mkOfBound
          (fun z ↦ ((dist z (y k) - dist 0 (y k) : ℝ) : 𝕜)) (by simp) zero_le_one fun a b ↦ by
            rw [one_mul, dist_eq_norm, RCLike.ofReal_sub, RCLike.ofReal_sub,
              sub_sub_sub_cancel_right, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
            exact abs_dist_sub_le a b (y k)
        have hg_norm : ‖g‖ ≤ 1 := PointedLipschitz.norm_mkOfBound_le _ _ _ _
        have hle := rpow_sum_le_weakLipLpNorm hp e e' hg_norm
        rw [hweak0] at hle
        have hdiff_eq : ‖g (x k) - g (y k)‖ = dist (x k) (y k) := by
          simp only [g, PointedLipschitz.mkOfBound_apply, dist_self, zero_sub]
          rw [← RCLike.ofReal_sub, sub_neg_eq_add, sub_add_cancel, RCLike.norm_ofReal,
            abs_of_nonneg dist_nonneg]
        have hterm : (∑ _ : Fin 1, ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) = dist (x k) (y k) := by
          simp [hdiff_eq, ← Real.rpow_mul dist_nonneg, hp.ne']
        have hd0 : dist (x k) (y k) = 0 := le_antisymm (hterm ▸ hle) dist_nonneg
        have hfx0 : dist (f (x k)) (f (y k)) ≤ 0 :=
          (f.dist_apply_le_mul (x k) (y k)).trans (by simp [hd0])
        rw [dist_eq_norm] at hfx0
        exact hpos.not_ge hfx0
      have hfz : (∑ k : ι, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p) = 0 := by
        simp [hzero_le, hp.ne']
      rw [hfz, ENNReal.ofReal_zero] at hgt
      exact not_lt_of_ge bot_le hgt
    · rw [htop, ENNReal.top_mul (by simp [lt_of_le_of_ne (weakLipLpNorm_nonneg hp x y)
          (Ne.symm hzero)])]
      exact le_top
  · let e := Fintype.equivFin ι
    have h := (lipschitzSummingENorm_le_iff p hfin).1 le_rfl _ (x ∘ e.symm) (y ∘ e.symm)
    have hn : (∑ k : Fin (Fintype.card ι), ‖f ((x ∘ e.symm) k) - f ((y ∘ e.symm) k)‖ ^ p) =
        ∑ k : ι, ‖f (x k) - f (y k)‖ ^ p :=
      Fintype.sum_equiv e.symm _ (fun k ↦ ‖f (x k) - f (y k)‖ ^ p) fun _ ↦ rfl
    rwa [hn, weakLipLpNorm_comp_equiv] at h

theorem lipschitzSummingENorm_le_ofReal_iff_weighted {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] {f : PointedLipschitz X E}
    {C : ℝ} (hC : 0 ≤ C) :
    f.lipschitzSummingENorm (𝕜 := 𝕜) p ≤ ENNReal.ofReal C ↔
      ∀ (N : ℕ) (a : Fin N → ℝ) (x y : Fin N → X),
        (∑ k : Fin N, |a k| ^ p * ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p) ≤
          C * sSup ((fun g : PointedLipschitz X 𝕜 ↦
            (∑ k : Fin N, |a k| ^ p * ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p)) ''
              Metric.closedBall 0 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [lipschitzSummingENorm_le_ofReal_iff hp_pos hC]
  constructor
  · intro h N a x y
    let M : ℝ := sSup ((fun g : PointedLipschitz X 𝕜 ↦
      (∑ k : Fin N, |a k| ^ p * ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p)) '' Metric.closedBall 0 1)
    have hM_bdd : BddAbove ((fun g : PointedLipschitz X 𝕜 ↦
        (∑ k : Fin N, |a k| ^ p * ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p)) ''
          Metric.closedBall 0 1) := by
      refine ⟨(∑ k : Fin N, |a k| ^ p * dist (x k) (y k) ^ p) ^ (1 / p), ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hg1 : ‖g‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _)
            ((dist_eq_norm (g (x k)) (g (y k)) ▸ g.dist_apply_le_mul (x k) (y k)).trans
              (mul_le_of_le_one_left dist_nonneg hg1))
            hp_pos.le) (by positivity))
        (one_div_nonneg.2 hp_pos.le)
    have hM_nn : 0 ≤ M :=
      le_csSup hM_bdd ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hp_pos.ne']⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let D : ℝ := ∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ by positivity
    let η : ℝ := ε ^ p / (D + 1)
    have hη_pos : 0 < η := div_pos (Real.rpow_pos_of_pos hε p) (by positivity)
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, 0 < Q ∧ 1 / (Q : ℝ) < η := by
      obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / η)
      refine ⟨max Q 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), ?_⟩
      have hQpos : (0 : ℝ) < max Q 1 := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right Q 1)
      rw [div_lt_iff₀ hQpos]
      have h1 : 1 / η < (max Q 1 : ℕ) := hQ.trans_le (by exact_mod_cast le_max_left Q 1)
      rwa [div_lt_iff₀ hη_pos, mul_comm] at h1
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ.1
    let m : Fin N → ℕ := fun k ↦ Nat.floor ((Q : ℝ) * |a k| ^ p)
    have hm_le : ∀ k : Fin N, (m k : ℝ) ≤ (Q : ℝ) * |a k| ^ p :=
      fun k ↦ Nat.floor_le (by positivity)
    have hm_gt : ∀ k : Fin N, (Q : ℝ) * |a k| ^ p ≤ (m k : ℝ) + 1 := fun k ↦
      (Nat.lt_floor_add_one _).le
    let total : ℕ := ∑ k : Fin N, m k
    let e : (Σ k : Fin N, Fin (m k)) ≃ Fin total := Fintype.equivFinOfCardEq (by simp [total])
    let x' : Fin total → X := fun idx ↦ x (e.symm idx).1
    let y' : Fin total → X := fun idx ↦ y (e.symm idx).1
    have hfin := h total x' y'
    have hsum_f : ∑ idx : Fin total, ‖f (x' idx) - f (y' idx)‖ ^ p =
        ∑ k : Fin N, (m k : ℝ) * ‖f (x k) - f (y k)‖ ^ p := by
      rw [Fintype.sum_equiv e.symm (fun idx ↦ ‖f (x' idx) - f (y' idx)‖ ^ p)
        (fun q ↦ ‖f (x q.1) - f (y q.1)‖ ^ p) fun _ ↦ rfl, Fintype.sum_sigma]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hweak_le : weakLipLpNorm (𝕜 := 𝕜) p x' y' ≤ (Q : ℝ) ^ (1 / p) * M := by
      rw [weakLipLpNorm_le_iff hp_pos]
      intro g hg
      have hsum_g : ∑ idx : Fin total, ‖g (x' idx) - g (y' idx)‖ ^ p =
          ∑ k : Fin N, (m k : ℝ) * ‖g (x k) - g (y k)‖ ^ p := by
        rw [Fintype.sum_equiv e.symm (fun idx ↦ ‖g (x' idx) - g (y' idx)‖ ^ p)
          (fun q ↦ ‖g (x q.1) - g (y q.1)‖ ^ p) fun _ ↦ rfl, Fintype.sum_sigma]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hg_M : (∑ k : Fin N, |a k| ^ p * ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) ≤ M :=
        le_csSup hM_bdd ⟨g, by simpa [Metric.mem_closedBall, dist_zero_right] using hg, rfl⟩
      have hle_sum : ∑ k : Fin N, (m k : ℝ) * ‖g (x k) - g (y k)‖ ^ p ≤
          (Q : ℝ) * ∑ k : Fin N, |a k| ^ p * ‖g (x k) - g (y k)‖ ^ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hm_le k) (by positivity)
      calc (∑ idx : Fin total, ‖g (x' idx) - g (y' idx)‖ ^ p) ^ (1 / p)
          = (∑ k : Fin N, (m k : ℝ) * ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) := by rw [hsum_g]
        _ ≤ ((Q : ℝ) * ∑ k : Fin N, |a k| ^ p * ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hle_sum
              (one_div_nonneg.2 hp_pos.le)
        _ = (Q : ℝ) ^ (1 / p) * (∑ k : Fin N, |a k| ^ p * ‖g (x k) - g (y k)‖ ^ p) ^ (1 / p) :=
            Real.mul_rpow hQpos.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ ≤ (Q : ℝ) ^ (1 / p) * M := mul_le_mul_of_nonneg_left hg_M (Real.rpow_nonneg hQpos.le _)
    have hdiv_le : (∑ k : Fin N, ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p) ≤
        C * M := by
      have hscaled : (∑ k : Fin N, ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p) =
          (Q : ℝ) ^ (-(1 / p)) * (∑ idx : Fin total, ‖f (x' idx) - f (y' idx)‖ ^ p) ^ (1 / p) := by
        rw [hsum_f]
        have heq : ∑ k : Fin N, ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p =
            (Q : ℝ)⁻¹ * ∑ k : Fin N, (m k : ℝ) * ‖f (x k) - f (y k)‖ ^ p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [heq, Real.mul_rpow (inv_nonneg.2 hQpos.le) (Finset.sum_nonneg fun _ _ ↦ by positivity),
          Real.inv_rpow hQpos.le, ← Real.rpow_neg hQpos.le]
      rw [hscaled]
      calc (Q : ℝ) ^ (-(1 / p)) * (∑ idx : Fin total, ‖f (x' idx) - f (y' idx)‖ ^ p) ^ (1 / p)
          ≤ (Q : ℝ) ^ (-(1 / p)) * (C * weakLipLpNorm (𝕜 := 𝕜) p x' y') :=
            mul_le_mul_of_nonneg_left hfin (Real.rpow_nonneg hQpos.le _)
        _ ≤ (Q : ℝ) ^ (-(1 / p)) * (C * ((Q : ℝ) ^ (1 / p) * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweak_le hC)
              (Real.rpow_nonneg hQpos.le _)
        _ = ((Q : ℝ) ^ (-(1 / p)) * (Q : ℝ) ^ (1 / p)) * (C * M) := by ring
        _ = C * M := by rw [← Real.rpow_add hQpos, neg_add_cancel, Real.rpow_zero, one_mul]
    have hdiff_sum : ∑ k : Fin N, |a k| ^ p * ‖f (x k) - f (y k)‖ ^ p ≤
        (∑ k : Fin N, ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p) + (1 / (Q : ℝ)) * D := by
      have hterm : ∀ k : Fin N, |a k| ^ p * ‖f (x k) - f (y k)‖ ^ p ≤
          ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p +
            (1 / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p := fun k ↦ by
        have hk : |a k| ^ p ≤ (m k : ℝ) / (Q : ℝ) + 1 / (Q : ℝ) := by
          rw [← add_div, le_div_iff₀ hQpos, mul_comm]; exact hm_gt k
        calc |a k| ^ p * ‖f (x k) - f (y k)‖ ^ p
            ≤ ((m k : ℝ) / (Q : ℝ) + 1 / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p :=
              mul_le_mul_of_nonneg_right hk (by positivity)
          _ = ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p +
                (1 / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p := add_mul _ _ _
      calc ∑ k : Fin N, |a k| ^ p * ‖f (x k) - f (y k)‖ ^ p
          ≤ ∑ k : Fin N, (((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p +
              (1 / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin N, ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p) +
              (1 / (Q : ℝ)) * D := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    let A0 : ℝ := ∑ k : Fin N, ((m k : ℝ) / (Q : ℝ)) * ‖f (x k) - f (y k)‖ ^ p
    let B0 : ℝ := (1 / (Q : ℝ)) * D
    have hA0 : 0 ≤ A0 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB0 : 0 ≤ B0 := by positivity
    have hconc : (A0 + B0) ^ (1 / p) ≤ A0 ^ (1 / p) + B0 ^ (1 / p) := by
      have hrp : 0 ≤ (1 / p : ℝ) := one_div_nonneg.2 hp_pos.le
      have hrp1 : (1 / p : ℝ) ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
      exact Real.rpow_add_le_add_rpow hA0 hB0 hrp hrp1
    have hB_le : B0 ^ (1 / p) ≤ ε := by
      have hB_eq : B0 ≤ ε ^ p := by
        calc (1 / (Q : ℝ)) * D ≤ η * (D + 1) :=
              mul_le_mul hQ.2.le (by linarith) hD_nn hη_pos.le
          _ = ε ^ p := div_mul_cancel₀ _ (by positivity)
      calc B0 ^ (1 / p) ≤ (ε ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow hB0 hB_eq (one_div_nonneg.2 hp_pos.le)
        _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    calc (∑ k : Fin N, |a k| ^ p * ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p)
        ≤ (A0 + B0) ^ (1 / p) := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            hdiff_sum (one_div_nonneg.2 hp_pos.le)
      _ ≤ A0 ^ (1 / p) + B0 ^ (1 / p) := hconc
      _ ≤ C * M + ε := add_le_add hdiv_le hB_le
  · intro h N x y
    simpa [weakLipLpNorm_def] using h N (fun _ ↦ 1) x y

theorem enorm_le_lipschitzSummingENorm {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] (f : PointedLipschitz X E) :
    ‖f‖ₑ ≤ f.lipschitzSummingENorm (𝕜 := 𝕜) p := by
  by_cases htop : f.lipschitzSummingENorm (𝕜 := 𝕜) p = ∞
  · simp [htop]
  rw [← ENNReal.ofReal_toReal htop, ← _root_.ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((f.norm_le_iff ENNReal.toReal_nonneg).2 fun x y ↦ ?_)
  have hle := ((lipschitzSummingENorm_le_ofReal_iff (𝕜 := 𝕜) hp ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal htop).symm.le) 1 (fun _ ↦ x) (fun _ ↦ y)
  have hlhs : (∑ _ : Fin 1, ‖f x - f y‖ ^ p) ^ (1 / p) = ‖f x - f y‖ := by
    simp [← Real.rpow_mul (norm_nonneg _), hp.ne']
  have hrhs : weakLipLpNorm (𝕜 := 𝕜) p (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y) ≤ dist x y := by
    rw [weakLipLpNorm_le_iff hp]
    intro g hg
    have hgt : (∑ _ : Fin 1, ‖g x - g y‖ ^ p) ^ (1 / p) = ‖g x - g y‖ := by
      simp [← Real.rpow_mul (norm_nonneg _), hp.ne']
    rw [hgt, ← dist_eq_norm]
    exact (g.dist_apply_le_mul x y).trans (mul_le_of_le_one_left dist_nonneg hg)
  rw [hlhs] at hle
  rw [dist_eq_norm]
  exact hle.trans (mul_le_mul_of_nonneg_left hrhs ENNReal.toReal_nonneg)

@[simp]
theorem lipschitzSummingENorm_zero {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X] [NormedAddCommGroup E] :
    (0 : PointedLipschitz X E).lipschitzSummingENorm (𝕜 := 𝕜) p = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← ENNReal.ofReal_zero]
  refine (lipschitzSummingENorm_le_ofReal_iff (𝕜 := 𝕜) hp le_rfl).2 fun N x y ↦ ?_
  simp [hp.ne']

@[simp]
theorem lipschitzSummingENorm_smul {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : PointedLipschitz X E) :
    (c • f).lipschitzSummingENorm (𝕜 := 𝕜) p = ‖c‖ₑ * f.lipschitzSummingENorm (𝕜 := 𝕜) p := by
  by_cases hc : c = 0
  · subst hc; simp [hp]
  have hterm (N : ℕ) (x y : Fin N → X) :
      ENNReal.ofReal ((∑ k : Fin N, ‖(c • f) (x k) - (c • f) (y k)‖ ^ p) ^ (1 / p)) =
        ‖c‖ₑ * ENNReal.ofReal ((∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p)) := by
    have h1 : ∀ k : Fin N, ‖(c • f) (x k) - (c • f) (y k)‖ ^ p =
        ‖c‖ ^ p * ‖f (x k) - f (y k)‖ ^ p := fun k ↦ by
      simp only [smul_apply, ← smul_sub, norm_smul]
      exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    have h2 : (∑ k : Fin N, ‖(c • f) (x k) - (c • f) (y k)‖ ^ p) ^ (1 / p) =
        ‖c‖ * (∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p) := by
      simp_rw [h1, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [h2, ENNReal.ofReal_mul (norm_nonneg c), _root_.ofReal_norm]
  rw [lipschitzSummingENorm_def, lipschitzSummingENorm_def]
  simp_rw [hterm, mul_div_assoc, ENNReal.mul_iSup]

@[simp]
theorem lipschitzSummingENorm_neg {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) :
    (-f).lipschitzSummingENorm (𝕜 := 𝕜) p = f.lipschitzSummingENorm (𝕜 := 𝕜) p := by
  simpa using lipschitzSummingENorm_smul hp (-1 : 𝕜) f

theorem lipschitzSummingENorm_add_le {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] (f₁ f₂ : PointedLipschitz X E) :
    (f₁ + f₂).lipschitzSummingENorm (𝕜 := 𝕜) p ≤
      f₁.lipschitzSummingENorm (𝕜 := 𝕜) p + f₂.lipschitzSummingENorm (𝕜 := 𝕜) p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [lipschitzSummingENorm_def]
  refine iSup_le fun N ↦ iSup_le fun x ↦ iSup_le fun y ↦ ?_
  let u₁ : Fin N → ℝ := fun k ↦ ‖f₁ (x k) - f₁ (y k)‖
  let u₂ : Fin N → ℝ := fun k ↦ ‖f₂ (x k) - f₂ (y k)‖
  have htri : (∑ k : Fin N, ‖(f₁ + f₂) (x k) - (f₁ + f₂) (y k)‖ ^ p) ^ (1 / p) ≤
      (∑ k : Fin N, u₁ k ^ p) ^ (1 / p) + (∑ k : Fin N, u₂ k ^ p) ^ (1 / p) := by
    have hpt : ∀ k : Fin N, ‖(f₁ + f₂) (x k) - (f₁ + f₂) (y k)‖ ^ p ≤ (u₁ k + u₂ k) ^ p :=
      fun k ↦ Real.rpow_le_rpow (norm_nonneg _) (by
        have hsub : (f₁ + f₂) (x k) - (f₁ + f₂) (y k) =
            (f₁ (x k) - f₁ (y k)) + (f₂ (x k) - f₂ (y k)) := by
          simp only [add_apply]; abel
        rw [hsub]; exact norm_add_le _ _) hp_pos.le
    refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_le_sum fun k _ ↦ hpt k) (one_div_nonneg.2 hp_pos.le)).trans ?_
    simpa [u₁, u₂, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using
      Real.Lp_add_le (Finset.univ : Finset (Fin N)) u₁ u₂ hp
  have hof : ENNReal.ofReal ((∑ k : Fin N, ‖(f₁ + f₂) (x k) - (f₁ + f₂) (y k)‖ ^ p) ^ (1 / p)) ≤
      ENNReal.ofReal ((∑ k : Fin N, u₁ k ^ p) ^ (1 / p)) +
        ENNReal.ofReal ((∑ k : Fin N, u₂ k ^ p) ^ (1 / p)) :=
    (ENNReal.ofReal_le_ofReal htri).trans (ENNReal.ofReal_add
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)).le
  calc ENNReal.ofReal ((∑ k : Fin N, ‖(f₁ + f₂) (x k) - (f₁ + f₂) (y k)‖ ^ p) ^ (1 / p)) /
        ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y)
      ≤ (ENNReal.ofReal ((∑ k : Fin N, u₁ k ^ p) ^ (1 / p)) +
          ENNReal.ofReal ((∑ k : Fin N, u₂ k ^ p) ^ (1 / p))) /
            ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) := by gcongr
    _ = ENNReal.ofReal ((∑ k : Fin N, u₁ k ^ p) ^ (1 / p)) /
          ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) +
          ENNReal.ofReal ((∑ k : Fin N, u₂ k ^ p) ^ (1 / p)) /
            ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) := ENNReal.add_div
    _ ≤ f₁.lipschitzSummingENorm (𝕜 := 𝕜) p + f₂.lipschitzSummingENorm (𝕜 := 𝕜) p :=
        add_le_add (le_iSup_of_le N (le_iSup_of_le x (le_iSup_of_le y le_rfl)))
          (le_iSup_of_le N (le_iSup_of_le x (le_iSup_of_le y le_rfl)))

theorem lipschitzSummingENorm_smulRight {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (h : PointedLipschitz X 𝕜) (y : E) :
    (h.smulRight y).lipschitzSummingENorm (𝕜 := 𝕜) p = ‖h‖ₑ * ‖y‖ₑ := by
  refine le_antisymm ?_ ?_
  · rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h),
      lipschitzSummingENorm_le_ofReal_iff (𝕜 := 𝕜) hp (mul_nonneg (norm_nonneg h) (norm_nonneg y))]
    intro N u v
    have hsum : (∑ k : Fin N, ‖(h.smulRight y) (u k) - (h.smulRight y) (v k)‖ ^ p) ^ (1 / p) =
        ‖y‖ * (∑ k : Fin N, ‖h (u k) - h (v k)‖ ^ p) ^ (1 / p) := by
      have hterm (k : Fin N) : ‖(h.smulRight y) (u k) - (h.smulRight y) (v k)‖ ^ p =
          ‖y‖ ^ p * ‖h (u k) - h (v k)‖ ^ p := by
        simp only [smulRight_apply, ← sub_smul, norm_smul, mul_comm ‖h (u k) - h (v k)‖ ‖y‖]
        exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg y) _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hp.ne', Real.rpow_one]
    rw [hsum]
    calc ‖y‖ * (∑ k : Fin N, ‖h (u k) - h (v k)‖ ^ p) ^ (1 / p)
        ≤ ‖y‖ * (‖h‖ * weakLipLpNorm (𝕜 := 𝕜) p u v) :=
          mul_le_mul_of_nonneg_left (rpow_sum_le_norm_mul_weakLipLpNorm hp u v h) (norm_nonneg y)
      _ = ‖h‖ * ‖y‖ * weakLipLpNorm (𝕜 := 𝕜) p u v := by ring
  · calc ‖h‖ₑ * ‖y‖ₑ = ‖h.smulRight y‖ₑ := by
          rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm,
            norm_smulRight, ENNReal.ofReal_mul (norm_nonneg h)]
      _ ≤ (h.smulRight y).lipschitzSummingENorm (𝕜 := 𝕜) p :=
          enorm_le_lipschitzSummingENorm hp (h.smulRight y)

theorem lipschitzSummingENorm_comp_le {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X₀ X : Type*} [MetricSpace X₀] [Zero X₀] [NormedAddCommGroup X]
    {E E₀ : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    (T : E →L[𝕜] E₀) (f : PointedLipschitz X E) (B : PointedLipschitz X₀ X) :
    ((T.toPointedLipschitz.comp f).comp B).lipschitzSummingENorm (𝕜 := 𝕜) p ≤
      ‖T‖ₑ * f.lipschitzSummingENorm (𝕜 := 𝕜) p * ‖B‖ₑ := by
  rw [lipschitzSummingENorm_def]
  refine iSup_le fun N ↦ iSup_le fun x ↦ iSup_le fun y ↦ ?_
  have hmap : ENNReal.ofReal ((∑ k : Fin N,
      ‖((T.toPointedLipschitz.comp f).comp B) (x k) -
        ((T.toPointedLipschitz.comp f).comp B) (y k)‖ ^ p) ^ (1 / p)) ≤
      ‖T‖ₑ * ENNReal.ofReal ((∑ k : Fin N, ‖f (B (x k)) - f (B (y k))‖ ^ p) ^ (1 / p)) := by
    rw [← _root_.ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg T)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt : ∀ k : Fin N, ‖T (f (B (x k))) - T (f (B (y k)))‖ ^ p ≤
        ‖T‖ ^ p * ‖f (B (x k)) - f (B (y k))‖ ^ p := fun k ↦ by
      rw [← Real.mul_rpow (norm_nonneg T) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (by rw [← map_sub]; exact T.le_opNorm _) hp.le
    calc (∑ k : Fin N, ‖((T.toPointedLipschitz.comp f).comp B) (x k) -
          ((T.toPointedLipschitz.comp f).comp B) (y k)‖ ^ p) ^ (1 / p)
        ≤ (∑ k : Fin N, ‖T‖ ^ p * ‖f (B (x k)) - f (B (y k))‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_le_sum fun k _ ↦ by
                simpa only [comp_apply, ContinuousLinearMap.toPointedLipschitz_apply] using hpt k)
              (one_div_nonneg.2 hp.le)
      _ = ‖T‖ * (∑ k : Fin N, ‖f (B (x k)) - f (B (y k))‖ ^ p) ^ (1 / p) := by
          rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg T) _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity), ← Real.rpow_mul (norm_nonneg T),
            mul_one_div_cancel hp.ne', Real.rpow_one]
  have hf_bd := rpow_sum_map_le_lipschitzSummingENorm_mul (𝕜 := 𝕜) hp f
    (fun k ↦ B (x k)) (fun k ↦ B (y k))
  have hweak : ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p (fun k ↦ B (x k)) (fun k ↦ B (y k))) ≤
      ‖B‖ₑ * ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) := by
    rw [← _root_.ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg B)]
    exact ENNReal.ofReal_le_ofReal (weakLipLpNorm_comp_le hp B x y)
  refine ENNReal.div_le_of_le_mul ?_
  calc ENNReal.ofReal ((∑ k : Fin N, ‖((T.toPointedLipschitz.comp f).comp B) (x k) -
        ((T.toPointedLipschitz.comp f).comp B) (y k)‖ ^ p) ^ (1 / p))
      ≤ ‖T‖ₑ * ENNReal.ofReal ((∑ k : Fin N, ‖f (B (x k)) - f (B (y k))‖ ^ p) ^ (1 / p)) := hmap
    _ ≤ ‖T‖ₑ * (f.lipschitzSummingENorm (𝕜 := 𝕜) p *
          ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p (fun k ↦ B (x k)) (fun k ↦ B (y k)))) := by
          gcongr
    _ ≤ ‖T‖ₑ * (f.lipschitzSummingENorm (𝕜 := 𝕜) p *
          (‖B‖ₑ * ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y))) := by gcongr
    _ = ‖T‖ₑ * f.lipschitzSummingENorm (𝕜 := 𝕜) p * ‖B‖ₑ *
          ENNReal.ofReal (weakLipLpNorm (𝕜 := 𝕜) p x y) := by ring

theorem lowerSemicontinuous_lipschitzSummingENorm {𝕜 : Type u} [RCLike 𝕜] {p : ℝ} (hp : 0 < p)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X] [NormedAddCommGroup E] :
    LowerSemicontinuous (lipschitzSummingENorm (𝕜 := 𝕜) p : PointedLipschitz X E → ℝ≥0∞) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_or_ne c ∞ with rfl | hc
  · convert isClosed_univ; ext f; simp
  have hpre : (lipschitzSummingENorm (𝕜 := 𝕜) p : PointedLipschitz X E → ℝ≥0∞) ⁻¹' Set.Iic c =
      ⋂ (N : ℕ) (x : Fin N → X) (y : Fin N → X),
        {f : PointedLipschitz X E | (∑ k : Fin N, ‖f (x k) - f (y k)‖ ^ p) ^ (1 / p) ≤
          c.toReal * weakLipLpNorm (𝕜 := 𝕜) p x y} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
    conv_lhs => rw [← ENNReal.ofReal_toReal hc]
    exact lipschitzSummingENorm_le_ofReal_iff (𝕜 := 𝕜) hp ENNReal.toReal_nonneg
  rw [hpre]
  refine isClosed_iInter fun N ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_le ?_ continuous_const
  refine Continuous.rpow_const (continuous_finsetSum _ fun k _ ↦ ?_) fun _ ↦ Or.inr (by positivity)
  have hev : ∀ z : X, Continuous (fun f : PointedLipschitz X E ↦ f z) := fun z ↦
    continuous_iff_continuousAt.2 fun f ↦ Metric.continuousAt_iff.2 fun ε hε ↦ by
      rcases eq_or_ne (dist z 0) 0 with hz0 | hz0
      · refine ⟨1, one_pos, fun {g} _ ↦ ?_⟩
        have hz : z = 0 := dist_eq_zero.1 hz0
        simpa [hz] using hε
      · refine ⟨ε / dist z 0, div_pos hε (lt_of_le_of_ne dist_nonneg (Ne.symm hz0)),
            fun {g} hg ↦ ?_⟩
        have hdiff := (g - f).dist_apply_le_mul z 0
        simp only [sub_apply, map_zero, dist_zero_right] at hdiff
        calc dist (g z) (f z) = ‖g z - f z‖ := dist_eq_norm _ _
          _ ≤ ‖g - f‖ * dist z 0 := hdiff
          _ < (ε / dist z 0) * dist z 0 :=
              mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hg)
                (lt_of_le_of_ne dist_nonneg (Ne.symm hz0))
          _ = ε := div_mul_cancel₀ ε hz0
  exact (((hev (x k)).sub (hev (y k))).norm).rpow_const fun _ ↦ Or.inr hp.le

/-- Farmer–Johnson linear inclusion (`π_p^{Lip_0}(T) ≤ π_p(T)` for `1 ≤ p < ∞`):
every continuous linear dual `φ ∈ B_{E^*}` lies in `B_{Lip_0(E, 𝕜)}`. -/
theorem lipschitzSummingENorm_toPointedLipschitz_le_summingENorm {𝕜 : Type u} [RCLike 𝕜]
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    T.toPointedLipschitz.lipschitzSummingENorm (𝕜 := 𝕜) p ≤
      T.summingENorm (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rcases eq_or_ne (T.summingENorm (ENNReal.ofReal p)) ∞ with htop | hfin
  · rw [htop]; exact le_top
  rw [← ENNReal.ofReal_toReal hfin]
  rw [lipschitzSummingENorm_le_ofReal_iff (𝕜 := 𝕜) hp_pos ENNReal.toReal_nonneg]
  intro N x y
  have hsum := (ContinuousLinearMap.summingENorm_le_ofReal_iff ENNReal.toReal_nonneg).1
    (ENNReal.ofReal_toReal hfin).symm.le N (fun k ↦ x k - y k)
  have hlhs : (∑ k : Fin N, ‖T.toPointedLipschitz (x k) - T.toPointedLipschitz (y k)‖ ^ p) ^
      (1 / p) = ‖WithLp.toLp (ENNReal.ofReal p) (fun k : Fin N ↦ T (x k - y k))‖ := by
    rw [PiLp.norm_eq_sum (p := ENNReal.ofReal p) (by rwa [ENNReal.toReal_ofReal hp_pos.le]),
      ENNReal.toReal_ofReal hp_pos.le]
    simp only [ContinuousLinearMap.toPointedLipschitz_apply, map_sub]
  have hweak : TauCeti.weakLpNorm (𝕜 := 𝕜) (ENNReal.ofReal p) (fun k : Fin N ↦ x k - y k) ≤
      weakLipLpNorm (𝕜 := 𝕜) p x y := by
    rw [TauCeti.weakLpNorm_le_iff_unitBall]
    intro φ hφ
    have hφ_norm : ‖φ.toPointedLipschitz‖ ≤ 1 := by
      simpa [ContinuousLinearMap.norm_toPointedLipschitz] using hφ
    have hle := rpow_sum_le_weakLipLpNorm (𝕜 := 𝕜) hp_pos x y hφ_norm
    have hnorm : ‖WithLp.toLp (ENNReal.ofReal p) (fun k : Fin N ↦ φ (x k - y k))‖ =
        (∑ k : Fin N, ‖φ.toPointedLipschitz (x k) - φ.toPointedLipschitz (y k)‖ ^ p) ^
          (1 / p) := by
      rw [PiLp.norm_eq_sum (p := ENNReal.ofReal p) (by rwa [ENNReal.toReal_ofReal hp_pos.le]),
        ENNReal.toReal_ofReal hp_pos.le]
      simp only [ContinuousLinearMap.toPointedLipschitz_apply, map_sub]
    exact hnorm ▸ hle
  calc (∑ k : Fin N, ‖T.toPointedLipschitz (x k) - T.toPointedLipschitz (y k)‖ ^ p) ^ (1 / p)
      = ‖WithLp.toLp (ENNReal.ofReal p) (fun k : Fin N ↦ T (x k - y k))‖ := hlhs
    _ ≤ (T.summingENorm (ENNReal.ofReal p)).toReal *
          TauCeti.weakLpNorm (𝕜 := 𝕜) (ENNReal.ofReal p) (fun k : Fin N ↦ x k - y k) := hsum
    _ ≤ (T.summingENorm (ENNReal.ofReal p)).toReal * weakLipLpNorm (𝕜 := 𝕜) p x y :=
        mul_le_mul_of_nonneg_left hweak ENNReal.toReal_nonneg

end LipschitzSumming

/-! ### 2. Lipschitz $p$-Factorable Operators ($\Gamma_p^{\mathrm{Lip}_0}$, Achour–Tiaiba 2024) -/

section LipschitzFactorable

/-- Extended Lipschitz $p$-factorable gauge `γ_p^{Lip_0}(f) ∈ [0, ∞]` (Achour–Tiaiba 2024):
infimum of `‖h‖ₑ * ‖R‖ₑ` over all measure spaces `(Ω, μ)` in `Type (max u v w)` and factorizations
`κ_E ∘ f = R ∘ h` with `h : PointedLipschitz X (Lp 𝕜 p μ)` and `R : Lp 𝕜 p μ →L[𝕜] E^{**}`. -/
def lipschitzFactorableENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (h : PointedLipschitz X (Lp 𝕜 p μ)) (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)),
    (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f = R.toPointedLipschitz.comp h ∧
      c = ‖h‖ₑ * ‖R‖ₑ}

theorem lipschitzFactorableENorm_def {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) :
    f.lipschitzFactorableENorm (𝕜 := 𝕜) p =
      sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (h : PointedLipschitz X (Lp 𝕜 p μ)) (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)),
        (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f = R.toPointedLipschitz.comp h ∧
          c = ‖h‖ₑ * ‖R‖ₑ} := by
  rfl

theorem lipschitzFactorableENorm_le_of_factorization {𝕜 : Type u} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E)
    {Ω : Type (max u v w)} [MeasurableSpace Ω] (μ : Measure Ω)
    (h : PointedLipschitz X (Lp 𝕜 p μ)) (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    (hfac : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f = R.toPointedLipschitz.comp h) :
    f.lipschitzFactorableENorm (𝕜 := 𝕜) p ≤ ‖h‖ₑ * ‖R‖ₑ :=
  sInf_le ⟨Ω, inferInstance, μ, h, R, hfac, rfl⟩

theorem enorm_le_lipschitzFactorableENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) :
    ‖f‖ₑ ≤ f.lipschitzFactorableENorm (𝕜 := 𝕜) p := by
  refine le_sInf ?_
  rintro _ ⟨Ω, ms, μ, h, R, hfac, rfl⟩
  rw [← _root_.ofReal_norm, ← _root_.ofReal_norm, ← _root_.ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg h)]
  refine ENNReal.ofReal_le_ofReal ((f.norm_le_iff (mul_nonneg (norm_nonneg h) (norm_nonneg R))).2
    fun x y ↦ ?_)
  rw [dist_eq_norm]
  calc ‖f x - f y‖ = ‖inclusionInDoubleDualLi 𝕜 (f x - f y)‖ :=
        ((inclusionInDoubleDualLi 𝕜).norm_map _).symm
    _ = ‖R (h x) - R (h y)‖ := by
        have hx := congrArg (fun φ : PointedLipschitz X _ ↦ φ x) hfac
        have hy := congrArg (fun φ : PointedLipschitz X _ ↦ φ y) hfac
        simp only [comp_apply, ContinuousLinearMap.toPointedLipschitz_apply] at hx hy
        rw [map_sub]
        exact congrArg norm (by
          change inclusionInDoubleDual 𝕜 E (f x) - inclusionInDoubleDual 𝕜 E (f y) = _
          rw [hx, hy])
    _ ≤ ‖R‖ * ‖h x - h y‖ := by rw [← map_sub]; exact R.le_opNorm _
    _ ≤ ‖R‖ * (‖h‖ * dist x y) := by
        gcongr; simpa [dist_eq_norm] using h.dist_apply_le_mul x y
    _ = ‖h‖ * ‖R‖ * dist x y := by ring

@[simp]
theorem lipschitzFactorableENorm_zero {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (0 : PointedLipschitz X E).lipschitzFactorableENorm (𝕜 := 𝕜) p = 0 := by
  let Ω : Type (max u v w) := ULift.{max u v w} PUnit
  let _ : MeasurableSpace Ω := ⊤
  let μ : Measure Ω := Measure.dirac ⟨PUnit.unit⟩
  refine le_antisymm ?_ bot_le
  simpa using lipschitzFactorableENorm_le_of_factorization (𝕜 := 𝕜) p (0 : PointedLipschitz X E)
    μ (0 : PointedLipschitz X (Lp 𝕜 p μ)) (0 : Lp 𝕜 p μ →L[𝕜] _) (by ext; simp)

private lemma lipschitzFactorableENorm_smul_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : PointedLipschitz X E) :
    (c • f).lipschitzFactorableENorm (𝕜 := 𝕜) p ≤ ‖c‖ₑ * f.lipschitzFactorableENorm (𝕜 := 𝕜) p := by
  refine le_mul_sInf_of_forall_le
    (fun hc ↦ by rw [eNorm_eq_zero.mp hc, zero_smul, lipschitzFactorableENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, h, R, hfac, rfl⟩
  have hfac' : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp (c • f) =
      (c • R).toPointedLipschitz.comp h := by
    ext x ψ
    have hx := DFunLike.congr_fun (congrArg (fun φ : PointedLipschitz X _ ↦ φ x) hfac) ψ
    simpa using congrArg (c * ·) hx
  calc (c • f).lipschitzFactorableENorm (𝕜 := 𝕜) p ≤ ‖h‖ₑ * ‖c • R‖ₑ :=
        lipschitzFactorableENorm_le_of_factorization (𝕜 := 𝕜) p (c • f) μ h (c • R) hfac'
    _ = ‖c‖ₑ * (‖h‖ₑ * ‖R‖ₑ) := by rw [eNorm_smul, mul_left_comm]

@[simp]
theorem lipschitzFactorableENorm_smul {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : PointedLipschitz X E) :
    (c • f).lipschitzFactorableENorm (𝕜 := 𝕜) p = ‖c‖ₑ * f.lipschitzFactorableENorm (𝕜 := 𝕜) p := by
  by_cases hc : c = 0
  · simp [hc]
  refine le_antisymm (lipschitzFactorableENorm_smul_le p c f) ?_
  calc ‖c‖ₑ * f.lipschitzFactorableENorm (𝕜 := 𝕜) p
      = ‖c‖ₑ * (c⁻¹ • (c • f)).lipschitzFactorableENorm (𝕜 := 𝕜) p := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * (c • f).lipschitzFactorableENorm (𝕜 := 𝕜) p) := by
        gcongr; exact lipschitzFactorableENorm_smul_le p c⁻¹ (c • f)
    _ = (‖c‖ₑ * ‖c⁻¹‖ₑ) * (c • f).lipschitzFactorableENorm (𝕜 := 𝕜) p := (mul_assoc _ _ _).symm
    _ = (c • f).lipschitzFactorableENorm (𝕜 := 𝕜) p := by
        rw [← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

theorem lipschitzFactorableENorm_comp_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X₀ X : Type v} {E E₀ : Type w} [MetricSpace X₀] [Zero X₀] [NormedAddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    (A : E →L[𝕜] E₀) (f : PointedLipschitz X E) (B : PointedLipschitz X₀ X) :
    (A.toPointedLipschitz.comp (f.comp B)).lipschitzFactorableENorm (𝕜 := 𝕜) p ≤
      ‖A‖ₑ * f.lipschitzFactorableENorm (𝕜 := 𝕜) p * ‖B‖ₑ := by
  rw [mul_right_comm]
  refine le_mul_sInf_of_forall_le
    (fun hAB ↦ ?_) (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) ?_
  · rcases mul_eq_zero.mp hAB with hA | hB
    · have hA0 : A = 0 := eNorm_eq_zero.mp hA
      subst hA0
      have hzero : ((0 : E →L[𝕜] E₀).toPointedLipschitz.comp (f.comp B)) = 0 := by ext; simp
      rw [hzero, lipschitzFactorableENorm_zero]
    · have hB0 : B = 0 := eNorm_eq_zero.mp hB
      subst hB0
      have hzero : (A.toPointedLipschitz.comp (f.comp (0 : PointedLipschitz X₀ X))) = 0 := by
        ext; simp
      rw [hzero, lipschitzFactorableENorm_zero]
  · rintro _ ⟨Ω, ms, μ, h, R, hfac, rfl⟩
    let h' : PointedLipschitz X₀ (Lp 𝕜 p μ) := h.comp B
    let R' : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E₀) := (bidualMap A).comp R
    have hfac' : (inclusionInDoubleDual 𝕜 E₀).toPointedLipschitz.comp
        (A.toPointedLipschitz.comp (f.comp B)) = R'.toPointedLipschitz.comp h' := by
      ext x ψ
      have hx := DFunLike.congr_fun
        (congrArg (fun φ : PointedLipschitz X _ ↦ φ (B x)) hfac) (ψ.comp A)
      simpa [h', R', bidualMap] using hx
    calc (A.toPointedLipschitz.comp (f.comp B)).lipschitzFactorableENorm (𝕜 := 𝕜) p
        ≤ ‖h'‖ₑ * ‖R'‖ₑ := lipschitzFactorableENorm_le_of_factorization p _ μ h' R' hfac'
      _ ≤ (‖h‖ₑ * ‖B‖ₑ) * (‖bidualMap A‖ₑ * ‖R‖ₑ) :=
          mul_le_mul' (NormedSpace.enorm_comp_le h B) (ContinuousLinearMap.opENorm_comp_le _ _)
      _ ≤ (‖h‖ₑ * ‖B‖ₑ) * (‖A‖ₑ * ‖R‖ₑ) := by gcongr; exact enorm_bidualMap_le A
      _ = ‖A‖ₑ * ‖B‖ₑ * (‖h‖ₑ * ‖R‖ₑ) := by ring

/-- Linear-composition bound: if $T : F \to E$ is linear and $h \in \mathrm{Lip}_0(X, F)$, then
$\gamma_p^{\mathrm{Lip}_0}(T \circ h) \le \gamma_p(T)\,\mathrm{Lip}(h)$. -/
theorem lipschitzFactorableENorm_comp_toPointedLipschitz_le {𝕜 : Type u} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {X F : Type v} {E : Type w}
    [MetricSpace X] [Zero X] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : F →L[𝕜] E) (h : PointedLipschitz X F) :
    (T.toPointedLipschitz.comp h).lipschitzFactorableENorm (𝕜 := 𝕜) p ≤
      T.factorableENorm p * ‖h‖ₑ := by
  rw [mul_comm, ContinuousLinearMap.factorableENorm_def]
  refine le_mul_sInf_of_forall_le (fun hh ↦ ?_) eNorm_ne_top ?_
  · have hh0 : h = 0 := eNorm_eq_zero.mp hh
    subst hh0
    have hzero : T.toPointedLipschitz.comp (0 : PointedLipschitz X F) = 0 := by ext; simp
    rw [hzero, lipschitzFactorableENorm_zero]
  · rintro _ ⟨Ω, ms, μ, S, R, hfac, rfl⟩
    let h' : PointedLipschitz X (Lp 𝕜 p μ) := S.toPointedLipschitz.comp h
    have hfac' : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp
        (T.toPointedLipschitz.comp h) = R.toPointedLipschitz.comp h' := by
      ext x ψ
      have hx := DFunLike.congr_fun hfac (h x)
      simpa [h'] using DFunLike.congr_fun hx ψ
    calc (T.toPointedLipschitz.comp h).lipschitzFactorableENorm (𝕜 := 𝕜) p
        ≤ ‖h'‖ₑ * ‖R‖ₑ := lipschitzFactorableENorm_le_of_factorization p _ μ h' R hfac'
      _ ≤ (‖S.toPointedLipschitz‖ₑ * ‖h‖ₑ) * ‖R‖ₑ := by
          gcongr; exact NormedSpace.enorm_comp_le _ _
      _ = ‖h‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := by
          rw [NormedSpace.enorm_toPointedLipschitz]; ring

/-- Composition-ideal comparison for $p = 2$:
$\gamma_2^{\mathrm{Lip}_0}(f) \le \|f\|_{\Gamma_2 \circ \mathrm{Lip}_0}$. -/
theorem lipschitzFactorableENorm_two_le_compPointedLipschitz {𝕜 : Type u} [RCLike 𝕜]
    {X E : Type v} [NormedAddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E) :
    f.lipschitzFactorableENorm (𝕜 := 𝕜) 2 ≤
      (BanachOperatorIdeal.factorableTwo 𝕜).compPointedLipschitzENorm f := by
  rw [BanachOperatorIdeal.compPointedLipschitzENorm_def]
  refine le_sInf ?_
  rintro _ ⟨F, _, _, _, S, h, hfac, hle⟩
  rw [hfac]
  calc (S.toPointedLipschitz.comp h).lipschitzFactorableENorm (𝕜 := 𝕜) 2
      ≤ S.factorableENorm 2 * ‖h‖ₑ :=
        lipschitzFactorableENorm_comp_toPointedLipschitz_le (𝕜 := 𝕜) 2 S h
    _ = (BanachOperatorIdeal.factorableTwo 𝕜).enorm S * ‖h‖ₑ := by
        rw [BanachOperatorIdeal.factorableTwo_enorm]
    _ ≤ _ := hle

end LipschitzFactorable

/-! ### 3. Lipschitz $p$-Integral Operators ($\mathcal{I}_p^{\mathrm{Lip}_0}$) -/

section LipschitzIntegral

/-- Extended Lipschitz $p$-integral gauge $i_p^{\mathrm{Lip}_0}(f) \in [0, \infty]$
(Achour–Rueda–Yahi 2017): infimum of `‖A‖ₑ * ‖R‖ₑ` over all probability spaces `(Ω, μ)` in
`Type (max u v w)` and factorizations `κ_E ∘ f = R ∘ J_{∞, p} ∘ A` with
`A : PointedLipschitz X (Lp 𝕜 ∞ μ)` and `R : Lp 𝕜 p μ →L[𝕜] E^{**}`. -/
def lipschitzIntegralENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (A : PointedLipschitz X (Lp 𝕜 ∞ μ))
    (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)),
    (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f =
      R.toPointedLipschitz.comp ((Lp.inftyToLp 𝕜 p μ).toPointedLipschitz.comp A) ∧
      c = ‖A‖ₑ * ‖R‖ₑ}

theorem lipschitzIntegralENorm_def {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) :
    f.lipschitzIntegralENorm (𝕜 := 𝕜) p =
      sInf {c : ℝ≥0∞ | ∃ (Ω : Type (max u v w)) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (A : PointedLipschitz X (Lp 𝕜 ∞ μ))
        (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)),
        (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f =
          R.toPointedLipschitz.comp ((Lp.inftyToLp 𝕜 p μ).toPointedLipschitz.comp A) ∧
          c = ‖A‖ₑ * ‖R‖ₑ} := by
  rfl

theorem lipschitzIntegralENorm_le_of_factorization {𝕜 : Type u} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E)
    {Ω : Type (max u v w)} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : PointedLipschitz X (Lp 𝕜 ∞ μ))
    (R : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
    (hfac : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f =
      R.toPointedLipschitz.comp ((Lp.inftyToLp 𝕜 p μ).toPointedLipschitz.comp A)) :
    f.lipschitzIntegralENorm (𝕜 := 𝕜) p ≤ ‖A‖ₑ * ‖R‖ₑ :=
  sInf_le ⟨Ω, inferInstance, μ, inferInstance, A, R, hfac, rfl⟩

/-- The Lipschitz $p$-integral gauge dominates the Lipschitz $p$-factorable gauge. -/
theorem lipschitzFactorableENorm_le_lipschitzIntegralENorm {𝕜 : Type u} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) :
    f.lipschitzFactorableENorm (𝕜 := 𝕜) p ≤ f.lipschitzIntegralENorm (𝕜 := 𝕜) p := by
  refine le_sInf ?_
  rintro _ ⟨Ω, ms, μ, hprob, A, R, hfac, rfl⟩
  let h : PointedLipschitz X (Lp 𝕜 p μ) := (Lp.inftyToLp 𝕜 p μ).toPointedLipschitz.comp A
  have hh : ‖h‖ₑ ≤ ‖A‖ₑ := by
    calc ‖h‖ₑ ≤ ‖(Lp.inftyToLp 𝕜 p μ).toPointedLipschitz‖ₑ * ‖A‖ₑ :=
          NormedSpace.enorm_comp_le _ _
      _ = ‖Lp.inftyToLp 𝕜 p μ‖ₑ * ‖A‖ₑ := by rw [NormedSpace.enorm_toPointedLipschitz]
      _ ≤ 1 * ‖A‖ₑ := by gcongr; exact Lp.enorm_inftyToLp_le (𝕜 := 𝕜) (p := p) μ
      _ = ‖A‖ₑ := one_mul _
  calc f.lipschitzFactorableENorm (𝕜 := 𝕜) p ≤ ‖h‖ₑ * ‖R‖ₑ :=
        lipschitzFactorableENorm_le_of_factorization p f μ h R hfac
    _ ≤ ‖A‖ₑ * ‖R‖ₑ := by gcongr

theorem enorm_le_lipschitzIntegralENorm {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) :
    ‖f‖ₑ ≤ f.lipschitzIntegralENorm (𝕜 := 𝕜) p :=
  (enorm_le_lipschitzFactorableENorm p f).trans
    (lipschitzFactorableENorm_le_lipschitzIntegralENorm p f)

@[simp]
theorem lipschitzIntegralENorm_zero {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (0 : PointedLipschitz X E).lipschitzIntegralENorm (𝕜 := 𝕜) p = 0 := by
  let Ω : Type (max u v w) := ULift.{max u v w} PUnit
  let _ : MeasurableSpace Ω := ⊤
  let μ : Measure Ω := Measure.dirac ⟨PUnit.unit⟩
  refine le_antisymm ?_ bot_le
  simpa using lipschitzIntegralENorm_le_of_factorization (𝕜 := 𝕜) p (0 : PointedLipschitz X E)
    μ (0 : PointedLipschitz X (Lp 𝕜 ∞ μ)) (0 : Lp 𝕜 p μ →L[𝕜] _) (by ext; simp)

private lemma lipschitzIntegralENorm_smul_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : PointedLipschitz X E) :
    (c • f).lipschitzIntegralENorm (𝕜 := 𝕜) p ≤ ‖c‖ₑ * f.lipschitzIntegralENorm (𝕜 := 𝕜) p := by
  refine le_mul_sInf_of_forall_le
    (fun hc ↦ by rw [eNorm_eq_zero.mp hc, zero_smul, lipschitzIntegralENorm_zero])
    eNorm_ne_top ?_
  rintro _ ⟨Ω, ms, μ, hprob, A, R, hfac, rfl⟩
  have hfac' : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp (c • f) =
      (c • R).toPointedLipschitz.comp ((Lp.inftyToLp 𝕜 p μ).toPointedLipschitz.comp A) := by
    ext x ψ
    have hx := DFunLike.congr_fun (congrArg (fun φ : PointedLipschitz X _ ↦ φ x) hfac) ψ
    simpa using congrArg (c * ·) hx
  calc (c • f).lipschitzIntegralENorm (𝕜 := 𝕜) p ≤ ‖A‖ₑ * ‖c • R‖ₑ :=
        lipschitzIntegralENorm_le_of_factorization (𝕜 := 𝕜) p (c • f) μ A (c • R) hfac'
    _ = ‖c‖ₑ * (‖A‖ₑ * ‖R‖ₑ) := by rw [eNorm_smul, mul_left_comm]

@[simp]
theorem lipschitzIntegralENorm_smul {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (c : 𝕜) (f : PointedLipschitz X E) :
    (c • f).lipschitzIntegralENorm (𝕜 := 𝕜) p = ‖c‖ₑ * f.lipschitzIntegralENorm (𝕜 := 𝕜) p := by
  by_cases hc : c = 0
  · simp [hc]
  refine le_antisymm (lipschitzIntegralENorm_smul_le p c f) ?_
  calc ‖c‖ₑ * f.lipschitzIntegralENorm (𝕜 := 𝕜) p
      = ‖c‖ₑ * (c⁻¹ • (c • f)).lipschitzIntegralENorm (𝕜 := 𝕜) p := by rw [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * (c • f).lipschitzIntegralENorm (𝕜 := 𝕜) p) := by
        gcongr; exact lipschitzIntegralENorm_smul_le p c⁻¹ (c • f)
    _ = (‖c‖ₑ * ‖c⁻¹‖ₑ) * (c • f).lipschitzIntegralENorm (𝕜 := 𝕜) p := (mul_assoc _ _ _).symm
    _ = (c • f).lipschitzIntegralENorm (𝕜 := 𝕜) p := by
        rw [← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- Ideal composition inequality for the Lipschitz $p$-integral gauge. -/
theorem lipschitzIntegralENorm_comp_le {𝕜 : Type u} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X₀ X : Type v} {E E₀ : Type w} [MetricSpace X₀] [Zero X₀] [NormedAddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    (T : E →L[𝕜] E₀) (f : PointedLipschitz X E) (B : PointedLipschitz X₀ X) :
    (T.toPointedLipschitz.comp (f.comp B)).lipschitzIntegralENorm (𝕜 := 𝕜) p ≤
      ‖T‖ₑ * f.lipschitzIntegralENorm (𝕜 := 𝕜) p * ‖B‖ₑ := by
  rw [mul_right_comm]
  refine le_mul_sInf_of_forall_le
    (fun hTB ↦ ?_) (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) ?_
  · rcases mul_eq_zero.mp hTB with hT | hB
    · have hT0 : T = 0 := eNorm_eq_zero.mp hT
      subst hT0
      have hzero : ((0 : E →L[𝕜] E₀).toPointedLipschitz.comp (f.comp B)) = 0 := by ext; simp
      rw [hzero, lipschitzIntegralENorm_zero]
    · have hB0 : B = 0 := eNorm_eq_zero.mp hB
      subst hB0
      have hzero : (T.toPointedLipschitz.comp (f.comp (0 : PointedLipschitz X₀ X))) = 0 := by
        ext; simp
      rw [hzero, lipschitzIntegralENorm_zero]
  · rintro _ ⟨Ω, ms, μ, hprob, A, R, hfac, rfl⟩
    let A' : PointedLipschitz X₀ (Lp 𝕜 ∞ μ) := A.comp B
    let R' : Lp 𝕜 p μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E₀) := (bidualMap T).comp R
    have hfac' : (inclusionInDoubleDual 𝕜 E₀).toPointedLipschitz.comp
        (T.toPointedLipschitz.comp (f.comp B)) =
        R'.toPointedLipschitz.comp ((Lp.inftyToLp 𝕜 p μ).toPointedLipschitz.comp A') := by
      ext x ψ
      have hx := DFunLike.congr_fun
        (congrArg (fun φ : PointedLipschitz X _ ↦ φ (B x)) hfac) (ψ.comp T)
      simpa [A', R', bidualMap] using hx
    calc (T.toPointedLipschitz.comp (f.comp B)).lipschitzIntegralENorm (𝕜 := 𝕜) p
        ≤ ‖A'‖ₑ * ‖R'‖ₑ := lipschitzIntegralENorm_le_of_factorization p _ μ A' R' hfac'
      _ ≤ (‖A‖ₑ * ‖B‖ₑ) * (‖bidualMap T‖ₑ * ‖R‖ₑ) :=
          mul_le_mul' (NormedSpace.enorm_comp_le A B) (ContinuousLinearMap.opENorm_comp_le _ _)
      _ ≤ (‖A‖ₑ * ‖B‖ₑ) * (‖T‖ₑ * ‖R‖ₑ) := by gcongr; exact enorm_bidualMap_le T
      _ = ‖T‖ₑ * ‖B‖ₑ * (‖A‖ₑ * ‖R‖ₑ) := by ring

/-- Exponent antitonicity: if $1 \le p \le q \le \infty$, then
$i_q^{\mathrm{Lip}_0}(f) \le i_p^{\mathrm{Lip}_0}(f)$. -/
theorem lipschitzIntegralENorm_anti {𝕜 : Type u} [RCLike 𝕜]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    {X : Type v} {E : Type w} [MetricSpace X] [Zero X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : PointedLipschitz X E) :
    f.lipschitzIntegralENorm (𝕜 := 𝕜) q ≤ f.lipschitzIntegralENorm (𝕜 := 𝕜) p := by
  refine le_sInf ?_
  rintro _ ⟨Ω, ms, μ, hprob, A, R, hfac, rfl⟩
  let R' : Lp 𝕜 q μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) := R.comp (Lp.lpToLp 𝕜 hpq μ)
  have hfac' : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp f =
      R'.toPointedLipschitz.comp ((Lp.inftyToLp 𝕜 q μ).toPointedLipschitz.comp A) := by
    ext x ψ
    have hcomp := congrArg (fun L : Lp 𝕜 ∞ μ →L[𝕜] Lp 𝕜 p μ ↦ R (L (A x)) ψ)
      (Lp.lpToLp_comp_inftyToLp (𝕜 := 𝕜) hpq μ)
    have hx := DFunLike.congr_fun (congrArg (fun φ : PointedLipschitz X _ ↦ φ x) hfac) ψ
    simp only [comp_apply, ContinuousLinearMap.toPointedLipschitz_apply, R'] at hx ⊢
    exact hx.trans hcomp.symm
  have hR' : ‖R'‖ₑ ≤ ‖R‖ₑ := by
    calc ‖R'‖ₑ ≤ ‖R‖ₑ * ‖Lp.lpToLp 𝕜 hpq μ‖ₑ := ContinuousLinearMap.opENorm_comp_le _ _
      _ ≤ ‖R‖ₑ * 1 := by gcongr; exact Lp.enorm_lpToLp_le (𝕜 := 𝕜) hpq μ
      _ = ‖R‖ₑ := mul_one _
  calc f.lipschitzIntegralENorm (𝕜 := 𝕜) q ≤ ‖A‖ₑ * ‖R'‖ₑ :=
        lipschitzIntegralENorm_le_of_factorization q f μ A R' hfac'
    _ ≤ ‖A‖ₑ * ‖R‖ₑ := by gcongr

/-- Linear-composition bound: if $T : F \to E$ is linear and $h \in \mathrm{Lip}_0(X, F)$, then
$i_p^{\mathrm{Lip}_0}(T \circ h) \le i_p(T)\,\mathrm{Lip}(h)$. -/
theorem lipschitzIntegralENorm_comp_toPointedLipschitz_le {𝕜 : Type u} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {X F : Type v} {E : Type w}
    [MetricSpace X] [Zero X] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : F →L[𝕜] E) (h : PointedLipschitz X F) :
    (T.toPointedLipschitz.comp h).lipschitzIntegralENorm (𝕜 := 𝕜) p ≤
      T.integralOpENorm p * ‖h‖ₑ := by
  rw [mul_comm, ContinuousLinearMap.integralOpENorm_def]
  refine le_mul_sInf_of_forall_le (fun hh ↦ ?_) eNorm_ne_top ?_
  · have hh0 : h = 0 := eNorm_eq_zero.mp hh
    subst hh0
    have hzero : T.toPointedLipschitz.comp (0 : PointedLipschitz X F) = 0 := by ext; simp
    rw [hzero, lipschitzIntegralENorm_zero]
  · rintro _ ⟨Ω, ms, μ, hprob, S, R, hfac, rfl⟩
    let A' : PointedLipschitz X (Lp 𝕜 ∞ μ) := S.toPointedLipschitz.comp h
    have hfac' : (inclusionInDoubleDual 𝕜 E).toPointedLipschitz.comp
        (T.toPointedLipschitz.comp h) =
        R.toPointedLipschitz.comp ((Lp.inftyToLp 𝕜 p μ).toPointedLipschitz.comp A') := by
      ext x ψ
      have hx := DFunLike.congr_fun hfac (h x)
      simpa [A'] using DFunLike.congr_fun hx ψ
    calc (T.toPointedLipschitz.comp h).lipschitzIntegralENorm (𝕜 := 𝕜) p
        ≤ ‖A'‖ₑ * ‖R‖ₑ := lipschitzIntegralENorm_le_of_factorization p _ μ A' R hfac'
      _ ≤ (‖S.toPointedLipschitz‖ₑ * ‖h‖ₑ) * ‖R‖ₑ := by
          gcongr; exact NormedSpace.enorm_comp_le _ _
      _ = ‖h‖ₑ * (‖S‖ₑ * ‖R‖ₑ) := by
          rw [NormedSpace.enorm_toPointedLipschitz]; ring

end LipschitzIntegral

end PointedLipschitz

namespace BanachLipschitzIdeal

/-- The Farmer–Johnson Banach Lipschitz ideal $[\Pi_p^{\mathrm{Lip}_0}, \pi_p^{\mathrm{Lip}_0}]$
of Lipschitz $p$-summing maps ($1 \le p < \infty$). -/
def lipschitzSumming (𝕜 : Type u) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p) :
    BanachLipschitzIdeal.{u, v} 𝕜 :=
  BanachLipschitzIdeal.ofLowerSemicontinuous
    (fun f ↦ f.lipschitzSummingENorm (𝕜 := 𝕜) p)
    (fun f₁ f₂ ↦ PointedLipschitz.lipschitzSummingENorm_add_le hp f₁ f₂)
    (fun c f ↦ PointedLipschitz.lipschitzSummingENorm_smul (zero_lt_one.trans_le hp) c f)
    (fun f ↦ PointedLipschitz.enorm_le_lipschitzSummingENorm (zero_lt_one.trans_le hp) f)
    (fun h y ↦ PointedLipschitz.lipschitzSummingENorm_smulRight (zero_lt_one.trans_le hp) h y)
    (fun T f h ↦
      PointedLipschitz.lipschitzSummingENorm_comp_le (zero_lt_one.trans_le hp) T f h)
    (fun _ _ ↦ PointedLipschitz.lowerSemicontinuous_lipschitzSummingENorm
      (zero_lt_one.trans_le hp))

@[simp]
theorem lipschitzSumming_enorm (𝕜 : Type u) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p)
    {X E : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : PointedLipschitz X E) :
    (lipschitzSumming 𝕜 hp).enorm f = f.lipschitzSummingENorm (𝕜 := 𝕜) p := by
  exact ofLowerSemicontinuous_enorm _ _ _ _ _ _ _ f

end BanachLipschitzIdeal

end NormedSpace
