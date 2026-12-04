/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DispersiveStrichartz.AbstractKeelTao
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ScatteringDispersionEstimates.ChristKiselev
import PaperLib.Analysis.ScatteringDispersionEstimates.RetardedStrichartz
import PaperLib.Analysis.ScatteringDispersionEstimates.Strichartz
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LaplacianSymbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.PhaseGroup

/-!
# Retarded Duhamel Integral, Decoupled Inhomogeneous Strichartz, and Picard Contraction

This module formalizes the retarded Duhamel operator and inhomogeneous Strichartz theory for
abstract dispersive propagators `P : DispersivePropagator μ σ` on `L²(X, μ)`:

1. **Retarded Duhamel Integral Operator (`duhamelOp`)**:
   Defines `duhamelOp P t₀ F t = ∫ s in t₀..t, P.op(t) (P.op(s)* (F s))` together with algebraic
   laws (`duhamelOp_def`, `duhamelOp_self`, `duhamelOp_zero`, `duhamelOp_add`, `duhamelOp_smul`,
   `duhamelOp_neg`, `duhamelOp_sub`).
2. **Christ–Kiselev Causal Truncation & Two-Pair Retarded Inhomogeneous Strichartz Estimate**:
   * `nonEndpoint_retarded_christKiselev`: discrete causal-truncation operator bound (`p < q`,
     `1 ≤ p`, `1 ≤ r₁`, `r₂' ≠ 0`) lifting full-domain bilinear/integral bounds to retarded
     integrals `∫ s in I ∩ Iio t, U(t) (U(s)* (F s))` via `TauCeti.christKiselev_retarded_le`.
   * `nonEndpoint_retarded_duhamel`: decoupled two-pair retarded inhomogeneous Strichartz
     estimate `‖duhamelOp P t₀ F‖_{L^{q₁}(I) L^{r₁}_x} ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}_x}` for all
     non-endpoint Strichartz admissible pairs `(q₁, r₁)` (`2 < q₁ ≤ ∞`, `r₁ < ∞`) and `(q₂, r₂)`
     (`2 < q₂ ≤ ∞`).
3. **Banach Contraction Local Well-Posedness, Stability, Blow-Up Alternative & 3D Witness**:
   * `picardContraction_subcritical_nls_abstract`: abstract fixed-point existence and uniqueness in
     closed Strichartz balls via `ContractingWith.exists_fixedPoint'`.
   * `picardContraction_lip_initialData`: Lipschitz continuous dependence on the linear data `u₀`
     with sharp factor `(1 - K)⁻¹`.
   * `blowup_alternative_of_local_extension`: abstract blow-up alternative showing that a finite
     maximal existence time forces divergence of the resolution norm along `[t₀, T_max)`.
   * `schrodinger_retarded_duhamel_witness_3d`: non-degenerate 3D free-Schrödinger retarded
     Duhamel witness on a nonzero Gaussian forcing.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Complex TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology FourierTransform SchwartzMap

universe u

namespace PDE.DispersiveStrichartz

/-! ### 1. Retarded Duhamel Operator and Algebraic Laws -/

section DuhamelOperator

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {σ : ℝ}

/-- The **retarded Duhamel integral operator** associated with a dispersive propagator `P` and
basepoint `t₀ : ℝ`:
`duhamelOp P t₀ F t = ∫ s in t₀..t, P.op(t) (P.op(s)* (F s))`. -/
def duhamelOp (P : DispersivePropagator μ σ) (t₀ : ℝ) (F : ℝ → Lp ℂ 2 μ) (t : ℝ) :
    Lp ℂ 2 μ :=
  ∫ s in t₀..t, (P.op t ∘L (P.op s).adjoint) (F s)

/-- Definitional unfolding of `PDE.DispersiveStrichartz.duhamelOp`. -/
theorem duhamelOp_def (P : DispersivePropagator μ σ) (t₀ : ℝ) (F : ℝ → Lp ℂ 2 μ) (t : ℝ) :
    duhamelOp P t₀ F t = ∫ s in t₀..t, (P.op t ∘L (P.op s).adjoint) (F s) := by
  rfl

/-- The retarded Duhamel integral vanishes at the basepoint `t = t₀`. -/
@[simp]
theorem duhamelOp_self (P : DispersivePropagator μ σ) (t₀ : ℝ) (F : ℝ → Lp ℂ 2 μ) :
    duhamelOp P t₀ F t₀ = 0 := by
  simp [duhamelOp_def]

/-- The retarded Duhamel operator maps the zero forcing to zero. -/
@[simp]
theorem duhamelOp_zero (P : DispersivePropagator μ σ) (t₀ t : ℝ) :
    duhamelOp P t₀ (0 : ℝ → Lp ℂ 2 μ) t = 0 := by
  simp [duhamelOp_def]

/-- Additivity of `duhamelOp` under interval integrability of both integrands. -/
theorem duhamelOp_add (P : DispersivePropagator μ σ) (t₀ : ℝ) {F G : ℝ → Lp ℂ 2 μ} {t : ℝ}
    (hF : IntervalIntegrable (fun s ↦ (P.op t ∘L (P.op s).adjoint) (F s)) volume t₀ t)
    (hG : IntervalIntegrable (fun s ↦ (P.op t ∘L (P.op s).adjoint) (G s)) volume t₀ t) :
    duhamelOp P t₀ (F + G) t = duhamelOp P t₀ F t + duhamelOp P t₀ G t := by
  simp only [duhamelOp_def, Pi.add_apply, map_add]
  exact intervalIntegral.integral_add hF hG

/-- Complex scalar homogeneity of `duhamelOp`. -/
theorem duhamelOp_smul (P : DispersivePropagator μ σ) (t₀ : ℝ) (c : ℂ) (F : ℝ → Lp ℂ 2 μ)
    (t : ℝ) :
    duhamelOp P t₀ (c • F) t = c • duhamelOp P t₀ F t := by
  simp only [duhamelOp_def, Pi.smul_apply, map_smul]
  exact intervalIntegral.integral_smul c _

/-- Negation compatibility of `duhamelOp`. -/
theorem duhamelOp_neg (P : DispersivePropagator μ σ) (t₀ : ℝ) (F : ℝ → Lp ℂ 2 μ) (t : ℝ) :
    duhamelOp P t₀ (-F) t = -duhamelOp P t₀ F t := by
  simp only [duhamelOp_def, Pi.neg_apply, map_neg]
  exact intervalIntegral.integral_neg

/-- Subtractivity of `duhamelOp` under interval integrability of both integrands. -/
theorem duhamelOp_sub (P : DispersivePropagator μ σ) (t₀ : ℝ) {F G : ℝ → Lp ℂ 2 μ} {t : ℝ}
    (hF : IntervalIntegrable (fun s ↦ (P.op t ∘L (P.op s).adjoint) (F s)) volume t₀ t)
    (hG : IntervalIntegrable (fun s ↦ (P.op t ∘L (P.op s).adjoint) (G s)) volume t₀ t) :
    duhamelOp P t₀ (F - G) t = duhamelOp P t₀ F t - duhamelOp P t₀ G t := by
  simp only [duhamelOp_def, Pi.sub_apply, map_sub]
  exact intervalIntegral.integral_sub hF hG

end DuhamelOperator

/-! ### 2. Christ–Kiselev Causal Truncation and Two-Pair Retarded Inhomogeneous Strichartz -/

section RetardedStrichartz

/-- **Discrete Christ–Kiselev retarded causal truncation lemma**: if an operator family `U(t)` on
`L²(X, μ)` maps every measurable subset `A ⊆ I` into a bounded `L^{q₁}(I) L^{r₁}_x` norm via
`‖t ↦ ‖U(t) ∫_{A} U(s)* F(s) ds‖_{L^{r₁}}‖_{L^{q₁}(I)} ≤ M ‖F‖_{L^{p₂}(A) L^{r₂'}}` with
`1 ≤ p₂ < q₁ < ∞`, then the retarded integral `t ↦ U(t) ∫_{I ∩ (-∞, t)} U(s)* F(s) ds` is
bounded on `L^{q₁}(I) L^{r₁}_x` by `C(p₂, q₁) · M · ‖F‖_{L^{p₂}(I) L^{r₂'}}`. -/
theorem nonEndpoint_retarded_christKiselev {X : Type u} [MeasurableSpace X] {μ : Measure X}
    {p₂ q₁ : ℝ≥0} (hp₂ : 1 ≤ p₂) (hpq : p₂ < q₁) {r₁ r₂' : ℝ≥0∞}
    (hr₁ : 1 ≤ r₁) (hr₂' : r₂' ≠ 0) {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    {I : Set ℝ} (hI : MeasurableSet I) {F : ℝ → Lp ℂ 2 μ}
    (hF : AEStronglyMeasurable F volume)
    (hUF : IntegrableOn (fun s ↦ (U s).adjoint (F s)) I volume)
    {M : ℝ≥0∞}
    (hM : ∀ A : Set ℝ, MeasurableSet A → A ⊆ I →
      eLpNorm (fun t ↦ eLpNorm (U t (∫ s in A, (U s).adjoint (F s))) r₁ μ) q₁
          (volume.restrict I) ≤
        M * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict A)) :
    eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Set.Iio t, (U s).adjoint (F s))) r₁ μ) q₁
        (volume.restrict I) ≤
      (2 : ℝ≥0∞) ^ (-(1 / (p₂ : ℝ))) *
        (1 - (2 : ℝ≥0∞) ^ (-((1 / (p₂ : ℝ)) - 1 / (q₁ : ℝ))))⁻¹ * M *
        eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) :=
  TauCeti.christKiselev_retarded_le hp₂ hpq hr₁ hr₂' hU_meas hI hF hUF hM

/-- **Two-pair decoupled retarded inhomogeneous Strichartz estimate**: for any dispersive
propagator `P` with decay exponent `σ > 0`, any two non-endpoint Strichartz admissible pairs
`(q₁, r₁)` (`2 < q₁ ≤ ∞`, `r₁ < ∞`) and `(q₂, r₂)` (`2 < q₂ ≤ ∞`) with Hölder conjugates
`(p₂, q₂)` and `(r₂', r₂)`, there exists `C : ℝ≥0` such that on every measurable order-connected
time domain `I ⊆ ℝ` with basepoint `t₀ ∈ I`,
`‖duhamelOp P t₀ F‖_{L^{q₁}(I) L^{r₁}(μ)} ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}(μ)}`. -/
theorem nonEndpoint_retarded_duhamel {X : Type u} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {σ : ℝ} (P : DispersivePropagator μ σ)
    (hU_adj : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ (P.op t).adjoint (G t)) volume)
    {q₁ r₁ : ℝ≥0∞} (hq₁ : 2 < q₁) (hr₁_top : r₁ ≠ ∞)
    (hadm₁ : TauCeti.IsStrichartzAdmissible σ q₁ r₁)
    {p₂ q₂ r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) [p₂.HolderConjugate q₂] [r₂'.HolderConjugate r₂]
    (hadm₂ : TauCeti.IsStrichartzAdmissible σ q₂ r₂) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), MeasurableSet I → I.OrdConnected → ∀ t₀ ∈ I,
      ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F volume →
      IntegrableOn (fun s ↦ (P.op s).adjoint (F s)) I volume →
      eLpNorm (fun t ↦ eLpNorm (duhamelOp P t₀ F t) r₁ μ) q₁ (volume.restrict I) ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
  obtain ⟨C, hC⟩ := P.hasDispersiveDecay.exists_eLpNorm_mixed_retarded_intervalIntegral_le
    P.stronglyMeasurable_apply hU_adj hq₁ hr₁_top hadm₁ (p₂ := p₂) (r₂' := r₂') hq₂ hadm₂
  exact ⟨C, fun I hI hI_ord t₀ ht₀ F hF hPF ↦ hC I hI hI_ord t₀ ht₀ F hF hPF⟩

end RetardedStrichartz

/-! ### 3. Abstract Banach Contraction Local Well-Posedness, Blow-Up Alternative, and 3D Witness -/

section PicardContraction

/-- **Abstract Banach contraction fixed-point theorem on closed Strichartz balls**: given any
complete metric/Banach space `E`, initial datum contribution `u₀ ∈ E`, nonlinear Duhamel map
`Φ : E → E`, ball radius `R : ℝ` with `0 ≤ R`, and contraction factor `K : ℝ≥0` with `K < 1`
such that `‖u₀‖ ≤ (1 - K) * R` and `Φ` is `K`-Lipschitz on `Metric.closedBall (0 : E) R` with
`Φ 0 = 0`, the nonlinear integral equation `u = u₀ + Φ u` admits a unique solution `u` inside
`Metric.closedBall (0 : E) R`. -/
theorem picardContraction_subcritical_nls_abstract {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {R : ℝ} (hR : 0 ≤ R) {K : ℝ≥0} (hK : K < 1)
    {u₀ : E} {Φ : E → E}
    (hu₀ : ‖u₀‖ ≤ (1 - (K : ℝ)) * R) (hΦ0 : Φ 0 = 0)
    (hΦ_lip : ∀ u ∈ Metric.closedBall (0 : E) R, ∀ v ∈ Metric.closedBall (0 : E) R,
      ‖Φ u - Φ v‖ ≤ (K : ℝ) * ‖u - v‖) :
    ∃! u ∈ Metric.closedBall (0 : E) R, u = u₀ + Φ u := by
  let S : Set E := Metric.closedBall (0 : E) R
  let T : E → E := fun u ↦ u₀ + Φ u
  have hS_closed : IsClosed S := Metric.isClosed_closedBall
  have hS_maps : Set.MapsTo T S S := by
    intro u hu
    have hu_mem : u ∈ S := hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have hΦu : ‖Φ u‖ ≤ (K : ℝ) * R := by
      have h1 := hΦ_lip u hu_mem 0 (Metric.mem_closedBall_self hR)
      rw [hΦ0, sub_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hu K.coe_nonneg)
    calc ‖u₀ + Φ u‖
        ≤ ‖u₀‖ + ‖Φ u‖ := norm_add_le u₀ (Φ u)
      _ ≤ (1 - (K : ℝ)) * R + (K : ℝ) * R := add_le_add hu₀ hΦu
      _ = R := by ring
  have hT_contr : ContractingWith K (hS_maps.restrict T S S) := by
    refine ⟨hK, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    change dist (u₀ + Φ u) (u₀ + Φ v) ≤ (K : ℝ) * dist u v
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
    exact hΦ_lip u hu v hv
  obtain ⟨u, hu_mem, hu_fix, _, _⟩ := hT_contr.exists_fixedPoint' hS_closed.isComplete
    hS_maps (Metric.mem_closedBall_self hR) (edist_ne_top _ _)
  refine ⟨u, ⟨hu_mem, hu_fix.symm⟩, fun v ⟨hv_mem, hv_eq⟩ ↦ ?_⟩
  have hv_fix : Function.IsFixedPt (hS_maps.restrict T S S) ⟨v, hv_mem⟩ :=
    Subtype.ext hv_eq.symm
  have hu_fix' : Function.IsFixedPt (hS_maps.restrict T S S) ⟨u, hu_mem⟩ :=
    Subtype.ext hu_fix
  exact congrArg Subtype.val
    ((hT_contr.eq_or_edist_eq_top_of_fixedPoints hv_fix hu_fix').resolve_right (edist_ne_top _ _))

/-- **Lipschitz data-to-solution stability** for Duhamel fixed points in closed Strichartz balls:
if `u = u₀ + Φ u` and `v = v₀ + Φ v` lie in `Metric.closedBall (0 : E) R` where `Φ` is
`K`-Lipschitz with `K < 1`, then `‖u - v‖ ≤ (1 - K)⁻¹ * ‖u₀ - v₀‖`. -/
theorem picardContraction_lip_initialData {E : Type*} [NormedAddCommGroup E]
    {R : ℝ} {K : ℝ≥0} (hK : K < 1) {u₀ v₀ u v : E} {Φ : E → E}
    (hu_mem : u ∈ Metric.closedBall (0 : E) R) (hv_mem : v ∈ Metric.closedBall (0 : E) R)
    (hu_eq : u = u₀ + Φ u) (hv_eq : v = v₀ + Φ v)
    (hΦ_lip : ∀ w₁ ∈ Metric.closedBall (0 : E) R, ∀ w₂ ∈ Metric.closedBall (0 : E) R,
      ‖Φ w₁ - Φ w₂‖ ≤ (K : ℝ) * ‖w₁ - w₂‖) :
    ‖u - v‖ ≤ (1 - (K : ℝ))⁻¹ * ‖u₀ - v₀‖ := by
  have h1K : 0 < 1 - (K : ℝ) := sub_pos.2 (by exact_mod_cast hK)
  have hdiff : u - v = (u₀ - v₀) + (Φ u - Φ v) := by
    conv_lhs => rw [hu_eq, hv_eq]
    abel
  have htri : ‖u - v‖ ≤ ‖u₀ - v₀‖ + (K : ℝ) * ‖u - v‖ := by
    calc ‖u - v‖ = ‖(u₀ - v₀) + (Φ u - Φ v)‖ := by rw [hdiff]
      _ ≤ ‖u₀ - v₀‖ + ‖Φ u - Φ v‖ := norm_add_le _ _
      _ ≤ ‖u₀ - v₀‖ + (K : ℝ) * ‖u - v‖ := by gcongr; exact hΦ_lip u hu_mem v hv_mem
  have hmul : (1 - (K : ℝ)) * ‖u - v‖ ≤ ‖u₀ - v₀‖ := by linarith
  calc ‖u - v‖ = (1 - (K : ℝ))⁻¹ * ((1 - (K : ℝ)) * ‖u - v‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1K.ne', one_mul]
    _ ≤ (1 - (K : ℝ))⁻¹ * ‖u₀ - v₀‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 h1K.le)

/-- **Abstract blow-up alternative for local well-posedness**: suppose a maximal lifespan
`T_max > t₀` is defined as the supremum of existence times `T` for which `ExistsUpTo T` holds, where
from any time `t ∈ [t₀, T_max)` with bounded state norm `N t ≤ M` local Picard contraction extends
existence past `t + δ(M)` with `δ(M) > 0`. Then `N` cannot remain bounded along `[t₀, T_max)`:
for every `M : ℝ`, there exists `t ∈ [t₀, T_max)` with `M < N t`. -/
theorem blowup_alternative_of_local_extension {t₀ T_max : ℝ} (hT : t₀ < T_max)
    {ExistsUpTo : ℝ → Prop} {N : ℝ → ℝ}
    (hmax : ∀ T : ℝ, ExistsUpTo T → T ≤ T_max)
    (hext : ∀ M : ℝ, ∃ δ > 0, ∀ t ∈ Set.Ico t₀ T_max, N t ≤ M → ExistsUpTo (t + δ)) :
    ∀ M : ℝ, ∃ t ∈ Set.Ico t₀ T_max, M < N t := by
  intro M
  by_contra hbdd
  push Not at hbdd
  obtain ⟨δ, hδ_pos, hδ⟩ := hext M
  let t : ℝ := max t₀ (T_max - δ / 2)
  have ht_ge : t₀ ≤ t := le_max_left _ _
  have ht_lt : t < T_max := max_lt hT (by linarith)
  have hex : ExistsUpTo (t + δ) := hδ t ⟨ht_ge, ht_lt⟩ (hbdd t ⟨ht_ge, ht_lt⟩)
  have hle : t + δ ≤ T_max := hmax (t + δ) hex
  have ht_sub : T_max - δ / 2 ≤ t := le_max_right _ _
  linarith

private def schrodinger3dGaussian : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  SchwartzMap.gaussian (b := Real.pi) (by simpa using Real.pi_pos)

private def schrodinger3dDatum : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  schrodinger3dGaussian.toLp 2

private def schrodinger3dForcing : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
  (Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ schrodinger3dDatum

private lemma schrodinger3d_adjoint_apply_meas
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    AEStronglyMeasurable
      (fun t ↦ ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op t).adjoint v)
      volume := by
  have heq : (fun t : ℝ ↦
      ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op t).adjoint v) =
      fun t : ℝ ↦ TauCeti.schrodingerPropagator ℂ (-t) v := funext fun t ↦ by
    rw [schrodingerDispersivePropagator_op, TauCeti.schrodingerPropagator_def,
      TauCeti.adjoint_phasePropagator]
  rw [heq]
  exact ((TauCeti.continuous_phasePropagator_apply
    (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ) TauCeti.laplacianSymbol v).comp
    continuous_neg).aestronglyMeasurable

private lemma schrodinger3d_sin_integral_nonneg (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ ∫ s in (0 : ℝ)..1, Real.sin (a * s) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.cos (a * t) / a) (Real.sin (a * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * s) * a) s :=
        (Real.hasDerivAt_cos (a * s)).comp s (by simpa using (hasDerivAt_id s).const_mul a)
      convert (h1.neg).div_const a using 1
      field_simp [ha_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (a * t)).intervalIntegrable 0 1)]
    have hcos : Real.cos a ≤ 1 := Real.cos_le_one a
    have hval : -Real.cos (a * 1) / a - -Real.cos (a * 0) / a = (1 - Real.cos a) / a := by
      simp [Real.cos_zero]; ring
    rw [hval]
    exact div_nonneg (sub_nonneg.2 hcos) ha_pos.le

private lemma schrodinger3d_gaussian_fourier_ae :
    (⇑(𝓕 schrodinger3dDatum : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) := by
  have h1 : (⇑(𝓕 schrodinger3dDatum : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      𝓕 (schrodinger3dGaussian : EuclideanSpace ℝ (Fin 3) → ℂ) :=
    (schrodinger3dGaussian.integrable (μ := volume)).coeFn_fourier_toLp
      (schrodinger3dGaussian.memLp 2 volume)
  filter_upwards [h1] with ξ hξ
  rw [hξ, show (schrodinger3dGaussian : EuclideanSpace ℝ (Fin 3) → ℂ) =
      fun v ↦ Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) from
    funext fun v ↦ SchwartzMap.gaussian_apply _ v]
  rw [fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  congr 1; field_simp [hpi]

private lemma schrodinger3d_realExp_integrable :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)) volume := by
  let E := EuclideanSpace ℝ (Fin 3)
  let g₂ : 𝓢(E, ℂ) := SchwartzMap.gaussian (b := (2 * Real.pi : ℝ)) (by simp [Real.pi_pos])
  have hnorm : (fun ξ : E ↦ Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)) = fun ξ : E ↦ ‖g₂ ξ‖ := by
    ext ξ
    rw [SchwartzMap.gaussian_apply]
    have harg : (-(↑(2 * Real.pi) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 =
        ((-2 * Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal]
  rw [hnorm]
  exact (g₂.integrable (μ := volume)).norm

private lemma schrodinger3d_im_inner_eq (s : ℝ) :
    Complex.im ⟪schrodinger3dDatum,
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
          schrodinger3dDatum⟫_ℂ =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) *
        Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let P := schrodingerDispersivePropagator E
  have hadj_def : (P.op s).adjoint schrodinger3dDatum =
      Lp.fourierMultiplierCLM ℂ
        ((TauCeti.memLp_phaseSymbol TauCeti.laplacianSymbol (-s)).toLp _) schrodinger3dDatum := by
    rw [schrodingerDispersivePropagator_op, TauCeti.schrodingerPropagator_def,
      TauCeti.adjoint_phasePropagator, TauCeti.phasePropagator_def]
  rw [show ((schrodingerDispersivePropagator E).op s).adjoint schrodinger3dDatum =
      (P.op s).adjoint schrodinger3dDatum from rfl,
    hadj_def, Lp.inner_fourierMultiplierCLM_apply]
  have hintegrand_ae :
      (fun ξ : E ↦ ((TauCeti.memLp_phaseSymbol TauCeti.laplacianSymbol (-s)).toLp _) ξ *
          ⟪(𝓕 schrodinger3dDatum : Lp ℂ 2 (volume : Measure E)) ξ,
            (𝓕 schrodinger3dDatum : Lp ℂ 2 (volume : Measure E)) ξ⟫_ℂ) =ᵐ[volume]
        fun ξ : E ↦ Complex.exp (((4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) *
          (Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2) : ℂ) := by
    filter_upwards [(TauCeti.memLp_phaseSymbol TauCeti.laplacianSymbol (-s)).coeFn_toLp,
      schrodinger3d_gaussian_fourier_ae] with ξ hm hξ
    rw [hm, TauCeti.phaseSymbol_apply, TauCeti.laplacianSymbol_apply, hξ]
    have hphase : (-s) * -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) = 4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 := by ring
    rw [hphase, inner_self_eq_norm_sq_to_K]
    congr 1
    have harg : -(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-Real.pi * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hexp_sq : ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) ^ 2 =
        ((Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, sq, ← Real.exp_add]
      congr 2; ring
    rw [harg, Complex.norm_exp_ofReal]
    exact hexp_sq
  rw [integral_congr_ae hintegrand_ae]
  have hint_c : Integrable (fun ξ : E ↦
      Complex.exp (((4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I) *
        (Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2) : ℂ)) volume := by
    refine schrodinger3d_realExp_integrable.mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_c]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Complex.imCLM_apply]
  rw [mul_comm, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, mul_comm]

private lemma schrodinger3d_forcing_integrable :
    Integrable (fun s ↦
      ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
        (schrodinger3dForcing s)) volume := by
  let P := schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))
  have hrew : (fun s ↦ (P.op s).adjoint (schrodinger3dForcing s)) =
      (Set.Ioo (0 : ℝ) 1).indicator fun s ↦ (P.op s).adjoint schrodinger3dDatum := by
    ext s; by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1 <;> simp [schrodinger3dForcing, hs]
  rw [hrew, integrable_indicator_iff measurableSet_Ioo]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; simp)
    (schrodinger3d_adjoint_apply_meas schrodinger3dDatum).restrict ‖schrodinger3dDatum‖
    (ae_of_all _ fun s ↦ ?_)
  have hadj : ‖(P.op s).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map, schrodingerDispersivePropagator_op,
      TauCeti.schrodingerPropagator_def]
    exact TauCeti.norm_phasePropagator_le TauCeti.laplacianSymbol s
  exact ((P.op s).adjoint.le_of_opNorm_le hadj schrodinger3dDatum).trans_eq (one_mul _)

private lemma schrodinger3d_intervalIntegral_adjoint_eq :
    ∫ s in (0 : ℝ)..1,
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
          (schrodinger3dForcing s) =
      ∫ s in (0 : ℝ)..1,
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
          schrodinger3dDatum := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hne1 : ∀ᵐ s ∂volume, (s : ℝ) ≠ 1 := ae_iff.2 (by simp)
  filter_upwards [hne1] with s hs_ne hs_ioc
  have hs_ioo : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hs_ne⟩
  exact congrArg
    ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
    (Set.indicator_of_mem hs_ioo (fun _ ↦ schrodinger3dDatum))

private lemma schrodinger3d_continuous_adjoint_apply
    (f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    Continuous (fun s : ℝ ↦
      ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint f₀) := by
  have heq : (fun s : ℝ ↦
      ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint f₀) =
      fun s : ℝ ↦ TauCeti.schrodingerPropagator ℂ (-s) f₀ := funext fun s ↦ by
    rw [schrodingerDispersivePropagator_op, TauCeti.schrodingerPropagator_def,
      TauCeti.adjoint_phasePropagator]
  rw [heq]
  exact (TauCeti.continuous_phasePropagator_apply (E := EuclideanSpace ℝ (Fin 3)) (F := ℂ)
    TauCeti.laplacianSymbol f₀).comp continuous_neg

private lemma schrodinger3d_inner_intervalIntegral_eq
    (g : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hg : IntervalIntegrable g volume 0 1)
    (f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ⟪f₀, ∫ s in (0 : ℝ)..1, g s⟫_ℂ = ∫ s in (0 : ℝ)..1, ⟪f₀, g s⟫_ℂ := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact (integral_inner (hg.1) f₀).symm

private lemma schrodinger3d_duhamel_comm_op1 :
    duhamelOp (schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))) 0
        schrodinger3dForcing 1 =
      ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1)
        (∫ s in (0 : ℝ)..1,
          ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
            (schrodinger3dForcing s)) := by
  rw [duhamelOp_def]
  exact ((schrodingerDispersivePropagator
      (EuclideanSpace ℝ (Fin 3))).op 1).intervalIntegral_comp_comm
    schrodinger3d_forcing_integrable.intervalIntegrable

private lemma schrodinger3d_op1_inner_eq
    (x : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ⟪((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1) schrodinger3dDatum,
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1) x⟫_ℂ =
      ⟪schrodinger3dDatum, x⟫_ℂ := by
  rw [schrodingerDispersivePropagator_op, TauCeti.schrodingerPropagator_def]
  exact TauCeti.inner_phasePropagator_apply TauCeti.laplacianSymbol 1 schrodinger3dDatum x

private lemma schrodinger3d_inner_duhamel_eq :
    ⟪((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1) schrodinger3dDatum,
        duhamelOp (schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))) 0
          schrodinger3dForcing 1⟫_ℂ =
      ∫ s in (0 : ℝ)..1, ⟪schrodinger3dDatum,
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
          schrodinger3dDatum⟫_ℂ := by
  have hint_adj : IntervalIntegrable
      (fun s : ℝ ↦
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
          schrodinger3dDatum)
      volume 0 1 :=
    (schrodinger3d_continuous_adjoint_apply schrodinger3dDatum).intervalIntegrable 0 1
  calc ⟪((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1) schrodinger3dDatum,
          duhamelOp (schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))) 0
            schrodinger3dForcing 1⟫_ℂ
      = ⟪((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1) schrodinger3dDatum,
          ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1)
            (∫ s in (0 : ℝ)..1,
              ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
                (schrodinger3dForcing s))⟫_ℂ := by
        rw [schrodinger3d_duhamel_comm_op1]
    _ = ⟪schrodinger3dDatum,
          ∫ s in (0 : ℝ)..1,
            ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
              (schrodinger3dForcing s)⟫_ℂ :=
        schrodinger3d_op1_inner_eq _
    _ = ⟪schrodinger3dDatum,
          ∫ s in (0 : ℝ)..1,
            ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
              schrodinger3dDatum⟫_ℂ := by
        rw [schrodinger3d_intervalIntegral_adjoint_eq]
    _ = ∫ s in (0 : ℝ)..1, ⟪schrodinger3dDatum,
          ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
            schrodinger3dDatum⟫_ℂ :=
        schrodinger3d_inner_intervalIntegral_eq _ hint_adj schrodinger3dDatum

private lemma schrodinger3d_im_inner_integral_eq :
    Complex.im ⟪((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op 1)
          schrodinger3dDatum,
        duhamelOp (schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))) 0
          schrodinger3dForcing 1⟫_ℂ =
      ∫ s in (0 : ℝ)..1, Complex.im ⟪schrodinger3dDatum,
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
          schrodinger3dDatum⟫_ℂ := by
  have hcont_re : Continuous (fun s : ℝ ↦
      ⟪schrodinger3dDatum,
        ((schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))).op s).adjoint
          schrodinger3dDatum⟫_ℂ) :=
    (innerSL (𝕜 := ℂ) schrodinger3dDatum).continuous.comp
      (schrodinger3d_continuous_adjoint_apply schrodinger3dDatum)
  rw [schrodinger3d_inner_duhamel_eq]
  exact (intervalIntegral.intervalIntegral_im (hcont_re.intervalIntegrable 0 1)).symm

private lemma schrodinger3d_im_duhamel_eq :
    let E := EuclideanSpace ℝ (Fin 3)
    let P := schrodingerDispersivePropagator E
    Complex.im ⟪(P.op 1) schrodinger3dDatum, duhamelOp P 0 schrodinger3dForcing 1⟫_ℂ =
      ∫ ξ : E,
        (∫ s in (0 : ℝ)..1, Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) *
          Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2) := by
  intro E P
  rw [schrodinger3d_im_inner_integral_eq]
  simp_rw [schrodinger3d_im_inner_eq]
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    rw [isFiniteMeasure_restrict, Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
  have hprod_int : Integrable (Function.uncurry fun (s : ℝ) (ξ : E) ↦
      Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) * Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) := by
    have hdom : Integrable (fun p : ℝ × E ↦ (1 : ℝ) * Real.exp (-2 * Real.pi * ‖p.2‖ ^ 2))
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod schrodinger3d_realExp_integrable
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun ⟨s, ξ⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, one_mul, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (Real.abs_sin_le_one _)
  rw [MeasureTheory.intervalIntegral_integral_swap hprod_int]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ intervalIntegral.integral_mul_const _ _)

private lemma schrodinger3d_duhamel_ne_zero :
    duhamelOp (schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))) 0
      schrodinger3dForcing 1 ≠ 0 := by
  intro h0
  let E := EuclideanSpace ℝ (Fin 3)
  let P := schrodingerDispersivePropagator E
  have him_zero : ∫ ξ : E,
      (∫ s in (0 : ℝ)..1, Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) *
        Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2) = 0 := by
    rw [← schrodinger3d_im_duhamel_eq, h0, inner_zero_right, Complex.zero_im]
  let h : E → ℝ := fun ξ ↦
    (∫ s in (0 : ℝ)..1, Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) *
      Real.exp (-2 * Real.pi * ‖ξ‖ ^ 2)
  have hh_nonneg : ∀ ξ : E, 0 ≤ h ξ := fun ξ ↦ by
    dsimp only [h]
    refine mul_nonneg ?_ (Real.exp_nonneg _)
    have hrew : (fun s : ℝ ↦ Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)) =
        fun s : ℝ ↦ Real.sin ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * s) :=
      funext fun s ↦ by ring_nf
    rw [hrew]
    exact schrodinger3d_sin_integral_nonneg _ (by positivity)
  have hh_cont : Continuous h := by
    refine Continuous.mul ?_ (by fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (ξ : E) (s : ℝ) ↦ Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2))
      (by fun_prop) 0 1
  have hh_int : Integrable h volume := by
    refine schrodinger3d_realExp_integrable.mono' hh_cont.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg ξ)]
    refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
    have hle : ∫ s in (0 : ℝ)..1, Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) ≤
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun s : ℝ ↦
          Real.sin (4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2)).intervalIntegrable 0 1)
        intervalIntegrable_const fun s _ ↦ Real.sin_le_one _
    simpa using hle
  have hh_ae0 : h =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hh_nonneg) hh_int).1 him_zero
  have hh_eq0 : h = 0 := (hh_cont.ae_eq_iff_eq volume continuous_zero).1 hh_ae0
  let ξ₀ : E := (1 / (2 * Real.sqrt Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hξ₀_sq : 4 * Real.pi ^ 2 * ‖ξ₀‖ ^ 2 = Real.pi := by
    have hnorm : ‖ξ₀‖ = 1 / (2 * Real.sqrt Real.pi) := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [hnorm, div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_ne_zero]; ring
  have hξ₀_pos : 0 < h ξ₀ := by
    dsimp only [h]
    refine mul_pos ?_ (Real.exp_pos _)
    have hrew : (fun s : ℝ ↦ Real.sin (4 * Real.pi ^ 2 * s * ‖ξ₀‖ ^ 2)) =
        fun s : ℝ ↦ Real.sin (Real.pi * s) := funext fun s ↦ by
      congr 1; calc 4 * Real.pi ^ 2 * s * ‖ξ₀‖ ^ 2 = 4 * Real.pi ^ 2 * ‖ξ₀‖ ^ 2 * s := by ring
        _ = Real.pi * s := by rw [hξ₀_sq]
    rw [hrew]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.cos (Real.pi * t) / Real.pi)
          (Real.sin (Real.pi * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t))
          (-Real.sin (Real.pi * s) * Real.pi) s :=
        (Real.hasDerivAt_cos (Real.pi * s)).comp s
          (by simpa using (hasDerivAt_id s).const_mul Real.pi)
      convert (h1.neg).div_const Real.pi using 1; field_simp [Real.pi_ne_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (Real.pi * t)).intervalIntegrable 0 1)]
    rw [mul_one, mul_zero, Real.cos_pi, Real.cos_zero]
    have hval : -(-1) / Real.pi - -(1 : ℝ) / Real.pi = 2 / Real.pi := by ring
    rw [hval]
    exact div_pos two_pos Real.pi_pos
  exact hξ₀_pos.ne' (congrFun hh_eq0 ξ₀)

/-- **Concrete 3D non-degenerate retarded inhomogeneous Strichartz witness**: on
`EuclideanSpace ℝ (Fin 3)`, for the Schrödinger admissible pair `(q₁, r₁) = (4, 3)` (`p₂ = 4/3`,
`r₂' = 3/2`) and forcing `F(s) = 1_{(0, 1)}(s) • f₀` built from the nonzero Gaussian `f₀`, the
retarded Duhamel integral `duhamelOp (schrodingerDispersivePropagator E) 0 F` is nonvanishing at
`t = 1` and satisfies the finite mixed-norm `L⁴(ℝ) L³(ℝ³)` estimate. -/
theorem schrodinger_retarded_duhamel_witness_3d :
    ∃ (f₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (C : ℝ≥0),
      f₀ ≠ 0 ∧
      duhamelOp (schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))) 0
        ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ f₀) 1 ≠ 0 ∧
      eLpNorm (fun t ↦ eLpNorm
          (duhamelOp (schrodingerDispersivePropagator (EuclideanSpace ℝ (Fin 3))) 0
            ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ f₀) t) 3 volume)
          4 volume ≤
        C * eLpNorm (fun s ↦ eLpNorm
          (((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ f₀) s) (3 : ℝ≥0∞).conjExponent volume)
          (4 : ℝ≥0∞).conjExponent volume := by
  set E := EuclideanSpace ℝ (Fin 3)
  set P := schrodingerDispersivePropagator E
  have hdim : (Module.finrank ℝ E : ℝ) / 2 = (3 : ℕ) / 2 := by rw [finrank_euclideanSpace_fin]
  have hadm : TauCeti.IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) 4 3 := by
    rw [hdim]
    exact (isSchrodingerAdmissible_def 3 4 3).mp isSchrodingerAdmissible_three_four_three
  have hq : (2 : ℝ≥0∞) < 4 := by norm_num
  have hr : (3 : ℝ≥0∞) ≠ ∞ := by simp
  have hconj_q : (4 : ℝ≥0∞).conjExponent.HolderConjugate 4 :=
    (ENNReal.HolderConjugate.conjExponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).symm
  have hconj_r : (3 : ℝ≥0∞).conjExponent.HolderConjugate 3 :=
    (ENNReal.HolderConjugate.conjExponent (by norm_num : (1 : ℝ≥0∞) ≤ 3)).symm
  have hU_adj : ∀ G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ (P.op t).adjoint (G t)) volume := fun G hG ↦
    TauCeti.aestronglyMeasurable_clm_apply schrodinger3d_adjoint_apply_meas hG
  obtain ⟨C, hC⟩ := nonEndpoint_retarded_duhamel P hU_adj hq hr hadm
    (p₂ := (4 : ℝ≥0∞).conjExponent) (r₂' := (3 : ℝ≥0∞).conjExponent) hq hadm
  have hf₀_ne : schrodinger3dDatum ≠ 0 := gaussian_toLp_ne_zero E
  have hF_meas : AEStronglyMeasurable schrodinger3dForcing volume :=
    aestronglyMeasurable_const.indicator measurableSet_Ioo
  have hbound := hC Set.univ MeasurableSet.univ Set.ordConnected_univ 0 trivial
    schrodinger3dForcing hF_meas schrodinger3d_forcing_integrable.integrableOn
  rw [Measure.restrict_univ] at hbound
  exact ⟨schrodinger3dDatum, C, hf₀_ne, schrodinger3d_duhamel_ne_zero, hbound⟩

end PicardContraction

end PDE.DispersiveStrichartz

end
