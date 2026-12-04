module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceGreen
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannAtlas
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.Extension
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Chart Sobolev Calculus, Zero Extension, and Laplacian Chain Rule

Provides the Sobolev and `L^p` calculus needed to assemble the Neumann parametrix on a smooth
bounded domain `Ω ⊆ ℝ^N`:

1. **Bounded multiplication & zero extension**: `smulBddLpL`, `mulCptWkp2L` with weak gradient,
   weak Hessian, weak Laplacian, and `A`-trace Leibniz identities, and `mulExtZeroSpaceL`,
   `mulExtZeroCylL`, `mulExtZeroWkp2L` extending compactly supported functions by zero across
   artificial boundaries.
2. **Chart precomposition & Laplacian chain rule**: `compCovSpaceL`, `compCovCylL`,
   `chartPushforwardWkp2L`, and the second-order weak Laplacian chain rule on normal collar charts.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open PaperLib.Analysis.NonlinearParabolicRegularity (NormalCollarChart NormalCollarBounds)
open scoped ContDiff Distributions ENNReal Gradient NNReal InnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Bounded `L^p` Multiplication, `W^{2,p}` Cutoff Multiplication, Zero Extension -/

section BoundedMulAndExt

private lemma memLp_smul_of_ae_bound {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {p : ℝ≥0∞} {ψ : X → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hψm : AEStronglyMeasurable ψ μ) (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B)
    (u : Lp E p μ) :
    MemLp (fun x => ψ x • u x) p μ ∧
      eLpNorm (fun x => ψ x • u x) p μ ≤ ENNReal.ofReal B * eLpNorm u p μ := by
  have hasm : AEStronglyMeasurable (fun x => ψ x • u x) μ :=
    hψm.smul (Lp.aestronglyMeasurable u)
  have hle : eLpNorm (fun x => ψ x • u x) p μ ≤ ENNReal.ofReal B * eLpNorm u p μ := by
    calc eLpNorm (fun x => ψ x • u x) p μ
        ≤ eLpNorm (B • (u : X → E)) p μ := eLpNorm_mono_ae hasm (hψb.mono fun x hx => by
          rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg hB]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      _ = ‖B‖ₑ * eLpNorm u p μ := eLpNorm_const_smul B (u : X → E) p μ
      _ = ENNReal.ofReal B * eLpNorm u p μ := by rw [Real.eNorm_eq_ofReal hB]
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u)), hle⟩

/-- Multiplication of an `L^p` function by an a.e.-bounded measurable scalar weight `ψ`. -/
def smulBddLpL {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : X → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hψm : AEStronglyMeasurable ψ μ) (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) :
    Lp E p μ →L[ℝ] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_smul_of_ae_bound hB hψm hψb u).1.toLp (fun x => ψ x • u x)
      map_add' := fun u v => Lp.ext <| by
        filter_upwards [(memLp_smul_of_ae_bound hB hψm hψb (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_smul_of_ae_bound hB hψm hψb u).1.toLp _)
            ((memLp_smul_of_ae_bound hB hψm hψb v).1.toLp _),
          (memLp_smul_of_ae_bound hB hψm hψb u).1.coeFn_toLp,
          (memLp_smul_of_ae_bound hB hψm hψb v).1.coeFn_toLp, Lp.coeFn_add u v]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, smul_add]
      map_smul' := fun c u => Lp.ext <| by
        filter_upwards [(memLp_smul_of_ae_bound hB hψm hψb (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_smul_of_ae_bound hB hψm hψb u).1.toLp _),
          (memLp_smul_of_ae_bound hB hψm hψb u).1.coeFn_toLp, Lp.coeFn_smul c u]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_comm] }
    B fun u => by
      change ‖(memLp_smul_of_ae_bound hB hψm hψb u).1.toLp _‖ ≤ B * ‖u‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_smul_of_ae_bound hB hψm hψb u).1.coeFn_toLp]
      calc (eLpNorm (fun x => ψ x • u x) p μ).toReal
          ≤ (ENNReal.ofReal B * eLpNorm u p μ).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (Lp.eLpNorm_ne_top u))
              (memLp_smul_of_ae_bound hB hψm hψb u).2
        _ = B * (eLpNorm u p μ).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

theorem coeFn_smulBddLpL {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : X → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hψm : AEStronglyMeasurable ψ μ)
    (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) (u : Lp E p μ) :
    (smulBddLpL μ p hB hψm hψb u : X → E) =ᵐ[μ] fun x => ψ x • u x :=
  (memLp_smul_of_ae_bound hB hψm hψb u).1.coeFn_toLp

theorem opNorm_smulBddLpL_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : X → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hψm : AEStronglyMeasurable ψ μ)
    (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) :
    ‖smulBddLpL (E := E) μ p hB hψm hψb‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

theorem norm_smulBddLpL_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : X → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hψm : AEStronglyMeasurable ψ μ)
    (hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ B) (u : Lp E p μ) :
    ‖smulBddLpL μ p hB hψm hψb u‖ ≤ B * ‖u‖ :=
  ((smulBddLpL μ p hB hψm hψb).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (opNorm_smulBddLpL_le μ p hB hψm hψb) (norm_nonneg _))

/-- Any continuous compactly supported map on `ℝ^N` is uniformly bounded by a nonnegative real. -/
theorem exists_bound_of_hasCompactSupport_continuous {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin N) → E} (hf : Continuous f)
    (hcpt : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hcpt.isCompact.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _

private def mulCptWkp2Aux {N : ℕ} (U : Opens (Euc N)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (u : TauCeti.Wkp volume U p 2) : TauCeti.Wkp volume U p 2 :=
  (TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hψ hcpt u).choose

private lemma value_mulCptWkp2Aux {N : ℕ} (U : Opens (Euc N)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.Wkp.value 2 (mulCptWkp2Aux U p hψ hcpt u) : Euc N → ℝ) =ᵐ[volume.restrict U.1]
      fun x => ψ x * TauCeti.Wkp.value 2 u x :=
  (TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hψ hcpt u).choose_spec

private def mulCptWkp2Linear {N : ℕ} (U : Opens (Euc N)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) :
    TauCeti.Wkp volume U p 2 →ₗ[ℝ] TauCeti.Wkp volume U p 2 where
  toFun := mulCptWkp2Aux U p hψ hcpt
  map_add' u v := TauCeti.Wkp.ext 2 <| Lp.ext <| by
    rw [TauCeti.Wkp.value_add]
    filter_upwards [value_mulCptWkp2Aux U p hψ hcpt (u + v),
      Lp.coeFn_add (TauCeti.Wkp.value 2 (mulCptWkp2Aux U p hψ hcpt u))
        (TauCeti.Wkp.value 2 (mulCptWkp2Aux U p hψ hcpt v)),
      value_mulCptWkp2Aux U p hψ hcpt u, value_mulCptWkp2Aux U p hψ hcpt v,
      TauCeti.Wkp.value_add 2 u v ▸ Lp.coeFn_add (TauCeti.Wkp.value 2 u) (TauCeti.Wkp.value 2 v)]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c u := TauCeti.Wkp.ext 2 <| Lp.ext <| by
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    filter_upwards [value_mulCptWkp2Aux U p hψ hcpt (c • u),
      Lp.coeFn_smul c (TauCeti.Wkp.value 2 (mulCptWkp2Aux U p hψ hcpt u)),
      value_mulCptWkp2Aux U p hψ hcpt u,
      TauCeti.Wkp.value_smul 2 c u ▸ Lp.coeFn_smul c (TauCeti.Wkp.value 2 u)]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

private theorem exists_mulCptWkp2L {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) :
    ∃ T : TauCeti.Wkp volume U p 2 →L[ℝ] TauCeti.Wkp volume U p 2,
      ∀ u, T u = mulCptWkp2Linear U p hψ hcpt u := by
  let g := mulCptWkp2Linear U p hψ hcpt
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u x y hu hy => ?_,
    fun z => congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph _) z⟩
  obtain ⟨B, hB, hψB⟩ := exists_bound_of_hasCompactSupport_continuous hψ.continuous hcpt
  let M := smulBddLpL (E := ℝ) (volume.restrict U.1) p hB
    hψ.continuous.aestronglyMeasurable (ae_of_all _ hψB)
  have hval_eq' : ∀ z, TauCeti.Wkp.valueL 2 (g z) = M (TauCeti.Wkp.valueL 2 z) := fun z => by
    rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]; refine Lp.ext ?_
    filter_upwards [value_mulCptWkp2Aux U p hψ hcpt z,
      coeFn_smulBddLpL (volume.restrict U.1) p hB
        hψ.continuous.aestronglyMeasurable (ae_of_all _ hψB) (TauCeti.Wkp.value 2 z)] with w h1 h2
    change (TauCeti.Wkp.value 2 (mulCptWkp2Aux U p hψ hcpt z) : Euc N → ℝ) w = _
    rw [h1, h2, smul_eq_mul]
  have h1 : Tendsto (fun n => TauCeti.Wkp.valueL 2 (g (u n))) atTop
      (𝓝 (TauCeti.Wkp.valueL 2 (g x))) := by
    simp_rw [hval_eq']
    exact ((M.continuous.comp (TauCeti.Wkp.valueL (mu := volume) (Omega := U)
      (p := p) 2).continuous).tendsto x).comp hu
  have h2 := ((TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := p) 2).continuous.tendsto
    y).comp hy
  exact TauCeti.Wkp.ext 2 <| by
    rw [← TauCeti.Wkp.valueL_apply, ← TauCeti.Wkp.valueL_apply]; exact tendsto_nhds_unique h2 h1

/-- Continuous linear multiplication by a smooth compactly supported scalar function `ψ` on
`W^{2,p}(U)` for any open set `U ⊆ ℝ^N`. -/
def mulCptWkp2L {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) :
    TauCeti.Wkp volume U p 2 →L[ℝ] TauCeti.Wkp volume U p 2 :=
  (exists_mulCptWkp2L U p hψ hcpt).choose

theorem value_mulCptWkp2L_ae {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.Wkp.value 2 (mulCptWkp2L U p hψ hcpt u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict ↑U] fun x => ψ x * TauCeti.Wkp.value 2 u x := by
  have hdef : mulCptWkp2L U p hψ hcpt u = mulCptWkp2Linear U p hψ hcpt u :=
    (exists_mulCptWkp2L U p hψ hcpt).choose_spec u
  rw [hdef]; exact value_mulCptWkp2Aux U p hψ hcpt u

theorem grad_mulCptWkp2L_ae {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (mulCptWkp2L U p hψ hcpt u)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict ↑U] fun x =>
        ψ x • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x +
          TauCeti.Wkp.value 2 u x • gradient ψ x := by
  have hval : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 (mulCptWkp2L U p hψ hcpt u)) :
        Euc N → ℝ) =ᵐ[volume.restrict U.1]
      fun x => ψ x * TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) x := by
    rw [← TauCeti.Wkp.value_succ (k := 1), ← TauCeti.Wkp.value_succ (k := 1)]
    exact value_mulCptWkp2L_ae U p hψ hcpt u
  have h1 := TauCeti.Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul
    (u := TauCeti.Wkp.lowerOrder 1 u) (w := TauCeti.Wkp.lowerOrder 1 (mulCptWkp2L U p hψ hcpt u))
    hψ hval
  rw [TauCeti.Wkp.iteratedGradient_zero, TauCeti.Wkp.iteratedGradient_zero,
    ← TauCeti.Wkp.value_succ (k := 1), ← TauCeti.Wkp.firstOrder_one,
    ← TauCeti.Wkp.firstOrder_one] at h1
  exact h1

theorem hess_mulCptWkp2L_ae {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.Wkp.iteratedGradient 1 (mulCptWkp2L U p hψ hcpt u) :
        EuclideanSpace ℝ (Fin N) →
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict ↑U] fun x =>
        ψ x • TauCeti.Wkp.iteratedGradient 1 u x +
          (innerSL ℝ (gradient ψ x)).smulRight
            (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) +
          (innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)).smulRight
            (gradient ψ x) +
          TauCeti.Wkp.value 2 u x • fderiv ℝ (gradient ψ) x := by
  have h1 := TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hψ
    (value_mulCptWkp2L_ae U p hψ hcpt u)
  rw [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one] at h1
  exact h1

/-- Trace identity `tr(A ∘ (a ⊗ b)) = ⟪a, A b⟫` for any endomorphism `A` on `ℝ^N`. -/
theorem trace_comp_smulRight {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (a b : EuclideanSpace ℝ (Fin N)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
      ((A ∘L (innerSL ℝ a).smulRight b :
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
      ⟪a, A b⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  rw [LinearMap.trace_eq_sum_inner _ e]
  have hterm : ∀ i : Fin N,
      ⟪e i, A ((innerSL ℝ a).smulRight b (e i))⟫_ℝ =
        ⟪a, e i⟫_ℝ * ⟪e i, A b⟫_ℝ := by
    intro i
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
      inner_smul_right]
  calc ∑ i : Fin N, ⟪e i, A ((innerSL ℝ a).smulRight b (e i))⟫_ℝ
      = ∑ i : Fin N, ⟪a, e i⟫_ℝ * ⟪e i, A b⟫_ℝ :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = ⟪a, A b⟫_ℝ := e.sum_inner_mul_inner a (A b)

/-- Trace Leibniz rule for a symmetric operator `A` composed with the weak Hessian of `ψ u`. -/
theorem trace_comp_hess_mulCptWkp2L_ae {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hAsym : ((A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ) (u : TauCeti.Wkp volume U p 2) :
    (fun x => LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
        (A ∘L TauCeti.Wkp.iteratedGradient 1 (mulCptWkp2L U p hψ hcpt u) x))
      =ᵐ[volume.restrict ↑U] fun x =>
        ψ x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) +
          2 * ⟪A (gradient ψ x), TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ +
          TauCeti.Wkp.value 2 u x *
            LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
              (A ∘L fderiv ℝ (gradient ψ) x) := by
  filter_upwards [hess_mulCptWkp2L_ae U p hψ hcpt u] with x hx
  rw [hx]
  have hcomp : A ∘L (ψ x • TauCeti.Wkp.iteratedGradient 1 u x +
        (innerSL ℝ (gradient ψ x)).smulRight
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) +
        (innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)).smulRight
          (gradient ψ x) +
        TauCeti.Wkp.value 2 u x • fderiv ℝ (gradient ψ) x) =
      ψ x • (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) +
        (A ∘L (innerSL ℝ (gradient ψ x)).smulRight
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)) +
        (A ∘L (innerSL ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)).smulRight
          (gradient ψ x)) +
        TauCeti.Wkp.value 2 u x • (A ∘L fderiv ℝ (gradient ψ) x) := by
    ext v; simp [map_add, map_smul]
  rw [hcomp]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul, smul_eq_mul, trace_comp_smulRight]
  have hsym1 : ⟪gradient ψ x, A (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)⟫_ℝ =
      ⟪A (gradient ψ x), TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ :=
    (hAsym (gradient ψ x) _).symm
  have hsym2 : ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x, A (gradient ψ x)⟫_ℝ =
      ⟪A (gradient ψ x), TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ :=
    real_inner_comm _ _
  rw [hsym1, hsym2]; ring

/-- Weak Laplacian Leibniz rule `Δ_w(ψ u) = ψ Δ_w u + 2 ⟪∇ψ, ∇u⟫ + u Δψ` a.e. -/
theorem wkpWeakLaplacian_mulCptWkp2L_ae {N : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ) (u : TauCeti.Wkp volume U p 2) :
    (wkpWeakLaplacian (mulCptWkp2L U p hψ hcpt u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict ↑U] fun x =>
        ψ x * (wkpWeakLaplacian u : EuclideanSpace ℝ (Fin N) → ℝ) x +
          2 * ⟪gradient ψ x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ +
          TauCeti.Wkp.value 2 u x * Laplacian.laplacian ψ x := by
  have htr := trace_comp_hess_mulCptWkp2L_ae U p (ContinuousLinearMap.id ℝ (Euc N))
    (fun _ _ => rfl) hψ hcpt u
  filter_upwards [wkpWeakLaplacian_apply_ae (mulCptWkp2L U p hψ hcpt u),
    wkpWeakLaplacian_apply_ae u, htr] with x h1 h2 h3
  rw [h1, h2]
  have h3' : LinearMap.trace ℝ (Euc N)
      (TauCeti.Wkp.iteratedGradient 1 (mulCptWkp2L U p hψ hcpt u) x) =
      ψ x * LinearMap.trace ℝ (Euc N) (TauCeti.Wkp.iteratedGradient 1 u x) +
        2 * ⟪gradient ψ x, TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ +
        TauCeti.Wkp.value 2 u x * LinearMap.trace ℝ (Euc N) (fderiv ℝ (gradient ψ) x) := by
    simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.id_apply] using h3
  rw [h3', TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]

private lemma memLp_mulExtZeroSpace {N : ℕ} (U V : Opens (Euc N)) (p : ℝ≥0∞)
    {ψ : Euc N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict U.1))
    (hψb : ∀ᵐ x ∂volume.restrict U.1, ‖ψ x‖ ≤ B)
    (u : Lp ℝ p (volume.restrict U.1)) :
    MemLp (U.1.indicator (fun x => ψ x * u x)) p (volume.restrict V.1) ∧
      eLpNorm (U.1.indicator (fun x => ψ x * u x)) p (volume.restrict V.1) ≤
        ENNReal.ofReal B * eLpNorm u p (volume.restrict U.1) := by
  have hmul := memLp_smul_of_ae_bound hB hψm hψb u
  have hmem : MemLp (U.1.indicator (fun x => ψ x * u x)) p (volume.restrict V.1) :=
    ((memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hmul.1).restrict V.1
  have h1 : eLpNorm (U.1.indicator (fun x => ψ x * u x)) p (volume.restrict V.1) ≤
      eLpNorm (fun x => ψ x * u x) p (volume.restrict U.1) := by
    calc eLpNorm (U.1.indicator (fun x => ψ x * u x)) p (volume.restrict V.1)
        ≤ eLpNorm (U.1.indicator (fun x => ψ x * u x)) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (fun x => ψ x * u x) p (volume.restrict U.1) :=
          eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet
  exact ⟨hmem, h1.trans hmul.2⟩

/-- Multiply an `L^p(U)` function by a bounded measurable weight `ψ` and extend by zero to `V`. -/
def mulExtZeroSpaceL {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B) :
    Lp ℝ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      Lp ℝ p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        (memLp_mulExtZeroSpace U V p hB hψm hψb u).1.toLp (U.1.indicator (fun x => ψ x * u x))
      map_add' := fun u v => Lp.ext <| by
        filter_upwards [(memLp_mulExtZeroSpace U V p hB hψm hψb (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_mulExtZeroSpace U V p hB hψm hψb u).1.toLp _)
            ((memLp_mulExtZeroSpace U V p hB hψm hψb v).1.toLp _),
          (memLp_mulExtZeroSpace U V p hB hψm hψb u).1.coeFn_toLp,
          (memLp_mulExtZeroSpace U V p hB hψm hψb v).1.coeFn_toLp,
          ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 (Lp.coeFn_add u v))]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ U.1
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            h5 hx, Pi.add_apply, mul_add]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
            add_zero]
      map_smul' := fun c u => Lp.ext <| by
        filter_upwards [(memLp_mulExtZeroSpace U V p hB hψm hψb (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulExtZeroSpace U V p hB hψm hψb u).1.toLp _),
          (memLp_mulExtZeroSpace U V p hB hψm hψb u).1.coeFn_toLp,
          ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 (Lp.coeFn_smul c u))]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ U.1
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4 hx, Pi.smul_apply, smul_eq_mul,
            smul_eq_mul, mul_left_comm]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero] }
    B fun u => by
      change ‖(memLp_mulExtZeroSpace U V p hB hψm hψb u).1.toLp _‖ ≤ B * ‖u‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_mulExtZeroSpace U V p hB hψm hψb u).1.coeFn_toLp]
      calc (eLpNorm (U.1.indicator (fun x => ψ x * u x)) p (volume.restrict V.1)).toReal
          ≤ (ENNReal.ofReal B * eLpNorm u p (volume.restrict U.1)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (Lp.eLpNorm_ne_top u))
              (memLp_mulExtZeroSpace U V p hB hψm hψb u).2
        _ = B * (eLpNorm u p (volume.restrict U.1)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

theorem coeFn_mulExtZeroSpaceL {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B)
    (u : Lp ℝ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) :
    (mulExtZeroSpaceL U V p hB hψm hψb u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
        (U : Set (EuclideanSpace ℝ (Fin N))).indicator (fun x => ψ x * u x) :=
  (memLp_mulExtZeroSpace U V p hB hψm hψb u).1.coeFn_toLp

theorem opNorm_mulExtZeroSpaceL_le {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B) :
    ‖mulExtZeroSpaceL U V p hB hψm hψb‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

theorem norm_mulExtZeroSpaceL_le {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B)
    (u : Lp ℝ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) :
    ‖mulExtZeroSpaceL U V p hB hψm hψb u‖ ≤ B * ‖u‖ :=
  ((mulExtZeroSpaceL U V p hB hψm hψb).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (opNorm_mulExtZeroSpaceL_le U V p hB hψm hψb) (norm_nonneg _))

private lemma restrict_prod_eq_parabolicCylinderMeasure {N : ℕ} (U : Opens (Euc N)) (T : ℝ) :
    (volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict (U.1 ×ˢ (univ : Set ℝ)) =
      parabolicCylinderMeasure U.1 T := by
  rw [parabolicCylinderMeasure_def, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma memLp_mulExtZeroCyl {N : ℕ} (U V : Opens (Euc N)) (T : ℝ) (p : ℝ≥0∞)
    {ψ : Euc N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict U.1))
    (hψb : ∀ᵐ x ∂volume.restrict U.1, ‖ψ x‖ ≤ B)
    (f : Lp ℝ p (parabolicCylinderMeasure U.1 T)) :
    MemLp ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z)) p
        (parabolicCylinderMeasure V.1 T) ∧
      eLpNorm ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z)) p
          (parabolicCylinderMeasure V.1 T) ≤
        ENNReal.ofReal B * eLpNorm f p (parabolicCylinderMeasure U.1 T) := by
  have hS_meas : MeasurableSet (U.1 ×ˢ (univ : Set ℝ)) :=
    U.isOpen.measurableSet.prod MeasurableSet.univ
  have hprod_eq := restrict_prod_eq_parabolicCylinderMeasure U T
  have hV_le : parabolicCylinderMeasure V.1 T ≤
      volume.prod (volume.restrict (Ioo (0 : ℝ) T)) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hψ_qmp : QuasiMeasurePreserving Prod.fst (parabolicCylinderMeasure U.1 T)
      (volume.restrict U.1) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  have hmul := memLp_smul_of_ae_bound hB (hψm.comp_quasiMeasurePreserving hψ_qmp)
    (hψ_qmp.ae hψb) f
  have hmem : MemLp ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z)) p
      (parabolicCylinderMeasure V.1 T) :=
    ((memLp_indicator_iff_restrict hS_meas.nullMeasurableSet).2
      (hprod_eq.symm ▸ hmul.1)).mono_measure hV_le
  have h1 : eLpNorm ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z)) p
      (parabolicCylinderMeasure V.1 T) ≤
      eLpNorm (fun z => ψ z.1 * f z) p (parabolicCylinderMeasure U.1 T) := by
    calc eLpNorm ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z)) p
          (parabolicCylinderMeasure V.1 T)
        ≤ eLpNorm ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z)) p
          (volume.prod (volume.restrict (Ioo (0 : ℝ) T))) :=
          eLpNorm_mono_measure _ hV_le
      _ = eLpNorm (fun z => ψ z.1 * f z) p
          ((volume.prod (volume.restrict (Ioo (0 : ℝ) T))).restrict
            (U.1 ×ˢ (univ : Set ℝ))) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hS_meas.nullMeasurableSet
      _ = eLpNorm (fun z => ψ z.1 * f z) p (parabolicCylinderMeasure U.1 T) := by
          rw [hprod_eq]
  exact ⟨hmem, h1.trans hmul.2⟩

/-- Multiply a parabolic cylinder `L^p(U × (0, T))` function by a bounded spatial weight `ψ`
and extend by zero to `V × (0, T)`. -/
def mulExtZeroCylL {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B) :
    Lp ℝ p (parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (V : Set (EuclideanSpace ℝ (Fin N))) T) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.toLp
          ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z))
      map_add' := fun f g => Lp.ext <| by
        have hS_meas : MeasurableSet (U.1 ×ˢ (univ : Set ℝ)) :=
          U.isOpen.measurableSet.prod MeasurableSet.univ
        have hprod_eq := restrict_prod_eq_parabolicCylinderMeasure U T
        have hV_le : parabolicCylinderMeasure V.1 T ≤
            volume.prod (volume.restrict (Ioo (0 : ℝ) T)) := by
          rw [parabolicCylinderMeasure_def]
          exact Measure.prod_mono Measure.restrict_le_self le_rfl
        have hadd_ae : ∀ᵐ z ∂parabolicCylinderMeasure V.1 T,
            z ∈ (U.1 ×ˢ (univ : Set ℝ)) → (f + g) z = f z + g z :=
          ae_mono hV_le ((ae_restrict_iff' hS_meas).1 (hprod_eq.symm ▸ Lp.coeFn_add f g))
        filter_upwards [(memLp_mulExtZeroCyl U V T p hB hψm hψb (f + g)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.toLp _)
            ((memLp_mulExtZeroCyl U V T p hB hψm hψb g).1.toLp _),
          (memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.coeFn_toLp,
          (memLp_mulExtZeroCyl U V T p hB hψm hψb g).1.coeFn_toLp, hadd_ae]
          with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hz : z ∈ (U.1 ×ˢ (univ : Set ℝ))
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
            h5 hz, mul_add]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz,
            add_zero]
      map_smul' := fun c f => Lp.ext <| by
        have hS_meas : MeasurableSet (U.1 ×ˢ (univ : Set ℝ)) :=
          U.isOpen.measurableSet.prod MeasurableSet.univ
        have hprod_eq := restrict_prod_eq_parabolicCylinderMeasure U T
        have hV_le : parabolicCylinderMeasure V.1 T ≤
            volume.prod (volume.restrict (Ioo (0 : ℝ) T)) := by
          rw [parabolicCylinderMeasure_def]
          exact Measure.prod_mono Measure.restrict_le_self le_rfl
        have hsm_ae : ∀ᵐ z ∂parabolicCylinderMeasure V.1 T,
            z ∈ (U.1 ×ˢ (univ : Set ℝ)) → (c • f) z = c * f z :=
          ae_mono hV_le ((ae_restrict_iff' hS_meas).1 (hprod_eq.symm ▸ Lp.coeFn_smul c f))
        filter_upwards [(memLp_mulExtZeroCyl U V T p hB hψm hψb (c • f)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.toLp _),
          (memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.coeFn_toLp, hsm_ae]
          with z h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hz : z ∈ (U.1 ×ˢ (univ : Set ℝ))
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, h4 hz, smul_eq_mul, mul_left_comm]
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, smul_zero] }
    B fun f => by
      change ‖(memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.toLp _‖ ≤ B * ‖f‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.coeFn_toLp]
      calc (eLpNorm ((U.1 ×ˢ (univ : Set ℝ)).indicator (fun z => ψ z.1 * f z)) p
            (parabolicCylinderMeasure V.1 T)).toReal
          ≤ (ENNReal.ofReal B *
              eLpNorm f p (parabolicCylinderMeasure U.1 T)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (Lp.eLpNorm_ne_top f))
              (memLp_mulExtZeroCyl U V T p hB hψm hψb f).2
        _ = B * (eLpNorm f p (parabolicCylinderMeasure U.1 T)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

theorem coeFn_mulExtZeroCylL {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B)
    (f : Lp ℝ p (parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (mulExtZeroCylL U V T p hB hψm hψb f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (V : Set (EuclideanSpace ℝ (Fin N))) T]
        fun z =>
          (U : Set (EuclideanSpace ℝ (Fin N))).indicator (fun x => ψ x * f (x, z.2)) z.1 :=
  (memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.coeFn_toLp.mono fun z hz => by
    change ((memLp_mulExtZeroCyl U V T p hB hψm hψb f).1.toLp _) z =
      U.1.indicator (fun x => ψ x * f (x, z.2)) z.1
    rw [hz]
    by_cases hx : z.1 ∈ U.1
    · have hz' : z ∈ (U.1 ×ˢ (univ : Set ℝ)) := ⟨hx, trivial⟩
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hx]
    · have hz' : z ∉ (U.1 ×ˢ (univ : Set ℝ)) := fun h => hx h.1
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hx]

theorem opNorm_mulExtZeroCylL_le {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B) :
    ‖mulExtZeroCylL U V T p hB hψm hψb‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

theorem norm_mulExtZeroCylL_le {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hψm : AEStronglyMeasurable ψ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (hψb : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))), ‖ψ x‖ ≤ B)
    (f : Lp ℝ p (parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖mulExtZeroCylL U V T p hB hψm hψb f‖ ≤ B * ‖f‖ :=
  ((mulExtZeroCylL U V T p hB hψm hψb).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (opNorm_mulExtZeroCylL_le U V T p hB hψm hψb) (norm_nonneg _))

private lemma exists_mulExtZeroWkp2 {N : ℕ} (U V : Opens (Euc N)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : V.1 ∩ tsupport ψ ⊆ U.1) (u : TauCeti.Wkp volume U p 2) :
    ∃ w : TauCeti.Wkp volume V p 2,
      (TauCeti.Wkp.value 2 w : Euc N → ℝ) =ᵐ[volume.restrict V.1]
        U.1.indicator (fun x => ψ x * TauCeti.Wkp.value 2 u x) := by
  let v := mulCptWkp2L U p hψ hcpt u
  have hv_zero :
      ∀ᵐ x ∂volume.restrict U.1, x ∉ tsupport ψ → TauCeti.Wkp.value 2 v x = 0 := by
    filter_upwards [value_mulCptWkp2L_ae U p hψ hcpt u] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  obtain ⟨w, hw⟩ := TauCeti.Wkp.exists_value_ae_eq_indicator_of_isClosed (V := V)
    (isClosed_tsupport ψ) hsupp 2 v hv_zero
  refine ⟨w, ?_⟩
  filter_upwards [hw, ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
    (value_mulCptWkp2L_ae U p hψ hcpt u))] with x h1 h2
  rw [h1]
  change (U : Set (Euc N)).indicator (TauCeti.Wkp.value 2 v) x =
    (U : Set (Euc N)).indicator (fun x => ψ x * TauCeti.Wkp.value 2 u x) x
  by_cases hx : x ∈ (U : Set (Euc N))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2 hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

private def mulExtZeroWkp2Aux {N : ℕ} (U V : Opens (Euc N)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : V.1 ∩ tsupport ψ ⊆ U.1)
    (u : TauCeti.Wkp volume U p 2) : TauCeti.Wkp volume V p 2 :=
  (exists_mulExtZeroWkp2 U V p hψ hcpt hsupp u).choose

private lemma value_mulExtZeroWkp2Aux {N : ℕ} (U V : Opens (Euc N)) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : V.1 ∩ tsupport ψ ⊆ U.1) (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.Wkp.value 2 (mulExtZeroWkp2Aux U V p hψ hcpt hsupp u) : Euc N → ℝ)
      =ᵐ[volume.restrict V.1] U.1.indicator (fun x => ψ x * TauCeti.Wkp.value 2 u x) :=
  (exists_mulExtZeroWkp2 U V p hψ hcpt hsupp u).choose_spec

private def mulExtZeroWkp2Linear {N : ℕ} (U V : Opens (Euc N)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : V.1 ∩ tsupport ψ ⊆ U.1) :
    TauCeti.Wkp volume U p 2 →ₗ[ℝ] TauCeti.Wkp volume V p 2 where
  toFun := mulExtZeroWkp2Aux U V p hψ hcpt hsupp
  map_add' u₁ u₂ := TauCeti.Wkp.ext 2 <| Lp.ext <| by
    have hadd_u : (TauCeti.Wkp.value 2 (u₁ + u₂) : Euc N → ℝ) =ᵐ[volume.restrict U.1]
        fun x => TauCeti.Wkp.value 2 u₁ x + TauCeti.Wkp.value 2 u₂ x := by
      rw [TauCeti.Wkp.value_add]
      exact Lp.coeFn_add (TauCeti.Wkp.value 2 u₁) (TauCeti.Wkp.value 2 u₂)
    rw [TauCeti.Wkp.value_add]
    filter_upwards [value_mulExtZeroWkp2Aux U V p hψ hcpt hsupp (u₁ + u₂),
      Lp.coeFn_add (TauCeti.Wkp.value 2 (mulExtZeroWkp2Aux U V p hψ hcpt hsupp u₁))
        (TauCeti.Wkp.value 2 (mulExtZeroWkp2Aux U V p hψ hcpt hsupp u₂)),
      value_mulExtZeroWkp2Aux U V p hψ hcpt hsupp u₁,
      value_mulExtZeroWkp2Aux U V p hψ hcpt hsupp u₂,
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hadd_u)]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x ∈ U.1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        h5 hx, mul_add]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
        add_zero]
  map_smul' c u := TauCeti.Wkp.ext 2 <| Lp.ext <| by
    have hsm_u : (TauCeti.Wkp.value 2 (c • u) : Euc N → ℝ) =ᵐ[volume.restrict U.1]
        fun x => c * TauCeti.Wkp.value 2 u x := by
      rw [TauCeti.Wkp.value_smul]; exact Lp.coeFn_smul c (TauCeti.Wkp.value 2 u)
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    filter_upwards [value_mulExtZeroWkp2Aux U V p hψ hcpt hsupp (c • u),
      Lp.coeFn_smul c (TauCeti.Wkp.value 2 (mulExtZeroWkp2Aux U V p hψ hcpt hsupp u)),
      value_mulExtZeroWkp2Aux U V p hψ hcpt hsupp u,
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hsm_u)]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ U.1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4 hx, smul_eq_mul, mul_left_comm]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

private theorem exists_mulExtZeroWkp2L {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ)
    (hsupp : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport ψ ⊆
      (U : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ T : TauCeti.Wkp volume U p 2 →L[ℝ] TauCeti.Wkp volume V p 2,
      ∀ u, T u = mulExtZeroWkp2Linear U V p hψ hcpt hsupp u := by
  let g := mulExtZeroWkp2Linear U V p hψ hcpt hsupp
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := g) fun u x y hu hy => ?_,
    fun z => congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph _) z⟩
  obtain ⟨B, hB, hψB⟩ := exists_bound_of_hasCompactSupport_continuous hψ.continuous hcpt
  let M := mulExtZeroSpaceL U V p hB hψ.continuous.aestronglyMeasurable (ae_of_all _ hψB)
  have hval_eq' : ∀ z, TauCeti.Wkp.valueL 2 (g z) = M (TauCeti.Wkp.valueL 2 z) := fun z => by
    rw [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]; refine Lp.ext ?_
    filter_upwards [value_mulExtZeroWkp2Aux U V p hψ hcpt hsupp z,
      coeFn_mulExtZeroSpaceL U V p hB hψ.continuous.aestronglyMeasurable (ae_of_all _ hψB)
        (TauCeti.Wkp.value 2 z)] with w h1 h2
    change (TauCeti.Wkp.value 2 (mulExtZeroWkp2Aux U V p hψ hcpt hsupp z) : _ → ℝ) w = _
    rw [h1, h2]; rfl
  have h1 : Tendsto (fun n => TauCeti.Wkp.valueL 2 (g (u n))) atTop
      (𝓝 (TauCeti.Wkp.valueL 2 (g x))) := by
    simp_rw [hval_eq']
    exact ((M.continuous.comp (TauCeti.Wkp.valueL (mu := volume) (Omega := U) (p := p)
      2).continuous).tendsto x).comp hu
  have h2 := ((TauCeti.Wkp.valueL (mu := volume) (Omega := V) (p := p) 2).continuous.tendsto
    y).comp hy
  exact TauCeti.Wkp.ext 2 <| by
    rw [← TauCeti.Wkp.valueL_apply, ← TauCeti.Wkp.valueL_apply]; exact tendsto_nhds_unique h2 h1

/-- Continuous linear map multiplying `u ∈ W^{2,p}(U)` by a smooth compactly supported weight `ψ`
whose support inside `V` stays in `U`, and extending by zero to `W^{2,p}(V)`. -/
def mulExtZeroWkp2L {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ)
    (hsupp : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport ψ ⊆
      (U : Set (EuclideanSpace ℝ (Fin N)))) :
    TauCeti.Wkp volume U p 2 →L[ℝ] TauCeti.Wkp volume V p 2 :=
  (exists_mulExtZeroWkp2L U V p hψ hcpt hsupp).choose

theorem value_mulExtZeroWkp2L_ae {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport ψ ⊆
      (U : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.Wkp.value 2 (mulExtZeroWkp2L U V p hψ hcpt hsupp u) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict ↑V]
        (U : Set (EuclideanSpace ℝ (Fin N))).indicator
          (fun x => ψ x * TauCeti.Wkp.value 2 u x) := by
  have hdef : mulExtZeroWkp2L U V p hψ hcpt hsupp u = mulExtZeroWkp2Linear U V p hψ hcpt hsupp u :=
    (exists_mulExtZeroWkp2L U V p hψ hcpt hsupp).choose_spec u
  rw [hdef]; exact value_mulExtZeroWkp2Aux U V p hψ hcpt hsupp u

theorem grad_mulExtZeroWkp2L_ae {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport ψ ⊆
      (U : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (mulExtZeroWkp2L U V p hψ hcpt hsupp u)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict ↑V]
        (U : Set (EuclideanSpace ℝ (Fin N))).indicator
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (mulCptWkp2L U p hψ hcpt u))) := by
  let v := mulCptWkp2L U p hψ hcpt u
  have hv_zero : ∀ᵐ x ∂volume.restrict U.1, x ∉ tsupport ψ →
      TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 v) x = 0 := by
    filter_upwards [value_mulCptWkp2L_ae U p hψ hcpt u] with x hx hxK
    rw [← TauCeti.Wkp.value_succ (k := 1), hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  have hw_val : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1
        (mulExtZeroWkp2L U V p hψ hcpt hsupp u)) : Euc N → ℝ)
      =ᵐ[volume.restrict V.1]
        (U : Set (Euc N)).indicator (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 v)) := by
    filter_upwards [value_mulExtZeroWkp2L_ae U V p hψ hcpt hsupp u,
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
        (value_mulCptWkp2L_ae U p hψ hcpt u))] with x h1 h2
    rw [← TauCeti.Wkp.value_succ (k := 1), h1]
    by_cases hx : x ∈ (U : Set (Euc N))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← TauCeti.Wkp.value_succ (k := 1), h2 hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have h0 := TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (V := V)
    (isClosed_tsupport ψ) hsupp 0 hv_zero hw_val
  rw [TauCeti.Wkp.iteratedGradient_zero, TauCeti.Wkp.iteratedGradient_zero,
    ← TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.firstOrder_one] at h0
  exact h0

theorem hess_mulExtZeroWkp2L_ae {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport ψ ⊆
      (U : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.Wkp volume U p 2) :
    (TauCeti.Wkp.iteratedGradient 1 (mulExtZeroWkp2L U V p hψ hcpt hsupp u) :
        EuclideanSpace ℝ (Fin N) →
          EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict ↑V]
        (U : Set (EuclideanSpace ℝ (Fin N))).indicator
          (TauCeti.Wkp.iteratedGradient 1 (mulCptWkp2L U p hψ hcpt u)) := by
  let v := mulCptWkp2L U p hψ hcpt u
  have hv_zero :
      ∀ᵐ x ∂volume.restrict U.1, x ∉ tsupport ψ → TauCeti.Wkp.value 2 v x = 0 := by
    filter_upwards [value_mulCptWkp2L_ae U p hψ hcpt u] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul]
  have hw_val : (TauCeti.Wkp.value 2 (mulExtZeroWkp2L U V p hψ hcpt hsupp u) : Euc N → ℝ)
      =ᵐ[volume.restrict V.1] (U : Set (Euc N)).indicator (TauCeti.Wkp.value 2 v) := by
    filter_upwards [value_mulExtZeroWkp2L_ae U V p hψ hcpt hsupp u,
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
        (value_mulCptWkp2L_ae U p hψ hcpt u))] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ (U : Set (Euc N))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2 hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  exact TauCeti.Wkp.iteratedGradient_ae_eq_indicator_of_isClosed (V := V)
    (isClosed_tsupport ψ) hsupp 1 hv_zero hw_val

theorem wkpWeakLaplacian_mulExtZeroWkp2L_ae {N : ℕ} (U V : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcpt : HasCompactSupport ψ)
    (hsupp : (V : Set (EuclideanSpace ℝ (Fin N))) ∩ tsupport ψ ⊆
      (U : Set (EuclideanSpace ℝ (Fin N))))
    (u : TauCeti.Wkp volume U p 2) :
    (wkpWeakLaplacian (mulExtZeroWkp2L U V p hψ hcpt hsupp u) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict ↑V]
        (U : Set (EuclideanSpace ℝ (Fin N))).indicator
          (wkpWeakLaplacian (mulCptWkp2L U p hψ hcpt u)) := by
  filter_upwards [wkpWeakLaplacian_apply_ae (mulExtZeroWkp2L U V p hψ hcpt hsupp u),
    hess_mulExtZeroWkp2L_ae U V p hψ hcpt hsupp u,
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1
      (wkpWeakLaplacian_apply_ae (mulCptWkp2L U p hψ hcpt u)))] with x h1 h2 h3
  rw [h1, h2]
  by_cases hx : x ∈ (U : Set (Euc N))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3 hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
      ContinuousLinearMap.toLinearMap_zero, map_zero]

end BoundedMulAndExt

/-! ### Section 2: Chart Precomposition, Pushforward, and Weak Laplacian Chain Rule -/

section ChartPrecomp

private def measExtCov {N : ℕ} (Φ : Euc N → Euc N) (U : Opens (Euc N)) : Euc N → Euc N := by
  classical exact U.1.piecewise Φ fun _ => 0

private lemma measurable_measExtCov {N k : ℕ} {U V : Opens (Euc N)} {Φ : Euc N → Euc N}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) :
    Measurable (measExtCov Φ U) := by
  classical
  exact ContinuousOn.measurable_piecewise h.differentiableOn.continuousOn continuousOn_const
    U.isOpen.measurableSet

private lemma measExtCov_ae_eq {N : ℕ} (Φ : Euc N → Euc N) (U : Opens (Euc N)) :
    measExtCov Φ U =ᵐ[volume.restrict U.1] Φ := by
  classical
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  exact Set.piecewise_eq_of_mem _ _ _ hx

private lemma map_measExtCov_le {N k : ℕ} {U V : Opens (Euc N)} {Φ : Euc N → Euc N}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) :
    (volume.restrict U.1).map (measExtCov Φ U) ≤
      (ENNReal.ofReal c)⁻¹ • volume.restrict V.1 := by
  rw [Measure.map_congr (measExtCov_ae_eq Φ U)]; exact h.map_restrict_le volume

/-- Precomposition with a change of variables `Φ : U → V` on spatial `L^p` spaces. -/
def compCovSpaceL {N k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    Lp E p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      Lp E p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
  Lp.compOfMapLeSmul ℝ (measurable_measExtCov h)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne') (map_measExtCov_le h)

theorem coeFn_compCovSpaceL {N k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp E p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))))) :
    (compCovSpaceL h p g : EuclideanSpace ℝ (Fin N) → E)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))] fun x => g (Φ x) := by
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (measurable_measExtCov h)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne') (map_measExtCov_le h) g,
    measExtCov_ae_eq Φ U] with x hx hx'
  rw [compCovSpaceL, hx, Function.comp_apply, hx']

theorem norm_compCovSpaceL_le {N k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp E p (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))))) :
    ‖compCovSpaceL h p g‖ ≤ (((ENNReal.ofReal c)⁻¹) ^ (1 / p).toReal).toReal * ‖g‖ :=
  Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) (measurable_measExtCov h)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne') (map_measExtCov_le h) g

private lemma map_prod_measExtCov_le {N k : ℕ} {U V : Opens (Euc N)} {Φ : Euc N → Euc N}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (T : ℝ) :
    (parabolicCylinderMeasure U.1 T).map (Prod.map (measExtCov Φ U) id) ≤
      (ENNReal.ofReal c)⁻¹ • parabolicCylinderMeasure V.1 T := by
  rw [parabolicCylinderMeasure_def, parabolicCylinderMeasure_def,
    ← Measure.map_prod_map _ _ (measurable_measExtCov h) measurable_id, Measure.map_id]
  calc ((volume.restrict U.1).map (measExtCov Φ U)).prod (volume.restrict (Ioo (0 : ℝ) T))
      ≤ ((ENNReal.ofReal c)⁻¹ • volume.restrict V.1).prod
          (volume.restrict (Ioo (0 : ℝ) T)) :=
        Measure.prod_mono (map_measExtCov_le h) le_rfl
    _ = (ENNReal.ofReal c)⁻¹ •
          (volume.restrict V.1).prod (volume.restrict (Ioo (0 : ℝ) T)) :=
        Measure.prod_smul_left _

/-- Precomposition with `(x, t) ↦ (Φ x, t)` on parabolic cylinder `L^p` spaces. -/
def compCovCylL {N k : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (V : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T) :=
  Lp.compOfMapLeSmul ℝ ((measurable_measExtCov h).prodMap measurable_id)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne') (map_prod_measExtCov_le h T)

theorem coeFn_compCovCylL {N k : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℝ p (parabolicCylinderMeasure (V : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (compCovCylL h T p g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (U : Set (EuclideanSpace ℝ (Fin N))) T]
        fun z => g (Φ z.1, z.2) := by
  have hqmp : QuasiMeasurePreserving Prod.fst
      (parabolicCylinderMeasure U.1 T) (volume.restrict U.1) := by
    rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ)
      ((measurable_measExtCov h).prodMap measurable_id)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne') (map_prod_measExtCov_le h T) g,
    hqmp.ae (measExtCov_ae_eq Φ U)] with z hz hz'
  rw [compCovCylL, hz, Function.comp_apply, Prod.map_apply, id_eq, hz']

theorem norm_compCovCylL_le {N k : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L c : ℝ} (h : TauCeti.Wkp.IsChangeOfVariables k U V Φ L c) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp ℝ p (parabolicCylinderMeasure (V : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖compCovCylL h T p g‖ ≤ (((ENNReal.ofReal c)⁻¹) ^ (1 / p).toReal).toReal * ‖g‖ :=
  Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) ((measurable_measExtCov h).prodMap measurable_id)
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 h.pos).ne') (map_prod_measExtCov_le h T) g

/-- Change-of-variables property restricted to `W ∩ H → U ∩ Ω`. -/
theorem normalCollar_cov_halfSpace_to_domain {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {C : NormalCollarChart hN Ω} {k : ℕ}
    (B : NormalCollarBounds C k) :
    TauCeti.Wkp.IsChangeOfVariables k
      (C.W ⊓ upperHalfSpaceOpen N hN) (C.U ⊓ Ω) C.Φ B.L B.cLower :=
  { contDiffOn := (C.hΦ_smooth.mono inter_subset_left).of_le (by simp)
    differentiableOn := (C.hΦ_smooth.mono inter_subset_left).differentiableOn (by simp)
    injOn := C.hleft.injOn.mono inter_subset_left
    mapsTo := fun y hy =>
      ⟨C.hmaps_Φ hy.1, (C.hmem y hy.1).2 ((mem_upperHalfSpaceOpen hN y).1 hy.2)⟩
    norm_iteratedFDeriv_le := fun i hi1 hi2 y hy => B.hΦ_deriv i hi1 hi2 y hy.1
    pos := B.hcLower
    le_abs_det := fun y hy => B.hΦ_det_lower y hy.1 }

/-- Change-of-variables property restricted to `U ∩ Ω → W ∩ H`. -/
theorem normalCollar_cov_domain_to_halfSpace {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {C : NormalCollarChart hN Ω} {k : ℕ}
    (B : NormalCollarBounds C k) :
    TauCeti.Wkp.IsChangeOfVariables k
      (C.U ⊓ Ω) (C.W ⊓ upperHalfSpaceOpen N hN) C.Ψ B.L B.cLower :=
  { contDiffOn := (C.hΨ_smooth.mono inter_subset_left).of_le (by simp)
    differentiableOn := (C.hΨ_smooth.mono inter_subset_left).differentiableOn (by simp)
    injOn := C.hright.injOn.mono inter_subset_left
    mapsTo := fun x hx =>
      ⟨C.hmaps_Ψ hx.1, (mem_upperHalfSpaceOpen hN (C.Ψ x)).2
        ((C.hmem (C.Ψ x) (C.hmaps_Ψ hx.1)).1 ((C.hright hx.1).symm ▸ hx.2))⟩
    norm_iteratedFDeriv_le := fun i hi1 hi2 x hx => B.hΨ_deriv i hi1 hi2 x hx.1
    pos := B.hcLower
    le_abs_det := fun x hx => B.hΨ_det_lower x hx.1 }

/-- Transport a compactly supported cutoff `ζ` on `C.W` to `C.U` via `C.Ψ` (0 outside `C.U`). -/
def chartCutoffDom {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (ζ : EuclideanSpace ℝ (Fin N) → ℝ) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  Set.indicator (C.U : Set (EuclideanSpace ℝ (Fin N))) fun x => ζ (C.Ψ x)

@[simp]
theorem chartCutoffDom_apply_of_mem {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (ζ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ (C.U : Set (EuclideanSpace ℝ (Fin N)))) :
    chartCutoffDom C ζ x = ζ (C.Ψ x) := by
  rw [chartCutoffDom, Set.indicator_of_mem hx]

@[simp]
theorem chartCutoffDom_apply_of_notMem {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (ζ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∉ (C.U : Set (EuclideanSpace ℝ (Fin N)))) :
    chartCutoffDom C ζ x = 0 := by
  rw [chartCutoffDom, Set.indicator_of_notMem hx]

theorem tsupport_chartCutoffDom_subset_image {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    tsupport (chartCutoffDom C ζ) ⊆ C.Φ '' tsupport ζ := by
  have hImg_cpt : IsCompact (C.Φ '' tsupport ζ) :=
    hζ_cpt.isCompact.image_of_continuousOn (C.hΦ_smooth.continuousOn.mono hζ_supp)
  refine closure_minimal (fun x hx => ?_) hImg_cpt.isClosed
  have hx' : chartCutoffDom C ζ x ≠ 0 := Function.mem_support.1 hx
  by_cases hxU : x ∈ (C.U : Set (Euc N))
  · refine ⟨C.Ψ x, subset_tsupport _ (Function.mem_support.2 ?_), C.hright hxU⟩
    simpa only [chartCutoffDom, Set.indicator_of_mem hxU] using hx'
  · exact absurd (chartCutoffDom_apply_of_notMem C ζ hxU) hx'

theorem tsupport_chartCutoffDom_subset_U {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    tsupport (chartCutoffDom C ζ) ⊆ (C.U : Set (EuclideanSpace ℝ (Fin N))) :=
  (tsupport_chartCutoffDom_subset_image C hζ_cpt hζ_supp).trans
    fun _ ⟨_, hy, hxy⟩ => hxy ▸ C.hmaps_Φ (hζ_supp hy)

theorem hasCompactSupport_chartCutoffDom {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    HasCompactSupport (chartCutoffDom C ζ) :=
  (hζ_cpt.isCompact.image_of_continuousOn
    (C.hΦ_smooth.continuousOn.mono hζ_supp)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_chartCutoffDom_subset_image C hζ_cpt hζ_supp)

theorem contDiff_chartCutoffDom {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    ContDiff ℝ ∞ (chartCutoffDom C ζ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxU : x ∈ (C.U : Set (Euc N))
  · exact (hζ_sm.contDiffAt.comp x
      (C.hΨ_smooth.contDiffAt (C.U.isOpen.mem_nhds hxU))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (C.U.isOpen.mem_nhds hxU) fun z hz =>
        chartCutoffDom_apply_of_mem C ζ hz)
  · have hnot : x ∉ tsupport (chartCutoffDom C ζ) := fun h =>
      hxU (tsupport_chartCutoffDom_subset_U C hζ_cpt hζ_supp h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hnot)

/-- Classical second-order Laplacian chain rule on `C.U ⊓ Ω` for smooth `f` on `C.W ⊓ H`. -/
private lemma laplacian_comp_Psi_of_contDiffOn {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (Euc N)} (C : NormalCollarChart hN Ω) {f : Euc N → ℝ}
    (hf : ContDiffOn ℝ ∞ f (C.W ⊓ upperHalfSpaceOpen N hN : Opens (Euc N)))
    {x : Euc N} (hx : x ∈ (C.U ⊓ Ω : Opens (Euc N))) :
    Laplacian.laplacian (f ∘ C.Ψ) x =
      LinearMap.trace ℝ (Euc N)
        (C.metricOp (C.Ψ x) ∘L TauCeti.iteratedGradientChain f 1 (C.Ψ x)) +
      ⟪gradient f (C.Ψ x), Laplacian.laplacian C.Ψ x⟫_ℝ := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  have hy : C.Ψ x ∈ (WH : Set (Euc N)) :=
    ⟨C.hmaps_Ψ hx.1, (mem_upperHalfSpaceOpen hN (C.Ψ x)).2
      ((C.hmem (C.Ψ x) (C.hmaps_Ψ hx.1)).1 ((C.hright hx.1).symm ▸ hx.2))⟩
  have hΨ_sm : ContDiffAt ℝ ∞ C.Ψ x := C.hΨ_smooth.contDiffAt (C.U.isOpen.mem_nhds hx.1)
  have hf_sm : ContDiffAt ℝ ∞ f (C.Ψ x) := hf.contDiffAt (WH.isOpen.mem_nhds hy)
  have hgrad_ev : gradient (f ∘ C.Ψ) =ᶠ[𝓝 x]
      fun z => (fderiv ℝ C.Ψ z).adjoint (gradient f (C.Ψ z)) := by
    filter_upwards [UΩ.isOpen.mem_nhds hx] with z hz
    have hzd : DifferentiableAt ℝ C.Ψ z :=
      (C.hΨ_smooth.contDiffAt (C.U.isOpen.mem_nhds hz.1)).differentiableAt (by simp)
    have hhz : C.Ψ z ∈ (WH : Set (Euc N)) :=
      ⟨C.hmaps_Ψ hz.1, (mem_upperHalfSpaceOpen hN (C.Ψ z)).2
        ((C.hmem (C.Ψ z) (C.hmaps_Ψ hz.1)).1 ((C.hright hz.1).symm ▸ hz.2))⟩
    have hfd : DifferentiableAt ℝ f (C.Ψ z) :=
      (hf.contDiffAt (WH.isOpen.mem_nhds hhz)).differentiableAt (by simp)
    refine ext_inner_right ℝ fun v => ?_
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      (hfd.hasFDerivAt.comp z hzd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearMap.adjoint_inner_left]
  let adjCLM : (Euc N →L[ℝ] Euc N) →L[ℝ] (Euc N →L[ℝ] Euc N) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc N)
      (F := Euc N)).toContinuousLinearEquiv.toContinuousLinearMap
  have hDΨ_diff : DifferentiableAt ℝ (fderiv ℝ C.Ψ) x :=
    (C.hΨ_smooth.fderiv_of_isOpen (m := ∞) C.U.isOpen (by simp)).contDiffAt
      (C.U.isOpen.mem_nhds hx.1) |>.differentiableAt (by simp)
  have hL_fd : HasFDerivAt (fun z => (fderiv ℝ C.Ψ z).adjoint)
      (adjCLM.comp (fderiv ℝ (fderiv ℝ C.Ψ) x)) x :=
    adjCLM.hasFDerivAt.comp x hDΨ_diff.hasFDerivAt
  have hgradf_sm : ContDiffAt ℝ ∞ (gradient f) (C.Ψ x) :=
    hf_sm.gradient_right (m := ∞) (by simp)
  have hw_fd : HasFDerivAt (fun z => gradient f (C.Ψ z))
      ((fderiv ℝ (gradient f) (C.Ψ x)).comp (fderiv ℝ C.Ψ x)) x :=
    (hgradf_sm.differentiableAt (by simp)).hasFDerivAt.comp x
      (hΨ_sm.differentiableAt (by simp)).hasFDerivAt
  have hprod_fd : HasFDerivAt (fun z => (fderiv ℝ C.Ψ z).adjoint (gradient f (C.Ψ z)))
      ((fderiv ℝ C.Ψ x).adjoint.comp
          ((fderiv ℝ (gradient f) (C.Ψ x)).comp (fderiv ℝ C.Ψ x)) +
        (adjCLM.comp (fderiv ℝ (fderiv ℝ C.Ψ) x)).flip (gradient f (C.Ψ x))) x :=
    hL_fd.clm_apply hw_fd
  have hchain_eq : TauCeti.iteratedGradientChain (f ∘ C.Ψ) 1 x =
      (fderiv ℝ C.Ψ x).adjoint.comp
          ((TauCeti.iteratedGradientChain f 1 (C.Ψ x)).comp (fderiv ℝ C.Ψ x)) +
        (adjCLM.comp (fderiv ℝ (fderiv ℝ C.Ψ) x)).flip (gradient f (C.Ψ x)) := by
    rw [TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
    exact (hprod_fd.congr_of_eventuallyEq hgrad_ev).fderiv
  rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one, hchain_eq,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  · -- Principal term: `tr(DΨ† ∘ D²f(Ψ x) ∘ DΨ) = tr(metricOp (Ψ x) ∘ D²f(Ψ x))`
    have hcomp_lin :
        (((fderiv ℝ C.Ψ x).adjoint.comp
            ((TauCeti.iteratedGradientChain f 1 (C.Ψ x)).comp (fderiv ℝ C.Ψ x)) :
            Euc N →L[ℝ] Euc N) : Euc N →ₗ[ℝ] Euc N) =
          (((fderiv ℝ C.Ψ x).adjoint.comp (TauCeti.iteratedGradientChain f 1 (C.Ψ x)) :
              Euc N →L[ℝ] Euc N) : Euc N →ₗ[ℝ] Euc N) ∘ₗ
            ((fderiv ℝ C.Ψ x : Euc N →L[ℝ] Euc N) : Euc N →ₗ[ℝ] Euc N) := rfl
    rw [hcomp_lin, LinearMap.trace_comp_comm']
    congr 1
    refine LinearMap.ext fun v => ?_
    change fderiv ℝ C.Ψ x ((fderiv ℝ C.Ψ x).adjoint
        (TauCeti.iteratedGradientChain f 1 (C.Ψ x) v)) =
      C.metricOp (C.Ψ x) (TauCeti.iteratedGradientChain f 1 (C.Ψ x) v)
    rw [C.metricOp_apply, C.hright hx.1]
  · -- Lower-order term: `tr(v ↦ (D(DΨ) x v)† (∇f (Ψ x))) = ⟪∇f (Ψ x), ΔΨ x⟫`
    let b := EuclideanSpace.basisFun (Fin N) ℝ
    rw [LinearMap.trace_eq_sum_inner _ b,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis C.Ψ b, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪b i, (fderiv ℝ (fderiv ℝ C.Ψ) x (b i)).adjoint (gradient f (C.Ψ x))⟫_ℝ =
      ⟪gradient f (C.Ψ x), iteratedFDeriv ℝ 2 C.Ψ x ![b i, b i]⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm, iteratedFDeriv_two_apply]
    rfl

private lemma memLp_metricTrace {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2) {p : ℝ≥0∞}
    (H : Lp (Euc N →L[ℝ] Euc N) p (volume.restrict (C.U ⊓ Ω).1)) :
    MemLp (fun x => LinearMap.trace ℝ (Euc N) (C.metricOp (C.Ψ x) ∘L H x)) p
        (volume.restrict (C.U ⊓ Ω).1) ∧
      eLpNorm (fun x => LinearMap.trace ℝ (Euc N) (C.metricOp (C.Ψ x) ∘L H x)) p
          (volume.restrict (C.U ⊓ Ω).1) ≤
        ENNReal.ofReal (‖TauCeti.traceCLM ℝ (Euc N)‖ * B.L ^ 2) *
          eLpNorm H p (volume.restrict (C.U ⊓ Ω).1) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω
  let trC : (Euc N →L[ℝ] Euc N) →L[ℝ] ℝ := TauCeti.traceCLM ℝ (Euc N)
  have htr_eq : (fun x => LinearMap.trace ℝ (Euc N) (C.metricOp (C.Ψ x) ∘L H x)) =
      fun x => trC (C.metricOp (C.Ψ x) ∘L H x) :=
    funext fun x => (TauCeti.traceCLM_apply _).symm
  have hA_meas : AEStronglyMeasurable (fun x => C.metricOp (C.Ψ x)) (volume.restrict UΩ.1) :=
    (C.contDiffOn_metricOp.continuousOn.comp (C.hΨ_smooth.continuousOn.mono inter_subset_left)
      (fun _ hx => C.hmaps_Ψ hx.1)).aestronglyMeasurable UΩ.isOpen.measurableSet
  have hA_bd : ∀ᵐ x ∂volume.restrict UΩ.1, ‖C.metricOp (C.Ψ x)‖ ≤ B.L ^ 2 := by
    filter_upwards [ae_restrict_mem UΩ.isOpen.measurableSet] with x hx
    exact B.norm_metricOp_le (by norm_num) (C.hmaps_Ψ hx.1)
  have hasm : AEStronglyMeasurable (fun x => trC (C.metricOp (C.Ψ x) ∘L H x))
      (volume.restrict UΩ.1) :=
    trC.continuous.comp_aestronglyMeasurable <|
      (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N)).continuous₂.comp_aestronglyMeasurable
        (hA_meas.prodMk (Lp.aestronglyMeasurable H))
  have hB : 0 ≤ ‖trC‖ * B.L ^ 2 := by positivity
  rw [htr_eq]
  have hle : eLpNorm (fun x => trC (C.metricOp (C.Ψ x) ∘L H x)) p (volume.restrict UΩ.1) ≤
      ENNReal.ofReal (‖trC‖ * B.L ^ 2) * eLpNorm H p (volume.restrict UΩ.1) := by
    calc eLpNorm (fun x => trC (C.metricOp (C.Ψ x) ∘L H x)) p (volume.restrict UΩ.1)
        ≤ eLpNorm ((‖trC‖ * B.L ^ 2) • (H : Euc N → Euc N →L[ℝ] Euc N)) p
            (volume.restrict UΩ.1) :=
          eLpNorm_mono_ae hasm (hA_bd.mono fun x hx => by
            rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hB]
            calc ‖trC (C.metricOp (C.Ψ x) ∘L H x)‖
                ≤ ‖trC‖ * ‖C.metricOp (C.Ψ x) ∘L H x‖ := trC.le_opNorm _
              _ ≤ ‖trC‖ * (‖C.metricOp (C.Ψ x)‖ * ‖H x‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
                    (norm_nonneg trC)
              _ ≤ ‖trC‖ * (B.L ^ 2 * ‖H x‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
                    (norm_nonneg trC)
              _ = (‖trC‖ * B.L ^ 2) * ‖H x‖ := by ring)
      _ = ENNReal.ofReal (‖trC‖ * B.L ^ 2) * eLpNorm H p (volume.restrict UΩ.1) :=
          (eLpNorm_const_smul _ (H : Euc N → Euc N →L[ℝ] Euc N) p _).trans
            (by rw [Real.eNorm_eq_ofReal hB])
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top H)), hle⟩

private def metricTraceCLM {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (Euc N →L[ℝ] Euc N) p (volume.restrict (C.U ⊓ Ω).1) →L[ℝ]
      Lp ℝ p (volume.restrict (C.U ⊓ Ω).1) :=
  LinearMap.mkContinuous
    { toFun := fun H => (memLp_metricTrace C B H).1.toLp _
      map_add' := fun H₁ H₂ => Lp.ext <| by
        filter_upwards [(memLp_metricTrace C B (H₁ + H₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_metricTrace C B H₁).1.toLp _) ((memLp_metricTrace C B H₂).1.toLp _),
          (memLp_metricTrace C B H₁).1.coeFn_toLp, (memLp_metricTrace C B H₂).1.coeFn_toLp,
          Lp.coeFn_add H₁ H₂] with x h1 h2 h3 h4 h5
        have hadd : C.metricOp (C.Ψ x) ∘L (H₁ x + H₂ x) =
            C.metricOp (C.Ψ x) ∘L H₁ x + C.metricOp (C.Ψ x) ∘L H₂ x := by ext v; simp
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, hadd,
          ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c H => Lp.ext <| by
        filter_upwards [(memLp_metricTrace C B (c • H)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_metricTrace C B H).1.toLp _),
          (memLp_metricTrace C B H).1.coeFn_toLp, Lp.coeFn_smul c H] with x h1 h2 h3 h4
        have hsm : C.metricOp (C.Ψ x) ∘L (c • H x) = c • (C.metricOp (C.Ψ x) ∘L H x) := by
          ext v; simp
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, hsm,
          ContinuousLinearMap.toLinearMap_smul, map_smul] }
    (‖TauCeti.traceCLM ℝ (Euc N)‖ * B.L ^ 2) fun H => by
      have hB : 0 ≤ ‖TauCeti.traceCLM ℝ (Euc N)‖ * B.L ^ 2 := by positivity
      change ‖(memLp_metricTrace C B H).1.toLp _‖ ≤ (‖TauCeti.traceCLM ℝ (Euc N)‖ * B.L ^ 2) * ‖H‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_metricTrace C B H).1.coeFn_toLp]
      calc (eLpNorm (fun x => LinearMap.trace ℝ (Euc N) (C.metricOp (C.Ψ x) ∘L H x)) p _).toReal
          ≤ (ENNReal.ofReal (‖TauCeti.traceCLM ℝ (Euc N)‖ * B.L ^ 2) * eLpNorm H p _).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (Lp.eLpNorm_ne_top H))
              (memLp_metricTrace C B H).2
        _ = (‖TauCeti.traceCLM ℝ (Euc N)‖ * B.L ^ 2) * (eLpNorm H p _).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

private lemma memLp_lapPsiInner {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2) {p : ℝ≥0∞}
    (G : Lp (Euc N) p (volume.restrict (C.U ⊓ Ω).1)) :
    MemLp (fun x => ⟪G x, Laplacian.laplacian C.Ψ x⟫_ℝ) p (volume.restrict (C.U ⊓ Ω).1) ∧
      eLpNorm (fun x => ⟪G x, Laplacian.laplacian C.Ψ x⟫_ℝ) p (volume.restrict (C.U ⊓ Ω).1) ≤
        ENNReal.ofReal ((N : ℝ) * B.L) * eLpNorm G p (volume.restrict (C.U ⊓ Ω).1) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω; let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hLapΨ_cont : ContinuousOn (Laplacian.laplacian C.Ψ) UΩ.1 :=
    ((C.hΨ_smooth.of_le (by simp)).continuousOn_laplacian C.U.isOpen).mono inter_subset_left
  have hLapΨ_meas : AEStronglyMeasurable (Laplacian.laplacian C.Ψ) (volume.restrict UΩ.1) :=
    hLapΨ_cont.aestronglyMeasurable UΩ.isOpen.measurableSet
  have hLapΨ_bd : ∀ᵐ x ∂volume.restrict UΩ.1, ‖Laplacian.laplacian C.Ψ x‖ ≤ (N : ℝ) * B.L := by
    filter_upwards [ae_restrict_mem UΩ.isOpen.measurableSet] with x hx
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis C.Ψ b]
    calc ‖∑ i : Fin N, iteratedFDeriv ℝ 2 C.Ψ x ![b i, b i]‖
        ≤ ∑ i : Fin N, ‖iteratedFDeriv ℝ 2 C.Ψ x ![b i, b i]‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, B.L := Finset.sum_le_sum fun i _ => by
          have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 C.Ψ x) ![b i, b i]
          have hprod : ∏ j : Fin 2, ‖(![b i, b i] : Fin 2 → Euc N) j‖ = 1 := by
            simp [Fin.prod_univ_two, b.orthonormal.1 i]
          rw [hprod, mul_one] at h1
          exact h1.trans (B.hΨ_deriv 2 (by omega) le_rfl x hx.1)
      _ = (N : ℝ) * B.L := by simp
  have hasm : AEStronglyMeasurable (fun x => ⟪G x, Laplacian.laplacian C.Ψ x⟫_ℝ)
      (volume.restrict UΩ.1) := (Lp.aestronglyMeasurable G).inner hLapΨ_meas
  have hB : 0 ≤ (N : ℝ) * B.L := mul_nonneg (Nat.cast_nonneg N) (by linarith [B.hL])
  have hle :
      eLpNorm (fun x => ⟪G x, Laplacian.laplacian C.Ψ x⟫_ℝ) p (volume.restrict UΩ.1) ≤
      ENNReal.ofReal ((N : ℝ) * B.L) * eLpNorm G p (volume.restrict UΩ.1) := by
    calc eLpNorm (fun x => ⟪G x, Laplacian.laplacian C.Ψ x⟫_ℝ) p (volume.restrict UΩ.1)
        ≤ eLpNorm (((N : ℝ) * B.L) • (G : Euc N → Euc N)) p (volume.restrict UΩ.1) :=
          eLpNorm_mono_ae hasm (hLapΨ_bd.mono fun x hx => by
            rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hB]
            calc ‖⟪G x, Laplacian.laplacian C.Ψ x⟫_ℝ‖
                ≤ ‖G x‖ * ‖Laplacian.laplacian C.Ψ x‖ := norm_inner_le_norm _ _
              _ ≤ ‖G x‖ * ((N : ℝ) * B.L) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
              _ = ((N : ℝ) * B.L) * ‖G x‖ := mul_comm _ _)
      _ = ENNReal.ofReal ((N : ℝ) * B.L) * eLpNorm G p (volume.restrict UΩ.1) :=
          (eLpNorm_const_smul _ (G : Euc N → Euc N) p _).trans (by rw [Real.eNorm_eq_ofReal hB])
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top G)), hle⟩

private def lapPsiInnerCLM {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (Euc N) p (volume.restrict (C.U ⊓ Ω).1) →L[ℝ]
      Lp ℝ p (volume.restrict (C.U ⊓ Ω).1) :=
  LinearMap.mkContinuous
    { toFun := fun G => (memLp_lapPsiInner C B G).1.toLp _
      map_add' := fun G₁ G₂ => Lp.ext <| by
        filter_upwards [(memLp_lapPsiInner C B (G₁ + G₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_lapPsiInner C B G₁).1.toLp _)
            ((memLp_lapPsiInner C B G₂).1.toLp _),
          (memLp_lapPsiInner C B G₁).1.coeFn_toLp, (memLp_lapPsiInner C B G₂).1.coeFn_toLp,
          Lp.coeFn_add G₁ G₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, inner_add_left]
      map_smul' := fun c G => Lp.ext <| by
        filter_upwards [(memLp_lapPsiInner C B (c • G)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_lapPsiInner C B G).1.toLp _),
          (memLp_lapPsiInner C B G).1.coeFn_toLp, Lp.coeFn_smul c G] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply,
          real_inner_smul_left, smul_eq_mul] }
    ((N : ℝ) * B.L) fun G => by
      have hB : 0 ≤ (N : ℝ) * B.L := mul_nonneg (Nat.cast_nonneg N) (by linarith [B.hL])
      change ‖(memLp_lapPsiInner C B G).1.toLp _‖ ≤ ((N : ℝ) * B.L) * ‖G‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (memLp_lapPsiInner C B G).1.coeFn_toLp]
      calc (eLpNorm (fun x => ⟪G x, Laplacian.laplacian C.Ψ x⟫_ℝ) p _).toReal
          ≤ (ENNReal.ofReal ((N : ℝ) * B.L) * eLpNorm G p _).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (Lp.eLpNorm_ne_top G))
              (memLp_lapPsiInner C B G).2
        _ = ((N : ℝ) * B.L) * (eLpNorm G p _).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB]

/-- Second-order weak Laplacian chain rule for
`Wkp.compL (normalCollar_cov_domain_to_halfSpace B) hpt w`. -/
theorem wkpWeakLaplacian_compL_domain_to_halfSpace_ae {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (w : TauCeti.Wkp volume (C.W ⊓ upperHalfSpaceOpen N hN) p 2) :
    (wkpWeakLaplacian (TauCeti.Wkp.compL (normalCollar_cov_domain_to_halfSpace B) hpt w) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (C.U ⊓ Ω : Opens (EuclideanSpace ℝ (Fin N)))] fun x =>
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
          (C.metricOp (C.Ψ x) ∘L TauCeti.Wkp.iteratedGradient 1 w (C.Ψ x)) +
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w) (C.Ψ x),
          Laplacian.laplacian C.Ψ x⟫_ℝ := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω; let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let hcov := normalCollar_cov_domain_to_halfSpace B
  let trCLM := metricTraceCLM C B p; let innCLM := lapPsiInnerCLM C B p
  let LHS : TauCeti.Wkp volume WH p 2 →L[ℝ] Lp ℝ p (volume.restrict UΩ.1) :=
    (wkpWeakLaplacianL UΩ p).comp (TauCeti.Wkp.compL hcov hpt)
  let RHS : TauCeti.Wkp volume WH p 2 →L[ℝ] Lp ℝ p (volume.restrict UΩ.1) :=
    (trCLM.comp ((compCovSpaceL hcov p).comp (TauCeti.Wkp.iteratedGradientL 1))) +
    (innCLM.comp ((compCovSpaceL hcov p).comp
      (TauCeti.W1p.gradientL.comp (TauCeti.Wkp.firstOrderL 1))))
  have hRHS_ae : ∀ u : TauCeti.Wkp volume WH p 2,
      (RHS u : Euc N → ℝ) =ᵐ[volume.restrict UΩ.1]
      fun x => LinearMap.trace ℝ (Euc N)
          (C.metricOp (C.Ψ x) ∘L TauCeti.Wkp.iteratedGradient 1 u (C.Ψ x)) +
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) (C.Ψ x),
          Laplacian.laplacian C.Ψ x⟫_ℝ := fun u => by
      filter_upwards [Lp.coeFn_add (trCLM (compCovSpaceL hcov p (TauCeti.Wkp.iteratedGradient 1 u)))
          (innCLM (compCovSpaceL hcov p (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)))),
        (memLp_metricTrace C B
          (compCovSpaceL hcov p (TauCeti.Wkp.iteratedGradient 1 u))).1.coeFn_toLp,
        (memLp_lapPsiInner C B
          (compCovSpaceL hcov p
            (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)))).1.coeFn_toLp,
        coeFn_compCovSpaceL hcov p (TauCeti.Wkp.iteratedGradient 1 u),
        coeFn_compCovSpaceL hcov p (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))]
        with x h1 h2 h3 h4 h5
      simp only [RHS, add_apply, ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply]
      rw [TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.firstOrderL_apply]
      have h2' : (trCLM (compCovSpaceL hcov p (TauCeti.Wkp.iteratedGradient 1 u)) : _ → ℝ) x = _ :=
        h2
      have h3' : (innCLM (compCovSpaceL hcov p
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u))) : _ → ℝ) x = _ := h3
      rw [h1, Pi.add_apply, h2', h3', h4, h5]
  have hEq : LHS = RHS := by
    refine DFunLike.coe_injective <| Continuous.ext_on
      (TauCeti.Wkp.dense_contDiffOn_representatives (mu := volume) (Omega := WH) (p := p) hpt 2)
      LHS.continuous RHS.continuous fun u ⟨f, hf, huf⟩ => Lp.ext <| ?_
    have hcomp_val : (TauCeti.Wkp.value 2 (TauCeti.Wkp.compL hcov hpt u) : Euc N → ℝ)
        =ᵐ[volume.restrict UΩ.1] f ∘ C.Ψ := by
      filter_upwards [TauCeti.Wkp.value_compL_ae hcov hpt u, hcov.ae_comp huf] with x h1 h2
      rw [h1, h2, Function.comp_apply]
    have hcomp_sm : ContDiffOn ℝ 2 (f ∘ C.Ψ) UΩ.1 :=
      (hf.comp (C.hΨ_smooth.mono inter_subset_left) hcov.mapsTo).of_le (by simp)
    have hgrad_f : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : Euc N → Euc N)
        =ᵐ[volume.restrict WH.1] gradient f := by
      have h0 := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u)
        (hf.of_le (by simp)) (by simpa only [← TauCeti.Wkp.value_succ (k := 1)] using huf)
      rwa [TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one,
        TauCeti.iteratedGradientChain_zero] at h0
    have hhess_f : (TauCeti.Wkp.iteratedGradient 1 u : Euc N → Euc N →L[ℝ] Euc N)
        =ᵐ[volume.restrict WH.1] TauCeti.iteratedGradientChain f 1 :=
      TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u (hf.of_le (by simp)) huf
    filter_upwards [wkpWeakLaplacian_ae_eq_of_contDiffOn (TauCeti.Wkp.compL hcov hpt u)
        hcomp_sm hcomp_val, hRHS_ae u, hcov.ae_comp hgrad_f, hcov.ae_comp hhess_f,
      ae_restrict_mem UΩ.isOpen.measurableSet] with x hL hR hg hh hx
    simp only [LHS, ContinuousLinearMap.comp_apply]
    rw [wkpWeakLaplacianL_apply, hL, hR, hg, hh]
    exact laplacian_comp_Psi_of_contDiffOn C hf hx
  exact (EventuallyEq.of_eq (by
    rw [← wkpWeakLaplacianL_apply]; exact congrArg (fun T => (T w : Euc N → ℝ)) hEq)).trans
    (hRHS_ae w)

/-- Push forward a half-space `W^{2,p}(H)` function into `W^{2,p}(Ω)` via normal collar chart `C`
and smooth compactly supported cutoff `ζ` supported in `C.W`. -/
def chartPushforwardWkp2L {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2 →L[ℝ] TauCeti.Wkp volume Ω p 2 :=
  (mulExtZeroWkp2L (C.U ⊓ Ω) Ω p (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp)
      (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
      (fun _ hx => ⟨tsupport_chartCutoffDom_subset_U C hζ_cpt hζ_supp hx.2, hx.1⟩)).comp
    ((TauCeti.Wkp.compL (normalCollar_cov_domain_to_halfSpace B) hpt).comp
      (TauCeti.Wkp.restrictL (inf_le_right : C.W ⊓ upperHalfSpaceOpen N hN ≤ _) 2))

private lemma chartPushforwardWkp2L_apply {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {ζ : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ C.W.1) (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) :
    chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w =
      mulExtZeroWkp2L (C.U ⊓ Ω) Ω p (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp)
        (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
        (fun _ hx => ⟨tsupport_chartCutoffDom_subset_U C hζ_cpt hζ_supp hx.2, hx.1⟩)
        (TauCeti.Wkp.compL (normalCollar_cov_domain_to_halfSpace B) hpt
          (TauCeti.Wkp.restrictL (inf_le_right : C.W ⊓ upperHalfSpaceOpen N hN ≤ _) 2 w)) := rfl

theorem value_chartPushforwardWkp2L_ae {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N))))
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) :
    (TauCeti.Wkp.value 2 (chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict ↑Ω]
        (C.U ⊓ Ω : Opens (EuclideanSpace ℝ (Fin N))).1.indicator
          (fun x => ζ (C.Ψ x) * TauCeti.Wkp.value 2 w (C.Ψ x)) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω; let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let hcov := normalCollar_cov_domain_to_halfSpace B
  have h1 := value_mulExtZeroWkp2L_ae UΩ Ω p (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp)
    (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
    (fun _ hx => ⟨tsupport_chartCutoffDom_subset_U C hζ_cpt hζ_supp hx.2, hx.1⟩)
    (TauCeti.Wkp.compL hcov hpt (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 w))
  have h2 := ae_restrict_of_ae (s := Ω.1) ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
    (TauCeti.Wkp.value_compL_ae hcov hpt (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 w)))
  have h3 := ae_restrict_of_ae (s := Ω.1) ((ae_restrict_iff' UΩ.isOpen.measurableSet).1
    (hcov.ae_comp (TauCeti.Wkp.value_restrictL_ae (inf_le_right : WH ≤ _) 2 w)))
  rw [chartPushforwardWkp2L_apply]; filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1]; change UΩ.1.indicator _ x = UΩ.1.indicator _ x
  by_cases hxUΩ : x ∈ UΩ.1 <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hxUΩ, not_false_eq_true]
  rw [chartCutoffDom_apply_of_mem C ζ hxUΩ.1, hx2 hxUΩ, hx3 hxUΩ]

/-- On `C.U ⊓ Ω`, multiplying `w ∘ Ψ` by `chartCutoffDom C ζ` equals `(ζ w) ∘ Ψ`. -/
private lemma mulCpt_compL_eq_compL_mulCpt {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) {ζ : Euc N → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ C.W.1)
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) :
    mulCptWkp2L (C.U ⊓ Ω) p (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp)
        (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
        (TauCeti.Wkp.compL (normalCollar_cov_domain_to_halfSpace B) hpt
          (TauCeti.Wkp.restrictL (inf_le_right : C.W ⊓ upperHalfSpaceOpen N hN ≤ _) 2 w)) =
      TauCeti.Wkp.compL (normalCollar_cov_domain_to_halfSpace B) hpt
        (TauCeti.Wkp.restrictL (inf_le_right : C.W ⊓ upperHalfSpaceOpen N hN ≤ _) 2
          (mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω; let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let hcov := normalCollar_cov_domain_to_halfSpace B
  refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
  filter_upwards [value_mulCptWkp2L_ae UΩ p (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp)
      (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp) _,
    TauCeti.Wkp.value_compL_ae hcov hpt (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 w),
    hcov.ae_comp (TauCeti.Wkp.value_restrictL_ae (inf_le_right : WH ≤ _) 2 w),
    TauCeti.Wkp.value_compL_ae hcov hpt (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2
      (mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)),
    hcov.ae_comp (TauCeti.Wkp.value_restrictL_ae (inf_le_right : WH ≤ _) 2
      (mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)),
    hcov.ae_comp (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_right : WH ≤ _))
      (value_mulCptWkp2L_ae (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)),
    ae_restrict_mem UΩ.isOpen.measurableSet] with x h1 h2 h3 h4 h5 h6 hx
  rw [h1, chartCutoffDom_apply_of_mem C ζ hx.1, h2, h3, h4, h5, h6]

private lemma grad_restrictL_ae {N : ℕ} {U V : Opens (Euc N)} (hUV : U ≤ V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : TauCeti.Wkp volume V p 2) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL hUV 2 v)) :
        Euc N → Euc N)
      =ᵐ[volume.restrict U.1] TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) := by
  have h0 := TauCeti.Wkp.iteratedGradient_restrictL_ae hUV 0 (TauCeti.Wkp.lowerOrder 1 v)
  rwa [← TauCeti.Wkp.lowerOrder_restrictL, TauCeti.Wkp.iteratedGradient_zero,
    TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.firstOrder_one,
    ← TauCeti.Wkp.firstOrder_one] at h0

theorem grad_chartPushforwardWkp2L_ae {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N))))
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
        (chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict ↑Ω]
        (C.U ⊓ Ω : Opens (EuclideanSpace ℝ (Fin N))).1.indicator fun x =>
          (fderiv ℝ C.Ψ x).adjoint
            (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
              (mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w)) (C.Ψ x)) := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω; let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let hcov := normalCollar_cov_domain_to_halfSpace B
  let v := mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w
  have h1 := grad_mulExtZeroWkp2L_ae UΩ Ω p (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp)
    (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
    (fun _ hx => ⟨tsupport_chartCutoffDom_subset_U C hζ_cpt hζ_supp hx.2, hx.1⟩)
    (TauCeti.Wkp.compL hcov hpt (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 w))
  rw [mulCpt_compL_eq_compL_mulCpt C B hpt hζ_sm hζ_cpt hζ_supp w] at h1
  have hgrad_comp : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
        (TauCeti.Wkp.compL hcov hpt (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 v))) :
        Euc N → Euc N) =ᵐ[volume.restrict UΩ.1] fun x =>
      (fderiv ℝ C.Ψ x).adjoint
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) (C.Ψ x)) := by
    rw [TauCeti.Wkp.firstOrder_compL]
    filter_upwards [TauCeti.W1p.gradient_compL_ae C.Ψ hpt hcov.differentiableOn hcov.injOn
        hcov.mapsTo hcov.norm_fderiv_le hcov.pos hcov.le_abs_det
        (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 v)),
      hcov.ae_comp (grad_restrictL_ae (inf_le_right : WH ≤ _) v)] with x hx1 hx2
    rw [hx1, hx2]
  rw [chartPushforwardWkp2L_apply]
  filter_upwards [h1, ae_restrict_of_ae (s := Ω.1)
      ((ae_restrict_iff' UΩ.isOpen.measurableSet).1 hgrad_comp)] with x hx1 hx2
  rw [hx1]; change UΩ.1.indicator _ x = UΩ.1.indicator _ x
  by_cases hxUΩ : x ∈ UΩ.1
  · rw [Set.indicator_of_mem hxUΩ, Set.indicator_of_mem hxUΩ, hx2 hxUΩ]
  · rw [Set.indicator_of_notMem hxUΩ, Set.indicator_of_notMem hxUΩ]

theorem wkpWeakLaplacian_chartPushforwardWkp2L_ae {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (C : NormalCollarChart hN Ω)
    (B : NormalCollarBounds C 2) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {ζ : EuclideanSpace ℝ (Fin N) → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ)
    (hζ_cpt : HasCompactSupport ζ)
    (hζ_supp : tsupport ζ ⊆ (C.W : Set (EuclideanSpace ℝ (Fin N))))
    (w : TauCeti.Wkp volume (upperHalfSpaceOpen N hN) p 2) :
    (wkpWeakLaplacian (chartPushforwardWkp2L C B hpt hζ_sm hζ_cpt hζ_supp w) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict ↑Ω]
        (C.U ⊓ Ω : Opens (EuclideanSpace ℝ (Fin N))).1.indicator fun x =>
          let v := mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N))
            (C.metricOp (C.Ψ x) ∘L TauCeti.Wkp.iteratedGradient 1 v (C.Ψ x)) +
          ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) (C.Ψ x),
            Laplacian.laplacian C.Ψ x⟫_ℝ := by
  let UΩ : Opens (Euc N) := C.U ⊓ Ω; let WH : Opens (Euc N) := C.W ⊓ upperHalfSpaceOpen N hN
  let hcov := normalCollar_cov_domain_to_halfSpace B
  let v := mulCptWkp2L (upperHalfSpaceOpen N hN) p hζ_sm hζ_cpt w
  have h1 := wkpWeakLaplacian_mulExtZeroWkp2L_ae UΩ Ω p
    (contDiff_chartCutoffDom C hζ_sm hζ_cpt hζ_supp)
    (hasCompactSupport_chartCutoffDom C hζ_cpt hζ_supp)
    (fun _ hx => ⟨tsupport_chartCutoffDom_subset_U C hζ_cpt hζ_supp hx.2, hx.1⟩)
    (TauCeti.Wkp.compL hcov hpt (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 w))
  rw [mulCpt_compL_eq_compL_mulCpt C B hpt hζ_sm hζ_cpt hζ_supp w] at h1
  have h2 := wkpWeakLaplacian_compL_domain_to_halfSpace_ae C B hpt
    (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 v)
  have hres_hess := TauCeti.Wkp.iteratedGradient_restrictL_ae (inf_le_right : WH ≤ _) 1 v
  have h2' : (wkpWeakLaplacian (TauCeti.Wkp.compL hcov hpt
        (TauCeti.Wkp.restrictL (inf_le_right : WH ≤ _) 2 v)) : Euc N → ℝ)
      =ᵐ[volume.restrict UΩ.1] fun x =>
        LinearMap.trace ℝ (Euc N)
          (C.metricOp (C.Ψ x) ∘L TauCeti.Wkp.iteratedGradient 1 v (C.Ψ x)) +
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) (C.Ψ x),
          Laplacian.laplacian C.Ψ x⟫_ℝ := by
    filter_upwards [h2, hcov.ae_comp (grad_restrictL_ae (inf_le_right : WH ≤ _) v),
      hcov.ae_comp hres_hess] with x hx hg hh; rw [hx, hg, hh]
  rw [chartPushforwardWkp2L_apply]
  filter_upwards [h1, ae_restrict_of_ae (s := Ω.1)
      ((ae_restrict_iff' UΩ.isOpen.measurableSet).1 h2')] with x hx1 hx2
  rw [hx1]; change UΩ.1.indicator _ x = UΩ.1.indicator _ x
  by_cases hxUΩ : x ∈ UΩ.1 <;>
    simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hxUΩ, not_false_eq_true]
  exact hx2 hxUΩ

end ChartPrecomp
end TauCeti.PDE
