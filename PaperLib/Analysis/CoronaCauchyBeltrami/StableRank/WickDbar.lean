/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Green.ComplexPompeiu
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Bounded $\bar\partial$-Solver via Hahn–Banach and Hilbert Riesz Representation

This module provides a (under standard Lean axioms) $L^\infty$-bounded $\bar\partial$-solver on the
open unit disc
$B(0, 1) \subset \mathbb{C}$ driven by $L^1$-polynomial duality bounds, together with Schwarz
conjugation symmetrization and a Poisson-$L^2$ maximum principle.

## Main declarations

- `Complex.WickDbar.exists_Linfty_repr_of_L1_dual`: $L^\infty$ representation of bounded linear
  functionals on $L^1(\mathbb{T})$ via Hilbert-space Riesz representation on $L^2(\mathbb{T})$.
- `Complex.WickDbar.exists_hardy_sub_bdd_of_poly_bound`: Hahn–Banach lifting of a polynomial $L^1$
  duality bound on $g \in C(\mathbb{T}, \mathbb{C})$ to a decomposition $g = H + \varphi$ with
  $H \in H^2(\mathbb{T})$ and $\|\varphi\|_\infty \le M$.
- `Complex.WickDbar.exists_dbar_solution_of_poly_bound`: given $\mu \in C^1(B(0, R))$ ($R > 1$)
  satisfying $\bigl|\iint_{\mathbb{D}} \mu P \, dA\bigr| \le \pi M \|P\|_{L^1(\mathbb{T})}$ for all
  analytic polynomials $P$, produces a $C^1$ solution $b$ to $\bar\partial b = \mu$ on $B(0, 1)$
  whose radial circle restrictions converge in $L^2(\mathbb{T})$ to a boundary function $\varphi$
  with $\|\varphi\|_\infty \le M$, preserving Schwarz symmetry when $\mu$ is Schwarz-symmetric.
- `Complex.WickDbar.norm_le_of_holomorphic_tendsto_eLpNorm`: if $u$ is holomorphic on $B(0, 1)$
  and $t \mapsto u(r e^{2\pi i t})$ converges in $L^2(\mathbb{T})$ as $r \to 1^-$ to $\psi$ with
  $\|\psi\| \le K$ a.e., then $\|u(z)\| \le K$ for all $z \in B(0, 1)$.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal InnerProductSpace

namespace Complex.WickDbar

/-- Normalized Haar probability measure on `UnitAddCircle`. -/
abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma isProbabilityMeasure_μT : IsProbabilityMeasure μT := inferInstance

/-! ### Part 1: $L^\infty$ representation of $L^1(\mathbb{T})^*$ via $L^2$ Riesz -/

/-- Continuous inclusion $L^2(\mathbb{T}) \to L^1(\mathbb{T})$ of norm at most $1$. -/
def l2ToL1 : Lp ℂ 2 μT →L[ℂ] Lp ℂ 1 μT :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (Lp.memLp f |>.mono_exponent one_le_two).toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        have h1 : (⇑((Lp.memLp (f + g) |>.mono_exponent one_le_two).toLp (f + g)) :
            UnitAddCircle → ℂ) =ᵐ[μT] ⇑(f + g) :=
          (Lp.memLp (f + g) |>.mono_exponent one_le_two).coeFn_toLp
        have h2 : (⇑(f + g) : UnitAddCircle → ℂ) =ᵐ[μT] ⇑f + ⇑g := Lp.coeFn_add f g
        have h3 : (⇑((Lp.memLp f |>.mono_exponent one_le_two).toLp f +
            (Lp.memLp g |>.mono_exponent one_le_two).toLp g) : UnitAddCircle → ℂ) =ᵐ[μT]
            ⇑((Lp.memLp f |>.mono_exponent one_le_two).toLp f) +
            ⇑((Lp.memLp g |>.mono_exponent one_le_two).toLp g) := Lp.coeFn_add _ _
        have h4 := (Lp.memLp f |>.mono_exponent one_le_two).coeFn_toLp
        have h5 := (Lp.memLp g |>.mono_exponent one_le_two).coeFn_toLp
        exact h1.trans (h2.trans ((h4.symm.add h5.symm).trans h3.symm))
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have h1 := (Lp.memLp (c • f) |>.mono_exponent one_le_two).coeFn_toLp
        have h2 := Lp.coeFn_smul c f
        have h3 := Lp.coeFn_smul c ((Lp.memLp f |>.mono_exponent one_le_two).toLp f)
        have h4 := (Lp.memLp f |>.mono_exponent one_le_two).coeFn_toLp
        exact h1.trans (h2.trans ((h4.symm.const_smul c).trans h3.symm)) }
    1 (fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      calc eLpNorm (⇑((Lp.memLp f |>.mono_exponent one_le_two).toLp f)) 1 μT
          = eLpNorm f 1 μT := eLpNorm_congr_ae (Lp.memLp f |>.mono_exponent one_le_two).coeFn_toLp
        _ ≤ eLpNorm f 2 μT * μT Set.univ ^ (1 / (1 : ℝ) - 1 / 2) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (Lp.aestronglyMeasurable f)
        _ = eLpNorm f 2 μT := by simp [measure_univ])

private lemma l2ToL1_coeFn_ae (f : Lp ℂ 2 μT) : (l2ToL1 f : UnitAddCircle → ℂ) =ᵐ[μT] f :=
  (Lp.memLp f |>.mono_exponent one_le_two).coeFn_toLp

private lemma norm_l2ToL1_le_integral (f : Lp ℂ 2 μT) :
    ‖l2ToL1 f‖ = ∫ t, ‖f t‖ ∂μT := by
  rw [Lp.norm_def, eLpNorm_congr_ae (l2ToL1_coeFn_ae f),
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]

/-- Every bounded `ℂ`-linear functional `Λ` on `Lp ℂ 1 μT` of norm `≤ M` is represented on
`Lp ℂ 2 μT` by an `L²` function `φ` with `‖φ t‖ ≤ M` almost everywhere. -/
theorem exists_Linfty_repr_of_L1_dual {M : ℝ} (hM : 0 ≤ M)
    (Λ : StrongDual ℂ (Lp ℂ 1 μT)) (hΛ : ‖Λ‖ ≤ M) :
    ∃ φ : Lp ℂ 2 μT,
      (∀ f : Lp ℂ 2 μT, Λ (l2ToL1 f) = ∫ t, φ t * f t ∂μT) ∧
      (∀ᵐ t ∂μT, ‖φ t‖ ≤ M) := by
  let Λ₂ : StrongDual ℂ (Lp ℂ 2 μT) := Λ.comp l2ToL1
  let ψ : Lp ℂ 2 μT := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μT)).symm Λ₂
  have hψ_meas : AEStronglyMeasurable (fun t ↦ conj (ψ t)) μT :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)
  have hψ_mem : MemLp (fun t ↦ conj (ψ t)) 2 μT := by
    rw [memLp_iff]
    have heq : eLpNorm (fun t ↦ conj (ψ t)) 2 μT = eLpNorm ψ 2 μT :=
      eLpNorm_congr_norm_ae hψ_meas (Lp.aestronglyMeasurable ψ) (.of_forall fun _ ↦ by simp)
    rw [heq]
    exact Lp.eLpNorm_lt_top ψ
  let φ : Lp ℂ 2 μT := hψ_mem.toLp (fun t ↦ conj (ψ t))
  have hφ_ae : (φ : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ conj (ψ t) := hψ_mem.coeFn_toLp
  have hrepr : ∀ f : Lp ℂ 2 μT, Λ (l2ToL1 f) = ∫ t, φ t * f t ∂μT := fun f ↦ by
    have h1 : Λ₂ f = ⟪ψ, f⟫_ℂ := by
      change Λ₂ f = (InnerProductSpace.toDual ℂ (Lp ℂ 2 μT)) ψ f
      simp [ψ]
    change Λ₂ f = ∫ t, φ t * f t ∂μT
    rw [h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_ae] with t ht
    rw [ht, RCLike.inner_apply, mul_comm]
  refine ⟨φ, hrepr, ?_⟩
  -- Show ‖φ t‖ ≤ M + 1 / (k + 1) a.e. for every k : ℕ.
  have hstep : ∀ k : ℕ, ∀ᵐ t ∂μT, ‖φ t‖ ≤ M + 1 / ((k : ℝ) + 1) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let φ₀ : UnitAddCircle → ℂ := (Lp.aestronglyMeasurable φ).mk φ
    have hφ₀_meas : StronglyMeasurable φ₀ := (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk
    have hφ₀_ae : (φ : UnitAddCircle → ℂ) =ᵐ[μT] φ₀ := (Lp.aestronglyMeasurable φ).ae_eq_mk
    set S₀ : Set UnitAddCircle := {t | M + ε < ‖φ₀ t‖}
    have hS₀_meas : MeasurableSet S₀ :=
      measurableSet_lt measurable_const hφ₀_meas.measurable.norm
    let g : UnitAddCircle → ℂ :=
      S₀.indicator fun t ↦ conj (φ₀ t) / (‖φ₀ t‖ : ℂ)
    have hg_meas : AEStronglyMeasurable g μT := by
      refine AEStronglyMeasurable.indicator ?_ hS₀_meas
      exact (Complex.continuous_conj.measurable.comp hφ₀_meas.measurable).div
        (Complex.continuous_ofReal.measurable.comp hφ₀_meas.measurable.norm)
        |>.aestronglyMeasurable
    have hg_norm : ∀ t, ‖g t‖ ≤ 1 := fun t ↦ by
      by_cases ht : t ∈ S₀
      · have hpos : 0 < ‖φ₀ t‖ := by
          have : M + ε < ‖φ₀ t‖ := ht
          linarith
        simp only [g, indicator_of_mem ht, norm_div, Complex.norm_conj, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne', le_refl]
      · simp [g, indicator_of_notMem ht]
    have hg_mem : MemLp g 2 μT := MemLp.of_bound hg_meas 1 (.of_forall hg_norm)
    let gL2 : Lp ℂ 2 μT := hg_mem.toLp g
    have hgL2_ae : (gL2 : UnitAddCircle → ℂ) =ᵐ[μT] g := hg_mem.coeFn_toLp
    have hLHS : ∫ t, φ t * gL2 t ∂μT = ((∫ t in S₀, ‖φ₀ t‖ ∂μT : ℝ) : ℂ) := by
      have hcongr : (fun t ↦ φ t * gL2 t) =ᵐ[μT]
          S₀.indicator (fun t ↦ (‖φ₀ t‖ : ℂ)) := by
        filter_upwards [hφ₀_ae, hgL2_ae] with t hφt hgt
        rw [hφt, hgt]
        by_cases ht : t ∈ S₀
        · have hpos : 0 < ‖φ₀ t‖ := by
            have : M + ε < ‖φ₀ t‖ := ht
            linarith
          simp only [g, indicator_of_mem ht]
          have hmul : φ₀ t * conj (φ₀ t) = ((‖φ₀ t‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [mul_div_assoc', hmul, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
        · simp [g, indicator_of_notMem ht]
      rw [integral_congr_ae hcongr, integral_indicator hS₀_meas]
      exact integral_ofReal (𝕜 := ℂ)
    have hnorm_gL2 : ∫ t, ‖gL2 t‖ ∂μT = μT.real S₀ := by
      have hcongr : (fun t ↦ ‖gL2 t‖) =ᵐ[μT] S₀.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [hgL2_ae] with t hgt
        rw [hgt]
        by_cases ht : t ∈ S₀
        · have hpos : 0 < ‖φ₀ t‖ := by
            have : M + ε < ‖φ₀ t‖ := ht
            linarith
          simp only [g, indicator_of_mem ht, norm_div, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
        · simp [g, indicator_of_notMem ht]
      rw [integral_congr_ae hcongr, integral_indicator_const 1 hS₀_meas, smul_eq_mul, mul_one]
    have hbound : ∫ t in S₀, ‖φ₀ t‖ ∂μT ≤ M * μT.real S₀ := by
      have hnonneg : 0 ≤ ∫ t in S₀, ‖φ₀ t‖ ∂μT :=
        setIntegral_nonneg hS₀_meas fun t _ ↦ norm_nonneg _
      have h1 : ‖Λ (l2ToL1 gL2)‖ ≤ M * ‖l2ToL1 gL2‖ :=
        (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))
      rw [hrepr gL2, hLHS, Complex.norm_real, Real.norm_of_nonneg hnonneg,
        norm_l2ToL1_le_integral, hnorm_gL2] at h1
      exact h1
    have hlow : (M + ε) * μT.real S₀ ≤ ∫ t in S₀, ‖φ₀ t‖ ∂μT := by
      have hint : IntegrableOn (fun t ↦ ‖φ₀ t‖) S₀ μT := by
        have h1 : Integrable (fun t ↦ ‖φ t‖) μT := (Lp.memLp φ).integrable one_le_two |>.norm
        exact (h1.congr (hφ₀_ae.mono fun t ht ↦ by dsimp only; rw [ht])).integrableOn
      have hconst : (M + ε) * μT.real S₀ = ∫ _ in S₀, (M + ε) ∂μT := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μT S₀)) hint hS₀_meas
        fun t ht ↦ le_of_lt ht
    have hzero_real : μT.real S₀ = 0 := by
      have hle : ε * μT.real S₀ ≤ 0 := by linarith
      have hnn : 0 ≤ μT.real S₀ := ENNReal.toReal_nonneg
      nlinarith
    have hS₀_null : μT S₀ = 0 := by
      have hne : μT S₀ ≠ ∞ := measure_ne_top μT S₀
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hne] using hzero_real
    have hae_S₀ : ∀ᵐ t ∂μT, t ∉ S₀ := by
      rw [ae_iff]; simpa [S₀] using hS₀_null
    filter_upwards [hae_S₀, hφ₀_ae] with t ht hφt
    rw [hφt]
    exact not_lt.mp ht
  filter_upwards [ae_all_iff.mpr hstep] with t ht
  by_contra hgt
  push Not at hgt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  have htk := ht k
  linarith

/-! ### Part 2: Hahn–Banach Hardy decomposition from polynomial $L^1$ bounds -/

/-- Analytic polynomial evaluation on `ℂ`. -/
def evalPoly (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ s, c k * z ^ k

lemma evalPoly_def (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    evalPoly s c z = ∑ k ∈ s, c k * z ^ k := rfl

@[simp]
lemma evalPoly_empty (c : ℕ → ℂ) (z : ℂ) : evalPoly ∅ c z = 0 := by
  simp [evalPoly]

/-- Polynomial-duality decomposition on `UnitAddCircle`: if `g ∈ C(UnitAddCircle, ℂ)` satisfies
`‖∫ t, g t * e(t) * P(e(t))‖ ≤ M * ∫ t, ‖P(e(t))‖` for all analytic polynomials `P`, then
`g = H + φ` in `L²(𝕋)` for some `H ∈ TauCeti.HardySpace` and `φ ∈ L²(𝕋)` with `‖φ‖ ≤ M` a.e. -/
theorem exists_hardy_sub_bdd_of_poly_bound (g : C(UnitAddCircle, ℂ)) {M : ℝ} (hM : 0 ≤ M)
    (hpoly : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∫ t : UnitAddCircle, g t * (AddCircle.toCircle t : ℂ) *
          evalPoly s c (AddCircle.toCircle t : ℂ) ∂μT‖ ≤
        M * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT) :
    ∃ (H : TauCeti.HardySpace) (φ : Lp ℂ 2 μT),
      ContinuousMap.toLp 2 μT ℂ g - (H : Lp ℂ 2 μT) = φ ∧
      (∀ᵐ t ∂μT, ‖φ t‖ ≤ M) := by
  -- Define the continuous linear functional `Φ : Lp ℂ 1 μT →L[ℂ] ℂ`, `f ↦ ∫ g * f`.
  obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  have hMg_nn : 0 ≤ max Mg 0 := le_max_right _ _
  have hInt_mul : ∀ f : Lp ℂ 1 μT, Integrable (fun t ↦ g t * f t) μT := fun f ↦ by
    refine ((Lp.memLp f).integrable le_rfl).norm.const_mul (max Mg 0) |>.mono'
      (g.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (.of_forall fun t ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMg t (mem_univ t)).trans (le_max_left _ _)) (norm_nonneg _)
  let Φ : StrongDual ℂ (Lp ℂ 1 μT) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ t, g t * f t ∂μT
        map_add' := fun f₁ f₂ ↦ by
          have hcongr : (fun t ↦ g t * (f₁ + f₂) t) =ᵐ[μT]
              fun t ↦ g t * f₁ t + g t * f₂ t := by
            filter_upwards [Lp.coeFn_add f₁ f₂] with t ht
            rw [ht, Pi.add_apply, mul_add]
          rw [integral_congr_ae hcongr, integral_add (hInt_mul f₁) (hInt_mul f₂)]
        map_smul' := fun c f ↦ by
          have hcongr : (fun t ↦ g t * (c • f) t) =ᵐ[μT] fun t ↦ c * (g t * f t) := by
            filter_upwards [Lp.coeFn_smul c f] with t ht
            rw [ht, Pi.smul_apply, smul_eq_mul]; ring
          rw [integral_congr_ae hcongr, integral_const_mul]; rfl }
      (max Mg 0) (fun f ↦ by
        change ‖∫ t, g t * f t ∂μT‖ ≤ max Mg 0 * ‖f‖
        have h1 : ‖∫ t, g t * f t ∂μT‖ ≤ ∫ t, max Mg 0 * ‖f t‖ ∂μT := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (((Lp.memLp f).integrable le_rfl).norm.const_mul _) (.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hMg t (mem_univ t)).trans (le_max_left _ _))
            (norm_nonneg _)
        rw [integral_const_mul] at h1
        have hnorm : ∫ t, ‖f t‖ ∂μT = ‖f‖ := by
          rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
            ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
        rw [hnorm] at h1
        exact h1)
  -- Subspace `V` spanned by `{fourierLp 1 (k + 1) | k : ℕ}` in `Lp ℂ 1 μT`.
  let e : ℕ → Lp ℂ 1 μT := fun k ↦ fourierLp (T := 1) 1 ((k + 1 : ℕ) : ℤ)
  let V : Submodule ℂ (Lp ℂ 1 μT) := Submodule.span ℂ (Set.range e)
  -- Check that on `V`, `‖Φ v‖ ≤ M * ‖v‖`.
  have hΦ_V : ∀ v : V, ‖Φ v.1‖ ≤ M * ‖v‖ := by
    rintro ⟨v, hv⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
    obtain ⟨c, rfl⟩ := hv
    set s : Finset ℕ := c.support
    have hsum_ae : (⇑(∑ k ∈ s, c k • e k) : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t ↦ (AddCircle.toCircle t : ℂ) * evalPoly s c (AddCircle.toCircle t : ℂ) := by
      have hfin : (⇑(∑ k ∈ s, c k • e k) : UnitAddCircle → ℂ) =ᵐ[μT]
          fun t ↦ ∑ k ∈ s, (c k • e k) t := by
        induction s using Finset.cons_induction with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 1 μT] with t ht
          rw [Finset.sum_empty]
          exact ht
        | cons a t ha ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add (c a • e a) (∑ k ∈ t, c k • e k), ih] with x hadd hih
          rw [hadd, Pi.add_apply, hih, Finset.sum_cons]
      have hterm : ∀ k ∈ s, (⇑(c k • e k) : UnitAddCircle → ℂ) =ᵐ[μT]
          fun t ↦ c k * ((AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ) ^ k) := by
        intro k _
        filter_upwards [Lp.coeFn_smul (c k) (e k),
          ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μT (fourier (T := 1) ((k + 1 : ℕ) : ℤ))]
          with t h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul,
          show e k t = fourier (T := 1) ((k + 1 : ℕ) : ℤ) t from h2,
          fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, pow_succ']
      filter_upwards [hfin, (ae_ball_iff s.countable_toSet).mpr hterm] with t h1 h2
      rw [h1]
      simp only [evalPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [h2 k hk]; ring
    have hLHS : Φ (∑ k ∈ s, c k • e k) =
        ∫ t, g t * (AddCircle.toCircle t : ℂ) * evalPoly s c (AddCircle.toCircle t : ℂ) ∂μT := by
      change ∫ t, g t * (∑ k ∈ s, c k • e k) t ∂μT = _
      refine integral_congr_ae ?_
      filter_upwards [hsum_ae] with t ht
      rw [ht, mul_assoc]
    have hRHS : ‖(⟨∑ k ∈ s, c k • e k, Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)⟩ : V)‖ =
        ∫ t, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := by
      change ‖∑ k ∈ s, c k • e k‖ = _
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      refine integral_congr_ae ?_
      filter_upwards [hsum_ae] with t ht
      rw [ht, norm_mul, Circle.norm_coe, one_mul]
    have hsum_eq : ∑ k ∈ s, c k • e k = Finsupp.sum c fun k a ↦ a • e k := rfl
    rw [show (⟨Finsupp.sum c fun k a ↦ a • e k, _⟩ : V).1 = ∑ k ∈ s, c k • e k from rfl,
      hLHS]
    calc ‖∫ t, g t * (AddCircle.toCircle t : ℂ) * evalPoly s c (AddCircle.toCircle t : ℂ) ∂μT‖
        ≤ M * ∫ t, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := hpoly s c
      _ = M * ‖(⟨Finsupp.sum c fun k a ↦ a • e k, _⟩ : V)‖ := by rw [← hRHS]; rfl
  -- Restrict `Φ` to `V` and extend by Hahn–Banach.
  let ΦV : StrongDual ℂ V := Φ.comp V.subtypeL
  have hΦV_norm : ‖ΦV‖ ≤ M := ContinuousLinearMap.opNorm_le_bound ΦV hM hΦ_V
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq V ΦV
  have hΛ_le : ‖Λ‖ ≤ M := hΛ_norm.le.trans hΦV_norm
  obtain ⟨φ, hφ_repr, hφ_bound⟩ := exists_Linfty_repr_of_L1_dual hM Λ hΛ_le
  -- Show `g_L2 - φ ∈ TauCeti.hardySubmodule`.
  let gL2 : Lp ℂ 2 μT := ContinuousMap.toLp 2 μT ℂ g
  have hmem : gL2 - φ ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro n hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, -n = ((k + 1 : ℕ) : ℤ) :=
      ⟨(-n - 1).toNat, by omega⟩
    let fk : Lp ℂ 2 μT := fourierLp (T := 1) 2 ((k + 1 : ℕ) : ℤ)
    have hfk_l1 : l2ToL1 fk = e k := by
      apply Lp.ext
      filter_upwards [l2ToL1_coeFn_ae fk,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (fourier (T := 1) ((k + 1 : ℕ) : ℤ)),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μT (fourier (T := 1) ((k + 1 : ℕ) : ℤ))]
        with t h1 h2 h3
      rw [h1, show fk t = _ from h2, show e k t = _ from h3]
    have hΛ_fk : Λ (e k) = Φ (e k) := by
      have hv : e k ∈ V := Submodule.subset_span ⟨k, rfl⟩
      exact hΛ_ext ⟨e k, hv⟩
    have hEq_int : ∫ t, φ t * fk t ∂μT = ∫ t, g t * fk t ∂μT := by
      rw [← hφ_repr fk, hfk_l1, hΛ_fk]
      change ∫ t, g t * (e k) t ∂μT = ∫ t, g t * fk t ∂μT
      refine integral_congr_ae ?_
      filter_upwards [
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (fourier (T := 1) ((k + 1 : ℕ) : ℤ)),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μT (fourier (T := 1) ((k + 1 : ℕ) : ℤ))]
        with t h2 h3
      rw [show fk t = _ from h2, show e k t = _ from h3]
    rw [fourierCoeff, hk]
    have hcongr : (fun t ↦ fourier (T := 1) ((k + 1 : ℕ) : ℤ) t • (gL2 - φ) t) =ᵐ[μT]
        fun t ↦ g t * fk t - φ t * fk t := by
      filter_upwards [Lp.coeFn_sub gL2 φ,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT g,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT (fourier (T := 1) ((k + 1 : ℕ) : ℤ))]
        with t hsub hg hfk
      rw [hsub, Pi.sub_apply, show gL2 t = g t from hg, show fk t = _ from hfk, smul_eq_mul]
      ring
    have hint1 : Integrable (fun t ↦ g t * fk t) μT := by
      refine ((Lp.memLp fk).integrable one_le_two).norm.const_mul (max Mg 0) |>.mono'
        (g.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fk)) (.of_forall fun t ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hMg t (mem_univ t)).trans (le_max_left _ _)) (norm_nonneg _)
    have hint2 : Integrable (fun t ↦ φ t * fk t) μT :=
      (Lp.memLp φ).integrable_mul (Lp.memLp fk)
    rw [integral_congr_ae hcongr, integral_sub hint1 hint2, hEq_int, sub_self]
  refine ⟨⟨gL2 - φ, hmem⟩, φ, ?_, hφ_bound⟩
  simp [gL2]

/-! ### Part 3: Cauchy transform + Green–Stokes $\bar\partial$-solver and Schwarz symmetrization -/

private lemma conjWirtingerDeriv_schwarzSym {b : ℂ → ℂ} {z : ℂ}
    (hb : DifferentiableAt ℝ b (conj z)) :
    TauCeti.conjWirtingerDeriv (fun w ↦ conj (b (conj w))) z 1 =
      conj (TauCeti.conjWirtingerDeriv b (conj z) 1) := by
  have hcomp : HasFDerivAt (fun w ↦ conj (b (conj w)))
      ((Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ b (conj z))).comp
        Complex.conjCLE.toContinuousLinearMap) z :=
    (Complex.conjCLE.hasFDerivAt.comp (conj z) hb.hasFDerivAt).comp z Complex.conjCLE.hasFDerivAt
  rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I, ContinuousLinearMap.map_neg, smul_eq_mul,
    mul_one, map_add, map_mul, map_inv₀, map_ofNat]
  ring

private lemma contDiffOn_schwarzSym {b : ℂ → ℂ} {R : ℝ}
    (hb : ContDiffOn ℝ 1 b (ball (0 : ℂ) R)) :
    ContDiffOn ℝ 1 (fun w ↦ conj (b (conj w))) (ball (0 : ℂ) R) := by
  have h1 : ContDiffOn ℝ 1 (fun w ↦ b (conj w)) (ball (0 : ℂ) R) :=
    hb.comp Complex.conjCLE.contDiff.contDiffOn fun z hz ↦ by
      simpa [mem_ball_zero_iff] using hz
  exact Complex.conjCLE.contDiff.comp_contDiffOn h1

/-- Circle-integral to Haar-integral identity for `circleMap 0 1` on `[0, 2π]`. -/
private lemma circleIntegral_eq_haarIntegral (f : ℂ → ℂ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) θ * f (circleMap 0 1 θ)) =
      (2 * Real.pi * Complex.I) *
        ∫ t : UnitAddCircle, (AddCircle.toCircle t : ℂ) * f (AddCircle.toCircle t : ℂ) ∂μT := by
  have hderiv : ∀ θ : ℝ, deriv (circleMap 0 1) θ * f (circleMap 0 1 θ) =
      Complex.I * (circleMap 0 1 θ * f (circleMap 0 1 θ)) := fun θ ↦ by
    rw [deriv_circleMap]; ring
  simp_rw [hderiv, intervalIntegral.integral_const_mul]
  have havg := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z ↦ z * f z) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at havg
  rw [havg, Real.circleAverage_def, Complex.real_smul]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp

/-- Green–Stokes identity for a globally `C¹` function `b₀` paired with an analytic polynomial `P`
on the unit disc `ball 0 1`. -/
private lemma haarIntegral_mul_poly_eq_areaIntegral {b₀ : ℂ → ℂ} (hb₀ : ContDiff ℝ 1 b₀)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    (∫ t : UnitAddCircle, b₀ (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ) *
        evalPoly s c (AddCircle.toCircle t : ℂ) ∂μT) =
      (Real.pi : ℂ)⁻¹ *
        ∫ z in ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b₀ z 1 * evalPoly s c z := by
  let P : ℂ → ℂ := evalPoly s c
  have hP_diff : Differentiable ℂ P := fun z ↦
    DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_id.pow k).const_mul (c k)
  have hP_c1 : ContDiff ℝ 1 P := (hP_diff.contDiff (n := 1)).restrict_scalars ℝ
  have hprod_c1 : ContDiff ℝ 1 (fun z ↦ b₀ z * P z) := hb₀.mul hP_c1
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi)
  have hclosed : circleMap 0 1 0 = circleMap 0 1 (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 1) 0).symm
  have hgreen := (PaperLib.Green.green_ac_complex Real.two_pi_pos hac hclosed hprod_c1).2.2
  simp only [smul_eq_mul] at hgreen
  rw [circleIntegral_eq_haarIntegral (fun z ↦ b₀ z * P z)] at hgreen
  have hdbar : ∀ z : ℂ,
      TauCeti.conjWirtingerDeriv (fun w ↦ b₀ w * P w) z 1 =
        TauCeti.conjWirtingerDeriv b₀ z 1 * P z := fun z ↦ by
    have h := TauCeti.conjWirtingerDeriv_fun_mul (hb₀.differentiable one_ne_zero z)
      (hP_c1.differentiable one_ne_zero z)
    have hP0 : TauCeti.conjWirtingerDeriv P z = 0 := (hP_diff z).conjWirtingerDeriv_eq_zero
    have h1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) h
    simp only [hP0, smul_zero, zero_add, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h1
    rw [h1, mul_comm]
  have harea : (∫ z : ℂ, (TauCeti.Green.windingWeight (circleMap 0 1) 0 (2 * Real.pi) z : ℂ) *
        TauCeti.conjWirtingerDeriv (fun w ↦ b₀ w * P w) z 1) =
      ∫ z in ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b₀ z 1 * P z := by
    have hfun : (fun z : ℂ ↦
          (TauCeti.Green.windingWeight (circleMap 0 1) 0 (2 * Real.pi) z : ℂ) *
            TauCeti.conjWirtingerDeriv (fun w ↦ b₀ w * P w) z 1) =
        (ball (0 : ℂ) 1).indicator (fun z ↦ TauCeti.conjWirtingerDeriv b₀ z 1 * P z) := by
      funext z
      rw [TauCeti.Green.Examples.windingWeight_circleMap zero_lt_one, hdbar]
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz]
    rw [hfun, integral_indicator measurableSet_ball]
  rw [harea] at hgreen
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hEq : (∫ t : UnitAddCircle, (AddCircle.toCircle t : ℂ) *
        (b₀ (AddCircle.toCircle t : ℂ) * P (AddCircle.toCircle t : ℂ)) ∂μT) =
      (Real.pi : ℂ)⁻¹ * ∫ z in ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b₀ z 1 * P z := by
    apply mul_left_cancel₀ h2piI
    rw [hgreen]
    field_simp
  rw [← hEq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  ring

/-- Uniform radial convergence of a continuous function on `closedBall 0 1` to its circle
restriction in `L²(𝕋)`. -/
lemma tendsto_eLpNorm_continuousOn_closedBall {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        f ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - f (AddCircle.toCircle t : ℂ)) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have huc : UniformContinuousOn f (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hf
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ_r, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    cases ε with
    | top => exact ⟨1, zero_lt_one, le_top⟩
    | coe x =>
      have hx : 0 < (x : ℝ) := by exact_mod_cast hε
      exact ⟨x, hx, by simp⟩
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc δ_r hδ_pos
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), max 0 (1 - η) < r ∧ r < 1 :=
    eventually_of_mem (Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith))) fun _ hr ↦ hr
  filter_upwards [hev] with r hr
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr.1.le
  have hr1 : r ≤ 1 := hr.2.le
  have hmeas_diff : AEStronglyMeasurable (fun t : UnitAddCircle ↦
      f ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - f (AddCircle.toCircle t : ℂ)) μT := by
    have h1 : Continuous fun t : UnitAddCircle ↦ f ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
      hf.comp_continuous
        (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
        fun t ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hr0]
          exact hr1
    have h2 : Continuous fun t : UnitAddCircle ↦ f (AddCircle.toCircle t : ℂ) :=
      hf.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
        fun t ↦ by rw [mem_closedBall_zero_iff, Circle.norm_coe]
    exact (h1.sub h2).aestronglyMeasurable
  have hpt : ∀ t : UnitAddCircle,
      ‖f ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - f (AddCircle.toCircle t : ℂ)‖ ≤ δ_r := by
    intro t
    have hmem1 : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr0]
      exact hr1
    have hmem2 : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]
    have hdist : dist ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle t : ℂ) < η := by
      rw [dist_eq_norm, show (r : ℂ) * (AddCircle.toCircle t : ℂ) - (AddCircle.toCircle t : ℂ) =
        (((r - 1 : ℝ) : ℂ)) * (AddCircle.toCircle t : ℂ) by push_cast; ring,
        norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr hr.2)]
      linarith [le_max_right (0 : ℝ) (1 - η)]
    rw [← dist_eq_norm]
    exact (hη _ hmem1 _ hmem2 hdist).le
  calc eLpNorm (fun t : UnitAddCircle ↦
          f ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - f (AddCircle.toCircle t : ℂ)) 2 μT
      ≤ μT Set.univ ^ (1 / (2 : ℝ)) * ENNReal.ofReal δ_r := by
        simpa using eLpNorm_le_of_ae_bound hmeas_diff (.of_forall hpt)
    _ = ENNReal.ofReal δ_r := by simp [measure_univ]
    _ ≤ ε := hδ_le

/-- **Bounded $\bar\partial$-solver from $L^1$ polynomial duality (general version)**: given `μ`
of class `C¹` on `ball 0 R` (`1 < R`) satisfying `‖∫_{B(0,1)} μ P‖ ≤ π M ∫_𝕋 ‖P‖` for all analytic
polynomials `P`, there exists a `C¹` function `b` on `ball 0 1` with `∂̄ b = μ` on `ball 0 1` and
a boundary function `φ : Lp ℂ 2 μT` with `‖φ t‖ ≤ M` a.e. such that `b(r e(t)) → φ(t)` in `L²(𝕋)`
as `r → 1⁻`. -/
theorem exists_dbar_solution_of_poly_bound_raw {R M : ℝ} (hR : 1 < R) (hM : 0 ≤ M) {μ : ℂ → ℂ}
    (hμ : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R))
    (hpoly : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖ ≤
        Real.pi * M * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT) :
    ∃ (b : ℂ → ℂ) (φ : Lp ℂ 2 μT),
      ContDiffOn ℝ 1 b (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b z 1 = μ z) ∧
      (∀ᵐ t ∂μT, ‖φ t‖ ≤ M) ∧
      Tendsto (fun r : ℝ ↦
        eLpNorm (fun t : UnitAddCircle ↦
          b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  -- Step 1: Smooth cutoff `bump` equal to 1 on `closedBall 0 1`, supported in `ball 0 R`.
  set r₁ : ℝ := (1 + R) / 2
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  let bump : ContDiffBump (0 : ℂ) := ⟨1, r₁, zero_lt_one, hr₁_gt⟩
  let μc : ℂ → ℂ := fun z ↦ (bump z : ℂ) * μ z
  have hμc_supp : HasCompactSupport μc :=
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hμc_eq : ∀ z ∈ closedBall (0 : ℂ) 1, μc z = μ z := fun z hz ↦ by
    simp [μc, bump.one_of_mem_closedBall hz]
  have hμc_c1 : ContDiff ℝ 1 μc := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · exact (Complex.ofRealCLM.contDiff.comp (bump.contDiff (n := 1))).contDiffAt.mul
        ((hμ z hz).contDiffAt (isOpen_ball.mem_nhds hz))
    · have hnot : z ∉ tsupport (bump : ℂ → ℝ) := fun hmem ↦ by
        have hcb : z ∈ closedBall (0 : ℂ) r₁ := by
          rw [bump.tsupport_eq] at hmem; exact hmem
        exact hz (mem_ball.mpr ((mem_closedBall.mp hcb).trans_lt hr₁_lt))
      have h0 : μc =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport (bump : ℂ → ℝ)).isOpen_compl.mem_nhds hnot] with w hw
        simp [μc, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  -- Step 2: Cauchy transform `b₀ = T(μc)`.
  let b₀ : ℂ → ℂ := TauCeti.cauchyTransform μc
  have hb₀_c1 : ContDiff ℝ 1 b₀ := hμc_supp.contDiff_cauchyTransform hμc_c1
  have hb₀_dbar : ∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b₀ z 1 = μ z := fun z hz ↦ by
    rw [hμc_supp.conjWirtingerDeriv_cauchyTransform hμc_c1 z,
      hμc_eq z (ball_subset_closedBall hz)]
  -- Step 3: Polynomial $L^1$ duality bound for `b₀|_𝕋`.
  let g : C(UnitAddCircle, ℂ) :=
    ⟨fun t ↦ b₀ (AddCircle.toCircle t : ℂ),
      hb₀_c1.continuous.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)⟩
  have hg_poly : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∫ t : UnitAddCircle, g t * (AddCircle.toCircle t : ℂ) *
          evalPoly s c (AddCircle.toCircle t : ℂ) ∂μT‖ ≤
        M * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := by
    intro s c
    have hEq := haarIntegral_mul_poly_eq_areaIntegral hb₀_c1 s c
    have hcongr : (∫ z in ball (0 : ℂ) 1,
          TauCeti.conjWirtingerDeriv b₀ z 1 * evalPoly s c z) =
        ∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z :=
      setIntegral_congr_fun measurableSet_ball fun z hz ↦ by rw [hb₀_dbar z hz]
    change ‖∫ t : UnitAddCircle, b₀ (AddCircle.toCircle t : ℂ) * (AddCircle.toCircle t : ℂ) *
        evalPoly s c (AddCircle.toCircle t : ℂ) ∂μT‖ ≤ _
    rw [hEq, hcongr, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc Real.pi⁻¹ * ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖
        ≤ Real.pi⁻¹ * (Real.pi * M *
            ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT) :=
          mul_le_mul_of_nonneg_left (hpoly s c) (inv_nonneg.mpr Real.pi_pos.le)
      _ = M * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT := by
          field_simp [Real.pi_ne_zero]
  -- Step 4: Obtain Hardy correction `H` and bounded `φ₀`, set `b₁ = b₀ - H.diskFunction`.
  obtain ⟨H, φ₀, hH_eq, hφ₀_bd⟩ := exists_hardy_sub_bdd_of_poly_bound g hM hg_poly
  let b₁ : ℂ → ℂ := fun z ↦ b₀ z - H.diskFunction z
  have hH_c1 : ContDiffOn ℝ 1 H.diskFunction (ball (0 : ℂ) 1) :=
    (H.differentiableOn_diskFunction.contDiffOn isOpen_ball).restrict_scalars ℝ
  have hb₁_c1 : ContDiffOn ℝ 1 b₁ (ball (0 : ℂ) 1) := hb₀_c1.contDiffOn.sub hH_c1
  have hb₁_dbar : ∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b₁ z 1 = μ z := fun z hz ↦ by
    have hH_diff : DifferentiableAt ℂ H.diskFunction z :=
      H.differentiableOn_diskFunction.differentiableAt (isOpen_ball.mem_nhds hz)
    have hsub := TauCeti.conjWirtingerDeriv_sub (hb₀_c1.differentiable one_ne_zero z)
      (hH_diff.restrictScalars ℝ)
    have h1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hsub
    simp only [hH_diff.conjWirtingerDeriv_eq_zero, sub_zero] at h1
    exact h1.trans (hb₀_dbar z hz)
  have hb₁_rad : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        b₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ₀ t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hφ₀_ae : (φ₀ : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t ↦ b₀ (AddCircle.toCircle t : ℂ) - (H : Lp ℂ 2 μT) t := by
      rw [← hH_eq]
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 μT ℂ g) (H : Lp ℂ 2 μT),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT g] with t h1 h2
      rw [h1, Pi.sub_apply, h2]; rfl
    have h0 := tendsto_eLpNorm_continuousOn_closedBall hb₀_c1.continuous.continuousOn
    have hH := H.tendsto_eLpNorm_diskFunction_sub
    have hsum : Tendsto (fun r : ℝ ↦
        eLpNorm (fun t : UnitAddCircle ↦
          b₀ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - b₀ (AddCircle.toCircle t : ℂ)) 2 μT +
        eLpNorm (fun t : UnitAddCircle ↦
          H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (H : Lp ℂ 2 μT) t) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using h0.add hH
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
      tendsto_const_nhds hsum (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r _
    let u₁ : UnitAddCircle → ℂ := fun t ↦
      b₀ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - b₀ (AddCircle.toCircle t : ℂ)
    let u₂ : UnitAddCircle → ℂ := fun t ↦
      H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (H : Lp ℂ 2 μT) t
    have htri : eLpNorm (fun t : UnitAddCircle ↦
        b₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ₀ t) 2 μT =
        eLpNorm (u₁ + (-u₂)) 2 μT := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hφ₀_ae] with t ht
      rw [ht]; simp only [b₁, u₁, u₂, Pi.add_apply, Pi.neg_apply]; ring
    rw [htri]
    calc eLpNorm (u₁ + (-u₂)) 2 μT
        ≤ eLpNorm u₁ 2 μT + eLpNorm (-u₂) 2 μT := eLpNorm_add_le one_le_two
      _ = eLpNorm u₁ 2 μT + eLpNorm u₂ 2 μT := by rw [eLpNorm_neg]
  exact ⟨b₁, φ₀, hb₁_c1, hb₁_dbar, hφ₀_bd, hb₁_rad⟩

/-- **Bounded $\bar\partial$-solver from $L^1$ polynomial duality (Schwarz-symmetric version)**:
given Schwarz-symmetric `μ` of class `C¹` on `ball 0 R` (`1 < R`) satisfying
`‖∫_{B(0,1)} μ P‖ ≤ π M ∫_𝕋 ‖P‖` for all analytic polynomials `P`, there exists a Schwarz-symmetric
`C¹` function `b` on `ball 0 1` with `∂̄ b = μ` on `ball 0 1` and a boundary function
`φ : Lp ℂ 2 μT` with `‖φ t‖ ≤ M` a.e. such that `b(r e(t)) → φ(t)` in `L²(𝕋)` as `r → 1⁻`. -/
theorem exists_dbar_solution_of_poly_bound {R M : ℝ} (hR : 1 < R) (hM : 0 ≤ M) {μ : ℂ → ℂ}
    (hμ : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R))
    (hsym : ∀ z ∈ ball (0 : ℂ) 1, conj (μ (conj z)) = μ z)
    (hpoly : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖ ≤
        Real.pi * M * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT) :
    ∃ (b : ℂ → ℂ) (φ : Lp ℂ 2 μT),
      ContDiffOn ℝ 1 b (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b z 1 = μ z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, conj (b (conj z)) = b z) ∧
      (∀ᵐ t ∂μT, ‖φ t‖ ≤ M) ∧
      Tendsto (fun r : ℝ ↦
        eLpNorm (fun t : UnitAddCircle ↦
          b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨b₁, φ₀, hb₁_c1, hb₁_dbar, hφ₀_bd, hb₁_rad⟩ :=
    exists_dbar_solution_of_poly_bound_raw hR hM hμ hpoly
  -- Schwarz symmetrization `b z = (b₁ z + conj (b₁ (conj z))) / 2`.
  let b : ℂ → ℂ := fun z ↦ (b₁ z + conj (b₁ (conj z))) / 2
  have hneg_mp : MeasurePreserving (fun t : UnitAddCircle ↦ -t) μT μT :=
    Measure.measurePreserving_neg μT
  have hφ_sym_mem : MemLp (fun t : UnitAddCircle ↦ (φ₀ t + conj (φ₀ (-t))) / 2) 2 μT := by
    have hcomp : MemLp (fun t : UnitAddCircle ↦ φ₀ (-t)) 2 μT :=
      (Lp.memLp φ₀).comp_measurePreserving hneg_mp
    have h1_meas : AEStronglyMeasurable (fun t : UnitAddCircle ↦ conj (φ₀ (-t))) μT :=
      Complex.continuous_conj.comp_aestronglyMeasurable hcomp.aestronglyMeasurable
    have h1 : MemLp (fun t : UnitAddCircle ↦ conj (φ₀ (-t))) 2 μT := by
      rw [memLp_iff]
      have heq : eLpNorm (fun t : UnitAddCircle ↦ conj (φ₀ (-t))) 2 μT =
          eLpNorm (fun t : UnitAddCircle ↦ φ₀ (-t)) 2 μT :=
        eLpNorm_congr_norm_ae h1_meas hcomp.aestronglyMeasurable (.of_forall fun _ ↦ by simp)
      rw [heq]
      exact hcomp.eLpNorm_lt_top
    have hadd : MemLp (fun t : UnitAddCircle ↦ (2 : ℂ)⁻¹ * (φ₀ t + conj (φ₀ (-t)))) 2 μT :=
      ((Lp.memLp φ₀).add h1).const_mul (2 : ℂ)⁻¹
    rw [memLp_iff, eLpNorm_congr_ae (.of_forall fun t ↦ by ring :
      (fun t : UnitAddCircle ↦ (φ₀ t + conj (φ₀ (-t))) / 2) =ᵐ[μT]
        fun t ↦ (2 : ℂ)⁻¹ * (φ₀ t + conj (φ₀ (-t))))]
    exact hadd.eLpNorm_lt_top
  let φ : Lp ℂ 2 μT := hφ_sym_mem.toLp (fun t : UnitAddCircle ↦ (φ₀ t + conj (φ₀ (-t))) / 2)
  have hφ_ae : (φ : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ (φ₀ t + conj (φ₀ (-t))) / 2 :=
    hφ_sym_mem.coeFn_toLp
  refine ⟨b, φ, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContDiffOn ℝ 1 b (ball 0 1)
    exact (hb₁_c1.add (contDiffOn_schwarzSym hb₁_c1)).div_const 2
  · -- ∂̄ b = μ on ball 0 1
    intro z hz
    have hconj_z : conj z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
    have hdiff₁ : DifferentiableAt ℝ b₁ z :=
      ((hb₁_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hdiff₁c : DifferentiableAt ℝ b₁ (conj z) :=
      ((hb₁_c1 (conj z) hconj_z).contDiffAt (isOpen_ball.mem_nhds hconj_z)).differentiableAt
        one_ne_zero
    have hdiff₂ : DifferentiableAt ℝ (fun w ↦ conj (b₁ (conj w))) z :=
      ((contDiffOn_schwarzSym hb₁_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        one_ne_zero
    have hEq : b = (2 : ℂ)⁻¹ • (b₁ + fun w ↦ conj (b₁ (conj w))) := by
      funext w; simp [b, div_eq_inv_mul]
    rw [hEq, TauCeti.conjWirtingerDeriv_const_smul, FunLike.coe_smul, Pi.smul_apply]
    have hadd := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_add hdiff₁ hdiff₂)
    simp only [FunLike.coe_add, Pi.add_apply] at hadd
    rw [hadd, conjWirtingerDeriv_schwarzSym hdiff₁c, hb₁_dbar z hz, hb₁_dbar (conj z) hconj_z,
      hsym z hz, smul_eq_mul]
    ring
  · -- Schwarz symmetry of b
    intro z _
    simp only [b, map_div₀, map_add, map_ofNat, Complex.conj_conj, add_comm]
  · -- ‖φ t‖ ≤ M a.e.
    have hφ₀_neg : ∀ᵐ t ∂μT, ‖φ₀ (-t)‖ ≤ M := hneg_mp.quasiMeasurePreserving.ae hφ₀_bd
    filter_upwards [hφ_ae, hφ₀_bd, hφ₀_neg] with t ht h1 h2
    rw [ht, norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (φ₀ t) (conj (φ₀ (-t)))
    rw [Complex.norm_conj] at htri
    linarith
  · -- Radial L² convergence of b to φ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
      tendsto_const_nhds hb₁_rad (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
    have hr_abs : |r| < 1 := abs_lt.mpr hr
    have hcont_b₁ : Continuous fun t : UnitAddCircle ↦
        b₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
      refine hb₁_c1.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
        fun t ↦ ?_
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact hr_abs
    let d : UnitAddCircle → ℂ := fun t ↦ b₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ₀ t
    let dneg : UnitAddCircle → ℂ := fun t ↦ conj (d (-t))
    have hd_meas : AEStronglyMeasurable d μT :=
      hcont_b₁.aestronglyMeasurable.sub (Lp.aestronglyMeasurable φ₀)
    have hconj_toCircle : ∀ t : UnitAddCircle,
        conj ((r : ℂ) * (AddCircle.toCircle t : ℂ)) =
          (r : ℂ) * (AddCircle.toCircle (-t) : ℂ) := fun t ↦ by
      rw [map_mul, Complex.conj_ofReal, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    have hdiff_ae : (fun t : UnitAddCircle ↦
        b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) =ᵐ[μT]
        (2 : ℂ)⁻¹ • (d + dneg) := by
      filter_upwards [hφ_ae] with t ht
      rw [ht]
      simp only [b, d, dneg, hconj_toCircle, map_sub, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    have hd_neg_meas : AEStronglyMeasurable dneg μT :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        (hd_meas.comp_measurePreserving hneg_mp)
    have hd_neg_norm : eLpNorm dneg 2 μT = eLpNorm d 2 μT := by
      calc eLpNorm dneg 2 μT
          = eLpNorm (d ∘ fun t : UnitAddCircle ↦ -t) 2 μT :=
            eLpNorm_congr_norm_ae hd_neg_meas (hd_meas.comp_measurePreserving hneg_mp)
              (.of_forall fun _ ↦ by simp [dneg])
        _ = eLpNorm d 2 μT := eLpNorm_comp_measurePreserving hd_meas hneg_mp
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_const_smul]
    have hinv2 : ‖(2 : ℂ)⁻¹‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
      rw [eNorm_inv (by norm_num : (2 : ℂ) ≠ 0), eNorm_eq_nnNorm]
      norm_num
    rw [hinv2]
    calc (2 : ℝ≥0∞)⁻¹ * eLpNorm (d + dneg) 2 μT
        ≤ (2 : ℝ≥0∞)⁻¹ * (eLpNorm d 2 μT + eLpNorm dneg 2 μT) :=
          mul_le_mul_right (eLpNorm_add_le one_le_two) _
      _ = (2 : ℝ≥0∞)⁻¹ * (2 * eLpNorm d 2 μT) := by rw [hd_neg_norm, two_mul]
      _ = eLpNorm d 2 μT := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! ### Part 4: Algebraic $L^2$ radial convergence and Poisson-$L^2$ maximum principle -/

/-- If `g₁, g₂` are continuous on `closedBall 0 1` and `b(r e(t)) → φ(t)` in `L²(𝕋)` as `r → 1⁻`,
then `(g₁ + g₂ * b)(r e(t)) → g₁(e(t)) + g₂(e(t)) * φ(t)` in `L²(𝕋)` as `r → 1⁻`. -/
theorem tendsto_eLpNorm_add_mul {g₁ g₂ b : ℂ → ℂ} {φ : Lp ℂ 2 μT}
    (hg₁ : ContinuousOn g₁ (closedBall (0 : ℂ) 1))
    (hg₂ : ContinuousOn g₂ (closedBall (0 : ℂ) 1))
    (hb_cont : ContinuousOn b (ball (0 : ℂ) 1))
    (hb : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        (g₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) +
          g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * b ((r : ℂ) * (AddCircle.toCircle t : ℂ))) -
        (g₁ (AddCircle.toCircle t : ℂ) + g₂ (AddCircle.toCircle t : ℂ) * φ t)) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg₂
  set C₂ : ℝ := max M₂ 0
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have huc₂ : UniformContinuousOn g₂ (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hg₂
  have h1 := tendsto_eLpNorm_continuousOn_closedBall hg₁
  -- Term 3: `(g₂(r e(t)) - g₂(e(t))) * φ t → 0` in `L²`.
  have h3 : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hnormφ : eLpNorm φ 2 μT < ∞ := Lp.eLpNorm_lt_top φ
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hφ0 : eLpNorm φ 2 μT = 0
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      have hbd : ∀ t : UnitAddCircle,
          ‖(g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t‖ ≤
            (2 * C₂) * ‖φ t‖ := fun t ↦ by
        have hmem1 : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hr.1.le]
          exact hr.2.le
        have hmem2 : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, Circle.norm_coe]
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)‖
            ≤ ‖g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ + ‖g₂ (AddCircle.toCircle t : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ C₂ + C₂ := add_le_add ((hM₂ _ hmem1).trans (le_max_left _ _))
              ((hM₂ _ hmem2).trans (le_max_left _ _))
          _ = 2 * C₂ := by ring
      have hmeas_prod : AEStronglyMeasurable (fun t : UnitAddCircle ↦
          (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t)
          μT := by
        have hc1 : Continuous fun t : UnitAddCircle ↦ g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
          hg₂.comp_continuous
            (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
            fun t ↦ by
              rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
                Complex.norm_real, Real.norm_of_nonneg hr.1.le]
              exact hr.2.le
        have hc2 : Continuous fun t : UnitAddCircle ↦ g₂ (AddCircle.toCircle t : ℂ) :=
          hg₂.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
            fun t ↦ by rw [mem_closedBall_zero_iff, Circle.norm_coe]
        exact (hc1.sub hc2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)
      have h2C₂ : 0 ≤ 2 * C₂ := by positivity
      have hle : eLpNorm (fun t : UnitAddCircle ↦
            (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t)
            2 μT ≤
          ENNReal.ofReal (2 * C₂) * eLpNorm φ 2 μT := by
        calc eLpNorm (fun t : UnitAddCircle ↦
                (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t)
              2 μT
            ≤ eLpNorm ((2 * C₂ : ℝ) • (φ : UnitAddCircle → ℂ)) 2 μT :=
              eLpNorm_mono_ae hmeas_prod (.of_forall fun t ↦ by
                simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg h2C₂]
                exact hbd t)
          _ = ENNReal.ofReal (2 * C₂) * eLpNorm φ 2 μT := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal h2C₂]
      rw [hφ0, mul_zero] at hle
      exact hle.trans bot_le
    · set Nφ : ℝ := (eLpNorm φ 2 μT).toReal
      have hNφ_pos : 0 < Nφ := ENNReal.toReal_pos hφ0 hnormφ.ne
      obtain ⟨δ_r, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (δ * Nφ) ≤ ε := by
        cases ε with
        | top => exact ⟨1, zero_lt_one, le_top⟩
        | coe x =>
          have hx : 0 < (x : ℝ) := by exact_mod_cast hε
          refine ⟨(x : ℝ) / Nφ, div_pos hx hNφ_pos, ?_⟩
          rw [div_mul_cancel₀ _ hNφ_pos.ne']; simp
      rw [Metric.uniformContinuousOn_iff] at huc₂
      obtain ⟨η, hη_pos, hη⟩ := huc₂ δ_r hδ_pos
      filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith : 1 - η < 1))] with r hr
      have hr0 : 0 ≤ r := (le_max_left _ _).trans hr.1.le
      have hmeas_prod : AEStronglyMeasurable (fun t : UnitAddCircle ↦
          (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t)
          μT := by
        have hc1 : Continuous fun t : UnitAddCircle ↦ g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
          hg₂.comp_continuous
            (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
            fun t ↦ by
              rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
                Complex.norm_real, Real.norm_of_nonneg hr0]
              exact hr.2.le
        have hc2 : Continuous fun t : UnitAddCircle ↦ g₂ (AddCircle.toCircle t : ℂ) :=
          hg₂.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
            fun t ↦ by rw [mem_closedBall_zero_iff, Circle.norm_coe]
        exact (hc1.sub hc2).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)
      have hpt : ∀ t : UnitAddCircle,
          ‖(g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t‖ ≤
            δ_r * ‖φ t‖ := fun t ↦ by
        have hmem1 : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hr0]
          exact hr.2.le
        have hmem2 : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, Circle.norm_coe]
        have hdist :
            dist ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle t : ℂ) < η := by
          rw [dist_eq_norm, show (r : ℂ) * (AddCircle.toCircle t : ℂ) - (AddCircle.toCircle t : ℂ) =
            (((r - 1 : ℝ) : ℂ)) * (AddCircle.toCircle t : ℂ) by push_cast; ring,
            norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_neg (sub_neg.mpr hr.2)]
          have h1 : 1 - η < r := (le_max_right (0 : ℝ) (1 - η)).trans_lt hr.1
          linarith
        rw [norm_mul, ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (hη _ hmem1 _ hmem2 hdist).le (norm_nonneg _)
      calc eLpNorm (fun t : UnitAddCircle ↦
              (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t)
            2 μT
          ≤ eLpNorm (δ_r • (φ : UnitAddCircle → ℂ)) 2 μT :=
            eLpNorm_mono_ae hmeas_prod (.of_forall fun t ↦ by
              simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hδ_pos.le]
              exact hpt t)
        _ = ENNReal.ofReal δ_r * eLpNorm φ 2 μT := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hδ_pos.le]
        _ = ENNReal.ofReal (δ_r * Nφ) := by
            rw [ENNReal.ofReal_mul hδ_pos.le, ENNReal.ofReal_toReal hnormφ.ne]
        _ ≤ ε := hδ_le
  -- Combine all 3 pieces via triangle inequality.
  have h2 : Tendsto (fun r : ℝ ↦
      ENNReal.ofReal C₂ * eLpNorm (fun t : UnitAddCircle ↦
        b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hb (Or.inr ENNReal.ofReal_ne_top))
  have htot : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        g₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₁ (AddCircle.toCircle t : ℂ)) 2 μT +
      (ENNReal.ofReal C₂ * eLpNorm (fun t : UnitAddCircle ↦
        b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT +
      eLpNorm (fun t : UnitAddCircle ↦
        (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t) 2 μT))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using h1.add (h2.add h3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
    tendsto_const_nhds htot (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  have hr_ball : ∀ t : UnitAddCircle,
      (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hcont_g₂r : Continuous fun t : UnitAddCircle ↦ g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
    hg₂.comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
      fun t ↦ ball_subset_closedBall (hr_ball t)
  have hcont_br : Continuous fun t : UnitAddCircle ↦ b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
    hb_cont.comp_continuous
      (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)) hr_ball
  let f₁ : UnitAddCircle → ℂ := fun t ↦
    g₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₁ (AddCircle.toCircle t : ℂ)
  let f₂ : UnitAddCircle → ℂ := fun t ↦
    g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * (b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t)
  let f₃ : UnitAddCircle → ℂ := fun t ↦
    (g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g₂ (AddCircle.toCircle t : ℂ)) * φ t
  have hf₂ : AEStronglyMeasurable f₂ μT :=
    hcont_g₂r.aestronglyMeasurable.mul
      (hcont_br.aestronglyMeasurable.sub (Lp.aestronglyMeasurable φ))
  have heq : (fun t : UnitAddCircle ↦
      (g₁ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) +
        g₂ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) * b ((r : ℂ) * (AddCircle.toCircle t : ℂ))) -
      (g₁ (AddCircle.toCircle t : ℂ) + g₂ (AddCircle.toCircle t : ℂ) * φ t)) =
      f₁ + (f₂ + f₃) := by
    funext t; simp only [f₁, f₂, f₃, Pi.add_apply]; ring
  rw [heq]
  have hf₂_le : eLpNorm f₂ 2 μT ≤
      ENNReal.ofReal C₂ * eLpNorm (fun t : UnitAddCircle ↦
        b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT := by
    calc eLpNorm f₂ 2 μT
        ≤ eLpNorm (C₂ • fun t : UnitAddCircle ↦
            b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT :=
          eLpNorm_mono_ae hf₂ (.of_forall fun t ↦ by
            simp only [f₂, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC₂, norm_mul]
            exact mul_le_mul_of_nonneg_right
              ((hM₂ _ (ball_subset_closedBall (hr_ball t))).trans (le_max_left _ _))
              (norm_nonneg _))
      _ = ENNReal.ofReal C₂ * eLpNorm (fun t : UnitAddCircle ↦
            b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT := by
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC₂]
  calc eLpNorm (f₁ + (f₂ + f₃)) 2 μT
      ≤ eLpNorm f₁ 2 μT + eLpNorm (f₂ + f₃) 2 μT := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm f₁ 2 μT + (eLpNorm f₂ 2 μT + eLpNorm f₃ 2 μT) :=
        add_le_add_right (eLpNorm_add_le one_le_two) _
    _ ≤ eLpNorm f₁ 2 μT + (ENNReal.ofReal C₂ * eLpNorm (fun t : UnitAddCircle ↦
          b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT + eLpNorm f₃ 2 μT) :=
        add_le_add_right (add_le_add_left hf₂_le _) _

/-- **Poisson–$L^2$ maximum principle on the unit disc**: if `u` is holomorphic on `ball 0 1` and
its radial circle restrictions converge in `L²(𝕋)` as `r → 1⁻` to an `L²`-measurable function `ψ`
with `‖ψ t‖ ≤ K` almost everywhere, then `‖u z‖ ≤ K` for all `z ∈ ball 0 1`. -/
theorem norm_le_of_holomorphic_tendsto_eLpNorm {u : ℂ → ℂ} {ψ : UnitAddCircle → ℂ} {K : ℝ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hψ_meas : AEStronglyMeasurable ψ μT) (hψ_bd : ∀ᵐ t ∂μT, ‖ψ t‖ ≤ K)
    (hrad : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ K := by
  intro z hz
  -- Kernel `P_z(t) = poissonKernel 0 z (toCircle t)` is continuous, nonnegative, integral 1.
  let Pz : UnitAddCircle → ℝ := fun t ↦ poissonKernel 0 z (AddCircle.toCircle t : ℂ)
  have hPz_cont : Continuous Pz :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := sphere 0 1) fun h ↦
      (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
      (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun _ ↦ by
        rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  have hPz_nn : ∀ t, 0 ≤ Pz t := fun t ↦
    TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hz).le)
  have hPz_int : ∫ t, Pz t ∂μT = 1 := by
    have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 z) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at h
    rw [h]
    exact TauCeti.circleAverage_poissonKernel (by simpa using hz)
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn hPz_cont.continuousOn
  set CP : ℝ := max MP 0
  have hCP : 0 ≤ CP := le_max_right _ _
  have hPz_le : ∀ t, Pz t ≤ CP := fun t ↦ by
    have := hMP t (mem_univ t)
    rw [Real.norm_of_nonneg (hPz_nn t)] at this
    exact this.trans (le_max_left _ _)
  -- Poisson representation of `u(r * z)` for `r ∈ (0, 1)`.
  have hrep : ∀ r : ℝ, 0 < r → r < 1 →
      u ((r : ℂ) * z) = ∫ t, Pz t • u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μT := by
    intro r hr0 hr1
    let ur : ℂ → ℂ := fun w ↦ u ((r : ℂ) * w)
    have hur : DiffContOnCl ℂ ur (ball (0 : ℂ) 1) := by
      have hdiff : DifferentiableOn ℂ ur (ball (0 : ℂ) (r⁻¹)) := by
        refine hu.comp (differentiableOn_const (r : ℂ) |>.mul differentiableOn_id) fun w hw ↦ ?_
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hw' : ‖w‖ < r⁻¹ := mem_ball_zero_iff.mp hw
        calc r * ‖w‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hw' hr0
          _ = 1 := mul_inv_cancel₀ hr0.ne'
      have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (r⁻¹) :=
        closedBall_subset_ball (one_lt_inv₀ hr0 |>.mpr hr1)
      refine ⟨hdiff.mono (ball_subset_closedBall.trans hsub), ?_⟩
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hdiff.continuousOn.mono hsub
    have hpois := hur.circleAverage_poissonKernel_smul hz
    have havg := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (poissonKernel 0 z • ur) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at havg
    change ur z = ∫ t : UnitAddCircle, (poissonKernel 0 z • ur) (AddCircle.toCircle t : ℂ) ∂μT
    rw [← hpois, ← havg]
  -- Show `u(r * z) → ∫ Pz • ψ` as `r → 1⁻`.
  have hψ_int : Integrable ψ μT := by
    refine (integrable_const K).mono' hψ_meas hψ_bd
  have hPzψ_int : Integrable (fun t ↦ Pz t • ψ t) μT := by
    refine (hψ_int.norm.const_mul CP).mono'
      (hPz_cont.aestronglyMeasurable.smul hψ_meas) (.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hPz_nn t)]
    exact mul_le_mul_of_nonneg_right (hPz_le t) (norm_nonneg _)
  have htend_rhs : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * z)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ t, Pz t • ψ t ∂μT)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hrad_toReal : Tendsto (fun r : ℝ ↦
        (eLpNorm (fun t : UnitAddCircle ↦
          u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT).toReal)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrad
    have hrad_small : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        (eLpNorm (fun t : UnitAddCircle ↦
          u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT).toReal < ε / (CP + 1) := by
      have hpos : 0 < ε / (CP + 1) := by positivity
      exact (Metric.tendsto_nhds.mp hrad_toReal (ε / (CP + 1)) hpos).mono fun r hr ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hr
        exact hr
    have hrad_fin : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        eLpNorm (fun t : UnitAddCircle ↦
          u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT < ∞ := by
      exact hrad.eventually (gt_mem_nhds ENNReal.zero_lt_top)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1), hrad_small, hrad_fin]
      with r hr hsm hfin
    rw [hrep r hr.1 hr.2, dist_eq_norm]
    have hcont_ur : Continuous fun t : UnitAddCircle ↦
        u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := by
      refine hu.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))
        fun t ↦ ?_
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hPzur_int : Integrable (fun t ↦ Pz t • u ((r : ℂ) * (AddCircle.toCircle t : ℂ))) μT :=
      (hPz_cont.smul hcont_ur).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hPzur_int hPzψ_int]
    have hsub_eq : (fun t ↦ Pz t • u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - Pz t • ψ t) =
        fun t ↦ Pz t • (u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) := by
      funext t; rw [smul_sub]
    rw [hsub_eq]
    have hdiff_meas : AEStronglyMeasurable (fun t : UnitAddCircle ↦
        u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) μT :=
      hcont_ur.aestronglyMeasurable.sub hψ_meas
    have hdiff_int : Integrable (fun t : UnitAddCircle ↦
        ‖u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t‖) μT := by
      have hmem2 : MemLp (fun t : UnitAddCircle ↦
          u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT := hfin
      exact (hmem2.integrable one_le_two).norm
    have hL1_le_L2 : ∫ t, ‖u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t‖ ∂μT ≤
        (eLpNorm (fun t : UnitAddCircle ↦
          u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT).toReal := by
      rw [integral_norm_eq_lintegral_eNorm hdiff_meas,
        ← eLpNorm_one_eq_lintegral_eNorm hdiff_meas]
      refine ENNReal.toReal_mono hfin.ne ?_
      calc eLpNorm (fun t : UnitAddCircle ↦
              u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 1 μT
          ≤ eLpNorm (fun t : UnitAddCircle ↦
              u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT *
              μT Set.univ ^ (1 / (1 : ℝ) - 1 / 2) :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hdiff_meas
        _ = eLpNorm (fun t : UnitAddCircle ↦
              u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT := by simp [measure_univ]
    have hnorm_le : ‖∫ t, Pz t • (u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) ∂μT‖ ≤
        CP * ∫ t, ‖u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t‖ ∂μT := by
      calc ‖∫ t, Pz t • (u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) ∂μT‖
          ≤ ∫ t, ‖Pz t • (u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t)‖ ∂μT :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t, CP * ‖u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t‖ ∂μT := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hdiff_int.const_mul CP) (.of_forall fun t ↦ ?_)
            dsimp only
            rw [norm_smul, Real.norm_of_nonneg (hPz_nn t)]
            exact mul_le_mul_of_nonneg_right (hPz_le t) (norm_nonneg _)
        _ = CP * ∫ t, ‖u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t‖ ∂μT :=
            integral_const_mul _ _
    calc ‖∫ t, Pz t • (u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) ∂μT‖
        ≤ CP * (eLpNorm (fun t : UnitAddCircle ↦
            u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT).toReal :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left hL1_le_L2 hCP)
      _ ≤ (CP + 1) * (eLpNorm (fun t : UnitAddCircle ↦
            u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ t) 2 μT).toReal :=
          mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
      _ < (CP + 1) * (ε / (CP + 1)) := mul_lt_mul_of_pos_left hsm (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Also `u(r * z) → u z` as `r → 1⁻` by continuity of `u` at `z`.
  have htend_lhs : Tendsto (fun r : ℝ ↦ u ((r : ℂ) * z)) (𝓝[<] (1 : ℝ)) (𝓝 (u z)) := by
    have hcont_at : ContinuousAt u z := hu.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
    have hmul : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 z) := by
      have h : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℂ) * z)) :=
        ((Complex.continuous_ofReal.tendsto (1 : ℝ)).mul_const z).mono_left
          (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using h
    exact hcont_at.tendsto.comp hmul
  have huz : u z = ∫ t, Pz t • ψ t ∂μT := tendsto_nhds_unique htend_lhs htend_rhs
  rw [huz]
  calc ‖∫ t, Pz t • ψ t ∂μT‖
      ≤ ∫ t, ‖Pz t • ψ t‖ ∂μT := norm_integral_le_integral_norm _
    _ ≤ ∫ t, Pz t * K ∂μT := by
        refine integral_mono_ae hPzψ_int.norm
          ((hPz_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).mul_const K) ?_
        filter_upwards [hψ_bd] with t ht
        rw [norm_smul, Real.norm_of_nonneg (hPz_nn t)]
        exact mul_le_mul_of_nonneg_left ht (hPz_nn t)
    _ = (∫ t, Pz t ∂μT) * K := integral_mul_const _ _
    _ = K := by rw [hPz_int, one_mul]

end Complex.WickDbar

