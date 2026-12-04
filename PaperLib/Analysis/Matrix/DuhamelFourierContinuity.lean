module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Unitary Duhamel Bounds and Fourier Continuity for Hermitian Trace Functionals

This module establishes:
1. A sharp iterated-derivative bound for the unitary-evolution trace functional
   `u ↦ Tr(exp(i s (X + u Y)))` along a Hermitian matrix pencil via the one-dimensional
   iterated Duhamel integral identity.
2. Smoothness and a uniform `C^{m+2}`-norm continuity bound for the trace functional
   `t ↦ Re Tr(f(X + t Y))` via smooth cutoff, Fourier inversion, and differentiation under the
   integral sign.

## Main results

- `PaperLib.Matrix.norm_iteratedDeriv_trace_exp_i_smul_le`
- `PaperLib.Matrix.contDiff_re_trace_cfc_affine`
- `PaperLib.Matrix.exists_C_norm_iteratedDeriv_re_trace_cfc_le`

## References

* O. Heinävaara, *Tracial joint spectral measures*, *Invent. Math.* 239(2) (2025), 505–526,
  DOI:10.1007/s00222-024-01311-0.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator FourierTransform

namespace PaperLib.Matrix

/-! ### Part 1: Unitary Duhamel Bound -/

section UnitaryDuhamel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

omit [Fintype ι] [DecidableEq ι] in
private lemma isHermitian_add_real_smul {X Y : Matrix ι ι ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (u : ℝ) :
    (X + u • Y).IsHermitian :=
  hX.add (hY.smul (IsSelfAdjoint.all u))

private lemma norm_exp_i_smul_le_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (a : ℝ) :
    ‖NormedSpace.exp (((a : ℂ) * Complex.I) • H)‖ ≤ 1 := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hzero : NormedSpace.exp (((a : ℂ) * Complex.I) • H) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact zero_le_one
  · have hskew : (((a : ℂ) * Complex.I) • H) ∈ skewAdjoint (Matrix ι ι ℂ) := by
      rw [skewAdjoint.mem_iff]
      change ((((a : ℂ) * Complex.I) • H)ᴴ) = -(((a : ℂ) * Complex.I) • H)
      rw [Matrix.conjTranspose_smul, hH.eq]
      simp [Complex.conj_I]
    have hunit : NormedSpace.exp (((a : ℂ) * Complex.I) • H) ∈ unitary (Matrix ι ι ℂ) :=
      NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew
    have : Nontrivial (Matrix ι ι ℂ) := by
      obtain ⟨i₀⟩ := hNonempty
      exact ⟨⟨0, 1, fun h ↦ by simpa using congr_fun (congr_fun h i₀) i₀⟩⟩
    exact (CStarRing.norm_of_mem_unitary hunit).le

private lemma continuous_multilinear_eval_pair {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {T : X → ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ E) F}
    {v : X → (Fin r → E)} (hT : Continuous T) (hv : Continuous v) :
    Continuous (fun x ↦ T x (v x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x ↦ ‖T x - T x₀‖ * ∏ i : Fin r, ‖v x i‖) (𝓝 x₀) (𝓝 0) := by
    have hT0 : Tendsto (fun x ↦ ‖T x - T x₀‖) (𝓝 x₀) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hT.continuousAt)
    have hprod_cont : Continuous (fun x ↦ ∏ i : Fin r, ‖v x i‖) := by
      have hi : ∀ i : Fin r, Continuous (fun x ↦ ‖v x i‖) := fun i ↦
        ((continuous_apply i).comp hv).norm
      fun_prop
    have hv0 : Tendsto (fun x ↦ ∏ i : Fin r, ‖v x i‖) (𝓝 x₀) (𝓝 (∏ i : Fin r, ‖v x₀ i‖)) :=
      hprod_cont.continuousAt
    simpa using hT0.mul hv0
  have h2 : Tendsto (fun x ↦ ‖T x₀ (v x) - T x₀ (v x₀)‖) (𝓝 x₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (((T x₀).cont.comp hv).continuousAt)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by simpa using h1.add h2)
  calc ‖T x (v x) - T x₀ (v x₀)‖
      = ‖(T x - T x₀) (v x) + (T x₀ (v x) - T x₀ (v x₀))‖ := by simp
    _ ≤ ‖(T x - T x₀) (v x)‖ + ‖T x₀ (v x) - T x₀ (v x₀)‖ := norm_add_le _ _
    _ ≤ ‖T x - T x₀‖ * (∏ i : Fin r, ‖v x i‖) + ‖T x₀ (v x) - T x₀ (v x₀)‖ := by
        gcongr
        exact (T x - T x₀).le_opNorm (v x)

private lemma iteratedDeriv_exp_affine_eq (A B : Matrix ι ι ℂ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun u : ℝ ↦ NormedSpace.exp (A + u • B)) t =
      iteratedFDeriv ℝ r (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (A + t • B) (fun _ : Fin r ↦ B) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let L : ℝ →L[ℝ] Matrix ι ι ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight B
  have hfun : (fun u : ℝ ↦ NormedSpace.exp (A + u • B)) =
      fun u ↦ (fun U : Matrix ι ι ℂ ↦ NormedSpace.exp (A + U)) (L u) := by
    ext u
    simp [L]
  have hcont : ContDiff ℝ (r : ℕ∞) (fun U : Matrix ι ι ℂ ↦ NormedSpace.exp (A + U)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (r : ℕ∞))).comp (contDiff_const.add contDiff_id)
  have h1 : iteratedDeriv r (fun u : ℝ ↦ NormedSpace.exp (A + u • B)) t =
      iteratedFDeriv ℝ r (fun U : Matrix ι ι ℂ ↦ NormedSpace.exp (A + U))
        (L t) (fun _ : Fin r ↦ L 1) := by
    have hcomp := L.iteratedFDeriv_comp_right hcont t le_rfl
    have happ := DFunLike.congr_fun hcomp (fun _ : Fin r ↦ (1 : ℝ))
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at happ
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at happ
    simp only [Finset.prod_const_one, one_smul] at happ
    simpa [hfun, L, Function.comp_def] using happ
  rw [h1]
  have hL1 : L 1 = B := by simp [L]
  have hLt : L t = t • B := by simp [L]
  rw [hL1, hLt]
  have hadd : iteratedFDeriv ℝ r (fun U : Matrix ι ι ℂ ↦ NormedSpace.exp (A + U)) (t • B) =
      iteratedFDeriv ℝ r (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) (A + t • B) := by
    simpa using iteratedFDeriv_comp_add_left r
      (f := (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)) A (t • B)
  rw [hadd]

private lemma iteratedDeriv_trace_exp_affine_eq (A B : Matrix ι ι ℂ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun u : ℝ ↦ (NormedSpace.exp (A + u • B)).trace) t =
      (iteratedFDeriv ℝ r (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (A + t • B) (fun _ : Fin r ↦ B)).trace := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let trCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
    ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have hcd : ContDiff ℝ (r : ℕ∞) (fun u : ℝ ↦ NormedSpace.exp (A + u • B)) :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (r : ℕ∞))).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hcomp := trCLM.iteratedFDeriv_comp_left hcd.contDiffAt (i := r) (x := t) le_rfl
  have happ := DFunLike.congr_fun hcomp (fun _ : Fin r ↦ (1 : ℝ))
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one,
    one_smul] at happ
  rw [show (fun u : ℝ ↦ (NormedSpace.exp (A + u • B)).trace) =
      trCLM ∘ (fun u : ℝ ↦ NormedSpace.exp (A + u • B)) from rfl, happ]
  change trCLM (iteratedFDeriv ℝ r (fun u : ℝ ↦ NormedSpace.exp (A + u • B)) t (fun _ ↦ 1)) = _
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    iteratedDeriv_exp_affine_eq]
  rfl

private lemma continuous_iteratedDeriv_exp_scaled (A B : Matrix ι ι ℂ) (r : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      iteratedDeriv r (fun v : ℝ ↦ NormedSpace.exp (p.1 • (A + v • B))) p.2) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  have hEq : (fun p : ℝ × ℝ ↦
      iteratedDeriv r (fun v : ℝ ↦ NormedSpace.exp (p.1 • (A + v • B))) p.2) =
      fun p : ℝ × ℝ ↦
        iteratedFDeriv ℝ r (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
          (p.1 • A + p.2 • (p.1 • B)) (fun _ : Fin r ↦ p.1 • B) := by
    ext ⟨a, u⟩
    have hfun : (fun v : ℝ ↦ NormedSpace.exp (a • (A + v • B))) =
        fun v : ℝ ↦ NormedSpace.exp (a • A + v • (a • B)) := by
      ext v
      rw [smul_add, smul_comm]
    rw [hfun, iteratedDeriv_exp_affine_eq]
  rw [hEq]
  have hT : Continuous (fun p : ℝ × ℝ ↦
      iteratedFDeriv ℝ r (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
        (p.1 • A + p.2 • (p.1 • B))) :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (r : ℕ∞))).continuous_iteratedFDeriv le_rfl).comp
      ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul (continuous_fst.smul continuous_const)))
  have hv : Continuous (fun p : ℝ × ℝ ↦ fun _ : Fin r ↦ p.1 • B) :=
    continuous_pi fun _ ↦ continuous_fst.smul continuous_const
  exact continuous_multilinear_eval_pair hT hv

private lemma hasDerivAt_exp_scaled_affine (A B : Matrix ι ι ℂ) (a u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (a • (A + v • B)))
      (∫ τ in (0 : ℝ)..a,
        NormedSpace.exp ((a - τ) • (A + u • B)) * B *
          NormedSpace.exp (τ • (A + u • B))) u := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  have hdiff (v : ℝ) :
      NormedSpace.exp (a • (A + v • B)) - NormedSpace.exp (a • (A + u • B)) =
        (v - u) • ∫ τ in (0 : ℝ)..a,
          NormedSpace.exp ((a - τ) • (A + u • B)) * B *
            NormedSpace.exp (τ • (A + v • B)) := by
    let g : ℝ → Matrix ι ι ℂ := fun τ ↦
      NormedSpace.exp ((a - τ) • (A + u • B)) * NormedSpace.exp (τ • (A + v • B))
    have hg : ∀ τ ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt g ((v - u) • (NormedSpace.exp ((a - τ) • (A + u • B)) * B *
          NormedSpace.exp (τ • (A + v • B)))) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((a - s) • (A + u • B)))
          (-(NormedSpace.exp ((a - τ) • (A + u • B)) * (A + u • B))) τ := by
        have hcomp := (hasDerivAt_exp_smul_const (A + u • B) (a - τ)).scomp τ
          ((hasDerivAt_id τ).const_sub a)
        simpa [Function.comp_def, neg_smul, one_smul] using hcomp
      have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (A + v • B)))
          ((A + v • B) * NormedSpace.exp (τ • (A + v • B))) τ :=
        hasDerivAt_exp_smul_const' (A + v • B) τ
      convert h1.mul h2 using 1
      have hsub : (A + v • B) - (A + u • B) = (v - u) • B := by
        rw [sub_smul]; abel
      symm
      calc -(NormedSpace.exp ((a - τ) • (A + u • B)) * (A + u • B)) *
              NormedSpace.exp (τ • (A + v • B)) +
            NormedSpace.exp ((a - τ) • (A + u • B)) *
              ((A + v • B) * NormedSpace.exp (τ • (A + v • B)))
          = NormedSpace.exp ((a - τ) • (A + u • B)) *
              ((A + v • B) - (A + u • B)) * NormedSpace.exp (τ • (A + v • B)) := by
            simp only [neg_mul, mul_sub, sub_mul, mul_assoc]
            abel
        _ = (v - u) • (NormedSpace.exp ((a - τ) • (A + u • B)) * B *
              NormedSpace.exp (τ • (A + v • B))) := by
            rw [hsub, mul_smul_comm, smul_mul_assoc]
    have hcont : Continuous (fun τ : ℝ ↦
        (v - u) • (NormedSpace.exp ((a - τ) • (A + u • B)) * B *
          NormedSpace.exp (τ • (A + v • B)))) := by
      have h1 : Continuous (fun τ : ℝ ↦ NormedSpace.exp ((a - τ) • (A + u • B))) :=
        NormedSpace.exp_continuous.comp
          ((continuous_const.sub continuous_id).smul continuous_const)
      have h2 : Continuous (fun τ : ℝ ↦ NormedSpace.exp (τ • (A + v • B))) :=
        NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
      exact (continuous_const (y := v - u)).smul ((h1.mul continuous_const).mul h2)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
      (hcont.intervalIntegrable 0 a)
    have hga : g a = NormedSpace.exp (a • (A + v • B)) := by
      simp [g]
    have hg0 : g 0 = NormedSpace.exp (a • (A + u • B)) := by
      simp [g]
    rw [hga, hg0, intervalIntegral.integral_smul] at hint
    exact hint.symm
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_int : Continuous (fun v : ℝ ↦
      ∫ τ in (0 : ℝ)..a,
        NormedSpace.exp ((a - τ) • (A + u • B)) * B *
          NormedSpace.exp (τ • (A + v • B))) := by
    have hjoint : Continuous (fun p : ℝ × ℝ ↦
        NormedSpace.exp ((a - p.2) • (A + u • B)) * B *
          NormedSpace.exp (p.2 • (A + p.1 • B))) :=
      ((NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_snd).smul continuous_const)).mul continuous_const).mul
        (NormedSpace.exp_continuous.comp
          (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 a
  refine (hcont_int.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hne : v - u ≠ 0 := sub_ne_zero.mpr hv
  simp only [slope_def_module, hdiff v, inv_smul_smul₀ hne]

private lemma iteratedDeriv_mul_const_mul {f g : ℝ → Matrix ι ι ℂ} (B : Matrix ι ι ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ (k : ℕ) (u : ℝ),
      iteratedDeriv k (fun v : ℝ ↦ f v * B * g v) u =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) • (iteratedDeriv j f u * B * iteratedDeriv (k - j) g u)
  | 0, u => by simp
  | k + 1, u => by
    have hstep : ∀ v : ℝ,
        iteratedDeriv k (fun w : ℝ ↦ f w * B * g w) v =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) • (iteratedDeriv j f v * B * iteratedDeriv (k - j) g v) :=
      fun v ↦ iteratedDeriv_mul_const_mul B hf hg k v
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun w : ℝ ↦ f w * B * g w) =
        fun v ↦ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) • (iteratedDeriv j f v * B * iteratedDeriv (k - j) g v) from
      funext hstep]
    have hterm_deriv (j : ℕ) :
        HasDerivAt
          (fun v : ℝ ↦ (k.choose j : ℝ) • (iteratedDeriv j f v * B * iteratedDeriv (k - j) g v))
          ((k.choose j : ℝ) •
            (iteratedDeriv (j + 1) f u * B * iteratedDeriv (k - j) g u +
              iteratedDeriv j f u * B * iteratedDeriv (k - j + 1) g u)) u := by
      have hdf : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f u) u := by
        rw [iteratedDeriv_succ]
        exact (hf.differentiable_iteratedDeriv j
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top j))).differentiableAt.hasDerivAt
      have hdg : HasDerivAt (iteratedDeriv (k - j) g) (iteratedDeriv (k - j + 1) g u) u := by
        rw [iteratedDeriv_succ]
        exact (hg.differentiable_iteratedDeriv (k - j)
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (k - j)))).differentiableAt.hasDerivAt
      have hmul : HasDerivAt (fun v : ℝ ↦ iteratedDeriv j f v * B * iteratedDeriv (k - j) g v)
          ((iteratedDeriv (j + 1) f u * B) * iteratedDeriv (k - j) g u +
            (iteratedDeriv j f u * B) * iteratedDeriv (k - j + 1) g u) u :=
        (hdf.mul_const B).mul hdg
      exact hmul.const_smul (k.choose j : ℝ)
    have hsum_deriv : HasDerivAt
        (fun v : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) • (iteratedDeriv j f v * B * iteratedDeriv (k - j) g v))
        (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) •
            (iteratedDeriv (j + 1) f u * B * iteratedDeriv (k - j) g u +
              iteratedDeriv j f u * B * iteratedDeriv (k - j + 1) g u)) u :=
      HasDerivAt.fun_sum fun j _ ↦ hterm_deriv j
    rw [hsum_deriv.deriv]
    simp_rw [smul_add, Finset.sum_add_distrib]
    set T : ℕ → ℕ → Matrix ι ι ℂ := fun p q ↦ iteratedDeriv p f u * B * iteratedDeriv q g u
    have hsplit1 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) • T (j + 1) (k - j) =
        (∑ j ∈ Finset.range k, (k.choose j : ℝ) • T (j + 1) (k - j)) +
          T (k + 1) 0 := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_smul]
    have hsplit2 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) • T j (k - j + 1) =
        T 0 (k + 1) +
          ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) • T (j + 1) (k - j) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_smul,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      have hsub : k - (j + 1) + 1 = k - j := by omega
      rw [hsub]
    have hrhs : ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) • T j (k + 1 - j) =
        T 0 (k + 1) +
          (∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) • T (j + 1) (k - j)) +
          T (k + 1) 0 := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.cast_one, one_smul]
      congr 1
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_smul,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub]
    rw [hsplit1, hsplit2, hrhs]
    have hcomb : (∑ j ∈ Finset.range k, (k.choose j : ℝ) • T (j + 1) (k - j)) +
        (∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) • T (j + 1) (k - j)) =
        ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) • T (j + 1) (k - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, ← Nat.cast_add, Nat.choose_succ_succ']
    rw [← hcomb]
    abel

private lemma iteratedDeriv_intervalIntegral_of_smooth (G : ℝ → ℝ → Matrix ι ι ℂ) (a : ℝ)
    (hG_cd : ∀ τ : ℝ, ContDiff ℝ (⊤ : ℕ∞) (G τ))
    (hG_cont : ∀ j : ℕ, Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2)) :
    ∀ (k : ℕ) (u : ℝ),
      iteratedDeriv k (fun v : ℝ ↦ ∫ τ in (0 : ℝ)..a, G τ v) u =
        ∫ τ in (0 : ℝ)..a, iteratedDeriv k (G τ) u
  | 0, u => by simp
  | k + 1, u => by
    have hfun : iteratedDeriv k (fun v : ℝ ↦ ∫ τ in (0 : ℝ)..a, G τ v) =
        fun v : ℝ ↦ ∫ τ in (0 : ℝ)..a, iteratedDeriv k (G τ) v :=
      funext (iteratedDeriv_intervalIntegral_of_smooth G a hG_cd hG_cont k)
    rw [iteratedDeriv_succ, hfun]
    have hcomp : IsCompact (Set.uIcc (0 : ℝ) a ×ˢ Metric.closedBall u 1) :=
      isCompact_uIcc.prod (isCompact_closedBall u 1)
    obtain ⟨M, hM⟩ := hcomp.bddAbove_image (hG_cont (k + 1)).norm.continuousOn
    have hder := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (s := Metric.closedBall u 1) (bound := fun _ ↦ max M 0)
      (F := fun v τ ↦ iteratedDeriv k (G τ) v)
      (F' := fun v τ ↦ iteratedDeriv (k + 1) (G τ) v)
      (Metric.closedBall_mem_nhds u zero_lt_one)
      (Filter.Eventually.of_forall fun v ↦
        ((hG_cont k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (((hG_cont k).comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 a)
      (((hG_cont (k + 1)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun τ hτ v hv ↦
        (hM ⟨(τ, v), ⟨Set.uIoc_subset_uIcc hτ, hv⟩, rfl⟩).trans (le_max_left _ _))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun τ _ v _ ↦ by
        rw [iteratedDeriv_succ]
        exact ((hG_cd τ).differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k))).differentiableAt.hasDerivAt)
    exact hder.2.deriv

private lemma norm_iteratedDeriv_exp_i_smul_scaled_le
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (s : ℝ) :
    ∀ (r : ℕ) (a : ℝ), 0 ≤ a → ∀ u : ℝ,
      ‖iteratedDeriv r (fun v : ℝ ↦
        NormedSpace.exp (a • (((s : ℂ) * Complex.I) • (X + v • Y)))) u‖ ≤
        (a * (|s| * ‖Y‖)) ^ r
  | 0, a, _, u => by
    simp only [iteratedDeriv_zero, pow_zero]
    have hsmul : a • (((s : ℂ) * Complex.I) • (X + u • Y)) =
        (((a * s : ℝ) : ℂ) * Complex.I) • (X + u • Y) := by
      ext i j
      simp [Complex.real_smul]
      ring
    rw [hsmul]
    exact norm_exp_i_smul_le_one (isHermitian_add_real_smul hX hY u) (a * s)
  | r + 1, a, ha, u => by
    let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
    let A : Matrix ι ι ℂ := ((s : ℂ) * Complex.I) • X
    let B : Matrix ι ι ℂ := ((s : ℂ) * Complex.I) • Y
    have hAB (v : ℝ) : ((s : ℂ) * Complex.I) • (X + v • Y) = A + v • B := by
      ext i j; simp [A, B, Complex.real_smul]; ring
    have hBnorm : ‖B‖ = |s| * ‖Y‖ := by
      have hnormC : ‖((s : ℂ) * Complex.I) • Y‖ = ‖(s : ℂ) * Complex.I‖ * ‖Y‖ := norm_smul _ _
      simpa [B, norm_mul, Complex.norm_real, Complex.norm_I] using hnormC
    simp_rw [hAB]
    rw [iteratedDeriv_succ']
    have hd1 : deriv (fun v : ℝ ↦ NormedSpace.exp (a • (A + v • B))) =
        fun v : ℝ ↦ ∫ τ in (0 : ℝ)..a,
          NormedSpace.exp ((a - τ) • (A + v • B)) * B *
            NormedSpace.exp (τ • (A + v • B)) :=
      funext fun v ↦ (hasDerivAt_exp_scaled_affine A B a v).deriv
    rw [hd1]
    let G : ℝ → ℝ → Matrix ι ι ℂ := fun τ v ↦
      NormedSpace.exp ((a - τ) • (A + v • B)) * B * NormedSpace.exp (τ • (A + v • B))
    have hE_cd (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ NormedSpace.exp (c • (A + v • B))) := by
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ c • (A + v • B)) :=
        (contDiff_const (c := c)).smul
          ((contDiff_const (c := A)).add (contDiff_id.smul (contDiff_const (c := B))))
      exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (⊤ : ℕ∞))).comp hlin
    have hG_cd (τ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (G τ) :=
      ((hE_cd (a - τ)).mul contDiff_const).mul (hE_cd τ)
    have hG_cont (j : ℕ) : Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2) := by
      have hEq : (fun p : ℝ × ℝ ↦ iteratedDeriv j (G p.1) p.2) =
          fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range (j + 1),
            (j.choose m : ℝ) •
              (iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - p.1) • (A + v • B))) p.2 * B *
                iteratedDeriv (j - m) (fun v : ℝ ↦ NormedSpace.exp (p.1 • (A + v • B))) p.2) :=
        funext fun ⟨τ, v⟩ ↦ iteratedDeriv_mul_const_mul B (hE_cd (a - τ)) (hE_cd τ) j v
      rw [hEq]
      have hterm_cont : ∀ m : ℕ, Continuous (fun p : ℝ × ℝ ↦
          (j.choose m : ℝ) •
            (iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - p.1) • (A + v • B))) p.2 * B *
              iteratedDeriv (j - m) (fun v : ℝ ↦ NormedSpace.exp (p.1 • (A + v • B))) p.2)) :=
        fun m ↦ by
          have hc1 : Continuous (fun p : ℝ × ℝ ↦
              iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - p.1) • (A + v • B))) p.2) :=
            (continuous_iteratedDeriv_exp_scaled A B m).comp
              ((continuous_const.sub continuous_fst).prodMk continuous_snd)
          have hc2 : Continuous (fun p : ℝ × ℝ ↦
              iteratedDeriv (j - m) (fun v : ℝ ↦ NormedSpace.exp (p.1 • (A + v • B))) p.2) :=
            continuous_iteratedDeriv_exp_scaled A B (j - m)
          exact (continuous_const (y := (j.choose m : ℝ))).smul ((hc1.mul continuous_const).mul hc2)
      fun_prop
    rw [iteratedDeriv_intervalIntegral_of_smooth G a hG_cd hG_cont r u]
    have hbound : ∀ τ ∈ Set.uIoc (0 : ℝ) a,
        ‖iteratedDeriv r (G τ) u‖ ≤ a ^ r * (|s| * ‖Y‖) ^ (r + 1) := fun τ hτ ↦ by
      rw [Set.uIoc_of_le ha] at hτ
      have hτ0 : 0 ≤ τ := hτ.1.le
      have haτ0 : 0 ≤ a - τ := sub_nonneg.mpr hτ.2
      rw [iteratedDeriv_mul_const_mul B (hE_cd (a - τ)) (hE_cd τ) r u]
      have hle : ∀ m ∈ Finset.range (r + 1),
          ‖(r.choose m : ℝ) •
            (iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - τ) • (A + v • B))) u * B *
              iteratedDeriv (r - m) (fun v : ℝ ↦ NormedSpace.exp (τ • (A + v • B))) u)‖ ≤
            ((a - τ) ^ m * τ ^ (r - m) * (r.choose m : ℝ)) * (|s| * ‖Y‖) ^ (r + 1) := fun m hm ↦ by
        have hmle : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h1 : ‖iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - τ) • (A + v • B))) u‖ ≤
            ((a - τ) * (|s| * ‖Y‖)) ^ m := by
          simpa [hAB] using norm_iteratedDeriv_exp_i_smul_scaled_le hX hY s m (a - τ) haτ0 u
        have h2 : ‖iteratedDeriv (r - m) (fun v : ℝ ↦ NormedSpace.exp (τ • (A + v • B))) u‖ ≤
            (τ * (|s| * ‖Y‖)) ^ (r - m) := by
          simpa [hAB] using norm_iteratedDeriv_exp_i_smul_scaled_le hX hY s (r - m) τ hτ0 u
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        calc (r.choose m : ℝ) *
              ‖iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - τ) • (A + v • B))) u * B *
                iteratedDeriv (r - m) (fun v : ℝ ↦ NormedSpace.exp (τ • (A + v • B))) u‖
            ≤ (r.choose m : ℝ) *
              ((‖iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - τ) • (A + v • B))) u‖ * ‖B‖) *
                ‖iteratedDeriv (r - m) (fun v : ℝ ↦ NormedSpace.exp (τ • (A + v • B))) u‖) := by
              gcongr
              exact (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (r.choose m : ℝ) *
              ((((a - τ) * (|s| * ‖Y‖)) ^ m * (|s| * ‖Y‖)) * (τ * (|s| * ‖Y‖)) ^ (r - m)) := by
              rw [hBnorm]
              gcongr
          _ = ((a - τ) ^ m * τ ^ (r - m) * (r.choose m : ℝ)) * (|s| * ‖Y‖) ^ (r + 1) := by
              rw [mul_pow (a - τ), mul_pow τ]
              have hexp : (|s| * ‖Y‖) ^ m * (|s| * ‖Y‖) * (|s| * ‖Y‖) ^ (r - m) =
                  (|s| * ‖Y‖) ^ (r + 1) := by
                rw [← pow_succ, ← pow_add, show m + 1 + (r - m) = r + 1 by omega]
              calc (r.choose m : ℝ) *
                    (((a - τ) ^ m * (|s| * ‖Y‖) ^ m * (|s| * ‖Y‖)) *
                      (τ ^ (r - m) * (|s| * ‖Y‖) ^ (r - m)))
                  = ((a - τ) ^ m * τ ^ (r - m) * (r.choose m : ℝ)) *
                      ((|s| * ‖Y‖) ^ m * (|s| * ‖Y‖) * (|s| * ‖Y‖) ^ (r - m)) := by ring
                _ = ((a - τ) ^ m * τ ^ (r - m) * (r.choose m : ℝ)) * (|s| * ‖Y‖) ^ (r + 1) := by
                    rw [hexp]
      calc ‖∑ m ∈ Finset.range (r + 1),
              (r.choose m : ℝ) •
                (iteratedDeriv m (fun v : ℝ ↦ NormedSpace.exp ((a - τ) • (A + v • B))) u * B *
                  iteratedDeriv (r - m) (fun v : ℝ ↦ NormedSpace.exp (τ • (A + v • B))) u)‖
          ≤ ∑ m ∈ Finset.range (r + 1),
              ((a - τ) ^ m * τ ^ (r - m) * (r.choose m : ℝ)) * (|s| * ‖Y‖) ^ (r + 1) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hle)
        _ = (∑ m ∈ Finset.range (r + 1), (a - τ) ^ m * τ ^ (r - m) * (r.choose m : ℝ)) *
              (|s| * ‖Y‖) ^ (r + 1) := (Finset.sum_mul _ _ _).symm
        _ = ((a - τ) + τ) ^ r * (|s| * ‖Y‖) ^ (r + 1) := by
            rw [add_pow]
        _ = a ^ r * (|s| * ‖Y‖) ^ (r + 1) := by ring
    calc ‖∫ τ in (0 : ℝ)..a, iteratedDeriv r (G τ) u‖
        ≤ (a ^ r * (|s| * ‖Y‖) ^ (r + 1)) * |a - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = (a * (|s| * ‖Y‖)) ^ (r + 1) := by
          rw [sub_zero, abs_of_nonneg ha, mul_pow, pow_succ]
          ring

/-- **Unitary Duhamel derivative bound.** For Hermitian matrices `X, Y : Matrix ι ι ℂ` and any
`r : ℕ` and `s, t : ℝ`, the `r`-th derivative of `u ↦ Tr(exp(i s (X + u Y)))` at `t` has norm at
most `|ι| * (|s| * ‖Y‖)^r` in the `L²` operator norm. -/
theorem norm_iteratedDeriv_trace_exp_i_smul_le
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (r : ℕ) (s t : ℝ) :
    ‖iteratedDeriv r (fun u : ℝ ↦
      (NormedSpace.exp (((s : ℂ) * Complex.I) • (X + u • Y))).trace) t‖ ≤
      (Fintype.card ι : ℝ) * (|s| * ‖Y‖) ^ r := by
  let A : Matrix ι ι ℂ := ((s : ℂ) * Complex.I) • X
  let B : Matrix ι ι ℂ := ((s : ℂ) * Complex.I) • Y
  have hAB (u : ℝ) : ((s : ℂ) * Complex.I) • (X + u • Y) = A + u • B := by
    ext a b; simp [A, B, Complex.real_smul]; ring
  have hfun : (fun u : ℝ ↦ (NormedSpace.exp (((s : ℂ) * Complex.I) • (X + u • Y))).trace) =
      fun u : ℝ ↦ (NormedSpace.exp (A + u • B)).trace := by
    ext u; rw [hAB u]
  have hfunM : (fun u : ℝ ↦ NormedSpace.exp (A + u • B)) =
      fun u : ℝ ↦ NormedSpace.exp ((1 : ℝ) • (((s : ℂ) * Complex.I) • (X + u • Y))) := by
    ext u; rw [one_smul, hAB u]
  rw [hfun, iteratedDeriv_trace_exp_affine_eq, ← iteratedDeriv_exp_affine_eq, hfunM]
  have htr : ‖(iteratedDeriv r (fun u : ℝ ↦
      NormedSpace.exp ((1 : ℝ) • (((s : ℂ) * Complex.I) • (X + u • Y)))) t).trace‖ ≤
      (Fintype.card ι : ℝ) * ‖iteratedDeriv r (fun u : ℝ ↦
        NormedSpace.exp ((1 : ℝ) • (((s : ℂ) * Complex.I) • (X + u • Y)))) t‖ :=
    Matrix.norm_trace_le_card_mul_l2_opNorm _
  have hmat := norm_iteratedDeriv_exp_i_smul_scaled_le hX hY s r 1 zero_le_one t
  rw [one_mul] at hmat
  exact htr.trans (mul_le_mul_of_nonneg_left hmat (Nat.cast_nonneg _))

end UnitaryDuhamel

/-! ### Part 2: Smoothness and `C^{m+2}`-Continuity of `t ↦ Re Tr(f(X + t Y))` -/

section FourierTraceContinuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma tsupport_iteratedDeriv_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∀ j : ℕ, tsupport (iteratedDeriv j f) ⊆ tsupport f
  | 0 => by simp
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact (tsupport_deriv_subset (f := iteratedDeriv j f)).trans
      (tsupport_iteratedDeriv_subset f j)

private lemma hasCompactSupport_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : HasCompactSupport f) : ∀ j : ℕ, HasCompactSupport (iteratedDeriv j f)
  | 0 => by simpa using hf
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact (hasCompactSupport_iteratedDeriv hf j).deriv

private lemma continuous_fourierIntegral_real {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by
      change Continuous (fun p : ℝ × ℝ ↦ inner ℝ p.1 p.2)
      fun_prop)
    hg

private lemma clm_iteratedDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} :
    ∀ {n : ℕ}, ContDiff ℝ (n : ℕ) f → ∀ x : ℝ,
      iteratedDeriv n (fun t ↦ L (f t)) x = L (iteratedDeriv n f x)
  | 0, _, x => by simp
  | n + 1, hf, x => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t ↦ L (f t)) = fun t ↦ L (iteratedDeriv n f t) := by
      ext t
      exact clm_iteratedDeriv L
        (hf.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_succ n)))) t
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) x :=
      (hf.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n)))).differentiableAt
    exact (L.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv

private lemma trace_exp_smul_eq_sum_eigenvalues {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℂ) :
    (NormedSpace.exp (c • H)).trace = ∑ i : ι, Complex.exp (c * (hH.eigenvalues i : ℂ)) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let U : (Matrix ι ι ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : H = (U : Matrix ι ι ℂ) * D * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hU : (U : Matrix ι ι ℂ) = (hH.eigenvectorUnitary : Matrix ι ι ℂ) := rfl
    have hUinv : ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) =
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := rfl
    simpa only [hU, hUinv, D] using hs
  have hcH : c • H = (U : Matrix ι ι ℂ) * (c • D) * ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) := by
    rw [hspec, ← smul_mul_assoc, mul_smul_comm]
  rw [hcH, NormedSpace.exp_units_conj, Matrix.trace_mul_cycle]
  have hUinv : ((U⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 := by
    exact_mod_cast U.inv_mul
  rw [hUinv, Matrix.one_mul]
  have hcD : c • D = Matrix.diagonal (fun i : ι ↦ c * (hH.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  rw [hcD, Matrix.exp_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmap : (NormedSpace.exp (fun j : ι ↦ c * (hH.eigenvalues j : ℂ))) i =
      NormedSpace.exp (c * (hH.eigenvalues i : ℂ)) :=
    NormedSpace.map_exp (f := Pi.evalRingHom (fun _ : ι ↦ ℂ) i)
      (continuous_apply i) (fun j : ι ↦ c * (hH.eigenvalues j : ℂ))
  rw [hmap, Complex.exp_eq_exp_ℂ]

private lemma abs_eigenvalues_le_l2_opNorm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i

private lemma trace_cfc_eq_fourier_integral {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {h : ℝ → ℝ} {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_int : Integrable g)
    (hFg_int : Integrable (𝓕 g))
    (hagree : ∀ i : ι, g (hH.eigenvalues i) = (h (hH.eigenvalues i) : ℂ)) :
    (cfc h H).trace =
      ∫ ξ : ℝ, 𝓕 g ξ *
        (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • H)).trace := by
  rw [hH.trace_cfc]
  have hinv := hg_cont.fourierInv_fourier_eq hg_int hFg_int
  have hterm (i : ι) :
      (h (hH.eigenvalues i) : ℂ) =
        ∫ ξ : ℝ, 𝓕 g ξ * Complex.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          (hH.eigenvalues i : ℂ)) := by
    rw [← hagree i, ← congr_fun hinv (hH.eigenvalues i), Real.fourierInv_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_eq_re_inner,
      RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm (Complex.exp _)]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ by
    change (h (hH.eigenvalues i) : ℂ) = _
    exact hterm i]
  have hint_i (i : ι) : Integrable (fun ξ : ℝ ↦
      𝓕 g ξ * Complex.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (hH.eigenvalues i : ℂ))) := by
    refine Integrable.mono' hFg_int.norm ?_ (Filter.Eventually.of_forall fun ξ ↦ ?_)
    · exact hFg_int.aestronglyMeasurable.mul (by fun_prop)
    · rw [norm_mul]
      have hexp : ‖Complex.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          (hH.eigenvalues i : ℂ))‖ = 1 := by
        have harg : ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (hH.eigenvalues i : ℂ)) =
            ((2 * Real.pi * ξ * hH.eigenvalues i : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
  have hsum_int : ∀ s : Finset ι,
      Integrable (fun ξ : ℝ ↦ ∑ i ∈ s, 𝓕 g ξ * Complex.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) *
        Complex.I) * (hH.eigenvalues i : ℂ))) ∧
      (∑ i ∈ s, ∫ ξ : ℝ, 𝓕 g ξ * Complex.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          (hH.eigenvalues i : ℂ)) =
        ∫ ξ : ℝ, ∑ i ∈ s, 𝓕 g ξ * Complex.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          (hH.eigenvalues i : ℂ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a s ha ih =>
      refine ⟨?_, ?_⟩
      · exact ((hint_i a).add ih.1).congr
          (Filter.Eventually.of_forall fun ξ ↦ by
            change _ = ∑ i ∈ insert a s, _
            rw [Finset.sum_insert ha]
            rfl)
      · rw [Finset.sum_insert ha, ih.2, ← integral_add (hint_i a) ih.1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [Finset.sum_insert ha]
  rw [(hsum_int Finset.univ).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [trace_exp_smul_eq_sum_eigenvalues hH, Finset.mul_sum]

private lemma pow_abs_le_two_mul_one_add_pow_div_one_add_sq {r m : ℕ} (hr : r ≤ m) (ξ : ℝ) :
    |ξ| ^ r ≤ 2 * (1 + |ξ| ^ (m + 2)) * (1 + ξ ^ 2)⁻¹ := by
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases h1 : |ξ| ≤ 1
  · have hr1 : |ξ| ^ r ≤ 1 := pow_le_one₀ (abs_nonneg ξ) h1
    have hsq : ξ ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ξ]
    have hpow : 0 ≤ |ξ| ^ (m + 2) := by positivity
    nlinarith
  · push Not at h1
    have h1' : 1 ≤ |ξ| := h1.le
    have hsq : 1 + ξ ^ 2 ≤ 2 * |ξ| ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hmono : |ξ| ^ (r + 2) ≤ |ξ| ^ (m + 2) :=
      pow_le_pow_right₀ h1' (Nat.add_le_add_right hr 2)
    calc |ξ| ^ r * (1 + ξ ^ 2)
        ≤ |ξ| ^ r * (2 * |ξ| ^ 2) := by gcongr
      _ = 2 * |ξ| ^ (r + 2) := by rw [pow_add]; ring
      _ ≤ 2 * |ξ| ^ (m + 2) := by gcongr
      _ ≤ 2 * (1 + |ξ| ^ (m + 2)) := by linarith

private lemma pow_mul_norm_fourier_le {g : ℝ → ℂ} {m r : ℕ} (hr : r ≤ m)
    (hg : ContDiff ℝ (m + 2 : ℕ) g)
    (hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g)) (ξ : ℝ) :
    |ξ| ^ r * ‖𝓕 g ξ‖ ≤
      2 * ((∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖) *
        (1 + ξ ^ 2)⁻¹ := by
  have hdec := Real.one_add_pow_mul_norm_fourier_le (f := g) (n := m + 2) hg hg_int ξ
  have hB : 0 ≤ (∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖ := by
    positivity
  have h1 : 0 < 1 + |ξ| ^ (m + 2) := by positivity
  have hbound : ‖𝓕 g ξ‖ ≤
      ((∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖) /
        (1 + |ξ| ^ (m + 2)) := by
    rw [le_div_iff₀ h1, mul_comm]
    exact hdec
  calc |ξ| ^ r * ‖𝓕 g ξ‖
      ≤ (2 * (1 + |ξ| ^ (m + 2)) * (1 + ξ ^ 2)⁻¹) *
          (((∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖) /
            (1 + |ξ| ^ (m + 2))) := by
        exact mul_le_mul (pow_abs_le_two_mul_one_add_pow_div_one_add_sq hr ξ) hbound
          (norm_nonneg _) (by positivity)
    _ = 2 * ((∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖) *
          (1 + ξ ^ 2)⁻¹ := by
        field_simp [h1.ne']

private lemma integrable_pow_mul_norm_fourier {g : ℝ → ℂ} {m r : ℕ} (hr : r ≤ m)
    (hg : ContDiff ℝ (m + 2 : ℕ) g)
    (hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g)) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ r * ‖𝓕 g ξ‖) := by
  let B : ℝ :=
    2 * ((∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul B) ?_ ?_
  · have hF_cont : Continuous (𝓕 g) :=
      continuous_fourierIntegral_real (by simpa using hg_int 0 (Nat.zero_le _))
    exact ((continuous_abs.pow r).mul hF_cont.norm).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_mul_norm_fourier_le hr hg hg_int ξ

private lemma continuous_iteratedDeriv_trace_exp_i_smul
    (X Y : Matrix ι ι ℂ) (r : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦
      iteratedDeriv r (fun u : ℝ ↦
        (NormedSpace.exp ((((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace)
        p.2) := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let trCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
    ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have hEq : (fun p : ℝ × ℝ ↦
      iteratedDeriv r (fun u : ℝ ↦
        (NormedSpace.exp ((((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace)
        p.2) =
      fun p : ℝ × ℝ ↦
        trCLM (iteratedFDeriv ℝ r (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
          ((((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) • (X + p.2 • Y))
          (fun _ : Fin r ↦ (((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) • Y)) := by
    ext ⟨ξ, t⟩
    let A : Matrix ι ι ℂ := (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • X
    let B : Matrix ι ι ℂ := (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • Y
    have hfun : (fun u : ℝ ↦
        (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) =
        fun u : ℝ ↦ (NormedSpace.exp (A + u • B)).trace := by
      ext u; congr 2; ext a b; simp [A, B, Complex.real_smul]; ring
    have hAB : A + t • B = (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + t • Y) := by
      ext a b; simp [A, B, Complex.real_smul]; ring
    rw [hfun, iteratedDeriv_trace_exp_affine_eq, hAB]
    rfl
  rw [hEq]
  have harg1 : Continuous (fun p : ℝ × ℝ ↦
      (((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) • (X + p.2 • Y)) := by
    have hA : Continuous (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.1) • (Complex.I • X)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * Real.pi * p.1).smul continuous_const
    have hB : Continuous (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.1 * p.2) • (Complex.I • Y)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * Real.pi * p.1 * p.2).smul continuous_const
    convert hA.add hB using 1
    ext ⟨ξ, t⟩ a b
    simp [Complex.real_smul]
    ring
  have harg2 : Continuous (fun p : ℝ × ℝ ↦
      fun _ : Fin r ↦ (((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) • Y) := by
    refine continuous_pi fun _ ↦ ?_
    have hY : Continuous (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.1) • (Complex.I • Y)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * Real.pi * p.1).smul continuous_const
    convert hY using 1
    ext ⟨ξ, t⟩ a b
    simp [Complex.real_smul]
    ring
  have hT : Continuous (fun p : ℝ × ℝ ↦
      iteratedFDeriv ℝ r (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ)
        ((((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I) • (X + p.2 • Y))) :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (r : ℕ∞))).continuous_iteratedFDeriv le_rfl).comp
      harg1
  exact trCLM.continuous.comp (continuous_multilinear_eval_pair hT harg2)

private lemma norm_fourier_mul_iteratedDeriv_trace_exp_le
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (g : ℝ → ℂ) (k : ℕ) (t ξ : ℝ) :
    ‖𝓕 g ξ * iteratedDeriv k (fun u : ℝ ↦
      (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t‖ ≤
      ((Fintype.card ι : ℝ) * (2 * Real.pi * ‖Y‖) ^ k) * (|ξ| ^ k * ‖𝓕 g ξ‖) := by
  rw [norm_mul]
  have hdu := norm_iteratedDeriv_trace_exp_i_smul_le hX hY k (2 * Real.pi * ξ) t
  have hpow : (|2 * Real.pi * ξ| * ‖Y‖) ^ k = (2 * Real.pi * ‖Y‖) ^ k * |ξ| ^ k := by
    have habs : |2 * Real.pi * ξ| = 2 * Real.pi * |ξ| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    rw [habs]
    have hrearr : 2 * Real.pi * |ξ| * ‖Y‖ = (2 * Real.pi * ‖Y‖) * |ξ| := by ring
    rw [hrearr, mul_pow]
  rw [hpow] at hdu
  calc ‖𝓕 g ξ‖ * ‖iteratedDeriv k (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t‖
      ≤ ‖𝓕 g ξ‖ * ((Fintype.card ι : ℝ) * ((2 * Real.pi * ‖Y‖) ^ k * |ξ| ^ k)) := by gcongr
    _ = ((Fintype.card ι : ℝ) * (2 * Real.pi * ‖Y‖) ^ k) * (|ξ| ^ k * ‖𝓕 g ξ‖) := by ring

private lemma hasDerivAt_integral_fourier_trace_exp
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {g : ℝ → ℂ} {m r : ℕ} (hr : r < m)
    (hg : ContDiff ℝ (m + 2 : ℕ) g)
    (hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g)) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
        iteratedDeriv r (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t)
      (∫ ξ : ℝ, 𝓕 g ξ *
        iteratedDeriv (r + 1) (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t₀)
      t₀ := by
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let F : ℝ → ℝ → ℂ := fun t ξ ↦ 𝓕 g ξ *
    iteratedDeriv r (fun u : ℝ ↦
      (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t
  let F' : ℝ → ℝ → ℂ := fun t ξ ↦ 𝓕 g ξ *
    iteratedDeriv (r + 1) (fun u : ℝ ↦
      (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t
  have hF_cont : Continuous (𝓕 g) :=
    continuous_fourierIntegral_real (by simpa using hg_int 0 (Nat.zero_le _))
  have hmeas_r (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    (hF_cont.mul ((continuous_iteratedDeriv_trace_exp_i_smul X Y r).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  have hmeas_r1 : AEStronglyMeasurable (F' t₀) volume :=
    (hF_cont.mul ((continuous_iteratedDeriv_trace_exp_i_smul X Y (r + 1)).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  have hint_r : Integrable (F t₀) volume :=
    Integrable.mono'
      ((integrable_pow_mul_norm_fourier hr.le hg hg_int).const_mul
        ((Fintype.card ι : ℝ) * (2 * Real.pi * ‖Y‖) ^ r))
      (hmeas_r t₀)
      (Filter.Eventually.of_forall fun ξ ↦
        norm_fourier_mul_iteratedDeriv_trace_exp_le hX hY g r t₀ ξ)
  have hint_bound : Integrable (fun ξ : ℝ ↦
      ((Fintype.card ι : ℝ) * (2 * Real.pi * ‖Y‖) ^ (r + 1)) * (|ξ| ^ (r + 1) * ‖𝓕 g ξ‖)) :=
    (integrable_pow_mul_norm_fourier hr hg hg_int).const_mul _
  have hdiff : ∀ ξ : ℝ, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun u ↦ F u ξ) (F' t ξ) t := by
    intro ξ t _
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦
        (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) := by
      let trCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
        ((Matrix.traceLinearMap ι ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
      let A : Matrix ι ι ℂ := (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • X
      let B : Matrix ι ι ℂ := (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • Y
      have hfun : (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) =
          fun u : ℝ ↦ trCLM (NormedSpace.exp (A + u • B)) := by
        ext u
        simp only [trCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
          Matrix.traceLinearMap_apply]
        congr 2
        ext a b; simp [A, B, Complex.real_smul]; ring
      rw [hfun]
      exact trCLM.contDiff.comp ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (⊤ : ℕ∞))).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)))
    have hda : HasDerivAt
        (iteratedDeriv r (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace))
        (iteratedDeriv (r + 1) (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t)
        t := by
      rw [iteratedDeriv_succ]
      exact (hsm.differentiable_iteratedDeriv r
        (by exact_mod_cast ENat.natCast_lt_top r)).differentiableAt.hasDerivAt
    simpa [F, F'] using hda.const_mul (𝓕 g ξ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hmeas_r) hint_r hmeas_r1
    (Filter.Eventually.of_forall fun ξ t _ ↦
      norm_fourier_mul_iteratedDeriv_trace_exp_le hX hY g (r + 1) t ξ)
    hint_bound (Filter.Eventually.of_forall hdiff)).2

private lemma continuous_integral_fourier_trace_exp
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {g : ℝ → ℂ} {m r : ℕ} (hr : r ≤ m)
    (hg : ContDiff ℝ (m + 2 : ℕ) g)
    (hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g)) :
    Continuous (fun t : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
      iteratedDeriv r (fun u : ℝ ↦
        (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t) := by
  have hF_cont : Continuous (𝓕 g) :=
    continuous_fourierIntegral_real (by simpa using hg_int 0 (Nat.zero_le _))
  refine MeasureTheory.continuous_of_dominated (bound := fun ξ : ℝ ↦
      ((Fintype.card ι : ℝ) * (2 * Real.pi * ‖Y‖) ^ r) * (|ξ| ^ r * ‖𝓕 g ξ‖)) ?_ ?_ ?_ ?_
  · intro t
    exact (hF_cont.mul ((continuous_iteratedDeriv_trace_exp_i_smul X Y r).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · intro t
    exact Filter.Eventually.of_forall fun ξ ↦
      norm_fourier_mul_iteratedDeriv_trace_exp_le hX hY g r t ξ
  · exact (integrable_pow_mul_norm_fourier hr hg hg_int).const_mul _
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    exact continuous_const.mul ((continuous_iteratedDeriv_trace_exp_i_smul X Y r).comp
      (continuous_const.prodMk continuous_id))

private lemma contDiff_integral_fourier_trace_exp
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {g : ℝ → ℂ} {m : ℕ} (hg : ContDiff ℝ (m + 2 : ℕ) g)
    (hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g)) :
    ∀ k r : ℕ, r + k ≤ m →
      ContDiff ℝ (k : ℕ) (fun t : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
        iteratedDeriv r (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t)
  | 0, r, hr => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_integral_fourier_trace_exp hX hY (by omega) hg hg_int
  | k + 1, r, hr => by
    rw [show (((k + 1 : ℕ) : WithTop ℕ∞)) = ((k : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    have hrlt : r < m := by omega
    refine ⟨fun t ↦ (hasDerivAt_integral_fourier_trace_exp hX hY hrlt hg hg_int t).differentiableAt,
      by simp, ?_⟩
    have hderiv : deriv (fun t : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
        iteratedDeriv r (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t) =
        fun t : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
          iteratedDeriv (r + 1) (fun u : ℝ ↦
            (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace)
            t := by
      ext t
      exact (hasDerivAt_integral_fourier_trace_exp hX hY hrlt hg hg_int t).deriv
    rw [hderiv]
    exact contDiff_integral_fourier_trace_exp hX hY hg hg_int k (r + 1) (by omega)

private lemma iteratedDeriv_integral_fourier_trace_exp
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {g : ℝ → ℂ} {m : ℕ} (hg : ContDiff ℝ (m + 2 : ℕ) g)
    (hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g)) :
    ∀ r ≤ m, ∀ t : ℝ,
      iteratedDeriv r (fun u : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
        (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t =
      ∫ ξ : ℝ, 𝓕 g ξ *
        iteratedDeriv r (fun u : ℝ ↦
          (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) t
  | 0, _, t => by simp
  | r + 1, hr, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun u : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
        (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace) =
        fun u : ℝ ↦ ∫ ξ : ℝ, 𝓕 g ξ *
          iteratedDeriv r (fun v : ℝ ↦
            (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + v • Y))).trace)
            u := by
      ext u
      exact iteratedDeriv_integral_fourier_trace_exp hX hY hg hg_int r (Nat.le_of_succ_le hr) u
    rw [hfun]
    exact (hasDerivAt_integral_fourier_trace_exp hX hY hr hg hg_int t).deriv

/-- **Smoothness of affine Hermitian trace functionals.** For Hermitian matrices `X, Y` and any
`C^∞` scalar function `f : ℝ → ℝ`, the trace functional `t ↦ Re Tr(f(X + t Y))` is `C^∞` on `ℝ`. -/
theorem contDiff_re_trace_cfc_affine
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Complex.re (cfc f (X + t • Y)).trace) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  rw [contDiffAt_infty]
  intro m
  let R₀ : ℝ := ‖X‖ + (|t₀| + 1) * ‖Y‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨R₀, 2 * R₀, hR₀, by linarith⟩
  let g : ℝ → ℂ := fun x ↦ ((χ x * f x : ℝ) : ℂ)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp ((χ.contDiff (n := (⊤ : ℕ∞))).mul hf)
  have hg_m2 : ContDiff ℝ (m + 2 : ℕ) g :=
    hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_cs : HasCompactSupport g := by
    have hmul : HasCompactSupport (fun x ↦ χ x * f x) := χ.hasCompactSupport.mul_right
    exact hmul.comp_left Complex.ofReal_zero
  have hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g) := fun j _ ↦
    ((hg_smooth.continuous_iteratedDeriv j
      (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hg_cs j))
  have hFg_int : Integrable (𝓕 g) := by
    have h0 := integrable_pow_mul_norm_fourier (r := 0) (m := m) (Nat.zero_le m) hg_m2 hg_int
    have hF_cont : Continuous (𝓕 g) :=
      continuous_fourierIntegral_real (by simpa using hg_int 0 (Nat.zero_le _))
    refine Integrable.mono' h0 hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp
  let Φ : ℝ → ℂ := fun t ↦ ∫ ξ : ℝ, 𝓕 g ξ *
    (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + t • Y))).trace
  have hΦ_cd : ContDiff ℝ (m : ℕ) Φ :=
    contDiff_integral_fourier_trace_exp hX hY hg_m2 hg_int m 0 (by omega)
  have hre_cd : ContDiffAt ℝ (m : ℕ) (fun t ↦ Complex.re (Φ t)) t₀ :=
    (Complex.reCLM.contDiff.comp hΦ_cd).contDiffAt
  have heq : (fun t ↦ Complex.re (cfc f (X + t • Y)).trace) =ᶠ[𝓝 t₀] fun t ↦ Complex.re (Φ t) := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    have hH : (X + t • Y).IsHermitian := isHermitian_add_real_smul hX hY t
    have htr := trace_cfc_eq_fourier_integral (h := f) hH hg_smooth.continuous
      (by simpa using hg_int 0 (Nat.zero_le _)) hFg_int fun i ↦ ?_
    · exact congrArg Complex.re htr
    · have hnorm_t : |t| ≤ |t₀| + 1 := by
        have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t t₀]
      have heig : |hH.eigenvalues i| ≤ R₀ := by
        calc |hH.eigenvalues i|
            ≤ ‖X + t • Y‖ := abs_eigenvalues_le_l2_opNorm hH i
          _ ≤ ‖X‖ + ‖t • Y‖ := norm_add_le _ _
          _ = ‖X‖ + |t| * ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖X‖ + (|t₀| + 1) * ‖Y‖ := by gcongr
          _ ≤ R₀ := by linarith
      have hχ1 : χ (hH.eigenvalues i) = 1 :=
        χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using heig)
      simp [g, hχ1]
  exact hre_cd.congr_of_eventuallyEq heq

/-- **Uniform `C^{m+2}`-continuity bound for affine Hermitian trace functionals.** For Hermitian
matrices `X, Y` and any derivative order `m : ℕ`, there exist a spectral radius `R > 0` and a
constant `C ≥ 0` such that for every `C^∞` function `h : ℝ → ℝ` whose derivatives of orders
`0, …, m + 2` are bounded by `M` on `[-R, R]`, the `m`-th derivative of
`t ↦ Re Tr(h(X + t Y))` at `0` has absolute value at most `C * M`. -/
theorem exists_C_norm_iteratedDeriv_re_trace_cfc_le
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (m : ℕ) :
    ∃ R > 0, ∃ C ≥ 0, ∀ (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h → ∀ (M : ℝ),
      (∀ j ≤ m + 2, ∀ x ∈ Set.Icc (-R) R, |iteratedDeriv j h x| ≤ M) →
      |iteratedDeriv m (fun t : ℝ ↦ Complex.re (cfc h (X + t • Y)).trace) 0| ≤ C * M := by
  let R₀ : ℝ := ‖X‖ + ‖Y‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  let R : ℝ := 2 * R₀
  have hR : 0 < R := by positivity
  let χ : ContDiffBump (0 : ℝ) := ⟨R₀, R, hR₀, by linarith⟩
  have hχ_bdd : ∀ j : ℕ, ∃ B ≥ 0, ∀ x ∈ Set.Icc (-R) R, |iteratedDeriv j χ x| ≤ B := by
    intro j
    have hcont : ContinuousOn (fun x ↦ |iteratedDeriv j χ x|) (Set.Icc (-R) R) :=
      (((χ.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv j
        (WithTop.coe_le_coe.mpr le_top)).abs).continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max B 0, le_max_right _ _, fun x hx ↦ (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  choose Bχ hBχ_nn hBχ using hχ_bdd
  let K_leib : ℝ := ∑ j ∈ Finset.range (m + 3), ((m + 2).choose j : ℝ) * Bχ j
  have hK_leib : 0 ≤ K_leib :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hBχ_nn j)
  let K_int : ℝ := (2 * R) * Bχ 0 + ((2 * Real.pi) ^ (m + 2))⁻¹ * ((2 * R) * K_leib)
  have hK_int : 0 ≤ K_int := by
    have hB0 : 0 ≤ Bχ 0 := hBχ_nn 0
    positivity
  let C : ℝ :=
    ((Fintype.card ι : ℝ) * (2 * Real.pi * ‖Y‖) ^ m) *
      (2 * K_int * ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹)
  have hC : 0 ≤ C := by
    have hint_nn : 0 ≤ ∫ ξ : ℝ, (1 + ξ ^ 2)⁻¹ :=
      integral_nonneg fun ξ ↦ by positivity
    positivity
  refine ⟨R, hR, C, hC, fun h hh M hM ↦ ?_⟩
  have hM_nn : 0 ≤ M := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
    exact (abs_nonneg _).trans (hM 0 (Nat.zero_le _) 0 h0)
  let gR : ℝ → ℝ := fun x ↦ χ x * h x
  let g : ℝ → ℂ := fun x ↦ (gR x : ℂ)
  have hgR_smooth : ContDiff ℝ (⊤ : ℕ∞) gR := (χ.contDiff (n := (⊤ : ℕ∞))).mul hh
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hgR_smooth
  have hg_m2 : ContDiff ℝ (m + 2 : ℕ) g :=
    hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgR_cs : HasCompactSupport gR := χ.hasCompactSupport.mul_right
  have hg_cs : HasCompactSupport g := hgR_cs.comp_left Complex.ofReal_zero
  have hg_int : ∀ j ≤ m + 2, Integrable (iteratedDeriv j g) := fun j _ ↦
    ((hg_smooth.continuous_iteratedDeriv j
      (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
      (hasCompactSupport_iteratedDeriv hg_cs j))
  have hFg_int : Integrable (𝓕 g) := by
    have h0 := integrable_pow_mul_norm_fourier (r := 0) (m := m) (Nat.zero_le m) hg_m2 hg_int
    have hF_cont : Continuous (𝓕 g) :=
      continuous_fourierIntegral_real (by simpa using hg_int 0 (Nat.zero_le _))
    refine Integrable.mono' h0 hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp
  let Φ : ℝ → ℂ := fun t ↦ ∫ ξ : ℝ, 𝓕 g ξ *
    (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + t • Y))).trace
  have heq : (fun t ↦ Complex.re (cfc h (X + t • Y)).trace) =ᶠ[𝓝 0] fun t ↦ Complex.re (Φ t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    have hH : (X + t • Y).IsHermitian := isHermitian_add_real_smul hX hY t
    have htr := trace_cfc_eq_fourier_integral (h := h) hH hg_smooth.continuous
      (by simpa using hg_int 0 (Nat.zero_le _)) hFg_int fun i ↦ ?_
    · exact congrArg Complex.re htr
    · have ht1 : |t| ≤ 1 := (by simpa [Metric.mem_ball, Real.dist_eq] using ht : |t| < 1).le
      have heig : |hH.eigenvalues i| ≤ R₀ := by
        calc |hH.eigenvalues i|
            ≤ ‖X + t • Y‖ := abs_eigenvalues_le_l2_opNorm hH i
          _ ≤ ‖X‖ + ‖t • Y‖ := norm_add_le _ _
          _ = ‖X‖ + |t| * ‖Y‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖X‖ + 1 * ‖Y‖ := by gcongr
          _ ≤ R₀ := by linarith
      have hχ1 : χ (hH.eigenvalues i) = 1 :=
        χ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using heig)
      simp [g, gR, hχ1]
  rw [heq.iteratedDeriv_eq m]
  have hΦ_cd : ContDiff ℝ (m : ℕ) Φ :=
    contDiff_integral_fourier_trace_exp hX hY hg_m2 hg_int m 0 (by omega)
  have hre_deriv : iteratedDeriv m (fun t ↦ Complex.re (Φ t)) 0 =
      Complex.re (iteratedDeriv m Φ 0) :=
    clm_iteratedDeriv Complex.reCLM hΦ_cd 0
  rw [hre_deriv, iteratedDeriv_integral_fourier_trace_exp hX hY hg_m2 hg_int m le_rfl 0]
  have htsupp_χ : tsupport (χ : ℝ → ℝ) = Set.Icc (-R) R := by
    rw [χ.tsupport_eq]
    ext x
    simp [Metric.mem_closedBall, abs_le, χ]
  have hsupp_gR : ∀ j : ℕ, ∀ x ∉ Set.Icc (-R) R, iteratedDeriv j gR x = 0 := by
    intro j x hx
    have hnot : x ∉ tsupport (iteratedDeriv j gR) := by
      intro hmem
      have hsub : tsupport (iteratedDeriv j gR) ⊆ tsupport gR := tsupport_iteratedDeriv_subset gR j
      have hsub2 : tsupport gR ⊆ tsupport (χ : ℝ → ℝ) := tsupport_mul_subset_left
      exact hx (htsupp_χ ▸ hsub2 (hsub hmem))
    exact image_eq_zero_of_notMem_tsupport hnot
  have hnorm_g_eq (j : ℕ) (x : ℝ) : ‖iteratedDeriv j g x‖ = |iteratedDeriv j gR x| := by
    have hdg : iteratedDeriv j g x = Complex.ofReal (iteratedDeriv j gR x) :=
      clm_iteratedDeriv Complex.ofRealCLM (n := j)
        (hgR_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) x
    rw [hdg, Complex.norm_real, Real.norm_eq_abs]
  have hint_g0 : ∫ v, ‖g v‖ ≤ (2 * R) * Bχ 0 * M := by
    have hfun : (fun v ↦ ‖g v‖) = (Set.Icc (-R) R).indicator (fun v ↦ |gR v|) := by
      ext v
      by_cases hv : v ∈ Set.Icc (-R) R
      · simpa [hv] using hnorm_g_eq 0 v
      · have h0 : gR v = 0 := by simpa using hsupp_gR 0 v hv
        simp [hv, g, h0]
    rw [hfun, integral_indicator measurableSet_Icc]
    have hbd : ∀ v ∈ Set.Icc (-R) R, ‖|gR v|‖ ≤ Bχ 0 * M := fun v hv ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _), show gR v = χ v * h v from rfl, abs_mul]
      exact mul_le_mul (by simpa using hBχ 0 v hv) (by simpa using hM 0 (Nat.zero_le _) v hv)
        (abs_nonneg _) (hBχ_nn 0)
    calc ∫ v in Set.Icc (-R) R, |gR v|
        ≤ ‖∫ v in Set.Icc (-R) R, |gR v|‖ := le_abs_self _
      _ ≤ (Bχ 0 * M) * (volume (Set.Icc (-R) R)).toReal :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hbd
      _ = (2 * R) * Bχ 0 * M := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          ring
  have hint_gm : ∫ v, ‖iteratedDeriv (m + 2) g v‖ ≤ (2 * R) * K_leib * M := by
    have hfun : (fun v ↦ ‖iteratedDeriv (m + 2) g v‖) =
        (Set.Icc (-R) R).indicator (fun v ↦ |iteratedDeriv (m + 2) gR v|) := by
      ext v
      by_cases hv : v ∈ Set.Icc (-R) R
      · simp [hv, hnorm_g_eq (m + 2) v]
      · simp [hv, hnorm_g_eq (m + 2) v, hsupp_gR (m + 2) v hv]
    rw [hfun, integral_indicator measurableSet_Icc]
    have hbd : ∀ v ∈ Set.Icc (-R) R, ‖|iteratedDeriv (m + 2) gR v|‖ ≤ K_leib * M := fun v hv ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hmul : iteratedDeriv (m + 2) gR v =
          ∑ j ∈ Finset.range (m + 3),
            ((m + 2).choose j : ℝ) * iteratedDeriv j χ v * iteratedDeriv (m + 2 - j) h v := by
        simpa [gR, Pi.mul_def] using
          iteratedDeriv_mul (n := m + 2) (f := (χ : ℝ → ℝ)) (g := h)
            ((χ.contDiff (n := (m + 2 : ℕ))).contDiffAt)
            ((hh.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
      rw [hmul]
      calc |∑ j ∈ Finset.range (m + 3),
              ((m + 2).choose j : ℝ) * iteratedDeriv j χ v * iteratedDeriv (m + 2 - j) h v|
          ≤ ∑ j ∈ Finset.range (m + 3),
              |((m + 2).choose j : ℝ) * iteratedDeriv j χ v * iteratedDeriv (m + 2 - j) h v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (m + 3), ((m + 2).choose j : ℝ) * Bχ j * M := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hjle : m + 2 - j ≤ m + 2 := Nat.sub_le _ _
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 := mul_le_mul_of_nonneg_left (hBχ j v hv) (Nat.cast_nonneg ((m + 2).choose j))
            exact mul_le_mul h1 (hM (m + 2 - j) hjle v hv) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (hBχ_nn j))
        _ = K_leib * M := by rw [← Finset.sum_mul]
    calc ∫ v in Set.Icc (-R) R, |iteratedDeriv (m + 2) gR v|
        ≤ ‖∫ v in Set.Icc (-R) R, |iteratedDeriv (m + 2) gR v|‖ := le_abs_self _
      _ ≤ (K_leib * M) * (volume (Set.Icc (-R) R)).toReal :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hbd
      _ = (2 * R) * K_leib * M := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
          ring
  have hB_le : (∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖ ≤
      K_int * M := by
    calc (∫ v, ‖g v‖) + ((2 * Real.pi) ^ (m + 2))⁻¹ * ∫ v, ‖iteratedDeriv (m + 2) g v‖
        ≤ (2 * R) * Bχ 0 * M + ((2 * Real.pi) ^ (m + 2))⁻¹ * ((2 * R) * K_leib * M) := by gcongr
      _ = K_int * M := by simp only [K_int]; ring
  calc |Complex.re (∫ ξ : ℝ, 𝓕 g ξ *
          iteratedDeriv m (fun u : ℝ ↦
            (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace)
            0)|
      ≤ ‖∫ ξ : ℝ, 𝓕 g ξ *
          iteratedDeriv m (fun u : ℝ ↦
            (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace)
            0‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ ξ : ℝ, ‖𝓕 g ξ *
          iteratedDeriv m (fun u : ℝ ↦
            (NormedSpace.exp ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) • (X + u • Y))).trace)
            0‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ,
          ((Fintype.card ι : ℝ) * (2 * Real.pi * ‖Y‖) ^ m) *
            ((2 * (K_int * M)) * (1 + ξ ^ 2)⁻¹) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_inv_one_add_sq.const_mul _).const_mul _)
          (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        have hstep := norm_fourier_mul_iteratedDeriv_trace_exp_le hX hY g m 0 ξ
        have hdec := pow_mul_norm_fourier_le (r := m) (m := m) le_rfl hg_m2 hg_int ξ
        have hdec' : |ξ| ^ m * ‖𝓕 g ξ‖ ≤ (2 * (K_int * M)) * (1 + ξ ^ 2)⁻¹ :=
          hdec.trans (by gcongr)
        exact hstep.trans (by gcongr)
    _ = C * M := by
        simp_rw [integral_const_mul]
        simp only [C]
        ring

end FourierTraceContinuity

end PaperLib.Matrix
