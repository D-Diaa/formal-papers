module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Graph-Jet Wronskians, Analytic Wronskian Criterion, and Multi-Parameter Curve Averaging

This module develops foundational tools for multi-parameter cinematic curvature and curved
averaging operators in two dimensions under standard Lean axioms:

1. **Graph-jet Wronskian (`HarmonicAnalysis.graphJetWronskian`)**: the $4 \times 4$ determinant
   $\det_{0 \le j, k \le 3} \partial_u^j \partial_{p_k} \varphi(u; p)$ associated with a
   four-parameter family of planar curves $w = \varphi(u; p)$, together with its parameter
   reparametrization law (`HarmonicAnalysis.graphJetWronskian_comp`), squared-radius scaling
   law (`HarmonicAnalysis.graphJetWronskian_sq_radii` with Jacobian factor $4 r s$), and additive
   shear invariance (`HarmonicAnalysis.graphJetWronskian_add_graph`).
2. **Bostan–Dumas analytic Wronskian criterion
   (`AnalyticOnNhd.wronskian_not_identically_zero_of_linearIndependent`)**: for both
   $\Bbbk = \mathbb{R}$ and $\Bbbk = \mathbb{C}$, if $f_0, \dots, f_{n-1}$ are analytic on a
   nonempty connected open set $U \subseteq \Bbbk$ and $\Bbbk$-linearly independent on $U$, then
   their $n \times n$ Wronskian cannot vanish identically on $U$.
3. **Planar curve averaging operator (`HarmonicAnalysis.curveAverageOp`)**: the oscillatory
   averaging operator $(A_v H)(z) = \int_{\mathbb{R}} H(\Gamma(z, t, v))\, a(z, t, v)\, dt$ and
   the named `Prop` hypothesis `HarmonicAnalysis.ChenGuoYangJointSmoothingHypothesis` formulating
   the multi-parameter joint $L^p$ smoothing estimate of Chen–Guo–Yang (*"A multi-parameter
   cinematic curvature"*, preprint 2306.01606v7, 2025, Theorem 1.5 and (1.39)).

## Main declarations

* `HarmonicAnalysis.graphJetWronskian`, `HarmonicAnalysis.graphJetWronskian_def`,
  `HarmonicAnalysis.graphJetWronskian_apply`
* `HarmonicAnalysis.graphJetWronskian_add_graph`, `HarmonicAnalysis.graphJetWronskian_comp`,
  `HarmonicAnalysis.graphJetWronskian_comp_diag`, `HarmonicAnalysis.graphJetWronskian_sq_radii`
* `AnalyticOnNhd.exists_ne_zero_sum_eq_zero_of_wronskian_eq_zero`,
  `AnalyticOnNhd.wronskian_not_identically_zero_of_linearIndependent`,
  `AnalyticOnNhd.wronskian_identically_zero_iff_exists_linear_relation`
* `HarmonicAnalysis.curveAverageOp`, `HarmonicAnalysis.curveAverageOp_def`,
  `HarmonicAnalysis.curveAverageOp_apply`, `HarmonicAnalysis.norm_curveAverageOp_le`
* `HarmonicAnalysis.pairVec`, `HarmonicAnalysis.pairVec_def`, `HarmonicAnalysis.pairVec_apply`
* `HarmonicAnalysis.ChenGuoYangJointSmoothingHypothesis`,
  `HarmonicAnalysis.ChenGuoYangJointSmoothingHypothesis_def`,
  `HarmonicAnalysis.ChenGuoYangJointSmoothingHypothesis_iff`
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal FourierTransform

/-! ### 1. Graph-Jet Wronskian and Transformation Laws -/

namespace HarmonicAnalysis

/-- The $4 \times 4$ **graph-jet Wronskian** of a parametrized family of planar graphs
$\varphi(u; p)$ ($u \in \mathbb{R}$, $p \in \mathbb{R}^4$):
$$\mathcal{W}_{\mathrm{jet}}(\varphi)(u; p)
  = \det_{0 \le j, k \le 3} \partial_u^j \partial_{p_k} \varphi(u; p).$$ -/
def graphJetWronskian (φ : ℝ → (Fin 4 → ℝ) → ℝ) (u : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun j k : Fin 4 ↦
    iteratedDeriv j.val (fun u' ↦ fderiv ℝ (φ u') p (Pi.single k 1)) u)

/-- Function-level definitional unfolding of `HarmonicAnalysis.graphJetWronskian`. -/
theorem graphJetWronskian_def (φ : ℝ → (Fin 4 → ℝ) → ℝ) :
    graphJetWronskian φ = fun u p ↦
      Matrix.det (Matrix.of fun j k : Fin 4 ↦
        iteratedDeriv j.val (fun u' ↦ fderiv ℝ (φ u') p (Pi.single k 1)) u) :=
  rfl

/-- Pointwise evaluation of `HarmonicAnalysis.graphJetWronskian`. -/
@[simp, grind =]
theorem graphJetWronskian_apply (φ : ℝ → (Fin 4 → ℝ) → ℝ) (u : ℝ) (p : Fin 4 → ℝ) :
    graphJetWronskian φ u p =
      Matrix.det (Matrix.of fun j k : Fin 4 ↦
        iteratedDeriv j.val (fun u' ↦ fderiv ℝ (φ u') p (Pi.single k 1)) u) :=
  rfl

/-- **Additive shear invariance**: adding any function $g(u)$ independent of the parameters
$p \in \mathbb{R}^4$ leaves `graphJetWronskian` unchanged. -/
theorem graphJetWronskian_add_graph (φ : ℝ → (Fin 4 → ℝ) → ℝ) (g : ℝ → ℝ)
    (u : ℝ) (p : Fin 4 → ℝ) :
    graphJetWronskian (fun u' q ↦ φ u' q + g u') u p = graphJetWronskian φ u p := by
  simp only [graphJetWronskian_apply, fderiv_add_const]

/-- **Parameter-change / reparametrization formula**: composing the parameter vector $p$ with a
map $\psi : \mathbb{R}^4 \to \mathbb{R}^4$ differentiable at $q$ multiplies `graphJetWronskian`
by the Jacobian determinant $\det D\psi(q)$. -/
theorem graphJetWronskian_comp {φ : ℝ → (Fin 4 → ℝ) → ℝ} {ψ : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {u : ℝ} {q : Fin 4 → ℝ}
    (hφ : ∀ᶠ u' in 𝓝 u, DifferentiableAt ℝ (φ u') (ψ q))
    (hφ_cd : ∀ l : Fin 4,
      ContDiffAt ℝ 3 (fun u' ↦ fderiv ℝ (φ u') (ψ q) (Pi.single l 1)) u)
    (hψ : DifferentiableAt ℝ ψ q) :
    graphJetWronskian (fun u' q' ↦ φ u' (ψ q')) u q =
      LinearMap.det (fderiv ℝ ψ q : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
        graphJetWronskian φ u (ψ q) := by
  let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j l : Fin 4 ↦
    iteratedDeriv j.val (fun u' ↦ fderiv ℝ (φ u') (ψ q) (Pi.single l 1)) u
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun l k : Fin 4 ↦
    fderiv ℝ ψ q (Pi.single k 1) l
  have hmat :
      (Matrix.of fun j k : Fin 4 ↦
        iteratedDeriv j.val (fun u' ↦ fderiv ℝ (fun q' ↦ φ u' (ψ q')) q (Pi.single k 1)) u) =
        W * J := by
    ext j k
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have hev :
        (fun u' ↦ fderiv ℝ (fun q' ↦ φ u' (ψ q')) q (Pi.single k 1)) =ᶠ[𝓝 u]
          fun u' ↦ ∑ l : Fin 4,
            fderiv ℝ ψ q (Pi.single k 1) l * fderiv ℝ (φ u') (ψ q) (Pi.single l 1) := by
      filter_upwards [hφ] with u' hu'
      have hc : fderiv ℝ (fun q' ↦ φ u' (ψ q')) q = (fderiv ℝ (φ u') (ψ q)).comp (fderiv ℝ ψ q) :=
        fderiv_comp q hu' hψ
      rw [hc, ContinuousLinearMap.comp_apply]
      have hvec : fderiv ℝ ψ q (Pi.single k 1) =
          ∑ l : Fin 4, fderiv ℝ ψ q (Pi.single k 1) l • Pi.single l (1 : ℝ) := by
        ext m
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hev.iteratedDeriv_eq j.val]
    have hcd_sum : ∀ l ∈ (Finset.univ : Finset (Fin 4)),
        ContDiffAt ℝ j.val
          (fun u' ↦ fderiv ℝ ψ q (Pi.single k 1) l * fderiv ℝ (φ u') (ψ q) (Pi.single l 1))
          u := fun l _ ↦
      contDiffAt_const.mul ((hφ_cd l).of_le (by exact_mod_cast Nat.le_of_lt_succ j.isLt))
    change iteratedDeriv j.val
      (∑ l : Fin 4, fun u' ↦ fderiv ℝ ψ q (Pi.single k 1) l *
        fderiv ℝ (φ u') (ψ q) (Pi.single l 1)) u = _
    rw [iteratedDeriv_sum hcd_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_const_mul_field]
    simp only [W, J, Matrix.of_apply]
    ring
  have hJ : J = LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      (fderiv ℝ ψ q : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
    ext l k
    simp [J]
  rw [graphJetWronskian_apply, hmat, Matrix.det_mul, hJ, LinearMap.det_toMatrix,
    graphJetWronskian_apply, mul_comm]

/-- Reparametrization formula for diagonal coordinate changes
$q \mapsto (q_i \mapsto \psi_i(q_i))$. -/
theorem graphJetWronskian_comp_diag {φ : ℝ → (Fin 4 → ℝ) → ℝ} {ψ : Fin 4 → ℝ → ℝ}
    {u : ℝ} {q : Fin 4 → ℝ}
    (hφ : ∀ᶠ u' in 𝓝 u, DifferentiableAt ℝ (φ u') (fun i ↦ ψ i (q i)))
    (hφ_cd : ∀ l : Fin 4,
      ContDiffAt ℝ 3 (fun u' ↦ fderiv ℝ (φ u') (fun i ↦ ψ i (q i)) (Pi.single l 1)) u)
    (hψ : ∀ i : Fin 4, DifferentiableAt ℝ (ψ i) (q i)) :
    graphJetWronskian (fun u' q' ↦ φ u' (fun i ↦ ψ i (q' i))) u q =
      (∏ i : Fin 4, deriv (ψ i) (q i)) * graphJetWronskian φ u (fun i ↦ ψ i (q i)) := by
  let Ψ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q' i ↦ ψ i (q' i)
  have hΨ : HasFDerivAt Ψ
      (ContinuousLinearMap.pi fun i ↦
        deriv (ψ i) (q i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) q := by
    rw [hasFDerivAt_pi]
    intro i
    exact (hψ i).hasDerivAt.comp_hasFDerivAt q
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt
  have hdet : LinearMap.det (fderiv ℝ Ψ q : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
      ∏ i : Fin 4, deriv (ψ i) (q i) := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4))]
    have hm : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (fderiv ℝ Ψ q : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
        Matrix.diagonal (fun i ↦ deriv (ψ i) (q i)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      change (fderiv ℝ Ψ q (Pi.single j 1)) i = _
      rw [hΨ.fderiv, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; simp
      · simp
    rw [hm, Matrix.det_diagonal]
  rw [← hdet]
  exact graphJetWronskian_comp hφ hφ_cd hΨ.differentiableAt

/-- **Squared-radius scaling law**: replacing the last two parameters $(r, s)$ by $(r^2, s^2)$
multiplies `graphJetWronskian` by $4 r s$. -/
theorem graphJetWronskian_sq_radii {φ : ℝ → (Fin 4 → ℝ) → ℝ} (u a b r s : ℝ)
    (hφ : ∀ᶠ u' in 𝓝 u, DifferentiableAt ℝ (φ u') ![a, b, r ^ 2, s ^ 2])
    (hφ_cd : ∀ l : Fin 4,
      ContDiffAt ℝ 3 (fun u' ↦ fderiv ℝ (φ u') ![a, b, r ^ 2, s ^ 2] (Pi.single l 1)) u) :
    graphJetWronskian (fun u' (q : Fin 4 → ℝ) ↦ φ u' ![q 0, q 1, q 2 ^ 2, q 3 ^ 2]) u
        ![a, b, r, s] =
      (4 * r * s) * graphJetWronskian φ u ![a, b, r ^ 2, s ^ 2] := by
  let ψ : Fin 4 → ℝ → ℝ := ![id, id, fun x ↦ x ^ 2, fun x ↦ x ^ 2]
  have hfun : (fun u' (q : Fin 4 → ℝ) ↦ φ u' ![q 0, q 1, q 2 ^ 2, q 3 ^ 2]) =
      fun u' q ↦ φ u' (fun i ↦ ψ i (q i)) := by
    ext u' q
    congr 1
    ext i
    fin_cases i <;> rfl
  have hpt : (fun i : Fin 4 ↦ ψ i (![a, b, r, s] i)) = ![a, b, r ^ 2, s ^ 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hfun]
  have hψ : ∀ i : Fin 4, DifferentiableAt ℝ (ψ i) (![a, b, r, s] i) := by
    intro i
    fin_cases i <;> simp [ψ]
  have hcomp := graphJetWronskian_comp_diag (φ := φ) (ψ := ψ) (u := u) (q := ![a, b, r, s])
    (by simpa [hpt] using hφ) (by simpa [hpt] using hφ_cd) hψ
  rw [hpt] at hcomp
  rw [hcomp]
  congr 1
  rw [Fin.prod_univ_four]
  have hd0 : deriv (ψ 0) (![a, b, r, s] 0) = 1 := by simp [ψ]
  have hd1 : deriv (ψ 1) (![a, b, r, s] 1) = 1 := by simp [ψ]
  have hd2 : deriv (ψ 2) (![a, b, r, s] 2) = 2 * r := by
    change deriv (fun x : ℝ ↦ x ^ 2) r = 2 * r
    simp
  have hd3 : deriv (ψ 3) (![a, b, r, s] 3) = 2 * s := by
    change deriv (fun x : ℝ ↦ x ^ 2) s = 2 * s
    simp
  rw [hd0, hd1, hd2, hd3]
  ring

end HarmonicAnalysis

/-! ### 2. Bostan–Dumas Analytic Wronskian Criterion -/

namespace AnalyticOnNhd

/-- **Leibniz row-scaling identity for Wronskians**: multiplying a family of `C^m` functions
by a single `C^m` function $g_0$ multiplies the $m \times m$ Wronskian by $g_0(x)^m$. -/
private theorem wronskian_mul_left {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m : ℕ}
    {g₀ : 𝕜 → 𝕜} {u : Fin m → 𝕜 → 𝕜} {x : 𝕜}
    (hg₀ : ContDiffAt 𝕜 m g₀ x) (hu : ∀ j, ContDiffAt 𝕜 m (u j) x) :
    Matrix.det (Matrix.of fun i j : Fin m ↦
      iteratedDeriv i.val (fun t ↦ g₀ t * u j t) x) =
      g₀ x ^ m * Matrix.det (Matrix.of fun i j : Fin m ↦ iteratedDeriv i.val (u j) x) := by
  let L : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i k : Fin m ↦
    if k ≤ i then (i.val.choose k.val : 𝕜) * iteratedDeriv (i.val - k.val) g₀ x else 0
  let W : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j : Fin m ↦ iteratedDeriv i.val (u j) x
  have hmat :
      (Matrix.of fun i j : Fin m ↦ iteratedDeriv i.val (fun t ↦ g₀ t * u j t) x) = L * W := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have hmul_eq : (fun t ↦ g₀ t * u j t) = u j * g₀ := by
      ext t; simp [mul_comm]
    rw [hmul_eq, iteratedDeriv_mul ((hu j).of_le (by exact_mod_cast Nat.le_of_lt i.isLt))
      (hg₀.of_le (by exact_mod_cast Nat.le_of_lt i.isLt))]
    have hsplit : (∑ k : Fin m, L i k * W k j) =
        ∑ k : Fin m, if k.val ≤ i.val then
          (i.val.choose k.val : 𝕜) * iteratedDeriv k.val (u j) x *
            iteratedDeriv (i.val - k.val) g₀ x
        else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [L, W, Matrix.of_apply, Fin.le_def]
      split_ifs with hki
      · ring
      · simp
    rw [hsplit]
    have hbij : (∑ k : Fin m, if k.val ≤ i.val then
          (i.val.choose k.val : 𝕜) * iteratedDeriv k.val (u j) x *
            iteratedDeriv (i.val - k.val) g₀ x
        else 0) =
        ∑ k ∈ Finset.range (i.val + 1),
          (i.val.choose k : 𝕜) * iteratedDeriv k (u j) x *
            iteratedDeriv (i.val - k) g₀ x := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij Fin.val (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_) (fun k _ ↦ rfl)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      · have hk_lt : k < m := Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) i.isLt
        refine ⟨⟨k, hk_lt⟩, ?_, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))⟩)
    exact hbij.symm
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hnot : ¬ j ≤ i := not_le.mpr hij
    simp [L, hnot]
  have hL_det : L.det = g₀ x ^ m := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    have hdiag : ∀ i : Fin m, L i i = g₀ x := fun i ↦ by
      simp [L, Nat.choose_self]
    simp [hdiag]
  rw [hmat, Matrix.det_mul, hL_det]

/-- **Bostan–Dumas analytic Wronskian vanishing lemma**: if $f_0, \dots, f_{n-1}$ are analytic
on a nonempty connected open set $U \subseteq \Bbbk$ ($\Bbbk \in \{\mathbb{R}, \mathbb{C}\}$) and
their $n \times n$ Wronskian vanishes identically on $U$, then they are $\Bbbk$-linearly
dependent on $U$. -/
theorem exists_ne_zero_sum_eq_zero_of_wronskian_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {U : Set 𝕜} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_ne : U.Nonempty)
    {f : Fin n → 𝕜 → 𝕜} (hf : ∀ j, AnalyticOnNhd 𝕜 (f j) U)
    (hW : ∀ x ∈ U, Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (f j) x) = 0) :
    ∃ c : Fin n → 𝕜, c ≠ 0 ∧ ∀ x ∈ U, ∑ j, c j * f j x = 0 := by
  induction n generalizing U with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have hdet := hW x₀ hx₀
    simp at hdet
  | succ n ih =>
    by_cases hf0 : ∀ x ∈ U, f 0 x = 0
    · refine ⟨Pi.single 0 1, ?_, fun x hx ↦ ?_⟩
      · intro hc
        have h0 := congrFun hc 0
        simp at h0
      · simp [Pi.single_apply, hf0 x hx]
    · push Not at hf0
      obtain ⟨x₀, hx₀, hf0_ne⟩ := hf0
      have hf0_cont : ContinuousAt (f 0) x₀ := (hf 0 x₀ hx₀).continuousAt
      obtain ⟨r, hr_pos, hr_sub, hr_ne⟩ :
          ∃ r > 0, Metric.ball x₀ r ⊆ U ∧ ∀ x ∈ Metric.ball x₀ r, f 0 x ≠ 0 := by
        obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
        have hne_ev : ∀ᶠ x in 𝓝 x₀, f 0 x ≠ 0 := hf0_cont.eventually_ne hf0_ne
        obtain ⟨δ₂, hδ₂, hne₂⟩ := Metric.eventually_nhds_iff_ball.mp hne_ev
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_, ?_⟩
        · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
        · exact fun x hx ↦ hne₂ x (Metric.ball_subset_ball (min_le_right _ _) hx)
      let B : Set 𝕜 := Metric.ball x₀ r
      have hB_open : IsOpen B := Metric.isOpen_ball
      have hB_conn : IsPreconnected B := (convex_ball x₀ r).isPreconnected
      have hB_ne : B.Nonempty := ⟨x₀, Metric.mem_ball_self hr_pos⟩
      let h : Fin (n + 1) → 𝕜 → 𝕜 := fun j x ↦ f j x / f 0 x
      have hh_an : ∀ j, AnalyticOnNhd 𝕜 (h j) B := fun j x hx ↦
        (hf j x (hr_sub hx)).div (hf 0 x (hr_sub hx)) (hr_ne x hx)
      have hh0_ev : ∀ x ∈ B, h 0 =ᶠ[𝓝 x] fun _ ↦ (1 : 𝕜) := fun x hx ↦ by
        filter_upwards [hB_open.mem_nhds hx] with y hy
        simp [h, div_self (hr_ne y hy)]
      have hW_h : ∀ x ∈ B,
          Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦ iteratedDeriv i.val (h j) x) = 0 := by
        intro x hx
        have hev : ∀ j, f j =ᶠ[𝓝 x] fun t ↦ f 0 t * h j t := fun j ↦ by
          filter_upwards [hB_open.mem_nhds hx] with t ht
          simp [h, mul_div_cancel₀ _ (hr_ne t ht)]
        have hmat_eq :
            (Matrix.of fun i j : Fin (n + 1) ↦ iteratedDeriv i.val (f j) x) =
              Matrix.of fun i j : Fin (n + 1) ↦
                iteratedDeriv i.val (fun t ↦ f 0 t * h j t) x := by
          ext i j
          exact (hev j).iteratedDeriv_eq i.val
        have hf0_cd : ContDiffAt 𝕜 (n + 1) (f 0) x := (hf 0 x (hr_sub hx)).contDiffAt.of_le le_top
        have hh_cd : ∀ j, ContDiffAt 𝕜 (n + 1) (h j) x :=
          fun j ↦ (hh_an j x hx).contDiffAt.of_le le_top
        have hmul := wronskian_mul_left hf0_cd hh_cd
        have hWx : Matrix.det (Matrix.of fun i j : Fin (n + 1) ↦ iteratedDeriv i.val (f j) x) =
            0 := hW x (hr_sub hx)
        rw [hmat_eq, hmul] at hWx
        exact (mul_eq_zero.mp hWx).resolve_left (pow_ne_zero (n + 1) (hr_ne x hx))
      let g : Fin n → 𝕜 → 𝕜 := fun j ↦ deriv (h j.succ)
      have hg_an : ∀ j, AnalyticOnNhd 𝕜 (g j) B := fun j ↦ (hh_an j.succ).deriv
      have hW_g : ∀ x ∈ B,
          Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (g j) x) = 0 := by
        intro x hx
        let M : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
          Matrix.of fun i j ↦ iteratedDeriv i.val (h j) x
        have hcol0_0 : M 0 0 = 1 := by
          have := (hh0_ev x hx).iteratedDeriv_eq 0
          simpa [M] using this
        have hcol0_succ : ∀ i : Fin n, M i.succ 0 = 0 := fun i ↦ by
          have hev := (hh0_ev x hx).iteratedDeriv_eq (i.val + 1)
          have hc : iteratedDeriv (i.val + 1) (fun _ : 𝕜 ↦ (1 : 𝕜)) x = 0 := by
            rw [iteratedDeriv_succ']
            simp
          simpa [M, hc] using hev
        have hsub : M.submatrix Fin.succ Fin.succ =
            Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (g j) x := by
          ext i j
          simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, g]
          rw [iteratedDeriv_succ']
        have hexp : M.det = (M.submatrix Fin.succ Fin.succ).det := by
          rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
          simp [hcol0_0, hcol0_succ]
        have hMx := hW_h x hx
        change M.det = 0 at hMx
        rw [hexp, hsub] at hMx
        exact hMx
      obtain ⟨c', hc'_ne, hc'_rel⟩ := ih hB_open hB_conn hB_ne hg_an hW_g
      let G : 𝕜 → 𝕜 := fun x ↦ ∑ j : Fin n, c' j * h j.succ x
      have hG_diff : DifferentiableOn 𝕜 G B := by
        intro x hx
        exact DifferentiableAt.differentiableWithinAt <|
          DifferentiableAt.fun_sum fun j _ ↦
            (hh_an j.succ x hx).differentiableAt.const_mul (c' j)
      have hG_deriv : B.EqOn (deriv G) 0 := by
        intro x hx
        have hsum_d : HasDerivAt G (∑ j : Fin n, c' j * deriv (h j.succ) x) x := by
          simpa [G] using HasDerivAt.fun_sum fun j _ ↦
            ((hh_an j.succ x hx).differentiableAt.hasDerivAt).const_mul (c' j)
        rw [hsum_d.deriv]
        simpa [g] using hc'_rel x hx
      obtain ⟨a, ha⟩ := hB_open.exists_is_const_of_deriv_eq_zero hB_conn hG_diff hG_deriv
      let c : Fin (n + 1) → 𝕜 := Fin.cons (-a) c'
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hc'_ne
        ext j
        have := congrFun hc0 j.succ
        simpa [c] using this
      let F : 𝕜 → 𝕜 := fun x ↦ ∑ j : Fin (n + 1), c j * f j x
      have hF_an : AnalyticOnNhd 𝕜 F U := fun x hx ↦
        Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (hf j x hx)
      have hF_B : ∀ x ∈ B, F x = 0 := fun x hx ↦ by
        have hGx := ha x hx
        have hmul := congrArg (· * f 0 x) hGx
        simp only [G, Finset.sum_mul] at hmul
        have hsum_eq : (∑ j : Fin n, c' j * h j.succ x * f 0 x) =
            ∑ j : Fin n, c' j * f j.succ x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [h, mul_assoc, div_mul_cancel₀ _ (hr_ne x hx)]
        rw [hsum_eq] at hmul
        simp only [F, Fin.sum_univ_succ, c, Fin.cons_zero, Fin.cons_succ]
        linear_combination hmul
      have hF_ev : F =ᶠ[𝓝 x₀] 0 := by
        filter_upwards [hB_open.mem_nhds (Metric.mem_ball_self hr_pos)] with x hx
        exact hF_B x hx
      exact ⟨c, hc_ne, fun x hx ↦ hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        hU_conn hx₀ hF_ev hx⟩

/-- **Bostan–Dumas analytic Wronskian criterion**: let $\Bbbk$ be $\mathbb{R}$ or $\mathbb{C}$,
let $U \subseteq \Bbbk$ be nonempty, open, and preconnected, and let $f_0, \dots, f_{n-1}$ be
analytic on $U$. If $f$ is $\Bbbk$-linearly independent on $U$, then the $n \times n$ Wronskian
of $f$ does not vanish identically on $U$. -/
theorem wronskian_not_identically_zero_of_linearIndependent {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {U : Set 𝕜} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_ne : U.Nonempty)
    {f : Fin n → 𝕜 → 𝕜} (hf : ∀ j, AnalyticOnNhd 𝕜 (f j) U)
    (hlin : ∀ c : Fin n → 𝕜, (∀ x ∈ U, ∑ j, c j * f j x = 0) → c = 0) :
    ∃ x ∈ U, Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (f j) x) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, hc_ne, hc_rel⟩ :=
    exists_ne_zero_sum_eq_zero_of_wronskian_eq_zero hU_open hU_conn hU_ne hf h
  exact hc_ne (hlin c hc_rel)

/-- **Analytic Wronskian equivalence**: on a nonempty connected open subset $U \subseteq \Bbbk$
($\Bbbk \in \{\mathbb{R}, \mathbb{C}\}$), the $n \times n$ Wronskian of analytic functions
$f_0, \dots, f_{n-1}$ vanishes identically on $U$ if and only if $f$ admits a nontrivial
$\Bbbk$-linear relation on $U$. -/
theorem wronskian_identically_zero_iff_exists_linear_relation {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {U : Set 𝕜} (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hU_ne : U.Nonempty)
    {f : Fin n → 𝕜 → 𝕜} (hf : ∀ j, AnalyticOnNhd 𝕜 (f j) U) :
    (∀ x ∈ U, Matrix.det (Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (f j) x) = 0) ↔
      ∃ c : Fin n → 𝕜, c ≠ 0 ∧ ∀ x ∈ U, ∑ j, c j * f j x = 0 := by
  refine ⟨exists_ne_zero_sum_eq_zero_of_wronskian_eq_zero hU_open hU_conn hU_ne hf, ?_⟩
  rintro ⟨c, hc_ne, hc_rel⟩ x hx
  let W : Matrix (Fin n) (Fin n) 𝕜 :=
    Matrix.of fun i j : Fin n ↦ iteratedDeriv i.val (f j) x
  have hWc : Matrix.mulVec W c = 0 := by
    ext i
    simp only [W, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hev : (fun y ↦ ∑ j : Fin n, c j * f j y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact hc_rel y hy
    have hder := hev.iteratedDeriv_eq i.val
    have hcd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ContDiffAt 𝕜 i.val (fun y ↦ c j * f j y) x := fun j _ ↦
      contDiffAt_const.mul ((hf j x hx).contDiffAt.of_le le_top)
    have hfn : (fun y ↦ ∑ j : Fin n, c j * f j y) = ∑ j : Fin n, fun y ↦ c j * f j y := by
      ext y; simp
    rw [hfn, iteratedDeriv_sum hcd] at hder
    have hsum : (∑ j : Fin n, iteratedDeriv i.val (fun y ↦ c j * f j y) x) =
        ∑ j : Fin n, iteratedDeriv i.val (f j) x * c j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, mul_comm]
    rw [← hsum]
    simpa using hder
  exact (Matrix.exists_mulVec_eq_zero_iff (M := W)).mp ⟨c, hc_ne, hWc⟩

end AnalyticOnNhd

/-! ### 3. Planar Curve Averaging Operator and Multi-Parameter Joint Smoothing Hypothesis -/

namespace HarmonicAnalysis

/-- The **two-dimensional curve averaging operator** along a parametrized family of curves
$t \mapsto \Gamma(z, t, v)$ with amplitude $a(z, t, v)$:
$$(A_v H)(z) = \int_{\mathbb{R}} H(\Gamma(z, t, v))\, a(z, t, v)\, dt.$$ -/
def curveAverageOp {P₁ P₂ X : Type*} (Γ : P₁ → ℝ → P₂ → X) (a : P₁ → ℝ → P₂ → ℂ)
    (v : P₂) (H : X → ℂ) (z : P₁) : ℂ :=
  ∫ t : ℝ, H (Γ z t v) * a z t v

/-- Function-level definitional unfolding of `HarmonicAnalysis.curveAverageOp`. -/
theorem curveAverageOp_def {P₁ P₂ X : Type*} (Γ : P₁ → ℝ → P₂ → X)
    (a : P₁ → ℝ → P₂ → ℂ) (v : P₂) (H : X → ℂ) :
    curveAverageOp Γ a v H = fun z ↦ ∫ t : ℝ, H (Γ z t v) * a z t v :=
  rfl

/-- Pointwise evaluation of `HarmonicAnalysis.curveAverageOp`. -/
@[simp, grind =]
theorem curveAverageOp_apply {P₁ P₂ X : Type*} (Γ : P₁ → ℝ → P₂ → X)
    (a : P₁ → ℝ → P₂ → ℂ) (v : P₂) (H : X → ℂ) (z : P₁) :
    curveAverageOp Γ a v H z = ∫ t : ℝ, H (Γ z t v) * a z t v :=
  rfl

/-- Vanishing of `curveAverageOp` for zero amplitude `a = 0`. -/
theorem curveAverageOp_zero_amp {P₁ P₂ X : Type*} (Γ : P₁ → ℝ → P₂ → X)
    (v : P₂) (H : X → ℂ) (z : P₁) :
    curveAverageOp Γ (fun _ _ _ ↦ 0) v H z = 0 := by
  simp

/-- Vanishing of `curveAverageOp` for zero input function `H = 0`. -/
theorem curveAverageOp_zero_fun {P₁ P₂ X : Type*} (Γ : P₁ → ℝ → P₂ → X)
    (a : P₁ → ℝ → P₂ → ℂ) (v : P₂) (z : P₁) :
    curveAverageOp Γ a v (fun _ ↦ 0) z = 0 := by
  simp

/-- Scalar homogeneity of `curveAverageOp` in `H`. -/
theorem curveAverageOp_smul_fun {P₁ P₂ X : Type*} (Γ : P₁ → ℝ → P₂ → X)
    (a : P₁ → ℝ → P₂ → ℂ) (v : P₂) (c : ℂ) (H : X → ℂ) (z : P₁) :
    curveAverageOp Γ a v (fun x ↦ c * H x) z = c * curveAverageOp Γ a v H z := by
  simp only [curveAverageOp_apply, mul_assoc, integral_const_mul]

/-- Pointwise norm bound for `curveAverageOp`. -/
theorem norm_curveAverageOp_le {P₁ P₂ X : Type*} (Γ : P₁ → ℝ → P₂ → X)
    (a : P₁ → ℝ → P₂ → ℂ) (v : P₂) (H : X → ℂ) (z : P₁) :
    ‖curveAverageOp Γ a v H z‖ ≤ ∫ t : ℝ, ‖H (Γ z t v)‖ * ‖a z t v‖ := by
  rw [curveAverageOp_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

/-- Concatenate two vectors `z, v : Fin 2 → ℝ` into the four-dimensional parameter vector
`![z 0, z 1, v 0, v 1] : Fin 4 → ℝ`. -/
def pairVec (z v : Fin 2 → ℝ) : Fin 4 → ℝ := ![z 0, z 1, v 0, v 1]

/-- Definitional unfolding of `HarmonicAnalysis.pairVec`. -/
theorem pairVec_def (z v : Fin 2 → ℝ) : pairVec z v = ![z 0, z 1, v 0, v 1] := rfl

/-- Coordinate values of `HarmonicAnalysis.pairVec`. -/
@[simp]
theorem pairVec_apply (z v : Fin 2 → ℝ) :
    pairVec z v 0 = z 0 ∧ pairVec z v 1 = z 1 ∧ pairVec z v 2 = v 0 ∧ pairVec z v 3 = v 1 := by
  simp [pairVec]

/-- **Multi-parameter joint smoothing hypothesis** (Chen–Guo–Yang, *"A multi-parameter
cinematic curvature"*, preprint 2306.01606v7, 2025, Theorem 1.5 and (1.39)):
for every $p > 12$, $\varepsilon > 0$, box bound $R_{\mathrm{box}} > 0$, and annulus ratios
$0 < c_{\mathrm{ann}} < C_{\mathrm{ann}}$, there exist $m \in \mathbb{N}$, $C_p > 0$, and
$K \in \mathbb{N}$ such that for every $A \ge 2$, $N \ge 1$, smooth curve family
$\Gamma : \mathbb{R}^2 \times \mathbb{R} \times \mathbb{R}^2 \to \mathbb{R}^2$, smooth amplitude
$a : \mathbb{R}^2 \times \mathbb{R} \times \mathbb{R}^2 \to \mathbb{C}$ supported in the
$R_{\mathrm{box}}$-box with $C^m$ bounds $\le A$, Jacobian non-degeneracy
$|\det \partial_z \Gamma| \ge A^{-1}$ and speed $|\partial_t \Gamma| \ge A^{-1}$ on
$\mathrm{supp}\,a$, and regular graph representation $w = \varphi(u; z, v)$ with local
inverse $t = \tau(u; z, v)$, $C^m$ bounds $\le A$, and nonvanishing graph-jet Wronskian
$|\mathcal{W}_{\mathrm{jet}}(\varphi)(u; z, v)| \ge A^{-1}$ on $\mathrm{supp}\,a$, every
Schwartz function $H \in \mathcal{S}(\mathbb{R}^2, \mathbb{C})$ whose Fourier transform
$\widehat{H}$ is supported in $\{ \xi \in \mathbb{R}^2 : c_{\mathrm{ann}} N \le |\xi| \le
C_{\mathrm{ann}} N \}$ satisfies the joint $L^p$ smoothing estimate
$$\| A_v H(z) \|_{L^p_{z, v}} \le C_p A^K N^{-3/p + \varepsilon} \|H\|_{L^p}.$$ -/
def ChenGuoYangJointSmoothingHypothesis : Prop :=
  ∀ (p ε R_box c_ann C_ann : ℝ),
    12 < p → 0 < ε → 0 < R_box → 0 < c_ann → c_ann < C_ann →
    ∃ (m : ℕ) (C_p : ℝ) (K : ℕ), 0 < C_p ∧
      ∀ (A N : ℝ), 2 ≤ A → 1 ≤ N →
      ∀ (Γ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
        (a : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → ℂ)
        (φ : ℝ → (Fin 4 → ℝ) → ℝ)
        (τ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ),
        let Γu : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q ↦ Γ q.1 q.2.1 q.2.2
        let au : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) → ℂ := fun q ↦ a q.1 q.2.1 q.2.2
        let φu : ℝ × (Fin 4 → ℝ) → ℝ := fun q ↦ φ q.1 q.2
        let τu : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ τ q.1 q.2.1 q.2.2
        ContDiff ℝ ∞ Γu →
        ContDiff ℝ ∞ au →
        ContDiff ℝ ∞ φu →
        ContDiff ℝ ∞ τu →
        tsupport au ⊆ closedBall 0 R_box →
        (∀ k ≤ m, ∀ q ∈ closedBall (0 : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) R_box,
          ‖iteratedFDeriv ℝ k Γu q‖ ≤ A) →
        (∀ k ≤ m, ∀ q, ‖iteratedFDeriv ℝ k au q‖ ≤ A) →
        (∀ z t v, (z, t, v) ∈ tsupport au →
          A⁻¹ ≤ |LinearMap.det (fderiv ℝ (fun z' ↦ Γ z' t v) z :
            (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))|) →
        (∀ z t v, (z, t, v) ∈ tsupport au → A⁻¹ ≤ ‖deriv (fun t' ↦ Γ z t' v) t‖) →
        (∃ U : Set ((Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)),
          IsOpen U ∧ tsupport au ⊆ U ∧
          ∀ z t v, (z, t, v) ∈ U →
            Γ z t v 1 = φ (Γ z t v 0) (pairVec z v) ∧ τ (Γ z t v 0) z v = t) →
        (∀ k ≤ m, ∀ z t v, (z, t, v) ∈ tsupport au →
          ‖iteratedFDeriv ℝ k φu (Γ z t v 0, pairVec z v)‖ ≤ A) →
        (∀ k ≤ m, ∀ z t v, (z, t, v) ∈ tsupport au →
          ‖iteratedFDeriv ℝ k τu (Γ z t v 0, z, v)‖ ≤ A) →
        (∀ z t v, (z, t, v) ∈ tsupport au →
          A⁻¹ ≤ |deriv (fun t' ↦ Γ z t' v 0) t|) →
        (∀ z t v, (z, t, v) ∈ tsupport au →
          A⁻¹ ≤ |graphJetWronskian φ (Γ z t v 0) (pairVec z v)|) →
        ∀ (H : SchwartzMap (Fin 2 → ℝ) ℂ),
          tsupport (𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ H x.ofLp)) ⊆
            {ξ : EuclideanSpace ℝ (Fin 2) | c_ann * N ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_ann * N} →
          (∫⁻ z : Fin 2 → ℝ, ∫⁻ v : Fin 2 → ℝ,
            ‖curveAverageOp Γ a v H z‖ₑ ^ p ∂volume ∂volume) ^ (1 / p) ≤
            ENNReal.ofReal (C_p * A ^ K * N ^ (-3 / p + ε)) *
              eLpNorm H (ENNReal.ofReal p) volume

/-- Definitional unfolding of `HarmonicAnalysis.ChenGuoYangJointSmoothingHypothesis`. -/
theorem ChenGuoYangJointSmoothingHypothesis_def :
    ChenGuoYangJointSmoothingHypothesis =
      (∀ (p ε R_box c_ann C_ann : ℝ),
        12 < p → 0 < ε → 0 < R_box → 0 < c_ann → c_ann < C_ann →
        ∃ (m : ℕ) (C_p : ℝ) (K : ℕ), 0 < C_p ∧
          ∀ (A N : ℝ), 2 ≤ A → 1 ≤ N →
          ∀ (Γ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
            (a : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → ℂ)
            (φ : ℝ → (Fin 4 → ℝ) → ℝ)
            (τ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ),
            let Γu : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q ↦ Γ q.1 q.2.1 q.2.2
            let au : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) → ℂ := fun q ↦ a q.1 q.2.1 q.2.2
            let φu : ℝ × (Fin 4 → ℝ) → ℝ := fun q ↦ φ q.1 q.2
            let τu : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ τ q.1 q.2.1 q.2.2
            ContDiff ℝ ∞ Γu →
            ContDiff ℝ ∞ au →
            ContDiff ℝ ∞ φu →
            ContDiff ℝ ∞ τu →
            tsupport au ⊆ closedBall 0 R_box →
            (∀ k ≤ m, ∀ q ∈ closedBall (0 : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) R_box,
              ‖iteratedFDeriv ℝ k Γu q‖ ≤ A) →
            (∀ k ≤ m, ∀ q, ‖iteratedFDeriv ℝ k au q‖ ≤ A) →
            (∀ z t v, (z, t, v) ∈ tsupport au →
              A⁻¹ ≤ |LinearMap.det (fderiv ℝ (fun z' ↦ Γ z' t v) z :
                (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))|) →
            (∀ z t v, (z, t, v) ∈ tsupport au → A⁻¹ ≤ ‖deriv (fun t' ↦ Γ z t' v) t‖) →
            (∃ U : Set ((Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)),
              IsOpen U ∧ tsupport au ⊆ U ∧
              ∀ z t v, (z, t, v) ∈ U →
                Γ z t v 1 = φ (Γ z t v 0) (pairVec z v) ∧ τ (Γ z t v 0) z v = t) →
            (∀ k ≤ m, ∀ z t v, (z, t, v) ∈ tsupport au →
              ‖iteratedFDeriv ℝ k φu (Γ z t v 0, pairVec z v)‖ ≤ A) →
            (∀ k ≤ m, ∀ z t v, (z, t, v) ∈ tsupport au →
              ‖iteratedFDeriv ℝ k τu (Γ z t v 0, z, v)‖ ≤ A) →
            (∀ z t v, (z, t, v) ∈ tsupport au →
              A⁻¹ ≤ |deriv (fun t' ↦ Γ z t' v 0) t|) →
            (∀ z t v, (z, t, v) ∈ tsupport au →
              A⁻¹ ≤ |graphJetWronskian φ (Γ z t v 0) (pairVec z v)|) →
            ∀ (H : SchwartzMap (Fin 2 → ℝ) ℂ),
              tsupport (𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ H x.ofLp)) ⊆
                {ξ : EuclideanSpace ℝ (Fin 2) | c_ann * N ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_ann * N} →
              (∫⁻ z : Fin 2 → ℝ, ∫⁻ v : Fin 2 → ℝ,
                ‖curveAverageOp Γ a v H z‖ₑ ^ p ∂volume ∂volume) ^ (1 / p) ≤
                ENNReal.ofReal (C_p * A ^ K * N ^ (-3 / p + ε)) *
                  eLpNorm H (ENNReal.ofReal p) volume) :=
  rfl

/-- Logical equivalence unfolding `HarmonicAnalysis.ChenGuoYangJointSmoothingHypothesis`. -/
theorem ChenGuoYangJointSmoothingHypothesis_iff :
    ChenGuoYangJointSmoothingHypothesis ↔
      (∀ (p ε R_box c_ann C_ann : ℝ),
        12 < p → 0 < ε → 0 < R_box → 0 < c_ann → c_ann < C_ann →
        ∃ (m : ℕ) (C_p : ℝ) (K : ℕ), 0 < C_p ∧
          ∀ (A N : ℝ), 2 ≤ A → 1 ≤ N →
          ∀ (Γ : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ))
            (a : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) → ℂ)
            (φ : ℝ → (Fin 4 → ℝ) → ℝ)
            (τ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ),
            let Γu : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun q ↦ Γ q.1 q.2.1 q.2.2
            let au : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) → ℂ := fun q ↦ a q.1 q.2.1 q.2.2
            let φu : ℝ × (Fin 4 → ℝ) → ℝ := fun q ↦ φ q.1 q.2
            let τu : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun q ↦ τ q.1 q.2.1 q.2.2
            ContDiff ℝ ∞ Γu →
            ContDiff ℝ ∞ au →
            ContDiff ℝ ∞ φu →
            ContDiff ℝ ∞ τu →
            tsupport au ⊆ closedBall 0 R_box →
            (∀ k ≤ m, ∀ q ∈ closedBall (0 : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) R_box,
              ‖iteratedFDeriv ℝ k Γu q‖ ≤ A) →
            (∀ k ≤ m, ∀ q, ‖iteratedFDeriv ℝ k au q‖ ≤ A) →
            (∀ z t v, (z, t, v) ∈ tsupport au →
              A⁻¹ ≤ |LinearMap.det (fderiv ℝ (fun z' ↦ Γ z' t v) z :
                (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))|) →
            (∀ z t v, (z, t, v) ∈ tsupport au → A⁻¹ ≤ ‖deriv (fun t' ↦ Γ z t' v) t‖) →
            (∃ U : Set ((Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)),
              IsOpen U ∧ tsupport au ⊆ U ∧
              ∀ z t v, (z, t, v) ∈ U →
                Γ z t v 1 = φ (Γ z t v 0) (pairVec z v) ∧ τ (Γ z t v 0) z v = t) →
            (∀ k ≤ m, ∀ z t v, (z, t, v) ∈ tsupport au →
              ‖iteratedFDeriv ℝ k φu (Γ z t v 0, pairVec z v)‖ ≤ A) →
            (∀ k ≤ m, ∀ z t v, (z, t, v) ∈ tsupport au →
              ‖iteratedFDeriv ℝ k τu (Γ z t v 0, z, v)‖ ≤ A) →
            (∀ z t v, (z, t, v) ∈ tsupport au →
              A⁻¹ ≤ |deriv (fun t' ↦ Γ z t' v 0) t|) →
            (∀ z t v, (z, t, v) ∈ tsupport au →
              A⁻¹ ≤ |graphJetWronskian φ (Γ z t v 0) (pairVec z v)|) →
            ∀ (H : SchwartzMap (Fin 2 → ℝ) ℂ),
              tsupport (𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ H x.ofLp)) ⊆
                {ξ : EuclideanSpace ℝ (Fin 2) | c_ann * N ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ C_ann * N} →
              (∫⁻ z : Fin 2 → ℝ, ∫⁻ v : Fin 2 → ℝ,
                ‖curveAverageOp Γ a v H z‖ₑ ^ p ∂volume ∂volume) ^ (1 / p) ≤
                ENNReal.ofReal (C_p * A ^ K * N ^ (-3 / p + ε)) *
                  eLpNorm H (ENNReal.ofReal p) volume) :=
  Iff.rfl

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `HarmonicAnalysis.graphJetWronskian`: the canonical polynomial
graph $\varphi(u; p) = \sum_{k=0}^3 p_k \frac{u^k}{k!}$ has `graphJetWronskian φ 0 p = 1 ≠ 0`
for every $p \in \mathbb{R}^4$, while any $p$-independent graph $\varphi(u; p) = g(u)$ has
vanishing `graphJetWronskian`. -/
theorem graphJetWronskian_poly_witness (p : Fin 4 → ℝ) (g : ℝ → ℝ) (u : ℝ) :
    graphJetWronskian (fun t q ↦ q 0 + q 1 * t + q 2 * t ^ 2 / 2 + q 3 * t ^ 3 / 6) 0 p = 1 ∧
      graphJetWronskian (fun t _ ↦ g t) u p = 0 := by
  refine ⟨?_, ?_⟩
  · let p₀ := p
    let pr : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
    have hlin : ∀ t : ℝ, ∀ k : Fin 4,
        fderiv ℝ (fun q : Fin 4 → ℝ ↦ q 0 + q 1 * t + q 2 * t ^ 2 / 2 + q 3 * t ^ 3 / 6) p₀
          (Pi.single k 1) = t ^ k.val / (k.val.factorial : ℝ) := by
      intro t k
      let L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
        pr 0 + t • pr 1 + (t ^ 2 / 2) • pr 2 + (t ^ 3 / 6) • pr 3
      have hfd : HasFDerivAt
          (fun q : Fin 4 → ℝ ↦ q 0 + q 1 * t + q 2 * t ^ 2 / 2 + q 3 * t ^ 3 / 6) L p₀ := by
        have h0 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ q 0) (pr 0) p₀ := (pr 0).hasFDerivAt
        have h1 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ q 1 * t) (t • pr 1) p₀ :=
          ((pr 1).hasFDerivAt.const_mul t).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun q ↦ by simp [pr, mul_comm])
        have h2 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ q 2 * t ^ 2 / 2) ((t ^ 2 / 2) • pr 2) p₀ :=
          ((pr 2).hasFDerivAt.const_mul (t ^ 2 / 2)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun q ↦ by simp [pr]; ring)
        have h3 : HasFDerivAt (fun q : Fin 4 → ℝ ↦ q 3 * t ^ 3 / 6) ((t ^ 3 / 6) • pr 3) p₀ :=
          ((pr 3).hasFDerivAt.const_mul (t ^ 3 / 6)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun q ↦ by simp [pr]; ring)
        exact ((h0.add h1).add h2).add h3
      rw [hfd.fderiv]
      fin_cases k <;> simp [L, pr, Nat.factorial]
    have hmat :
        (Matrix.of fun j k : Fin 4 ↦ iteratedDeriv j.val
          (fun t ↦ fderiv ℝ
            (fun q : Fin 4 → ℝ ↦ q 0 + q 1 * t + q 2 * t ^ 2 / 2 + q 3 * t ^ 3 / 6) p₀
            (Pi.single k 1)) 0) = 1 := by
      ext j k
      have hfn : (fun t ↦ fderiv ℝ
          (fun q : Fin 4 → ℝ ↦ q 0 + q 1 * t + q 2 * t ^ 2 / 2 + q 3 * t ^ 3 / 6) p₀
          (Pi.single k 1)) = fun t ↦ (k.val.factorial : ℝ)⁻¹ * t ^ k.val := by
        ext t
        rw [hlin t k, div_eq_inv_mul]
      rw [Matrix.of_apply, hfn, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases hjk : j = k
      · subst hjk
        have hfac : (j.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp [hfac]
      · have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        simp [hne, hjk]
    rw [graphJetWronskian_apply, hmat, Matrix.det_one]
  · have hzero : ∀ t : ℝ, ∀ k : Fin 4,
        fderiv ℝ (fun _ : Fin 4 → ℝ ↦ g t) p (Pi.single k 1) = 0 := by
      intro t k
      simp
    have hmat :
        (Matrix.of fun j k : Fin 4 ↦
          iteratedDeriv j.val (fun t ↦ fderiv ℝ (fun _ : Fin 4 → ℝ ↦ g t) p (Pi.single k 1)) u) =
          0 := by
      ext j k
      simp
    rw [graphJetWronskian_apply, hmat, Matrix.det_zero]

end HarmonicAnalysis

namespace AnalyticOnNhd

/-- Non-vacuity witness for `AnalyticOnNhd.wronskian_not_identically_zero_of_linearIndependent`
over `ℝ`: the analytic pair `(1, id)` on `Set.univ : Set ℝ` is `ℝ`-linearly independent and has
Wronskian `1 ≠ 0` at `x = 0`. -/
theorem wronskian_witness_real :
    ∃ x ∈ (Set.univ : Set ℝ),
      Matrix.det (Matrix.of fun i j : Fin 2 ↦
        iteratedDeriv i.val (![fun _ : ℝ ↦ (1 : ℝ), id] j) x) ≠ 0 := by
  refine wronskian_not_identically_zero_of_linearIndependent isOpen_univ isPreconnected_univ
    ⟨0, Set.mem_univ 0⟩ ?_ ?_
  · intro j
    fin_cases j
    · exact analyticOnNhd_const
    · exact analyticOnNhd_id
  · intro c hc
    have h0 := hc 0 (Set.mem_univ 0)
    have h1 := hc 1 (Set.mem_univ 1)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, mul_one,
      mul_zero, add_zero] at h0 h1
    ext j
    fin_cases j
    · exact h0
    · simpa [h0] using h1

/-- Non-vacuity witness for `AnalyticOnNhd.wronskian_not_identically_zero_of_linearIndependent`
over `ℂ`: the analytic pair `(1, id)` on `Set.univ : Set ℂ` is `ℂ`-linearly independent and has
nonvanishing Wronskian on `Set.univ`. -/
theorem wronskian_witness_complex :
    ∃ x ∈ (Set.univ : Set ℂ),
      Matrix.det (Matrix.of fun i j : Fin 2 ↦
        iteratedDeriv i.val (![fun _ : ℂ ↦ (1 : ℂ), id] j) x) ≠ 0 := by
  refine wronskian_not_identically_zero_of_linearIndependent isOpen_univ isPreconnected_univ
    ⟨0, Set.mem_univ 0⟩ ?_ ?_
  · intro j
    fin_cases j
    · exact analyticOnNhd_const
    · exact analyticOnNhd_id
  · intro c hc
    have h0 := hc 0 (Set.mem_univ 0)
    have h1 := hc 1 (Set.mem_univ 1)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id_eq, mul_one,
      mul_zero, add_zero] at h0 h1
    ext j
    fin_cases j
    · exact h0
    · simpa [h0] using h1

end AnalyticOnNhd
