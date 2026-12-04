/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Maximum Principle in a Strip

This module establishes, under standard Lean axioms, the classical elliptic maximum principle on
arbitrary open subsets of infinite Euclidean strips `ℝ^m × (0, d)` together with its sharpness
eigenfunction witness:

1. **Maximum principle in a strip**: for an open subset `A ⊆ ℝ^m × (0, d)` and a function
   `w ∈ C²(A) ∩ C⁰(closure A)` bounded from below satisfying `-Δ w ≥ c * w` in `A` and `w ≥ 0`
   on `frontier A`, if `c x ≤ k` wherever `w x < 0` and `k * d ^ 2 < π ^ 2`, then `w ≥ 0` on `A`.
2. **Supremum formulation**: replacing `k` by `sSup (c '' {x ∈ A | w x < 0})`.
3. **Sharpness at the first Dirichlet eigenvalue**: `w x = -Real.sin (π * x (Fin.last m) / d)` on
   the full strip `ℝ^m × (0, d)` satisfies `-Δ w = (π / d) ^ 2 * w`, `w = 0` on `frontier A`,
   and `w ≥ -1`, attaining `k * d ^ 2 = π ^ 2` while taking the value `-1 < 0`.

## Main results

* `PaperLib.PDE.nonneg_of_strip_maximum_principle`,
  `PaperLib.PDE.nonneg_of_strip_maximum_principle_sSup`:
  maximum principle in a strip `ℝ^m × (0, d)` under `k * d ^ 2 < π ^ 2`.
* `PaperLib.PDE.strip_maximum_principle_sharp_counterexample`:
  sharpness counterexample at `k * d ^ 2 = π ^ 2`.

## References

* Murray H. Protter and Hans F. Weinberger, *Maximum Principles in Differential Equations*,
  Springer, New York, 1984 (doi:10.1007/978-1-4612-5282-5).
* Patrizia Pucci and James Serrin, *The Maximum Principle*, Birkhäuser, Basel, 2007
  (doi:10.1007/978-3-7643-8145-5).
* L. E. Fraenkel, *An Introduction to Maximum Principles and Symmetry in Elliptic Problems*,
  Cambridge University Press, 2000 (doi:10.1017/cbo9780511569203).
* H. Berestycki, L. A. Caffarelli, and L. Nirenberg, *Inequalities for second-order elliptic
  equations with applications to unbounded domains I*, Duke Math. J. **81** (1996), 467–494
  (doi:10.1215/s0012-7094-96-08117-x).
* Eberhard Hopf, *A remark on linear elliptic differential equations of second order*, Proc. Amer.
  Math. Soc. **3** (1952), 791–793 (doi:10.1090/s0002-9939-1952-0050126-x).
* Patrizia Pucci and James Serrin, *A note on the strong maximum principle for elliptic
  differential inequalities*, J. Math. Pures Appl. **79** (2000), 57–71
  (doi:10.1016/s0021-7824(99)00146-4).
-/

public section

noncomputable section

open Filter Gradient InnerProductSpace Laplacian Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace PaperLib.PDE

/-! ### 1. Second directional derivatives and maximum principle in a strip -/

section StripMaximumPrinciple

private lemma iteratedFDeriv_two_diag_eq_deriv_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : E → ℝ} (hh : ContDiff ℝ 2 h) (x v : E) :
    iteratedFDeriv ℝ 2 h x ![v, v] = deriv (deriv (fun t : ℝ ↦ h (x + t • v))) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have h1 : deriv (fun s : ℝ ↦ h (x + s • v)) = fun s ↦ fderiv ℝ h (x + s • v) v := by
    funext s
    have hhd : DifferentiableAt ℝ h (x + s • v) :=
      (hh.differentiable (by norm_num)).differentiableAt
    exact (hhd.hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ h) x :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hfd0 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hfd.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ h (x + s • v)) (fderiv ℝ (fderiv ℝ h) x v) 0 :=
    hfd0.comp_hasDerivAt 0 (hline 0)
  have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ h (x + s • v) v)
      (fderiv ℝ (fderiv ℝ h) x v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h2
  rw [iteratedFDeriv_two_apply, h1, h3.deriv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma laplacian_sep_prod {n : ℕ} (f : Fin n → ℝ → ℝ)
    (hf : ∀ j : Fin n, ContDiff ℝ 2 (f j)) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∏ j : Fin n, f j (y j)) x =
      ∑ k : Fin n, (∏ j ∈ Finset.univ.erase k, f j (x j)) * deriv (deriv (f k)) (x k) := by
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∏ j : Fin n, f j (y j)
  have hh : ContDiff ℝ 2 h := contDiff_prod fun j _ ↦
    (hf j).comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).contDiff
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis h b) x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedFDeriv_two_diag_eq_deriv_deriv hh x (b k)]
  have hfun : (fun t : ℝ ↦ h (x + t • b k)) =
      fun t ↦ (∏ j ∈ Finset.univ.erase k, f j (x j)) * f k (x k + t) := by
    funext t
    dsimp only [h]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j ((x + t • b k) j)) (Finset.mem_univ k),
      mul_comm]
    have hk : (x + t • b k) k = x k + t := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [hk]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    have hj_eq : (x + t • b k) j = x j := by
      simp [b, EuclideanSpace.basisFun_apply, hne]
    rw [hj_eq]
  rw [hfun]
  have hd1 : deriv (fun t : ℝ ↦ (∏ j ∈ Finset.univ.erase k, f j (x j)) * f k (x k + t)) =
      fun t ↦ (∏ j ∈ Finset.univ.erase k, f j (x j)) * deriv (f k) (x k + t) := by
    funext t
    have hfk : HasDerivAt (f k) (deriv (f k) (x k + t)) (x k + t) :=
      ((hf k).differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hadd : HasDerivAt (fun s : ℝ ↦ x k + s) 1 t := by
      simpa using (hasDerivAt_id' t).const_add (x k)
    have hcomp := hfk.comp t hadd
    rw [mul_one] at hcomp
    exact (hcomp.const_mul _).deriv
  rw [hd1]
  have hf' : DifferentiableAt ℝ (deriv (f k)) (x k + 0) :=
    (((hf k).deriv' (n := 1)).differentiable one_ne_zero).differentiableAt
  have hadd0 : HasDerivAt (fun s : ℝ ↦ x k + s) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (x k)
  have hcomp2 := (hf'.hasDerivAt.comp 0 hadd0).const_mul (∏ j ∈ Finset.univ.erase k, f j (x j))
  simpa only [Function.comp_def, mul_one, add_zero] using hcomp2.deriv

private lemma deriv_deriv_cos_affine (μ c t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.cos (μ * (s - c)))) t = -(μ ^ 2) * Real.cos (μ * (t - c)) := by
  have hd1 : deriv (fun s : ℝ ↦ Real.cos (μ * (s - c))) =
      fun s ↦ -μ * Real.sin (μ * (s - c)) := by
    funext s
    have ha : HasDerivAt (fun r : ℝ ↦ μ * (r - c)) μ s := by
      simpa using ((hasDerivAt_id' s).sub_const c).const_mul μ
    simpa [mul_comm, mul_left_comm, mul_assoc] using (ha.cos).deriv
  rw [hd1]
  have ha : HasDerivAt (fun r : ℝ ↦ μ * (r - c)) μ t := by
    simpa using ((hasDerivAt_id' t).sub_const c).const_mul μ
  have h2 := (ha.sin).const_mul (-μ)
  rw [h2.deriv]
  ring

private lemma deriv_deriv_cosh_mul (ε t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.cosh (ε * s))) t = ε ^ 2 * Real.cosh (ε * t) := by
  have hd1 : deriv (fun s : ℝ ↦ Real.cosh (ε * s)) = fun s ↦ ε * Real.sinh (ε * s) := by
    funext s
    have ha : HasDerivAt (fun r : ℝ ↦ ε * r) ε s := by
      simpa using (hasDerivAt_id' s).const_mul ε
    simpa only [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_cosh (ε * s)).comp s ha).deriv
  rw [hd1]
  have ha : HasDerivAt (fun r : ℝ ↦ ε * r) ε t := by
    simpa using (hasDerivAt_id' t).const_mul ε
  have h2 := ((Real.hasDerivAt_sinh (ε * t)).comp t ha).const_mul ε
  have heq : (fun s : ℝ ↦ ε * Real.sinh (ε * s)) = fun y ↦ ε * (Real.sinh ∘ (fun r ↦ ε * r)) y :=
    rfl
  rw [heq, h2.deriv]
  ring

private lemma abs_half_le_cosh (t : ℝ) : |t| / 2 ≤ Real.cosh t := by
  have h1 : |t| + 1 ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
  have h2 : 0 ≤ Real.exp (-|t|) := (Real.exp_pos _).le
  rw [← Real.cosh_abs, Real.cosh_eq]
  linarith

private lemma norm_le_sum_abs_coords {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ j : Fin n, |x j| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ j : Fin n, |x j|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ |x j| := fun _ _ ↦ abs_nonneg _
    have hsum := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j ↦ |x j|) hnonneg
    simpa only [Real.norm_eq_abs, sq_abs] using hsum
  have hnn : 0 ≤ ∑ j : Fin n, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg x]

private lemma le_of_continuousOn_closure {E : Type*} [TopologicalSpace E] {A : Set E}
    {w : E → ℝ} {B : ℝ} (hw_cont : ContinuousOn w (closure A))
    (hB : ∀ x ∈ A, B ≤ w x) : ∀ x ∈ closure A, B ≤ w x := by
  intro x hx
  have hne : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht : Tendsto w (𝓝[A] x) (𝓝 (w x)) :=
    (hw_cont x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hB)

private lemma mem_Icc_last_of_mem_closure {m : ℕ} {d : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hA_strip : ∀ x ∈ A, 0 < x (Fin.last m) ∧ x (Fin.last m) < d)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure A) :
    0 ≤ x (Fin.last m) ∧ x (Fin.last m) ≤ d := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin (m + 1)) |
      y (Fin.last m) ∈ Set.Icc (0 : ℝ) d} :=
    isClosed_Icc.preimage (EuclideanSpace.proj (Fin.last m)).continuous
  have hsub : A ⊆ {y : EuclideanSpace ℝ (Fin (m + 1)) |
      y (Fin.last m) ∈ Set.Icc (0 : ℝ) d} := fun y hy ↦
    ⟨(hA_strip y hy).1.le, (hA_strip y hy).2.le⟩
  exact closure_minimal hsub hclosed hx

/-- **Maximum principle in a strip** (`\label{thm:pde-smp-strip-maximum-principle}`).
Let $A \subseteq \mathbb{R}^m \times (0, d)$ be an open subset of a strip of width $d > 0$, and let
$w \in C^2(A) \cap C^0(\overline{A})$ be bounded from below with $w \ge 0$ on $\partial A$ and
$-\Delta w \ge c(x) w$ on $A$. If $c(x) \le k$ at every point $x \in A$ where $w(x) < 0$ and
$k d^2 < \pi^2$, then $w \ge 0$ throughout $A$. -/
theorem nonneg_of_strip_maximum_principle {m : ℕ} {d k : ℝ} (hd : 0 < d)
    {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hA_open : IsOpen A)
    (hA_strip : ∀ x ∈ A, 0 < x (Fin.last m) ∧ x (Fin.last m) < d)
    {w c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw_cd : ContDiffOn ℝ 2 w A)
    (hw_cont : ContinuousOn w (closure A))
    (hw_fr : ∀ x ∈ frontier A, 0 ≤ w x)
    (hw_bdd : ∃ B : ℝ, ∀ x ∈ A, B ≤ w x)
    (h_pde : ∀ x ∈ A, c x * w x ≤ -Δ w x)
    (hc_le : ∀ x ∈ A, w x < 0 → c x ≤ k)
    (hk : k * d ^ 2 < Real.pi ^ 2) :
    ∀ x ∈ A, 0 ≤ w x := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x₁, hx₁A, hwx₁⟩ := hneg
  -- Step 1: Choose strictly positive parameters `k' > max k 0`, `μ ∈ (0, π / d)`, and `ε > 0`
  -- satisfying `k' < μ ^ 2 - m * ε ^ 2`.
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hmax_lt : max k 0 < Real.pi ^ 2 / d ^ 2 := by
    rw [lt_div_iff₀ hd2_pos, max_mul_of_nonneg _ _ hd2_pos.le, zero_mul]
    exact max_lt hk hpi2_pos
  let k' : ℝ := (max k 0 + Real.pi ^ 2 / d ^ 2) / 2
  have hk'_gt_k : k < k' := by
    have : k ≤ max k 0 := le_max_left _ _
    dsimp only [k']; linarith
  have hk'_lt : k' < Real.pi ^ 2 / d ^ 2 := by dsimp only [k']; linarith
  let μ : ℝ := Real.sqrt ((k' + Real.pi ^ 2 / d ^ 2) / 2)
  have hμ_sq : μ ^ 2 = (k' + Real.pi ^ 2 / d ^ 2) / 2 :=
    Real.sq_sqrt (by positivity)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have hk'_lt_μ2 : k' < μ ^ 2 := by linarith
  have hμ_lt : μ < Real.pi / d := by
    have hsq_lt : μ ^ 2 < (Real.pi / d) ^ 2 := by rw [div_pow]; linarith
    nlinarith [div_pos Real.pi_pos hd]
  let ε : ℝ := Real.sqrt ((μ ^ 2 - k') / (2 * (m + 1 : ℝ)))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
  have hε_sq : ε ^ 2 = (μ ^ 2 - k') / (2 * (m + 1 : ℝ)) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hmeps_lt : (m : ℝ) * ε ^ 2 < μ ^ 2 - k' := by
    have hm1 : (m : ℝ) < 2 * (m + 1 : ℝ) := by linarith
    have hmul : (m : ℝ) * ε ^ 2 = (m : ℝ) / (2 * (m + 1 : ℝ)) * (μ ^ 2 - k') := by
      rw [hε_sq]; ring
    rw [hmul]
    have hfrac : (m : ℝ) / (2 * (m + 1 : ℝ)) < 1 := (div_lt_one (by positivity)).mpr hm1
    nlinarith
  -- Step 2: Separable positive coercive barrier `h(x) = cos(μ (x_{m+1} - d/2)) * ∏ i, cosh(ε x_i)`.
  let f : Fin (m + 1) → ℝ → ℝ :=
    Fin.lastCases (fun t ↦ Real.cos (μ * (t - d / 2))) (fun _ t ↦ Real.cosh (ε * t))
  let h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ ∏ j : Fin (m + 1), f j (x j)
  have hf_cd : ∀ j : Fin (m + 1), ContDiff ℝ 2 (f j) := by
    refine Fin.lastCases ?_ fun i ↦ ?_
    · simp only [f, Fin.lastCases_last]
      exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    · simp only [f, Fin.lastCases_castSucc]
      exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  have hh_cd : ContDiff ℝ 2 h :=
    contDiff_prod fun j _ ↦
      (hf_cd j).comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (m + 1)) j).contDiff
  have hh_eq : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      h x = Real.cos (μ * (x (Fin.last m) - d / 2)) *
        ∏ i : Fin m, Real.cosh (ε * x i.castSucc) := fun x ↦ by
    dsimp only [h]
    rw [Fin.prod_univ_castSucc, mul_comm]
    simp [f]
  have hΔh : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), Δ h x = ((m : ℝ) * ε ^ 2 - μ ^ 2) * h x := by
    intro x
    rw [laplacian_sep_prod f hf_cd x, Fin.sum_univ_castSucc]
    have hlast : (∏ j ∈ Finset.univ.erase (Fin.last m), f j (x j)) *
        deriv (deriv (f (Fin.last m))) (x (Fin.last m)) = -(μ ^ 2) * h x := by
      have hdd : deriv (deriv (f (Fin.last m))) (x (Fin.last m)) =
          -(μ ^ 2) * f (Fin.last m) (x (Fin.last m)) := by
        simpa [f] using deriv_deriv_cos_affine μ (d / 2) (x (Fin.last m))
      rw [hdd, ← mul_assoc, mul_comm _ (-(μ ^ 2)), mul_assoc,
        Finset.prod_erase_mul Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ _)]
    have hcast : ∀ i : Fin m, (∏ j ∈ Finset.univ.erase i.castSucc, f j (x j)) *
        deriv (deriv (f i.castSucc)) (x i.castSucc) = ε ^ 2 * h x := fun i ↦ by
      have hdd : deriv (deriv (f i.castSucc)) (x i.castSucc) =
          ε ^ 2 * f i.castSucc (x i.castSucc) := by
        simpa [f] using deriv_deriv_cosh_mul ε (x i.castSucc)
      rw [hdd, ← mul_assoc, mul_comm _ (ε ^ 2), mul_assoc,
        Finset.prod_erase_mul Finset.univ (fun j ↦ f j (x j)) (Finset.mem_univ _)]
    rw [hlast, Finset.sum_congr rfl fun i _ ↦ hcast i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Step 3: Closure of `A` lies in `0 ≤ x_{m+1} ≤ d`, where `h ≥ cos(μ d / 2) > 0`.
  have hcl_strip : ∀ x ∈ closure A, 0 ≤ x (Fin.last m) ∧ x (Fin.last m) ≤ d := fun _ hx ↦
    mem_Icc_last_of_mem_closure hA_strip hx
  let h₀ : ℝ := Real.cos (μ * (d / 2))
  have hμd_lt : μ * (d / 2) < Real.pi / 2 := by
    have := mul_lt_mul_of_pos_right hμ_lt (half_pos hd)
    have hpi : Real.pi / d * (d / 2) = Real.pi / 2 := by field_simp
    linarith
  have hh₀_pos : 0 < h₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hμ_pos (half_pos hd)], hμd_lt⟩
  have hcos_lower : ∀ x ∈ closure A, h₀ ≤ Real.cos (μ * (x (Fin.last m) - d / 2)) := by
    intro x hx
    have habs : |μ * (x (Fin.last m) - d / 2)| ≤ μ * (d / 2) := by
      have h1 : |x (Fin.last m) - d / 2| ≤ d / 2 :=
        abs_le.mpr ⟨by linarith [(hcl_strip x hx).1], by linarith [(hcl_strip x hx).2]⟩
      rw [abs_mul, abs_of_pos hμ_pos]
      exact mul_le_mul_of_nonneg_left h1 hμ_pos.le
    rw [← Real.cos_abs (μ * (x (Fin.last m) - d / 2))]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (hμd_lt.le.trans (by linarith [Real.pi_pos]))⟩
      ⟨(mul_pos hμ_pos (half_pos hd)).le, hμd_lt.le.trans (by linarith [Real.pi_pos])⟩ habs
  have hh_lower : ∀ x ∈ closure A, h₀ ≤ h x := fun x hx ↦ by
    rw [hh_eq]
    have hprod : 1 ≤ ∏ i : Fin m, Real.cosh (ε * x i.castSucc) :=
      Finset.one_le_prod₀ fun i _ ↦ Real.one_le_cosh _
    exact (hcos_lower x hx).trans
      (le_mul_of_one_le_right (hh₀_pos.le.trans (hcos_lower x hx)) hprod)
  -- Step 4: `q = -w / h` decays below `q x₁` at infinity and attains a maximum on `closure A`.
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ -w x / h x
  have hq_cont : ContinuousOn q (closure A) :=
    hw_cont.neg.div hh_cd.continuous.continuousOn fun x hx ↦ (hh₀_pos.trans_le (hh_lower x hx)).ne'
  have hqx₁_pos : 0 < q x₁ :=
    div_pos (neg_pos.mpr hwx₁) (hh₀_pos.trans_le (hh_lower x₁ (subset_closure hx₁A)))
  obtain ⟨B, hB⟩ := hw_bdd
  have hB_cl : ∀ x ∈ closure A, B ≤ w x := le_of_continuousOn_closure hw_cont hB
  let M₀ : ℝ := max (-B) 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnegw_le : ∀ x ∈ closure A, -w x ≤ M₀ := fun x hx ↦
    (neg_le_neg (hB_cl x hx)).trans (le_max_left _ _)
  let T : ℝ := 2 * M₀ / (h₀ * ε * q x₁) + 1
  let R : ℝ := max (‖x₁‖ + 1) (d + (m : ℝ) * T + 1)
  have hq_far : ∀ x ∈ closure A, R < ‖x‖ → q x < q x₁ := by
    intro x hx hRx
    have hnorm_le : ‖x‖ ≤ (∑ i : Fin m, |x i.castSucc|) + d := by
      have h1 := norm_le_sum_abs_coords x
      rw [Fin.sum_univ_castSucc] at h1
      have hlast : |x (Fin.last m)| ≤ d := by
        rw [abs_of_nonneg (hcl_strip x hx).1]; exact (hcl_strip x hx).2
      linarith
    have hsum_gt : (m : ℝ) * T < ∑ i : Fin m, |x i.castSucc| := by
      have : d + (m : ℝ) * T + 1 ≤ R := le_max_right _ _
      linarith
    have hex_i : ∃ i : Fin m, T < |x i.castSucc| := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : Fin m, |x i.castSucc| ≤ (m : ℝ) * T := by
        calc ∑ i : Fin m, |x i.castSucc| ≤ ∑ _i : Fin m, T :=
              Finset.sum_le_sum fun i _ ↦ hall i
          _ = (m : ℝ) * T := by simp
      linarith
    obtain ⟨i, hi⟩ := hex_i
    have hprod_ge : ε * T / 2 ≤ ∏ j : Fin m, Real.cosh (ε * x j.castSucc) := by
      have hsingle : Real.cosh (ε * x i.castSucc) ≤
          ∏ j : Fin m, Real.cosh (ε * x j.castSucc) := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin m ↦ Real.cosh (ε * x j.castSucc)) (Finset.mem_univ i)]
        exact le_mul_of_one_le_right (Real.cosh_pos _).le
          (Finset.one_le_prod₀ fun j _ ↦ Real.one_le_cosh _)
      have hcosh : ε * T / 2 ≤ Real.cosh (ε * x i.castSucc) := by
        have h1 := abs_half_le_cosh (ε * x i.castSucc)
        rw [abs_mul, abs_of_pos hε_pos] at h1
        nlinarith
      exact hcosh.trans hsingle
    have hcos_ge : h₀ ≤ Real.cos (μ * (x (Fin.last m) - d / 2)) := hcos_lower x hx
    have hh_big : h₀ * (ε * T / 2) ≤ h x := by
      rw [hh_eq]
      exact mul_le_mul hcos_ge hprod_ge (by positivity) (hh₀_pos.le.trans hcos_ge)
    have hh_pos : 0 < h x := (by positivity : 0 < h₀ * (ε * T / 2)).trans_le hh_big
    rw [show q x = -w x / h x from rfl, div_lt_iff₀ hh_pos]
    have hMT : M₀ < q x₁ * (h₀ * (ε * T / 2)) := by
      have hEq : q x₁ * (h₀ * (ε * (2 * M₀ / (h₀ * ε * q x₁)) / 2)) = M₀ := by
        field_simp [hh₀_pos.ne', hε_pos.ne', hqx₁_pos.ne']
      have hstrict : q x₁ * (h₀ * (ε * (2 * M₀ / (h₀ * ε * q x₁)) / 2)) <
          q x₁ * (h₀ * (ε * T / 2)) := by
        dsimp only [T]
        nlinarith [mul_pos hqx₁_pos (mul_pos hh₀_pos hε_pos)]
      linarith
    exact (hnegw_le x hx).trans_lt (hMT.trans_le (mul_le_mul_of_nonneg_left hh_big hqx₁_pos.le))
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) := closure A ∩ closedBall 0 R
  have hK_comp : IsCompact K :=
    (isCompact_closedBall 0 R).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) Set.inter_subset_right
  have hx₁K : x₁ ∈ K := ⟨subset_closure hx₁A, by
    rw [mem_closedBall, dist_zero_right]
    exact (by linarith : ‖x₁‖ ≤ ‖x₁‖ + 1).trans (le_max_left _ _)⟩
  obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
    hK_comp.exists_isMaxOn ⟨x₁, hx₁K⟩ (hq_cont.mono Set.inter_subset_left)
  have hqx₀_ge_x₁ : q x₁ ≤ q x₀ := isMaxOn_iff.mp hx₀_max x₁ hx₁K
  have hqx₀_pos : 0 < q x₀ := hqx₁_pos.trans_le hqx₀_ge_x₁
  have hx₀_gmax : ∀ x ∈ closure A, q x ≤ q x₀ := fun x hx ↦ by
    by_cases hR : ‖x‖ ≤ R
    · exact isMaxOn_iff.mp hx₀_max x ⟨hx, by simpa [mem_closedBall, dist_zero_right] using hR⟩
    · exact (hq_far x hx (lt_of_not_ge hR)).le.trans hqx₀_ge_x₁
  have hx₀A : x₀ ∈ A := by
    by_contra hx₀_not
    have hx₀_fr : x₀ ∈ frontier A := ⟨hx₀K.1, by rwa [hA_open.interior_eq]⟩
    have hq_nonpos : q x₀ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hw_fr x₀ hx₀_fr))
        (hh₀_pos.le.trans (hh_lower x₀ hx₀K.1))
    linarith
  have hhx₀_pos : 0 < h x₀ := hh₀_pos.trans_le (hh_lower x₀ hx₀K.1)
  have hwx₀_neg : w x₀ < 0 := by
    have hmul : 0 < q x₀ * h x₀ := mul_pos hqx₀_pos hhx₀_pos
    have hmul_eq : q x₀ * h x₀ = -w x₀ := div_mul_cancel₀ (-w x₀) hhx₀_pos.ne'
    linarith
  -- Step 5: Apply the local maximum test to `q` at `x₀ ∈ A` and Leibniz rule to `-w = q * h`.
  have hloc : IsLocalMax q x₀ :=
    Filter.eventually_of_mem (hA_open.mem_nhds hx₀A) fun y hy ↦ hx₀_gmax y (subset_closure hy)
  have hw_at : ContDiffAt ℝ 2 w x₀ := hw_cd.contDiffAt (hA_open.mem_nhds hx₀A)
  have hh_at : ContDiffAt ℝ 2 h x₀ := hh_cd.contDiffAt
  have hq_at : ContDiffAt ℝ 2 q x₀ := hw_at.neg.div hh_at hhx₀_pos.ne'
  have hfq : fderiv ℝ q x₀ = 0 := hloc.fderiv_eq_zero
  have hΔq : Δ q x₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hq_at hloc
  have hgrad_q : gradient q x₀ = 0 := by
    rw [gradient, hfq, map_zero]
  have hev : (fun y ↦ -w y) =ᶠ[𝓝 x₀] fun y ↦ q y * h y :=
    Filter.eventually_of_mem (hA_open.mem_nhds hx₀A) fun y hy ↦ by
      dsimp only [q]
      exact (div_mul_cancel₀ (-w y) (hh₀_pos.trans_le (hh_lower y (subset_closure hy))).ne').symm
  have hΔ_negw : -Δ w x₀ = q x₀ * Δ h x₀ + h x₀ * Δ q x₀ := by
    have h1 : Δ (fun y ↦ -w y) x₀ = Δ (fun y ↦ q y * h y) x₀ :=
      (laplacian_congr_nhds hev).eq_of_nhds
    have h2 : Δ (fun y ↦ -w y) x₀ = -Δ w x₀ := congrFun (laplacian_neg (f := w)) x₀
    rw [← h2, h1, hq_at.laplacian_fun_mul hh_at, hgrad_q, inner_zero_left, mul_zero, add_zero]
  have hΔh_lt : Δ h x₀ < -k' * h x₀ := by
    rw [hΔh x₀]
    exact mul_lt_mul_of_pos_right (by linarith) hhx₀_pos
  have hqh_eq : q x₀ * h x₀ = -w x₀ := div_mul_cancel₀ (-w x₀) hhx₀_pos.ne'
  have hupper : -Δ w x₀ < k' * w x₀ := by
    have h1 : q x₀ * Δ h x₀ < -k' * (q x₀ * h x₀) := by
      calc q x₀ * Δ h x₀ < q x₀ * (-k' * h x₀) := mul_lt_mul_of_pos_left hΔh_lt hqx₀_pos
        _ = -k' * (q x₀ * h x₀) := by ring
    have h2 : h x₀ * Δ q x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hhx₀_pos.le hΔq
    rw [hqh_eq] at h1
    linarith
  have hlower : k' * w x₀ < -Δ w x₀ := by
    have hcx₀ : c x₀ < k' := (hc_le x₀ hx₀A hwx₀_neg).trans_lt hk'_gt_k
    have hmul : k' * w x₀ < c x₀ * w x₀ := mul_lt_mul_of_neg_right hcx₀ hwx₀_neg
    exact hmul.trans_le (h_pde x₀ hx₀A)
  linarith

/-- **Maximum principle in a strip (supremum form)**
(`\label{cor:pde-smp-strip-maximum-principle-sup}`).
Let $A \subseteq \mathbb{R}^m \times (0, d)$ be open, $w \in C^2(A) \cap C^0(\overline{A})$ be
bounded from below with $w \ge 0$ on $\partial A$ and $-\Delta w \ge c(x) w$ on $A$. If
$c$ is bounded above on $\{x \in A \mid w(x) < 0\}$ and
$(\sup \{c(x) \mid x \in A, w(x) < 0\}) \, d^2 < \pi^2$, then $w \ge 0$ on $A$. -/
theorem nonneg_of_strip_maximum_principle_sSup {m : ℕ} {d : ℝ} (hd : 0 < d)
    {A : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hA_open : IsOpen A)
    (hA_strip : ∀ x ∈ A, 0 < x (Fin.last m) ∧ x (Fin.last m) < d)
    {w c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw_cd : ContDiffOn ℝ 2 w A)
    (hw_cont : ContinuousOn w (closure A))
    (hw_fr : ∀ x ∈ frontier A, 0 ≤ w x)
    (hw_bdd : ∃ B : ℝ, ∀ x ∈ A, B ≤ w x)
    (hc_bdd : BddAbove (c '' {x ∈ A | w x < 0}))
    (h_pde : ∀ x ∈ A, c x * w x ≤ -Δ w x)
    (hk : sSup (c '' {x ∈ A | w x < 0}) * d ^ 2 < Real.pi ^ 2) :
    ∀ x ∈ A, 0 ≤ w x :=
  nonneg_of_strip_maximum_principle hd hA_open hA_strip hw_cd hw_cont hw_fr hw_bdd h_pde
    (fun x hx hwx ↦ le_csSup hc_bdd ⟨x, ⟨hx, hwx⟩, rfl⟩) hk

end StripMaximumPrinciple

/-! ### 2. Sharpness witness at the first Dirichlet eigenvalue -/

section Witnesses

/-- **Sharpness of the strip maximum principle at $k d^2 = \pi^2$**
(`\label{prop:pde-smp-strip-sharpness}`).
On the strip $A = \{x \in \mathbb{R}^{m+1} \mid 0 < x_{m+1} < d\}$, the function
$w(x) = -\sin(\pi x_{m+1} / d)$ satisfies $-\Delta w = (\pi / d)^2 w$, $w = 0$ on $\partial A$,
and $-1 \le w$, attaining the critical value $k d^2 = \pi^2$ while taking the strictly negative
value $-1$ inside $A$. -/
theorem strip_maximum_principle_sharp_counterexample (m : ℕ) {d : ℝ} (hd : 0 < d) :
    let A : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {x | 0 < x (Fin.last m) ∧ x (Fin.last m) < d}
    let w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ -Real.sin (Real.pi * x (Fin.last m) / d)
    let c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun _ ↦ (Real.pi / d) ^ 2
    IsOpen A ∧
    (∀ x ∈ A, 0 < x (Fin.last m) ∧ x (Fin.last m) < d) ∧
    ContDiffOn ℝ 2 w A ∧
    ContinuousOn w (closure A) ∧
    (∀ x ∈ frontier A, 0 ≤ w x) ∧
    (∃ B : ℝ, ∀ x ∈ A, B ≤ w x) ∧
    (∀ x ∈ A, c x * w x = -Δ w x) ∧
    ((Real.pi / d) ^ 2 * d ^ 2 = Real.pi ^ 2) ∧
    ∃ x ∈ A, w x < 0 := by
  intro A w c
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last m)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (Fin.last m)).continuous continuous_const)
  let f : Fin (m + 1) → ℝ → ℝ :=
    Fin.lastCases (fun t ↦ -Real.sin (Real.pi * t / d)) (fun _ _ ↦ 1)
  have hf_cd : ∀ j : Fin (m + 1), ContDiff ℝ 2 (f j) := by
    refine Fin.lastCases ?_ fun _ ↦ ?_
    · simp only [f, Fin.lastCases_last]
      exact (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const d)).neg
    · simp only [f, Fin.lastCases_castSucc]
      exact contDiff_const
  have hw_eq : w = fun x ↦ ∏ j : Fin (m + 1), f j (x j) := by
    funext x
    rw [Fin.prod_univ_castSucc]
    simp [w, f]
  have hw_cd : ContDiff ℝ 2 w := by
    rw [hw_eq]
    exact contDiff_prod fun j _ ↦
      (hf_cd j).comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (m + 1)) j).contDiff
  have hΔw : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), Δ w x = -((Real.pi / d) ^ 2) * w x := by
    intro x
    rw [hw_eq, laplacian_sep_prod f hf_cd x, Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, (∏ j ∈ Finset.univ.erase i.castSucc, f j (x j)) *
        deriv (deriv (f i.castSucc)) (x i.castSucc) = 0 := fun i ↦ by
      have hf_eq : f i.castSucc = fun _ ↦ (1 : ℝ) := by simp [f]
      have h1 : deriv (f i.castSucc) = fun _ ↦ 0 := by
        rw [hf_eq]; funext t; exact deriv_const t (1 : ℝ)
      rw [h1, deriv_const, mul_zero]
    rw [Finset.sum_eq_zero fun i _ ↦ hcast i, zero_add]
    have hprod_erase : (∏ j ∈ Finset.univ.erase (Fin.last m), f j (x j)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : j ≠ Fin.last m := Finset.ne_of_mem_erase hj
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
      simp [f]
    rw [hprod_erase, one_mul]
    have hlast_eq : f (Fin.last m) = fun t : ℝ ↦ -Real.sin (Real.pi * t / d) := by simp [f]
    rw [hlast_eq]
    have hd1 : deriv (fun t : ℝ ↦ -Real.sin (Real.pi * t / d)) =
        fun t ↦ -(Real.pi / d) * Real.cos (Real.pi * t / d) := by
      funext t
      have ha : HasDerivAt (fun r : ℝ ↦ Real.pi * r / d) (Real.pi / d) t := by
        simpa using ((hasDerivAt_id' t).const_mul Real.pi).div_const d
      have h : HasDerivAt (fun r : ℝ ↦ -Real.sin (Real.pi * r / d))
          (-(Real.cos (Real.pi * t / d) * (Real.pi / d))) t := ha.sin.neg
      rw [h.deriv]; ring
    rw [hd1]
    have ha : HasDerivAt (fun r : ℝ ↦ Real.pi * r / d) (Real.pi / d) (x (Fin.last m)) := by
      simpa using ((hasDerivAt_id' (x (Fin.last m))).const_mul Real.pi).div_const d
    have h2 := ha.cos.const_mul (-(Real.pi / d))
    rw [h2.deriv, ← hw_eq]
    dsimp only [w]
    ring
  refine ⟨hA_open, fun _ hx ↦ hx, hw_cd.contDiffOn, hw_cd.continuous.continuousOn, ?_,
    ⟨-1, fun x _ ↦ by dsimp only [w]; linarith [Real.sin_le_one (Real.pi * x (Fin.last m) / d)]⟩,
    fun x _ ↦ by rw [hΔw x]; dsimp only [c]; ring, by field_simp, ?_⟩
  · intro x hx
    have hx_cl : 0 ≤ x (Fin.last m) ∧ x (Fin.last m) ≤ d :=
      mem_Icc_last_of_mem_closure (fun _ hy ↦ hy) hx.1
    have hx_not : ¬ (0 < x (Fin.last m) ∧ x (Fin.last m) < d) := by
      have := hx.2
      rwa [hA_open.interior_eq] at this
    rcases eq_or_lt_of_le hx_cl.1 with h0 | hpos
    · dsimp only [w]; rw [← h0, mul_zero, zero_div, Real.sin_zero, neg_zero]
    · have hd_eq : x (Fin.last m) = d :=
        le_antisymm hx_cl.2 (not_lt.mp fun hlt ↦ hx_not ⟨hpos, hlt⟩)
      dsimp only [w]; rw [hd_eq, mul_div_cancel_right₀ _ hd.ne', Real.sin_pi, neg_zero]
  · let x₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
      (d / 2) • EuclideanSpace.single (Fin.last m) (1 : ℝ)
    have hcoord : x₀ (Fin.last m) = d / 2 := by
      simp [x₀, EuclideanSpace.single]
    refine ⟨x₀, ?_, ?_⟩
    · change 0 < _ ∧ _ < d
      rw [hcoord]
      exact ⟨half_pos hd, half_lt_self hd⟩
    · dsimp only [w]
      rw [hcoord]
      have harg : Real.pi * (d / 2) / d = Real.pi / 2 := by field_simp
      rw [harg, Real.sin_pi_div_two]
      norm_num

end Witnesses

end PaperLib.PDE
