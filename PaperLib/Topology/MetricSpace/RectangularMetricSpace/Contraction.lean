module

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kannan and Auxiliary-Map Contractions on Branciari Rectangular Metric Spaces

This module develops fixed-point theory for auxiliary-map ($T$-Kannan) contractions and Kannan
contractions on complete Branciari rectangular metric spaces (Azam–Arshad and
Beiranvand–Moradi–Omid–Pazandeh theory), together with metric-space bridges, threshold sharpness at
$a = 1/2$, compact/finite and iterate corollaries, and separating non-Hausdorff and non-Kannan
witnesses:

1. **Geometric step decay, unconditional Cauchyness, and fixed-point limit lemma**:
   `PaperLib.RectangularMetric.step_map_le_of_aux_kannan`,
   `PaperLib.RectangularMetric.dist_map_iterate_le_pow`,
   `PaperLib.RectangularMetric.dist_map_iterate_succ_le`,
   `PaperLib.RectangularMetric.isCauchySeq_map_iterate` (establishing Cauchyness of transformed
   Picard orbits without triangle or rectangular inequalities), and
   `PaperLib.RectangularMetric.isFixedPt_of_convergesTo_map_iterate` (via the four-point
   quadrilateral inequality on distinct tail pairs).
2. **Auxiliary-map $T$-Kannan fixed-point theorem, Azam–Arshad theorem, metric bridges, and
   $a = 1/2$ sharpness**:
   `PaperLib.RectangularMetric.eq_of_isFixedPt_of_aux_kannan`,
   `PaperLib.RectangularMetric.existsUnique_fixedPt_of_aux_kannan`,
   `PaperLib.RectangularMetric.convergesTo_iterate_of_aux_kannan`, the complete dot-notation API on
   `PaperLib.RectangularMetric.IsKannanContraction` (`fixedPoint`, Picard convergence, and
   quantitative step error bounds), metric-space equivalence
   `PaperLib.RectangularMetric.isKannanContraction_dist_iff`, and the two-point involution
   counterexample at $a = 1/2$ on `(Bool, boolDist)`.
3. **Finite, compact, and contractive-iterate corollaries and strict-extension witnesses**:
   `PaperLib.RectangularMetric.existsUnique_fixedPt_of_finite_of_aux_kannan`,
   `PaperLib.RectangularMetric.existsUnique_fixedPt_of_compactSpace_of_aux_kannan`,
   `PaperLib.RectangularMetric.existsUnique_fixedPt_of_iterate_aux_kannan`, the concrete Kannan
   contraction `PaperLib.RectangularMetric.nonHausdorffKannanMap` on the infinite complete
   non-Hausdorff Branciari space `(Bool ⊕ ℕ, nonHausdorffDist)`, and the discontinuous non-Kannan
   $T$-Kannan witness `PaperLib.RectangularMetric.auxKannanStepMap` on `[0, 1]`.

## Main definitions

- `PaperLib.RectangularMetric.IsKannanContraction.fixedPoint`.
- `PaperLib.RectangularMetric.boolDist`, `PaperLib.RectangularMetric.nonHausdorffKannanMap`,
  `PaperLib.RectangularMetric.auxKannanStepMap`, `PaperLib.RectangularMetric.auxKannanCubeMap`.

## Main results

- `PaperLib.isSubseqConvergentMap_sq`, `PaperLib.not_isSeqConvergentMap_sq`,
  `PaperLib.not_isSubseqConvergentMap_exp`,
  `PaperLib.RectangularMetric.isSubseqConvergent_dist_sq`,
  `PaperLib.RectangularMetric.not_isSeqConvergent_dist_sq`,
  `PaperLib.RectangularMetric.not_isSubseqConvergent_dist_exp`.
- `PaperLib.RectangularMetric.step_map_le_of_aux_kannan`,
  `PaperLib.RectangularMetric.dist_map_iterate_le_pow`,
  `PaperLib.RectangularMetric.dist_map_iterate_succ_le`,
  `PaperLib.RectangularMetric.isCauchySeq_map_iterate`,
  `PaperLib.RectangularMetric.isFixedPt_of_convergesTo_map_iterate`.
- `PaperLib.RectangularMetric.eq_of_isFixedPt_of_aux_kannan`,
  `PaperLib.RectangularMetric.dist_map_iterate_succ_le_of_isFixedPt_aux_kannan`,
  `PaperLib.RectangularMetric.convergesTo_map_iterate_of_isFixedPt_aux_kannan`,
  `PaperLib.RectangularMetric.existsUnique_fixedPt_of_aux_kannan`,
  `PaperLib.RectangularMetric.convergesTo_iterate_of_aux_kannan`,
  `PaperLib.RectangularMetric.existsUnique_fixedPt_convergesTo_of_aux_kannan`.
- `PaperLib.RectangularMetric.IsKannanContraction.step_le`,
  `PaperLib.RectangularMetric.IsKannanContraction.isCauchySeq_iterate`,
  `PaperLib.RectangularMetric.IsKannanContraction.eq_of_isFixedPt`,
  `PaperLib.RectangularMetric.IsKannanContraction.existsUnique_fixedPt`,
  `PaperLib.RectangularMetric.IsKannanContraction.isFixedPt_fixedPoint`,
  `PaperLib.RectangularMetric.IsKannanContraction.eq_fixedPoint_of_isFixedPt`,
  `PaperLib.RectangularMetric.IsKannanContraction.convergesTo_iterate`,
  `PaperLib.RectangularMetric.IsKannanContraction.dist_iterate_succ_le`,
  `PaperLib.RectangularMetric.isKannanContraction_dist_iff`.
- `PaperLib.RectangularMetric.kannan_half_ineq_bool_not`,
  `PaperLib.RectangularMetric.not_exists_fixedPt_bool_not`,
  `PaperLib.RectangularMetric.not_isCauchySeq_iterate_bool_not`.
- `PaperLib.RectangularMetric.existsUnique_fixedPt_of_finite_of_aux_kannan`,
  `PaperLib.RectangularMetric.existsUnique_fixedPt_of_compactSpace_of_aux_kannan`,
  `PaperLib.RectangularMetric.existsUnique_fixedPt_of_iterate_aux_kannan`,
  `PaperLib.RectangularMetric.isKannanContraction_nonHausdorffKannanMap`,
  `PaperLib.RectangularMetric.aux_kannan_ineq_auxKannanStepMap`,
  `PaperLib.RectangularMetric.existsUnique_fixedPt_auxKannanStepMap`.

## References

- R. Kannan, *Some results on fixed points*, Bull. Calcutta Math. Soc. **60** (1968), 71–76.
- A. Azam and M. Arshad, *Kannan fixed point theorem on generalized metric spaces*,
  J. Nonlinear Sci. Appl. **1** (2008), 45–48, doi:10.22436/jnsa.001.01.07.
- I. R. Sarma, J. M. Rao, and S. S. Rao, *Contractions over generalized metric spaces*,
  J. Nonlinear Sci. Appl. **2** (2009), 180–182, doi:10.22436/jnsa.002.03.06.
- A. Beiranvand, S. Moradi, M. Omid, and H. Pazandeh, *Two Fixed-Point Theorems for Special
  Mappings*, arXiv:0903.1504 (2009).
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  doi:10.1007/978-3-319-10927-5.
-/

public section

open Filter Set Function
open scoped Topology

/-! ### Separating Subsequential and Sequential Convergence on $\mathbb{R}$ -/

namespace PaperLib

/-- On $\mathbb{R}$, the continuous non-injective squaring map $x \mapsto x^2$ is topologically
subsequentially convergent: any sequence $(u_n)_{n \in \mathbb{N}}$ whose squares $(u_n^2)$
converge is bounded and therefore admits a convergent subsequence by Bolzano–Weierstrass. -/
theorem isSubseqConvergentMap_sq : IsSubseqConvergentMap (fun x : ℝ ↦ x ^ 2) := by
  intro u ⟨v, hv⟩
  have habs : Tendsto (fun n ↦ |u n|) atTop (nhds (Real.sqrt v)) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto v).comp hv
  let M : ℝ := Real.sqrt v + 1
  rcases Metric.tendsto_atTop.mp habs 1 zero_lt_one with ⟨N, hN⟩
  have hmem : ∀ k : ℕ, u (k + N) ∈ Set.Icc (-M) M := fun k ↦ by
    have hlt : dist (|u (k + N)|) (Real.sqrt v) < 1 := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq] at hlt
    have habs_le : |u (k + N)| ≤ M := by linarith [(abs_lt.mp hlt).2]
    exact abs_le.mp habs_le
  rcases isCompact_Icc.tendsto_subseq hmem with ⟨a, _, ψ, hψ, ha⟩
  exact ⟨a, fun k ↦ ψ k + N, fun i j hij ↦ Nat.add_lt_add_right (hψ hij) N, ha⟩

/-- On $\mathbb{R}$, the squaring map $x \mapsto x^2$ is not sequentially convergent (witnessed by
$u_n = (-1)^n$, whose squares equal $1$ while even and odd subsequences converge to $1$ and
$-1$). -/
theorem not_isSeqConvergentMap_sq : ¬ IsSeqConvergentMap (fun x : ℝ ↦ x ^ 2) := by
  intro h
  let u : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  have hu_sq : (fun n : ℕ ↦ (u n) ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext n
    dsimp [u]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hconv_sq : Tendsto (fun n : ℕ ↦ (u n) ^ 2) atTop (nhds 1) := by
    rw [hu_sq]
    exact tendsto_const_nhds
  rcases h u ⟨1, hconv_sq⟩ with ⟨a, ha⟩
  have heven_mono : StrictMono (fun k : ℕ ↦ 2 * k) := fun i j hij ↦ by dsimp; omega
  have hodd_mono : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun i j hij ↦ by dsimp; omega
  have heven_eq : (fun k : ℕ ↦ u (2 * k)) = fun _ ↦ (1 : ℝ) := by
    ext k
    dsimp [u]
    rw [pow_mul]
    norm_num
  have hodd_eq : (fun k : ℕ ↦ u (2 * k + 1)) = fun _ ↦ (-1 : ℝ) := by
    ext k
    dsimp [u]
    rw [pow_succ, pow_mul]
    norm_num
  have ha_even : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds a) :=
    heven_eq ▸ ha.comp heven_mono.tendsto_atTop
  have ha_odd : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (nhds a) :=
    hodd_eq ▸ ha.comp hodd_mono.tendsto_atTop
  have ha1 : (1 : ℝ) = a := tendsto_nhds_unique tendsto_const_nhds ha_even
  have ha_neg1 : (-1 : ℝ) = a := tendsto_nhds_unique tendsto_const_nhds ha_odd
  linarith

/-- On the noncompact space $\mathbb{R}$, the continuous injective exponential map `Real.exp` is
not subsequentially convergent (witnessed by $u_n = -n$, for which $e^{-n} \to 0$ while every
subsequence diverges to $-\infty$). -/
theorem not_isSubseqConvergentMap_exp : ¬ IsSubseqConvergentMap Real.exp := by
  intro h
  let u : ℕ → ℝ := fun n ↦ -(n : ℝ)
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (u n)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  rcases h u ⟨0, hexp⟩ with ⟨a, φ, hφ, ha⟩
  rcases Metric.tendsto_atTop.mp ha 1 zero_lt_one with ⟨K, hK⟩
  rcases exists_nat_gt (1 - a) with ⟨n, hn⟩
  let k : ℕ := max K n
  have hdist : dist (-(φ k : ℝ)) a < 1 := hK k (le_max_left K n)
  rw [Real.dist_eq] at hdist
  have hlt : a - 1 < -(φ k : ℝ) := by linarith [(abs_lt.mp hdist).1]
  have hkn : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right K n
  have hkφ : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
  linarith

end PaperLib

namespace PaperLib.RectangularMetric

/-- Metric-form subsequential convergence of $x \mapsto x^2$ on $(\mathbb{R}, \mathrm{dist})$. -/
theorem isSubseqConvergent_dist_sq :
    IsSubseqConvergent (dist : ℝ → ℝ → ℝ) (fun x : ℝ ↦ x ^ 2) :=
  isSubseqConvergent_dist_iff.mpr isSubseqConvergentMap_sq

/-- Metric-form failure of sequential convergence for $x \mapsto x^2$ on
$(\mathbb{R}, \mathrm{dist})$. -/
theorem not_isSeqConvergent_dist_sq :
    ¬ IsSeqConvergent (dist : ℝ → ℝ → ℝ) (fun x : ℝ ↦ x ^ 2) :=
  mt isSeqConvergent_dist_iff.mp not_isSeqConvergentMap_sq

/-- Metric-form failure of subsequential convergence for `Real.exp` on
$(\mathbb{R}, \mathrm{dist})$. -/
theorem not_isSubseqConvergent_dist_exp :
    ¬ IsSubseqConvergent (dist : ℝ → ℝ → ℝ) Real.exp :=
  mt isSubseqConvergent_dist_iff.mp not_isSubseqConvergentMap_exp

/-! ### Step Decay, Unconditional Cauchyness, and Fixed-Point Limit Lemma -/

section AuxKannanCauchy

variable {X : Type*}

private lemma ratio_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2) : 0 ≤ a / (1 - a) :=
  div_nonneg ha₀ (by linarith)

private lemma ratio_lt_one {a : ℝ} (ha₁ : a < 1 / 2) : a / (1 - a) < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

private lemma tendsto_mul_ratio_pow {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c * (a / (1 - a)) ^ k) atTop (nhds 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg ha₀ ha₁) (ratio_lt_one ha₁)).const_mul c

/-- One-step contraction bound for an auxiliary-map ($T$-Kannan) inequality: if $a < 1/2$ and
$d(TSx, TSy) \le a\bigl(d(Tx, TSx) + d(Ty, TSy)\bigr)$ for all $x, y \in X$, then
$d(TSx, TS^2 x) \le \frac{a}{1 - a}\,d(Tx, TSx)$ for every $x \in X$ (without assuming
nonnegativity, symmetry, or quadrilateral inequalities on $d$). -/
theorem step_map_le_of_aux_kannan {d : X → X → ℝ} {T S : X → X} {a : ℝ} (ha : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    (x : X) :
    d (T (S x)) (T (S (S x))) ≤ a / (1 - a) * d (T x) (T (S x)) := by
  have h1a : 0 < 1 - a := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1a]
  linarith [hTS x (S x)]

/-- Geometric step decay
$d(TS^n x_0, TS^{n+1} x_0) \le \bigl(\frac{a}{1 - a}\bigr)^n d(Tx_0, TSx_0)$ along any transformed
Picard orbit under a $T$-Kannan inequality with $a \in [0, 1/2)$. -/
theorem dist_map_iterate_le_pow {d : X → X → ℝ} {T S : X → X} {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    (x₀ : X) (n : ℕ) :
    d (T (S^[n] x₀)) (T (S^[n + 1] x₀)) ≤ (a / (1 - a)) ^ n * d (T x₀) (T (S x₀)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep :
        d (T (S^[k + 1] x₀)) (T (S^[k + 2] x₀)) ≤
          a / (1 - a) * d (T (S^[k] x₀)) (T (S^[k + 1] x₀)) := by
      simpa only [iterate_succ_apply'] using step_map_le_of_aux_kannan ha₁ hTS (S^[k] x₀)
    calc
      d (T (S^[k + 1] x₀)) (T (S^[k + 2] x₀))
        ≤ a / (1 - a) * d (T (S^[k] x₀)) (T (S^[k + 1] x₀)) := hstep
      _ ≤ a / (1 - a) * ((a / (1 - a)) ^ k * d (T x₀) (T (S x₀))) :=
        mul_le_mul_of_nonneg_left ih (ratio_nonneg ha₀ ha₁)
      _ = (a / (1 - a)) ^ (k + 1) * d (T x₀) (T (S x₀)) := by rw [pow_succ', mul_assoc]

/-- Direct two-index tail bound
$d(TS^{m+1} x_0, TS^{n+1} x_0) \le a\bigl(r^m + r^n\bigr)d(Tx_0, TSx_0)$ with
$r = \frac{a}{1 - a}$ under a $T$-Kannan inequality with $a \in [0, 1/2)$. -/
theorem dist_map_iterate_succ_le {d : X → X → ℝ} {T S : X → X} {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    (x₀ : X) (m n : ℕ) :
    d (T (S^[m + 1] x₀)) (T (S^[n + 1] x₀)) ≤
      a * ((a / (1 - a)) ^ m + (a / (1 - a)) ^ n) * d (T x₀) (T (S x₀)) := by
  have hm := dist_map_iterate_le_pow ha₀ ha₁ hTS x₀ m
  have hn := dist_map_iterate_le_pow ha₀ ha₁ hTS x₀ n
  have hstep :
      d (T (S^[m + 1] x₀)) (T (S^[n + 1] x₀)) ≤
        a * (d (T (S^[m] x₀)) (T (S^[m + 1] x₀)) + d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) := by
    simpa only [iterate_succ_apply'] using hTS (S^[m] x₀) (S^[n] x₀)
  calc
    d (T (S^[m + 1] x₀)) (T (S^[n + 1] x₀))
      ≤ a * (d (T (S^[m] x₀)) (T (S^[m + 1] x₀)) + d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) := hstep
    _ ≤ a * ((a / (1 - a)) ^ m * d (T x₀) (T (S x₀)) +
          (a / (1 - a)) ^ n * d (T x₀) (T (S x₀))) :=
      mul_le_mul_of_nonneg_left (add_le_add hm hn) ha₀
    _ = a * ((a / (1 - a)) ^ m + (a / (1 - a)) ^ n) * d (T x₀) (T (S x₀)) := by ring

/-- Unconditional Cauchyness of transformed Picard iterates $(TS^n x_0)_{n \in \mathbb{N}}$: under
nonnegativity of $d$, $a \in [0, 1/2)$, and the $T$-Kannan inequality,
$(TS^n x_0)_{n \in \mathbb{N}}$ is Cauchy in $(X, d)$ without appealing to the triangle or
rectangular inequality. -/
theorem isCauchySeq_map_iterate {d : X → X → ℝ} (hd : ∀ x y, 0 ≤ d x y) {T S : X → X} {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    (x₀ : X) :
    IsCauchySeq d (fun n ↦ T (S^[n] x₀)) := by
  rw [isCauchySeq_iff]
  intro ε hε
  let C : ℝ := a * d (T x₀) (T (S x₀))
  have hC : 0 ≤ C := mul_nonneg ha₀ (hd (T x₀) (T (S x₀)))
  have htend := Metric.tendsto_atTop.mp (tendsto_mul_ratio_pow ha₀ ha₁ C) (ε / 2) (half_pos hε)
  rcases htend with ⟨K, hK⟩
  refine ⟨K + 1, fun p hp q hq ↦ ?_⟩
  have hbound_k : ∀ k ≥ K, C * (a / (1 - a)) ^ k < ε / 2 := fun k hk ↦ by
    have hdist := hK k hk
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC (pow_nonneg (ratio_nonneg ha₀ ha₁) k))] at hdist
  have hp_eq : p = p - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hq_eq : q = q - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  rw [hp_eq, hq_eq]
  have htwo := dist_map_iterate_succ_le ha₀ ha₁ hTS x₀ (p - 1) (q - 1)
  have hpm : C * (a / (1 - a)) ^ (p - 1) < ε / 2 := hbound_k (p - 1) (by omega)
  have hqn : C * (a / (1 - a)) ^ (q - 1) < ε / 2 := hbound_k (q - 1) (by omega)
  have hrhs :
      a * ((a / (1 - a)) ^ (p - 1) + (a / (1 - a)) ^ (q - 1)) * d (T x₀) (T (S x₀)) =
        C * (a / (1 - a)) ^ (p - 1) + C * (a / (1 - a)) ^ (q - 1) := by
    dsimp [C]; ring
  linarith

/-- Fixed-point limit lemma on a rectangular metric space: if $T$ is injective, $a \in [0, 1/2)$,
$S$ satisfies the $T$-Kannan inequality, and $(TS^n x_0)_{n \in \mathbb{N}}$ converges in $(X, d)$
to $Tu$, then $Su = u$. -/
theorem isFixedPt_of_convergesTo_map_iterate {d : X → X → ℝ} (hd : IsRectangularMetric d)
    {T S : X → X} (hinj : Injective T) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    {x₀ u : X} (hu : ConvergesTo d (fun n ↦ T (S^[n] x₀)) (T u)) :
    IsFixedPt S u := by
  apply hinj
  by_contra hne_TSu
  have hTu_ne : T u ≠ T (S u) := Ne.symm hne_TSu
  let δ : ℝ := d (T u) (T (S u))
  have hδ_pos : 0 < δ := hd.pos_of_ne hTu_ne
  let y : ℕ → X := fun n ↦ T (S^[n] x₀)
  have hu_y : ConvergesTo d y (T u) := hu
  have hcauchy_y : IsCauchySeq d y := isCauchySeq_map_iterate hd.nonneg ha₀ ha₁ hTS x₀
  have hev_ne_TSu : ∀ᶠ n in atTop, y n ≠ T (S u) := by
    rcases (hd.convergesTo_iff_eps.mp hu_y) δ hδ_pos with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn hy ↦ ?_⟩
    have hlt := hN n hn
    rw [hy, hd.symm (T (S u)) (T u)] at hlt
    exact lt_irrefl _ hlt
  have hev_ne_Tu : ∀ᶠ n in atTop, y n ≠ T u := by
    rcases eventually_atTop.mp hev_ne_TSu with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn hy ↦ hN (n + 1) (by omega) ?_⟩
    have hSn : S^[n] x₀ = u := hinj hy
    simp only [y, iterate_succ_apply', hSn]
  rcases eventually_atTop.mp (hev_ne_Tu.and hev_ne_TSu) with ⟨N₀, hN₀⟩
  let C : ℝ := a * d (T x₀) (T (S x₀))
  have hC : 0 ≤ C := mul_nonneg ha₀ (hd.nonneg (T x₀) (T (S x₀)))
  have hy_step : ∀ k : ℕ, d (y (k + 1)) (T (S u)) ≤ C * (a / (1 - a)) ^ k + a * δ := fun k ↦ by
    have hk_pow := dist_map_iterate_le_pow ha₀ ha₁ hTS x₀ k
    have hk_in :
        d (y (k + 1)) (T (S u)) ≤
          a * (d (T (S^[k] x₀)) (T (S^[k + 1] x₀)) + d (T u) (T (S u))) := by
      simpa only [y, iterate_succ_apply'] using hTS (S^[k] x₀) u
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hk_pow δ) ha₀
    dsimp [C, δ] at hk_in hmul ⊢
    linarith
  let ε : ℝ := (1 - a) * δ / 3
  have hε_pos : 0 < ε := div_pos (mul_pos (by linarith) hδ_pos) (by norm_num)
  rcases (hd.convergesTo_iff_eps.mp hu_y) ε hε_pos with ⟨N₁, hN₁⟩
  rcases isCauchySeq_iff.mp hcauchy_y ε hε_pos with ⟨N₂, hN₂⟩
  rcases Metric.tendsto_atTop.mp (tendsto_mul_ratio_pow ha₀ ha₁ C) ε hε_pos with ⟨N₃, hN₃⟩
  let N : ℕ := max (max N₀ N₁) (max N₂ N₃)
  have hN_ge₀ : N₀ ≤ N := (le_max_left N₀ N₁).trans (le_max_left _ _)
  have hN_ge₁ : N₁ ≤ N := (le_max_right N₀ N₁).trans (le_max_left _ _)
  have hN_ge₂ : N₂ ≤ N := (le_max_left N₂ N₃).trans (le_max_right _ _)
  have hN_ge₃ : N₃ ≤ N := (le_max_right N₂ N₃).trans (le_max_right _ _)
  by_cases hex : ∃ k ≥ N, y (k + 1) ≠ y (N + 1)
  · rcases hex with ⟨k, hk, hne_yk⟩
    have hm₀ := hN₀ (N + 1) (by omega)
    have hk₀ := hN₀ (k + 1) (by omega)
    have hrect := hd.rect hm₀.1 hm₀.2 hk₀.1 hk₀.2 hne_yk.symm
    rw [hd.symm (T u) (y (N + 1))] at hrect
    have h₁ : d (y (N + 1)) (T u) < ε := hN₁ (N + 1) (by omega)
    have h₂ : d (y (N + 1)) (y (k + 1)) < ε := hN₂ (N + 1) (by omega) (k + 1) (by omega)
    have h₃_pow : C * (a / (1 - a)) ^ k < ε := by
      have hdist := hN₃ k (hN_ge₃.trans hk)
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC (pow_nonneg (ratio_nonneg ha₀ ha₁) k))] at hdist
    have h₃ : d (y (k + 1)) (T (S u)) < ε + a * δ := by linarith [hy_step k]
    have hsum : 3 * ε + a * δ = δ := by dsimp [ε]; ring
    linarith
  · push Not at hex
    have hne_N1 : y (N + 1) ≠ T u := (hN₀ (N + 1) (by omega)).1
    rcases (hd.convergesTo_iff_eps.mp hu_y) (d (y (N + 1)) (T u)) (hd.pos_of_ne hne_N1) with ⟨M, hM⟩
    have hlt := hM (max N M + 1) (by omega)
    rw [hex (max N M) (le_max_left N M)] at hlt
    exact lt_irrefl _ hlt

end AuxKannanCauchy

/-! ### Auxiliary-Map Kannan Theorem, Azam–Arshad Theorem, Metric Bridges, and Sharpness -/

section AzamArshad

variable {X : Type*}

/-- Uniqueness of fixed points under a $T$-Kannan inequality for *arbitrary* $a \in \mathbb{R}$ when
$T$ is injective on a rectangular metric space $(X, d)$. -/
theorem eq_of_isFixedPt_of_aux_kannan {d : X → X → ℝ} (hd : IsRectangularMetric d) {T S : X → X}
    (hinj : Injective T) {a : ℝ}
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    {u v : X} (hu : IsFixedPt S u) (hv : IsFixedPt S v) :
    u = v := by
  apply hinj
  rw [← hd.eq_zero_iff]
  refine le_antisymm ?_ (hd.nonneg (T u) (T v))
  have hle := hTS u v
  rw [hu.eq, hv.eq, hd.self (T u), hd.self (T v), add_zero, mul_zero] at hle
  exact hle

/-- Quantitative transformed Picard error bound around any fixed point $u$ of $S$ under a
$T$-Kannan inequality: $d(TS^{m+1} x_0, Tu) \le a\bigl(\frac{a}{1 - a}\bigr)^m d(Tx_0, TSx_0)$. -/
theorem dist_map_iterate_succ_le_of_isFixedPt_aux_kannan {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {T S : X → X} {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    {u : X} (hu : IsFixedPt S u) (x₀ : X) (m : ℕ) :
    d (T (S^[m + 1] x₀)) (T u) ≤ a * (a / (1 - a)) ^ m * d (T x₀) (T (S x₀)) := by
  have hm := dist_map_iterate_le_pow ha₀ ha₁ hTS x₀ m
  have hstep : d (T (S^[m + 1] x₀)) (T u) ≤ a * d (T (S^[m] x₀)) (T (S^[m + 1] x₀)) := by
    have h₀ := hTS (S^[m] x₀) u
    simpa only [iterate_succ_apply', hu.eq, hd.self (T u), add_zero] using h₀
  calc
    d (T (S^[m + 1] x₀)) (T u)
      ≤ a * d (T (S^[m] x₀)) (T (S^[m + 1] x₀)) := hstep
    _ ≤ a * ((a / (1 - a)) ^ m * d (T x₀) (T (S x₀))) := mul_le_mul_of_nonneg_left hm ha₀
    _ = a * (a / (1 - a)) ^ m * d (T x₀) (T (S x₀)) := (mul_assoc _ _ _).symm

/-- Convergence $\lim_{n \to \infty} d(TS^n x_0, Tu) = 0$ of transformed Picard iterates to $Tu$ for
any fixed point $u$ of $S$ under a $T$-Kannan inequality with $a \in [0, 1/2)$. -/
theorem convergesTo_map_iterate_of_isFixedPt_aux_kannan {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {T S : X → X} {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    {u : X} (hu : IsFixedPt S u) (x₀ : X) :
    ConvergesTo d (fun n ↦ T (S^[n] x₀)) (T u) := by
  rw [hd.convergesTo_iff_eps]
  intro ε hε
  let C : ℝ := a * d (T x₀) (T (S x₀))
  have hC : 0 ≤ C := mul_nonneg ha₀ (hd.nonneg (T x₀) (T (S x₀)))
  rcases Metric.tendsto_atTop.mp (tendsto_mul_ratio_pow ha₀ ha₁ C) ε hε with ⟨K, hK⟩
  refine ⟨K + 1, fun n hn ↦ ?_⟩
  have hn_eq : n = n - 1 + 1 := (Nat.sub_add_cancel (by omega)).symm
  rw [hn_eq]
  have hle := dist_map_iterate_succ_le_of_isFixedPt_aux_kannan hd ha₀ ha₁ hTS hu x₀ (n - 1)
  have hlt : C * (a / (1 - a)) ^ (n - 1) < ε := by
    have hdist := hK (n - 1) (by omega)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC (pow_nonneg (ratio_nonneg ha₀ ha₁) (n - 1)))] at hdist
  have heq : a * (a / (1 - a)) ^ (n - 1) * d (T x₀) (T (S x₀)) = C * (a / (1 - a)) ^ (n - 1) := by
    dsimp [C]; ring
  linarith

/-- Auxiliary-map ($T$-Kannan) fixed-point theorem on a nonempty complete rectangular metric space:
if $T$ is $\varepsilon$-$\delta$ continuous, injective, and subsequentially convergent on $(X, d)$,
and $S$ satisfies the $T$-Kannan inequality with $a \in [0, 1/2)$, then $S$ admits a unique fixed
point in $X$. -/
theorem existsUnique_fixedPt_of_aux_kannan [Nonempty X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) (hc : IsComplete d) {T S : X → X} (hcont : IsContinuous d T)
    (hinj : Injective T) (hsub : IsSubseqConvergent d T) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y)))) :
    ∃! u : X, IsFixedPt S u := by
  rcases ‹Nonempty X› with ⟨x₀⟩
  have hcauchy : IsCauchySeq d (fun n ↦ T (S^[n] x₀)) :=
    isCauchySeq_map_iterate hd.nonneg ha₀ ha₁ hTS x₀
  rcases isComplete_iff.mp hc _ hcauchy with ⟨y, hy⟩
  rcases isSubseqConvergent_iff.mp hsub (fun n ↦ S^[n] x₀) ⟨y, hy⟩ with ⟨u, φ, hφ, hu_sub⟩
  have hseq_cont := isSeqContinuous_iff.mp (hd.isContinuous_iff_isSeqContinuous.mp hcont)
  have hTu_sub : ConvergesTo d (fun k ↦ T (S^[φ k] x₀)) (T u) := hseq_cont _ u hu_sub
  have hy_eq : y = T u :=
    hd.convergesTo_unique_of_isCauchySeq (hcauchy.subseq_strictMono hφ)
      (hy.subseq_strictMono hφ) hTu_sub
  rw [hy_eq] at hy
  have hu_fp : IsFixedPt S u := isFixedPt_of_convergesTo_map_iterate hd hinj ha₀ ha₁ hTS hy
  exact ⟨u, hu_fp, fun v hv ↦ eq_of_isFixedPt_of_aux_kannan hd hinj hTS hv hu_fp⟩

/-- Global Picard iterate convergence $\lim_{n \to \infty} d(S^n x_0, u) = 0$ to a fixed point $u$
of $S$ when $T$ is $\varepsilon$-$\delta$ continuous, injective, and sequentially convergent on a
rectangular metric space $(X, d)$. -/
theorem convergesTo_iterate_of_aux_kannan {d : X → X → ℝ} (hd : IsRectangularMetric d)
    {T S : X → X} (hcont : IsContinuous d T) (hinj : Injective T) (hseq : IsSeqConvergent d T)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    {u : X} (hu : IsFixedPt S u) (x₀ : X) :
    ConvergesTo d (fun n ↦ S^[n] x₀) u := by
  have hTu : ConvergesTo d (fun n ↦ T (S^[n] x₀)) (T u) :=
    convergesTo_map_iterate_of_isFixedPt_aux_kannan hd ha₀ ha₁ hTS hu x₀
  rcases isSeqConvergent_iff.mp hseq (fun n ↦ S^[n] x₀) ⟨T u, hTu⟩ with ⟨v, hv⟩
  have hTv : ConvergesTo d (fun n ↦ T (S^[n] x₀)) (T v) :=
    isSeqContinuous_iff.mp (hd.isContinuous_iff_isSeqContinuous.mp hcont) _ v hv
  have hv_fp : IsFixedPt S v := isFixedPt_of_convergesTo_map_iterate hd hinj ha₀ ha₁ hTS hTv
  rwa [eq_of_isFixedPt_of_aux_kannan hd hinj hTS hv_fp hu] at hv

/-- Combined unique fixed point and global Picard iterate convergence on a nonempty complete
rectangular metric space under $\varepsilon$-$\delta$ continuity, injectivity, and sequential
convergence of the auxiliary map $T$. -/
theorem existsUnique_fixedPt_convergesTo_of_aux_kannan [Nonempty X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) (hc : IsComplete d) {T S : X → X} (hcont : IsContinuous d T)
    (hinj : Injective T) (hseq : IsSeqConvergent d T) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y)))) :
    ∃! u : X, IsFixedPt S u ∧ ∀ x₀ : X, ConvergesTo d (fun n ↦ S^[n] x₀) u := by
  rcases existsUnique_fixedPt_of_aux_kannan hd hc hcont hinj hseq.isSubseqConvergent ha₀ ha₁ hTS
    with ⟨u, hu, huniq⟩
  refine ⟨u, ⟨hu, convergesTo_iterate_of_aux_kannan hd hcont hinj hseq ha₀ ha₁ hTS hu⟩, ?_⟩
  exact fun v hv ↦ huniq v hv.1

/-! ### Azam–Arshad API on `PaperLib.RectangularMetric.IsKannanContraction` -/

/-- Graphic step-contraction inequality $d(Sx, S(Sx)) \le \frac{a}{1 - a}\,d(x, Sx)$ for any
`PaperLib.RectangularMetric.IsKannanContraction`. -/
theorem IsKannanContraction.step_le {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (x : X) :
    d (S x) (S (S x)) ≤ a / (1 - a) * d x (S x) :=
  step_map_le_of_aux_kannan (T := id) hS.lt_half hS.map_le x

/-- Geometric step decay $d(S^n x_0, S^{n+1} x_0) \le \bigl(\frac{a}{1 - a}\bigr)^n d(x_0, Sx_0)$
for any `PaperLib.RectangularMetric.IsKannanContraction`. -/
theorem IsKannanContraction.dist_iterate_le_pow {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (x₀ : X) (n : ℕ) :
    d (S^[n] x₀) (S^[n + 1] x₀) ≤ (a / (1 - a)) ^ n * d x₀ (S x₀) :=
  dist_map_iterate_le_pow (T := id) hS.nonneg hS.lt_half hS.map_le x₀ n

/-- Every Picard orbit $(S^n x_0)_{n \in \mathbb{N}}$ of a Kannan contraction on a rectangular
metric space $(X, d)$ is Cauchy. -/
theorem IsKannanContraction.isCauchySeq_iterate {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (x₀ : X) :
    IsCauchySeq d (fun n ↦ S^[n] x₀) :=
  isCauchySeq_map_iterate (T := id) hd.nonneg hS.nonneg hS.lt_half hS.map_le x₀

/-- A Kannan contraction on a rectangular metric space $(X, d)$ has at most one fixed point. -/
theorem IsKannanContraction.eq_of_isFixedPt {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) {u v : X} (hu : IsFixedPt S u)
    (hv : IsFixedPt S v) :
    u = v :=
  eq_of_isFixedPt_of_aux_kannan hd injective_id hS.map_le hu hv

/-- Azam–Arshad fixed-point theorem: every Kannan contraction on a nonempty complete rectangular
metric space $(X, d)$ admits a unique fixed point. -/
theorem IsKannanContraction.existsUnique_fixedPt [Nonempty X] {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (hc : IsComplete d) :
    ∃! u : X, IsFixedPt S u :=
  existsUnique_fixedPt_of_aux_kannan hd hc (isContinuous_id d) injective_id
    (isSubseqConvergent_id d) hS.nonneg hS.lt_half hS.map_le

/-- Distinguished unique fixed point of a Kannan contraction on a nonempty complete rectangular
metric space $(X, d)$. -/
@[expose]
noncomputable def IsKannanContraction.fixedPoint [Nonempty X] {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (hc : IsComplete d) : X :=
  (hS.existsUnique_fixedPt hd hc).choose

/-- Definitional characterization of `PaperLib.RectangularMetric.IsKannanContraction.fixedPoint`. -/
lemma IsKannanContraction.fixedPoint_def [Nonempty X] {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (hc : IsComplete d) :
    hS.fixedPoint hd hc = (hS.existsUnique_fixedPt hd hc).choose := rfl

/-- `PaperLib.RectangularMetric.IsKannanContraction.fixedPoint` is a fixed point of $S$. -/
theorem IsKannanContraction.isFixedPt_fixedPoint [Nonempty X] {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (hc : IsComplete d) :
    IsFixedPt S (hS.fixedPoint hd hc) :=
  (hS.existsUnique_fixedPt hd hc).choose_spec.1

/-- Any fixed point of $S$ equals `PaperLib.RectangularMetric.IsKannanContraction.fixedPoint`. -/
theorem IsKannanContraction.eq_fixedPoint_of_isFixedPt [Nonempty X] {d : X → X → ℝ} {a : ℝ}
    {S : X → X} (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (hc : IsComplete d)
    {u : X} (hu : IsFixedPt S u) :
    u = hS.fixedPoint hd hc :=
  (hS.existsUnique_fixedPt hd hc).choose_spec.2 u hu

/-- Every Picard orbit $(S^n x_0)_{n \in \mathbb{N}}$ of a Kannan contraction on a nonempty complete
rectangular metric space converges to `hS.fixedPoint hd hc`. -/
theorem IsKannanContraction.convergesTo_iterate [Nonempty X] {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (hc : IsComplete d) (x₀ : X) :
    ConvergesTo d (fun n ↦ S^[n] x₀) (hS.fixedPoint hd hc) :=
  convergesTo_iterate_of_aux_kannan hd (isContinuous_id d) injective_id (isSeqConvergent_id d)
    hS.nonneg hS.lt_half hS.map_le (hS.isFixedPt_fixedPoint hd hc) x₀

/-- Quantitative Picard error bound
$d(S^{m+1} x_0, u^*) \le a\bigl(\frac{a}{1 - a}\bigr)^m d(x_0, Sx_0)$ for a Kannan contraction on a
nonempty complete rectangular metric space. -/
theorem IsKannanContraction.dist_iterate_succ_le [Nonempty X] {d : X → X → ℝ} {a : ℝ} {S : X → X}
    (hS : IsKannanContraction d a S) (hd : IsRectangularMetric d) (hc : IsComplete d) (x₀ : X)
    (m : ℕ) :
    d (S^[m + 1] x₀) (hS.fixedPoint hd hc) ≤ a * (a / (1 - a)) ^ m * d x₀ (S x₀) :=
  dist_map_iterate_succ_le_of_isFixedPt_aux_kannan (T := id) hd hS.nonneg hS.lt_half hS.map_le
    (hS.isFixedPt_fixedPoint hd hc) x₀ m

/-! ### Metric-Space Specializations -/

/-- On any pseudometric space, `PaperLib.RectangularMetric.IsKannanContraction dist a S` coincides
with `_root_.IsKannanContraction a S`. -/
theorem isKannanContraction_dist_iff [PseudoMetricSpace X] {a : ℝ} {S : X → X} :
    IsKannanContraction (dist : X → X → ℝ) a S ↔ _root_.IsKannanContraction a S := by
  rw [isKannanContraction_iff, _root_.isKannanContraction_iff]

/-- Metric-space Beiranvand–Moradi–Omid–Pazandeh specialization: on a nonempty complete metric
space, if $T$ is continuous, injective, and topologically subsequentially convergent, and $S$
satisfies the $T$-Kannan inequality with $a \in [0, 1/2)$, then $S$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_aux_kannan_dist [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T S : X → X} (hcont : Continuous T) (hinj : Injective T) (hsub : IsSubseqConvergentMap T)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS :
      ∀ x y : X, dist (T (S x)) (T (S y)) ≤ a * (dist (T x) (T (S x)) + dist (T y) (T (S y)))) :
    ∃! u : X, IsFixedPt S u :=
  existsUnique_fixedPt_of_aux_kannan isRectangularMetric_dist (isComplete_dist_iff.mpr ‹_›)
    (isContinuous_dist_iff.mpr hcont) hinj (isSubseqConvergent_dist_iff.mpr hsub) ha₀ ha₁ hTS

/-- Metric-space Picard convergence for $T$-Kannan contractions when $T$ is continuous, injective,
and topologically sequentially convergent. -/
theorem tendsto_iterate_of_aux_kannan_dist [MetricSpace X] {T S : X → X} (hcont : Continuous T)
    (hinj : Injective T) (hseq : IsSeqConvergentMap T) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS :
      ∀ x y : X, dist (T (S x)) (T (S y)) ≤ a * (dist (T x) (T (S x)) + dist (T y) (T (S y))))
    {u : X} (hu : IsFixedPt S u) (x₀ : X) :
    Tendsto (fun n ↦ S^[n] x₀) atTop (nhds u) :=
  convergesTo_dist_iff.mp <|
    convergesTo_iterate_of_aux_kannan isRectangularMetric_dist (isContinuous_dist_iff.mpr hcont)
      hinj (isSeqConvergent_dist_iff.mpr hseq) ha₀ ha₁ hTS hu x₀

/-! ### Sharpness at the Critical Parameter $a = 1 / 2$ on `Bool` -/

/-- Discrete $0$-$1$ distance on `Bool`, isometric to $\{0, 1\} \subseteq \mathbb{R}$ under
$b \mapsto b.\mathrm{toNat}$. -/
@[expose]
def boolDist (x y : Bool) : ℝ := if x = y then 0 else 1

lemma boolDist_def (x y : Bool) : boolDist x y = if x = y then 0 else 1 := rfl

@[simp, grind =] lemma boolDist_self (x : Bool) : boolDist x x = 0 := by simp [boolDist_def]

@[simp, grind =] lemma boolDist_false_true : boolDist false true = 1 := rfl

@[simp, grind =] lemma boolDist_true_false : boolDist true false = 1 := rfl

/-- `boolDist` agrees with Euclidean distance $|x - y|$ on $\{0, 1\} \subseteq \mathbb{R}$ via
`Bool.toNat`. -/
theorem boolDist_eq_dist_toNat (x y : Bool) :
    boolDist x y = dist (x.toNat : ℝ) (y.toNat : ℝ) := by
  cases x <;> cases y <;> simp [boolDist_def, Real.dist_eq]

/-- `boolDist` is a Branciari rectangular metric on `Bool`. -/
theorem isRectangularMetric_boolDist : IsRectangularMetric boolDist := by
  rw [isRectangularMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y w z _ _ _ _ _ ↦ ?_⟩
  · cases x <;> cases y <;> norm_num [boolDist_def]
  · cases x <;> cases y <;> simp [boolDist_def]
  · cases x <;> cases y <;> simp [boolDist_def]
  · simp only [boolDist_eq_dist_toNat]
    exact dist_triangle4 (x.toNat : ℝ) (w.toNat : ℝ) (z.toNat : ℝ) (y.toNat : ℝ)

/-- `(Bool, boolDist)` is a complete rectangular metric space. -/
theorem isComplete_boolDist : IsComplete boolDist :=
  isRectangularMetric_boolDist.isComplete_of_finite

/-- At the critical threshold $a = 1/2$, Boolean negation `Bool.not` satisfies the Kannan inequality
$d(!x, !y) \le \frac{1}{2}\bigl(d(x, !x) + d(y, !y)\bigr)$ for all $x, y \in \mathrm{Bool}$. -/
theorem kannan_half_ineq_bool_not (x y : Bool) :
    boolDist (!x) (!y) ≤ (1 / 2 : ℝ) * (boolDist x (!x) + boolDist y (!y)) := by
  cases x <;> cases y <;> norm_num

/-- Boolean negation `Bool.not` has no fixed point, witnessing sharpness of $a < 1/2$ for
fixed-point existence in the Azam–Arshad theorem. -/
theorem not_exists_fixedPt_bool_not : ¬ ∃ x : Bool, IsFixedPt Bool.not x := by
  rintro ⟨x, hx⟩
  cases x <;> cases hx

/-- For every initial point $x_0 \in \mathrm{Bool}$, the Picard orbit of `Bool.not` is not Cauchy in
`(Bool, boolDist)`, witnessing sharpness of $a < 1/2$ for unconditional Cauchyness. -/
theorem not_isCauchySeq_iterate_bool_not (x₀ : Bool) :
    ¬ IsCauchySeq boolDist (fun n ↦ Bool.not^[n] x₀) := by
  intro hc
  rcases isCauchySeq_iff.mp hc 1 zero_lt_one with ⟨N, hN⟩
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [iterate_succ_apply'] at hlt
  rcases h : Bool.not^[N] x₀ with _ | _ <;> simp [h] at hlt

end AzamArshad

/-! ### Finite/Compact Domains, Contractive Iterates, and Strict-Extension Witnesses -/

section CorollariesAndWitnesses

variable {X : Type*}

/-- On any nonempty finite rectangular metric space $(X, d)$, every map $S$ satisfying a $T$-Kannan
inequality with $a \in [0, 1/2)$ relative to an injective $T : X \to X$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_finite_of_aux_kannan [Nonempty X] [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {T S : X → X} (hinj : Injective T) {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y)))) :
    ∃! u : X, IsFixedPt S u :=
  existsUnique_fixedPt_of_aux_kannan hd hd.isComplete_of_finite (hd.isContinuous_of_finite T) hinj
    (hd.isSubseqConvergent_of_finite T) ha₀ ha₁ hTS

/-- On any finite rectangular metric space $(X, d)$ with $T : X \to X$ injective, every Picard
orbit of a $T$-Kannan map $S$ with $a \in [0, 1/2)$ converges to its fixed point. -/
theorem convergesTo_iterate_of_finite_of_aux_kannan [Finite X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) {T S : X → X} (hinj : Injective T) {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1 / 2)
    (hTS : ∀ x y : X, d (T (S x)) (T (S y)) ≤ a * (d (T x) (T (S x)) + d (T y) (T (S y))))
    {u : X} (hu : IsFixedPt S u) (x₀ : X) :
    ConvergesTo d (fun n ↦ S^[n] x₀) u :=
  convergesTo_iterate_of_aux_kannan hd (hd.isContinuous_of_finite T) hinj
    (hd.isSeqConvergent_of_finite_of_injective hinj) ha₀ ha₁ hTS hu x₀

/-- On any nonempty compact metric space, if $T : X \to X$ is continuous and injective and $S$
satisfies a $T$-Kannan inequality with $a \in [0, 1/2)$, then $S$ admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_compactSpace_of_aux_kannan [MetricSpace X] [CompactSpace X]
    [Nonempty X] {T S : X → X} (hcont : Continuous T) (hinj : Injective T) {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1 / 2)
    (hTS :
      ∀ x y : X, dist (T (S x)) (T (S y)) ≤ a * (dist (T x) (T (S x)) + dist (T y) (T (S y)))) :
    ∃! u : X, IsFixedPt S u :=
  existsUnique_fixedPt_of_aux_kannan_dist hcont hinj
    (IsSeqConvergentMap.of_compactSpace_of_continuous_of_injective hcont hinj).isSubseqConvergentMap
    ha₀ ha₁ hTS

/-- On any compact metric space, if $T : X \to X$ is continuous and injective and $S$ satisfies a
$T$-Kannan inequality with $a \in [0, 1/2)$, every Picard orbit of $S$ converges to its fixed
point. -/
theorem tendsto_iterate_of_compactSpace_of_aux_kannan [MetricSpace X] [CompactSpace X] {T S : X → X}
    (hcont : Continuous T) (hinj : Injective T) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1 / 2)
    (hTS :
      ∀ x y : X, dist (T (S x)) (T (S y)) ≤ a * (dist (T x) (T (S x)) + dist (T y) (T (S y))))
    {u : X} (hu : IsFixedPt S u) (x₀ : X) :
    Tendsto (fun n ↦ S^[n] x₀) atTop (nhds u) :=
  tendsto_iterate_of_aux_kannan_dist hcont hinj
    (IsSeqConvergentMap.of_compactSpace_of_continuous_of_injective hcont hinj) ha₀ ha₁ hTS hu x₀

/-- Contractive-iterate corollary: if an iterate $S^k$ ($k \in \mathbb{N}$, in particular $k \ge 1$)
satisfies a $T$-Kannan inequality with $a \in [0, 1/2)$ on a nonempty complete rectangular metric
space $(X, d)$ where $T$ is $\varepsilon$-$\delta$ continuous, injective, and subsequentially
convergent, then $S$ itself has a unique fixed point. -/
theorem existsUnique_fixedPt_of_iterate_aux_kannan [Nonempty X] {d : X → X → ℝ}
    (hd : IsRectangularMetric d) (hc : IsComplete d) {T S : X → X} (hcont : IsContinuous d T)
    (hinj : Injective T) (hsub : IsSubseqConvergent d T) {k : ℕ} {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a < 1 / 2)
    (hTSk :
      ∀ x y : X, d (T (S^[k] x)) (T (S^[k] y)) ≤
        a * (d (T x) (T (S^[k] x)) + d (T y) (T (S^[k] y)))) :
    ∃! u : X, IsFixedPt S u := by
  rcases existsUnique_fixedPt_of_aux_kannan hd hc hcont hinj hsub ha₀ ha₁ hTSk with
    ⟨u, hu_k, huniq_k⟩
  have hSu_k : IsFixedPt (S^[k]) (S u) := by
    change S^[k] (S u) = S u
    rw [← iterate_succ_apply S k u, iterate_succ_apply' S k u, hu_k.eq]
  have hu : IsFixedPt S u := huniq_k (S u) hSu_k
  exact ⟨u, hu, fun v hv ↦ huniq_k v (hv.iterate k)⟩

/-- If an iterate $S^k$ is a Kannan contraction on a nonempty complete rectangular metric space,
then $S$ itself admits a unique fixed point. -/
theorem IsKannanContraction.existsUnique_fixedPt_of_iterate [Nonempty X] {d : X → X → ℝ} {a : ℝ}
    {S : X → X} {k : ℕ} (hSk : IsKannanContraction d a (S^[k])) (hd : IsRectangularMetric d)
    (hc : IsComplete d) :
    ∃! u : X, IsFixedPt S u :=
  existsUnique_fixedPt_of_iterate_aux_kannan hd hc (isContinuous_id d) injective_id
    (isSubseqConvergent_id d) hSk.nonneg hSk.lt_half hSk.map_le

/-! ### Concrete Witnesses on `(Bool ⊕ ℕ, nonHausdorffDist)` and `[0, 1]` -/

/-- Explicit Kannan contraction on the infinite complete non-Hausdorff Branciari space
`(Bool ⊕ ℕ, nonHausdorffDist)` sending `Sum.inr 0` to `Sum.inr 4` and all other points to
`Sum.inl false`. -/
@[expose]
def nonHausdorffKannanMap (x : Bool ⊕ ℕ) : Bool ⊕ ℕ :=
  if x = Sum.inr 0 then Sum.inr 4 else Sum.inl false

lemma nonHausdorffKannanMap_def (x : Bool ⊕ ℕ) :
    nonHausdorffKannanMap x = if x = Sum.inr 0 then Sum.inr 4 else Sum.inl false := rfl

@[simp, grind =] lemma nonHausdorffKannanMap_inr_zero :
    nonHausdorffKannanMap (Sum.inr 0) = Sum.inr 4 := rfl

@[simp, grind =] lemma nonHausdorffKannanMap_of_ne {x : Bool ⊕ ℕ} (hx : x ≠ Sum.inr 0) :
    nonHausdorffKannanMap x = Sum.inl false := by simp [nonHausdorffKannanMap_def, hx]

/-- `nonHausdorffKannanMap` is a Kannan contraction on `(Bool ⊕ ℕ, nonHausdorffDist)` with
contraction constant $a = 1 / 6$. -/
theorem isKannanContraction_nonHausdorffKannanMap :
    IsKannanContraction nonHausdorffDist (1 / 6) nonHausdorffKannanMap := by
  rw [isKannanContraction_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  by_cases hx : x = Sum.inr 0 <;> by_cases hy : y = Sum.inr 0
  · subst hx; subst hy
    simp only [nonHausdorffKannanMap_inr_zero, nonHausdorffDist_self, nonHausdorffDist_inr_inr]
    norm_num
  · subst hx
    simp only [nonHausdorffKannanMap_inr_zero, nonHausdorffKannanMap_of_ne hy,
      nonHausdorffDist_inr_inl, nonHausdorffDist_inr_inr]
    have hyn : 0 ≤ nonHausdorffDist y (Sum.inl false) :=
      isRectangularMetric_nonHausdorffDist.nonneg y (Sum.inl false)
    norm_num
    linarith
  · subst hy
    simp only [nonHausdorffKannanMap_of_ne hx, nonHausdorffKannanMap_inr_zero,
      nonHausdorffDist_inl_inr, nonHausdorffDist_inr_inr]
    have hxn : 0 ≤ nonHausdorffDist x (Sum.inl false) :=
      isRectangularMetric_nonHausdorffDist.nonneg x (Sum.inl false)
    norm_num
    linarith
  · simp only [nonHausdorffKannanMap_of_ne hx, nonHausdorffKannanMap_of_ne hy,
      nonHausdorffDist_self]
    have hxn : 0 ≤ nonHausdorffDist x (Sum.inl false) :=
      isRectangularMetric_nonHausdorffDist.nonneg x (Sum.inl false)
    have hyn : 0 ≤ nonHausdorffDist y (Sum.inl false) :=
      isRectangularMetric_nonHausdorffDist.nonneg y (Sum.inl false)
    linarith

/-- The unique fixed point of `nonHausdorffKannanMap` on `(Bool ⊕ ℕ, nonHausdorffDist)` is
`Sum.inl false`. -/
theorem fixedPoint_nonHausdorffKannanMap :
    isKannanContraction_nonHausdorffKannanMap.fixedPoint isRectangularMetric_nonHausdorffDist
      isComplete_nonHausdorffDist = Sum.inl false := by
  symm
  refine isKannanContraction_nonHausdorffKannanMap.eq_fixedPoint_of_isFixedPt
    isRectangularMetric_nonHausdorffDist isComplete_nonHausdorffDist ?_
  change nonHausdorffKannanMap (Sum.inl false) = Sum.inl false
  simp

/-- Discontinuous step map on $[0, 1]$ defined by $S(x) = 0$ on $[0, 1/2]$ and $S(x) = 1/3$ on
$(1/2, 1]$, which is neither Banach nor Kannan contractive yet satisfies the $T$-Kannan bound for
$T(x) = x^3$. -/
@[expose]
noncomputable def auxKannanStepMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  if (x : ℝ) ≤ 1 / 2 then ⟨0, by norm_num⟩ else ⟨1 / 3, by norm_num⟩

lemma auxKannanStepMap_def (x : Set.Icc (0 : ℝ) 1) :
    auxKannanStepMap x =
      if (x : ℝ) ≤ 1 / 2 then ⟨0, by norm_num⟩ else ⟨1 / 3, by norm_num⟩ := rfl

@[simp, grind =] lemma coe_auxKannanStepMap (x : Set.Icc (0 : ℝ) 1) :
    (auxKannanStepMap x : ℝ) = if (x : ℝ) ≤ 1 / 2 then 0 else 1 / 3 := by
  rw [auxKannanStepMap_def]; split_ifs <;> rfl

/-- Cubic auxiliary bijection $T(x) = x^3$ on $[0, 1]$. -/
@[expose]
def auxKannanCubeMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) ^ 3, ⟨pow_nonneg x.2.1 3, pow_le_one₀ x.2.1 x.2.2⟩⟩

lemma auxKannanCubeMap_def (x : Set.Icc (0 : ℝ) 1) :
    auxKannanCubeMap x = ⟨(x : ℝ) ^ 3, ⟨pow_nonneg x.2.1 3, pow_le_one₀ x.2.1 x.2.2⟩⟩ := rfl

@[simp, grind =] lemma coe_auxKannanCubeMap (x : Set.Icc (0 : ℝ) 1) :
    (auxKannanCubeMap x : ℝ) = (x : ℝ) ^ 3 := rfl

/-- `auxKannanCubeMap` is continuous on $[0, 1]$. -/
theorem continuous_auxKannanCubeMap : Continuous auxKannanCubeMap :=
  (continuous_subtype_val.pow 3).subtype_mk _

/-- `auxKannanCubeMap` is injective on $[0, 1]$. -/
theorem injective_auxKannanCubeMap : Injective auxKannanCubeMap := fun x y hxy ↦ by
  ext
  have hcube : (x : ℝ) ^ 3 = (y : ℝ) ^ 3 := by
    simpa only [Subtype.ext_iff, coe_auxKannanCubeMap] using hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [pow_lt_pow_left₀ hlt x.2.1 (by decide : 3 ≠ 0)]
  · linarith [pow_lt_pow_left₀ hgt y.2.1 (by decide : 3 ≠ 0)]

/-- `auxKannanStepMap` is discontinuous on $[0, 1]$ (and therefore not a Banach contraction). -/
theorem not_continuous_auxKannanStepMap : ¬ Continuous auxKannanStepMap := by
  intro hcont
  let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / 2 + 1 / (2 * ((n : ℝ) + 1)), by
      constructor
      · positivity
      · have hle : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith⟩
  have hu_tendsto : Tendsto u atTop (nhds ⟨1 / 2, by norm_num⟩) := by
    rw [tendsto_subtype_rng]
    have hzero : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 1))) atTop (nhds 0) := by
      have hdiv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [one_div, mul_inv_rev, zero_mul] using hdiv.mul_const (2⁻¹ : ℝ)
    simpa only [u, add_zero] using tendsto_const_nhds.add hzero
  have hmap_tendsto :
      Tendsto (fun n ↦ (auxKannanStepMap (u n) : ℝ)) atTop
        (nhds (auxKannanStepMap ⟨1 / 2, by norm_num⟩ : ℝ)) :=
    (continuous_subtype_val.comp hcont).continuousAt.tendsto.comp hu_tendsto
  have hval : ∀ n : ℕ, (auxKannanStepMap (u n) : ℝ) = 1 / 3 := fun n ↦ by
    simp only [coe_auxKannanStepMap, u]
    split_ifs with hle
    · have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      linarith
    · rfl
  have hhalf : (auxKannanStepMap ⟨1 / 2, by norm_num⟩ : ℝ) = 0 := by simp
  simp only [hval, hhalf] at hmap_tendsto
  linarith [tendsto_nhds_unique hmap_tendsto tendsto_const_nhds]

/-- `auxKannanStepMap` is not a Kannan contraction on $[0, 1]$ for any parameter
$a \in \mathbb{R}$. -/
theorem not_isKannanContraction_auxKannanStepMap (a : ℝ) :
    ¬ _root_.IsKannanContraction a auxKannanStepMap := by
  intro h
  rcases _root_.isKannanContraction_iff.mp h with ⟨_, ha₁, hmap⟩
  have hle := hmap ⟨0, by norm_num⟩ ⟨3 / 5, by norm_num⟩
  simp only [Subtype.dist_eq, Real.dist_eq, coe_auxKannanStepMap] at hle
  norm_num at hle
  linarith

/-- With $T = \mathrm{auxKannanCubeMap}$, `auxKannanStepMap` satisfies the $T$-Kannan contraction
inequality on $[0, 1]$ with parameter $a = 8 / 19 < 1 / 2$. -/
theorem aux_kannan_ineq_auxKannanStepMap (x y : Set.Icc (0 : ℝ) 1) :
    dist (auxKannanCubeMap (auxKannanStepMap x)) (auxKannanCubeMap (auxKannanStepMap y)) ≤
      (8 / 19 : ℝ) *
        (dist (auxKannanCubeMap x) (auxKannanCubeMap (auxKannanStepMap x)) +
          dist (auxKannanCubeMap y) (auxKannanCubeMap (auxKannanStepMap y))) := by
  simp only [Subtype.dist_eq, Real.dist_eq, coe_auxKannanCubeMap, coe_auxKannanStepMap]
  split_ifs with hx hy hy
  · norm_num; positivity
  · push Not at hy
    have hy_cube : (1 / 2 : ℝ) ^ 3 < (y : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by decide : 3 ≠ 0)
    norm_num at hy_cube
    rw [abs_of_pos (by linarith : (0 : ℝ) < (y : ℝ) ^ 3 - (1 / 3) ^ 3)]
    norm_num
    have hx_nn : (0 : ℝ) ≤ |(x : ℝ)| ^ 3 := by positivity
    linarith
  · push Not at hx
    have hx_cube : (1 / 2 : ℝ) ^ 3 < (x : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by decide : 3 ≠ 0)
    norm_num at hx_cube
    rw [abs_of_pos (by linarith : (0 : ℝ) < (x : ℝ) ^ 3 - (1 / 3) ^ 3)]
    norm_num
    have hy_nn : (0 : ℝ) ≤ |(y : ℝ)| ^ 3 := by positivity
    linarith
  · norm_num; positivity

/-- By the compact-space $T$-Kannan corollary, `auxKannanStepMap` admits a unique fixed point on
$[0, 1]$. -/
theorem existsUnique_fixedPt_auxKannanStepMap :
    ∃! u : Set.Icc (0 : ℝ) 1, IsFixedPt auxKannanStepMap u := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  exact existsUnique_fixedPt_of_compactSpace_of_aux_kannan continuous_auxKannanCubeMap
    injective_auxKannanCubeMap (by norm_num) (by norm_num) aux_kannan_ineq_auxKannanStepMap

/-- $0 \in [0, 1]$ is the unique fixed point of `auxKannanStepMap`. -/
theorem isFixedPt_auxKannanStepMap_zero :
    IsFixedPt auxKannanStepMap ⟨0, by norm_num⟩ := by
  ext; simp

end CorollariesAndWitnesses

end PaperLib.RectangularMetric
