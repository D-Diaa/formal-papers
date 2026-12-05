/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.FaberSchauder.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multivariate Tensorized Faber–Schauder Basis on the Unit Torus

Theory of the $d$-dimensional periodic tensorized Faber–Schauder basis on the unit $d$-torus
`UnitAddTorus (Fin d) = Fin d → UnitAddCircle`, sample stencils and multivariate Faber–Schauder
coefficients, rectangular partial sums with uniform convergence and exact integral expansion,
hyperbolic cross level sets $\mathcal{V}_\ell$ and $\mathcal{W}_\ell$ with combinatorial and
sample-complexity estimates, hierarchical integral approximations $J_L$ with truncation error
bounds, and the mixed-smoothness sequence space $s_{p, q}^r b$ extended norm.

## Main definitions

* `PaperLib.FaberSchauder.faberBasis`: tensor product
  $v_{\mathbf{j}, \mathbf{k}}(x) = \prod_i v_{j_i, k_i}(x_i)$ on `UnitAddTorus (Fin d)`.
* `PaperLib.FaberSchauder.stencilSet1D`, `PaperLib.FaberSchauder.stencilSet`,
  `PaperLib.FaberSchauder.samplePoint1D`, `PaperLib.FaberSchauder.samplePoint`,
  `PaperLib.FaberSchauder.faberCoeff`: sample stencils $U_{\mathbf{j}}$, sample points
  $x_{\mathbf{j}, \mathbf{k}, \mathbf{l}}$, and multivariate Faber–Schauder coefficients
  $d_{\mathbf{j}, \mathbf{k}}(f)$.
* `PaperLib.FaberSchauder.dyadicIndices`, `PaperLib.FaberSchauder.rectLevelSet`,
  `PaperLib.FaberSchauder.faberRectPartialSum`: spatial index sets $\mathbb{B}_{\mathbf{j}}$,
  rectangular level sets, and rectangular partial sums $S_N^{\otimes d} f$.
* `PaperLib.FaberSchauder.hyperbolicLevels`, `PaperLib.FaberSchauder.hyperbolicIndexSet`,
  `PaperLib.FaberSchauder.faberLevelSum`, `PaperLib.FaberSchauder.faberIntegralApprox`,
  `PaperLib.FaberSchauder.hyperbolicSampleSet`,
  `PaperLib.FaberSchauder.faberIntegralApproxWeight`: hyperbolic level sets $\mathcal{V}_\ell$
  and $\mathcal{W}_\ell$, hierarchical integral approximations $J_L$, and quadrature weights.
* `PaperLib.FaberSchauder.faberSeqInnerENorm`, `PaperLib.FaberSchauder.faberSeqWeight`,
  `PaperLib.FaberSchauder.faberSeqENorm`: the $s_{p, q}^r b$ sequence-space extended norm.

## Main results

* `PaperLib.FaberSchauder.continuous_faberBasis`, `PaperLib.FaberSchauder.integral_faberBasis`:
  continuity and exact Haar integral of multivariate Faber–Schauder basis functions.
* `PaperLib.FaberSchauder.faberCoeff_succ`, `PaperLib.FaberSchauder.faberCoeff_prod`:
  coordinate-splitting recurrence and tensor factorization for multivariate coefficients.
* `PaperLib.FaberSchauder.faberRectPartialSum_succ`,
  `PaperLib.FaberSchauder.abs_faberRectPartialSum_le`,
  `PaperLib.FaberSchauder.tendstoUniformly_faberRectPartialSum`,
  `PaperLib.FaberSchauder.integral_faberRectPartialSum`: tensor recurrence, uniform contraction,
  uniform convergence on $C(\mathbb{T}^d)$, and exact Haar integral of rectangular partial sums.
* `PaperLib.FaberSchauder.card_hyperbolicLevels`, `PaperLib.FaberSchauder.hasSum_faberLevelSum`,
  `PaperLib.FaberSchauder.abs_integral_sub_faberIntegralApprox_le`,
  `PaperLib.FaberSchauder.faberIntegralApprox_eq_sum_eval`,
  `PaperLib.FaberSchauder.faberIntegralApprox_sample_count_le`: stars-and-bars cardinality,
  hyperbolic integral expansion, truncation error bound, and sparse-grid sample-count bound.
* `PaperLib.FaberSchauder.faberSeqInnerENorm_le_of_faberSeqENorm`,
  `PaperLib.FaberSchauder.faberSeqENorm_eq_sum_of_support`,
  `PaperLib.FaberSchauder.faberSeqENorm_faberCoeff_const_one`: level-wise dominance,
  finite-support reduction, and constant-function evaluation for the $s_{p, q}^r b$ norm.

## References

* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*, Springer International
  Publishing, 2018. DOI: `10.1007/978-3-319-92240-9`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer Berlin Heidelberg, 1993.
  DOI: `10.1007/978-3-662-02888-9`.
* H. Triebel, *Bases in Function Spaces, Sampling, Discrepancy, Numerical integration*,
  EMS Press, 2010. DOI: `10.4171/085`.
* H.-J. Bungartz and M. Griebel, *Sparse grids*, Acta Numerica **13** (2004), 147–269.
  DOI: `10.1017/s0962492904000182`.
* V. Barthelmann, E. Novak, and K. Ritter, *High dimensional polynomial interpolation on sparse
  grids*, Advances in Computational Mathematics **12** (2000), no. 4, 273–288.
  DOI: `10.1023/a:1018977404843`.
* W. Sickel and T. Ullrich, *Tensor products of Sobolev–Besov spaces and applications to
  approximation from the hyperbolic cross*, Journal of Approximation Theory **161** (2009),
  no. 2, 748–786. DOI: `10.1016/j.jat.2009.01.001`.
* J. Shen and L.-L. Wang, *Sparse Spectral Approximations of High-Dimensional Problems Based on
  Hyperbolic Cross*, SIAM Journal on Numerical Analysis **48** (2010), no. 3, 1087–1109.
  DOI: `10.1137/090765547`.
* M. K. Stoyanov and C. G. Webster, *A dynamically adaptive sparse grids method for quasi-optimal
  interpolation of multidimensional functions*, Computers & Mathematics with Applications **71**
  (2016), no. 11, 2449–2465. DOI: `10.1016/j.camwa.2015.12.045`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace PaperLib.FaberSchauder

/-! ### 1. Multivariate Tensorized Faber–Schauder Basis -/

/-- Multivariate tensorized Faber–Schauder basis function
$v_{\mathbf{j}, \mathbf{k}}(x) = \prod_{i} v_{j_i, k_i}(x_i)$ on `UnitAddTorus (Fin d)`. -/
noncomputable def faberBasis {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∏ i : Fin d, faberBasis1D (j i) (k i) (x i)

theorem faberBasis_def {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    faberBasis j k x = ∏ i : Fin d, faberBasis1D (j i) (k i) (x i) := by rw [faberBasis]

theorem faberBasis_nonneg {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    0 ≤ faberBasis j k x := Finset.prod_nonneg fun i _ ↦ faberBasis1D_nonneg (j i) (k i) (x i)

theorem faberBasis_le_one {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    faberBasis j k x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ faberBasis1D_nonneg (j i) (k i) (x i))
    (fun i _ ↦ faberBasis1D_le_one (j i) (k i) (x i))

/-- Every multivariate tensorized Faber–Schauder basis function is continuous on
`UnitAddTorus (Fin d)`. -/
@[fun_prop]
theorem continuous_faberBasis {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) :
    Continuous (faberBasis j k) := by unfold faberBasis; fun_prop

/-- Every multivariate tensorized Faber–Schauder basis function is Haar-integrable on
`UnitAddTorus (Fin d)`. -/
theorem integrable_faberBasis {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) :
    Integrable (faberBasis j k) :=
  (continuous_faberBasis j k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem prod_two_zpow {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ (f i) = (2 : ℝ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Exact Haar integral of a valid multivariate Faber–Schauder basis function on
`UnitAddTorus (Fin d)`: $\int_{\mathbb{T}^d} v_{\mathbf{j}, \mathbf{k}}(x)\,dx =
2^{-\sum_i (j_i + 1)}$. -/
theorem integral_faberBasis {d : ℕ} {j : Fin d → ℤ} {k : Fin d → ℕ}
    (hj : ∀ i, -1 ≤ j i) (hk : ∀ i, k i < dyadicCard (j i)) :
    ∫ x : UnitAddTorus (Fin d), faberBasis j k x = (2 : ℝ) ^ (-(∑ i : Fin d, (j i + 1))) := by
  unfold faberBasis
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod (fun i x ↦ faberBasis1D (j i) (k i) x)]
  simp_rw [fun i : Fin d ↦ integral_faberBasis1D (hj i) (hk i)]
  rw [prod_two_zpow, Finset.sum_neg_distrib]

/-! ### 2. Sample Stencils, Sample Points, and Multivariate Coefficients -/

/-- Univariate sample stencil $U_j$: `{0}` if `j < 0`, and `{0, 1, 2}` if `j ≥ 0`. -/
def stencilSet1D (j : ℤ) : Finset ℕ := if j < 0 then {0} else {0, 1, 2}

theorem stencilSet1D_def (j : ℤ) :
    stencilSet1D j = if j < 0 then {0} else {0, 1, 2} := by rw [stencilSet1D]

theorem stencilSet1D_of_neg {j : ℤ} (hj : j < 0) : stencilSet1D j = {0} := by
  simp [stencilSet1D, hj]

theorem stencilSet1D_of_nonneg {j : ℤ} (hj : 0 ≤ j) : stencilSet1D j = {0, 1, 2} := by
  simp [stencilSet1D, not_lt.mpr hj]

theorem card_stencilSet1D (j : ℤ) : (stencilSet1D j).card = if j < 0 then 1 else 3 := by
  rw [stencilSet1D]; split_ifs <;> decide

/-- Multivariate sample stencil $U_{\mathbf{j}} = \prod_i U_{j_i}$. -/
def stencilSet {d : ℕ} (j : Fin d → ℤ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ stencilSet1D (j i)

theorem stencilSet_def {d : ℕ} (j : Fin d → ℤ) :
    stencilSet j = Fintype.piFinset fun i ↦ stencilSet1D (j i) := by rw [stencilSet]

@[simp]
theorem mem_stencilSet {d : ℕ} {j : Fin d → ℤ} {l : Fin d → ℕ} :
    l ∈ stencilSet j ↔ ∀ i, l i ∈ stencilSet1D (j i) := Fintype.mem_piFinset

/-- Exact cardinality of the sample stencil: $|U_{\mathbf{j}}| = 3^{|\{i : j_i \ge 0\}|}$. -/
theorem card_stencilSet {d : ℕ} (j : Fin d → ℤ) :
    (stencilSet j).card = 3 ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card := by
  rw [stencilSet, Fintype.card_piFinset]
  have hterm : ∀ i : Fin d, (stencilSet1D (j i)).card = if 0 ≤ j i then 3 else 1 := fun i ↦ by
    rw [card_stencilSet1D]
    by_cases h : 0 ≤ j i
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- Every multivariate sample stencil has cardinality at most $3^d$. -/
theorem card_stencilSet_le {d : ℕ} (j : Fin d → ℤ) : (stencilSet j).card ≤ 3 ^ d := by
  rw [card_stencilSet]
  exact Nat.pow_le_pow_right (by norm_num) ((Finset.card_filter_le _ _).trans (by simp))

/-- Univariate sample point $2^{-j_+} (k + l / 2) \pmod 1$ on `UnitAddCircle`. -/
noncomputable def samplePoint1D (j : ℤ) (k l : ℕ) : UnitAddCircle :=
  (((2 : ℝ) ^ (-(j.toNat : ℤ)) * ((k : ℝ) + (l : ℝ) / 2) : ℝ) : UnitAddCircle)

theorem samplePoint1D_def (j : ℤ) (k l : ℕ) :
    samplePoint1D j k l =
      (((2 : ℝ) ^ (-(j.toNat : ℤ)) * ((k : ℝ) + (l : ℝ) / 2) : ℝ) : UnitAddCircle) := by
  rw [samplePoint1D]

/-- Multivariate sample point $x_{\mathbf{j}, \mathbf{k}, \mathbf{l}} \in \mathbb{T}^d$. -/
noncomputable def samplePoint {d : ℕ} (j : Fin d → ℤ) (k l : Fin d → ℕ) :
    UnitAddTorus (Fin d) :=
  fun i ↦ (((2 : ℝ) ^ (-((j i).toNat : ℤ)) * ((k i : ℝ) + (l i : ℝ) / 2) : ℝ) : UnitAddCircle)

theorem samplePoint_def {d : ℕ} (j : Fin d → ℤ) (k l : Fin d → ℕ) (i : Fin d) :
    samplePoint j k l i =
      (((2 : ℝ) ^ (-((j i).toNat : ℤ)) * ((k i : ℝ) + (l i : ℝ) / 2) : ℝ) : UnitAddCircle) := by
  rw [samplePoint]

private theorem samplePoint1D_of_neg_zero {j : ℤ} (hj : j < 0) (k : ℕ) :
    samplePoint1D j k 0 = (0 : UnitAddCircle) := by
  rw [samplePoint1D, Int.toNat_of_nonpos hj.le]
  simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul, zero_div, add_zero]
  rw [← Int.cast_natCast k, AddCircle.coe_eq_zero_iff]
  exact ⟨(k : ℤ), by simp⟩

private theorem faberCoeff1D_eq_stencil_sum (j : ℤ) (k : ℕ) (f : UnitAddCircle → ℝ) :
    faberCoeff1D j k f =
      (-(1 / 2 : ℝ)) ^ (if 0 ≤ j then 1 else 0) *
        ∑ l ∈ stencilSet1D j, (-2 : ℝ) ^ (if l = 1 then 1 else 0) * f (samplePoint1D j k l) := by
  by_cases hj : j < 0
  · have hnot : ¬ (0 : ℤ) ≤ j := not_le.mpr hj
    rw [faberCoeff1D_of_neg hj, stencilSet1D_of_neg hj,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), pow_zero, one_mul, Finset.sum_singleton,
      samplePoint1D_of_neg_zero hj]
    norm_num
  · push Not at hj
    lift j to ℕ using hj
    have h0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    rw [stencilSet1D_of_nonneg h0, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), pow_one,
      faberCoeff1D_natCast]
    have hsum :
        ∑ l ∈ ({0, 1, 2} : Finset ℕ),
            (-2 : ℝ) ^ (if l = 1 then 1 else 0) * f (samplePoint1D (j : ℤ) k l) =
          f (samplePoint1D (j : ℤ) k 0) - 2 * f (samplePoint1D (j : ℤ) k 1) +
            f (samplePoint1D (j : ℤ) k 2) := by
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
      norm_num; ring
    rw [hsum]
    have hp0 : samplePoint1D (j : ℤ) k 0 = (((k : ℝ) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle) := by
      simp only [samplePoint1D, Int.toNat_natCast, zpow_neg, zpow_natCast, Nat.cast_zero,
        div_eq_inv_mul]
      congr 1; ring
    have hp1 : samplePoint1D (j : ℤ) k 1 =
        ((((k : ℝ) + 1 / 2) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle) := by
      simp only [samplePoint1D, Int.toNat_natCast, zpow_neg, zpow_natCast, Nat.cast_one,
        div_eq_inv_mul]
    have hp2 : samplePoint1D (j : ℤ) k 2 =
        ((((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j : ℝ) : UnitAddCircle) := by
      simp only [samplePoint1D, Int.toNat_natCast, zpow_neg, zpow_natCast, div_eq_inv_mul]
      congr 1; push_cast; ring
    rw [hp0, hp1, hp2]; ring

/-- Multivariate Faber–Schauder coefficient $d_{\mathbf{j}, \mathbf{k}}(f)$ defined via the
tensorized second-difference stencil $U_{\mathbf{j}}$ and sample points
$x_{\mathbf{j}, \mathbf{k}, \mathbf{l}}$. -/
noncomputable def faberCoeff {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  (-(1 / 2 : ℝ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card *
    ∑ l ∈ stencilSet j,
      (-2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card * f (samplePoint j k l)

theorem faberCoeff_def {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℝ) :
    faberCoeff j k f =
      (-(1 / 2 : ℝ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card *
        ∑ l ∈ stencilSet j,
          (-2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card *
            f (samplePoint j k l) := by rw [faberCoeff]

@[simp]
theorem faberCoeff_zero {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) :
    faberCoeff j k (fun _ ↦ 0) = 0 := by simp [faberCoeff]

theorem faberCoeff_add {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (f g : UnitAddTorus (Fin d) → ℝ) :
    faberCoeff j k (fun x ↦ f x + g x) = faberCoeff j k f + faberCoeff j k g := by
  simp only [faberCoeff, mul_add, Finset.sum_add_distrib]

theorem faberCoeff_sub {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (f g : UnitAddTorus (Fin d) → ℝ) :
    faberCoeff j k (fun x ↦ f x - g x) = faberCoeff j k f - faberCoeff j k g := by
  simp only [faberCoeff, mul_sub, Finset.sum_sub_distrib]

theorem faberCoeff_smul {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) (c : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) :
    faberCoeff j k (fun x ↦ c * f x) = c * faberCoeff j k f := by
  simp only [faberCoeff, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem faberCoeff_sum {ι : Type*} {d : ℕ} (s : Finset ι) (j : Fin d → ℤ) (k : Fin d → ℕ)
    (F : ι → UnitAddTorus (Fin d) → ℝ) :
    faberCoeff j k (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, faberCoeff j k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [faberCoeff_add, ih]

theorem faberCoeff_zero_dim (j : Fin 0 → ℤ) (k : Fin 0 → ℕ)
    (f : UnitAddTorus (Fin 0) → ℝ) : faberCoeff j k f = f Fin.elim0 := by
  have hst : stencilSet j = {Fin.elim0} := by
    ext l; simp only [mem_stencilSet, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
  rw [faberCoeff, hst]; simp [Subsingleton.elim (samplePoint j k Fin.elim0) Fin.elim0]

private theorem card_filter_fin_succ {d : ℕ} (P : Fin (d + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (Finset.univ.filter fun i : Fin d ↦ P i.succ).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

private theorem sum_piFinset_fin_succ {d : ℕ} {α : Type*} {M : Type*} [AddCommMonoid M]
    (s : Fin (d + 1) → Finset α) (F : (Fin (d + 1) → α) → M) :
    ∑ l ∈ Fintype.piFinset s, F l =
      ∑ l₀ ∈ s 0, ∑ l' ∈ Fintype.piFinset (fun i : Fin d ↦ s i.succ),
        F (Fin.cons (α := fun _ ↦ α) l₀ l') := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun l _ ↦ (l 0, fun i ↦ l i.succ)) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Fintype.mem_piFinset] at hl
    exact Finset.mem_product.mpr ⟨hl 0, Fintype.mem_piFinset.mpr fun i ↦ hl i.succ⟩
  · intro l₁ _ l₂ _ h
    obtain ⟨h0, htail⟩ := Prod.mk.inj h
    funext i; exact Fin.cases h0 (fun i' ↦ congr_fun htail i') i
  · intro p hp
    obtain ⟨hp0, hptail⟩ := Finset.mem_product.mp hp
    rw [Fintype.mem_piFinset] at hptail
    refine ⟨Fin.cons p.1 p.2, Fintype.mem_piFinset.mpr (Fin.cases hp0 hptail), ?_⟩
    ext <;> simp
  · intro l _; congr 1; funext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i

/-- Recursive coordinate-splitting identity for multivariate Faber–Schauder coefficients:
$d_{\mathbf{j}, \mathbf{k}}(f)$ applies `faberCoeff1D` in coordinate `0` to the $d$-dimensional
Faber–Schauder coefficient in the remaining coordinates. -/
theorem faberCoeff_succ {d : ℕ} (j : Fin (d + 1) → ℤ) (k : Fin (d + 1) → ℕ)
    (f : UnitAddTorus (Fin (d + 1)) → ℝ) :
    faberCoeff j k f =
      faberCoeff1D (j 0) (k 0)
        (fun x₀ ↦ faberCoeff (j ∘ Fin.succ) (k ∘ Fin.succ)
          (fun x' ↦ f (Fin.cons (α := fun _ ↦ UnitAddCircle) x₀ x'))) := by
  rw [faberCoeff, faberCoeff1D_eq_stencil_sum, card_filter_fin_succ, pow_add, stencilSet,
    sum_piFinset_fin_succ]
  simp_rw [faberCoeff, Function.comp_apply]
  have hinner : ∀ l₀ ∈ stencilSet1D (j 0),
      ∑ l' ∈ Fintype.piFinset (fun i : Fin d ↦ stencilSet1D (j i.succ)),
          (-2 : ℝ) ^ (Finset.univ.filter fun i : Fin (d + 1) ↦
              Fin.cons (α := fun _ ↦ ℕ) l₀ l' i = 1).card *
            f (samplePoint j k (Fin.cons (α := fun _ ↦ ℕ) l₀ l')) =
        (-2 : ℝ) ^ (if l₀ = 1 then 1 else 0) *
          ∑ l' ∈ stencilSet (j ∘ Fin.succ),
            (-2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ l' i = 1).card *
              f (Fin.cons (α := fun _ ↦ UnitAddCircle) (samplePoint1D (j 0) (k 0) l₀)
                (samplePoint (j ∘ Fin.succ) (k ∘ Fin.succ) l')) := by
    intro l₀ _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hcard :
        (Finset.univ.filter fun i : Fin (d + 1) ↦
            Fin.cons (α := fun _ ↦ ℕ) l₀ l' i = 1).card =
          (if l₀ = 1 then 1 else 0) +
            (Finset.univ.filter fun i : Fin d ↦ l' i = 1).card := by
      simpa using card_filter_fin_succ (fun i : Fin (d + 1) ↦
        Fin.cons (α := fun _ ↦ ℕ) l₀ l' i = 1)
    have hpt : samplePoint j k (Fin.cons (α := fun _ ↦ ℕ) l₀ l') =
        Fin.cons (α := fun _ ↦ UnitAddCircle) (samplePoint1D (j 0) (k 0) l₀)
          (samplePoint (j ∘ Fin.succ) (k ∘ Fin.succ) l') := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcard, pow_add, hpt]; ring
  rw [Finset.sum_congr rfl hinner, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l₀ _ ↦ by ring

/-- Tensor factorization of multivariate Faber–Schauder coefficients on product functions:
$d_{\mathbf{j}, \mathbf{k}}(\prod_i g_i(x_i)) = \prod_i d_{j_i, k_i}(g_i)$. -/
theorem faberCoeff_prod {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ)
    (g : Fin d → UnitAddCircle → ℝ) :
    faberCoeff j k (fun x ↦ ∏ i : Fin d, g i (x i)) =
      ∏ i : Fin d, faberCoeff1D (j i) (k i) (g i) := by
  induction d with
  | zero => rw [faberCoeff_zero_dim]; simp
  | succ d ih =>
    rw [faberCoeff_succ, Fin.prod_univ_succ]
    have hinner : ∀ x₀ : UnitAddCircle,
        faberCoeff (j ∘ Fin.succ) (k ∘ Fin.succ)
          (fun x' ↦ ∏ i : Fin (d + 1), g i (Fin.cons (α := fun _ ↦ UnitAddCircle) x₀ x' i)) =
        (∏ i : Fin d, faberCoeff1D (j i.succ) (k i.succ) (g i.succ)) * g 0 x₀ := by
      intro x₀
      have hprod :
          (fun x' : UnitAddTorus (Fin d) ↦
            ∏ i : Fin (d + 1), g i (Fin.cons (α := fun _ ↦ UnitAddCircle) x₀ x' i)) =
          fun x' ↦ g 0 x₀ * ∏ i : Fin d, g i.succ (x' i) := by
        funext x'; rw [Fin.prod_univ_succ]; simp
      rw [hprod, faberCoeff_smul, ih (j ∘ Fin.succ) (k ∘ Fin.succ) (fun i ↦ g i.succ), mul_comm]
      rfl
    simp_rw [hinner]
    rw [faberCoeff1D_smul, mul_comm]

/-- Faber–Schauder coefficient of a constant function on `UnitAddTorus (Fin d)`. -/
theorem faberCoeff_const {d : ℕ} (j : Fin d → ℤ) (k : Fin d → ℕ) (c : ℝ) :
    faberCoeff j k (fun _ ↦ c) = if ∀ i, j i < 0 then c else 0 := by
  have hconst : (fun _ : UnitAddTorus (Fin d) ↦ c) = fun _ ↦ c * ∏ _i : Fin d, (1 : ℝ) := by
    funext _; simp
  rw [hconst, faberCoeff_smul, faberCoeff_prod (g := fun _ _ ↦ (1 : ℝ))]
  simp_rw [faberCoeff1D_const]
  by_cases h : ∀ i, j i < 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [not_lt.mpr hi₀]), mul_zero]

/-! ### 3. Rectangular Partial Sums, Uniform Convergence, and Integral Expansion -/

/-- Product set of valid spatial indices
$\mathbb{B}_{\mathbf{j}} = \prod_i \{0, \dots, 2^{(j_i)_+} - 1\}$. -/
def dyadicIndices {d : ℕ} (j : Fin d → ℤ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (dyadicCard (j i))

theorem dyadicIndices_def {d : ℕ} (j : Fin d → ℤ) :
    dyadicIndices j = Fintype.piFinset fun i ↦ Finset.range (dyadicCard (j i)) := by
  rw [dyadicIndices]

@[simp]
theorem mem_dyadicIndices {d : ℕ} {j : Fin d → ℤ} {k : Fin d → ℕ} :
    k ∈ dyadicIndices j ↔ ∀ i, k i < dyadicCard (j i) := by simp [dyadicIndices]

/-- Cardinality of $\mathbb{B}_{\mathbf{j}}$: $|\mathbb{B}_{\mathbf{j}}| = 2^{\sum_i (j_i)_+}$. -/
theorem card_dyadicIndices {d : ℕ} (j : Fin d → ℤ) :
    (dyadicIndices j).card = 2 ^ (∑ i : Fin d, (j i).toNat) := by
  rw [dyadicIndices, Fintype.card_piFinset]
  simp only [Finset.card_range, dyadicCard_def, Finset.prod_pow_eq_pow_sum]

/-- Rectangular dyadic level set $\{-1, 0, \dots, N - 1\}^d$. -/
def rectLevelSet (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) ((N : ℤ) - 1)

theorem rectLevelSet_def (d N : ℕ) :
    rectLevelSet d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) ((N : ℤ) - 1) := by
  rw [rectLevelSet]

@[simp]
theorem mem_rectLevelSet {d N : ℕ} {j : Fin d → ℤ} :
    j ∈ rectLevelSet d N ↔ ∀ i, -1 ≤ j i ∧ j i ≤ (N : ℤ) - 1 := by simp [rectLevelSet]

/-- Rectangular level-$N$ multivariate Faber–Schauder partial sum on `UnitAddTorus (Fin d)`. -/
noncomputable def faberRectPartialSum {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  ∑ j ∈ rectLevelSet d N, ∑ k ∈ dyadicIndices j, faberCoeff j k f * faberBasis j k x

theorem faberRectPartialSum_def {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    faberRectPartialSum N f x =
      ∑ j ∈ rectLevelSet d N, ∑ k ∈ dyadicIndices j, faberCoeff j k f * faberBasis j k x := by
  rw [faberRectPartialSum]

private theorem faberPartialSum1D_eq_sum_Icc (N : ℕ) (f : UnitAddCircle → ℝ)
    (x : UnitAddCircle) :
    faberPartialSum1D N f x =
      ∑ j ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) - 1), ∑ k ∈ Finset.range (dyadicCard j),
        faberCoeff1D j k f * faberBasis1D j k x := by
  have hIcc : Finset.Icc (-1 : ℤ) ((N : ℤ) - 1) =
      insert (-1 : ℤ) ((Finset.range N).map Nat.castEmbedding) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_range,
      Nat.castEmbedding_apply]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hz : z = -1
      · exact Or.inl hz
      · exact Or.inr ⟨z.toNat, by omega, Int.toNat_of_nonneg (by omega)⟩
    · rintro (rfl | ⟨n, hn, rfl⟩) <;> omega
  have hnotmem : (-1 : ℤ) ∉ (Finset.range N).map Nat.castEmbedding := by
    simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists, not_and]
    intro n _; omega
  rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_map, faberPartialSum1D_def]
  simp only [dyadicCard_neg_one, Finset.range_one, Finset.sum_singleton,
    Nat.castEmbedding_apply, dyadicCard_natCast]

theorem faberRectPartialSum_zero_dim (N : ℕ) (f : UnitAddTorus (Fin 0) → ℝ)
    (x : UnitAddTorus (Fin 0)) : faberRectPartialSum N f x = f x := by
  have hrect : rectLevelSet 0 N = {Fin.elim0} := by
    ext j; simp only [mem_rectLevelSet, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
  have hdy : dyadicIndices (Fin.elim0 : Fin 0 → ℤ) = {Fin.elim0} := by
    ext k; simp only [mem_dyadicIndices, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
  rw [faberRectPartialSum, hrect, Finset.sum_singleton, hdy, Finset.sum_singleton,
    faberCoeff_zero_dim, Subsingleton.elim x Fin.elim0]
  simp [faberBasis]

/-- Tensor-composition recurrence: the `(d + 1)`-dimensional rectangular partial sum applies the
1D partial sum in coordinate `0` to the `d`-dimensional rectangular partial sum in the remaining
coordinates. -/
theorem faberRectPartialSum_succ {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin (d + 1)) → ℝ)
    (x : UnitAddTorus (Fin (d + 1))) :
    faberRectPartialSum N f x =
      faberPartialSum1D N
        (fun y₀ ↦ faberRectPartialSum N
          (fun y' ↦ f (Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ y')) (x ∘ Fin.succ)) (x 0) := by
  rw [faberRectPartialSum, rectLevelSet, sum_piFinset_fin_succ, faberPartialSum1D_eq_sum_Icc]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  have hsplit : ∀ j' ∈ rectLevelSet d N,
      ∑ k ∈ dyadicIndices (Fin.cons (α := fun _ ↦ ℤ) j₀ j'),
          faberCoeff (Fin.cons (α := fun _ ↦ ℤ) j₀ j') k f *
            faberBasis (Fin.cons (α := fun _ ↦ ℤ) j₀ j') k x =
        ∑ k₀ ∈ Finset.range (dyadicCard j₀), ∑ k' ∈ dyadicIndices j',
          (faberCoeff1D j₀ k₀ (fun y₀ ↦
              faberCoeff j' k' (fun y' ↦ f (Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ y'))) *
            faberBasis j' k' (x ∘ Fin.succ)) * faberBasis1D j₀ k₀ (x 0) := by
    intro j' _
    rw [dyadicIndices, sum_piFinset_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [faberCoeff_succ]
    have hjc : Fin.cons (α := fun _ ↦ ℤ) j₀ j' ∘ Fin.succ = j' := funext fun _ ↦ rfl
    have hkc : Fin.cons (α := fun _ ↦ ℕ) k₀ k' ∘ Fin.succ = k' := funext fun _ ↦ rfl
    have hbas : faberBasis (Fin.cons (α := fun _ ↦ ℤ) j₀ j')
        (Fin.cons (α := fun _ ↦ ℕ) k₀ k') x =
        faberBasis1D j₀ k₀ (x 0) * faberBasis j' k' (x ∘ Fin.succ) := by
      simp only [faberBasis, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    rw [hjc, hkc, hbas]; simp only [Fin.cons_zero]; ring
  rw [show Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) ((N : ℤ) - 1)) =
    rectLevelSet d N from rfl, Finset.sum_congr rfl hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  simp_rw [← Finset.sum_mul]
  congr 1
  simp_rw [faberRectPartialSum, faberCoeff1D_sum]
  refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
  have hcomm :
      (fun y₀ : UnitAddCircle ↦
        faberCoeff j' k' (fun y' ↦ f (Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ y')) *
          faberBasis j' k' (x ∘ Fin.succ)) =
      fun y₀ ↦ faberBasis j' k' (x ∘ Fin.succ) *
        faberCoeff j' k' (fun y' ↦ f (Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ y')) :=
    funext fun _ ↦ mul_comm _ _
  rw [hcomm, faberCoeff1D_smul, mul_comm]

@[simp]
theorem faberRectPartialSum_zero {d : ℕ} (N : ℕ) (x : UnitAddTorus (Fin d)) :
    faberRectPartialSum N (fun _ ↦ 0) x = 0 := by simp [faberRectPartialSum]

theorem faberRectPartialSum_add {d : ℕ} (N : ℕ) (f g : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    faberRectPartialSum N (fun y ↦ f y + g y) x =
      faberRectPartialSum N f x + faberRectPartialSum N g x := by
  simp only [faberRectPartialSum, faberCoeff_add, add_mul, Finset.sum_add_distrib]

theorem faberRectPartialSum_sub {d : ℕ} (N : ℕ) (f g : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    faberRectPartialSum N (fun y ↦ f y - g y) x =
      faberRectPartialSum N f x - faberRectPartialSum N g x := by
  simp only [faberRectPartialSum, faberCoeff_sub, sub_mul, Finset.sum_sub_distrib]

theorem faberRectPartialSum_smul {d : ℕ} (N : ℕ) (c : ℝ) (f : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    faberRectPartialSum N (fun y ↦ c * f y) x = c * faberRectPartialSum N f x := by
  simp only [faberRectPartialSum, faberCoeff_smul, mul_assoc, ← Finset.mul_sum]

@[fun_prop]
theorem continuous_faberRectPartialSum {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℝ) :
    Continuous (faberRectPartialSum N f) := by unfold faberRectPartialSum; fun_prop

/-- Uniform contraction of rectangular multivariate Faber–Schauder partial sums:
$\|S_N^{\otimes d} f\|_\infty \le \|f\|_\infty$. -/
theorem abs_faberRectPartialSum_le {d : ℕ} (N : ℕ) {f : UnitAddTorus (Fin d) → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (x : UnitAddTorus (Fin d)) : |faberRectPartialSum N f x| ≤ M := by
  induction d with
  | zero => rw [faberRectPartialSum_zero_dim]; exact hM x
  | succ d ih =>
    rw [faberRectPartialSum_succ]
    exact abs_faberPartialSum1D_le N (fun y₀ ↦
      ih (fun y' ↦ hM (Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ y')) (x ∘ Fin.succ)) (x 0)

/-- Quantitative modulus-of-continuity bound for rectangular multivariate Faber–Schauder
partial sums: if $|f(s) - f(t)| \le \varepsilon$ whenever $\|s - t\|_\infty \le 2^{-N}$ on
$[0, 1]^d$, then $|S_N^{\otimes d} f(x) - f(x)| \le d \varepsilon$. -/
theorem abs_faberRectPartialSum_sub_le {d : ℕ} (N : ℕ) {f : UnitAddTorus (Fin d) → ℝ} {ε : ℝ}
    (hmod : ∀ s t : Fin d → ℝ, (∀ i, s i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, |s i - t i| ≤ (1 : ℝ) / (2 : ℝ) ^ N) →
      |f (fun i ↦ (s i : UnitAddCircle)) - f (fun i ↦ (t i : UnitAddCircle))| ≤ ε)
    (x : UnitAddTorus (Fin d)) : |faberRectPartialSum N f x - f x| ≤ (d : ℝ) * ε := by
  induction d with
  | zero => rw [faberRectPartialSum_zero_dim, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  | succ d ih =>
    rw [faberRectPartialSum_succ]
    have hx_eq : x = Fin.cons (α := fun _ ↦ UnitAddCircle) (x 0) (x ∘ Fin.succ) := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    let g₁ : UnitAddCircle → ℝ := fun y₀ ↦
      faberRectPartialSum N (fun y' ↦ f (Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ y'))
        (x ∘ Fin.succ)
    let g₂ : UnitAddCircle → ℝ :=
      fun y₀ ↦ f (Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ (x ∘ Fin.succ))
    have hsplit : faberPartialSum1D N g₁ (x 0) - f x =
        faberPartialSum1D N (fun y₀ ↦ g₁ y₀ - g₂ y₀) (x 0) +
          (faberPartialSum1D N g₂ (x 0) - g₂ (x 0)) := by
      rw [faberPartialSum1D_sub, show g₂ (x 0) = f x by simp [g₂, ← hx_eq]]; ring
    rw [hsplit]
    have hterm1 : |faberPartialSum1D N (fun y₀ ↦ g₁ y₀ - g₂ y₀) (x 0)| ≤ (d : ℝ) * ε := by
      refine abs_faberPartialSum1D_le N (fun y₀ ↦ ?_) (x 0)
      let t₀ : ℝ := (AddCircle.equivIco (1 : ℝ) 0 y₀ : ℝ)
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := by
        have h := (AddCircle.equivIco (1 : ℝ) 0 y₀).2; exact ⟨h.1, by linarith [h.2]⟩
      have ht₀_eq : (t₀ : UnitAddCircle) = y₀ := by simp [t₀]
      refine ih (fun s t hs ht hst ↦ ?_) (x ∘ Fin.succ)
      have h1 := hmod (Fin.cons (α := fun _ ↦ ℝ) t₀ s) (Fin.cons (α := fun _ ↦ ℝ) t₀ t)
        (Fin.cases ht₀_mem hs) (Fin.cases ht₀_mem ht) (Fin.cases (by simp) hst)
      have heq1 : (fun i : Fin (d + 1) ↦ ((Fin.cons (α := fun _ ↦ ℝ) t₀ s i : ℝ) : UnitAddCircle)) =
          Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ (fun i : Fin d ↦ (s i : UnitAddCircle)) := by
        funext i; refine Fin.cases (by simpa using ht₀_eq) (fun _ ↦ rfl) i
      have heq2 : (fun i : Fin (d + 1) ↦ ((Fin.cons (α := fun _ ↦ ℝ) t₀ t i : ℝ) : UnitAddCircle)) =
          Fin.cons (α := fun _ ↦ UnitAddCircle) y₀ (fun i : Fin d ↦ (t i : UnitAddCircle)) := by
        funext i; refine Fin.cases (by simpa using ht₀_eq) (fun _ ↦ rfl) i
      rwa [heq1, heq2] at h1
    have hterm2 : |faberPartialSum1D N g₂ (x 0) - g₂ (x 0)| ≤ ε := by
      let t' : Fin d → ℝ := fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (x i.succ) : ℝ)
      have ht'_mem : ∀ i, t' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
        have h := (AddCircle.equivIco (1 : ℝ) 0 (x i.succ)).2; exact ⟨h.1, by linarith [h.2]⟩
      have ht'_eq : (fun i : Fin d ↦ (t' i : UnitAddCircle)) = x ∘ Fin.succ := by
        funext i; simp [t']
      refine abs_faberPartialSum1D_sub_le N (fun s hs t ht hst ↦ ?_) (x 0)
      have h2 := hmod (Fin.cons (α := fun _ ↦ ℝ) s t') (Fin.cons (α := fun _ ↦ ℝ) t t')
        (Fin.cases hs ht'_mem) (Fin.cases ht ht'_mem) (Fin.cases hst fun _ ↦ by simp)
      have heq1 : (fun i : Fin (d + 1) ↦ ((Fin.cons (α := fun _ ↦ ℝ) s t' i : ℝ) : UnitAddCircle)) =
          Fin.cons (α := fun _ ↦ UnitAddCircle) (s : UnitAddCircle) (x ∘ Fin.succ) := by
        funext i; refine Fin.cases rfl (fun i' ↦ by simpa using congr_fun ht'_eq i') i
      have heq2 : (fun i : Fin (d + 1) ↦ ((Fin.cons (α := fun _ ↦ ℝ) t t' i : ℝ) : UnitAddCircle)) =
          Fin.cons (α := fun _ ↦ UnitAddCircle) (t : UnitAddCircle) (x ∘ Fin.succ) := by
        funext i; refine Fin.cases rfl (fun i' ↦ by simpa using congr_fun ht'_eq i') i
      rwa [heq1, heq2] at h2
    calc |faberPartialSum1D N (fun y₀ ↦ g₁ y₀ - g₂ y₀) (x 0) +
          (faberPartialSum1D N g₂ (x 0) - g₂ (x 0))|
        ≤ |faberPartialSum1D N (fun y₀ ↦ g₁ y₀ - g₂ y₀) (x 0)| +
            |faberPartialSum1D N g₂ (x 0) - g₂ (x 0)| := abs_add_le _ _
      _ ≤ (d : ℝ) * ε + ε := add_le_add hterm1 hterm2
      _ = ((d + 1 : ℕ) : ℝ) * ε := by push_cast; ring

/-- **Multivariate uniform Faber–Schauder convergence**: for every continuous function
$f \in C(\mathbb{T}^d)$, the rectangular partial sums `faberRectPartialSum N f` converge
uniformly to `f` as $N \to \infty$. -/
theorem tendstoUniformly_faberRectPartialSum {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) :
    TendstoUniformly (fun N ↦ faberRectPartialSum N f) f Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hlift : Continuous (fun t : Fin d → ℝ ↦ f fun i ↦ (t i : UnitAddCircle)) :=
    hf.comp (continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i))
  have huc := hK.uniformContinuousOn_of_continuous hlift.continuousOn
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / ((d : ℝ) + 1))
    (div_pos hε hd1)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun N hN x ↦ ?_⟩
  have hmesh : (1 : ℝ) / (2 : ℝ) ^ N < δ := by
    have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : 1 / δ < (2 : ℝ) ^ N := lt_trans (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)) hpow
    rw [div_lt_iff₀ hδ_pos] at h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    linarith
  have hbound : |faberRectPartialSum N f x - f x| ≤ (d : ℝ) * (ε / ((d : ℝ) + 1)) := by
    refine abs_faberRectPartialSum_sub_le N (fun s t hs ht hst ↦ ?_) x
    have hdist : dist s t < δ :=
      (dist_pi_lt_iff hδ_pos).mpr fun i ↦ by rw [Real.dist_eq]; exact lt_of_le_of_lt (hst i) hmesh
    have hlt := hδ s (fun i _ ↦ hs i) t (fun i _ ↦ ht i) hdist
    rw [Real.dist_eq] at hlt; exact hlt.le
  rw [Real.dist_eq, abs_sub_comm]
  have hstrict : (d : ℝ) * (ε / ((d : ℝ) + 1)) < ε := by
    calc (d : ℝ) * (ε / ((d : ℝ) + 1)) = ((d : ℝ) / ((d : ℝ) + 1)) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hd1).mpr (by linarith)) hε
      _ = ε := one_mul ε
  exact lt_of_le_of_lt hbound hstrict

/-- Exact Haar integral of the level-$N$ rectangular Faber–Schauder partial sum. -/
theorem integral_faberRectPartialSum {d : ℕ} (N : ℕ) (f : UnitAddTorus (Fin d) → ℝ) :
    ∫ x : UnitAddTorus (Fin d), faberRectPartialSum N f x =
      ∑ j ∈ rectLevelSet d N, ∑ k ∈ dyadicIndices j,
        faberCoeff j k f * (2 : ℝ) ^ (-(∑ i : Fin d, (j i + 1))) := by
  unfold faberRectPartialSum
  have hint_outer : ∀ j ∈ rectLevelSet d N, Integrable
      (fun x ↦ ∑ k ∈ dyadicIndices j, faberCoeff j k f * faberBasis j k x) := fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (integrable_faberBasis j k).const_mul _
  rw [integral_finsetSum (f := fun j x ↦ ∑ k ∈ dyadicIndices j, faberCoeff j k f * faberBasis j k x)
    (rectLevelSet d N) hint_outer]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum (f := fun k x ↦ faberCoeff j k f * faberBasis j k x)
    (dyadicIndices j) fun k _ ↦ (integrable_faberBasis j k).const_mul _]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_const_mul, integral_faberBasis (fun i ↦ (mem_rectLevelSet.mp hj i).1)
    (mem_dyadicIndices.mp hk)]

/-! ### 4. Hyperbolic Level Sets, Cardinality Bounds, and Integral Truncation -/

/-- Hyperbolic level set $\mathcal{V}_\ell = \{\mathbf{j} \in \mathbb{N}_{-1}^d :
\sum_{i=1}^d (j_i + 1) = \ell\}$. -/
def hyperbolicLevels (d ℓ : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) (ℓ : ℤ)).filter fun j ↦
    ∑ i : Fin d, (j i + 1) = (ℓ : ℤ)

theorem hyperbolicLevels_def (d ℓ : ℕ) :
    hyperbolicLevels d ℓ =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) (ℓ : ℤ)).filter fun j ↦
        ∑ i : Fin d, (j i + 1) = (ℓ : ℤ) := by rw [hyperbolicLevels]

@[simp]
theorem mem_hyperbolicLevels {d ℓ : ℕ} {j : Fin d → ℤ} :
    j ∈ hyperbolicLevels d ℓ ↔ (∀ i, -1 ≤ j i) ∧ ∑ i : Fin d, (j i + 1) = (ℓ : ℤ) := by
  simp only [hyperbolicLevels, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ⟨h1 i, ?_⟩, h2⟩⟩
  have hle : j i + 1 ≤ ∑ m : Fin d, (j m + 1) :=
    Finset.single_le_sum (f := fun m ↦ j m + 1) (fun m _ ↦ by linarith [h1 m]) (Finset.mem_univ i)
  omega

/-- Hyperbolic index set $\mathcal{W}_\ell = \{(\mathbf{j}, \mathbf{k}) :
\mathbf{j} \in \mathcal{V}_\ell, \mathbf{k} \in \mathbb{B}_{\mathbf{j}}\}$. -/
def hyperbolicIndexSet (d ℓ : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℕ)) :=
  (hyperbolicLevels d ℓ).biUnion fun j ↦
    (dyadicIndices j).map ⟨fun k ↦ (j, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩

theorem hyperbolicIndexSet_def (d ℓ : ℕ) :
    hyperbolicIndexSet d ℓ =
      (hyperbolicLevels d ℓ).biUnion fun j ↦
        (dyadicIndices j).map ⟨fun k ↦ (j, k), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
  rw [hyperbolicIndexSet]

@[simp]
theorem mem_hyperbolicIndexSet {d ℓ : ℕ} {p : (Fin d → ℤ) × (Fin d → ℕ)} :
    p ∈ hyperbolicIndexSet d ℓ ↔ p.1 ∈ hyperbolicLevels d ℓ ∧ p.2 ∈ dyadicIndices p.1 := by
  simp only [hyperbolicIndexSet, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, k, hk, h⟩; cases h; exact ⟨hj, hk⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

theorem sum_hyperbolicIndexSet {M : Type*} [AddCommMonoid M] (d ℓ : ℕ)
    (g : (Fin d → ℤ) × (Fin d → ℕ) → M) :
    ∑ p ∈ hyperbolicIndexSet d ℓ, g p =
      ∑ j ∈ hyperbolicLevels d ℓ, ∑ k ∈ dyadicIndices j, g (j, k) := by
  rw [hyperbolicIndexSet, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_map]; rfl
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map] at hp₁ hp₂
    obtain ⟨k₁, _, h₁⟩ := hp₁; obtain ⟨k₂, _, h₂⟩ := hp₂
    have h := h₁.trans h₂.symm
    exact hne (Prod.mk.inj h).1

theorem card_hyperbolicIndexSet (d ℓ : ℕ) :
    (hyperbolicIndexSet d ℓ).card = ∑ j ∈ hyperbolicLevels d ℓ, (dyadicIndices j).card := by
  simpa using sum_hyperbolicIndexSet d ℓ (fun _ ↦ (1 : ℕ))

private def natCompositions (d ℓ : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (ℓ + 1)).filter fun a ↦ ∑ i : Fin d, a i = ℓ

private theorem mem_natCompositions {d ℓ : ℕ} {a : Fin d → ℕ} :
    a ∈ natCompositions d ℓ ↔ ∑ i : Fin d, a i = ℓ := by
  simp only [natCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hle : a i ≤ ∑ m : Fin d, a m :=
    Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem card_natCompositions_succ (d ℓ : ℕ) :
    (natCompositions (d + 1) ℓ).card = Nat.choose (ℓ + d) d := by
  induction d generalizing ℓ with
  | zero =>
    have h : natCompositions 1 ℓ = {fun _ ↦ ℓ} := by
      ext a; simp only [mem_natCompositions, Fin.sum_univ_one, Finset.mem_singleton]
      exact ⟨fun ha ↦ funext fun i ↦ by fin_cases i; exact ha, fun ha ↦ by rw [ha]⟩
    rw [h, Finset.card_singleton, Nat.choose_zero_right]
  | succ d ih =>
    induction ℓ with
    | zero =>
      have h : natCompositions (d + 2) 0 = {fun _ ↦ 0} := by
        ext a
        simp only [mem_natCompositions, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
          Finset.mem_singleton]
        exact ⟨fun ha ↦ funext ha, fun ha i ↦ by rw [ha]⟩
      rw [h, Finset.card_singleton, zero_add, Nat.choose_self]
    | succ ℓ ihℓ =>
      have hpart : (natCompositions (d + 2) (ℓ + 1)).card =
          ((natCompositions (d + 2) (ℓ + 1)).filter fun a ↦ a 0 = 0).card +
            ((natCompositions (d + 2) (ℓ + 1)).filter fun a ↦ ¬ a 0 = 0).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hS₀ : ((natCompositions (d + 2) (ℓ + 1)).filter fun a ↦ a 0 = 0).card =
          (natCompositions (d + 1) (ℓ + 1)).card := by
        refine Finset.card_bij (fun a _ i ↦ a i.succ) ?_ ?_ ?_
        · intro a ha
          obtain ⟨ha1, ha0⟩ := Finset.mem_filter.mp ha
          rw [mem_natCompositions] at ha1 ⊢; rw [Fin.sum_univ_succ, ha0, zero_add] at ha1; exact ha1
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
          funext i; exact Fin.cases (by rw [h1, h2]) (fun i' ↦ congr_fun heq i') i
        · intro b hb
          rw [mem_natCompositions] at hb
          exact ⟨Fin.cons 0 b, Finset.mem_filter.mpr
            ⟨mem_natCompositions.mpr (by rw [Fin.sum_univ_succ]; simpa using hb), rfl⟩,
            funext fun _ ↦ rfl⟩
      have hS₁ : ((natCompositions (d + 2) (ℓ + 1)).filter fun a ↦ ¬ a 0 = 0).card =
          (natCompositions (d + 2) ℓ).card := by
        refine Finset.card_bij (fun a _ ↦ Fin.cons (a 0 - 1) (fun i ↦ a i.succ)) ?_ ?_ ?_
        · intro a ha
          obtain ⟨ha1, ha0⟩ := Finset.mem_filter.mp ha
          rw [mem_natCompositions] at ha1 ⊢; rw [Fin.sum_univ_succ] at ha1 ⊢
          simp only [Fin.cons_zero, Fin.cons_succ]; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
          have h0 : a₁ 0 - 1 = a₂ 0 - 1 := by simpa using congr_fun heq 0
          funext i; exact Fin.cases (by omega) (fun i' ↦ by simpa using congr_fun heq i'.succ) i
        · intro b hb
          rw [mem_natCompositions] at hb
          refine ⟨Fin.cons (b 0 + 1) (fun i ↦ b i.succ),
            Finset.mem_filter.mpr ⟨mem_natCompositions.mpr ?_, by simp⟩, ?_⟩
          · rw [Fin.sum_univ_succ] at hb ⊢; simp only [Fin.cons_zero, Fin.cons_succ]; omega
          · funext i; refine Fin.cases (by simp) (fun _ ↦ by simp) i
      rw [hpart, hS₀, hS₁, ih (ℓ + 1), ihℓ]
      have hchoose : Nat.choose ((ℓ + d + 1) + 1) (d + 1) =
          Nat.choose (ℓ + d + 1) d + Nat.choose (ℓ + d + 1) (d + 1) := Nat.choose_succ_succ _ _
      have heq1 : ℓ + 1 + (d + 1) = (ℓ + d + 1) + 1 := by omega
      have heq2 : ℓ + 1 + d = ℓ + d + 1 := by omega
      have heq3 : ℓ + (d + 1) = ℓ + d + 1 := by omega
      rw [heq1, heq2, heq3, hchoose]

/-- Stars-and-bars cardinality of the hyperbolic level set:
$|\mathcal{V}_\ell| = \binom{\ell + d - 1}{d - 1}$ for every $d \ge 1$ and $\ell \in \mathbb{N}$. -/
theorem card_hyperbolicLevels {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    (hyperbolicLevels d ℓ).card = Nat.choose (ℓ + d - 1) (d - 1) := by
  have hbij : (hyperbolicLevels d ℓ).card = (natCompositions d ℓ).card := by
    refine Finset.card_bij (fun j _ i ↦ (j i + 1).toNat) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_hyperbolicLevels.mp hj
      rw [mem_natCompositions]
      have hcast : ((∑ i : Fin d, (j i + 1).toNat : ℕ) : ℤ) = (ℓ : ℤ) := by
        rw [Nat.cast_sum]
        have hterm : ∀ i : Fin d, (((j i + 1).toNat : ℕ) : ℤ) = j i + 1 :=
          fun i ↦ Int.toNat_of_nonneg (by linarith [hj1 i])
        simpa [hterm] using hj2
      exact Int.ofNat.inj hcast
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (mem_hyperbolicLevels.mp hj₁).1; have h2 := (mem_hyperbolicLevels.mp hj₂).1
      funext i
      have hi' : (((j₁ i + 1).toNat : ℕ) : ℤ) = (((j₂ i + 1).toNat : ℕ) : ℤ) :=
        congrArg Nat.cast (congr_fun heq i)
      rw [Int.toNat_of_nonneg (by linarith [h1 i]), Int.toNat_of_nonneg (by linarith [h2 i])] at hi'
      omega
    · intro a ha
      rw [mem_natCompositions] at ha
      refine ⟨fun i ↦ (a i : ℤ) - 1, mem_hyperbolicLevels.mpr ⟨fun i ↦ by omega, ?_⟩,
        funext fun i ↦ by rw [sub_add_cancel]; exact Int.toNat_natCast (a i)⟩
      have : ∑ i : Fin d, ((a i : ℤ) - 1 + 1) = ∑ i : Fin d, (a i : ℤ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this, ← Nat.cast_sum, ha]
  rw [hbij]
  cases d with
  | zero => omega
  | succ d' => simpa [Nat.add_sub_cancel] using card_natCompositions_succ d' ℓ

private theorem sum_toNat_add_card_nonneg {d ℓ : ℕ} {j : Fin d → ℤ}
    (hj : j ∈ hyperbolicLevels d ℓ) :
    (∑ i : Fin d, (j i).toNat) + (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card = ℓ := by
  obtain ⟨hj1, hj2⟩ := mem_hyperbolicLevels.mp hj
  have hcast : (((∑ i : Fin d, (j i).toNat) +
      (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card : ℕ) : ℤ) = (ℓ : ℤ) := by
    rw [Nat.cast_add, Nat.cast_sum, Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin d, ((j i).toNat : ℤ) + ((if 0 ≤ j i then 1 else 0 : ℕ) : ℤ) =
        j i + 1 := fun i ↦ by
      by_cases h : 0 ≤ j i
      · simp [h, Int.toNat_of_nonneg h]
      · have heq : j i = -1 := by linarith [hj1 i]
        simp [heq]
    simp_rw [hterm]; exact hj2
  exact Int.ofNat.inj hcast

/-- Upper bound on the hyperbolic index set cardinality:
$|\mathcal{W}_\ell| \le 2^\ell |\mathcal{V}_\ell|$. -/
theorem card_hyperbolicIndexSet_le (d ℓ : ℕ) :
    (hyperbolicIndexSet d ℓ).card ≤ 2 ^ ℓ * (hyperbolicLevels d ℓ).card := by
  rw [card_hyperbolicIndexSet, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [card_dyadicIndices]
  have hsum := sum_toNat_add_card_nonneg hj
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Lower bound on the hyperbolic index set cardinality:
$2^\ell |\mathcal{V}_\ell| \le 2^d |\mathcal{W}_\ell|$. -/
theorem le_card_hyperbolicIndexSet (d ℓ : ℕ) :
    2 ^ ℓ * (hyperbolicLevels d ℓ).card ≤ 2 ^ d * (hyperbolicIndexSet d ℓ).card := by
  rw [card_hyperbolicIndexSet, Finset.mul_sum, mul_comm (2 ^ ℓ), ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [card_dyadicIndices, ← pow_add]
  have hsum := sum_toNat_add_card_nonneg hj
  have hcard : (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card ≤ d :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem pow_le_factorial_mul_choose (m ℓ : ℕ) :
    ℓ ^ m ≤ Nat.factorial m * Nat.choose (ℓ + m) m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.add_succ, Nat.succ_descFactorial_succ, mul_comm (ℓ + m + 1)]
    exact Nat.mul_le_mul ih (by omega)

private theorem factorial_mul_choose_le_pow (m ℓ : ℕ) :
    Nat.factorial m * Nat.choose (ℓ + m) m ≤ (ℓ + m) ^ m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow (ℓ + m) m

/-- Polynomial lower bound on $|\mathcal{V}_\ell|$:
$\ell^{d - 1} / (d - 1)! \le |\mathcal{V}_\ell|$ for $d \ge 1$. -/
theorem pow_div_factorial_le_card_hyperbolicLevels {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    (ℓ : ℝ) ^ (d - 1) / (Nat.factorial (d - 1) : ℝ) ≤ ((hyperbolicLevels d ℓ).card : ℝ) := by
  rw [card_hyperbolicLevels hd ℓ,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))), mul_comm]
  have h := pow_le_factorial_mul_choose (d - 1) ℓ
  rw [show ℓ + (d - 1) = ℓ + d - 1 by omega] at h; exact_mod_cast h

/-- Polynomial upper bound on $|\mathcal{V}_\ell|$:
$|\mathcal{V}_\ell| \le (\ell + d - 1)^{d - 1} / (d - 1)!$ for $d \ge 1$. -/
theorem card_hyperbolicLevels_le_pow_div_factorial {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) :
    ((hyperbolicLevels d ℓ).card : ℝ) ≤
      ((ℓ + d - 1 : ℕ) : ℝ) ^ (d - 1) / (Nat.factorial (d - 1) : ℝ) := by
  rw [card_hyperbolicLevels hd ℓ,
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (d - 1))), mul_comm]
  have h := factorial_mul_choose_le_pow (d - 1) ℓ
  rw [show ℓ + (d - 1) = ℓ + d - 1 by omega] at h; exact_mod_cast h

/-- Polynomial upper bound $|\mathcal{V}_\ell| \le d^{d - 1} \ell^{d - 1}$ for $d \ge 1$ and
$\ell \ge 1$. -/
theorem card_hyperbolicLevels_le_mul_pow {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    ((hyperbolicLevels d ℓ).card : ℝ) ≤ (d : ℝ) ^ (d - 1) * (ℓ : ℝ) ^ (d - 1) := by
  have hfac : (1 : ℝ) ≤ (Nat.factorial (d - 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (d - 1))
  have hle : ((ℓ + d - 1 : ℕ) : ℝ) ≤ (d : ℝ) * (ℓ : ℝ) := by
    have hnat : ℓ + d - 1 ≤ d * ℓ := by
      have : (d - 1) * 1 ≤ (d - 1) * ℓ := Nat.mul_le_mul_left (d - 1) hℓ
      have hd_mul : d * ℓ = ℓ + (d - 1) * ℓ := by
        cases d with | zero => omega | succ d' => simp [Nat.succ_mul, add_comm]
      omega
    exact_mod_cast hnat
  calc ((hyperbolicLevels d ℓ).card : ℝ)
      ≤ ((ℓ + d - 1 : ℕ) : ℝ) ^ (d - 1) / (Nat.factorial (d - 1) : ℝ) :=
        card_hyperbolicLevels_le_pow_div_factorial hd ℓ
    _ ≤ ((ℓ + d - 1 : ℕ) : ℝ) ^ (d - 1) := div_le_self (by positivity) hfac
    _ ≤ ((d : ℝ) * (ℓ : ℝ)) ^ (d - 1) := pow_le_pow_left₀ (by positivity) hle (d - 1)
    _ = (d : ℝ) ^ (d - 1) * (ℓ : ℝ) ^ (d - 1) := mul_pow _ _ _

/-- Level-$\ell$ hyperbolic integral contribution
$J'_\ell f = 2^{-\ell} \sum_{(\mathbf{j}, \mathbf{k}) \in \mathcal{W}_\ell}
d_{\mathbf{j}, \mathbf{k}}(f)$. -/
noncomputable def faberLevelSum (d ℓ : ℕ) (f : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, faberCoeff p.1 p.2 f

theorem faberLevelSum_def (d ℓ : ℕ) (f : UnitAddTorus (Fin d) → ℝ) :
    faberLevelSum d ℓ f =
      (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, faberCoeff p.1 p.2 f := by
  rw [faberLevelSum]

/-- Level-$L$ hierarchical Faber–Schauder integral approximation
$J_L f = \sum_{\ell = 0}^L J'_\ell f$. -/
noncomputable def faberIntegralApprox (d L : ℕ) (f : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), faberLevelSum d ℓ f

theorem faberIntegralApprox_def (d L : ℕ) (f : UnitAddTorus (Fin d) → ℝ) :
    faberIntegralApprox d L f =
      ∑ ℓ ∈ Finset.range (L + 1),
        (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, faberCoeff p.1 p.2 f := by
  simp only [faberIntegralApprox, faberLevelSum]

private theorem abs_faberLevelSum_le (d ℓ : ℕ) (f : UnitAddTorus (Fin d) → ℝ) :
    |faberLevelSum d ℓ f| ≤
      (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, |faberCoeff p.1 p.2 f| := by
  rw [faberLevelSum, abs_mul, abs_of_nonneg (zpow_nonneg zero_le_two _)]
  gcongr; exact Finset.abs_sum_le_sum_abs _ _

private theorem tendsto_integral_faberRectPartialSum {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f) :
    Tendsto (fun N ↦ ∫ x : UnitAddTorus (Fin d), faberRectPartialSum N f x)
      Filter.atTop (𝓝 (∫ x : UnitAddTorus (Fin d), f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp (tendstoUniformly_faberRectPartialSum hf) (ε / 2) (half_pos hε))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have hint_f : Integrable f :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_N : Integrable (faberRectPartialSum N f) :=
    (continuous_faberRectPartialSum N f).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hint_N hint_f]
  have hle : |∫ x : UnitAddTorus (Fin d), (faberRectPartialSum N f x - f x)| ≤ ε / 2 :=
    (abs_integral_le_integral_abs).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
        (ae_of_all _ fun x ↦ by
          have hx := hN₀ N hN x; rw [Real.dist_eq, abs_sub_comm] at hx; exact hx.le)).trans_eq <| by
        have hvol : (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 1 := by
          rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, Measure.pi_univ]; simp
        rw [integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]
  linarith

private theorem pairwiseDisjoint_hyperbolicLevels (d : ℕ) (S : Finset ℕ) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (hyperbolicLevels d) := fun _ _ _ _ hne ↦ by
  rw [Function.onFun, Finset.disjoint_left]
  intro j h1 h2
  exact hne
    (Int.ofNat.inj ((mem_hyperbolicLevels.mp h1).2.symm.trans (mem_hyperbolicLevels.mp h2).2))

private theorem abs_integral_rect_sub_approx_le {d : ℕ} (f : UnitAddTorus (Fin d) → ℝ) (N : ℕ) :
    |(∫ x : UnitAddTorus (Fin d), faberRectPartialSum N f x) - faberIntegralApprox d N f| ≤
      ∑ ℓ ∈ Finset.Icc (N + 1) (d * N),
        (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, |faberCoeff p.1 p.2 f| := by
  rw [integral_faberRectPartialSum, faberIntegralApprox]
  let g : (Fin d → ℤ) → ℝ := fun j ↦
    (2 : ℝ) ^ (-(∑ i : Fin d, (j i + 1))) * ∑ k ∈ dyadicIndices j, faberCoeff j k f
  have hrect_eq :
      ∑ j ∈ rectLevelSet d N, ∑ k ∈ dyadicIndices j,
          faberCoeff j k f * (2 : ℝ) ^ (-(∑ i : Fin d, (j i + 1))) =
        ∑ j ∈ rectLevelSet d N, g j :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let U : Finset (Fin d → ℤ) := (Finset.range (N + 1)).biUnion (hyperbolicLevels d)
  have happrox_eq : ∑ ℓ ∈ Finset.range (N + 1), faberLevelSum d ℓ f = ∑ j ∈ U, g j := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_hyperbolicLevels d _)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [faberLevelSum, sum_hyperbolicIndexSet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [g, (mem_hyperbolicLevels.mp hj).2]
  have hU_sub : U ⊆ rectLevelSet d N := by
    intro j hj
    obtain ⟨ℓ, hℓ, hjℓ⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hge, hsum⟩ := mem_hyperbolicLevels.mp hjℓ
    rw [Finset.mem_range] at hℓ
    refine mem_rectLevelSet.mpr fun i ↦ ⟨hge i, ?_⟩
    have hle : j i + 1 ≤ ∑ m : Fin d, (j m + 1) :=
      Finset.single_le_sum (f := fun m ↦ j m + 1) (fun m _ ↦ by linarith [hge m])
        (Finset.mem_univ i)
    omega
  rw [hrect_eq, happrox_eq, ← Finset.sum_sdiff hU_sub, add_sub_cancel_right]
  let V : Finset (Fin d → ℤ) := (Finset.Icc (N + 1) (d * N)).biUnion (hyperbolicLevels d)
  have hsdiff_sub : rectLevelSet d N \ U ⊆ V := by
    intro j hj
    obtain ⟨hjr, hnotU⟩ := Finset.mem_sdiff.mp hj
    have hge : ∀ i, -1 ≤ j i := fun i ↦ (mem_rectLevelSet.mp hjr i).1
    have hle : ∀ i, j i + 1 ≤ (N : ℤ) := fun i ↦ by linarith [(mem_rectLevelSet.mp hjr i).2]
    set ℓ : ℕ := (∑ i : Fin d, (j i + 1)).toNat
    have hℓ_eq : (ℓ : ℤ) = ∑ i : Fin d, (j i + 1) :=
      Int.toNat_of_nonneg (Finset.sum_nonneg fun i _ ↦ by linarith [hge i])
    have hjℓ : j ∈ hyperbolicLevels d ℓ := mem_hyperbolicLevels.mpr ⟨hge, hℓ_eq.symm⟩
    have hℓ_gt : N + 1 ≤ ℓ := by
      by_contra hlt; push Not at hlt
      exact hnotU (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_range.mpr hlt, hjℓ⟩)
    have hℓ_le : ℓ ≤ d * N := by
      have hsum_le : ∑ i : Fin d, (j i + 1) ≤ ∑ _i : Fin d, (N : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ hle i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      exact Int.ofNat_le.mp (by push_cast; linarith)
    exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ_gt, hℓ_le⟩, hjℓ⟩
  calc |∑ j ∈ rectLevelSet d N \ U, g j|
      ≤ ∑ j ∈ rectLevelSet d N \ U, |g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ V, |g j| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub (fun _ _ _ ↦ abs_nonneg _)
    _ = ∑ ℓ ∈ Finset.Icc (N + 1) (d * N), ∑ j ∈ hyperbolicLevels d ℓ, |g j| :=
        Finset.sum_biUnion (pairwiseDisjoint_hyperbolicLevels d _)
    _ ≤ ∑ ℓ ∈ Finset.Icc (N + 1) (d * N),
          (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, |faberCoeff p.1 p.2 f| := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        rw [sum_hyperbolicIndexSet, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hpos : 0 ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_nonneg zero_le_two _
        simp only [g, (mem_hyperbolicLevels.mp hj).2, abs_mul, abs_of_nonneg hpos]
        gcongr; exact Finset.abs_sum_le_sum_abs _ _

/-- **Hierarchical Faber–Schauder integral expansion**: if $f \in C(\mathbb{T}^d)$ has
absolutely summable hyperbolic integral series, then $\sum_{\ell = 0}^\infty J'_\ell f =
\int_{\mathbb{T}^d} f(x)\,dx$. -/
theorem hasSum_faberLevelSum {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f)
    (hs : Summable fun ℓ : ℕ ↦
      (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, |faberCoeff p.1 p.2 f|) :
    HasSum (fun ℓ : ℕ ↦ faberLevelSum d ℓ f) (∫ x : UnitAddTorus (Fin d), f x) := by
  have hs_lvl : Summable (fun ℓ : ℕ ↦ faberLevelSum d ℓ f) :=
    Summable.of_norm_bounded hs fun ℓ ↦ by simpa [Real.norm_eq_abs] using abs_faberLevelSum_le d ℓ f
  have happrox_tendsto :
      Tendsto (fun N ↦ faberIntegralApprox d N f) Filter.atTop
        (𝓝 (∑' ℓ : ℕ, faberLevelSum d ℓ f)) :=
    hs_lvl.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  let a : ℕ → ℝ := fun ℓ ↦
    (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, |faberCoeff p.1 p.2 f|
  have ha_nonneg : ∀ ℓ, 0 ≤ a ℓ := fun ℓ ↦
    mul_nonneg (zpow_nonneg zero_le_two _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have htail_zero :
      Tendsto (fun N ↦ (∑' ℓ, a ℓ) - ∑ ℓ ∈ Finset.range (N + 1), a ℓ) Filter.atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' ℓ, a ℓ)).sub
      (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    rwa [sub_self] at h
  have hdiff_tendsto :
      Tendsto (fun N ↦ (∫ x : UnitAddTorus (Fin d), faberRectPartialSum N f x) -
          faberIntegralApprox d N f) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) htail_zero
    rw [Real.norm_eq_abs]
    have h1 := abs_integral_rect_sub_approx_le f N
    have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Icc (N + 1) (d * N)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
    have h2 := hs.sum_le_tsum (Finset.range (N + 1) ∪ Finset.Icc (N + 1) (d * N))
      (fun ℓ _ ↦ ha_nonneg ℓ)
    rw [Finset.sum_union hdisj] at h2
    linarith
  have h0 : (∫ x : UnitAddTorus (Fin d), f x) - (∑' ℓ : ℕ, faberLevelSum d ℓ f) = 0 :=
    tendsto_nhds_unique
      ((tendsto_integral_faberRectPartialSum hf).sub happrox_tendsto) hdiff_tendsto
  rw [sub_eq_zero.mp h0]
  exact hs_lvl.hasSum

/-- **Hyperbolic integral truncation error bound**: under absolute summability of the hyperbolic
Faber–Schauder integral series, the truncation error $|I_d f - J_L f|$ is bounded by the tail sum
over levels $\ell \ge L + 1$. -/
theorem abs_integral_sub_faberIntegralApprox_le {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Continuous f)
    (hs : Summable fun ℓ : ℕ ↦
      (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, |faberCoeff p.1 p.2 f|)
    (L : ℕ) :
    |(∫ x : UnitAddTorus (Fin d), f x) - faberIntegralApprox d L f| ≤
      ∑' m : ℕ, (2 : ℝ) ^ (-((m + L + 1 : ℕ) : ℤ)) *
        ∑ p ∈ hyperbolicIndexSet d (m + L + 1), |faberCoeff p.1 p.2 f| := by
  let b : ℕ → ℝ := fun ℓ ↦ faberLevelSum d ℓ f
  let a : ℕ → ℝ := fun ℓ ↦
    (2 : ℝ) ^ (-(ℓ : ℤ)) * ∑ p ∈ hyperbolicIndexSet d ℓ, |faberCoeff p.1 p.2 f|
  have hhas : HasSum b (∫ x : UnitAddTorus (Fin d), f x) := hasSum_faberLevelSum hf hs
  have hs_lvl : Summable b := hhas.summable
  have hsplit := hs_lvl.sum_add_tsum_nat_add (L + 1)
  rw [hhas.tsum_eq] at hsplit
  have hdiff : (∫ x : UnitAddTorus (Fin d), f x) - faberIntegralApprox d L f =
      ∑' m : ℕ, b (m + (L + 1)) := by
    rw [← hsplit, faberIntegralApprox_def]; exact add_sub_cancel_left _ _
  have hs_abs : Summable (fun m : ℕ ↦ |b (m + (L + 1))|) :=
    (summable_nat_add_iff (L + 1)).mpr hs_lvl.abs
  have hs_shift : Summable (fun m : ℕ ↦ a (m + (L + 1))) := (summable_nat_add_iff (L + 1)).mpr hs
  have htsum_le : |∑' m : ℕ, b (m + (L + 1))| ≤ ∑' m : ℕ, a (m + (L + 1)) := by
    have hnorm : ‖∑' m : ℕ, b (m + (L + 1))‖ ≤ ∑' m : ℕ, ‖b (m + (L + 1))‖ :=
      norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hs_abs)
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans
      (hs_abs.tsum_le_tsum (fun m ↦ abs_faberLevelSum_le d (m + (L + 1)) f) hs_shift)
  rw [hdiff]
  refine htsum_le.trans_eq (tsum_congr fun m ↦ ?_)
  simp only [a, Nat.cast_add, add_assoc]

/-! ### 5. Sample-Count Bound and Explicit Quadrature Representation for `J_L` -/

/-- Finite index set of all sample triples $(\mathbf{j}, \mathbf{k}, \mathbf{l})$ entering the
level-$L$ hierarchical integral approximation $J_L$. -/
def hyperbolicSampleSet (d L : ℕ) :
    Finset ((Fin d → ℤ) × (Fin d → ℕ) × (Fin d → ℕ)) :=
  (Finset.range (L + 1)).biUnion fun ℓ ↦
    (hyperbolicLevels d ℓ).biUnion fun j ↦
      (dyadicIndices j).biUnion fun k ↦
        (stencilSet j).map ⟨fun l ↦ (j, k, l), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩

theorem hyperbolicSampleSet_def (d L : ℕ) :
    hyperbolicSampleSet d L =
      (Finset.range (L + 1)).biUnion fun ℓ ↦
        (hyperbolicLevels d ℓ).biUnion fun j ↦
          (dyadicIndices j).biUnion fun k ↦
            (stencilSet j).map
              ⟨fun l ↦ (j, k, l), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩ := by
  rw [hyperbolicSampleSet]

/-- Explicit quadrature weight attached to a sample triple $(\mathbf{j}, \mathbf{k}, \mathbf{l})$
in the expansion of $J_L f$. -/
noncomputable def faberIntegralApproxWeight {d : ℕ} (j : Fin d → ℤ) (l : Fin d → ℕ) : ℝ :=
  (2 : ℝ) ^ (-(∑ i : Fin d, (j i + 1))) *
    (-(1 / 2 : ℝ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card *
    (-2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card

theorem faberIntegralApproxWeight_def {d : ℕ} (j : Fin d → ℤ) (l : Fin d → ℕ) :
    faberIntegralApproxWeight j l =
      (2 : ℝ) ^ (-(∑ i : Fin d, (j i + 1))) *
        (-(1 / 2 : ℝ)) ^ (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card *
        (-2 : ℝ) ^ (Finset.univ.filter fun i : Fin d ↦ l i = 1).card := by
  rw [faberIntegralApproxWeight]

private theorem sum_hyperbolicSampleSet {M : Type*} [AddCommMonoid M] (d L : ℕ)
    (G : (Fin d → ℤ) × (Fin d → ℕ) × (Fin d → ℕ) → M) :
    ∑ q ∈ hyperbolicSampleSet d L, G q =
      ∑ ℓ ∈ Finset.range (L + 1), ∑ j ∈ hyperbolicLevels d ℓ, ∑ k ∈ dyadicIndices j,
        ∑ l ∈ stencilSet j, G (j, k, l) := by
  rw [hyperbolicSampleSet, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_biUnion]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_map]; rfl
      · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
        simp only [Finset.mem_map] at hq₁ hq₂
        obtain ⟨l₁, _, h₁⟩ := hq₁; obtain ⟨l₂, _, h₂⟩ := hq₂
        exact hne (Prod.mk.inj (Prod.mk.inj (h₁.trans h₂.symm)).2).1
    · intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
      simp only [Finset.mem_biUnion, Finset.mem_map] at hq₁ hq₂
      obtain ⟨k₁, _, l₁, _, h₁⟩ := hq₁; obtain ⟨k₂, _, l₂, _, h₂⟩ := hq₂
      exact hne (Prod.mk.inj (h₁.trans h₂.symm)).1
  · intro ℓ₁ _ ℓ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro q hq₁ hq₂
    simp only [Finset.mem_biUnion, Finset.mem_map] at hq₁ hq₂
    obtain ⟨j₁, hj₁, k₁, _, l₁, _, h₁⟩ := hq₁; obtain ⟨j₂, hj₂, k₂, _, l₂, _, h₂⟩ := hq₂
    have hj_eq : j₁ = j₂ := (Prod.mk.inj (h₁.trans h₂.symm)).1
    subst hj_eq
    exact hne (Int.ofNat.inj ((mem_hyperbolicLevels.mp hj₁).2.symm.trans
      (mem_hyperbolicLevels.mp hj₂).2))

/-- Explicit finite linear combination representation of $J_L f$ in terms of point evaluations
of $f$ at `samplePoint`. -/
theorem faberIntegralApprox_eq_sum_eval (d L : ℕ) (f : UnitAddTorus (Fin d) → ℝ) :
    faberIntegralApprox d L f =
      ∑ q ∈ hyperbolicSampleSet d L,
        faberIntegralApproxWeight q.1 q.2.2 * f (samplePoint q.1 q.2.1 q.2.2) := by
  rw [sum_hyperbolicSampleSet, faberIntegralApprox]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [faberLevelSum, sum_hyperbolicIndexSet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [faberCoeff, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [faberIntegralApproxWeight, (mem_hyperbolicLevels.mp hj).2]; ring

/-- Exact cardinality of `hyperbolicSampleSet d L`. -/
theorem card_hyperbolicSampleSet_eq (d L : ℕ) :
    (hyperbolicSampleSet d L).card =
      ∑ ℓ ∈ Finset.range (L + 1), ∑ j ∈ hyperbolicLevels d ℓ,
        (dyadicIndices j).card * (stencilSet j).card := by
  have h := sum_hyperbolicSampleSet d L (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h; exact h

private theorem two_pow_mul_card_dyadic_mul_stencil {d ℓ : ℕ} {j : Fin d → ℤ}
    (hj : j ∈ hyperbolicLevels d ℓ) :
    2 ^ d * ((dyadicIndices j).card * (stencilSet j).card) ≤ 3 ^ d * 2 ^ ℓ := by
  rw [card_dyadicIndices, card_stencilSet]
  set r : ℕ := (Finset.univ.filter fun i : Fin d ↦ 0 ≤ j i).card
  have hr_le : r ≤ d := (Finset.card_filter_le _ _).trans (by simp)
  have hsum : (∑ i : Fin d, (j i).toNat) + r = ℓ := sum_toNat_add_card_nonneg hj
  have h2d : 2 ^ d = 2 ^ (d - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel hr_le]
  have h3d : 3 ^ d = 3 ^ (d - r) * 3 ^ r := by rw [← pow_add, Nat.sub_add_cancel hr_le]
  calc 2 ^ d * (2 ^ (∑ i : Fin d, (j i).toNat) * 3 ^ r)
      = 2 ^ (d - r) * 3 ^ r * (2 ^ (∑ i : Fin d, (j i).toNat) * 2 ^ r) := by rw [h2d]; ring
    _ = 2 ^ (d - r) * 3 ^ r * 2 ^ ℓ := by rw [← pow_add, hsum]
    _ ≤ 3 ^ (d - r) * 3 ^ r * 2 ^ ℓ := by gcongr; norm_num
    _ = 3 ^ d * 2 ^ ℓ := by rw [← h3d]

private theorem sum_two_pow_range_le (L : ℕ) :
    ∑ ℓ ∈ Finset.range (L + 1), 2 ^ ℓ ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- **Sample-complexity bound for $J_L$**: for $d \ge 1$ and $L \ge d - 1$, the total number of
function-evaluation entries entering $J_L f$ satisfies
$\sum_{\ell = 0}^L \sum_{\mathbf{j} \in \mathcal{V}_\ell} |\mathbb{B}_{\mathbf{j}}|
|U_{\mathbf{j}}| \le 3^d L^{d - 1} 2^L$. -/
theorem faberIntegralApprox_sample_count_le {d L : ℕ} (hd : 1 ≤ d) (hL : d - 1 ≤ L) :
    ∑ ℓ ∈ Finset.range (L + 1), ∑ j ∈ hyperbolicLevels d ℓ,
        (dyadicIndices j).card * (stencilSet j).card ≤
      3 ^ d * L ^ (d - 1) * 2 ^ L := by
  set S := ∑ ℓ ∈ Finset.range (L + 1), ∑ j ∈ hyperbolicLevels d ℓ,
    (dyadicIndices j).card * (stencilSet j).card
  have hstep1 : 2 ^ d * Nat.factorial (d - 1) * S ≤
      3 ^ d * ∑ ℓ ∈ Finset.range (L + 1), (ℓ + d - 1) ^ (d - 1) * 2 ^ ℓ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hinner : 2 ^ d * ∑ j ∈ hyperbolicLevels d ℓ, (dyadicIndices j).card * (stencilSet j).card ≤
        (hyperbolicLevels d ℓ).card * (3 ^ d * 2 ^ ℓ) := by
      rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦ two_pow_mul_card_dyadic_mul_stencil hj
    have hchoose : Nat.factorial (d - 1) * (hyperbolicLevels d ℓ).card ≤ (ℓ + d - 1) ^ (d - 1) := by
      rw [card_hyperbolicLevels hd ℓ]
      have h := factorial_mul_choose_le_pow (d - 1) ℓ
      rwa [show ℓ + (d - 1) = ℓ + d - 1 by omega] at h
    calc 2 ^ d * Nat.factorial (d - 1) *
            ∑ j ∈ hyperbolicLevels d ℓ, (dyadicIndices j).card * (stencilSet j).card
        = Nat.factorial (d - 1) *
            (2 ^ d * ∑ j ∈ hyperbolicLevels d ℓ, (dyadicIndices j).card * (stencilSet j).card) := by
          ring
      _ ≤ (Nat.factorial (d - 1) * (hyperbolicLevels d ℓ).card) * (3 ^ d * 2 ^ ℓ) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ hinner
      _ ≤ 3 ^ d * ((ℓ + d - 1) ^ (d - 1) * 2 ^ ℓ) := by
          have := Nat.mul_le_mul_right (3 ^ d * 2 ^ ℓ) hchoose; linarith
  have hstep2 : ∑ ℓ ∈ Finset.range (L + 1), (ℓ + d - 1) ^ (d - 1) * 2 ^ ℓ ≤
      2 ^ d * L ^ (d - 1) * 2 ^ L := by
    calc ∑ ℓ ∈ Finset.range (L + 1), (ℓ + d - 1) ^ (d - 1) * 2 ^ ℓ
        ≤ ∑ ℓ ∈ Finset.range (L + 1), (2 * L) ^ (d - 1) * 2 ^ ℓ :=
          Finset.sum_le_sum fun ℓ hℓ ↦ Nat.mul_le_mul_right _
            (Nat.pow_le_pow_left (by have := Finset.mem_range.mp hℓ; omega) _)
      _ = (2 * L) ^ (d - 1) * ∑ ℓ ∈ Finset.range (L + 1), 2 ^ ℓ := by rw [← Finset.mul_sum]
      _ ≤ (2 * L) ^ (d - 1) * 2 ^ (L + 1) := Nat.mul_le_mul_left _ (sum_two_pow_range_le L)
      _ = 2 ^ (d - 1) * 2 * L ^ (d - 1) * 2 ^ L := by rw [mul_pow, pow_succ]; ring
      _ = 2 ^ d * L ^ (d - 1) * 2 ^ L := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hcancel : Nat.factorial (d - 1) * S ≤ 3 ^ d * L ^ (d - 1) * 2 ^ L :=
    Nat.le_of_mul_le_mul_left
      (by calc 2 ^ d * (Nat.factorial (d - 1) * S) = 2 ^ d * Nat.factorial (d - 1) * S := by ring
            _ ≤ 3 ^ d * (2 ^ d * L ^ (d - 1) * 2 ^ L) :=
                le_trans hstep1 (Nat.mul_le_mul_left _ hstep2)
            _ = 2 ^ d * (3 ^ d * L ^ (d - 1) * 2 ^ L) := by ring) (by positivity)
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos (d - 1))) hcancel

/-- Corollary: `hyperbolicSampleSet d L` has cardinality at most $3^d L^{d - 1} 2^L$ for
$d \ge 1$ and $L \ge d - 1$. -/
theorem card_hyperbolicSampleSet_le {d L : ℕ} (hd : 1 ≤ d) (hL : d - 1 ≤ L) :
    (hyperbolicSampleSet d L).card ≤ 3 ^ d * L ^ (d - 1) * 2 ^ L := by
  rw [card_hyperbolicSampleSet_eq]; exact faberIntegralApprox_sample_count_le hd hL

/-! ### 6. Mixed-Smoothness Sequence Space `s_{p,q}^r b` Extended Norm -/

/-- Inner $\ell^p(\mathbb{B}_{\mathbf{j}})$ extended norm of a Faber–Schauder coefficient sequence
at level $\mathbf{j}$. -/
noncomputable def faberSeqInnerENorm {d : ℕ} (p : ℝ≥0∞)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℤ) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ k ∈ dyadicIndices j, ENNReal.ofReal |lam j k|
  else (∑ k ∈ dyadicIndices j, (ENNReal.ofReal |lam j k|) ^ p.toReal) ^ (1 / p.toReal)

theorem faberSeqInnerENorm_def {d : ℕ} (p : ℝ≥0∞)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℤ) :
    faberSeqInnerENorm p lam j =
      if p = ⊤ then ⨆ k ∈ dyadicIndices j, ENNReal.ofReal |lam j k|
      else (∑ k ∈ dyadicIndices j, (ENNReal.ofReal |lam j k|) ^ p.toReal) ^ (1 / p.toReal) := by
  rw [faberSeqInnerENorm]

theorem faberSeqInnerENorm_eq_zero_of_forall {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0)
    {lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ} {j : Fin d → ℤ}
    (h0 : ∀ k ∈ dyadicIndices j, lam j k = 0) : faberSeqInnerENorm p lam j = 0 := by
  rw [faberSeqInnerENorm]; split_ifs with htop
  · exact le_antisymm (iSup₂_le fun k hk ↦ by simp [h0 k hk]) bot_le
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [h0 k hk, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp_pos],
      ENNReal.zero_rpow_of_pos (div_pos one_pos hp_pos)]

theorem faberSeqInnerENorm_zero {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) (j : Fin d → ℤ) :
    faberSeqInnerENorm p (fun _ _ ↦ 0) j = 0 :=
  faberSeqInnerENorm_eq_zero_of_forall hp fun _ _ ↦ rfl

theorem faberSeqInnerENorm_smul {d : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) (j : Fin d → ℤ) :
    faberSeqInnerENorm p (fun j' k' ↦ c * lam j' k') j =
      ENNReal.ofReal |c| * faberSeqInnerENorm p lam j := by
  rw [faberSeqInnerENorm, faberSeqInnerENorm]; split_ifs with htop
  · simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_iSup]
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp htop
    simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
      ENNReal.rpow_rpow_inv hp_pos.ne']

/-- Dyadic smoothness weight $2^{|\mathbf{j}|_1 (r - 1 / p)}$ (with $1 / \infty := 0$) in
`ℝ≥0∞`. -/
noncomputable def faberSeqWeight (d : ℕ) (r : ℝ) (p : ℝ≥0∞) (j : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) * (r - if p = ⊤ then 0 else 1 / p.toReal)))

theorem faberSeqWeight_def (d : ℕ) (r : ℝ) (p : ℝ≥0∞) (j : Fin d → ℤ) :
    faberSeqWeight d r p j =
      ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, ((j i).natAbs : ℝ)) *
        (r - if p = ⊤ then 0 else 1 / p.toReal))) := by rw [faberSeqWeight]

/-- Sequence-space extended norm $\|\lambda\|_{s_{p, q}^r b} \in [0, \infty]$ on
$\mathbb{N}_{-1}^d$-indexed Faber–Schauder coefficient arrays. -/
noncomputable def faberSeqENorm (d : ℕ) (r : ℝ) (p q : ℝ≥0∞)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) : ℝ≥0∞ :=
  if q = ⊤ then
    ⨆ j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i}, faberSeqWeight d r p j.1 * faberSeqInnerENorm p lam j.1
  else
    (∑' j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i},
      (faberSeqWeight d r p j.1 * faberSeqInnerENorm p lam j.1) ^ q.toReal) ^ (1 / q.toReal)

theorem faberSeqENorm_def (d : ℕ) (r : ℝ) (p q : ℝ≥0∞)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) :
    faberSeqENorm d r p q lam =
      if q = ⊤ then
        ⨆ j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i},
          faberSeqWeight d r p j.1 * faberSeqInnerENorm p lam j.1
      else
        (∑' j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i},
          (faberSeqWeight d r p j.1 * faberSeqInnerENorm p lam j.1) ^ q.toReal) ^
            (1 / q.toReal) := by
  rw [faberSeqENorm]

theorem faberSeqENorm_zero {d : ℕ} {r : ℝ} {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) :
    faberSeqENorm d r p q (fun _ _ ↦ 0) = 0 := by
  rw [faberSeqENorm]; simp_rw [faberSeqInnerENorm_zero hp, mul_zero]; split_ifs with htop
  · simp
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq htop
    simp_rw [ENNReal.zero_rpow_of_pos hq_pos, tsum_zero]
    exact ENNReal.zero_rpow_of_pos (div_pos one_pos hq_pos)

theorem faberSeqENorm_smul {d : ℕ} {r : ℝ} {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (c : ℝ)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) :
    faberSeqENorm d r p q (fun j k ↦ c * lam j k) =
      ENNReal.ofReal |c| * faberSeqENorm d r p q lam := by
  rw [faberSeqENorm, faberSeqENorm]; simp_rw [faberSeqInnerENorm_smul hp c]; split_ifs with htop
  · rw [ENNReal.mul_iSup]; exact iSup_congr fun _ ↦ by ring
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq htop
    have hterm : ∀ j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i},
        (faberSeqWeight d r p j.1 * (ENNReal.ofReal |c| * faberSeqInnerENorm p lam j.1)) ^
          q.toReal = (ENNReal.ofReal |c|) ^ q.toReal *
          (faberSeqWeight d r p j.1 * faberSeqInnerENorm p lam j.1) ^ q.toReal := fun j ↦ by
      rw [← mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      show (1 : ℝ) / q.toReal = q.toReal⁻¹ from one_div _, ENNReal.rpow_rpow_inv hq_pos.ne']

/-- Each weighted dyadic level $\ell^p$ norm is bounded by the full $s_{p, q}^r b$ extended norm. -/
theorem faberSeqInnerENorm_le_of_faberSeqENorm {d : ℕ} {r : ℝ} {p q : ℝ≥0∞} (hq : q ≠ 0)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) {j : Fin d → ℤ} (hj : ∀ i, -1 ≤ j i) :
    faberSeqWeight d r p j * faberSeqInnerENorm p lam j ≤ faberSeqENorm d r p q lam := by
  rw [faberSeqENorm]; split_ifs with htop
  · exact le_iSup (fun j' : {j : Fin d → ℤ // ∀ i, -1 ≤ j i} ↦
      faberSeqWeight d r p j'.1 * faberSeqInnerENorm p lam j'.1) ⟨j, hj⟩
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq htop
    have hle := le_tsum (f := fun j' : {j : Fin d → ℤ // ∀ i, -1 ≤ j i} ↦
      (faberSeqWeight d r p j'.1 * faberSeqInnerENorm p lam j'.1) ^ q.toReal) ⟨j, hj⟩
    calc faberSeqWeight d r p j * faberSeqInnerENorm p lam j
        = ((faberSeqWeight d r p j * faberSeqInnerENorm p lam j) ^ q.toReal) ^ (1 / q.toReal) := by
          rw [show (1 : ℝ) / q.toReal = q.toReal⁻¹ from one_div _,
            ENNReal.rpow_rpow_inv hq_pos.ne']
      _ ≤ (∑' j' : {j : Fin d → ℤ // ∀ i, -1 ≤ j i},
            (faberSeqWeight d r p j'.1 * faberSeqInnerENorm p lam j'.1) ^ q.toReal) ^
            (1 / q.toReal) := ENNReal.rpow_le_rpow hle (by positivity)

/-- Finite-support reduction of `faberSeqENorm` for finite $q \in (0, \infty)$. -/
theorem faberSeqENorm_eq_sum_of_support {d : ℕ} {r : ℝ} {p q : ℝ≥0∞}
    (hp : p ≠ 0) (hq : q ≠ 0) (hq_top : q ≠ ⊤)
    (lam : (Fin d → ℤ) → (Fin d → ℕ) → ℝ)
    (S : Finset {j : Fin d → ℤ // ∀ i, -1 ≤ j i})
    (hsupp : ∀ j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i}, j ∉ S →
      ∀ k ∈ dyadicIndices j.1, lam j.1 k = 0) :
    faberSeqENorm d r p q lam =
      (∑ j ∈ S, (faberSeqWeight d r p j.1 * faberSeqInnerENorm p lam j.1) ^ q.toReal) ^
        (1 / q.toReal) := by
  rw [faberSeqENorm, ite_eq_right_iff.mpr (fun h ↦ absurd h hq_top)]; congr 1
  refine tsum_eq_sum fun j hj ↦ by
    rw [faberSeqInnerENorm_eq_zero_of_forall hp (hsupp j hj), mul_zero,
      ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq hq_top)]

/-- Non-vacuity witness: the constant function $1$ on `UnitAddTorus (Fin d)` has finite, strictly
positive $s_{p, q}^r b$ extended norm equal to $2^{d (r - 1 / p)}$ for all
$p, q \in (0, \infty]$. -/
theorem faberSeqENorm_faberCoeff_const_one (d : ℕ) (r : ℝ) {p q : ℝ≥0∞}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    faberSeqENorm d r p q (fun j k ↦ faberCoeff j k (fun _ ↦ 1)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * (r - if p = ⊤ then 0 else 1 / p.toReal))) := by
  let j₀ : {j : Fin d → ℤ // ∀ i, -1 ≤ j i} := ⟨fun _ ↦ -1, fun _ ↦ le_rfl⟩
  have hnot_neg : ∀ j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i}, j ≠ j₀ → ¬ ∀ i : Fin d, j.1 i < 0 :=
    fun j hj hall ↦
      hj (Subtype.ext (funext fun i ↦ by have := j.2 i; have := hall i; dsimp [j₀]; omega))
  have hinner_j₀ : faberSeqInnerENorm p (fun j k ↦ faberCoeff j k (fun _ ↦ 1)) j₀.1 = 1 := by
    have hdy : dyadicIndices j₀.1 = {fun _ ↦ 0} := by
      ext k; simp only [mem_dyadicIndices, j₀, dyadicCard_neg_one, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨fun hk ↦ funext hk, fun hk i ↦ by rw [hk]⟩
    have hval : faberCoeff j₀.1 (fun _ ↦ 0) (fun _ ↦ 1) = 1 := by rw [faberCoeff_const]; simp [j₀]
    rw [faberSeqInnerENorm, hdy]; split_ifs <;> simp [hval]
  have hw_j₀ : faberSeqWeight d r p j₀.1 =
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * (r - if p = ⊤ then 0 else 1 / p.toReal))) := by
    simp [faberSeqWeight, j₀]
  by_cases hq_top : q = ⊤
  · rw [faberSeqENorm, ite_eq_left_iff.mpr (fun h ↦ absurd hq_top h)]
    refine le_antisymm (iSup_le fun j ↦ ?_) ?_
    · by_cases hj : j = j₀
      · subst hj; rw [hinner_j₀, mul_one, hw_j₀]
      · have hz := faberSeqInnerENorm_eq_zero_of_forall hp
          (lam := fun j k ↦ faberCoeff j k fun _ ↦ 1) (j := j.1) fun k _ ↦ by
            rw [faberCoeff_const]; simp [hnot_neg j hj]
        rw [hz, mul_zero]; exact bot_le
    · rw [← hw_j₀, ← mul_one (faberSeqWeight d r p j₀.1), ← hinner_j₀]
      exact le_iSup (fun j : {j : Fin d → ℤ // ∀ i, -1 ≤ j i} ↦
        faberSeqWeight d r p j.1 *
          faberSeqInnerENorm p (fun j k ↦ faberCoeff j k (fun _ ↦ 1)) j.1) j₀
  · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq hq_top
    rw [faberSeqENorm_eq_sum_of_support hp hq hq_top _ {j₀}]
    · rw [Finset.sum_singleton, hinner_j₀, mul_one, hw_j₀,
        show (1 : ℝ) / q.toReal = q.toReal⁻¹ from one_div _, ENNReal.rpow_rpow_inv hq_pos.ne']
    · intro j hj k _; rw [faberCoeff_const]; simp [hnot_neg j (by simpa using hj)]

end PaperLib.FaberSchauder
