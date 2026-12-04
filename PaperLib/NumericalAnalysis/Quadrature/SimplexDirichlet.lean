module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Standard Simplices, Dirichlet Monomial Integrals, and Affine Simplex Transfers

Dimension-general Lebesgue measure and integration theory on the standard $n$-simplex
$\Delta^n = \{x \in \mathbb{R}^n : x_i \ge 0,\; \sum_{i=0}^{n-1} x_i \le 1\}$ and arbitrary
non-degenerate affine $n$-simplices in $\mathbb{R}^n$.

## Main declarations

* `Quadrature.stdSimplexSet`: the standard $n$-simplex in `Fin n → ℝ`, with `stdSimplexSet_def`,
  `mem_stdSimplexSet_iff`, `zero_mem_stdSimplexSet`, `nonempty_stdSimplexSet`,
  `convex_stdSimplexSet`, `isClosed_stdSimplexSet`, `isCompact_stdSimplexSet`, and
  `measurableSet_stdSimplexSet`.
* `Quadrature.barycentricLift`: the affine barycentric coordinate map
  $x \mapsto (1 - \sum_i x_i, x_0, \dots, x_{n-1}) \in \mathbb{R}^{n+1}$, with
  `barycentricLift_def`, `barycentricLift_zero`, `barycentricLift_succ`,
  `sum_barycentricLift`, and `mem_stdSimplexSet_iff_nonneg_barycentricLift`.
* `Quadrature.intervalIntegral_pow_mul_one_sub_pow`: the Euler beta integral
  $\int_0^1 t^a (1 - t)^b\,dt = \frac{a!\,b!}{(a + b + 1)!}$.
* `Quadrature.setIntegral_stdSimplexSet_barycentric_prod`: Dirichlet's simplex monomial integral
  $\int_{\Delta^n} \prod_{j=0}^n \lambda_j(x)^{\alpha_j}\,dx =
  \frac{\prod_{j=0}^n \alpha_j!}{(\sum_{j=0}^n \alpha_j + n)!}$, together with
  `Quadrature.volume_real_stdSimplexSet` and `Quadrature.volume_stdSimplexSet`.
* `Quadrature.simplexEdgeLinearMap`, `Quadrature.affineSimplexMap`: affine simplex parameterization
  from $(n + 1)$ vertices in `Fin n → ℝ`, with `affineSimplexMap_image_eq_convexHull` and
  `setIntegral_image_affineSimplexMap`.
* `Quadrature.volume_real_stdSimplexSet_one`, `Quadrature.volume_real_stdSimplexSet_two`,
  `Quadrature.volume_real_stdSimplexSet_three`, and
  `Quadrature.setIntegral_stdSimplexSet_two_barycentric_mul_witness`: concrete non-vacuity
  witnesses.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Nat

namespace Quadrature

/-! ### Standard $n$-Simplex and Barycentric Coordinates -/

/-- The standard $n$-simplex $\Delta^n = \{x \in \mathbb{R}^n : x_i \ge 0,\; \sum_i x_i \le 1\}$.
-/
@[expose] def stdSimplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1}

theorem stdSimplexSet_def (n : ℕ) :
    stdSimplexSet n = {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1} := rfl

@[simp, grind =]
theorem mem_stdSimplexSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ stdSimplexSet n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1 := Iff.rfl

/-- The origin belongs to the standard $n$-simplex for every $n \in \mathbb{N}$. -/
theorem zero_mem_stdSimplexSet (n : ℕ) : (0 : Fin n → ℝ) ∈ stdSimplexSet n := by
  simp [mem_stdSimplexSet_iff]

/-- The standard $n$-simplex is nonempty for every $n \in \mathbb{N}$. -/
theorem nonempty_stdSimplexSet (n : ℕ) : (stdSimplexSet n).Nonempty :=
  ⟨0, zero_mem_stdSimplexSet n⟩

/-- The standard $n$-simplex is convex. -/
theorem convex_stdSimplexSet (n : ℕ) : Convex ℝ (stdSimplexSet n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_stdSimplexSet_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  calc a * ∑ i : Fin n, x i + b * ∑ i : Fin n, y i
      ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

/-- The standard $n$-simplex is closed in `Fin n → ℝ`. -/
theorem isClosed_stdSimplexSet (n : ℕ) : IsClosed (stdSimplexSet n) := by
  have heq : stdSimplexSet n =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩
        {x : Fin n → ℝ | ∑ i : Fin n, x i ≤ 1} := by
    ext x
    simp [mem_stdSimplexSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_le (by fun_prop : Continuous fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) continuous_const)

private lemma stdSimplexSet_subset_unitCube (n : ℕ) :
    stdSimplexSet n ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  intro x hx i _
  rw [mem_stdSimplexSet_iff] at hx
  exact ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

/-- The standard $n$-simplex is compact in `Fin n → ℝ`. -/
theorem isCompact_stdSimplexSet (n : ℕ) : IsCompact (stdSimplexSet n) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_stdSimplexSet n) (stdSimplexSet_subset_unitCube n)

/-- The standard $n$-simplex is Borel measurable in `Fin n → ℝ`. -/
theorem measurableSet_stdSimplexSet (n : ℕ) : MeasurableSet (stdSimplexSet n) :=
  (isClosed_stdSimplexSet n).measurableSet

/-- Barycentric coordinate lift $x \mapsto (1 - \sum_{i=0}^{n-1} x_i, x_0, \dots, x_{n-1})$
from `Fin n → ℝ` to `Fin (n + 1) → ℝ`. -/
@[expose] def barycentricLift {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (1 - ∑ i : Fin n, x i) x

theorem barycentricLift_def {n : ℕ} (x : Fin n → ℝ) :
    barycentricLift x = Fin.cons (1 - ∑ i : Fin n, x i) x := rfl

@[simp, grind =]
theorem barycentricLift_zero {n : ℕ} (x : Fin n → ℝ) :
    barycentricLift x 0 = 1 - ∑ i : Fin n, x i := rfl

@[simp, grind =]
theorem barycentricLift_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    barycentricLift x i.succ = x i := rfl

/-- The $(n + 1)$ barycentric coordinates of any point in `Fin n → ℝ` sum to $1$. -/
theorem sum_barycentricLift {n : ℕ} (x : Fin n → ℝ) :
    ∑ j : Fin (n + 1), barycentricLift x j = 1 := by
  rw [Fin.sum_univ_succ]
  simp [sub_add_cancel]

/-- Membership in the standard $n$-simplex is equivalent to nonnegativity of all $(n + 1)$
barycentric coordinates. -/
theorem mem_stdSimplexSet_iff_nonneg_barycentricLift {n : ℕ} {x : Fin n → ℝ} :
    x ∈ stdSimplexSet n ↔ ∀ j : Fin (n + 1), 0 ≤ barycentricLift x j := by
  rw [mem_stdSimplexSet_iff, Fin.forall_fin_succ]
  simp [sub_nonneg, and_comm]

private lemma continuous_barycentricLift (n : ℕ) :
    Continuous (barycentricLift (n := n)) := by
  refine continuous_pi fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [barycentricLift_zero]
    fun_prop
  · simp only [barycentricLift_succ]
    fun_prop

/-! ### Euler Beta Integral and Dirichlet's Simplex Monomial Formula -/

private lemma integral_one_sub_pow_zero_one (b : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ b = 1 / ((b : ℝ) + 1) := by
  have h := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ b) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  norm_num at h
  rw [h, one_div]

private lemma hasDerivAt_neg_one_sub_pow_div (b : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (b + 1)) / ((b : ℝ) + 1)) ((1 - t) ^ b) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (b + 1))
      (((b + 1 : ℕ) : ℝ) * (1 - t) ^ b * (-1)) t :=
    h1.pow (b + 1)
  have h3 : HasDerivAt (fun s : ℝ ↦ -((1 - s) ^ (b + 1)) / ((b : ℝ) + 1))
      (-(((b + 1 : ℕ) : ℝ) * (1 - t) ^ b * (-1)) / ((b : ℝ) + 1)) t :=
    (h2.neg).div_const ((b : ℝ) + 1)
  have hne : (b : ℝ) + 1 ≠ 0 := by positivity
  convert h3 using 1
  push_cast
  field_simp [hne]

/-- **Euler beta integral for natural exponents**:
$\int_0^1 t^a (1 - t)^b\,dt = \frac{a!\,b!}{(a + b + 1)!}$. -/
theorem intervalIntegral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, zero_add]
    rw [integral_one_sub_pow_zero_one, Nat.factorial_succ]
    have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hb, hb1]
  | succ a ih =>
    let u : ℝ → ℝ := fun t ↦ t ^ (a + 1)
    let u' : ℝ → ℝ := fun t ↦ ((a + 1 : ℕ) : ℝ) * t ^ a
    let v : ℝ → ℝ := fun t ↦ -((1 - t) ^ (b + 1)) / ((b : ℝ) + 1)
    let v' : ℝ → ℝ := fun t ↦ (1 - t) ^ b
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦ by
      simpa [u, u'] using (hasDerivAt_pow (a + 1) t)
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦
      hasDerivAt_neg_one_sub_pow_div b t
    have hu'_int : IntervalIntegrable u' volume 0 1 :=
      ((by fun_prop : Continuous u').intervalIntegrable _ _)
    have hv'_int : IntervalIntegrable v' volume 0 1 :=
      ((by fun_prop : Continuous v').intervalIntegrable _ _)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v]
    have hrew : (fun t : ℝ ↦ u' t * v t) =
        fun t ↦ -(((a + 1 : ℕ) : ℝ) / ((b : ℝ) + 1)) * (t ^ a * (1 - t) ^ (b + 1)) := by
      ext t
      dsimp only [u', v]
      ring
    change ∫ t in (0 : ℝ)..1, u t * v' t = _
    rw [hibp, hbnd, hrew, intervalIntegral.integral_const_mul, ih (b + 1)]
    have hden : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
    have hfac_idx : a + (b + 1) + 1 = a + 1 + b + 1 := by omega
    rw [hfac_idx, Nat.factorial_succ a, Nat.factorial_succ b] at *
    push_cast
    field_simp [hden, hb1]
    ring

private lemma finCons_mem_stdSimplexSet_iff {k : ℕ} (t : ℝ) (u : Fin k → ℝ) :
    Fin.cons t u ∈ stdSimplexSet (k + 1) ↔
      0 ≤ t ∧ (∀ i : Fin k, 0 ≤ u i) ∧ ∑ i : Fin k, u i ≤ 1 - t := by
  rw [mem_stdSimplexSet_iff, Fin.forall_fin_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨⟨ht, hu⟩, hsum⟩
    exact ⟨ht, hu, by linarith⟩
  · rintro ⟨ht, hu, hsum⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

private lemma smul_stdSimplexSet_eq {k : ℕ} {r : ℝ} (hr : 0 < r) :
    (fun y : Fin k → ℝ ↦ r • y) '' stdSimplexSet k =
      {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i : Fin k, u i ≤ r} := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_stdSimplexSet_iff] at hy
    refine ⟨fun i ↦ mul_nonneg hr.le (hy.1 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    calc r * ∑ i : Fin k, y i ≤ r * 1 := mul_le_mul_of_nonneg_left hy.2 hr.le
      _ = r := mul_one r
  · rintro ⟨hu0, husum⟩
    refine ⟨r⁻¹ • u, ?_, smul_inv_smul₀ hr.ne' u⟩
    rw [mem_stdSimplexSet_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hu0 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    calc r⁻¹ * ∑ i : Fin k, u i ≤ r⁻¹ * r :=
          mul_le_mul_of_nonneg_left husum (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'

private lemma barycentricLift_finCons_smul {k : ℕ} (t : ℝ) (y : Fin k → ℝ) :
    barycentricLift (Fin.cons t ((1 - t) • y)) =
      Fin.cons ((1 - t) * barycentricLift y 0)
        (Fin.cons t (fun i : Fin k ↦ (1 - t) * barycentricLift y i.succ)) := by
  ext j
  refine Fin.cases ?_ (fun m ↦ ?_) j
  · simp only [barycentricLift_zero, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  · refine Fin.cases ?_ (fun i ↦ ?_) m
    · rw [barycentricLift_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
    · simp

private lemma prod_barycentricLift_finCons_smul {k : ℕ} (α : Fin (k + 2) → ℕ)
    (t : ℝ) (y : Fin k → ℝ) :
    (∏ j : Fin (k + 2), (barycentricLift (Fin.cons t ((1 - t) • y)) j) ^ (α j)) =
      (t ^ (α 1) *
        (1 - t) ^ (α 0 + ∑ i : Fin k, α i.succ.succ)) *
        ∏ m : Fin (k + 1),
          (barycentricLift y m) ^ ((Fin.cons (α 0) (fun i : Fin k ↦ α i.succ.succ)) m) := by
  let β : Fin (k + 1) → ℕ := Fin.cons (α 0) (fun i : Fin k ↦ α i.succ.succ)
  rw [barycentricLift_finCons_smul, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ (f := fun m : Fin (k + 1) ↦ (barycentricLift y m) ^ (β m))]
  simp only [← Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_succ, mul_pow, pow_add,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, β]
  ring

private lemma setIntegral_image_pos_smul {k : ℕ} {r : ℝ} (hr : 0 < r)
    (S : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ) :
    ∫ u in (fun y : Fin k → ℝ ↦ r • y) '' S, g u = r ^ k * ∫ y in S, g (r • y) := by
  let ψ : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) := Homeomorph.smul (Units.mk0 r hr.ne')
  have hmap : Measure.map ψ (volume : Measure (Fin k → ℝ)) =
      ENNReal.ofReal ((r ^ k)⁻¹) • (volume : Measure (Fin k → ℝ)) := by
    have h := Measure.map_addHaar_smul (volume : Measure (Fin k → ℝ)) hr.ne'
    have hdim : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
    rw [hdim, abs_of_pos (inv_pos.mpr (pow_pos hr k))] at h
    exact h
  have hvol : (volume : Measure (Fin k → ℝ)) =
      ENNReal.ofReal (r ^ k) • Measure.map ψ (volume : Measure (Fin k → ℝ)) := by
    rw [hmap, smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hr.le k),
      mul_inv_cancel₀ (pow_ne_zero k hr.ne'), ENNReal.ofReal_one, one_smul]
  have hstep1 : ∫ u in ψ '' S, g u =
      ∫ u in ψ '' S, g u ∂(ENNReal.ofReal (r ^ k) • Measure.map ψ volume) := by
    conv_lhs => rw [hvol]
  calc ∫ u in (fun y : Fin k → ℝ ↦ r • y) '' S, g u
      = ∫ u in ψ '' S, g u := rfl
    _ = ∫ u in ψ '' S, g u ∂(ENNReal.ofReal (r ^ k) • Measure.map ψ volume) := hstep1
    _ = r ^ k * ∫ u in ψ '' S, g u ∂(Measure.map ψ volume) := by
          rw [Measure.restrict_smul, integral_smul_measure,
            ENNReal.toReal_ofReal (pow_nonneg hr.le k), smul_eq_mul]
    _ = r ^ k * ∫ y in ψ ⁻¹' (ψ '' S), g (ψ y) := by
          rw [ψ.isClosedEmbedding.measurableEmbedding.setIntegral_map]
    _ = r ^ k * ∫ y in S, g (r • y) := by
          rw [ψ.injective.preimage_image]; rfl

/-- **Dirichlet's simplex monomial integral formula**: for every $n \in \mathbb{N}$ and
multi-index $\alpha \in \mathbb{N}^{n+1}$,
\[
  \int_{\Delta^n} \prod_{j=0}^n \lambda_j(x)^{\alpha_j}\,dx
  = \frac{\prod_{j=0}^n \alpha_j!}{\left(\sum_{j=0}^n \alpha_j + n\right)!}.
\] -/
theorem setIntegral_stdSimplexSet_barycentric_prod (n : ℕ) (α : Fin (n + 1) → ℕ) :
    ∫ x in stdSimplexSet n, ∏ j : Fin (n + 1), (barycentricLift x j) ^ (α j) =
      ((∏ j : Fin (n + 1), (α j).factorial : ℕ) : ℝ) /
        (((∑ j : Fin (n + 1), α j + n).factorial : ℕ) : ℝ) := by
  induction n with
  | zero =>
    have huniv : stdSimplexSet 0 = Set.univ := by
      ext x; simp [mem_stdSimplexSet_iff]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    have hconst : (fun x : Fin 0 → ℝ ↦ ∏ j : Fin 1, (barycentricLift x j) ^ (α j)) =
        fun _ ↦ 1 := by
      ext x
      rw [Fin.prod_univ_one]
      simp
    rw [huniv, hconst, Measure.restrict_univ, integral_const]
    simp only [Measure.real, hvol, ENNReal.toReal_one, smul_eq_mul, mul_one]
    rw [Fin.prod_univ_one, Fin.sum_univ_one, add_zero]
    have hfac : ((α 0).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (div_self hfac).symm
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hemp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    let F : (Fin (k + 1) → ℝ) → ℝ :=
      fun x ↦ ∏ j : Fin (k + 2), (barycentricLift x j) ^ (α j)
    let P : Set (ℝ × (Fin k → ℝ)) :=
      {p | 0 ≤ p.1 ∧ (∀ i : Fin k, 0 ≤ p.2 i) ∧ ∑ i : Fin k, p.2 i ≤ 1 - p.1}
    have hpre : e.symm ⁻¹' stdSimplexSet (k + 1) = P := by
      ext ⟨t, u⟩
      have hsymm : e.symm (t, u) = Fin.cons t u := by
        simp [e]
      simp only [Set.mem_preimage, hsymm, finCons_mem_stdSimplexSet_iff, P, Set.mem_ofPred_eq]
    have hP_meas : MeasurableSet P := by
      rw [← hpre]
      exact e.symm.measurable (measurableSet_stdSimplexSet (k + 1))
    have hF_cont : Continuous F := by
      have hcb : Continuous (barycentricLift (n := k + 1)) := continuous_barycentricLift (k + 1)
      dsimp only [F]
      fun_prop
    have hF_int : IntegrableOn F (stdSimplexSet (k + 1)) volume :=
      hF_cont.continuousOn.integrableOn_compact (isCompact_stdSimplexSet (k + 1))
    have hP_int : IntegrableOn (fun p : ℝ × (Fin k → ℝ) ↦ F (e.symm p)) P (volume.prod volume) := by
      rw [← hpre]
      exact (hemp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF_int
    have hstep1 : ∫ x in stdSimplexSet (k + 1), F x =
        ∫ p in P, F (e.symm p) ∂(volume.prod volume) := by
      rw [← hemp.setIntegral_preimage_emb e.symm.measurableEmbedding F (stdSimplexSet (k + 1)),
        hpre]
    rw [hstep1, ← integral_indicator hP_meas, integral_prod _ (hP_int.integrable_indicator hP_meas)]
    let β : Fin (k + 1) → ℕ := Fin.cons (α 0) (fun i : Fin k ↦ α i.succ.succ)
    let B : ℕ := ∑ m : Fin (k + 1), β m
    let Iβ : ℝ := ∫ y in stdSimplexSet k, ∏ m : Fin (k + 1), (barycentricLift y m) ^ (β m)
    have hslice_ae : ∀ᵐ t : ℝ ∂volume,
        (∫ u : Fin k → ℝ, P.indicator (fun p : ℝ × (Fin k → ℝ) ↦ F (e.symm p)) (t, u)) =
          (Set.Ioo (0 : ℝ) 1).indicator (fun s : ℝ ↦ (s ^ (α 1) * (1 - s) ^ (B + k)) * Iβ) t := by
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne0, hne1] with t ht0_ne ht1_ne
      by_cases ht_oo : t ∈ Set.Ioo (0 : ℝ) 1
      · have hr : 0 < 1 - t := sub_pos.mpr ht_oo.2
        have hsec : {u : Fin k → ℝ | (t, u) ∈ P} =
            (fun y : Fin k → ℝ ↦ (1 - t) • y) '' stdSimplexSet k := by
          rw [smul_stdSimplexSet_eq hr]
          ext u
          simp [P, ht_oo.1.le]
        have hind : (fun u : Fin k → ℝ ↦
              P.indicator (fun p : ℝ × (Fin k → ℝ) ↦ F (e.symm p)) (t, u)) =
            ((fun y : Fin k → ℝ ↦ (1 - t) • y) '' stdSimplexSet k).indicator
              (fun u ↦ F (Fin.cons t u)) := by
          ext u
          have hsymm : e.symm (t, u) = Fin.cons t u := by
            simp [e]
          by_cases hu : (t, u) ∈ P
          · have hu' : u ∈ (fun y : Fin k → ℝ ↦ (1 - t) • y) '' stdSimplexSet k := by
              rw [← hsec]; exact hu
            simp [hu, hu', hsymm]
          · have hu' : u ∉ (fun y : Fin k → ℝ ↦ (1 - t) • y) '' stdSimplexSet k := by
              rw [← hsec]; exact hu
            simp [hu, hu']
        rw [hind, integral_indicator ((measurableSet_stdSimplexSet k).image_of_continuousOn_injOn
          (continuous_const_smul (1 - t)).continuousOn (smul_right_injective _ hr.ne').injOn),
          setIntegral_image_pos_smul hr]
        have hfun : (fun y : Fin k → ℝ ↦ F (Fin.cons t ((1 - t) • y))) =
            fun y ↦ (t ^ (α 1) * (1 - t) ^ B) *
              ∏ m : Fin (k + 1), (barycentricLift y m) ^ (β m) := by
          ext y
          dsimp only [F, B, β]
          rw [prod_barycentricLift_finCons_smul, Fin.sum_univ_succ]
          simp
        rw [hfun, integral_const_mul, Set.indicator_of_mem ht_oo]
        have hpow : (1 - t) ^ k * (t ^ (α 1) * (1 - t) ^ B) = t ^ (α 1) * (1 - t) ^ (B + k) := by
          rw [pow_add]; ring
        rw [← mul_assoc, hpow]
      · have hemp_sec : ∀ u : Fin k → ℝ, (t, u) ∉ P := by
          rintro u ⟨ht0, hu0, husum⟩
          have hsum_nonneg : 0 ≤ ∑ i : Fin k, u i := Finset.sum_nonneg fun i _ ↦ hu0 i
          have ht_le1 : t ≤ 1 := by linarith
          have ht_lt1 : t < 1 := lt_of_le_of_ne ht_le1 ht1_ne
          have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0_ne)
          exact ht_oo ⟨ht_pos, ht_lt1⟩
        simp [ht_oo, hemp_sec]
    rw [integral_congr_ae hslice_ae, integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const, intervalIntegral_pow_mul_one_sub_pow (α 1) (B + k)]
    have hIH : Iβ =
        ((∏ m : Fin (k + 1), (β m).factorial : ℕ) : ℝ) / (((B + k).factorial : ℕ) : ℝ) :=
      ih β
    rw [hIH]
    have hBk_ne : (((B + k).factorial : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod_eq : (α 1).factorial * (∏ m : Fin (k + 1), (β m).factorial) =
        ∏ j : Fin (k + 2), (α j).factorial := by
      dsimp only [β]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [← Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_succ]
      ring
    have hsum_eq : α 1 + (B + k) + 1 = ∑ j : Fin (k + 2), α j + (k + 1) := by
      dsimp only [B, β]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [← Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_succ]
      omega
    rw [hsum_eq, ← hprod_eq]
    push_cast
    field_simp [hBk_ne]

/-- **Lebesgue volume of the standard $n$-simplex**:
$\mathrm{vol}(\Delta^n) = 1 / n!$. -/
theorem volume_real_stdSimplexSet (n : ℕ) :
    MeasureTheory.volume.real (stdSimplexSet n) = 1 / ((n.factorial : ℕ) : ℝ) := by
  have h := setIntegral_stdSimplexSet_barycentric_prod n (fun _ ↦ 0)
  simp only [Nat.factorial_zero, Finset.sum_const_zero, zero_add] at h
  simpa using h

/-- `ENNReal` Lebesgue measure of the standard $n$-simplex:
$\mu(\Delta^n) = \mathrm{ENNReal.ofReal}(1 / n!)$. -/
theorem volume_stdSimplexSet (n : ℕ) :
    MeasureTheory.volume (stdSimplexSet n) = ENNReal.ofReal (1 / ((n.factorial : ℕ) : ℝ)) := by
  have hfin : MeasureTheory.volume (stdSimplexSet n) ≠ ⊤ :=
    (isCompact_stdSimplexSet n).measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin]
  exact congrArg ENNReal.ofReal (volume_real_stdSimplexSet n)

/-! ### Affine Simplex Parameterization and Change-of-Variables Transfer -/

/-- The edge linear map $x \mapsto \sum_{i=0}^{n-1} x_i (v_{i+1} - v_0)$ associated with
$(n + 1)$ vertices $v_0, \dots, v_n \in \mathbb{R}^n$. -/
@[expose] def simplexEdgeLinearMap {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  ∑ i : Fin n, (LinearMap.proj i).smulRight (v i.succ - v 0)

theorem simplexEdgeLinearMap_def {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) :
    simplexEdgeLinearMap v = ∑ i : Fin n, (LinearMap.proj i).smulRight (v i.succ - v 0) := rfl

@[simp, grind =]
theorem simplexEdgeLinearMap_apply {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    simplexEdgeLinearMap v x = ∑ i : Fin n, x i • (v i.succ - v 0) := by
  simp [simplexEdgeLinearMap]

/-- The affine simplex map $T_v(x) = v_0 + \sum_{i=0}^{n-1} x_i (v_{i+1} - v_0)$ sending the
standard $n$-simplex $\Delta^n$ onto the simplex with vertices $v_0, \dots, v_n$. -/
@[expose] def affineSimplexMap {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  v 0 + ∑ i : Fin n, x i • (v i.succ - v 0)

theorem affineSimplexMap_def {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) :
    affineSimplexMap v = fun x ↦ v 0 + ∑ i : Fin n, x i • (v i.succ - v 0) := rfl

@[simp, grind =]
theorem affineSimplexMap_apply {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    affineSimplexMap v x = v 0 + ∑ i : Fin n, x i • (v i.succ - v 0) := rfl

/-- Decomposition $T_v(x) = v_0 + A_v(x)$ into translation and `simplexEdgeLinearMap`. -/
theorem affineSimplexMap_eq_add_simplexEdgeLinearMap {n : ℕ}
    (v : Fin (n + 1) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    affineSimplexMap v x = v 0 + simplexEdgeLinearMap v x := by
  simp

/-- Barycentric representation $T_v(x) = \sum_{j=0}^n \lambda_j(x) v_j$. -/
theorem affineSimplexMap_eq_sum_barycentricLift {n : ℕ}
    (v : Fin (n + 1) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    affineSimplexMap v x = ∑ j : Fin (n + 1), barycentricLift x j • v j := by
  rw [Fin.sum_univ_succ]
  simp only [barycentricLift_zero, barycentricLift_succ, sub_smul, one_smul,
    Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, affineSimplexMap_apply]
  abel

/-- **Image of the standard $n$-simplex under `affineSimplexMap`**: for any vertices
$v_0, \dots, v_n \in \mathbb{R}^n$, $T_v(\Delta^n) = \mathrm{conv}\{v_0, \dots, v_n\}$. -/
theorem affineSimplexMap_image_eq_convexHull {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) :
    affineSimplexMap v '' stdSimplexSet n = convexHull ℝ (Set.range v) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [affineSimplexMap_eq_sum_barycentricLift]
    have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ barycentricLift x j :=
      fun j _ ↦ (mem_stdSimplexSet_iff_nonneg_barycentricLift.mp hx) j
    have hwsum : ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))), barycentricLift x j = 1 :=
      sum_barycentricLift x
    have hcm := Finset.univ.centerMass_mem_convexHull hw0
      (by rw [hwsum]; exact zero_lt_one) (fun j _ ↦ subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩)
    simpa [Finset.centerMass, hwsum] using hcm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact ⟨0, zero_mem_stdSimplexSet n, by simp⟩
      · refine ⟨Pi.single i 1, ?_, ?_⟩
        · rw [mem_stdSimplexSet_iff]
          refine ⟨fun k ↦ ?_, by simp⟩
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        · simp [affineSimplexMap_apply]
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      rcases hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases hy₂ with ⟨x₂, hx₂, rfl⟩
      refine ⟨a • x₁ + b • x₂, convex_stdSimplexSet n hx₁ hx₂ ha hb hab, ?_⟩
      simp only [affineSimplexMap_eq_add_simplexEdgeLinearMap, map_add, map_smul]
      symm
      calc a • (v 0 + simplexEdgeLinearMap v x₁) + b • (v 0 + simplexEdgeLinearMap v x₂)
          = (a + b) • v 0 + (a • simplexEdgeLinearMap v x₁ + b • simplexEdgeLinearMap v x₂) := by
              rw [smul_add, smul_add, add_smul]; abel
        _ = v 0 + (a • simplexEdgeLinearMap v x₁ + b • simplexEdgeLinearMap v x₂) := by
              rw [hab, one_smul]

/-- **Affine simplex integral transformation**: when $\det(A_v) \ne 0$,
\[
  \int_{T_v(\Delta^n)} f(y)\,dy
  = \frac{\mathrm{vol}(T_v(\Delta^n))}{\mathrm{vol}(\Delta^n)}
    \int_{\Delta^n} f(T_v(x))\,dx.
\] -/
theorem setIntegral_image_affineSimplexMap {n : ℕ} {v : Fin (n + 1) → (Fin n → ℝ)}
    (hv : LinearMap.det (simplexEdgeLinearMap v) ≠ 0) (f : (Fin n → ℝ) → ℝ) :
    ∫ y in affineSimplexMap v '' stdSimplexSet n, f y =
      (MeasureTheory.volume.real (affineSimplexMap v '' stdSimplexSet n) /
        MeasureTheory.volume.real (stdSimplexSet n)) *
        ∫ x in stdSimplexSet n, f (affineSimplexMap v x) := by
  let L := simplexEdgeLinearMap v
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    (L.equivOfDetNeZero hv).toContinuousLinearEquiv.toHomeomorph
  let ψ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := e.trans (Homeomorph.addLeft (v 0))
  have hψ_apply : ∀ x : Fin n → ℝ, ψ x = affineSimplexMap v x := fun x ↦ by
    change v 0 + L x = affineSimplexMap v x
    exact (affineSimplexMap_eq_add_simplexEdgeLinearMap v x).symm
  have hψ_eq : (ψ : (Fin n → ℝ) → (Fin n → ℝ)) = affineSimplexMap v := funext hψ_apply
  have hmapL : Measure.map L (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal |(LinearMap.det L)⁻¹| • (volume : Measure (Fin n → ℝ)) :=
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hv
  have hmapψ : Measure.map ψ (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal |(LinearMap.det L)⁻¹| • (volume : Measure (Fin n → ℝ)) := by
    have hcomp : (ψ : (Fin n → ℝ) → (Fin n → ℝ)) = (fun y ↦ v 0 + y) ∘ L := rfl
    rw [hcomp, ← Measure.map_map (continuous_const_add (v 0)).measurable
      L.continuous_of_finiteDimensional.measurable, hmapL, Measure.map_smul,
      map_add_left_eq_self]
    exact (continuous_const_add (v 0)).aemeasurable
  have hvol_eq : (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal |LinearMap.det L| • Measure.map ψ (volume : Measure (Fin n → ℝ)) := by
    rw [hmapψ, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
      mul_inv_cancel₀ hv, abs_one, ENNReal.ofReal_one, one_smul]
  have hvol_img : MeasureTheory.volume.real (affineSimplexMap v '' stdSimplexSet n) =
      |LinearMap.det L| * MeasureTheory.volume.real (stdSimplexSet n) := by
    have himg : affineSimplexMap v '' stdSimplexSet n =
        (Homeomorph.addLeft (v 0)) '' (L '' stdSimplexSet n) := by
      rw [← hψ_eq]
      ext y
      simp only [Set.mem_image, ψ, Homeomorph.trans_apply, Homeomorph.coe_addLeft]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨L x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    have hmeas : volume (affineSimplexMap v '' stdSimplexSet n) =
        ENNReal.ofReal |LinearMap.det L| * volume (stdSimplexSet n) := by
      rw [himg, (Homeomorph.addLeft (v 0)).image_eq_preimage_symm]
      change volume ((fun y : Fin n → ℝ ↦ -v 0 + y) ⁻¹' (L '' stdSimplexSet n)) = _
      rw [measure_preimage_add, Measure.addHaar_image_linearMap]
    simp only [Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hstd_ne : MeasureTheory.volume.real (stdSimplexSet n) ≠ 0 := by
    rw [volume_real_stdSimplexSet]
    positivity
  have hratio : MeasureTheory.volume.real (affineSimplexMap v '' stdSimplexSet n) /
      MeasureTheory.volume.real (stdSimplexSet n) = |LinearMap.det L| := by
    rw [hvol_img, mul_div_cancel_right₀ _ hstd_ne]
  have hstep1 : ∫ y in ψ '' stdSimplexSet n, f y =
      ∫ y in ψ '' stdSimplexSet n, f y
        ∂(ENNReal.ofReal |LinearMap.det L| • Measure.map ψ volume) := by
    conv_lhs => rw [hvol_eq]
  rw [hratio, ← hψ_eq]
  calc ∫ y in ψ '' stdSimplexSet n, f y
      = ∫ y in ψ '' stdSimplexSet n, f y
          ∂(ENNReal.ofReal |LinearMap.det L| • Measure.map ψ volume) := hstep1
    _ = |LinearMap.det L| * ∫ y in ψ '' stdSimplexSet n, f y ∂(Measure.map ψ volume) := by
          rw [Measure.restrict_smul, integral_smul_measure,
            ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    _ = |LinearMap.det L| * ∫ x in ψ ⁻¹' (ψ '' stdSimplexSet n), f (ψ x) := by
          rw [ψ.isClosedEmbedding.measurableEmbedding.setIntegral_map]
    _ = |LinearMap.det L| * ∫ x in stdSimplexSet n, f (ψ x) := by
          rw [ψ.injective.preimage_image]

/-! ### Concrete Low-Dimensional Non-Vacuity Witnesses -/

/-- Lebesgue length of the standard $1$-simplex $[0, 1]$ is $1$. -/
theorem volume_real_stdSimplexSet_one :
    MeasureTheory.volume.real (stdSimplexSet 1) = 1 := by
  rw [volume_real_stdSimplexSet]
  norm_num

/-- Lebesgue area of the standard $2$-simplex (unit triangle) is $1 / 2$. -/
theorem volume_real_stdSimplexSet_two :
    MeasureTheory.volume.real (stdSimplexSet 2) = 1 / 2 := by
  rw [volume_real_stdSimplexSet]
  norm_num

/-- Lebesgue volume of the standard $3$-simplex (unit tetrahedron) is $1 / 6$. -/
theorem volume_real_stdSimplexSet_three :
    MeasureTheory.volume.real (stdSimplexSet 3) = 1 / 6 := by
  rw [volume_real_stdSimplexSet]
  norm_num

/-- Degree-$2$ barycentric monomial integral witness on the standard $2$-simplex:
$\int_{\Delta^2} \lambda_0(x)\,\lambda_1(x)\,dx = 1 / 24$. -/
theorem setIntegral_stdSimplexSet_two_barycentric_mul_witness :
    ∫ x in stdSimplexSet 2, barycentricLift x 0 * barycentricLift x 1 = 1 / 24 := by
  have h := setIntegral_stdSimplexSet_barycentric_prod 2 ![1, 1, 0]
  have h0 : (![1, 1, 0] : Fin 3 → ℕ) 0 = 1 := rfl
  have h1 : (![1, 1, 0] : Fin 3 → ℕ) 1 = 1 := rfl
  have h2 : (![1, 1, 0] : Fin 3 → ℕ) 2 = 0 := rfl
  have hprod : (fun x : Fin 2 → ℝ ↦ ∏ j : Fin 3, (barycentricLift x j) ^ (![1, 1, 0] j)) =
      fun x ↦ barycentricLift x 0 * barycentricLift x 1 := by
    ext x
    rw [Fin.prod_univ_three, h0, h1, h2]
    ring
  rw [hprod] at h
  rw [h, Fin.prod_univ_three, Fin.sum_univ_three, h0, h1, h2]
  norm_num

end Quadrature
