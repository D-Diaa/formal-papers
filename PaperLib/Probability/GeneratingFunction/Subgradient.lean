module

public import PaperLib.Probability.GeneratingFunction.Multivariate

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv

/-!
# Fréchet Derivatives and Subgradient Inequalities for Multivariate Generating Functions

This module establishes genuine interior and boundary coordinate-slice and Fréchet derivatives,
partial-derivative continuity, and two-sided monotone, product-complement, and convex subgradient
inequalities for `ProbabilityTheory.multivariatePGF`.

## Main declarations

- `ProbabilityTheory.nat_mul_pow_sub_one_le_sq_inv`: uniform geometric power bound
  $n r^{n - 1} \le (1 - r)^{-2}$ for $0 \le r < 1$ and $n \in \mathbb{N}$.
- `ProbabilityTheory.multivariatePGFFDeriv`: continuous linear functional
  $v \mapsto \sum_{j \in \iota} (\partial_j G_p)(x)\, v_j$ representing the Fréchet derivative of
  `ProbabilityTheory.multivariatePGF` on a finite index type `ι`.
- `ProbabilityTheory.hasFDerivAt_multivariatePGF_of_abs_lt_one`,
  `ProbabilityTheory.differentiableOn_multivariatePGF_openCube`,
  `ProbabilityTheory.hasDerivAt_update_multivariatePGF_of_abs_lt_one`,
  `ProbabilityTheory.continuousOn_multivariatePGFPartialDeriv_openCube`: interior Fréchet and
  single-coordinate slice differentiability and partial-derivative continuity on $(-1, 1)^\iota$.
- `ProbabilityTheory.HasFiniteCoordFirstMoment.continuousOn_multivariatePGFPartialDeriv`,
  `ProbabilityTheory.HasFiniteCoordFirstMoment.hasFDerivWithinAt_multivariatePGF_unitCube`,
  `ProbabilityTheory.HasFiniteCoordFirstMoment.hasDerivWithinAt_update_multivariatePGF_Icc`:
  boundary continuity and differentiability within $[0, 1]^\iota$ under finite coordinate first
  moments.
- `ProbabilityTheory.sum_multivariatePGFPartialDeriv_mul_sub_le_of_le`,
  `ProbabilityTheory.sub_le_sum_multivariatePGFPartialDeriv_mul_sub_of_le`,
  `ProbabilityTheory.min_add_sum_multivariatePGFPartialDeriv_le_one_sub_multivariatePGF`,
  `ConvexOn.sum_multivariatePGFPartialDeriv_mul_sub_le`: two-sided monotone subgradient bounds,
  product-complement lower bound, and convex first-order subgradient inequality on $[0, 1]^\iota$.
-/

@[expose] public section

open Set Filter ContinuousLinearMap Topology
open scoped ENNReal

namespace ProbabilityTheory

section GeometricBound

/-- For $0 \le r < 1$ and every $n \in \mathbb{N}$ (with truncating natural-number subtraction
$n - 1$), $n r^{n - 1} \le (1 - r)^{-2}$. -/
theorem nat_mul_pow_sub_one_le_sq_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (n : ℝ) * r ^ (n - 1) ≤ (1 - r)⁻¹ ^ 2 := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have hsub : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have h_series_eq : (∑' m : ℕ, ((m : ℝ) + 1) * r ^ m) = (1 - r)⁻¹ ^ 2 := by
    calc (∑' m : ℕ, ((m : ℝ) + 1) * r ^ m)
        = ∑' m : ℕ, ((m : ℝ) * r ^ m + r ^ m) := by simp_rw [add_mul, one_mul]
      _ = r / (1 - r) ^ 2 + (1 - r)⁻¹ := (h1.add h2).tsum_eq
      _ = (1 - r)⁻¹ ^ 2 := by field_simp; ring
  have hgeom : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m) := by
    simpa [add_mul, one_mul] using h1.summable.add h2.summable
  rw [← h_series_eq]
  cases n with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_mul]
    exact tsum_nonneg fun _ ↦ by positivity
  | succ m =>
    simpa [Nat.cast_add, Nat.cast_one] using hgeom.le_tsum m fun _ _ ↦ by positivity

end GeometricBound

section MultivariatePGFFDeriv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuous linear map representing the Fréchet derivative of
`ProbabilityTheory.multivariatePGF` on a finite index type $\iota$ for `p : PMF (ι → ℕ)` at
$x : \iota \to \mathbb{R}$, given by $v \mapsto \sum_{j \in \iota} (\partial_j G_p)(x)\, v_j$. -/
noncomputable def multivariatePGFFDeriv (p : PMF (ι → ℕ)) (x : ι → ℝ) :
    (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j : ι, multivariatePGFPartialDeriv p j x • ContinuousLinearMap.proj (R := ℝ) j

/-- Unfolding formula for `ProbabilityTheory.multivariatePGFFDeriv`. -/
lemma multivariatePGFFDeriv_def (p : PMF (ι → ℕ)) (x : ι → ℝ) :
    multivariatePGFFDeriv p x =
      ∑ j : ι, multivariatePGFPartialDeriv p j x • ContinuousLinearMap.proj (R := ℝ) j := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.multivariatePGFFDeriv` on a direction vector
$v : \iota \to \mathbb{R}$. -/
@[simp, grind =]
lemma multivariatePGFFDeriv_apply (p : PMF (ι → ℕ)) (x v : ι → ℝ) :
    multivariatePGFFDeriv p x v = ∑ j : ι, multivariatePGFPartialDeriv p j x * v j := by
  simp [multivariatePGFFDeriv, smul_eq_mul]

/-- Evaluating `ProbabilityTheory.multivariatePGFFDeriv` on a single-coordinate vector
`Pi.single j c` on a finite index type $\iota$ yields $(\partial_j G_p)(x) \cdot c$. -/
lemma multivariatePGFFDeriv_single (p : PMF (ι → ℕ)) (x : ι → ℝ) (j : ι) (c : ℝ) :
    multivariatePGFFDeriv p x (Pi.single j c) = multivariatePGFPartialDeriv p j x * c := by
  rw [multivariatePGFFDeriv_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Evaluating `ProbabilityTheory.multivariatePGFFDeriv` at $0$ on a finite index type $\iota$
recovers $\sum_{j \in \iota} p(e_j)\, \mathrm{proj}_j$. -/
@[simp]
lemma multivariatePGFFDeriv_zero (p : PMF (ι → ℕ)) :
    multivariatePGFFDeriv p 0 =
      ∑ j : ι, (p (Pi.single j 1)).toReal • ContinuousLinearMap.proj (R := ℝ) j := by
  rw [multivariatePGFFDeriv_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [multivariatePGFPartialDeriv_zero]

/-- Under `HasFiniteCoordFirstMoment p j` for every coordinate $j$ of a finite index type $\iota$,
evaluating `ProbabilityTheory.multivariatePGFFDeriv` at $1$ yields
$v \mapsto \sum_{j \in \iota} (\int k_j \, d\mu_p(k))\, v_j$. -/
lemma HasFiniteCoordFirstMoment.multivariatePGFFDeriv_one_apply {p : PMF (ι → ℕ)}
    (hp : ∀ j : ι, HasFiniteCoordFirstMoment p j) (v : ι → ℝ) :
    multivariatePGFFDeriv p 1 v = ∑ j : ι, (∫ k : ι → ℕ, (k j : ℝ) ∂p.toMeasure) * v j := by
  rw [multivariatePGFFDeriv_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(hp j).multivariatePGFPartialDeriv_one_eq_integral]

private noncomputable def monomialFDeriv (k : ι → ℕ) (x : ι → ℝ) :
    (ι → ℝ) →L[ℝ] ℝ :=
  ∑ j : ι, ((k j : ℝ) * x j ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ k i) •
    ContinuousLinearMap.proj (R := ℝ) j

private lemma hasFDerivAt_monomial (k : ι → ℕ) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ ∏ i : ι, y i ^ k i) (monomialFDeriv k x) x := by
  have hcoord : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y : ι → ℝ ↦ y i ^ k i)
        (((k i : ℝ) * x i ^ (k i - 1)) • ContinuousLinearMap.proj (R := ℝ) i) x := by
    intro i _
    have hproj : HasFDerivAt (fun y : ι → ℝ ↦ y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ k i) ((k i : ℝ) * x i ^ (k i - 1)) (x i) :=
      hasDerivAt_pow (k i) (x i)
    exact (hpow.comp_hasFDerivAt x hproj).congr_fderiv (by ext v; simp [smul_eq_mul, mul_comm])
  refine (HasFDerivAt.finsetProd hcoord).congr_fderiv ?_
  ext v
  simp [monomialFDeriv, mul_assoc, mul_comm]

private lemma norm_monomialFDeriv_le (k : ι → ℕ) {x : ι → ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hx : ∀ i : ι, |x i| ≤ r) :
    ‖monomialFDeriv k x‖ ≤ (∑ j : ι, (k j : ℝ)) * r ^ ((∑ i : ι, k i) - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have happly : monomialFDeriv k x v =
      ∑ j : ι, ((k j : ℝ) * x j ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ k i) * v j := by
    simp [monomialFDeriv, smul_eq_mul]
  rw [Real.norm_eq_abs, happly]
  calc |∑ j : ι, ((k j : ℝ) * x j ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ k i) * v j|
      ≤ ∑ j : ι, |((k j : ℝ) * x j ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ k i) * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, ((k j : ℝ) * r ^ ((∑ i : ι, k i) - 1)) * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k j)), abs_pow,
          Finset.abs_prod]
        have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
        rcases eq_or_ne (k j) 0 with hkj | hkj
        · simp [hkj]
        · have hprod : |x j| ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, |x i ^ k i| ≤
              r ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, r ^ k i := by
            refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx j) _) ?_
              (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (pow_nonneg hr0 _)
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
          have hexp : r ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, r ^ k i =
              r ^ ((∑ i : ι, k i) - 1) := by
            rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
            congr 1
            have hsum_erase := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)
            omega
          rw [hexp] at hprod
          have hprod' : (k j : ℝ) * |x j| ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, |x i ^ k i| ≤
              (k j : ℝ) * r ^ ((∑ i : ι, k i) - 1) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
          exact mul_le_mul hprod' hvj (abs_nonneg _) (by positivity)
    _ = (∑ j : ι, (k j : ℝ)) * r ^ ((∑ i : ι, k i) - 1) * ‖v‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Genuine Fréchet derivative of `ProbabilityTheory.multivariatePGF` on the open cube
$(-1, 1)^\iota$ for a finite index type $\iota$. -/
theorem hasFDerivAt_multivariatePGF_of_abs_lt_one (p : PMF (ι → ℕ)) {x : ι → ℝ}
    (hx : ∀ i : ι, |x i| < 1) :
    HasFDerivAt (multivariatePGF p) (multivariatePGFFDeriv p x) x := by
  obtain ⟨r, hr0, hr1, hxr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i : ι, |x i| < r := by
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · let m : ℝ := Finset.univ.sup' hne fun i ↦ |x i|
      have hm_lt : m < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ hx i
      have hm0 : 0 ≤ m := (abs_nonneg (x hne.choose)).trans
        (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ hne.choose))
      refine ⟨(m + 1) / 2, by linarith, by linarith, fun i ↦ ?_⟩
      have hle : |x i| ≤ m := Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num,
        fun i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
  let s : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Ioo (-r) r
  have hs_open : IsOpen s := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hs_conv : Convex ℝ s := convex_pi fun _ _ ↦ convex_Ioo (-r) r
  have hxs : x ∈ s := fun i _ ↦ abs_lt.mp (hxr i)
  have hu : Summable (fun k : ι → ℕ ↦
      (p k).toReal * ((∑ j : ι, (k j : ℝ)) * r ^ ((∑ i : ι, k i) - 1))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_pmf_toReal p).mul_right ((1 - r)⁻¹ ^ 2))
    rw [← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left
      (nat_mul_pow_sub_one_le_sq_inv hr0 hr1 (∑ i : ι, k i)) ENNReal.toReal_nonneg
  have hf : ∀ (k : ι → ℕ) (y : ι → ℝ), y ∈ s →
      HasFDerivAt (fun z : ι → ℝ ↦ (p k).toReal * ∏ i : ι, z i ^ k i)
        ((p k).toReal • monomialFDeriv k y) y :=
    fun k y _ ↦ (hasFDerivAt_monomial k y).const_mul (p k).toReal
  have hf' : ∀ (k : ι → ℕ) (y : ι → ℝ), y ∈ s →
      ‖(p k).toReal • monomialFDeriv k y‖ ≤
        (p k).toReal * ((∑ j : ι, (k j : ℝ)) * r ^ ((∑ i : ι, k i) - 1)) := by
    intro k y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (norm_monomialFDeriv_le k hr0 fun i ↦ (abs_lt.mpr (hy i (Set.mem_univ i))).le)
      ENNReal.toReal_nonneg
  have hf0 : Summable (fun k : ι → ℕ ↦ (p k).toReal * ∏ i : ι, x i ^ k i) :=
    summable_pmf_mul_prod_pow p fun i ↦ (hx i).le
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu hs_open hs_conv.isPreconnected
    hf hf' hxs hf0 hxs
  rw [multivariatePGF_def]
  refine htsum.congr_fderiv ?_
  ext v
  have heval : (∑' k : ι → ℕ, (p k).toReal • monomialFDeriv k x) v =
      ∑' k : ι → ℕ, ((p k).toReal • monomialFDeriv k x) v := by
    have hsum_clm : Summable (fun k : ι → ℕ ↦ (p k).toReal • monomialFDeriv k x) :=
      Summable.of_norm_bounded hu fun k ↦ hf' k x hxs
    exact (ContinuousLinearMap.apply ℝ ℝ v).map_tsum hsum_clm
  rw [heval, multivariatePGFFDeriv_apply]
  have hterm : ∀ k : ι → ℕ, ((p k).toReal • monomialFDeriv k x) v =
      ∑ j : ι, ((p k).toReal * ((k j : ℝ) * x j ^ (k j - 1) *
        ∏ i ∈ Finset.univ.erase j, x i ^ k i)) * v j := fun k ↦ by
    simp only [smul_apply, monomialFDeriv, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j _ ↦ (summable_multivariatePGFPartialDeriv_of_abs_lt_one p j
    (fun i ↦ (hx i).le) (hx j)).mul_right (v j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_right, multivariatePGFPartialDeriv_apply]

end MultivariatePGFFDeriv

section MultivariatePGFDifferentiableOn

variable {ι : Type*} [Fintype ι]

/-- Differentiability of `ProbabilityTheory.multivariatePGF` on the open cube $(-1, 1)^\iota$ for
a finite index type $\iota$. -/
theorem differentiableOn_multivariatePGF_openCube (p : PMF (ι → ℕ)) :
    DifferentiableOn ℝ (multivariatePGF p) (Set.univ.pi fun _ : ι ↦ Ioo (-1 : ℝ) 1) := by
  classical
  exact fun _ hx ↦ (hasFDerivAt_multivariatePGF_of_abs_lt_one p
    (fun i ↦ abs_lt.mpr (hx i (Set.mem_univ i)))).differentiableAt.differentiableWithinAt

end MultivariatePGFDifferentiableOn

section MultivariatePGFPartialDerivRegularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_partialDerivSummand (p : PMF (ι → ℕ)) (j : ι) (k : ι → ℕ) :
    Continuous (fun y : ι → ℝ ↦ (p k).toReal * ((k j : ℝ) * y j ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, y i ^ k i)) :=
  continuous_const.mul ((continuous_const.mul ((continuous_apply j).pow (k j - 1))).mul
    (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).pow (k i)))

private lemma norm_slicePartialDerivSummand_le (p : PMF (ι → ℕ)) (j : ι) (k : ι → ℕ)
    {t : ℝ} {x : ι → ℝ} {M : ℝ} (hx : ∀ i : ι, |x i| ≤ 1)
    (ht : (k j : ℝ) * |t| ^ (k j - 1) ≤ M) :
    ‖(p k).toReal * ((k j : ℝ) * t ^ (k j - 1) *
      ∏ i ∈ Finset.univ.erase j, x i ^ k i)‖ ≤ (p k).toReal * M := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (k j)), abs_pow, Finset.abs_prod]
  have hprod : ∏ i ∈ Finset.univ.erase j, |x i ^ k i| ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hx i)
  calc (p k).toReal * ((k j : ℝ) * |t| ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, |x i ^ k i|)
      ≤ (p k).toReal * ((k j : ℝ) * |t| ^ (k j - 1) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by positivity))
          ENNReal.toReal_nonneg
    _ ≤ (p k).toReal * M := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left ht ENNReal.toReal_nonneg

/-- Genuine $j$-th coordinate slice derivative of `ProbabilityTheory.multivariatePGF` on a finite
index type $\iota$ when $|x_i| \le 1$ for all $i \in \iota$ and $|x_j| < 1$. -/
theorem hasDerivAt_update_multivariatePGF_of_abs_lt_one (p : PMF (ι → ℕ)) (j : ι)
    {x : ι → ℝ} (hx : ∀ i : ι, |x i| ≤ 1) (hxj : |x j| < 1) :
    HasDerivAt (fun t : ℝ ↦ multivariatePGF p (Function.update x j t))
      (multivariatePGFPartialDeriv p j x) (x j) := by
  let r : ℝ := (|x j| + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hxj_r : |x j| < r := by dsimp [r]; linarith
  have hopen : IsOpen (Ioo (-r) r) := isOpen_Ioo
  have hconv : IsPreconnected (Ioo (-r) r) := (convex_Ioo (-r) r).isPreconnected
  have hmem : x j ∈ Ioo (-r) r := abs_lt.mp hxj_r
  let M : ℝ := (1 - r)⁻¹ ^ 2
  have hp : Summable (fun k : ι → ℕ ↦ (p k).toReal * M) := (summable_pmf_toReal p).mul_right M
  let g : (ι → ℕ) → ℝ → ℝ := fun k t ↦
    (p k).toReal * (t ^ k j * ∏ i ∈ Finset.univ.erase j, x i ^ k i)
  let g' : (ι → ℕ) → ℝ → ℝ := fun k t ↦
    (p k).toReal * ((k j : ℝ) * t ^ (k j - 1) * ∏ i ∈ Finset.univ.erase j, x i ^ k i)
  have hg_eq : ∀ t : ℝ, multivariatePGF p (Function.update x j t) = ∑' k : ι → ℕ, g k t := by
    intro t
    rw [multivariatePGF_apply]
    congr 1
    ext k
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ Function.update x j t i ^ k i)
      (Finset.mem_univ j), Function.update_self]
    have herase : ∏ i ∈ Finset.univ.erase j, Function.update x j t i ^ k i =
        ∏ i ∈ Finset.univ.erase j, x i ^ k i :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [herase]
  have hg_deriv : ∀ (k : ι → ℕ) (t : ℝ), t ∈ Ioo (-r) r → HasDerivAt (g k) (g' k t) t := by
    intro k t _
    have hpow := (hasDerivAt_pow (k j) t).mul_const (∏ i ∈ Finset.univ.erase j, x i ^ k i)
    exact (hpow.const_mul (p k).toReal).congr_deriv (by ring)
  have hg_bound : ∀ (k : ι → ℕ) (t : ℝ), t ∈ Ioo (-r) r → ‖g' k t‖ ≤ (p k).toReal * M := by
    intro k t ht
    refine norm_slicePartialDerivSummand_le p j k hx ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr ht).le _)
      (Nat.cast_nonneg _)).trans (nat_mul_pow_sub_one_le_sq_inv hr0 hr1 (k j))
  have hg0 : Summable (fun k : ι → ℕ ↦ g k (x j)) := by
    have h_eq : (fun k : ι → ℕ ↦ g k (x j)) =
        fun k : ι → ℕ ↦ (p k).toReal * ∏ i : ι, x i ^ k i := by
      ext k
      simp [g, Finset.mul_prod_erase Finset.univ (fun i ↦ x i ^ k i) (Finset.mem_univ j)]
    rw [h_eq]
    exact summable_pmf_mul_prod_pow p hx
  have htsum := hasDerivAt_tsum_of_isPreconnected hp hopen hconv hg_deriv hg_bound hmem hg0 hmem
  simpa only [← hg_eq, multivariatePGFPartialDeriv_apply, g'] using htsum

/-- Continuity of `ProbabilityTheory.multivariatePGFPartialDeriv` on
$\{x \in [-1, 1]^\iota : |x_j| < 1\}$ for a finite index type $\iota$. -/
theorem continuousOn_multivariatePGFPartialDeriv_openCube (p : PMF (ι → ℕ)) (j : ι) :
    ContinuousOn (multivariatePGFPartialDeriv p j)
      {x : ι → ℝ | (∀ i : ι, |x i| ≤ 1) ∧ |x j| < 1} := by
  intro x hx
  let r : ℝ := (|x j| + 1) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith [hx.2]
  have hxj_r : |x j| < r := by dsimp [r]; linarith [hx.2]
  let U : Set (ι → ℝ) := {y : ι → ℝ | (∀ i : ι, |y i| ≤ 1) ∧ |y j| ≤ r}
  let M : ℝ := (1 - r)⁻¹ ^ 2
  have hp : Summable (fun k : ι → ℕ ↦ (p k).toReal * M) := (summable_pmf_toReal p).mul_right M
  have hcont_U : ContinuousOn (multivariatePGFPartialDeriv p j) U := by
    rw [multivariatePGFPartialDeriv_def]
    refine continuousOn_tsum (fun k ↦ (continuous_partialDerivSummand p j k).continuousOn) hp
      fun k y hy ↦ norm_slicePartialDerivSummand_le p j k hy.1 ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy.2 _)
      (Nat.cast_nonneg _)).trans (nat_mul_pow_sub_one_le_sq_inv hr0 hr1 (k j))
  have hxU : x ∈ U := ⟨hx.1, hxj_r.le⟩
  refine (hcont_U x hxU).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨{y : ι → ℝ | |y j| < r}, isOpen_lt (continuous_abs.comp (continuous_apply j))
    continuous_const, hxj_r, fun y ⟨hy_lt, hy_dom⟩ ↦ ⟨hy_dom.1, hy_lt.le⟩⟩

/-- Continuity of `ProbabilityTheory.multivariatePGFPartialDeriv` on $[-1, 1]^\iota$ for a finite
index type $\iota$ under `HasFiniteCoordFirstMoment p j`. -/
theorem HasFiniteCoordFirstMoment.continuousOn_multivariatePGFPartialDeriv
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j) :
    ContinuousOn (multivariatePGFPartialDeriv p j) (Icc (-1 : ι → ℝ) 1) := by
  rw [multivariatePGFPartialDeriv_def]
  refine continuousOn_tsum (fun k ↦ (continuous_partialDerivSummand p j k).continuousOn)
    ((hasFiniteCoordFirstMoment_iff p j).mp hp) fun k x hx ↦ ?_
  have hx_abs : ∀ i : ι, |x i| ≤ 1 := fun i ↦ abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  exact norm_slicePartialDerivSummand_le p j k hx_abs
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) (hx_abs j)))

/-- Boundary Fréchet derivative of `ProbabilityTheory.multivariatePGF` within $[0, 1]^\iota$ on a
finite index type $\iota$ when every coordinate $j \in \iota$ satisfies
`HasFiniteCoordFirstMoment p j`. -/
theorem HasFiniteCoordFirstMoment.hasFDerivWithinAt_multivariatePGF_unitCube
    {p : PMF (ι → ℕ)} (hp : ∀ j : ι, HasFiniteCoordFirstMoment p j)
    {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) :
    HasFDerivWithinAt (multivariatePGF p) (multivariatePGFFDeriv p x) (Icc (0 : ι → ℝ) 1) x := by
  let U : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Ioo (-1 : ℝ) 1
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Ioo (-1 : ℝ) 1
  have hU_clos : closure U = Icc (-1 : ι → ℝ) 1 := by
    rw [closure_pi_set]
    ext y
    simp only [Set.mem_univ_pi, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), Set.mem_Icc,
      Pi.le_def, Pi.neg_apply, Pi.one_apply, forall_and]
  have hf_diff : DifferentiableOn ℝ (multivariatePGF p) U :=
    differentiableOn_multivariatePGF_openCube p
  have hf_cont : ∀ y ∈ closure U, ContinuousWithinAt (multivariatePGF p) U y := by
    intro y hy
    rw [hU_clos] at hy
    exact (continuousOn_multivariatePGF_Icc_neg_one_one p y hy).mono
      (by rw [← hU_clos]; exact subset_closure)
  have h_fderiv_cont : ContinuousOn (multivariatePGFFDeriv p) (Icc (-1 : ι → ℝ) 1) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      (hp j).continuousOn_multivariatePGFPartialDeriv.smul continuousOn_const
  have h_tendsto : Tendsto (fun y ↦ fderiv ℝ (multivariatePGF p) y) (𝓝[U] x)
      (𝓝 (multivariatePGFFDeriv p x)) := by
    have hx_neg : x ∈ Icc (-1 : ι → ℝ) 1 :=
      ⟨fun i ↦ (by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 i), hx.2⟩
    have h1 : Tendsto (multivariatePGFFDeriv p) (𝓝[U] x) (𝓝 (multivariatePGFFDeriv p x)) :=
      (h_fderiv_cont x hx_neg).mono (by rw [← hU_clos]; exact subset_closure)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hasFDerivAt_multivariatePGF_of_abs_lt_one p
      (fun i ↦ abs_lt.mpr (hy i (Set.mem_univ i)))).fderiv.symm
  have h_clos := hasFDerivWithinAt_closure_of_tendsto_fderiv hf_diff hU_conv hU_open
    hf_cont h_tendsto
  rw [hU_clos] at h_clos
  exact h_clos.mono fun y hy ↦ ⟨fun i ↦ (by norm_num : (-1 : ℝ) ≤ 0).trans (hy.1 i), hy.2⟩

/-- Coordinate slice derivative of `ProbabilityTheory.multivariatePGF` within $[0, 1]$ along
coordinate $j$ at $x \in [0, 1]^\iota$ on a finite index type $\iota$ under
`HasFiniteCoordFirstMoment p j`. -/
theorem HasFiniteCoordFirstMoment.hasDerivWithinAt_update_multivariatePGF_Icc
    {p : PMF (ι → ℕ)} {j : ι} (hp : HasFiniteCoordFirstMoment p j)
    {x : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ ↦ multivariatePGF p (Function.update x j t))
      (multivariatePGFPartialDeriv p j x) (Icc (0 : ℝ) 1) (x j) := by
  let g : ℝ → ℝ := fun t ↦ multivariatePGF p (Function.update x j t)
  let g' : ℝ → ℝ := fun t ↦ multivariatePGFPartialDeriv p j (Function.update x j t)
  have hU_open : IsOpen (Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have hU_conv : Convex ℝ (Ioo (-1 : ℝ) 1) := convex_Ioo (-1 : ℝ) 1
  have hU_clos : closure (Ioo (-1 : ℝ) 1) = Icc (-1 : ℝ) 1 :=
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)
  have hupd_mem : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 →
      Function.update x j t ∈ Icc (-1 : ι → ℝ) 1 := fun {t} ht ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; simpa using ht.1
      · rw [Function.update_of_ne hij]; exact (by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 i)
    · by_cases hij : i = j
      · subst hij; simpa using ht.2
      · rw [Function.update_of_ne hij]; exact hx.2 i
  have hg_deriv : ∀ {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 → HasDerivAt g (g' t) t := fun {t} ht ↦ by
    have h_abs : ∀ i : ι, |Function.update x j t i| ≤ 1 := fun i ↦
      abs_le.mpr ⟨(hupd_mem ⟨ht.1.le, ht.2.le⟩).1 i, (hupd_mem ⟨ht.1.le, ht.2.le⟩).2 i⟩
    have h_lt : |Function.update x j t j| < 1 := by simpa using abs_lt.mpr ht
    simpa [g, g'] using hasDerivAt_update_multivariatePGF_of_abs_lt_one p j h_abs h_lt
  have hg_diff : DifferentiableOn ℝ g (Ioo (-1 : ℝ) 1) :=
    fun _ ht ↦ (hg_deriv ht).differentiableAt.differentiableWithinAt
  have hcont_upd : Continuous (Function.update x j) := continuous_const.update j continuous_id
  have hg_cont : ∀ t ∈ closure (Ioo (-1 : ℝ) 1), ContinuousWithinAt g (Ioo (-1 : ℝ) 1) t := by
    intro t ht
    rw [hU_clos] at ht
    have hc : ContinuousOn g (Icc (-1 : ℝ) 1) :=
      (continuousOn_multivariatePGF_Icc_neg_one_one p).comp hcont_upd.continuousOn
        fun _ hs ↦ hupd_mem hs
    exact (hc t ht).mono Ioo_subset_Icc_self
  have h_tendsto : Tendsto (fun t ↦ fderiv ℝ g t) (𝓝[Ioo (-1 : ℝ) 1] (x j))
      (𝓝 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (multivariatePGFPartialDeriv p j x))) := by
    have hc' : ContinuousOn g' (Icc (-1 : ℝ) 1) :=
      hp.continuousOn_multivariatePGFPartialDeriv.comp hcont_upd.continuousOn
        fun _ hs ↦ hupd_mem hs
    have hxj_mem : x j ∈ Icc (-1 : ℝ) 1 :=
      ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hx.1 j), hx.2 j⟩
    have h1 : Tendsto (fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' t))
        (𝓝[Ioo (-1 : ℝ) 1] (x j))
        (𝓝 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' (x j)))) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp_continuousWithinAt
        ((hc' (x j) hxj_mem).mono Ioo_subset_Icc_self)
    have hgx : g' (x j) = multivariatePGFPartialDeriv p j x := by simp [g']
    rw [hgx] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hg_deriv ht).hasFDerivAt.fderiv.symm
  have h_clos := hasFDerivWithinAt_closure_of_tendsto_fderiv hg_diff hU_conv hU_open
    hg_cont h_tendsto
  rw [hU_clos] at h_clos
  have hmono := h_clos.mono (Icc_subset_Icc (by norm_num : (-1 : ℝ) ≤ 0) le_rfl)
  simpa [g] using hmono.hasDerivWithinAt

end MultivariatePGFPartialDerivRegularity

section MultivariatePGFSubgradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasSum_sum_multivariatePGFPartialDeriv_mul (p : PMF (ι → ℕ))
    {z : ι → ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hsum_j : ∀ j : ι, z j < 1 ∨ HasFiniteCoordFirstMoment p j) (w : ι → ℝ) :
    HasSum (fun k : ι → ℕ ↦ (p k).toReal *
        ∑ j : ι, (k j : ℝ) * z j ^ (k j - 1) *
          (∏ i ∈ Finset.univ.erase j, z i ^ k i) * w j)
      (∑ j : ι, multivariatePGFPartialDeriv p j z * w j) := by
  have hz_abs : ∀ i : ι, |z i| ≤ 1 := fun i ↦
    abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hz0 i), hz1 i⟩
  have hj_hasSum : ∀ j ∈ (Finset.univ : Finset ι), HasSum (fun k : ι → ℕ ↦
      ((p k).toReal * ((k j : ℝ) * z j ^ (k j - 1) *
        ∏ i ∈ Finset.univ.erase j, z i ^ k i)) * w j)
      (multivariatePGFPartialDeriv p j z * w j) := by
    intro j _
    have hs : Summable (fun k : ι → ℕ ↦ (p k).toReal * ((k j : ℝ) * z j ^ (k j - 1) *
        ∏ i ∈ Finset.univ.erase j, z i ^ k i)) := by
      rcases hsum_j j with hzj | hpj
      · exact summable_multivariatePGFPartialDeriv_of_abs_lt_one p j hz_abs
          (by rwa [abs_of_nonneg (hz0 j)])
      · exact hpj.summable_multivariatePGFPartialDeriv hz_abs
    rw [multivariatePGFPartialDeriv_apply]
    exact hs.hasSum.mul_right (w j)
  refine (hasSum_sum hj_hasSum).congr_fun fun k ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Lower-subgradient inequality for `ProbabilityTheory.multivariatePGF` on a finite index type
$\iota$ for coordinatewise ordered pairs $0 \le y \le x \le 1$ when $y_j < 1$ or
`HasFiniteCoordFirstMoment p j` holds for each $j \in \iota$. -/
theorem sum_multivariatePGFPartialDeriv_mul_sub_le_of_le (p : PMF (ι → ℕ))
    {x y : ι → ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hsum_j : ∀ j : ι, y j < 1 ∨ HasFiniteCoordFirstMoment p j) :
    ∑ j : ι, multivariatePGFPartialDeriv p j y * (x j - y j) ≤
      multivariatePGF p x - multivariatePGF p y := by
  have hy_mem : y ∈ Icc (0 : ι → ℝ) 1 := ⟨hy0, hyx.trans hx1⟩
  have hx_mem : x ∈ Icc (0 : ι → ℝ) 1 := ⟨hy0.trans hyx, hx1⟩
  have hlhs := hasSum_sum_multivariatePGFPartialDeriv_mul p hy0 hy_mem.2 hsum_j (fun j ↦ x j - y j)
  have hsx := summable_pmf_mul_prod_pow_of_mem_Icc p hx_mem
  have hsy := summable_pmf_mul_prod_pow_of_mem_Icc p hy_mem
  rw [← hlhs.tsum_eq, multivariatePGF_apply, multivariatePGF_apply, ← hsx.tsum_sub hsy]
  refine hlhs.summable.tsum_le_tsum (fun k ↦ ?_) (hsx.sub hsy)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (sum_partial_mul_sub_le_prod_pow_sub_prod_pow Finset.univ
      (fun i _ ↦ hy0 i) (fun i _ ↦ hyx i) k)
    ENNReal.toReal_nonneg

/-- Upper-subgradient inequality for `ProbabilityTheory.multivariatePGF` on a finite index type
$\iota$ for coordinatewise ordered pairs $0 \le y \le x \le 1$ when $x_j < 1$ or
`HasFiniteCoordFirstMoment p j` holds for each $j \in \iota$. -/
theorem sub_le_sum_multivariatePGFPartialDeriv_mul_sub_of_le (p : PMF (ι → ℕ))
    {x y : ι → ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hsum_j : ∀ j : ι, x j < 1 ∨ HasFiniteCoordFirstMoment p j) :
    multivariatePGF p x - multivariatePGF p y ≤
      ∑ j : ι, multivariatePGFPartialDeriv p j x * (x j - y j) := by
  have hy_mem : y ∈ Icc (0 : ι → ℝ) 1 := ⟨hy0, hyx.trans hx1⟩
  have hx_mem : x ∈ Icc (0 : ι → ℝ) 1 := ⟨hy0.trans hyx, hx1⟩
  have hrhs := hasSum_sum_multivariatePGFPartialDeriv_mul p hx_mem.1 hx1 hsum_j (fun j ↦ x j - y j)
  have hsx := summable_pmf_mul_prod_pow_of_mem_Icc p hx_mem
  have hsy := summable_pmf_mul_prod_pow_of_mem_Icc p hy_mem
  rw [← hrhs.tsum_eq, multivariatePGF_apply, multivariatePGF_apply, ← hsx.tsum_sub hsy]
  refine (hsx.sub hsy).tsum_le_tsum (fun k ↦ ?_) hrhs.summable
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (prod_pow_sub_prod_pow_le_sum_partial_mul_sub Finset.univ
      (fun i _ ↦ hy0 i) (fun i _ ↦ hyx i) k)
    ENNReal.toReal_nonneg

/-- Product-complement lower bound for `ProbabilityTheory.multivariatePGF` on a finite index type
$\iota$: for $x \in [0, 1]^\iota$ and $i_0 \in \iota$ minimizing $x_i$, if $0 < x_j$ or
`HasFiniteCoordFirstMoment p j` holds for each $j \in \iota$, then
$p(0) + x_{i_0}(1 - p(0)) + \sum_{j \in \iota} (x_j - x_{i_0}) (\partial_j G_p)(1 - x) \le
p(0) + 1 - G_p(1 - x)$. -/
theorem min_add_sum_multivariatePGFPartialDeriv_le_one_sub_multivariatePGF
    (p : PMF (ι → ℕ)) {x : ι → ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (i₀ : ι) (hmin : ∀ i : ι, x i₀ ≤ x i)
    (hsum_j : ∀ j : ι, 0 < x j ∨ HasFiniteCoordFirstMoment p j) :
    (p 0).toReal + x i₀ * (1 - (p 0).toReal) +
        ∑ j : ι, (x j - x i₀) * multivariatePGFPartialDeriv p j (1 - x) ≤
      (p 0).toReal + 1 - multivariatePGF p (1 - x) := by
  have h1mx0 : 0 ≤ 1 - x := fun i ↦ sub_nonneg.mpr (hx1 i)
  have hconst_le : 1 - x ≤ Function.const ι (1 - x i₀) := fun i ↦ sub_le_sub_left (hmin i) 1
  have hconst1 : Function.const ι (1 - x i₀) ≤ 1 := fun _ ↦ sub_le_self 1 (hx0 i₀)
  have hsum_j' : ∀ j : ι, (1 - x) j < 1 ∨ HasFiniteCoordFirstMoment p j := fun j ↦
    (hsum_j j).imp (fun hpos ↦ sub_lt_self 1 hpos) id
  have hsub := sum_multivariatePGFPartialDeriv_mul_sub_le_of_le p h1mx0 hconst_le hconst1 hsum_j'
  have hlhs_eq : ∑ j : ι, (x j - x i₀) * multivariatePGFPartialDeriv p j (1 - x) =
      ∑ j : ι, multivariatePGFPartialDeriv p j (1 - x) *
        (Function.const ι (1 - x i₀) j - (1 - x) j) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Function.const_apply, mul_comm]
  have hc_mem : Function.const ι (1 - x i₀) ∈ Icc (0 : ι → ℝ) 1 :=
    ⟨fun _ ↦ sub_nonneg.mpr (hx1 i₀), hconst1⟩
  have hsc := summable_pmf_mul_prod_pow_of_mem_Icc p hc_mem
  have hp := summable_pmf_toReal p
  have h_const_pgf : multivariatePGF p (Function.const ι (1 - x i₀)) ≤
      (p 0).toReal + (1 - x i₀) * (1 - (p 0).toReal) := by
    have h_eq : (fun k : ι → ℕ ↦ if k = 0 then (p 0).toReal else (p k).toReal * (1 - x i₀)) =
        fun k : ι → ℕ ↦ (p k).toReal * (1 - x i₀) +
          if k = 0 then (p 0).toReal * x i₀ else 0 := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp only [↓reduceIte]; ring
      · simp only [hk, ↓reduceIte, add_zero]
    have hfin : Summable (fun k : ι → ℕ ↦ if k = 0 then (p 0).toReal * x i₀ else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp only [hk, ↓reduceIte]
    have h_bound_tsum : Summable (fun k : ι → ℕ ↦
        if k = 0 then (p 0).toReal else (p k).toReal * (1 - x i₀)) := by
      rw [h_eq]
      exact (hp.mul_right (1 - x i₀)).add hfin
    have h_tsum_val : (∑' k : ι → ℕ,
        if k = 0 then (p 0).toReal else (p k).toReal * (1 - x i₀)) =
        (p 0).toReal + (1 - x i₀) * (1 - (p 0).toReal) := by
      rw [h_eq, (hp.mul_right (1 - x i₀)).tsum_add hfin, tsum_mul_right, tsum_pmf_toReal,
        tsum_ite_eq]
      ring
    rw [multivariatePGF_apply, ← h_tsum_val]
    refine hsc.tsum_le_tsum (fun k ↦ ?_) h_bound_tsum
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have ⟨i₁, hki₁⟩ : ∃ i : ι, k i ≠ 0 := by by_contra! h0; exact hk (funext h0)
      have hsum_ne : ∑ i : ι, k i ≠ 0 := fun h0 ↦
        hki₁ (Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₁)).trans h0.le))
      calc ∏ i : ι, Function.const ι (1 - x i₀) i ^ k i
          = (1 - x i₀) ^ (∑ i : ι, k i) := Finset.prod_pow_eq_pow_sum Finset.univ k (1 - x i₀)
        _ ≤ 1 - x i₀ := pow_le_of_le_one (sub_nonneg.mpr (hx1 i₀)) (sub_le_self 1 (hx0 i₀)) hsum_ne
  rw [hlhs_eq]
  linarith

/-- Convex first-order subgradient inequality on $[0, 1]^\iota$ for a finite index type $\iota$:
if `multivariatePGF p` is convex on $[0, 1]^\iota$, $x, y \in [0, 1]^\iota$, and either
$x \in [0, 1)^\iota$ or every coordinate $j \in \iota$ satisfies `HasFiniteCoordFirstMoment p j`,
then $\sum_{j \in \iota} (\partial_j G_p)(x) (y_j - x_j) \le G_p(y) - G_p(x)$. -/
theorem _root_.ConvexOn.sum_multivariatePGFPartialDeriv_mul_sub_le {p : PMF (ι → ℕ)}
    (hconv : ConvexOn ℝ (Icc (0 : ι → ℝ) 1) (multivariatePGF p))
    {x y : ι → ℝ} (hx : x ∈ Icc (0 : ι → ℝ) 1) (hy : y ∈ Icc (0 : ι → ℝ) 1)
    (hreg : (∀ i : ι, x i < 1) ∨ ∀ j : ι, HasFiniteCoordFirstMoment p j) :
    ∑ j : ι, multivariatePGFPartialDeriv p j x * (y j - x j) ≤
      multivariatePGF p y - multivariatePGF p x := by
  have hd : HasFDerivWithinAt (multivariatePGF p) (multivariatePGFFDeriv p x)
      (Icc (0 : ι → ℝ) 1) x := by
    rcases hreg with hlt | hp
    · exact (hasFDerivAt_multivariatePGF_of_abs_lt_one p fun i ↦
        abs_lt.mpr ⟨(by norm_num : (-1 : ℝ) < 0).trans_le (hx.1 i), hlt i⟩).hasFDerivWithinAt
    · exact HasFiniteCoordFirstMoment.hasFDerivWithinAt_multivariatePGF_unitCube hp hx
  let γ : ℝ →ᵃ[ℝ] (ι → ℝ) := AffineMap.lineMap x y
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) (Icc (0 : ι → ℝ) 1) :=
    fun t ht ↦ hconv.1.lineMap_mem hx hy ht
  have hγ_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (multivariatePGF p ∘ γ) :=
    (hconv.comp_affineMap γ).subset hmaps (convex_Icc (0 : ℝ) 1)
  have h1 : HasDerivWithinAt γ (y - x) (Icc (0 : ℝ) 1) 0 := by
    have hid : HasDerivAt (fun t : ℝ ↦ t • (y - x) + x) ((1 : ℝ) • (y - x)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).add_const x
    have hfun : (γ : ℝ → (ι → ℝ)) = fun t : ℝ ↦ t • (y - x) + x := by
      ext t i
      simp only [γ, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    rw [hfun]
    simpa only [one_smul] using hid.hasDerivWithinAt
  have hd0 : HasFDerivWithinAt (multivariatePGF p) (multivariatePGFFDeriv p x)
      (Icc (0 : ι → ℝ) 1) (γ 0) := by simpa [γ] using hd
  have hγ_deriv : HasDerivWithinAt (multivariatePGF p ∘ γ)
      (multivariatePGFFDeriv p x (y - x)) (Icc (0 : ℝ) 1) 0 :=
    hd0.comp_hasDerivWithinAt 0 h1 hmaps
  have hsl := hγ_conv.le_slope_of_hasDerivWithinAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one hγ_deriv
  have hsl' : multivariatePGFFDeriv p x (y - x) ≤ multivariatePGF p y - multivariatePGF p x := by
    simpa [γ, slope_def_field] using hsl
  simpa [multivariatePGFFDeriv_apply] using hsl'

end MultivariatePGFSubgradient

end ProbabilityTheory
