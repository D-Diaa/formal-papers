module

public import PaperLib.Analysis.Approximation.SmoothExtrema.GeneralizedMean

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exact Gradients and Sensitivity Ratios of Generalized-Mean Smooth Extrema

Building on `PaperLib.Analysis.Approximation.SmoothExtrema.GeneralizedMean`, this module derives
the exact Fréchet derivatives, chain rules, piecewise coordinate weights, sign/vanishing
properties, sensitivity ratios, and monotonicity theorems for the generalized-mean smooth extrema
${}^{\wedge} h_{p, w}^{\varepsilon}$ (`PaperLib.SmoothExtrema.smoothMin`) and
${}^{\vee} h_{p, w}^{\varepsilon}$ (`PaperLib.SmoothExtrema.smoothMax`).

For a finite nonempty index type $\iota$, $\varepsilon > 0$, $p \in \mathbb{N}$ with $p > 0$, and
positive integer weights $w : \iota \to \mathbb{N}$, the Fréchet derivative of
`smoothMin ε p w` at $y \in \mathbb{R}^{\iota}$ is
$$\mathrm{D}({}^{\wedge} h_{p, w}^{\varepsilon})(y)
  = \sum_{i \in \iota} w_i a_i(y)\, \mathrm{pr}_i,$$
where $a_i(y) =$ `smoothMinWeight ε p w y i` is defined globally without division by zero and
satisfies the exact piecewise formulas
$$a_i(y) = \begin{cases}
  c_0^+ c_{0,m}^+ / |y_i|_+ & \text{if } {}^{\wedge} h_{p, w}^{\varepsilon}(y) > 0, \\
  c_p^- c_{p,m}^- (-|y_i|_-^{2p - 1}) & \text{if } {}^{\wedge} h_{p, w}^{\varepsilon}(y) \le 0.
\end{cases}$$
Dually,
$\mathrm{D}({}^{\vee} h_{p, w}^{\varepsilon})(y) = \sum_{i \in \iota} w_i b_i(y)\, \mathrm{pr}_i$
with $b_i(y) =$ `smoothMaxWeight ε p w y i` $= a_i(-y)$.

## Main definitions

* `PaperLib.SmoothExtrema.geomSqrtFactor`, `PaperLib.SmoothExtrema.powerSqrtFactor`,
  `PaperLib.SmoothExtrema.geomMeanGradCoeff`, `PaperLib.SmoothExtrema.powerMeanGradCoeff`,
  `PaperLib.SmoothExtrema.geomProdDerivFactor`, `PaperLib.SmoothExtrema.smoothMinWeight`,
  `PaperLib.SmoothExtrema.smoothMaxWeight`: scalar outer/inner gradient coefficients and global
  division-free coordinate derivative weights.

## Main results

* `PaperLib.SmoothExtrema.hasFDerivAt_regGeomMean_posPart_sq`,
  `PaperLib.SmoothExtrema.hasFDerivAt_regPowerMean_negPart_sq`,
  `PaperLib.SmoothExtrema.hasFDerivAt_regGeomMean_negPart_sq`,
  `PaperLib.SmoothExtrema.hasFDerivAt_regPowerMean_posPart_sq`,
  `PaperLib.SmoothExtrema.hasFDerivAt_smoothMin`,
  `PaperLib.SmoothExtrema.hasFDerivAt_smoothMax`,
  `PaperLib.SmoothExtrema.hasFDerivAt_smoothMin_comp`,
  `PaperLib.SmoothExtrema.hasFDerivAt_smoothMax_comp`:
  exact Fréchet derivatives and normed-space chain rules.
* `PaperLib.SmoothExtrema.smoothMinWeight_of_pos`,
  `PaperLib.SmoothExtrema.smoothMinWeight_of_nonpos`,
  `PaperLib.SmoothExtrema.smoothMaxWeight_of_neg`,
  `PaperLib.SmoothExtrema.smoothMaxWeight_of_nonneg`:
  exact piecewise weight identities.
* `PaperLib.SmoothExtrema.smoothMinWeight_pos_of_smoothMin_pos`,
  `PaperLib.SmoothExtrema.smoothMinWeight_div_of_smoothMin_pos`,
  `PaperLib.SmoothExtrema.smoothMinWeight_pos_of_neg_entry`,
  `PaperLib.SmoothExtrema.smoothMinWeight_eq_zero_of_nonneg_entry_of_neg`,
  `PaperLib.SmoothExtrema.smoothMinWeight_div_of_smoothMin_neg`,
  `PaperLib.SmoothExtrema.smoothMaxWeight_pos_of_smoothMax_neg`,
  `PaperLib.SmoothExtrema.smoothMaxWeight_div_of_smoothMax_neg`,
  `PaperLib.SmoothExtrema.smoothMaxWeight_pos_of_pos_entry`,
  `PaperLib.SmoothExtrema.smoothMaxWeight_eq_zero_of_nonpos_entry_of_pos`,
  `PaperLib.SmoothExtrema.smoothMaxWeight_div_of_smoothMax_pos`, and ordering corollaries:
  sensitivity positivity, exact coordinate ratios, and monotonicity.

## References

* D. J. H. Garling, *Inequalities: A Journey into Linear Analysis*, Cambridge University Press,
  2007, DOI: `10.1017/cbo9780511755217`.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI: `10.1017/cbo9780511804441`.
* Z.-Q. Luo and P. Tseng, *On the Linear Convergence of Descent Methods for Convex Essentially
  Smooth Minimization*, SIAM Journal on Control and Optimization 30 (1992), no. 2, 408–425,
  DOI: `10.1137/0330025`.
-/

public section

namespace PaperLib.SmoothExtrema

section Gradient

variable {ι : Type*} [Fintype ι]

/-! ### Gradient scalar factors and global coordinate weights -/

/-- Outer square-root derivative factor
$c_0^{\square} = \bigl(2 \sqrt{M_{0, w}^{\varepsilon}(z)}\bigr)^{-1}$. -/
noncomputable def geomSqrtFactor (ε : ℝ) (w : ι → ℕ) (z : ι → ℝ) : ℝ :=
  (2 * Real.sqrt (regGeomMean ε w z))⁻¹

lemma geomSqrtFactor_def (ε : ℝ) (w : ι → ℕ) (z : ι → ℝ) :
    geomSqrtFactor ε w z = (2 * Real.sqrt (regGeomMean ε w z))⁻¹ := by rfl

/-- Outer square-root derivative factor
$c_p^{\square} = \bigl(2 \sqrt{M_{p, w}^{\varepsilon}(z)}\bigr)^{-1}$. -/
noncomputable def powerSqrtFactor (ε : ℝ) (p : ℕ) (w : ι → ℕ) (z : ι → ℝ) : ℝ :=
  (2 * Real.sqrt (regPowerMean ε p w z))⁻¹

lemma powerSqrtFactor_def (ε : ℝ) (p : ℕ) (w : ι → ℕ) (z : ι → ℝ) :
    powerSqrtFactor ε p w z = (2 * Real.sqrt (regPowerMean ε p w z))⁻¹ := by rfl

/-- Inner gradient coefficient for the regularized geometric mean:
$c_{0, m}^{\square}
  = (2 \prod_j z_j^{w_j}) / ((\sum_j w_j) M_{0, w}^{\varepsilon}(z)^{\sum_j w_j - 1})$. -/
noncomputable def geomMeanGradCoeff (ε : ℝ) (w : ι → ℕ) (z : ι → ℝ) : ℝ :=
  (2 * ∏ j : ι, (z j) ^ (w j)) /
    (weightSum w * (regGeomMean ε w z) ^ (∑ j : ι, w j - 1))

lemma geomMeanGradCoeff_def (ε : ℝ) (w : ι → ℕ) (z : ι → ℝ) :
    geomMeanGradCoeff ε w z =
      (2 * ∏ j : ι, (z j) ^ (w j)) /
        (weightSum w * (regGeomMean ε w z) ^ (∑ j : ι, w j - 1)) := by rfl

/-- Inner gradient coefficient for the regularized $p$-power mean:
$$c_{p, m}^{\square} = \frac{2}{(\sum_j w_j) M_{p, w}^{\varepsilon}(z)^{p - 1}}.$$ -/
noncomputable def powerMeanGradCoeff (ε : ℝ) (p : ℕ) (w : ι → ℕ) (z : ι → ℝ) : ℝ :=
  2 / (weightSum w * (regPowerMean ε p w z) ^ (p - 1))

lemma powerMeanGradCoeff_def (ε : ℝ) (p : ℕ) (w : ι → ℕ) (z : ι → ℝ) :
    powerMeanGradCoeff ε p w z =
      2 / (weightSum w * (regPowerMean ε p w z) ^ (p - 1)) := by rfl

/-- Division-free coordinate product derivative factor
$2 u_i^{2 w_i - 1} \prod_{j \ne i} u_j^{2 w_j}$, equal to
$(2 \prod_j u_j^{2 w_j}) / u_i$ whenever $u_i \ne 0$ and vanishing whenever any coordinate
vanishes. -/
noncomputable def geomProdDerivFactor (w : ι → ℕ) (u : ι → ℝ) (i : ι) : ℝ :=
  have := Classical.decEq ι
  2 * (u i) ^ (2 * w i - 1) * ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j)

lemma geomProdDerivFactor_def [DecidableEq ι] (w : ι → ℕ) (u : ι → ℝ) (i : ι) :
    geomProdDerivFactor w u i =
      2 * (u i) ^ (2 * w i - 1) * ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j) := by
  classical
  change 2 * (u i) ^ (2 * w i - 1) *
      ∏ j ∈ @Finset.erase ι (Classical.decEq ι) Finset.univ i, (u j) ^ (2 * w j) =
    2 * (u i) ^ (2 * w i - 1) * ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j)
  congr 2
  ext j
  simp [Finset.mem_erase]

/-- Coordinate derivative weight $a_i(y)$ appearing in
$\mathrm{D}({}^{\wedge} h_{p, w}^{\varepsilon})(y) = \sum_i w_i a_i(y)\, \mathrm{pr}_i$,
defined globally without division by zero. -/
noncomputable def smoothMinWeight (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) (i : ι) : ℝ :=
  geomSqrtFactor ε w (fun j ↦ (posPart (y j)) ^ 2) *
      (geomProdDerivFactor w (fun j ↦ posPart (y j)) i /
        (weightSum w * (regGeomMean ε w (fun j ↦ (posPart (y j)) ^ 2)) ^ (∑ j : ι, w j - 1))) +
    powerSqrtFactor ε p w (fun j ↦ (negPart (y j)) ^ 2) *
      powerMeanGradCoeff ε p w (fun j ↦ (negPart (y j)) ^ 2) *
      (-(negPart (y i)) ^ (2 * p - 1))

lemma smoothMinWeight_def (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) (i : ι) :
    smoothMinWeight ε p w y i =
      geomSqrtFactor ε w (fun j ↦ (posPart (y j)) ^ 2) *
          (geomProdDerivFactor w (fun j ↦ posPart (y j)) i /
            (weightSum w *
              (regGeomMean ε w (fun j ↦ (posPart (y j)) ^ 2)) ^ (∑ j : ι, w j - 1))) +
        powerSqrtFactor ε p w (fun j ↦ (negPart (y j)) ^ 2) *
          powerMeanGradCoeff ε p w (fun j ↦ (negPart (y j)) ^ 2) *
          (-(negPart (y i)) ^ (2 * p - 1)) := by rfl

/-- Coordinate derivative weight $b_i(y) = a_i(-y)$ appearing in
$\mathrm{D}({}^{\vee} h_{p, w}^{\varepsilon})(y) = \sum_i w_i b_i(y)\, \mathrm{pr}_i$. -/
noncomputable def smoothMaxWeight (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) (i : ι) : ℝ :=
  smoothMinWeight ε p w (-y) i

lemma smoothMaxWeight_def (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) (i : ι) :
    smoothMaxWeight ε p w y i = smoothMinWeight ε p w (-y) i := by rfl

@[simp]
lemma smoothMaxWeight_neg (ε : ℝ) (p : ℕ) (w : ι → ℕ) (y : ι → ℝ) (i : ι) :
    smoothMaxWeight ε p w (-y) i = smoothMinWeight ε p w y i := by
  rw [smoothMaxWeight_def, neg_neg]

@[simp]
lemma geomProdDerivFactor_zero {w : ι → ℕ} (hw : ∀ j, 0 < w j) (i : ι) :
    geomProdDerivFactor w 0 i = 0 := by
  classical
  have hpos : 0 < 2 * w i - 1 := by have := hw i; omega
  rw [geomProdDerivFactor_def, Pi.zero_apply, zero_pow hpos.ne', mul_zero, zero_mul]

@[simp]
lemma smoothMinWeight_zero {ε : ℝ} {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    (i : ι) :
    smoothMinWeight ε p w 0 i = 0 := by
  have hodd_pos : 0 < 2 * p - 1 := by omega
  have hpos_zero : (fun j : ι ↦ posPart ((0 : ι → ℝ) j)) = 0 :=
    funext fun _ ↦ posPart_eq_zero le_rfl
  rw [smoothMinWeight_def, hpos_zero, geomProdDerivFactor_zero hw i, zero_div, mul_zero, zero_add,
    Pi.zero_apply, negPart_eq_zero le_rfl, zero_pow hodd_pos.ne', neg_zero, mul_zero]

@[simp]
lemma smoothMaxWeight_zero {ε : ℝ} {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    (i : ι) :
    smoothMaxWeight ε p w 0 i = 0 := by
  rw [smoothMaxWeight_def, neg_zero, smoothMinWeight_zero hp hw i]

/-! ### Auxiliary algebraic identities -/

private lemma geomProdDerivFactor_mul_self {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    (u : ι → ℝ) (i : ι) :
    geomProdDerivFactor w u i * u i = 2 * ∏ j : ι, ((u j) ^ 2) ^ (w j) := by
  classical
  rw [geomProdDerivFactor_def]
  have h1 : 1 ≤ 2 * w i := by have := hw i; omega
  have hpow : (u i) ^ (2 * w i - 1) * u i = (u i) ^ (2 * w i) := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  have hprod :
      (u i) ^ (2 * w i) * ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j) =
        ∏ j : ι, ((u j) ^ 2) ^ (w j) := by
    rw [Finset.mul_prod_erase Finset.univ (fun j ↦ (u j) ^ (2 * w j)) (Finset.mem_univ i)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_mul]
  calc
    2 * (u i) ^ (2 * w i - 1) * (∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j)) * u i
        = 2 * ((u i) ^ (2 * w i - 1) * u i * ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j)) := by
          ring
    _ = 2 * ((u i) ^ (2 * w i) * ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j)) := by rw [hpow]
    _ = 2 * ∏ j : ι, ((u j) ^ 2) ^ (w j) := by rw [hprod]

private lemma geomProdDerivFactor_eq_div {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    (u : ι → ℝ) {i : ι} (hui : u i ≠ 0) :
    geomProdDerivFactor w u i = (2 * ∏ j : ι, ((u j) ^ 2) ^ (w j)) / u i := by
  rw [eq_div_iff hui]
  exact geomProdDerivFactor_mul_self hw u i

private lemma geomProdDerivFactor_eq_zero_of_exists_zero {w : ι → ℕ}
    (hw : ∀ j, 0 < w j) {u : ι → ℝ} (hu : ∃ j, u j = 0) (i : ι) :
    geomProdDerivFactor w u i = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hu
  rw [geomProdDerivFactor_def]
  by_cases hji : j₀ = i
  · subst hji
    have hpos : 0 < 2 * w j₀ - 1 := by have := hw j₀; omega
    rw [hj₀, zero_pow hpos.ne', mul_zero, zero_mul]
  · have hmem : j₀ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j₀⟩
    have hpos : 0 < 2 * w j₀ := by have := hw j₀; omega
    have hprod : ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j) = 0 :=
      Finset.prod_eq_zero hmem (by rw [hj₀, zero_pow hpos.ne'])
    rw [hprod, mul_zero]

private lemma geomProdDerivFactor_neg {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    (u : ι → ℝ) (i : ι) :
    geomProdDerivFactor w (fun j ↦ -u j) i = -geomProdDerivFactor w u i := by
  classical
  rw [geomProdDerivFactor_def, geomProdDerivFactor_def]
  have hodd : Odd (2 * w i - 1) := by
    refine ⟨w i - 1, ?_⟩
    have := hw i
    omega
  have hpowi : (-u i) ^ (2 * w i - 1) = -(u i) ^ (2 * w i - 1) := hodd.neg_pow (u i)
  have hprod :
      ∏ j ∈ Finset.univ.erase i, (-u j) ^ (2 * w j) =
        ∏ j ∈ Finset.univ.erase i, (u j) ^ (2 * w j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact (even_two_mul (w j)).neg_pow (u j)
  rw [hpowi, hprod]
  ring

private lemma rpow_inv_sub_one_eq_inv_pow {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    x ^ ((n : ℝ)⁻¹ - 1) = ((x ^ ((n : ℝ)⁻¹)) ^ (n - 1))⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Real.rpow_natCast (x ^ ((n : ℝ)⁻¹)) (n - 1), ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
  congr 1
  rw [Nat.cast_sub hn, Nat.cast_one]
  field_simp
  ring

private lemma hasDerivAt_rpow_inv_nat {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    HasDerivAt (fun t : ℝ ↦ t ^ ((n : ℝ)⁻¹))
      (((n : ℝ) * (x ^ ((n : ℝ)⁻¹)) ^ (n - 1))⁻¹) x := by
  have h := Real.hasDerivAt_rpow_const (p := (n : ℝ)⁻¹) (x := x) (Or.inl hx.ne')
  convert h using 1
  rw [rpow_inv_sub_one_eq_inv_pow hx hn, mul_inv]

private lemma hasDerivAt_sqrt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt ((2 * Real.sqrt x)⁻¹) x := by
  have h := Real.hasDerivAt_rpow_const (p := (2 : ℝ)⁻¹) (x := x) (Or.inl hx.ne')
  have hfun : (fun t : ℝ ↦ t ^ ((2 : ℝ)⁻¹)) = Real.sqrt := by
    funext t
    rw [Real.sqrt_eq_rpow, one_div]
  rw [hfun] at h
  convert h using 1
  have h1 : x ^ ((2 : ℝ)⁻¹ - 1) = (Real.sqrt x)⁻¹ := by
    rw [show (2 : ℝ)⁻¹ - 1 = -((2 : ℝ)⁻¹) by norm_num, Real.rpow_neg hx.le,
      Real.sqrt_eq_rpow, one_div]
  rw [h1, mul_inv]

/-! ### Exact Fréchet derivatives and normed-space chain rules -/

omit [Fintype ι] in
private lemma hasFDerivAt_finset_prod_real [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {y : E} (s : Finset ι)
    (hg : ∀ j ∈ s, HasFDerivAt (g j) (g' j) y) :
    HasFDerivAt (fun x : E ↦ ∏ j ∈ s, g j x)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j y) • g' i) y := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) y
  | insert a s ha ih =>
    have ha_fd : HasFDerivAt (g a) (g' a) y := hg a (Finset.mem_insert_self a s)
    have hs_fd : HasFDerivAt (fun x : E ↦ ∏ j ∈ s, g j x)
        (∑ i ∈ s, (∏ j ∈ s.erase i, g j y) • g' i) y :=
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hmul := ha_fd.mul hs_fd
    have hfun : (g a * fun x : E ↦ ∏ j ∈ s, g j x) =
        fun x : E ↦ ∏ j ∈ insert a s, g j x := by
      funext x
      simp only [Pi.mul_apply, Finset.prod_insert ha]
    rw [hfun] at hmul
    refine hmul.congr_fderiv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    have hnotmem : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnotmem, smul_smul]

private lemma hasFDerivAt_prod_sq_pow {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt (fun s ↦ (u s) ^ 2) (2 * u t) t) (y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ ∏ j : ι, ((u (x j)) ^ 2) ^ (w j))
      (∑ i : ι, ((w i : ℝ) * geomProdDerivFactor w (fun j ↦ u (y j)) i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := by
  classical
  have hcoord : ∀ j : ι,
      HasFDerivAt (fun x : ι → ℝ ↦ ((u (x j)) ^ 2) ^ (w j))
        (((w j : ℝ) * ((u (y j)) ^ 2) ^ (w j - 1) * (2 * u (y j))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
    intro j
    have hproj : HasFDerivAt (fun x : ι → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt
    have hsq : HasFDerivAt ((fun s : ℝ ↦ (u s) ^ 2) ∘ fun x : ι → ℝ ↦ x j)
        ((2 * u (y j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y :=
      (hu (y j)).comp_hasFDerivAt y hproj
    have hpow : HasFDerivAt ((fun s : ℝ ↦ s ^ (w j)) ∘ (fun s : ℝ ↦ (u s) ^ 2) ∘
          fun x : ι → ℝ ↦ x j)
        (((w j : ℝ) * ((u (y j)) ^ 2) ^ (w j - 1)) • (2 * u (y j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y :=
      (hasDerivAt_pow (w j) ((u (y j)) ^ 2)).comp_hasFDerivAt y hsq
    refine hpow.congr_fderiv ?_
    rw [smul_smul]
  have hprod := hasFDerivAt_finset_prod_real Finset.univ (fun j _ ↦ hcoord j)
  refine hprod.congr_fderiv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [geomProdDerivFactor_def]
  have hwi : 1 ≤ w i := hw i
  have hpowi : ((u (y i)) ^ 2) ^ (w i - 1) * u (y i) = (u (y i)) ^ (2 * w i - 1) := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hprod_eq :
      ∏ j ∈ Finset.univ.erase i, ((u (y j)) ^ 2) ^ (w j) =
        ∏ j ∈ Finset.univ.erase i, (u (y j)) ^ (2 * w j) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
  rw [hprod_eq]
  calc
    (∏ j ∈ Finset.univ.erase i, (u (y j)) ^ (2 * w j)) *
          ((w i : ℝ) * ((u (y i)) ^ 2) ^ (w i - 1) * (2 * u (y i)))
        = (∏ j ∈ Finset.univ.erase i, (u (y j)) ^ (2 * w j)) *
            ((w i : ℝ) * (2 * (((u (y i)) ^ 2) ^ (w i - 1) * u (y i)))) := by ring
    _ = (∏ j ∈ Finset.univ.erase i, (u (y j)) ^ (2 * w j)) *
          ((w i : ℝ) * (2 * (u (y i)) ^ (2 * w i - 1))) := by rw [hpowi]
    _ = (w i : ℝ) *
          (2 * (u (y i)) ^ (2 * w i - 1) *
            ∏ j ∈ Finset.univ.erase i, (u (y j)) ^ (2 * w j)) := by ring

private lemma hasFDerivAt_regGeomMean_sq [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt (fun s ↦ (u s) ^ 2) (2 * u t) t) (y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ regGeomMean ε w (fun j ↦ (u (x j)) ^ 2))
      (∑ i : ι,
        ((w i : ℝ) *
          (geomProdDerivFactor w (fun j ↦ u (y j)) i /
            (weightSum w * (regGeomMean ε w (fun j ↦ (u (y j)) ^ 2)) ^ (∑ j : ι, w j - 1)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := by
  have hW_pos : 0 < ∑ j : ι, w j := sum_weights_pos hw
  have hprod := hasFDerivAt_prod_sq_pow hw hu y
  have hinner :
      HasFDerivAt
        (fun x : ι → ℝ ↦ ε ^ (∑ j : ι, w j) + ∏ j : ι, ((u (x j)) ^ 2) ^ (w j))
        (∑ i : ι, ((w i : ℝ) * geomProdDerivFactor w (fun j ↦ u (y j)) i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
    hprod.const_add (ε ^ (∑ j : ι, w j))
  have hbase_pos : 0 < ε ^ (∑ j : ι, w j) + ∏ j : ι, ((u (y j)) ^ 2) ^ (w j) :=
    add_pos_of_pos_of_nonneg (pow_pos hε _)
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (sq_nonneg _) _)
  have houter := hasDerivAt_rpow_inv_nat hbase_pos hW_pos
  have hcomp := houter.comp_hasFDerivAt y hinner
  have hfun :
      ((fun t : ℝ ↦ t ^ (((∑ j : ι, w j : ℕ) : ℝ)⁻¹)) ∘
        fun x : ι → ℝ ↦ ε ^ (∑ j : ι, w j) + ∏ j : ι, ((u (x j)) ^ 2) ^ (w j)) =
        fun x : ι → ℝ ↦ regGeomMean ε w (fun j ↦ (u (x j)) ^ 2) := by
    funext x
    simp only [Function.comp_apply, regGeomMean_def, weightSum_eq_natCast]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [regGeomMean_def, weightSum_eq_natCast]
  ring

/-- Exact Fréchet derivative of $y \mapsto M_{0, w}^{\varepsilon}(|y|_+^2)$. -/
theorem hasFDerivAt_regGeomMean_posPart_sq [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {w : ι → ℕ} (hw : ∀ j, 0 < w j) (y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ regGeomMean ε w (fun j ↦ (posPart (x j)) ^ 2))
      (∑ i : ι,
        ((w i : ℝ) *
          (geomProdDerivFactor w (fun j ↦ posPart (y j)) i /
            (weightSum w *
              (regGeomMean ε w (fun j ↦ (posPart (y j)) ^ 2)) ^ (∑ j : ι, w j - 1)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
  hasFDerivAt_regGeomMean_sq hε hw hasDerivAt_posPart_sq y

/-- Exact Fréchet derivative of $y \mapsto M_{0, w}^{\varepsilon}(|y|_-^2)$. -/
theorem hasFDerivAt_regGeomMean_negPart_sq [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {w : ι → ℕ} (hw : ∀ j, 0 < w j) (y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ regGeomMean ε w (fun j ↦ (negPart (x j)) ^ 2))
      (∑ i : ι,
        ((w i : ℝ) *
          (geomProdDerivFactor w (fun j ↦ negPart (y j)) i /
            (weightSum w *
              (regGeomMean ε w (fun j ↦ (negPart (y j)) ^ 2)) ^ (∑ j : ι, w j - 1)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
  hasFDerivAt_regGeomMean_sq hε hw hasDerivAt_negPart_sq y

private lemma hasFDerivAt_regPowerMean_sq [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt (fun s ↦ (u s) ^ 2) (2 * u t) t) (y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ regPowerMean ε p w (fun j ↦ (u (x j)) ^ 2))
      (∑ i : ι,
        ((w i : ℝ) *
          (powerMeanGradCoeff ε p w (fun j ↦ (u (y j)) ^ 2) * (u (y i)) ^ (2 * p - 1))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := by
  have hW_pos : 0 < weightSum w := weightSum_pos hw
  have hterm : ∀ j : ι,
      HasFDerivAt (fun x : ι → ℝ ↦ (w j : ℝ) * ((u (x j)) ^ 2) ^ p)
        (((w j : ℝ) * (p : ℝ) * (2 * (u (y j)) ^ (2 * p - 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
    intro j
    have hproj : HasFDerivAt (fun x : ι → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt
    have hsq : HasFDerivAt ((fun s : ℝ ↦ (u s) ^ 2) ∘ fun x : ι → ℝ ↦ x j)
        ((2 * u (y j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y :=
      (hu (y j)).comp_hasFDerivAt y hproj
    have hpow : HasFDerivAt ((fun s : ℝ ↦ s ^ p) ∘ (fun s : ℝ ↦ (u s) ^ 2) ∘
          fun x : ι → ℝ ↦ x j)
        (((p : ℝ) * ((u (y j)) ^ 2) ^ (p - 1)) • (2 * u (y j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y :=
      (hasDerivAt_pow p ((u (y j)) ^ 2)).comp_hasFDerivAt y hsq
    have hmul : HasFDerivAt (fun x : ι → ℝ ↦ (w j : ℝ) * ((u (x j)) ^ 2) ^ p)
        ((w j : ℝ) • ((p : ℝ) * ((u (y j)) ^ 2) ^ (p - 1)) • (2 * u (y j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y :=
      hpow.const_mul (w j : ℝ)
    refine hmul.congr_fderiv ?_
    rw [smul_smul, smul_smul]
    congr 1
    have hpow_eq : ((u (y j)) ^ 2) ^ (p - 1) * u (y j) = (u (y j)) ^ (2 * p - 1) := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      omega
    calc
      (w j : ℝ) * ((p : ℝ) * ((u (y j)) ^ 2) ^ (p - 1)) * (2 * u (y j))
          = (w j : ℝ) * (p : ℝ) * (2 * (((u (y j)) ^ 2) ^ (p - 1) * u (y j))) := by ring
      _ = (w j : ℝ) * (p : ℝ) * (2 * (u (y j)) ^ (2 * p - 1)) := by rw [hpow_eq]
  have hsum :
      HasFDerivAt (fun x : ι → ℝ ↦ ∑ j : ι, (w j : ℝ) * ((u (x j)) ^ 2) ^ p)
        (∑ i : ι, ((w i : ℝ) * (p : ℝ) * (2 * (u (y i)) ^ (2 * p - 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
    HasFDerivAt.fun_sum fun j _ ↦ hterm j
  have hinner :
      HasFDerivAt
        (fun x : ι → ℝ ↦ ε ^ p + (weightSum w)⁻¹ * ∑ j : ι, (w j : ℝ) * ((u (x j)) ^ 2) ^ p)
        ((weightSum w)⁻¹ •
          ∑ i : ι, ((w i : ℝ) * (p : ℝ) * (2 * (u (y i)) ^ (2 * p - 1))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
    (hsum.const_mul (weightSum w)⁻¹).const_add (ε ^ p)
  have hbase_pos :
      0 < ε ^ p + (weightSum w)⁻¹ * ∑ j : ι, (w j : ℝ) * ((u (y j)) ^ 2) ^ p :=
    add_pos_of_pos_of_nonneg (pow_pos hε _) <|
      mul_nonneg (inv_nonneg.mpr hW_pos.le) <|
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sq_nonneg _) _)
  have houter := hasDerivAt_rpow_inv_nat hbase_pos hp
  have hcomp := houter.comp_hasFDerivAt y hinner
  have hfun :
      ((fun t : ℝ ↦ t ^ ((p : ℝ)⁻¹)) ∘
        fun x : ι → ℝ ↦ ε ^ p + (weightSum w)⁻¹ * ∑ j : ι, (w j : ℝ) * ((u (x j)) ^ 2) ^ p) =
        fun x : ι → ℝ ↦ regPowerMean ε p w (fun j ↦ (u (x j)) ^ 2) := by
    funext x
    simp only [Function.comp_apply, regPowerMean_def]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  rw [smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  rw [powerMeanGradCoeff_def, regPowerMean_def]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  field_simp

/-- Exact Fréchet derivative of $y \mapsto M_{p, w}^{\varepsilon}(|y|_-^2)$. -/
theorem hasFDerivAt_regPowerMean_negPart_sq [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ j, 0 < w j) (y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ regPowerMean ε p w (fun j ↦ (negPart (x j)) ^ 2))
      (∑ i : ι,
        ((w i : ℝ) *
          (powerMeanGradCoeff ε p w (fun j ↦ (negPart (y j)) ^ 2) *
            (negPart (y i)) ^ (2 * p - 1))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
  hasFDerivAt_regPowerMean_sq hε hp hw hasDerivAt_negPart_sq y

/-- Exact Fréchet derivative of $y \mapsto M_{p, w}^{\varepsilon}(|y|_+^2)$. -/
theorem hasFDerivAt_regPowerMean_posPart_sq [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ j, 0 < w j) (y : ι → ℝ) :
    HasFDerivAt (fun x : ι → ℝ ↦ regPowerMean ε p w (fun j ↦ (posPart (x j)) ^ 2))
      (∑ i : ι,
        ((w i : ℝ) *
          (powerMeanGradCoeff ε p w (fun j ↦ (posPart (y j)) ^ 2) *
            (posPart (y i)) ^ (2 * p - 1))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y :=
  hasFDerivAt_regPowerMean_sq hε hp hw hasDerivAt_posPart_sq y

/-- Exact Fréchet derivative of `smoothMin ε p w` at every $y \in \mathbb{R}^{\iota}$. -/
theorem hasFDerivAt_smoothMin [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) (y : ι → ℝ) :
    HasFDerivAt (smoothMin ε p w)
      (∑ i : ι, ((w i : ℝ) * smoothMinWeight ε p w y i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := by
  have hM0_pos : 0 < regGeomMean ε w (fun j ↦ (posPart (y j)) ^ 2) :=
    regGeomMean_pos hε hw fun j ↦ posPart_sq_nonneg (y j)
  have hMp_pos : 0 < regPowerMean ε p w (fun j ↦ (negPart (y j)) ^ 2) :=
    regPowerMean_pos hε hp w fun j ↦ negPart_sq_nonneg (y j)
  have hsqrt0 := (hasDerivAt_sqrt_pos hM0_pos).comp_hasFDerivAt y
    (hasFDerivAt_regGeomMean_posPart_sq hε hw y)
  have hsqrtp := (hasDerivAt_sqrt_pos hMp_pos).comp_hasFDerivAt y
    (hasFDerivAt_regPowerMean_negPart_sq hε hp hw y)
  have hsub : HasFDerivAt (smoothMin ε p w)
      ((2 * Real.sqrt (regGeomMean ε w (fun j ↦ (posPart (y j)) ^ 2)))⁻¹ •
          (∑ i : ι,
            ((w i : ℝ) *
              (geomProdDerivFactor w (fun j ↦ posPart (y j)) i /
                (weightSum w *
                  (regGeomMean ε w (fun j ↦ (posPart (y j)) ^ 2)) ^ (∑ j : ι, w j - 1)))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) -
        (2 * Real.sqrt (regPowerMean ε p w (fun j ↦ (negPart (y j)) ^ 2)))⁻¹ •
          (∑ i : ι,
            ((w i : ℝ) *
              (powerMeanGradCoeff ε p w (fun j ↦ (negPart (y j)) ^ 2) *
                (negPart (y i)) ^ (2 * p - 1))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)) y := by
    convert hsqrt0.sub hsqrtp using 1
    ext x
    exact smoothMin_def ε p w x
  refine hsub.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smoothMinWeight_def, geomSqrtFactor_def, powerSqrtFactor_def]
  ring

/-- Exact Fréchet derivative of `smoothMax ε p w` at every $y \in \mathbb{R}^{\iota}$. -/
theorem hasFDerivAt_smoothMax [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) (y : ι → ℝ) :
    HasFDerivAt (smoothMax ε p w)
      (∑ i : ι, ((w i : ℝ) * smoothMaxWeight ε p w y i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) y := by
  have hmin := hasFDerivAt_smoothMin hε hp hw (-y)
  have hneg : HasFDerivAt (fun x : ι → ℝ ↦ -x) (-ContinuousLinearMap.id ℝ (ι → ℝ)) y :=
    (hasFDerivAt_id y).neg
  have hcomp : HasFDerivAt (smoothMax ε p w)
      (-((∑ i : ι, ((w i : ℝ) * smoothMinWeight ε p w (-y) i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (-ContinuousLinearMap.id ℝ (ι → ℝ)))) y := by
    convert (hmin.comp y hneg).neg using 1
    ext x
    exact smoothMax_eq_neg_smoothMin_neg ε p w x
  refine hcomp.congr_fderiv ?_
  ext v
  simp [smoothMaxWeight_def]

/-- Normed-space Fréchet chain rule for `smoothMin ε p w` composed with differentiable scalar
functions $f_i : E \to \mathbb{R}$. -/
theorem hasFDerivAt_smoothMin_comp [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : E} (hf : ∀ i, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun u ↦ smoothMin ε p w (fun i ↦ f i u))
      (∑ i : ι, ((w i : ℝ) * smoothMinWeight ε p w (fun j ↦ f j x) i) • f' i) x := by
  have hpi : HasFDerivAt (fun u ↦ fun i ↦ f i u) (ContinuousLinearMap.pi f') x :=
    hasFDerivAt_pi.mpr hf
  have hcomp : HasFDerivAt (smoothMin ε p w ∘ fun u i ↦ f i u)
      ((∑ i : ι, ((w i : ℝ) * smoothMinWeight ε p w (fun j ↦ f j x) i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.pi f')) x :=
    HasFDerivAt.comp x (hasFDerivAt_smoothMin hε hp hw (fun j ↦ f j x)) hpi
  refine hcomp.congr_fderiv ?_
  ext v
  simp

/-- Normed-space Fréchet chain rule for `smoothMax ε p w` composed with differentiable scalar
functions $f_i : E \to \mathbb{R}$. -/
theorem hasFDerivAt_smoothMax_comp [Nonempty ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j)
    {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {x : E} (hf : ∀ i, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun u ↦ smoothMax ε p w (fun i ↦ f i u))
      (∑ i : ι, ((w i : ℝ) * smoothMaxWeight ε p w (fun j ↦ f j x) i) • f' i) x := by
  have hpi : HasFDerivAt (fun u ↦ fun i ↦ f i u) (ContinuousLinearMap.pi f') x :=
    hasFDerivAt_pi.mpr hf
  have hcomp : HasFDerivAt (smoothMax ε p w ∘ fun u i ↦ f i u)
      ((∑ i : ι, ((w i : ℝ) * smoothMaxWeight ε p w (fun j ↦ f j x) i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.pi f')) x :=
    HasFDerivAt.comp x (hasFDerivAt_smoothMax hε hp hw (fun j ↦ f j x)) hpi
  refine hcomp.congr_fderiv ?_
  ext v
  simp

/-! ### Exact piecewise coordinate weight formulas -/

/-- When ${}^{\wedge} h_{p, w}^{\varepsilon}(y) > 0$, every coordinate is positive and
$a_i(y) = c_0^+ c_{0, m}^+ / |y_i|_+$. -/
theorem smoothMinWeight_of_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ} (hy : 0 < smoothMin ε p w y)
    (i : ι) :
    smoothMinWeight ε p w y i =
      geomSqrtFactor ε w (fun j ↦ (posPart (y j)) ^ 2) *
        geomMeanGradCoeff ε w (fun j ↦ (posPart (y j)) ^ 2) / posPart (y i) := by
  have hall : ∀ j, 0 < y j := by
    have hinf := (smoothMin_pos_iff hε hp hw y).mp hy
    exact fun j ↦ (Finset.lt_inf'_iff Finset.univ_nonempty).mp hinf j (Finset.mem_univ j)
  have hneg_zero : negPart (y i) = 0 := negPart_eq_zero (hall i).le
  have hpos_ne : posPart (y i) ≠ 0 := by
    rw [posPart_eq_self (hall i).le]
    exact (hall i).ne'
  have hodd_pos : 0 < 2 * p - 1 := by omega
  rw [smoothMinWeight_def, hneg_zero, zero_pow hodd_pos.ne', neg_zero, mul_zero, add_zero,
    geomProdDerivFactor_eq_div hw (fun j ↦ posPart (y j)) hpos_ne, geomMeanGradCoeff_def]
  ring

/-- When ${}^{\wedge} h_{p, w}^{\varepsilon}(y) \le 0$, some coordinate is nonpositive and
$a_i(y) = c_p^- c_{p, m}^- (-|y_i|_-^{2p - 1})$. -/
theorem smoothMinWeight_of_nonpos [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ} (hy : smoothMin ε p w y ≤ 0)
    (i : ι) :
    smoothMinWeight ε p w y i =
      powerSqrtFactor ε p w (fun j ↦ (negPart (y j)) ^ 2) *
        powerMeanGradCoeff ε p w (fun j ↦ (negPart (y j)) ^ 2) *
        (-(negPart (y i)) ^ (2 * p - 1)) := by
  have hex : ∃ j, posPart (y j) = 0 := by
    have hnot : ¬ (0 < Finset.univ.inf' Finset.univ_nonempty y) := by
      intro hpos
      exact not_lt_of_ge hy ((smoothMin_pos_iff hε hp hw y).mpr hpos)
    rw [Finset.lt_inf'_iff] at hnot
    push Not at hnot
    obtain ⟨j, _, hj⟩ := hnot
    exact ⟨j, posPart_eq_zero hj⟩
  rw [smoothMinWeight_def, geomProdDerivFactor_eq_zero_of_exists_zero hw hex i, zero_div, mul_zero,
    zero_add]

/-- When ${}^{\vee} h_{p, w}^{\varepsilon}(y) < 0$, every coordinate is negative and
$b_i(y) = c_0^- c_{0, m}^- / (-|y_i|_-)$. -/
theorem smoothMaxWeight_of_neg [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ} (hy : smoothMax ε p w y < 0)
    (i : ι) :
    smoothMaxWeight ε p w y i =
      geomSqrtFactor ε w (fun j ↦ (negPart (y j)) ^ 2) *
        geomMeanGradCoeff ε w (fun j ↦ (negPart (y j)) ^ 2) / (-negPart (y i)) := by
  have hy_neg : 0 < smoothMin ε p w (-y) := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_lt_zero] at hy
  rw [smoothMaxWeight_def, smoothMinWeight_of_pos hε hp hw hy_neg i]
  have hfun : (fun j ↦ (posPart ((-y) j)) ^ 2) = fun j ↦ (negPart (y j)) ^ 2 :=
    funext fun j ↦ posPart_neg_sq (y j)
  rw [hfun, Pi.neg_apply, posPart_neg]

/-- When ${}^{\vee} h_{p, w}^{\varepsilon}(y) \ge 0$, some coordinate is nonnegative and
$b_i(y) = c_p^+ c_{p, m}^+ |y_i|_+^{2p - 1}$. -/
theorem smoothMaxWeight_of_nonneg [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ}
    (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ} (hy : 0 ≤ smoothMax ε p w y)
    (i : ι) :
    smoothMaxWeight ε p w y i =
      powerSqrtFactor ε p w (fun j ↦ (posPart (y j)) ^ 2) *
        powerMeanGradCoeff ε p w (fun j ↦ (posPart (y j)) ^ 2) *
        (posPart (y i)) ^ (2 * p - 1) := by
  have hy_nonpos : smoothMin ε p w (-y) ≤ 0 := by
    rwa [smoothMax_eq_neg_smoothMin_neg, Left.nonneg_neg_iff] at hy
  rw [smoothMaxWeight_def, smoothMinWeight_of_nonpos hε hp hw hy_nonpos i]
  have hfun : (fun j ↦ (negPart ((-y) j)) ^ 2) = fun j ↦ (posPart (y j)) ^ 2 :=
    funext fun j ↦ negPart_neg_sq (y j)
  have hodd : Odd (2 * p - 1) := ⟨p - 1, by omega⟩
  rw [hfun, Pi.neg_apply, negPart_neg, hodd.neg_pow, neg_neg]

/-! ### Positivity, sensitivity ratios, and coordinatewise monotonicity -/

private lemma geomSqrtFactor_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ j, 0 < w j) {z : ι → ℝ} (hz : ∀ j, 0 ≤ z j) :
    0 < geomSqrtFactor ε w z := by
  rw [geomSqrtFactor_def]
  exact inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr (regGeomMean_pos hε hw hz)))

private lemma powerSqrtFactor_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p) (w : ι → ℕ)
    {z : ι → ℝ} (hz : ∀ j, 0 ≤ z j) :
    0 < powerSqrtFactor ε p w z := by
  rw [powerSqrtFactor_def]
  exact inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr (regPowerMean_pos hε hp w hz)))

private lemma geomMeanGradCoeff_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {w : ι → ℕ}
    (hw : ∀ j, 0 < w j) {z : ι → ℝ} (hz : ∀ j, 0 < z j) :
    0 < geomMeanGradCoeff ε w z := by
  rw [geomMeanGradCoeff_def]
  refine div_pos
    (mul_pos zero_lt_two (Finset.prod_pos fun j _ ↦ pow_pos (hz j) _))
    (mul_pos (weightSum_pos hw) (pow_pos (regGeomMean_pos hε hw fun j ↦ (hz j).le) _))

private lemma powerMeanGradCoeff_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 0 < p)
    {w : ι → ℕ} (hw : ∀ j, 0 < w j) {z : ι → ℝ} (hz : ∀ j, 0 ≤ z j) :
    0 < powerMeanGradCoeff ε p w z := by
  rw [powerMeanGradCoeff_def]
  exact div_pos zero_lt_two (mul_pos (weightSum_pos hw) (pow_pos (regPowerMean_pos hε hp w hz) _))

/-- When ${}^{\wedge} h_{p, w}^{\varepsilon}(y) > 0$, every coordinate weight $a_i(y)$ is strictly
positive. -/
theorem smoothMinWeight_pos_of_smoothMin_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : 0 < smoothMin ε p w y) (i : ι) :
    0 < smoothMinWeight ε p w y i := by
  have hall : ∀ j, 0 < y j := by
    have hinf := (smoothMin_pos_iff hε hp hw y).mp hy
    exact fun j ↦ (Finset.lt_inf'_iff Finset.univ_nonempty).mp hinf j (Finset.mem_univ j)
  rw [smoothMinWeight_of_pos hε hp hw hy i, posPart_eq_self (hall i).le]
  have hz_pos : ∀ j, 0 < (posPart (y j)) ^ 2 := fun j ↦ by
    rw [posPart_eq_self (hall j).le]
    exact sq_pos_of_pos (hall j)
  exact div_pos
    (mul_pos (geomSqrtFactor_pos hε hw fun j ↦ (hz_pos j).le) (geomMeanGradCoeff_pos hε hw hz_pos))
    (hall i)

/-- Sensitivity ratio when ${}^{\wedge} h_{p, w}^{\varepsilon}(y) > 0$:
$a_i(y) / a_j(y) = y_j / y_i$ for all $i, j \in \iota$. -/
theorem smoothMinWeight_div_of_smoothMin_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : 0 < smoothMin ε p w y) (i j : ι) :
    smoothMinWeight ε p w y i / smoothMinWeight ε p w y j = y j / y i := by
  have hall : ∀ k, 0 < y k := by
    have hinf := (smoothMin_pos_iff hε hp hw y).mp hy
    exact fun k ↦ (Finset.lt_inf'_iff Finset.univ_nonempty).mp hinf k (Finset.mem_univ k)
  rw [smoothMinWeight_of_pos hε hp hw hy i, smoothMinWeight_of_pos hε hp hw hy j,
    posPart_eq_self (hall i).le, posPart_eq_self (hall j).le]
  have hz_pos : ∀ k, 0 < (posPart (y k)) ^ 2 := fun k ↦ by
    rw [posPart_eq_self (hall k).le]
    exact sq_pos_of_pos (hall k)
  have hc_pos :
      0 < geomSqrtFactor ε w (fun k ↦ (posPart (y k)) ^ 2) *
        geomMeanGradCoeff ε w (fun k ↦ (posPart (y k)) ^ 2) :=
    mul_pos (geomSqrtFactor_pos hε hw fun k ↦ (hz_pos k).le) (geomMeanGradCoeff_pos hε hw hz_pos)
  rw [div_div_div_eq, mul_comm (y i), mul_div_mul_left _ _ hc_pos.ne']

/-- When ${}^{\wedge} h_{p, w}^{\varepsilon}(y) < 0$ and $y_i < 0$, the coordinate weight $a_i(y)$
is strictly positive. -/
theorem smoothMinWeight_pos_of_neg_entry [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : smoothMin ε p w y < 0) {i : ι} (hi : y i < 0) :
    0 < smoothMinWeight ε p w y i := by
  rw [smoothMinWeight_of_nonpos hε hp hw hy.le i, negPart_eq_self hi.le]
  have hodd : Odd (2 * p - 1) := ⟨p - 1, by omega⟩
  have hneg_pow : -(y i) ^ (2 * p - 1) = (-y i) ^ (2 * p - 1) := (hodd.neg_pow (y i)).symm
  rw [hneg_pow]
  exact mul_pos
    (mul_pos (powerSqrtFactor_pos hε hp w fun j ↦ negPart_sq_nonneg (y j))
      (powerMeanGradCoeff_pos hε hp hw fun j ↦ negPart_sq_nonneg (y j)))
    (pow_pos (neg_pos.mpr hi) _)

/-- When ${}^{\wedge} h_{p, w}^{\varepsilon}(y) < 0$ and $y_i \ge 0$, the coordinate weight
$a_i(y)$ vanishes. -/
theorem smoothMinWeight_eq_zero_of_nonneg_entry_of_neg [Nonempty ι] {ε : ℝ}
    (hε : 0 < ε) {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : smoothMin ε p w y < 0) {i : ι} (hi : 0 ≤ y i) :
    smoothMinWeight ε p w y i = 0 := by
  have hodd_pos : 0 < 2 * p - 1 := by omega
  rw [smoothMinWeight_of_nonpos hε hp hw hy.le i, negPart_eq_zero hi, zero_pow hodd_pos.ne',
    neg_zero, mul_zero]

/-- Sensitivity ratio when ${}^{\wedge} h_{p, w}^{\varepsilon}(y) < 0$ and $y_i, y_j < 0$:
$a_i(y) / a_j(y) = |y_i|^{2p - 1} / |y_j|^{2p - 1}$. -/
theorem smoothMinWeight_div_of_smoothMin_neg [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : smoothMin ε p w y < 0) {i j : ι} (hi : y i < 0) (hj : y j < 0) :
    smoothMinWeight ε p w y i / smoothMinWeight ε p w y j =
      |y i| ^ (2 * p - 1) / |y j| ^ (2 * p - 1) := by
  rw [smoothMinWeight_of_nonpos hε hp hw hy.le i, smoothMinWeight_of_nonpos hε hp hw hy.le j,
    negPart_eq_self hi.le, negPart_eq_self hj.le, abs_of_neg hi, abs_of_neg hj]
  have hodd : Odd (2 * p - 1) := ⟨p - 1, by omega⟩
  have hpi : -(y i) ^ (2 * p - 1) = (-y i) ^ (2 * p - 1) := (hodd.neg_pow (y i)).symm
  have hpj : -(y j) ^ (2 * p - 1) = (-y j) ^ (2 * p - 1) := (hodd.neg_pow (y j)).symm
  rw [hpi, hpj]
  have hc_pos :
      0 < powerSqrtFactor ε p w (fun k ↦ (negPart (y k)) ^ 2) *
        powerMeanGradCoeff ε p w (fun k ↦ (negPart (y k)) ^ 2) :=
    mul_pos (powerSqrtFactor_pos hε hp w fun k ↦ negPart_sq_nonneg (y k))
      (powerMeanGradCoeff_pos hε hp hw fun k ↦ negPart_sq_nonneg (y k))
  exact mul_div_mul_left _ _ hc_pos.ne'

/-- When ${}^{\vee} h_{p, w}^{\varepsilon}(y) < 0$, every coordinate weight $b_i(y)$ is strictly
positive. -/
theorem smoothMaxWeight_pos_of_smoothMax_neg [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : smoothMax ε p w y < 0) (i : ι) :
    0 < smoothMaxWeight ε p w y i := by
  have hy_neg : 0 < smoothMin ε p w (-y) := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_lt_zero] at hy
  exact smoothMinWeight_pos_of_smoothMin_pos hε hp hw hy_neg i

/-- Sensitivity ratio when ${}^{\vee} h_{p, w}^{\varepsilon}(y) < 0$:
$b_i(y) / b_j(y) = |y_j| / |y_i|$ for all $i, j \in \iota$. -/
theorem smoothMaxWeight_div_of_smoothMax_neg [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : smoothMax ε p w y < 0) (i j : ι) :
    smoothMaxWeight ε p w y i / smoothMaxWeight ε p w y j = |y j| / |y i| := by
  have hy_neg : 0 < smoothMin ε p w (-y) := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_lt_zero] at hy
  have hall : ∀ k, y k < 0 := by
    have hsup := (smoothMax_lt_zero_iff hε hp hw y).mp hy
    exact fun k ↦ (Finset.sup'_lt_iff Finset.univ_nonempty).mp hsup k (Finset.mem_univ k)
  rw [smoothMaxWeight_def, smoothMaxWeight_def,
    smoothMinWeight_div_of_smoothMin_pos hε hp hw hy_neg i j, Pi.neg_apply, Pi.neg_apply,
    abs_of_neg (hall j), abs_of_neg (hall i)]

/-- When ${}^{\vee} h_{p, w}^{\varepsilon}(y) > 0$ and $y_i > 0$, the coordinate weight $b_i(y)$
is strictly positive. -/
theorem smoothMaxWeight_pos_of_pos_entry [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : 0 < smoothMax ε p w y) {i : ι} (hi : 0 < y i) :
    0 < smoothMaxWeight ε p w y i := by
  have hy_neg : smoothMin ε p w (-y) < 0 := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_pos] at hy
  exact smoothMinWeight_pos_of_neg_entry hε hp hw hy_neg (neg_lt_zero.mpr hi)

/-- When ${}^{\vee} h_{p, w}^{\varepsilon}(y) > 0$ and $y_i \le 0$, the coordinate weight
$b_i(y)$ vanishes. -/
theorem smoothMaxWeight_eq_zero_of_nonpos_entry_of_pos [Nonempty ι] {ε : ℝ}
    (hε : 0 < ε) {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : 0 < smoothMax ε p w y) {i : ι} (hi : y i ≤ 0) :
    smoothMaxWeight ε p w y i = 0 := by
  have hy_neg : smoothMin ε p w (-y) < 0 := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_pos] at hy
  exact smoothMinWeight_eq_zero_of_nonneg_entry_of_neg hε hp hw hy_neg (neg_nonneg.mpr hi)

/-- Sensitivity ratio when ${}^{\vee} h_{p, w}^{\varepsilon}(y) > 0$ and $y_i, y_j > 0$:
$b_i(y) / b_j(y) = y_i^{2p - 1} / y_j^{2p - 1}$. -/
theorem smoothMaxWeight_div_of_smoothMax_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : 0 < smoothMax ε p w y) {i j : ι} (hi : 0 < y i) (hj : 0 < y j) :
    smoothMaxWeight ε p w y i / smoothMaxWeight ε p w y j =
      (y i) ^ (2 * p - 1) / (y j) ^ (2 * p - 1) := by
  have hy_neg : smoothMin ε p w (-y) < 0 := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_pos] at hy
  rw [smoothMaxWeight_def, smoothMaxWeight_def,
    smoothMinWeight_div_of_smoothMin_neg hε hp hw hy_neg (neg_lt_zero.mpr hi) (neg_lt_zero.mpr hj),
    Pi.neg_apply, Pi.neg_apply, abs_neg, abs_neg, abs_of_pos hi, abs_of_pos hj]

/-- Ordering of `smoothMinWeight` in the positive regime: smaller positive coordinates receive
strictly larger gradient weights ($y_i < y_j \implies a_j(y) < a_i(y)$). -/
theorem smoothMinWeight_lt_of_lt_of_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : 0 < smoothMin ε p w y) {i j : ι} (hij : y i < y j) :
    smoothMinWeight ε p w y j < smoothMinWeight ε p w y i := by
  have hall : ∀ k, 0 < y k := by
    have hinf := (smoothMin_pos_iff hε hp hw y).mp hy
    exact fun k ↦ (Finset.lt_inf'_iff Finset.univ_nonempty).mp hinf k (Finset.mem_univ k)
  have haj_pos := smoothMinWeight_pos_of_smoothMin_pos hε hp hw hy j
  have hdiv := smoothMinWeight_div_of_smoothMin_pos hε hp hw hy i j
  have hgt : 1 < smoothMinWeight ε p w y i / smoothMinWeight ε p w y j := by
    rw [hdiv]
    exact (one_lt_div (hall i)).mpr hij
  exact (one_lt_div haj_pos).mp hgt

/-- Ordering of `smoothMinWeight` in the negative regime: more negative coordinates receive
strictly larger gradient weights ($y_i < y_j < 0 \implies a_j(y) < a_i(y)$). -/
theorem smoothMinWeight_lt_of_lt_of_neg [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : smoothMin ε p w y < 0) {i j : ι} (hij : y i < y j) (hj : y j < 0) :
    smoothMinWeight ε p w y j < smoothMinWeight ε p w y i := by
  have hi : y i < 0 := hij.trans hj
  have haj_pos := smoothMinWeight_pos_of_neg_entry hε hp hw hy hj
  have hdiv := smoothMinWeight_div_of_smoothMin_neg hε hp hw hy hi hj
  have hpow_lt : |y j| ^ (2 * p - 1) < |y i| ^ (2 * p - 1) := by
    rw [abs_of_neg hj, abs_of_neg hi]
    exact pow_lt_pow_left₀ (neg_lt_neg hij) (neg_nonneg.mpr hj.le) (by omega)
  have hgt : 1 < smoothMinWeight ε p w y i / smoothMinWeight ε p w y j := by
    rw [hdiv]
    exact (one_lt_div (pow_pos (abs_pos.mpr hj.ne) _)).mpr hpow_lt
  exact (one_lt_div haj_pos).mp hgt

/-- Ordering of `smoothMaxWeight` in the all-negative regime: negative coordinates closer to $0$
receive strictly larger gradient weights ($y_i < y_j < 0 \implies b_i(y) < b_j(y)$). -/
theorem smoothMaxWeight_lt_of_lt_of_neg [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : smoothMax ε p w y < 0) {i j : ι} (hij : y i < y j) :
    smoothMaxWeight ε p w y i < smoothMaxWeight ε p w y j := by
  have hy_neg : 0 < smoothMin ε p w (-y) := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_lt_zero] at hy
  exact smoothMinWeight_lt_of_lt_of_pos hε hp hw hy_neg (neg_lt_neg hij)

/-- Ordering of `smoothMaxWeight` in the positive regime: larger positive coordinates receive
strictly larger gradient weights ($0 < y_i < y_j \implies b_i(y) < b_j(y)$). -/
theorem smoothMaxWeight_lt_of_lt_of_pos [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    {p : ℕ} (hp : 0 < p) {w : ι → ℕ} (hw : ∀ j, 0 < w j) {y : ι → ℝ}
    (hy : 0 < smoothMax ε p w y) {i j : ι} (hi : 0 < y i) (hij : y i < y j) :
    smoothMaxWeight ε p w y i < smoothMaxWeight ε p w y j := by
  have hy_neg : smoothMin ε p w (-y) < 0 := by
    rwa [smoothMax_eq_neg_smoothMin_neg, neg_pos] at hy
  exact smoothMinWeight_lt_of_lt_of_neg hε hp hw hy_neg (neg_lt_neg hij) (neg_lt_zero.mpr hi)

/-! ### Concrete two-coordinate sensitivity witnesses on `Fin 2 → ℝ` -/

-- Concrete positive-regime witness on `Fin 2`: at `y = (1, 2)` with `ε = 1`, `p = 1`, and unit
-- weights, `smoothMin` is positive and `a_0 / a_1 = 2`.
example :
    0 < smoothMin 1 1 (![1, 1] : Fin 2 → ℕ) ![1, 2] ∧
      smoothMinWeight 1 1 (![1, 1] : Fin 2 → ℕ) ![1, 2] 0 /
        smoothMinWeight 1 1 (![1, 1] : Fin 2 → ℕ) ![1, 2] 1 = 2 := by
  have hw : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> simp
  have hpos : 0 < smoothMin 1 1 (![1, 1] : Fin 2 → ℕ) ![1, 2] := by
    rw [smoothMin_pos_iff zero_lt_one Nat.one_pos hw, Finset.lt_inf'_iff]
    intro i _
    fin_cases i <;> norm_num
  refine ⟨hpos, ?_⟩
  rw [smoothMinWeight_div_of_smoothMin_pos zero_lt_one Nat.one_pos hw hpos 0 1]
  norm_num

-- Concrete mixed-sign witness on `Fin 2`: at `y = (-2, 3)` with `ε = 1`, `p = 2`, and unit
-- weights, `smoothMin` is negative, `a_0 > 0`, and `a_1 = 0`.
example :
    smoothMin 1 2 (![1, 1] : Fin 2 → ℕ) ![-2, 3] < 0 ∧
      0 < smoothMinWeight 1 2 (![1, 1] : Fin 2 → ℕ) ![-2, 3] 0 ∧
      smoothMinWeight 1 2 (![1, 1] : Fin 2 → ℕ) ![-2, 3] 1 = 0 := by
  have hw : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> simp
  have hneg : smoothMin 1 2 (![1, 1] : Fin 2 → ℕ) ![-2, 3] < 0 := by
    rw [smoothMin_lt_zero_iff zero_lt_one (by norm_num) hw, Finset.inf'_lt_iff]
    exact ⟨0, Finset.mem_univ 0, by norm_num⟩
  refine ⟨hneg, ?_, ?_⟩
  · exact smoothMinWeight_pos_of_neg_entry zero_lt_one (by norm_num) hw hneg (by norm_num)
  · exact smoothMinWeight_eq_zero_of_nonneg_entry_of_neg zero_lt_one (by norm_num) hw hneg
      (by norm_num)

-- Concrete all-negative witness on `Fin 2` for `smoothMax`: at `y = (-3, -1)` with `ε = 1`,
-- `p = 1`, and unit weights, `smoothMax` is negative and `b_0 / b_1 = 1 / 3`.
example :
    smoothMax 1 1 (![1, 1] : Fin 2 → ℕ) ![-3, -1] < 0 ∧
      smoothMaxWeight 1 1 (![1, 1] : Fin 2 → ℕ) ![-3, -1] 0 /
        smoothMaxWeight 1 1 (![1, 1] : Fin 2 → ℕ) ![-3, -1] 1 = 1 / 3 := by
  have hw : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> simp
  have hneg : smoothMax 1 1 (![1, 1] : Fin 2 → ℕ) ![-3, -1] < 0 := by
    rw [smoothMax_lt_zero_iff zero_lt_one Nat.one_pos hw, Finset.sup'_lt_iff]
    intro i _
    fin_cases i <;> norm_num
  refine ⟨hneg, ?_⟩
  rw [smoothMaxWeight_div_of_smoothMax_neg zero_lt_one Nat.one_pos hw hneg 0 1]
  norm_num

end Gradient

end PaperLib.SmoothExtrema
