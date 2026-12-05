module

public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Conjugate-Unitary Power Series and Diagonal Padé Symmetry

Develops the algebraic and complex-analytic theory of formal conjugate-unitary power series
$f(X) \in \mathbb{C}\llbracket X \rrbracket$ satisfying $f(X)\,\overline{f}(X) = 1$, the
equivalence between one-indexed Toeplitz and Hankel Padé determinants, and the
conjugate-reciprocity symmetry and real-axis unitarity of diagonal $[P/P]$ Padé approximants
$T_P / Q_P$.

## Main declarations

* `Polynomial.mapConj`, `Polynomial.eval_mapConj`, `Polynomial.eval_mapConj_ofReal`,
  `Polynomial.isRoot_mapConj_iff`: coefficientwise complex conjugation $\overline{p}(X)$ on
  $\mathbb{C}[X]$ and Schwarz reflection $\overline{p}(z) = \overline{p(\overline{z})}$.
* `PowerSeries.mapConj`, `PowerSeries.mapConj_mul`, `PowerSeries.mapConj_coe_polynomial`:
  coefficientwise complex conjugation $\overline{f}(X)$ on $\mathbb{C}\llbracket X \rrbracket$.
* `PowerSeries.IsConjUnitary`, `PowerSeries.isConjUnitary_iff_coeff`,
  `PowerSeries.isConjUnitary_iff_sum_range`, `PowerSeries.IsConjUnitary.norm_coeff_zero`,
  `PowerSeries.IsConjUnitary.inv_eq_mapConj`,
  `PowerSeries.mul_star_comp_star_eq_one_of_analyticOnNhd`,
  `PowerSeries.isConjUnitary_of_analyticOnNhd`: formal unitarity $f \cdot \overline{f} = 1$,
  Cauchy-product Kronecker-delta characterization, analytic continuation from the real axis, and
  Taylor-series unitarity.
* `PowerSeries.padeAMatrix_one_indexed_det`, `PowerSeries.padeAMatrix_submatrix_revPerm`,
  `PowerSeries.det_padeAMatrix_eq_hankel`, `PowerSeries.det_padeAMatrix_ne_zero_iff_hankel`:
  one-indexed Toeplitz determinant identity and column-reversal relation to Hankel determinants.
* `PowerSeries.IsBakerPadeApprox.mapConj_swap`,
  `PowerSeries.IsBakerPadeApprox.den_eq_coeff_zero_smul_mapConj_num`,
  `PowerSeries.IsBakerPadeApprox.mapConj_num_eq_star_coeff_zero_smul_den`,
  `PowerSeries.IsBakerPadeApprox.den_eq_mapConj_num`,
  `PowerSeries.padeDenPoly_eq_mapConj_padeNumPoly`,
  `PowerSeries.IsBakerPadeApprox.norm_eval_div_eq_one_of_real`,
  `PowerSeries.norm_eval_padeNumPoly_div_padeDenPoly_eq_one`: conjugate symmetry
  $Q_P = f_0\,\overline{T_P}$ (and $Q_P = \overline{T_P}$ when $f_0 = 1$) and unit modulus on
  $\mathbb{R}$ for diagonal $[P/P]$ Padé approximants of conjugate-unitary series.
-/

public section

open scoped ComplexOrder Matrix Polynomial PowerSeries

/-! ### 1. Coefficientwise complex conjugation on polynomials -/

namespace Polynomial

section MapConj

/-- Coefficientwise complex conjugation $\overline{p}(X) = \sum_k \overline{p_k}\,X^k$ of a complex
polynomial $p \in \mathbb{C}[X]$. -/
noncomputable def mapConj (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

theorem mapConj_def (p : ℂ[X]) : mapConj p = p.map (starRingEnd ℂ) := by rfl

@[simp, grind =]
theorem coeff_mapConj (p : ℂ[X]) (k : ℕ) : (mapConj p).coeff k = star (p.coeff k) := by
  simp [mapConj_def]

@[simp, grind =]
theorem natDegree_mapConj (p : ℂ[X]) : (mapConj p).natDegree = p.natDegree :=
  p.natDegree_map_eq_of_injective (RingHom.injective (starRingEnd ℂ))

@[simp, grind =]
theorem leadingCoeff_mapConj (p : ℂ[X]) : (mapConj p).leadingCoeff = star p.leadingCoeff := by
  rw [leadingCoeff, leadingCoeff, natDegree_mapConj, coeff_mapConj]

/-- Schwarz reflection identity $\overline{p}(z) = \overline{p(\overline{z})}$ for
$p \in \mathbb{C}[X]$ and $z \in \mathbb{C}$. -/
theorem eval_mapConj (p : ℂ[X]) (z : ℂ) : (mapConj p).eval z = star (p.eval (star z)) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, natDegree_mapConj, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mapConj, star_mul, star_pow, star_star, mul_comm]

/-- On the real axis, $\overline{p}(x) = \overline{p(x)}$ for every $x \in \mathbb{R}$. -/
theorem eval_mapConj_ofReal (p : ℂ[X]) (x : ℝ) :
    (mapConj p).eval (x : ℂ) = star (p.eval (x : ℂ)) := by
  rw [eval_mapConj, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]

@[simp, grind =] theorem mapConj_mapConj (p : ℂ[X]) : mapConj (mapConj p) = p := by ext k; simp

@[simp, grind =] theorem mapConj_zero : mapConj (0 : ℂ[X]) = 0 := by simp [mapConj_def]

@[simp, grind =] theorem mapConj_one : mapConj (1 : ℂ[X]) = 1 := by simp [mapConj_def]

/-- `Polynomial.mapConj` preserves addition. -/
theorem mapConj_add (p q : ℂ[X]) : mapConj (p + q) = mapConj p + mapConj q := by
  simp [mapConj_def, Polynomial.map_add]

/-- `Polynomial.mapConj` preserves subtraction. -/
theorem mapConj_sub (p q : ℂ[X]) : mapConj (p - q) = mapConj p - mapConj q := by
  simp [mapConj_def, Polynomial.map_sub]

/-- `Polynomial.mapConj` preserves multiplication. -/
theorem mapConj_mul (p q : ℂ[X]) : mapConj (p * q) = mapConj p * mapConj q := by
  simp [mapConj_def, Polynomial.map_mul]

/-- `Polynomial.mapConj` is conjugate-linear with respect to scalar multiplication. -/
theorem mapConj_smul (c : ℂ) (p : ℂ[X]) : mapConj (c • p) = star c • mapConj p := by ext k; simp

@[simp, grind =] theorem mapConj_C (c : ℂ) : mapConj (C c) = C (star c) := by simp [mapConj_def]

@[simp, grind =] theorem mapConj_X : mapConj (X : ℂ[X]) = X := by simp [mapConj_def]

@[simp, grind =] theorem mapConj_eq_zero_iff {p : ℂ[X]} : mapConj p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by simpa using congrArg mapConj h, fun h ↦ by simp [h]⟩

/-- A complex number $z$ is a root of $\overline{p}$ if and only if $\overline{z}$ is a root of
$p$. -/
@[grind =]
theorem isRoot_mapConj_iff {p : ℂ[X]} {z : ℂ} : (mapConj p).IsRoot z ↔ p.IsRoot (star z) := by
  rw [IsRoot.def, IsRoot.def, eval_mapConj, star_eq_zero]

end MapConj

end Polynomial

/-! ### 2. Conjugate power series and formal unitarity -/

namespace PowerSeries

section MapConj

/-- Coefficientwise complex conjugation $\overline{f}(X) = \sum_{k \ge 0} \overline{f_k}\,X^k$ on
formal power series $\mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def mapConj (f : ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.mk fun k ↦ star (f.coeff k)

theorem mapConj_def (f : ℂ⟦X⟧) : mapConj f = PowerSeries.mk fun k ↦ star (f.coeff k) := by rfl

@[simp, grind =] theorem coeff_mapConj (f : ℂ⟦X⟧) (k : ℕ) :
    (mapConj f).coeff k = star (f.coeff k) := by simp [mapConj_def]

@[simp, grind =] theorem mapConj_mapConj (f : ℂ⟦X⟧) : mapConj (mapConj f) = f := by ext k; simp

@[simp, grind =] theorem mapConj_zero : mapConj (0 : ℂ⟦X⟧) = 0 := by ext k; simp

@[simp, grind =] theorem mapConj_one : mapConj (1 : ℂ⟦X⟧) = 1 := by
  ext k; by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one, hk]

/-- `PowerSeries.mapConj` preserves addition. -/
theorem mapConj_add (f g : ℂ⟦X⟧) : mapConj (f + g) = mapConj f + mapConj g := by ext k; simp

/-- `PowerSeries.mapConj` preserves subtraction. -/
theorem mapConj_sub (f g : ℂ⟦X⟧) : mapConj (f - g) = mapConj f - mapConj g := by ext k; simp

/-- `PowerSeries.mapConj` preserves Cauchy multiplication. -/
theorem mapConj_mul (f g : ℂ⟦X⟧) : mapConj (f * g) = mapConj f * mapConj g := by
  ext k
  simp only [coeff_mapConj, PowerSeries.coeff_mul, star_sum, star_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `PowerSeries.mapConj` is conjugate-linear with respect to scalar multiplication. -/
theorem mapConj_smul (c : ℂ) (f : ℂ⟦X⟧) : mapConj (c • f) = star c • mapConj f := by ext k; simp

/-- Compatibility of `PowerSeries.mapConj` with coercion from `ℂ[X]`. -/
@[simp, grind =] theorem mapConj_coe_polynomial (p : ℂ[X]) :
    mapConj (p : ℂ⟦X⟧) = ((Polynomial.mapConj p : ℂ[X]) : ℂ⟦X⟧) := by ext k; simp

end MapConj

section ConjUnitary

/-- Formal conjugate-unitarity of a complex power series $f \in \mathbb{C}\llbracket X \rrbracket$:
$f \cdot \overline{f} = 1$. -/
def IsConjUnitary (f : ℂ⟦X⟧) : Prop :=
  f * mapConj f = 1

theorem isConjUnitary_def (f : ℂ⟦X⟧) : IsConjUnitary f = (f * mapConj f = 1) := by rfl

/-- Cauchy-product Kronecker-delta characterization of `PowerSeries.IsConjUnitary` indexed over
`Finset.antidiagonal m`. -/
@[simp, grind =]
theorem isConjUnitary_iff_coeff (f : ℂ⟦X⟧) :
    IsConjUnitary f ↔
      ∀ m : ℕ, (∑ kl ∈ Finset.antidiagonal m, f.coeff kl.1 * star (f.coeff kl.2)) =
        if m = 0 then 1 else 0 := by
  rw [isConjUnitary_def, PowerSeries.ext_iff]
  simp [PowerSeries.coeff_mul, PowerSeries.coeff_one]

/-- Cauchy-product Kronecker-delta characterization of `PowerSeries.IsConjUnitary` indexed over
`Finset.range (m + 1)`. -/
theorem isConjUnitary_iff_sum_range (f : ℂ⟦X⟧) :
    IsConjUnitary f ↔
      ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), f.coeff k * star (f.coeff (m - k))) =
        if m = 0 then 1 else 0 := by
  simp_rw [isConjUnitary_iff_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- `PowerSeries.IsConjUnitary` is preserved by `PowerSeries.mapConj`. -/
theorem IsConjUnitary.mapConj {f : ℂ⟦X⟧} (hf : IsConjUnitary f) :
    IsConjUnitary (PowerSeries.mapConj f) := by
  rw [isConjUnitary_def, mapConj_mapConj, mul_comm]; exact hf

/-- For a conjugate-unitary series $f$, $f_0 \overline{f_0} = 1$. -/
theorem IsConjUnitary.coeff_zero_mul_star {f : ℂ⟦X⟧} (hf : IsConjUnitary f) :
    f.coeff 0 * star (f.coeff 0) = 1 := by
  simpa using (isConjUnitary_iff_sum_range f).mp hf 0

/-- The constant coefficient of a conjugate-unitary formal power series has unit modulus
$\|f_0\| = 1$. -/
theorem IsConjUnitary.norm_coeff_zero {f : ℂ⟦X⟧} (hf : IsConjUnitary f) :
    ‖f.coeff 0‖ = 1 := by
  have h0 := congrArg norm hf.coeff_zero_mul_star
  rw [norm_mul, norm_star, norm_one] at h0
  nlinarith [norm_nonneg (f.coeff 0)]

/-- The constant coefficient of a conjugate-unitary formal power series is nonzero. -/
theorem IsConjUnitary.coeff_zero_ne_zero {f : ℂ⟦X⟧} (hf : IsConjUnitary f) :
    f.coeff 0 ≠ 0 := fun h ↦
  zero_ne_one (by have hn := hf.norm_coeff_zero; rwa [h, norm_zero] at hn)

/-- The formal multiplicative inverse of a conjugate-unitary power series equals its conjugate
series: $f^{-1} = \overline{f}$. -/
theorem IsConjUnitary.inv_eq_mapConj {f : ℂ⟦X⟧} (hf : IsConjUnitary f) :
    f⁻¹ = PowerSeries.mapConj f := by
  have hc0 : PowerSeries.constantCoeff f ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hf.coeff_zero_ne_zero
  have hfinv : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f hc0
  rw [isConjUnitary_def] at hf
  calc f⁻¹ = f⁻¹ * (f * PowerSeries.mapConj f) := by rw [hf, mul_one]
    _ = (f * f⁻¹) * PowerSeries.mapConj f := by ring
    _ = PowerSeries.mapConj f := by rw [hfinv, one_mul]

private lemma iteratedDeriv_star_comp_star (g : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w : ℂ ↦ star (g (star w))) z = star (iteratedDeriv k g (star z)) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    have hfun : (fun w : ℂ ↦ star (g (star w))) = star ∘ g ∘ (starRingEnd ℂ) := rfl
    rw [iteratedDeriv_succ', hfun, deriv_star_conj]
    exact (ih (deriv g)).trans (by rw [← iteratedDeriv_succ', Complex.star_def])

private lemma analyticOnNhd_star_comp_star {g : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conj : ∀ z ∈ U, star z ∈ U) (hg : AnalyticOnNhd ℂ g U) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ star (g (star z))) U := by
  refine (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr fun z hz ↦ ?_
  have hd : DifferentiableAt ℂ g (star z) := (hg (star z) (hU_conj z hz)).differentiableAt
  have hdc : DifferentiableAt ℂ (star ∘ g ∘ (starRingEnd ℂ)) (star (star z)) := hd.star_conj
  rw [star_star] at hdc
  exact hdc.differentiableWithinAt

/-- **Schwarz-reflection identity continuation**: if $g : \mathbb{C} \to \mathbb{C}$ is analytic on
an open, preconnected, conjugate-symmetric neighborhood $U$ of $0$ and satisfies
$g(x)\,\overline{g(x)} = 1$ for every $x \in \mathbb{R}$ with $x \in U$, then
$g(z)\,\overline{g(\overline{z})} = 1$ for all $z \in U$. -/
theorem mul_star_comp_star_eq_one_of_analyticOnNhd {g : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hU_conj : ∀ z ∈ U, star z ∈ U) (hg : AnalyticOnNhd ℂ g U)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → g x * star (g x) = 1) :
    ∀ z ∈ U, g z * star (g (star z)) = 1 := by
  let F : ℂ → ℂ := fun z ↦ g z * star (g (star z)) - 1
  have hF_an : AnalyticOnNhd ℂ F U :=
    (hg.mul (analyticOnNhd_star_comp_star hU_open hU_conj hg)).sub analyticOnNhd_const
  obtain ⟨η, hη, hballU⟩ := Metric.isOpen_iff.mp hU_open 0 h0
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, F z = 0 := by
    rw [Filter.frequently_iff]
    intro W hW
    rw [mem_nhdsWithin] at hW
    obtain ⟨V, hV_open, h0V, hVW⟩ := hW
    obtain ⟨r, hr, hballV⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
    set x₀ : ℝ := min (η / 2) (r / 2)
    have hx₀_pos : 0 < x₀ := lt_min (half_pos hη) (half_pos hr)
    have hx₀_U : (x₀ : ℂ) ∈ U := hballU <| by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hη)
    have hx₀_V : (x₀ : ℂ) ∈ V := hballV <| by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hr)
    refine ⟨(x₀ : ℂ), hVW ⟨hx₀_V, Set.mem_compl_singleton_iff.mpr
      (Complex.ofReal_ne_zero.mpr hx₀_pos.ne')⟩, ?_⟩
    dsimp only [F]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hreal x₀ hx₀_U, sub_self]
  intro z hz
  exact sub_eq_zero.mp
    (hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn h0 hfreq hz)

/-- **Analytic criterion for formal conjugate-unitarity**: if $g : \mathbb{C} \to \mathbb{C}$ is
analytic on an open, preconnected, conjugate-symmetric neighborhood $U$ of $0$ and obeys
$g(x)\,\overline{g(x)} = 1$ on $U \cap \mathbb{R}$, then $g(z)\,\overline{g(\overline{z})} = 1$
throughout $U$ and the Taylor series $\sum_{k \ge 0} \frac{g^{(k)}(0)}{k!} X^k$ satisfies
`PowerSeries.IsConjUnitary`. -/
theorem isConjUnitary_of_analyticOnNhd {g : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    (hU_conj : ∀ z ∈ U, star z ∈ U) (hg : AnalyticOnNhd ℂ g U)
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ U → g x * star (g x) = 1) :
    (∀ z ∈ U, g z * star (g (star z)) = 1) ∧
      IsConjUnitary (PowerSeries.mk fun k ↦ iteratedDeriv k g 0 / (k.factorial : ℂ)) := by
  have hU_eq := mul_star_comp_star_eq_one_of_analyticOnNhd hU_open hU_conn h0 hU_conj hg hreal
  refine ⟨hU_eq, (isConjUnitary_iff_sum_range _).mpr fun m ↦ ?_⟩
  let h : ℂ → ℂ := fun z ↦ star (g (star z))
  have hh_an : AnalyticOnNhd ℂ h U := analyticOnNhd_star_comp_star hU_open hU_conj hg
  have heqOn : Set.EqOn (g * h) (fun _ : ℂ ↦ (1 : ℂ)) U := fun z hz ↦ hU_eq z hz
  have hiter := heqOn.iteratedDeriv_of_isOpen hU_open m h0
  rw [iteratedDeriv_mul ((hg 0 h0).contDiffAt) ((hh_an 0 h0).contDiffAt),
    iteratedDeriv_const] at hiter
  have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hdiv := congrArg (fun w : ℂ ↦ w / (m.factorial : ℂ)) hiter
  rw [Finset.sum_div] at hdiv
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans (hdiv.trans ?_)
  · rw [Finset.mem_range] at hk
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk
    have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hmk_fac : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
    have hch : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
        (m.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    simp only [PowerSeries.coeff_mk, star_div₀, star_natCast]
    have hh0 : iteratedDeriv (m - k) h 0 = star (iteratedDeriv (m - k) g 0) := by
      simpa [h] using iteratedDeriv_star_comp_star g (m - k) 0
    rw [hh0]
    field_simp [hm_fac, hk_fac, hmk_fac]
    linear_combination -iteratedDeriv k g 0 * star (iteratedDeriv (m - k) g 0) * hch
  · by_cases hm0 : m = 0
    · simp [hm0]
    · simp [hm0]

end ConjUnitary

/-! ### 3. One-indexed Toeplitz and column-reversed Hankel Padé determinants -/

section HankelToeplitz

/-- The one-indexed matrix $(a_{m + i - j})_{i,j=1}^n$ (parameterized on `Fin n` via `i.1 + 1` and
`j.1 + 1`) coincides entrywise with `PowerSeries.padeAMatrix a m n`. -/
theorem padeAMatrix_one_indexed_eq {R : Type*} [Zero R] (a : ℕ → R) (m n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ seqCoeff a ((m : ℤ) + (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ))) =
      padeAMatrix a m n := by
  ext i j; simp only [Matrix.of_apply, padeAMatrix_apply]; congr 1; omega

/-- The one-indexed diagonal Toeplitz determinant $\det(a_{P + i - j})_{i,j=1}^P$ equals
`(padeAMatrix a P P).det`. -/
theorem padeAMatrix_one_indexed_det {R : Type*} [CommRing R] (a : ℕ → R) (P : ℕ) :
    (Matrix.of fun i j : Fin P ↦ seqCoeff a ((P : ℤ) + (i.1 + 1 : ℤ) - (j.1 + 1 : ℤ))).det =
      (padeAMatrix a P P).det := by rw [padeAMatrix_one_indexed_eq]

/-- Reversing the columns of `padeAMatrix a m n` via `Fin.revPerm` yields the Hankel matrix
$(a_{m + i + j + 1 - n})_{0 \le i, j < n}$. -/
theorem padeAMatrix_submatrix_revPerm {R : Type*} [Zero R] (a : ℕ → R) (m n : ℕ) :
    (padeAMatrix a m n).submatrix id Fin.revPerm =
      Matrix.of fun i j : Fin n ↦ seqCoeff a ((m : ℤ) + (i.1 : ℤ) + (j.1 : ℤ) + 1 - (n : ℤ)) := by
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, padeAMatrix_apply, Fin.revPerm_apply, Fin.val_rev,
    Matrix.of_apply]
  congr 1; have hj := j.isLt; omega

/-- Determinant relation between the Toeplitz Padé matrix `padeAMatrix a m n` and the Hankel matrix
$(a_{m + i + j + 1 - n})_{0 \le i, j < n}$ via `Fin.sign_revPerm`: they differ by the sign
$(-1)^{\binom{n}{2}}$. -/
theorem det_padeAMatrix_eq_hankel {R : Type*} [CommRing R] (a : ℕ → R) (m n : ℕ) :
    (padeAMatrix a m n).det =
      (-1 : R) ^ n.choose 2 *
        (Matrix.of fun i j : Fin n ↦
          seqCoeff a ((m : ℤ) + (i.1 : ℤ) + (j.1 : ℤ) + 1 - (n : ℤ))).det := by
  have hdet := congrArg Matrix.det (padeAMatrix_submatrix_revPerm a m n)
  rw [Matrix.det_permute', Fin.sign_revPerm] at hdet
  calc (padeAMatrix a m n).det
      = (-1 : R) ^ n.choose 2 * ((-1 : R) ^ n.choose 2 * (padeAMatrix a m n).det) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : R) ^ n.choose 2 *
          (Matrix.of fun i j : Fin n ↦
            seqCoeff a ((m : ℤ) + (i.1 : ℤ) + (j.1 : ℤ) + 1 - (n : ℤ))).det := by
        congr 1
        simpa [Units.val_pow_eq_pow_val] using hdet

/-- Over any commutative ring, `(padeAMatrix a m n).det ≠ 0` if and only if the corresponding
Hankel determinant $\det(a_{m + i + j + 1 - n})_{0 \le i, j < n}$ is nonzero. -/
theorem det_padeAMatrix_ne_zero_iff_hankel {R : Type*} [CommRing R] (a : ℕ → R) (m n : ℕ) :
    (padeAMatrix a m n).det ≠ 0 ↔
      (Matrix.of fun i j : Fin n ↦
        seqCoeff a ((m : ℤ) + (i.1 : ℤ) + (j.1 : ℤ) + 1 - (n : ℤ))).det ≠ 0 := by
  constructor
  · intro hA hH
    rw [det_padeAMatrix_eq_hankel, hH, mul_zero] at hA
    exact hA rfl
  · intro hH hA
    have hdet := congrArg Matrix.det (padeAMatrix_submatrix_revPerm a m n)
    rw [Matrix.det_permute', hA, mul_zero] at hdet
    exact hH hdet.symm

end HankelToeplitz

/-! ### 4. Conjugate symmetry of diagonal `[P/P]` Padé approximants -/

section DiagonalSymmetry

/-- **Conjugate-reciprocity swap**: if $f \in \mathbb{C}\llbracket X \rrbracket$ is
conjugate-unitary and $(T, Q)$ is a Baker $[P/P]$-Padé approximant to $f$, then
$(\overline{Q}, \overline{T})$ is also a Baker $[P/P]$-Padé approximant to $f$. -/
theorem IsBakerPadeApprox.mapConj_swap {f : ℂ⟦X⟧} {P : ℕ} {T Q : ℂ[X]}
    (hf : IsConjUnitary f) (h : IsBakerPadeApprox f P P T Q) :
    IsBakerPadeApprox f P P (Polynomial.mapConj Q) (Polynomial.mapConj T) := by
  have hT0 : T.eval 0 ≠ 0 := h.num_eval_zero_ne_zero hf.coeff_zero_ne_zero
  refine ⟨by rw [Polynomial.natDegree_mapConj]; exact h.natDegree_den_le,
    by rw [Polynomial.natDegree_mapConj]; exact h.natDegree_num_le, ?_, fun k hk ↦ ?_⟩
  · rw [Polynomial.eval_mapConj, star_zero]
    exact (star_ne_zero.mpr hT0).isUnit
  · let E : ℂ⟦X⟧ := (Q : ℂ⟦X⟧) * f - (T : ℂ⟦X⟧)
    have hE_conj : ∀ j < P + P + 1, (PowerSeries.mapConj E).coeff j = 0 := fun j hj ↦ by
      rw [coeff_mapConj, h.coeff_sub_eq_zero hj, star_zero]
    have hid : (((Polynomial.mapConj T : ℂ[X]) : ℂ⟦X⟧) * f -
        ((Polynomial.mapConj Q : ℂ[X]) : ℂ⟦X⟧)) = -f * PowerSeries.mapConj E := by
      have hmap : PowerSeries.mapConj E =
          ((Polynomial.mapConj Q : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.mapConj f -
            ((Polynomial.mapConj T : ℂ[X]) : ℂ⟦X⟧) := by
        dsimp only [E]
        rw [mapConj_sub, mapConj_mul, mapConj_coe_polynomial, mapConj_coe_polynomial]
      rw [hmap, isConjUnitary_def] at *
      calc ((Polynomial.mapConj T : ℂ[X]) : ℂ⟦X⟧) * f -
              ((Polynomial.mapConj Q : ℂ[X]) : ℂ⟦X⟧)
          = ((Polynomial.mapConj T : ℂ[X]) : ℂ⟦X⟧) * f -
              ((Polynomial.mapConj Q : ℂ[X]) : ℂ⟦X⟧) * (f * PowerSeries.mapConj f) := by
            rw [hf, mul_one]
        _ = -f * (((Polynomial.mapConj Q : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.mapConj f -
              ((Polynomial.mapConj T : ℂ[X]) : ℂ⟦X⟧)) := by ring
    rw [hid, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [hE_conj x.2 (by omega), mul_zero]

private lemma mk_coeff_eq (f : ℂ⟦X⟧) : (PowerSeries.mk fun k ↦ f.coeff k) = f :=
  PowerSeries.ext fun k ↦ PowerSeries.coeff_mk k _

/-- For a Baker $[P/P]$-Padé approximant $(T, Q)$ to a conjugate-unitary series $f$ with
$\det A_P^{(P)} \neq 0$ and normalization $Q(0) = 1$, we have
$\overline{T} = \overline{f_0} \cdot Q$. -/
theorem IsBakerPadeApprox.mapConj_num_eq_star_coeff_zero_smul_den {f : ℂ⟦X⟧} {P : ℕ}
    {T Q : ℂ[X]} (hf : IsConjUnitary f)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0)
    (h : IsBakerPadeApprox f P P T Q) (hQ0 : Q.eval 0 = 1) :
    Polynomial.mapConj T = star (f.coeff 0) • Q := by
  have hFrob : IsFrobeniusPadeApprox (PowerSeries.mk fun k ↦ f.coeff k) P P T Q := by
    rw [mk_coeff_eq]; exact h.isFrobeniusPadeApprox
  have hSwapFrob : IsFrobeniusPadeApprox (PowerSeries.mk fun k ↦ f.coeff k) P P
      (Polynomial.mapConj Q) (Polynomial.mapConj T) := by
    rw [mk_coeff_eq]; exact (h.mapConj_swap hf).isFrobeniusPadeApprox
  have hQ_eq : Q = padeDenPoly (fun k ↦ f.coeff k) P P := by
    simpa [hQ0] using eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA hFrob
  have hT_eq : T = padeNumPoly (fun k ↦ f.coeff k) P P := by
    simpa [hQ0] using eq_smul_padeNumPoly_of_isFrobeniusPadeApprox hA hFrob
  have hT0 : T.eval 0 = f.coeff 0 := by rw [hT_eq, eval_zero_padeNumPoly hA]
  have hswap_den := eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA hSwapFrob
  rwa [Polynomial.eval_mapConj, star_zero, hT0, ← hQ_eq] at hswap_den

/-- For a Baker $[P/P]$-Padé approximant $(T, Q)$ to a conjugate-unitary series $f$ with
$\det A_P^{(P)} \neq 0$ and $Q(0) = 1$, the denominator satisfies $Q = f_0 \cdot \overline{T}$
with $\|f_0\| = 1$. -/
theorem IsBakerPadeApprox.den_eq_coeff_zero_smul_mapConj_num {f : ℂ⟦X⟧} {P : ℕ}
    {T Q : ℂ[X]} (hf : IsConjUnitary f)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0)
    (h : IsBakerPadeApprox f P P T Q) (hQ0 : Q.eval 0 = 1) :
    Q = f.coeff 0 • Polynomial.mapConj T := by
  rw [h.mapConj_num_eq_star_coeff_zero_smul_den hf hA hQ0, smul_smul, hf.coeff_zero_mul_star,
    one_smul]

/-- For a Baker $[P/P]$-Padé approximant $(T, Q)$ to a conjugate-unitary series $f$ with
$\det A_P^{(P)} \neq 0$ and $Q(0) = 1$, the numerator satisfies $T = f_0 \cdot \overline{Q}$. -/
theorem IsBakerPadeApprox.num_eq_coeff_zero_smul_mapConj_den {f : ℂ⟦X⟧} {P : ℕ}
    {T Q : ℂ[X]} (hf : IsConjUnitary f)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0)
    (h : IsBakerPadeApprox f P P T Q) (hQ0 : Q.eval 0 = 1) :
    T = f.coeff 0 • Polynomial.mapConj Q := by
  have hQ := congrArg Polynomial.mapConj (h.den_eq_coeff_zero_smul_mapConj_num hf hA hQ0)
  rw [Polynomial.mapConj_smul, Polynomial.mapConj_mapConj] at hQ
  calc T = (f.coeff 0 * star (f.coeff 0)) • T := by rw [hf.coeff_zero_mul_star, one_smul]
    _ = f.coeff 0 • (star (f.coeff 0) • T) := by rw [smul_smul]
    _ = f.coeff 0 • Polynomial.mapConj Q := by rw [← hQ]

/-- When $f$ is conjugate-unitary with $f_0 = 1$, $\det A_P^{(P)} \neq 0$, and $Q(0) = 1$, the
diagonal $[P/P]$ Baker Padé denominator equals the conjugate numerator: $Q = \overline{T}$. -/
theorem IsBakerPadeApprox.den_eq_mapConj_num {f : ℂ⟦X⟧} {P : ℕ} {T Q : ℂ[X]}
    (hf : IsConjUnitary f) (hf0 : f.coeff 0 = 1)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0)
    (h : IsBakerPadeApprox f P P T Q) (hQ0 : Q.eval 0 = 1) :
    Q = Polynomial.mapConj T := by
  simpa [hf0] using h.den_eq_coeff_zero_smul_mapConj_num hf hA hQ0

/-- When $f$ is conjugate-unitary with $f_0 = 1$, $\det A_P^{(P)} \neq 0$, and $Q(0) = 1$, the
diagonal $[P/P]$ Baker Padé numerator equals the conjugate denominator: $T = \overline{Q}$. -/
theorem IsBakerPadeApprox.num_eq_mapConj_den {f : ℂ⟦X⟧} {P : ℕ} {T Q : ℂ[X]}
    (hf : IsConjUnitary f) (hf0 : f.coeff 0 = 1)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0)
    (h : IsBakerPadeApprox f P P T Q) (hQ0 : Q.eval 0 = 1) :
    T = Polynomial.mapConj Q := by
  simpa [hf0] using h.num_eq_coeff_zero_smul_mapConj_den hf hA hQ0

/-- For any conjugate-unitary series $f$ with $\det A_P^{(P)} \neq 0$, the Cramer–Toeplitz
diagonal Padé polynomials satisfy $Q_P = f_0 \cdot \overline{T_P}$. -/
theorem padeDenPoly_eq_coeff_zero_smul_mapConj_padeNumPoly {f : ℂ⟦X⟧} {P : ℕ}
    (hf : IsConjUnitary f) (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0) :
    padeDenPoly (fun k ↦ f.coeff k) P P =
      f.coeff 0 • Polynomial.mapConj (padeNumPoly (fun k ↦ f.coeff k) P P) := by
  have hBaker := isBakerPadeApprox_padeNumPoly_padeDenPoly hA
  rw [mk_coeff_eq] at hBaker
  exact hBaker.den_eq_coeff_zero_smul_mapConj_num hf hA (eval_zero_padeDenPoly hA)

/-- When $f$ is conjugate-unitary with $f_0 = 1$ and $\det A_P^{(P)} \neq 0$, the Cramer–Toeplitz
diagonal Padé polynomials satisfy $Q_P = \overline{T_P}$. -/
theorem padeDenPoly_eq_mapConj_padeNumPoly {f : ℂ⟦X⟧} {P : ℕ}
    (hf : IsConjUnitary f) (hf0 : f.coeff 0 = 1)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0) :
    padeDenPoly (fun k ↦ f.coeff k) P P =
      Polynomial.mapConj (padeNumPoly (fun k ↦ f.coeff k) P P) := by
  simpa [hf0] using padeDenPoly_eq_coeff_zero_smul_mapConj_padeNumPoly hf hA

/-- Schwarz reflection $Q_P(z) = \overline{T_P(\overline{z})}$ for the Cramer–Toeplitz diagonal
$[P/P]$ Padé approximant of a conjugate-unitary series $f$ with $f_0 = 1$ and
$\det A_P^{(P)} \neq 0$. -/
theorem eval_padeDenPoly_eq_star_eval_padeNumPoly {f : ℂ⟦X⟧} {P : ℕ}
    (hf : IsConjUnitary f) (hf0 : f.coeff 0 = 1)
    (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0) (z : ℂ) :
    (padeDenPoly (fun k ↦ f.coeff k) P P).eval z =
      star ((padeNumPoly (fun k ↦ f.coeff k) P P).eval (star z)) := by
  rw [padeDenPoly_eq_mapConj_padeNumPoly hf hf0 hA, Polynomial.eval_mapConj]

/-- **Real-axis unitarity of diagonal Padé approximants**: for any conjugate-unitary series $f$
with $\det A_P^{(P)} \neq 0$, any Baker $[P/P]$-Padé approximant $(T, Q)$ to $f$, and any
$x \in \mathbb{R}$ with $Q(x) \neq 0$, we have $\|T(x) / Q(x)\| = 1$. -/
theorem IsBakerPadeApprox.norm_eval_div_eq_one_of_real {f : ℂ⟦X⟧} {P : ℕ} {T Q : ℂ[X]}
    (hf : IsConjUnitary f) (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0)
    (h : IsBakerPadeApprox f P P T Q) {x : ℝ} (hx : Q.eval (x : ℂ) ≠ 0) :
    ‖T.eval (x : ℂ) / Q.eval (x : ℂ)‖ = 1 := by
  have hFrob : IsFrobeniusPadeApprox (PowerSeries.mk fun k ↦ f.coeff k) P P T Q := by
    rw [mk_coeff_eq]; exact h.isFrobeniusPadeApprox
  have hQ_eq := eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA hFrob
  have hT_eq := eq_smul_padeNumPoly_of_isFrobeniusPadeApprox hA hFrob
  have hQ0 : Q.eval 0 ≠ 0 := h.isUnit_eval_zero.ne_zero
  have hQP_x : (padeDenPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ) ≠ 0 := fun h0 ↦
    hx (by rw [hQ_eq, Polynomial.eval_smul, smul_eq_mul, h0, mul_zero])
  have hnorm_QP :
      ‖(padeDenPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ)‖ =
        ‖(padeNumPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ)‖ := by
    rw [padeDenPoly_eq_coeff_zero_smul_mapConj_padeNumPoly hf hA, Polynomial.eval_smul,
      smul_eq_mul, Polynomial.eval_mapConj_ofReal, norm_mul, hf.norm_coeff_zero, one_mul,
      norm_star]
  have hTe : T.eval (x : ℂ) = Q.eval 0 * (padeNumPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ) := by
    conv_lhs => rw [hT_eq]
    rw [Polynomial.eval_smul, smul_eq_mul]
  have hQe : Q.eval (x : ℂ) = Q.eval 0 * (padeDenPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ) := by
    conv_lhs => rw [hQ_eq]
    rw [Polynomial.eval_smul, smul_eq_mul]
  rw [hTe, hQe, mul_div_mul_left _ _ hQ0, norm_div, ← hnorm_QP,
    div_self (norm_ne_zero_iff.mpr hQP_x)]

/-- For any conjugate-unitary series $f$ with $\det A_P^{(P)} \neq 0$ and any $x \in \mathbb{R}$
with $Q_P(x) \neq 0$, the Cramer–Toeplitz diagonal Padé rational symbol satisfies
$\|T_P(x) / Q_P(x)\| = 1$. -/
theorem norm_eval_padeNumPoly_div_padeDenPoly_eq_one {f : ℂ⟦X⟧} {P : ℕ}
    (hf : IsConjUnitary f) (hA : (padeAMatrix (fun k ↦ f.coeff k) P P).det ≠ 0)
    {x : ℝ} (hx : (padeDenPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ) ≠ 0) :
    ‖(padeNumPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ) /
        (padeDenPoly (fun k ↦ f.coeff k) P P).eval (x : ℂ)‖ = 1 := by
  have hBaker := isBakerPadeApprox_padeNumPoly_padeDenPoly hA
  rw [mk_coeff_eq] at hBaker
  exact hBaker.norm_eval_div_eq_one_of_real hf hA hx

end DiagonalSymmetry

end PowerSeries
