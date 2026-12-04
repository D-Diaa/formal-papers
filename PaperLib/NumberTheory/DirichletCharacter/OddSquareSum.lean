module

public import PaperLib.NumberTheory.DirichletCharacter.QuadraticFamily
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Smoothed Odd-Squarefree Sums, Vertical Jacobi Characters, and Möbius–Pólya–Vinogradov Bounds

Develops smoothed sums over odd squarefree conductors $d \ge 1$, explicit Schwartz bump test
functions supported in the dyadic window $(1, 2)$, odd-square Euler factors, vertical Jacobi
Dirichlet characters modulo $2n$, and the Möbius squarefree decomposition and Pólya–Vinogradov
imprimitive smoothed tail bounds under standard Lean axioms.

## Main definitions

- `PaperLib.DirichletCharacter.oddSquarefreeSmoothSum`: smoothed sum
  $\sum_{d \text{ odd squarefree}} f(d)\,\Phi(d / X)$.
- `PaperLib.DirichletCharacter.schwartzBumpIooOneTwo`: explicit smooth nonnegative nonzero
  Schwartz bump function supported inside $(1, 2)$.
- `PaperLib.DirichletCharacter.oddSquareEulerFactor`: local Euler factor
  $\prod_{p \mid n} \frac{p}{p + 1}$.
- `PaperLib.DirichletCharacter.jacobiOddCharInt`,
  `PaperLib.DirichletCharacter.jacobiEvenChar`: integer Jacobi character modulo $n$ and induced
  complex quadratic Dirichlet character modulo $2n$.

## Main results

- `PaperLib.DirichletCharacter.summable_oddSquarefreeSmoothSum_of_support_subset_Ioo`,
  `PaperLib.DirichletCharacter.oddSquarefreeSmoothSum_eq_sum_upTo_of_support_subset_Ioo`,
  `PaperLib.DirichletCharacter.oddSquarefreeSmoothSum_eq_sum_dyadic_of_support_subset_Ioo`,
  `PaperLib.DirichletCharacter.summable_oddSquarefree_mul_schwartz_of_poly_bound`: compact-support
  and polynomial-growth Schwartz summability for smoothed odd-squarefree series.
- `PaperLib.DirichletCharacter.integral_schwartz_pos_of_nonneg_of_ne_zero`,
  `PaperLib.DirichletCharacter.fourier_postcomp_ofReal_zero`,
  `PaperLib.DirichletCharacter.integral_schwartzBumpIooOneTwo_pos`: positivity and zero-frequency
  Fourier transform of real Schwartz weights.
- `PaperLib.DirichletCharacter.oddSquareEulerFactor_pos`,
  `PaperLib.DirichletCharacter.oddSquareEulerFactor_le_one`,
  `PaperLib.DirichletCharacter.jacobiEvenChar_natCast`,
  `PaperLib.DirichletCharacter.jacobiEvenChar_eq_one_iff_isSquare`: positivity of Euler factors
  and square characterization via `PaperLib.DirichletCharacter.jacobiEvenChar`.
- `PaperLib.DirichletCharacter.tsum_inv_add_sq_le`,
  `PaperLib.DirichletCharacter.tsum_inv_add_pow_four_le`,
  `PaperLib.DirichletCharacter.tsum_abs_schwartz_div_le`,
  `PaperLib.DirichletCharacter.sum_moebius_divisors_complex`,
  `PaperLib.DirichletCharacter.oddSquarefreeSmoothSum_ofReal_eq_double_tsum`,
  `PaperLib.DirichletCharacter.norm_tsum_imprimitive_mul_schwartz_le`: telescoping bounds,
  Möbius squarefree expansion, and Pólya–Vinogradov imprimitive tail bounds.

## References

- K. Soundararajan, *Nonvanishing of Quadratic Dirichlet L-Functions at $s = 1/2$*,
  Ann. of Math. 152 (2000), 447–488, doi:10.2307/2661390.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Univ. Press (2007), doi:10.1017/cbo9780511618314.
- H. Davenport, *Multiplicative Number Theory*, Graduate Texts in Mathematics, Springer (1980),
  doi:10.1007/978-1-4757-5927-3.
- G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*,
  Graduate Studies in Mathematics 163, AMS (2015), doi:10.1090/gsm/163.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology ContDiff ArithmeticFunction.Moebius

namespace PaperLib.DirichletCharacter

open _root_.DirichletCharacter

/-! ### 1. Smoothed odd-squarefree sums, Schwartz summability, and bump witness -/

section SmoothSum

/-- The smoothed sum $\sum_{d \text{ odd squarefree}} f(d)\,\Phi(d / X)$ over all odd squarefree
natural numbers $d \ge 1$. -/
noncomputable def oddSquarefreeSmoothSum (Φ : ℝ → ℝ) (X : ℝ)
    (f : (d : ℕ) → IsOddSquarefree d → ℝ) : ℝ :=
  ∑' d : {d : ℕ // IsOddSquarefree d}, f d.1 d.2 * Φ ((d.1 : ℝ) / X)

theorem oddSquarefreeSmoothSum_def (Φ : ℝ → ℝ) (X : ℝ)
    (f : (d : ℕ) → IsOddSquarefree d → ℝ) :
    oddSquarefreeSmoothSum Φ X f =
      ∑' d : {d : ℕ // IsOddSquarefree d}, f d.1 d.2 * Φ ((d.1 : ℝ) / X) := by
  unfold oddSquarefreeSmoothSum; rfl

@[simp, grind =]
theorem oddSquarefreeSmoothSum_zero_left (X : ℝ) (f : (d : ℕ) → IsOddSquarefree d → ℝ) :
    oddSquarefreeSmoothSum 0 X f = 0 := by simp [oddSquarefreeSmoothSum_def]

@[simp, grind =]
theorem oddSquarefreeSmoothSum_zero_right (Φ : ℝ → ℝ) (X : ℝ) :
    oddSquarefreeSmoothSum Φ X (fun _ _ ↦ 0) = 0 := by simp [oddSquarefreeSmoothSum_def]

/-- When $X > 0$ and $\mathrm{supp}(\Phi) \subseteq (1, 2)$, every odd-squarefree summand outside
the dyadic window `oddSquarefreeDyadic (2 * X)` vanishes. -/
theorem oddSquarefreeSmoothSum_term_eq_zero_of_notMem_dyadic {Φ : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hsupp : Function.support Φ ⊆ Set.Ioo 1 2) (f : (d : ℕ) → IsOddSquarefree d → ℝ)
    (d : {d : ℕ // IsOddSquarefree d}) (hd : d.1 ∉ oddSquarefreeDyadic (2 * X)) :
    f d.1 d.2 * Φ ((d.1 : ℝ) / X) = 0 := by
  suffices Φ ((d.1 : ℝ) / X) = 0 by rw [this, mul_zero]
  by_contra hne
  have hmem := hsupp (Function.mem_support.mpr hne)
  rw [Set.mem_Ioo, lt_div_iff₀ hX, div_lt_iff₀ hX] at hmem
  exact hd (mem_oddSquarefreeDyadic_iff.mpr ⟨d.2, by linarith, by linarith⟩)

/-- When $X > 0$ and $\mathrm{supp}(\Phi) \subseteq (1, 2)$, every odd-squarefree summand outside
`oddSquarefreeUpTo (2 * X)` vanishes. -/
theorem oddSquarefreeSmoothSum_term_eq_zero_of_notMem_upTo {Φ : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hsupp : Function.support Φ ⊆ Set.Ioo 1 2) (f : (d : ℕ) → IsOddSquarefree d → ℝ)
    (d : {d : ℕ // IsOddSquarefree d}) (hd : d.1 ∉ oddSquarefreeUpTo (2 * X)) :
    f d.1 d.2 * Φ ((d.1 : ℝ) / X) = 0 :=
  oddSquarefreeSmoothSum_term_eq_zero_of_notMem_dyadic hX hsupp f d fun hdy ↦
    hd (oddSquarefreeDyadic_subset_upTo (2 * X) hdy)

/-- When $X > 0$ and $\mathrm{supp}(\Phi) \subseteq (1, 2)$, the smoothed odd-squarefree series is
finitely supported and hence unconditionally summable for every coefficient family $f$. -/
theorem summable_oddSquarefreeSmoothSum_of_support_subset_Ioo {Φ : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hsupp : Function.support Φ ⊆ Set.Ioo 1 2) (f : (d : ℕ) → IsOddSquarefree d → ℝ) :
    Summable (fun d : {d : ℕ // IsOddSquarefree d} ↦ f d.1 d.2 * Φ ((d.1 : ℝ) / X)) := by
  let emb : {x // x ∈ oddSquarefreeUpTo (2 * X)} ↪ {d : ℕ // IsOddSquarefree d} :=
    ⟨fun x ↦ ⟨x.1, (mem_oddSquarefreeUpTo_iff.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine summable_of_ne_finset_zero (s := (oddSquarefreeUpTo (2 * X)).attach.map emb) fun d hd ↦ ?_
  refine oddSquarefreeSmoothSum_term_eq_zero_of_notMem_upTo hX hsupp f d fun hmem ↦ hd ?_
  exact Finset.mem_map.mpr ⟨⟨d.1, hmem⟩, mem_attach _ _, rfl⟩

/-- When $X > 0$ and $\mathrm{supp}(\Phi) \subseteq (1, 2)$, `oddSquarefreeSmoothSum Φ X f` equals
the finite sum over `(oddSquarefreeUpTo (2 * X)).attach`. -/
theorem oddSquarefreeSmoothSum_eq_sum_upTo_of_support_subset_Ioo {Φ : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hsupp : Function.support Φ ⊆ Set.Ioo 1 2) (f : (d : ℕ) → IsOddSquarefree d → ℝ) :
    oddSquarefreeSmoothSum Φ X f =
      ∑ d ∈ (oddSquarefreeUpTo (2 * X)).attach,
        f d.1 (mem_oddSquarefreeUpTo_iff.mp d.2).1 * Φ ((d.1 : ℝ) / X) := by
  let emb : {x // x ∈ oddSquarefreeUpTo (2 * X)} ↪ {d : ℕ // IsOddSquarefree d} :=
    ⟨fun x ↦ ⟨x.1, (mem_oddSquarefreeUpTo_iff.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  rw [oddSquarefreeSmoothSum_def,
    tsum_eq_sum (s := (oddSquarefreeUpTo (2 * X)).attach.map emb) fun d hd ↦ ?_, sum_map]
  · rfl
  · refine oddSquarefreeSmoothSum_term_eq_zero_of_notMem_upTo hX hsupp f d fun hmem ↦ hd ?_
    exact Finset.mem_map.mpr ⟨⟨d.1, hmem⟩, mem_attach _ _, rfl⟩

/-- When $X > 0$ and $\mathrm{supp}(\Phi) \subseteq (1, 2)$, `oddSquarefreeSmoothSum Φ X f` equals
the finite dyadic sum over `(oddSquarefreeDyadic (2 * X)).attach`. -/
theorem oddSquarefreeSmoothSum_eq_sum_dyadic_of_support_subset_Ioo {Φ : ℝ → ℝ} {X : ℝ} (hX : 0 < X)
    (hsupp : Function.support Φ ⊆ Set.Ioo 1 2) (f : (d : ℕ) → IsOddSquarefree d → ℝ) :
    oddSquarefreeSmoothSum Φ X f =
      ∑ d ∈ (oddSquarefreeDyadic (2 * X)).attach,
        f d.1 (mem_oddSquarefreeDyadic_iff.mp d.2).1 * Φ ((d.1 : ℝ) / X) := by
  let emb : {x // x ∈ oddSquarefreeDyadic (2 * X)} ↪ {d : ℕ // IsOddSquarefree d} :=
    ⟨fun x ↦ ⟨x.1, (mem_oddSquarefreeDyadic_iff.mp x.2).1⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  rw [oddSquarefreeSmoothSum_def,
    tsum_eq_sum (s := (oddSquarefreeDyadic (2 * X)).attach.map emb) fun d hd ↦ ?_, sum_map]
  · rfl
  · refine oddSquarefreeSmoothSum_term_eq_zero_of_notMem_dyadic hX hsupp f d fun hmem ↦ hd ?_
    exact Finset.mem_map.mpr ⟨⟨d.1, hmem⟩, mem_attach _ _, rfl⟩

/-- For any Schwartz function $\Phi : \mathcal{S}(\mathbb{R}, \mathbb{R})$, any $X > 0$, and any
polynomially bounded odd-squarefree coefficient family $f$, the smoothed series is summable. -/
theorem summable_oddSquarefree_mul_schwartz_of_poly_bound (Φ : SchwartzMap ℝ ℝ) {X : ℝ}
    (hX : 0 < X) {f : (d : ℕ) → IsOddSquarefree d → ℝ}
    (hf : ∃ C A : ℝ, ∀ d hd, |f d hd| ≤ C * (d : ℝ) ^ A) :
    Summable (fun d : {d : ℕ // IsOddSquarefree d} ↦ f d.1 d.2 * Φ ((d.1 : ℝ) / X)) := by
  obtain ⟨C, A, hCA⟩ := hf
  have hC0 : 0 ≤ C := by
    have h1 := hCA 1 IsOddSquarefree.one
    rw [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact (abs_nonneg _).trans h1
  let k : ℕ := ⌈max A 0⌉₊ + 2
  have hAk : A ≤ (k : ℝ) - 2 := by
    have hceil : max A 0 ≤ (⌈max A 0⌉₊ : ℝ) := Nat.le_ceil _
    have hk_eq : (k : ℝ) = (⌈max A 0⌉₊ : ℝ) + 2 := by simp [k]
    linarith [le_max_left A 0]
  obtain ⟨M, _, hM⟩ := Φ.decay k 0
  refine Summable.of_norm_bounded
    ((hasSum_zeta_two.summable.comp_injective Subtype.val_injective).mul_left (C * M * X ^ k))
    fun d ↦ ?_
  have hd1 : (1 : ℝ) ≤ (d.1 : ℝ) := by exact_mod_cast pos_of_isOddSquarefree d.2
  have hd_pos : (0 : ℝ) < (d.1 : ℝ) := by linarith
  have hdecay := hM ((d.1 : ℝ) / X)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos hd_pos hX), div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hX k)] at hdecay
  have hΦ_le : |Φ ((d.1 : ℝ) / X)| ≤ M * X ^ k * (d.1 : ℝ) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hd_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀' (pow_pos hd_pos k)]; exact hdecay
  have hrpow : (d.1 : ℝ) ^ A * (d.1 : ℝ) ^ (-(k : ℝ)) ≤ (1 : ℝ) / (d.1 : ℝ) ^ 2 := by
    rw [← Real.rpow_add hd_pos]
    calc (d.1 : ℝ) ^ (A + -(k : ℝ)) ≤ (d.1 : ℝ) ^ ((-2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
      _ = (1 : ℝ) / (d.1 : ℝ) ^ 2 := by rw [Real.rpow_neg hd_pos.le, ← one_div, Real.rpow_two]
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |f d.1 d.2| * |Φ ((d.1 : ℝ) / X)|
      ≤ (C * (d.1 : ℝ) ^ A) * (M * X ^ k * (d.1 : ℝ) ^ (-(k : ℝ))) :=
        mul_le_mul (hCA d.1 d.2) hΦ_le (abs_nonneg _) (by positivity)
    _ = C * M * X ^ k * ((d.1 : ℝ) ^ A * (d.1 : ℝ) ^ (-(k : ℝ))) := by ring
    _ ≤ C * M * X ^ k * ((1 : ℝ) / (d.1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- Every nonnegative, nonzero real-valued Schwartz function has strictly positive total integral
over $\mathbb{R}$. -/
theorem integral_schwartz_pos_of_nonneg_of_ne_zero {Φ : SchwartzMap ℝ ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ Φ t) (hne : Φ ≠ 0) :
    0 < ∫ t : ℝ, Φ t := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg Φ.integrable]
  have hne_fun : (Φ : ℝ → ℝ) ≠ 0 := fun h0 ↦ hne (SchwartzMap.ext (congrFun h0))
  exact Φ.continuous.isOpen_support.measure_pos volume (Function.support_nonempty_iff.mpr hne_fun)

/-- At frequency $0$, the Fourier transform of a real-valued Schwartz function (viewed as a
complex-valued Schwartz function via `Complex.ofRealCLM`) equals its real integral over
$\mathbb{R}$. -/
theorem fourier_postcomp_ofReal_zero (Φ : SchwartzMap ℝ ℝ) :
    FourierTransform.fourier (SchwartzMap.postcompCLM Complex.ofRealCLM Φ) 0 =
      ((∫ t : ℝ, Φ t : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  exact integral_ofReal

/-- Explicit zero-frequency Fourier integral identity for a real-valued Schwartz function $\Phi$. -/
theorem integral_ofReal_schwartz_mul_exp_zero (Φ : SchwartzMap ℝ ℝ) :
    (∫ t : ℝ, (Φ t : ℂ) * Complex.exp (-2 * Real.pi * 0 * t * Complex.I)) =
      ((∫ t : ℝ, Φ t : ℝ) : ℂ) := by
  simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]; exact integral_ofReal

private noncomputable def bumpIooOneTwoAux : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Explicit smooth nonnegative nonzero Schwartz bump function on $\mathbb{R}$ supported strictly
inside the dyadic interval $(1, 2)$, centered at $3 / 2$ with inner radius $1 / 8$ and outer radius
$1 / 4$. -/
noncomputable def schwartzBumpIooOneTwo : SchwartzMap ℝ ℝ :=
  bumpIooOneTwoAux.hasCompactSupport.toSchwartzMap bumpIooOneTwoAux.contDiff

/-- `schwartzBumpIooOneTwo` is pointwise nonnegative on $\mathbb{R}$. -/
theorem schwartzBumpIooOneTwo_nonneg (t : ℝ) : 0 ≤ schwartzBumpIooOneTwo t :=
  bumpIooOneTwoAux.nonneg' t

/-- The support of `schwartzBumpIooOneTwo` is contained in $(1, 2)$. -/
theorem support_schwartzBumpIooOneTwo_subset_Ioo :
    Function.support (schwartzBumpIooOneTwo : ℝ → ℝ) ⊆ Set.Ioo 1 2 := by
  change Function.support (bumpIooOneTwoAux : ℝ → ℝ) ⊆ Set.Ioo 1 2
  rw [bumpIooOneTwoAux.support_eq, Real.ball_eq_Ioo]
  intro t ht; rw [Set.mem_Ioo] at ht ⊢
  change 3 / 2 - 1 / 4 < t ∧ t < 3 / 2 + 1 / 4 at ht
  exact ⟨by linarith, by linarith⟩

@[simp]
theorem schwartzBumpIooOneTwo_three_halves : schwartzBumpIooOneTwo (3 / 2) = 1 :=
  bumpIooOneTwoAux.one_of_mem_closedBall
    (Metric.mem_closedBall_self (by change (0 : ℝ) ≤ 1 / 8; norm_num))

/-- `schwartzBumpIooOneTwo` is nonzero in `SchwartzMap ℝ ℝ`. -/
theorem schwartzBumpIooOneTwo_ne_zero : schwartzBumpIooOneTwo ≠ 0 := fun h0 ↦ by
  have hval : schwartzBumpIooOneTwo (3 / 2) = 0 := by rw [h0]; rfl
  rw [schwartzBumpIooOneTwo_three_halves] at hval; exact one_ne_zero hval

/-- `schwartzBumpIooOneTwo` has strictly positive integral over $\mathbb{R}$. -/
theorem integral_schwartzBumpIooOneTwo_pos : 0 < ∫ t : ℝ, schwartzBumpIooOneTwo t :=
  integral_schwartz_pos_of_nonneg_of_ne_zero schwartzBumpIooOneTwo_nonneg
    schwartzBumpIooOneTwo_ne_zero

end SmoothSum

/-! ### 2. Odd-square Euler factor and even-modulus Jacobi Dirichlet character -/

section JacobiChar

/-- The local Euler product factor $\prod_{p \mid n} \frac{p}{p + 1}$ governing the main term of
smoothed quadratic character sums at odd square $n$. -/
noncomputable def oddSquareEulerFactor (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1)

theorem oddSquareEulerFactor_def (n : ℕ) :
    oddSquareEulerFactor n = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) := by
  unfold oddSquareEulerFactor; rfl

@[simp, grind =]
theorem oddSquareEulerFactor_zero : oddSquareEulerFactor 0 = 1 := by simp [oddSquareEulerFactor_def]

@[simp, grind =]
theorem oddSquareEulerFactor_one : oddSquareEulerFactor 1 = 1 := by simp [oddSquareEulerFactor_def]

/-- For every natural number $n$, `oddSquareEulerFactor n` is strictly positive. -/
theorem oddSquareEulerFactor_pos (n : ℕ) : 0 < oddSquareEulerFactor n := by
  rw [oddSquareEulerFactor_def]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp)
  positivity

/-- For every natural number $n$, `oddSquareEulerFactor n ≤ 1`. -/
theorem oddSquareEulerFactor_le_one (n : ℕ) : oddSquareEulerFactor n ≤ 1 := by
  rw [oddSquareEulerFactor_def]
  refine Finset.prod_le_one₀ (fun p hp ↦ ?_) fun p hp ↦ ?_
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp)
    positivity
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp)
    exact (div_le_one (by linarith)).mpr (by linarith)

/-- For an odd natural number $n$ and odd squarefree $d$, $\chi_{8d}(n) = (8 / n)\,(d / n)$ in
terms of Jacobi symbols. -/
theorem quadraticCharEight_eq_jacobiSym_mul {d n : ℕ} (hd : IsOddSquarefree d)
    (hn : _root_.Odd n) :
    quadraticCharEight ℝ d hd n =
      (jacobiSym 8 n : ℝ) * (jacobiSym (d : ℤ) n : ℝ) := by
  rw [quadraticCharEight_natCast, TauCeti.kroneckerSym_eq_jacobiSym _ hn, jacobiSym.mul_left,
    Int.cast_mul]

/-- The integer-valued Dirichlet character modulo $n$ ($n \neq 0$) defined by the Jacobi symbol
$a \mapsto \left(\frac{a}{n}\right)$. -/
def jacobiOddCharInt (n : ℕ) [NeZero n] : DirichletCharacter ℤ n where
  toFun x := jacobiSym (x.val : ℤ) n
  map_one' := by
    have hmod : (((1 : ZMod n).val : ℤ) % (n : ℤ)) = (1 : ℤ) % (n : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff']; simp
    rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
  map_mul' x y := by
    have hmod : (((x * y).val : ℤ) % (n : ℤ)) = ((x.val : ℤ) * (y.val : ℤ)) % (n : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff']; simp
    rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
  map_nonunit' x hx := by
    rcases eq_or_ne n 1 with rfl | _
    · exact False.elim (hx (isUnit_of_subsingleton x))
    · refine jacobiSym.eq_zero_iff.mpr ⟨NeZero.ne n, ?_⟩
      rw [Int.gcd_natCast_natCast]; intro hcop
      have hu : IsUnit (x.val : ZMod n) := (ZMod.isUnit_iff_coprime x.val n).mpr hcop
      rw [ZMod.natCast_zmod_val] at hu; exact hx hu

@[simp]
theorem jacobiOddCharInt_natCast (n : ℕ) [NeZero n] (d : ℕ) :
    jacobiOddCharInt n (d : ZMod n) = jacobiSym (d : ℤ) n := by
  change jacobiSym (((d : ZMod n).val : ℤ)) n = jacobiSym (d : ℤ) n
  refine jacobiSym.mod_left' ?_; rw [← ZMod.intCast_eq_intCast_iff']; simp

/-- The complex quadratic Dirichlet character modulo $2n$ (for $n \neq 0$) induced from the Jacobi
character $d \mapsto \left(\frac{d}{n}\right)$ modulo $n$. -/
noncomputable def jacobiEvenChar (n : ℕ) [NeZero n] : DirichletCharacter ℂ (2 * n) :=
  changeLevel (Nat.dvd_mul_left n 2) ((jacobiOddCharInt n).ringHomComp (Int.castRingHom ℂ))

theorem jacobiEvenChar_def (n : ℕ) [NeZero n] :
    jacobiEvenChar n =
      changeLevel (Nat.dvd_mul_left n 2)
        ((jacobiOddCharInt n).ringHomComp (Int.castRingHom ℂ)) := by
  unfold jacobiEvenChar; rfl

/-- At any natural number $d$, `jacobiEvenChar n d` evaluates to `(jacobiSym d n : ℂ)` when $d$ is
odd and $0$ when $d$ is even. -/
theorem jacobiEvenChar_natCast {n : ℕ} [NeZero n] (d : ℕ) :
    jacobiEvenChar n d = if _root_.Odd d then (jacobiSym (d : ℤ) n : ℂ) else 0 := by
  split_ifs with hd
  · by_cases hcop : d.Coprime n
    · have hd2 : d.Coprime 2 := Nat.coprime_two_right.mpr hd
      have hcop2 : IsCoprime (d : ℤ) (2 * n) :=
        Nat.isCoprime_iff_coprime.mpr (hd2.mul_right hcop)
      have hcl := DirichletCharacter.changeLevel_eq_cast_of_dvd'
        (χ := (jacobiOddCharInt n).ringHomComp (Int.castRingHom ℂ)) (Nat.dvd_mul_left n 2) hcop2
      simpa only [jacobiEvenChar_def, Int.cast_natCast, MulChar.ringHomComp_apply,
        eq_intCast, jacobiOddCharInt_natCast] using hcl
    · have hnu : ¬ IsUnit (d : ZMod (2 * n)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun h ↦ hcop (h.coprime_dvd_right (Nat.dvd_mul_left n 2))
      have hj0 : jacobiSym (d : ℤ) n = 0 := by
        refine jacobiSym.eq_zero_iff.mpr ⟨NeZero.ne n, ?_⟩; rwa [Int.gcd_natCast_natCast]
      rw [(jacobiEvenChar n).map_nonunit hnu, hj0, Int.cast_zero]
  · have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (Nat.not_odd_iff.mp hd)
    have hnu : ¬ IsUnit (d : ZMod (2 * n)) := by
      rw [ZMod.isUnit_iff_coprime]; intro hcop
      have h1 : 2 ∣ d.gcd (2 * n) := Nat.dvd_gcd h2d (Nat.dvd_mul_right 2 n)
      rw [hcop] at h1; omega
    exact (jacobiEvenChar n).map_nonunit hnu

/-- `jacobiEvenChar n` has square $1$ on integers coprime to $2n$. -/
theorem jacobiEvenChar_sq_eq_one {n : ℕ} [NeZero n] {d : ℕ} (hcop : d.Coprime (2 * n)) :
    (jacobiEvenChar n d) ^ 2 = 1 := by
  have hd2 : d.Coprime 2 := hcop.coprime_dvd_right (Nat.dvd_mul_right 2 n)
  have hdn : d.Coprime n := hcop.coprime_dvd_right (Nat.dvd_mul_left n 2)
  have hd_odd : _root_.Odd d := Nat.coprime_two_right.mp hd2
  simp only [jacobiEvenChar_natCast, hd_odd, ↓reduceIte]
  rw [← Int.cast_pow, jacobiSym.sq_one (by rwa [Int.gcd_natCast_natCast]), Int.cast_one]

private lemma exists_coprime_jacobiSym_eq_neg_one_of_odd_not_isSquare {n : ℕ} (hn : _root_.Odd n)
    (hnsq : ¬ IsSquare n) :
    ∃ a : ℕ, a.Coprime n ∧ jacobiSym (a : ℤ) n = -1 := by
  obtain ⟨c, r, hrc, hsq_r⟩ := exists_sq_mul_squarefree n
  have hr1 : r ≠ 1 := fun hr1 ↦ hnsq ⟨c, by rw [← hrc, hr1, mul_one, sq]⟩
  have hr0 : r ≠ 0 := fun hr0 ↦ hn.pos.ne' (by rw [← hrc, hr0, mul_zero])
  have hp : r.minFac.Prime := Nat.minFac_prime hr1; set p : ℕ := r.minFac
  have hp_dvd_r : p ∣ r := Nat.minFac_dvd r
  have hp_dvd : p ∣ n := dvd_trans hp_dvd_r ⟨c ^ 2, by rw [← hrc, mul_comm]⟩
  have hp2 : p ≠ 2 := fun h2 ↦ by have : 2 ∣ n := h2 ▸ hp_dvd; have := Nat.odd_iff.mp hn; omega
  have he_odd : _root_.Odd (n.factorization p) := by
    have hc0 : c ≠ 0 := fun hc0 ↦ hn.pos.ne' (by rw [← hrc, hc0, zero_pow two_ne_zero, zero_mul])
    have hr_fac : r.factorization p = 1 := by
      have hge : 1 ≤ r.factorization p := hp.dvd_iff_one_le_factorization hr0 |>.mp hp_dvd_r
      have hle : r.factorization p ≤ 1 := by
        by_contra! hgt
        have hp2_dvd : p ^ 2 ∣ r := hp.pow_dvd_iff_le_factorization hr0 |>.mpr hgt
        rw [sq] at hp2_dvd; exact hp.ne_one (Nat.isUnit_iff.mp (hsq_r p hp2_dvd))
      omega
    rw [← hrc, Nat.factorization_mul (pow_ne_zero 2 hc0) hr0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hr_fac]
    exact ⟨c.factorization p, rfl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hb_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hb0 : b ≠ 0 := fun h0 ↦ hb_nsq ⟨0, by simp [h0]⟩
  have hb_cop : b.val.Coprime p := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact IsUnit.mk0 b hb0
  have hb_leg : legendreSym p (b.val : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff p).mpr (by simpa [ZMod.natCast_zmod_val] using hb_nsq)
  set e : ℕ := n.factorization p; set Q : ℕ := p ^ e; set m : ℕ := n / Q
  have hQm_eq : Q * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hQ0 : Q ≠ 0 := pow_ne_zero e hp.ne_zero
  have hm0 : m ≠ 0 := fun hm ↦ hn.pos.ne' (by rw [← hQm_eq, hm, mul_zero])
  have hQm_cop : Q.Coprime m := (Nat.coprime_ordCompl hp hn.pos.ne').pow_left e
  let cr := Nat.chineseRemainder hQm_cop b.val 1
  have hcr_Q : cr.1.Coprime Q := by
    have hgcd := cr.2.1.gcd_eq; rw [Nat.Coprime, hgcd]; exact hb_cop.pow_right e
  have hcr_m : cr.1.Coprime m := by
    have hgcd := cr.2.2.gcd_eq; rw [Nat.Coprime, hgcd]; exact Nat.coprime_one_left m
  have hpQ : p ∣ Q := dvd_pow_self p he_odd.pos.ne'
  have hmod_p : ((cr.1 : ℤ) % (p : ℤ)) = ((b.val : ℤ) % (p : ℤ)) := by
    exact_mod_cast (cr.2.1.of_dvd hpQ : cr.1 % p = b.val % p)
  have hmod_m : ((cr.1 : ℤ) % (m : ℤ)) = (1 : ℤ) % (m : ℤ) := by
    exact_mod_cast (cr.2.2 : cr.1 % m = 1 % m)
  have hjac : jacobiSym (cr.1 : ℤ) n = -1 := by
    rw [← hQm_eq, jacobiSym.mul_right' _ hQ0 hm0, jacobiSym.pow_right,
      jacobiSym.mod_left' hmod_p, ← jacobiSym.legendreSym.to_jacobiSym, hb_leg,
      jacobiSym.mod_left' hmod_m, jacobiSym.one_left, he_odd.neg_one_pow, mul_one]
  exact ⟨cr.1, by rw [← hQm_eq]; exact hcr_Q.mul_right hcr_m, hjac⟩

/-- For an odd natural number $n$, the induced quadratic character `jacobiEvenChar n` modulo $2n$ is
principal if and only if $n$ is a perfect square. -/
theorem jacobiEvenChar_eq_one_iff_isSquare {n : ℕ} [NeZero n] (hn : _root_.Odd n) :
    jacobiEvenChar n = 1 ↔ IsSquare n := by
  have : NeZero (2 * n) := ⟨by have := hn.pos; omega⟩
  rw [jacobiEvenChar_def, changeLevel_eq_one_iff (Nat.dvd_mul_left n 2)]
  refine ⟨fun h1 ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · by_contra hnsq
    obtain ⟨a, ha_cop, ha_jac⟩ := exists_coprime_jacobiSym_eq_neg_one_of_odd_not_isSquare hn hnsq
    have ha_unit : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr ha_cop
    have heval := congrArg (fun χ : DirichletCharacter ℂ n ↦ χ (a : ZMod n)) h1
    simp only [MulChar.ringHomComp_apply, eq_intCast, jacobiOddCharInt_natCast, ha_jac,
      Int.cast_neg, Int.cast_one, MulChar.one_apply ha_unit] at heval
    norm_num at heval
  · subst hk; have hk0 : k ≠ 0 := fun h0 ↦ hn.pos.ne' (by simp [h0])
    refine MulChar.ext' fun x ↦ ?_
    by_cases hx : IsUnit x
    · simp only [MulChar.ringHomComp_apply, eq_intCast, MulChar.one_apply hx]
      have hcop_kk : x.val.Coprime (k * k) := by
        rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      have hcop_k : Int.gcd (x.val : ℤ) k = 1 := by
        rw [Int.gcd_natCast_natCast]; exact hcop_kk.coprime_dvd_right (dvd_mul_left k k)
      have hj : jacobiSym (x.val : ℤ) (k * k) = 1 := by
        rw [jacobiSym.mul_right' _ hk0 hk0, ← sq, jacobiSym.sq_one hcop_k]
      change (jacobiSym (x.val : ℤ) (k * k) : ℂ) = 1
      rw [hj, Int.cast_one]
    · simp [MulChar.map_nonunit _ hx]

end JacobiChar

/-! ### 3. Soundararajan's smoothed odd-squarefree character sum asymptotic -/

section Asymptotic

/-- Every value of `quadraticCharEight ℝ d hd` has absolute value at most $1$. -/
theorem abs_quadraticCharEight_le_one {d : ℕ} (hd : IsOddSquarefree d) (x : ZMod (8 * d)) :
    |quadraticCharEight ℝ d hd x| ≤ 1 := by
  rcases quadraticCharEight_isQuadratic ℝ hd x with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · rw [hm1]; norm_num

/-- Telescoping upper bound $\sum_{k \ge 0} (A + 1 + k)^{-2} \le A^{-1}$ for $A \ge 1$. -/
theorem tsum_inv_add_sq_le {A : ℕ} (hA : 1 ≤ A) :
    (∑' k : ℕ, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2) ≤ 1 / (A : ℝ) := by
  have hs : Summable (fun k : ℕ ↦ (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff (A + 1)).mpr hasSum_zeta_two.summable).congr fun k ↦ by simp [add_comm]
  refine hs.tsum_le_of_sum_range_le fun N ↦ ?_
  have hstep : ∀ k : ℕ, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2 ≤
      1 / ((A + k : ℕ) : ℝ) - 1 / ((A + (k + 1) : ℕ) : ℝ) := fun k ↦ by
    have hu : (0 : ℝ) < ((A + k : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hA k
    have hv : ((A + 1 + k : ℕ) : ℝ) = ((A + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hw : ((A + (k + 1) : ℕ) : ℝ) = ((A + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hv, hw, div_sub_div _ _ hu.ne' (by linarith),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc
    ∑ k ∈ range N, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ range N, (1 / ((A + k : ℕ) : ℝ) - 1 / ((A + (k + 1) : ℕ) : ℝ)) :=
        sum_le_sum fun k _ ↦ hstep k
    _ = 1 / (A : ℝ) - 1 / ((A + N : ℕ) : ℝ) := by
        simpa using sum_range_sub' (fun k : ℕ ↦ 1 / ((A + k : ℕ) : ℝ)) N
    _ ≤ 1 / (A : ℝ) := sub_le_self _ (by positivity)

/-- Telescoping upper bound $\sum_{k \ge 0} (A + 1 + k)^{-4} \le A^{-3}$ for $A \ge 1$. -/
theorem tsum_inv_add_pow_four_le {A : ℕ} (hA : 1 ≤ A) :
    (∑' k : ℕ, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4) ≤ 1 / (A : ℝ) ^ 3 := by
  have hs2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff (A + 1)).mpr hasSum_zeta_two.summable).congr fun k ↦ by simp [add_comm]
  have hs : Summable (fun k : ℕ ↦ (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4) :=
    hs2.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      have h1 : (1 : ℝ) ≤ ((A + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ A + 1 + k)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))
  refine hs.tsum_le_of_sum_range_le fun N ↦ ?_
  have hstep : ∀ k : ℕ, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4 ≤
      1 / ((A + k : ℕ) : ℝ) ^ 3 - 1 / ((A + (k + 1) : ℕ) : ℝ) ^ 3 := fun k ↦ by
    set u : ℝ := ((A + k : ℕ) : ℝ)
    have hu_nat : 1 ≤ A + k := Nat.le_trans hA (Nat.le_add_right A k)
    have hu : 1 ≤ u := by dsimp only [u]; exact_mod_cast hu_nat
    have hv : ((A + 1 + k : ℕ) : ℝ) = u + 1 := by simp only [u]; push_cast; ring
    have hw : ((A + (k + 1) : ℕ) : ℝ) = u + 1 := by simp only [u]; push_cast; ring
    rw [hv, hw, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 0 ≤ 3 * u ^ 2 + 3 * u + 1 := by positivity
    have hsub3 : (u + 1) ^ 3 - u ^ 3 = 3 * u ^ 2 + 3 * u + 1 := by ring
    have hle_u3 : u ^ 3 ≤ (u + 1) ^ 3 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle_u3 hpoly; rw [← hsub3] at hmul
    have hu1 : (u + 1) ^ 3 ≤ (u + 1) ^ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hu1 (show 0 ≤ u ^ 3 by positivity)]
  calc
    ∑ k ∈ range N, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4
      ≤ ∑ k ∈ range N, (1 / ((A + k : ℕ) : ℝ) ^ 3 - 1 / ((A + (k + 1) : ℕ) : ℝ) ^ 3) :=
        sum_le_sum fun k _ ↦ hstep k
    _ = 1 / (A : ℝ) ^ 3 - 1 / ((A + N : ℕ) : ℝ) ^ 3 := by
        simpa only [one_div, add_zero] using
          sum_range_sub' (fun k : ℕ ↦ (((A + k : ℕ) : ℝ) ^ 3)⁻¹) N
    _ ≤ 1 / (A : ℝ) ^ 3 := sub_le_self _ (by positivity)

/-- Linear-in-$X$ upper bound on $\sum_{d \ge 1} |\Phi(d / X)|$ in terms of Schwartz seminorms. -/
theorem tsum_abs_schwartz_div_le (Φ : SchwartzMap ℝ ℝ) {X : ℝ} (hX : 1 ≤ X) :
    (∑' d : ℕ, if 1 ≤ d then |Φ ((d : ℝ) / X)| else 0) ≤
      (SchwartzMap.seminorm ℝ 0 0 Φ + 2 * SchwartzMap.seminorm ℝ 2 0 Φ) * X := by
  have hX0 : 0 < X := by linarith
  set C₀ := SchwartzMap.seminorm ℝ 0 0 Φ; set C₂ := SchwartzMap.seminorm ℝ 2 0 Φ
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _; have hC₂ : 0 ≤ C₂ := apply_nonneg _ _
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = ⌊X⌋₊ := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := hM_eq ▸ (Nat.one_le_floor_iff _).mpr hX
  have hMX : (M : ℝ) ≤ X := hM_eq ▸ Nat.floor_le hX0.le
  have hXM : X < (M : ℝ) + 1 := hM_eq ▸ Nat.lt_floor_add_one X
  have hf_le : ∀ d : ℕ, 1 ≤ d →
      |Φ ((d : ℝ) / X)| ≤ C₂ * X ^ 2 * ((1 : ℝ) / (d : ℝ) ^ 2) := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdec := Φ.le_seminorm' ℝ 2 0 ((d : ℝ) / X)
    simp only [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_pos (div_pos hd_pos hX0)] at hdec
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hX0 2)] at hdec
    rw [mul_one_div, le_div_iff₀' (pow_pos hd_pos 2)]; exact hdec
  have hs_all : Summable (fun d : ℕ ↦ if 1 ≤ d then |Φ ((d : ℝ) / X)| else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun d ↦ ?_)
      (hasSum_zeta_two.summable.mul_left (C₂ * X ^ 2))
    split_ifs with hd1
    · exact hf_le d hd1
    · exact mul_nonneg (mul_nonneg hC₂ (sq_nonneg X)) (div_nonneg zero_le_one (sq_nonneg (d : ℝ)))
  rw [← hs_all.sum_add_tsum_nat_add (M + 1)]
  have hhead : (∑ d ∈ range (M + 1), if 1 ≤ d then |Φ ((d : ℝ) / X)| else 0) ≤ C₀ * X := by
    rw [sum_range_succ', ite_eq_right (by omega), add_zero]
    calc
      ∑ k ∈ range M, (if 1 ≤ k + 1 then |Φ (((k + 1 : ℕ) : ℝ) / X)| else 0)
        ≤ ∑ _k ∈ range M, C₀ := sum_le_sum fun k _ ↦ by
          rw [ite_eq_left (Nat.le_add_left 1 k)]
          simpa only [Real.norm_eq_abs] using Φ.norm_le_seminorm ℝ (((k + 1 : ℕ) : ℝ) / X)
      _ = C₀ * (M : ℝ) := by simp [mul_comm]
      _ ≤ C₀ * X := mul_le_mul_of_nonneg_left hMX hC₀
  have htail : (∑' k : ℕ, if 1 ≤ k + (M + 1) then |Φ (((k + (M + 1) : ℕ) : ℝ) / X)| else 0) ≤
      2 * C₂ * X := by
    have hcongr : (fun k : ℕ ↦
        if 1 ≤ k + (M + 1) then |Φ (((k + (M + 1) : ℕ) : ℝ) / X)| else 0) =
        fun k : ℕ ↦ |Φ (((M + 1 + k : ℕ) : ℝ) / X)| := by
      ext k; rw [ite_eq_left (by omega : 1 ≤ k + (M + 1)), Nat.add_comm k (M + 1)]
    have hs_lhs : Summable (fun k : ℕ ↦ |Φ (((M + 1 + k : ℕ) : ℝ) / X)|) :=
      hcongr ▸ (summable_nat_add_iff (M + 1)).mpr hs_all
    have hs_tail : Summable (fun k : ℕ ↦ C₂ * X ^ 2 * ((1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2)) :=
      (((summable_nat_add_iff (M + 1)).mpr hasSum_zeta_two.summable).congr
        fun k ↦ by simp [add_comm]).mul_left (C₂ * X ^ 2)
    rw [hcongr]
    calc
      (∑' k : ℕ, |Φ (((M + 1 + k : ℕ) : ℝ) / X)|)
        ≤ ∑' k : ℕ, C₂ * X ^ 2 * ((1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2) :=
          Summable.tsum_le_tsum (fun k ↦ hf_le (M + 1 + k) (by omega))
            hs_lhs hs_tail
      _ = C₂ * X ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ C₂ * X ^ 2 * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_add_sq_le hM1) (by positivity)
      _ ≤ 2 * C₂ * X := by
          have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
          have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          have h2M : X ≤ 2 * (M : ℝ) := by linarith
          rw [mul_one_div, div_le_iff₀ hM_pos]
          have hmul := mul_le_mul_of_nonneg_left h2M (mul_nonneg hC₂ hX0.le); nlinarith
  linarith

private lemma dvd_of_sq_dvd_sq_mul_squarefree {α b a : ℕ} (ha : Squarefree a)
    (hb0 : b ≠ 0) (ha0 : a ≠ 0) (hdvd : α ^ 2 ∣ b ^ 2 * a) : α ∣ b := by
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, zero_dvd_iff] at hdvd
    exact mul_ne_zero (pow_ne_zero 2 hb0) ha0 hdvd
  obtain ⟨g, α₀, b₀, hg0, hcop, hα_eq, hb_eq⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hα0))
  rw [hα_eq, hb_eq, mul_pow, mul_pow, show b₀ ^ 2 * g ^ 2 * a = b₀ ^ 2 * a * g ^ 2 by ring] at hdvd
  have hα₀_a : α₀ ^ 2 ∣ a := (hcop.pow 2 2).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_right (pow_pos hg0 2) hdvd)
  rw [sq] at hα₀_a
  have hu : α₀ = 1 := Nat.isUnit_iff.mp (ha α₀ hα₀_a)
  rw [hα_eq, hb_eq, hu, one_mul]; exact dvd_mul_left g b₀

/-- Complex Möbius divisor-sum orthogonality $\sum_{d \mid m} \mu(d) = [m = 1]$. -/
theorem sum_moebius_divisors_complex (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℂ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ ↦ f m)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  simpa only [ArithmeticFunction.intCoe_apply] using h

private lemma squarefree_jacobiEvenChar_eq_sum {n : ℕ} [NeZero n] {d : ℕ} (hd1 : 1 ≤ d) :
    (if Squarefree d then jacobiEvenChar n d else 0) =
      ∑ α ∈ d.divisors.filter (fun α ↦ α ^ 2 ∣ d ∧ α.Coprime (2 * n)),
        (μ α : ℂ) * jacobiEvenChar n (d / α ^ 2) := by
  by_cases hd_cop : d.Coprime (2 * n)
  · obtain ⟨b, a, hba, ha_sq⟩ := exists_sq_mul_squarefree d
    have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero, zero_mul] at hba; omega
    have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hba; omega
    have hfilt_eq : d.divisors.filter (fun α ↦ α ^ 2 ∣ d ∧ α.Coprime (2 * n)) = b.divisors := by
      ext α; simp only [mem_filter, Nat.mem_divisors, ne_eq]
      refine ⟨fun ⟨_, hα2, _⟩ ↦ ⟨dvd_of_sq_dvd_sq_mul_squarefree ha_sq hb0 ha0 (hba ▸ hα2), hb0⟩,
        fun ⟨hαb, _⟩ ↦ ?_⟩
      have hα2 : α ^ 2 ∣ d := hba ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hαb 2) a
      have hαd : α ∣ d := dvd_trans ⟨α, sq α⟩ hα2
      exact ⟨⟨hαd, by omega⟩, hα2, hd_cop.coprime_dvd_left hαd⟩
    have hval : ∀ α ∈ b.divisors,
        (μ α : ℂ) * jacobiEvenChar n (d / α ^ 2) = (μ α : ℂ) * jacobiEvenChar n d := fun α hα ↦ by
      have hα2 : α ^ 2 ∣ d :=
        hba ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_divisors hα) 2) a
      have hα_cop : α.Coprime (2 * n) := hd_cop.coprime_dvd_left (dvd_trans ⟨α, sq α⟩ hα2)
      have hmul : α ^ 2 * (d / α ^ 2) = d := Nat.mul_div_cancel' hα2
      conv_rhs => rw [← hmul, Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
        jacobiEvenChar_sq_eq_one hα_cop, one_mul]
    rw [hfilt_eq, sum_congr rfl hval, ← sum_mul, sum_moebius_divisors_complex]
    by_cases hb1 : b = 1
    · have hda : d = a := by rw [← hba, hb1, one_pow, one_mul]
      simp [hb1, hda, ha_sq]
    · have hnd_sq : ¬ Squarefree d := fun hd_sq ↦
        hb1 (Nat.isUnit_iff.mp (hd_sq b ⟨a, by rw [← hba, sq, mul_assoc]⟩))
      simp [hb1, hnd_sq]
  · have hnu : ¬ IsUnit (d : ZMod (2 * n)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [(jacobiEvenChar n).map_nonunit hnu, ite_self]
    symm; refine sum_eq_zero fun α hα ↦ ?_
    simp only [mem_filter] at hα
    have hm_not_cop : ¬ (d / α ^ 2).Coprime (2 * n) := fun hm_cop ↦
      hd_cop (Nat.mul_div_cancel' hα.2.1 ▸ (hα.2.2.pow_left 2).mul_left hm_cop)
    rw [(jacobiEvenChar n).map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

/-- Möbius squarefree decomposition of `oddSquarefreeSmoothSum` into an unconditionally
convergent double series weighted by `jacobiEvenChar n`. -/
theorem oddSquarefreeSmoothSum_ofReal_eq_double_tsum (Φ : SchwartzMap ℝ ℝ) {X : ℝ}
    (hX : 0 < X) (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0) {n : ℕ} [NeZero n] (hn : _root_.Odd n) :
    ((oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) : ℝ) : ℂ) =
      (jacobiSym 8 n : ℂ) *
        ∑' α : ℕ, if 1 ≤ α ∧ α.Coprime (2 * n) then
          (μ α : ℂ) * ∑' m : ℕ, (if 1 ≤ m then
            jacobiEvenChar n m * (Φ (((α ^ 2 * m : ℕ) : ℝ) / X) : ℂ) else 0)
        else 0 := by
  set ψ := jacobiEvenChar n; set C₂ := SchwartzMap.seminorm ℝ 2 0 Φ
  have hterm_d : ∀ d : ℕ,
      (if hd : IsOddSquarefree d then (quadraticCharEight ℝ d hd n : ℂ) else 0) *
          (Φ ((d : ℝ) / X) : ℂ) =
        (jacobiSym 8 n : ℂ) *
          ((if Squarefree d then ψ d else 0) * (Φ ((d : ℝ) / X) : ℂ)) := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | _
    · simp [hΦ0 0 le_rfl]
    · by_cases hd_odd : _root_.Odd d
      · by_cases hd_sq : Squarefree d
        · have hd : IsOddSquarefree d := ⟨hd_odd, hd_sq⟩
          simp only [hd, ↓reduceDIte, hd_sq, ↓reduceIte,
            quadraticCharEight_eq_jacobiSym_mul hd hn, ψ, jacobiEvenChar_natCast, hd_odd,
            Complex.ofReal_mul, Complex.ofReal_intCast]; ring
        · have hnot : ¬ IsOddSquarefree d := fun h ↦ hd_sq h.2
          rw [dite_eq_right hnot, ite_eq_right hd_sq]; simp
      · have hnot : ¬ IsOddSquarefree d := fun h ↦ hd_odd h.1
        rw [dite_eq_right hnot]; simp [ψ, jacobiEvenChar_natCast, hd_odd]
  have hsingle : ((oddSquarefreeSmoothSum Φ X
      (fun d hd ↦ quadraticCharEight ℝ d hd n) : ℝ) : ℂ) =
      (jacobiSym 8 n : ℂ) *
        ∑' d : ℕ, (if Squarefree d then ψ d else 0) * (Φ ((d : ℝ) / X) : ℂ) := by
    rw [oddSquarefreeSmoothSum_def, Complex.ofReal_tsum]
    have hsupp_sub : Function.support (fun d : ℕ ↦
        (if hd : IsOddSquarefree d then (quadraticCharEight ℝ d hd n : ℂ) else 0) *
          (Φ ((d : ℝ) / X) : ℂ)) ⊆ {d : ℕ | IsOddSquarefree d} := fun d hd_mem ↦ by
      by_contra hnot
      have hnot' : ¬ IsOddSquarefree d := hnot
      rw [Function.mem_support, dite_eq_right hnot', zero_mul] at hd_mem
      exact hd_mem rfl
    have hsub : (∑' d : {d : ℕ // IsOddSquarefree d},
        ((quadraticCharEight ℝ d.1 d.2 n * Φ ((d.1 : ℝ) / X) : ℝ) : ℂ)) =
        ∑' d : ℕ, (if hd : IsOddSquarefree d then (quadraticCharEight ℝ d hd n : ℂ) else 0) *
          (Φ ((d : ℝ) / X) : ℂ) := by
      rw [← tsum_subtype_eq_of_support_subset hsupp_sub]
      refine tsum_congr fun d ↦ ?_; rw [dite_eq_left d.2, Complex.ofReal_mul]
    rw [hsub, tsum_congr hterm_d, tsum_mul_left]
  rw [hsingle]; congr 1
  let G : ℕ × ℕ → ℂ := fun p ↦
    if 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1.Coprime (2 * n) then
      (μ p.1 : ℂ) * ψ p.2 * (Φ (((p.1 ^ 2 * p.2 : ℕ) : ℝ) / X) : ℂ)
    else 0
  have hG_sum : Summable (fun p : ℕ × ℕ ↦ ‖G p‖) := by
    refine (Summable.mul_of_nonneg (hasSum_zeta_two.summable.mul_left (C₂ * X ^ 2))
      hasSum_zeta_two.summable (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    dsimp only [G]; split_ifs with hp
    · rcases hp with ⟨hα1, hm1, _⟩
      have : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hα1
      have : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hm1
      have hu_pos : 0 < ((p.1 ^ 2 * p.2 : ℕ) : ℝ) / X := by positivity
      have hdec := Φ.le_seminorm' ℝ 2 0 (((p.1 ^ 2 * p.2 : ℕ) : ℝ) / X)
      rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_pos hu_pos, div_pow, div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos hX 2)] at hdec
      have hΦ_bd : |Φ (((p.1 ^ 2 * p.2 : ℕ) : ℝ) / X)| ≤
          C₂ * X ^ 2 / (((p.1 : ℝ) ^ 2) ^ 2 * (p.2 : ℝ) ^ 2) := by
        rw [le_div_iff₀' (by positivity)]; simpa [Nat.cast_mul, Nat.cast_pow, mul_pow] using hdec
      have hμ_bd : ‖(μ p.1 : ℂ)‖ ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h14 : (p.1 : ℝ) ^ 2 ≤ ((p.1 : ℝ) ^ 2) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hα1
        have h2 : (1 : ℝ) ≤ (p.1 : ℝ) ^ 2 := by nlinarith
        nlinarith
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖(μ p.1 : ℂ)‖ * ‖ψ p.2‖ * |Φ (((p.1 ^ 2 * p.2 : ℕ) : ℝ) / X)|
          ≤ 1 * 1 * (C₂ * X ^ 2 / (((p.1 : ℝ) ^ 2) ^ 2 * (p.2 : ℝ) ^ 2)) := by
            gcongr; exact ψ.norm_le_one p.2
        _ ≤ C₂ * X ^ 2 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2) := by rw [one_mul, one_mul]; gcongr
        _ = (C₂ * X ^ 2 * ((1 : ℝ) / (p.1 : ℝ) ^ 2)) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by ring
    · rw [norm_zero]; positivity
  have hGc : Summable G := hG_sum.of_norm
  have hfib : (∑' d : ℕ, ∑' p : (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2) ⁻¹' {d}, G p.1) = ∑' p, G p :=
    (hGc.hasSum.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2)).tsum_eq
  have hfib_eq : (∑' d : ℕ, ∑' p : (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2) ⁻¹' {d}, G p.1) =
      ∑' d : ℕ, (if Squarefree d then ψ d else 0) * (Φ ((d : ℝ) / X) : ℂ) := by
    refine tsum_congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd0
    · have hz : (if Squarefree 0 then ψ (0 : ℕ) else 0) * (Φ (((0 : ℕ) : ℝ) / X) : ℂ) = 0 := by
        simp [hΦ0 0 le_rfl]
      rw [hz]
      have hp0 : ∀ p : (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2) ⁻¹' {0}, G p.1 = 0 := fun p ↦ by
        rcases mul_eq_zero.mp (p.2 : p.1.1 ^ 2 * p.1.2 = 0) with hα0 | hm0
        · simp [G, (pow_eq_zero_iff two_ne_zero).mp hα0]
        · simp [G, hm0]
      simp_rw [hp0, tsum_zero]
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      rw [squarefree_jacobiEvenChar_eq_sum hd1, sum_mul]
      let S := d.divisors.filter (fun α ↦ α ^ 2 ∣ d ∧ α.Coprime (2 * n))
      let emb : {α // α ∈ S} ↪ (fun p : ℕ × ℕ ↦ p.1 ^ 2 * p.2) ⁻¹' {d} :=
        ⟨fun α ↦ ⟨(α.1, d / α.1 ^ 2), Nat.mul_div_cancel' (mem_filter.mp α.2).2.1⟩,
          fun x y h ↦ Subtype.ext (congrArg (fun q ↦ q.1.1) h)⟩
      have hsum_emb : ∑ α ∈ S.attach, G (emb α).1 =
          ∑ α ∈ d.divisors with α ^ 2 ∣ d ∧ α.Coprime (2 * n),
            (μ α : ℂ) * ψ (d / α ^ 2) * (Φ ((d : ℝ) / X) : ℂ) := by
        rw [← sum_attach S fun α ↦ (μ α : ℂ) * ψ (d / α ^ 2) * (Φ ((d : ℝ) / X) : ℂ)]
        refine sum_congr rfl fun α _ ↦ ?_
        have hmem := mem_filter.mp α.2
        have hα1 : 1 ≤ α.1 := Nat.pos_of_mem_divisors hmem.1
        have hm1 : 1 ≤ d / α.1 ^ 2 := Nat.div_pos (Nat.le_of_dvd hd1 hmem.2.1) (pow_pos hα1 2)
        have hcond : 1 ≤ α.1 ∧ 1 ≤ d / α.1 ^ 2 ∧ α.1.Coprime (2 * n) := ⟨hα1, hm1, hmem.2.2⟩
        change G (α.1, d / α.1 ^ 2) = _
        dsimp only [G]
        rw [ite_eq_left hcond, Nat.mul_div_cancel' hmem.2.1]
      rw [tsum_eq_sum (s := S.attach.map emb) fun p hp ↦ ?_, sum_map]
      · exact hsum_emb
      · dsimp only [G]; split_ifs with hp_cond
        · exfalso; rcases hp_cond with ⟨hα1, _, hα_cop⟩
          have hmul : p.1.1 ^ 2 * p.1.2 = d := p.2
          have hα2 : p.1.1 ^ 2 ∣ d := ⟨p.1.2, hmul.symm⟩
          have hmemS : p.1.1 ∈ S := mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans ⟨p.1.1, sq _⟩ hα2, hd0⟩, hα2, hα_cop⟩
          have hp2_eq : p.1.2 = d / p.1.1 ^ 2 :=
            eq_comm.mp (Nat.div_eq_of_eq_mul_right (pow_pos hα1 2) hmul.symm)
          refine hp (Finset.mem_map.mpr ⟨⟨p.1.1, hmemS⟩, mem_attach _ _, ?_⟩)
          exact Subtype.ext (Prod.ext rfl hp2_eq.symm)
        · rfl
  rw [← hfib_eq, hfib, hGc.tsum_prod]
  refine tsum_congr fun α ↦ ?_
  by_cases hα : 1 ≤ α ∧ α.Coprime (2 * n)
  · rw [ite_eq_left hα, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    by_cases hm : 1 ≤ m <;> simp [G, hα.1, hα.2, hm, mul_assoc]
  · rw [ite_eq_right hα]
    have hm0 : ∀ m : ℕ, G (α, m) = 0 := fun m ↦ by
      have hnot : ¬ (1 ≤ α ∧ 1 ≤ m ∧ α.Coprime (2 * n)) := fun h ↦ hα ⟨h.1, h.2.2⟩
      simp [G, hnot]
    simp_rw [hm0, tsum_zero]

private lemma sum_Icc_mul_eq_sum_Ico_by_parts_complex (a w : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Icc 1 N, a m * w m =
      ∑ m ∈ Ico 1 N, (∑ k ∈ Icc 1 m, a k) * (w m - w (m + 1)) +
        (∑ k ∈ Icc 1 N, a k) * w N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Ico_succ_top hm, sum_Icc_succ_top (by omega)]; ring

private lemma apply_natCast_eq_primitive_sum_moebius {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (m : ℕ) :
    χ m = ∑ r ∈ (N / χ.conductor).divisors,
      if r ∣ m then (μ r : ℂ) * χ.primitiveCharacter m else 0 := by
  set f := χ.conductor; set q := N / f
  have hfq : f * q = N := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hq0 : q ≠ 0 := fun h0 ↦ NeZero.ne N (by rw [← hfq, h0, mul_zero])
  have hgcd0 : Nat.gcd m q ≠ 0 := Nat.gcd_ne_zero_right hq0
  have hfilt : (∑ r ∈ q.divisors,
      if r ∣ m then (μ r : ℂ) * χ.primitiveCharacter m else 0) =
      (∑ r ∈ (Nat.gcd m q).divisors, (μ r : ℂ)) * χ.primitiveCharacter m := by
    rw [sum_mul, ← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp [mem_filter, Nat.mem_divisors, hq0, hgcd0, Nat.dvd_gcd_iff, and_comm]
  rw [hfilt, sum_moebius_divisors_complex (Nat.gcd m q)]
  by_cases hmf : m.Coprime f
  · by_cases hmq : m.Coprime q
    · have hmN : IsCoprime (m : ℤ) N := Nat.isCoprime_iff_coprime.mpr (hfq ▸ hmf.mul_right hmq)
      have hprim := χ.primitiveCharacter_apply_of_isCoprime hmN
      simp only [Int.cast_natCast] at hprim
      rw [ite_eq_left hmq, one_mul, hprim]
    · have hmN : ¬ IsUnit (m : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun h ↦ hmq (h.coprime_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level))
      rw [ite_eq_right hmq, zero_mul, χ.map_nonunit hmN]
  · have hmf' : ¬ IsUnit (m : ZMod f) := by rwa [ZMod.isUnit_iff_coprime]
    have hmN : ¬ IsUnit (m : ZMod N) := by
      rw [ZMod.isUnit_iff_coprime]; exact fun h ↦ hmf (h.coprime_dvd_right χ.conductor_dvd_level)
    rw [χ.primitiveCharacter.map_nonunit hmf', mul_zero, χ.map_nonunit hmN]

private lemma norm_sum_Icc_imprimitive_le {N : ℕ} (hN : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Icc 1 M, ψ m‖ ≤
      (N.divisors.card : ℝ) * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  set f := ψ.conductor; set q := N / f
  have hf_dvd : f ∣ N := ψ.conductor_dvd_level
  have hf1 : f ≠ 1 := fun h1 ↦ hψ (ψ.eq_one_iff_conductor_eq_one.mpr h1)
  have hf2 : 2 ≤ f := by have := ψ.conductor_ne_zero; omega
  have hfN : f ≤ N := Nat.le_of_dvd (by omega) hf_dvd
  have hsum_eq : ∑ m ∈ Icc 1 M, ψ m =
      ∑ r ∈ q.divisors, (μ r : ℂ) * ψ.primitiveCharacter r *
        ∑ k ∈ Icc 1 (M / r), ψ.primitiveCharacter k := by
    simp_rw [apply_natCast_eq_primitive_sum_moebius ψ]; rw [sum_comm]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
    rw [← sum_filter]
    have hbij : (Icc 1 M).filter (r ∣ ·) = (Icc 1 (M / r)).map
        ⟨fun k ↦ r * k, mul_right_injective₀ hr_pos.ne'⟩ := by
      ext m; simp only [mem_filter, mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨⟨hm1, hmM⟩, ⟨k, hmk⟩⟩ ↦ ?_, fun ⟨k, ⟨hk1, hkM⟩, hmk⟩ ↦ ?_⟩
      · refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hr_pos).mpr (by rw [mul_comm, ← hmk]; exact hmM)⟩,
          hmk.symm⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [mul_zero] at hmk; exact absurd hmk (Nat.one_le_iff_ne_zero.mp hm1)
        · exact Nat.one_le_iff_ne_zero.mpr hk0
      · subst hmk; exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hr_pos).mp hkM |>.trans'
          (by rw [mul_comm])⟩, dvd_mul_right r k⟩
    rw [hbij, sum_map, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.cast_mul, map_mul]; ring
  rw [hsum_eq]
  have hpv_f : ∀ r ∈ q.divisors,
      ‖∑ k ∈ Icc 1 (M / r), ψ.primitiveCharacter k‖ ≤
        Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) := fun r _ ↦ by
    have hIoc : ∑ k ∈ Icc 1 (M / r), ψ.primitiveCharacter k =
        ∑ z ∈ Finset.Ioc (0 : ℤ) (M / r : ℤ), ψ.primitiveCharacter z := by
      refine sum_nbij (fun k : ℕ ↦ (k : ℤ)) (fun _ hk ↦ ?_) (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun z hz ↦ ?_) (fun _ _ ↦ by simp)
      · rw [mem_Icc] at hk; exact mem_Ioc.mpr ⟨by omega, by omega⟩
      · rw [Finset.mem_coe, mem_Ioc] at hz
        exact ⟨z.toNat, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
    rw [hIoc]
    have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
    have hfN_real : (f : ℝ) ≤ (N : ℝ) := by exact_mod_cast hfN
    have hlog_le : 1 + Real.log (f : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      by linarith [Real.log_le_log hf_pos hfN_real]
    have hlog0 : 0 ≤ 1 + Real.log (f : ℝ) := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (f : ℝ) by exact_mod_cast (by omega : 1 ≤ f))]
    exact (ψ.primitiveCharacter_isPrimitive.norm_sum_Ioc_le_polyaVinogradov hf2 0 (M / r : ℤ)).trans
      (mul_le_mul (Real.sqrt_le_sqrt hfN_real) hlog_le hlog0 (Real.sqrt_nonneg _))
  have hcard : (q.divisors.card : ℝ) ≤ (N.divisors.card : ℝ) := by
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hf_dvd))
  calc
    ‖∑ r ∈ q.divisors, (μ r : ℂ) * ψ.primitiveCharacter r *
        ∑ k ∈ Icc 1 (M / r), ψ.primitiveCharacter k‖
      ≤ ∑ r ∈ q.divisors, ‖(μ r : ℂ) * ψ.primitiveCharacter r *
          ∑ k ∈ Icc 1 (M / r), ψ.primitiveCharacter k‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ q.divisors, Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) := by
        refine sum_le_sum fun r hr ↦ ?_; rw [norm_mul, norm_mul]
        have hμ1 : ‖(μ r : ℂ)‖ ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hχ1 : ‖ψ.primitiveCharacter r‖ ≤ 1 := ψ.primitiveCharacter.norm_le_one r
        exact (mul_le_mul (mul_le_mul hμ1 hχ1 (norm_nonneg _) zero_le_one) (hpv_f r hr)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = (q.divisors.card : ℝ) * (Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ))) := by simp
    _ ≤ (N.divisors.card : ℝ) * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) := by
        have hpos : 0 ≤ Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          positivity
        nlinarith

/-- Pólya–Vinogradov and Abel-summation bound on $\sum_{m \ge 1} \psi(m)\,\Phi(m / Y)$ for any
nontrivial Dirichlet character $\psi$ modulo $N \ge 2$. -/
theorem norm_tsum_imprimitive_mul_schwartz_le (Φ : SchwartzMap ℝ ℝ) {N : ℕ} (hN : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {Y : ℝ} (hY : 0 < Y) :
    ‖∑' m : ℕ, if 1 ≤ m then ψ m * (Φ ((m : ℝ) / Y) : ℂ) else 0‖ ≤
      ((N.divisors.card : ℝ) * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ))) *
        (∫ u : ℝ, |deriv Φ u|) := by
  set B : ℝ := (N.divisors.card : ℝ) * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ))
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  set V : ℝ := ∫ u : ℝ, |deriv Φ u|
  have hdΦ_int : Integrable (fun u : ℝ ↦ |deriv Φ u|) volume :=
    (SchwartzMap.derivCLM ℝ ℝ Φ).integrable.norm
  let f : ℕ → ℂ := fun m ↦ if 1 ≤ m then ψ m * (Φ ((m : ℝ) / Y) : ℂ) else 0
  have hf_sum : Summable f := by
    obtain ⟨M, _, hM⟩ := Φ.decay 2 0
    refine Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left (M * Y ^ 2)) fun m ↦ ?_
    dsimp only [f]; split_ifs with hm
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdec := hM ((m : ℝ) / Y)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (div_pos hm_pos hY), div_pow, div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos hY 2)] at hdec
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (ψ.norm_le_one m)
        (by rw [mul_one_div, le_div_iff₀' (pow_pos hm_pos 2)]; exact hdec)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_zero]; positivity
  have hpart_bd : ∀ K : ℕ, 1 ≤ K →
      ‖∑ m ∈ range (K + 1), f m‖ ≤ B * V + B * |Φ ((K : ℝ) / Y)| := fun K hK ↦ by
    have hrange : ∑ m ∈ range (K + 1), f m = ∑ m ∈ Icc 1 K, ψ m * (Φ ((m : ℝ) / Y) : ℂ) := by
      have hIcc : range (K + 1) = insert 0 (Icc 1 K) := by
        ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hIcc, sum_insert (by simp), show f 0 = 0 by simp [f], zero_add]
      exact sum_congr rfl fun m hm ↦ by simp [f, (mem_Icc.mp hm).1]
    rw [hrange, sum_Icc_mul_eq_sum_Ico_by_parts_complex _ _ hK]
    have hdiff : ∀ m ∈ Ico 1 K,
        |Φ ((m : ℝ) / Y) - Φ (((m + 1 : ℕ) : ℝ) / Y)| ≤
          ∫ u in ((m : ℝ) / Y)..(((m + 1 : ℕ) : ℝ) / Y), |deriv Φ u| := fun m _ ↦ by
      have hab : (m : ℝ) / Y ≤ ((m + 1 : ℕ) : ℝ) / Y :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hY.le
      have hftc : ∫ u in ((m : ℝ) / Y)..(((m + 1 : ℕ) : ℝ) / Y), deriv Φ u =
          Φ (((m + 1 : ℕ) : ℝ) / Y) - Φ ((m : ℝ) / Y) :=
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ Φ.differentiableAt)
          (SchwartzMap.derivCLM ℝ ℝ Φ).integrable.intervalIntegrable
      rw [abs_sub_comm, ← hftc, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have hadj : (∑ m ∈ Ico 1 K,
        ∫ u in ((m : ℝ) / Y)..(((m + 1 : ℕ) : ℝ) / Y), |deriv Φ u|) ≤ V := by
      rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hK
        (fun m _ ↦ hdΦ_int.intervalIntegrable)]
      have h1K : ((1 : ℕ) : ℝ) / Y ≤ (K : ℝ) / Y :=
        div_le_div_of_nonneg_right (by exact_mod_cast hK) hY.le
      rw [intervalIntegral.integral_of_le h1K]
      exact setIntegral_le_integral hdΦ_int (.of_forall fun _ ↦ abs_nonneg _)
    have hsum_le : (∑ m ∈ Ico 1 K, ‖(∑ k ∈ Icc 1 m, ψ k) *
        ((Φ ((m : ℝ) / Y) : ℂ) - (Φ (((m + 1 : ℕ) : ℝ) / Y) : ℂ))‖) ≤ B * V := by
      calc
        _ ≤ ∑ m ∈ Ico 1 K, B * (∫ u in ((m : ℝ) / Y)..(((m + 1 : ℕ) : ℝ) / Y), |deriv Φ u|) := by
            refine sum_le_sum fun m hm ↦ ?_
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (norm_sum_Icc_imprimitive_le hN hψ m) (hdiff m hm)
              (abs_nonneg _) hB0
        _ = B * ∑ m ∈ Ico 1 K, ∫ u in ((m : ℝ) / Y)..(((m + 1 : ℕ) : ℝ) / Y), |deriv Φ u| := by
            rw [← mul_sum]
        _ ≤ B * V := mul_le_mul_of_nonneg_left hadj hB0
    have hlast_le : ‖(∑ k ∈ Icc 1 K, ψ k) * (Φ ((K : ℝ) / Y) : ℂ)‖ ≤ B * |Φ ((K : ℝ) / Y)| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_sum_Icc_imprimitive_le hN hψ K) (abs_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans hsum_le) hlast_le)
  have htend_lhs : Tendsto (fun K : ℕ ↦ ‖∑ m ∈ range (K + 1), f m‖) atTop (𝓝 ‖∑' m : ℕ, f m‖) :=
    (hf_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
  have htend_Φ : Tendsto (fun K : ℕ ↦ |Φ ((K : ℝ) / Y)|) atTop (𝓝 0) := by
    obtain ⟨M, _, hM⟩ := Φ.decay 1 0
    refine squeeze_zero' (g := fun K : ℕ ↦ M * Y * (K : ℝ)⁻¹)
      (eventually_ge_atTop 1 |>.mono fun _ _ ↦ abs_nonneg _)
      (eventually_ge_atTop 1 |>.mono fun K hK ↦ ?_) ?_
    · have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hdec := hM ((K : ℝ) / Y)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs, pow_one,
        abs_of_pos (div_pos hK_pos hY), div_mul_eq_mul_div, div_le_iff₀ hY] at hdec
      rw [← div_eq_mul_inv, le_div_iff₀' hK_pos]; exact hdec
    · have h0 : Tendsto (fun K : ℕ ↦ M * Y * (K : ℝ)⁻¹) atTop (𝓝 (M * Y * 0)) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (M * Y)
      simpa only [mul_zero] using h0
  have htend_rhs : Tendsto (fun K : ℕ ↦ B * V + B * |Φ ((K : ℝ) / Y)|) atTop (𝓝 (B * V)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (htend_Φ.const_mul B)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (eventually_ge_atTop 1 |>.mono hpart_bd)


end Asymptotic

end PaperLib.DirichletCharacter
