module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Complex Radix Expansions in Base $-n + i$

Theory of canonical number systems in the Gaussian integers $\mathbb{Z}[i]$
with base $b = -n + i$ ($n \ge 1$) and full digit alphabet $\Lambda_b = \{0, 1, \ldots, n^2\}$:

1. **Radix base and digit set**: `GaussianInt.radixBase n = ⟨-n, 1⟩` with $|b|^2 = n^2 + 1$,
   `Complex.radixDigitSet n = Finset.Icc 0 (n ^ 2)`, and norm estimates.
2. **Kátai–Szabó Gaussian integer division**: explicit Euclidean-type digit extraction
   `GaussianInt.radixDigit` and quotient `GaussianInt.radixQuot` satisfying
   $b \cdot q + d = w$, norm descent outside $|w|^2 < (n + 2)^2$, finite termination of every
   $w \in \mathbb{Z}[i]$ (`GaussianInt.exists_radix_expansion`), and uniqueness of finite
   $\Lambda_b$-expansions (`GaussianInt.radixDigit_and_radixQuot_of_eq`).
3. **Two-sided complex expansions (Kátai–Szabó, 1975, Theorem 2)**: `Complex.IsRadixExp`,
   truncated integer part `Complex.radixIntPart`, fractional tail `Complex.radixTailSum`,
   evaluation `Complex.radixEval`, geometric norm bounds, and universal existence
   `Complex.exists_radixEval_eq` for all $z \in \mathbb{C}$ and $n \ge 1$.

## Main declarations

- `GaussianInt.radixBase`, `Complex.radixDigitSet`, `GaussianInt.radixDigit`,
  `GaussianInt.radixQuot`, `GaussianInt.exists_radix_expansion`,
  `GaussianInt.radixDigit_and_radixQuot_of_eq`.
- `Complex.IsRadixExp`, `Complex.radixIntPart`, `Complex.radixTailSum`, `Complex.radixEval`,
  `Complex.summable_radixTailTerm`, `Complex.norm_radixTailSum_le`,
  `Complex.radixEval_eq_zpow_mul`, `Complex.exists_radixEval_eq`.
-/

public section

open Filter Topology

namespace Complex

/-- The canonical full digit set $\Lambda_b = \{0, 1, \ldots, n^2\}$ for base $b = -n + i$. -/
def radixDigitSet (n : ℕ) : Finset ℕ := Finset.Icc 0 (n ^ 2)

/-- Definitional formula for `Complex.radixDigitSet`. -/
theorem radixDigitSet_def (n : ℕ) :
    radixDigitSet n = Finset.Icc 0 (n ^ 2) := by
  unfold radixDigitSet
  rfl

/-- Membership characterization for `Complex.radixDigitSet`. -/
@[simp, grind =]
theorem mem_radixDigitSet {n d : ℕ} : d ∈ radixDigitSet n ↔ d ≤ n ^ 2 := by
  unfold radixDigitSet
  simp [Finset.mem_Icc]

/-- Cardinality of `Complex.radixDigitSet n` equals $n^2 + 1$. -/
@[simp, grind =]
theorem card_radixDigitSet (n : ℕ) : (radixDigitSet n).card = n ^ 2 + 1 := by
  unfold radixDigitSet
  simp [Nat.card_Icc]

/-- Zero always belongs to `Complex.radixDigitSet n`. -/
theorem zero_mem_radixDigitSet (n : ℕ) : 0 ∈ radixDigitSet n := by
  simp

end Complex

namespace GaussianInt

/-- The Gaussian integer radix base $b = -n + i$. -/
def radixBase (n : ℕ) : GaussianInt := ⟨-(n : ℤ), 1⟩

/-- Definitional formula for `GaussianInt.radixBase`. -/
theorem radixBase_def (n : ℕ) : radixBase n = ⟨-(n : ℤ), 1⟩ := by
  unfold radixBase
  rfl

/-- Real part of `GaussianInt.radixBase n`. -/
@[simp, grind =]
theorem radixBase_re (n : ℕ) : (radixBase n).re = -(n : ℤ) := by
  rw [radixBase_def]

/-- Imaginary part of `GaussianInt.radixBase n`. -/
@[simp, grind =]
theorem radixBase_im (n : ℕ) : (radixBase n).im = 1 := by
  rw [radixBase_def]

/-- Complex embedding of `GaussianInt.radixBase n` as $-(n : \mathbb{C}) + i$. -/
@[simp]
theorem toComplex_radixBase (n : ℕ) :
    ((radixBase n : GaussianInt) : ℂ) = -(n : ℂ) + Complex.I := by
  rw [radixBase_def, GaussianInt.toComplex_def']
  simp

/-- Squared norm $(b_n).\mathrm{norm} = n^2 + 1$. -/
@[simp, grind =]
theorem radixBase_norm (n : ℕ) : (radixBase n).norm = (n : ℤ) ^ 2 + 1 := by
  rw [radixBase_def, Zsqrtd.norm_def]
  ring

/-- Complex norm squared of `radixBase n` equals $n^2 + 1$. -/
theorem norm_radixBase_sq (n : ℕ) :
    ‖((radixBase n : GaussianInt) : ℂ)‖ ^ 2 = (n : ℝ) ^ 2 + 1 := by
  rw [← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, radixBase_norm]
  push_cast
  ring

/-- Complex norm of `radixBase n` equals $\sqrt{n^2 + 1}$. -/
theorem norm_radixBase_eq_sqrt (n : ℕ) :
    ‖((radixBase n : GaussianInt) : ℂ)‖ = Real.sqrt ((n : ℝ) ^ 2 + 1) := by
  rw [← Real.sqrt_sq (_root_.norm_nonneg _), norm_radixBase_sq]

/-- For every $n \ge 1$, the complex norm of `radixBase n` satisfies $1 < \|b_n\|$. -/
theorem one_lt_norm_radixBase {n : ℕ} (hn : 1 ≤ n) :
    1 < ‖((radixBase n : GaussianInt) : ℂ)‖ := by
  have hsq : (1 : ℝ) ^ 2 < ‖((radixBase n : GaussianInt) : ℂ)‖ ^ 2 := by
    rw [norm_radixBase_sq]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  nlinarith [_root_.norm_nonneg ((radixBase n : GaussianInt) : ℂ)]

/-- `GaussianInt.radixBase n` is always nonzero in $\mathbb{Z}[i]$. -/
@[simp]
theorem radixBase_ne_zero (n : ℕ) : radixBase n ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.im h
  simp at this

/-- Its complex embedding is always nonzero in $\mathbb{C}$. -/
theorem toComplex_radixBase_ne_zero (n : ℕ) :
    ((radixBase n : GaussianInt) : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

/-- Upper bound $\|b_n\| < n + 1$ for $n \ge 1$. -/
theorem norm_radixBase_lt {n : ℕ} (hn : 1 ≤ n) :
    ‖((radixBase n : GaussianInt) : ℂ)‖ < (n : ℝ) + 1 := by
  have hsq : ‖((radixBase n : GaussianInt) : ℂ)‖ ^ 2 < ((n : ℝ) + 1) ^ 2 := by
    rw [norm_radixBase_sq]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  nlinarith [_root_.norm_nonneg ((radixBase n : GaussianInt) : ℂ)]

/-! ### Kátai–Szabó Integer Division and Finite Gaussian Expansion -/

/-- The canonical base-$(-n+i)$ remainder digit of $w \in \mathbb{Z}[i]$ in $\{0, \dots, n^2\}$. -/
def radixDigit (n : ℕ) (w : GaussianInt) : ℕ :=
  ((w.re + (n : ℤ) * w.im) % ((n : ℤ) ^ 2 + 1)).toNat

/-- The canonical base-$(-n+i)$ quotient of $w \in \mathbb{Z}[i]$ satisfying
$b_n \cdot \mathrm{radixQuot}\,n\,w + \mathrm{radixDigit}\,n\,w = w$. -/
def radixQuot (n : ℕ) (w : GaussianInt) : GaussianInt :=
  let q : ℤ := (w.re + (n : ℤ) * w.im) / ((n : ℤ) ^ 2 + 1)
  ⟨w.im + (n : ℤ) * (-q), -q⟩

/-- Definitional formula for `GaussianInt.radixDigit`. -/
theorem radixDigit_def (n : ℕ) (w : GaussianInt) :
    radixDigit n w = ((w.re + (n : ℤ) * w.im) % ((n : ℤ) ^ 2 + 1)).toNat := by
  unfold radixDigit
  rfl

/-- Definitional formula for `GaussianInt.radixQuot`. -/
theorem radixQuot_def (n : ℕ) (w : GaussianInt) :
    radixQuot n w =
      ⟨w.im + (n : ℤ) * (-((w.re + (n : ℤ) * w.im) / ((n : ℤ) ^ 2 + 1))),
        -((w.re + (n : ℤ) * w.im) / ((n : ℤ) ^ 2 + 1))⟩ := by
  unfold radixQuot
  rfl

/-- `GaussianInt.radixDigit n w` always lies in `Complex.radixDigitSet n`. -/
theorem radixDigit_mem_radixDigitSet (n : ℕ) (w : GaussianInt) :
    radixDigit n w ∈ Complex.radixDigitSet n := by
  rw [Complex.mem_radixDigitSet, radixDigit_def]
  have hm : (0 : ℤ) < (n : ℤ) ^ 2 + 1 := by positivity
  have hmod_nonneg : 0 ≤ (w.re + (n : ℤ) * w.im) % ((n : ℤ) ^ 2 + 1) :=
    Int.emod_nonneg _ hm.ne'
  have hmod_lt : (w.re + (n : ℤ) * w.im) % ((n : ℤ) ^ 2 + 1) < (n : ℤ) ^ 2 + 1 :=
    Int.emod_lt_of_pos _ hm
  zify [Int.toNat_of_nonneg hmod_nonneg]
  linarith

/-- Euclidean-type division identity
$b_n \cdot \mathrm{radixQuot}\,n\,w + \mathrm{radixDigit}\,n\,w = w$ in $\mathbb{Z}[i]$. -/
theorem radixBase_mul_radixQuot_add_radixDigit (n : ℕ) (w : GaussianInt) :
    radixBase n * radixQuot n w + (radixDigit n w : GaussianInt) = w := by
  have hm : (0 : ℤ) < (n : ℤ) ^ 2 + 1 := by positivity
  have hmod_nonneg : 0 ≤ (w.re + (n : ℤ) * w.im) % ((n : ℤ) ^ 2 + 1) :=
    Int.emod_nonneg _ hm.ne'
  have hdiv : ((n : ℤ) ^ 2 + 1) * ((w.re + (n : ℤ) * w.im) / ((n : ℤ) ^ 2 + 1)) +
      (w.re + (n : ℤ) * w.im) % ((n : ℤ) ^ 2 + 1) = w.re + (n : ℤ) * w.im :=
    Int.mul_ediv_add_emod _ _
  ext
  · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, radixBase_re, radixBase_im, radixQuot_def,
      radixDigit_def, Zsqrtd.natCast_val]
    rw [Int.toNat_of_nonneg hmod_nonneg]
    linarith
  · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, radixBase_re, radixBase_im, radixQuot_def,
      Zsqrtd.natCast_val]
    ring

/-- The base-$(-n+i)$ quotient of `0` is `0`. -/
@[simp]
theorem radixQuot_zero (n : ℕ) : radixQuot n 0 = 0 := by
  rw [radixQuot_def]
  ext <;> simp

/-- The base-$(-n+i)$ remainder digit of `0` is `0`. -/
@[simp]
theorem radixDigit_zero (n : ℕ) : radixDigit n 0 = 0 := by
  rw [radixDigit_def]
  simp

/-- Uniqueness of the remainder digit and quotient whenever $w = b_n u + d$ with
$d \in \Lambda_b$. -/
theorem radixDigit_and_radixQuot_of_eq {n : ℕ} {w u : GaussianInt} {d : ℕ}
    (hd : d ∈ Complex.radixDigitSet n) (hw : w = radixBase n * u + (d : GaussianInt)) :
    d = radixDigit n w ∧ u = radixQuot n w := by
  have hre := congrArg Zsqrtd.re hw
  have him := congrArg Zsqrtd.im hw
  simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, radixBase_re,
    radixBase_im, Zsqrtd.natCast_val] at hre him
  have hm : (0 : ℤ) < (n : ℤ) ^ 2 + 1 := by positivity
  have hs : w.re + (n : ℤ) * w.im = ((n : ℤ) ^ 2 + 1) * (-u.im) + (d : ℤ) := by
    rw [hre, him]
    ring
  have hd_le : (d : ℤ) ≤ (n : ℤ) ^ 2 := by
    exact_mod_cast Complex.mem_radixDigitSet.mp hd
  have hpair : (w.re + (n : ℤ) * w.im) / ((n : ℤ) ^ 2 + 1) = -u.im ∧
      (w.re + (n : ℤ) * w.im) % ((n : ℤ) ^ 2 + 1) = (d : ℤ) :=
    (Int.ediv_emod_unique hm).mpr ⟨by linarith, Int.natCast_nonneg d, by linarith⟩
  constructor
  · rw [radixDigit_def, hpair.2, Int.toNat_natCast]
  · rw [radixQuot_def, hpair.1]
    ext <;> simp; linarith

private lemma radixQuot_norm_lt {n : ℕ} (hn : 1 ≤ n) {w : GaussianInt}
    (hw : ((n : ℤ) + 2) ^ 2 ≤ w.norm) :
    (radixQuot n w).norm < w.norm := by
  have hid := radixBase_mul_radixQuot_add_radixDigit n w
  have hsub : radixBase n * radixQuot n w = w - (radixDigit n w : GaussianInt) := by
    calc
      radixBase n * radixQuot n w =
          (radixBase n * radixQuot n w + (radixDigit n w : GaussianInt)) -
            (radixDigit n w : GaussianInt) := by ring
      _ = w - (radixDigit n w : GaussianInt) := by rw [hid]
  have hnorm_eq : ((n : ℤ) ^ 2 + 1) * (radixQuot n w).norm =
      (w - (radixDigit n w : GaussianInt)).norm := by
    calc
      ((n : ℤ) ^ 2 + 1) * (radixQuot n w).norm =
          (radixBase n).norm * (radixQuot n w).norm := by rw [radixBase_norm]
      _ = (radixBase n * radixQuot n w).norm := (Zsqrtd.norm_mul _ _).symm
      _ = (w - (radixDigit n w : GaussianInt)).norm := by rw [hsub]
  have hd_nonneg : (0 : ℤ) ≤ radixDigit n w := Int.natCast_nonneg _
  have hd_le : (radixDigit n w : ℤ) ≤ (n : ℤ) ^ 2 := by
    exact_mod_cast Complex.mem_radixDigitSet.mp (radixDigit_mem_radixDigitSet n w)
  have hw_def : w.norm = w.re ^ 2 + w.im ^ 2 := by
    rw [Zsqrtd.norm_def]; ring
  have hdiff_def : (w - (radixDigit n w : GaussianInt)).norm =
      w.norm - 2 * (radixDigit n w : ℤ) * w.re + (radixDigit n w : ℤ) ^ 2 := by
    rw [Zsqrtd.norm_def, hw_def]
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.natCast_val]
    ring
  have hre_le : w.re ^ 2 ≤ w.norm := by
    rw [hw_def]; nlinarith [sq_nonneg w.im]
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  set k : ℤ := w.norm - ((n : ℤ) + 2) ^ 2
  have hk : 0 ≤ k := sub_nonneg.mpr hw
  have hgap : 4 * w.re ^ 2 < (w.norm - (n : ℤ) ^ 2) ^ 2 := by
    have hw_eq : w.norm = ((n : ℤ) + 2) ^ 2 + k := by ring
    rw [hw_eq]
    nlinarith
  have hwn_pos : 0 ≤ w.norm - (n : ℤ) ^ 2 := by nlinarith
  have h2re_lt : 2 * |w.re| < w.norm - (n : ℤ) ^ 2 := by
    by_contra hle
    push Not at hle
    have hsq := mul_self_le_mul_self hwn_pos hle
    have : (2 * |w.re|) ^ 2 = 4 * w.re ^ 2 := by
      rw [mul_pow, sq_abs]; norm_num
    nlinarith
  have hterm : (radixDigit n w : ℤ) ^ 2 - 2 * (radixDigit n w : ℤ) * w.re <
      (n : ℤ) ^ 2 * w.norm := by
    have h1 : -((radixDigit n w : ℤ) * w.re) ≤ (radixDigit n w : ℤ) * |w.re| := by
      nlinarith [neg_le_abs w.re]
    have h2 : 2 * (radixDigit n w : ℤ) * |w.re| ≤ (n : ℤ) ^ 2 * (2 * |w.re|) := by
      nlinarith [abs_nonneg w.re]
    have h3 : (radixDigit n w : ℤ) ^ 2 ≤ ((n : ℤ) ^ 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (n : ℤ)]
  have hprod : ((n : ℤ) ^ 2 + 1) * (radixQuot n w).norm < ((n : ℤ) ^ 2 + 1) * w.norm := by
    rw [hnorm_eq, hdiff_def]
    nlinarith
  nlinarith

private lemma radixQuot_small_ge_three {n : ℕ} (hn : 3 ≤ n) {w : GaussianInt}
    (hw : w.norm < ((n : ℤ) + 2) ^ 2) :
    (radixQuot n)^[4] w = 0 := by
  have hw_def : w.norm = w.re ^ 2 + w.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hx_bound : |w.re| ≤ (n : ℤ) + 1 := by
    by_contra hlt
    push Not at hlt
    have hsq : ((n : ℤ) + 2) ^ 2 ≤ w.re ^ 2 := by
      have : ((n : ℤ) + 2) ≤ |w.re| := by omega
      nlinarith [sq_abs w.re]
    nlinarith [sq_nonneg w.im]
  have hy_bound : |w.im| ≤ (n : ℤ) + 1 := by
    by_contra hlt
    push Not at hlt
    have hsq : ((n : ℤ) + 2) ^ 2 ≤ w.im ^ 2 := by
      have : ((n : ℤ) + 2) ≤ |w.im| := by omega
      nlinarith [sq_abs w.im]
    nlinarith [sq_nonneg w.re]
  have hn3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  set m : ℤ := (n : ℤ) ^ 2 + 1
  have hm_pos : 0 < m := by positivity
  set s := w.re + (n : ℤ) * w.im
  set q := s / m
  have hx_le : w.re ≤ (n : ℤ) + 1 := by linarith [le_abs_self w.re]
  have hx_ge : -((n : ℤ) + 1) ≤ w.re := by linarith [neg_le_abs w.re]
  have hy_le : w.im ≤ (n : ℤ) + 1 := by linarith [le_abs_self w.im]
  have hy_ge : -((n : ℤ) + 1) ≤ w.im := by linarith [neg_le_abs w.im]
  have hq_lo : -2 ≤ q := by
    rw [Int.le_ediv_iff_mul_le hm_pos]
    nlinarith
  have hq_hi : q ≤ 1 := by
    rw [← Int.lt_add_one_iff]
    exact Int.ediv_lt_of_lt_mul hm_pos (by nlinarith)
  have hdiv_ge : q * m ≤ s := Int.ediv_mul_le _ hm_pos.ne'
  have hdiv_lt : s < (q + 1) * m := by
    have hmul := Int.mul_ediv_add_emod s m
    have hlt := Int.emod_lt_of_pos s hm_pos
    nlinarith
  have step_small : ∀ x y : ℤ, 0 ≤ x + (n : ℤ) * y → x + (n : ℤ) * y < m →
      radixQuot n ⟨x, y⟩ = ⟨y, 0⟩ := fun x y h0 hm1 ↦ by
    rw [radixQuot_def]
    have hq0 : (x + (n : ℤ) * y) / m = 0 := Int.ediv_eq_zero_of_lt h0 hm1
    simp only [m] at hq0
    ext <;> simp [hq0]
  have step_neg1 : ∀ x y : ℤ, -m ≤ x + (n : ℤ) * y → x + (n : ℤ) * y < 0 →
      radixQuot n ⟨x, y⟩ = ⟨y + n, 1⟩ := fun x y hlo hhi ↦ by
    rw [radixQuot_def]
    have hpair : (x + (n : ℤ) * y) / m = -1 ∧
        (x + (n : ℤ) * y) % m = x + (n : ℤ) * y + m :=
      (Int.ediv_emod_unique hm_pos).mpr ⟨by ring, by linarith, by linarith⟩
    have hq1 := hpair.1
    simp only [m] at hq1
    ext <;> simp [hq1]
  have h_one_zero : radixQuot n ⟨1, 0⟩ = 0 := by
    rw [step_small 1 0 (by omega) (by nlinarith)]
    rfl
  have h_two_zero : radixQuot n ⟨2, 0⟩ = 0 := by
    rw [step_small 2 0 (by omega) (by nlinarith)]
    rfl
  have h_n_one : radixQuot n ⟨(n : ℤ), 1⟩ = ⟨1, 0⟩ :=
    step_small (n : ℤ) 1 (by nlinarith) (by nlinarith)
  have h_nm1_one : radixQuot n ⟨(n : ℤ) - 1, 1⟩ = ⟨1, 0⟩ :=
    step_small ((n : ℤ) - 1) 1 (by nlinarith) (by nlinarith)
  have h_neg1_zero : radixQuot n ⟨-1, 0⟩ = ⟨(n : ℤ), 1⟩ := by
    simpa using step_neg1 (-1) 0 (by nlinarith) (by omega)
  have hw1 : radixQuot n w = ⟨w.im + (n : ℤ) * (-q), -q⟩ := by
    rw [radixQuot_def]
  have hq_cases : q = -2 ∨ q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases hq_cases with hq | hq | hq | hq
  · have hy_n : w.im = -(n : ℤ) ∨ w.im = -((n : ℤ) + 1) := by
      have hny : (n : ℤ) * w.im < (n : ℤ) * (-(n : ℤ) + 1) := by nlinarith
      have : w.im < -(n : ℤ) + 1 := by
        by_contra hge
        push Not at hge
        have : (n : ℤ) * (-(n : ℤ) + 1) ≤ (n : ℤ) * w.im :=
          mul_le_mul_of_nonneg_left hge (by omega)
        linarith
      omega
    rw [Function.iterate_succ_apply, hw1, hq]
    rcases hy_n with hy0 | hy0
    · rw [hy0]
      have hs1 : radixQuot n ⟨-(n : ℤ) + (n : ℤ) * (- -2), - -2⟩ = ⟨2, 0⟩ :=
        step_small _ 2 (by nlinarith) (by nlinarith)
      rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, h_two_zero,
        Function.iterate_fixed (radixQuot_zero n)]
    · rw [hy0]
      have hs1 : radixQuot n ⟨-((n : ℤ) + 1) + (n : ℤ) * (- -2), - -2⟩ = ⟨2, 0⟩ :=
        step_small _ 2 (by nlinarith) (by nlinarith)
      rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, h_two_zero,
        Function.iterate_fixed (radixQuot_zero n)]
  · have hy_le1 : w.im ≤ 1 := by
      have : (n : ℤ) * w.im < (n : ℤ) * 2 := by nlinarith
      by_contra hgt
      push Not at hgt
      have : (n : ℤ) * 2 ≤ (n : ℤ) * w.im := mul_le_mul_of_nonneg_left hgt (by omega)
      linarith
    rw [Function.iterate_succ_apply, hw1, hq]
    have hs1 : radixQuot n ⟨w.im + (n : ℤ) * (- -1), - -1⟩ = ⟨1, 0⟩ :=
      step_small _ 1 (by nlinarith) (by nlinarith)
    rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, h_one_zero,
      Function.iterate_fixed (radixQuot_zero n)]
  · have hy_ge_neg1 : -1 ≤ w.im := by
      have : -((n : ℤ) * 2) < (n : ℤ) * w.im := by nlinarith
      by_contra hlt
      push Not at hlt
      have : (n : ℤ) * w.im ≤ (n : ℤ) * (-2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    rw [Function.iterate_succ_apply, hw1, hq]
    rcases eq_or_lt_of_le hy_ge_neg1 with hy_eq | hy_pos
    · rw [← hy_eq]
      simp only [neg_zero, mul_zero, add_zero]
      rw [Function.iterate_succ_apply, h_neg1_zero, Function.iterate_succ_apply, h_n_one,
        Function.iterate_succ_apply, h_one_zero, Function.iterate_zero_apply]
    · have hs1 : radixQuot n ⟨w.im + (n : ℤ) * (-0), -0⟩ = 0 := by
        have h0 := step_small (w.im + (n : ℤ) * (-0)) (-0) (by nlinarith) (by nlinarith)
        rw [h0]
        ext <;> simp
      rw [Function.iterate_succ_apply, hs1, Function.iterate_fixed (radixQuot_zero n)]
  · have hy_ge_n1 : (n : ℤ) - 1 ≤ w.im := by
      have : (n : ℤ) * ((n : ℤ) - 2) < (n : ℤ) * w.im := by nlinarith
      by_contra hlt
      push Not at hlt
      have : (n : ℤ) * w.im ≤ (n : ℤ) * ((n : ℤ) - 2) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    rw [Function.iterate_succ_apply, hw1, hq]
    have hs1 : radixQuot n ⟨w.im + (n : ℤ) * (-1), -1⟩ = ⟨(n : ℤ) - 1, 1⟩ := by
      have h1 := step_neg1 (w.im + (n : ℤ) * (-1)) (-1) (by nlinarith) (by nlinarith)
      rw [h1]
      ext <;> simp; ring
    rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, h_nm1_one,
      Function.iterate_succ_apply, h_one_zero, Function.iterate_zero_apply]

private lemma radixQuot_small_one {w : GaussianInt} (hw : w.norm < ((1 : ℤ) + 2) ^ 2) :
    (radixQuot 1)^[10] w = 0 := by
  have hw_def : w.norm = w.re ^ 2 + w.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hx : w.re ∈ Finset.Icc (-2 : ℤ) 2 := Finset.mem_Icc.mpr ⟨by
    nlinarith [sq_nonneg w.im], by nlinarith [sq_nonneg w.im]⟩
  have hy : w.im ∈ Finset.Icc (-2 : ℤ) 2 := Finset.mem_Icc.mpr ⟨by
    nlinarith [sq_nonneg w.re], by nlinarith [sq_nonneg w.re]⟩
  have hdec : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2,
      (radixQuot 1)^[10] ⟨x, y⟩ = 0 := by decide
  simpa using hdec w.re hx w.im hy

private lemma radixQuot_small_two {w : GaussianInt} (hw : w.norm < ((2 : ℤ) + 2) ^ 2) :
    (radixQuot 2)^[10] w = 0 := by
  have hw_def : w.norm = w.re ^ 2 + w.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hx : w.re ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by
    nlinarith [sq_nonneg w.im], by nlinarith [sq_nonneg w.im]⟩
  have hy : w.im ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨by
    nlinarith [sq_nonneg w.re], by nlinarith [sq_nonneg w.re]⟩
  have hdec : ∀ x ∈ Finset.Icc (-3 : ℤ) 3, ∀ y ∈ Finset.Icc (-3 : ℤ) 3,
      (radixQuot 2)^[10] ⟨x, y⟩ = 0 := by decide
  simpa using hdec w.re hx w.im hy

private lemma exists_iterate_radixQuot_eq_zero {n : ℕ} (hn : 1 ≤ n) (w : GaussianInt) :
    ∃ s : ℕ, (radixQuot n)^[s] w = 0 := by
  induction hN : w.norm.toNat using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    rcases lt_or_ge w.norm (((n : ℤ) + 2) ^ 2) with hlt | hge
    · by_cases hn1 : n = 1
      · subst hn1; exact ⟨10, radixQuot_small_one hlt⟩
      · by_cases hn2 : n = 2
        · subst hn2; exact ⟨10, radixQuot_small_two hlt⟩
        · exact ⟨4, radixQuot_small_ge_three (by omega) hlt⟩
    · have hnorm_lt := radixQuot_norm_lt hn hge
      have hnn := GaussianInt.norm_nonneg (radixQuot n w)
      have hlt_nat : (radixQuot n w).norm.toNat < k := by
        rw [← hN]; exact (Int.toNat_lt_toNat (by linarith)).mpr hnorm_lt
      obtain ⟨s, hs⟩ := ih _ hlt_nat (radixQuot n w) rfl
      exact ⟨s + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma iterate_radixQuot_ten_eq_zero_of_norm_lt {n : ℕ} (hn : 1 ≤ n) {w : GaussianInt}
    (hw : w.norm < ((n : ℤ) + 2) ^ 2) :
    (radixQuot n)^[10] w = 0 := by
  by_cases hn1 : n = 1
  · subst hn1; exact radixQuot_small_one hw
  · by_cases hn2 : n = 2
    · subst hn2; exact radixQuot_small_two hw
    · have h4 := radixQuot_small_ge_three (by omega) hw
      have hten : (10 : ℕ) = 6 + 4 := rfl
      rw [hten, Function.iterate_add_apply, h4, Function.iterate_fixed (radixQuot_zero n)]

/-- **Kátai–Szabó finite base-$(-n+i)$ expansion in $\mathbb{Z}[i]$** ($n \ge 1$): every Gaussian
integer $w \in \mathbb{Z}[i]$ admits a finite expansion $\sum_{j=0}^{k-1} d_j b^j$ with digits
$d_j \in \Lambda_b$. -/
theorem exists_radix_expansion {n : ℕ} (hn : 1 ≤ n) (w : GaussianInt) :
    ∃ (k : ℕ) (d : ℕ → ℕ),
      (∀ j, d j ∈ Complex.radixDigitSet n) ∧ (∀ j ≥ k, d j = 0) ∧
      (w : ℂ) = ∑ j ∈ Finset.range k, (d j : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ j := by
  obtain ⟨s, hs⟩ := exists_iterate_radixQuot_eq_zero hn w
  let d : ℕ → ℕ := fun j ↦ radixDigit n ((radixQuot n)^[j] w)
  have hd_mem : ∀ j, d j ∈ Complex.radixDigitSet n := fun j ↦
    radixDigit_mem_radixDigitSet n _
  have hd_vanish : ∀ j ≥ s, d j = 0 := fun j hj ↦ by
    have hq : (radixQuot n)^[j] w = 0 := by
      have : j = (j - s) + s := (Nat.sub_add_cancel hj).symm
      rw [this, Function.iterate_add_apply, hs, Function.iterate_fixed (radixQuot_zero n)]
    simp [d, hq]
  have hsum : ∀ m : ℕ, ∀ u : GaussianInt,
      u = (radixBase n) ^ m * ((radixQuot n)^[m] u) +
        ∑ j ∈ Finset.range m, (radixDigit n ((radixQuot n)^[j] u) : GaussianInt) *
          (radixBase n) ^ j := fun m u ↦ by
    induction m generalizing u with
    | zero => simp
    | succ m ih =>
      have h1 := radixBase_mul_radixQuot_add_radixDigit n u
      have ih1 := ih (radixQuot n u)
      calc
        u = radixBase n * radixQuot n u + (radixDigit n u : GaussianInt) := h1.symm
        _ = radixBase n * ((radixBase n) ^ m * ((radixQuot n)^[m] (radixQuot n u)) +
              ∑ j ∈ Finset.range m, (radixDigit n ((radixQuot n)^[j] (radixQuot n u)) :
                GaussianInt) * (radixBase n) ^ j) + (radixDigit n u : GaussianInt) := by
          rw [← ih1]
        _ = (radixBase n) ^ (m + 1) * ((radixQuot n)^[m + 1] u) +
              ∑ j ∈ Finset.range (m + 1), (radixDigit n ((radixQuot n)^[j] u) : GaussianInt) *
                (radixBase n) ^ j := by
          rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, add_assoc]
          simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, pow_zero, mul_one]
          have hlead : radixBase n * ((radixBase n) ^ m * (radixQuot n)^[m] (radixQuot n u)) =
              (radixBase n) ^ (m + 1) * (radixQuot n)^[m] (radixQuot n u) := by
            rw [pow_succ']
            ring
          have hsum_eq : ∑ j ∈ Finset.range m,
              radixBase n * ((radixDigit n ((radixQuot n)^[j] (radixQuot n u)) : GaussianInt) *
                (radixBase n) ^ j) =
              ∑ j ∈ Finset.range m, (radixDigit n ((radixQuot n)^[j] (radixQuot n u)) :
                GaussianInt) * (radixBase n) ^ (j + 1) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring
          rw [hlead, hsum_eq]
  refine ⟨s, d, hd_mem, hd_vanish, ?_⟩
  have hzs := hsum s w
  rw [hs, mul_zero, zero_add] at hzs
  have hcz := congrArg GaussianInt.toComplex hzs
  simpa [d, map_sum, map_mul, map_pow, map_natCast] using hcz

end GaussianInt

/-! ### Two-Sided Complex Radix Expansions and Kátai–Szabó Theorem 2 -/

namespace Complex

open GaussianInt

/-- A two-sided sequence $p : \mathbb{Z} \to \mathbb{N}$ is a valid base-$(-n+i)$ radix expansion
if every digit lies in $\Lambda_b = \{0, \dots, n^2\}$ and $p_k = 0$ for all sufficiently large
$k \in \mathbb{Z}$. -/
def IsRadixExp (n : ℕ) (p : ℤ → ℕ) : Prop :=
  (∀ k : ℤ, p k ∈ radixDigitSet n) ∧ ∃ ℓ : ℤ, ∀ k : ℤ, ℓ ≤ k → p k = 0

/-- Definitional equality for `Complex.IsRadixExp`. -/
theorem isRadixExp_def (n : ℕ) (p : ℤ → ℕ) :
    IsRadixExp n p =
      ((∀ k : ℤ, p k ∈ radixDigitSet n) ∧ ∃ ℓ : ℤ, ∀ k : ℤ, ℓ ≤ k → p k = 0) := by
  unfold IsRadixExp
  rfl

/-- Characterization of `Complex.IsRadixExp`. -/
theorem isRadixExp_iff {n : ℕ} {p : ℤ → ℕ} :
    IsRadixExp n p ↔
      (∀ k : ℤ, p k ∈ radixDigitSet n) ∧ ∃ ℓ : ℤ, ∀ k : ℤ, ℓ ≤ k → p k = 0 :=
  isRadixExp_def n p ▸ Iff.rfl

/-- The Gaussian integer part $p(k) = \sum_{j \ge 0} p_{k+j} b_n^j \in \mathbb{Z}[i]$ of a radix
expansion truncated at index $k \in \mathbb{Z}$. -/
noncomputable def radixIntPart (n : ℕ) (p : ℤ → ℕ) (k : ℤ) : GaussianInt := by
  classical
  exact if h : ∃ ℓ : ℤ, ∀ j : ℤ, ℓ ≤ j → p j = 0 then
    ∑ m ∈ Finset.range (Int.toNat (h.choose - k)),
      (p (k + (m : ℤ)) : GaussianInt) * (radixBase n) ^ m
  else 0

/-- Formula for `Complex.radixIntPart n p k` using any vanishing threshold $\ell \ge k$. -/
theorem radixIntPart_eq_sum_of_vanish {n : ℕ} {p : ℤ → ℕ} {k ℓ : ℤ}
    (hkℓ : k ≤ ℓ) (hℓ : ∀ j : ℤ, ℓ ≤ j → p j = 0) :
    radixIntPart n p k =
      ∑ m ∈ Finset.range (Int.toNat (ℓ - k)),
        (p (k + (m : ℤ)) : GaussianInt) * (radixBase n) ^ m := by
  classical
  have hex : ∃ ℓ₀ : ℤ, ∀ j : ℤ, ℓ₀ ≤ j → p j = 0 := ⟨ℓ, hℓ⟩
  simp only [radixIntPart, hex, ↓reduceDIte]
  let L := max ℓ hex.choose
  have h1 : ∑ m ∈ Finset.range (Int.toNat (hex.choose - k)),
      (p (k + (m : ℤ)) : GaussianInt) * (radixBase n) ^ m =
      ∑ m ∈ Finset.range (Int.toNat (L - k)),
        (p (k + (m : ℤ)) : GaussianInt) * (radixBase n) ^ m := by
    refine Finset.sum_subset (Finset.range_mono (Int.toNat_le_toNat (by omega))) ?_
    intro m hm hnot
    rw [Finset.mem_range] at hm hnot
    have hge : hex.choose ≤ k + (m : ℤ) := by omega
    simp [hex.choose_spec _ hge]
  have h2 : ∑ m ∈ Finset.range (Int.toNat (ℓ - k)),
      (p (k + (m : ℤ)) : GaussianInt) * (radixBase n) ^ m =
      ∑ m ∈ Finset.range (Int.toNat (L - k)),
        (p (k + (m : ℤ)) : GaussianInt) * (radixBase n) ^ m := by
    refine Finset.sum_subset (Finset.range_mono (Int.toNat_le_toNat (by omega))) ?_
    intro m hm hnot
    rw [Finset.mem_range] at hm hnot
    have hge : ℓ ≤ k + (m : ℤ) := by omega
    simp [hℓ _ hge]
  exact h1.trans h2.symm

/-- Recurrence $p(k) = b_n \cdot p(k + 1) + p_k$ for any valid radix expansion. -/
theorem radixIntPart_rec {n : ℕ} {p : ℤ → ℕ} (hp : IsRadixExp n p) (k : ℤ) :
    radixIntPart n p k = radixBase n * radixIntPart n p (k + 1) + (p k : GaussianInt) := by
  obtain ⟨_, ℓ₀, hℓ₀⟩ := hp
  let ℓ := max (k + 1) ℓ₀
  have hℓ : ∀ j : ℤ, ℓ ≤ j → p j = 0 := fun j hj ↦ hℓ₀ j (le_trans (le_max_right _ _) hj)
  rw [radixIntPart_eq_sum_of_vanish (show k ≤ ℓ by omega) hℓ,
    radixIntPart_eq_sum_of_vanish (show k + 1 ≤ ℓ by omega) hℓ]
  have htoNat : Int.toNat (ℓ - k) = Int.toNat (ℓ - (k + 1)) + 1 := by omega
  rw [htoNat, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, Int.ofNat_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show k + ((m + 1 : ℕ) : ℤ) = (k + 1) + (m : ℤ) by push_cast; ring, pow_succ']
  ring

/-- Vanishing of `radixIntPart n p k` above a vanishing threshold $\ell$. -/
theorem radixIntPart_eq_zero_of_le {n : ℕ} {p : ℤ → ℕ} {k ℓ : ℤ} (hk : ℓ ≤ k)
    (hℓ : ∀ j : ℤ, ℓ ≤ j → p j = 0) :
    radixIntPart n p k = 0 := by
  rw [radixIntPart_eq_sum_of_vanish (le_refl k) (fun j hj ↦ hℓ j (hk.trans hj)), sub_self]
  simp

private lemma radixIntPart_add_nat {n : ℕ} {p : ℤ → ℕ} (hp : IsRadixExp n p) (k : ℤ) (m : ℕ) :
    radixIntPart n p (k + m) = (radixQuot n)^[m] (radixIntPart n p k) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hrec := radixIntPart_rec hp k
    have hquot := (radixDigit_and_radixQuot_of_eq (hp.1 k) hrec).2
    rw [show k + ((m + 1 : ℕ) : ℤ) = (k + 1) + (m : ℤ) by push_cast; ring,
      ih (k + 1), hquot, ← Function.iterate_succ_apply]

private lemma vanish_of_radixIntPart_eq_zero {n : ℕ} {p : ℤ → ℕ} (hp : IsRadixExp n p)
    {M : ℤ} (hM : radixIntPart n p M = 0) : ∀ j : ℤ, M ≤ j → p j = 0 := by
  have hnat : ∀ m : ℕ, radixIntPart n p (M + m) = 0 ∧ p (M + m) = 0 := fun m ↦ by
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      have hrec := radixIntPart_rec hp M
      rw [hM] at hrec
      have hd := (radixDigit_and_radixQuot_of_eq (hp.1 M) hrec).1
      rw [radixDigit_zero] at hd
      exact ⟨hM, hd⟩
    | succ m ih =>
      have hrec0 := radixIntPart_rec hp (M + m)
      rw [ih.1] at hrec0
      have hq := (radixDigit_and_radixQuot_of_eq (hp.1 (M + m)) hrec0).2
      rw [radixQuot_zero] at hq
      have hM1 : radixIntPart n p (M + ((m + 1 : ℕ) : ℤ)) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hq
      have hrec1 := radixIntPart_rec hp (M + ((m + 1 : ℕ) : ℤ))
      rw [hM1] at hrec1
      have hd1 := (radixDigit_and_radixQuot_of_eq (hp.1 _) hrec1).1
      rw [radixDigit_zero] at hd1
      exact ⟨hM1, hd1⟩
  intro j hj
  have hjj : j = M + ((Int.toNat (j - M) : ℕ) : ℤ) := by omega
  rw [hjj]
  exact (hnat (Int.toNat (j - M))).2

/-- The fractional tail sum $\sum_{j=1}^{\infty} p_{k-j} b_n^{-j}$ relative to index $k$. -/
noncomputable def radixTailSum (n : ℕ) (p : ℤ → ℕ) (k : ℤ) : ℂ :=
  ∑' j : ℕ, (p (k - (j : ℤ) - 1) : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ (-(j : ℤ) - 1)

/-- Definitional equality for `Complex.radixTailSum`. -/
theorem radixTailSum_def (n : ℕ) (p : ℤ → ℕ) (k : ℤ) :
    radixTailSum n p k =
      ∑' j : ℕ, (p (k - (j : ℤ) - 1) : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ (-(j : ℤ) - 1) := by
  unfold radixTailSum
  rfl

/-- Complex value evaluated from a two-sided base-$(-n+i)$ radix expansion $p$:
$p(0) + \sum_{j=1}^\infty p_{-j} b_n^{-j}$. -/
noncomputable def radixEval (n : ℕ) (p : ℤ → ℕ) : ℂ :=
  (radixIntPart n p 0 : ℂ) + radixTailSum n p 0

/-- Definitional equality for `Complex.radixEval`. -/
theorem radixEval_def (n : ℕ) (p : ℤ → ℕ) :
    radixEval n p = (radixIntPart n p 0 : ℂ) + radixTailSum n p 0 := by
  unfold radixEval
  rfl

/-- Summability of the fractional radix series when digits are in $\Lambda_b$ and $n \ge 1$. -/
theorem summable_radixTailTerm {n : ℕ} (hn : 1 ≤ n) {d : ℕ → ℕ}
    (hd : ∀ j, d j ∈ radixDigitSet n) :
    Summable fun j : ℕ ↦ (d j : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ (-(j : ℤ) - 1) := by
  let r : ℝ := ‖((radixBase n : GaussianInt) : ℂ)‖⁻¹
  have hb1 : 1 < ‖((radixBase n : GaussianInt) : ℂ)‖ := one_lt_norm_radixBase hn
  have hr0 : 0 ≤ r := inv_nonneg.mpr (_root_.norm_nonneg _)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hb1
  have hsum_g : Summable fun j : ℕ ↦ (n : ℝ) ^ 2 * r ^ (j + 1) := by
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_left ((n : ℝ) ^ 2 * r)).congr fun j ↦ ?_
    rw [pow_succ']
    ring
  refine Summable.of_norm_bounded hsum_g fun j ↦ ?_
  have hd_le : (d j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast mem_radixDigitSet.mp (hd j)
  rw [norm_mul, Complex.norm_natCast, norm_zpow,
    show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow]
  exact mul_le_mul_of_nonneg_right hd_le (pow_nonneg hr0 _)

/-- Exact identity $\frac{n^2}{\|b_n\| - 1} = \|b_n\| + 1$ for $n \ge 1$. -/
theorem sq_div_norm_radixBase_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / (‖((radixBase n : GaussianInt) : ℂ)‖ - 1) =
      ‖((radixBase n : GaussianInt) : ℂ)‖ + 1 := by
  have hb1 : 1 < ‖((radixBase n : GaussianInt) : ℂ)‖ := one_lt_norm_radixBase hn
  have hne : ‖((radixBase n : GaussianInt) : ℂ)‖ - 1 ≠ 0 := by linarith
  have hsq : (‖((radixBase n : GaussianInt) : ℂ)‖ - 1) *
      (‖((radixBase n : GaussianInt) : ℂ)‖ + 1) = (n : ℝ) ^ 2 := by
    have := norm_radixBase_sq n
    linarith
  exact (div_eq_iff hne).mpr (by linarith)

/-- Uniform geometric norm bound $\|s\| \le \frac{n^2}{\|b_n\| - 1}$ for any radix tail sum with
digits in $\Lambda_b$. -/
theorem norm_radixTailSum_le {n : ℕ} (hn : 1 ≤ n) {d : ℕ → ℕ} (hd : ∀ j, d j ∈ radixDigitSet n) :
    ‖∑' j : ℕ, (d j : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ (-(j : ℤ) - 1)‖ ≤
      (n : ℝ) ^ 2 / (‖((radixBase n : GaussianInt) : ℂ)‖ - 1) := by
  let β : ℝ := ‖((radixBase n : GaussianInt) : ℂ)‖
  let r : ℝ := β⁻¹
  have hb1 : 1 < β := one_lt_norm_radixBase hn
  have hr0 : 0 ≤ r := inv_nonneg.mpr (_root_.norm_nonneg _)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hb1
  have hr_sub : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  have hβ0 : β ≠ 0 := by linarith
  have hgeom : ((n : ℝ) ^ 2 * r) * (1 - r)⁻¹ = (n : ℝ) ^ 2 / (β - 1) := by
    dsimp only [r]
    field_simp [hβ0, hr_sub]
  have hhas : HasSum (fun j : ℕ ↦ (n : ℝ) ^ 2 * r ^ (j + 1)) ((n : ℝ) ^ 2 / (β - 1)) := by
    rw [← hgeom]
    exact ((hasSum_geometric_of_lt_one hr0 hr1).mul_left ((n : ℝ) ^ 2 * r)).congr_fun fun j ↦ by
      rw [pow_succ']
      ring
  refine tsum_of_norm_bounded hhas fun j ↦ ?_
  have hd_le : (d j : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast mem_radixDigitSet.mp (hd j)
  rw [norm_mul, Complex.norm_natCast, norm_zpow,
    show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow]
  exact mul_le_mul_of_nonneg_right hd_le (pow_nonneg hr0 _)

/-- Decomposition $\mathrm{radixEval}\,n\,p = b_n^k \cdot (p(k) + \mathrm{radixTailSum}\,n\,p\,k)$
at every index $k \in \mathbb{Z}$. -/
theorem radixEval_eq_zpow_mul {n : ℕ} (hn : 1 ≤ n) {p : ℤ → ℕ} (hp : IsRadixExp n p) (k : ℤ) :
    radixEval n p =
      ((radixBase n : GaussianInt) : ℂ) ^ k * ((radixIntPart n p k : ℂ) + radixTailSum n p k) := by
  have hb_ne : ((radixBase n : GaussianInt) : ℂ) ≠ 0 := toComplex_radixBase_ne_zero n
  have step : ∀ m : ℤ,
      ((radixBase n : GaussianInt) : ℂ) ^ m *
          ((radixIntPart n p m : ℂ) + radixTailSum n p m) =
        ((radixBase n : GaussianInt) : ℂ) ^ (m + 1) *
          ((radixIntPart n p (m + 1) : ℂ) + radixTailSum n p (m + 1)) := fun m ↦ by
    have hrec := congrArg GaussianInt.toComplex (radixIntPart_rec hp m)
    simp only [map_add, map_mul, map_natCast] at hrec
    have hs_tail : Summable fun j : ℕ ↦
        (p (m + 1 - (j : ℤ) - 1) : ℂ) * ((radixBase n : GaussianInt) : ℂ) ^ (-(j : ℤ) - 1) :=
      summable_radixTailTerm hn (fun j ↦ hp.1 _)
    have htail_shift : radixTailSum n p (m + 1) =
        (p m : ℂ) * ((radixBase n : GaussianInt) : ℂ)⁻¹ +
          ((radixBase n : GaussianInt) : ℂ)⁻¹ * radixTailSum n p m := by
      rw [radixTailSum_def, hs_tail.tsum_eq_zero_add]
      simp only [Int.ofNat_zero, sub_zero, add_sub_cancel_right]
      rw [show (-(0 : ℤ) - 1) = -1 by ring, zpow_neg_one, radixTailSum_def, ← tsum_mul_left]
      congr 1
      refine congrArg tsum (funext fun j ↦ ?_)
      rw [show m + 1 - ((j + 1 : ℕ) : ℤ) - 1 = m - (j : ℤ) - 1 by push_cast; ring,
        show -((j + 1 : ℕ) : ℤ) - 1 = -1 + (-(j : ℤ) - 1) by push_cast; ring,
        zpow_add₀ hb_ne, zpow_neg_one]
      ring
    rw [hrec, htail_shift, zpow_add₀ hb_ne, zpow_one]
    field_simp [hb_ne]
    ring
  have hzero_le : ∀ m : ℕ,
      radixEval n p =
        ((radixBase n : GaussianInt) : ℂ) ^ (m : ℤ) *
          ((radixIntPart n p (m : ℤ) : ℂ) + radixTailSum n p (m : ℤ)) := fun m ↦ by
    induction m with
    | zero => simp [radixEval_def]
    | succ m ih => simpa [Nat.cast_add, Nat.cast_one] using ih.trans (step m)
  have hzero_neg : ∀ m : ℕ,
      ((radixBase n : GaussianInt) : ℂ) ^ (-(m : ℤ)) *
          ((radixIntPart n p (-(m : ℤ)) : ℂ) + radixTailSum n p (-(m : ℤ))) =
        radixEval n p := fun m ↦ by
    induction m with
    | zero => simp [radixEval_def]
    | succ m ih =>
      have hs := step (-(m + 1 : ℕ))
      rw [show (-(m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at hs
      exact hs.trans ih
  cases k with
  | ofNat k => exact hzero_le k
  | negSucc k => exact (hzero_neg (k + 1)).symm

/-- Shift scaling of `Complex.radixEval` under index shift by $s \in \mathbb{Z}$. -/
theorem radixEval_shift {n : ℕ} (hn : 1 ≤ n) {p : ℤ → ℕ} (hp : IsRadixExp n p) (s : ℤ) :
    radixEval n (fun k ↦ p (k + s)) =
      ((radixBase n : GaussianInt) : ℂ) ^ (-s) * radixEval n p := by
  have hb_ne : ((radixBase n : GaussianInt) : ℂ) ≠ 0 := toComplex_radixBase_ne_zero n
  obtain ⟨hd, ℓ, hℓ⟩ := hp
  have hint : radixIntPart n (fun k ↦ p (k + s)) 0 = radixIntPart n p s := by
    let M := max s (max 0 ℓ)
    have hM1 : ∀ j : ℤ, M - s ≤ j → p (j + s) = 0 := fun j hj ↦
      hℓ _ (by dsimp only [M] at hj; omega)
    have hM2 : ∀ j : ℤ, M ≤ j → p j = 0 := fun j hj ↦
      hℓ _ (by dsimp only [M] at hj; omega)
    rw [radixIntPart_eq_sum_of_vanish (show (0 : ℤ) ≤ M - s by dsimp only [M]; omega) hM1,
      radixIntPart_eq_sum_of_vanish (show s ≤ M by exact le_max_left _ _) hM2]
    have heq : Int.toNat (M - s - 0) = Int.toNat (M - s) := by omega
    rw [heq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [zero_add, add_comm (m : ℤ) s]
  have htail : radixTailSum n (fun k ↦ p (k + s)) 0 = radixTailSum n p s := by
    rw [radixTailSum_def, radixTailSum_def]
    refine congrArg tsum (funext fun j ↦ ?_)
    rw [show 0 - (j : ℤ) - 1 + s = s - (j : ℤ) - 1 by ring]
  rw [radixEval_def, hint, htail, radixEval_eq_zpow_mul hn ⟨hd, ℓ, hℓ⟩ s, ← mul_assoc,
    ← zpow_add₀ hb_ne, neg_add_cancel, zpow_zero, one_mul]

private lemma exists_gaussianInt_norm_sub_le_one (u : ℂ) :
    ∃ w : GaussianInt, ‖u - (w : ℂ)‖ ≤ 1 := by
  refine ⟨⟨round u.re, round u.im⟩, ?_⟩
  rw [← sq_le_one_iff₀ (_root_.norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : |u.re - round u.re| ≤ 1 / 2 := by simpa using abs_sub_round u.re
  have him : |u.im - round u.im| ≤ 1 / 2 := by simpa using abs_sub_round u.im
  have hre_sq : (u.re - round u.re) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (u.re - round u.re)]
  have him_sq : (u.im - round u.im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (u.im - round u.im)]
  simp only [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  nlinarith

/-- **Kátai–Szabó Theorem 2 (1975)**: for every $n \ge 1$ and $z \in \mathbb{C}$, there exists a
two-sided base-$(-n+i)$ radix expansion with digits in $\Lambda_b = \{0, \dots, n^2\}$ evaluating
to $z$. -/
theorem exists_radixEval_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ∃ p : ℤ → ℕ, IsRadixExp n p ∧ radixEval n p = z := by
  let b : ℂ := ((radixBase n : GaussianInt) : ℂ)
  have hb1 : 1 < ‖b‖ := one_lt_norm_radixBase hn
  have hb_ne : b ≠ 0 := toComplex_radixBase_ne_zero n
  have hgap_pos : 0 < ((n : ℝ) + 2) - (‖b‖ + 1) := by
    linarith [norm_radixBase_lt hn]
  let R : ℝ := ‖z‖ + 1 + (‖b‖ + 1)
  have hR_pos : 0 < R := by positivity
  obtain ⟨L : ℕ, hL⟩ := exists_pow_lt_of_lt_one (div_pos hgap_pos hR_pos)
    (inv_lt_one_of_one_lt₀ hb1)
  have hL_lt : ‖b‖ ^ (-(L : ℤ)) * R < (n : ℝ) + 2 - (‖b‖ + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (lt_div_iff₀ hR_pos).mp hL
  let K : ℕ := L + 10
  have happrox : ∀ m : ℕ, ∃ p : ℤ → ℕ,
      (∀ k : ℤ, p k ∈ radixDigitSet n) ∧ (∀ k : ℤ, (K : ℤ) ≤ k → p k = 0) ∧
        ‖z - radixEval n p‖ ≤ ‖b‖ ^ (-(m : ℤ)) := fun m ↦ by
    obtain ⟨w, hw⟩ := exists_gaussianInt_norm_sub_le_one (b ^ m * z)
    obtain ⟨km, c, hc_mem, hc_van, hwc⟩ := GaussianInt.exists_radix_expansion hn w
    let p0 : ℤ → ℕ := fun k ↦ if 0 ≤ k then c k.toNat else 0
    have hp0_mem : ∀ k : ℤ, p0 k ∈ radixDigitSet n := fun k ↦ by
      dsimp only [p0]; split_ifs with hk
      · exact hc_mem _
      · exact zero_mem_radixDigitSet n
    have hp0_van : ∀ k : ℤ, (km : ℤ) ≤ k → p0 k = 0 := fun k hk ↦ by
      dsimp only [p0]; split_ifs with h0
      · exact hc_van _ (by omega)
      · rfl
    have hp0_exp : IsRadixExp n p0 := ⟨hp0_mem, km, hp0_van⟩
    have hp0_eval : radixEval n p0 = (w : ℂ) := by
      have hint0 : (radixIntPart n p0 0 : ℂ) = (w : ℂ) := by
        rw [radixIntPart_eq_sum_of_vanish (Int.natCast_nonneg km) hp0_van, sub_zero,
          Int.toNat_natCast, hwc]
        simp only [map_sum, map_mul, map_pow, map_natCast, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
        dsimp only [p0]
        simp [hj0]
      have htail0 : radixTailSum n p0 0 = 0 := by
        rw [radixTailSum_def,
          show (fun j : ℕ ↦ (p0 (0 - (j : ℤ) - 1) : ℂ) * b ^ (-(j : ℤ) - 1)) = fun _ ↦ 0 from
            funext fun j ↦ by
              have hpz : p0 (0 - (j : ℤ) - 1) = 0 := by
                dsimp only [p0]; split_ifs with h <;> [omega; rfl]
              rw [hpz]
              simp,
          tsum_zero]
      rw [radixEval_def, hint0, htail0, add_zero]
    let p : ℤ → ℕ := fun k ↦ p0 (k + (m : ℤ))
    have hp_mem : ∀ k : ℤ, p k ∈ radixDigitSet n := fun k ↦ hp0_mem _
    have hp_exp : IsRadixExp n p := ⟨hp_mem, (km : ℤ) - m, fun k hk ↦ hp0_van _ (by omega)⟩
    have hp_eval : radixEval n p = b ^ (-(m : ℤ)) * (w : ℂ) := by
      have hs := radixEval_shift hn hp0_exp (m : ℤ)
      rwa [hp0_eval] at hs
    have hdist : ‖z - radixEval n p‖ ≤ ‖b‖ ^ (-(m : ℤ)) := by
      have hid : z - radixEval n p = b ^ (-(m : ℤ)) * (b ^ m * z - (w : ℂ)) := by
        rw [hp_eval, mul_sub, ← mul_assoc, ← zpow_natCast b m, ← zpow_add₀ hb_ne, neg_add_cancel,
          zpow_zero, one_mul]
      rw [hid, norm_mul, norm_zpow]
      exact mul_le_of_le_one_right (zpow_nonneg (_root_.norm_nonneg _) _) hw
    have hp_int0 : ‖(radixIntPart n p 0 : ℂ)‖ ≤ R := by
      have hev0 := radixEval_eq_zpow_mul hn hp_exp 0
      rw [zpow_zero, one_mul] at hev0
      have hsub_eq : (radixIntPart n p 0 : ℂ) = radixEval n p - radixTailSum n p 0 :=
        eq_sub_of_add_eq hev0.symm
      have hev_bd : ‖radixEval n p‖ ≤ ‖z‖ + 1 := by
        have h1 : ‖b‖ ^ (-(m : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast, ← inv_pow]
          exact pow_le_one₀ (inv_nonneg.mpr (_root_.norm_nonneg _)) (inv_lt_one_of_one_lt₀ hb1).le
        have := norm_sub_norm_le (radixEval n p) z
        rw [norm_sub_rev] at this
        linarith
      have htail_bd : ‖radixTailSum n p 0‖ ≤ ‖b‖ + 1 := by
        rw [radixTailSum_def, ← sq_div_norm_radixBase_sub_one hn]
        exact norm_radixTailSum_le hn (fun j ↦ hp_mem _)
      rw [hsub_eq]
      exact (norm_sub_le _ _).trans (add_le_add hev_bd htail_bd)
    have hp_int_bd : ∀ k : ℕ,
        ‖(radixIntPart n p (k : ℤ) : ℂ)‖ ≤ ‖b‖ + 1 + ‖b‖ ^ (-(k : ℤ)) * R := fun k ↦ by
      induction k with
      | zero =>
        simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
        linarith [hp_int0, _root_.norm_nonneg b]
      | succ k ih =>
        have hrec := congrArg GaussianInt.toComplex (radixIntPart_rec hp_exp (k : ℤ))
        simp only [map_add, map_mul, map_natCast] at hrec
        have hmul_b : b * (radixIntPart n p ((k + 1 : ℕ) : ℤ) : ℂ) =
            (radixIntPart n p (k : ℤ) : ℂ) - (p (k : ℤ) : ℂ) := by
          have : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [← this]
          exact eq_sub_of_add_eq hrec.symm
        have hnorm_b : ‖b‖ * ‖(radixIntPart n p ((k + 1 : ℕ) : ℤ) : ℂ)‖ ≤
            ‖(radixIntPart n p (k : ℤ) : ℂ)‖ + (n : ℝ) ^ 2 := by
          rw [← norm_mul, hmul_b]
          have hpd : ‖(p (k : ℤ) : ℂ)‖ ≤ (n : ℝ) ^ 2 := by
            rw [Complex.norm_natCast]
            exact_mod_cast mem_radixDigitSet.mp (hp_mem _)
          exact (norm_sub_le _ _).trans (add_le_add le_rfl hpd)
        have hnsq : ‖b‖ * (‖b‖ + 1) - (n : ℝ) ^ 2 = ‖b‖ + 1 := by
          have := norm_radixBase_sq n
          dsimp only [b]
          linarith
        have hstep_le : ‖b‖ * ‖(radixIntPart n p ((k + 1 : ℕ) : ℤ) : ℂ)‖ ≤
            ‖b‖ * (‖b‖ + 1) + ‖b‖ ^ (-(k : ℤ)) * R := by linarith
        have hb_pos : 0 < ‖b‖ := lt_trans zero_lt_one hb1
        have hdiv : ‖(radixIntPart n p ((k + 1 : ℕ) : ℤ) : ℂ)‖ ≤
            (‖b‖ * (‖b‖ + 1) + ‖b‖ ^ (-(k : ℤ)) * R) / ‖b‖ :=
          (le_div_iff₀' hb_pos).mpr hstep_le
        refine hdiv.trans_eq ?_
        rw [add_div, mul_div_cancel_left₀ _ hb_pos.ne', mul_div_assoc,
          show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by push_cast; ring,
          zpow_add₀ hb_pos.ne', zpow_neg_one]
        ring
    have hL_norm : (radixIntPart n p (L : ℤ)).norm < ((n : ℤ) + 2) ^ 2 := by
      have hreal : ((radixIntPart n p (L : ℤ)).norm : ℝ) < ((n : ℝ) + 2) ^ 2 := by
        rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
        have hlt : ‖(radixIntPart n p (L : ℤ) : ℂ)‖ < (n : ℝ) + 2 := by
          linarith [hp_int_bd L, hL_lt]
        exact pow_lt_pow_left₀ hlt (_root_.norm_nonneg _) (by norm_num)
      exact_mod_cast hreal
    have hK0 : radixIntPart n p (K : ℤ) = 0 := by
      have hadd := radixIntPart_add_nat hp_exp (L : ℤ) 10
      have hKeq : ((K : ℕ) : ℤ) = (L : ℤ) + (10 : ℕ) := by dsimp only [K]; push_cast; ring
      rw [hKeq, hadd, iterate_radixQuot_ten_eq_zero_of_norm_lt hn hL_norm]
    exact ⟨p, hp_mem, vanish_of_radixIntPart_eq_zero hp_exp hK0, hdist⟩
  choose pm hpm_mem hpm_van hpm_dist using happrox
  let seq : ℕ → (ℤ → Fin (n ^ 2 + 1)) := fun m k ↦
    ⟨pm m k, Nat.lt_succ_of_le (mem_radixDigitSet.mp (hpm_mem m k))⟩
  obtain ⟨f, hf⟩ := exists_clusterPt_of_compactSpace (map seq atTop)
  let p : ℤ → ℕ := fun k ↦ (f k).1
  have hp_mem : ∀ k : ℤ, p k ∈ radixDigitSet n := fun k ↦
    mem_radixDigitSet.mpr (Nat.lt_succ_iff.mp (f k).2)
  have hfreq : ∀ S : Finset ℤ, ∃ᶠ m in atTop, ∀ k ∈ S, seq m k = f k := fun S ↦ by
    have hopen : IsOpen {g : ℤ → Fin (n ^ 2 + 1) | ∀ k ∈ S, g k = f k} := by
      rw [show {g : ℤ → Fin (n ^ 2 + 1) | ∀ k ∈ S, g k = f k} =
          (S : Set ℤ).pi (fun k ↦ {f k}) from rfl]
      exact isOpen_set_pi S.finite_toSet fun _ _ ↦ isOpen_discrete _
    have hmem : {g : ℤ → Fin (n ^ 2 + 1) | ∀ k ∈ S, g k = f k} ∈ 𝓝 f :=
      hopen.mem_nhds fun _ _ ↦ rfl
    exact clusterPt_iff_frequently.mp hf _ hmem
  have hp_van : ∀ k : ℤ, (K : ℤ) ≤ k → p k = 0 := fun k hk ↦ by
    obtain ⟨m, hm⟩ := (hfreq {k}).exists
    have hfk := congrArg Fin.val (hm k (Finset.mem_singleton_self k))
    dsimp only [p, seq] at hfk ⊢
    rw [← hfk, hpm_van m k hk]
  have hp_exp : IsRadixExp n p := ⟨hp_mem, K, hp_van⟩
  refine ⟨p, hp_exp, ?_⟩
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hpow_tend : Tendsto (fun m : ℕ ↦ ‖b‖ ^ (-(m : ℤ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (‖b‖⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (_root_.norm_nonneg _))
        (inv_lt_one_of_one_lt₀ hb1)
    refine h1.congr fun m ↦ ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
  have heps : 0 < ε / 3 := by positivity
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hpow_tend.eventually (gt_mem_nhds heps))
  let C : ℝ := 2 * (‖b‖ + 1)
  have hC_pos : 0 < C := by positivity
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (hpow_tend.eventually (gt_mem_nhds (div_pos heps hC_pos)))
  let M := max M₁ (max M₂ 1)
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (K : ℤ)
  obtain ⟨m, hm_eq, hm_ge⟩ := ((hfreq S).and_eventually (eventually_ge_atTop M)).exists
  have hpm_agree : ∀ k : ℤ, -(M : ℤ) ≤ k → pm m k = p k := fun k hk ↦ by
    rcases lt_or_ge k (K : ℤ) with hlt | hge
    · exact congrArg Fin.val (hm_eq k (Finset.mem_Icc.mpr ⟨hk, hlt.le⟩))
    · rw [hpm_van m k hge, hp_van k hge]
  have hint_eq : radixIntPart n (pm m) 0 = radixIntPart n p 0 := by
    rw [radixIntPart_eq_sum_of_vanish (Int.natCast_nonneg K) (hpm_van m),
      radixIntPart_eq_sum_of_vanish (Int.natCast_nonneg K) hp_van]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zero_add, hpm_agree (j : ℤ) (by omega)]
  have htail_diff : ‖radixTailSum n (pm m) 0 - radixTailSum n p 0‖ ≤
      ‖b‖ ^ (-(M : ℤ)) * C := by
    have hs1 := summable_radixTailTerm hn (fun j ↦ hpm_mem m (0 - (j : ℤ) - 1))
    have hs2 := summable_radixTailTerm hn (fun j ↦ hp_mem (0 - (j : ℤ) - 1))
    let t₁ : ℕ → ℂ := fun j ↦ (pm m (0 - (j : ℤ) - 1) : ℂ) * b ^ (-(j : ℤ) - 1)
    let t₂ : ℕ → ℂ := fun j ↦ (p (0 - (j : ℤ) - 1) : ℂ) * b ^ (-(j : ℤ) - 1)
    have htail_eq : radixTailSum n (pm m) 0 - radixTailSum n p 0 =
        ∑' j : ℕ, (t₁ (j + M) - t₂ (j + M)) := by
      rw [radixTailSum_def, radixTailSum_def, ← hs1.tsum_sub hs2,
        ← (hs1.sub hs2).sum_add_tsum_nat_add M]
      have hhead : ∑ j ∈ Finset.range M, (t₁ j - t₂ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < M := Finset.mem_range.mp hj
        have hk_ge : -(M : ℤ) ≤ 0 - (j : ℤ) - 1 := by omega
        dsimp only [t₁, t₂]
        rw [hpm_agree _ hk_ge]
        ring
      rw [hhead, zero_add]
    have hsplit : ∑' j : ℕ, (t₁ (j + M) - t₂ (j + M)) =
        b ^ (-(M : ℤ)) *
          ((∑' j : ℕ, (pm m (-(M : ℤ) - (j : ℤ) - 1) : ℂ) * b ^ (-(j : ℤ) - 1)) -
            (∑' j : ℕ, (p (-(M : ℤ) - (j : ℤ) - 1) : ℂ) * b ^ (-(j : ℤ) - 1))) := by
      have hs1_sh := summable_radixTailTerm hn (d := fun j ↦ pm m (-(M : ℤ) - (j : ℤ) - 1))
        (fun j ↦ hpm_mem m _)
      have hs2_sh := summable_radixTailTerm hn (d := fun j ↦ p (-(M : ℤ) - (j : ℤ) - 1))
        (fun j ↦ hp_mem _)
      rw [← hs1_sh.tsum_sub hs2_sh, ← tsum_mul_left]
      refine congrArg tsum (funext fun j ↦ ?_)
      have hexp : -((j + M : ℕ) : ℤ) - 1 = -(M : ℤ) + (-(j : ℤ) - 1) := by push_cast; ring
      have hidx : 0 - ((j + M : ℕ) : ℤ) - 1 = -(M : ℤ) - (j : ℤ) - 1 := by push_cast; ring
      simp only [t₁, t₂, hidx, hexp, zpow_add₀ hb_ne]
      ring
    rw [htail_eq, hsplit, norm_mul, norm_zpow]
    refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (_root_.norm_nonneg _) _)
    have hb1_le := norm_radixTailSum_le hn (d := fun j ↦ pm m (-(M : ℤ) - (j : ℤ) - 1))
      (fun j ↦ hpm_mem m _)
    have hb2_le := norm_radixTailSum_le hn (d := fun j ↦ p (-(M : ℤ) - (j : ℤ) - 1))
      (fun j ↦ hp_mem _)
    rw [sq_div_norm_radixBase_sub_one hn] at hb1_le hb2_le
    exact (norm_sub_le _ _).trans (by dsimp only [C]; linarith)
  have h1 : ‖z - radixEval n (pm m)‖ < ε / 3 := by
    have hm1 : ‖b‖ ^ (-(m : ℤ)) ≤ ‖b‖ ^ (-(M₁ : ℤ)) := by
      have hm_ge1 : M₁ ≤ m := le_trans (le_max_left _ _) hm_ge
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.mpr (_root_.norm_nonneg _))
        (inv_lt_one_of_one_lt₀ hb1).le hm_ge1
    exact (hpm_dist m).trans_lt (hm1.trans_lt (hM₁ M₁ le_rfl))
  have h2 : ‖radixEval n (pm m) - radixEval n p‖ < 2 * (ε / 3) := by
    rw [radixEval_def, radixEval_def, hint_eq]
    have hdiff : ((radixIntPart n p 0 : ℂ) + radixTailSum n (pm m) 0) -
        ((radixIntPart n p 0 : ℂ) + radixTailSum n p 0) =
        radixTailSum n (pm m) 0 - radixTailSum n p 0 := by ring
    rw [hdiff]
    have hM2_le : ‖b‖ ^ (-(M : ℤ)) ≤ ‖b‖ ^ (-(M₂ : ℤ)) := by
      have hm_ge2 : M₂ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.mpr (_root_.norm_nonneg _))
        (inv_lt_one_of_one_lt₀ hb1).le hm_ge2
    have hlt2 : ‖b‖ ^ (-(M : ℤ)) * C < ε / 3 := by
      calc
        ‖b‖ ^ (-(M : ℤ)) * C ≤ ‖b‖ ^ (-(M₂ : ℤ)) * C :=
          mul_le_mul_of_nonneg_right hM2_le hC_pos.le
        _ < ((ε / 3) / C) * C := mul_lt_mul_of_pos_right (hM₂ M₂ le_rfl) hC_pos
        _ = ε / 3 := div_mul_cancel₀ _ hC_pos.ne'
    exact (htail_diff.trans_lt hlt2).trans (by linarith)
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖z - radixEval n p‖ = ‖(z - radixEval n (pm m)) + (radixEval n (pm m) - radixEval n p)‖ := by
      ring_nf
    _ ≤ ‖z - radixEval n (pm m)‖ + ‖radixEval n (pm m) - radixEval n p‖ := norm_add_le _ _
    _ ≤ ε := by linarith

end Complex
