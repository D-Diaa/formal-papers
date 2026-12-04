module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Abelian Theorem for the Laplace Transform and Exponential Power Series

This module develops real-analytic identities for differentiated exponential power series,
nonnegative Tonelli double-series exchanges, binomial factorial convolutions, Euler Gamma integrals
on $(0, \infty)$, and the small-parameter Abelian theorem for the normalized Laplace transform:
- First-variation quadratic vanishing (`eq_zero_of_forall_two_mul_add_sq_mul_nonneg`),
  differentiated exponential series (`hasSum_pow_div_factorial_mul_nat`,
  `tsum_pow_div_factorial_mul_nat`), Tonelli double-series exchange (`tsum_swap_of_nonneg`), and
  double power series reindexing (`tsum_tsum_pow_div_factorial_mul_add`).
- Gamma and exponential integrals (`integral_pow_mul_exp_neg_mul_Ioi`,
  `integral_exp_neg_mul_Ioi`), the quantitative error bound and Abelian limit as $\mu \to 0^+$ for
  $\mu \int_0^\infty \mathrm{e}^{-\mu t} f(t)\,\mathrm{d}t$
  (`dist_mul_integral_exp_neg_mul_Ioi_le`, `tendsto_mul_integral_exp_neg_mul_Ioi`), and the
  subsequence convergence criterion at $0^-$
  (`tendsto_nhdsWithin_Iio_zero_of_subseq_tendsto`).

## Main declarations

- `eq_zero_of_forall_two_mul_add_sq_mul_nonneg`: first-variation quadratic vanishing criterion.
- `hasSum_pow_div_factorial_mul_nat`, `summable_pow_div_factorial_mul_nat`,
  `tsum_pow_div_factorial_mul_nat`: differentiated exponential power series identity.
- `summable_swap_of_nonneg`, `summable_tsum_swap_of_nonneg`, `tsum_swap_of_nonneg`: Tonelli
  exchange for nonnegative real double series.
- `sum_range_pow_div_factorial_mul`, `summable_pow_div_factorial_mul_of_abs_le`,
  `summable_pow_div_factorial_mul_add_right_of_abs_le`,
  `summable_tsum_pow_div_factorial_mul_add_of_abs_le`,
  `tsum_tsum_pow_div_factorial_mul_add`: binomial factorial convolution and bounded double power
  series summability and reindexing along $m = j + k$ for arbitrary $a, c \in \mathbb{R}$.
- `integral_pow_mul_exp_neg_mul_Ioi`, `integrableOn_exp_neg_mul_Ioi`,
  `integral_exp_neg_mul_Ioi`: Gamma and exponential integral identities on $(0, \infty)$.
- `abs_sub_le_add_exp_sub_of_bound`, `integrableOn_exp_neg_mul_mul_of_bound`,
  `dist_mul_integral_exp_neg_mul_Ioi_le`, `tendsto_mul_integral_exp_neg_mul_Ioi`: quantitative
  error bound and Abelian limit theorem for the normalized Laplace transform on $(0, \infty)$.
- `tendsto_nhdsWithin_Iio_zero_of_subseq_tendsto`: subsequence convergence criterion at $0^-$.
-/

@[expose] public section

section FirstVariationAndExponentialSeries

/-- First-variation quadratic vanishing criterion: if $a, b \in \mathbb{R}$ satisfy
$2 t b + t^2 a \ge 0$ for all $t \in \mathbb{R}$, then $b = 0$. -/
lemma eq_zero_of_forall_two_mul_add_sq_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a) :
    b = 0 := by
  by_contra hb
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  by_cases ha : a ≤ 0
  · have h1 := h (-b)
    nlinarith
  · push Not at ha
    have h1 := h (-b / a)
    have h2 : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
      field_simp [ne_of_gt ha]
      ring
    rw [h2] at h1
    have hpos : 0 < b ^ 2 / a := div_pos hb2 ha
    linarith

/-- For all $t, \eta \in \mathbb{R}$, the differentiated exponential power series satisfies
$\sum_{j=0}^\infty \frac{t^j}{j!} j \eta^{j - 1} = t \mathrm{e}^{t \eta}$. -/
lemma hasSum_pow_div_factorial_mul_nat (t η : ℝ) :
    HasSum (fun j : ℕ ↦ t ^ j / (j.factorial : ℝ) * (j : ℝ) * η ^ (j - 1))
      (t * Real.exp (t * η)) := by
  let F : ℕ → ℝ := fun j ↦ t ^ j / (j.factorial : ℝ) * (j : ℝ) * η ^ (j - 1)
  have hexp : HasSum (fun j : ℕ ↦ (t * η) ^ j / (j.factorial : ℝ)) (Real.exp (t * η)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (t * η)).hasSum
  have hg : HasSum (fun j : ℕ ↦ t * ((t * η) ^ j / (j.factorial : ℝ)))
      (t * Real.exp (t * η)) :=
    hexp.mul_left t
  have hsucc : HasSum (fun j : ℕ ↦ F (j + 1)) (t * Real.exp (t * η)) := by
    refine hg.congr_fun fun j ↦ ?_
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    simp only [F]
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, pow_succ', mul_pow]
    calc
      t * t ^ j / (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)) *
          ((j + 1 : ℕ) : ℝ) * η ^ j =
        (((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
          (t * (t ^ j * η ^ j / (j.factorial : ℝ))) := by ring
      _ = t * (t ^ j * η ^ j / (j.factorial : ℝ)) := by rw [div_self hj1, one_mul]
  have hF0 : F 0 = 0 := by simp [F]
  simpa only [hF0, zero_add] using HasSum.zero_add (f := F) hsucc

/-- Summability of the differentiated exponential power series
$\sum_{j=0}^\infty \frac{t^j}{j!} j \eta^{j - 1}$ for all $t, \eta \in \mathbb{R}$. -/
lemma summable_pow_div_factorial_mul_nat (t η : ℝ) :
    Summable (fun j : ℕ ↦ t ^ j / (j.factorial : ℝ) * (j : ℝ) * η ^ (j - 1)) :=
  (hasSum_pow_div_factorial_mul_nat t η).summable

/-- Power series evaluation
$\sum_{j=0}^\infty \frac{t^j}{j!} j \eta^{j - 1} = t \mathrm{e}^{t \eta}$ for all
$t, \eta \in \mathbb{R}$. -/
lemma tsum_pow_div_factorial_mul_nat (t η : ℝ) :
    (∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (j : ℝ) * η ^ (j - 1)) =
      t * Real.exp (t * η) :=
  (hasSum_pow_div_factorial_mul_nat t η).tsum_eq

/-- If $f(y, z) \ge 0$, each row $z \mapsto f(y, z)$ is summable, and $y \mapsto \sum'_z f(y, z)$
is summable, then each column $y \mapsto f(y, z)$ is summable. -/
lemma summable_swap_of_nonneg {X Y : Type*} {f : X → Y → ℝ} (hf : ∀ y z, 0 ≤ f y z)
    (hy : ∀ y, Summable (fun z ↦ f y z))
    (hsum_y : Summable (fun y ↦ ∑' z, f y z)) (z : Y) :
    Summable (fun y ↦ f y z) := by
  have hprod : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg fun ⟨y, z⟩ ↦ hf y z).mpr ⟨hy, hsum_y⟩
  have hswap : Summable (fun p : Y × X ↦ f p.2 p.1) :=
    (Equiv.prodComm Y X).summable_iff.mpr hprod
  exact ((summable_prod_of_nonneg fun ⟨z, y⟩ ↦ hf y z).mp hswap).1 z

/-- If $f(y, z) \ge 0$, each row $z \mapsto f(y, z)$ is summable, and $y \mapsto \sum'_z f(y, z)$
is summable, then $z \mapsto \sum'_y f(y, z)$ is summable. -/
lemma summable_tsum_swap_of_nonneg {X Y : Type*} {f : X → Y → ℝ} (hf : ∀ y z, 0 ≤ f y z)
    (hy : ∀ y, Summable (fun z ↦ f y z))
    (hsum_y : Summable (fun y ↦ ∑' z, f y z)) :
    Summable (fun z ↦ ∑' y, f y z) := by
  have hprod : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg fun ⟨y, z⟩ ↦ hf y z).mpr ⟨hy, hsum_y⟩
  have hswap : Summable (fun p : Y × X ↦ f p.2 p.1) :=
    (Equiv.prodComm Y X).summable_iff.mpr hprod
  exact ((summable_prod_of_nonneg fun ⟨z, y⟩ ↦ hf y z).mp hswap).2

/-- Tonelli/Fubini exchange for nonnegative real series over $X \times Y$: if $f(y, z) \ge 0$,
each row $z \mapsto f(y, z)$ is summable, and $y \mapsto \sum'_z f(y, z)$ is summable, then
$\sum'_y \sum'_z f(y, z) = \sum'_z \sum'_y f(y, z)$. -/
lemma tsum_swap_of_nonneg {X Y : Type*} {f : X → Y → ℝ} (hf : ∀ y z, 0 ≤ f y z)
    (hy : ∀ y, Summable (fun z ↦ f y z))
    (hsum_y : Summable (fun y ↦ ∑' z, f y z)) :
    (∑' y, ∑' z, f y z) = ∑' z, ∑' y, f y z :=
  ((summable_prod_of_nonneg fun ⟨y, z⟩ ↦ hf y z).mpr ⟨hy, hsum_y⟩).tsum_comm.symm

/-- Binomial factorial convolution identity: for all $a, c \in \mathbb{R}$ and $m \in \mathbb{N}$,
$\sum_{j=0}^m \frac{a^j}{j!} \frac{c^{m - j}}{(m - j)!} = \frac{(a + c)^m}{m!}$. -/
lemma sum_range_pow_div_factorial_mul (a c : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1),
      (a ^ j / (j.factorial : ℝ)) * (c ^ (m - j) / ((m - j).factorial : ℝ))) =
      (a + c) ^ m / (m.factorial : ℝ) := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (m.choose j : ℝ) / (m.factorial : ℝ) =
      1 / ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hjm
    have hcast : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast hnat
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hmj_ne : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [div_eq_iff hm_ne, div_mul_eq_mul_div, one_mul, eq_div_iff (mul_ne_zero hj_ne hmj_ne)]
    linarith
  calc
    (a ^ j / (j.factorial : ℝ)) * (c ^ (m - j) / ((m - j).factorial : ℝ)) =
      (1 / ((j.factorial : ℝ) * ((m - j).factorial : ℝ))) * (a ^ j * c ^ (m - j)) := by ring
    _ = ((m.choose j : ℝ) / (m.factorial : ℝ)) * (a ^ j * c ^ (m - j)) := by rw [← hchoose]
    _ = a ^ j * c ^ (m - j) * (m.choose j : ℝ) / (m.factorial : ℝ) := by ring

/-- Summability of the weighted exponential series $\sum_{m=0}^\infty \frac{r^m}{m!} d_m$ for
any $r \in \mathbb{R}$ and any bounded sequence $|d_m| \le M$. -/
lemma summable_pow_div_factorial_mul_of_abs_le (r : ℝ) {M : ℝ} {d : ℕ → ℝ}
    (hd : ∀ m, |d m| ≤ M) :
    Summable (fun m : ℕ ↦ (r ^ m / (m.factorial : ℝ)) * d m) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |r|).mul_right M) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (a := (m.factorial : ℝ)) (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hd m)
    (div_nonneg (pow_nonneg (abs_nonneg r) m) (Nat.cast_nonneg _))

/-- Inner summability in $k$ of $\frac{a^j}{j!} \frac{c^k}{k!} d_{j + k}$ for any
$a, c \in \mathbb{R}$ and any bounded sequence $|d_m| \le M$. -/
lemma summable_pow_div_factorial_mul_add_right_of_abs_le (a c : ℝ) {M : ℝ} {d : ℕ → ℝ}
    (hd : ∀ m, |d m| ≤ M) (j : ℕ) :
    Summable (fun k : ℕ ↦
      (a ^ j / (j.factorial : ℝ)) * (c ^ k / (k.factorial : ℝ)) * d (j + k)) :=
  ((summable_pow_div_factorial_mul_of_abs_le c (fun k ↦ hd (j + k))).mul_left
    (a ^ j / (j.factorial : ℝ))).congr fun _ ↦ (mul_assoc _ _ _).symm

/-- Outer summability in $j$ of $\sum_{k=0}^\infty \frac{a^j}{j!} \frac{c^k}{k!} d_{j + k}$ for
any $a, c \in \mathbb{R}$ and any bounded sequence $|d_m| \le M$. -/
lemma summable_tsum_pow_div_factorial_mul_add_of_abs_le (a c : ℝ) {M : ℝ} {d : ℕ → ℝ}
    (hd : ∀ m, |d m| ≤ M) :
    Summable (fun j : ℕ ↦ ∑' k : ℕ,
      (a ^ j / (j.factorial : ℝ)) * (c ^ k / (k.factorial : ℝ)) * d (j + k)) := by
  refine Summable.of_norm_bounded
    (((Real.summable_pow_div_factorial |a|).mul_right M).mul_right
      (∑' k : ℕ, |c| ^ k / (k.factorial : ℝ))) fun j ↦ ?_
  refine (norm_tsum_le_tsum_norm
    (summable_pow_div_factorial_mul_add_right_of_abs_le a c hd j).norm).trans ?_
  rw [← tsum_mul_left]
  refine (summable_pow_div_factorial_mul_add_right_of_abs_le a c hd j).norm.tsum_le_tsum
    (fun k ↦ ?_) ((Real.summable_pow_div_factorial |c|).mul_left _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow,
    abs_of_nonneg (a := (j.factorial : ℝ)) (Nat.cast_nonneg _),
    abs_of_nonneg (a := (k.factorial : ℝ)) (Nat.cast_nonneg _)]
  have hcoeff : 0 ≤ (|a| ^ j / (j.factorial : ℝ)) * (|c| ^ k / (k.factorial : ℝ)) :=
    mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg a) j) (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg (abs_nonneg c) k) (Nat.cast_nonneg _))
  linarith [mul_le_mul_of_nonneg_left (hd (j + k)) hcoeff]

/-- Double power series reindexing identity for bounded sequences $(d_m)$: for any
$a, c \in \mathbb{R}$ and $|d_m| \le M$,
$$\sum_{j=0}^\infty \sum_{k=0}^\infty \frac{a^j}{j!} \frac{c^k}{k!} d_{j + k} =
  \sum_{m=0}^\infty \frac{(a + c)^m}{m!} d_m.$$ -/
lemma tsum_tsum_pow_div_factorial_mul_add (a c : ℝ) {M : ℝ} {d : ℕ → ℝ} (hd : ∀ m, |d m| ≤ M) :
    (∑' j : ℕ, ∑' k : ℕ,
      (a ^ j / (j.factorial : ℝ)) * (c ^ k / (k.factorial : ℝ)) * d (j + k)) =
      ∑' m : ℕ, ((a + c) ^ m / (m.factorial : ℝ)) * d m := by
  let H : ℕ → ℕ → ℝ := fun m j ↦ if j ≤ m then
    (a ^ j / (j.factorial : ℝ)) * (c ^ (m - j) / ((m - j).factorial : ℝ)) * d m else 0
  have hH_supp : ∀ m j, j ∉ Finset.range (m + 1) → H m j = 0 := fun m j hj ↦ by
    have hnot : ¬ j ≤ m := fun hle ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [H, hnot]
  have hH_row_tsum : ∀ m, (∑' j : ℕ, H m j) = ((a + c) ^ m / (m.factorial : ℝ)) * d m := fun m ↦ by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) (hH_supp m),
      ← sum_range_pow_div_factorial_mul a c m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [H, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  have hH_shift : ∀ j k : ℕ, H (k + j) j =
      (a ^ j / (j.factorial : ℝ)) * (c ^ k / (k.factorial : ℝ)) * d (j + k) := fun j k ↦ by
    rw [add_comm k j]; simp only [H, Nat.le_add_right j k, ↓reduceIte, Nat.add_sub_cancel_left]
  have hH_col : ∀ j, Summable (fun m ↦ H m j) := fun j ↦ by
    rw [← _root_.summable_nat_add_iff j]; simp_rw [hH_shift j]
    exact summable_pow_div_factorial_mul_add_right_of_abs_le a c hd j
  have hH_col_tsum : ∀ j, (∑' m : ℕ, H m j) =
      ∑' k : ℕ, (a ^ j / (j.factorial : ℝ)) * (c ^ k / (k.factorial : ℝ)) * d (j + k) := fun j ↦ by
    have hsplit := (hH_col j).sum_add_tsum_nat_add j
    rw [Finset.sum_eq_zero fun m hm ↦ by simp [H, not_le.mpr (Finset.mem_range.mp hm)],
      zero_add] at hsplit
    exact hsplit.symm.trans (tsum_congr (hH_shift j))
  have hH_norm_prod : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry H p‖) := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun m ↦ ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun j hj ↦ by
        simp [Function.uncurry, hH_supp m j hj]
    · refine Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        ((Real.summable_pow_div_factorial (|a| + |c|)).mul_right M)
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun j hj ↦ by
          simp [Function.uncurry, hH_supp m j hj],
        ← sum_range_pow_div_factorial_mul |a| |c| m, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      simp only [Function.uncurry, H, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte,
        Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m - j).factorial)]
      exact mul_le_mul_of_nonneg_left (hd m) (mul_nonneg
        (div_nonneg (pow_nonneg (abs_nonneg a) j) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg (abs_nonneg c) (m - j)) (Nat.cast_nonneg _)))
  have hcomm := (Summable.of_norm hH_norm_prod).tsum_comm
  simp_rw [hH_row_tsum, hH_col_tsum] at hcomm
  exact hcomm

end FirstVariationAndExponentialSeries

section GammaIntegralAndLaplaceAbelianTheorem

/-- Gamma integral identity for natural powers: for $r > 0$ and $k \in \mathbb{N}$,
$$\int_{t \in (0, \infty)} t^k \mathrm{e}^{-r t} \, \mathrm{d}t = \frac{k!}{r^{k + 1}}.$$ -/
lemma integral_pow_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ k * Real.exp (-(r * t))) =
      (k.factorial : ℝ) / r ^ (k + 1) :=
  TauCeti.integral_pow_mul_exp_neg_mul_Ioi k hr

/-- For $\mu > 0$, the exponential kernel $t \mapsto \mathrm{e}^{-\mu t}$ is integrable on
$(0, \infty)$. -/
lemma integrableOn_exp_neg_mul_Ioi {μ : ℝ} (hμ : 0 < μ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(μ * t))) (Set.Ioi 0) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0

/-- For $\mu > 0$, the improper integral of $t \mapsto \mathrm{e}^{-\mu t}$ over $(0, \infty)$
equals $1 / \mu$. -/
lemma integral_exp_neg_mul_Ioi {μ : ℝ} (hμ : 0 < μ) :
    (∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t))) = 1 / μ := by
  simpa [neg_mul, div_neg, neg_div] using integral_exp_mul_Ioi (neg_lt_zero.mpr hμ) 0

/-- Pointwise bound on $|f(t) - L|$ for $t > 0$ combining a uniform bound $|f(t)| \le M$ on
$(0, \infty)$ with $|f(t) - L| \le \varepsilon / 2$ for $t \ge T$. -/
lemma abs_sub_le_add_exp_sub_of_bound {f : ℝ → ℝ} {M L ε T : ℝ}
    (hf_bound : ∀ t > 0, |f t| ≤ M) (hT : ∀ t ≥ T, |f t - L| ≤ ε / 2)
    {t : ℝ} (ht : 0 < t) :
    |f t - L| ≤ ε / 2 + (max M 0 + |L|) * Real.exp T * Real.exp (-t) := by
  have hε : 0 ≤ ε / 2 := (abs_nonneg (f T - L)).trans (hT T le_rfl)
  set C := max M 0 + |L|
  have hC_nonneg : 0 ≤ C := add_nonneg (le_max_right M 0) (abs_nonneg L)
  by_cases htT : T ≤ t
  · have h1 : |f t - L| ≤ ε / 2 := hT t htT
    have h2 : 0 ≤ C * Real.exp T * Real.exp (-t) := by positivity
    linarith
  · have hft : |f t - L| ≤ C := by
      have h1 : |f t - L| ≤ |f t| + |L| := abs_sub (f t) L
      have h2 : |f t| ≤ M := hf_bound t ht
      have h3 : M ≤ max M 0 := le_max_left M 0
      simp only [C]
      linarith
    have hexp : 1 ≤ Real.exp T * Real.exp (-t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    have hC_le : C ≤ C * (Real.exp T * Real.exp (-t)) :=
      le_mul_of_one_le_right hC_nonneg hexp
    linarith

/-- If $f : \mathbb{R} \to \mathbb{R}$ is measurable and bounded by $M$ on $(0, \infty)$ and
$\mu > 0$, then $t \mapsto \mathrm{e}^{-\mu t} f(t)$ is integrable on $(0, \infty)$. -/
lemma integrableOn_exp_neg_mul_mul_of_bound {f : ℝ → ℝ} {M μ : ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bound : ∀ t > 0, |f t| ≤ M) (hμ : 0 < μ) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ Real.exp (-(μ * t)) * f t) (Set.Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_Ioi hμ).const_mul (max M 0)).mono'
    (((continuous_const.mul continuous_id).neg.rexp.aestronglyMeasurable).mul hf_meas) ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (le_trans (hf_bound t ht) (le_max_left M 0))
    (Real.exp_nonneg _)

/-- Quantitative error bound on
$\left|\mu \int_0^\infty \mathrm{e}^{-\mu t} f(t) \, \mathrm{d}t - L\right|$ for $\mu > 0$ when
$|f(t)| \le M$ on $(0, \infty)$ and $|f(t) - L| \le \varepsilon / 2$ for $t \ge T$. -/
lemma dist_mul_integral_exp_neg_mul_Ioi_le {f : ℝ → ℝ} {M L ε T μ : ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bound : ∀ t > 0, |f t| ≤ M) (hT : ∀ t ≥ T, |f t - L| ≤ ε / 2) (hμ : 0 < μ) :
    dist (μ * ∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * f t) L ≤
      ε / 2 + μ * ((max M 0 + |L|) * Real.exp T) := by
  let C := (max M 0 + |L|) * Real.exp T
  have hint_exp := integrableOn_exp_neg_mul_Ioi hμ
  have hint_exp1 := integrableOn_exp_neg_mul_Ioi (by linarith : 0 < μ + 1)
  have hint_f := integrableOn_exp_neg_mul_mul_of_bound hf_meas hf_bound hμ
  have hint_sub : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(μ * t)) * (f t - L)) (Set.Ioi 0) :=
    (hint_f.sub (hint_exp.mul_const L)).congr_fun (fun _ _ ↦ by simp [mul_sub]) measurableSet_Ioi
  have hdiff_eq : μ * (∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * f t) - L =
      μ * ∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * (f t - L) := by
    have hL_eq : L = μ * ∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * L := by
      rw [MeasureTheory.integral_mul_const, integral_exp_neg_mul_Ioi hμ]
      field_simp [ne_of_gt hμ]
    have hsub_int : (∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * (f t - L)) =
        (∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * f t) -
          ∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * L := by
      rw [← MeasureTheory.integral_sub hint_f (hint_exp.mul_const L)]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hsub_int, mul_sub, ← hL_eq]
  have hint_bound : (∫ t : ℝ in Set.Ioi 0, ‖Real.exp (-(μ * t)) * (f t - L)‖) ≤
      (ε / 2) * (1 / μ) + C * (1 / (μ + 1)) := by
    rw [← integral_exp_neg_mul_Ioi hμ, ← integral_exp_neg_mul_Ioi (by linarith : 0 < μ + 1),
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add (hint_exp.const_mul (ε / 2)) (hint_exp1.const_mul C)]
    refine MeasureTheory.integral_mono_ae hint_sub.norm
      ((hint_exp.const_mul (ε / 2)).add (hint_exp1.const_mul C))
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht ↦ ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hpt := mul_le_mul_of_nonneg_left (abs_sub_le_add_exp_sub_of_bound hf_bound hT ht)
      (Real.exp_nonneg (-(μ * t)))
    have hexp_add : Real.exp (-(μ * t)) * (C * Real.exp (-t)) =
        C * Real.exp (-((μ + 1) * t)) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    linarith
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos hμ, ← Real.norm_eq_abs]
  have h2 := mul_le_mul_of_nonneg_left
    (le_trans (MeasureTheory.norm_integral_le_integral_norm _) hint_bound) (le_of_lt hμ)
  have hC_div : μ * C * (1 / (μ + 1)) ≤ μ * C * 1 :=
    mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) (by positivity)
  have h_cancel : μ * ((ε / 2) * (1 / μ)) = ε / 2 := by field_simp [ne_of_gt hμ]
  linarith

/-- **Abelian limit for the Laplace transform on $(0, \infty)$**: if $f : \mathbb{R} \to
\mathbb{R}$ is measurable and bounded on $(0, \infty)$ and $\lim_{t \to \infty} f(t) = L$, then
$$\lim_{\mu \to 0^+} \mu \int_0^\infty \mathrm{e}^{-\mu t} f(t) \, \mathrm{d}t = L.$$ -/
theorem tendsto_mul_integral_exp_neg_mul_Ioi {f : ℝ → ℝ} {M L : ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bound : ∀ t > 0, |f t| ≤ M)
    (hf_lim : Filter.Tendsto f Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun μ : ℝ ↦ μ * ∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * f t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (hf_lim.eventually (Metric.closedBall_mem_nhds L (half_pos hε)))
  let T := max T₀ 0
  have hT : ∀ t ≥ T, |f t - L| ≤ ε / 2 := fun t ht ↦ by
    simpa [Real.dist_eq] using hT₀ t (le_trans (le_max_left T₀ 0) ht)
  let C := (max M 0 + |L|) * Real.exp T
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨ε / (2 * (C + 1)), div_pos hε (by positivity), fun μ hμ hμ_dist ↦ ?_⟩
  have hμ_lt : μ < ε / (2 * (C + 1)) := by
    simpa [Real.dist_eq, abs_of_pos hμ] using hμ_dist
  have hdist := dist_mul_integral_exp_neg_mul_Ioi_le hf_meas hf_bound hT hμ
  have h4 : μ * C < ε / 2 := by
    calc
      μ * C ≤ μ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hμ)
      _ < (ε / (2 * (C + 1))) * (C + 1) := mul_lt_mul_of_pos_right hμ_lt (by positivity)
      _ = ε / 2 := by
        have hC1_ne : C + 1 ≠ 0 := ne_of_gt (by positivity)
        field_simp [hC1_ne]
  linarith

/-- Filter convergence criterion at $0^-$ from subsequence convergence along sequences in
$[-1, 0)$ tending to $0$. -/
lemma tendsto_nhdsWithin_Iio_zero_of_subseq_tendsto {F : ℝ → ℝ} {L : ℝ}
    (hsub : ∀ s : ℕ → ℝ, (∀ n, -1 ≤ s n) → (∀ n, s n < 0) →
      Filter.Tendsto s Filter.atTop (nhds 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun k ↦ F (s (φ k))) Filter.atTop (nhds L)) :
    Filter.Tendsto F (nhdsWithin 0 (Set.Iio 0)) (nhds L) := by
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex : ∀ n : ℕ, ∃ s : ℝ, -1 ≤ s ∧ s < 0 ∧ |s| < ((n : ℝ) + 1)⁻¹ ∧ ε ≤ dist (F s) L := by
    intro n
    have hδ : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨s, hs_neg, hs_dist, hs_far⟩ := hbad ((n : ℝ) + 1)⁻¹ hδ
    rw [Real.dist_eq, sub_zero] at hs_dist
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hs_inv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hs_lo : -1 ≤ s := by linarith [neg_abs_le s]
    exact ⟨s, hs_lo, hs_neg, hs_dist, hs_far⟩
  choose s hs_lo hs_neg hs_abs hs_far using hex
  have hs_tendsto : Filter.Tendsto s Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n ↦ le_of_lt (hs_abs n)) ?_
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, _, hφ_tendsto⟩ := hsub s hs_lo hs_neg hs_tendsto
  have hev := (Metric.tendsto_atTop.mp hφ_tendsto) ε hε
  obtain ⟨K, hK⟩ := hev
  exact not_lt_of_ge (hs_far (φ K)) (hK K (le_refl K))

example : Filter.Tendsto
    (fun μ : ℝ ↦ μ * ∫ t : ℝ in Set.Ioi 0, Real.exp (-(μ * t)) * (1 - Real.exp (-t)))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine tendsto_mul_integral_exp_neg_mul_Ioi (M := 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) (fun t ht ↦ ?_) ?_
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    linarith [Real.exp_pos (-t)]
  · simpa using tendsto_const_nhds.sub
      (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot)

end GammaIntegralAndLaplaceAbelianTheorem
