module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Double and Triple q-Pochhammer Products, Jacobi Theta Product, and Elliptic Gamma Functions

This module builds the multivariable infinite $q$-Pochhammer products $(x; q, t)_\infty$ and
$(x; p, q, t)_\infty$, the multiplicative Jacobi theta product
$\Theta_p(z) = (z; p)_\infty (p z^{-1}; p)_\infty (p; p)_\infty$, and the Ruijsenaars double
and triple elliptic gamma functions $\Gamma(x; q, t)$ and $\Gamma(x; p, q, t)$ directly on top of
`TauCeti.qPochhammerInf` and `TauCeti.qTheta`.

## Main declarations

* `EllipticGamma.qPochhammerInf₂`: double $q$-Pochhammer product
  $(x; q, t)_\infty = \prod_{m=0}^\infty (x q^m; t)_\infty$, with convergence, double-product
  expansion `qPochhammerInf₂_eq_tprod_prod`, symmetry `qPochhammerInf₂_comm`, shift laws
  `qPochhammerInf₂_eq_mul_shift_left` and `qPochhammerInf₂_eq_mul_shift_right`, zero locus
  `qPochhammerInf₂_eq_zero_iff`, exponential norm bounds, and entirety
  `differentiable_qPochhammerInf₂`.
* `EllipticGamma.qPochhammerInf₃`: triple $q$-Pochhammer product
  $(x; p, q, t)_\infty = \prod_{l=0}^\infty (x p^l; q, t)_\infty$, with triple-product expansion,
  full $S_3$ symmetry in $(p, q, t)$, shift laws in all three bases, zero locus
  `qPochhammerInf₃_eq_zero_iff`, exponential norm bounds, and entirety
  `differentiable_qPochhammerInf₃`.
* `EllipticGamma.jacobiThetaProd`: multiplicative Jacobi theta product
  $\Theta_p(z) = \theta_p(z) \prod_{n=1}^\infty (1 - p^n) = (z; p)_\infty (p z^{-1}; p)_\infty
  (p; p)_\infty$, with quasi-periodicity `jacobiThetaProd_mul_left`, inversion
  `jacobiThetaProd_inv`, reflection `jacobiThetaProd_mul_inv`, exact zero set
  `jacobiThetaProd_eq_zero_iff`, holomorphy on $\mathbb{C} \setminus \{0\}$, and simple zero
  derivative `hasDerivAt_jacobiThetaProd_one`.
* `EllipticGamma.ellipticGamma₂`: Ruijsenaars double elliptic gamma function
  $\Gamma(x; q, t) = (q t x^{-1}; q, t)_\infty / (x; q, t)_\infty$, with symmetry
  `ellipticGamma₂_comm`, shift equations `ellipticGamma₂_shift_left` and
  `ellipticGamma₂_shift_right`, and reflection law `ellipticGamma₂_reflection`.
* `EllipticGamma.ellipticGamma₃`: second-order (triple) elliptic gamma function
  $\Gamma(x; p, q, t) = (x; p, q, t)_\infty (p q t x^{-1}; p, q, t)_\infty$, with $S_3$ parameter
  symmetry, shift equations `ellipticGamma₃_shift_first`, `ellipticGamma₃_shift_second`,
  `ellipticGamma₃_shift_third` relating it to `ellipticGamma₂`, reflection symmetry
  `ellipticGamma₃_reflection`, and holomorphy on $\mathbb{C} \setminus \{0\}$.
* `EllipticGamma.exists_jacobiThetaProd_ne_zero_and_eq_zero`,
  `EllipticGamma.exists_ellipticGamma₂_ne_zero_and_eq_zero`,
  `EllipticGamma.exists_ellipticGamma₃_ne_zero_and_eq_zero`: domain-authentic positive and
  negative non-vacuity witnesses on $\mathbb{C}$.
-/

@[expose] public section

namespace EllipticGamma

section AuxiliaryProducts

private theorem tprod_eq_zero_of_multipliable_of_eq_zero {ι : Type*} {f : ι → ℂ}
    (hf : Multipliable f) {i₀ : ι} (hi₀ : f i₀ = 0) : ∏' i, f i = 0 := by
  classical
  refine tendsto_nhds_unique hf.hasProd ?_
  refine tendsto_atTop_of_eventually_const (i₀ := ({i₀} : Finset ι)) fun s hs ↦ ?_
  exact Finset.prod_eq_zero (hs (Finset.mem_singleton_self i₀)) hi₀

private theorem multipliable_one_sub_mul_pow {t : ℂ} (ht : ‖t‖ < 1) (a : ℂ) :
    Multipliable fun n : ℕ ↦ 1 - a * t ^ n := by
  refine multipliable_one_sub_of_summable ?_
  simpa [norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left ‖a‖

private theorem tprod_one_sub_mul_pow_eq_qPochhammerInf {t : ℂ} (ht : ‖t‖ < 1) (a : ℂ) :
    ∏' n : ℕ, (1 - a * t ^ n) = TauCeti.qPochhammerInf a t := by
  have hshift : Multipliable fun n : ℕ ↦ 1 - a * t ^ (n + 1) := by
    simpa [mul_comm] using TauCeti.multipliable_one_sub_pow_mul ht a
  rw [tprod_eq_zero_mul' hshift, pow_zero, mul_one, TauCeti.qPochhammerInf_def]
  congr 1
  exact tprod_congr fun n ↦ by ring

private theorem summable_norm_mul_pow_mul_pow (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ ‖x * q ^ p.1 * t ^ p.2‖ := by
  have hqt : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖t‖ ^ p.2 :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg t) ht)
      (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun _ ↦ pow_nonneg (norm_nonneg t) _)
  refine (hqt.mul_left ‖x‖).congr fun p ↦ ?_
  simp [norm_pow, mul_assoc]

private theorem tsum_norm_mul_pow_mul_pow (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    ∑' p : ℕ × ℕ, ‖x * q ^ p.1 * t ^ p.2‖ = ‖x‖ / ((1 - ‖q‖) * (1 - ‖t‖)) := by
  have hsum : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖t‖ ^ p.2 :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg t) ht)
      (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun _ ↦ pow_nonneg (norm_nonneg t) _)
  have hcongr : (fun p : ℕ × ℕ ↦ ‖x * q ^ p.1 * t ^ p.2‖) =
      fun p : ℕ × ℕ ↦ ‖x‖ * (‖q‖ ^ p.1 * ‖t‖ ^ p.2) := by
    ext p
    simp [norm_pow, mul_assoc]
  rw [hcongr, tsum_mul_left, hsum.tsum_prod' (fun m ↦
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left (‖q‖ ^ m))]
  simp_rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg t) ht]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv, mul_inv]

private theorem norm_qPochhammerInf_sub_one_le {t : ℂ} (ht : ‖t‖ < 1) (a : ℂ) :
    ‖TauCeti.qPochhammerInf a t - 1‖ ≤ Real.exp (‖a‖ / (1 - ‖t‖)) - 1 := by
  rw [← tprod_one_sub_mul_pow_eq_qPochhammerInf ht a]
  have hsum : Summable fun n : ℕ ↦ ‖-(a * t ^ n)‖ := by
    simpa [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left ‖a‖
  have h := TauCeti.norm_tprod_one_add_sub_one_le hsum
  have htsum : ∑' n : ℕ, ‖-(a * t ^ n)‖ = ‖a‖ / (1 - ‖t‖) := by
    simp_rw [norm_neg, norm_mul, norm_pow]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg t) ht, div_eq_mul_inv]
  simpa only [← sub_eq_add_neg, htsum] using h

private theorem real_exp_sub_one_le_mul_exp (u : ℝ) :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have h := Real.add_one_le_exp (-u)
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos u).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

end AuxiliaryProducts

/-! ### Double q-Pochhammer product -/

section DoubleQPochhammer

/-- The double infinite $q$-Pochhammer product
$(x; q, t)_\infty = \prod_{m=0}^\infty (x q^m; t)_\infty = \prod_{m, n \ge 0} (1 - x q^m t^n)$,
convergent for `‖q‖ < 1` and `‖t‖ < 1`. -/
noncomputable def qPochhammerInf₂ (x q t : ℂ) : ℂ :=
  ∏' m : ℕ, TauCeti.qPochhammerInf (x * q ^ m) t

/-- Defining iterated-product formula for `qPochhammerInf₂`. -/
theorem qPochhammerInf₂_def (x q t : ℂ) :
    qPochhammerInf₂ x q t = ∏' m : ℕ, TauCeti.qPochhammerInf (x * q ^ m) t :=
  rfl

/-- Evaluating the double $q$-Pochhammer product at $x = 0$ gives $(0; q, t)_\infty = 1$. -/
@[simp, grind =]
theorem qPochhammerInf₂_zero_left (q t : ℂ) : qPochhammerInf₂ 0 q t = 1 := by
  simp [qPochhammerInf₂_def]

/-- Specializing $q = 0$ collapses $(x; 0, t)_\infty$ to $(x; t)_\infty$. -/
@[simp, grind =]
theorem qPochhammerInf₂_zero_mid (x t : ℂ) :
    qPochhammerInf₂ x 0 t = TauCeti.qPochhammerInf x t := by
  rw [qPochhammerInf₂_def, tprod_eq_zero_mul' (by simp)]
  simp

/-- Specializing $t = 0$ collapses $(x; q, 0)_\infty$ to $(x; q)_\infty$ for `‖q‖ < 1`. -/
theorem qPochhammerInf₂_zero_right (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf₂ x q 0 = TauCeti.qPochhammerInf x q := by
  simp only [qPochhammerInf₂_def, TauCeti.qPochhammerInf_zero_right]
  exact tprod_one_sub_mul_pow_eq_qPochhammerInf hq x

/-- For `‖q‖ < 1` and `‖t‖ < 1`, the double product $\prod_{m, n \ge 0} (1 - x q^m t^n)$
converges. -/
theorem multipliable_one_sub_mul_pow_mul_pow (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Multipliable fun p : ℕ × ℕ ↦ 1 - x * q ^ p.1 * t ^ p.2 :=
  multipliable_one_sub_of_summable (summable_norm_mul_pow_mul_pow x hq ht)

/-- For `‖q‖ < 1` and `‖t‖ < 1`, the outer product $\prod_{m=0}^\infty (x q^m; t)_\infty$
converges. -/
theorem multipliable_qPochhammerInf_mul_pow (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Multipliable fun m : ℕ ↦ TauCeti.qPochhammerInf (x * q ^ m) t := by
  have h := (multipliable_one_sub_mul_pow_mul_pow x hq ht).hasProd.prod_fiberwise
    (g := fun m : ℕ ↦ TauCeti.qPochhammerInf (x * q ^ m) t) fun m ↦ by
      rw [← tprod_one_sub_mul_pow_eq_qPochhammerInf ht (x * q ^ m)]
      exact (multipliable_one_sub_mul_pow ht (x * q ^ m)).hasProd
  exact h.multipliable

/-- Double-product representation $(x; q, t)_\infty = \prod_{(m, n) \in \mathbb{N}^2}
(1 - x q^m t^n)$ for `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem qPochhammerInf₂_eq_tprod_prod (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₂ x q t = ∏' p : ℕ × ℕ, (1 - x * q ^ p.1 * t ^ p.2) := by
  have h := (multipliable_one_sub_mul_pow_mul_pow x hq ht).tprod_prod' fun m ↦
    multipliable_one_sub_mul_pow ht (x * q ^ m)
  rw [h, qPochhammerInf₂_def]
  exact tprod_congr fun m ↦ (tprod_one_sub_mul_pow_eq_qPochhammerInf ht (x * q ^ m)).symm

/-- Parameter symmetry $(x; q, t)_\infty = (x; t, q)_\infty$ for `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem qPochhammerInf₂_comm (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₂ x q t = qPochhammerInf₂ x t q := by
  rw [qPochhammerInf₂_eq_tprod_prod x hq ht, qPochhammerInf₂_eq_tprod_prod x ht hq,
    ← (Equiv.prodComm ℕ ℕ).tprod_eq]
  exact tprod_congr fun p ↦ by simp [mul_right_comm]

/-- Left-base shift law $(x; q, t)_\infty = (x; t)_\infty (q x; q, t)_\infty$ for `‖q‖ < 1` and
`‖t‖ < 1`. -/
theorem qPochhammerInf₂_eq_mul_shift_left (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₂ x q t = TauCeti.qPochhammerInf x t * qPochhammerInf₂ (q * x) q t := by
  rw [qPochhammerInf₂_def, qPochhammerInf₂_def]
  have hshift : Multipliable fun m : ℕ ↦ TauCeti.qPochhammerInf (x * q ^ (m + 1)) t := by
    refine (multipliable_qPochhammerInf_mul_pow (q * x) hq ht).congr fun m ↦ ?_
    ring_nf
  rw [tprod_eq_zero_mul' hshift, pow_zero, mul_one]
  congr 1
  exact tprod_congr fun m ↦ by ring_nf

/-- Right-base shift law $(x; q, t)_\infty = (x; q)_\infty (t x; q, t)_\infty$ for `‖q‖ < 1` and
`‖t‖ < 1`. -/
theorem qPochhammerInf₂_eq_mul_shift_right (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₂ x q t = TauCeti.qPochhammerInf x q * qPochhammerInf₂ (t * x) q t := by
  rw [qPochhammerInf₂_comm x hq ht, qPochhammerInf₂_eq_mul_shift_left x ht hq,
    qPochhammerInf₂_comm (t * x) ht hq]

/-- Vanishing at $x = 1$: $(1; q, t)_\infty = 0$ for `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem qPochhammerInf₂_one_left {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₂ 1 q t = 0 := by
  rw [qPochhammerInf₂_eq_mul_shift_left 1 hq ht, TauCeti.qPochhammerInf_one_left, zero_mul]

/-- Nonvanishing criterion: for `‖q‖ < 1` and `‖t‖ < 1`, if $x q^m t^n \ne 1$ for all
$m, n \in \mathbb{N}$, then $(x; q, t)_\infty \ne 0$. -/
theorem qPochhammerInf₂_ne_zero {x q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hx : ∀ m n : ℕ, x * q ^ m * t ^ n ≠ 1) : qPochhammerInf₂ x q t ≠ 0 := by
  rw [qPochhammerInf₂_eq_tprod_prod x hq ht]
  have hsum : Summable fun p : ℕ × ℕ ↦ ‖-(x * q ^ p.1 * t ^ p.2)‖ := by
    simpa only [norm_neg] using summable_norm_mul_pow_mul_pow x hq ht
  have hne := tprod_one_add_ne_zero_of_summable (f := fun p : ℕ × ℕ ↦ -(x * q ^ p.1 * t ^ p.2))
    (fun p h ↦ hx p.1 p.2 (by linear_combination -h)) hsum
  simpa only [← sub_eq_add_neg] using hne

/-- Exact zero locus of the double $q$-Pochhammer product: for `‖q‖ < 1` and `‖t‖ < 1`,
$(x; q, t)_\infty = 0$ if and only if $x q^m t^n = 1$ for some $m, n \in \mathbb{N}$. -/
theorem qPochhammerInf₂_eq_zero_iff {x q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₂ x q t = 0 ↔ ∃ m n : ℕ, x * q ^ m * t ^ n = 1 := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact qPochhammerInf₂_ne_zero hq ht hne h0
  · rintro ⟨m, n, hmn⟩
    rw [qPochhammerInf₂_eq_tprod_prod x hq ht]
    exact tprod_eq_zero_of_multipliable_of_eq_zero
      (multipliable_one_sub_mul_pow_mul_pow x hq ht) (i₀ := (m, n)) (sub_eq_zero.mpr hmn.symm)

/-- For `‖q‖ < 1`, `‖t‖ < 1`, and `‖x‖ < 1`, the double $q$-Pochhammer product $(x; q, t)_\infty$
is nonzero. -/
theorem qPochhammerInf₂_ne_zero_of_norm_lt_one {x q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hx : ‖x‖ < 1) : qPochhammerInf₂ x q t ≠ 0 := by
  refine qPochhammerInf₂_ne_zero hq ht fun m n hmn ↦ ?_
  have hlt : ‖x * q ^ m * t ^ n‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hqle : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have htle : ‖t‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg t) ht.le
    calc ‖x‖ * ‖q‖ ^ m * ‖t‖ ^ n ≤ ‖x‖ * 1 * 1 := by gcongr
      _ < 1 := by simpa using hx
  rw [hmn, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Exponential norm bound for the double $q$-Pochhammer product:
`‖(x; q, t)_∞‖ ≤ exp (‖x‖ / ((1 - ‖q‖) (1 - ‖t‖)))` for `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem norm_qPochhammerInf₂_le (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    ‖qPochhammerInf₂ x q t‖ ≤ Real.exp (‖x‖ / ((1 - ‖q‖) * (1 - ‖t‖))) := by
  rw [qPochhammerInf₂_eq_tprod_prod x hq ht]
  have h := TauCeti.norm_tprod_one_add_le_exp_tsum
    (f := fun p : ℕ × ℕ ↦ -(x * q ^ p.1 * t ^ p.2))
    (by simpa only [norm_neg] using summable_norm_mul_pow_mul_pow x hq ht)
  simpa only [← sub_eq_add_neg, norm_neg, tsum_norm_mul_pow_mul_pow x hq ht] using h

/-- Exponential distance-from-one bound for the double $q$-Pochhammer product:
`‖(x; q, t)_∞ - 1‖ ≤ exp (‖x‖ / ((1 - ‖q‖) (1 - ‖t‖))) - 1` for `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem norm_qPochhammerInf₂_sub_one_le (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    ‖qPochhammerInf₂ x q t - 1‖ ≤ Real.exp (‖x‖ / ((1 - ‖q‖) * (1 - ‖t‖))) - 1 := by
  rw [qPochhammerInf₂_eq_tprod_prod x hq ht]
  have h := TauCeti.norm_tprod_one_add_sub_one_le
    (f := fun p : ℕ × ℕ ↦ -(x * q ^ p.1 * t ^ p.2))
    (by simpa only [norm_neg] using summable_norm_mul_pow_mul_pow x hq ht)
  simpa only [← sub_eq_add_neg, norm_neg, tsum_norm_mul_pow_mul_pow x hq ht] using h

/-- For `‖q‖ < 1` and `‖t‖ < 1`, the map $x \mapsto (x; q, t)_\infty$ is an entire function
on $\mathbb{C}$. -/
theorem differentiable_qPochhammerInf₂ {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Differentiable ℂ fun x : ℂ ↦ qPochhammerInf₂ x q t := by
  refine differentiableOn_univ.mp ?_
  have hloc : HasProdLocallyUniformlyOn
      (fun (m : ℕ) (x : ℂ) ↦ 1 + (TauCeti.qPochhammerInf (x * q ^ m) t - 1))
      (fun x : ℂ ↦ ∏' m : ℕ, (1 + (TauCeti.qPochhammerInf (x * q ^ m) t - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun S _ hS ↦ ?_
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn continuousOn_id
    set M₀ : ℝ := max M 0
    have hM₀ : 0 ≤ M₀ := le_max_right M 0
    have h1t : 0 < 1 - ‖t‖ := sub_pos.mpr ht
    set C : ℝ := (M₀ / (1 - ‖t‖)) * Real.exp (M₀ / (1 - ‖t‖))
    have hsumC : Summable fun m : ℕ ↦ C * ‖q‖ ^ m :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
    refine hsumC.hasProdUniformlyOn_nat_one_add
      hS (.of_forall fun m x hx ↦ ?_) fun m ↦ by
        have hdiff : Continuous fun x : ℂ ↦ TauCeti.qPochhammerInf (x * q ^ m) t :=
          (TauCeti.continuous_qPochhammerInf_left ht).comp (continuous_id.mul continuous_const)
        exact (hdiff.sub continuous_const).continuousOn
    have hxM : ‖x‖ ≤ M₀ := (hM x hx).trans (le_max_left M 0)
    have hqm : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have hu_le : ‖x * q ^ m‖ / (1 - ‖t‖) ≤ M₀ / (1 - ‖t‖) := by
      rw [norm_mul, norm_pow]
      gcongr
      calc ‖x‖ * ‖q‖ ^ m ≤ M₀ * 1 := by gcongr
        _ = M₀ := mul_one M₀
    calc ‖TauCeti.qPochhammerInf (x * q ^ m) t - 1‖
        ≤ Real.exp (‖x * q ^ m‖ / (1 - ‖t‖)) - 1 := norm_qPochhammerInf_sub_one_le ht _
      _ ≤ (‖x * q ^ m‖ / (1 - ‖t‖)) * Real.exp (‖x * q ^ m‖ / (1 - ‖t‖)) :=
          real_exp_sub_one_le_mul_exp _
      _ ≤ ((M₀ * ‖q‖ ^ m) / (1 - ‖t‖)) * Real.exp (M₀ / (1 - ‖t‖)) := by
          gcongr
          rw [norm_mul, norm_pow]
          gcongr
      _ = C * ‖q‖ ^ m := by simp only [C]; ring
  have hdiff := hloc.differentiableOn (.of_forall fun s ↦ by
    have hterm : ∀ m : ℕ, DifferentiableOn ℂ
        (fun x : ℂ ↦ 1 + (TauCeti.qPochhammerInf (x * q ^ m) t - 1)) Set.univ := fun m ↦ by
      simp only [add_sub_cancel]
      exact ((TauCeti.differentiable_qPochhammerInf_left ht).comp
        (differentiable_id.mul_const (q ^ m))).differentiableOn
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun m _ ↦ hterm m) isOpen_univ
  simpa only [add_sub_cancel, qPochhammerInf₂_def] using hdiff

/-- For `‖q‖ < 1` and `‖t‖ < 1`, the map $x \mapsto (x; q, t)_\infty$ is continuous on
$\mathbb{C}$. -/
theorem continuous_qPochhammerInf₂ {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Continuous fun x : ℂ ↦ qPochhammerInf₂ x q t :=
  (differentiable_qPochhammerInf₂ hq ht).continuous

end DoubleQPochhammer

/-! ### Triple q-Pochhammer product -/

section TripleQPochhammer

private theorem summable_norm_mul_pow_triple (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    Summable fun idx : ℕ × ℕ × ℕ ↦ ‖x * p ^ idx.1 * q ^ idx.2.1 * t ^ idx.2.2‖ := by
  have hqt : Summable fun mn : ℕ × ℕ ↦ ‖q‖ ^ mn.1 * ‖t‖ ^ mn.2 :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg t) ht)
      (fun _ ↦ pow_nonneg (norm_nonneg q) _) (fun _ ↦ pow_nonneg (norm_nonneg t) _)
  have hpqt : Summable fun idx : ℕ × ℕ × ℕ ↦ ‖p‖ ^ idx.1 * (‖q‖ ^ idx.2.1 * ‖t‖ ^ idx.2.2) :=
    (summable_geometric_of_lt_one (norm_nonneg p) hp).mul_of_nonneg hqt
      (fun _ ↦ pow_nonneg (norm_nonneg p) _)
      (fun mn ↦ mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg t) _))
  refine (hpqt.mul_left ‖x‖).congr fun idx ↦ ?_
  simp [norm_pow, mul_assoc]

/-- The triple infinite $q$-Pochhammer product
$(x; p, q, t)_\infty = \prod_{l=0}^\infty (x p^l; q, t)_\infty =
\prod_{l, m, n \ge 0} (1 - x p^l q^m t^n)$, convergent for `‖p‖ < 1`, `‖q‖ < 1`, and
`‖t‖ < 1`. -/
noncomputable def qPochhammerInf₃ (x p q t : ℂ) : ℂ :=
  ∏' l : ℕ, qPochhammerInf₂ (x * p ^ l) q t

/-- Defining iterated-product formula for `qPochhammerInf₃`. -/
theorem qPochhammerInf₃_def (x p q t : ℂ) :
    qPochhammerInf₃ x p q t = ∏' l : ℕ, qPochhammerInf₂ (x * p ^ l) q t :=
  rfl

/-- Evaluating the triple $q$-Pochhammer product at $x = 0$ gives $(0; p, q, t)_\infty = 1$. -/
@[simp, grind =]
theorem qPochhammerInf₃_zero_left (p q t : ℂ) : qPochhammerInf₃ 0 p q t = 1 := by
  simp [qPochhammerInf₃_def]

/-- Specializing $p = 0$ collapses $(x; 0, q, t)_\infty$ to $(x; q, t)_\infty$. -/
@[simp, grind =]
theorem qPochhammerInf₃_zero_first (x q t : ℂ) :
    qPochhammerInf₃ x 0 q t = qPochhammerInf₂ x q t := by
  rw [qPochhammerInf₃_def, tprod_eq_zero_mul' (by simp)]
  simp

/-- For `‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`, the triple product
$\prod_{l, m, n \ge 0} (1 - x p^l q^m t^n)$ converges. -/
theorem multipliable_one_sub_mul_pow_triple (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    Multipliable fun idx : ℕ × ℕ × ℕ ↦ 1 - x * p ^ idx.1 * q ^ idx.2.1 * t ^ idx.2.2 :=
  multipliable_one_sub_of_summable (summable_norm_mul_pow_triple x hp hq ht)

/-- For `‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`, the outer product
$\prod_{l=0}^\infty (x p^l; q, t)_\infty$ converges. -/
theorem multipliable_qPochhammerInf₂_mul_pow (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    Multipliable fun l : ℕ ↦ qPochhammerInf₂ (x * p ^ l) q t := by
  have h := (multipliable_one_sub_mul_pow_triple x hp hq ht).hasProd.prod_fiberwise
    (g := fun l : ℕ ↦ qPochhammerInf₂ (x * p ^ l) q t) fun l ↦ by
      rw [qPochhammerInf₂_eq_tprod_prod (x * p ^ l) hq ht]
      exact (multipliable_one_sub_mul_pow_mul_pow (x * p ^ l) hq ht).hasProd
  exact h.multipliable

/-- Triple-product representation
$(x; p, q, t)_\infty = \prod_{(l, m, n) \in \mathbb{N}^3} (1 - x p^l q^m t^n)$ for
`‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`. -/
theorem qPochhammerInf₃_eq_tprod_prod (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t =
      ∏' idx : ℕ × ℕ × ℕ, (1 - x * p ^ idx.1 * q ^ idx.2.1 * t ^ idx.2.2) := by
  have h := (multipliable_one_sub_mul_pow_triple x hp hq ht).tprod_prod' fun l ↦
    multipliable_one_sub_mul_pow_mul_pow (x * p ^ l) hq ht
  rw [h, qPochhammerInf₃_def]
  exact tprod_congr fun l ↦ qPochhammerInf₂_eq_tprod_prod (x * p ^ l) hq ht

/-- Transposition symmetry $(x; p, q, t)_\infty = (x; p, t, q)_\infty$ in the last two bases. -/
theorem qPochhammerInf₃_comm_right (x : ℂ) {p q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t = qPochhammerInf₃ x p t q := by
  rw [qPochhammerInf₃_def, qPochhammerInf₃_def]
  exact tprod_congr fun l ↦ qPochhammerInf₂_comm (x * p ^ l) hq ht

/-- Transposition symmetry $(x; p, q, t)_\infty = (x; q, p, t)_\infty$ in the first two bases. -/
theorem qPochhammerInf₃_comm_left (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t = qPochhammerInf₃ x q p t := by
  rw [qPochhammerInf₃_eq_tprod_prod x hp hq ht, qPochhammerInf₃_eq_tprod_prod x hq hp ht]
  let e : (ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ) :=
    { toFun := fun idx ↦ (idx.2.1, idx.1, idx.2.2)
      invFun := fun idx ↦ (idx.2.1, idx.1, idx.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← e.tprod_eq]
  exact tprod_congr fun ⟨l, m, n⟩ ↦ by simp only [e, Equiv.coe_fn_mk]; ring

/-- Transposition symmetry $(x; p, q, t)_\infty = (x; t, q, p)_\infty$ in the outer two bases. -/
theorem qPochhammerInf₃_comm_outer (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t = qPochhammerInf₃ x t q p := by
  rw [qPochhammerInf₃_comm_left x hp hq ht, qPochhammerInf₃_comm_right x hp ht,
    qPochhammerInf₃_comm_left x hq ht hp]

/-- First-base shift law $(x; p, q, t)_\infty = (x; q, t)_\infty (p x; p, q, t)_\infty$. -/
theorem qPochhammerInf₃_eq_mul_shift_first (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t = qPochhammerInf₂ x q t * qPochhammerInf₃ (p * x) p q t := by
  rw [qPochhammerInf₃_def, qPochhammerInf₃_def]
  have hshift : Multipliable fun l : ℕ ↦ qPochhammerInf₂ (x * p ^ (l + 1)) q t := by
    refine (multipliable_qPochhammerInf₂_mul_pow (p * x) hp hq ht).congr fun l ↦ ?_
    ring_nf
  rw [tprod_eq_zero_mul' hshift, pow_zero, mul_one]
  congr 1
  exact tprod_congr fun l ↦ by ring_nf

/-- Second-base shift law $(x; p, q, t)_\infty = (x; p, t)_\infty (q x; p, q, t)_\infty$. -/
theorem qPochhammerInf₃_eq_mul_shift_second (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t = qPochhammerInf₂ x p t * qPochhammerInf₃ (q * x) p q t := by
  rw [qPochhammerInf₃_comm_left x hp hq ht, qPochhammerInf₃_eq_mul_shift_first x hq hp ht,
    qPochhammerInf₃_comm_left (q * x) hq hp ht]

/-- Third-base shift law $(x; p, q, t)_\infty = (x; p, q)_\infty (t x; p, q, t)_\infty$. -/
theorem qPochhammerInf₃_eq_mul_shift_third (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t = qPochhammerInf₂ x p q * qPochhammerInf₃ (t * x) p q t := by
  rw [qPochhammerInf₃_comm_outer x hp hq ht, qPochhammerInf₃_eq_mul_shift_first x ht hq hp,
    qPochhammerInf₂_comm x hq hp, qPochhammerInf₃_comm_outer (t * x) ht hq hp]

/-- Vanishing at $x = 1$: $(1; p, q, t)_\infty = 0$ for `‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`. -/
theorem qPochhammerInf₃_one_left {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₃ 1 p q t = 0 := by
  rw [qPochhammerInf₃_eq_mul_shift_first 1 hp hq ht, qPochhammerInf₂_one_left hq ht, zero_mul]

/-- Nonvanishing criterion for the triple $q$-Pochhammer product: if $x p^l q^m t^n \ne 1$ for
all $l, m, n \in \mathbb{N}$, then $(x; p, q, t)_\infty \ne 0$. -/
theorem qPochhammerInf₃_ne_zero {x p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hx : ∀ l m n : ℕ, x * p ^ l * q ^ m * t ^ n ≠ 1) : qPochhammerInf₃ x p q t ≠ 0 := by
  rw [qPochhammerInf₃_eq_tprod_prod x hp hq ht]
  have hsum : Summable fun idx : ℕ × ℕ × ℕ ↦ ‖-(x * p ^ idx.1 * q ^ idx.2.1 * t ^ idx.2.2)‖ := by
    simpa only [norm_neg] using summable_norm_mul_pow_triple x hp hq ht
  have hne := tprod_one_add_ne_zero_of_summable
    (f := fun idx : ℕ × ℕ × ℕ ↦ -(x * p ^ idx.1 * q ^ idx.2.1 * t ^ idx.2.2))
    (fun idx h ↦ hx idx.1 idx.2.1 idx.2.2 (by linear_combination -h)) hsum
  simpa only [← sub_eq_add_neg] using hne

/-- Exact zero locus of the triple $q$-Pochhammer product: for `‖p‖ < 1`, `‖q‖ < 1`, and
`‖t‖ < 1`, $(x; p, q, t)_\infty = 0$ if and only if $x p^l q^m t^n = 1$ for some
$l, m, n \in \mathbb{N}$. -/
theorem qPochhammerInf₃_eq_zero_iff {x p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    qPochhammerInf₃ x p q t = 0 ↔ ∃ l m n : ℕ, x * p ^ l * q ^ m * t ^ n = 1 := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact qPochhammerInf₃_ne_zero hp hq ht hne h0
  · rintro ⟨l, m, n, hlmn⟩
    rw [qPochhammerInf₃_eq_tprod_prod x hp hq ht]
    exact tprod_eq_zero_of_multipliable_of_eq_zero
      (multipliable_one_sub_mul_pow_triple x hp hq ht) (i₀ := (l, m, n))
      (sub_eq_zero.mpr hlmn.symm)

/-- For `‖p‖ < 1`, `‖q‖ < 1`, `‖t‖ < 1`, and `‖x‖ < 1`, the triple $q$-Pochhammer product
$(x; p, q, t)_\infty$ is nonzero. -/
theorem qPochhammerInf₃_ne_zero_of_norm_lt_one {x p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) (hx : ‖x‖ < 1) : qPochhammerInf₃ x p q t ≠ 0 := by
  refine qPochhammerInf₃_ne_zero hp hq ht fun l m n hlmn ↦ ?_
  have hlt : ‖x * p ^ l * q ^ m * t ^ n‖ < 1 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hple : ‖p‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg p) hp.le
    have hqle : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have htle : ‖t‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg t) ht.le
    calc ‖x‖ * ‖p‖ ^ l * ‖q‖ ^ m * ‖t‖ ^ n ≤ ‖x‖ * 1 * 1 * 1 := by gcongr
      _ < 1 := by simpa using hx
  rw [hlmn, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- For `‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`, the map $x \mapsto (x; p, q, t)_\infty$ is an entire
function on $\mathbb{C}$. -/
theorem differentiable_qPochhammerInf₃ {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Differentiable ℂ fun x : ℂ ↦ qPochhammerInf₃ x p q t := by
  refine differentiableOn_univ.mp ?_
  have hloc : HasProdLocallyUniformlyOn
      (fun (l : ℕ) (x : ℂ) ↦ 1 + (qPochhammerInf₂ (x * p ^ l) q t - 1))
      (fun x : ℂ ↦ ∏' l : ℕ, (1 + (qPochhammerInf₂ (x * p ^ l) q t - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun S _ hS ↦ ?_
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn continuousOn_id
    set M₀ : ℝ := max M 0
    have hM₀ : 0 ≤ M₀ := le_max_right M 0
    set D : ℝ := (1 - ‖q‖) * (1 - ‖t‖)
    have hD : 0 < D := mul_pos (sub_pos.mpr hq) (sub_pos.mpr ht)
    set C : ℝ := (M₀ / D) * Real.exp (M₀ / D)
    have hsumC : Summable fun l : ℕ ↦ C * ‖p‖ ^ l :=
      (summable_geometric_of_lt_one (norm_nonneg p) hp).mul_left C
    refine hsumC.hasProdUniformlyOn_nat_one_add
      hS (.of_forall fun l x hx ↦ ?_) fun l ↦ by
        have hdiff : Continuous fun x : ℂ ↦ qPochhammerInf₂ (x * p ^ l) q t :=
          (continuous_qPochhammerInf₂ hq ht).comp (continuous_id.mul continuous_const)
        exact (hdiff.sub continuous_const).continuousOn
    have hxM : ‖x‖ ≤ M₀ := (hM x hx).trans (le_max_left M 0)
    have hpl : ‖p‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg p) hp.le
    have hu_le : ‖x * p ^ l‖ / D ≤ M₀ / D := by
      rw [norm_mul, norm_pow]
      gcongr
      calc ‖x‖ * ‖p‖ ^ l ≤ M₀ * 1 := by gcongr
        _ = M₀ := mul_one M₀
    calc ‖qPochhammerInf₂ (x * p ^ l) q t - 1‖
        ≤ Real.exp (‖x * p ^ l‖ / D) - 1 := norm_qPochhammerInf₂_sub_one_le _ hq ht
      _ ≤ (‖x * p ^ l‖ / D) * Real.exp (‖x * p ^ l‖ / D) := real_exp_sub_one_le_mul_exp _
      _ ≤ ((M₀ * ‖p‖ ^ l) / D) * Real.exp (M₀ / D) := by
          gcongr
          rw [norm_mul, norm_pow]
          gcongr
      _ = C * ‖p‖ ^ l := by simp only [C]; ring
  have hdiff := hloc.differentiableOn (.of_forall fun s ↦ by
    have hterm : ∀ l : ℕ, DifferentiableOn ℂ
        (fun x : ℂ ↦ 1 + (qPochhammerInf₂ (x * p ^ l) q t - 1)) Set.univ := fun l ↦ by
      simp only [add_sub_cancel]
      exact ((differentiable_qPochhammerInf₂ hq ht).comp
        (differentiable_id.mul_const (p ^ l))).differentiableOn
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd fun l _ ↦ hterm l) isOpen_univ
  simpa only [add_sub_cancel, qPochhammerInf₃_def] using hdiff

/-- For `‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`, the map $x \mapsto (x; p, q, t)_\infty$ is
continuous on $\mathbb{C}$. -/
theorem continuous_qPochhammerInf₃ {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    Continuous fun x : ℂ ↦ qPochhammerInf₃ x p q t :=
  (differentiable_qPochhammerInf₃ hp hq ht).continuous

end TripleQPochhammer

/-! ### Multiplicative Jacobi theta product -/

section JacobiThetaProd

/-- The multiplicative Jacobi theta product
$\Theta_p(z) = \theta_p(z) \prod_{n=1}^\infty (1 - p^n) =
(z; p)_\infty (p z^{-1}; p)_\infty (p; p)_\infty$, built directly on `TauCeti.qTheta`. -/
noncomputable def jacobiThetaProd (p z : ℂ) : ℂ :=
  TauCeti.qTheta p z * ∏' n : ℕ, (1 - p ^ (n + 1))

/-- Defining product formula for `jacobiThetaProd`. -/
theorem jacobiThetaProd_def (p z : ℂ) :
    jacobiThetaProd p z = TauCeti.qTheta p z * ∏' n : ℕ, (1 - p ^ (n + 1)) :=
  rfl

/-- The multiplicative Jacobi theta product vanishes at $z = 1$. -/
@[simp, grind =]
theorem jacobiThetaProd_one (p : ℂ) : jacobiThetaProd p 1 = 0 := by
  simp [jacobiThetaProd_def]

/-- At nome $p = 0$, $\Theta_0(z) = 1 - z$. -/
@[simp, grind =]
theorem jacobiThetaProd_zero_left (z : ℂ) : jacobiThetaProd 0 z = 1 - z := by
  simp [jacobiThetaProd_def, TauCeti.qTheta_def]

/-- Triple $q$-Pochhammer factorization
$\Theta_p(z) = (z; p)_\infty (p z^{-1}; p)_\infty (p; p)_\infty$ for `‖p‖ < 1`. -/
theorem jacobiThetaProd_eq_qPochhammerInf_mul {p : ℂ} (hp : ‖p‖ < 1) (z : ℂ) :
    jacobiThetaProd p z =
      TauCeti.qPochhammerInf z p * TauCeti.qPochhammerInf (p * z⁻¹) p *
        TauCeti.qPochhammerInf p p := by
  rw [jacobiThetaProd_def, TauCeti.qTheta_eq_qPochhammerInf_mul hp z]
  congr 1
  rw [← tprod_one_sub_mul_pow_eq_qPochhammerInf hp p]
  exact tprod_congr fun n ↦ by rw [pow_succ']

/-- Multiplicative quasi-periodicity $\Theta_p(p z) = -z^{-1} \Theta_p(z)$ for
$0 < \lVert p \rVert < 1$ and $z \ne 0$. -/
theorem jacobiThetaProd_mul_left {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    jacobiThetaProd p (p * z) = -z⁻¹ * jacobiThetaProd p z := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def, TauCeti.qTheta_mul_left hp hp₀ hz, mul_assoc]

/-- Inversion law $\Theta_p(z^{-1}) = -z^{-1} \Theta_p(z)$ for $z \ne 0$. -/
theorem jacobiThetaProd_inv (p : ℂ) {z : ℂ} (hz : z ≠ 0) :
    jacobiThetaProd p z⁻¹ = -z⁻¹ * jacobiThetaProd p z := by
  rw [jacobiThetaProd_def, jacobiThetaProd_def, TauCeti.qTheta_def, TauCeti.qTheta_def]
  have hprod : (∏' n : ℕ, (1 - p ^ (n + 1) * z⁻¹) * (1 - p ^ (n + 1) * z⁻¹⁻¹)) =
      ∏' n : ℕ, (1 - p ^ (n + 1) * z) * (1 - p ^ (n + 1) * z⁻¹) :=
    tprod_congr fun n ↦ by rw [inv_inv, mul_comm]
  rw [hprod]
  have hfac : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by
    field_simp [hz]
    ring
  rw [hfac]
  ring

/-- Reflection symmetry $\Theta_p(p z^{-1}) = \Theta_p(z)$ for $0 < \lVert p \rVert < 1$ and
$z \ne 0$. -/
theorem jacobiThetaProd_mul_inv {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    jacobiThetaProd p (p * z⁻¹) = jacobiThetaProd p z := by
  rw [jacobiThetaProd_mul_left hp hp₀ (inv_ne_zero hz), inv_inv, jacobiThetaProd_inv p hz]
  field_simp [hz]

/-- Vanishing at integral powers of the nome: $\Theta_p(p^k) = 0$ for `‖p‖ < 1`, $p \ne 0$, and
$k \in \mathbb{Z}$. -/
theorem jacobiThetaProd_zpow {p : ℂ} (hp : ‖p‖ < 1) (hp₀ : p ≠ 0) (k : ℤ) :
    jacobiThetaProd p (p ^ k) = 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hp₀, mul_comm,
      jacobiThetaProd_mul_left hp hp₀ (zpow_ne_zero _ hp₀), ih, mul_zero]
  | pred k ih =>
    have hstep := jacobiThetaProd_mul_left hp hp₀ (zpow_ne_zero (-(k : ℤ) - 1) hp₀)
    have hmul : p * p ^ (-(k : ℤ) - 1) = p ^ (-(k : ℤ)) := by
      rw [← zpow_one_add₀ hp₀]
      congr 1
      ring
    rw [hmul, ih] at hstep
    exact (mul_eq_zero.mp hstep.symm).resolve_left
      (neg_ne_zero.mpr (inv_ne_zero (zpow_ne_zero _ hp₀)))

/-- Exact zero locus of the multiplicative Jacobi theta product: for `‖p‖ < 1` and $z \ne 0$,
$\Theta_p(z) = 0$ if and only if $z = p^k$ for some $k \in \mathbb{Z}$. -/
theorem jacobiThetaProd_eq_zero_iff {p : ℂ} (hp : ‖p‖ < 1) {z : ℂ} (hz : z ≠ 0) :
    jacobiThetaProd p z = 0 ↔ ∃ k : ℤ, z = p ^ k := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact mul_ne_zero (TauCeti.qTheta_ne_zero hp hne) (TauCeti.tprod_one_sub_pow_ne_zero hp) h0
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne p 0 with rfl | hp₀
    · rcases eq_or_ne k 0 with rfl | hk
      · simp
      · exfalso
        exact hz (zero_zpow k hk)
    · exact jacobiThetaProd_zpow hp hp₀ k

/-- For `‖p‖ < 1`, the multiplicative Jacobi theta product $z \mapsto \Theta_p(z)$ is holomorphic
on $\mathbb{C} \setminus \{0\}$. -/
theorem differentiableOn_jacobiThetaProd {p : ℂ} (hp : ‖p‖ < 1) :
    DifferentiableOn ℂ (jacobiThetaProd p) {0}ᶜ :=
  (TauCeti.differentiableOn_qTheta hp).mul (differentiableOn_const _)

open Complex in
open scoped Real in
/-- For `‖p‖ < 1`, the map $z \mapsto \Theta_p(e^{2\pi i z})$ is entire on $\mathbb{C}$. -/
theorem differentiable_jacobiThetaProd_exp {p : ℂ} (hp : ‖p‖ < 1) :
    Differentiable ℂ fun z : ℂ ↦ jacobiThetaProd p (cexp (2 * π * I * z)) :=
  (TauCeti.differentiable_qTheta_exp hp).mul_const _

/-- For `‖p‖ < 1`, $\Theta_p$ has a simple zero at $z = 1$ with derivative
$-(\prod_{n=1}^\infty (1 - p^n))^3$. -/
theorem hasDerivAt_jacobiThetaProd_one {p : ℂ} (hp : ‖p‖ < 1) :
    HasDerivAt (jacobiThetaProd p) (-(∏' n : ℕ, (1 - p ^ (n + 1))) ^ 3) 1 := by
  have h := (TauCeti.hasDerivAt_qTheta_one hp).mul_const (∏' n : ℕ, (1 - p ^ (n + 1)))
  rw [show -(∏' n : ℕ, (1 - p ^ (n + 1))) ^ 3 =
      -(∏' n : ℕ, (1 - p ^ (n + 1))) ^ 2 * ∏' n : ℕ, (1 - p ^ (n + 1)) by ring]
  exact h

end JacobiThetaProd

/-! ### Ruijsenaars double and triple elliptic gamma functions -/

section EllipticGammaFunctions

/-- The Ruijsenaars double elliptic gamma function
$\Gamma(x; q, t) = (q t x^{-1}; q, t)_\infty / (x; q, t)_\infty$, defined for `‖q‖ < 1` and
`‖t‖ < 1`. -/
noncomputable def ellipticGamma₂ (x q t : ℂ) : ℂ :=
  qPochhammerInf₂ (q * t * x⁻¹) q t / qPochhammerInf₂ x q t

/-- Defining quotient formula for `ellipticGamma₂`. -/
theorem ellipticGamma₂_def (x q t : ℂ) :
    ellipticGamma₂ x q t = qPochhammerInf₂ (q * t * x⁻¹) q t / qPochhammerInf₂ x q t :=
  rfl

/-- Parameter symmetry $\Gamma(x; q, t) = \Gamma(x; t, q)$ for `‖q‖ < 1` and `‖t‖ < 1`. -/
theorem ellipticGamma₂_comm (x : ℂ) {q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    ellipticGamma₂ x q t = ellipticGamma₂ x t q := by
  rw [ellipticGamma₂_def, ellipticGamma₂_def, mul_comm q t, qPochhammerInf₂_comm _ hq ht,
    qPochhammerInf₂_comm x hq ht]

/-- Left-base $q$-difference equation $\Gamma(q x; q, t) = \theta_t(x) \Gamma(x; q, t)$ for
`‖q‖ < 1`, `‖t‖ < 1`, $q \ne 0$, $x \ne 0$, and $(x; q, t)_\infty \ne 0$. -/
theorem ellipticGamma₂_shift_left {x q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (hq₀ : q ≠ 0)
    (hx₀ : x ≠ 0) (hden : qPochhammerInf₂ x q t ≠ 0) :
    ellipticGamma₂ (q * x) q t = TauCeti.qTheta t x * ellipticGamma₂ x q t := by
  have hnum_arg : q * t * (q * x)⁻¹ = t * x⁻¹ := by
    field_simp [hq₀, hx₀]
  have hshift_num : qPochhammerInf₂ (t * x⁻¹) q t =
      TauCeti.qPochhammerInf (t * x⁻¹) t * qPochhammerInf₂ (q * t * x⁻¹) q t := by
    simpa [mul_assoc] using qPochhammerInf₂_eq_mul_shift_left (t * x⁻¹) hq ht
  have hshift_den := qPochhammerInf₂_eq_mul_shift_left x hq ht
  have hxt : TauCeti.qPochhammerInf x t ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hshift_den
    exact hden hshift_den
  have hqx : qPochhammerInf₂ (q * x) q t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hshift_den
    exact hden hshift_den
  rw [ellipticGamma₂_def, ellipticGamma₂_def, hnum_arg, hshift_num,
    TauCeti.qTheta_eq_qPochhammerInf_mul ht x, hshift_den]
  field_simp [hxt, hqx]

/-- Right-base $t$-difference equation $\Gamma(t x; q, t) = \theta_q(x) \Gamma(x; q, t)$ for
`‖q‖ < 1`, `‖t‖ < 1`, $t \ne 0$, $x \ne 0$, and $(x; q, t)_\infty \ne 0$. -/
theorem ellipticGamma₂_shift_right {x q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) (ht₀ : t ≠ 0)
    (hx₀ : x ≠ 0) (hden : qPochhammerInf₂ x q t ≠ 0) :
    ellipticGamma₂ (t * x) q t = TauCeti.qTheta q x * ellipticGamma₂ x q t := by
  rw [ellipticGamma₂_comm (t * x) hq ht, ellipticGamma₂_comm x hq ht]
  exact ellipticGamma₂_shift_left ht hq ht₀ hx₀ (by rwa [qPochhammerInf₂_comm x ht hq])

/-- Reflection identity $\Gamma(q t x^{-1}; q, t) \Gamma(x; q, t) = 1$ whenever $q, t, x \ne 0$
and neither factor has a vanishing denominator. -/
theorem ellipticGamma₂_reflection {x q t : ℂ} (hq₀ : q ≠ 0) (ht₀ : t ≠ 0) (hx₀ : x ≠ 0)
    (h₁ : qPochhammerInf₂ x q t ≠ 0) (h₂ : qPochhammerInf₂ (q * t * x⁻¹) q t ≠ 0) :
    ellipticGamma₂ (q * t * x⁻¹) q t * ellipticGamma₂ x q t = 1 := by
  have hinv : q * t * (q * t * x⁻¹)⁻¹ = x := by
    field_simp [hq₀, ht₀, hx₀]
  rw [ellipticGamma₂_def, ellipticGamma₂_def, hinv, div_mul_div_comm,
    mul_comm (qPochhammerInf₂ x q t), div_self (mul_ne_zero h₂ h₁)]

/-- Nonvanishing of `ellipticGamma₂` when both double $q$-Pochhammer factors are nonzero. -/
theorem ellipticGamma₂_ne_zero {x q t : ℂ} (h₁ : qPochhammerInf₂ x q t ≠ 0)
    (h₂ : qPochhammerInf₂ (q * t * x⁻¹) q t ≠ 0) : ellipticGamma₂ x q t ≠ 0 :=
  div_ne_zero h₂ h₁

/-- The second-order (triple) elliptic gamma function
$\Gamma(x; p, q, t) = (x; p, q, t)_\infty (p q t x^{-1}; p, q, t)_\infty$, matching Konno's
convention and satisfying the shift law $\Gamma(p x; p, q, t) = \Gamma(x; q, t) \Gamma(x; p, q, t)$
for `‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`. -/
noncomputable def ellipticGamma₃ (x p q t : ℂ) : ℂ :=
  qPochhammerInf₃ x p q t * qPochhammerInf₃ (p * q * t * x⁻¹) p q t

/-- Defining product formula for `ellipticGamma₃`. -/
theorem ellipticGamma₃_def (x p q t : ℂ) :
    ellipticGamma₃ x p q t =
      qPochhammerInf₃ x p q t * qPochhammerInf₃ (p * q * t * x⁻¹) p q t :=
  rfl

/-- Transposition symmetry $\Gamma(x; p, q, t) = \Gamma(x; q, p, t)$ in the first two bases. -/
theorem ellipticGamma₃_comm_left (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    ellipticGamma₃ x p q t = ellipticGamma₃ x q p t := by
  rw [ellipticGamma₃_def, ellipticGamma₃_def,
    show p * q * t * x⁻¹ = q * p * t * x⁻¹ by ring,
    qPochhammerInf₃_comm_left x hp hq ht, qPochhammerInf₃_comm_left _ hp hq ht]

/-- Transposition symmetry $\Gamma(x; p, q, t) = \Gamma(x; p, t, q)$ in the last two bases. -/
theorem ellipticGamma₃_comm_right (x : ℂ) {p q t : ℂ} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    ellipticGamma₃ x p q t = ellipticGamma₃ x p t q := by
  rw [ellipticGamma₃_def, ellipticGamma₃_def,
    show p * q * t * x⁻¹ = p * t * q * x⁻¹ by ring,
    qPochhammerInf₃_comm_right x hq ht, qPochhammerInf₃_comm_right _ hq ht]

/-- Transposition symmetry $\Gamma(x; p, q, t) = \Gamma(x; t, q, p)$ in the outer two bases. -/
theorem ellipticGamma₃_comm_outer (x : ℂ) {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1)
    (ht : ‖t‖ < 1) :
    ellipticGamma₃ x p q t = ellipticGamma₃ x t q p := by
  rw [ellipticGamma₃_def, ellipticGamma₃_def,
    show p * q * t * x⁻¹ = t * q * p * x⁻¹ by ring,
    qPochhammerInf₃_comm_outer x hp hq ht, qPochhammerInf₃_comm_outer _ hp hq ht]

/-- First-base shift law $\Gamma(p x; p, q, t) = \Gamma(x; q, t) \Gamma(x; p, q, t)$ for
`‖p‖ < 1`, `‖q‖ < 1`, `‖t‖ < 1`, $p \ne 0$, $x \ne 0$, and $(x; q, t)_\infty \ne 0$. -/
theorem ellipticGamma₃_shift_first {x p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hp₀ : p ≠ 0) (hx₀ : x ≠ 0) (hden : qPochhammerInf₂ x q t ≠ 0) :
    ellipticGamma₃ (p * x) p q t = ellipticGamma₂ x q t * ellipticGamma₃ x p q t := by
  have harg : p * q * t * (p * x)⁻¹ = q * t * x⁻¹ := by
    field_simp [hp₀, hx₀]
  have h₁ := qPochhammerInf₃_eq_mul_shift_first x hp hq ht
  have h₂ : qPochhammerInf₃ (q * t * x⁻¹) p q t =
      qPochhammerInf₂ (q * t * x⁻¹) q t * qPochhammerInf₃ (p * q * t * x⁻¹) p q t := by
    simpa [mul_assoc] using qPochhammerInf₃_eq_mul_shift_first (q * t * x⁻¹) hp hq ht
  rw [ellipticGamma₃_def, ellipticGamma₃_def, ellipticGamma₂_def, harg, h₂, h₁]
  field_simp [hden]

/-- Second-base shift law $\Gamma(q x; p, q, t) = \Gamma(x; p, t) \Gamma(x; p, q, t)$. -/
theorem ellipticGamma₃_shift_second {x p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (hq₀ : q ≠ 0) (hx₀ : x ≠ 0) (hden : qPochhammerInf₂ x p t ≠ 0) :
    ellipticGamma₃ (q * x) p q t = ellipticGamma₂ x p t * ellipticGamma₃ x p q t := by
  rw [ellipticGamma₃_comm_left (q * x) hp hq ht, ellipticGamma₃_comm_left x hp hq ht]
  exact ellipticGamma₃_shift_first hq hp ht hq₀ hx₀ hden

/-- Third-base shift law $\Gamma(t x; p, q, t) = \Gamma(x; p, q) \Gamma(x; p, q, t)$. -/
theorem ellipticGamma₃_shift_third {x p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1)
    (ht₀ : t ≠ 0) (hx₀ : x ≠ 0) (hden : qPochhammerInf₂ x p q ≠ 0) :
    ellipticGamma₃ (t * x) p q t = ellipticGamma₂ x p q * ellipticGamma₃ x p q t := by
  rw [ellipticGamma₃_comm_outer (t * x) hp hq ht, ellipticGamma₃_comm_outer x hp hq ht,
    ellipticGamma₂_comm x hp hq]
  exact ellipticGamma₃_shift_first ht hq hp ht₀ hx₀ (by rwa [qPochhammerInf₂_comm x hq hp])

/-- Reflection symmetry $\Gamma(p q t x^{-1}; p, q, t) = \Gamma(x; p, q, t)$ for
$p, q, t, x \ne 0$. -/
theorem ellipticGamma₃_reflection {x p q t : ℂ} (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (ht₀ : t ≠ 0)
    (hx₀ : x ≠ 0) :
    ellipticGamma₃ (p * q * t * x⁻¹) p q t = ellipticGamma₃ x p q t := by
  have hinv : p * q * t * (p * q * t * x⁻¹)⁻¹ = x := by
    field_simp [hp₀, hq₀, ht₀, hx₀]
  rw [ellipticGamma₃_def, ellipticGamma₃_def, hinv, mul_comm]

/-- Nonvanishing of `ellipticGamma₃` when both triple $q$-Pochhammer factors are nonzero. -/
theorem ellipticGamma₃_ne_zero {x p q t : ℂ} (h₁ : qPochhammerInf₃ x p q t ≠ 0)
    (h₂ : qPochhammerInf₃ (p * q * t * x⁻¹) p q t ≠ 0) : ellipticGamma₃ x p q t ≠ 0 :=
  mul_ne_zero h₁ h₂

/-- For `‖p‖ < 1`, `‖q‖ < 1`, and `‖t‖ < 1`, the triple elliptic gamma function
$x \mapsto \Gamma(x; p, q, t)$ is holomorphic on $\mathbb{C} \setminus \{0\}$. -/
theorem differentiableOn_ellipticGamma₃ {p q t : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    DifferentiableOn ℂ (fun x : ℂ ↦ ellipticGamma₃ x p q t) {0}ᶜ := by
  have h₁ : DifferentiableOn ℂ (fun x : ℂ ↦ qPochhammerInf₃ x p q t) {0}ᶜ :=
    (differentiable_qPochhammerInf₃ hp hq ht).differentiableOn
  have h₂ : DifferentiableOn ℂ (fun x : ℂ ↦ qPochhammerInf₃ (p * q * t * x⁻¹) p q t) {0}ᶜ :=
    (differentiable_qPochhammerInf₃ hp hq ht).comp_differentiableOn
      ((differentiableOn_const (p * q * t)).mul (differentiableOn_inv.mono fun _ h ↦ h))
  exact h₁.mul h₂

end EllipticGammaFunctions

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Concrete non-vacuity and non-tautology witness on $\mathbb{C}$ showing that
$z \mapsto \Theta_{1/2}(z)$ takes both nonzero and zero values on $\mathbb{C} \setminus \{0\}$. -/
theorem exists_jacobiThetaProd_ne_zero_and_eq_zero :
    (∃ z : ℂ, z ≠ 0 ∧ jacobiThetaProd (1 / 2 : ℂ) z ≠ 0) ∧
      (∃ z : ℂ, z ≠ 0 ∧ jacobiThetaProd (1 / 2 : ℂ) z = 0) := by
  refine ⟨⟨-1, by norm_num, ?_⟩, ⟨1, one_ne_zero, jacobiThetaProd_one _⟩⟩
  have hp : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [ne_eq, jacobiThetaProd_eq_zero_iff hp (by norm_num)]
  rintro ⟨k, hk⟩
  have hre : ((-1 : ℂ)).re = ((1 / 2 : ℂ) ^ k).re := congrArg Complex.re hk
  have hpos : 0 < ((1 / 2 : ℝ) ^ k) := zpow_pos (by norm_num) k
  have hcast : ((1 / 2 : ℂ) ^ k) = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith

/-- Concrete non-vacuity and non-tautology witness on $\mathbb{C}$ showing that
$x \mapsto \Gamma(x; 1/2, 1/2)$ takes both nonzero and zero values on
$\mathbb{C} \setminus \{0\}$. -/
theorem exists_ellipticGamma₂_ne_zero_and_eq_zero :
    (∃ x : ℂ, x ≠ 0 ∧ ellipticGamma₂ x (1 / 2 : ℂ) (1 / 2) ≠ 0) ∧
      (∃ x : ℂ, x ≠ 0 ∧ ellipticGamma₂ x (1 / 2 : ℂ) (1 / 2) = 0) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨⟨1 / 2, by norm_num, ?_⟩, ⟨1 / 4, by norm_num, ?_⟩⟩
  · have hne : qPochhammerInf₂ (1 / 2 : ℂ) (1 / 2) (1 / 2) ≠ 0 :=
      qPochhammerInf₂_ne_zero_of_norm_lt_one hq hq hq
    rw [ellipticGamma₂_def, show (1 / 2 : ℂ) * (1 / 2) * (1 / 2)⁻¹ = 1 / 2 by norm_num,
      div_self hne]
    exact one_ne_zero
  · rw [ellipticGamma₂_def, show (1 / 2 : ℂ) * (1 / 2) * (1 / 4)⁻¹ = 1 by norm_num,
      qPochhammerInf₂_one_left hq hq, zero_div]

/-- Concrete non-vacuity and non-tautology witness on $\mathbb{C}$ showing that
$x \mapsto \Gamma(x; 1/2, 1/2, 1/2)$ takes both nonzero and zero values on
$\mathbb{C} \setminus \{0\}$. -/
theorem exists_ellipticGamma₃_ne_zero_and_eq_zero :
    (∃ x : ℂ, x ≠ 0 ∧ ellipticGamma₃ x (1 / 2 : ℂ) (1 / 2) (1 / 2) ≠ 0) ∧
      (∃ x : ℂ, x ≠ 0 ∧ ellipticGamma₃ x (1 / 2 : ℂ) (1 / 2) (1 / 2) = 0) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨⟨1 / 2, by norm_num, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩
  · refine ellipticGamma₃_ne_zero (qPochhammerInf₃_ne_zero_of_norm_lt_one hq hq hq hq) ?_
    refine qPochhammerInf₃_ne_zero_of_norm_lt_one hq hq hq ?_
    norm_num
  · rw [ellipticGamma₃_def, qPochhammerInf₃_one_left hq hq hq, zero_mul]

end Witnesses

end EllipticGamma
