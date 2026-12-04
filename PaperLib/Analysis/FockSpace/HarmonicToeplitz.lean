module

public import PaperLib.Analysis.FockSpace.Toeplitz

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Infinite-Order Differential Operators and Harmonic Fock Toeplitz Representations

This module develops infinite-order differential operators $G(D)h(z) = \sum_{n=0}^\infty
\frac{G^{(n)}(0)}{n!} h^{(n)}(z)$ on the one-variable exponential-type spaces $E_r^{(1)}$ and
$H(1)$, and proves the differential representation $T_{f + \overline{g}} h = f h + g^*(D) h$ for
Fock Toeplitz operators with harmonic exponential-type symbols $f + \overline{g}$
(`f, g, h ∈ H(1)`), together with the non-injectivity witness $T_{\overline{z}} h = h'$
($T_{\overline{z}} 1 = 0$) on the dense invariant subspace $\mathcal{H}(\mathbb{C})$.

## Main declarations

- `Complex.infOrderDiff`, `Complex.infOrderDiff_def`, `Complex.infOrderDiff_apply`,
  `Complex.infOrderDiff_conjMirror_apply`: infinite-order differential operator $G(D)h$ and its
  conjugate-mirror specialization $g^*(D)h$.
- `Complex.iteratedDeriv_infOrderDiff`, `Complex.differentiable_infOrderDiff`,
  `Complex.hasFiniteDerivTypeNorm1_infOrderDiff`, `Complex.derivTypeNorm1_infOrderDiff_le`,
  `Complex.derivTypeNorm1_infOrderDiff_conjMirror_le`, `Complex.isExponentialType1_infOrderDiff`,
  `Complex.infOrderDiff_sub_left`, `Complex.infOrderDiff_conjMirror_taylorPoly1`: term-by-term
  differentiation, closure in $E_r^{(1)}$ and $H(1)$, and the quantitative bound
  `derivTypeNorm1 r (infOrderDiff G h) ≤ exp (r * s) * derivTypeNorm1 s G * derivTypeNorm1 r h`.
- `Complex.fockToeplitz_conj_pow_eq_iteratedDeriv`, `Complex.fockToeplitz_conj_eq_infOrderDiff`,
  `Complex.fockToeplitz_harmonic_eq`, `Complex.fockToeplitzInvariantLM_harmonic_eq`,
  `Complex.fockToeplitz_conj_id_eq_deriv`, `Complex.fockToeplitz_conj_id_const_one`:
  co-analytic monomial and harmonic Toeplitz differential representations and Remark witness.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

private local instance instFactZeroLtOneHarmonic : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### 1. Infinite-Order Differential Operators on `E_r^{(1)}` and `H(1)` -/

section InfOrderDiff

/-- Infinite-order differential operator $G(D)h(z) = \sum_{n=0}^\infty \frac{G^{(n)}(0)}{n!}
h^{(n)}(z)$ on functions `G, h : ℂ → ℂ`. -/
def infOrderDiff (G h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv n h z

/-- Definitional unfolding of `Complex.infOrderDiff`. -/
theorem infOrderDiff_def (G h : ℂ → ℂ) :
    infOrderDiff G h = fun z ↦
      ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv n h z := rfl

/-- Evaluation formula for `Complex.infOrderDiff`. -/
@[simp, grind =] theorem infOrderDiff_apply (G h : ℂ → ℂ) (z : ℂ) :
    infOrderDiff G h z =
      ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv n h z := rfl

/-- Evaluation of `infOrderDiff (conjMirror g) h` ($g^*(D)h$):
`∑' n, (conj (iteratedDeriv n g 0) / n!) * iteratedDeriv n h z`. -/
theorem infOrderDiff_conjMirror_apply (g h : ℂ → ℂ) (z : ℂ) :
    infOrderDiff (conjMirror g) h z =
      ∑' n : ℕ, (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * iteratedDeriv n h z := by
  rw [infOrderDiff_apply]
  exact tsum_congr fun n ↦ by rw [iteratedDeriv_conjMirror, map_zero]

private lemma norm_iteratedDeriv_le_of_hasFiniteDerivTypeNorm1 {r : ℝ} (hr : 0 < r) {h : ℂ → ℂ}
    (hh : HasFiniteDerivTypeNorm1 r h) (n : ℕ) (z : ℂ) :
    ‖iteratedDeriv n h z‖ ≤ r ^ n * derivTypeNorm1 r h * Real.exp (r * ‖z‖) := by
  have hd : HasFiniteDerivTypeNorm1 r (iteratedDeriv n h) :=
    hasFiniteDerivTypeNorm1_iteratedDeriv hr hh n
  have hcomp : HasFiniteDerivTypeNorm r (fun w : Fin 1 → ℂ ↦ iteratedDeriv n h (w 0)) :=
    (hasFiniteDerivTypeNorm1_iff_comp r _).mp hd
  have hpt := norm_le_derivTypeNorm_mul_exp hr hcomp (fun _ ↦ z)
  rw [← derivTypeNorm1_eq_derivTypeNorm r hd.differentiable, Fin.sum_univ_one] at hpt
  exact hpt.trans (mul_le_mul_of_nonneg_right (derivTypeNorm1_iteratedDeriv_le hr hh n)
    (Real.exp_pos _).le)

private lemma summable_infOrderDiff_bound {r s : ℝ} (R : ℝ) (G h : ℂ → ℂ) (k : ℕ) :
    Summable fun n : ℕ ↦
      ((s ^ n * derivTypeNorm1 s G) / (n.factorial : ℝ)) *
        (r ^ (n + k) * derivTypeNorm1 r h * Real.exp (r * R)) := by
  have hexp : Summable fun n : ℕ ↦ (r * s) ^ n / (n.factorial : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r * s)).summable
  refine (hexp.mul_left
    (derivTypeNorm1 s G * (r ^ k * derivTypeNorm1 r h * Real.exp (r * R)))).congr fun n ↦ ?_
  rw [pow_add, mul_pow]; ring

private lemma summable_infOrderDiff_term {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {G h : ℂ → ℂ}
    (hG : HasFiniteDerivTypeNorm1 s G) (hh : HasFiniteDerivTypeNorm1 r h) (k : ℕ) (z : ℂ) :
    Summable fun n : ℕ ↦
      (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h z := by
  refine Summable.of_norm_bounded (summable_infOrderDiff_bound (r := r) (s := s) ‖z‖ G h k)
    fun n ↦ ?_
  rw [norm_mul, norm_div, Complex.norm_natCast]
  have hq : 0 ≤ derivTypeNorm1 s G := by
    rw [derivTypeNorm1_eq_derivTypeNorm s hG.differentiable]; exact derivTypeNorm_nonneg hs _
  exact mul_le_mul
    (div_le_div_of_nonneg_right
      (by simpa [mul_comm] using norm_iteratedDeriv_zero_le hs hG n) (Nat.cast_nonneg _))
    (norm_iteratedDeriv_le_of_hasFiniteDerivTypeNorm1 hr hh (n + k) z)
    (norm_nonneg _) (by positivity)

/-- Term-by-term differentiation of `infOrderDiff G h` for `G ∈ E_s^{(1)}` and
`h ∈ E_r^{(1)}` (`r, s > 0`): both differentiability of every derivative order and the
exact series formula for `iteratedDeriv k (infOrderDiff G h) z`. -/
theorem iteratedDeriv_infOrderDiff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {G h : ℂ → ℂ}
    (hG : HasFiniteDerivTypeNorm1 s G) (hh : HasFiniteDerivTypeNorm1 r h) :
    ∀ k : ℕ, Differentiable ℂ (iteratedDeriv k (infOrderDiff G h)) ∧
      ∀ z : ℂ, iteratedDeriv k (infOrderDiff G h) z =
        ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h z := by
  have hstep : ∀ (k : ℕ) (z : ℂ),
      HasDerivAt
        (fun w ↦ ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h w)
        (∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + (k + 1)) h z)
        z := fun k z ↦ by
    let R : ℝ := ‖z‖ + 1
    have hball_open : IsOpen (ball (0 : ℂ) R) := isOpen_ball
    have hball_conn : IsPreconnected (ball (0 : ℂ) R) := (convex_ball (0 : ℂ) R).isPreconnected
    have hz_mem : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp [R]; linarith
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_zero]; dsimp [R]; positivity
    have hder : ∀ (n : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) R →
        HasDerivAt
          (fun ζ ↦ (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h ζ)
          ((iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + (k + 1)) h w) w :=
      fun n w _ ↦ by
        have hd : DifferentiableAt ℂ (iteratedDeriv (n + k) h) w :=
          ((hh.differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv (n + k) (by simp)) w
        have hsucc : deriv (iteratedDeriv (n + k) h) w = iteratedDeriv (n + (k + 1)) h w := by
          rw [show n + (k + 1) = n + k + 1 by omega, iteratedDeriv_succ]
        rw [← hsucc]
        exact hd.hasDerivAt.const_mul _
    have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) R →
        ‖(iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + (k + 1)) h w‖ ≤
          ((s ^ n * derivTypeNorm1 s G) / (n.factorial : ℝ)) *
            (r ^ (n + (k + 1)) * derivTypeNorm1 r h * Real.exp (r * R)) := fun n w hw ↦ by
      have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      have hqG : 0 ≤ derivTypeNorm1 s G := by
        rw [derivTypeNorm1_eq_derivTypeNorm s hG.differentiable]; exact derivTypeNorm_nonneg hs _
      have hqh : 0 ≤ derivTypeNorm1 r h := by
        rw [derivTypeNorm1_eq_derivTypeNorm r hh.differentiable]; exact derivTypeNorm_nonneg hr _
      rw [norm_mul, norm_div, Complex.norm_natCast]
      refine mul_le_mul
        (div_le_div_of_nonneg_right
          (by simpa [mul_comm] using norm_iteratedDeriv_zero_le hs hG n) (Nat.cast_nonneg _))
        ((norm_iteratedDeriv_le_of_hasFiniteDerivTypeNorm1 hr hh (n + (k + 1)) w).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) (by positivity)))
        (norm_nonneg _) (by positivity)
    exact hasDerivAt_tsum_of_isPreconnected
      (summable_infOrderDiff_bound (r := r) (s := s) R G h (k + 1)) hball_open hball_conn
      hder hbound h0_mem (summable_infOrderDiff_term hr hs hG hh k 0) hz_mem
  intro k
  induction k with
  | zero =>
    refine ⟨fun z ↦ (hstep 0 z).differentiableAt, fun z ↦ by simp [infOrderDiff_apply]⟩
  | succ k ih =>
    have hfun : iteratedDeriv k (infOrderDiff G h) =
        fun w ↦ ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h w :=
      funext ih.2
    have heq : ∀ z : ℂ, iteratedDeriv (k + 1) (infOrderDiff G h) z =
        ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + (k + 1)) h z :=
      fun z ↦ by rw [iteratedDeriv_succ, hfun]; exact (hstep k z).deriv
    refine ⟨fun z ↦ ?_, heq⟩
    rw [show iteratedDeriv (k + 1) (infOrderDiff G h) =
      fun w ↦ ∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + (k + 1)) h w
      from funext heq]
    exact (hstep (k + 1) z).differentiableAt

/-- For `G ∈ E_s^{(1)}` and `h ∈ E_r^{(1)}` (`r, s > 0`), `infOrderDiff G h` is entire. -/
theorem differentiable_infOrderDiff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {G h : ℂ → ℂ}
    (hG : HasFiniteDerivTypeNorm1 s G) (hh : HasFiniteDerivTypeNorm1 r h) :
    Differentiable ℂ (infOrderDiff G h) := by
  simpa using (iteratedDeriv_infOrderDiff hr hs hG hh 0).1

private lemma norm_iteratedDeriv_infOrderDiff_zero_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {G h : ℂ → ℂ} (hG : HasFiniteDerivTypeNorm1 s G) (hh : HasFiniteDerivTypeNorm1 r h) (k : ℕ) :
    ‖iteratedDeriv k (infOrderDiff G h) 0‖ ≤
      (Real.exp (r * s) * derivTypeNorm1 s G * derivTypeNorm1 r h) * r ^ k := by
  have hqG : 0 ≤ derivTypeNorm1 s G := by
    rw [derivTypeNorm1_eq_derivTypeNorm s hG.differentiable]; exact derivTypeNorm_nonneg hs _
  have hqh : 0 ≤ derivTypeNorm1 r h := by
    rw [derivTypeNorm1_eq_derivTypeNorm r hh.differentiable]; exact derivTypeNorm_nonneg hr _
  rw [(iteratedDeriv_infOrderDiff hr hs hG hh k).2 0]
  have hmaj : HasSum
      (fun n : ℕ ↦ ((r * s) ^ n / (n.factorial : ℝ)) *
        (derivTypeNorm1 s G * derivTypeNorm1 r h * r ^ k))
      (Real.exp (r * s) * (derivTypeNorm1 s G * derivTypeNorm1 r h * r ^ k)) := by
    have hexp : HasSum (fun n : ℕ ↦ (r * s) ^ n / (n.factorial : ℝ)) (Real.exp (r * s)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (r * s)
    exact hexp.mul_right _
  have hle : ∀ n : ℕ, ‖(iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h 0‖ ≤
      ((r * s) ^ n / (n.factorial : ℝ)) * (derivTypeNorm1 s G * derivTypeNorm1 r h * r ^ k) :=
    fun n ↦ by
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have h1 := norm_iteratedDeriv_zero_le hs hG n
      have h2 := norm_iteratedDeriv_zero_le hr hh (n + k)
      calc ‖iteratedDeriv n G 0‖ / (n.factorial : ℝ) * ‖iteratedDeriv (n + k) h 0‖
          ≤ (derivTypeNorm1 s G * s ^ n) / (n.factorial : ℝ) *
              (derivTypeNorm1 r h * r ^ (n + k)) :=
            mul_le_mul (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)) h2
              (norm_nonneg _) (by positivity)
        _ = ((r * s) ^ n / (n.factorial : ℝ)) *
              (derivTypeNorm1 s G * derivTypeNorm1 r h * r ^ k) := by
            rw [pow_add, mul_pow]; ring
  have hsn : Summable fun n : ℕ ↦
      ‖(iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h 0‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj.summable
  calc ‖∑' n : ℕ, (iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h 0‖
      ≤ ∑' n : ℕ, ‖(iteratedDeriv n G 0 / (n.factorial : ℂ)) * iteratedDeriv (n + k) h 0‖ :=
        norm_tsum_le_tsum_norm hsn
    _ ≤ Real.exp (r * s) * (derivTypeNorm1 s G * derivTypeNorm1 r h * r ^ k) := by
        rw [← hmaj.tsum_eq]; exact hsn.tsum_le_tsum hle hmaj.summable
    _ = (Real.exp (r * s) * derivTypeNorm1 s G * derivTypeNorm1 r h) * r ^ k := by ring

/-- Closure of $E_r^{(1)}$ under `infOrderDiff G` for `G ∈ E_s^{(1)}` (`r, s > 0`). -/
theorem hasFiniteDerivTypeNorm1_infOrderDiff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {G h : ℂ → ℂ}
    (hG : HasFiniteDerivTypeNorm1 s G) (hh : HasFiniteDerivTypeNorm1 r h) :
    HasFiniteDerivTypeNorm1 r (infOrderDiff G h) :=
  (hasFiniteDerivTypeNorm1_def r (infOrderDiff G h)).mpr
    ⟨differentiable_infOrderDiff hr hs hG hh,
      ⟨Real.exp (r * s) * derivTypeNorm1 s G * derivTypeNorm1 r h, by
        rintro _ ⟨k, rfl⟩
        exact (div_le_iff₀ (pow_pos hr k)).mpr
          (norm_iteratedDeriv_infOrderDiff_zero_le hr hs hG hh k)⟩⟩

/-- Quantitative derivative-norm bound for `infOrderDiff`:
for `G ∈ E_s^{(1)}` and `h ∈ E_r^{(1)}` (`r, s > 0`),
`derivTypeNorm1 r (infOrderDiff G h) ≤ exp (r * s) * derivTypeNorm1 s G * derivTypeNorm1 r h`. -/
theorem derivTypeNorm1_infOrderDiff_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {G h : ℂ → ℂ}
    (hG : HasFiniteDerivTypeNorm1 s G) (hh : HasFiniteDerivTypeNorm1 r h) :
    derivTypeNorm1 r (infOrderDiff G h) ≤
      Real.exp (r * s) * derivTypeNorm1 s G * derivTypeNorm1 r h := by
  rw [derivTypeNorm1_def]
  exact ciSup_le fun k ↦
    (div_le_iff₀ (pow_pos hr k)).mpr (norm_iteratedDeriv_infOrderDiff_zero_le hr hs hG hh k)

/-- Quantitative derivative-norm bound for $g^*(D)h$:
`derivTypeNorm1 r (infOrderDiff (conjMirror g) h) ≤
  exp (r * s) * derivTypeNorm1 s g * derivTypeNorm1 r h`. -/
theorem derivTypeNorm1_infOrderDiff_conjMirror_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {g h : ℂ → ℂ} (hg : HasFiniteDerivTypeNorm1 s g) (hh : HasFiniteDerivTypeNorm1 r h) :
    derivTypeNorm1 r (infOrderDiff (conjMirror g) h) ≤
      Real.exp (r * s) * derivTypeNorm1 s g * derivTypeNorm1 r h := by
  have hg' : HasFiniteDerivTypeNorm1 s (conjMirror g) :=
    (hasFiniteDerivTypeNorm1_conjMirror_iff s g).mpr hg
  simpa only [derivTypeNorm1_conjMirror] using derivTypeNorm1_infOrderDiff_le hr hs hg' hh

/-- Closure of `IsExponentialType1` ($H(1)$) under `infOrderDiff`. -/
theorem isExponentialType1_infOrderDiff {G h : ℂ → ℂ} (hG : IsExponentialType1 G)
    (hh : IsExponentialType1 h) : IsExponentialType1 (infOrderDiff G h) := by
  obtain ⟨s, hs, hGs⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 G).mp hG
  obtain ⟨r, hr, hhr⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 h).mp hh
  exact (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 _).mpr
    ⟨r, hr, hasFiniteDerivTypeNorm1_infOrderDiff hr hs hGs hhr⟩

/-- Subtraction linearity of `infOrderDiff` in the first argument for functions in `E_s^{(1)}`. -/
theorem infOrderDiff_sub_left {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {G₁ G₂ h : ℂ → ℂ}
    (hG₁ : HasFiniteDerivTypeNorm1 s G₁) (hG₂ : HasFiniteDerivTypeNorm1 s G₂)
    (hh : HasFiniteDerivTypeNorm1 r h) (z : ℂ) :
    infOrderDiff (G₁ - G₂) h z = infOrderDiff G₁ h z - infOrderDiff G₂ h z := by
  have hs1 : Summable fun n : ℕ ↦
      (iteratedDeriv n G₁ 0 / (n.factorial : ℂ)) * iteratedDeriv n h z := by
    simpa only [add_zero] using summable_infOrderDiff_term hr hs hG₁ hh 0 z
  have hs2 : Summable fun n : ℕ ↦
      (iteratedDeriv n G₂ 0 / (n.factorial : ℂ)) * iteratedDeriv n h z := by
    simpa only [add_zero] using summable_infOrderDiff_term hr hs hG₂ hh 0 z
  rw [infOrderDiff_apply, infOrderDiff_apply, infOrderDiff_apply, ← hs1.tsum_sub hs2]
  refine tsum_congr fun n ↦ ?_
  have h1 : ContDiffAt ℂ n G₁ 0 := (hG₁.differentiable.contDiff (n := ⊤)).contDiffAt.of_le (by simp)
  have h2 : ContDiffAt ℂ n G₂ 0 := (hG₂.differentiable.contDiff (n := ⊤)).contDiffAt.of_le (by simp)
  rw [iteratedDeriv_sub h1 h2, sub_div, sub_mul]

/-- On a degree-`m` Taylor polynomial `taylorPoly1 m g`,
`infOrderDiff (conjMirror (taylorPoly1 m g)) h` reduces to the finite differential sum. -/
theorem infOrderDiff_conjMirror_taylorPoly1 (m : ℕ) (g h : ℂ → ℂ) (z : ℂ) :
    infOrderDiff (conjMirror (taylorPoly1 m g)) h z =
      ∑ n ∈ Finset.range (m + 1),
        (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * iteratedDeriv n h z := by
  rw [infOrderDiff_conjMirror_apply]
  rw [tsum_eq_sum (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [iteratedDeriv_taylorPoly1_zero,
      ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
  · intro n hn
    rw [iteratedDeriv_taylorPoly1_zero,
      ite_eq_right (fun hle ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))),
      map_zero, zero_div, zero_mul]

end InfOrderDiff

/-! ### 2. Harmonic Toeplitz Differential Representation -/

section HarmonicToeplitzRep

/-- Monomials `z ↦ z ^ k` belong to `IsExponentialType1` ($H(1)$). -/
theorem isExponentialType1_pow (k : ℕ) : IsExponentialType1 (fun z : ℂ ↦ z ^ k) :=
  (isExponentialType1_def _).mpr
    ⟨by fun_prop, (k.factorial : ℝ) + 1, by positivity, 1, zero_lt_one, fun z ↦ by
      rw [norm_pow, one_mul]
      have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h1 : ‖z‖ ^ k ≤ (k.factorial : ℝ) * Real.exp ‖z‖ := by
        have := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp ‖z‖ (norm_nonneg z) k)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩

/-- Every iterated derivative of `h ∈ H(1)` belongs to `L²(ℂ, gaussianPlanarMeasure 1)`. -/
theorem memLp_iteratedDeriv_of_isExponentialType1 (k : ℕ) {h : ℂ → ℂ}
    (hh : IsExponentialType1 h) :
    MemLp (iteratedDeriv k h) 2 (gaussianPlanarMeasure 1) := by
  obtain ⟨r, hr, hhr⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 h).mp hh
  exact (hasFiniteDerivTypeNorm1_iteratedDeriv hr hhr k).memLp_gaussianPlanarMeasure zero_lt_one hr

/-- Co-analytic monomials `z ↦ conj z ^ k` belong to $\mathrm{Sym}(\mathbb{C})$. -/
theorem isFockSymbol_conj_pow (k : ℕ) : IsFockSymbol (fun z : ℂ ↦ conj z ^ k) := by
  simpa only [map_pow] using (isExponentialType1_pow k).isFockSymbol.conj

/-- Co-analytic monomial Toeplitz formula: for every `k : ℕ` and `h ∈ H(1)`,
$T_{\overline{z}^k} h = h^{(k)}$. -/
theorem fockToeplitz_conj_pow_eq_iteratedDeriv (k : ℕ) {h : ℂ → ℂ} (hh : IsExponentialType1 h)
    (hm : MemLp h 2 (gaussianPlanarMeasure 1) := hh.memLp_gaussianPlanarMeasure zero_lt_one)
    (hdom : InFockToeplitzDom (fun z ↦ conj z ^ k)
        (BargmannFockSpace.ofEntire hh.differentiable hm) :=
      inFockToeplitzDom_of_isFockSymbol (isFockSymbol_conj_pow k)
        (ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm)) :
    fockToeplitz (fun z ↦ conj z ^ k) (BargmannFockSpace.ofEntire hh.differentiable hm) hdom =
      BargmannFockSpace.ofEntire
        ((hh.differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv k (by simp))
        (memLp_iteratedDeriv_of_isExponentialType1 k hh) := by
  let H : BargmannFockSpace 1 := BargmannFockSpace.ofEntire hh.differentiable hm
  let Hk : BargmannFockSpace 1 := BargmannFockSpace.ofEntire
    ((hh.differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv k (by simp))
    (memLp_iteratedDeriv_of_isExponentialType1 k hh)
  rw [fockToeplitz_def]
  refine bargmannFockProjection_eq_of_inner_monomial_eq fun m ↦ ?_
  have hLHS : ⟪BargmannFockSpace.toLp 1 (fockMonomial 1 m),
      hdom.toLp (fun z ↦ conj z ^ k * H z)⟫_ℂ =
      ((Real.sqrt (1 ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) *
        ∫ z : ℂ, conj z ^ (m + k) * h z ∂gaussianPlanarMeasure 1 := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(fockMonomial 1 m).coeFn_ae_eq, hdom.coeFn_toLp] with z hm_z hφh
    change ⟪(BargmannFockSpace.toLp 1 (fockMonomial 1 m) : ℂ → ℂ) z, (hdom.toLp _ : ℂ → ℂ) z⟫_ℂ = _
    rw [RCLike.inner_apply, hm_z, hφh, mul_comm, fockMonomial_apply,
      BargmannFockSpace.ofEntire_apply, map_mul, Complex.conj_ofReal, map_pow, pow_add]
    ring
  have hmom : ∀ (n : ℕ) (F : BargmannFockSpace 1),
      (∫ z : ℂ, conj z ^ n * F z ∂gaussianPlanarMeasure 1) = iteratedDeriv n (F : ℂ → ℂ) 0 := by
    intro n F
    have h1 := F.inner_fockMonomial_left n
    rw [BargmannFockSpace.inner_eq_integral] at h1
    have hpull : (∫ z : ℂ, conj (fockMonomial 1 n z) * F z ∂gaussianPlanarMeasure 1) =
        ((Real.sqrt (1 ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ∫ z : ℂ, conj z ^ n * F z ∂gaussianPlanarMeasure 1 := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [fockMonomial_apply, map_mul, Complex.conj_ofReal, map_pow]; ring
    rw [hpull, one_pow, one_mul, one_div] at h1
    have hfn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsqrt_ne : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hfn).ne'
    have hinv : ((Real.sqrt ((n.factorial : ℝ)⁻¹) : ℝ) : ℂ) *
        ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) = 1 := by
      exact_mod_cast
        (by rw [← Real.sqrt_mul (by positivity), inv_mul_cancel₀ hfn.ne', Real.sqrt_one] :
          Real.sqrt (n.factorial : ℝ)⁻¹ * Real.sqrt (n.factorial : ℝ) = 1)
    calc (∫ z : ℂ, conj z ^ n * F z ∂gaussianPlanarMeasure 1)
        = ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt (n.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
              ∫ z : ℂ, conj z ^ n * F z ∂gaussianPlanarMeasure 1) := by
            rw [← mul_assoc, mul_comm _ ((Real.sqrt (n.factorial : ℝ)⁻¹ : ℝ) : ℂ), hinv, one_mul]
      _ = iteratedDeriv n (F : ℂ → ℂ) 0 := by rw [h1, mul_div_cancel₀ _ hsqrt_ne]
  have hRHS : ⟪fockMonomial 1 m, Hk⟫_ℂ =
      ((Real.sqrt (1 ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) * iteratedDeriv (m + k) h 0 := by
    rw [Hk.inner_fockMonomial_left m]
    have hiter : iteratedDeriv m (Hk : ℂ → ℂ) 0 = iteratedDeriv (m + k) h 0 := by
      rw [BargmannFockSpace.coe_ofEntire, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
    rw [hiter, one_pow, one_mul, one_div, Real.sqrt_inv, Complex.ofReal_inv, div_eq_inv_mul]
  rw [hLHS, hRHS]
  congr 1
  simpa [H, BargmannFockSpace.coe_ofEntire] using hmom (m + k) H

private lemma fockToeplitz_conj_taylorPoly1 (m : ℕ) (g : ℂ → ℂ) {h : ℂ → ℂ}
    (hh : IsExponentialType1 h) (hm : MemLp h 2 (gaussianPlanarMeasure 1))
    (hdom : InFockToeplitzDom (fun z ↦ conj (taylorPoly1 m g z))
      (BargmannFockSpace.ofEntire hh.differentiable hm)) :
    (fockToeplitz (fun z ↦ conj (taylorPoly1 m g z))
        (BargmannFockSpace.ofEntire hh.differentiable hm) hdom : ℂ → ℂ) =
      infOrderDiff (conjMirror (taylorPoly1 m g)) h := by
  let H : BargmannFockSpace 1 := BargmannFockSpace.ofEntire hh.differentiable hm
  have hdom_pow : ∀ n : ℕ, InFockToeplitzDom (fun z ↦ conj z ^ n) H := fun n ↦
    inFockToeplitzDom_of_isFockSymbol (isFockSymbol_conj_pow n)
      (ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm)
  have hdom_term : ∀ n : ℕ, InFockToeplitzDom
      (fun z ↦ (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n) H :=
    fun n ↦ (hdom_pow n).smul_symbol _
  have hsum_sym : (fun z ↦ conj (taylorPoly1 m g z)) =
      fun z ↦ ∑ n ∈ Finset.range (m + 1),
        (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n := by
    ext z; simp [taylorPoly1_def, map_sum, map_mul, map_div₀, map_pow]
  have hdom_fin : ∀ t : Finset ℕ, InFockToeplitzDom
      (fun z ↦ ∑ n ∈ t, (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n) H := by
    classical
    intro t; induction t using Finset.induction_on with
    | empty => rw [inFockToeplitzDom_iff]; simp
    | insert b t hb iht =>
      have heq : (fun z ↦ ∑ n ∈ insert b t,
          (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n) =
          fun z ↦ (conj (iteratedDeriv b g 0) / (b.factorial : ℂ)) * conj z ^ b +
            ∑ n ∈ t, (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n :=
        funext fun z ↦ Finset.sum_insert hb
      rw [heq]; exact (hdom_term b).add_symbol iht
  have hfin : ∀ (s : Finset ℕ) (hd : InFockToeplitzDom
      (fun z ↦ ∑ n ∈ s, (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n) H),
      fockToeplitz (fun z ↦ ∑ n ∈ s, (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n)
        H hd =
        ∑ n ∈ s, fockToeplitz
          (fun z ↦ (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n)
          H (hdom_term n) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro hd; simp [fockToeplitz_zero_symbol]
    | insert a s ha ih =>
      intro hd
      have hds := hdom_fin s
      have heq := fockToeplitz_congr_symbol (ae_of_all _ fun z ↦ Finset.sum_insert ha)
        H hd ((hdom_term a).add_symbol hds)
      rw [heq, fockToeplitz_add_symbol (hdom_term a) hds, ih hds, Finset.sum_insert ha]
  have hd_sum : InFockToeplitzDom
      (fun z ↦ ∑ n ∈ Finset.range (m + 1),
        (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) * conj z ^ n) H :=
    hsum_sym ▸ hdom
  have htotal : fockToeplitz (fun z ↦ conj (taylorPoly1 m g z)) H hdom =
      ∑ n ∈ Finset.range (m + 1),
        (conj (iteratedDeriv n g 0) / (n.factorial : ℂ)) •
          fockToeplitz (fun z ↦ conj z ^ n) H (hdom_pow n) := by
    rw [fockToeplitz_congr_symbol (ae_of_all _ (congrFun hsum_sym)) H hdom hd_sum,
      hfin (Finset.range (m + 1)) hd_sum]
    refine Finset.sum_congr rfl fun n _ ↦ fockToeplitz_smul_symbol _ (hdom_pow n)
  ext z
  rw [htotal, infOrderDiff_conjMirror_taylorPoly1]
  have hcoe_sum : ∀ (s : Finset ℕ) (F : ℕ → BargmannFockSpace 1),
      ((∑ n ∈ s, F n : BargmannFockSpace 1) : ℂ → ℂ) z = ∑ n ∈ s, F n z := by
    classical
    intro s F; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, RKHS.coe_add, Pi.add_apply, ih]
  rw [hcoe_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
    fockToeplitz_conj_pow_eq_iteratedDeriv n hh hm (hdom_pow n),
    BargmannFockSpace.ofEntire_apply]

/-- **Co-analytic harmonic Toeplitz differential representation**: for `g, h ∈ H(1)`,
$T_{\overline{g}} h = g^*(D) h$. -/
theorem fockToeplitz_conj_eq_infOrderDiff {g h : ℂ → ℂ} (hg : IsExponentialType1 g)
    (hh : IsExponentialType1 h)
    (hm : MemLp h 2 (gaussianPlanarMeasure 1) := hh.memLp_gaussianPlanarMeasure zero_lt_one)
    (hdom : InFockToeplitzDom (fun z ↦ conj (g z))
        (BargmannFockSpace.ofEntire hh.differentiable hm) :=
      inFockToeplitzDom_of_isFockSymbol hg.isFockSymbol.conj
        (ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm)) :
    (fockToeplitz (fun z ↦ conj (g z)) (BargmannFockSpace.ofEntire hh.differentiable hm) hdom :
        ℂ → ℂ) =
      infOrderDiff (conjMirror g) h := by
  obtain ⟨r, hr, hhr⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 h).mp hh
  obtain ⟨s₀, hs₀, hgs₀⟩ := (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 g).mp hg
  let s : ℝ := s₀ + 1
  have hs₀s : s₀ < s := by dsimp [s]; linarith
  have hs : 0 < s := hs₀.trans hs₀s
  have hgs : HasFiniteDerivTypeNorm1 s g := by
    rw [hasFiniteDerivTypeNorm1_iff_comp] at hgs₀ ⊢
    exact hasFiniteDerivTypeNorm_mono hs₀ hs₀s.le hgs₀
  let H : BargmannFockSpace 1 := BargmannFockSpace.ofEntire hh.differentiable hm
  have hinf_fin : HasFiniteDerivTypeNorm1 r (infOrderDiff (conjMirror g) h) :=
    hasFiniteDerivTypeNorm1_infOrderDiff hr hs
      ((hasFiniteDerivTypeNorm1_conjMirror_iff s g).mpr hgs) hhr
  let target : BargmannFockSpace 1 :=
    BargmannFockSpace.ofEntire hinf_fin.differentiable
      (hinf_fin.memLp_gaussianPlanarMeasure zero_lt_one hr)
  suffices hEq : fockToeplitz (fun z ↦ conj (g z)) H hdom = target by
    rw [hEq, BargmannFockSpace.coe_ofEntire]
  have htend_q : Tendsto (fun m : ℕ ↦ derivTypeNorm1 s (g - taylorPoly1 m g)) atTop (𝓝 0) :=
    tendsto_derivTypeNorm1_sub_taylorPoly1 hs₀ hs₀s hgs₀
  have hbound : ∀ m : ℕ, ‖fockToeplitz (fun z ↦ conj (g z)) H hdom - target‖ ≤
      (Real.exp ((r + s) ^ 2 / 2) + Real.exp (r ^ 2 / 2) * Real.exp (r * s)) *
        derivTypeNorm1 r h * derivTypeNorm1 s (g - taylorPoly1 m g) := fun m ↦ by
    let gm : ℂ → ℂ := taylorPoly1 m g
    have hgm_s : HasFiniteDerivTypeNorm1 s gm := hasFiniteDerivTypeNorm1_taylorPoly1 hs m g
    have hgm_exp : IsExponentialType1 gm :=
      (isExponentialType1_iff_exists_hasFiniteDerivTypeNorm1 gm).mpr ⟨s, hs, hgm_s⟩
    have hdiff_s : HasFiniteDerivTypeNorm1 s (g - gm) := by
      rw [hasFiniteDerivTypeNorm1_iff_comp]
      exact hasFiniteDerivTypeNorm_sub hs ((hasFiniteDerivTypeNorm1_iff_comp s g).mp hgs)
        ((hasFiniteDerivTypeNorm1_iff_comp s gm).mp hgm_s)
    have hdom_m : InFockToeplitzDom (fun z ↦ conj (gm z)) H :=
      inFockToeplitzDom_of_isFockSymbol hgm_exp.isFockSymbol.conj
        (ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm)
    let Tm : BargmannFockSpace 1 := fockToeplitz (fun z ↦ conj (gm z)) H hdom_m
    have hpart1 : ‖fockToeplitz (fun z ↦ conj (g z)) H hdom - Tm‖ ≤
        Real.exp ((r + s) ^ 2 / 2) * derivTypeNorm1 r h * derivTypeNorm1 s (g - gm) := by
      have h1 : (fun z ↦ conj ((g - gm) z)) = fun z ↦ conj (g z) + (-1 : ℂ) * conj (gm z) := by
        ext z; simp [sub_eq_add_neg]
      have hdom_sub : InFockToeplitzDom (fun z ↦ conj ((g - gm) z)) H := by
        rw [h1]; exact hdom.add_symbol (hdom_m.smul_symbol (-1))
      have hT_sub : fockToeplitz (fun z ↦ conj (g z)) H hdom - Tm =
          fockToeplitz (fun z ↦ conj ((g - gm) z)) H hdom_sub := by
        have h2 := fockToeplitz_congr_symbol (ae_of_all _ (congrFun h1)) H hdom_sub
          (hdom.add_symbol (hdom_m.smul_symbol (-1)))
        rw [h2, fockToeplitz_add_symbol hdom (hdom_m.smul_symbol (-1)),
          fockToeplitz_smul_symbol (-1) hdom_m]
        change fockToeplitz (fun z ↦ conj (g z)) H hdom - Tm =
          fockToeplitz (fun z ↦ conj (g z)) H hdom + (-1 : ℂ) • Tm
        simp [sub_eq_add_neg]
      rw [hT_sub]
      have hprod_rs : HasFiniteDerivTypeNorm1 (s + r) ((g - gm) * h) :=
        hasFiniteDerivTypeNorm1_mul hs hr hdiff_s hhr
      have hprod_mem : MemLp ((g - gm) * h) 2 (gaussianPlanarMeasure 1) :=
        hprod_rs.memLp_gaussianPlanarMeasure zero_lt_one (add_pos hs hr)
      have hnorm_eq : ‖hdom_sub.toLp (fun z ↦ conj ((g - gm) z) * H z)‖ =
          ‖BargmannFockSpace.ofEntire hprod_rs.differentiable hprod_mem‖ := by
        rw [← BargmannFockSpace.norm_toLp 1, Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [hdom_sub.coeFn_toLp,
          (BargmannFockSpace.ofEntire hprod_rs.differentiable hprod_mem).coeFn_ae_eq] with z h1' h2'
        rw [h1', h2', BargmannFockSpace.ofEntire_apply, BargmannFockSpace.ofEntire_apply,
          Pi.mul_apply, norm_mul, norm_mul, RingHomIsometric.norm_map]
      have hexp_comm : Real.exp ((s + r) ^ 2 / 2) = Real.exp ((r + s) ^ 2 / 2) := by
        congr 1; ring
      calc ‖fockToeplitz (fun z ↦ conj ((g - gm) z)) H hdom_sub‖
          ≤ ‖hdom_sub.toLp (fun z ↦ conj ((g - gm) z) * H z)‖ := norm_fockToeplitz_le _ _ _
        _ = ‖BargmannFockSpace.ofEntire hprod_rs.differentiable hprod_mem‖ := hnorm_eq
        _ ≤ Real.exp ((s + r) ^ 2 / 2) * derivTypeNorm1 (s + r) ((g - gm) * h) :=
            BargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm1 (add_pos hs hr) hprod_rs
              hprod_mem
        _ ≤ Real.exp ((s + r) ^ 2 / 2) * (derivTypeNorm1 s (g - gm) * derivTypeNorm1 r h) := by
            gcongr; exact derivTypeNorm1_mul_le hs hr hdiff_s hhr
        _ = Real.exp ((r + s) ^ 2 / 2) * derivTypeNorm1 r h * derivTypeNorm1 s (g - gm) := by
            rw [hexp_comm]; ring
    have hpart2 : ‖Tm - target‖ ≤
        Real.exp (r ^ 2 / 2) * Real.exp (r * s) * derivTypeNorm1 r h *
          derivTypeNorm1 s (g - gm) := by
      have hcm_sub : conjMirror g - conjMirror gm = conjMirror (g - gm) := by
        ext z; simp [conjMirror_apply]
      have hdiff_inf_fin : HasFiniteDerivTypeNorm1 r (infOrderDiff (conjMirror (g - gm)) h) :=
        hasFiniteDerivTypeNorm1_infOrderDiff hr hs
          ((hasFiniteDerivTypeNorm1_conjMirror_iff s (g - gm)).mpr hdiff_s) hhr
      have hdiff_inf_mem : MemLp (infOrderDiff (conjMirror (g - gm)) h) 2
          (gaussianPlanarMeasure 1) := hdiff_inf_fin.memLp_gaussianPlanarMeasure zero_lt_one hr
      have hTm_eq : target - Tm =
          BargmannFockSpace.ofEntire hdiff_inf_fin.differentiable hdiff_inf_mem := by
        ext z
        rw [RKHS.coe_sub, Pi.sub_apply, BargmannFockSpace.ofEntire_apply,
          BargmannFockSpace.ofEntire_apply,
          congrFun (fockToeplitz_conj_taylorPoly1 m g hh hm hdom_m) z,
          ← infOrderDiff_sub_left hr hs
            ((hasFiniteDerivTypeNorm1_conjMirror_iff s g).mpr hgs)
            ((hasFiniteDerivTypeNorm1_conjMirror_iff s gm).mpr hgm_s) hhr z,
          hcm_sub]
      rw [norm_sub_rev, hTm_eq]
      calc ‖BargmannFockSpace.ofEntire hdiff_inf_fin.differentiable hdiff_inf_mem‖
          ≤ Real.exp (r ^ 2 / 2) * derivTypeNorm1 r (infOrderDiff (conjMirror (g - gm)) h) :=
            BargmannFockSpace.norm_ofEntire_le_exp_mul_derivTypeNorm1 hr hdiff_inf_fin hdiff_inf_mem
        _ ≤ Real.exp (r ^ 2 / 2) * (Real.exp (r * s) * derivTypeNorm1 s (g - gm) *
              derivTypeNorm1 r h) := by
            gcongr; exact derivTypeNorm1_infOrderDiff_conjMirror_le hr hs hdiff_s hhr
        _ = Real.exp (r ^ 2 / 2) * Real.exp (r * s) * derivTypeNorm1 r h *
              derivTypeNorm1 s (g - gm) := by ring
    calc ‖fockToeplitz (fun z ↦ conj (g z)) H hdom - target‖
        = ‖(fockToeplitz (fun z ↦ conj (g z)) H hdom - Tm) + (Tm - target)‖ := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖fockToeplitz (fun z ↦ conj (g z)) H hdom - Tm‖ + ‖Tm - target‖ := norm_add_le _ _
      _ ≤ Real.exp ((r + s) ^ 2 / 2) * derivTypeNorm1 r h * derivTypeNorm1 s (g - gm) +
            Real.exp (r ^ 2 / 2) * Real.exp (r * s) * derivTypeNorm1 r h *
              derivTypeNorm1 s (g - gm) := add_le_add hpart1 hpart2
      _ = (Real.exp ((r + s) ^ 2 / 2) + Real.exp (r ^ 2 / 2) * Real.exp (r * s)) *
            derivTypeNorm1 r h * derivTypeNorm1 s (g - gm) := by ring
  have htend_rhs : Tendsto (fun m : ℕ ↦
      (Real.exp ((r + s) ^ 2 / 2) + Real.exp (r ^ 2 / 2) * Real.exp (r * s)) *
        derivTypeNorm1 r h * derivTypeNorm1 s (g - taylorPoly1 m g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using htend_q.const_mul _
  have hnorm_zero : ‖fockToeplitz (fun z ↦ conj (g z)) H hdom - target‖ ≤ 0 :=
    ge_of_tendsto' htend_rhs hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)

/-- **Harmonic Toeplitz differential representation**: for `f, g, h ∈ H(1)` with
`φ = f + conj g`,
`((fockToeplitz φ h_fock hdom) : ℂ → ℂ) = fun z ↦ f z * h z + infOrderDiff (conjMirror g) h z`. -/
theorem fockToeplitz_harmonic_eq {f g h : ℂ → ℂ} (hf : IsExponentialType1 f)
    (hg : IsExponentialType1 g) (hh : IsExponentialType1 h)
    (hm : MemLp h 2 (gaussianPlanarMeasure 1) := hh.memLp_gaussianPlanarMeasure zero_lt_one)
    (hdom : InFockToeplitzDom (fun z ↦ f z + conj (g z))
        (BargmannFockSpace.ofEntire hh.differentiable hm) :=
      inFockToeplitzDom_of_isFockSymbol (isFockSymbol_harmonic hf hg)
        (ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm)) :
    (fockToeplitz (fun z ↦ f z + conj (g z))
        (BargmannFockSpace.ofEntire hh.differentiable hm) hdom : ℂ → ℂ) =
      fun z ↦ f z * h z + infOrderDiff (conjMirror g) h z := by
  let H : BargmannFockSpace 1 := BargmannFockSpace.ofEntire hh.differentiable hm
  have hH_mem : H ∈ fockInvariantSubmodule :=
    ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm
  have hdom_f : InFockToeplitzDom f H := inFockToeplitzDom_of_isFockSymbol hf.isFockSymbol hH_mem
  have hdom_g : InFockToeplitzDom (fun z ↦ conj (g z)) H :=
    inFockToeplitzDom_of_isFockSymbol hg.isFockSymbol.conj hH_mem
  have hadd : fockToeplitz (fun z ↦ f z + conj (g z)) H hdom =
      fockToeplitz f H hdom_f + fockToeplitz (fun z ↦ conj (g z)) H hdom_g := by
    rw [fockToeplitz_congr_symbol (ae_of_all _ fun _ ↦ rfl) H hdom (hdom_f.add_symbol hdom_g),
      fockToeplitz_add_symbol]
  ext z
  rw [hadd, RKHS.coe_add, Pi.add_apply, fockToeplitz_of_entire hf.differentiable H hdom_f,
    BargmannFockSpace.ofEntire_apply, BargmannFockSpace.ofEntire_apply,
    congrFun (fockToeplitz_conj_eq_infOrderDiff hg hh hm hdom_g) z]

/-- Bundled `fockToeplitzInvariantLM` version of `fockToeplitz_harmonic_eq`:
on an exponential-type vector `h ∈ H(1)`,
`(fockToeplitzInvariantLM (fun z ↦ f z + conj (g z)) _ ⟨h_fock, _⟩ : ℂ → ℂ) =
  fun z ↦ f z * h z + infOrderDiff (conjMirror g) h z`. -/
theorem fockToeplitzInvariantLM_harmonic_eq {f g h : ℂ → ℂ} (hf : IsExponentialType1 f)
    (hg : IsExponentialType1 g) (hh : IsExponentialType1 h)
    (hm : MemLp h 2 (gaussianPlanarMeasure 1) := hh.memLp_gaussianPlanarMeasure zero_lt_one) :
    ((fockToeplitzInvariantLM (fun z ↦ f z + conj (g z)) (isFockSymbol_harmonic hf hg)
      ⟨BargmannFockSpace.ofEntire hh.differentiable hm,
        ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm⟩ : BargmannFockSpace 1) :
        ℂ → ℂ) =
      fun z ↦ f z * h z + infOrderDiff (conjMirror g) h z :=
  fockToeplitz_harmonic_eq hf hg hh hm _

/-- The coordinate symbol `z ↦ conj z` belongs to $\mathrm{Sym}(\mathbb{C})$. -/
theorem isFockSymbol_conj_id : IsFockSymbol (fun z : ℂ ↦ conj z) := by
  simpa only [pow_one] using isFockSymbol_conj_pow 1

/-- Remark witness: the Toeplitz operator $T_{\overline{z}}$ acts as differentiation `deriv h`
on every `h ∈ H(1)`. -/
theorem fockToeplitz_conj_id_eq_deriv {h : ℂ → ℂ} (hh : IsExponentialType1 h)
    (hm : MemLp h 2 (gaussianPlanarMeasure 1) := hh.memLp_gaussianPlanarMeasure zero_lt_one)
    (hdom : InFockToeplitzDom (fun z ↦ conj z) (BargmannFockSpace.ofEntire hh.differentiable hm) :=
      inFockToeplitzDom_of_isFockSymbol isFockSymbol_conj_id
        (ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1 hh hm)) :
    (fockToeplitz (fun z ↦ conj z) (BargmannFockSpace.ofEntire hh.differentiable hm) hdom : ℂ → ℂ) =
      deriv h := by
  have h1 := fockToeplitz_conj_pow_eq_iteratedDeriv 1 hh hm (by simpa only [pow_one] using hdom)
  ext z
  have hcongr := fockToeplitz_congr_symbol (ae_of_all _ fun w : ℂ ↦ (pow_one (conj w)).symm)
    (BargmannFockSpace.ofEntire hh.differentiable hm) hdom (by simpa only [pow_one] using hdom)
  rw [hcongr, h1, BargmannFockSpace.ofEntire_apply, iteratedDeriv_one]

/-- Non-injectivity witness on $\mathcal{H}(\mathbb{C})$: the nonzero Toeplitz operator
$T_{\overline{z}}$ annihilates the constant function `1`. -/
theorem fockToeplitz_conj_id_const_one :
    let h₁ : BargmannFockSpace 1 :=
      BargmannFockSpace.ofEntire (differentiable_const (1 : ℂ)) (memLp_const 1)
    fockToeplitzInvariantLM (fun z ↦ conj z) isFockSymbol_conj_id
      ⟨h₁, ofEntire_mem_fockInvariantSubmodule_of_isExponentialType1
        (by simpa only [pow_zero] using isExponentialType1_pow 0) (memLp_const 1)⟩ = 0 := by
  intro h₁
  have hconst_exp : IsExponentialType1 (fun _ : ℂ ↦ (1 : ℂ)) := by
    simpa only [pow_zero] using isExponentialType1_pow 0
  apply Subtype.ext
  ext z
  rw [coe_fockToeplitzInvariantLM,
    congrFun (fockToeplitz_conj_id_eq_deriv hconst_exp (memLp_const 1) _) z]
  simp

end HarmonicToeplitzRep

end Complex
