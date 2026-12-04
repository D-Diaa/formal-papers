module

public import PaperLib.NumberTheory.DiophantineApproximation.BakerDavenport.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.BakerDavenport.Reduction
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Baker–Davenport, Lattice, and Pethő–de Weger Reduction Lemmas

This module develops Diophantine reduction tools used to collapse huge Baker-type upper bounds
on exponential Diophantine equations down to small explicit ranges. All results are proved under
standard Lean axioms only.

## Main results

1. **Baker–Davenport (1969) and Dujella–Pethő (1998) reductions**:
   - `PaperLib.NumberField.BakerThueMahler.one_div_le_dujellaPethoEps_of_bakerDavenport`
   - `PaperLib.NumberField.BakerThueMahler.bakerDavenport_1969_lt_log_div`
   - `PaperLib.NumberField.BakerThueMahler.bakerDavenport_1969_self_reduction`
   - `PaperLib.NumberField.BakerThueMahler.bakerDavenport_1969_nat_le_floor`
   - `PaperLib.NumberField.BakerThueMahler.dujellaPetho_self_reduction_lt_log_div`
   - `PaperLib.NumberField.BakerThueMahler.dujellaPetho_self_reduction_of_convergent`
   - `PaperLib.NumberField.BakerThueMahler.dujellaPetho_iterated_reduction`
   - `PaperLib.NumberField.BakerThueMahler.legendre_homogeneous_reduction`
   - `PaperLib.NumberField.BakerThueMahler.legendre_homogeneous_self_reduction`

2. **Higher-dimensional inhomogeneous lattice (de Weger / LLL-style) reductions**:
   - `PaperLib.NumberField.BakerThueMahler.lattice_inhomogeneous_reduction`
   - `PaperLib.NumberField.BakerThueMahler.lattice_inhomogeneous_reduction_le`
   - `PaperLib.NumberField.BakerThueMahler.deWegerBasis`
   - `PaperLib.NumberField.BakerThueMahler.deWegerTarget`
   - `PaperLib.NumberField.BakerThueMahler.deWegerBasis_linearIndependent`
   - `PaperLib.NumberField.BakerThueMahler.deWeger_lattice_reduction_of_dist_lb`

3. **Pethő–de Weger (1986) exponential-vs-polynomial bootstrap inequalities**:
   - `PaperLib.NumberField.BakerThueMahler.pethoDeWeger_le_max_of_le_add_mul_log_pow`
   - `PaperLib.NumberField.BakerThueMahler.pethoDeWeger_le_of_le_add_mul_log_pow`
   - `PaperLib.NumberField.BakerThueMahler.pethoDeWeger_linear_log`
   - `PaperLib.NumberField.BakerThueMahler.pethoDeWeger_sq_log`
   - `PaperLib.NumberField.BakerThueMahler.pethoDeWeger_exp_vs_log_pow`

## References

* A. Baker and H. Davenport, *The equations $3 x^2 - 2 = y^2$ and $8 x^2 - 7 = z^2$*,
  Quart. J. Math. Oxford Ser. (2) **20** (1969), 129–137, doi:10.1093/qmath/20.1.129.
* B. M. M. de Weger, *Solving exponential Diophantine equations using lattice basis reduction
  algorithms*, J. Number Theory **26** (1987), 325–367, doi:10.1016/0022-314x(87)90088-6.
* A. Dujella and A. Pethő, *A generalization of a theorem of Baker and Davenport*,
  Quart. J. Math. Oxford Ser. (2) **49** (1998), 291–306, doi:10.1093/qjmath/49.195.291.
* N. P. Smart, *The Algorithmic Resolution of Diophantine Equations*, London Mathematical Society
  Student Texts **41**, Cambridge University Press, 1998, doi:10.1017/cbo9781107359994.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  **138**, Springer, 1993, doi:10.1007/978-3-662-02945-9.
-/

public section

namespace PaperLib.NumberField.BakerThueMahler

/-! ### 1. Baker–Davenport (1969), Dujella–Pethő (1998), and Homogeneous Legendre Reductions -/

/-- Under the Baker–Davenport (1969) approximation conditions `distInt (τ * q) ≤ 2 / (C * M)`
and `3 / C ≤ distInt (μ * q)`, the Dujella–Pethő margin `PaperLib.Real.dujellaPethoEps M τ μ q`
is at least `1 / C`. -/
theorem one_div_le_dujellaPethoEps_of_bakerDavenport {M q : ℕ} (hM : 1 ≤ M) {C τ μ : ℝ}
    (hC : 0 < C) (hτ : Real.distInt (τ * q) ≤ 2 / (C * M))
    (hμ : 3 / C ≤ Real.distInt (μ * q)) :
    1 / C ≤ PaperLib.Real.dujellaPethoEps M τ μ q := by
  rw [PaperLib.Real.dujellaPethoEps_def]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (M : ℝ) * Real.distInt (τ * q) ≤ 2 / C := by
    calc
      (M : ℝ) * Real.distInt (τ * q) ≤ (M : ℝ) * (2 / (C * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hτ hMpos.le
      _ = 2 / C := by field_simp [hC.ne', hMpos.ne']
  have hsub : 3 / C - 2 / C = 1 / C := by ring
  linarith

/-- Original Baker–Davenport (1969) inhomogeneous reduction theorem: if
`distInt (τ * q) ≤ 2 / (C * M)` and `3 / C ≤ distInt (μ * q)`, then every solution `(m, n) ∈ ℤ²`
with `|m| ≤ M` to `|m * τ - n + μ| < A * B ^ (-κ)` satisfies `κ < log (C * A * q) / log B`. -/
theorem bakerDavenport_1969_lt_log_div {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    {C τ μ A B κ : ℝ} (hC : 0 < C) (hA : 0 < A) (hB : 1 < B)
    (hτ : Real.distInt (τ * q) ≤ 2 / (C * M)) (hμ : 3 / C ≤ Real.distInt (μ * q))
    {m n : ℤ} (hm : m.natAbs ≤ M) (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-κ)) :
    κ < Real.log (C * A * q) / Real.log B := by
  have hε_lb : 1 / C ≤ PaperLib.Real.dujellaPethoEps M τ μ q :=
    one_div_le_dujellaPethoEps_of_bakerDavenport hM hC hτ hμ
  have hinvC_pos : 0 < 1 / C := one_div_pos.mpr hC
  have hε_pos : 0 < PaperLib.Real.dujellaPethoEps M τ μ q := lt_of_lt_of_le hinvC_pos hε_lb
  have hκ_lt : κ < Real.log (A * q / PaperLib.Real.dujellaPethoEps M τ μ q) / Real.log B :=
    PaperLib.Real.dujellaPetho_rpow_lt_log_div hq hA hB hε_pos hm hineq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAq_pos : 0 < A * (q : ℝ) := mul_pos hA hq_pos
  have hdiv_le : A * (q : ℝ) / PaperLib.Real.dujellaPethoEps M τ μ q ≤ C * A * (q : ℝ) := by
    calc
      A * (q : ℝ) / PaperLib.Real.dujellaPethoEps M τ μ q ≤ A * (q : ℝ) / (1 / C) :=
        div_le_div_of_nonneg_left hAq_pos.le hinvC_pos hε_lb
      _ = C * A * (q : ℝ) := by field_simp [hC.ne']
  have hlog_le :
      Real.log (A * (q : ℝ) / PaperLib.Real.dujellaPethoEps M τ μ q) ≤
        Real.log (C * A * (q : ℝ)) :=
    Real.log_le_log (div_pos hAq_pos hε_pos) hdiv_le
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  exact lt_of_lt_of_le hκ_lt (div_le_div_of_nonneg_right hlog_le hlogB_pos.le)

/-- Baker–Davenport (1969) self-reduction form: when the exponent equals the natural variable `m`,
an initial bound `m ≤ M` collapses directly to `(m : ℝ) < log (C * A * q) / log B`. -/
theorem bakerDavenport_1969_self_reduction {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    {C τ μ A B : ℝ} (hC : 0 < C) (hA : 0 < A) (hB : 1 < B)
    (hτ : Real.distInt (τ * q) ≤ 2 / (C * M)) (hμ : 3 / C ≤ Real.distInt (μ * q))
    {m : ℕ} {n : ℤ} (hm : m ≤ M) (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-(m : ℝ))) :
    (m : ℝ) < Real.log (C * A * q) / Real.log B := by
  have hm_int : (m : ℤ).natAbs ≤ M := by simpa using hm
  have hineq' : |((m : ℤ) : ℝ) * τ - n + μ| < A * B ^ (-(m : ℝ)) := by simpa using hineq
  exact bakerDavenport_1969_lt_log_div hM hq hC hA hB hτ hμ hm_int hineq'

/-- Natural-number floor form of the Baker–Davenport (1969) self-reduction theorem. -/
theorem bakerDavenport_1969_nat_le_floor {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    {C τ μ A B : ℝ} (hC : 0 < C) (hA : 0 < A) (hB : 1 < B)
    (hτ : Real.distInt (τ * q) ≤ 2 / (C * M)) (hμ : 3 / C ≤ Real.distInt (μ * q))
    {m : ℕ} {n : ℤ} (hm : m ≤ M) (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-(m : ℝ))) :
    m ≤ Nat.floor (Real.log (C * A * q) / Real.log B) := by
  have hlt := bakerDavenport_1969_self_reduction hM hq hC hA hB hτ hμ hm hineq
  exact Nat.le_floor hlt.le

/-- Dujella–Pethő (1998) self-reduction lemma: an initial bound `m ≤ M` collapses directly to
`(m : ℝ) < log (A * q / dujellaPethoEps M τ μ q) / log B`. -/
theorem dujellaPetho_self_reduction_lt_log_div {M q : ℕ} (hq : 1 ≤ q)
    {τ μ A B : ℝ} (hA : 0 < A) (hB : 1 < B) (hε : 0 < PaperLib.Real.dujellaPethoEps M τ μ q)
    {m : ℕ} {n : ℤ} (hm : m ≤ M) (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-(m : ℝ))) :
    (m : ℝ) < Real.log (A * q / PaperLib.Real.dujellaPethoEps M τ μ q) / Real.log B := by
  have hm_int : (m : ℤ).natAbs ≤ M := by simpa using hm
  have hineq' : |((m : ℤ) : ℝ) * τ - n + μ| < A * B ^ (-(m : ℝ)) := by simpa using hineq
  exact PaperLib.Real.dujellaPetho_rpow_lt_log_div hq hA hB hε hm_int hineq'

/-- Convergent-denominator form of the Dujella–Pethő self-reduction lemma: for an irrational `τ`
and a convergent denominator `q = (τ.convergent j).den > 6 * M` with `1 / 6 ≤ distInt (μ * q)`,
the Dujella–Pethő margin is automatically positive and `m ≤ M` collapses directly. -/
theorem dujellaPetho_self_reduction_of_convergent {τ μ A B : ℝ} (hτ : Irrational τ)
    {M j : ℕ} (hq : 6 * M < (τ.convergent j).den) (hA : 0 < A) (hB : 1 < B)
    (hμ : 1 / 6 ≤ Real.distInt (μ * (τ.convergent j).den))
    {m : ℕ} {n : ℤ} (hm : m ≤ M) (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-(m : ℝ))) :
    (m : ℝ) <
      Real.log
          (A * (τ.convergent j).den / PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den) /
        Real.log B := by
  have hε : 0 < PaperLib.Real.dujellaPethoEps M τ μ (τ.convergent j).den :=
    PaperLib.Irrational.dujellaPethoEps_pos_of_le_distInt hτ hq hμ
  have hq1 : 1 ≤ (τ.convergent j).den := (τ.convergent j).pos
  exact dujellaPetho_self_reduction_lt_log_div hq1 hA hB hε hm hineq

/-- Iterated multi-step Dujella–Pethő reduction along a finite chain of denominators `q : Fin t → ℕ`
and decreasing bounds `M : Fin (t + 1) → ℕ`. If each step `i` collapses `M i` below
`(M (i + 1) : ℝ) + 1`, then any solution with `m ≤ M 0` satisfies `m ≤ M (Fin.last t)`. -/
theorem dujellaPetho_iterated_reduction {t : ℕ} (q : Fin t → ℕ) (M : Fin (t + 1) → ℕ)
    {τ μ A B : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hq : ∀ i : Fin t, 1 ≤ q i)
    (hε : ∀ i : Fin t, 0 < PaperLib.Real.dujellaPethoEps (M i.castSucc) τ μ (q i))
    (hstep : ∀ i : Fin t,
      Real.log (A * (q i : ℝ) / PaperLib.Real.dujellaPethoEps (M i.castSucc) τ μ (q i)) /
          Real.log B ≤
        (M i.succ : ℝ) + 1)
    {m : ℕ} {n : ℤ} (hm0 : m ≤ M 0) (hineq : |(m : ℝ) * τ - n + μ| < A * B ^ (-(m : ℝ))) :
    m ≤ M (Fin.last t) := by
  suffices h : ∀ k : ℕ, (hk : k ≤ t) → m ≤ M ⟨k, Nat.lt_succ_of_le hk⟩ by
    exact h t le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact hm0
  | succ k ih =>
    intro hk
    have hkt : k < t := hk
    let i : Fin t := ⟨k, hkt⟩
    have hm_prev : m ≤ M i.castSucc := ih (Nat.le_of_lt hkt)
    have hlt := dujellaPetho_self_reduction_lt_log_div (hq i) hA hB (hε i) hm_prev hineq
    have hlt' : (m : ℝ) < (M i.succ : ℝ) + 1 := lt_of_lt_of_le hlt (hstep i)
    have hlt_nat : m < M i.succ + 1 := by exact_mod_cast hlt'
    exact Nat.lt_succ_iff.mp hlt_nat

/-- Homogeneous (`μ = 0`) Legendre continued-fraction reduction lemma: if `1 ≤ m < M` and
`M < (τ.convergent N).den`, then `|m * τ - n| < A * B ^ (-κ)` implies
`κ < log ((maxPartialQuotientPrefix τ N + 2) * A * M) / log B`. -/
theorem legendre_homogeneous_reduction {τ A B κ : ℝ} {M N m : ℕ} {n : ℤ}
    (hm1 : 1 ≤ m) (hmM : m < M) (hM : M < (τ.convergent N).den)
    (hA : 0 < A) (hB : 1 < B) (hineq : |(m : ℝ) * τ - n| < A * B ^ (-κ)) :
    κ <
      Real.log (((PaperLib.Real.maxPartialQuotientPrefix τ N : ℝ) + 2) * A * (M : ℝ)) /
        Real.log B := by
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_trans hm0 hmM)
  have hm_le_M : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM.le
  set K : ℝ := (PaperLib.Real.maxPartialQuotientPrefix τ N : ℝ) + 2
  have hK_pos : 0 < K := by positivity
  have hleg := PaperLib.Real.one_div_maxPartialQuotientPrefix_add_two_mul_sq_le_abs_sub
    (κ := τ) (x := n) hM hm0 hmM
  have hmul : 1 / (K * (m : ℝ)) ≤ |(m : ℝ) * τ - n| := by
    have h1 := mul_le_mul_of_nonneg_left hleg hm_pos.le
    have hlhs : (m : ℝ) * (1 / (K * (m : ℝ) ^ 2)) = 1 / (K * (m : ℝ)) := by
      field_simp [hK_pos.ne', hm_pos.ne']
    have hrhs : (m : ℝ) * |τ - (n : ℝ) / (m : ℝ)| = |(m : ℝ) * τ - n| := by
      calc
        (m : ℝ) * |τ - (n : ℝ) / (m : ℝ)| = |(m : ℝ)| * |τ - (n : ℝ) / (m : ℝ)| := by
          rw [abs_of_pos hm_pos]
        _ = |(m : ℝ) * (τ - (n : ℝ) / (m : ℝ))| := (abs_mul _ _).symm
        _ = |(m : ℝ) * τ - n| := by
          congr 1
          field_simp [hm_pos.ne']
    rwa [hlhs, hrhs] at h1
  have hKM_le : 1 / (K * (M : ℝ)) ≤ 1 / (K * (m : ℝ)) :=
    one_div_le_one_div_of_le (mul_pos hK_pos hm_pos) (mul_le_mul_of_nonneg_left hm_le_M hK_pos.le)
  have hchain : 1 / (K * (M : ℝ)) < A * B ^ (-κ) := lt_of_le_of_lt (le_trans hKM_le hmul) hineq
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  have hBκ_pos : 0 < B ^ κ := Real.rpow_pos_of_pos hB_pos κ
  have hpow_lt : B ^ κ < K * A * (M : ℝ) := by
    rw [Real.rpow_neg hB_pos.le] at hchain
    have hmul_pos : 0 < K * (M : ℝ) * B ^ κ := mul_pos (mul_pos hK_pos hM_pos) hBκ_pos
    have h1 := mul_lt_mul_of_pos_left hchain hmul_pos
    have h1_lhs : K * (M : ℝ) * B ^ κ * (1 / (K * (M : ℝ))) = B ^ κ := by
      field_simp [hK_pos.ne', hM_pos.ne']
    have h1_rhs : K * (M : ℝ) * B ^ κ * (A * (B ^ κ)⁻¹) = K * A * (M : ℝ) := by
      field_simp [hBκ_pos.ne']
    rwa [h1_lhs, h1_rhs] at h1
  have hlog_lt : Real.log (B ^ κ) < Real.log (K * A * (M : ℝ)) :=
    Real.log_lt_log hBκ_pos hpow_lt
  rw [Real.log_rpow hB_pos] at hlog_lt
  exact (lt_div_iff₀ (Real.log_pos hB)).mpr hlog_lt

/-- Self-reduction form of the homogeneous Legendre continued-fraction reduction lemma. -/
theorem legendre_homogeneous_self_reduction {τ A B : ℝ} {M N m : ℕ} {n : ℤ}
    (hm1 : 1 ≤ m) (hmM : m < M) (hM : M < (τ.convergent N).den)
    (hA : 0 < A) (hB : 1 < B) (hineq : |(m : ℝ) * τ - n| < A * B ^ (-(m : ℝ))) :
    (m : ℝ) <
      Real.log (((PaperLib.Real.maxPartialQuotientPrefix τ N : ℝ) + 2) * A * (M : ℝ)) /
        Real.log B :=
  legendre_homogeneous_reduction hm1 hmM hM hA hB hineq

/-! ### 2. Higher-Dimensional Inhomogeneous Lattice (de Weger / LLL-Style) Reductions -/

/-- Higher-dimensional inhomogeneous lattice reduction lemma (strict inequality version):
if the distance from a target vector `y ∈ ℝⁿ` to the integer lattice `∑ i, z_i b_i` is at least
`δ > 0`, and a lattice vector `v ∈ ℤⁿ` satisfies
`‖y - ∑ i, v_i b_i‖ < √(S + (C_scale * A * B_base ^ (-κ)) ^ 2)` with `S < δ ^ 2`, then
`κ < log (C_scale * A / √(δ ^ 2 - S)) / log B_base`. -/
theorem lattice_inhomogeneous_reduction {n : ℕ}
    {b : Fin n → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    {δ S C_scale A B_base κ : ℝ}
    (hδ : 0 < δ) (hdist : ∀ z : Fin n → ℤ, δ ≤ ‖y - ∑ i, (z i : ℝ) • b i‖)
    (hS : S < δ ^ 2) (hC : 0 < C_scale) (hA : 0 < A) (hB : 1 < B_base)
    {v : Fin n → ℤ}
    (happrox : ‖y - ∑ i, (v i : ℝ) • b i‖ <
      Real.sqrt (S + (C_scale * A * B_base ^ (-κ)) ^ 2)) :
    κ < Real.log (C_scale * A / Real.sqrt (δ ^ 2 - S)) / Real.log B_base := by
  set E : ℝ := C_scale * A * B_base ^ (-κ)
  have hB_pos : 0 < B_base := lt_trans zero_lt_one hB
  have hBκ_pos : 0 < B_base ^ κ := Real.rpow_pos_of_pos hB_pos κ
  have hE_pos : 0 < E := mul_pos (mul_pos hC hA) (Real.rpow_pos_of_pos hB_pos (-κ))
  have hδ_lt_sqrt : δ < Real.sqrt (S + E ^ 2) := lt_of_le_of_lt (hdist v) happrox
  have hSE_pos : 0 < S + E ^ 2 := by
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hδ_lt_sqrt
    linarith
  have hδ_sq_lt : δ ^ 2 < S + E ^ 2 := by
    have h1 := pow_lt_pow_left₀ hδ_lt_sqrt hδ.le (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hSE_pos.le] at h1
  have hdiff_pos : 0 < δ ^ 2 - S := sub_pos.mpr hS
  have hsqrt_diff_pos : 0 < Real.sqrt (δ ^ 2 - S) := Real.sqrt_pos.mpr hdiff_pos
  have hsqrt_lt_E : Real.sqrt (δ ^ 2 - S) < E := by
    rw [Real.sqrt_lt' hE_pos]
    linarith
  have hpow_lt : B_base ^ κ < C_scale * A / Real.sqrt (δ ^ 2 - S) := by
    have h1 : Real.sqrt (δ ^ 2 - S) < C_scale * A * (B_base ^ κ)⁻¹ := by
      simpa [E, Real.rpow_neg hB_pos.le] using hsqrt_lt_E
    have h2 : B_base ^ κ * Real.sqrt (δ ^ 2 - S) < C_scale * A := by
      have hmul := mul_lt_mul_of_pos_left h1 hBκ_pos
      calc
        B_base ^ κ * Real.sqrt (δ ^ 2 - S) < B_base ^ κ * (C_scale * A * (B_base ^ κ)⁻¹) := hmul
        _ = C_scale * A := by field_simp [hBκ_pos.ne']
    exact (lt_div_iff₀ hsqrt_diff_pos).mpr h2
  have hlog_lt : Real.log (B_base ^ κ) < Real.log (C_scale * A / Real.sqrt (δ ^ 2 - S)) :=
    Real.log_lt_log hBκ_pos hpow_lt
  rw [Real.log_rpow hB_pos] at hlog_lt
  exact (lt_div_iff₀ (Real.log_pos hB)).mpr hlog_lt

/-- Non-strict version of `lattice_inhomogeneous_reduction`: if the norm upper bound is `≤`,
then `κ ≤ log (C_scale * A / √(δ ^ 2 - S)) / log B_base`. -/
theorem lattice_inhomogeneous_reduction_le {n : ℕ}
    {b : Fin n → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    {δ S C_scale A B_base κ : ℝ}
    (hδ : 0 < δ) (hdist : ∀ z : Fin n → ℤ, δ ≤ ‖y - ∑ i, (z i : ℝ) • b i‖)
    (hS : S < δ ^ 2) (hC : 0 < C_scale) (hA : 0 < A) (hB : 1 < B_base)
    {v : Fin n → ℤ}
    (happrox : ‖y - ∑ i, (v i : ℝ) • b i‖ ≤
      Real.sqrt (S + (C_scale * A * B_base ^ (-κ)) ^ 2)) :
    κ ≤ Real.log (C_scale * A / Real.sqrt (δ ^ 2 - S)) / Real.log B_base := by
  set E : ℝ := C_scale * A * B_base ^ (-κ)
  have hB_pos : 0 < B_base := lt_trans zero_lt_one hB
  have hBκ_pos : 0 < B_base ^ κ := Real.rpow_pos_of_pos hB_pos κ
  have hE_pos : 0 < E := mul_pos (mul_pos hC hA) (Real.rpow_pos_of_pos hB_pos (-κ))
  have hδ_le_sqrt : δ ≤ Real.sqrt (S + E ^ 2) := le_trans (hdist v) happrox
  have hSE_pos : 0 < S + E ^ 2 := by
    by_contra hle
    push Not at hle
    rw [Real.sqrt_eq_zero_of_nonpos hle] at hδ_le_sqrt
    linarith
  have hδ_sq_le : δ ^ 2 ≤ S + E ^ 2 := by
    have h1 := pow_le_pow_left₀ hδ.le hδ_le_sqrt 2
    rwa [Real.sq_sqrt hSE_pos.le] at h1
  have hdiff_pos : 0 < δ ^ 2 - S := sub_pos.mpr hS
  have hsqrt_diff_pos : 0 < Real.sqrt (δ ^ 2 - S) := Real.sqrt_pos.mpr hdiff_pos
  have hsqrt_le_E : Real.sqrt (δ ^ 2 - S) ≤ E := by
    rw [Real.sqrt_le_left hE_pos.le]
    linarith
  have hpow_le : B_base ^ κ ≤ C_scale * A / Real.sqrt (δ ^ 2 - S) := by
    have h1 : Real.sqrt (δ ^ 2 - S) ≤ C_scale * A * (B_base ^ κ)⁻¹ := by
      simpa [E, Real.rpow_neg hB_pos.le] using hsqrt_le_E
    have h2 : B_base ^ κ * Real.sqrt (δ ^ 2 - S) ≤ C_scale * A := by
      have hmul := mul_le_mul_of_nonneg_left h1 hBκ_pos.le
      calc
        B_base ^ κ * Real.sqrt (δ ^ 2 - S) ≤ B_base ^ κ * (C_scale * A * (B_base ^ κ)⁻¹) := hmul
        _ = C_scale * A := by field_simp [hBκ_pos.ne']
    exact (le_div_iff₀ hsqrt_diff_pos).mpr h2
  have hlog_le : Real.log (B_base ^ κ) ≤ Real.log (C_scale * A / Real.sqrt (δ ^ 2 - S)) :=
    Real.log_le_log hBκ_pos hpow_le
  rw [Real.log_rpow hB_pos] at hlog_le
  exact (le_div_iff₀ (Real.log_pos hB)).mpr hlog_le

/-- The `(r + 1)`-dimensional de Weger reduction lattice basis in `EuclideanSpace ℝ (Fin (r + 1))`
associated with linear-form coefficients `τ : Fin r → ℝ` and scaling constant `C_scale : ℝ`.
Its first `r` basis vectors are `e_i + (C_scale * τ i) • e_r` and its last basis vector is
`C_scale • e_r`. -/
noncomputable def deWegerBasis {r : ℕ} (τ : Fin r → ℝ) (C_scale : ℝ) :
    Fin (r + 1) → EuclideanSpace ℝ (Fin (r + 1)) :=
  Fin.snoc
    (fun i : Fin r ↦
      EuclideanSpace.single i.castSucc 1 + EuclideanSpace.single (Fin.last r) (C_scale * τ i))
    (EuclideanSpace.single (Fin.last r) C_scale)

/-- Definitional unfolding of `deWegerBasis`. -/
theorem deWegerBasis_def {r : ℕ} (τ : Fin r → ℝ) (C_scale : ℝ) :
    deWegerBasis τ C_scale =
      Fin.snoc
        (fun i : Fin r ↦
          EuclideanSpace.single i.castSucc 1 + EuclideanSpace.single (Fin.last r) (C_scale * τ i))
        (EuclideanSpace.single (Fin.last r) C_scale) := by
  rw [deWegerBasis]

@[simp]
theorem deWegerBasis_castSucc {r : ℕ} (τ : Fin r → ℝ) (C_scale : ℝ) (i : Fin r) :
    deWegerBasis τ C_scale i.castSucc =
      EuclideanSpace.single i.castSucc 1 + EuclideanSpace.single (Fin.last r) (C_scale * τ i) := by
  simp [deWegerBasis]

@[simp]
theorem deWegerBasis_last {r : ℕ} (τ : Fin r → ℝ) (C_scale : ℝ) :
    deWegerBasis τ C_scale (Fin.last r) = EuclideanSpace.single (Fin.last r) C_scale := by
  simp [deWegerBasis]

/-- The `(r + 1)`-dimensional de Weger inhomogeneous target vector `(0, …, 0, -C_scale * μ)`
in `EuclideanSpace ℝ (Fin (r + 1))`. -/
noncomputable def deWegerTarget (r : ℕ) (μ C_scale : ℝ) : EuclideanSpace ℝ (Fin (r + 1)) :=
  EuclideanSpace.single (Fin.last r) (-(C_scale * μ))

/-- Definitional unfolding of `deWegerTarget`. -/
theorem deWegerTarget_def (r : ℕ) (μ C_scale : ℝ) :
    deWegerTarget r μ C_scale = EuclideanSpace.single (Fin.last r) (-(C_scale * μ)) := by
  rw [deWegerTarget]

@[simp]
theorem deWegerTarget_apply_castSucc (r : ℕ) (μ C_scale : ℝ) (i : Fin r) :
    deWegerTarget r μ C_scale i.castSucc = 0 := by
  rw [deWegerTarget_def]
  simp [EuclideanSpace.single, Fin.castSucc_ne_last]

@[simp]
theorem deWegerTarget_apply_last (r : ℕ) (μ C_scale : ℝ) :
    deWegerTarget r μ C_scale (Fin.last r) = -(C_scale * μ) := by
  rw [deWegerTarget_def]
  simp [EuclideanSpace.single]

/-- When `C_scale ≠ 0`, `deWegerBasis τ C_scale` is linearly independent over `ℝ` and therefore
spans a full-rank lattice in `EuclideanSpace ℝ (Fin (r + 1))`. -/
theorem deWegerBasis_linearIndependent {r : ℕ} (τ : Fin r → ℝ) {C_scale : ℝ}
    (hC : C_scale ≠ 0) :
    LinearIndependent ℝ (deWegerBasis τ C_scale) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcast : ∀ i : Fin r, g i.castSucc = 0 := by
    intro i
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin (r + 1)) ↦ v i.castSucc) hg
    simp only [PiLp.zero_apply, Fin.sum_univ_castSucc, deWegerBasis_castSucc, deWegerBasis_last,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      EuclideanSpace.single, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte, add_zero,
      mul_zero, Fin.castSucc_inj] at hcoord
    rw [Finset.sum_eq_single i] at hcoord
    · simpa using hcoord
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hlast : g (Fin.last r) = 0 := by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin (r + 1)) ↦ v (Fin.last r)) hg
    simp only [PiLp.zero_apply, Fin.sum_univ_castSucc, deWegerBasis_castSucc, deWegerBasis_last,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at hcoord
    have hsum0 :
        (∑ j : Fin r, g j.castSucc *
          ((if Fin.last r = j.castSucc then (1 : ℝ) else 0) + C_scale * τ j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hcast j, zero_mul]
    rw [hsum0, zero_add] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_right hC
  intro j
  exact Fin.lastCases hlast hcast j

/-- Exact squared Euclidean distance from `deWegerTarget r μ C_scale` to the lattice point
with integer coordinates `Fin.snoc m (-n)`. -/
theorem norm_sq_deWegerTarget_sub_sum {r : ℕ} (τ : Fin r → ℝ) (μ C_scale : ℝ)
    (m : Fin r → ℤ) (n : ℤ) :
    ‖deWegerTarget r μ C_scale -
        ∑ j : Fin (r + 1),
          ((Fin.snoc (α := fun _ ↦ ℤ) m (-n) j : ℤ) : ℝ) • deWegerBasis τ C_scale j‖ ^ 2 =
      (∑ i : Fin r, (m i : ℝ) ^ 2) +
        (C_scale * ((∑ i : Fin r, (m i : ℝ) * τ i) - (n : ℝ) + μ)) ^ 2 := by
  set v : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) m (-n)
  set w : EuclideanSpace ℝ (Fin (r + 1)) :=
    deWegerTarget r μ C_scale - ∑ j : Fin (r + 1), (v j : ℝ) • deWegerBasis τ C_scale j
  have hw_cast : ∀ k : Fin r, w k.castSucc = -(m k : ℝ) := by
    intro k
    have hsum :
        (∑ j : Fin (r + 1), (v j : ℝ) • deWegerBasis τ C_scale j) k.castSucc = (m k : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last, deWegerBasis_castSucc, deWegerBasis_last,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        EuclideanSpace.single, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte, add_zero,
        mul_zero, Fin.castSucc_inj]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Ne.symm hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    simp only [w, PiLp.sub_apply, deWegerTarget_apply_castSucc, hsum, zero_sub]
  have hw_last :
      w (Fin.last r) = -(C_scale * ((∑ i : Fin r, (m i : ℝ) * τ i) - (n : ℝ) + μ)) := by
    have hsum :
        (∑ j : Fin (r + 1), (v j : ℝ) • deWegerBasis τ C_scale j) (Fin.last r) =
          (∑ i : Fin r, (m i : ℝ) * (C_scale * τ i)) - (n : ℝ) * C_scale := by
      rw [Fin.sum_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last, deWegerBasis_castSucc, deWegerBasis_last,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, Int.cast_neg, neg_mul]
      have hne : ∀ i : Fin r, Fin.last r ≠ i.castSucc := fun i ↦ (Fin.castSucc_ne_last i).symm
      simp [hne, sub_eq_add_neg]
    simp only [w, PiLp.sub_apply, deWegerTarget_apply_last, hsum]
    have hrewrite :
        (∑ i : Fin r, (m i : ℝ) * (C_scale * τ i)) =
          ∑ i : Fin r, C_scale * ((m i : ℝ) * τ i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hrewrite, ← Finset.mul_sum]
    ring
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, hw_cast, hw_last, neg_sq]

/-- Higher-dimensional de Weger linear-form lattice reduction theorem:
if the distance from `deWegerTarget r μ C_scale` to the integer lattice generated by
`deWegerBasis τ C_scale` is at least `δ > 0` with `∑ i, (M i) ^ 2 < δ ^ 2`, then any integer
solution `(m, n)` with `|m_i| ≤ M_i` and `|∑ m_i τ_i - n + μ| < A * B ^ (-κ)` satisfies
`κ < log (C_scale * A / √(δ ^ 2 - ∑ i, (M i) ^ 2)) / log B`. -/
theorem deWeger_lattice_reduction_of_dist_lb {r : ℕ} (τ : Fin r → ℝ) (M : Fin r → ℝ)
    {μ C_scale δ A B κ : ℝ}
    (hδ : 0 < δ)
    (hdist : ∀ z : Fin (r + 1) → ℤ,
      δ ≤ ‖deWegerTarget r μ C_scale - ∑ j, (z j : ℝ) • deWegerBasis τ C_scale j‖)
    (hM_sum : ∑ i : Fin r, (M i) ^ 2 < δ ^ 2)
    (hC : 0 < C_scale) (hA : 0 < A) (hB : 1 < B)
    {m : Fin r → ℤ} {n : ℤ} (hm : ∀ i : Fin r, |(m i : ℝ)| ≤ M i)
    (hineq : |(∑ i : Fin r, (m i : ℝ) * τ i) - (n : ℝ) + μ| < A * B ^ (-κ)) :
    κ < Real.log (C_scale * A / Real.sqrt (δ ^ 2 - ∑ i : Fin r, (M i) ^ 2)) / Real.log B := by
  let v : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) m (-n)
  have hsum_le : ∑ i : Fin r, (m i : ℝ) ^ 2 ≤ ∑ i : Fin r, (M i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have hsq := pow_le_pow_left₀ (abs_nonneg (m i : ℝ)) (hm i) 2
    simpa [sq_abs] using hsq
  have hlast_lt :
      (C_scale * ((∑ i : Fin r, (m i : ℝ) * τ i) - (n : ℝ) + μ)) ^ 2 <
        (C_scale * A * B ^ (-κ)) ^ 2 := by
    have hmul :
        |C_scale * ((∑ i : Fin r, (m i : ℝ) * τ i) - (n : ℝ) + μ)| <
          C_scale * A * B ^ (-κ) := by
      rw [abs_mul, abs_of_pos hC]
      calc
        C_scale * |(∑ i : Fin r, (m i : ℝ) * τ i) - (n : ℝ) + μ|
            < C_scale * (A * B ^ (-κ)) := mul_lt_mul_of_pos_left hineq hC
        _ = C_scale * A * B ^ (-κ) := by ring
    have hsq := pow_lt_pow_left₀ hmul (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hsq
    exact hsq
  have hnorm_sq_lt :
      ‖deWegerTarget r μ C_scale - ∑ j, (v j : ℝ) • deWegerBasis τ C_scale j‖ ^ 2 <
        (∑ i : Fin r, (M i) ^ 2) + (C_scale * A * B ^ (-κ)) ^ 2 := by
    rw [norm_sq_deWegerTarget_sub_sum]
    linarith
  have happrox :
      ‖deWegerTarget r μ C_scale - ∑ j, (v j : ℝ) • deWegerBasis τ C_scale j‖ <
        Real.sqrt ((∑ i : Fin r, (M i) ^ 2) + (C_scale * A * B ^ (-κ)) ^ 2) := by
    rw [Real.lt_sqrt (norm_nonneg _)]
    exact hnorm_sq_lt
  exact lattice_inhomogeneous_reduction hδ hdist hM_sum hC hA hB happrox

/-! ### 3. Pethő–de Weger (1986) Exponential-vs-Polynomial Bootstrap Inequalities -/

private lemma one_lt_two_pow_succ_mul_log_pow {h b : ℝ} (hh : 1 ≤ h)
    (hb : (4 * h ^ 2) ^ h < 2 * b) :
    1 < 2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h := by
  have h4h2 : (4 : ℝ) ≤ 4 * h ^ 2 := by nlinarith
  have h4_le_pow : (4 : ℝ) ≤ (4 * h ^ 2) ^ h := by
    calc
      (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ (4 * h ^ 2) ^ (1 : ℝ) := by simpa using h4h2
      _ ≤ (4 * h ^ 2) ^ h := Real.rpow_le_rpow_of_exponent_le (by linarith) hh
  have hb_gt_2 : (2 : ℝ) < b := by linarith [lt_of_le_of_lt h4_le_pow hb]
  have hexp_lt_2b : Real.exp 1 < 2 * b := lt_trans Real.exp_one_lt_three (by linarith)
  have hlog_gt_1 : 1 < Real.log (2 * b) := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hexp_lt_2b
    simpa [Real.log_exp] using h1
  have hlog_pow_ge_1 : 1 ≤ (Real.log (2 * b)) ^ h :=
    Real.one_le_rpow hlog_gt_1.le (by linarith)
  have h2pow_ge_4 : (4 : ℝ) ≤ 2 ^ (h + 1) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (h + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h8_lt : (8 : ℝ) < 2 ^ (h + 1) * b := by nlinarith
  nlinarith

/-- General Pethő–de Weger (1986) bootstrap inequality (sharp `max` form):
for `h ≥ 1`, `a ≥ 0`, and `(4 * h ^ 2) ^ h < 2 * b`, any real `x` satisfying
`x ≤ a + b * (Real.log x) ^ h` satisfies
`x ≤ max (2 * a) (2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h)`. -/
theorem pethoDeWeger_le_max_of_le_add_mul_log_pow {h a b x : ℝ}
    (hh : 1 ≤ h) (hb : (4 * h ^ 2) ^ h < 2 * b)
    (hx : x ≤ a + b * (Real.log x) ^ h) :
    x ≤ max (2 * a) (2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h) := by
  have h1_lt : 1 < 2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h :=
    one_lt_two_pow_succ_mul_log_pow hh hb
  by_cases hx1 : x ≤ 1
  · exact le_trans (le_trans hx1 h1_lt.le) (le_max_right _ _)
  · push Not at hx1
    by_cases hxa : x ≤ 2 * a
    · exact le_trans hxa (le_max_left _ _)
    · push Not at hxa
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hlog_pow_pos : 0 < (Real.log x) ^ h := Real.rpow_pos_of_pos hlog_pos h
      have hhalf : x < (2 * b) * (Real.log x) ^ h := by linarith
      have hdiv : x / (Real.log x) ^ h < 2 * b := (div_lt_iff₀ hlog_pow_pos).mpr hhalf
      have hlt := PaperLib.Real.lt_two_pow_mul_log_pow_of_div_log_pow_lt hh hb hdiv
      have hpow_eq : (2 : ℝ) ^ h * (2 * b) * (Real.log (2 * b)) ^ h =
          2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
      rw [hpow_eq] at hlt
      exact le_trans hlt.le (le_max_right _ _)

/-- General Pethő–de Weger (1986) bootstrap inequality (additive form):
for `h ≥ 1`, `a ≥ 0`, and `(4 * h ^ 2) ^ h < 2 * b`, any real `x` satisfying
`x ≤ a + b * (Real.log x) ^ h` satisfies
`x ≤ 2 * a + 2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h`. -/
theorem pethoDeWeger_le_of_le_add_mul_log_pow {h a b x : ℝ}
    (hh : 1 ≤ h) (ha : 0 ≤ a) (hb : (4 * h ^ 2) ^ h < 2 * b)
    (hx : x ≤ a + b * (Real.log x) ^ h) :
    x ≤ 2 * a + 2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h := by
  have hmax := pethoDeWeger_le_max_of_le_add_mul_log_pow hh hb hx
  have hterm_pos : 0 < 2 ^ (h + 1) * b * (Real.log (2 * b)) ^ h :=
    lt_trans zero_lt_one (one_lt_two_pow_succ_mul_log_pow hh hb)
  exact le_trans hmax (max_le (by linarith) (by linarith))

/-- Linear-logarithm (`h = 1`) Pethő–de Weger bootstrap inequality:
if `0 ≤ a`, `2 < b`, and `x ≤ a + b * Real.log x`, then `x ≤ 2 * a + 4 * b * Real.log (2 * b)`. -/
theorem pethoDeWeger_linear_log {a b x : ℝ} (ha : 0 ≤ a) (hb : 2 < b)
    (hx : x ≤ a + b * Real.log x) :
    x ≤ 2 * a + 4 * b * Real.log (2 * b) := by
  have hcond : (4 * (1 : ℝ) ^ 2) ^ (1 : ℝ) < 2 * b := by norm_num; linarith
  have hx' : x ≤ a + b * (Real.log x) ^ (1 : ℝ) := by simpa [Real.rpow_one] using hx
  have hres := pethoDeWeger_le_of_le_add_mul_log_pow le_rfl ha hcond hx'
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) + 1) = 4 := by norm_num
  simpa [h2pow, Real.rpow_one] using hres

/-- Squared-logarithm (`h = 2`) Pethő–de Weger bootstrap inequality, matching the exponent of
Laurent's linear forms in two logarithms:
if `0 ≤ a`, `128 < b`, and `x ≤ a + b * (Real.log x) ^ 2`, then
`x ≤ 2 * a + 8 * b * (Real.log (2 * b)) ^ 2`. -/
theorem pethoDeWeger_sq_log {a b x : ℝ} (ha : 0 ≤ a) (hb : 128 < b)
    (hx : x ≤ a + b * (Real.log x) ^ 2) :
    x ≤ 2 * a + 8 * b * (Real.log (2 * b)) ^ 2 := by
  have hcond : (4 * (2 : ℝ) ^ 2) ^ (2 : ℝ) < 2 * b := by norm_num; linarith
  have hx' : x ≤ a + b * (Real.log x) ^ (2 : ℝ) := by
    simpa [Real.rpow_two] using hx
  have hres := pethoDeWeger_le_of_le_add_mul_log_pow (by norm_num : (1 : ℝ) ≤ 2) ha hcond hx'
  have h2pow : (2 : ℝ) ^ ((2 : ℝ) + 1) = 8 := by norm_num
  simpa [h2pow, Real.rpow_two] using hres

/-- Direct exponential-vs-logarithmic-power bootstrap inequality for Diophantine equations:
if `0 < c`, `1 ≤ h`, `1 ≤ A`, `(4 * h ^ 2) ^ h < 2 * (C / c)`, and
`Real.exp (-C * (Real.log x) ^ h) ≤ A * Real.exp (-c * x)`, then
`x ≤ 2 * (Real.log A / c) + 2 ^ (h + 1) * (C / c) * (Real.log (2 * C / c)) ^ h`. -/
theorem pethoDeWeger_exp_vs_log_pow {c h A C x : ℝ}
    (hc : 0 < c) (hh : 1 ≤ h) (hA : 1 ≤ A) (hC : (4 * h ^ 2) ^ h < 2 * (C / c))
    (hineq : Real.exp (-C * (Real.log x) ^ h) ≤ A * Real.exp (-c * x)) :
    x ≤ 2 * (Real.log A / c) + 2 ^ (h + 1) * (C / c) * (Real.log (2 * C / c)) ^ h := by
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog := Real.log_le_log (Real.exp_pos _) hineq
  rw [Real.log_exp, Real.log_mul hA_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hx_le : x ≤ Real.log A / c + (C / c) * (Real.log x) ^ h := by
    have hdiv : x ≤ (Real.log A + C * (Real.log x) ^ h) / c :=
      (le_div_iff₀ hc).mpr (by linarith)
    calc
      x ≤ (Real.log A + C * (Real.log x) ^ h) / c := hdiv
      _ = Real.log A / c + (C / c) * (Real.log x) ^ h := by ring
  have ha : 0 ≤ Real.log A / c := div_nonneg (Real.log_nonneg hA) hc.le
  have hres := pethoDeWeger_le_of_le_add_mul_log_pow hh ha hC hx_le
  simpa [mul_div_assoc] using hres

/-! ### 4. Instantiated Non-Vacuity Witnesses -/

private lemma witness_sqrt_two_mul_q_sub_p :
    |Real.sqrt 2 * (2326317944764069484905 : ℕ) - (3289910387877251662993 : ℤ)| =
      1 / ((2326317944764069484905 : ℝ) * Real.sqrt 2 + (3289910387877251662993 : ℝ)) := by
  set p : ℝ := 3289910387877251662993
  set q : ℝ := 2326317944764069484905
  have hsum_pos : 0 < q * Real.sqrt 2 + p := by positivity
  have hdiff_mul : (Real.sqrt 2 * q - p) * (q * Real.sqrt 2 + p) = 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpell : 2 * q ^ 2 - p ^ 2 = 1 := by norm_num [p, q]
    calc
      (Real.sqrt 2 * q - p) * (q * Real.sqrt 2 + p) = Real.sqrt 2 ^ 2 * q ^ 2 - p ^ 2 := by ring
      _ = 2 * q ^ 2 - p ^ 2 := by rw [hsq]
      _ = 1 := hpell
  have hdiff_eq : Real.sqrt 2 * q - p = 1 / (q * Real.sqrt 2 + p) := by
    rw [eq_div_iff hsum_pos.ne']
    exact hdiff_mul
  have hdiff_pos : 0 < Real.sqrt 2 * q - p := by
    rw [hdiff_eq]
    exact one_div_pos.mpr hsum_pos
  have hcast :
      Real.sqrt 2 * ((2326317944764069484905 : ℕ) : ℝ) - ((3289910387877251662993 : ℤ) : ℝ) =
        Real.sqrt 2 * q - p := by
    norm_num [p, q]
  rw [hcast, abs_of_pos hdiff_pos, hdiff_eq]

/- Mandatory instantiated Baker–Davenport collapse witness: using the 56th convergent denominator
`q = 2326317944764069484905` of `√2` (which satisfies the negative Pell equation
`3289910387877251662993 ^ 2 - 2 * q ^ 2 = -1` and is odd), an initial bound `m ≤ 10 ^ 20` on
`|m * √2 - n + 1 / 2| < 10 * 3 ^ (-m)` collapses directly to `m ≤ 50`. -/
example {m : ℕ} {n : ℤ}
    (hm : m ≤ 10 ^ 20)
    (hineq : |(m : ℝ) * Real.sqrt 2 - (n : ℝ) + 1 / 2| < 10 * (3 : ℝ) ^ (-(m : ℝ))) :
    m ≤ 50 := by
  let q : ℕ := 2326317944764069484905
  let p : ℤ := 3289910387877251662993
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hdenom_gt : 2 * (q : ℝ) < (q : ℝ) * Real.sqrt 2 + (p : ℝ) := by
    have h1 : (q : ℝ) ≤ (q : ℝ) * Real.sqrt 2 := by nlinarith
    have h2 : (q : ℝ) < (p : ℝ) := by norm_num [p, q]
    linarith
  have hτ : Real.distInt (Real.sqrt 2 * q) ≤ 2 / (7 * (10 ^ 20 : ℕ)) := by
    have h1 : Real.distInt (Real.sqrt 2 * q) ≤ |Real.sqrt 2 * q - p| :=
      (Real.isLeast_abs_sub_int_distInt (Real.sqrt 2 * q)).2 ⟨p, rfl⟩
    have h2 : |Real.sqrt 2 * q - p| < 1 / (2 * (q : ℝ)) := by
      rw [witness_sqrt_two_mul_q_sub_p]
      exact one_div_lt_one_div_of_lt (by positivity) hdenom_gt
    have h3 : 1 / (2 * (q : ℝ)) ≤ 2 / (7 * ((10 ^ 20 : ℕ) : ℝ)) := by norm_num [q]
    exact le_trans h1 (le_trans h2.le h3)
  have hμ : 3 / (7 : ℝ) ≤ Real.distInt ((1 / 2 : ℝ) * q) := by
    have hhalf_eq :
        (1 / 2 : ℝ) * (q : ℝ) = (1 / 2 : ℝ) + ((1163158972382034742452 : ℤ) : ℝ) := by
      norm_num [q]
    rw [hhalf_eq, Real.distInt_add_intCast, Real.distInt_half]
    norm_num
  have hlt := bakerDavenport_1969_self_reduction (M := 10 ^ 20) (q := q) (C := 7)
    (by norm_num) (by norm_num [q]) (by norm_num) (by norm_num) (by norm_num) hτ hμ hm hineq
  have hnum_lt : 7 * 10 * (q : ℝ) < (3 : ℝ) ^ (50 : ℕ) := by norm_num [q]
  have hlog_lt : Real.log (7 * 10 * (q : ℝ)) < 50 * Real.log 3 := by
    have h1 := Real.log_lt_log (by positivity) hnum_lt
    simpa [Real.log_pow] using h1
  have hdiv_lt : Real.log (7 * 10 * (q : ℝ)) / Real.log 3 < 50 :=
    (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mpr hlog_lt
  have hm_lt : (m : ℝ) < 50 := lt_trans hlt hdiv_lt
  have hm_nat : m < 50 := by exact_mod_cast hm_lt
  omega

/- The explicit Pell pair `(3289910387877251662993, 2326317944764069484905)` used above is
genuinely a continued-fraction convergent of `√2`. -/
example :
    ∃ k : ℕ, (3289910387877251662993 : ℚ) / 2326317944764069484905 =
      (Real.sqrt 2).convergent k := by
  let p : ℤ := 3289910387877251662993
  let q : ℕ := 2326317944764069484905
  have hq_pos : (0 : ℝ) < (q : ℝ) := by norm_num [q]
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hdenom_gt : 2 * (q : ℝ) < (q : ℝ) * Real.sqrt 2 + (p : ℝ) := by
    have h1 : (q : ℝ) ≤ (q : ℝ) * Real.sqrt 2 := by nlinarith
    have h2 : (q : ℝ) < (p : ℝ) := by norm_num [p, q]
    linarith
  have happrox : |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| < 1 / (2 * (q : ℝ) ^ 2) := by
    have heq : |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| = |Real.sqrt 2 * (q : ℝ) - (p : ℝ)| / (q : ℝ) := by
      calc
        |Real.sqrt 2 - (p : ℝ) / (q : ℝ)| = |(Real.sqrt 2 * (q : ℝ) - (p : ℝ)) / (q : ℝ)| := by
          congr 1
          field_simp [hq_pos.ne']
        _ = |Real.sqrt 2 * (q : ℝ) - (p : ℝ)| / |(q : ℝ)| := abs_div _ _
        _ = |Real.sqrt 2 * (q : ℝ) - (p : ℝ)| / (q : ℝ) := by rw [abs_of_pos hq_pos]
    rw [heq, witness_sqrt_two_mul_q_sub_p, div_div, mul_comm _ (q : ℝ)]
    have hmul_lt : 2 * (q : ℝ) ^ 2 < (q : ℝ) * ((q : ℝ) * Real.sqrt 2 + (p : ℝ)) := by
      nlinarith
    exact one_div_lt_one_div_of_lt (by positivity) hmul_lt
  simpa [p, q] using
    PaperLib.Real.exists_convergent_of_abs_sub_int_div_lt (by norm_num [q] : 0 < q) happrox

/- Concrete non-vacuity witness for `pethoDeWeger_sq_log` with `a = 10`, `b = 200`, `x = 1000`. -/
example :
    (0 : ℝ) ≤ 10 ∧ (128 : ℝ) < 200 ∧
      (1000 : ℝ) ≤ 10 + 200 * (Real.log 1000) ^ 2 ∧
      (1000 : ℝ) ≤ 2 * 10 + 8 * 200 * (Real.log (2 * 200)) ^ 2 := by
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog1000 : (6 : ℝ) < Real.log 1000 := by
    have hpow : (2 : ℝ) ^ (9 : ℕ) < 1000 := by norm_num
    have h1 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hineq : (1000 : ℝ) ≤ 10 + 200 * (Real.log 1000) ^ 2 := by nlinarith
  refine ⟨by norm_num, by norm_num, hineq, ?_⟩
  exact pethoDeWeger_sq_log (by norm_num) (by norm_num) hineq

/- Concrete `n = 2` non-vacuity witness for `lattice_inhomogeneous_reduction` using the standard
integer lattice `ℤ²` and target `(1 / 2, 1 / 2)` at exact lattice distance `√(1 / 2)`. -/
example :
    ∃ (b : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2))
      (δ S C_scale A B_base κ : ℝ) (v : Fin 2 → ℤ),
      0 < δ ∧
      (∀ z : Fin 2 → ℤ, δ ≤ ‖y - ∑ i, (z i : ℝ) • b i‖) ∧
      S < δ ^ 2 ∧ 0 < C_scale ∧ 0 < A ∧ 1 < B_base ∧
      ‖y - ∑ i, (v i : ℝ) • b i‖ < Real.sqrt (S + (C_scale * A * B_base ^ (-κ)) ^ 2) ∧
      κ < Real.log (C_scale * A / Real.sqrt (δ ^ 2 - S)) / Real.log B_base := by
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let y : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 / 2) + EuclideanSpace.single 1 (1 / 2)
  let δ : ℝ := Real.sqrt (1 / 2)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by norm_num)
  have hdist : ∀ z : Fin 2 → ℤ, δ ≤ ‖y - ∑ i, (z i : ℝ) • b i‖ := by
    intro z
    rw [Real.sqrt_le_left (norm_nonneg _), EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    have hcoord : ∀ j : Fin 2, (y - ∑ i, (z i : ℝ) • b i) j = 1 / 2 - (z j : ℝ) := by
      intro j
      fin_cases j <;>
        simp [y, b, Fin.sum_univ_two, EuclideanSpace.single]
    have hquarter : ∀ k : ℤ, (1 / 4 : ℝ) ≤ (1 / 2 - (k : ℝ)) ^ 2 := by
      intro k
      have hne : (1 - 2 * k : ℤ) ≠ 0 := by omega
      have hge1 : (1 : ℝ) ≤ |(1 - 2 * (k : ℝ))| := by
        have h1 : (1 : ℤ) ≤ |1 - 2 * k| := Int.one_le_abs hne
        exact_mod_cast h1
      have hsq : (1 : ℝ) ≤ (1 - 2 * (k : ℝ)) ^ 2 := by
        have h2 := pow_le_pow_left₀ zero_le_one hge1 2
        simpa [sq_abs] using h2
      nlinarith
    simp only [Real.norm_eq_abs, sq_abs, hcoord]
    linarith [hquarter (z 0), hquarter (z 1)]
  have hS : (1 / 4 : ℝ) < δ ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hy_norm : ‖y - ∑ i : Fin 2, ((0 : Fin 2 → ℤ) i : ℝ) • b i‖ <
      Real.sqrt ((1 / 4 : ℝ) + (1 * 2 * (2 : ℝ) ^ (-(1 : ℝ))) ^ 2) := by
    rw [Real.lt_sqrt (norm_nonneg _), EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp only [Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero, sub_zero,
      Real.norm_eq_abs, sq_abs, y, PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]
    norm_num
  refine ⟨b, y, δ, 1 / 4, 1, 2, 2, 1, 0, hδ, hdist, hS, by norm_num, by norm_num, by norm_num,
    hy_norm, ?_⟩
  exact lattice_inhomogeneous_reduction hδ hdist hS (by norm_num) (by norm_num) (by norm_num)
    hy_norm

/- Concrete `r = 1` non-vacuity witness for `deWeger_lattice_reduction_of_dist_lb` with
`τ = ![1 / 3]`, `μ = 1 / 2`, `C_scale = 6`, and exact lattice distance lower bound `δ = 1`. -/
example :
    ∃ (τ M : Fin 1 → ℝ) (μ C_scale δ A B κ : ℝ) (m : Fin 1 → ℤ) (n : ℤ),
      0 < δ ∧
      (∀ z : Fin 2 → ℤ,
        δ ≤ ‖deWegerTarget 1 μ C_scale - ∑ j, (z j : ℝ) • deWegerBasis τ C_scale j‖) ∧
      (∑ i : Fin 1, (M i) ^ 2) < δ ^ 2 ∧
      0 < C_scale ∧ 0 < A ∧ 1 < B ∧
      (∀ i : Fin 1, |(m i : ℝ)| ≤ M i) ∧
      |(∑ i : Fin 1, (m i : ℝ) * τ i) - (n : ℝ) + μ| < A * B ^ (-κ) ∧
      κ < Real.log (C_scale * A / Real.sqrt (δ ^ 2 - ∑ i : Fin 1, (M i) ^ 2)) / Real.log B := by
  let τ : Fin 1 → ℝ := fun _ ↦ 1 / 3
  let M : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hdist : ∀ z : Fin 2 → ℤ,
      (1 : ℝ) ≤ ‖deWegerTarget 1 (1 / 2) 6 - ∑ j, (z j : ℝ) • deWegerBasis τ 6 j‖ := by
    intro z
    have hlast :
        (deWegerTarget 1 (1 / 2) 6 - ∑ j, (z j : ℝ) • deWegerBasis τ 6 j) (Fin.last 1) =
          -((3 + 2 * z 0 + 6 * z 1 : ℤ) : ℝ) := by
      simp only [PiLp.sub_apply, deWegerTarget_apply_last, Fin.sum_univ_two, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
      have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h0, h1, deWegerBasis_castSucc, deWegerBasis_last]
      simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, τ]
      have hne : Fin.last 1 ≠ (0 : Fin 1).castSucc := by decide
      simp only [hne, ↓reduceIte, zero_add]
      push_cast
      ring
    have hodd : (3 + 2 * z 0 + 6 * z 1 : ℤ) ≠ 0 := by omega
    have habs_ge : (1 : ℝ) ≤ |((3 + 2 * z 0 + 6 * z 1 : ℤ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |3 + 2 * z 0 + 6 * z 1| := Int.one_le_abs hodd
      exact_mod_cast h1
    have hle_norm :
        ‖(deWegerTarget 1 (1 / 2) 6 - ∑ j, (z j : ℝ) • deWegerBasis τ 6 j) (Fin.last 1)‖ ≤
          ‖deWegerTarget 1 (1 / 2) 6 - ∑ j, (z j : ℝ) • deWegerBasis τ 6 j‖ :=
      PiLp.norm_apply_le _ (Fin.last 1)
    rw [hlast, Real.norm_eq_abs, abs_neg] at hle_norm
    exact le_trans habs_ge hle_norm
  have hM_sum : (∑ i : Fin 1, (M i) ^ 2) < (1 : ℝ) ^ 2 := by
    simp [M]; norm_num
  have hm : ∀ i : Fin 1, |((0 : Fin 1 → ℤ) i : ℝ)| ≤ M i := by
    intro i; simp [M]
  have hineq :
      |(∑ i : Fin 1, ((0 : Fin 1 → ℤ) i : ℝ) * τ i) - ((0 : ℤ) : ℝ) + 1 / 2| <
        1 * (2 : ℝ) ^ (-(0 : ℝ)) := by
    simp; norm_num
  refine ⟨τ, M, 1 / 2, 6, 1, 1, 2, 0, 0, 0, zero_lt_one, hdist, hM_sum, by norm_num, by norm_num,
    by norm_num, hm, hineq, ?_⟩
  exact deWeger_lattice_reduction_of_dist_lb τ M zero_lt_one hdist hM_sum (by norm_num)
    (by norm_num) (by norm_num) hm hineq

end PaperLib.NumberField.BakerThueMahler
