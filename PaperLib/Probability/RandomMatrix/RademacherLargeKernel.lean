module

public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.RandomMatrix.RademacherIntegerKernel
import PaperLib.Probability.SparseRandomMatrix.FiniteFieldAtom
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large-Support Rademacher Kernel Bounds and Regime Union Bounds

This module establishes elementary asymptotic estimates and probability upper bounds over
`ProbabilityTheory.uniformBoolCubeMeasure` for minimal full-support kernel events of submatrices of
$h \times N$ $\pm 1$ matrices across both small-support ($3 \le s \le \lfloor c_0 h \rfloor$) and
large-support ($\lfloor c_0 h \rfloor < s \le \lfloor (1 - \varepsilon) \lceil \delta h \rceil
\rfloor$)
regimes, supporting the Ferber--Sah--Sawhney--Zhu minimum distance threshold under standard Lean
axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.minimalSupportKerEvent`: event that an $h \times N$ Boolean
  matrix admits an $s$-column submatrix whose kernel is nontrivial and exclusively full-support.

## Main results

- `PaperLib.ProbabilityTheory.mem_minimalSupportKerEvent_iff`: membership characterization for
  `PaperLib.ProbabilityTheory.minimalSupportKerEvent`.
- `PaperLib.ProbabilityTheory.choose_le_three_mul_div_pow`,
  `PaperLib.ProbabilityTheory.pow_mul_half_pow_le`,
  `PaperLib.ProbabilityTheory.rpow_sqrt_mul_half_pow_le`: elementary binomial and exponential
  decay bounds.
- `PaperLib.ProbabilityTheory.uniformBoolCubeMeasure_real_exists_largeSupport_ker_le`:
  fixed-sparsity large-support kernel probability bound via prime-modulus pigeonhole and
  finite-field Halász anti-concentration.
- `PaperLib.ProbabilityTheory.uniformBoolCubeMeasure_real_iUnion_smallSupport_ker_le`,
  `PaperLib.ProbabilityTheory.uniformBoolCubeMeasure_real_iUnion_largeSupport_ker_le`: regime
  union bounds over $3 \le s \le s_0$ and $s_0 < s \le k$ bounded by $\eta / 4$.

## References

- A. Ferber, A. Sah, M. Sawhney, and Y. Zhu, *Sparse recovery properties of discrete random
  matrices*, Combinatorics, Probability and Computing 32 (2023), no. 2, 316--325.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Minimal Full-Support Kernel Event -/

/-- Event on `Fin h × Fin N → Bool` that there exists an $s$-element column subset $S$ whose
induced $h \times s$ $\pm 1$ submatrix has a nonzero kernel vector and has every nonzero kernel
vector fully supported on $S$. -/
def minimalSupportKerEvent (h N s : ℕ) : Set (Fin h × Fin N → Bool) :=
  {ω | ∃ (S : Finset (Fin N)) (hS : S.card = s),
    ∃ u : Fin s → ℝ, u ≠ 0 ∧
      (∀ v : Fin s → ℝ, v ≠ 0 →
        (Matrix.of fun i j ↦
          if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ v = 0 →
        ∀ j, v j ≠ 0) ∧
      (Matrix.of fun i j ↦
        if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ u = 0}

/-- Membership characterization for `PaperLib.ProbabilityTheory.minimalSupportKerEvent`. -/
theorem mem_minimalSupportKerEvent_iff {h N s : ℕ} (ω : Fin h × Fin N → Bool) :
    ω ∈ minimalSupportKerEvent h N s ↔
      ∃ (S : Finset (Fin N)) (hS : S.card = s),
        ∃ u : Fin s → ℝ, u ≠ 0 ∧
          (∀ v : Fin s → ℝ, v ≠ 0 →
            (Matrix.of fun i j ↦
              if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ v = 0 →
            ∀ j, v j ≠ 0) ∧
          (Matrix.of fun i j ↦
            if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1) *ᵥ u = 0 :=
  Iff.rfl

/-! ### Elementary Binomial and Exponential Decay Bounds -/

/-- Upper bound $\binom{N}{s} \le (3 N / s)^s$ for $s \ge 1$. -/
theorem choose_le_three_mul_div_pow {N s : ℕ} (hs : 1 ≤ s) :
    (N.choose s : ℝ) ≤ (3 * (N : ℝ) / (s : ℝ)) ^ s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hpow_fact : ∀ m : ℕ, ((m : ℝ) ^ m) ≤ (3 : ℝ) ^ m * (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · norm_num
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hstep : ((k + 1 : ℕ) : ℝ) ^ k ≤ 3 * (k : ℝ) ^ k := by
          have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
            have hle := Real.add_one_le_exp (1 / (k : ℝ))
            calc (1 + 1 / (k : ℝ)) ^ k
                = (1 / (k : ℝ) + 1) ^ k := by ring
              _ ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hle k
              _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
              _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
          have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have heq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
            push_cast; field_simp [hk_pos.ne']
          rw [heq, mul_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right (h1.trans hexp3) (pow_nonneg hk_pos.le k)
        calc ((k + 1 : ℕ) : ℝ) ^ (k + 1)
            = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ k := pow_succ' _ _
          _ ≤ ((k + 1 : ℕ) : ℝ) * (3 * (k : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
          _ ≤ ((k + 1 : ℕ) : ℝ) * (3 * ((3 : ℝ) ^ k * (k.factorial : ℝ))) := by gcongr
          _ = (3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; ring
  have hcf_nat : N.choose s * s.factorial ≤ N ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N s
  have hcf : (N.choose s : ℝ) * (s.factorial : ℝ) ≤ (N : ℝ) ^ s := by exact_mod_cast hcf_nat
  have hmul : (N.choose s : ℝ) * (s : ℝ) ^ s ≤ (3 * (N : ℝ)) ^ s := by
    calc (N.choose s : ℝ) * (s : ℝ) ^ s
        ≤ (N.choose s : ℝ) * ((3 : ℝ) ^ s * (s.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpow_fact s) (Nat.cast_nonneg _)
      _ = (3 : ℝ) ^ s * ((N.choose s : ℝ) * (s.factorial : ℝ)) := by ring
      _ ≤ (3 : ℝ) ^ s * (N : ℝ) ^ s := mul_le_mul_of_nonneg_left hcf (by positivity)
      _ = (3 * (N : ℝ)) ^ s := (mul_pow 3 (N : ℝ) s).symm
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hs_pos s)).mpr hmul

/-- Polynomial-times-exponential decay: $h^M (1 / 2)^h \le 2^{M + 1} (M + 1)! / h$ for
$h \ge 1$. -/
theorem pow_mul_half_pow_le {M h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) ^ M * (1 / 2 : ℝ) ^ h ≤ (2 ^ (M + 1) * ((M + 1).factorial : ℝ)) / (h : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hhalf_exp : (1 / 2 : ℝ) ^ h ≤ Real.exp (-(h : ℝ) / 2) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc (1 / 2 : ℝ) ^ h = (Real.exp (-Real.log 2)) ^ h := by
          rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
      _ = Real.exp (-(h : ℝ) * Real.log 2) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(h : ℝ) / 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hpoly := Real.pow_div_factorial_le_exp ((h : ℝ) / 2) (by positivity) (M + 1)
  have hexp_neg : Real.exp (-(h : ℝ) / 2) ≤ ((M + 1).factorial : ℝ) / ((h : ℝ) / 2) ^ (M + 1) := by
    rw [show -(h : ℝ) / 2 = -((h : ℝ) / 2) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr <| by
      calc (1 : ℝ) ≤ (((M + 1).factorial : ℝ) / ((h : ℝ) / 2) ^ (M + 1)) *
            (((h : ℝ) / 2) ^ (M + 1) / ((M + 1).factorial : ℝ)) := by
              have hfact_ne : ((M + 1).factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              field_simp [hfact_ne, hh_pos.ne']; rfl
        _ ≤ (((M + 1).factorial : ℝ) / ((h : ℝ) / 2) ^ (M + 1)) * Real.exp ((h : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
  calc (h : ℝ) ^ M * (1 / 2 : ℝ) ^ h
      ≤ (h : ℝ) ^ M * Real.exp (-(h : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hhalf_exp (by positivity)
    _ ≤ (h : ℝ) ^ M * (((M + 1).factorial : ℝ) / ((h : ℝ) / 2) ^ (M + 1)) :=
        mul_le_mul_of_nonneg_left hexp_neg (by positivity)
    _ = (2 ^ (M + 1) * ((M + 1).factorial : ℝ)) / (h : ℝ) := by
        rw [div_pow, pow_succ (h : ℝ) M]; field_simp [hh_pos.ne']

/-- Subexponential-times-exponential decay: $h^{K \sqrt{h}} (1 / 2)^h \le 32 / h^2$ whenever
$h \ge 1$ and $(16 K)^4 \le h$. -/
theorem rpow_sqrt_mul_half_pow_le {K : ℝ} (hK : 0 ≤ K) {h : ℕ} (hh : 1 ≤ h)
    (hhK : (16 * K) ^ 4 ≤ (h : ℝ)) :
    (h : ℝ) ^ (K * Real.sqrt (h : ℝ)) * (1 / 2 : ℝ) ^ h ≤ 32 / (h : ℝ) ^ 2 := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  let u : ℝ := (h : ℝ) ^ (1 / 4 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hh_pos _
  have hu4 : u ^ 4 = (h : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]; norm_num
  have hu2 : u ^ 2 = Real.sqrt (h : ℝ) := by
    rw [← hu4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog_h : Real.log (h : ℝ) ≤ 4 * u := by
    rw [← hu4, Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hK16 : 16 * K ≤ u := by
    have hpow : (16 * K) ^ (4 : ℝ) ≤ u ^ (4 : ℝ) := by
      norm_cast; rw [hu4]; exact hhK
    calc 16 * K = ((16 * K) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (u ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ = u := by rw [← Real.rpow_mul hu_pos.le]; norm_num
  have hexp_bound : K * Real.sqrt (h : ℝ) * Real.log (h : ℝ) ≤ (h : ℝ) / 4 := by
    have h1 : K * Real.sqrt (h : ℝ) * Real.log (h : ℝ) ≤ K * u ^ 2 * (4 * u) := by
      rw [← hu2]
      exact mul_le_mul_of_nonneg_left hlog_h (by positivity)
    have h2 : K * u ^ 2 * (4 * u) = (4 * K) * u ^ 3 := by ring
    have h3 : (16 * K) * u ^ 3 ≤ u * u ^ 3 := mul_le_mul_of_nonneg_right hK16 (by positivity)
    nlinarith [hu4]
  have hrpow_exp : (h : ℝ) ^ (K * Real.sqrt (h : ℝ)) ≤ Real.exp ((h : ℝ) / 4) := by
    rw [Real.rpow_def_of_pos hh_pos, mul_comm (Real.log (h : ℝ))]
    exact Real.exp_le_exp.mpr hexp_bound
  have hhalf_exp : (1 / 2 : ℝ) ^ h ≤ Real.exp (-(h : ℝ) / 2) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc (1 / 2 : ℝ) ^ h = (Real.exp (-Real.log 2)) ^ h := by
          rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
      _ = Real.exp (-(h : ℝ) * Real.log 2) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(h : ℝ) / 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp_neg4 : Real.exp (-(h : ℝ) / 4) ≤ 32 / (h : ℝ) ^ 2 := by
    rw [show -(h : ℝ) / 4 = -((h : ℝ) / 4) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr <| by
      have hpoly := Real.pow_div_factorial_le_exp ((h : ℝ) / 4) (by positivity) 2
      have hlin : (h : ℝ) ^ 2 / 32 ≤ Real.exp ((h : ℝ) / 4) := by
        calc (h : ℝ) ^ 2 / 32 = ((h : ℝ) / 4) ^ 2 / ((2 : ℕ).factorial : ℝ) := by
              rw [Nat.factorial_two]; norm_num; ring
          _ ≤ Real.exp ((h : ℝ) / 4) := hpoly
      calc (1 : ℝ) = (32 / (h : ℝ) ^ 2) * ((h : ℝ) ^ 2 / 32) := by field_simp [hh_pos.ne']
        _ ≤ (32 / (h : ℝ) ^ 2) * Real.exp ((h : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
  calc (h : ℝ) ^ (K * Real.sqrt (h : ℝ)) * (1 / 2 : ℝ) ^ h
      ≤ Real.exp ((h : ℝ) / 4) * Real.exp (-(h : ℝ) / 2) := mul_le_mul hrpow_exp hhalf_exp
        (by positivity) (by positivity)
    _ = Real.exp (-(h : ℝ) / 4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ 32 / (h : ℝ) ^ 2 := hexp_neg4

/-! ### Fixed-Sparsity Large-Support Kernel Bound -/

private lemma orderEmbOfFin_rfl_eq_finCongr {N s : ℕ} (S : Finset (Fin N)) (hS : S.card = s)
    (j : Fin S.card) :
    S.orderEmbOfFin rfl j = S.orderEmbOfFin hS (finCongr hS j) := by
  let f : Fin s ↪o Fin N :=
    ⟨⟨fun x ↦ S.orderEmbOfFin rfl (finCongr hS.symm x),
      fun _ _ h ↦ (finCongr hS.symm).injective ((S.orderEmbOfFin rfl).injective h)⟩,
      by simp⟩
  have huniq : f = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique' hS fun x ↦ Finset.orderEmbOfFin_mem S rfl (finCongr hS.symm x)
  have hc := congrFun (congrArg DFunLike.coe huniq) (finCongr hS j)
  simp [f] at hc ⊢

/-- Fixed-sparsity probability upper bound for minimal full-support kernel vectors in submatrices of
size $h \times s$, using primitive integer extraction, prime-modulus support pigeonhole over
$P_{\mathrm{fin}} \subseteq (s^{C_0}, 20 s^{C_0}]$, and finite-field Halász bounds. -/
theorem uniformBoolCubeMeasure_real_exists_largeSupport_ker_le
    {h N s C₀ k₀ s₁ s₂ : ℕ} (hs : 1 ≤ s) (hsh : s ≤ h)
    (hC₀ : 1 ≤ C₀) (hk₀ : 1 ≤ k₀) (hk₀2 : 2 * k₀ ≤ s₂) (hpk₀ : 2 * k₀ < s ^ C₀)
    (hs₂₁ : s₂ ≤ s₁) (hs₁s : s₁ ≤ s) (hs₁_eq : s - s / (2 * C₀) = s₁)
    {P_fin : Finset ℕ} (hP : ∀ p ∈ P_fin, p.Prime ∧ s ^ C₀ < p ∧ p ≤ 20 * s ^ C₀)
    (hPcard : 2 * s ≤ P_fin.card) {B : ℝ}
    (hB₀ : ∀ p ∈ P_fin, 1 / (p : ℝ) +
      (64 * (Real.sqrt (s₂ : ℝ) / (p : ℝ)) +
        64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀) /
        Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) +
      Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ))) ≤ B / (p : ℝ))
    (hB₁ : ∀ p ∈ P_fin, ∀ t : ℝ, Real.sqrt (s₂ : ℝ) ≤ t → t ≤ 2 * (p : ℝ) →
      1 / (p : ℝ) +
        (64 * (t / (p : ℝ)) +
          64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀) /
          Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) +
        Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ))) ≤ B * t / ((p : ℝ) * Real.sqrt (s₂ : ℝ))) :
    (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s) ≤
      (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
        ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h +
          (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
            (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) := by
  classical
  let μCube := uniformBoolCubeMeasure (Fin h × Fin N)
  let Ssets : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard s
  let Ev (S : Finset (Fin N)) (p : ℕ) : Set (Fin h × Fin N → Bool) :=
    {ω | ∃ v : Fin S.card → ZMod p,
      s₁ ≤ (Finset.univ.filter fun j : Fin S.card ↦ v j ≠ 0).card ∧
      ∀ i : Fin h, ∑ j : Fin S.card,
        (if ω (i, S.orderEmbOfFin rfl j) then (1 : ZMod p) else -1) * v j = 0}
  have hE_sub : minimalSupportKerEvent h N s ⊆ ⋃ S ∈ Ssets, ⋃ p ∈ P_fin, Ev S p := by
    rintro ω ⟨S, hS, u, hu0, hfull, hker⟩
    let M : Matrix (Fin h) (Fin s) ℝ :=
      Matrix.of fun i j ↦ if ω (i, S.orderEmbOfFin hS j) then (1 : ℝ) else -1
    let M_Z : Matrix (Fin h) (Fin s) ℤ :=
      Matrix.of fun i j ↦ if ω (i, S.orderEmbOfFin hS j) then (1 : ℤ) else -1
    have hM_Z : ∀ i j, |M_Z i j| ≤ 1 := fun i j ↦ by
      simp only [M_Z, Matrix.of_apply]; split_ifs <;> norm_num
    have hM_map : M_Z.map (Int.cast : ℤ → ℝ) = M := by
      ext i j; simp only [M_Z, M, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> norm_num
    obtain ⟨w, hw, _, hwker⟩ := PaperLib.Matrix.exists_int_fullSupport_ker_of_minimal hM_Z
      ⟨u, hu0, by change M_Z.map (Int.cast : ℤ → ℝ) *ᵥ u = 0; rw [hM_map]; exact hker⟩
      (fun v hv0 hMv ↦ hfull v hv0 (by change M *ᵥ v = 0; rwa [← hM_map]))
    have hB_fac : (s - 1).factorial ≤ (s ^ C₀) ^ (s / C₀ + 1) := by
      have h1 : (s - 1).factorial ≤ (s - 1) ^ (s - 1) := Nat.factorial_le_pow (s - 1)
      have h2 : (s - 1) ^ (s - 1) ≤ s ^ (s - 1) := Nat.pow_le_pow_left (Nat.sub_le s 1) _
      have h3 : s ^ (s - 1) ≤ s ^ s := Nat.pow_le_pow_right hs (Nat.sub_le s 1)
      have h4 : s ≤ C₀ * (s / C₀ + 1) := by
        have := Nat.lt_div_mul_add (a := s) hC₀
        linarith
      have h5 : s ^ s ≤ s ^ (C₀ * (s / C₀ + 1)) := Nat.pow_le_pow_right hs h4
      rw [pow_mul] at h5
      exact h1.trans (h2.trans (h3.trans h5))
    have hp_ne : P_fin.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp, hpsupp⟩ := PaperLib.NumberTheory.exists_prime_mod_support_ge
      (B := (s - 1).factorial) (q := s ^ C₀) (k := s / C₀) hw hB_fac
      (fun q hq ↦ ⟨(hP q hq).1, (hP q hq).2.1⟩) hp_ne
    have hdiv_le : (s * (s / C₀)) / P_fin.card ≤ s / (2 * C₀) := by
      have h1 : (s * (s / C₀)) / P_fin.card ≤ (s * (s / C₀)) / (2 * s) :=
        Nat.div_le_div_left hPcard (by positivity)
      have h2 : (s * (s / C₀)) / (2 * s) = (s / C₀) / 2 := by
        rw [mul_comm 2 s]; exact Nat.mul_div_mul_left (s / C₀) 2 hs
      have h3 : (s / C₀) / 2 = s / (2 * C₀) := by
        rw [Nat.div_div_eq_div_mul, mul_comm C₀ 2]
      linarith
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩,
      Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩⟩
    let v' : Fin S.card → ZMod p := fun j ↦ (w (finCongr hS j) : ZMod p)
    have hsupp_eq :
        (Finset.univ.filter fun j : Fin S.card ↦ v' j ≠ 0).card =
          (Finset.univ.filter fun j : Fin s ↦ (w j : ZMod p) ≠ 0).card := by
      refine Finset.card_bij (fun j _ ↦ finCongr hS j)
        (fun j hj ↦ by simpa [v'] using hj)
        (fun _ _ _ _ h ↦ (finCongr hS).injective h)
        (fun k hk ↦ ⟨(finCongr hS).symm k, by simpa [v'] using hk, by simp⟩)
    refine ⟨v', by simp only [Fintype.card_fin] at hpsupp; omega, fun i ↦ ?_⟩
    have hi_int : (∑ j : Fin s, (if ω (i, S.orderEmbOfFin hS j) then (1 : ℤ) else -1) * w j) =
        0 := by
      simpa [M_Z, Matrix.mulVec, dotProduct] using congrFun hwker i
    have hi_zmod := congrArg (Int.cast : ℤ → ZMod p) hi_int
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hi_zmod
    have hreindex := Fintype.sum_equiv (finCongr hS)
      (fun j : Fin S.card ↦
        (if ω (i, S.orderEmbOfFin rfl j) then (1 : ZMod p) else -1) * v' j)
      (fun j : Fin s ↦
        (if ω (i, S.orderEmbOfFin hS j) then (1 : ZMod p) else -1) * (w j : ZMod p))
      (fun j ↦ by rw [orderEmbOfFin_rfl_eq_finCongr S hS j])
    rw [hreindex]
    simpa [apply_ite (Int.cast : ℤ → ZMod p)] using hi_zmod
  have hp_nonempty : P_fin.Nonempty := by
    rw [← Finset.card_pos]; omega
  have hB_nonneg : 0 ≤ B := by
    obtain ⟨p₀, hp₀⟩ := hp_nonempty
    have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := Nat.cast_pos.mpr (hP p₀ hp₀).1.pos
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀
    have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    exact ((div_pos_iff_of_pos_right hp₀_pos).mp (lt_of_lt_of_le (by positivity) (hB₀ p₀ hp₀))).le
  have hterm_bound (S : Finset (Fin N)) (hS : S ∈ Ssets) (p : ℕ) (hp : p ∈ P_fin) :
      μCube.real (Ev S p) ≤
        (20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h +
          (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
            (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
    have hP_p := hP p hp
    have : Fact (Nat.Prime p) := ⟨hP_p.1⟩
    have hp2 : p ≠ 2 := by
      have hsC : 1 ≤ s ^ C₀ := Nat.one_le_pow C₀ s hs
      omega
    have hpk₀' : 2 * k₀ < p := lt_trans hpk₀ hP_p.2.1
    let Good : (Fin h × Fin S.card → Bool) → Prop := fun ω' ↦
      ∃ v : Fin S.card → ZMod p,
        s₁ ≤ (Finset.univ.filter fun j : Fin S.card ↦ v j ≠ 0).card ∧
        ∀ i : Fin h, ∑ j : Fin S.card, (if ω' (i, j) then (1 : ZMod p) else -1) * v j = 0
    have hEv_eq : Ev S p = {ω | Good (fun q ↦ ω (q.1, S.orderEmbOfFin rfl q.2))} := rfl
    rw [hEv_eq, uniformBoolCubeMeasure_real_colSubmatrix S Good]
    have hsub := rademacherKernel_exists_support_ge_zmod_ker_le (h := h) (s := S.card) (p := p)
      (k₀ := k₀) (s₁ := s₁) (s₂ := s₂) hp2 hk₀ hk₀2 hpk₀' hs₂₁ (hScard ▸ hs₁s)
      (hScard ▸ hsh) (hB₀ p hp) (hB₁ p hp)
    refine hsub.trans ?_
    rw [hScard]
    have hsC_pos : (0 : ℝ) < (s : ℝ) ^ C₀ := pow_pos (Nat.cast_pos.mpr hs) C₀
    have hp_lo : (s : ℝ) ^ C₀ ≤ (p : ℝ) := by exact_mod_cast hP_p.2.1.le
    have hp_hi : (p : ℝ) ≤ 20 * (s : ℝ) ^ C₀ := by exact_mod_cast hP_p.2.2
    have h1 : (p : ℝ) ^ s * (B / (p : ℝ)) ^ h ≤
        (20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hp_hi s)
        (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hB_nonneg hsC_pos hp_lo) h)
        (by positivity) (by positivity)
    have hlog_le : ((Nat.log 2 p + 1 : ℕ) : ℝ) ≤ 20 * (s : ℝ) ^ C₀ := by
      have hlog_lt : Nat.log 2 p < p := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
        (Nat.pow_log_le_self 2 hP_p.1.ne_zero)
      exact (by exact_mod_cast (by omega : Nat.log 2 p + 1 ≤ p) :
        ((Nat.log 2 p + 1 : ℕ) : ℝ) ≤ p).trans hp_hi
    have h2 : ((Nat.log 2 p + 1 : ℕ) : ℝ) * (200 : ℝ) ^ s * (p : ℝ) ^ s₂ *
          (2 * B / Real.sqrt (s₂ : ℝ)) ^ h ≤
        (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
          (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by
      gcongr
    exact add_le_add h1 h2
  have hPcard_le : (P_fin.card : ℝ) ≤ 20 * (s : ℝ) ^ C₀ := by
    have hPsub : P_fin ⊆ Finset.Icc 1 (20 * s ^ C₀) := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(hP p hp).1.pos, (hP p hp).2.2⟩
    have hle : P_fin.card ≤ 20 * s ^ C₀ :=
      (Finset.card_le_card hPsub).trans (by simp)
    exact_mod_cast hle
  calc μCube.real (minimalSupportKerEvent h N s)
      ≤ μCube.real (⋃ S ∈ Ssets, ⋃ p ∈ P_fin, Ev S p) :=
        measureReal_mono hE_sub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Ssets, ∑ p ∈ P_fin, μCube.real (Ev S p) :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun S _ ↦ measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ S ∈ Ssets, ∑ _p ∈ P_fin,
          ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h +
            (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
              (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) :=
        Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun p hp ↦ hterm_bound S hS p hp
    _ = (Ssets.card : ℝ) * (P_fin.card : ℝ) *
          ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h +
            (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
              (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
          ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h +
            (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
              (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) := by
        rw [show Ssets.card = N.choose s by simp [Ssets]]
        have hsum_nn : 0 ≤ (20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h +
            (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
              (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by positivity
        gcongr

/-! ### Small-Support and Large-Support Regime Union Bounds -/

private lemma le_and_le_of_max_le {a b c : ℕ} (h : max a b ≤ c) : a ≤ c ∧ b ≤ c :=
  ⟨le_trans (le_max_left a b) h, le_trans (le_max_right a b) h⟩

private lemma smallSupport_term_le {δ η c₀ : ℝ} (hδ0 : 0 < δ)
    (hc₀_pos : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20)
    (hc₀_δ : c₀ ≤ δ / (8 * (2 * δ + 1))) {h d N s₀ s : ℕ}
    (h8192 : 8192 ≤ h) (hh1 : 1 ≤ h) (hd_ge_δh : δ * (h : ℝ) ≤ (d : ℝ))
    (hd_le_h : d ≤ h) (hd_le_N : d ≤ N) (hN_le_rpow : (N : ℝ) ≤ (h : ℝ) ^ (1 + 1 / (2 * δ)))
    (hs₀_le : (s₀ : ℝ) ≤ c₀ * (h : ℝ))
    (h_K : (16 * (3 + 1 / (2 * δ))) ^ 4 ≤ (h : ℝ))
    (h_128η : 128 ≤ η * (h : ℝ)) (h_32η : 32 ≤ η * (h : ℝ))
    (hs_b : 3 ≤ s ∧ s ≤ s₀) :
    (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s) ≤
      η / (4 * (h : ℝ)) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hh1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hc₀_le1 : c₀ ≤ 1 := hc₀_20.trans (by norm_num)
  have hs_le_h : s ≤ h := hs_b.2.trans (by
    have : (s₀ : ℝ) ≤ (h : ℝ) := hs₀_le.trans (mul_le_of_le_one_left hh_pos.le hc₀_le1)
    exact_mod_cast this)
  have hs_le_N : s ≤ N := hs_b.2.trans <| by
    have hs₀_d : s₀ ≤ d := by
      have h1 : δ / (8 * (2 * δ + 1)) * (h : ℝ) ≤ δ * (h : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_self (by positivity) (by linarith)
      have h2 : c₀ * (h : ℝ) ≤ (d : ℝ) :=
        ((mul_le_mul_of_nonneg_right hc₀_δ hh_pos.le).trans h1).trans hd_ge_δh
      exact_mod_cast (hs₀_le.trans h2)
    exact hs₀_d.trans hd_le_N
  have hsmall : (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s) ≤
      (N.choose s : ℝ) * ((s : ℝ) * (h : ℝ) ^ (s - 1)) *
        (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) := by
    have hbase : (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s) ≤
        (N.choose s : ℝ) * (h.choose (s - 1) : ℝ) *
          (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) := by
      simpa [minimalSupportKerEvent, mul_assoc] using
        uniformBoolCubeMeasure_real_exists_smallSupport_ker_le h N s
    have hch : (h.choose (s - 1) : ℝ) ≤ (s : ℝ) * (h : ℝ) ^ (s - 1) := by
      have h1 : (h.choose (s - 1) : ℝ) ≤ (h : ℝ) ^ (s - 1) := by
        exact_mod_cast Nat.choose_le_pow h (s - 1)
      have h2 : (h : ℝ) ^ (s - 1) ≤ (s : ℝ) * (h : ℝ) ^ (s - 1) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ s))
      exact h1.trans h2
    exact hbase.trans (by gcongr)
  by_cases hs_sqrt : (s : ℝ) ≤ Real.sqrt (h : ℝ)
  · have hN_s : (N.choose s : ℝ) ≤ ((h : ℝ) ^ (1 + 1 / (2 * δ))) ^ (s : ℝ) := by
      have h1 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow N s
      have h2 : (N : ℝ) ^ s ≤ ((h : ℝ) ^ (1 + 1 / (2 * δ))) ^ s :=
        pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_rpow s
      simpa [Real.rpow_natCast] using h1.trans h2
    have hsh_s : (s : ℝ) * (h : ℝ) ^ (s - 1) ≤ (h : ℝ) ^ (s : ℝ) := by
      have h1 : (s : ℝ) ≤ (h : ℝ) := by exact_mod_cast hs_le_h
      have h2 : (s : ℝ) * (h : ℝ) ^ (s - 1) ≤ (h : ℝ) ^ s := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        rw [Nat.succ_sub_one, pow_succ']
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      simpa [Real.rpow_natCast] using h2
    have hsqrt_pow : (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) ≤
        (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ h := by
      have hsq4 : (2 : ℝ) ≤ Real.sqrt ((s : ℝ) + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast (by omega : 4 ≤ s + 1)
      have hinv_le : (Real.sqrt ((s : ℝ) + 1))⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hsq4
      have h1 : (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) ≤ (1 / 2 : ℝ) ^ (h - (s - 1)) :=
        pow_le_pow_left₀ (by positivity) hinv_le _
      have h2 : (1 / 2 : ℝ) ^ (h - (s - 1)) ≤ (1 / 2 : ℝ) ^ (h - s) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have h3 : (1 / 2 : ℝ) ^ (h - s) = (2 : ℝ) ^ s * (1 / 2 : ℝ) ^ h := by
        rw [one_div, inv_pow, inv_pow]
        have hp : (2 : ℝ) ^ h = (2 : ℝ) ^ s * (2 : ℝ) ^ (h - s) := by
          rw [← pow_add, Nat.add_sub_of_le hs_le_h]
        rw [hp]; field_simp
      linarith
    have h2s : (2 : ℝ) ^ s ≤ (h : ℝ) ^ (s : ℝ) := by
      have h2h : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 2 ≤ h)
      simpa [Real.rpow_natCast] using pow_le_pow_left₀ zero_le_two h2h s
    have hrpow_K : ((h : ℝ) ^ (1 + 1 / (2 * δ))) ^ (s : ℝ) * (h : ℝ) ^ (s : ℝ) *
        (h : ℝ) ^ (s : ℝ) ≤ (h : ℝ) ^ ((3 + 1 / (2 * δ)) * Real.sqrt (h : ℝ)) := by
      rw [← Real.rpow_mul hh_pos.le, ← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]
      refine Real.rpow_le_rpow_of_exponent_le hh1R ?_
      have hexp : (1 + 1 / (2 * δ)) * (s : ℝ) + (s : ℝ) + (s : ℝ) =
          (3 + 1 / (2 * δ)) * (s : ℝ) := by ring
      rw [hexp]
      exact mul_le_mul_of_nonneg_left hs_sqrt (by positivity)
    have hrpow_d := rpow_sqrt_mul_half_pow_le (K := 3 + 1 / (2 * δ)) (by positivity) hh1 h_K
    have h32h : 32 / (h : ℝ) ^ 2 ≤ η / (4 * (h : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 128 * (h : ℝ) ≤ (η * (h : ℝ)) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right h_128η hh_pos.le
      linarith
    calc (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s)
        ≤ (N.choose s : ℝ) * ((s : ℝ) * (h : ℝ) ^ (s - 1)) *
            (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) := hsmall
      _ ≤ ((h : ℝ) ^ (1 + 1 / (2 * δ))) ^ (s : ℝ) * (h : ℝ) ^ (s : ℝ) *
            ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ h) := by gcongr
      _ ≤ (((h : ℝ) ^ (1 + 1 / (2 * δ))) ^ (s : ℝ) * (h : ℝ) ^ (s : ℝ) * (h : ℝ) ^ (s : ℝ)) *
            (1 / 2 : ℝ) ^ h := by
          have : (h : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ s * (1 / 2 : ℝ) ^ h) ≤
              (h : ℝ) ^ (s : ℝ) * ((h : ℝ) ^ (s : ℝ) * (1 / 2 : ℝ) ^ h) := by gcongr
          nlinarith [show 0 ≤ ((h : ℝ) ^ (1 + 1 / (2 * δ))) ^ (s : ℝ) by positivity]
      _ ≤ (h : ℝ) ^ ((3 + 1 / (2 * δ)) * Real.sqrt (h : ℝ)) * (1 / 2 : ℝ) ^ h := by gcongr
      _ ≤ 32 / (h : ℝ) ^ 2 := hrpow_d
      _ ≤ η / (4 * (h : ℝ)) := h32h
  · push Not at hs_sqrt
    have hs_20 : (s : ℝ) ≤ (h : ℝ) / 20 := by
      calc (s : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs_b.2
        _ ≤ c₀ * (h : ℝ) := hs₀_le
        _ ≤ (1 / 20 : ℝ) * (h : ℝ) := mul_le_mul_of_nonneg_right hc₀_20 hh_pos.le
        _ = (h : ℝ) / 20 := by ring
    have hN_s : (N.choose s : ℝ) ≤ (2 : ℝ) ^ ((h : ℝ) / 16) * (h : ℝ) ^ ((h : ℝ) / 16) := by
      have h1 : (N.choose s : ℝ) ≤ (N : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow N s
      have h2 : (N : ℝ) ^ s ≤ ((2 * (h : ℝ)) ^ (1 + 1 / (2 * δ))) ^ (s : ℝ) := by
        have hd2h : (d : ℝ) ≤ 2 * (h : ℝ) := by
          have : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hd_le_h
          linarith
        have hNd : (N : ℝ) ≤ (2 * (h : ℝ)) ^ (1 + 1 / (2 * δ)) := by
          refine hN_le_rpow.trans (Real.rpow_le_rpow hh_pos.le (by linarith) (by positivity))
        simpa [Real.rpow_natCast] using pow_le_pow_left₀ (Nat.cast_nonneg N) hNd s
      have h3 : ((2 * (h : ℝ)) ^ (1 + 1 / (2 * δ))) ^ (s : ℝ) ≤
          (2 * (h : ℝ)) ^ ((h : ℝ) / 16) := by
        rw [← Real.rpow_mul (by positivity)]
        have h2h1 : (1 : ℝ) ≤ 2 * (h : ℝ) := by linarith
        refine Real.rpow_le_rpow_of_exponent_le h2h1 ?_
        have hs_c₀ : (s : ℝ) ≤ c₀ * (h : ℝ) :=
          (by exact_mod_cast hs_b.2 : (s : ℝ) ≤ (s₀ : ℝ)).trans hs₀_le
        have hcalc : (1 + 1 / (2 * δ)) * (s : ℝ) ≤ (1 + 1 / (2 * δ)) * (c₀ * (h : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_c₀ (by positivity)
        have h116 : (1 + 1 / (2 * δ)) * c₀ ≤ 1 / 16 := by
          have h1eq : (1 + 1 / (2 * δ)) = (2 * δ + 1) / (2 * δ) := by field_simp [hδ0.ne']
          rw [h1eq]
          have := mul_le_mul_of_nonneg_left hc₀_δ (show 0 ≤ (2 * δ + 1) / (2 * δ) by positivity)
          calc (2 * δ + 1) / (2 * δ) * c₀
              ≤ (2 * δ + 1) / (2 * δ) * (δ / (8 * (2 * δ + 1))) := this
            _ = 1 / 16 := by field_simp [hδ0.ne']; ring
        have hmul := mul_le_mul_of_nonneg_right h116 hh_pos.le
        linarith
      rw [← Real.mul_rpow zero_le_two hh_pos.le]
      exact h1.trans (h2.trans h3)
    have hsh_s : (s : ℝ) * (h : ℝ) ^ (s - 1) ≤ (h : ℝ) ^ ((h : ℝ) / 20) := by
      have h1 : (s : ℝ) * (h : ℝ) ^ (s - 1) ≤ (h : ℝ) ^ s := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        rw [Nat.succ_sub_one, pow_succ']
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs_le_h) (by positivity)
      exact h1.trans (by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hh1R hs_20)
    have hsqrt_pow : (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) ≤
        (h : ℝ) ^ (-(19 / 80 : ℝ) * (h : ℝ)) := by
      have hs_ge_sqrt : Real.sqrt (h : ℝ) ≤ (s : ℝ) + 1 := by linarith
      have hroot_ge : (h : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt ((s : ℝ) + 1) := by
        have h1 : Real.sqrt (Real.sqrt (h : ℝ)) ≤ Real.sqrt ((s : ℝ) + 1) :=
          Real.sqrt_le_sqrt hs_ge_sqrt
        have heq : (h : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (h : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hh_pos.le]; norm_num
        linarith
      have hinv_le : (Real.sqrt ((s : ℝ) + 1))⁻¹ ≤ (h : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hh_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hh_pos _) hroot_ge
      have hpow1 : (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) ≤
          ((h : ℝ) ^ (-(1 / 4 : ℝ))) ^ (h - (s - 1)) :=
        pow_le_pow_left₀ (by positivity) hinv_le _
      have hexp_ge : (19 / 20 : ℝ) * (h : ℝ) ≤ ((h - (s - 1) : ℕ) : ℝ) := by
        have hsub : ((h - (s - 1) : ℕ) : ℝ) = (h : ℝ) - ((s - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]
        have : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
        linarith
      calc (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1))
          ≤ ((h : ℝ) ^ (-(1 / 4 : ℝ))) ^ (h - (s - 1)) := hpow1
        _ = (h : ℝ) ^ (-(1 / 4 : ℝ) * ((h - (s - 1) : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
        _ ≤ (h : ℝ) ^ (-(19 / 80 : ℝ) * (h : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hh1R (by linarith)
    have hcomb : (N.choose s : ℝ) * ((s : ℝ) * (h : ℝ) ^ (s - 1)) *
          (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) ≤
        ((2 : ℝ) ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-(1 / 8 : ℝ))) ^ h := by
      have hmul : (N.choose s : ℝ) * ((s : ℝ) * (h : ℝ) ^ (s - 1)) *
            (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) ≤
          ((2 : ℝ) ^ ((h : ℝ) / 16) * (h : ℝ) ^ ((h : ℝ) / 16)) * (h : ℝ) ^ ((h : ℝ) / 20) *
            (h : ℝ) ^ (-(19 / 80 : ℝ) * (h : ℝ)) := by gcongr
      refine hmul.trans_eq ?_
      rw [mul_assoc ((2 : ℝ) ^ ((h : ℝ) / 16)), mul_assoc ((2 : ℝ) ^ ((h : ℝ) / 16)),
        ← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos, add_assoc]
      have hexp_h : (h : ℝ) / 16 + ((h : ℝ) / 20 + -(19 / 80 : ℝ) * (h : ℝ)) =
          -(1 / 8 : ℝ) * (h : ℝ) := by ring
      rw [hexp_h, mul_pow,
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 16 : ℝ)) h, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((h : ℝ) ^ (-(1 / 8 : ℝ))) h, ← Real.rpow_mul hh_pos.le]
      ring_nf
    have hhalf : (2 : ℝ) ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 1 / 2 := by
      have hh213 : (2 : ℝ) ^ (13 : ℕ) ≤ (h : ℝ) := by exact_mod_cast h8192
      have hh_rpow : (h : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ((2 : ℝ) ^ (13 : ℝ)) ^ (-(1 / 8 : ℝ)) := by
        rw [Real.rpow_neg hh_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity)
          (by simpa [Real.rpow_natCast] using hh213) (by positivity))
      have h16 : ((2 : ℝ) ^ (13 : ℝ)) ^ (-(1 / 8 : ℝ)) = (2 : ℝ) ^ (-(13 / 8 : ℝ)) := by
        rw [← Real.rpow_mul zero_le_two]; norm_num
      have hprod : (2 : ℝ) ^ (1 / 16 : ℝ) * (2 : ℝ) ^ (-(13 / 8 : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add zero_lt_two]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      have h2neg : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg zero_le_two]; norm_num
      calc (2 : ℝ) ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-(1 / 8 : ℝ))
          ≤ (2 : ℝ) ^ (1 / 16 : ℝ) * ((2 : ℝ) ^ (13 : ℝ)) ^ (-(1 / 8 : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (1 / 16 : ℝ) * (2 : ℝ) ^ (-(13 / 8 : ℝ)) := by rw [h16]
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := hprod
        _ = 1 / 2 := h2neg
    have hhalf_pow : ((2 : ℝ) ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-(1 / 8 : ℝ))) ^ h ≤
        (1 / 2 : ℝ) ^ h := pow_le_pow_left₀ (by positivity) hhalf h
    have hpow_le_h : (1 / 2 : ℝ) ^ h ≤ η / (4 * (h : ℝ)) := by
      have h1 := pow_mul_half_pow_le (M := 1) hh1
      simp only [pow_one, Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat] at h1
      have h2 : (1 / 2 : ℝ) ^ h ≤ 8 / ((h : ℝ) * (h : ℝ)) := by
        have hdiv := div_le_div_of_nonneg_right h1 hh_pos.le
        have hlhs : (h : ℝ) * (1 / 2 : ℝ) ^ h / (h : ℝ) = (1 / 2 : ℝ) ^ h := by
          field_simp [hh_pos.ne']
        have hrhs : (2 : ℝ) ^ 2 * 2 / (h : ℝ) / (h : ℝ) = 8 / ((h : ℝ) * (h : ℝ)) := by ring
        rw [hlhs, hrhs] at hdiv; exact hdiv
      have h8h : 8 / ((h : ℝ) * (h : ℝ)) ≤ η / (4 * (h : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h_32η hh_pos.le
        linarith
      exact h2.trans h8h
    calc (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s)
        ≤ (N.choose s : ℝ) * ((s : ℝ) * (h : ℝ) ^ (s - 1)) *
            (Real.sqrt ((s : ℝ) + 1))⁻¹ ^ (h - (s - 1)) := hsmall
      _ ≤ ((2 : ℝ) ^ (1 / 16 : ℝ) * (h : ℝ) ^ (-(1 / 8 : ℝ))) ^ h := hcomb
      _ ≤ (1 / 2 : ℝ) ^ h := hhalf_pow
      _ ≤ η / (4 * (h : ℝ)) := hpow_le_h

/-- Union bound over minimal full-support kernel events in the small-support regime
$3 \le s \le \lfloor c_0 h \rfloor$. -/
theorem uniformBoolCubeMeasure_real_iUnion_smallSupport_ker_le
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ h ≥ H₀,
      let c₀ := min (1 / 20 : ℝ) (δ / (8 * (2 * δ + 1)))
      let d := Nat.ceil (δ * (h : ℝ))
      let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
      let s₀ := Nat.floor (c₀ * (h : ℝ))
      (uniformBoolCubeMeasure (Fin h × Fin N)).real
        (⋃ s ∈ Finset.Icc 3 s₀, minimalSupportKerEvent h N s) ≤ η / 4 := by
  let c₀ : ℝ := min (1 / 20 : ℝ) (δ / (8 * (2 * δ + 1)))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_20 : c₀ ≤ 1 / 20 := min_le_left _ _
  have hc₀_δ : c₀ ≤ δ / (8 * (2 * δ + 1)) := min_le_right _ _
  let K_sqrt : ℝ := 3 + 1 / (2 * δ)
  let H₁ := Nat.ceil (2 / (1 - δ))
  let H₂ := Nat.ceil (2 / δ)
  let H₃ := Nat.ceil (4 / c₀)
  let H₄ := Nat.ceil ((16 * K_sqrt) ^ 4)
  let H₅ := Nat.ceil (128 / η)
  let H₆ := Nat.ceil (32 / η)
  refine ⟨max 100 (max H₁ (max H₂ (max H₃ (max H₄ (max H₅ (max H₆ 8192)))))), fun h hh ↦ ?_⟩
  rcases le_and_le_of_max_le hh with ⟨h100, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₁, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₂, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₃, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₄, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₅, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₆, h8192⟩
  have h_1δ : (2 : ℝ) ≤ (1 - δ) * (h : ℝ) := by
    linarith [(div_le_iff₀ (sub_pos.mpr hδ1)).mp (Nat.ceil_le.mp hh₁)]
  have h_δ2 : (2 : ℝ) ≤ δ * (h : ℝ) := by
    linarith [(div_le_iff₀ hδ0).mp (Nat.ceil_le.mp hh₂)]
  have h_c₀4 : (4 : ℝ) ≤ c₀ * (h : ℝ) := by
    linarith [(div_le_iff₀ hc₀_pos).mp (Nat.ceil_le.mp hh₃)]
  have h_K : (16 * K_sqrt) ^ 4 ≤ (h : ℝ) := Nat.ceil_le.mp hh₄
  have h_128η : 128 ≤ η * (h : ℝ) := by
    linarith [(div_le_iff₀ hη).mp (Nat.ceil_le.mp hh₅)]
  have h_32η : 32 ≤ η * (h : ℝ) := by
    linarith [(div_le_iff₀ hη).mp (Nat.ceil_le.mp hh₆)]
  dsimp only
  let d := Nat.ceil (δ * (h : ℝ))
  let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
  let s₀ := Nat.floor (c₀ * (h : ℝ))
  let μCube := uniformBoolCubeMeasure (Fin h × Fin N)
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hd_ge1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hd_ge_δh : δ * (h : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le_h : d ≤ h := Nat.ceil_le.mpr (by linarith)
  have hd_le_N : d ≤ N := Nat.le_floor <| by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
    have hrpow : (1 : ℝ) ≤ (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) :=
      Real.one_le_rpow hd1 (by positivity)
    nlinarith
  have hN_le_rpow : (N : ℝ) ≤ (h : ℝ) ^ (1 + 1 / (2 * δ)) := by
    have hN_le : (N : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) :=
      Nat.floor_le (by positivity)
    have hpow_exp : (h : ℝ) / (2 * (d : ℝ)) ≤ 1 / (2 * δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hd_le_h
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
    have h2 : (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) ≤ (h : ℝ) ^ (1 / (2 * δ)) :=
      (Real.rpow_le_rpow_of_exponent_le hd1 hpow_exp).trans
        (Real.rpow_le_rpow (by positivity) h1 (by positivity))
    calc (N : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) := hN_le
      _ ≤ (h : ℝ) * (h : ℝ) ^ (1 / (2 * δ)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (h : ℝ) ^ (1 + 1 / (2 * δ)) := by rw [Real.rpow_add hh_pos, Real.rpow_one]
  have hs₀_le : (s₀ : ℝ) ≤ c₀ * (h : ℝ) := Nat.floor_le (by positivity)
  have hterm (s : ℕ) (hs : s ∈ Finset.Icc 3 s₀) :
      μCube.real (minimalSupportKerEvent h N s) ≤ η / (4 * (h : ℝ)) :=
    smallSupport_term_le hδ0 hc₀_pos hc₀_20 hc₀_δ h8192 hh1 hd_ge_δh hd_le_h
      hd_le_N hN_le_rpow hs₀_le h_K h_128η h_32η (Finset.mem_Icc.mp hs)
  have hcard_le : ((Finset.Icc 3 s₀).card : ℝ) ≤ (h : ℝ) := by
    have h1 : (Finset.Icc 3 s₀).card ≤ s₀ := by rw [Nat.card_Icc]; omega
    have h2 : (s₀ : ℝ) ≤ (h : ℝ) :=
      hs₀_le.trans (mul_le_of_le_one_left hh_pos.le (by linarith))
    exact (by exact_mod_cast h1 : ((Finset.Icc 3 s₀).card : ℝ) ≤ (s₀ : ℝ)).trans h2
  calc μCube.real (⋃ s ∈ Finset.Icc 3 s₀, minimalSupportKerEvent h N s)
      ≤ ∑ s ∈ Finset.Icc 3 s₀, μCube.real (minimalSupportKerEvent h N s) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ Finset.Icc 3 s₀, (η / (4 * (h : ℝ))) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 3 s₀).card : ℝ) * (η / (4 * (h : ℝ))) := by simp
    _ ≤ (h : ℝ) * (η / (4 * (h : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = η / 4 := by field_simp [hh_pos.ne']

private lemma largeSupport_err_parts_le {C₀ k₀ s s₂ : ℕ} {c₂ : ℝ}
    (hk₀_ge1 : 1 ≤ k₀) (hk₀_eq : k₀ = 2 * C₀ + 2)
    (hc₂_pos : 0 < c₂) (hs_pos : (0 : ℝ) < (s : ℝ))
    (hs₂_ge1 : 1 ≤ s₂) (hs₂_ge_c₂s : (c₂ / 2) * (s : ℝ) ≤ (s₂ : ℝ))
    (h_Err : max (20 * (2 / c₂) ^ C₀ * 64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀)
      (max (80 * (k₀ : ℝ) * (20 * (2 / c₂) ^ C₀)) ((160 * (k₀ : ℝ) * (C₀ : ℝ)) ^ 2)) ≤ (s₂ : ℝ)) :
    64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ /
        Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) ≤
      1 / (20 * (s : ℝ) ^ C₀) ∧
    Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ))) ≤ 1 / (20 * (s : ℝ) ^ C₀) := by
  let A₀ : ℝ := 20 * (2 / c₂) ^ C₀
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂_ge1
  have hs₂_ge1R : (1 : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂_ge1
  have hs_le_2c₂s₂ : (s : ℝ) ≤ (2 / c₂) * (s₂ : ℝ) := by
    have : (s : ℝ) * (c₂ / 2) ≤ (s₂ : ℝ) := by linarith
    calc (s : ℝ) = (2 / c₂) * ((s : ℝ) * (c₂ / 2)) := by field_simp [hc₂_pos.ne']
      _ ≤ (2 / c₂) * (s₂ : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
  have h20s_le_A₀ : 20 * (s : ℝ) ^ C₀ ≤ A₀ * (s₂ : ℝ) ^ C₀ := by
    have hpow : (s : ℝ) ^ C₀ ≤ ((2 / c₂) * (s₂ : ℝ)) ^ C₀ :=
      pow_le_pow_left₀ hs_pos.le hs_le_2c₂s₂ C₀
    rw [mul_pow] at hpow
    dsimp [A₀]; linarith
  have hsqrt_div :
      64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ /
          Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) ≤
        64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀ *
          (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ))) := by
    have hk99 : (k₀ : ℝ) ^ (99 / 100 : ℝ) ≤ (k₀ : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge1
      simpa using Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num : (99 / 100 : ℝ) ≤ 1)
    have hnum : (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ ≤
        (10 * (k₀ : ℝ)) ^ k₀ * (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ))) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast ((s₂ : ℝ) ^ (99 / 100 : ℝ)) k₀,
        ← Real.rpow_mul hs₂_pos.le, ← Real.rpow_neg hs₂_pos.le]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by gcongr) k₀) (by positivity)
    have hden : 1 / Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) ≤
        Real.sqrt (640 * (k₀ : ℝ)) := by
      rw [Real.sqrt_div hs₂_pos.le, one_div_div, div_le_iff₀ (Real.sqrt_pos.mpr hs₂_pos)]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr hs₂_ge1R)
    calc 64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ /
          Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ)))
        = 64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ *
            (1 / Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ)))) := by ring
      _ ≤ 64 * ((10 * (k₀ : ℝ)) ^ k₀ * (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ)))) *
            Real.sqrt (640 * (k₀ : ℝ)) := by gcongr
      _ = 64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀ *
            (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ))) := by ring
  have hp1 :
      20 * (s : ℝ) ^ C₀ * (64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀ *
        (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ)))) ≤ 1 := by
    have hbnd1 : A₀ * 64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀ ≤ (s₂ : ℝ) :=
      le_trans (le_max_left _ _) h_Err
    have hexp_le : (C₀ : ℝ) + -((99 / 100 : ℝ) * (k₀ : ℝ)) ≤ -1 := by
      rw [hk₀_eq]; push_cast; linarith
    have hrpow_s₂ : (s₂ : ℝ) ^ C₀ * (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ))) ≤
        (s₂ : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast (s₂ : ℝ) C₀, ← Real.rpow_add hs₂_pos]
      exact Real.rpow_le_rpow_of_exponent_le hs₂_ge1R hexp_le
    calc 20 * (s : ℝ) ^ C₀ * (64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀ *
            (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ))))
        ≤ (A₀ * (s₂ : ℝ) ^ C₀) * (64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀ *
            (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ)))) := by gcongr
      _ = (A₀ * 64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀) *
            ((s₂ : ℝ) ^ C₀ * (s₂ : ℝ) ^ (-((99 / 100 : ℝ) * (k₀ : ℝ)))) := by ring
      _ ≤ (s₂ : ℝ) * (s₂ : ℝ) ^ (-1 : ℝ) := mul_le_mul hbnd1 hrpow_s₂ (by positivity)
          (by positivity)
      _ = 1 := by rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hs₂_pos.ne'
  constructor
  · have hmul_le : 64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ /
          Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) * (20 * (s : ℝ) ^ C₀) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hsqrt_div (by positivity : 0 ≤ 20 * (s : ℝ) ^ C₀)
      linarith
    simpa [one_div] using (le_div_iff₀ (by positivity : 0 < 20 * (s : ℝ) ^ C₀)).mpr hmul_le
  · have hbnd2 : 80 * (k₀ : ℝ) * A₀ ≤ (s₂ : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_Err
    have hbnd3 : (160 * (k₀ : ℝ) * (C₀ : ℝ)) ^ 2 ≤ (s₂ : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_Err
    have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
    have hlogA₀ : Real.log A₀ ≤ (s₂ : ℝ) / (80 * (k₀ : ℝ)) := by
      have h1 : Real.log A₀ ≤ A₀ := by linarith [Real.log_le_sub_one_of_pos hA₀_pos]
      have h2 : A₀ ≤ (s₂ : ℝ) / (80 * (k₀ : ℝ)) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact h1.trans h2
    have hsqrt_ge : 160 * (k₀ : ℝ) * (C₀ : ℝ) ≤ Real.sqrt (s₂ : ℝ) :=
      Real.le_sqrt_of_sq_le hbnd3
    have hC₀log : (C₀ : ℝ) * Real.log (s₂ : ℝ) ≤ (s₂ : ℝ) / (80 * (k₀ : ℝ)) := by
      have hlog_sq : Real.log (s₂ : ℝ) ≤ 2 * Real.sqrt (s₂ : ℝ) := by
        have hsq : (s₂ : ℝ) = (Real.sqrt (s₂ : ℝ)) ^ 2 := (Real.sq_sqrt hs₂_pos.le).symm
        conv_lhs => rw [hsq, Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs₂_pos)]
      have h1 : (C₀ : ℝ) * Real.log (s₂ : ℝ) ≤ 2 * (C₀ : ℝ) * Real.sqrt (s₂ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_sq (Nat.cast_nonneg C₀)
        linarith
      have h2 : 2 * (C₀ : ℝ) * Real.sqrt (s₂ : ℝ) ≤ (s₂ : ℝ) / (80 * (k₀ : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 : (160 * (k₀ : ℝ) * (C₀ : ℝ)) * Real.sqrt (s₂ : ℝ) ≤
            Real.sqrt (s₂ : ℝ) * Real.sqrt (s₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hs₂_pos.le] at h3
        linarith
      exact h1.trans h2
    have hexp_arg : Real.log (20 * (s : ℝ) ^ C₀) ≤ (s₂ : ℝ) / (40 * (k₀ : ℝ)) := by
      calc Real.log (20 * (s : ℝ) ^ C₀)
          ≤ Real.log (A₀ * (s₂ : ℝ) ^ C₀) := Real.log_le_log (by positivity) h20s_le_A₀
        _ = Real.log A₀ + (C₀ : ℝ) * Real.log (s₂ : ℝ) := by
            rw [Real.log_mul hA₀_pos.ne' (pow_ne_zero C₀ hs₂_pos.ne'), Real.log_pow]
        _ ≤ (s₂ : ℝ) / (80 * (k₀ : ℝ)) + (s₂ : ℝ) / (80 * (k₀ : ℝ)) := add_le_add hlogA₀ hC₀log
        _ = (s₂ : ℝ) / (40 * (k₀ : ℝ)) := by ring
    rw [show -(s₂ : ℝ) / (40 * (k₀ : ℝ)) = -((s₂ : ℝ) / (40 * (k₀ : ℝ))) by ring,
      Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    exact (Real.log_le_iff_le_exp (by positivity)).mp hexp_arg

private lemma largeSupport_term_le {ε δ η c₀ c₂ C_mid B_termA B_termB : ℝ}
    {C₀ k₀ S_prime h d N k s₀ s : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hc₀_pos : 0 < c₀) (hC₀_ge10 : 10 ≤ C₀) (hC₀_δ : (10 : ℝ) < (C₀ : ℝ) * (1 - δ))
    (hk₀_eq : k₀ = 2 * C₀ + 2) (hc₂_def : c₂ = ε / (10 * (C₀ : ℝ)))
    (hCmid_def : C_mid = max 1 (12 * δ / c₀))
    (hB_termA_def : B_termA = C_mid * 20 * (2 / c₀) ^ C₀ * (3 + 64 * Real.sqrt (640 * (k₀ : ℝ))))
    (hB_termB_def : B_termB = C_mid * 8000 * (3 + 64 * Real.sqrt (640 * (k₀ : ℝ))) /
      Real.sqrt (c₀ * c₂ / 4))
    (hS_prime : ∀ s' ≥ S_prime, ∃ P_fin : Finset ℕ,
      (∀ p ∈ P_fin, p.Prime ∧ s' ^ C₀ < p ∧ p ≤ 20 * s' ^ C₀) ∧ 2 * s' ≤ P_fin.card)
    (hh1 : 1 ≤ h) (hd_ge1 : 1 ≤ d) (hd_le_h : d ≤ h) (hd_le_2δh : (d : ℝ) ≤ 2 * δ * (h : ℝ))
    (hk_le_δh : (k : ℝ) ≤ δ * (h : ℝ)) (hk_le_h : k ≤ h)
    (hs₀_ge : (c₀ / 2) * (h : ℝ) ≤ (s₀ : ℝ))
    (h_Sprime : (S_prime : ℝ) + 4 * (k₀ : ℝ) / c₂ + 21 ≤ (c₀ / 2) * (h : ℝ))
    (h_Err : max (20 * (2 / c₂) ^ C₀ * 64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀)
      (max (80 * (k₀ : ℝ) * (20 * (2 / c₂) ^ C₀)) ((160 * (k₀ : ℝ) * (C₀ : ℝ)) ^ 2)) ≤
      (c₀ * c₂ / 4) * (h : ℝ))
    (h_bexpA : 2 * B_termA ≤ (h : ℝ))
    (h_rpowB : (2 * B_termB) ^ (1 / (2 * ε / 5)) ≤ (h : ℝ))
    (h_polyA : 160 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) ≤ η * (h : ℝ))
    (h_polyB : 6400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) ≤ η * (h : ℝ))
    (hN_le : (N : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
    (hk_le_fd : (k : ℝ) ≤ (1 - ε) * (d : ℝ))
    (hs_b : s₀ + 1 ≤ s ∧ s ≤ k) :
    (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s) ≤
      η / (4 * (h : ℝ)) := by
  let B : ℝ := 3 + 64 * Real.sqrt (640 * (k₀ : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hh1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := by positivity
  have hk₀_ge1 : 1 ≤ k₀ := by omega
  have hc₂_pos : 0 < c₂ := by rw [hc₂_def]; positivity
  have hc₂_le : c₂ ≤ 1 / 10 := by
    rw [hc₂_def, div_le_iff₀ (by positivity)]
    have h10 : (10 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_ge10
    linarith
  have hs_ge_c₀h : (c₀ / 2) * (h : ℝ) ≤ (s : ℝ) :=
    hs₀_ge.trans (by exact_mod_cast (by omega : s₀ ≤ s))
  have hs_ge1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_ge1
  have hs_le_h : s ≤ h := hs_b.2.trans hk_le_h
  have hs_le_d : (s : ℝ) ≤ (1 - ε) * (d : ℝ) :=
    (by exact_mod_cast hs_b.2 : (s : ℝ) ≤ (k : ℝ)).trans hk_le_fd
  have hs_le_δh : (s : ℝ) ≤ δ * (h : ℝ) :=
    (by exact_mod_cast hs_b.2 : (s : ℝ) ≤ (k : ℝ)).trans hk_le_δh
  have hS_ge : S_prime + Nat.ceil (4 * (k₀ : ℝ) / c₂) + 20 ≤ s := by
    have hceil : (Nat.ceil (4 * (k₀ : ℝ) / c₂) : ℝ) < 4 * (k₀ : ℝ) / c₂ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have : ((S_prime + Nat.ceil (4 * (k₀ : ℝ) / c₂) + 20 : ℕ) : ℝ) ≤ (s : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨P_fin, hP, hPcard⟩ := hS_prime s (by omega)
  let s₁ : ℕ := s - s / (2 * C₀)
  let s₂ : ℕ := Nat.floor (c₂ * (s : ℝ))
  have hc₂s_ge : 4 * (k₀ : ℝ) ≤ c₂ * (s : ℝ) := by
    have h1 : 4 * (k₀ : ℝ) / c₂ ≤ (s : ℝ) := by
      have : (Nat.ceil (4 * (k₀ : ℝ) / c₂) : ℝ) ≤ (s : ℝ) :=
        by exact_mod_cast (by omega : Nat.ceil (4 * (k₀ : ℝ) / c₂) ≤ s)
      exact (Nat.le_ceil _).trans this
    linarith [(div_le_iff₀ hc₂_pos).mp h1]
  have hs₂_ge_c₂s : (c₂ / 2) * (s : ℝ) ≤ (s₂ : ℝ) := by
    have : (2 : ℝ) ≤ c₂ * (s : ℝ) := by
      have : (22 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast (by omega : 22 ≤ k₀)
      linarith
    linarith [Nat.lt_floor_add_one (c₂ * (s : ℝ))]
  have hs₂_le_c₂s : (s₂ : ℝ) ≤ c₂ * (s : ℝ) := Nat.floor_le (by positivity)
  have hs₂_ge_hk₀2 : 2 * k₀ ≤ s₂ := by
    have : ((2 * k₀ : ℕ) : ℝ) ≤ (s₂ : ℝ) := by
      push_cast; linarith [Nat.lt_floor_add_one (c₂ * (s : ℝ))]
    exact_mod_cast this
  have hs₂_ge1 : 1 ≤ s₂ := by omega
  have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂_ge1
  have hs₂_ge_c₀c₂h : (c₀ * c₂ / 4) * (h : ℝ) ≤ (s₂ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hs_ge_c₀h (show 0 ≤ c₂ / 2 by positivity)
    have heq : c₂ / 2 * (c₀ / 2 * (h : ℝ)) = (c₀ * c₂ / 4) * (h : ℝ) := by ring
    linarith
  have hs₂₁ : s₂ ≤ s₁ := by
    have h1 : (s₂ : ℝ) ≤ (s : ℝ) / 10 := by
      have := mul_le_mul_of_nonneg_right hc₂_le hs_pos.le
      linarith
    have h2 : (s / 2 : ℕ) ≤ s₁ := by
      have : s / (2 * C₀) ≤ s / 2 := Nat.div_le_div_left (by omega) (by omega)
      omega
    have h3 : (s₂ : ℝ) ≤ (s / 2 : ℕ) := by
      have : ((s / 2 : ℕ) : ℝ) ≥ (s : ℝ) / 2 - 1 := by
        have hlt : (s : ℝ) < ((s / 2 : ℕ) : ℝ) * 2 + 2 := by
          exact_mod_cast Nat.lt_div_mul_add (a := s) (b := 2) (by omega)
        linarith
      have hs_20 : (20 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 20 ≤ s)
      linarith
    exact (by exact_mod_cast h3 : s₂ ≤ s / 2).trans h2
  have hpk₀ : 2 * k₀ < s ^ C₀ := by
    have h20s : 2 * k₀ < s := by
      have h1 : (2 * k₀ : ℝ) ≤ (s₂ : ℝ) := by exact_mod_cast hs₂_ge_hk₀2
      have h2 : c₂ * (s : ℝ) ≤ (s : ℝ) / 10 := by
        have := mul_le_mul_of_nonneg_right hc₂_le hs_pos.le; linarith
      have h20 : (20 * k₀ : ℕ) ≤ s := by
        exact_mod_cast (by push_cast; linarith : ((20 * k₀ : ℕ) : ℝ) ≤ (s : ℝ))
      omega
    exact lt_of_lt_of_le h20s (Nat.le_self_pow (by omega) s)
  have herr_parts := largeSupport_err_parts_le hk₀_ge1 hk₀_eq hc₂_pos hs_pos hs₂_ge1
    hs₂_ge_c₂s (h_Err.trans hs₂_ge_c₀c₂h)
  have hB₀ : ∀ p ∈ P_fin, 1 / (p : ℝ) +
      (64 * (Real.sqrt (s₂ : ℝ) / (p : ℝ)) +
        64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀) /
        Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) +
      Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ))) ≤ B / (p : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).1.pos
    have hp_hi : (p : ℝ) ≤ 20 * (s : ℝ) ^ C₀ := by exact_mod_cast (hP p hp).2.2
    have h1p : 1 / (20 * (s : ℝ) ^ C₀) ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp_pos hp_hi
    have hmid : (64 * (Real.sqrt (s₂ : ℝ) / (p : ℝ))) /
        Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) = 64 * Real.sqrt (640 * (k₀ : ℝ)) / (p : ℝ) := by
      rw [Real.sqrt_div hs₂_pos.le]
      have hs₂_sq_ne : Real.sqrt (s₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs₂_pos).ne'
      have hk_sq_ne : Real.sqrt (640 * (k₀ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hp_pos.ne', hs₂_sq_ne, hk_sq_ne]
    rw [add_div, hmid]
    have herr1 := herr_parts.1.trans h1p
    have herr2 := herr_parts.2.trans h1p
    calc 1 / (p : ℝ) + (64 * Real.sqrt (640 * (k₀ : ℝ)) / (p : ℝ) +
          64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ /
            Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ)))) +
          Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ)))
        ≤ 1 / (p : ℝ) + (64 * Real.sqrt (640 * (k₀ : ℝ)) / (p : ℝ) + 1 / (p : ℝ)) +
            1 / (p : ℝ) := by linarith
      _ = B / (p : ℝ) := by dsimp [B]; ring
  have hB₁ : ∀ p ∈ P_fin, ∀ t : ℝ, Real.sqrt (s₂ : ℝ) ≤ t → t ≤ 2 * (p : ℝ) →
      1 / (p : ℝ) +
        (64 * (t / (p : ℝ)) +
          64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀) /
          Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) +
        Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ))) ≤
        B * t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) := by
    intro p hp t ht _
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).1.pos
    have hp_hi : (p : ℝ) ≤ 20 * (s : ℝ) ^ C₀ := by exact_mod_cast (hP p hp).2.2
    have h1p : 1 / (20 * (s : ℝ) ^ C₀) ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp_pos hp_hi
    have hratio : 1 ≤ t / Real.sqrt (s₂ : ℝ) := (one_le_div (Real.sqrt_pos.mpr hs₂_pos)).mpr ht
    have h1pt : 1 / (p : ℝ) ≤ t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) := by
      calc 1 / (p : ℝ) = (1 / (p : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (1 / (p : ℝ)) * (t / Real.sqrt (s₂ : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) := by ring
    have hmid : (64 * (t / (p : ℝ))) / Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ))) =
        64 * Real.sqrt (640 * (k₀ : ℝ)) * t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) := by
      rw [Real.sqrt_div hs₂_pos.le]
      have hs₂_sq_ne : Real.sqrt (s₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs₂_pos).ne'
      have hk_sq_ne : Real.sqrt (640 * (k₀ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hp_pos.ne', hs₂_sq_ne, hk_sq_ne]
    rw [add_div, hmid]
    have herr1 := (herr_parts.1.trans h1p).trans h1pt
    have herr2 := (herr_parts.2.trans h1p).trans h1pt
    calc 1 / (p : ℝ) + (64 * Real.sqrt (640 * (k₀ : ℝ)) * t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) +
          64 * (10 * (k₀ : ℝ) ^ (99 / 100 : ℝ) / (s₂ : ℝ) ^ (99 / 100 : ℝ)) ^ k₀ /
            Real.sqrt ((s₂ : ℝ) / (640 * (k₀ : ℝ)))) +
          Real.exp (-(s₂ : ℝ) / (40 * (k₀ : ℝ)))
        ≤ t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) +
            (64 * Real.sqrt (640 * (k₀ : ℝ)) * t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) +
              t / ((p : ℝ) * Real.sqrt (s₂ : ℝ))) +
            t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) := by linarith
      _ = B * t / ((p : ℝ) * Real.sqrt (s₂ : ℝ)) := by dsimp [B]; ring
  have hlarge := uniformBoolCubeMeasure_real_exists_largeSupport_ker_le (N := N)
    hs_ge1 hs_le_h (by omega : 1 ≤ C₀) hk₀_ge1 hs₂_ge_hk₀2 hpk₀ hs₂₁ (Nat.sub_le s _)
    rfl hP hPcard hB₀ hB₁
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_ge1
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
  have hd_le_hR : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hd_le_h
  have hs_le_hR : (s : ℝ) ≤ (h : ℝ) := by exact_mod_cast hs_le_h
  have hCmid_ge1 : 1 ≤ C_mid := hCmid_def ▸ le_max_left _ _
  have hchoose_bnd : (N.choose s : ℝ) ≤ C_mid ^ s * (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ)) := by
    have h1 := choose_le_three_mul_div_pow (N := N) hs_ge1
    have h3ds : 3 * (d : ℝ) / (s : ℝ) ≤ C_mid := by
      have hnum : 3 * (d : ℝ) ≤ 6 * δ * (h : ℝ) := by linarith
      have hdiv : 3 * (d : ℝ) / (s : ℝ) ≤ (6 * δ * (h : ℝ)) / ((c₀ / 2) * (h : ℝ)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hs_ge_c₀h
      have heq : (6 * δ * (h : ℝ)) / ((c₀ / 2) * (h : ℝ)) = 12 * δ / c₀ := by
        field_simp [hc₀_pos.ne', hh_pos.ne']; ring
      rw [heq] at hdiv
      exact hdiv.trans (hCmid_def ▸ le_max_right _ _)
    have hstep : 3 * (N : ℝ) / (s : ℝ) ≤ C_mid * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) := by
      have hmul : 3 * (N : ℝ) / (s : ℝ) ≤
          (3 * (d : ℝ) / (s : ℝ)) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hN_le (show 0 ≤ 3 / (s : ℝ) by positivity)
        linarith [show 3 * (N : ℝ) / (s : ℝ) = (3 / (s : ℝ)) * (N : ℝ) by ring,
          show (3 * (d : ℝ) / (s : ℝ)) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) =
            (3 / (s : ℝ)) * ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ)))) by ring]
      exact hmul.trans (mul_le_mul_of_nonneg_right h3ds (by positivity))
    have hpow1 := (h1.trans (pow_le_pow_left₀ (by positivity) hstep s)).trans_eq (mul_pow _ _ s)
    have hdrpow : ((d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ)))) ^ s ≤
        (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ)) := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ)))) s,
        ← Real.rpow_mul hd_pos.le]
      have hexp : (h : ℝ) / (2 * (d : ℝ)) * (s : ℝ) ≤ ((1 - ε) / 2) * (h : ℝ) := by
        have h1 : (s : ℝ) / (d : ℝ) ≤ 1 - ε := (div_le_iff₀ hd_pos).mpr hs_le_d
        have h2 : (h : ℝ) / (2 * (d : ℝ)) * (s : ℝ) = ((s : ℝ) / (d : ℝ)) / 2 * (h : ℝ) := by ring
        rw [h2]
        have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 zero_le_two) hh_pos.le
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hd1R hexp).trans
        (Real.rpow_le_rpow hd_pos.le hd_le_hR (by positivity))
    exact hpow1.trans (mul_le_mul_of_nonneg_left hdrpow (by positivity))
  have hTermA :
      (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
          ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h) ≤
        η / (8 * (h : ℝ)) := by
    have hsC_lo : ((c₀ / 2) * (h : ℝ)) ^ C₀ ≤ (s : ℝ) ^ C₀ :=
      pow_le_pow_left₀ (by positivity) hs_ge_c₀h C₀
    have hB_div_pow : (B / (s : ℝ) ^ C₀) ^ h ≤
        (B * (2 / c₀) ^ C₀) ^ h * (h : ℝ) ^ (-((C₀ : ℝ) * (h : ℝ))) := by
      have hbase : B / (s : ℝ) ^ C₀ ≤ B * (2 / c₀) ^ C₀ * (h : ℝ) ^ (-(C₀ : ℝ)) := by
        have hinv : ((s : ℝ) ^ C₀)⁻¹ ≤ ((2 / c₀) ^ C₀) * (h : ℝ) ^ (-(C₀ : ℝ)) := by
          have heq : (((c₀ / 2) * (h : ℝ)) ^ C₀)⁻¹ =
              (2 / c₀) ^ C₀ * (h : ℝ) ^ (-(C₀ : ℝ)) := by
            rw [mul_pow, mul_inv, Real.rpow_neg hh_pos.le, Real.rpow_natCast, div_pow, inv_div,
              ← div_pow]
          exact (inv_anti₀ (by positivity) hsC_lo).trans_eq heq
        calc B / (s : ℝ) ^ C₀ = B * ((s : ℝ) ^ C₀)⁻¹ := by rw [div_eq_mul_inv]
          _ ≤ B * ((2 / c₀) ^ C₀ * (h : ℝ) ^ (-(C₀ : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = B * (2 / c₀) ^ C₀ * (h : ℝ) ^ (-(C₀ : ℝ)) := by ring
      calc (B / (s : ℝ) ^ C₀) ^ h
          ≤ (B * (2 / c₀) ^ C₀ * (h : ℝ) ^ (-(C₀ : ℝ))) ^ h :=
            pow_le_pow_left₀ (by positivity) hbase h
        _ = (B * (2 / c₀) ^ C₀) ^ h * ((h : ℝ) ^ (-(C₀ : ℝ))) ^ h := mul_pow _ _ h
        _ = (B * (2 / c₀) ^ C₀) ^ h * (h : ℝ) ^ (-((C₀ : ℝ) * (h : ℝ))) := by
            rw [← Real.rpow_natCast ((h : ℝ) ^ (-(C₀ : ℝ))) h, ← Real.rpow_mul hh_pos.le]
            congr 2; ring
    have hsC_s_pow : (20 * (s : ℝ) ^ C₀) ^ s ≤
        (20 : ℝ) ^ h * (h : ℝ) ^ ((C₀ : ℝ) * δ * (h : ℝ)) := by
      rw [mul_pow]
      have h20s : (20 : ℝ) ^ s ≤ (20 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hs_le_h
      have hsCs : ((s : ℝ) ^ C₀) ^ s ≤ (h : ℝ) ^ ((C₀ : ℝ) * δ * (h : ℝ)) := by
        calc ((s : ℝ) ^ C₀) ^ s
            ≤ ((h : ℝ) ^ C₀) ^ s := pow_le_pow_left₀ (by positivity)
                (pow_le_pow_left₀ hs_pos.le hs_le_hR C₀) s
          _ = (h : ℝ) ^ ((C₀ : ℝ) * (s : ℝ)) := by
              rw [← Real.rpow_natCast ((h : ℝ) ^ C₀) s, ← Real.rpow_natCast (h : ℝ) C₀,
                ← Real.rpow_mul hh_pos.le]
          _ ≤ (h : ℝ) ^ ((C₀ : ℝ) * δ * (h : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hh1R ?_
              have := mul_le_mul_of_nonneg_left hs_le_δh hC₀_pos.le
              linarith
      exact mul_le_mul h20s hsCs (by positivity) (by positivity)
    have hCmid_s : C_mid ^ s ≤ C_mid ^ h := pow_le_pow_right₀ hCmid_ge1 hs_le_h
    have h20s_h : 20 * (s : ℝ) ^ C₀ ≤ 20 * (h : ℝ) ^ C₀ := by gcongr
    have hexp_h_A : (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ)) *
          (h : ℝ) ^ ((C₀ : ℝ) * δ * (h : ℝ)) *
          (h : ℝ) ^ (-((C₀ : ℝ) * (h : ℝ))) ≤ (h : ℝ) ^ (-(h : ℝ)) := by
      rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]
      refine Real.rpow_le_rpow_of_exponent_le hh1R ?_
      have hpos9 : (1 : ℝ) ≤ (C₀ : ℝ) * (1 - δ) - (1 - ε) / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hpos9 hh_pos.le
      linarith
    have hprod_A :
        (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
            ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h) ≤
          20 * (h : ℝ) ^ C₀ * (B_termA * (h : ℝ) ^ (-1 : ℝ)) ^ h := by
      have h1 :
          (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
              ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h) ≤
            (C_mid ^ h * (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ))) * (20 * (h : ℝ) ^ C₀) *
              (((20 : ℝ) ^ h * (h : ℝ) ^ ((C₀ : ℝ) * δ * (h : ℝ))) *
                ((B * (2 / c₀) ^ C₀) ^ h * (h : ℝ) ^ (-((C₀ : ℝ) * (h : ℝ))))) := by
        have hc : (N.choose s : ℝ) ≤ C_mid ^ h * (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ)) :=
          hchoose_bnd.trans (mul_le_mul_of_nonneg_right hCmid_s (by positivity))
        gcongr
      have h2 :
          (C_mid ^ h * (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ))) * (20 * (h : ℝ) ^ C₀) *
              (((20 : ℝ) ^ h * (h : ℝ) ^ ((C₀ : ℝ) * δ * (h : ℝ))) *
                ((B * (2 / c₀) ^ C₀) ^ h * (h : ℝ) ^ (-((C₀ : ℝ) * (h : ℝ))))) =
            20 * (h : ℝ) ^ C₀ * (B_termA ^ h *
              ((h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ)) * (h : ℝ) ^ ((C₀ : ℝ) * δ * (h : ℝ)) *
                (h : ℝ) ^ (-((C₀ : ℝ) * (h : ℝ))))) := by
        rw [hB_termA_def]; simp only [mul_pow]; ring
      have h3 : B_termA ^ h * (h : ℝ) ^ (-(h : ℝ)) = (B_termA * (h : ℝ) ^ (-1 : ℝ)) ^ h := by
        rw [mul_pow, ← Real.rpow_natCast ((h : ℝ) ^ (-1 : ℝ)) h, ← Real.rpow_mul hh_pos.le]
        simp
      rw [h2] at h1
      have hBtermA_nn : 0 ≤ B_termA := by rw [hB_termA_def]; positivity
      exact h1.trans (by rw [← h3]; gcongr)
    have hhalf_A : B_termA * (h : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hh_pos]; linarith
    have hpoly_A : 20 * (h : ℝ) ^ C₀ * (1 / 2 : ℝ) ^ h ≤ η / (8 * (h : ℝ)) := by
      have h1 := pow_mul_half_pow_le (M := C₀ + 1) hh1
      have hC₀_eq : 20 * (h : ℝ) ^ C₀ * (1 / 2 : ℝ) ^ h =
          20 * ((h : ℝ) ^ (C₀ + 1) * (1 / 2 : ℝ) ^ h) / (h : ℝ) := by
        rw [pow_succ]; field_simp [hh_pos.ne']
      have h2 : 20 * ((h : ℝ) ^ (C₀ + 1) * (1 / 2 : ℝ) ^ h) / (h : ℝ) ≤
          20 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) / ((h : ℝ) * (h : ℝ)) := by
        calc 20 * ((h : ℝ) ^ (C₀ + 1) * (1 / 2 : ℝ) ^ h) / (h : ℝ)
            ≤ 20 * ((2 ^ (C₀ + 1 + 1) * ((C₀ + 1 + 1).factorial : ℝ)) / (h : ℝ)) / (h : ℝ) := by
              gcongr
          _ = 20 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) / ((h : ℝ) * (h : ℝ)) := by ring
      have h3 : 20 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) / ((h : ℝ) * (h : ℝ)) ≤
          η / (8 * (h : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc 20 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) * (8 * (h : ℝ))
            = 160 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) * (h : ℝ) := by ring
          _ ≤ η * (h : ℝ) * (h : ℝ) := mul_le_mul_of_nonneg_right h_polyA hh_pos.le
          _ = η * ((h : ℝ) * (h : ℝ)) := by ring
      rw [hC₀_eq]; exact h2.trans h3
    have hhalf_A_nn : 0 ≤ B_termA * (h : ℝ) ^ (-1 : ℝ) := by
      rw [hB_termA_def]; positivity
    exact hprod_A.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hhalf_A_nn hhalf_A h) (by positivity)).trans hpoly_A)
  have hTermB :
      (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
          ((20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
            (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) ≤
        η / (8 * (h : ℝ)) := by
    have hCmid_s : C_mid ^ s ≤ C_mid ^ h := pow_le_pow_right₀ hCmid_ge1 hs_le_h
    have h200_s : (200 : ℝ) ^ s ≤ (200 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hs_le_h
    have h20s₂_pow : (20 * (s : ℝ) ^ C₀) ^ s₂ ≤
        (20 : ℝ) ^ h * (h : ℝ) ^ ((ε / 10) * (h : ℝ)) := by
      rw [mul_pow]
      have hs₂_le_h : s₂ ≤ h := hs₂₁.trans ((Nat.sub_le s _).trans hs_le_h)
      have h20_pow : (20 : ℝ) ^ s₂ ≤ (20 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hs₂_le_h
      have hsC_s₂ : ((s : ℝ) ^ C₀) ^ s₂ ≤ (h : ℝ) ^ ((ε / 10) * (h : ℝ)) := by
        calc ((s : ℝ) ^ C₀) ^ s₂
            ≤ ((h : ℝ) ^ C₀) ^ s₂ := pow_le_pow_left₀ (by positivity)
                (pow_le_pow_left₀ hs_pos.le hs_le_hR C₀) s₂
          _ = (h : ℝ) ^ ((C₀ : ℝ) * (s₂ : ℝ)) := by
              rw [← Real.rpow_natCast ((h : ℝ) ^ C₀) s₂, ← Real.rpow_natCast (h : ℝ) C₀,
                ← Real.rpow_mul hh_pos.le]
          _ ≤ (h : ℝ) ^ ((ε / 10) * (h : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hh1R ?_
              have h1 : (C₀ : ℝ) * (s₂ : ℝ) ≤ (C₀ : ℝ) * (c₂ * (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hs₂_le_c₂s hC₀_pos.le
              have h2 : (C₀ : ℝ) * c₂ = ε / 10 := by rw [hc₂_def]; field_simp [hC₀_pos.ne']
              have h3 : (C₀ : ℝ) * (c₂ * (s : ℝ)) = (ε / 10) * (s : ℝ) := by
                rw [← mul_assoc, h2]
              have h4 : (ε / 10) * (s : ℝ) ≤ (ε / 10) * (h : ℝ) :=
                mul_le_mul_of_nonneg_left hs_le_hR (by positivity)
              linarith
      exact mul_le_mul h20_pow hsC_s₂ (by positivity) (by positivity)
    have hsqrt_pow : (2 * B / Real.sqrt (s₂ : ℝ)) ^ h ≤
        (2 * B / Real.sqrt (c₀ * c₂ / 4)) ^ h * (h : ℝ) ^ (-(1 / 2 : ℝ) * (h : ℝ)) := by
      have hsqrt_lo : Real.sqrt (c₀ * c₂ / 4) * Real.sqrt (h : ℝ) ≤ Real.sqrt (s₂ : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hs₂_ge_c₀c₂h
      have hbase : 2 * B / Real.sqrt (s₂ : ℝ) ≤
          (2 * B / Real.sqrt (c₀ * c₂ / 4)) * (h : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 := div_le_div_of_nonneg_left (show 0 ≤ 2 * B by positivity)
          (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hh_pos)) hsqrt_lo
        calc 2 * B / Real.sqrt (s₂ : ℝ)
            ≤ 2 * B / (Real.sqrt (c₀ * c₂ / 4) * Real.sqrt (h : ℝ)) := h1
          _ = (2 * B / Real.sqrt (c₀ * c₂ / 4)) * (Real.sqrt (h : ℝ))⁻¹ := by
              rw [div_mul_eq_div_div, div_eq_mul_inv]
          _ = (2 * B / Real.sqrt (c₀ * c₂ / 4)) * (h : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow (h : ℝ), Real.rpow_neg hh_pos.le]
      calc (2 * B / Real.sqrt (s₂ : ℝ)) ^ h
          ≤ ((2 * B / Real.sqrt (c₀ * c₂ / 4)) * (h : ℝ) ^ (-(1 / 2 : ℝ))) ^ h :=
            pow_le_pow_left₀ (by positivity) hbase h
        _ = (2 * B / Real.sqrt (c₀ * c₂ / 4)) ^ h * ((h : ℝ) ^ (-(1 / 2 : ℝ))) ^ h :=
            mul_pow _ _ h
        _ = (2 * B / Real.sqrt (c₀ * c₂ / 4)) ^ h * (h : ℝ) ^ (-(1 / 2 : ℝ) * (h : ℝ)) := by
            rw [← Real.rpow_natCast ((h : ℝ) ^ (-(1 / 2 : ℝ))) h, ← Real.rpow_mul hh_pos.le]
    have h20s_bnd : (20 * (s : ℝ) ^ C₀) * (20 * (s : ℝ) ^ C₀) ≤ 400 * (h : ℝ) ^ (2 * C₀) := by
      have h1 : 20 * (s : ℝ) ^ C₀ ≤ 20 * (h : ℝ) ^ C₀ := by gcongr
      calc (20 * (s : ℝ) ^ C₀) * (20 * (s : ℝ) ^ C₀)
          ≤ (20 * (h : ℝ) ^ C₀) * (20 * (h : ℝ) ^ C₀) := mul_le_mul h1 h1 (by positivity)
            (by positivity)
        _ = 400 * ((h : ℝ) ^ C₀ * (h : ℝ) ^ C₀) := by ring
        _ = 400 * (h : ℝ) ^ (2 * C₀) := by rw [← pow_add, two_mul]
    have hexp_h_B : (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ)) *
          (h : ℝ) ^ ((ε / 10) * (h : ℝ)) * (h : ℝ) ^ (-(1 / 2 : ℝ) * (h : ℝ)) =
        ((h : ℝ) ^ (-(2 * ε / 5))) ^ h := by
      rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos,
        ← Real.rpow_natCast ((h : ℝ) ^ (-(2 * ε / 5))) h, ← Real.rpow_mul hh_pos.le]
      congr 1; ring
    have hprod_B :
        (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
            ((20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
              (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) ≤
          400 * (h : ℝ) ^ (2 * C₀) * (B_termB * (h : ℝ) ^ (-(2 * ε / 5))) ^ h := by
      have hc : (N.choose s : ℝ) ≤ C_mid ^ h * (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ)) :=
        hchoose_bnd.trans (mul_le_mul_of_nonneg_right hCmid_s (by positivity))
      have h1 :
          (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
              ((20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
                (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) =
            (N.choose s : ℝ) * ((20 * (s : ℝ) ^ C₀) * (20 * (s : ℝ) ^ C₀)) * (200 : ℝ) ^ s *
              (20 * (s : ℝ) ^ C₀) ^ s₂ * (2 * B / Real.sqrt (s₂ : ℝ)) ^ h := by ring
      rw [h1]
      have h2 :
          (N.choose s : ℝ) * ((20 * (s : ℝ) ^ C₀) * (20 * (s : ℝ) ^ C₀)) * (200 : ℝ) ^ s *
              (20 * (s : ℝ) ^ C₀) ^ s₂ * (2 * B / Real.sqrt (s₂ : ℝ)) ^ h ≤
            (C_mid ^ h * (h : ℝ) ^ (((1 - ε) / 2) * (h : ℝ))) * (400 * (h : ℝ) ^ (2 * C₀)) *
              (200 : ℝ) ^ h * ((20 : ℝ) ^ h * (h : ℝ) ^ ((ε / 10) * (h : ℝ))) *
              ((2 * B / Real.sqrt (c₀ * c₂ / 4)) ^ h * (h : ℝ) ^ (-(1 / 2 : ℝ) * (h : ℝ))) := by
        gcongr
      refine h2.trans_eq ?_
      have hBterm_eq : B_termB = C_mid * 200 * 20 * (2 * B / Real.sqrt (c₀ * c₂ / 4)) := by
        rw [hB_termB_def]; dsimp [B]; ring
      rw [hBterm_eq, mul_pow, mul_pow, mul_pow, mul_pow, ← hexp_h_B]
      ring
    have hhalf_B : B_termB * (h : ℝ) ^ (-(2 * ε / 5)) ≤ 1 / 2 := by
      have h2e_pos : 0 < 2 * ε / 5 := by positivity
      have hBtermB_nn : 0 ≤ 2 * B_termB := by rw [hB_termB_def]; positivity
      have hpow := Real.rpow_le_rpow (by positivity) h_rpowB h2e_pos.le
      rw [← Real.rpow_mul hBtermB_nn, one_div_mul_cancel h2e_pos.ne', Real.rpow_one] at hpow
      rw [Real.rpow_neg hh_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hh_pos _)]
      linarith
    have hpoly_B : 400 * (h : ℝ) ^ (2 * C₀) * (1 / 2 : ℝ) ^ h ≤ η / (8 * (h : ℝ)) := by
      have h1 := pow_mul_half_pow_le (M := 2 * C₀ + 1) hh1
      have hC₀_eq : 400 * (h : ℝ) ^ (2 * C₀) * (1 / 2 : ℝ) ^ h =
          400 * ((h : ℝ) ^ (2 * C₀ + 1) * (1 / 2 : ℝ) ^ h) / (h : ℝ) := by
        rw [pow_succ]; field_simp [hh_pos.ne']
      have h2 : 400 * ((h : ℝ) ^ (2 * C₀ + 1) * (1 / 2 : ℝ) ^ h) / (h : ℝ) ≤
          400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) / ((h : ℝ) * (h : ℝ)) := by
        calc 400 * ((h : ℝ) ^ (2 * C₀ + 1) * (1 / 2 : ℝ) ^ h) / (h : ℝ)
            ≤ 400 * ((2 ^ (2 * C₀ + 1 + 1) * ((2 * C₀ + 1 + 1).factorial : ℝ)) / (h : ℝ)) /
                (h : ℝ) := by gcongr
          _ = 400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) /
                ((h : ℝ) * (h : ℝ)) := by ring
      have h3 : 400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) / ((h : ℝ) * (h : ℝ)) ≤
          η / (8 * (h : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc 400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) * (8 * (h : ℝ))
            ≤ 6400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) * (h : ℝ) := by
              have : (0 : ℝ) ≤ 2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ) := by positivity
              nlinarith only [this, hh_pos]
          _ ≤ η * (h : ℝ) * (h : ℝ) := mul_le_mul_of_nonneg_right h_polyB hh_pos.le
          _ = η * ((h : ℝ) * (h : ℝ)) := by ring
      rw [hC₀_eq]; exact h2.trans h3
    have hhalf_B_nn : 0 ≤ B_termB * (h : ℝ) ^ (-(2 * ε / 5)) := by
      rw [hB_termB_def]; positivity
    exact hprod_B.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hhalf_B_nn hhalf_B h) (by positivity)).trans hpoly_B)
  calc (uniformBoolCubeMeasure (Fin h × Fin N)).real (minimalSupportKerEvent h N s)
      ≤ (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
          ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h +
            (20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
              (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) := hlarge
    _ = (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
          ((20 * (s : ℝ) ^ C₀) ^ s * (B / ((s : ℝ) ^ C₀)) ^ h) +
        (N.choose s : ℝ) * (20 * (s : ℝ) ^ C₀) *
          ((20 * (s : ℝ) ^ C₀) * (200 : ℝ) ^ s * (20 * (s : ℝ) ^ C₀) ^ s₂ *
            (2 * B / Real.sqrt (s₂ : ℝ)) ^ h) := by rw [mul_add]
    _ ≤ η / (8 * (h : ℝ)) + η / (8 * (h : ℝ)) := add_le_add hTermA hTermB
    _ = η / (4 * (h : ℝ)) := by ring

private lemma exists_primes_in_Ioc_mul (C₀ : ℕ) (hC₀ : 2 ≤ C₀) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∃ P_fin : Finset ℕ,
      (∀ p ∈ P_fin, p.Prime ∧ s ^ C₀ < p ∧ p ≤ 20 * s ^ C₀) ∧ 2 * s ≤ P_fin.card := by
  have hα : (9 : ℝ) < ((20 : ℕ) - 2 : ℝ) * Real.log 2 := by
    norm_num; linarith [Real.log_two_gt_d9]
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (PaperLib.NumberTheory.eventually_card_primes_Ioc_mul_ge (c := 20) (by omega) hα)
  refine ⟨max 25 (max X₀ (C₀ ^ 2)), fun s hs ↦ ?_⟩
  have hs25 : 25 ≤ s := le_trans (le_max_left _ _) hs
  have hsX₀ : X₀ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hsC₀ : C₀ ^ 2 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hs_pow : s ≤ s ^ C₀ := Nat.le_self_pow (by omega) s
  let P_fin : Finset ℕ := (Finset.Ioc (s ^ C₀) (20 * s ^ C₀)).filter Nat.Prime
  refine ⟨P_fin, fun p hp ↦ ?_, ?_⟩
  · simp only [P_fin, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  · have hbound := hX₀ (s ^ C₀) (hsX₀.trans hs_pow)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
    have hlog_pos : 0 < Real.log ((20 * s ^ C₀ : ℕ) : ℝ) := by
      refine Real.log_pos (by exact_mod_cast (by
        have : 1 ≤ s ^ C₀ := Nat.one_le_pow C₀ s (by omega)
        omega : 1 < 20 * s ^ C₀))
    have hsqrt5 : (5 : ℝ) ≤ Real.sqrt (s : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 5 ^ 2 ≤ s))
    have hsqrtC₀ : (C₀ : ℝ) ≤ Real.sqrt (s : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hsC₀)
    have hlog20 : Real.log 20 ≤ 5 := by
      have h2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have h1 : Real.log 20 ≤ Real.log ((2 : ℝ) ^ 5) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hlog_s : Real.log (s : ℝ) ≤ 2 * Real.sqrt (s : ℝ) := by
      have hsq : (Real.sqrt (s : ℝ)) ^ 2 = (s : ℝ) := Real.sq_sqrt hs_pos.le
      have h1 : Real.log (s : ℝ) = 2 * Real.log (Real.sqrt (s : ℝ)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs_pos)
      linarith
    have hlog_eq : Real.log ((20 * s ^ C₀ : ℕ) : ℝ) =
        Real.log 20 + (C₀ : ℝ) * Real.log (s : ℝ) := by
      push_cast
      rw [Real.log_mul (by norm_num) (pow_ne_zero C₀ hs_pos.ne'), Real.log_pow]
    have hC₀_sqrt : (C₀ : ℝ) * Real.sqrt (s : ℝ) ≤ (s : ℝ) := by
      calc (C₀ : ℝ) * Real.sqrt (s : ℝ) ≤ Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrtC₀ (Real.sqrt_nonneg _)
        _ = (s : ℝ) := Real.mul_self_sqrt hs_pos.le
    have hlog_le_s : 2 * Real.log ((20 * s ^ C₀ : ℕ) : ℝ) ≤ 9 * (s : ℝ) ^ (C₀ - 1) := by
      have h5_le : 10 ≤ 2 * Real.sqrt (s : ℝ) := by linarith
      have h10_le : 10 ≤ (C₀ : ℝ) * Real.sqrt (s : ℝ) :=
        h5_le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC₀) (Real.sqrt_nonneg _))
      have hpow_le : (s : ℝ) ≤ (s : ℝ) ^ (C₀ - 1) := by
        conv_lhs => rw [← pow_one (s : ℝ)]
        exact pow_le_pow_right₀ hs1 (by omega)
      rw [hlog_eq]; nlinarith
    have hmul_le : (2 * (s : ℝ)) * Real.log ((20 * s ^ C₀ : ℕ) : ℝ) ≤
        9 * ((s ^ C₀ : ℕ) : ℝ) := by
      have hpow_split : ((s ^ C₀ : ℕ) : ℝ) = (s : ℝ) * (s : ℝ) ^ (C₀ - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C₀ ≠ 0)
        push_cast; simp [pow_succ']
      rw [hpow_split]; nlinarith [mul_le_mul_of_nonneg_left hlog_le_s hs_pos.le]
    have hreal : ((2 * s : ℕ) : ℝ) ≤ (P_fin.card : ℝ) := by
      have hdiv : 2 * (s : ℝ) ≤ 9 * ((s ^ C₀ : ℕ) : ℝ) / Real.log ((20 * s ^ C₀ : ℕ) : ℝ) :=
        (le_div_iff₀ hlog_pos).mpr hmul_le
      push_cast; linarith [hdiv, hbound]
    exact_mod_cast hreal

/-- Union bound over minimal full-support kernel events in the large-support regime
$\lfloor c_0 h \rfloor < s \le \lfloor (1 - \varepsilon) \lceil \delta h \rceil \rfloor$. -/
theorem uniformBoolCubeMeasure_real_iUnion_largeSupport_ker_le
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ h ≥ H₀,
      let c₀ := min (1 / 20 : ℝ) (δ / (8 * (2 * δ + 1)))
      let d := Nat.ceil (δ * (h : ℝ))
      let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
      let k := Nat.floor ((1 - ε) * (d : ℝ))
      let s₀ := Nat.floor (c₀ * (h : ℝ))
      (uniformBoolCubeMeasure (Fin h × Fin N)).real
        (⋃ s ∈ Finset.Icc (s₀ + 1) k, minimalSupportKerEvent h N s) ≤ η / 4 := by
  let c₀ : ℝ := min (1 / 20 : ℝ) (δ / (8 * (2 * δ + 1)))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  let C₀ : ℕ := Nat.ceil (10 / (1 - δ)) + 10
  have hC₀_ge10 : 10 ≤ C₀ := by omega
  have hC₀_δ : (10 : ℝ) < (C₀ : ℝ) * (1 - δ) := by
    have h1 : 10 / (1 - δ) ≤ (C₀ : ℝ) - 10 := by
      have := Nat.le_ceil (10 / (1 - δ))
      push_cast [C₀]; linarith
    have h2 : (10 : ℝ) ≤ ((C₀ : ℝ) - 10) * (1 - δ) :=
      (div_le_iff₀ (sub_pos.mpr hδ1)).mp h1
    nlinarith [sub_pos.mpr hδ1]
  let k₀ : ℕ := 2 * C₀ + 2
  let c₂ : ℝ := ε / (10 * (C₀ : ℝ))
  have hc₂_pos : 0 < c₂ := by positivity
  let B : ℝ := 3 + 64 * Real.sqrt (640 * (k₀ : ℝ))
  obtain ⟨S_prime, hS_prime⟩ := exists_primes_in_Ioc_mul C₀ (by omega)
  let C_mid : ℝ := max 1 (12 * δ / c₀)
  let B_termA : ℝ := C_mid * (20 : ℝ) * (2 / c₀) ^ C₀ * B
  let B_termB : ℝ := C_mid * (8000 : ℝ) * B / Real.sqrt (c₀ * c₂ / 4)
  let A₀ : ℝ := 20 * (2 / c₂) ^ C₀
  let ErrTarget : ℝ :=
    max (A₀ * 64 * Real.sqrt (640 * (k₀ : ℝ)) * (10 * (k₀ : ℝ)) ^ k₀)
      (max (80 * (k₀ : ℝ) * A₀) ((160 * (k₀ : ℝ) * (C₀ : ℝ)) ^ 2))
  let H₁ := Nat.ceil (2 / (1 - δ))
  let H₂ := Nat.ceil (1 / (ε * δ))
  let H₃ := Nat.ceil (2 / δ)
  let H₄ := Nat.ceil (4 / c₀)
  let H₅ := Nat.ceil ((2 * ((S_prime : ℝ) + 4 * (k₀ : ℝ) / c₂ + 21)) / c₀)
  let H₆ := Nat.ceil ((2 / (c₀ * c₂ / 4)) * ErrTarget)
  let H₇ := Nat.ceil (2 * B_termA)
  let H₈ := Nat.ceil ((2 * B_termB) ^ (1 / (2 * ε / 5)))
  let H₉ := Nat.ceil (160 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) / η)
  let H₁₀ := Nat.ceil (6400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) / η)
  refine ⟨max 100 (max H₁ (max H₂ (max H₃ (max H₄ (max H₅
    (max H₆ (max H₇ (max H₈ (max H₉ H₁₀))))))))), fun h hh ↦ ?_⟩
  rcases le_and_le_of_max_le hh with ⟨h100, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₁, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₂, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₃, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₄, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₅, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₆, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₇, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₈, hh⟩
  rcases le_and_le_of_max_le hh with ⟨hh₉, hh₁₀⟩
  have h_1δ : (2 : ℝ) ≤ (1 - δ) * (h : ℝ) := by
    linarith [(div_le_iff₀ (sub_pos.mpr hδ1)).mp (Nat.ceil_le.mp hh₁)]
  have h_εδ : (1 : ℝ) ≤ ε * δ * (h : ℝ) := by
    linarith [(div_le_iff₀ (mul_pos hε0 hδ0)).mp (Nat.ceil_le.mp hh₂)]
  have h_δ2 : (2 : ℝ) ≤ δ * (h : ℝ) := by
    linarith [(div_le_iff₀ hδ0).mp (Nat.ceil_le.mp hh₃)]
  have h_c₀4 : (4 : ℝ) ≤ c₀ * (h : ℝ) := by
    linarith [(div_le_iff₀ hc₀_pos).mp (Nat.ceil_le.mp hh₄)]
  have h_Sprime : (S_prime : ℝ) + 4 * (k₀ : ℝ) / c₂ + 21 ≤ (c₀ / 2) * (h : ℝ) := by
    have h1 := (div_le_iff₀ hc₀_pos).mp (Nat.ceil_le.mp hh₅)
    linarith
  have h_Err : ErrTarget ≤ (c₀ * c₂ / 4) * (h : ℝ) := by
    have hErr_nn : 0 ≤ ErrTarget := le_max_of_le_right (le_max_of_le_right (sq_nonneg _))
    have h1 : (2 / (c₀ * c₂ / 4)) * ErrTarget ≤ (h : ℝ) := Nat.ceil_le.mp hh₆
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (h : ℝ)] at h1
    linarith
  have h_bexpA : 2 * B_termA ≤ (h : ℝ) := Nat.ceil_le.mp hh₇
  have h_rpowB : (2 * B_termB) ^ (1 / (2 * ε / 5)) ≤ (h : ℝ) := Nat.ceil_le.mp hh₈
  have h_polyA : 160 * (2 ^ (C₀ + 2) * ((C₀ + 2).factorial : ℝ)) ≤ η * (h : ℝ) := by
    linarith [(div_le_iff₀ hη).mp (Nat.ceil_le.mp hh₉)]
  have h_polyB : 6400 * (2 ^ (2 * C₀ + 2) * ((2 * C₀ + 2).factorial : ℝ)) ≤ η * (h : ℝ) := by
    linarith [(div_le_iff₀ hη).mp (Nat.ceil_le.mp hh₁₀)]
  dsimp only
  let d := Nat.ceil (δ * (h : ℝ))
  let N := Nat.floor ((d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))))
  let k := Nat.floor ((1 - ε) * (d : ℝ))
  let s₀ := Nat.floor (c₀ * (h : ℝ))
  let μCube := uniformBoolCubeMeasure (Fin h × Fin N)
  have hh1 : 1 ≤ h := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hd_ge1 : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hd_lt : (d : ℝ) < δ * (h : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd_le_h : d ≤ h := Nat.ceil_le.mpr (by linarith)
  have hd_le_2δh : (d : ℝ) ≤ 2 * δ * (h : ℝ) := by linarith
  have hk_le_d : k ≤ d := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) d) (by linarith : 1 - ε ≤ 1))
  have hk_le_fd : (k : ℝ) ≤ (1 - ε) * (d : ℝ) := Nat.floor_le (by positivity)
  have hk_le_δh : (k : ℝ) ≤ δ * (h : ℝ) := by
    have h2 : (1 - ε) * (d : ℝ) ≤ (1 - ε) * (δ * (h : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hd_lt.le (by linarith)
    nlinarith [hk_le_fd, h2, h_εδ, hε0, hε1, hδ0]
  have hk_le_h : k ≤ h := hk_le_d.trans hd_le_h
  have hN_le : (N : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ ((h : ℝ) / (2 * (d : ℝ))) :=
    Nat.floor_le (by positivity)
  have hs₀_ge : (c₀ / 2) * (h : ℝ) ≤ (s₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one (c₀ * (h : ℝ))]
  have hterm (s : ℕ) (hs : s ∈ Finset.Icc (s₀ + 1) k) :
      μCube.real (minimalSupportKerEvent h N s) ≤ η / (4 * (h : ℝ)) :=
    largeSupport_term_le hε0 hε1 hδ0 hc₀_pos hC₀_ge10 hC₀_δ rfl rfl rfl rfl rfl
      hS_prime hh1 hd_ge1 hd_le_h hd_le_2δh hk_le_δh hk_le_h hs₀_ge h_Sprime h_Err
      h_bexpA h_rpowB h_polyA h_polyB hN_le hk_le_fd (Finset.mem_Icc.mp hs)
  have hcard_le : ((Finset.Icc (s₀ + 1) k).card : ℝ) ≤ (h : ℝ) := by
    have h1 : (Finset.Icc (s₀ + 1) k).card ≤ k := by rw [Nat.card_Icc]; omega
    exact (by exact_mod_cast h1.trans hk_le_h : ((Finset.Icc (s₀ + 1) k).card : ℝ) ≤ (h : ℝ))
  calc μCube.real (⋃ s ∈ Finset.Icc (s₀ + 1) k, minimalSupportKerEvent h N s)
      ≤ ∑ s ∈ Finset.Icc (s₀ + 1) k, μCube.real (minimalSupportKerEvent h N s) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ Finset.Icc (s₀ + 1) k, (η / (4 * (h : ℝ))) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc (s₀ + 1) k).card : ℝ) * (η / (4 * (h : ℝ))) := by simp
    _ ≤ (h : ℝ) * (η / (4 * (h : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = η / 4 := by field_simp [hh_pos.ne']

/-! ### Concrete Nontrivial Numerical Witness -/

/-- Concrete numerical witness verifying `choose_le_three_mul_div_pow`, `pow_mul_half_pow_le`,
and `rpow_sqrt_mul_half_pow_le` at nontrivial parameters. -/
private theorem rademacherLargeKernel_bounds_witness :
    ((5 : ℕ).choose 2 : ℝ) ≤ (3 * (5 : ℝ) / (2 : ℝ)) ^ 2 ∧
      (4 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ 4 ≤ (2 ^ (1 + 1) * ((1 + 1).factorial : ℝ)) / (4 : ℝ) ∧
      (16 : ℝ) ^ ((1 / 16 : ℝ) * Real.sqrt (16 : ℝ)) * (1 / 2 : ℝ) ^ 16 ≤ 32 / (16 : ℝ) ^ 2 :=
  ⟨choose_le_three_mul_div_pow (N := 5) (s := 2) (by decide),
    pow_mul_half_pow_le (M := 1) (h := 4) (by decide),
    rpow_sqrt_mul_half_pow_le (K := 1 / 16) (by norm_num) (h := 16) (by norm_num)
      (by norm_num)⟩

end PaperLib.ProbabilityTheory
