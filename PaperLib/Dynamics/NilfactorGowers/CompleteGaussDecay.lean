module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Dynamics.NilfactorGowers.WeylLogBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Oscillatory Integral Decay and Complete Polynomial Gauss Sum Bounds

Defines the canonical polynomial exponential sums, oscillatory integrals, and complete / reduced
polynomial Gauss sums, and establishes:
- `exists_polyOscInt_decay`: Van der Corput decay `O((1 + ∑_j t^{j+1} |ξ_j|)^{-1/d})` for
  `polyOscInt`.
- `exists_completePolySum_decay`: Hua-type power decay `O(q^{-σ})` for primitive complete
  polynomial Gauss sums `completePolySum d q a`.
- `exists_primeCompletePolySum_decay`: power decay `O(q^{-σ})` for reduced polynomial Gauss sums
  `primeCompletePolySum d q a` over `(ℤ/qℤ)ˣ`.
- Reusable discrete Fourier decomposition (`discrete_fourier_periodic_decomp`) and Abel smooth
  phase elimination (`abel_smooth_phase_le`, `abel_poly_phase_le`) for minor-arc reductions.
-/

@[expose] public section

open Finset BigOperators
open scoped Polynomial

namespace MeasureTheory.WeylPrimeArcs

/-! ### 1. Core Definitions -/

/-- Polynomial phase `∑_{j=0}^{d-1} t^{j+1} ξ_j`. -/
noncomputable def polyPhase (d : ℕ) (ξ : Fin d → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin d, t ^ (j.1 + 1) * ξ j

@[simp] theorem polyPhase_def (d : ℕ) (ξ : Fin d → ℝ) (t : ℝ) :
    polyPhase d ξ t = ∑ j : Fin d, t ^ (j.1 + 1) * ξ j :=
  rfl

/-- Polynomial exponential sum `∑_{n=1}^N e(∑_{j=0}^{d-1} n^{j+1} ξ_j)`. -/
noncomputable def polyExpSum (d N : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, CircleMethod.stdExp (polyPhase d ξ (n : ℝ))

@[simp] theorem polyExpSum_def (d N : ℕ) (ξ : Fin d → ℝ) :
    polyExpSum d N ξ = ∑ n ∈ Icc 1 N, CircleMethod.stdExp (polyPhase d ξ (n : ℝ)) :=
  rfl

/-- Von Mangoldt weighted polynomial exponential sum
`∑_{n=1}^N Λ(n) e(∑_{j=0}^{d-1} n^{j+1} ξ_j)`. -/
noncomputable def vonMangoldtPolyExpSum (d N : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
    CircleMethod.stdExp (polyPhase d ξ (n : ℝ))

@[simp] theorem vonMangoldtPolyExpSum_def (d N : ℕ) (ξ : Fin d → ℝ) :
    vonMangoldtPolyExpSum d N ξ =
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        CircleMethod.stdExp (polyPhase d ξ (n : ℝ)) :=
  rfl

/-- Normalized complete polynomial Gauss sum
`q⁻¹ ∑_{r=0}^{q-1} e(∑_{j=0}^{d-1} r^{j+1} a_j / q)`. -/
noncomputable def completePolySum (d q : ℕ) (a : Fin d → ℤ) : ℂ :=
  ((q : ℂ)⁻¹) * ∑ r ∈ range q,
    CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ))

@[simp] theorem completePolySum_def (d q : ℕ) (a : Fin d → ℤ) :
    completePolySum d q a =
      ((q : ℂ)⁻¹) * ∑ r ∈ range q,
        CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ)) :=
  rfl

/-- Normalized reduced polynomial Gauss sum over units modulo `q`:
`φ(q)⁻¹ ∑_{r < q, gcd(r, q) = 1} e(∑_{j=0}^{d-1} r^{j+1} a_j / q)`. -/
noncomputable def primeCompletePolySum (d q : ℕ) (a : Fin d → ℤ) : ℂ :=
  ((q.totient : ℂ)⁻¹) * ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
    CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ))

@[simp] theorem primeCompletePolySum_def (d q : ℕ) (a : Fin d → ℤ) :
    primeCompletePolySum d q a =
      ((q.totient : ℂ)⁻¹) * ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q),
        CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ)) :=
  rfl

/-- Normalized continuous polynomial oscillatory integral
`∫_0^1 e(∑_{j=0}^{d-1} (t u)^{j+1} ξ_j) du`. -/
noncomputable def polyOscInt (d : ℕ) (t : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..1, CircleMethod.stdExp (polyPhase d ξ (t * u))

@[simp] theorem polyOscInt_def (d : ℕ) (t : ℝ) (ξ : Fin d → ℝ) :
    polyOscInt d t ξ = ∫ u in (0 : ℝ)..1, CircleMethod.stdExp (polyPhase d ξ (t * u)) :=
  rfl

/-! ### 2. Oscillatory Integral Decay -/

/-- **Polynomial oscillatory integral decay**: for every `d ≥ 1`, there exists `C > 0` such that
for all `t ≥ 0` and `ξ : Fin d → ℝ`,
`‖polyOscInt d t ξ‖ ≤ C * (1 + ∑ j : Fin d, t^(j+1) * |ξ j|)^(-1/d)`. -/
theorem exists_polyOscInt_decay (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 ≤ t → ∀ (ξ : Fin d → ℝ),
      ‖polyOscInt d t ξ‖ ≤
        C * (1 + ∑ j : Fin d, t ^ (j.1 + 1) * |ξ j|) ^ (-(1 / (d : ℝ))) := by
  obtain ⟨C, hC_pos, hdec⟩ := exists_poly_stdExp_integral_decay d hd
  refine ⟨C, hC_pos, fun t ht ξ ↦ ?_⟩
  let c : Fin d → ℝ := fun j ↦ t ^ (j.1 + 1) * ξ j
  have hphase : ∀ u : ℝ, polyPhase d ξ (t * u) = ∑ j : Fin d, c j * u ^ (j.1 + 1) := fun u ↦ by
    rw [polyPhase_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [c]; rw [mul_pow]; ring
  have habs : ∀ j : Fin d, |c j| = t ^ (j.1 + 1) * |ξ j| := fun j ↦ by
    dsimp [c]; rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
  rw [polyOscInt_def]
  simp_rw [hphase]
  simpa only [habs] using hdec c

/-! ### 3. Discrete Fourier Decomposition and Abel Smooth Phase Elimination -/

/-- `stdExp x = 1` iff `x` is an integer. -/
private lemma stdExp_eq_one_iff_int (x : ℝ) :
    CircleMethod.stdExp x = 1 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  constructor
  · intro h
    rw [CircleMethod.stdExp_def, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)) Complex.I_ne_zero
    have h1 : (x : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ hpi
      have : (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
      linear_combination this
    exact_mod_cast h1
  · rintro ⟨m, rfl⟩; exact CircleMethod.stdExp_intCast m

/-- `stdExp x = stdExp y` iff `x - y` is an integer. -/
private lemma stdExp_eq_iff_sub_int (x y : ℝ) :
    CircleMethod.stdExp x = CircleMethod.stdExp y ↔ ∃ m : ℤ, x - y = (m : ℝ) := by
  constructor
  · intro h
    have h1 : CircleMethod.stdExp (x - y) = 1 := by
      rw [CircleMethod.stdExp_sub, h, div_self]
      intro h0
      have := CircleMethod.norm_stdExp y
      rw [h0, norm_zero] at this; norm_num at this
    exact (stdExp_eq_one_iff_int _).mp h1
  · rintro ⟨m, hm⟩
    have hx : x = y + (m : ℝ) := by linarith
    rw [hx, CircleMethod.stdExp_add_intCast]

/-- Orthogonality of additive characters on `range q`:
`∑ h ∈ range q, e(h * k / q) = q` if `(q : ℤ) ∣ k`, and `0` otherwise. -/
theorem sum_range_stdExp_div_eq {q : ℕ} (hq : 1 ≤ q) (k : ℤ) :
    ∑ h ∈ range q, CircleMethod.stdExp ((h : ℝ) * (k : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow : ∀ h : ℕ, CircleMethod.stdExp ((h : ℝ) * (k : ℝ) / (q : ℝ)) =
      (CircleMethod.stdExp ((k : ℝ) / (q : ℝ))) ^ h := fun h ↦ by
    rw [← CircleMethod.stdExp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have h1 : CircleMethod.stdExp (((q : ℤ) * m : ℤ) / (q : ℝ)) = 1 := by
      have heq : (((q : ℤ) * m : ℤ) : ℝ) / (q : ℝ) = (m : ℝ) := by
        push_cast; field_simp
      rw [heq]; exact CircleMethod.stdExp_intCast m
    have h2 : CircleMethod.stdExp ((q : ℝ) * (m : ℝ) / (q : ℝ)) = 1 := by
      simpa [Int.cast_mul, Int.cast_natCast] using h1
    simp [h2]
  · set z : ℂ := CircleMethod.stdExp ((k : ℝ) / (q : ℝ))
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [stdExp_eq_one_iff_int] at h1
      obtain ⟨m, hm⟩ := h1
      apply hdvd
      refine ⟨m, ?_⟩
      have h2 : (k : ℝ) = ((q : ℤ) * m : ℤ) := by
        push_cast
        have := (div_eq_iff hqp.ne').mp hm
        linarith
      exact_mod_cast h2
    have hzq : z ^ q = 1 := by
      dsimp [z]; rw [← CircleMethod.stdExp_nat_mul]
      have heq : (q : ℝ) * ((k : ℝ) / (q : ℝ)) = (k : ℝ) := by field_simp
      rw [heq]; exact CircleMethod.stdExp_intCast k
    rw [geom_sum_eq hz_ne, hzq, sub_self, zero_div]

/-- Exact discrete Fourier expansion of any `q`-periodic function `g : ℕ → ℂ` with `‖g r‖ ≤ 1`:
`g n = ∑ h ∈ range q, c h * e(h * n / q)` with `‖c h‖ ≤ 1`. -/
theorem discrete_fourier_periodic_decomp {q : ℕ} (hq : 1 ≤ q) (g : ℕ → ℂ)
    (hper : ∀ n : ℕ, g n = g (n % q)) (hbdd : ∀ r ∈ range q, ‖g r‖ ≤ 1) :
    ∃ c : ℕ → ℂ, (∀ h ∈ range q, ‖c h‖ ≤ 1) ∧
      ∀ n : ℕ, g n = ∑ h ∈ range q, c h * CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q : ℝ)) := by
  let c : ℕ → ℂ := fun h ↦ ((q : ℂ)⁻¹) * ∑ r ∈ range q,
    g r * CircleMethod.stdExp (-((h : ℝ) * (r : ℝ) / (q : ℝ)))
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨c, fun h _ ↦ ?_, fun n ↦ ?_⟩
  · dsimp [c]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ r ∈ range q, g r * CircleMethod.stdExp (-((h : ℝ) * (r : ℝ) / (q : ℝ)))‖ ≤
        (q : ℝ) := by
      calc ‖∑ r ∈ range q, g r * CircleMethod.stdExp (-((h : ℝ) * (r : ℝ) / (q : ℝ)))‖
          ≤ ∑ r ∈ range q, ‖g r * CircleMethod.stdExp (-((h : ℝ) * (r : ℝ) / (q : ℝ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ range q, (1 : ℝ) := Finset.sum_le_sum fun r hr ↦ by
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact hbdd r hr
        _ = (q : ℝ) := by simp
    calc (q : ℝ)⁻¹ * ‖∑ r ∈ range q, g r *
            CircleMethod.stdExp (-((h : ℝ) * (r : ℝ) / (q : ℝ)))‖
        ≤ (q : ℝ)⁻¹ * (q : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hqp.ne'
  · have hswap : ∑ h ∈ range q, c h * CircleMethod.stdExp ((h : ℝ) * (n : ℝ) / (q : ℝ)) =
        ((q : ℂ)⁻¹) * ∑ r ∈ range q, g r *
          ∑ h ∈ range q, CircleMethod.stdExp
            ((h : ℝ) * (((n : ℤ) - (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
      dsimp [c]; simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      rw [mul_assoc, ← CircleMethod.stdExp_add]; congr 2; push_cast; ring
    rw [hswap]
    have hmod_lt : n % q ∈ range q := mem_range.mpr (Nat.mod_lt n hq)
    have hinner : ∑ r ∈ range q, g r *
          ∑ h ∈ range q, CircleMethod.stdExp ((h : ℝ) * (((n : ℤ) - (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
        g (n % q) * (q : ℂ) := by
      rw [Finset.sum_eq_single (n % q)]
      · rw [sum_range_stdExp_div_eq hq]
        have hdvd : (q : ℤ) ∣ ((n : ℤ) - ((n % q : ℕ) : ℤ)) := by
          refine ⟨(n / q : ℕ), ?_⟩; have := Nat.div_add_mod n q; omega
        simp only [hdvd, ↓reduceIte]
      · intro r hr hne
        rw [sum_range_stdExp_div_eq hq]
        have hndvd : ¬ ((q : ℤ) ∣ ((n : ℤ) - (r : ℤ))) := by
          intro hdvd; apply hne; rw [mem_range] at hr
          have h1 : (n : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
          have h2 : (r : ℤ) % (q : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
          have h3 : ((n % q : ℕ) : ℤ) = (n : ℤ) % (q : ℤ) := by omega
          omega
        simp only [hndvd, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hmod_lt hnot
    rw [hinner, hper n]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hqC]

/-- Exact finite Abel summation identity on `Icc 1 N`. -/
private lemma abel_sum_Icc_eq (ψ z : ℕ → ℂ) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Icc 1 N, ψ n * z n =
        ψ N * (∑ k ∈ Icc 1 N, z k) +
          ∑ n ∈ Icc 1 (N - 1), (ψ n - ψ (n + 1)) * (∑ k ∈ Icc 1 n, z k)
  | 0, h => by omega
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := abel_sum_Icc_eq ψ z (N + 1) (by omega)
    have hIcc1 : Icc 1 (N + 2) = insert (N + 2) (Icc 1 (N + 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hIcc2 : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hsub2 : N + 2 - 1 = N + 1 := by omega
    have hsub1 : N + 1 - 1 = N := by omega
    have hstep : ∑ n ∈ Icc 1 (N + 1), (ψ n - ψ (n + 1)) * ∑ k ∈ Icc 1 n, z k =
        (ψ (N + 1) - ψ (N + 2)) * ∑ k ∈ Icc 1 (N + 1), z k +
          ∑ n ∈ Icc 1 N, (ψ n - ψ (n + 1)) * ∑ k ∈ Icc 1 n, z k := by
      rw [hIcc2, Finset.sum_insert (by simp), ← hIcc2]
    rw [hsub2, hstep, hIcc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, hsub1]
    ring

/-- Finite Abel summation inequality on `Icc 1 N` against uniform partial-sum bound `M`. -/
theorem abel_smooth_phase_le {N : ℕ} (hN : 1 ≤ N) (ψ z : ℕ → ℂ) {M : ℝ}
    (hψ1 : ‖ψ N‖ ≤ 1) (hS : ∀ Y ∈ Icc 1 N, ‖∑ k ∈ Icc 1 Y, z k‖ ≤ M) :
    ‖∑ n ∈ Icc 1 N, ψ n * z n‖ ≤
      (1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖) * M := by
  rw [abel_sum_Icc_eq ψ z N hN]
  have h1 : ‖ψ N * ∑ k ∈ Icc 1 N, z k‖ ≤ 1 * M := by
    rw [norm_mul]
    exact mul_le_mul hψ1 (hS N (mem_Icc.mpr ⟨hN, le_rfl⟩)) (norm_nonneg _) zero_le_one
  have h2 : ‖∑ n ∈ Icc 1 (N - 1), (ψ n - ψ (n + 1)) * ∑ k ∈ Icc 1 n, z k‖ ≤
      (∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖) * M := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [mem_Icc] at hn
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hS n (mem_Icc.mpr ⟨hn.1, by omega⟩)) (norm_nonneg _)
  calc ‖ψ N * (∑ k ∈ Icc 1 N, z k) +
          ∑ n ∈ Icc 1 (N - 1), (ψ n - ψ (n + 1)) * (∑ k ∈ Icc 1 n, z k)‖
      ≤ ‖ψ N * ∑ k ∈ Icc 1 N, z k‖ +
          ‖∑ n ∈ Icc 1 (N - 1), (ψ n - ψ (n + 1)) * ∑ k ∈ Icc 1 n, z k‖ := norm_add_le _ _
    _ ≤ 1 * M + (∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖) * M := add_le_add h1 h2
    _ = (1 + ∑ n ∈ Icc 1 (N - 1), ‖ψ (n + 1) - ψ n‖) * M := by ring

/-- Telescoping identity `∑_{n=1}^{N-1} ((n+1)^k - n^k) = N^k - 1`. -/
private lemma sum_Icc_pow_diff (k : ℕ) : ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ) ^ k - (n : ℝ) ^ k) = (N : ℝ) ^ k - 1
  | 0, h => by omega
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := sum_Icc_pow_diff k (N + 1) (by omega)
    have hIcc : Icc 1 (N + 2 - 1) = insert (N + 1) (Icc 1 (N + 1 - 1)) := by
      ext n; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast; ring

/-- Telescoping total variation bound for `stdExp (∑ j ∈ s, n^(j+1) * β j)` over `Icc 1 N`. -/
theorem sum_norm_diff_stdExp_poly_le {d N : ℕ} (hN : 1 ≤ N) (s : Finset (Fin d))
    (β : Fin d → ℝ) :
    ∑ n ∈ Icc 1 (N - 1),
        ‖CircleMethod.stdExp (∑ j ∈ s, ((n + 1 : ℕ) : ℝ) ^ (j.1 + 1) * β j) -
          CircleMethod.stdExp (∑ j ∈ s, (n : ℝ) ^ (j.1 + 1) * β j)‖ ≤
      2 * Real.pi * ∑ j ∈ s, (N : ℝ) ^ (j.1 + 1) * |β j| := by
  have hstep : ∀ n ∈ Icc 1 (N - 1),
      ‖CircleMethod.stdExp (∑ j ∈ s, ((n + 1 : ℕ) : ℝ) ^ (j.1 + 1) * β j) -
        CircleMethod.stdExp (∑ j ∈ s, (n : ℝ) ^ (j.1 + 1) * β j)‖ ≤
      2 * Real.pi * ∑ j ∈ s,
        (((n + 1 : ℕ) : ℝ) ^ (j.1 + 1) - (n : ℝ) ^ (j.1 + 1)) * |β j| := fun n _ ↦ by
    refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (by exact_mod_cast Nat.le_succ n) _)
  calc ∑ n ∈ Icc 1 (N - 1),
          ‖CircleMethod.stdExp (∑ j ∈ s, ((n + 1 : ℕ) : ℝ) ^ (j.1 + 1) * β j) -
            CircleMethod.stdExp (∑ j ∈ s, (n : ℝ) ^ (j.1 + 1) * β j)‖
      ≤ ∑ n ∈ Icc 1 (N - 1), 2 * Real.pi * ∑ j ∈ s,
          (((n + 1 : ℕ) : ℝ) ^ (j.1 + 1) - (n : ℝ) ^ (j.1 + 1)) * |β j| :=
        Finset.sum_le_sum hstep
    _ = 2 * Real.pi * ∑ j ∈ s,
          (∑ n ∈ Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ) ^ (j.1 + 1) - (n : ℝ) ^ (j.1 + 1))) *
            |β j| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ = 2 * Real.pi * ∑ j ∈ s, ((N : ℝ) ^ (j.1 + 1) - 1) * |β j| := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [sum_Icc_pow_diff _ N hN]
    _ ≤ 2 * Real.pi * ∑ j ∈ s, (N : ℝ) ^ (j.1 + 1) * |β j| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        nlinarith [abs_nonneg (β j)]

/-! ### 4. Divisor and Totient Elementary Bounds -/

/-- Multiplicativity of the divisor count function on coprime integers. -/
private lemma card_divisors_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    #(a * b).divisors = #a.divisors * #b.divisors := by
  have hs : ∀ n : ℕ, ArithmeticFunction.sigma 0 n = #n.divisors := fun n ↦ by
    rw [ArithmeticFunction.sigma_apply]; simp
  simpa only [hs] using (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime h

/-- For every `q ≥ 1`, `q / φ(q) ≤ τ(q)`. -/
theorem div_totient_le_card_divisors :
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) / (q.totient : ℝ) ≤ (#q.divisors : ℝ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simp
    · set p : ℕ := q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      set k : ℕ := q.factorization p
      have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
      set m : ℕ := q / p ^ k
      have hq_eq : q = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hm_lt : m < q := by
        have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      have hcop : Nat.Coprime (p ^ k) m := by
        refine Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr ?_)
        intro hpm
        have h1 : p ^ (k + 1) ∣ q := by
          obtain ⟨t, ht⟩ := hpm
          refine ⟨t, ?_⟩
          rw [hq_eq, ht, pow_succ]; ring
        have h2 : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
        omega
      have htot_eq : q.totient = (p ^ k).totient * m.totient := by
        rw [hq_eq, Nat.totient_mul hcop]
      have hdiv_eq : #q.divisors = #(p ^ k).divisors * #m.divisors := by
        rw [hq_eq, card_divisors_mul_of_coprime hcop]
      have hpk_tot : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk1
      have hpk_div : #(p ^ k).divisors = k + 1 := by
        rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hpk_bd : ((p ^ k : ℕ) : ℝ) / ((p ^ k).totient : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [hpk_tot]
        have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        have hpk_split : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hk1]
        have heq : ((p ^ k : ℕ) : ℝ) / ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) =
            (p : ℝ) / ((p : ℝ) - 1) := by
          push_cast [Nat.cast_sub hp.one_le]
          rw [hpk_split]
          have h1 : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
          have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [h1, h2]
        rw [heq, div_le_iff₀ (by linarith)]
        have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1)
        nlinarith
      have hm_ih := ih m hm_lt hm1
      rw [htot_eq, hdiv_eq, hpk_div, hq_eq]
      push_cast at hpk_bd ⊢
      rw [mul_div_mul_comm]
      exact mul_le_mul hpk_bd hm_ih
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

/-- Polynomial-power divisor bound: for every `η > 0`, there exists `C > 0` such that
`(#q.divisors : ℝ) ≤ C * (q : ℝ) ^ η` for all `q ≥ 1`. -/
theorem exists_card_divisors_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → (#q.divisors : ℝ) ≤ C * (q : ℝ) ^ η := by
  set P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  set B_η : ℝ := max 1 (1 / (η * Real.log 2))
  have hB1 : 1 ≤ B_η := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfactor : ∀ (p k : ℕ), p.Prime → 1 ≤ k →
      ((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ η ≤ if p ≤ P₀ then B_η else 1 := fun p k hp hk ↦ by
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ (η * (k : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _
    have hpow_eq : ((p ^ k : ℕ) : ℝ) ^ η = (p : ℝ) ^ (η * (k : ℝ)) := by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
    rw [hpow_eq]
    split_ifs with hp_le
    · have h2p : (2 : ℝ) ^ (η * (k : ℝ)) ≤ (p : ℝ) ^ (η * (k : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by positivity)
      have hexp : 1 + (η * Real.log 2) * (k : ℝ) ≤ (2 : ℝ) ^ (η * (k : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := Real.add_one_le_exp (Real.log 2 * (η * (k : ℝ)))
        linarith
      rw [div_le_iff₀ hpk_pos]
      have hB_ge : 1 / (η * Real.log 2) ≤ B_η := le_max_right _ _
      have hmul : (k : ℝ) ≤ B_η * ((η * Real.log 2) * (k : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hB_ge (by positivity : 0 ≤ η * Real.log 2 * (k : ℝ))
        have h2 : 1 / (η * Real.log 2) * (η * Real.log 2 * (k : ℝ)) = (k : ℝ) := by field_simp
        linarith
      push_cast
      nlinarith
    · push Not at hp_le
      have hp_big : (2 : ℝ) ^ (1 / η) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hp_le.le)
      have h2k : (2 : ℝ) ^ k ≤ (p : ℝ) ^ (η * (k : ℝ)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hp_big (by positivity : 0 ≤ η * (k : ℝ))
        rw [← Real.rpow_mul (by norm_num),
          show (1 / η) * (η * (k : ℝ)) = (k : ℝ) by field_simp, Real.rpow_natCast] at h1
        exact h1
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.lt_two_pow_self (n := k)
      rw [div_le_iff₀ hpk_pos, one_mul]
      exact hk_le.trans h2k
  have hmain : ∀ q : ℕ, 1 ≤ q →
      (#q.divisors : ℝ) / (q : ℝ) ^ η ≤
        B_η ^ (#((Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ q))) := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hq
      rcases eq_or_lt_of_le hq with rfl | hq2
      · have hemp : (Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ 1) = ∅ := by
          ext r; simp only [mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
          intro _ hr h1; exact hr.ne_one (Nat.dvd_one.mp h1)
        rw [hemp]; simp
      · set p : ℕ := q.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ q := Nat.minFac_dvd q
        set k : ℕ := q.factorization p
        have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
        have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
        set m : ℕ := q / p ^ k
        have hq_eq : q = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
        have hm_lt : m < q := by
          have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
          nlinarith
        have hpm_not : ¬ (p ∣ m) := by
          intro hpm
          obtain ⟨t, ht⟩ := hpm
          have h1 : p ^ (k + 1) ∣ q := ⟨t, by rw [hq_eq, ht, pow_succ]; ring⟩
          have h2 : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
          omega
        have hcop : Nat.Coprime (p ^ k) m :=
          Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpm_not)
        have hdiv_eq : #q.divisors = (k + 1) * #m.divisors := by
          rw [hq_eq, card_divisors_mul_of_coprime hcop, Nat.divisors_prime_pow hp,
            Finset.card_map, Finset.card_range]
        have hm_ih := ih m hm_lt hm1
        have hfac := hfactor p k hp hk1
        have hmul_eq : (#q.divisors : ℝ) / (q : ℝ) ^ η =
            (((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ η) * ((#m.divisors : ℝ) / (m : ℝ) ^ η) := by
          rw [hdiv_eq, hq_eq]; push_cast
          rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        rw [hmul_eq]
        have hm_nn : 0 ≤ (#m.divisors : ℝ) / (m : ℝ) ^ η :=
          div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        by_cases hp_le : p ≤ P₀
        · split_ifs at hfac
          have hset : (Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ q) =
              insert p ((Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ m)) := by
            ext r; simp only [mem_filter, mem_Icc, mem_insert]
            constructor
            · rintro ⟨hr, hrp, hrq⟩
              rw [hq_eq] at hrq
              rcases hrp.dvd_mul.mp hrq with h1 | h2
              · left; exact ((Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h1))
              · right; exact ⟨hr, hrp, h2⟩
            · rintro (rfl | ⟨hr, hrp, hrm⟩)
              · exact ⟨⟨hp.one_le, hp_le⟩, hp, hp_dvd⟩
              · exact ⟨hr, hrp, hrm.trans ⟨p ^ k, by rw [hq_eq, mul_comm]⟩⟩
          have hp_notin : p ∉ (Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ m) := by
            simp [hpm_not]
          rw [hset, Finset.card_insert_of_notMem hp_notin, pow_succ']
          exact mul_le_mul hfac hm_ih hm_nn (by linarith)
        · split_ifs at hfac
          have hset : (Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ q) =
              (Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ m) := by
            ext r; simp only [mem_filter, mem_Icc]
            constructor
            · rintro ⟨hr, hrp, hrq⟩
              rw [hq_eq] at hrq
              rcases hrp.dvd_mul.mp hrq with h1 | h2
              · exfalso
                have heq := (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h1)
                omega
              · exact ⟨hr, hrp, h2⟩
            · rintro ⟨hr, hrp, hrm⟩
              exact ⟨hr, hrp, hrm.trans ⟨p ^ k, by rw [hq_eq, mul_comm]⟩⟩
          rw [hset]
          calc (((k + 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ η) * ((#m.divisors : ℝ) / (m : ℝ) ^ η)
              ≤ 1 * B_η ^ (#((Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ m))) :=
                mul_le_mul hfac hm_ih hm_nn zero_le_one
            _ = B_η ^ (#((Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ m))) := one_mul _
  refine ⟨B_η ^ P₀, by positivity, fun q hq ↦ ?_⟩
  have h1 := hmain q hq
  have hcard : #((Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ q)) ≤ P₀ :=
    (Finset.card_filter_le _ _).trans (by simp)
  have h2 : B_η ^ (#((Icc 1 P₀).filter (fun r ↦ r.Prime ∧ r ∣ q))) ≤ B_η ^ P₀ :=
    pow_le_pow_right₀ hB1 hcard
  exact (div_le_iff₀ (by positivity)).mp (h1.trans h2)

/-! ### 5. Complete and Reduced Polynomial Gauss Sum Decay -/

/-- `Finset.lcm` of positive naturals divides their product, hence is at most their product. -/
private lemma finset_lcm_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : s.lcm f ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert, Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (mem_insert_self a s)
    have h2 : 1 ≤ s.lcm f := Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨i, hi, hi0⟩ := (Finset.lcm_eq_zero_iff (s := s) (f := f)).mp h0
      have := hf i (mem_insert_of_mem hi); omega
    have h3 : Nat.lcm (f a) (s.lcm f) ≤ f a * s.lcm f := by
      exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    exact h3.trans (Nat.mul_le_mul_left _ (ih fun i hi ↦ hf i (mem_insert_of_mem hi)))

/-- Periodicity of `r ↦ e(∑ j, r^{j+1} a_j / q)` modulo `q` shifts `range q` to `Icc 1 q`. -/
private lemma sum_range_polyPhase_eq_Icc {d q : ℕ} (hq : 1 ≤ q) (a : Fin d → ℤ) :
    ∑ r ∈ range q, CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ)) =
      ∑ n ∈ Icc 1 q, CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ)) := by
  have h0 : CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (0 : ℝ)) =
      CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (q : ℝ)) := by
    rw [polyPhase_def, polyPhase_def]
    have h0' : ∑ j : Fin d, (0 : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ by rw [zero_pow (Nat.succ_ne_zero _), zero_mul]
    rw [h0', CircleMethod.stdExp_zero]
    have hint : ∑ j : Fin d, (q : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) =
        ((∑ j : Fin d, (q : ℤ) ^ j.1 * a j : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hqne]
    rw [hint, CircleMethod.stdExp_intCast]
  have h1 : range q = insert 0 (Icc 1 (q - 1)) := by
    ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h2 : Icc 1 q = insert q (Icc 1 (q - 1)) := by
    ext r; simp only [mem_Icc, mem_insert]; omega
  rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega), Nat.cast_zero, h0]

/-- Inner Weyl sum bound for the degree `d₀ ≥ 2` branch of `exists_completePolySum_decay`. -/
private lemma completePolySum_weyl_inner {d q q_hi q_j₀ h : ℕ} {a_j₀ : ℤ} {a : Fin d → ℤ}
    {j₀ : Fin d} {C_w K_w C_max K_max c_j₀ : ℝ}
    (hq : 1 ≤ q) (hqj₀ : 1 ≤ q_j₀) (hqj₀_le : q_j₀ ≤ q) (hj₀_pos : 1 ≤ j₀.1)
    (hcop : Nat.Coprime a_j₀.natAbs q_j₀) (hrat : (a j₀ : ℝ) / (q : ℝ) = (a_j₀ : ℝ) / (q_j₀ : ℝ))
    (hc_le1 : c_j₀ ≤ 1) (hj₀_big : (q : ℝ) ^ c_j₀ < (q_j₀ : ℝ))
    (hCw_pos : 0 < C_w) (hCw_le : C_w ≤ C_max) (hKw_le : K_w ≤ K_max)
    (hWeyl : ∀ (P : ℝ[X]), P.natDegree ≤ j₀.1 + 1 → ∀ (N : ℕ), 1 ≤ N →
      ∀ (p : ℤ) (q' : ℕ), 1 ≤ q' → Nat.Coprime p.natAbs q' →
        |P.coeff (j₀.1 + 1) - (p : ℝ) / q'| ≤ 1 / (q' : ℝ) ^ 2 →
        ‖∑ n ∈ Icc 1 N, CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
          C_w * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K_w *
            (1 / (q' : ℝ) + 1 / (N : ℝ) + (q' : ℝ) / (N : ℝ) ^ (j₀.1 + 1)) ^
              (1 / (2 : ℝ) ^ (j₀.1 + 1))) :
    let S_lo : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j ≤ j₀)
    ‖∑ n ∈ Icc 1 q, CircleMethod.stdExp
      ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
        ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)))‖ ≤
      3 * C_max * (q : ℝ) * (1 + Real.log (q : ℝ)) ^ K_max *
        (q : ℝ) ^ (-c_j₀ / (2 : ℝ) ^ (j₀.1 + 1)) := by
  intro S_lo
  set d₀ : ℕ := j₀.1 + 1
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let P_h : ℝ[X] := Polynomial.C ((h : ℝ) / (q_hi : ℝ)) * Polynomial.X +
    ∑ j ∈ S_lo, Polynomial.C ((a j : ℝ) / (q : ℝ)) * Polynomial.X ^ (j.1 + 1)
  have hPh_eval : ∀ n : ℕ, P_h.eval (n : ℝ) =
      (h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
        ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) := fun n ↦ by
    dsimp [P_h]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hsum_ev : Polynomial.eval (n : ℝ)
          (∑ j ∈ S_lo, Polynomial.C ((a j : ℝ) / (q : ℝ)) * Polynomial.X ^ (j.1 + 1)) =
        ∑ j ∈ S_lo, Polynomial.eval (n : ℝ)
          (Polynomial.C ((a j : ℝ) / (q : ℝ)) * Polynomial.X ^ (j.1 + 1)) :=
      map_sum (Polynomial.evalRingHom (n : ℝ)) _ S_lo
    rw [hsum_ev]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
  have hPh_deg : P_h.natDegree ≤ d₀ := by
    dsimp [P_h]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      rw [mem_filter] at hj
      have hle : j.1 ≤ j₀.1 := hj.2
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hPh_coeff : P_h.coeff d₀ = (a_j₀ : ℝ) / (q_j₀ : ℝ) := by
    dsimp [P_h]
    have hsum_c : (∑ j ∈ S_lo, Polynomial.C ((a j : ℝ) / (q : ℝ)) *
          Polynomial.X ^ (j.1 + 1)).coeff d₀ =
        ∑ j ∈ S_lo, (Polynomial.C ((a j : ℝ) / (q : ℝ)) * Polynomial.X ^ (j.1 + 1)).coeff d₀ :=
      map_sum (Polynomial.lcoeff ℝ d₀)
        (fun j : Fin d ↦ Polynomial.C ((a j : ℝ) / (q : ℝ)) * Polynomial.X ^ (j.1 + 1)) S_lo
    rw [Polynomial.coeff_C_mul_X, ite_eq_right (by omega : d₀ ≠ 1),
      zero_add, hsum_c, Finset.sum_eq_single j₀]
    · rw [Polynomial.coeff_C_mul_X_pow]; simp [d₀, hrat]
    · intro j _ hne
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      intro heq; apply hne; exact Fin.ext (by omega)
    · intro hnot; simp [S_lo] at hnot
  have hap : |P_h.coeff d₀ - (a_j₀ : ℝ) / (q_j₀ : ℝ)| ≤ 1 / (q_j₀ : ℝ) ^ 2 := by
    rw [hPh_coeff, sub_self, abs_zero]; positivity
  simp_rw [← hPh_eval]
  have hW := hWeyl P_h hPh_deg q hq a_j₀ q_j₀ hqj₀ hcop hap
  have hbr : 1 / (q_j₀ : ℝ) + 1 / (q : ℝ) + (q_j₀ : ℝ) / (q : ℝ) ^ d₀ ≤
      3 * (q : ℝ) ^ (-c_j₀) := by
    have h1 : 1 / (q_j₀ : ℝ) ≤ (q : ℝ) ^ (-c_j₀) := by
      rw [Real.rpow_neg hqp.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hj₀_big.le
    have h2 : 1 / (q : ℝ) ≤ (q : ℝ) ^ (-c_j₀) := by
      rw [Real.rpow_neg hqp.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) hc_le1).trans_eq
          (Real.rpow_one _))
    have h3 : (q_j₀ : ℝ) / (q : ℝ) ^ d₀ ≤ 1 / (q : ℝ) := by
      have hqj_leR : (q_j₀ : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hqj₀_le
      have hq2_le : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ d₀ :=
        pow_le_pow_right₀ (by exact_mod_cast hq) (by omega : 2 ≤ d₀)
      calc (q_j₀ : ℝ) / (q : ℝ) ^ d₀ ≤ (q : ℝ) / (q : ℝ) ^ 2 :=
            div_le_div₀ hqp.le hqj_leR (sq_pos_of_pos hqp) hq2_le
        _ = 1 / (q : ℝ) := by field_simp
    linarith
  have hbr_pow : (1 / (q_j₀ : ℝ) + 1 / (q : ℝ) + (q_j₀ : ℝ) / (q : ℝ) ^ d₀) ^
        (1 / (2 : ℝ) ^ d₀) ≤ 3 * (q : ℝ) ^ (-c_j₀ / (2 : ℝ) ^ d₀) := by
    have h3p : (3 : ℝ) ^ (1 / (2 : ℝ) ^ d₀) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))).trans_eq (Real.rpow_one _)
    calc _ ≤ (3 * (q : ℝ) ^ (-c_j₀)) ^ (1 / (2 : ℝ) ^ d₀) :=
          Real.rpow_le_rpow (by positivity) hbr (by positivity)
      _ = (3 : ℝ) ^ (1 / (2 : ℝ) ^ d₀) * ((q : ℝ) ^ (-c_j₀)) ^ (1 / (2 : ℝ) ^ d₀) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (3 : ℝ) ^ (1 / (2 : ℝ) ^ d₀) * (q : ℝ) ^ (-c_j₀ / (2 : ℝ) ^ d₀) := by
          rw [← Real.rpow_mul hqp.le, mul_one_div]
      _ ≤ 3 * (q : ℝ) ^ (-c_j₀ / (2 : ℝ) ^ d₀) :=
          mul_le_mul_of_nonneg_right h3p (by positivity)
  have hlog_le : (1 + Real.log (q : ℝ)) ^ K_w ≤ (1 + Real.log (q : ℝ)) ^ K_max :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.log_natCast_nonneg q]) hKw_le
  have hCmax_nn : 0 ≤ C_max := (hCw_pos.trans_le hCw_le).le
  have hnn_log1 : 0 ≤ (1 + Real.log (q : ℝ)) ^ K_w :=
    Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg q]) _
  have hnn_log2 : 0 ≤ (1 + Real.log (q : ℝ)) ^ K_max :=
    Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg q]) _
  calc ‖∑ n ∈ Icc 1 q, CircleMethod.stdExp (P_h.eval (n : ℝ))‖
      ≤ C_w * (q : ℝ) * (1 + Real.log (q : ℝ)) ^ K_w *
          (1 / (q_j₀ : ℝ) + 1 / (q : ℝ) + (q_j₀ : ℝ) / (q : ℝ) ^ d₀) ^
            (1 / (2 : ℝ) ^ d₀) := hW
    _ ≤ C_max * (q : ℝ) * (1 + Real.log (q : ℝ)) ^ K_max *
          (3 * (q : ℝ) ^ (-c_j₀ / (2 : ℝ) ^ d₀)) := by gcongr
    _ = 3 * C_max * (q : ℝ) * (1 + Real.log (q : ℝ)) ^ K_max *
          (q : ℝ) ^ (-c_j₀ / (2 : ℝ) ^ d₀) := by ring

/-- **Hua-type complete polynomial Gauss sum decay**: for every `d ≥ 1`, there exist `C, σ > 0`
such that for all `q ≥ 1` and primitive `a : Fin d → ℤ` (no `g > 1` divides `q` and every `a j`),
`‖completePolySum d q a‖ ≤ C * q^(-σ)`. -/
theorem exists_completePolySum_decay (d : ℕ) (hd : 1 ≤ d) :
    ∃ (C σ : ℝ), 0 < C ∧ 0 < σ ∧
      ∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q →
        (∀ g : ℕ, g ∣ q → (∀ j : Fin d, (g : ℤ) ∣ a j) → g = 1) →
        ‖completePolySum d q a‖ ≤ C * (q : ℝ) ^ (-σ) := by
  classical
  have hweyl_all : ∀ k ∈ Icc 2 d, ∃ (C K : ℝ), 0 < C ∧ 0 < K ∧
      ∀ (P : ℝ[X]), P.natDegree ≤ k → ∀ (N : ℕ), 1 ≤ N →
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q → Nat.Coprime p.natAbs q →
          |P.coeff k - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
          ‖∑ n ∈ Icc 1 N, CircleMethod.stdExp (P.eval (n : ℝ))‖ ≤
            C * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ K *
              (1 / (q : ℝ) + 1 / (N : ℝ) + (q : ℝ) / (N : ℝ) ^ k) ^ (1 / (2 : ℝ) ^ k) :=
    fun k hk ↦ exists_log_weyl_Icc_bound k (mem_Icc.mp hk).1
  choose Cw Kw hCw_pos hKw_pos hWeyl using hweyl_all
  set C_max : ℝ := 1 + ∑ k ∈ (Icc 2 d).attach, Cw k.1 k.2
  set K_max : ℝ := 1 + ∑ k ∈ (Icc 2 d).attach, Kw k.1 k.2
  have hCmax_pos : 0 < C_max := by
    have : 0 ≤ ∑ k ∈ (Icc 2 d).attach, Cw k.1 k.2 :=
      Finset.sum_nonneg fun k _ ↦ (hCw_pos k.1 k.2).le
    dsimp [C_max]; linarith
  have hKmax_pos : 0 < K_max := by
    have : 0 ≤ ∑ k ∈ (Icc 2 d).attach, Kw k.1 k.2 :=
      Finset.sum_nonneg fun k _ ↦ (hKw_pos k.1 k.2).le
    dsimp [K_max]; linarith
  -- Weight hierarchy c_j with ∑ c_j = 1/2 and ∑_{i > j} c_i < c_j / (4 * 2^d)
  set M_base : ℝ := 4 * (2 : ℝ) ^ d + 1
  have hMb_gt1 : 1 < M_base := by
    dsimp [M_base]; linarith [show (0 : ℝ) < (2 : ℝ) ^ d by positivity]
  let w : Fin d → ℝ := fun j ↦ M_base ^ (d - 1 - j.1)
  set W_tot : ℝ := ∑ j : Fin d, w j
  have hW_pos : 0 < W_tot := Finset.sum_pos (fun j _ ↦ by dsimp [w]; positivity)
    ⟨⟨0, hd⟩, mem_univ _⟩
  let c : Fin d → ℝ := fun j ↦ w j / (2 * W_tot)
  have hc_pos : ∀ j : Fin d, 0 < c j := fun j ↦ by dsimp [c, w]; positivity
  have hc_sum : ∑ j : Fin d, c j = 1 / 2 := by
    dsimp [c]; rw [← Finset.sum_div, show ∑ j : Fin d, w j = W_tot from rfl]
    field_simp [hW_pos.ne']
  have hc_dom : ∀ j₀ : Fin d,
      ∑ j ∈ univ.filter (fun j : Fin d ↦ j₀ < j), c j < c j₀ / (4 * (2 : ℝ) ^ d) := fun j₀ ↦ by
    have hgeom : ∀ m : ℕ,
        (4 * (2 : ℝ) ^ d) * ∑ r ∈ range m, M_base ^ r = M_base ^ m - 1 := fun m ↦ by
      have hsub : M_base - 1 = 4 * (2 : ℝ) ^ d := by dsimp [M_base]; ring
      rw [← hsub, mul_comm, geom_sum_mul]
    have hsum_w : ∑ j ∈ univ.filter (fun j : Fin d ↦ j₀ < j), w j =
        ∑ r ∈ range (d - 1 - j₀.1), M_base ^ r := by
      refine Finset.sum_nbij (fun j ↦ d - 1 - j.1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_filter] at hj; rw [mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, mem_filter] at hj₁ hj₂
        dsimp only at heq; exact Fin.ext (by omega)
      · intro r hr
        simp only [Finset.mem_coe, mem_range] at hr
        refine ⟨⟨d - 1 - r, by omega⟩, Finset.mem_coe.mpr ?_, by dsimp; omega⟩
        rw [mem_filter]; exact ⟨mem_univ _, by change j₀.1 < d - 1 - r; omega⟩
      · intro j _; rfl
    dsimp [c]
    rw [← Finset.sum_div, hsum_w, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 := hgeom (d - 1 - j₀.1)
    dsimp [w]
    nlinarith
  set c_min : ℝ := 1 / (2 * W_tot)
  have hcmin_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hcmin_le : ∀ j : Fin d, c_min ≤ c j := fun j ↦ by
    dsimp [c_min, c, w]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hMb_gt1.le) (by positivity)
  set σ : ℝ := c_min / (4 * (2 : ℝ) ^ d)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hlog_ex : ∃ C_log : ℝ, 0 < C_log ∧ ∀ q : ℕ, 1 ≤ q →
      (1 + Real.log (q : ℝ)) ^ K_max ≤ C_log * (q : ℝ) ^ σ := by
    set α : ℝ := σ / K_max
    have hα_pos : 0 < α := div_pos hσ_pos hKmax_pos
    refine ⟨(1 + 1 / α) ^ K_max, by positivity, fun q hq ↦ ?_⟩
    have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hlog_le : Real.log (q : ℝ) ≤ (q : ℝ) ^ α / α := by
      have h1 := Real.add_one_le_exp (α * Real.log (q : ℝ))
      rw [mul_comm, ← Real.rpow_def_of_pos hqp] at h1
      rw [le_div_iff₀ hα_pos]; linarith
    have h1log : 1 + Real.log (q : ℝ) ≤ (1 + 1 / α) * (q : ℝ) ^ α := by
      have hqa : (1 : ℝ) ≤ (q : ℝ) ^ α := Real.one_le_rpow hq1 hα_pos.le
      calc 1 + Real.log (q : ℝ) ≤ 1 + (q : ℝ) ^ α / α := by linarith
        _ ≤ (q : ℝ) ^ α + (q : ℝ) ^ α / α := by linarith
        _ = (1 + 1 / α) * (q : ℝ) ^ α := by ring
    calc (1 + Real.log (q : ℝ)) ^ K_max
        ≤ ((1 + 1 / α) * (q : ℝ) ^ α) ^ K_max :=
          Real.rpow_le_rpow (by linarith [Real.log_natCast_nonneg q]) h1log hKmax_pos.le
      _ = (1 + 1 / α) ^ K_max * ((q : ℝ) ^ α) ^ K_max :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (1 + 1 / α) ^ K_max * (q : ℝ) ^ σ := by
          rw [← Real.rpow_mul hqp.le]; congr 2; dsimp [α]; field_simp
  obtain ⟨C_log, hClog_pos, hlog_dom⟩ := hlog_ex
  set C_big : ℝ := max (3 * C_max * C_log) 1
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_big, σ, hCbig_pos, hσ_pos, fun q a hq hprim ↦ ?_⟩
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htriv : ‖completePolySum d q a‖ ≤ 1 := by
    rw [completePolySum_def, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ r ∈ range q,
        CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ))‖ ≤ (q : ℝ) := by
      calc _ ≤ ∑ r ∈ range q, ‖CircleMethod.stdExp
                (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ))‖ := norm_sum_le _ _
        _ = (q : ℝ) := by simp [CircleMethod.norm_stdExp]
    calc (q : ℝ)⁻¹ * ‖∑ r ∈ range q,
            CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (r : ℝ))‖
        ≤ (q : ℝ)⁻¹ * (q : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ hqp.ne'
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hC1 : (1 : ℝ) ≤ C_big := le_max_right _ _
    have h1 := htriv.trans hC1
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using h1
  -- Reduce each a j / q to lowest terms a'_j / q_j
  let g_fn : Fin d → ℕ := fun j ↦ Nat.gcd (a j).natAbs q
  let q_fn : Fin d → ℕ := fun j ↦ q / g_fn j
  let a_fn : Fin d → ℤ := fun j ↦ a j / (g_fn j : ℤ)
  have hgj_dvd : ∀ j : Fin d, g_fn j ∣ q := fun j ↦ Nat.gcd_dvd_right _ _
  have hqj_pos : ∀ j : Fin d, 1 ≤ q_fn j := fun j ↦
    Nat.div_pos (Nat.le_of_dvd (by omega) (hgj_dvd j)) (Nat.gcd_pos_of_pos_right _ (by omega))
  have hqj_dvd : ∀ j : Fin d, q_fn j ∣ q := fun j ↦ Nat.div_dvd_of_dvd (hgj_dvd j)
  have hrat_eq : ∀ j : Fin d, (a j : ℝ) / (q : ℝ) = (a_fn j : ℝ) / (q_fn j : ℝ) := fun j ↦ by
    have hg_pos : (0 : ℝ) < g_fn j := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right _ (by omega))
    have hq_eq : (q : ℝ) = (g_fn j : ℝ) * (q_fn j : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hgj_dvd j)).symm
    have ha_dvd : (g_fn j : ℤ) ∣ a j :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left (a j).natAbs q)
    have ha_eq : (a j : ℝ) = (g_fn j : ℝ) * (a_fn j : ℝ) := by
      have : a j = (g_fn j : ℤ) * a_fn j := (Int.mul_ediv_cancel' ha_dvd).symm
      exact_mod_cast this
    rw [ha_eq, hq_eq]
    have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
    field_simp [hg_pos.ne', hqjp]
  have hcop_fn : ∀ j : Fin d, Nat.Coprime (a_fn j).natAbs (q_fn j) := fun j ↦ by
    have ha_dvd : (g_fn j : ℤ) ∣ a j := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have ha_nat : (a_fn j).natAbs = (a j).natAbs / g_fn j := by
      have h1 : (g_fn j : ℤ) * a_fn j = a j := Int.mul_ediv_cancel' ha_dvd
      have h2 : g_fn j * (a_fn j).natAbs = (a j).natAbs := by
        have := congrArg Int.natAbs h1
        simpa [Int.natAbs_mul] using this
      exact Nat.eq_div_of_mul_eq_right (Nat.gcd_pos_of_pos_right _ (by omega)).ne' h2
    rw [ha_nat]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega))
  -- At least one index j satisfies q^(c j) < q_j
  have hex_big : ∃ j : Fin d, (q : ℝ) ^ (c j) < (q_fn j : ℝ) := by
    by_contra! hall
    set L_lcm : ℕ := univ.lcm q_fn
    have hL_dvd : L_lcm ∣ q := Finset.lcm_dvd fun j _ ↦ hqj_dvd j
    have hL_pos : 1 ≤ L_lcm := Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨j, _, hj0⟩ := (Finset.lcm_eq_zero_iff (s := univ) (f := q_fn)).mp h0
      have := hqj_pos j; omega
    have hqL_dvd_a : ∀ j : Fin d, ((q / L_lcm : ℕ) : ℤ) ∣ a j := fun j ↦ by
      have h1 : q / L_lcm ∣ g_fn j := by
        have hmul : (q / L_lcm) * L_lcm = g_fn j * q_fn j := by
          rw [Nat.div_mul_cancel hL_dvd, Nat.mul_div_cancel' (hgj_dvd j)]
        obtain ⟨t, ht⟩ := Finset.dvd_lcm (mem_univ j) (f := q_fn)
        have h2 : q / L_lcm * (q_fn j * t) = g_fn j * q_fn j := by rw [← ht]; exact hmul
        have h3 : q / L_lcm * t = g_fn j :=
          Nat.eq_of_mul_eq_mul_right (hqj_pos j) (by linarith)
        exact ⟨t, h3.symm⟩
      exact Int.natCast_dvd.mpr (h1.trans (Nat.gcd_dvd_left _ _))
    have hqL_eq1 : q / L_lcm = 1 := hprim (q / L_lcm) (Nat.div_dvd_of_dvd hL_dvd) hqL_dvd_a
    have hL_eq : L_lcm = q := by
      have := Nat.div_mul_cancel hL_dvd; rw [hqL_eq1, one_mul] at this; exact this
    have hL_le : (L_lcm : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      calc (L_lcm : ℝ) ≤ ((∏ j : Fin d, q_fn j : ℕ) : ℝ) :=
            Nat.cast_le.mpr (finset_lcm_le_prod univ q_fn fun j _ ↦ hqj_pos j)
        _ = ∏ j : Fin d, (q_fn j : ℝ) := by push_cast; rfl
        _ ≤ ∏ j : Fin d, (q : ℝ) ^ (c j) := by gcongr with j; exact hall j
        _ = (q : ℝ) ^ (∑ j : Fin d, c j) := (Real.rpow_sum_of_pos hqp c univ).symm
        _ = (q : ℝ) ^ (1 / 2 : ℝ) := by rw [hc_sum]
    have hq_lt : (q : ℝ) ^ (1 / 2 : ℝ) < (q : ℝ) := by
      have h1 : (1 : ℝ) < q := by exact_mod_cast hq2
      simpa using Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num : (1 / 2 : ℝ) < 1)
    rw [hL_eq] at hL_le; linarith
  -- Take the largest index j₀ with q^(c j₀) < q_{j₀}
  set S_big : Finset (Fin d) := univ.filter (fun j : Fin d ↦ (q : ℝ) ^ (c j) < (q_fn j : ℝ))
  have hSbig_ne : S_big.Nonempty := by
    obtain ⟨j, hj⟩ := hex_big; exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  set j₀ : Fin d := S_big.max' hSbig_ne
  have hj₀_big : (q : ℝ) ^ (c j₀) < (q_fn j₀ : ℝ) :=
    (mem_filter.mp (Finset.max'_mem S_big hSbig_ne)).2
  set S_hi : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j₀ < j)
  have hhi_le : ∀ j ∈ S_hi, (q_fn j : ℝ) ≤ (q : ℝ) ^ (c j) := fun j hj ↦ by
    by_contra! hgt
    have hmem : j ∈ S_big := mem_filter.mpr ⟨mem_univ j, hgt⟩
    have hle := Finset.le_max' S_big j hmem
    rw [mem_filter] at hj; exact not_lt_of_ge hle hj.2
  set q_hi : ℕ := S_hi.lcm q_fn
  have hqhi_pos : 1 ≤ q_hi := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨j, _, hj0⟩ := (Finset.lcm_eq_zero_iff (s := S_hi) (f := q_fn)).mp h0
    have := hqj_pos j; omega
  have hqhi_dvd : q_hi ∣ q := Finset.lcm_dvd fun j _ ↦ hqj_dvd j
  have hqhi_le : (q_hi : ℝ) ≤ (q : ℝ) ^ (∑ j ∈ S_hi, c j) := by
    calc (q_hi : ℝ) ≤ ((∏ j ∈ S_hi, q_fn j : ℕ) : ℝ) :=
          Nat.cast_le.mpr (finset_lcm_le_prod S_hi q_fn fun j _ ↦ hqj_pos j)
      _ = ∏ j ∈ S_hi, (q_fn j : ℝ) := by push_cast; rfl
      _ ≤ ∏ j ∈ S_hi, (q : ℝ) ^ (c j) := by gcongr with j hj; exact hhi_le j hj
      _ = (q : ℝ) ^ (∑ j ∈ S_hi, c j) := (Real.rpow_sum_of_pos hqp c S_hi).symm
  -- Discrete Fourier expand the high-degree part modulo q_hi
  let g_hi : ℕ → ℂ := fun n ↦
    CircleMethod.stdExp (∑ j ∈ S_hi, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)))
  have hg_per : ∀ n : ℕ, g_hi n = g_hi (n % q_hi) := fun n ↦ by
    dsimp [g_hi]
    rw [stdExp_eq_iff_sub_int]
    have hdiff_each : ∀ j ∈ S_hi, ∃ m : ℤ,
        (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) -
          ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)) = (m : ℝ) := fun j hj ↦ by
      rw [hrat_eq j]
      have hqj_dvd_qhi : q_fn j ∣ q_hi := Finset.dvd_lcm hj
      have hsub_dvd : (q_fn j : ℤ) ∣ ((n : ℤ) - ((n % q_hi : ℕ) : ℤ)) := by
        have h1 : (q_hi : ℤ) ∣ ((n : ℤ) - ((n % q_hi : ℕ) : ℤ)) := by
          refine ⟨(n / q_hi : ℕ), ?_⟩
          have := Nat.div_add_mod n q_hi; omega
        exact (Int.natCast_dvd_natCast.mpr hqj_dvd_qhi).trans h1
      have hpow_dvd : (q_fn j : ℤ) ∣ ((n : ℤ) ^ (j.1 + 1) - ((n % q_hi : ℕ) : ℤ) ^ (j.1 + 1)) :=
        hsub_dvd.trans (sub_dvd_pow_sub_pow _ _ _)
      obtain ⟨t, ht⟩ := hpow_dvd
      refine ⟨t * a_fn j, ?_⟩
      have hqjp : (q_fn j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hqj_pos j; omega)
      have htR : (n : ℝ) ^ (j.1 + 1) - ((n % q_hi : ℕ) : ℝ) ^ (j.1 + 1) =
          (q_fn j : ℝ) * (t : ℝ) := by exact_mod_cast ht
      push_cast
      rw [← sub_mul, htR]; field_simp [hqjp]
    choose m_fn hm_fn using hdiff_each
    refine ⟨∑ j ∈ S_hi.attach, m_fn j.1 j.2, ?_⟩
    rw [← Finset.sum_sub_distrib, Int.cast_sum]
    rw [← Finset.sum_attach S_hi]
    exact Finset.sum_congr rfl fun j _ ↦ hm_fn j.1 j.2
  obtain ⟨c_hat, hchat_le, hg_exp⟩ := discrete_fourier_periodic_decomp
    hqhi_pos g_hi hg_per (fun _ _ ↦ (CircleMethod.norm_stdExp _).le)
  -- Split polyPhase into ≤ j₀ and > j₀
  set S_lo : Finset (Fin d) := univ.filter (fun j : Fin d ↦ j ≤ j₀)
  have hpart_phase : ∀ n : ℕ,
      CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) (n : ℝ)) =
        g_hi n * CircleMethod.stdExp (∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ))) := by
    intro n; dsimp [g_hi]; rw [← CircleMethod.stdExp_add]
    have hunion : S_hi ∪ S_lo = univ := by
      ext j; simp only [S_hi, S_lo, mem_union, mem_filter, mem_univ, true_and]
      exact iff_true_intro (lt_or_ge j₀ j)
    have hdisj : Disjoint S_hi S_lo := by
      rw [Finset.disjoint_left]; intro j h1 h2; rw [mem_filter] at h1 h2
      exact not_lt_of_ge h2.2 h1.2
    congr 1; rw [← hunion, Finset.sum_union hdisj]
  have hcomplete_exp : completePolySum d q a =
      ((q : ℂ)⁻¹) * ∑ h ∈ range q_hi, c_hat h *
        ∑ n ∈ Icc 1 q, CircleMethod.stdExp
          ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
            ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ))) := by
    rw [completePolySum_def, sum_range_polyPhase_eq_Icc hq]
    congr 1; simp_rw [hpart_phase, hg_exp, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_assoc, ← CircleMethod.stdExp_add]
  rw [hcomplete_exp]
  by_cases hj₀_zero : j₀.1 = 0
  · have hSlo_eq : S_lo = {j₀} := by
      ext j; simp only [S_lo, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ Fin.ext (by change j.1 ≤ j₀.1 at h; omega), fun h ↦ h ▸ le_rfl⟩
    have hzero : ∀ h ∈ range q_hi,
        ∑ n ∈ Icc 1 q, CircleMethod.stdExp
          ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
            ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ))) = 0 := fun h _ ↦ by
      simp_rw [hSlo_eq, Finset.sum_singleton, hj₀_zero]
      set q_quot : ℕ := q / q_hi
      set K_int : ℤ := (h : ℤ) * (q_quot : ℤ) + a j₀
      have hterm : ∀ n : ℕ,
          (h : ℝ) * (n : ℝ) / (q_hi : ℝ) + (n : ℝ) ^ 1 * ((a j₀ : ℝ) / (q : ℝ)) =
            (n : ℝ) * (K_int : ℝ) / (q : ℝ) := fun n ↦ by
        have hqhip : (q_hi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqdivp : (q_quot : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (by omega) hqhi_dvd) hqhi_pos).ne'
        have hq_fac : (q : ℝ) = (q_hi : ℝ) * (q_quot : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hqhi_dvd).symm
        have hKR : (K_int : ℝ) = (h : ℝ) * (q_quot : ℝ) + (a j₀ : ℝ) := by
          dsimp [K_int]; push_cast; rfl
        rw [hKR, pow_one, hq_fac]; field_simp [hqhip, hqdivp]
      simp_rw [hterm]
      have hshift : ∑ n ∈ Icc 1 q, CircleMethod.stdExp ((n : ℝ) * (K_int : ℝ) / (q : ℝ)) =
          ∑ n ∈ range q, CircleMethod.stdExp ((n : ℝ) * (K_int : ℝ) / (q : ℝ)) := by
        have h1 : Icc 1 q = insert q (Icc 1 (q - 1)) := by
          ext n; simp only [mem_Icc, mem_insert]; omega
        have h2 : range q = insert 0 (Icc 1 (q - 1)) := by
          ext n; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [h1, h2, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
        have heq : CircleMethod.stdExp ((q : ℝ) * (K_int : ℝ) / (q : ℝ)) =
            CircleMethod.stdExp (((0 : ℕ) : ℝ) * (K_int : ℝ) / (q : ℝ)) := by
          rw [mul_div_cancel_left₀ _ hqp.ne', CircleMethod.stdExp_intCast]; simp
        rw [heq]
      rw [hshift, sum_range_stdExp_div_eq hq]
      have hndvd : ¬ ((q : ℤ) ∣ K_int) := by
        intro hdvd
        have hq_div_a : (q_quot : ℤ) ∣ a j₀ := by
          have h1 : (q_quot : ℤ) ∣ (q : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.div_dvd_of_dvd hqhi_dvd)
          simpa [K_int] using dvd_sub (h1.trans hdvd) (dvd_mul_left _ (h : ℤ))
        have hq_div_g : q_quot ∣ g_fn j₀ :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hq_div_a) (Nat.div_dvd_of_dvd hqhi_dvd)
        have hqj0_le : q_fn j₀ ≤ q_hi := by
          obtain ⟨t, ht⟩ := hq_div_g
          have h1 : q_quot * (t * q_fn j₀) = q_quot * q_hi := by
            rw [← mul_assoc, ← ht, Nat.mul_div_cancel' (hgj_dvd j₀), Nat.div_mul_cancel hqhi_dvd]
          have h2 : t * q_fn j₀ = q_hi :=
            Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (by omega) hqhi_dvd) hqhi_pos) h1
          exact Nat.le_of_dvd hqhi_pos ⟨t, by linarith⟩
        have hdom_hi : ∑ j ∈ S_hi, c j < c j₀ :=
          (hc_dom j₀).trans (div_lt_self (hc_pos j₀) (by
            linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ d from one_le_pow₀ one_le_two]))
        have hlt : (q_hi : ℝ) < (q_fn j₀ : ℝ) := hqhi_le.trans_lt
          ((Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hq2) hdom_hi).trans hj₀_big)
        linarith [show (q_fn j₀ : ℝ) ≤ (q_hi : ℝ) from Nat.cast_le.mpr hqj0_le]
      simp [hndvd]
    have hsum0 : ∑ h ∈ range q_hi, c_hat h *
        ∑ n ∈ Icc 1 q, CircleMethod.stdExp
          ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
            ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ))) = 0 :=
      Finset.sum_eq_zero fun h hh ↦ by rw [hzero h hh, mul_zero]
    rw [hsum0, mul_zero, norm_zero]; positivity
  set d₀ : ℕ := j₀.1 + 1
  have hd₀_mem : d₀ ∈ Icc 2 d := mem_Icc.mpr ⟨by omega, j₀.2⟩
  have hCw_le : Cw d₀ hd₀_mem ≤ C_max := by
    have h1 := Finset.single_le_sum (fun k _ ↦ (hCw_pos k.1 k.2).le)
      (mem_attach (Icc 2 d) ⟨d₀, hd₀_mem⟩)
    dsimp [C_max]; linarith
  have hKw_le : Kw d₀ hd₀_mem ≤ K_max := by
    have h1 := Finset.single_le_sum (fun k _ ↦ (hKw_pos k.1 k.2).le)
      (mem_attach (Icc 2 d) ⟨d₀, hd₀_mem⟩)
    dsimp [K_max]; linarith
  have hc_le1 : c j₀ ≤ 1 := by
    linarith [Finset.single_le_sum (fun j _ ↦ (hc_pos j).le) (mem_univ j₀)]
  have hinner_bd : ∀ h ∈ range q_hi,
      ‖∑ n ∈ Icc 1 q, CircleMethod.stdExp
        ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
          ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)))‖ ≤
      3 * C_max * (q : ℝ) * (1 + Real.log (q : ℝ)) ^ K_max *
        (q : ℝ) ^ (-c j₀ / (2 : ℝ) ^ d₀) := fun h _ ↦
    completePolySum_weyl_inner hq (hqj_pos j₀) (Nat.le_of_dvd (by omega) (hqj_dvd j₀))
      (by omega) (hcop_fn j₀) (hrat_eq j₀) hc_le1 hj₀_big
      (hCw_pos d₀ hd₀_mem) hCw_le hKw_le (hWeyl d₀ hd₀_mem)
  have hexp_net : (∑ j ∈ S_hi, c j) + (-c j₀ / (2 : ℝ) ^ d₀) + σ ≤ -σ := by
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos two_pos d
    have h2d0_pos : (0 : ℝ) < (2 : ℝ) ^ d₀ := pow_pos two_pos d₀
    have h1 := hc_dom j₀
    have h2 : (2 : ℝ) ^ d₀ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ one_le_two (mem_Icc.mp hd₀_mem).2
    have h3 : c j₀ / (2 : ℝ) ^ d ≤ c j₀ / (2 : ℝ) ^ d₀ :=
      div_le_div_of_nonneg_left (hc_pos j₀).le h2d0_pos h2
    have h7 : c_min / (2 * (2 : ℝ) ^ d) ≤ c j₀ / (2 * (2 : ℝ) ^ d) :=
      div_le_div_of_nonneg_right (hcmin_le j₀) (by linarith)
    have h5 : 2 * σ = c_min / (2 * (2 : ℝ) ^ d) := by dsimp [σ]; ring
    have h9 : (0 : ℝ) ≤ c j₀ / (2 : ℝ) ^ d := div_nonneg (hc_pos j₀).le h2d_pos.le
    have ha : c j₀ / (4 * (2 : ℝ) ^ d) = (1 / 4 : ℝ) * (c j₀ / (2 : ℝ) ^ d) := by ring
    have hb : c j₀ / (2 * (2 : ℝ) ^ d) = (1 / 2 : ℝ) * (c j₀ / (2 : ℝ) ^ d) := by ring
    rw [neg_div]; linarith
  have hlog_q : (1 + Real.log (q : ℝ)) ^ K_max ≤ C_log * (q : ℝ) ^ σ := hlog_dom q hq
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  set B_in : ℝ := 3 * C_max * (q : ℝ) * (1 + Real.log (q : ℝ)) ^ K_max *
    (q : ℝ) ^ (-c j₀ / (2 : ℝ) ^ d₀)
  have hsum_h : ‖∑ h ∈ range q_hi, c_hat h *
        ∑ n ∈ Icc 1 q, CircleMethod.stdExp
          ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
            ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)))‖ ≤
      (q_hi : ℝ) * B_in := by
    calc _ ≤ ∑ h ∈ range q_hi, ‖c_hat h‖ *
              ‖∑ n ∈ Icc 1 q, CircleMethod.stdExp
                ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
                  ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_); rw [norm_mul]
      _ ≤ ∑ _h ∈ range q_hi, (1 * B_in) :=
            Finset.sum_le_sum fun h hh ↦
              mul_le_mul (hchat_le h hh) (hinner_bd h hh) (norm_nonneg _) zero_le_one
      _ = (q_hi : ℝ) * B_in := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]
  calc (q : ℝ)⁻¹ * ‖∑ h ∈ range q_hi, c_hat h *
          ∑ n ∈ Icc 1 q, CircleMethod.stdExp
            ((h : ℝ) * (n : ℝ) / (q_hi : ℝ) +
              ∑ j ∈ S_lo, (n : ℝ) ^ (j.1 + 1) * ((a j : ℝ) / (q : ℝ)))‖
      ≤ (q : ℝ)⁻¹ * ((q_hi : ℝ) * B_in) :=
        mul_le_mul_of_nonneg_left hsum_h (by positivity)
    _ = 3 * C_max * ((q_hi : ℝ) * (q : ℝ) ^ (-c j₀ / (2 : ℝ) ^ d₀) *
          (1 + Real.log (q : ℝ)) ^ K_max) := by dsimp [B_in]; field_simp [hqp.ne']
    _ ≤ 3 * C_max * ((q : ℝ) ^ (∑ j ∈ S_hi, c j) * (q : ℝ) ^ (-c j₀ / (2 : ℝ) ^ d₀) *
          (C_log * (q : ℝ) ^ σ)) := by
        have hnn_log : 0 ≤ (1 + Real.log (q : ℝ)) ^ K_max :=
          Real.rpow_nonneg (by linarith [Real.log_natCast_nonneg q]) _
        gcongr
    _ = 3 * C_max * C_log * ((q : ℝ) ^ (∑ j ∈ S_hi, c j) *
          (q : ℝ) ^ (-c j₀ / (2 : ℝ) ^ d₀) * (q : ℝ) ^ σ) := by ring
    _ = 3 * C_max * C_log * (q : ℝ) ^ ((∑ j ∈ S_hi, c j) + (-c j₀ / (2 : ℝ) ^ d₀) + σ) := by
        rw [← Real.rpow_add hqp, ← Real.rpow_add hqp]
    _ ≤ 3 * C_max * C_log * (q : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) hexp_net) (by positivity)
    _ ≤ C_big * (q : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Periodicity of `completePolySum d (D * q') (fun j ↦ D * a' j)` reduces to
`completePolySum d q' a'`. -/
private lemma completePolySum_mul_cancel {d D q' : ℕ} (hD : 1 ≤ D) (hq' : 1 ≤ q')
    (a' : Fin d → ℤ) :
    completePolySum d (D * q') (fun j ↦ (D : ℤ) * a' j) = completePolySum d q' a' := by
  rw [completePolySum_def, completePolySum_def]
  have hphase_eq : ∀ r : ℕ,
      polyPhase d (fun j ↦ (((D : ℤ) * a' j : ℤ) : ℝ) / ((D * q' : ℕ) : ℝ)) (r : ℝ) =
        polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ)) (r : ℝ) := fun r ↦ by
    rw [polyPhase_def, polyPhase_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hDp : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq'p : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hDp, hq'p]
  simp_rw [hphase_eq]
  have hper : ∀ r : ℕ,
      CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ)) (r : ℝ)) =
        CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ)) ((r % q' : ℕ) : ℝ)) := by
    intro r
    rw [stdExp_eq_iff_sub_int, polyPhase_def, polyPhase_def]
    have hdiff : ∀ j : Fin d, ∃ m : ℤ,
        (r : ℝ) ^ (j.1 + 1) * ((a' j : ℝ) / (q' : ℝ)) -
          ((r % q' : ℕ) : ℝ) ^ (j.1 + 1) * ((a' j : ℝ) / (q' : ℝ)) = (m : ℝ) := fun j ↦ by
      have h1 : (q' : ℤ) ∣ ((r : ℤ) - ((r % q' : ℕ) : ℤ)) := by
        refine ⟨(r / q' : ℕ), ?_⟩; have := Nat.div_add_mod r q'; omega
      obtain ⟨t, ht⟩ := h1.trans (sub_dvd_pow_sub_pow _ _ (j.1 + 1))
      refine ⟨t * a' j, ?_⟩
      have hq'p : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htR : (r : ℝ) ^ (j.1 + 1) - ((r % q' : ℕ) : ℝ) ^ (j.1 + 1) = (q' : ℝ) * (t : ℝ) := by
        exact_mod_cast ht
      push_cast; rw [← sub_mul, htR]; field_simp [hq'p]
    choose m hm using hdiff
    refine ⟨∑ j : Fin d, m j, ?_⟩
    rw [← Finset.sum_sub_distrib, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hm j
  have hsum_split : ∑ r ∈ range (D * q'),
      CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ)) (r : ℝ)) =
      (D : ℂ) * ∑ t ∈ range q',
        CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ)) (t : ℝ)) := by
    have hbij : ∑ r ∈ range (D * q'),
        CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ)) (r : ℝ)) =
        ∑ p ∈ range D ×ˢ range q',
          CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ))
            (((p.1 * q' + p.2 : ℕ) : ℝ))) := by
      refine Finset.sum_nbij (fun r ↦ (r / q', r % q')) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_range] at hr
        exact mem_product.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (by linarith)),
          mem_range.mpr (Nat.mod_lt r hq')⟩
      · intro r₁ _ r₂ _ heq
        have h1 : r₁ / q' = r₂ / q' := congrArg Prod.fst heq
        have h2 : r₁ % q' = r₂ % q' := congrArg Prod.snd heq
        rw [← Nat.div_add_mod r₁ q', ← Nat.div_add_mod r₂ q', h1, h2]
      · intro p hp
        simp only [Finset.mem_coe, mem_product, mem_range] at hp
        refine ⟨p.1 * q' + p.2, Finset.mem_coe.mpr (mem_range.mpr (by nlinarith)), ?_⟩
        ext
        · dsimp; rw [Nat.add_div_of_dvd_right (dvd_mul_left q' p.1), Nat.mul_div_cancel _ hq',
            Nat.div_eq_of_lt hp.2, add_zero]
        · dsimp; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp.2]
      · intro r _; congr 2; exact_mod_cast (by have := Nat.div_add_mod r q'; linarith)
    rw [hbij, Finset.sum_product]
    have hconst : ∀ b ∈ range D,
        ∑ t ∈ range q', CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ))
          (((b * q' + t : ℕ) : ℝ))) =
        ∑ t ∈ range q', CircleMethod.stdExp (polyPhase d (fun j ↦ (a' j : ℝ) / (q' : ℝ)) (t : ℝ)) :=
      fun b _ ↦ Finset.sum_congr rfl fun t ht ↦ by
        rw [hper (b * q' + t), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.mp ht)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_split]
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq'C : (q' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hDC, hq'C]

/-- Möbius inversion identity for summing any function over units in `range q`. -/
private lemma sum_filter_coprime_eq_moebius {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℂ) :
    ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q), f r =
      ∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ t ∈ range (q / g), f (g * t) := by
  have hind : ∀ r : ℕ, (if Nat.Coprime r q then (1 : ℂ) else 0) =
      ∑ g ∈ q.divisors.filter (fun g ↦ g ∣ r), (ArithmeticFunction.moebius g : ℂ) := fun r ↦ by
    have hdiv_eq : q.divisors.filter (fun g ↦ g ∣ r) = (Nat.gcd r q).divisors := by
      ext g; simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hgq, _⟩, hgr⟩; exact ⟨⟨hgr, hgq⟩, (Nat.gcd_pos_of_pos_right r hq).ne'⟩
      · rintro ⟨⟨hgr, hgq⟩, _⟩; exact ⟨⟨hgq, by omega⟩, hgr⟩
    rw [hdiv_eq]
    have hsumZ : ∑ g ∈ (Nat.gcd r q).divisors, ArithmeticFunction.moebius g =
        if Nat.gcd r q = 1 then 1 else 0 := by
      have hzeta := congrArg (fun h : ArithmeticFunction ℤ ↦ h (Nat.gcd r q))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hzeta
      simp only [ArithmeticFunction.natCoe_apply] at hzeta
      have h1 : ∑ x ∈ (Nat.gcd r q).divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) x.2 : ℤ) =
          ∑ g ∈ (Nat.gcd r q).divisors, ArithmeticFunction.moebius g := by
        rw [← Nat.sum_divisorsAntidiagonal (f := fun x _ ↦ ArithmeticFunction.moebius x)]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx2 : x.2 ≠ 0 := fun h0 ↦ by
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
          rw [h0, mul_zero] at hmul
          exact (Nat.gcd_pos_of_pos_right r hq).ne' hmul.symm
        simp [ArithmeticFunction.zeta_apply, hx2]
      linarith
    have hcast : ∑ g ∈ (Nat.gcd r q).divisors, (ArithmeticFunction.moebius g : ℂ) =
        ((∑ g ∈ (Nat.gcd r q).divisors, ArithmeticFunction.moebius g : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hsumZ]
    change (if Nat.gcd r q = 1 then (1 : ℂ) else 0) = _
    split_ifs <;> simp
  calc ∑ r ∈ (range q).filter (fun r ↦ Nat.Coprime r q), f r
      = ∑ r ∈ range q, (if Nat.Coprime r q then (1 : ℂ) else 0) * f r := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
    _ = ∑ r ∈ range q, ∑ g ∈ q.divisors.filter (fun g ↦ g ∣ r),
          (ArithmeticFunction.moebius g : ℂ) * f r := by
          refine Finset.sum_congr rfl fun r _ ↦ by rw [hind r, Finset.sum_mul]
    _ = ∑ r ∈ range q, ∑ g ∈ q.divisors,
          if g ∣ r then (ArithmeticFunction.moebius g : ℂ) * f r else 0 := by
          refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_filter]
    _ = ∑ g ∈ q.divisors, ∑ r ∈ (range q).filter (fun r ↦ g ∣ r),
          (ArithmeticFunction.moebius g : ℂ) * f r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ by rw [← Finset.sum_filter]
    _ = ∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℂ) *
          ∑ t ∈ range (q / g), f (g * t) := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          rw [← Finset.mul_sum]; congr 1
          have hg_dvd : g ∣ q := Nat.dvd_of_mem_divisors hg
          have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors hg
          refine Finset.sum_nbij (fun r ↦ r / g) ?_ ?_ ?_ ?_
          · intro r hr; rw [mem_filter, mem_range] at hr
            exact mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hg_dvd hr.1)
          · intro r₁ hr₁ r₂ hr₂ heq
            simp only [Finset.mem_coe, mem_filter] at hr₁ hr₂
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hr₁.2, ← Nat.mul_div_cancel' hr₂.2, heq]
          · intro t ht; simp only [Finset.mem_coe, mem_range] at ht
            refine ⟨g * t, Finset.mem_coe.mpr
                (mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right g t⟩),
              Nat.mul_div_cancel_left t hg_pos⟩
            calc g * t < g * (q / g) := Nat.mul_lt_mul_of_pos_left ht hg_pos
              _ = q := Nat.mul_div_cancel' hg_dvd
          · intro r hr; rw [mem_filter] at hr; rw [Nat.mul_div_cancel' hr.2]

/-- **Hua-type reduced polynomial Gauss sum decay over `(ℤ/qℤ)ˣ`**: for every `d ≥ 1`, there
exist `C, σ > 0` such that for all `q ≥ 1` and primitive `a : Fin d → ℤ`,
`‖primeCompletePolySum d q a‖ ≤ C * q^(-σ)`. -/
theorem exists_primeCompletePolySum_decay (d : ℕ) (hd : 1 ≤ d) :
    ∃ (C σ : ℝ), 0 < C ∧ 0 < σ ∧
      ∀ (q : ℕ) (a : Fin d → ℤ), 1 ≤ q →
        (∀ g : ℕ, g ∣ q → (∀ j : Fin d, (g : ℤ) ∣ a j) → g = 1) →
        ‖primeCompletePolySum d q a‖ ≤ C * (q : ℝ) ^ (-σ) := by
  classical
  obtain ⟨C₀, σ₀, hC₀_pos, hσ₀_pos, hcomp⟩ := exists_completePolySum_decay d hd
  set γ : ℝ := min (σ₀ / 2) (1 / (2 * ((d : ℝ) + 1)))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  set η : ℝ := γ / 4
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨C_τ, hCτ_pos, hτ⟩ := exists_card_divisors_le_rpow hη_pos
  set C : ℝ := C_τ ^ 2 * max C₀ 1
  set σ : ℝ := γ / 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  refine ⟨C, σ, hC_pos, hσ_pos, fun q a hq hprim ↦ ?_⟩
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [primeCompletePolySum_def, sum_filter_coprime_eq_moebius hq]
  have hterm : ∀ g ∈ q.divisors,
      ‖(ArithmeticFunction.moebius g : ℂ) * ∑ t ∈ range (q / g),
          CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((g * t : ℕ) : ℝ))‖ ≤
        max C₀ 1 * (q : ℝ) * (q : ℝ) ^ (-γ) := fun g hg ↦ by
    have hg_dvd : g ∣ q := Nat.dvd_of_mem_divisors hg
    have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hqg_pos : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg_pos
    have hmu : ‖(ArithmeticFunction.moebius g : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := g)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans ?_
    rw [one_mul]
    by_cases hg_big : (q : ℝ) ^ (1 / (2 * ((d : ℝ) + 1))) < (g : ℝ)
    · have htriv : ‖∑ t ∈ range (q / g),
          CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((g * t : ℕ) : ℝ))‖ ≤
          ((q / g : ℕ) : ℝ) := by
        calc _ ≤ ∑ t ∈ range (q / g), ‖CircleMethod.stdExp
                  (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((g * t : ℕ) : ℝ))‖ := norm_sum_le _ _
          _ = ((q / g : ℕ) : ℝ) := by simp [CircleMethod.norm_stdExp]
      have hqg_eq : ((q / g : ℕ) : ℝ) = (q : ℝ) / (g : ℝ) := by
        have h1 : (g : ℝ) * ((q / g : ℕ) : ℝ) = (q : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hg_dvd
        have hgp : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hgp]; linarith
      rw [hqg_eq] at htriv
      calc ‖∑ t ∈ range (q / g), _‖ ≤ (q : ℝ) / (g : ℝ) := htriv
        _ ≤ (q : ℝ) / (q : ℝ) ^ (1 / (2 * ((d : ℝ) + 1))) :=
            div_le_div_of_nonneg_left hqp.le (by positivity) hg_big.le
        _ = (q : ℝ) * (q : ℝ) ^ (-(1 / (2 * ((d : ℝ) + 1)))) := by
            rw [Real.rpow_neg hqp.le, div_eq_mul_inv]
        _ ≤ (q : ℝ) * (q : ℝ) ^ (-γ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (min_le_right _ _))) hqp.le
        _ ≤ max C₀ 1 * (q : ℝ) * (q : ℝ) ^ (-γ) := by
            have h1 : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
            have hnn : 0 ≤ (q : ℝ) * (q : ℝ) ^ (-γ) := by positivity
            nlinarith
    · push Not at hg_big
      set q_g : ℕ := q / g
      let a_g : Fin d → ℤ := fun j ↦ a j * (g : ℤ) ^ j.1
      have hrewrite : ∑ t ∈ range q_g,
          CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((g * t : ℕ) : ℝ)) =
          (q_g : ℂ) * completePolySum d q_g a_g := by
        rw [completePolySum_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          one_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1; rw [polyPhase_def, polyPhase_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [a_g]
        have hq_fac : (q : ℝ) = (g : ℝ) * (q_g : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hg_dvd).symm
        have hgp : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hqgp : (q_g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; rw [mul_pow, pow_succ', hq_fac]; field_simp [hgp, hqgp]
      rw [hrewrite, norm_mul, Complex.norm_natCast]
      -- Divide out D = gcd(q_g, a_g 0, ..., a_g (d-1))
      set D : ℕ := Nat.gcd q_g (univ.gcd fun j : Fin d ↦ (a_g j).natAbs)
      have hD_dvd_qg : D ∣ q_g := Nat.gcd_dvd_left _ _
      have hD_pos : 1 ≤ D := Nat.gcd_pos_of_pos_left _ hqg_pos
      have hD_dvd_ag : ∀ j : Fin d, (D : ℤ) ∣ a_g j := fun j ↦
        Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (mem_univ j)))
      set q' : ℕ := q_g / D
      have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hqg_pos hD_dvd_qg) hD_pos
      let a' : Fin d → ℤ := fun j ↦ a_g j / (D : ℤ)
      have hprim' : ∀ h : ℕ, h ∣ q' → (∀ j : Fin d, (h : ℤ) ∣ a' j) → h = 1 := fun h hhq' hha' ↦ by
        have hh_pos : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, zero_dvd_iff] at hhq'; omega
        have hDh_dvd_qg : D * h ∣ q_g := by
          obtain ⟨t, ht⟩ := hhq'
          refine ⟨t, ?_⟩
          calc q_g = D * q' := (Nat.mul_div_cancel' hD_dvd_qg).symm
            _ = D * (h * t) := by rw [ht]
            _ = D * h * t := by ring
        have hDh_dvd_ag : ∀ j : Fin d, D * h ∣ (a_g j).natAbs := fun j ↦ by
          have h1 : (D : ℤ) * (h : ℤ) ∣ a_g j := by
            obtain ⟨t, ht⟩ := hha' j
            refine ⟨t, ?_⟩
            calc a_g j = (D : ℤ) * a' j := (Int.mul_ediv_cancel' (hD_dvd_ag j)).symm
              _ = (D : ℤ) * ((h : ℤ) * t) := by rw [ht]
              _ = (D : ℤ) * (h : ℤ) * t := by ring
          exact_mod_cast Int.natCast_dvd.mp (by exact_mod_cast h1)
        have hDh_dvd_D : D * h ∣ D := Nat.dvd_gcd hDh_dvd_qg (Finset.dvd_gcd fun j _ ↦ hDh_dvd_ag j)
        have hle : D * h ≤ D := Nat.le_of_dvd hD_pos hDh_dvd_D
        nlinarith
      have hD_dvd_gd : D ∣ g ^ d := by
        rw [← Nat.factorization_le_iff_dvd (by omega) (pow_pos hg_pos d).ne']
        intro p
        by_cases hp_prime : p.Prime
        · by_contra! hgt
          have hp_dvd_D : p ∣ D :=
            (hp_prime.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
          have hp_dvd_q : p ∣ q := hp_dvd_D.trans (hD_dvd_qg.trans (Nat.div_dvd_of_dvd hg_dvd))
          have hp_dvd_a : ∀ j : Fin d, (p : ℤ) ∣ a j := fun j ↦ by
            by_cases haj0 : a j = 0
            · simp [haj0]
            · have h1 : D ∣ (a j).natAbs * g ^ j.1 := by
                have := Int.natCast_dvd.mp (hD_dvd_ag j)
                simpa [a_g, Int.natAbs_mul, Int.natAbs_pow] using this
              have h2 := (Nat.factorization_le_iff_dvd (by omega)
                (mul_ne_zero (Int.natAbs_ne_zero.mpr haj0) (pow_ne_zero _ (by omega)))).mpr h1 p
              rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr haj0) (pow_ne_zero _ (by omega)),
                Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h2
              rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hgt
              have hj_lt : j.1 * g.factorization p ≤ d * g.factorization p :=
                Nat.mul_le_mul_right _ j.2.le
              have hpos : 1 ≤ (a j).natAbs.factorization p := by omega
              exact Int.natCast_dvd.mpr
                ((hp_prime.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr haj0)).mpr hpos)
          exact hp_prime.ne_one (hprim p hp_dvd_q hp_dvd_a)
        · rw [Nat.factorization_eq_zero_of_not_prime D hp_prime]; exact Nat.zero_le _
      have hcomp_eq : completePolySum d q_g a_g = completePolySum d q' a' := by
        have hq_eq : q_g = D * q' := (Nat.mul_div_cancel' hD_dvd_qg).symm
        have ha_eq : a_g = fun j ↦ (D : ℤ) * a' j := funext fun j ↦
          (Int.mul_ediv_cancel' (hD_dvd_ag j)).symm
        conv_lhs => rw [hq_eq, ha_eq]
        exact completePolySum_mul_cancel hD_pos hq'_pos a'
      have hq'_ge : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q' : ℝ) := by
        have hD_le : (D : ℝ) ≤ (g : ℝ) ^ d := by
          exact_mod_cast Nat.le_of_dvd (pow_pos hg_pos d) hD_dvd_gd
        have hprod : (g : ℝ) * (D : ℝ) * (q' : ℝ) = (q : ℝ) := by
          have : g * (D * q') = q := by
            rw [Nat.mul_div_cancel' hD_dvd_qg, Nat.mul_div_cancel' hg_dvd]
          exact_mod_cast (by linarith : g * D * q' = q)
        have hg_pow : (g : ℝ) ^ (d + 1) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
          calc (g : ℝ) ^ (d + 1) ≤ ((q : ℝ) ^ (1 / (2 * ((d : ℝ) + 1)))) ^ (d + 1) :=
                pow_le_pow_left₀ (Nat.cast_nonneg g) hg_big (d + 1)
            _ = (q : ℝ) ^ ((1 / (2 * ((d : ℝ) + 1))) * ((d + 1 : ℕ) : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hqp.le]
            _ = (q : ℝ) ^ (1 / 2 : ℝ) := by congr 1; push_cast; field_simp
        have hgD_le : (g : ℝ) * (D : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
          calc (g : ℝ) * (D : ℝ) ≤ (g : ℝ) * (g : ℝ) ^ d :=
                mul_le_mul_of_nonneg_left hD_le (Nat.cast_nonneg g)
            _ = (g : ℝ) ^ (d + 1) := (pow_succ' _ _).symm
            _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) := hg_pow
        have hq_split : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) := by
          rw [← Real.rpow_add hqp]; norm_num
        nlinarith [show 0 < (q' : ℝ) by exact_mod_cast hq'_pos]
      have hqg_le_q : (q_g : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.div_le_self q g)
      have hbd := hcomp q' a' hq'_pos hprim'
      have hpow_le : (q' : ℝ) ^ (-σ₀) ≤ (q : ℝ) ^ (-(σ₀ / 2)) := by
        calc (q' : ℝ) ^ (-σ₀) ≤ ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (-σ₀) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hq'_ge (by linarith)
          _ = (q : ℝ) ^ ((1 / 2 : ℝ) * (-σ₀)) := (Real.rpow_mul hqp.le _ _).symm
          _ = (q : ℝ) ^ (-(σ₀ / 2)) := by congr 1; ring
      rw [hcomp_eq]
      calc (q_g : ℝ) * ‖completePolySum d q' a'‖
          ≤ (q : ℝ) * (C₀ * (q' : ℝ) ^ (-σ₀)) :=
            mul_le_mul hqg_le_q hbd (norm_nonneg _) hqp.le
        _ ≤ (q : ℝ) * (C₀ * (q : ℝ) ^ (-(σ₀ / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le) hqp.le
        _ = C₀ * (q : ℝ) * (q : ℝ) ^ (-(σ₀ / 2)) := by ring
        _ ≤ max C₀ 1 * (q : ℝ) * (q : ℝ) ^ (-γ) := by
            have h1 : C₀ ≤ max C₀ 1 := le_max_left _ _
            have h2 : (q : ℝ) ^ (-(σ₀ / 2)) ≤ (q : ℝ) ^ (-γ) :=
              Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (min_le_left _ _))
            gcongr
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_all : ‖∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℂ) *
        ∑ t ∈ range (q / g),
          CircleMethod.stdExp (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((g * t : ℕ) : ℝ))‖ ≤
      (#q.divisors : ℝ) * (max C₀ 1 * (q : ℝ) * (q : ℝ) ^ (-γ)) := by
    calc _ ≤ ∑ g ∈ q.divisors, ‖(ArithmeticFunction.moebius g : ℂ) *
              ∑ t ∈ range (q / g), CircleMethod.stdExp
                (polyPhase d (fun j ↦ (a j : ℝ) / (q : ℝ)) ((g * t : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _g ∈ q.divisors, (max C₀ 1 * (q : ℝ) * (q : ℝ) ^ (-γ)) := Finset.sum_le_sum hterm
      _ = (#q.divisors : ℝ) * (max C₀ 1 * (q : ℝ) * (q : ℝ) ^ (-γ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have htot_div := div_totient_le_card_divisors q hq
  have hτ_bd := hτ q hq
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  calc (q.totient : ℝ)⁻¹ * ‖∑ g ∈ q.divisors, _‖
      ≤ (q.totient : ℝ)⁻¹ * ((#q.divisors : ℝ) * (max C₀ 1 * (q : ℝ) * (q : ℝ) ^ (-γ))) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = ((q : ℝ) / (q.totient : ℝ)) * (#q.divisors : ℝ) * max C₀ 1 * (q : ℝ) ^ (-γ) := by
        field_simp [htot_pos.ne']
    _ ≤ (#q.divisors : ℝ) * (#q.divisors : ℝ) * max C₀ 1 * (q : ℝ) ^ (-γ) := by gcongr
    _ ≤ (C_τ * (q : ℝ) ^ η) * (C_τ * (q : ℝ) ^ η) * max C₀ 1 * (q : ℝ) ^ (-γ) := by gcongr
    _ = C * ((q : ℝ) ^ η * (q : ℝ) ^ η * (q : ℝ) ^ (-γ)) := by dsimp [C]; ring
    _ = C * (q : ℝ) ^ (η + η + -γ) := by rw [← Real.rpow_add hqp, ← Real.rpow_add hqp]
    _ = C * (q : ℝ) ^ (-σ) := by congr 2; dsimp [η, σ]; ring

end MeasureTheory.WeylPrimeArcs
