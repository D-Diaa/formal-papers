module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Fourier.Torus.Smooth

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Toroidal Pseudodifferential and Periodic FIOs: Definitions and Difference Calculus

This module defines the discrete Japanese bracket `PaperLib.UnitAddTorus.japaneseBracket` on the
frequency lattice `Fin n → ℤ`, forward, backward, and opposite-sign forward partial and multi-index
lattice difference operators (`fwdDiff1`, `bwdDiff1`, `negFwdDiff1`, `fwdDiff`, `bwdDiff`,
`negFwdDiff`), iterated spatial partial derivatives `torusPartialDeriv` on `UnitAddTorus (Fin n)`,
the toroidal Hörmander symbol class `IsToroidalSymbol m ρ δ a`
($S^m_{\rho,\delta}(\mathbb{T}^n \times \mathbb{Z}^n)$), periodic Fourier integral operators
`periodicFIO`, and their integral kernels `periodicFIOKernel`, under standard Lean axioms.

## Main declarations

* `PaperLib.UnitAddTorus.japaneseBracket`, `PaperLib.UnitAddTorus.one_le_japaneseBracket`,
  `PaperLib.UnitAddTorus.japaneseBracket_peetre`,
  `PaperLib.UnitAddTorus.summable_japaneseBracket_rpow`:
  discrete Japanese bracket $\langle \xi \rangle = (1 + \sum_i \xi_i^2)^{1/2}$ on `Fin n → ℤ`,
  norm bounds, Peetre's inequality, and lattice $p$-series summability for $s < -n$.
* `PaperLib.UnitAddTorus.latticeBasisVec`, `PaperLib.UnitAddTorus.fwdDiff1`,
  `PaperLib.UnitAddTorus.bwdDiff1`, `PaperLib.UnitAddTorus.negFwdDiff1`,
  `PaperLib.UnitAddTorus.fwdDiff`, `PaperLib.UnitAddTorus.bwdDiff`,
  `PaperLib.UnitAddTorus.negFwdDiff`: canonical basis vectors $\delta_j \in \mathbb{Z}^n$ and
  partial and multi-index lattice difference operators $\Delta_\xi^\alpha$,
  $\widetilde{\Delta}_\xi^\alpha$, and $\overline{\Delta}_\xi^{\mathrm{neg},\alpha}$, together
  with commutativity, linearity, and sign/shift relations.
* `PaperLib.UnitAddTorus.torusPartialDeriv`: iterated spatial partial derivatives $\partial_x^\beta$
  on `UnitAddTorus (Fin n)` via coordinate directional derivatives, preserving smoothness and
  commuting across coordinates.
* `PaperLib.UnitAddTorus.IsToroidalSymbol`: toroidal Hörmander symbol class
  $S^m_{\rho,\delta}(\mathbb{T}^n \times \mathbb{Z}^n)$.
* `PaperLib.UnitAddTorus.periodicFIO`, `PaperLib.UnitAddTorus.periodicFIOKernel`: periodic Fourier
  integral operator $A_{\phi, a}$ and its distributional integral kernel $K_{\phi, a}$.
* `PaperLib.UnitAddTorus.norm_unitAddTorus_le_half`, `PaperLib.UnitAddTorus.ball_zero_one_eq_univ`:
  torus sup-norm bound `‖z‖ ≤ 1 / 2` and full-torus ball identity `Metric.ball 0 1 = Set.univ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology UnitAddTorus
open scoped BigOperators ContDiff Real

namespace PaperLib.UnitAddTorus

/-! ### 1. Lattice Basis Vectors and the Discrete Japanese Bracket -/

section JapaneseBracket

/-- The `j`-th canonical basis vector `δ_j` of the frequency lattice `Fin n → ℤ`. -/
def latticeBasisVec {n : ℕ} (j : Fin n) : Fin n → ℤ :=
  Pi.single j 1

/-- Definitional unfolding of `PaperLib.UnitAddTorus.latticeBasisVec`. -/
theorem latticeBasisVec_def {n : ℕ} (j : Fin n) :
    latticeBasisVec j = (Pi.single j (1 : ℤ) : Fin n → ℤ) := by rfl

@[simp, grind =]
theorem latticeBasisVec_apply {n : ℕ} (j i : Fin n) :
    latticeBasisVec j i = (Pi.single j (1 : ℤ) : Fin n → ℤ) i := by rfl

theorem latticeBasisVec_self {n : ℕ} (j : Fin n) :
    latticeBasisVec j j = 1 := by
  simp [latticeBasisVec]

theorem latticeBasisVec_of_ne {n : ℕ} {j i : Fin n} (h : i ≠ j) :
    latticeBasisVec j i = 0 := by
  simp [latticeBasisVec, h]

/-- The discrete Japanese bracket `⟨ξ⟩ = √(1 + ∑ i, (ξ i)^2)` on `Fin n → ℤ`. -/
def japaneseBracket {n : ℕ} (ξ : Fin n → ℤ) : ℝ :=
  Real.sqrt (1 + ∑ i : Fin n, ((ξ i : ℝ)) ^ 2)

/-- Definitional unfolding of `PaperLib.UnitAddTorus.japaneseBracket`. -/
theorem japaneseBracket_def {n : ℕ} (ξ : Fin n → ℤ) :
    japaneseBracket ξ = Real.sqrt (1 + ∑ i : Fin n, ((ξ i : ℝ)) ^ 2) := by rfl

@[simp, grind =]
theorem japaneseBracket_zero (n : ℕ) :
    japaneseBracket (0 : Fin n → ℤ) = 1 := by
  simp [japaneseBracket]

@[simp, grind =]
theorem japaneseBracket_neg {n : ℕ} (ξ : Fin n → ℤ) :
    japaneseBracket (-ξ) = japaneseBracket ξ := by
  simp [japaneseBracket]

theorem one_le_japaneseBracket {n : ℕ} (ξ : Fin n → ℤ) :
    1 ≤ japaneseBracket ξ := by
  rw [japaneseBracket, Real.le_sqrt zero_le_one (by positivity), one_pow]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem japaneseBracket_pos {n : ℕ} (ξ : Fin n → ℤ) :
    0 < japaneseBracket ξ :=
  zero_lt_one.trans_le (one_le_japaneseBracket ξ)

theorem japaneseBracket_ne_zero {n : ℕ} (ξ : Fin n → ℤ) :
    japaneseBracket ξ ≠ 0 :=
  (japaneseBracket_pos ξ).ne'

theorem japaneseBracket_sq {n : ℕ} (ξ : Fin n → ℤ) :
    japaneseBracket ξ ^ 2 = 1 + ∑ i : Fin n, ((ξ i : ℝ)) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem japaneseBracket_rpow_pos {n : ℕ} (ξ : Fin n → ℤ) (s : ℝ) :
    0 < japaneseBracket ξ ^ s :=
  Real.rpow_pos_of_pos (japaneseBracket_pos ξ) s

theorem japaneseBracket_rpow_mono {n : ℕ} (ξ : Fin n → ℤ) {s t : ℝ} (hst : s ≤ t) :
    japaneseBracket ξ ^ s ≤ japaneseBracket ξ ^ t :=
  Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) hst

private def toEuclid {n : ℕ} (ξ : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (ξ i : ℝ))

private theorem norm_sq_toEuclid {n : ℕ} (ξ : Fin n → ℤ) :
    ‖toEuclid ξ‖ ^ 2 = ∑ i : Fin n, ((ξ i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [toEuclid, Real.norm_eq_abs, sq_abs]

private theorem japaneseBracket_rpow_eq_toEuclid {n : ℕ} (ξ : Fin n → ℤ) (s : ℝ) :
    japaneseBracket ξ ^ s = (1 + ‖toEuclid ξ‖ ^ 2) ^ (s / 2) := by
  rw [japaneseBracket, ← norm_sq_toEuclid, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-- Coordinate bound `|ξ i| ≤ japaneseBracket ξ`. -/
theorem abs_cast_le_japaneseBracket {n : ℕ} (ξ : Fin n → ℤ) (i : Fin n) :
    |(ξ i : ℝ)| ≤ japaneseBracket ξ := by
  rw [japaneseBracket, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hle : ((ξ i : ℝ)) ^ 2 ≤ ∑ j : Fin n, ((ξ j : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin n ↦ ((ξ j : ℝ)) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- Sup-norm bound `‖ξ‖ ≤ japaneseBracket ξ`. -/
theorem norm_le_japaneseBracket {n : ℕ} (ξ : Fin n → ℤ) :
    ‖ξ‖ ≤ japaneseBracket ξ := by
  refine (pi_norm_le_iff_of_nonneg (japaneseBracket_pos ξ).le).2 fun i ↦ ?_
  simpa only [Int.norm_eq_abs, ← Int.cast_abs] using abs_cast_le_japaneseBracket ξ i

/-- Upper bound `japaneseBracket ξ ≤ 1 + ∑ i, |ξ i|`. -/
theorem japaneseBracket_le_one_add_sum_abs {n : ℕ} (ξ : Fin n → ℤ) :
    japaneseBracket ξ ≤ 1 + ∑ i : Fin n, |(ξ i : ℝ)| := by
  have hnonneg : 0 ≤ 1 + ∑ i : Fin n, |(ξ i : ℝ)| :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [japaneseBracket, Real.sqrt_le_iff]
  refine ⟨hnonneg, ?_⟩
  have hsq : ∑ i : Fin n, |(ξ i : ℝ)| ^ 2 ≤ (∑ i : Fin n, |(ξ i : ℝ)|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i : Fin n ↦ |(ξ i : ℝ)|)
      fun _ _ ↦ abs_nonneg _
  simp only [sq_abs] at hsq
  have hsum_nn : 0 ≤ ∑ i : Fin n, |(ξ i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

/-- Upper bound comparing `japaneseBracket ξ` with `1 + ‖ξ‖` in sup norm. -/
theorem japaneseBracket_le_mul_one_add_norm {n : ℕ} (ξ : Fin n → ℤ) :
    japaneseBracket ξ ≤ (n + 1 : ℝ) * (1 + ‖ξ‖) := by
  have hsum : ∑ i : Fin n, |(ξ i : ℝ)| ≤ n * ‖ξ‖ := by
    calc ∑ i : Fin n, |(ξ i : ℝ)|
        ≤ ∑ _i : Fin n, ‖ξ‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Int.norm_eq_abs, ← Int.cast_abs] using norm_le_pi_norm ξ i
      _ = n * ‖ξ‖ := by simp
  calc japaneseBracket ξ
      ≤ 1 + ∑ i : Fin n, |(ξ i : ℝ)| := japaneseBracket_le_one_add_sum_abs ξ
    _ ≤ 1 + n * ‖ξ‖ := by linarith
    _ ≤ (n + 1 : ℝ) * (1 + ‖ξ‖) := by nlinarith [norm_nonneg ξ]

/-- **Peetre's inequality** on the integer lattice `Fin n → ℤ`:
`⟨ξ + η⟩^s ≤ 2^(|s| / 2) ⟨ξ⟩^s ⟨η⟩^|s|` for every `s : ℝ`. -/
theorem japaneseBracket_peetre {n : ℕ} (s : ℝ) (ξ η : Fin n → ℤ) :
    japaneseBracket (ξ + η) ^ s ≤
      2 ^ (|s| / 2) * japaneseBracket ξ ^ s * japaneseBracket η ^ |s| := by
  have hadd : toEuclid (ξ + η) = toEuclid ξ + toEuclid η := by
    ext i; simp [toEuclid]
  rw [japaneseBracket_rpow_eq_toEuclid, japaneseBracket_rpow_eq_toEuclid,
    japaneseBracket_rpow_eq_toEuclid, hadd]
  exact TauCeti.one_add_norm_add_sq_rpow_le_mul s (toEuclid ξ) (toEuclid η)

/-- **Lattice `p`-series summability** for the Japanese bracket: `∑ ξ : Fin n → ℤ, ⟨ξ⟩^s < ∞`
whenever `s < -n`. -/
theorem summable_japaneseBracket_rpow {n : ℕ} {s : ℝ} (hs : s < -(n : ℝ)) :
    Summable fun ξ : Fin n → ℤ ↦ japaneseBracket ξ ^ s := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact Summable.of_finite
  · have hs_neg : s < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hmaj : Summable fun ξ : Fin n → ℤ ↦ ‖ξ‖ ^ s := by
      simpa only [Fintype.card_fin] using TauCeti.summable_pi_int_norm_rpow (d := Fin n) s
        (by simpa only [Fintype.card_fin] using hs)
    refine Summable.of_norm_bounded_eventually hmaj ?_
    filter_upwards [(Set.finite_singleton (0 : Fin n → ℤ)).compl_mem_cofinite] with ξ hξ
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    rw [Real.norm_of_nonneg (japaneseBracket_rpow_pos ξ s).le]
    exact Real.rpow_le_rpow_of_nonpos hpos (norm_le_japaneseBracket ξ) hs_neg.le

end JapaneseBracket

/-! ### 2. Partial and Multi-Index Lattice Difference Operators -/

section DifferenceOperators

variable {n : ℕ} {E : Type*} [AddCommGroup E]

/-- Forward partial difference `(Δ_{ξ_j} u)(ξ) = u (ξ + δ_j) - u ξ` along coordinate `j`. -/
def fwdDiff1 (j : Fin n) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) : E :=
  u (ξ + latticeBasisVec j) - u ξ

/-- Backward (adjoint) partial difference `(Δ̃_{ξ_j} u)(ξ) = u ξ - u (ξ - δ_j)` along coordinate
`j`, following Ruzhansky–Turunen (2010). -/
def bwdDiff1 (j : Fin n) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) : E :=
  u ξ - u (ξ - latticeBasisVec j)

/-- Opposite-sign forward partial difference `(Δ̄^{\mathrm{neg}}_{ξ_j} u)(ξ) = u ξ - u (ξ + δ_j) =
-(Δ_{ξ_j} u)(ξ)`. -/
def negFwdDiff1 (j : Fin n) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) : E :=
  u ξ - u (ξ + latticeBasisVec j)

theorem fwdDiff1_def (j : Fin n) (u : (Fin n → ℤ) → E) :
    fwdDiff1 j u = fun ξ ↦ u (ξ + latticeBasisVec j) - u ξ := by rfl

theorem bwdDiff1_def (j : Fin n) (u : (Fin n → ℤ) → E) :
    bwdDiff1 j u = fun ξ ↦ u ξ - u (ξ - latticeBasisVec j) := by rfl

theorem negFwdDiff1_def (j : Fin n) (u : (Fin n → ℤ) → E) :
    negFwdDiff1 j u = fun ξ ↦ u ξ - u (ξ + latticeBasisVec j) := by rfl

@[simp, grind =]
theorem fwdDiff1_apply (j : Fin n) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    fwdDiff1 j u ξ = u (ξ + latticeBasisVec j) - u ξ := by rfl

@[simp, grind =]
theorem bwdDiff1_apply (j : Fin n) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    bwdDiff1 j u ξ = u ξ - u (ξ - latticeBasisVec j) := by rfl

@[simp, grind =]
theorem negFwdDiff1_apply (j : Fin n) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    negFwdDiff1 j u ξ = u ξ - u (ξ + latticeBasisVec j) := by rfl

theorem negFwdDiff1_eq_neg_fwdDiff1 (j : Fin n) (u : (Fin n → ℤ) → E) :
    negFwdDiff1 j u = -fwdDiff1 j u := by
  funext ξ; simp [negFwdDiff1, fwdDiff1]

theorem bwdDiff1_eq_fwdDiff1_sub (j : Fin n) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    bwdDiff1 j u ξ = fwdDiff1 j u (ξ - latticeBasisVec j) := by
  simp [bwdDiff1, fwdDiff1]

theorem fwdDiff1_comm (i j : Fin n) (u : (Fin n → ℤ) → E) :
    fwdDiff1 i (fwdDiff1 j u) = fwdDiff1 j (fwdDiff1 i u) := by
  funext ξ
  simp only [fwdDiff1_apply]
  have h : ξ + latticeBasisVec j + latticeBasisVec i =
      ξ + latticeBasisVec i + latticeBasisVec j := by abel
  rw [h]; abel

theorem bwdDiff1_comm (i j : Fin n) (u : (Fin n → ℤ) → E) :
    bwdDiff1 i (bwdDiff1 j u) = bwdDiff1 j (bwdDiff1 i u) := by
  funext ξ
  simp only [bwdDiff1_apply]
  have h : ξ - latticeBasisVec j - latticeBasisVec i =
      ξ - latticeBasisVec i - latticeBasisVec j := by abel
  rw [h]; abel

theorem negFwdDiff1_comm (i j : Fin n) (u : (Fin n → ℤ) → E) :
    negFwdDiff1 i (negFwdDiff1 j u) = negFwdDiff1 j (negFwdDiff1 i u) := by
  funext ξ
  simp only [negFwdDiff1_apply]
  have h : ξ + latticeBasisVec j + latticeBasisVec i =
      ξ + latticeBasisVec i + latticeBasisVec j := by abel
  rw [h]; abel

theorem fwdDiff1_iterate_comm (i j : Fin n) (a b : ℕ) (u : (Fin n → ℤ) → E) :
    (fwdDiff1 i)^[a] ((fwdDiff1 j)^[b] u) = (fwdDiff1 j)^[b] ((fwdDiff1 i)^[a] u) := by
  have hc : Function.Commute (fwdDiff1 (E := E) i) (fwdDiff1 j) := fwdDiff1_comm i j
  exact (hc.iterate_left a).iterate_right b u

theorem bwdDiff1_iterate_comm (i j : Fin n) (a b : ℕ) (u : (Fin n → ℤ) → E) :
    (bwdDiff1 i)^[a] ((bwdDiff1 j)^[b] u) = (bwdDiff1 j)^[b] ((bwdDiff1 i)^[a] u) := by
  have hc : Function.Commute (bwdDiff1 (E := E) i) (bwdDiff1 j) := bwdDiff1_comm i j
  exact (hc.iterate_left a).iterate_right b u

theorem negFwdDiff1_iterate_comm (i j : Fin n) (a b : ℕ) (u : (Fin n → ℤ) → E) :
    (negFwdDiff1 i)^[a] ((negFwdDiff1 j)^[b] u) = (negFwdDiff1 j)^[b] ((negFwdDiff1 i)^[a] u) := by
  have hc : Function.Commute (negFwdDiff1 (E := E) i) (negFwdDiff1 j) := negFwdDiff1_comm i j
  exact (hc.iterate_left a).iterate_right b u

/-- Multi-index forward lattice difference operator `Δ_ξ^α`, obtained by iterating `fwdDiff1 i`
`(α i)` times across `i : Fin n`. -/
def fwdDiff (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) : (Fin n → ℤ) → E :=
  (List.finRange n).foldr (fun i acc ↦ (fwdDiff1 i)^[α i] acc) u

/-- Multi-index backward (adjoint) lattice difference operator `Δ̃_ξ^α`, obtained by iterating
`bwdDiff1 i` `(α i)` times across `i : Fin n`. -/
def bwdDiff (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) : (Fin n → ℤ) → E :=
  (List.finRange n).foldr (fun i acc ↦ (bwdDiff1 i)^[α i] acc) u

/-- Multi-index opposite-sign forward lattice difference operator `Δ̄^{\mathrm{neg},α}_ξ`,
obtained by iterating `negFwdDiff1 i` `(α i)` times across `i : Fin n`. -/
def negFwdDiff (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) : (Fin n → ℤ) → E :=
  (List.finRange n).foldr (fun i acc ↦ (negFwdDiff1 i)^[α i] acc) u

theorem fwdDiff_def (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) :
    fwdDiff α u = (List.finRange n).foldr (fun i acc ↦ (fwdDiff1 i)^[α i] acc) u := by rfl

theorem bwdDiff_def (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) :
    bwdDiff α u = (List.finRange n).foldr (fun i acc ↦ (bwdDiff1 i)^[α i] acc) u := by rfl

theorem negFwdDiff_def (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) :
    negFwdDiff α u = (List.finRange n).foldr (fun i acc ↦ (negFwdDiff1 i)^[α i] acc) u := by rfl

private theorem foldr_id {α_t β_t : Type*} (l : List α_t) (x : β_t) :
    l.foldr (fun _ acc ↦ acc) x = x := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp, grind =]
theorem fwdDiff_zero (u : (Fin n → ℤ) → E) :
    fwdDiff 0 u = u := by
  rw [fwdDiff_def]; exact foldr_id (List.finRange n) u

@[simp, grind =]
theorem bwdDiff_zero (u : (Fin n → ℤ) → E) :
    bwdDiff 0 u = u := by
  rw [bwdDiff_def]; exact foldr_id (List.finRange n) u

@[simp, grind =]
theorem negFwdDiff_zero (u : (Fin n → ℤ) → E) :
    negFwdDiff 0 u = u := by
  rw [negFwdDiff_def]; exact foldr_id (List.finRange n) u

private theorem foldr_single_iterate {T : Type*} (op : Fin n → T → T)
    (l : List (Fin n)) (j : Fin n) (k : ℕ) (hj : j ∈ l) (hnodup : l.Nodup) (u : T) :
    l.foldr (fun i acc ↦ (op i)^[(Pi.single j k : Fin n → ℕ) i] acc) u = (op j)^[k] u := by
  induction l with
  | nil => cases hj
  | cons i l ih =>
    rw [List.nodup_cons] at hnodup
    rcases List.mem_cons.1 hj with hij | hmem
    · subst hij
      have hrest : l.foldr (fun m acc ↦ (op m)^[(Pi.single j k : Fin n → ℕ) m] acc) u = u := by
        have hcongr : ∀ m ∈ l, (Pi.single j k : Fin n → ℕ) m = 0 := fun m hm ↦ by
          have hmj : m ≠ j := by rintro rfl; exact hnodup.1 hm
          simp [hmj]
        clear ih hnodup hj
        induction l with
        | nil => rfl
        | cons m l ihl =>
          have hm0 : (Pi.single j k : Fin n → ℕ) m = 0 := hcongr m List.mem_cons_self
          simp only [List.foldr_cons, hm0, Function.iterate_zero, id_eq]
          exact ihl (fun m' hm' ↦ hcongr m' (List.mem_cons_of_mem _ hm'))
      rw [List.foldr_cons, hrest, Pi.single_eq_same]
    · have hij : i ≠ j := fun h ↦ hnodup.1 (h ▸ hmem)
      rw [List.foldr_cons, Pi.single_eq_of_ne hij, Function.iterate_zero, id_eq]
      exact ih hmem hnodup.2

@[simp, grind =]
theorem fwdDiff_single_nat (j : Fin n) (k : ℕ) (u : (Fin n → ℤ) → E) :
    fwdDiff (Pi.single j k) u = (fwdDiff1 j)^[k] u :=
  foldr_single_iterate fwdDiff1 (List.finRange n) j k
    (List.mem_finRange j) (List.nodup_finRange n) u

@[simp, grind =]
theorem bwdDiff_single_nat (j : Fin n) (k : ℕ) (u : (Fin n → ℤ) → E) :
    bwdDiff (Pi.single j k) u = (bwdDiff1 j)^[k] u :=
  foldr_single_iterate bwdDiff1 (List.finRange n) j k
    (List.mem_finRange j) (List.nodup_finRange n) u

@[simp, grind =]
theorem negFwdDiff_single_nat (j : Fin n) (k : ℕ) (u : (Fin n → ℤ) → E) :
    negFwdDiff (Pi.single j k) u = (negFwdDiff1 j)^[k] u :=
  foldr_single_iterate negFwdDiff1 (List.finRange n) j k
    (List.mem_finRange j) (List.nodup_finRange n) u

theorem fwdDiff_single (j : Fin n) (u : (Fin n → ℤ) → E) :
    fwdDiff (Pi.single j 1) u = fwdDiff1 j u :=
  fwdDiff_single_nat j 1 u

theorem bwdDiff_single (j : Fin n) (u : (Fin n → ℤ) → E) :
    bwdDiff (Pi.single j 1) u = bwdDiff1 j u :=
  bwdDiff_single_nat j 1 u

theorem negFwdDiff_single (j : Fin n) (u : (Fin n → ℤ) → E) :
    negFwdDiff (Pi.single j 1) u = negFwdDiff1 j u :=
  negFwdDiff_single_nat j 1 u

private theorem foldr_comm_add {T : Type*} (op : Fin n → T → T)
    (hcomm : ∀ i j a b u, (op i)^[a] ((op j)^[b] u) = (op j)^[b] ((op i)^[a] u))
    (l : List (Fin n)) (α β : Fin n → ℕ) (u : T) :
    l.foldr (fun i acc ↦ (op i)^[α i] acc) (l.foldr (fun i acc ↦ (op i)^[β i] acc) u) =
      l.foldr (fun i acc ↦ (op i)^[(α + β) i] acc) u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    have hpull : ∀ (m : List (Fin n)) (v : T),
        m.foldr (fun j acc ↦ (op j)^[α j] acc) ((op i)^[β i] v) =
          (op i)^[β i] (m.foldr (fun j acc ↦ (op j)^[α j] acc) v) := by
      intro m v
      induction m with
      | nil => rfl
      | cons j m ihm =>
        simp only [List.foldr_cons, ihm, hcomm j i (α j) (β i)]
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, hpull, ih, Pi.add_apply,
      Function.iterate_add_apply]

/-- Composition of multi-index forward differences adds multi-indices:
`Δ_ξ^α (Δ_ξ^β u) = Δ_ξ^(α + β) u`. -/
theorem fwdDiff_fwdDiff (α β : Fin n → ℕ) (u : (Fin n → ℤ) → E) :
    fwdDiff α (fwdDiff β u) = fwdDiff (α + β) u :=
  foldr_comm_add fwdDiff1 fwdDiff1_iterate_comm (List.finRange n) α β u

/-- Composition of multi-index backward differences adds multi-indices:
`Δ̃_ξ^α (Δ̃_ξ^β u) = Δ̃_ξ^(α + β) u`. -/
theorem bwdDiff_bwdDiff (α β : Fin n → ℕ) (u : (Fin n → ℤ) → E) :
    bwdDiff α (bwdDiff β u) = bwdDiff (α + β) u :=
  foldr_comm_add bwdDiff1 bwdDiff1_iterate_comm (List.finRange n) α β u

/-- Composition of multi-index opposite-sign forward differences adds multi-indices. -/
theorem negFwdDiff_negFwdDiff (α β : Fin n → ℕ) (u : (Fin n → ℤ) → E) :
    negFwdDiff α (negFwdDiff β u) = negFwdDiff (α + β) u :=
  foldr_comm_add negFwdDiff1 negFwdDiff1_iterate_comm (List.finRange n) α β u

theorem fwdDiff1_add (j : Fin n) (u v : (Fin n → ℤ) → E) :
    fwdDiff1 j (u + v) = fwdDiff1 j u + fwdDiff1 j v := by
  funext ξ; simp [fwdDiff1]; abel

theorem fwdDiff1_sub (j : Fin n) (u v : (Fin n → ℤ) → E) :
    fwdDiff1 j (u - v) = fwdDiff1 j u - fwdDiff1 j v := by
  funext ξ; simp [fwdDiff1]; abel

theorem fwdDiff1_zsmul (j : Fin n) (k : ℤ) (u : (Fin n → ℤ) → E) :
    fwdDiff1 j (k • u) = k • fwdDiff1 j u := by
  funext ξ; simp [fwdDiff1, smul_sub]

theorem fwdDiff1_smul {R : Type*} [Ring R] [Module R E] (j : Fin n) (c : R)
    (u : (Fin n → ℤ) → E) :
    fwdDiff1 j (c • u) = c • fwdDiff1 j u := by
  funext ξ; simp [fwdDiff1, smul_sub]

theorem fwdDiff_add (α : Fin n → ℕ) (u v : (Fin n → ℤ) → E) :
    fwdDiff α (u + v) = fwdDiff α u + fwdDiff α v := by
  rw [fwdDiff_def, fwdDiff_def, fwdDiff_def]
  induction (List.finRange n) with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, ih]
    generalize l.foldr (fun j acc ↦ (fwdDiff1 j)^[α j] acc) u = u'
    generalize l.foldr (fun j acc ↦ (fwdDiff1 j)^[α j] acc) v = v'
    induction (α i) with
    | zero => rfl
    | succ k ihk => simp [Function.iterate_succ_apply', ihk, fwdDiff1_add]

theorem fwdDiff_smul {R : Type*} [Ring R] [Module R E] (α : Fin n → ℕ) (c : R)
    (u : (Fin n → ℤ) → E) :
    fwdDiff α (c • u) = c • fwdDiff α u := by
  rw [fwdDiff_def, fwdDiff_def]
  induction (List.finRange n) with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, ih]
    generalize l.foldr (fun j acc ↦ (fwdDiff1 j)^[α j] acc) u = u'
    induction (α i) with
    | zero => rfl
    | succ k ihk => simp [Function.iterate_succ_apply', ihk, fwdDiff1_smul]

@[simp]
theorem fwdDiff_zero_fun (α : Fin n → ℕ) :
    fwdDiff α (0 : (Fin n → ℤ) → E) = 0 := by
  simpa using fwdDiff_smul α (0 : ℤ) (0 : (Fin n → ℤ) → E)

/-- Exact relation `negFwdDiff α u ξ = (-1)^(|α|) • fwdDiff α u ξ` between opposite-sign and
standard forward multi-index differences. -/
theorem negFwdDiff_eq_neg_one_pow_smul_fwdDiff (α : Fin n → ℕ) (u : (Fin n → ℤ) → E)
    (ξ : Fin n → ℤ) :
    negFwdDiff α u ξ = (-1 : ℤ) ^ (∑ i : Fin n, α i) • fwdDiff α u ξ := by
  have h1 : ∀ (j : Fin n) (k : ℕ) (v : (Fin n → ℤ) → E),
      (negFwdDiff1 j)^[k] v = (-1 : ℤ) ^ k • (fwdDiff1 j)^[k] v := by
    intro j k v
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, negFwdDiff1_eq_neg_fwdDiff1,
        ← neg_one_zsmul (fwdDiff1 j _), fwdDiff1_zsmul, smul_smul, pow_succ',
        Function.iterate_succ_apply']
  have hlist : ∀ (l : List (Fin n)),
      l.foldr (fun i acc ↦ (negFwdDiff1 i)^[α i] acc) u =
        (-1 : ℤ) ^ (l.map α).sum • l.foldr (fun i acc ↦ (fwdDiff1 i)^[α i] acc) u := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      have hsmul : ∀ (k : ℕ) (c : ℤ) (v : (Fin n → ℤ) → E),
          (fwdDiff1 i)^[k] (c • v) = c • (fwdDiff1 i)^[k] v := by
        intro k c v
        induction k with
        | zero => rfl
        | succ k ihk => simp [Function.iterate_succ_apply', ihk, fwdDiff1_zsmul]
      rw [List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons, ih, h1, hsmul,
        smul_smul, pow_add]
  have hsum : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
    rw [Fin.sum_univ_def]
  have hfn := congrFun (hlist (List.finRange n)) ξ
  rw [Pi.smul_apply, hsum] at hfn
  exact hfn

/-- Exact shift relation `bwdDiff α u ξ = fwdDiff α u (ξ - α)` between backward and forward
multi-index differences. -/
theorem bwdDiff_eq_fwdDiff_sub (α : Fin n → ℕ) (u : (Fin n → ℤ) → E) (ξ : Fin n → ℤ) :
    bwdDiff α u ξ = fwdDiff α u (ξ - fun i ↦ (α i : ℤ)) := by
  have hshift : ∀ (j : Fin n) (k : ℕ) (w : (Fin n → ℤ) → E) (c : Fin n → ℤ),
      (fwdDiff1 j)^[k] (fun η ↦ w (η - c)) = fun η ↦ (fwdDiff1 j)^[k] w (η - c) := by
    intro j k w c
    induction k with
    | zero => rfl
    | succ m ihm =>
      funext η
      rw [Function.iterate_succ_apply', ihm, Function.iterate_succ_apply', fwdDiff1_apply,
        fwdDiff1_apply]
      have : η + latticeBasisVec j - c = η - c + latticeBasisVec j := by abel
      rw [this]
  have h1 : ∀ (j : Fin n) (k : ℕ) (v : (Fin n → ℤ) → E) (ζ : Fin n → ℤ),
      (bwdDiff1 j)^[k] v ζ = (fwdDiff1 j)^[k] v (ζ - k • latticeBasisVec j) := by
    intro j k v ζ
    induction k generalizing v ζ with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, bwdDiff1_def]
      have hstep : (fun ξ' ↦ v ξ' - v (ξ' - latticeBasisVec j)) =
          fun ξ' ↦ fwdDiff1 j v (ξ' - latticeBasisVec j) := by
        funext ξ'; exact bwdDiff1_eq_fwdDiff1_sub j v ξ'
      rw [hstep, ih, hshift, Function.iterate_succ_apply]
      refine congrArg ((fwdDiff1 j)^[k] (fwdDiff1 j v)) ?_
      rw [add_nsmul, one_nsmul]
      abel
  have hlist : ∀ (l : List (Fin n)) (ζ : Fin n → ℤ),
      l.foldr (fun i acc ↦ (bwdDiff1 i)^[α i] acc) u ζ =
        l.foldr (fun i acc ↦ (fwdDiff1 i)^[α i] acc) u
          (ζ - (l.map fun i ↦ α i • latticeBasisVec i).sum) := by
    intro l
    induction l with
    | nil => intro ζ; simp
    | cons i l ih =>
      intro ζ
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [h1, funext ih, hshift]
      refine congrArg ((fwdDiff1 i)^[α i] (l.foldr (fun j acc ↦ (fwdDiff1 j)^[α j] acc) u)) ?_
      abel
  have hvec : ((List.finRange n).map fun i ↦ α i • latticeBasisVec i).sum =
      fun i ↦ (α i : ℤ) := by
    ext j
    have hsum : ((List.finRange n).map fun i ↦ α i • latticeBasisVec i).sum =
        ∑ i : Fin n, α i • latticeBasisVec i := by
      rw [Fin.sum_univ_def]
    rw [hsum, Finset.sum_apply]
    simp [latticeBasisVec, Pi.single_apply]
  simpa only [bwdDiff_def, fwdDiff_def, hvec] using hlist (List.finRange n) ξ

end DifferenceOperators

/-! ### 3. Spatial Partial Derivatives on `UnitAddTorus (Fin n)` -/

section TorusPartialDeriv

variable {n : ℕ}

/-- First-order coordinate partial derivative `∂_{x_j} f` on `UnitAddTorus (Fin n)`. -/
def torusPartialDeriv1 (j : Fin n) (f : UnitAddTorus (Fin n) → ℂ) : UnitAddTorus (Fin n) → ℂ :=
  UnitAddTorus.lineDeriv f (Pi.single j 1)

theorem torusPartialDeriv1_def (j : Fin n) (f : UnitAddTorus (Fin n) → ℂ) :
    torusPartialDeriv1 j f = UnitAddTorus.lineDeriv f (Pi.single j 1) := by rfl

/-- Multi-index spatial partial derivative `∂_x^β f` on `UnitAddTorus (Fin n)`, obtained by
iterating `torusPartialDeriv1 i` `(β i)` times across `i : Fin n`. -/
def torusPartialDeriv (β : Fin n → ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    UnitAddTorus (Fin n) → ℂ :=
  (List.finRange n).foldr (fun i acc ↦ (torusPartialDeriv1 i)^[β i] acc) f

theorem torusPartialDeriv_def (β : Fin n → ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    torusPartialDeriv β f =
      (List.finRange n).foldr (fun i acc ↦ (torusPartialDeriv1 i)^[β i] acc) f := by rfl

@[simp, grind =]
theorem torusPartialDeriv_zero (f : UnitAddTorus (Fin n) → ℂ) :
    torusPartialDeriv 0 f = f := by
  rw [torusPartialDeriv_def]; exact foldr_id (List.finRange n) f

@[simp, grind =]
theorem torusPartialDeriv_single_nat (j : Fin n) (k : ℕ) (f : UnitAddTorus (Fin n) → ℂ) :
    torusPartialDeriv (Pi.single j k) f = (torusPartialDeriv1 j)^[k] f :=
  foldr_single_iterate torusPartialDeriv1 (List.finRange n) j k
    (List.mem_finRange j) (List.nodup_finRange n) f

theorem torusPartialDeriv_single (j : Fin n) (f : UnitAddTorus (Fin n) → ℂ) :
    torusPartialDeriv (Pi.single j 1) f = torusPartialDeriv1 j f :=
  torusPartialDeriv_single_nat j 1 f

/-- `torusPartialDeriv1 j` preserves `TauCeti.UnitAddTorus.smoothFunctions (Fin n)`. -/
theorem torusPartialDeriv1_mem_smoothFunctions {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (j : Fin n) :
    torusPartialDeriv1 j f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
  UnitAddTorus.lineDeriv_mem_smoothFunctions hf (Pi.single j 1)

/-- `torusPartialDeriv β` preserves `TauCeti.UnitAddTorus.smoothFunctions (Fin n)`. -/
theorem torusPartialDeriv_mem_smoothFunctions {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (β : Fin n → ℕ) :
    torusPartialDeriv β f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  have hiter : ∀ (i : Fin n) (k : ℕ) {g : UnitAddTorus (Fin n) → ℂ},
      g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) →
      (torusPartialDeriv1 i)^[k] g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
    intro i k g hg
    induction k with
    | zero => exact hg
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact torusPartialDeriv1_mem_smoothFunctions ihm i
  rw [torusPartialDeriv_def]
  induction (List.finRange n) with
  | nil => exact hf
  | cons i l ih =>
    simp only [List.foldr_cons]
    exact hiter i (β i) ih

theorem torusPartialDeriv1_const (j : Fin n) (c : ℂ) :
    torusPartialDeriv1 j (fun _ ↦ c) = 0 := by
  rw [torusPartialDeriv1_def, UnitAddTorus.lineDeriv_const]

/-- Fourier coefficients of `torusPartialDeriv1 j f` for smooth `f`. -/
theorem mFourierCoeff_torusPartialDeriv1 {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (j : Fin n) (η : Fin n → ℤ) :
    mFourierCoeff (torusPartialDeriv1 j f) η =
      (2 * Real.pi * Complex.I * η j) * mFourierCoeff f η := by
  rw [torusPartialDeriv1, UnitAddTorus.mFourierCoeff_lineDeriv hf]
  congr 2
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp

/-- Fourier coefficients of `torusPartialDeriv β f` for smooth `f`:
`mFourierCoeff (∂_x^β f) η = (∏ i, (2πi η_i)^(β_i)) * mFourierCoeff f η`. -/
theorem mFourierCoeff_torusPartialDeriv {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (β : Fin n → ℕ) (η : Fin n → ℤ) :
    mFourierCoeff (torusPartialDeriv β f) η =
      (∏ i : Fin n, (2 * Real.pi * Complex.I * η i) ^ (β i)) * mFourierCoeff f η := by
  have hiter : ∀ (i : Fin n) (k : ℕ) {g : UnitAddTorus (Fin n) → ℂ},
      g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) →
      (torusPartialDeriv1 i)^[k] g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) ∧
        mFourierCoeff ((torusPartialDeriv1 i)^[k] g) η =
          (2 * Real.pi * Complex.I * η i) ^ k * mFourierCoeff g η := by
    intro i k g hg
    induction k with
    | zero => exact ⟨hg, by simp⟩
    | succ k ih =>
      obtain ⟨hgk, hcoeff⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨torusPartialDeriv1_mem_smoothFunctions hgk i, ?_⟩
      rw [mFourierCoeff_torusPartialDeriv1 hgk i η, hcoeff]
      ring
  have hlist : ∀ (l : List (Fin n)),
      l.foldr (fun i acc ↦ (torusPartialDeriv1 i)^[β i] acc) f ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin n) ∧
      mFourierCoeff (l.foldr (fun i acc ↦ (torusPartialDeriv1 i)^[β i] acc) f) η =
        (l.map fun i ↦ (2 * Real.pi * Complex.I * η i) ^ (β i)).prod * mFourierCoeff f η := by
    intro l
    induction l with
    | nil => exact ⟨hf, by simp⟩
    | cons i l ih =>
      obtain ⟨hgl, hcoeff⟩ := ih
      obtain ⟨hgi, hci⟩ := hiter i (β i) hgl
      refine ⟨hgi, ?_⟩
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, hci, hcoeff, mul_assoc]
  have hprod : ((List.finRange n).map fun i ↦ (2 * Real.pi * Complex.I * η i) ^ (β i)).prod =
      ∏ i : Fin n, (2 * Real.pi * Complex.I * η i) ^ (β i) := by
    rw [Fin.prod_univ_def]
  rw [torusPartialDeriv_def, (hlist (List.finRange n)).2, hprod]

/-- Coordinate partial derivatives commute on smooth torus functions (`∂_{x_i} ∂_{x_j} f =
∂_{x_j} ∂_{x_i} f`), proved via Fourier uniqueness on `smoothFunctions`. -/
theorem torusPartialDeriv1_comm {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (i j : Fin n) :
    torusPartialDeriv1 i (torusPartialDeriv1 j f) =
      torusPartialDeriv1 j (torusPartialDeriv1 i f) := by
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv1_mem_smoothFunctions (torusPartialDeriv1_mem_smoothFunctions hf j) i)
    (torusPartialDeriv1_mem_smoothFunctions (torusPartialDeriv1_mem_smoothFunctions hf i) j)
    fun η ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv1 (torusPartialDeriv1_mem_smoothFunctions hf j) i η,
    mFourierCoeff_torusPartialDeriv1 hf j η,
    mFourierCoeff_torusPartialDeriv1 (torusPartialDeriv1_mem_smoothFunctions hf i) j η,
    mFourierCoeff_torusPartialDeriv1 hf i η]
  ring

/-- Composition of multi-index spatial partial derivatives on smooth torus functions adds
multi-indices: `∂_x^α (∂_x^β f) = ∂_x^(α + β) f`. -/
theorem torusPartialDeriv_torusPartialDeriv {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (α β : Fin n → ℕ) :
    torusPartialDeriv α (torusPartialDeriv β f) = torusPartialDeriv (α + β) f := by
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions (torusPartialDeriv_mem_smoothFunctions hf β) α)
    (torusPartialDeriv_mem_smoothFunctions hf (α + β)) fun η ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv (torusPartialDeriv_mem_smoothFunctions hf β) α η,
    mFourierCoeff_torusPartialDeriv hf β η,
    mFourierCoeff_torusPartialDeriv hf (α + β) η, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.add_apply, pow_add]

theorem torusPartialDeriv1_add {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (j : Fin n) :
    torusPartialDeriv1 j (f + g) = torusPartialDeriv1 j f + torusPartialDeriv1 j g := by
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv1_mem_smoothFunctions (Submodule.add_mem _ hf hg) j)
    (Submodule.add_mem _ (torusPartialDeriv1_mem_smoothFunctions hf j)
      (torusPartialDeriv1_mem_smoothFunctions hg j)) fun η ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv1 (Submodule.add_mem _ hf hg) j η,
    mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hf)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hg) η,
    mFourierCoeff_add
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (torusPartialDeriv1_mem_smoothFunctions hf j))
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (torusPartialDeriv1_mem_smoothFunctions hg j)) η,
    mFourierCoeff_torusPartialDeriv1 hf j η, mFourierCoeff_torusPartialDeriv1 hg j η, mul_add]

theorem torusPartialDeriv1_smul {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (c : ℂ) (j : Fin n) :
    torusPartialDeriv1 j (c • f) = c • torusPartialDeriv1 j f := by
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv1_mem_smoothFunctions (Submodule.smul_mem _ c hf) j)
    (Submodule.smul_mem _ c (torusPartialDeriv1_mem_smoothFunctions hf j)) fun η ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv1 (Submodule.smul_mem _ c hf) j η,
    mFourierCoeff_smul, mFourierCoeff_smul, mFourierCoeff_torusPartialDeriv1 hf j η]
  simp only [smul_eq_mul]; ring

theorem torusPartialDeriv1_sub {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (j : Fin n) :
    torusPartialDeriv1 j (f - g) = torusPartialDeriv1 j f - torusPartialDeriv1 j g := by
  rw [sub_eq_add_neg, torusPartialDeriv1_add hf (Submodule.neg_mem _ hg) j,
    show -g = (-1 : ℂ) • g by ext; simp, torusPartialDeriv1_smul hg (-1) j]
  ext; simp [sub_eq_add_neg]

theorem torusPartialDeriv_add {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (β : Fin n → ℕ) :
    torusPartialDeriv β (f + g) = torusPartialDeriv β f + torusPartialDeriv β g := by
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions (Submodule.add_mem _ hf hg) β)
    (Submodule.add_mem _ (torusPartialDeriv_mem_smoothFunctions hf β)
      (torusPartialDeriv_mem_smoothFunctions hg β)) fun η ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv (Submodule.add_mem _ hf hg) β η,
    mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hf)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hg) η,
    mFourierCoeff_add
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (torusPartialDeriv_mem_smoothFunctions hf β))
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (torusPartialDeriv_mem_smoothFunctions hg β)) η,
    mFourierCoeff_torusPartialDeriv hf β η, mFourierCoeff_torusPartialDeriv hg β η, mul_add]

theorem torusPartialDeriv_smul {f : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (c : ℂ) (β : Fin n → ℕ) :
    torusPartialDeriv β (c • f) = c • torusPartialDeriv β f := by
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq
    (torusPartialDeriv_mem_smoothFunctions (Submodule.smul_mem _ c hf) β)
    (Submodule.smul_mem _ c (torusPartialDeriv_mem_smoothFunctions hf β)) fun η ↦ ?_
  rw [mFourierCoeff_torusPartialDeriv (Submodule.smul_mem _ c hf) β η,
    mFourierCoeff_smul, mFourierCoeff_smul, mFourierCoeff_torusPartialDeriv hf β η]
  simp only [smul_eq_mul]; ring

theorem torusPartialDeriv_sub {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n))
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n)) (β : Fin n → ℕ) :
    torusPartialDeriv β (f - g) = torusPartialDeriv β f - torusPartialDeriv β g := by
  rw [sub_eq_add_neg, torusPartialDeriv_add hf (Submodule.neg_mem _ hg) β,
    show -g = (-1 : ℂ) • g by ext; simp, torusPartialDeriv_smul hg (-1) β]
  ext; simp [sub_eq_add_neg]

end TorusPartialDeriv

/-! ### 4. Toroidal Hörmander Symbol Classes and Periodic Fourier Integral Operators -/

section SymbolsAndFIO

variable {n : ℕ}

/-- **Toroidal Hörmander symbol class** $S^m_{\rho,\delta}(\mathbb{T}^n \times \mathbb{Z}^n)$
(Ruzhansky–Turunen, 2010): `a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ` is smooth in the torus
variable for each lattice frequency `ξ` and satisfies
`‖Δ_ξ^α ∂_x^β a(x, ξ)‖ ≤ C_{α,β} ⟨ξ⟩^(m - ρ |α| + δ |β|)` uniformly in `(x, ξ)`. -/
@[expose]
def IsToroidalSymbol (m ρ δ : ℝ) (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ) : Prop :=
  (∀ ξ : Fin n → ℤ,
    ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ a (fun i ↦ (x i : UnitAddCircle)) ξ) ∧
  ∀ α β : Fin n → ℕ, ∃ C > 0, ∀ (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ),
    ‖fwdDiff α (fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ) x) ξ‖ ≤
      C * japaneseBracket ξ ^ (m - ρ * (∑ i : Fin n, (α i : ℝ)) + δ * (∑ i : Fin n, (β i : ℝ)))

theorem isToroidalSymbol_def (m ρ δ : ℝ) (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ) :
    IsToroidalSymbol m ρ δ a =
      ((∀ ξ : Fin n → ℤ,
        ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ a (fun i ↦ (x i : UnitAddCircle)) ξ) ∧
      ∀ α β : Fin n → ℕ, ∃ C > 0, ∀ (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ),
        ‖fwdDiff α (fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ) x) ξ‖ ≤
          C * japaneseBracket ξ ^
            (m - ρ * (∑ i : Fin n, (α i : ℝ)) + δ * (∑ i : Fin n, (β i : ℝ)))) := by rfl

@[grind =]
theorem isToroidalSymbol_iff {m ρ δ : ℝ} {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} :
    IsToroidalSymbol m ρ δ a ↔
      (∀ ξ : Fin n → ℤ,
        ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ a (fun i ↦ (x i : UnitAddCircle)) ξ) ∧
      ∀ α β : Fin n → ℕ, ∃ C > 0, ∀ (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ),
        ‖fwdDiff α (fun ζ ↦ torusPartialDeriv β (fun y ↦ a y ζ) x) ξ‖ ≤
          C * japaneseBracket ξ ^
            (m - ρ * (∑ i : Fin n, (α i : ℝ)) + δ * (∑ i : Fin n, (β i : ℝ))) := Iff.rfl

theorem IsToroidalSymbol.mem_smoothFunctions {m ρ δ : ℝ}
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    (ha : IsToroidalSymbol m ρ δ a) (ξ : Fin n → ℤ) :
    (fun x ↦ a x ξ) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) :=
  TauCeti.UnitAddTorus.mem_smoothFunctions.2 (ha.1 ξ)

/-- Zero-order pointwise bound `‖a x ξ‖ ≤ C * ⟨ξ⟩^m` for `a ∈ S^m_{ρ,δ}`. -/
theorem IsToroidalSymbol.exists_norm_le {m ρ δ : ℝ}
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ} (ha : IsToroidalSymbol m ρ δ a) :
    ∃ C > 0, ∀ (x : UnitAddTorus (Fin n)) (ξ : Fin n → ℤ),
      ‖a x ξ‖ ≤ C * japaneseBracket ξ ^ m := by
  obtain ⟨C, hCpos, hC⟩ := ha.2 0 0
  refine ⟨C, hCpos, fun x ξ ↦ ?_⟩
  simpa using hC x ξ

/-- Monotonicity of `IsToroidalSymbol` in the order (`m ≤ m'`). -/
theorem IsToroidalSymbol.mono_order {m m' ρ δ : ℝ}
    {a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ}
    (ha : IsToroidalSymbol m ρ δ a) (hm : m ≤ m') :
    IsToroidalSymbol m' ρ δ a := by
  refine ⟨ha.1, fun α β ↦ ?_⟩
  obtain ⟨C, hCpos, hC⟩ := ha.2 α β
  refine ⟨C, hCpos, fun x ξ ↦ (hC x ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (japaneseBracket_rpow_mono ξ (by linarith)) hCpos.le

/-- **Periodic Fourier integral operator** `A_{φ, a}` associated to a periodic phase
`φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ` and amplitude `a`:
`periodicFIO φ a f x = ∑' ξ, exp(2πi φ(x, ξ)) * a(x, ξ) * mFourierCoeff f ξ`. -/
def periodicFIO (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' ξ : Fin n → ℤ,
    Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ * mFourierCoeff f ξ

theorem periodicFIO_def (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    periodicFIO φ a f x =
      ∑' ξ : Fin n → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ * mFourierCoeff f ξ := by rfl

@[simp, grind =]
theorem periodicFIO_apply (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    periodicFIO φ a f x =
      ∑' ξ : Fin n → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * a x ξ * mFourierCoeff f ξ := by rfl

/-- **Integral kernel** `K_{φ, a}(x, y)` of the periodic Fourier integral operator `A_{φ, a}`:
`periodicFIOKernel φ a x y = ∑' ξ, exp(2πi φ(x, ξ)) * mFourier (-ξ) y * a(x, ξ)`. -/
def periodicFIOKernel (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (x y : UnitAddTorus (Fin n)) : ℂ :=
  ∑' ξ : Fin n → ℤ,
    Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * mFourier (-ξ) y * a x ξ

theorem periodicFIOKernel_def (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (x y : UnitAddTorus (Fin n)) :
    periodicFIOKernel φ a x y =
      ∑' ξ : Fin n → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * mFourier (-ξ) y * a x ξ := by rfl

@[simp, grind =]
theorem periodicFIOKernel_apply (φ : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℝ)
    (a : UnitAddTorus (Fin n) → (Fin n → ℤ) → ℂ)
    (x y : UnitAddTorus (Fin n)) :
    periodicFIOKernel φ a x y =
      ∑' ξ : Fin n → ℤ,
        Complex.exp (2 * Real.pi * Complex.I * φ x ξ) * mFourier (-ξ) y * a x ξ := by rfl

/-- Norm of the unimodular periodic phase factor `exp(2πi r)` for `r : ℝ`. -/
@[simp, grind =]
theorem norm_cexp_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

end SymbolsAndFIO

/-! ### 5. Torus Metric Helpers -/

section TorusMetric

variable {n : ℕ}

/-- Every point `z : UnitAddTorus (Fin n)` has sup norm `‖z‖ ≤ 1 / 2`. -/
theorem norm_unitAddTorus_le_half (z : UnitAddTorus (Fin n)) : ‖z‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := z i) one_ne_zero

/-- The open ball `ball 0 1` in `UnitAddTorus (Fin n)` is the entire torus `Set.univ`. -/
theorem ball_zero_one_eq_univ (n : ℕ) :
    Metric.ball (0 : UnitAddTorus (Fin n)) 1 = Set.univ := by
  ext z
  simp only [Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
  exact (norm_unitAddTorus_le_half z).trans_lt (by norm_num)

end TorusMetric

end PaperLib.UnitAddTorus

end
