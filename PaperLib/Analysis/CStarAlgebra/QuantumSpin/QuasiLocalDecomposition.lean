/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.QuantumSpin.StretchedLiebRobinson
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction

import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ComplexInteraction
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.ConditionalExpectationTwirl
import PaperLib.Analysis.CStarAlgebra.QuantumSpin.MatrixExpDuhamel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Telescopic Quasi-Local Decompositions for Stretched-Exponentially Localized Interactions

Telescopic conditional-expectation interaction decompositions of quasi-local operators, and
uniform stretched-exponential SLT norm bounds for the inverse Liouvillian and unit-interval
unitary conjugation average decompositions under standard Lean axioms.

## Main definitions

* `PaperLib.QuantumSpin.fatteningShell`: discrete graph-fattening shells around a subset `Z`.
* `PaperLib.QuantumSpin.telescopicInteraction`: telescopic conditional-expectation interaction
  decomposition of a family of local operators `T Z`.
* `PaperLib.QuantumSpin.invLiouvillianInteraction`: quasi-local interaction decomposition of the
  inverse Liouvillian `I_{H₀, w}(Φ)`.
* `PaperLib.QuantumSpin.conjAvgMat`, `PaperLib.QuantumSpin.conjAvgInteraction`: unit-interval
  unitary conjugation average and its telescopic interaction decomposition.

## Main results

* `PaperLib.QuantumSpin.subset_fatteningShell`, `PaperLib.QuantumSpin.fatteningShell_mono`,
  `PaperLib.QuantumSpin.subsetDiam_fatteningShell_le`: containment, monotonicity, and diameter
  growth of fattening shells.
* `PaperLib.QuantumSpin.localHamiltonian_telescopicInteraction`,
  `PaperLib.QuantumSpin.sltInteractionNorm_telescopicInteraction_le`: local Hamiltonian
  reconstruction and volume-independent SLT norm bound for `telescopicInteraction`.
* `PaperLib.QuantumSpin.localHamiltonian_invLiouvillianInteraction`,
  `PaperLib.QuantumSpin.sltInteractionNorm_invLiouvillianInteraction_le`: local Hamiltonian
  reconstruction and volume-independent SLT norm bound for `invLiouvillianInteraction`.
* `PaperLib.QuantumSpin.isHermitian_conjAvgMat`, `PaperLib.QuantumSpin.conjAvgMat_add_right`,
  `PaperLib.QuantumSpin.conjAvgMat_smul_right`,
  `PaperLib.QuantumSpin.localHamiltonian_conjAvgInteraction`,
  `PaperLib.QuantumSpin.sltInteractionNorm_conjAvgInteraction_le`: Hermiticity, linearity, local
  Hamiltonian reconstruction, and volume-independent SLT norm bound for `conjAvgInteraction`.

## References

* S. Bachmann, W. De Roeck, and M. Fraas, *The Adiabatic Theorem and Linear Response Theory for
  Extended Quantum Systems*, Comm. Math. Phys. 361 (2018), 997–1027.
* J. Henheik and T. Wessel, *Response Theory for Locally Gapped Systems*,
  J. Stat. Phys. 193 (2026), no. 10, Article 151.
-/

public section

noncomputable section

open Complex MeasureTheory NormedSpace SimpleGraph QuantumSpin TauCeti.QuantumSpin
open scoped Matrix Matrix.Norms.L2Operator

namespace PaperLib.QuantumSpin

/-! ### 1. Fattening Shells and Telescopic Conditional-Expectation Decomposition -/

section Telescopic

/-- Discrete `k`-step graph fattening shell around a vertex subset `Z`, returning `Z` at `k = 0`
and `fattening G Z ((k + 1 : ℕ) : ℝ)` at `k + 1`. -/
def fatteningShell {L : Type*} [Fintype L] (G : SimpleGraph L) (Z : Finset L) : ℕ → Finset L
  | 0 => Z
  | k + 1 => fattening G Z ((k + 1 : ℕ) : ℝ)

@[simp]
theorem fatteningShell_zero {L : Type*} [Fintype L] (G : SimpleGraph L) (Z : Finset L) :
    fatteningShell G Z 0 = Z := by
  rw [fatteningShell.eq_1]

@[simp]
theorem fatteningShell_succ {L : Type*} [Fintype L] (G : SimpleGraph L) (Z : Finset L)
    (k : ℕ) : fatteningShell G Z (k + 1) = fattening G Z ((k + 1 : ℕ) : ℝ) := by
  rw [fatteningShell.eq_2]

/-- Every subset `Z` is contained in its `k`-th fattening shell. -/
theorem subset_fatteningShell {L : Type*} [Fintype L] (G : SimpleGraph L) (Z : Finset L)
    (k : ℕ) : Z ⊆ fatteningShell G Z k := by
  cases k with
  | zero => exact Finset.Subset.rfl
  | succ k => exact subset_fattening G (Nat.cast_nonneg (k + 1))

/-- Fattening shells are monotone in the step index `k`. -/
@[gcongr]
theorem fatteningShell_mono {L : Type*} [Fintype L] (G : SimpleGraph L) (Z : Finset L)
    {j k : ℕ} (hjk : j ≤ k) : fatteningShell G Z j ⊆ fatteningShell G Z k := by
  cases j with
  | zero => exact subset_fatteningShell G Z k
  | succ j =>
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      subst hk'
      intro y hy
      rw [fatteningShell_succ, mem_fattening_iff] at hy ⊢
      obtain ⟨x, hx, hdist⟩ := hy
      exact ⟨x, hx, hdist.trans (by exact_mod_cast hjk)⟩

/-- On a connected graph, the diameter of the `k`-th fattening shell is at most
`subsetDiam G Z + 2 * k`. -/
theorem subsetDiam_fatteningShell_le {L : Type*} [Fintype L] (G : SimpleGraph L)
    (hG : G.Connected) (Z : Finset L) (k : ℕ) :
    subsetDiam G (fatteningShell G Z k) ≤ subsetDiam G Z + 2 * (k : ℝ) := by
  cases k with
  | zero => simp [fatteningShell_zero]
  | succ k =>
      rw [fatteningShell_succ, subsetDiam_def, subsetDiam_def]
      set dZ : ℕ := (Z ×ˢ Z).sup fun p : L × L => G.dist p.1 p.2
      have hsup : ((fattening G Z ((k + 1 : ℕ) : ℝ) ×ˢ fattening G Z ((k + 1 : ℕ) : ℝ)).sup
          fun p : L × L => G.dist p.1 p.2) ≤ dZ + 2 * (k + 1) := by
        refine Finset.sup_le ?_
        rintro ⟨y₁, y₂⟩ hy
        rw [Finset.mem_product, mem_fattening_iff, mem_fattening_iff] at hy
        obtain ⟨⟨x₁, hx₁, hd₁⟩, ⟨x₂, hx₂, hd₂⟩⟩ := hy
        have hd₁' : G.dist x₁ y₁ ≤ k + 1 := by exact_mod_cast hd₁
        have hd₂' : G.dist x₂ y₂ ≤ k + 1 := by exact_mod_cast hd₂
        have hx12 : G.dist x₁ x₂ ≤ dZ :=
          Finset.le_sup (b := (x₁, x₂)) (f := fun p : L × L => G.dist p.1 p.2)
            (Finset.mem_product.2 ⟨hx₁, hx₂⟩)
        have htri1 : G.dist y₁ y₂ ≤ G.dist y₁ x₁ + G.dist x₁ y₂ := hG.dist_triangle
        have htri2 : G.dist x₁ y₂ ≤ G.dist x₁ x₂ + G.dist x₂ y₂ := hG.dist_triangle
        rw [G.dist_comm (u := y₁) (v := x₁)] at htri1
        dsimp only; omega
      exact_mod_cast hsup

private def shellDelta {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    (G : SimpleGraph L)
    (T : Finset L → Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (Z : Finset L) : (k : ℕ) → Matrix (fatteningShell G Z k → S) (fatteningShell G Z k → S) ℂ
  | 0 => TauCeti.QuantumSpin.expectation (Finset.subset_univ (fatteningShell G Z 0)) (T Z)
  | k + 1 =>
      TauCeti.QuantumSpin.expectation (Finset.subset_univ (fatteningShell G Z (k + 1))) (T Z) -
        TauCeti.QuantumSpin.inclusion (fatteningShell_mono G Z (Nat.le_succ k))
          (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fatteningShell G Z k)) (T Z))

private theorem isHermitian_shellDelta {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L)
    (T : Finset L → Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hT : ∀ Z, (T Z).IsHermitian) (Z : Finset L) (k : ℕ) : (shellDelta G T Z k).IsHermitian := by
  have hexp : ∀ j : ℕ, (TauCeti.QuantumSpin.expectation
      (Finset.subset_univ (fatteningShell G Z j)) (T Z)).IsHermitian := fun j => by
    change (_ᴴ) = _
    rw [← TauCeti.QuantumSpin.expectation_conjTranspose, (hT Z).eq]
  cases k with
  | zero => exact hexp 0
  | succ k => exact (hexp (k + 1)).sub (((hexp k).isSelfAdjoint).map _).isHermitian

private def maxGraphDistPlusOne {L : Type*} [Fintype L] (G : SimpleGraph L) : ℕ :=
  (Finset.univ.sup fun p : L × L => G.dist p.1 p.2) + 1

private theorem fatteningShell_maxGraphDistPlusOne {L : Type*} [Fintype L] (G : SimpleGraph L)
    {Z : Finset L} (hZ : Z.Nonempty) :
    fatteningShell G Z (maxGraphDistPlusOne G) = Finset.univ := by
  set m : ℕ := Finset.univ.sup fun p : L × L => G.dist p.1 p.2
  change fatteningShell G Z (m + 1) = Finset.univ
  rw [fatteningShell_succ]
  refine Finset.eq_univ_iff_forall.2 fun y => ?_
  rw [mem_fattening_iff]
  obtain ⟨x, hx⟩ := hZ
  have hle : G.dist x y ≤ m :=
    Finset.le_sup (b := (x, y)) (f := fun p : L × L => G.dist p.1 p.2) (Finset.mem_univ _)
  exact ⟨x, hx, by exact_mod_cast hle.trans (Nat.le_succ m)⟩

/-- Telescopic conditional-expectation interaction decomposition of a family of global Hermitian
matrices `T Z`, assigning the `(Z, k)`-shell increments to `U = fatteningShell G Z k`. -/
def telescopicInteraction {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    (G : SimpleGraph L)
    (T : Finset L → Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hT : ∀ Z, (T Z).IsHermitian) : TauCeti.QuantumSpin.Interaction ℂ L S where
  toFun U :=
    ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
      ∑ k ∈ Finset.range (maxGraphDistPlusOne G + 1),
        if h : fatteningShell G Z k = U then
          TauCeti.QuantumSpin.inclusion h.subset (shellDelta G T Z k)
        else 0
  isHermitian' U := by
    refine Finset.sum_induction _ (fun M : Matrix (U → S) (U → S) ℂ => M.IsHermitian)
      (fun _ _ ha hb => ha.add hb) Matrix.isHermitian_zero fun Z _ => ?_
    refine Finset.sum_induction _ (fun M : Matrix (U → S) (U → S) ℂ => M.IsHermitian)
      (fun _ _ ha hb => ha.add hb) Matrix.isHermitian_zero fun k _ => ?_
    split_ifs with h
    · exact (((isHermitian_shellDelta G T hT Z k).isSelfAdjoint).map _).isHermitian
    · exact Matrix.isHermitian_zero
  apply_empty' := by
    refine Finset.sum_eq_zero fun Z hZ => Finset.sum_eq_zero fun k _ => ?_
    exact dite_eq_right ((Finset.mem_filter.1 hZ).2.mono (subset_fatteningShell G Z k)).ne_empty

private theorem telescopicInteraction_apply_eq {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L)
    (T : Finset L → Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hT : ∀ Z, (T Z).IsHermitian) (U : Finset L) :
    telescopicInteraction G T hT U =
      ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
        ∑ k ∈ Finset.range (maxGraphDistPlusOne G + 1),
          if h : fatteningShell G Z k = U then
            TauCeti.QuantumSpin.inclusion h.subset (shellDelta G T Z k)
          else 0 := rfl

private theorem inclusion_expectation_congr {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Y₁ Y₂ Λ : Finset L} (heq : Y₁ = Y₂) (h₁ : Y₁ ⊆ Λ) (h₂ : Y₂ ⊆ Λ)
    (M : Matrix (Λ → S) (Λ → S) ℂ) :
    TauCeti.QuantumSpin.inclusion h₁ (TauCeti.QuantumSpin.expectation h₁ M) =
      TauCeti.QuantumSpin.inclusion h₂ (TauCeti.QuantumSpin.expectation h₂ M) := by
  subst heq; rfl

/-- On a connected graph, the full-lattice local Hamiltonian of `telescopicInteraction G T hT`
reconstructs `∑ Z ∈ Finset.univ.filter Finset.Nonempty, T Z`. -/
theorem localHamiltonian_telescopicInteraction {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (_hG : G.Connected)
    (T : Finset L → Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hT : ∀ Z, (T Z).IsHermitian) :
    (telescopicInteraction G T hT).localHamiltonian Finset.univ =
      ∑ Z ∈ Finset.univ.filter Finset.Nonempty, T Z := by
  rw [Interaction.localHamiltonian_def]
  simp_rw [telescopicInteraction_apply_eq, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z hZ => ?_
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ Finset.range (maxGraphDistPlusOne G + 1),
      (∑ U ∈ Finset.univ.powerset.attach, TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 U.2)
        (if h : fatteningShell G Z k = U.1 then
          TauCeti.QuantumSpin.inclusion h.subset (shellDelta G T Z k) else 0)) =
      TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fatteningShell G Z k))
        (shellDelta G T Z k) := fun k _ => by
    let U₀ : {x : Finset L // x ∈ (Finset.univ : Finset L).powerset} :=
      ⟨fatteningShell G Z k, Finset.mem_powerset.2 (Finset.subset_univ _)⟩
    rw [Finset.sum_eq_single U₀]
    · rw [dite_eq_left rfl, TauCeti.QuantumSpin.inclusion_inclusion]
    · intro U _ hne
      rw [dite_eq_right (fun h => hne (Subtype.ext h.symm)), map_zero]
    · exact fun hnot => False.elim (hnot (Finset.mem_attach _ U₀))
  rw [Finset.sum_congr rfl hterm]
  let f : ℕ → Matrix (Finset.univ → S) (Finset.univ → S) ℂ := fun k =>
    TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fatteningShell G Z k))
      (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fatteningShell G Z k)) (T Z))
  have hstep : ∀ k : ℕ, TauCeti.QuantumSpin.inclusion
      (Finset.subset_univ (fatteningShell G Z (k + 1))) (shellDelta G T Z (k + 1)) =
      f (k + 1) - f k := fun k => by
    simp only [shellDelta, map_sub, TauCeti.QuantumSpin.inclusion_inclusion, f]
  rw [Finset.sum_range_succ', show TauCeti.QuantumSpin.inclusion
      (Finset.subset_univ (fatteningShell G Z 0)) (shellDelta G T Z 0) = f 0 from rfl]
  simp_rw [hstep, Finset.sum_range_sub (f := f) (maxGraphDistPlusOne G), sub_add_cancel]
  dsimp only [f]
  rw [inclusion_expectation_congr (fatteningShell_maxGraphDistPlusOne G (Finset.mem_filter.1 hZ).2)
    (Finset.subset_univ _) (Finset.Subset.refl _), TauCeti.QuantumSpin.expectation_self,
    TauCeti.QuantumSpin.inclusion_self, StarAlgHom.coe_id, id_eq]

private theorem rpow_nat_mul_exp_neg_rpow_le (k : ℕ) {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p) :
    ∃ M > 0, ∀ r : ℝ, 0 ≤ r → r ^ k * Real.exp (-δ * r ^ p) ≤ M := by
  let N : ℕ := Nat.ceil ((k : ℝ) / p)
  let M : ℝ := max 1 ((N.factorial : ℝ) / δ ^ N)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr => ?_⟩
  by_cases hr1 : r ≤ 1
  · have hexp : Real.exp (-δ * r ^ p) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le)
        (Real.rpow_nonneg hr p))
    exact ((mul_le_mul (pow_le_one₀ hr hr1) hexp (Real.exp_pos _).le zero_le_one).trans_eq
      (mul_one 1)).trans (le_max_left _ _)
  · have h1r : 1 < r := not_le.1 hr1
    have hkp : (k : ℝ) ≤ (N : ℝ) * p := (div_le_iff₀ hp).1 (Nat.le_ceil _)
    have hrk : r ^ k ≤ (r ^ p) ^ N := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ ≤ r ^ ((N : ℝ) * p) := Real.rpow_le_rpow_of_exponent_le h1r.le hkp
        _ = (r ^ p) ^ N := by rw [mul_comm, Real.rpow_mul hr, Real.rpow_natCast]
    have hpow := Real.pow_div_factorial_le_exp (δ * r ^ p)
      (mul_nonneg hδ.le (Real.rpow_nonneg hr p)) N
    have h1 : δ ^ N * (r ^ p) ^ N ≤ Real.exp (δ * r ^ p) * (N.factorial : ℝ) := by
      rw [← mul_pow]; exact (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos N))).1 hpow
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-δ * r ^ p)).le
    have hcancel : Real.exp (δ * r ^ p) * Real.exp (-δ * r ^ p) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h3 : ((r ^ p) ^ N * Real.exp (-δ * r ^ p)) * δ ^ N ≤ (N.factorial : ℝ) := by
      have : Real.exp (δ * r ^ p) * (N.factorial : ℝ) * Real.exp (-δ * r ^ p) = N.factorial := by
        calc _ = (Real.exp (δ * r ^ p) * Real.exp (-δ * r ^ p)) * N.factorial := by ring
          _ = N.factorial := by rw [hcancel, one_mul]
      linarith
    exact (mul_le_mul_of_nonneg_right hrk (Real.exp_pos _).le).trans
      (((le_div_iff₀ (pow_pos hδ N)).2 h3).trans (le_max_right _ _))

private theorem exp_stretched_diff_const {b₁ p₁ b₂ p₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 < b₂)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) :
    ∃ K > 0, ∀ r : ℝ, 0 ≤ r →
      Real.exp (b₁ * r ^ p₁ - b₂ * r ^ p₂) ≤ K * Real.exp (-(b₂ / 2) * r ^ p₂) := by
  by_cases hb₁0 : b₁ = 0
  · subst hb₁0
    refine ⟨1, zero_lt_one, fun r hr => ?_⟩
    rw [zero_mul, zero_sub, one_mul, Real.exp_le_exp]
    linarith [mul_nonneg (by positivity : 0 ≤ b₂ / 2) (Real.rpow_nonneg hr p₂)]
  · have hb₁p : 0 < b₁ := lt_of_le_of_ne hb₁ (Ne.symm hb₁0)
    have hdiff : 0 < p₂ - p₁ := sub_pos.2 hp
    set R : ℝ := (2 * b₁ / b₂) ^ (1 / (p₂ - p₁))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
    have hR_pow : R ^ (p₂ - p₁) = 2 * b₁ / b₂ := by
      dsimp [R]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
    refine ⟨Real.exp (b₁ * R ^ p₁), Real.exp_pos _, fun r hr => ?_⟩
    rw [← Real.exp_add, Real.exp_le_exp]
    by_cases hrR : r ≤ R
    · have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr hrR hp₁.le) hb₁p.le
      linarith [mul_nonneg (by positivity : 0 ≤ b₂ / 2) (Real.rpow_nonneg hr p₂)]
    · have hRr : R < r := not_le.1 hrR
      have h1 := mul_le_mul_of_nonneg_right (hR_pow ▸ Real.rpow_le_rpow hR_pos.le hRr.le hdiff.le)
        (mul_nonneg (by positivity : 0 ≤ b₂ / 2) (Real.rpow_nonneg hr p₁))
      have hlhs : 2 * b₁ / b₂ * (b₂ / 2 * r ^ p₁) = b₁ * r ^ p₁ := by field_simp [hb₂.ne']
      have hrhs : r ^ (p₂ - p₁) * (b₂ / 2 * r ^ p₁) = (b₂ / 2) * r ^ p₂ := by
        calc _ = (b₂ / 2) * (r ^ (p₂ - p₁) * r ^ p₁) := by ring
          _ = (b₂ / 2) * r ^ p₂ := by rw [← Real.rpow_add (hR_pos.trans hRr)]; ring_nf
      linarith [mul_nonneg hb₁p.le (Real.rpow_nonneg hR_pos.le p₁)]

private theorem sum_Ico_one_div_mul_succ_le (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 := by
  let g : ℕ → ℝ := fun m => -((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hshift : ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      ∑ m ∈ Finset.range N, (g (m + 1) - g m) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g]; rw [Nat.add_comm 1 m]; push_cast; field_simp; ring
  rw [hshift, Finset.sum_range_sub g N]
  have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
  simp only [g]; norm_num at *; linarith

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hdisj : Disjoint (t a) ((t a ∪ s.biUnion t) \ t a) :=
        Finset.disjoint_left.2 fun _ _ h2 => (Finset.mem_sdiff.1 h2).2 ‹_›
      have hsplit : ∑ b ∈ t a ∪ s.biUnion t, f b =
          ∑ b ∈ t a, f b + ∑ b ∈ (t a ∪ s.biUnion t) \ t a, f b := by
        rw [← Finset.sum_union hdisj, Finset.union_sdiff_self_eq_union,
          ← Finset.union_assoc, Finset.union_self]
      have hsdiff : ∑ b ∈ (t a ∪ s.biUnion t) \ t a, f b ≤ ∑ b ∈ s.biUnion t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => by
          rw [Finset.mem_sdiff, Finset.mem_union] at hb; exact hb.1.resolve_left hb.2)
          (fun b _ _ => hf b)
      linarith

private theorem card_le_one_add_of_volumeGrowth {L : Type*} [Fintype L] {G : SimpleGraph L}
    {D : ℕ} {Cvol : ℝ} (hvol : IsVolumeGrowthGraph G D Cvol) (hCvol : 0 ≤ Cvol)
    {Z : Finset L} {x : L} (hx : x ∈ Z) :
    (Z.card : ℝ) ≤ (1 + Cvol) + Cvol * (subsetDiam G Z) ^ D := by
  let r : ℝ := max 1 (subsetDiam G Z)
  have hsub : Z ⊆ graphBall G r x := (subset_graphBall_subsetDiam G hx).trans fun y hy => by
    rw [mem_graphBall_iff] at hy ⊢; exact hy.trans (le_max_right _ _)
  have hcard : (Z.card : ℝ) ≤ 1 + Cvol * r ^ D := (Nat.cast_le.2 (Finset.card_le_card hsub)).trans
    ((isVolumeGrowthGraph_def G D Cvol).1 hvol x r (zero_lt_one.trans_le (le_max_left _ _)))
  have hrpow : r ^ D ≤ 1 + (subsetDiam G Z) ^ D := by
    dsimp only [r]
    rcases le_total (subsetDiam G Z) 1 with hd | hd
    · rw [max_eq_left hd, one_pow]; linarith [pow_nonneg (subsetDiam_nonneg G Z) D]
    · rw [max_eq_right hd]; linarith
  linarith [mul_le_mul_of_nonneg_left hrpow hCvol]

private theorem shellDelta_norm_succ_le {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] (G : SimpleGraph L)
    (T : Finset L → Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    {b_loc p_loc C_T : ℝ} (hbloc : 0 < b_loc) (hploc0 : 0 < p_loc) (hCT : 0 < C_T)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ L S)
    (hT_bound : ∀ Z, ‖T Z‖ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ))
    (hT_tail : ∀ Z (r : ℝ), 0 < r →
      ‖T Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G Z r))
        (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fattening G Z r)) (T Z))‖ ≤
        C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc r)
    (Z : Finset L) (m : ℕ) :
    ‖shellDelta G T Z (m + 1)‖ ≤
      2 * C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc (m : ℝ) := by
  cases m with
  | zero =>
      rw [Nat.cast_zero, stretchedExp_zero b_loc hploc0, mul_one]
      change ‖TauCeti.QuantumSpin.expectation _ (T Z) -
        TauCeti.QuantumSpin.inclusion _ (TauCeti.QuantumSpin.expectation _ (T Z))‖ ≤ _
      have h1 := QuantumSpin.norm_expectation_le
        (Finset.subset_univ (fatteningShell G Z 1)) (T Z)
      have h2 := (l2_opNorm_inclusion_le (fatteningShell_mono G Z (Nat.le_succ 0)) _).trans
        (QuantumSpin.norm_expectation_le (Finset.subset_univ (fatteningShell G Z 0)) (T Z))
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ 2 * ‖T Z‖ := by linarith
        _ ≤ 2 * (C_T * ‖Φ Z‖ * (Z.card : ℝ)) := mul_le_mul_of_nonneg_left (hT_bound Z) zero_le_two
        _ = _ := by ring
  | succ m =>
      rw [← l2_opNorm_inclusion_eq (Finset.subset_univ (fatteningShell G Z (m + 2)))]
      have hinc : TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fatteningShell G Z (m + 2)))
            (shellDelta G T Z (m + 2)) =
          (TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fatteningShell G Z (m + 2)))
            (TauCeti.QuantumSpin.expectation
              (Finset.subset_univ (fatteningShell G Z (m + 2))) (T Z)) - T Z) +
          (T Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fatteningShell G Z (m + 1)))
            (TauCeti.QuantumSpin.expectation
              (Finset.subset_univ (fatteningShell G Z (m + 1))) (T Z))) := by
        simp only [shellDelta, map_sub, TauCeti.QuantumSpin.inclusion_inclusion]; abel
      have htail1 : ‖TauCeti.QuantumSpin.inclusion
            (Finset.subset_univ (fatteningShell G Z (m + 2))) (TauCeti.QuantumSpin.expectation
              (Finset.subset_univ (fatteningShell G Z (m + 2))) (T Z)) - T Z‖ ≤
          C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc ((m + 1 : ℕ) : ℝ) := by
        rw [norm_sub_rev, fatteningShell_succ]
        have hanti := stretchedExp_anti hbloc.le hploc0.le
          (x := ((m + 1 : ℕ) : ℝ)) (y := ((m + 2 : ℕ) : ℝ))
          (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (m + 1))
        exact (hT_tail Z ((m + 2 : ℕ) : ℝ) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hanti
            (mul_nonneg (mul_nonneg hCT.le (norm_nonneg _)) (Nat.cast_nonneg _)))
      have htail2 : ‖T Z - TauCeti.QuantumSpin.inclusion
            (Finset.subset_univ (fatteningShell G Z (m + 1))) (TauCeti.QuantumSpin.expectation
              (Finset.subset_univ (fatteningShell G Z (m + 1))) (T Z))‖ ≤
          C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc ((m + 1 : ℕ) : ℝ) := by
        rw [fatteningShell_succ]; exact hT_tail Z ((m + 1 : ℕ) : ℝ) (by positivity)
      rw [hinc]
      exact (norm_add_le _ _).trans ((add_le_add htail1 htail2).trans_eq (by ring))

/-- Volume-independent `(b_out, p_out)`-SLT norm bound for `telescopicInteraction G T hT`
whenever `T Z` has stretched-exponential conditional-expectation localization tails. -/
theorem sltInteractionNorm_telescopicInteraction_le.{u, v}
    {D : ℕ} {Cvol b_in p_in b_loc p_loc b_out p_out C_T : ℝ}
    (hCvol : 0 ≤ Cvol) (hbin : 0 < b_in) (hpin0 : 0 < p_in) (hpin1 : p_in ≤ 1)
    (hbloc : 0 < b_loc) (hploc0 : 0 < p_loc) (hploc1 : p_loc ≤ 1)
    (hbout : 0 < b_out) (hpout0 : 0 < p_out) (hpout_in : p_out < p_in)
    (hpout_loc : p_out < p_loc) (hCT : 0 < C_T) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ : TauCeti.QuantumSpin.Interaction ℂ L S)
        (T : Finset L → Matrix (↥(Finset.univ : Finset L) → S)
          (↥(Finset.univ : Finset L) → S) ℂ)
        (hT : ∀ Z, (T Z).IsHermitian),
        (∀ Z, ‖T Z‖ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ)) →
        (∀ Z (r : ℝ), 0 < r →
          ‖T Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G Z r))
            (TauCeti.QuantumSpin.expectation
              (Finset.subset_univ (fattening G Z r)) (T Z))‖ ≤
            C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc r) →
        sltInteractionNorm G b_out p_out (telescopicInteraction G T hT) ≤
          C * sltInteractionNorm G b_in p_in Φ := by
  have hpout1 : p_out ≤ 1 := hpout_in.le.trans hpin1
  obtain ⟨K_in, hKin_pos, hKin⟩ := exp_stretched_diff_const hbout.le hbin hpout0 hpout_in
  obtain ⟨M₀, _, hM₀⟩ := rpow_nat_mul_exp_neg_rpow_le 0 (half_pos hbin) hpin0
  obtain ⟨MD, _, hMD⟩ := rpow_nat_mul_exp_neg_rpow_le D (half_pos hbin) hpin0
  let C_diam : ℝ := K_in * ((1 + Cvol) * M₀ + Cvol * MD)
  have hCdiam_pos : 0 < C_diam := mul_pos hKin_pos (by positivity)
  let b_out' : ℝ := b_out * (2 : ℝ) ^ p_out
  obtain ⟨K_loc, _, hKloc⟩ := exp_stretched_diff_const
    (mul_nonneg hbout.le (Real.rpow_nonneg zero_le_two p_out)) hbloc hpout0 hpout_loc
  obtain ⟨L₂, _, hL₂⟩ := rpow_nat_mul_exp_neg_rpow_le 2 (half_pos hbloc) hploc0
  obtain ⟨LD₂, _, hLD₂⟩ := rpow_nat_mul_exp_neg_rpow_le (D + 2) (half_pos hbloc) hploc0
  let C_k : ℝ := 2 * Real.exp b_loc * K_loc * (L₂ + Cvol * LD₂)
  let C : ℝ := C_T * C_diam + 2 * C_T * C_diam * C_k
  refine ⟨C, by positivity, fun {L} {S} _ _ _ _ _ _ G hG hvol Φ T hT hT_bound hT_tail => ?_⟩
  have hdiam_card : ∀ {x : L} {Z : Finset L}, x ∈ Z →
      (Z.card : ℝ) / stretchedExp b_out p_out (subsetDiam G Z) ≤
        C_diam / stretchedExp b_in p_in (subsetDiam G Z) := by
    intro x Z hx
    set d : ℝ := subsetDiam G Z
    have hd_nn : 0 ≤ d := subsetDiam_nonneg G Z
    have hprod : (Z.card : ℝ) * Real.exp (b_out * d ^ p_out - b_in * d ^ p_in) ≤ C_diam := by
      calc (Z.card : ℝ) * Real.exp (b_out * d ^ p_out - b_in * d ^ p_in)
          ≤ ((1 + Cvol) + Cvol * d ^ D) * (K_in * Real.exp (-(b_in / 2) * d ^ p_in)) :=
            mul_le_mul (card_le_one_add_of_volumeGrowth hvol hCvol hx) (hKin d hd_nn)
              (Real.exp_pos _).le (by positivity)
        _ = K_in * ((1 + Cvol) * (d ^ 0 * Real.exp (-(b_in / 2) * d ^ p_in)) +
              Cvol * (d ^ D * Real.exp (-(b_in / 2) * d ^ p_in))) := by
            rw [pow_zero, one_mul]; ring
        _ ≤ C_diam := by
            have := hM₀ d hd_nn; have := hMD d hd_nn; dsimp only [C_diam]; gcongr
    rw [div_le_div_iff₀ (stretchedExp_pos b_out p_out d) (stretchedExp_pos b_in p_in d)]
    calc (Z.card : ℝ) * stretchedExp b_in p_in d
        = (Z.card : ℝ) * Real.exp (b_out * d ^ p_out - b_in * d ^ p_in) *
            stretchedExp b_out p_out d := by
          rw [stretchedExp_def, stretchedExp_def, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ C_diam * stretchedExp b_out p_out d :=
          mul_le_mul_of_nonneg_right hprod (stretchedExp_pos b_out p_out d).le
  rw [sltInteractionNorm_def]
  simp only [Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff]
  intro z _
  rw [siteSltNorm_def]
  let N : ℕ := maxGraphDistPlusOne G
  let term : Finset L → ℕ → ℝ := fun Z k =>
    ‖shellDelta G T Z k‖ / stretchedExp b_out p_out (subsetDiam G (fatteningShell G Z k))
  have hterm_nn : ∀ Z k, 0 ≤ term Z k := fun Z k =>
    div_nonneg (norm_nonneg _) (stretchedExp_pos _ _ _).le
  have hpsi_le : ∀ U : Finset L,
      ‖telescopicInteraction G T hT U‖ ≤ ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
        ∑ k ∈ Finset.range (N + 1), if fatteningShell G Z k = U then ‖shellDelta G T Z k‖ else 0 :=
    fun U => by
      rw [telescopicInteraction_apply_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      split_ifs with h
      · exact l2_opNorm_inclusion_le _ _
      · simp
  have hsite_split :
      ∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
          ‖telescopicInteraction G T hT U‖ / stretchedExp b_out p_out (subsetDiam G U) ≤
        ∑ k ∈ Finset.range (N + 1), ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
          if z ∈ fatteningShell G Z k then term Z k else 0 := by
    calc _ ≤ ∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
              ∑ Z ∈ Finset.univ.filter Finset.Nonempty, ∑ k ∈ Finset.range (N + 1),
                if fatteningShell G Z k = U then
                  ‖shellDelta G T Z k‖ / stretchedExp b_out p_out (subsetDiam G U)
                else 0 := by
            refine Finset.sum_le_sum fun U _ =>
              (div_le_div_of_nonneg_right (hpsi_le U) (stretchedExp_pos _ _ _).le).trans_eq ?_
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun Z _ => ?_
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> simp
      _ = ∑ k ∈ Finset.range (N + 1), ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
            ∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
              if fatteningShell G Z k = U then
                ‖shellDelta G T Z k‖ / stretchedExp b_out p_out (subsetDiam G U)
              else 0 := by
            rw [Finset.sum_comm]
            have hswap : ∀ Z ∈ Finset.univ.filter (Finset.Nonempty : Finset L → Prop),
                (∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
                  ∑ k ∈ Finset.range (N + 1),
                    if fatteningShell G Z k = U then
                      ‖shellDelta G T Z k‖ / stretchedExp b_out p_out (subsetDiam G U)
                    else 0) =
                ∑ k ∈ Finset.range (N + 1),
                  ∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
                    if fatteningShell G Z k = U then
                      ‖shellDelta G T Z k‖ / stretchedExp b_out p_out (subsetDiam G U)
                    else 0 := fun _ _ => Finset.sum_comm
            rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun Z _ => ?_
            by_cases hzU : z ∈ fatteningShell G Z k
            · simp only [hzU, ite_true]
              rw [Finset.sum_eq_single (fatteningShell G Z k)]
              · simp [term]
              · intro U _ hne; exact ite_eq_right_iff.mpr fun h => absurd h.symm hne
              · intro hnot; exact False.elim (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hzU⟩))
            · simp only [hzU, ite_false]
              exact Finset.sum_eq_zero fun U hU =>
                ite_eq_right_iff.mpr fun heq => absurd (heq ▸ (Finset.mem_filter.1 hU).2) hzU
  have hzero_term :
      ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
          (if z ∈ fatteningShell G Z 0 then term Z 0 else 0) ≤
        C_T * C_diam * sltInteractionNorm G b_in p_in Φ := by
    calc _ ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
              C_T * ‖Φ Z‖ * ((Z.card : ℝ) / stretchedExp b_out p_out (subsetDiam G Z)) := by
            rw [Finset.sum_filter]; simp only [term, fatteningShell_zero]; rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun Z _ => ?_
            by_cases hZne : Z.Nonempty <;> by_cases hz : z ∈ Z
            · simp only [hZne, hz, ite_true]; rw [← mul_div_assoc]
              have h0 : ‖shellDelta G T Z 0‖ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ) :=
                (QuantumSpin.norm_expectation_le _ _).trans (hT_bound Z)
              exact div_le_div_of_nonneg_right h0 (stretchedExp_pos _ _ _).le
            · simp [hZne, hz]
            · exact False.elim (hZne ⟨z, hz⟩)
            · simp [hZne, hz]
      _ ≤ ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => z ∈ Z),
            C_T * C_diam * (‖Φ Z‖ / stretchedExp b_in p_in (subsetDiam G Z)) :=
          Finset.sum_le_sum fun Z hZ => (mul_le_mul_of_nonneg_left
            (hdiam_card (Finset.mem_filter.1 hZ).2) (mul_nonneg hCT.le (norm_nonneg _))).trans_eq
            (by ring)
      _ = C_T * C_diam * siteSltNorm G b_in p_in Φ z := by rw [siteSltNorm_def, Finset.mul_sum]
      _ ≤ C_T * C_diam * sltInteractionNorm G b_in p_in Φ :=
          mul_le_mul_of_nonneg_left (siteSltNorm_le_sltInteractionNorm G b_in p_in Φ z)
            (mul_nonneg hCT.le hCdiam_pos.le)
  have hsucc_term : ∀ m ∈ Finset.range N,
      ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
          (if z ∈ fatteningShell G Z (m + 1) then term Z (m + 1) else 0) ≤
        2 * C_T * C_diam * C_k * sltInteractionNorm G b_in p_in Φ *
          ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) := fun m _ => by
    let k : ℕ := m + 1
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
    have hdiam_pow : ∀ Z : Finset L,
        1 / stretchedExp b_out p_out (subsetDiam G (fatteningShell G Z k)) ≤
          Real.exp (b_out' * (k : ℝ) ^ p_out) / stretchedExp b_out p_out (subsetDiam G Z) :=
      fun Z => by
        have hrpow := (Real.rpow_le_rpow (subsetDiam_nonneg G _)
          (subsetDiam_fatteningShell_le G hG Z k) hpout0.le).trans
          (Real.rpow_add_le_add_rpow (subsetDiam_nonneg G Z) (by positivity)
            hpout0.le hpout1)
        have h2k := Real.mul_rpow zero_le_two (Nat.cast_nonneg k) (z := p_out)
        rw [h2k] at hrpow
        rw [one_div, stretchedExp_def, stretchedExp_def, div_eq_mul_inv,
          ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
        simp only [b_out']; nlinarith [hrpow, hbout.le]
    have hloc_shift : stretchedExp b_loc p_loc (m : ℝ) ≤
        Real.exp b_loc * Real.exp (-b_loc * (k : ℝ) ^ p_loc) := by
      have hrpow : (k : ℝ) ^ p_loc ≤ (m : ℝ) ^ p_loc + 1 := by
        rw [show (k : ℝ) = (m : ℝ) + 1 from by simp [k]]
        simpa using Real.rpow_add_le_add_rpow (Nat.cast_nonneg m) zero_le_one hploc0.le hploc1
      rw [stretchedExp_def, ← Real.exp_add, Real.exp_le_exp]; nlinarith
    have hterm_Z : ∀ {x : L} {Z : Finset L}, x ∈ Z →
        term Z k ≤ 2 * C_T * Real.exp b_loc *
            Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) *
            C_diam * (‖Φ Z‖ / stretchedExp b_in p_in (subsetDiam G Z)) := fun {x Z} hx => by
      dsimp only [term]; rw [div_eq_mul_inv, ← one_div]
      have hsd := (shellDelta_norm_succ_le G T hbloc hploc0 hCT Φ hT_bound hT_tail Z m).trans
        (mul_le_mul_of_nonneg_left hloc_shift (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
          hCT.le) (norm_nonneg _)) (Nat.cast_nonneg _)))
      calc _ ≤ (2 * C_T * ‖Φ Z‖ * (Z.card : ℝ) *
                (Real.exp b_loc * Real.exp (-b_loc * (k : ℝ) ^ p_loc))) *
                (Real.exp (b_out' * (k : ℝ) ^ p_out) / stretchedExp b_out p_out (subsetDiam G Z)) :=
              mul_le_mul hsd (hdiam_pow Z) (div_nonneg zero_le_one (stretchedExp_pos _ _ _).le)
                (by positivity)
        _ = 2 * C_T * Real.exp b_loc *
              (Real.exp (b_out' * (k : ℝ) ^ p_out) * Real.exp (-b_loc * (k : ℝ) ^ p_loc)) *
              ‖Φ Z‖ * ((Z.card : ℝ) / stretchedExp b_out p_out (subsetDiam G Z)) := by ring
        _ = 2 * C_T * Real.exp b_loc *
              Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) *
              ‖Φ Z‖ * ((Z.card : ℝ) / stretchedExp b_out p_out (subsetDiam G Z)) := by
            rw [← Real.exp_add, show b_out' * (k : ℝ) ^ p_out + -b_loc * (k : ℝ) ^ p_loc =
              b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc by ring]
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hdiam_card hx) (by positivity)).trans_eq (by ring)
    have hball_cover :
        ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
            (if z ∈ fatteningShell G Z k then term Z k else 0) ≤
          ∑ x ∈ graphBall G (k : ℝ) z,
            ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z), term Z k := by
      rw [← Finset.sum_filter]
      have hsub : (Finset.univ.filter Finset.Nonempty).filter
            (fun Z : Finset L => z ∈ fatteningShell G Z k) ⊆
          (graphBall G (k : ℝ) z).biUnion
            (fun x => Finset.univ.filter (fun Z : Finset L => x ∈ Z)) := fun Z hZ => by
        have hzmem : z ∈ fattening G Z (k : ℝ) := by
          simpa only [k, fatteningShell_succ] using (Finset.mem_filter.1 hZ).2
        obtain ⟨x, hxZ, hdist⟩ := (mem_fattening_iff G).1 hzmem
        rw [Finset.mem_biUnion]
        refine ⟨x, (mem_graphBall_iff G).2 ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxZ⟩⟩
        rw [G.dist_comm (u := z) (v := x)]; exact hdist
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hterm_nn _ _).trans
        (sum_biUnion_le_of_nonneg _ _ fun Z => hterm_nn Z k)
    have hball_sum :
        ∑ x ∈ graphBall G (k : ℝ) z,
            ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z), term Z k ≤
          ((graphBall G (k : ℝ) z).card : ℝ) *
            (2 * C_T * Real.exp b_loc *
              Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) *
              C_diam * sltInteractionNorm G b_in p_in Φ) := by
      calc _ ≤ ∑ x ∈ graphBall G (k : ℝ) z,
              ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => x ∈ Z),
                2 * C_T * Real.exp b_loc *
                  Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) *
                  C_diam * (‖Φ Z‖ / stretchedExp b_in p_in (subsetDiam G Z)) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun Z hZ =>
              hterm_Z (Finset.mem_filter.1 hZ).2
        _ = ∑ x ∈ graphBall G (k : ℝ) z, 2 * C_T * Real.exp b_loc *
              Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) *
              C_diam * siteSltNorm G b_in p_in Φ x :=
            Finset.sum_congr rfl fun x _ => by rw [siteSltNorm_def, Finset.mul_sum]
        _ ≤ ∑ _x ∈ graphBall G (k : ℝ) z, 2 * C_T * Real.exp b_loc *
              Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) *
              C_diam * sltInteractionNorm G b_in p_in Φ :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (siteSltNorm_le_sltInteractionNorm G b_in p_in Φ x)
                (by positivity)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_k := (isVolumeGrowthGraph_def G D Cvol).1 hvol z (k : ℝ) hk_pos
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hk_sq : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
    have hcancel :
        ((graphBall G (k : ℝ) z).card : ℝ) *
            Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) ≤
          2 * K_loc * (L₂ + Cvol * LD₂) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      calc ((graphBall G (k : ℝ) z).card : ℝ) *
              Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) *
              ((k : ℝ) * ((k : ℝ) + 1))
          = ((graphBall G (k : ℝ) z).card : ℝ) * ((k : ℝ) * ((k : ℝ) + 1)) *
              Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc) := by ring
        _ ≤ (1 + Cvol * (k : ℝ) ^ D) * (2 * (k : ℝ) ^ 2) *
              (K_loc * Real.exp (-(b_loc / 2) * (k : ℝ) ^ p_loc)) :=
            mul_le_mul (mul_le_mul hcard_k hk_sq (by positivity) (by positivity))
              (hKloc (k : ℝ) hk_pos.le) (Real.exp_pos _).le (by positivity)
        _ = 2 * K_loc * ((k : ℝ) ^ 2 * Real.exp (-(b_loc / 2) * (k : ℝ) ^ p_loc) +
              Cvol * ((k : ℝ) ^ (D + 2) * Real.exp (-(b_loc / 2) * (k : ℝ) ^ p_loc))) := by
            rw [pow_add]; ring
        _ ≤ 2 * K_loc * (L₂ + Cvol * LD₂) := by
            have := hL₂ (k : ℝ) hk_pos.le; have := hLD₂ (k : ℝ) hk_pos.le; gcongr
    calc _ ≤ _ := hball_cover.trans hball_sum
      _ = 2 * C_T * Real.exp b_loc * C_diam * sltInteractionNorm G b_in p_in Φ *
            (((graphBall G (k : ℝ) z).card : ℝ) *
              Real.exp (b_out' * (k : ℝ) ^ p_out - b_loc * (k : ℝ) ^ p_loc)) := by ring
      _ ≤ 2 * C_T * Real.exp b_loc * C_diam * sltInteractionNorm G b_in p_in Φ *
            (2 * K_loc * (L₂ + Cvol * LD₂) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hcancel
            (mul_nonneg (by positivity) (sltInteractionNorm_nonneg G b_in p_in Φ))
      _ = _ := by dsimp only [C_k]; ring
  calc ∑ U ∈ Finset.univ.filter (fun U : Finset L => z ∈ U),
          ‖telescopicInteraction G T hT U‖ / stretchedExp b_out p_out (subsetDiam G U)
      ≤ ∑ k ∈ Finset.range (N + 1), ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
          if z ∈ fatteningShell G Z k then term Z k else 0 := hsite_split
    _ = (∑ Z ∈ Finset.univ.filter Finset.Nonempty,
            if z ∈ fatteningShell G Z 0 then term Z 0 else 0) +
          ∑ m ∈ Finset.range N, ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
            if z ∈ fatteningShell G Z (m + 1) then term Z (m + 1) else 0 :=
        (Finset.sum_range_succ' _ N).trans (add_comm _ _)
    _ ≤ C_T * C_diam * sltInteractionNorm G b_in p_in Φ +
          ∑ m ∈ Finset.range N, 2 * C_T * C_diam * C_k * sltInteractionNorm G b_in p_in Φ *
            ((1 : ℝ) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) :=
        add_le_add hzero_term (Finset.sum_le_sum hsucc_term)
    _ = C_T * C_diam * sltInteractionNorm G b_in p_in Φ +
          2 * C_T * C_diam * C_k * sltInteractionNorm G b_in p_in Φ *
            ∑ k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        congr 2; exact Finset.sum_congr rfl fun m _ => by rw [Nat.add_comm 1 m]
    _ ≤ C_T * C_diam * sltInteractionNorm G b_in p_in Φ +
          2 * C_T * C_diam * C_k * sltInteractionNorm G b_in p_in Φ * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left (sum_Ico_one_div_mul_succ_le N)
          (mul_nonneg (by positivity) (sltInteractionNorm_nonneg G b_in p_in Φ))) _
    _ = C * sltInteractionNorm G b_in p_in Φ := by dsimp only [C]; ring

end Telescopic

/-! ### 2. Inverse Liouvillian Interaction Decomposition -/

section InverseLiouvillian

private theorem localHamiltonian_univ_eq_sum_nonempty {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) :
    Φ.localHamiltonian Finset.univ =
      ∑ Z ∈ Finset.univ.filter Finset.Nonempty,
        TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) := by
  rw [Interaction.localHamiltonian_def]
  have hbij :
      (∑ Z ∈ (Finset.univ : Finset L).powerset.attach,
        TauCeti.QuantumSpin.inclusion (Finset.mem_powerset.1 Z.2) (Φ Z.1)) =
      ∑ Z : Finset L, TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) :=
    Finset.sum_bij (fun Z _ => Z.1) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun Z _ => ⟨⟨Z, Finset.mem_powerset.2 (Finset.subset_univ Z)⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ Finset.Nonempty]
  have hzero : ∑ Z ∈ Finset.univ.filter (fun Z : Finset L => ¬Z.Nonempty),
      TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) = 0 :=
    Finset.sum_eq_zero fun Z hZ => by
      have hZe : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hZ).2
      subst hZe; simp [Φ.apply_empty]
  rw [hzero, add_zero]

private theorem integral_finset_sum_eq {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) (f : α → ℝ → E) (hf : ∀ a ∈ s, MeasureTheory.Integrable (f a)) :
    (∑ a ∈ s, ∫ t : ℝ, f a t) = ∫ t : ℝ, ∑ a ∈ s, f a t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hs : MeasureTheory.Integrable (fun t => ∑ b ∈ s, f b t) :=
        MeasureTheory.integrable_finsetSum s fun b hb => hf b (Finset.mem_insert_of_mem hb)
      simp_rw [Finset.sum_insert ha]
      rw [ih fun b hb => hf b (Finset.mem_insert_of_mem hb),
        ← MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) hs]

private theorem intervalIntegral_finset_sum_eq {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset α) (f : α → ℝ → E) (a b : ℝ)
    (hf : ∀ x ∈ s, IntervalIntegrable (f x) volume a b) :
    (∑ x ∈ s, ∫ t in a..b, f x t) = ∫ t in a..b, ∑ x ∈ s, f x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have hfun : (fun t => ∑ y ∈ s, f y t) = ∑ y ∈ s, f y := by ext t; simp
      have hs : IntervalIntegrable (fun t => ∑ y ∈ s, f y t) volume a b :=
        hfun ▸ IntervalIntegrable.sum s fun y hy => hf y (Finset.mem_insert_of_mem hy)
      simp_rw [Finset.sum_insert hx]
      rw [ih fun y hy => hf y (Finset.mem_insert_of_mem hy),
        ← intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hs]

private theorem timeDepUnitary_const_eq_exp_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (s : ℝ) :
    timeDepUnitary (fun _ => K) s 0 = NormedSpace.exp (-(Complex.I * (s : ℂ)) • K) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  let V : ℝ → Matrix ι ι ℂ := fun u => timeDepUnitary (fun _ => K) u 0
  let E : ℝ → Matrix ι ι ℂ := fun u => NormedSpace.exp (-(Complex.I * (u : ℂ)) • K)
  let h : ℝ → Matrix ι ι ℂ := fun u => (V u)ᴴ * E u
  have hE_eq : ∀ u : ℝ, E u = NormedSpace.exp (u • (-(Complex.I • K))) := fun u => by
    dsimp only [E]; congr 1; rw [← Complex.coe_smul, smul_neg, ← neg_smul, smul_smul]; congr 1; ring
  have hV_deriv : ∀ u : ℝ, HasDerivAt (fun r => (V r)ᴴ) ((V u)ᴴ * (Complex.I • K)) u :=
    fun u => hasDerivAt_timeDepUnitary_conjTranspose continuous_const (fun _ => hK) 0 u
  have hE_deriv : ∀ u : ℝ, HasDerivAt E ((-(Complex.I • K)) * E u) u := fun u => by
    simpa only [← hE_eq] using hasDerivAt_exp_smul_const' (-(Complex.I • K)) u
  have hh_deriv : ∀ u : ℝ, HasDerivAt h 0 u := fun u => by
    refine ((hV_deriv u).mul (hE_deriv u)).congr_deriv ?_; noncomm_ring
  have hh0 : h 0 = 1 := by
    simp [h, V, E, timeDepUnitary_self continuous_const (fun _ => hK) 0]
  have hhs : h s = 1 :=
    (is_const_of_deriv_eq_zero (fun u => (hh_deriv u).differentiableAt)
      (fun u => (hh_deriv u).deriv) s 0).trans hh0
  have hVV := timeDepUnitary_mul_conjTranspose_self continuous_const (fun _ => hK) s 0
  calc V s = V s * ((V s)ᴴ * E s) := by rw [show (V s)ᴴ * E s = h s from rfl, hhs, Matrix.mul_one]
    _ = (V s * (V s)ᴴ) * E s := by simp only [Matrix.mul_assoc]
    _ = E s := by rw [hVV, Matrix.one_mul]

private theorem exp_I_mul_conj_eq_timeDepHeisenberg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (s : ℝ) (W : Matrix ι ι ℂ) :
    NormedSpace.exp ((Complex.I * (s : ℂ)) • K) * W *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • K) =
      timeDepHeisenberg (fun _ => K) s 0 W := by
  have hV := timeDepUnitary_const_eq_exp_neg K hK s
  have hVs : (timeDepUnitary (fun _ => K) s 0)ᴴ =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • K) := by
    rw [hV, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hK.eq]; congr 1; simp [neg_mul]
  rw [timeDepHeisenberg_def, hVs, hV]

private theorem exp_I_mul_conj_neg_eq_timeDepHeisenberg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (s : ℝ) (W : Matrix ι ι ℂ) :
    NormedSpace.exp ((Complex.I * (s : ℂ)) • K) * W *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • K) =
      timeDepHeisenberg (fun _ => -K) (-s) 0 W := by
  rw [← exp_I_mul_conj_eq_timeDepHeisenberg (-K) hK.neg (-s) W]
  simp only [Complex.ofReal_neg, mul_neg, smul_neg, neg_smul, neg_neg]

private theorem exp_neg_tau_I_conj_eq_timeDepHeisenberg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_op : Matrix ι ι ℂ) (hS : S_op.IsHermitian) (τ : ℝ) (O : Matrix ι ι ℂ) :
    NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) * O *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op) =
      timeDepHeisenberg (fun _ => -S_op) τ 0 O := by
  rw [← exp_I_mul_conj_eq_timeDepHeisenberg (-S_op) hS.neg τ O]
  congr 2
  · rw [smul_neg, ← neg_smul]; congr 1; ring_nf
  · rw [smul_neg, neg_smul, neg_neg]; congr 1; ring

private theorem continuous_exp_I_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H W : Matrix ι ι ℂ) :
    Continuous fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * W *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • H) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  exact ((exp_continuous.comp ((continuous_const.mul Complex.continuous_ofReal).smul
    continuous_const)).mul continuous_const).mul (exp_continuous.comp
      ((continuous_const.mul Complex.continuous_ofReal).neg.smul continuous_const))

private theorem integrable_abs_mul_exp_neg_mul_rpow {c p₀ : ℝ} (hc : 0 < c) (hp₀ : 0 < p₀) :
    MeasureTheory.Integrable fun t : ℝ => |t| * Real.exp (-c * |t| ^ p₀) := by
  obtain ⟨M₁, _, hM₁⟩ := rpow_nat_mul_exp_neg_rpow_le 1 hc hp₀
  obtain ⟨M₃, _, hM₃⟩ := rpow_nat_mul_exp_neg_rpow_le 3 hc hp₀
  have hcont : Continuous fun t : ℝ => |t| * Real.exp (-c * |t| ^ p₀) :=
    continuous_abs.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr hp₀.le)))
  refine (integrable_inv_one_add_sq.const_mul (M₁ + M₃)).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg t) (Real.exp_pos _).le),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + t ^ 2)]
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have h1 := hM₁ |t| (abs_nonneg t)
  have h3 := hM₃ |t| (abs_nonneg t)
  calc |t| * Real.exp (-c * |t| ^ p₀) * (1 + t ^ 2)
      = |t| ^ 1 * Real.exp (-c * |t| ^ p₀) + |t| ^ 3 * Real.exp (-c * |t| ^ p₀) := by
        rw [hsq]; ring
    _ ≤ M₁ + M₃ := add_le_add h1 h3

private def condExpSubCLM {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    (X_r : Finset L) :
    Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ →L[ℝ]
      Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => M - TauCeti.QuantumSpin.inclusion (Finset.subset_univ X_r)
        (TauCeti.QuantumSpin.expectation (Finset.subset_univ X_r) M)
      map_add' := fun M₁ M₂ => by simp [map_add]; abel
      map_smul' := fun (r : ℝ) M => by
        simp only [RingHom.id_apply]
        rw [← Complex.coe_smul r M, map_smul, map_smul, ← smul_sub, Complex.coe_smul] }
    2 fun M => by
      have h1 := (l2_opNorm_inclusion_le (Finset.subset_univ X_r) _).trans
        (QuantumSpin.norm_expectation_le (Finset.subset_univ X_r) M)
      change ‖M - _‖ ≤ 2 * ‖M‖
      linarith [norm_sub_le M (TauCeti.QuantumSpin.inclusion (Finset.subset_univ X_r)
        (TauCeti.QuantumSpin.expectation (Finset.subset_univ X_r) M))]

private def negInteraction {L S : Type*} (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) :
    TauCeti.QuantumSpin.Interaction ℂ L S where
  toFun Z := -Φ Z
  isHermitian' Z := (Φ.isHermitian Z).neg
  apply_empty' := by simp

private theorem negInteraction_localHamiltonian {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) (Λ : Finset L) :
    (negInteraction Φ).localHamiltonian Λ = -Φ.localHamiltonian Λ := by
  simp only [Interaction.localHamiltonian_def, negInteraction, Interaction.coe_mk, map_neg,
    Finset.sum_neg_distrib]

/-- Quasi-local interaction decomposition of the inverse Liouvillian `I_{H₀, w}(Φ)` obtained by
applying `telescopicInteraction` to each local term `I_{H₀, w}(ι_Z(Φ Z))`. -/
def invLiouvillianInteraction {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] (G : SimpleGraph L)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) (w : ℝ → ℝ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) : TauCeti.QuantumSpin.Interaction ℂ L S :=
  telescopicInteraction G
    (fun Z => ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
        TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀))
    (fun Z => isHermitian_invLiouvillianMat hH₀
      (((Φ.isHermitian Z).isSelfAdjoint).map _).isHermitian w)

/-- Reconstruction of the full-lattice inverse Liouvillian `I_{H₀, w}(Φ.localHamiltonian univ)`
from `invLiouvillianInteraction`. -/
theorem localHamiltonian_invLiouvillianInteraction {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (hG : G.Connected)
    (H₀ : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hH₀ : H₀.IsHermitian) {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    {p_w : ℝ} (hpw : 0 < p_w)
    (hdecay : ∃ C > 0, ∀ t : ℝ, |w t| ≤ C * Real.exp (-|t| ^ p_w))
    (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) :
    (invLiouvillianInteraction G H₀ hH₀ w Φ).localHamiltonian Finset.univ =
      ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
          (Φ.localHamiltonian Finset.univ) *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀) := by
  rw [invLiouvillianInteraction, localHamiltonian_telescopicInteraction G hG]
  rw [integral_finset_sum_eq (Finset.univ.filter Finset.Nonempty) _ fun Z _ =>
    integrable_invLiouvillian_integrand hH₀ _ hw_int hpw hdecay]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Finset.smul_sum, intervalIntegral_finset_sum_eq (Finset.univ.filter Finset.Nonempty) _ 0 t
    fun Z _ => (continuous_exp_I_conj H₀ _).intervalIntegrable 0 t]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [localHamiltonian_univ_eq_sum_nonempty, Finset.mul_sum, Finset.sum_mul]

private lemma norm_exp_I_mul_hermitian_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H)‖ ≤ 1 := by
  let A : Matrix ι ι ℂ := NormedSpace.exp ((Complex.I * (s : ℂ)) • H)
  have hAstar : Aᴴ = NormedSpace.exp (-((Complex.I * (s : ℂ)) • H)) := by
    dsimp [A]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, ← neg_smul]
    congr 1; ring_nf
  have hsq : ‖A‖ * ‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self A, hAstar, Matrix.exp_neg_mul_exp]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg A]

private lemma norm_exp_neg_I_mul_hermitian_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)‖ ≤ 1 := by
  simpa [neg_mul] using norm_exp_I_mul_hermitian_le_one hH (-s)

private theorem invLiouvillian_tail_bound {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] (G : SimpleGraph L) (hG : G.Connected)
    {D : ℕ} {Cvol b₀ p₀ Cint₀ p_loc q Cw v₀ b_loc K₀ Iw Iq C_T : ℝ}
    (hvol : IsVolumeGrowthGraph G D Cvol) (hCvol : 0 ≤ Cvol) (hb₀ : 0 < b₀) (hp₀0 : 0 < p₀)
    (hp₀1 : p₀ ≤ 1) (hCint₀ : 0 < Cint₀) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hCw_pos : 0 < Cw)
    (hv₀_eq : v₀ = stretchedExpVelocity D Cvol b₀ (b₀ / 2) p₀ p₀ Cint₀)
    (hv₀_pos : 0 < v₀) (hbloc_eq : b_loc = (1 / 2) * (b₀ / (4 * v₀)) ^ q)
    (hpq : p₀ * q = p_loc) (hK₀_pos : 0 < K₀)
    (hK₀ : ∀ r : ℝ, 0 ≤ r →
      Real.exp (b_loc * r ^ p_loc - (b₀ / 4) * r ^ p₀) ≤ K₀ * Real.exp (-((b₀ / 4) / 2) * r ^ p₀))
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hCw : ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q))
    (hIw_int : MeasureTheory.Integrable fun t : ℝ => |w t| * |t|)
    (hIq_int : MeasureTheory.Integrable fun t : ℝ => |t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q))
    (hIw_eq : Iw = ∫ t : ℝ, |w t| * |t|)
    (hIq_eq : Iq = ∫ t : ℝ, |t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q))
    (hCT_le : 2 * K₀ * Iw + 2 * Cw * Iq ≤ C_T)
    (Φ₀ Φ : TauCeti.QuantumSpin.Interaction ℂ L S) (hΦ₀ : sltInteractionNorm G b₀ p₀ Φ₀ ≤ Cint₀)
    (Z : Finset L) {r : ℝ} (hr : 0 < r) :
    let H₀ := Φ₀.localHamiltonian Finset.univ
    let T_Z := ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
        TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)
    ‖T_Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G Z r))
      (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fattening G Z r)) T_Z)‖ ≤
      C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc r := by
  intro H₀ T_Z
  have hH₀ : H₀.IsHermitian := Φ₀.isHermitian_localHamiltonian Finset.univ
  let α : ℝ → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ := fun s =>
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
      TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
      NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)
  by_cases hZe : Z.Nonempty
  · have hZ1 : (1 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hZe.card_pos
    let P := condExpSubCLM (L := L) (S := S) (fattening G Z r)
    have hInt : MeasureTheory.Integrable fun t : ℝ => (w t : ℂ) • ∫ s in (0 : ℝ)..t, α s :=
      integrable_invLiouvillian_integrand hH₀ _ hw_int hq.1 ⟨Cw, hCw_pos, hCw⟩
    have hPT : T_Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G Z r))
          (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fattening G Z r)) T_Z) =
        ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t, P (α s) := by
      change P T_Z = _
      rw [← P.integral_comp_comm hInt]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Complex.coe_smul, map_smul,
        ← P.intervalIntegral_comp_comm ((continuous_exp_I_conj H₀ _).intervalIntegrable 0 t),
        Complex.coe_smul]
    let Tr : ℝ := (b₀ / (4 * v₀)) * r ^ p₀
    have hTr_pos : 0 < Tr := by positivity
    have hW_slt : ∀ x : L, ∑ Z' ∈ Finset.univ.filter (fun Z' : Finset L => x ∈ Z'),
        ‖Φ₀ Z'‖ / stretchedExp b₀ p₀ (subsetDiam G Z') ≤ Cint₀ := fun x => by
      rw [← siteSltNorm_def]; exact (siteSltNorm_le_sltInteractionNorm G b₀ p₀ Φ₀ x).trans hΦ₀
    have hP_bd_all : ∀ s : ℝ, ‖P (α s)‖ ≤ 2 * ‖Φ Z‖ * (Z.card : ℝ) := fun s => by
      have h1 := P.le_opNorm (α s)
      have hP_norm : ‖P‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ zero_le_two _
      have hα : ‖α s‖ ≤ ‖Φ Z‖ := by
        dsimp only [α]
        calc ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
                TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
                NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)‖
            ≤ ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀)‖ *
                ‖TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z)‖ *
                ‖NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖Φ Z‖ * 1 := by
              gcongr
              · exact norm_exp_I_mul_hermitian_le_one hH₀ s
              · exact l2_opNorm_inclusion_le _ _
              · exact norm_exp_neg_I_mul_hermitian_le_one hH₀ s
          _ = ‖Φ Z‖ := by ring
      exact (h1.trans (mul_le_mul hP_norm hα (norm_nonneg _) zero_le_two)).trans
        (le_mul_of_one_le_right (mul_nonneg zero_le_two (norm_nonneg _)) hZ1)
    have hP_bd_short : ∀ s : ℝ, |s| ≤ Tr →
        ‖P (α s)‖ ≤ 2 * ‖Φ Z‖ * (Z.card : ℝ) * Real.exp (-(b₀ / 4) * r ^ p₀) := fun s hs => by
      by_cases hs0 : 0 ≤ s
      · dsimp only [α]; rw [exp_I_mul_conj_eq_timeDepHeisenberg H₀ hH₀ s]
        have hlr := l2_opNorm_sub_condExp_timeDepHeisenberg_le (L := L) (S := S) G hG hvol hCvol
          hb₀ (half_pos hb₀) hp₀0 le_rfl hp₀1 (Or.inr (half_lt_self hb₀)) hCint₀ (fun _ => Φ₀)
          (fun _ => continuous_const) hs0 (fun Z' => ‖Φ₀ Z'‖) (fun _ => norm_nonneg _)
          (fun _ _ _ => le_rfl) hW_slt (Finset.subset_univ Z) (Φ Z) hr
        have hv : v₀ * (s - 0) ≤ (b₀ / 4) * r ^ p₀ := by
          rw [sub_zero]
          calc v₀ * s ≤ v₀ * Tr := mul_le_mul_of_nonneg_left ((le_abs_self s).trans hs) hv₀_pos.le
            _ = (b₀ / 4) * r ^ p₀ := by dsimp only [Tr]; field_simp [hv₀_pos.ne']
        refine hlr.trans ?_; rw [← hv₀_eq, mul_assoc, ← Real.exp_add]; gcongr; linarith
      · push Not at hs0; have hs0' : 0 ≤ -s := by linarith
        dsimp only [α]; rw [exp_I_mul_conj_neg_eq_timeDepHeisenberg H₀ hH₀ s]
        have hlr := l2_opNorm_sub_condExp_timeDepHeisenberg_le (L := L) (S := S) G hG hvol hCvol
          hb₀ (half_pos hb₀) hp₀0 le_rfl hp₀1 (Or.inr (half_lt_self hb₀)) hCint₀
          (fun _ => negInteraction Φ₀) (fun _ => continuous_const) hs0' (fun Z' => ‖Φ₀ Z'‖)
          (fun _ => norm_nonneg _) (fun _ _ Z' => by change ‖-Φ₀ Z'‖ ≤ ‖Φ₀ Z'‖; rw [norm_neg])
          hW_slt (Finset.subset_univ Z) (Φ Z) hr
        simp_rw [negInteraction_localHamiltonian] at hlr
        have hv : v₀ * (-s - 0) ≤ (b₀ / 4) * r ^ p₀ := by
          rw [sub_zero]
          have hle : v₀ * (-s) ≤ v₀ * Tr :=
            mul_le_mul_of_nonneg_left ((neg_le_abs s).trans hs) hv₀_pos.le
          calc v₀ * (-s) ≤ v₀ * Tr := hle
            _ = (b₀ / 4) * r ^ p₀ := by dsimp only [Tr]; field_simp [hv₀_pos.ne']
        refine hlr.trans ?_; rw [← hv₀_eq, mul_assoc, ← Real.exp_add]; gcongr; linarith
    have hTr_pow : (1 / 2 : ℝ) * Tr ^ q = b_loc * r ^ p_loc := by
      rw [hbloc_eq]; dsimp only [Tr]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
        hpq]; ring
    have hK₀_r : Real.exp (-(b₀ / 4) * r ^ p₀) ≤ K₀ * stretchedExp b_loc p_loc r := by
      rw [stretchedExp_def]
      calc Real.exp (-(b₀ / 4) * r ^ p₀)
          = Real.exp (b_loc * r ^ p_loc - (b₀ / 4) * r ^ p₀) * Real.exp (-b_loc * r ^ p_loc) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ (K₀ * Real.exp (-((b₀ / 4) / 2) * r ^ p₀)) * Real.exp (-b_loc * r ^ p_loc) :=
            mul_le_mul_of_nonneg_right (hK₀ r hr.le) (Real.exp_pos _).le
        _ ≤ (K₀ * 1) * Real.exp (-b_loc * r ^ p_loc) := by
            gcongr; rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
              (Real.rpow_nonneg hr.le _)
        _ = K₀ * Real.exp (-b_loc * r ^ p_loc) := by ring
    have hint_t : ∀ t : ℝ, ‖(w t : ℂ) • ∫ s in (0 : ℝ)..t, P (α s)‖ ≤
        (2 * ‖Φ Z‖ * (Z.card : ℝ) * K₀ * stretchedExp b_loc p_loc r) * (|w t| * |t|) +
          (2 * ‖Φ Z‖ * (Z.card : ℝ) * Cw * stretchedExp b_loc p_loc r) *
            (|t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q)) := fun t => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      by_cases ht : |t| ≤ Tr
      · have hs_bd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
            ‖P (α s)‖ ≤ 2 * ‖Φ Z‖ * (Z.card : ℝ) * Real.exp (-(b₀ / 4) * r ^ p₀) :=
          fun s hs => hP_bd_short s <| by
            rcases Set.mem_uIoc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (abs_of_pos h1 ▸ h2).trans ((le_abs_self t).trans ht)
            · rw [abs_of_nonpos h2]
              have hnt : |t| = -t := abs_of_neg (h1.trans_le h2)
              linarith
        have hint_norm : ‖∫ s in (0 : ℝ)..t, P (α s)‖ ≤
            2 * ‖Φ Z‖ * (Z.card : ℝ) * Real.exp (-(b₀ / 4) * r ^ p₀) * |t| :=
          (intervalIntegral.norm_integral_le_of_norm_le_const hs_bd).trans_eq (by rw [sub_zero])
        have h1 : |w t| * ‖∫ s in (0 : ℝ)..t, P (α s)‖ ≤
            (2 * ‖Φ Z‖ * (Z.card : ℝ) * K₀ * stretchedExp b_loc p_loc r) * (|w t| * |t|) := by
          calc _ ≤ |w t| * (2 * ‖Φ Z‖ * (Z.card : ℝ) * Real.exp (-(b₀ / 4) * r ^ p₀) * |t|) :=
                mul_le_mul_of_nonneg_left hint_norm (abs_nonneg _)
            _ ≤ |w t| * (2 * ‖Φ Z‖ * (Z.card : ℝ) * (K₀ * stretchedExp b_loc p_loc r) * |t|) := by
                gcongr
            _ = _ := by ring
        have h2 : 0 ≤ (2 * ‖Φ Z‖ * (Z.card : ℝ) * Cw * stretchedExp b_loc p_loc r) *
            (|t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
            (Nat.cast_nonneg _)) hCw_pos.le) (stretchedExp_pos _ _ _).le)
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        linarith
      · push Not at ht
        have hs_bd : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖P (α s)‖ ≤ 2 * ‖Φ Z‖ * (Z.card : ℝ) :=
          fun s _ => hP_bd_all s
        have hint_norm : ‖∫ s in (0 : ℝ)..t, P (α s)‖ ≤ 2 * ‖Φ Z‖ * (Z.card : ℝ) * |t| :=
          (intervalIntegral.norm_integral_le_of_norm_le_const hs_bd).trans_eq (by rw [sub_zero])
        have hpow : Tr ^ q ≤ |t| ^ q := Real.rpow_le_rpow hTr_pos.le ht.le hq.1.le
        have hexp_split : Real.exp (-|t| ^ q) ≤
            stretchedExp b_loc p_loc r * Real.exp (-(1 / 2 : ℝ) * |t| ^ q) := by
          rw [stretchedExp_def, ← Real.exp_add, Real.exp_le_exp]; linarith [hTr_pow, hpow]
        have h1 : |w t| * ‖∫ s in (0 : ℝ)..t, P (α s)‖ ≤
            (2 * ‖Φ Z‖ * (Z.card : ℝ) * Cw * stretchedExp b_loc p_loc r) *
              (|t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q)) := by
          calc _ ≤ (Cw * Real.exp (-|t| ^ q)) * (2 * ‖Φ Z‖ * (Z.card : ℝ) * |t|) :=
                mul_le_mul (hCw t) hint_norm (norm_nonneg _)
                  (mul_nonneg hCw_pos.le (Real.exp_pos _).le)
            _ ≤ (Cw * (stretchedExp b_loc p_loc r * Real.exp (-(1 / 2 : ℝ) * |t| ^ q))) *
                  (2 * ‖Φ Z‖ * (Z.card : ℝ) * |t|) := by gcongr
            _ = _ := by ring
        have h2 : 0 ≤ (2 * ‖Φ Z‖ * (Z.card : ℝ) * K₀ * stretchedExp b_loc p_loc r) *
            (|w t| * |t|) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
            (Nat.cast_nonneg _)) hK₀_pos.le) (stretchedExp_pos _ _ _).le)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        linarith
    rw [hPT]
    calc ‖∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t, P (α s)‖
        ≤ ∫ t : ℝ, ‖(w t : ℂ) • ∫ s in (0 : ℝ)..t, P (α s)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, ((2 * ‖Φ Z‖ * (Z.card : ℝ) * K₀ * stretchedExp b_loc p_loc r) * (|w t| * |t|) +
            (2 * ‖Φ Z‖ * (Z.card : ℝ) * Cw * stretchedExp b_loc p_loc r) *
              (|t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q))) :=
          MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((hIw_int.const_mul _).add (hIq_int.const_mul _)) (Filter.Eventually.of_forall hint_t)
      _ = (2 * K₀ * Iw + 2 * Cw * Iq) * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc r := by
          rw [MeasureTheory.integral_add (hIw_int.const_mul _) (hIq_int.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, ← hIw_eq,
            ← hIq_eq]; ring
      _ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc r := by
          gcongr; exact (stretchedExp_pos _ _ _).le
  · have hZ0 : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hZe; subst hZ0
    dsimp only [T_Z]; rw [Φ.apply_empty, map_zero]; simp

/-- Volume-independent `(b_out, p_out)`-SLT norm bound for `invLiouvillianInteraction` generated
by a `(b₀, p₀)`-SLT interaction `Φ₀`. -/
theorem sltInteractionNorm_invLiouvillianInteraction_le.{u, v}
    {D : ℕ} {Cvol b₀ p₀ Cint₀ b_in p_in b_out p_out : ℝ}
    (hCvol : 0 ≤ Cvol) (hb₀ : 0 < b₀) (hp₀0 : 0 < p₀) (hp₀1 : p₀ ≤ 1) (hCint₀ : 0 < Cint₀)
    (hbin : 0 < b_in) (hpin0 : 0 < p_in) (hpin1 : p_in ≤ 1)
    (hbout : 0 < b_out) (hpout0 : 0 < p_out) (hpout_0 : p_out < p₀) (hpout_in : p_out < p_in)
    {w : ℝ → ℝ} (hw_int : MeasureTheory.Integrable w)
    (hw_decay : ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∃ Cw > 0, ∀ t : ℝ, |w t| ≤ Cw * Real.exp (-|t| ^ q)) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ₀ Φ : TauCeti.QuantumSpin.Interaction ℂ L S),
        sltInteractionNorm G b₀ p₀ Φ₀ ≤ Cint₀ →
        sltInteractionNorm G b_out p_out
          (invLiouvillianInteraction G (Φ₀.localHamiltonian Finset.univ)
            (Φ₀.isHermitian_localHamiltonian Finset.univ) w Φ) ≤
          C * sltInteractionNorm G b_in p_in Φ := by
  let p_loc : ℝ := (p_out + min p₀ p_in) / 2
  have hpout_min : p_out < min p₀ p_in := lt_min hpout_0 hpout_in
  have hploc0 : 0 < p_loc := by dsimp only [p_loc]; linarith
  have hpout_loc : p_out < p_loc := by dsimp only [p_loc]; linarith
  have hploc_p0 : p_loc < p₀ := (by dsimp only [p_loc]; linarith : p_loc < min p₀ p_in).trans_le
    (min_le_left _ _)
  have hploc1 : p_loc ≤ 1 := hploc_p0.le.trans hp₀1
  let q : ℝ := p_loc / p₀
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hploc0 hp₀0, (div_lt_one hp₀0).2 hploc_p0⟩
  obtain ⟨Cw, hCw_pos, hCw⟩ := hw_decay q hq
  let v₀ : ℝ := stretchedExpVelocity D Cvol b₀ (b₀ / 2) p₀ p₀ Cint₀
  have hv₀_pos : 0 < v₀ := stretchedExpVelocity_pos hCvol hb₀ (Or.inr (half_lt_self hb₀)) hCint₀
  let b_loc : ℝ := (1 / 2) * (b₀ / (4 * v₀)) ^ q
  have hbloc : 0 < b_loc := by positivity
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exp_stretched_diff_const hbloc.le (by positivity : 0 < b₀ / 4)
    hploc0 hploc_p0
  let Iw : ℝ := ∫ t : ℝ, |w t| * |t|
  let Iq : ℝ := ∫ t : ℝ, |t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q)
  have hIw_int : MeasureTheory.Integrable fun t : ℝ => |w t| * |t| := by
    refine ((integrable_abs_mul_exp_neg_mul_rpow zero_lt_one hq.1).const_mul Cw).mono'
      ((hw_int.norm.aestronglyMeasurable).mul continuous_abs.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    simpa [one_mul, mul_comm |t|, mul_assoc] using mul_le_mul_of_nonneg_right (hCw t) (abs_nonneg t)
  have hIq_int : MeasureTheory.Integrable fun t : ℝ => |t| * Real.exp (-(1 / 2 : ℝ) * |t| ^ q) :=
    integrable_abs_mul_exp_neg_mul_rpow (by positivity) hq.1
  let C_T : ℝ := 1 + max Iw (2 * K₀ * Iw + 2 * Cw * Iq)
  have hIw_nn : 0 ≤ Iw := MeasureTheory.integral_nonneg fun t => mul_nonneg (abs_nonneg _)
    (abs_nonneg _)
  have hCT : 0 < C_T := by positivity
  obtain ⟨C, hC_pos, htel⟩ := sltInteractionNorm_telescopicInteraction_le.{u, v}
    (D := D) hCvol hbin hpin0 hpin1 hbloc hploc0 hploc1 hbout hpout0 hpout_in hpout_loc hCT
  refine ⟨C, hC_pos, fun {L} {S} _ _ _ _ _ _ G hG hvol Φ₀ Φ hΦ₀ => ?_⟩
  let H₀ := Φ₀.localHamiltonian Finset.univ
  have hH₀ : H₀.IsHermitian := Φ₀.isHermitian_localHamiltonian Finset.univ
  let T : Finset L → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ := fun Z =>
    ∫ t : ℝ, (w t : ℂ) • ∫ s in (0 : ℝ)..t,
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
        TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)
  have hT_bound : ∀ Z, ‖T Z‖ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ) := fun Z => by
    by_cases hZe : Z.Nonempty
    · have hZ1 : (1 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hZe.card_pos
      have hinner : ∀ t : ℝ, ‖∫ s in (0 : ℝ)..t,
          NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
            TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
            NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)‖ ≤ ‖Φ Z‖ * |t| := fun t => by
        have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
            ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
              TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
              NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)‖ ≤ ‖Φ Z‖ := fun s _ => by
          rw [exp_I_mul_conj_eq_timeDepHeisenberg H₀ hH₀ s,
            l2_opNorm_timeDepHeisenberg continuous_const (fun _ => hH₀)]
          exact l2_opNorm_inclusion_le _ _
        exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq (by rw [sub_zero])
      have houter : ‖T Z‖ ≤ ‖Φ Z‖ * Iw := by
        calc ‖T Z‖ ≤ ∫ t : ℝ, ‖(w t : ℂ) • ∫ s in (0 : ℝ)..t,
              NormedSpace.exp ((Complex.I * (s : ℂ)) • H₀) *
                TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
                NormedSpace.exp (-(Complex.I * (s : ℂ)) • H₀)‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, ‖Φ Z‖ * (|w t| * |t|) :=
              MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (hIw_int.const_mul ‖Φ Z‖) (Filter.Eventually.of_forall fun t => by
                  dsimp only; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                  exact (mul_le_mul_of_nonneg_left (hinner t) (abs_nonneg _)).trans_eq (by ring))
          _ = ‖Φ Z‖ * Iw := MeasureTheory.integral_const_mul _ _
      have hIw_le : Iw ≤ C_T := by
        dsimp only [C_T]; linarith [le_max_left Iw (2 * K₀ * Iw + 2 * Cw * Iq)]
      calc ‖T Z‖ ≤ ‖Φ Z‖ * Iw := houter
        _ ≤ C_T * ‖Φ Z‖ * 1 := by
            rw [mul_one, mul_comm C_T]; exact mul_le_mul_of_nonneg_left hIw_le (norm_nonneg _)
        _ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ) :=
            mul_le_mul_of_nonneg_left hZ1 (mul_nonneg hCT.le (norm_nonneg _))
    · have hZ0 : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hZe; subst hZ0
      simp [T, Φ.apply_empty]
  have hT_tail : ∀ Z (r : ℝ), 0 < r →
      ‖T Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G Z r))
        (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fattening G Z r)) (T Z))‖ ≤
        C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp b_loc p_loc r := fun Z r hr =>
    invLiouvillian_tail_bound G hG hvol hCvol hb₀ hp₀0 hp₀1 hCint₀ hq hCw_pos rfl hv₀_pos rfl
      (by dsimp only [q]; field_simp [hp₀0.ne']) hK₀_pos hK₀ hw_int hCw hIw_int hIq_int rfl rfl
      (by dsimp only [C_T]; linarith [le_max_right Iw (2 * K₀ * Iw + 2 * Cw * Iq)]) Φ₀ Φ hΦ₀ Z hr
  exact htel G hG hvol Φ T _ hT_bound hT_tail

end InverseLiouvillian

/-! ### 3. Unit-Interval Unitary Conjugation Average Decomposition -/

section ConjugationAverage

/-- Unit-interval weighted unitary conjugation average
`∫ τ in 0..1, φ(τ) exp(-i τ S_op) O exp(i τ S_op)`. -/
@[expose] def conjAvgMat {ι : Type*} [Fintype ι] [DecidableEq ι] (S_op : Matrix ι ι ℂ) (φ : ℝ → ℝ)
    (O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ τ in (0 : ℝ)..1, (φ τ : ℂ) •
    (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) * O *
      NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op))

/-- `conjAvgMat S_op φ` vanishes on the zero observable. -/
@[simp]
theorem conjAvgMat_zero_op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_op : Matrix ι ι ℂ) (φ : ℝ → ℝ) : conjAvgMat S_op φ 0 = 0 := by
  simp [conjAvgMat]

/-- Complex scalar homogeneity of `conjAvgMat S_op φ` in the observable `O`. -/
@[simp]
theorem conjAvgMat_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_op : Matrix ι ι ℂ) (φ : ℝ → ℝ) (c : ℂ) (O : Matrix ι ι ℂ) :
    conjAvgMat S_op φ (c • O) = c • conjAvgMat S_op φ O := by
  dsimp only [conjAvgMat]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_comm (φ τ : ℂ) c]

private def conjTransposeLI (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₗᵢ[ℝ] Matrix ι ι ℂ where
  toFun A := Aᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' r A := by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
  norm_map' := Matrix.l2_opNorm_conjTranspose

/-- `conjAvgMat S_op φ O` is Hermitian whenever `S_op` and `O` are Hermitian. -/
theorem isHermitian_conjAvgMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_op O : Matrix ι ι ℂ} (hS : S_op.IsHermitian) (hO : O.IsHermitian) (φ : ℝ → ℝ) :
    (conjAvgMat S_op φ O).IsHermitian := by
  change conjTransposeLI ι (conjAvgMat S_op φ O) = conjAvgMat S_op φ O
  dsimp only [conjAvgMat]
  rw [← (conjTransposeLI ι).intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  change ((φ τ : ℂ) • (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) * O *
    NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op)))ᴴ = _
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, hO.eq]
  have h1 : (NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op))ᴴ =
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hS.eq]; congr 1; simp [neg_mul]
  have h2 : (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op))ᴴ =
      NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hS.eq]; congr 1; simp [neg_mul]
  rw [h1, h2]

/-- Quasi-local interaction decomposition of `conjAvgMat S_op φ` applied to `Φ.localHamiltonian`. -/
def conjAvgInteraction {L S : Type*} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    (G : SimpleGraph L)
    (S_op : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hS : S_op.IsHermitian) (φ : ℝ → ℝ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) : TauCeti.QuantumSpin.Interaction ℂ L S :=
  telescopicInteraction G
    (fun Z => conjAvgMat S_op φ (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z)))
    (fun Z => isHermitian_conjAvgMat hS (((Φ.isHermitian Z).isSelfAdjoint).map _).isHermitian φ)

private theorem continuous_conjAvg_integrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_op : Matrix ι ι ℂ) {φ : ℝ → ℝ} (hφ : Continuous φ) (O : Matrix ι ι ℂ) :
    Continuous fun τ : ℝ => (φ τ : ℂ) •
      (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) * O *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op)) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  have h1 : Continuous fun τ : ℝ => NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) :=
    exp_continuous.comp ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
  have h2 : Continuous fun τ : ℝ => NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op) :=
    exp_continuous.comp ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)
  exact (Complex.continuous_ofReal.comp hφ).smul ((h1.mul continuous_const).mul h2)

/-- Additivity of `conjAvgMat S_op φ` in the observable `O` when `φ` is continuous. -/
theorem conjAvgMat_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_op : Matrix ι ι ℂ) {φ : ℝ → ℝ} (hφ : Continuous φ) (O₁ O₂ : Matrix ι ι ℂ) :
    conjAvgMat S_op φ (O₁ + O₂) = conjAvgMat S_op φ O₁ + conjAvgMat S_op φ O₂ := by
  dsimp only [conjAvgMat]
  have h1 : IntervalIntegrable (fun τ : ℝ => (φ τ : ℂ) •
      (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) * O₁ *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op))) volume 0 1 :=
    (continuous_conjAvg_integrand S_op hφ O₁).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun τ : ℝ => (φ τ : ℂ) •
      (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) * O₂ *
        NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op))) volume 0 1 :=
    (continuous_conjAvg_integrand S_op hφ O₂).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [mul_add, add_mul, smul_add]

/-- Reconstruction of `conjAvgMat S_op φ (Φ.localHamiltonian Finset.univ)` from
`conjAvgInteraction`. -/
theorem localHamiltonian_conjAvgInteraction {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (G : SimpleGraph L) (hG : G.Connected)
    (S_op : Matrix (↥(Finset.univ : Finset L) → S) (↥(Finset.univ : Finset L) → S) ℂ)
    (hS : S_op.IsHermitian) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (Φ : TauCeti.QuantumSpin.Interaction ℂ L S) :
    (conjAvgInteraction G S_op hS φ Φ).localHamiltonian Finset.univ =
      conjAvgMat S_op φ (Φ.localHamiltonian Finset.univ) := by
  rw [conjAvgInteraction, localHamiltonian_telescopicInteraction G hG]
  dsimp only [conjAvgMat]
  rw [intervalIntegral_finset_sum_eq (Finset.univ.filter Finset.Nonempty) _ 0 1 fun Z _ =>
    (continuous_conjAvg_integrand S_op hφ _).intervalIntegrable 0 1]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  rw [← Finset.smul_sum, localHamiltonian_univ_eq_sum_nonempty, Finset.mul_sum, Finset.sum_mul]

/-- Parameter continuity of `u ↦ conjAvgMat (S_op u) φ (O u)` for continuous `S_op`, `O`, `φ`. -/
theorem continuous_conjAvgMat_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_op O : ℝ → Matrix ι ι ℂ} (hS : Continuous S_op) (hO : Continuous O)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun u : ℝ => conjAvgMat (S_op u) φ (O u) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℝ _
  have hF : Continuous fun p : ℝ × ℝ => ((p.2 : ℂ) * Complex.I) • S_op p.1 :=
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).smul
      (hS.comp continuous_fst)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((Complex.continuous_ofReal.comp (hφ.comp continuous_snd)).smul
      (((exp_continuous.comp (by simpa [neg_smul, neg_mul] using hF.neg)).mul
        (hO.comp continuous_fst)).mul (exp_continuous.comp hF))) 0 1

/-- Volume-independent `(b_out, p_out)`-SLT norm bound for `conjAvgInteraction` generated by a
`(b_S, p_S)`-SLT interaction `Φ_S`. -/
theorem sltInteractionNorm_conjAvgInteraction_le.{u, v}
    {D : ℕ} {Cvol b_S p_S C_S b_in p_in b_out p_out C_φ : ℝ}
    (hCvol : 0 ≤ Cvol) (hbS : 0 < b_S) (hpS0 : 0 < p_S) (hpS1 : p_S ≤ 1) (hCS : 0 < C_S)
    (hbin : 0 < b_in) (hpin0 : 0 < p_in) (hpin1 : p_in ≤ 1)
    (hbout : 0 < b_out) (hpout0 : 0 < p_out) (hpout_S : p_out < p_S) (hpout_in : p_out < p_in)
    (hCφ : 0 < C_φ) :
    ∃ C > 0, ∀ {L : Type u} {S : Type v} [Fintype L] [DecidableEq L] [Nonempty L]
      [Fintype S] [DecidableEq S] [Nonempty S] (G : SimpleGraph L),
      G.Connected → IsVolumeGrowthGraph G D Cvol →
      ∀ (Φ_S Φ : TauCeti.QuantumSpin.Interaction ℂ L S) (φ : ℝ → ℝ),
        sltInteractionNorm G b_S p_S Φ_S ≤ C_S →
        Continuous φ →
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, |φ τ| ≤ C_φ) →
        sltInteractionNorm G b_out p_out
          (conjAvgInteraction G (Φ_S.localHamiltonian Finset.univ)
            (Φ_S.isHermitian_localHamiltonian Finset.univ) φ Φ) ≤
          C * sltInteractionNorm G b_in p_in Φ := by
  let v_S : ℝ := stretchedExpVelocity D Cvol b_S (b_S / 2) p_S p_S C_S
  have hvS_pos : 0 < v_S := stretchedExpVelocity_pos hCvol hbS (Or.inr (half_lt_self hbS)) hCS
  let C_T : ℝ := 2 * C_φ * Real.exp v_S
  have hCT : 0 < C_T := by positivity
  obtain ⟨C, hC_pos, htel⟩ := sltInteractionNorm_telescopicInteraction_le.{u, v}
    (D := D) hCvol hbin hpin0 hpin1 (half_pos hbS) hpS0 hpS1 hbout hpout0 hpout_in hpout_S hCT
  refine ⟨C, hC_pos, fun {L} {S} _ _ _ _ _ _ G hG hvol Φ_S Φ φ hΦ_S hφ hφ_bd => ?_⟩
  let S_op := Φ_S.localHamiltonian Finset.univ
  have hS : S_op.IsHermitian := Φ_S.isHermitian_localHamiltonian Finset.univ
  let T : Finset L → Matrix (↥(Finset.univ : Finset L) → S)
      (↥(Finset.univ : Finset L) → S) ℂ := fun Z =>
    conjAvgMat S_op φ (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z))
  have hT_bound : ∀ Z, ‖T Z‖ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ) := fun Z => by
    by_cases hZe : Z.Nonempty
    · have hZ1 : (1 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hZe.card_pos
      have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖(φ τ : ℂ) •
          (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) *
            TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
            NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op))‖ ≤ C_φ * ‖Φ Z‖ := fun τ hτ => by
        rw [Set.uIoc_of_le zero_le_one] at hτ
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          exp_neg_tau_I_conj_eq_timeDepHeisenberg S_op hS τ,
          l2_opNorm_timeDepHeisenberg continuous_const (fun _ => hS.neg)]
        exact mul_le_mul (hφ_bd τ ⟨hτ.1.le, hτ.2⟩) (l2_opNorm_inclusion_le _ _)
          (norm_nonneg _) hCφ.le
      have hint : ‖T Z‖ ≤ C_φ * ‖Φ Z‖ := by
        simpa [T, conjAvgMat] using
          (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
            (by rw [sub_zero, abs_one, mul_one])
      have hCφ_le : C_φ ≤ C_T := by
        have h1 : (1 : ℝ) ≤ Real.exp v_S := Real.one_le_exp hvS_pos.le
        dsimp only [C_T]; nlinarith
      calc ‖T Z‖ ≤ C_φ * ‖Φ Z‖ := hint
        _ ≤ C_T * ‖Φ Z‖ * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hCφ_le (norm_nonneg _)
        _ ≤ C_T * ‖Φ Z‖ * (Z.card : ℝ) :=
            mul_le_mul_of_nonneg_left hZ1 (mul_nonneg hCT.le (norm_nonneg _))
    · have hZ0 : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hZe; subst hZ0
      simp [T, conjAvgMat, Φ.apply_empty]
  have hT_tail : ∀ Z (r : ℝ), 0 < r →
      ‖T Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G Z r))
        (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fattening G Z r)) (T Z))‖ ≤
        C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp (b_S / 2) p_S r := fun Z r hr => by
    by_cases hZe : Z.Nonempty
    · let P := condExpSubCLM (L := L) (S := S) (fattening G Z r)
      have hPT : T Z - TauCeti.QuantumSpin.inclusion (Finset.subset_univ (fattening G Z r))
            (TauCeti.QuantumSpin.expectation (Finset.subset_univ (fattening G Z r)) (T Z)) =
          ∫ τ in (0 : ℝ)..1, (φ τ : ℂ) •
            P (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) *
              TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
              NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op)) := by
        change P (T Z) = _; dsimp only [T, conjAvgMat]
        rw [← P.intervalIntegral_comp_comm
          ((continuous_conjAvg_integrand S_op hφ _).intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [Complex.coe_smul, map_smul, Complex.coe_smul]
      have hW_slt : ∀ x : L, ∑ Z' ∈ Finset.univ.filter (fun Z' : Finset L => x ∈ Z'),
          ‖Φ_S Z'‖ / stretchedExp b_S p_S (subsetDiam G Z') ≤ C_S := fun x => by
        rw [← siteSltNorm_def]; exact (siteSltNorm_le_sltInteractionNorm G b_S p_S Φ_S x).trans hΦ_S
      have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖(φ τ : ℂ) •
          P (NormedSpace.exp (((-τ : ℂ) * Complex.I) • S_op) *
            TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z) *
            NormedSpace.exp (((τ : ℂ) * Complex.I) • S_op))‖ ≤
          C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp (b_S / 2) p_S r := fun τ hτ => by
        rw [Set.uIoc_of_le zero_le_one] at hτ
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
          exp_neg_tau_I_conj_eq_timeDepHeisenberg S_op hS τ]
        have hlr := l2_opNorm_sub_condExp_timeDepHeisenberg_le (L := L) (S := S) G hG hvol
          hCvol hbS (half_pos hbS) hpS0 le_rfl hpS1 (Or.inr (half_lt_self hbS)) hCS
          (fun _ => negInteraction Φ_S) (fun _ => continuous_const) hτ.1.le
          (fun Z' => ‖Φ_S Z'‖) (fun _ => norm_nonneg _)
          (fun _ _ Z' => by change ‖-Φ_S Z'‖ ≤ ‖Φ_S Z'‖; rw [norm_neg]) hW_slt
          (Finset.subset_univ Z) (Φ Z) hr
        simp_rw [negInteraction_localHamiltonian] at hlr
        have hτ1 : v_S * (τ - 0) ≤ v_S := by
          rw [sub_zero]; exact mul_le_of_le_one_right hvS_pos.le hτ.2
        have hPτ : ‖P (timeDepHeisenberg (fun _ => -S_op) τ 0
            (TauCeti.QuantumSpin.inclusion (Finset.subset_univ Z) (Φ Z)))‖ ≤
            2 * ‖Φ Z‖ * (Z.card : ℝ) * Real.exp v_S * stretchedExp (b_S / 2) p_S r := by
          refine hlr.trans ?_; rw [stretchedExp_def]; gcongr
        calc |φ τ| * ‖P _‖
            ≤ C_φ * (2 * ‖Φ Z‖ * (Z.card : ℝ) * Real.exp v_S * stretchedExp (b_S / 2) p_S r) :=
              mul_le_mul (hφ_bd τ ⟨hτ.1.le, hτ.2⟩) hPτ (norm_nonneg _) hCφ.le
          _ = C_T * ‖Φ Z‖ * (Z.card : ℝ) * stretchedExp (b_S / 2) p_S r := by
              dsimp only [C_T]; ring
      rw [hPT]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
        (by rw [sub_zero, abs_one, mul_one])
    · have hZ0 : Z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hZe; subst hZ0
      simp [T, conjAvgMat, Φ.apply_empty]
  exact htel G hG hvol Φ T _ hT_bound hT_tail

end ConjugationAverage

end PaperLib.QuantumSpin

end
