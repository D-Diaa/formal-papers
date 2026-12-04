/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SpectralGraph.GabberGalil
public import PaperLib.Computability.Circuit.BranchingProgramMatrix

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impagliazzo–Nisan–Wigderson Expander-Recycling Generator for ROBPs

This module formalizes the Impagliazzo–Nisan–Wigderson (INW) pseudorandom generator for
deterministic read-once branching programs (`PaperLib.Computability.ROBP`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Bipartite spectral-expander recycling (`IsBipartiteSpectralExpanderOp`, `recycledMat`)**:
   for any doubly stochastic bipartite `λ`-spectral expander transition matrix `W : Matrix L R ℝ`
   and families of rectangular row-stochastic matrices `A : L → Matrix S₀ S₁ ℝ` and
   `B : R → Matrix S₁ S₂ ℝ`, `recycledMat W A B` is rectangular row-stochastic and satisfies
   `‖recycledMat W A B - Abar * Bbar‖_∞ ≤ λ * √(|S₁| * |S₂|)`.
2. **Gabber–Galil transition matrix bridge (`ggTransitionMatrix`)**:
   the `t`-fold iterated Margulis–Gabber–Galil permutation family on `(ZMod m)^2` induces a
   bipartite `(199 / 200)^t`-spectral expander operator whose recycled product is the uniform
   average over `(u, w) ∈ (ZMod m)^2 × (Fin t → Fin 8)`.
3. **Computable INW generator (`inwSeed`, `inwSeedEquiv`, `inwBlockGen`, `inwGen`)**:
   a computable recursive expander-recycling generator with seed length
   `inwSeedBits m₀ t k = 2 * m₀ + 6 * t * k`, computable modulo-`q` alphabet projection
   `torusModProj`, and explicit parameter schedules `inwBaseParam`, `inwStepParam`.
4. **Fooling, seed-length, and hitting-set theorems**:
   aligned-segment `linftyRowNorm` error `(2^k - 1) * (199 / 200)^(2t) * w`, fooling theorems
   for `Fin (2^b)`, `Bool`, and general `Fin q`, explicit `O(log n * log(n q w / ε))` and
   `O((log n)^2)` seed-length bounds, and the explicit computable hitting set `inwHittingSet`.

## Main definitions

* `PaperLib.Computability.IsBipartiteSpectralExpanderOp`: predicate for doubly stochastic bipartite
  `λ`-spectral expander operators.
* `PaperLib.Computability.recycledMat`: expander-recycled product of two matrix families.
* `PaperLib.Computability.ggTransitionMatrix`: transition matrix of the `t`-fold iterated
  Gabber–Galil permutation family on `ZMod m × ZMod m`.
* `PaperLib.Computability.inwSeed`, `PaperLib.Computability.inwSeedBits`,
  `PaperLib.Computability.inwSeedEquiv`, `PaperLib.Computability.inwBlockGen`,
  `PaperLib.Computability.torusToNat`, `PaperLib.Computability.torusModProj`,
  `PaperLib.Computability.inwGen`, `PaperLib.Computability.inwStepParam`,
  `PaperLib.Computability.inwBaseParam`, `PaperLib.Computability.inwHittingSet`:
  the computable INW generator, parameter schedules, and explicit hitting set.

## Main results

* `PaperLib.Computability.isRectRowStochastic_recycledMat`,
  `PaperLib.Computability.linftyRowNorm_recycledMat_sub_le`: stochasticity and `ℓ^∞` error bound
  for expander-recycled rectangular row-stochastic matrix products.
* `PaperLib.Computability.isBipartiteSpectralExpanderOp_ggTransitionMatrix`,
  `PaperLib.Computability.recycledMat_eq_gg`: spectral-expander bridge for the iterated
  Gabber–Galil family.
* `PaperLib.Computability.inwBlockGen_segment_error_le`,
  `PaperLib.Computability.inwBlockGen_linftyRowNorm_sub_le`: inductive `ℓ^∞` fooling bounds for
  the INW block generator across aligned ROBP segments.
* `PaperLib.Computability.inwGen_fools_two_pow`, `PaperLib.Computability.inwGen_fools_bool`,
  `PaperLib.Computability.inwGen_fools_fin`: PRG fooling theorems for length-`n`, width-`w` ROBPs.
* `PaperLib.Computability.inwSeedBits_le_log_mul_log`,
  `PaperLib.Computability.inwSeedBits_poly_isBigO_log_sq`: explicit `O(log n * log(n q w / ε))`
  and `O((log n)^2)` seed-length bounds.
* `PaperLib.Computability.isROBPHittingSet_inwHittingSet`,
  `PaperLib.Computability.card_inwHittingSet_le`: explicit hitting-set soundness and size bound.

## References

* R. Impagliazzo, N. Nisan, and A. Wigderson, *Pseudorandomness for network algorithms*,
  Proceedings of the 26th Annual ACM Symposium on Theory of Computing (STOC 1994), 356–364,
  `doi:10.1145/195058.195190`.
* S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science **7**
  (2012), no. 1–3, 1–336, Section 8.2.2, `doi:10.1561/0400000010`.
* O. Gabber and Z. Galil, *Explicit constructions of linear size superconcentrators*,
  20th Annual Symposium on Foundations of Computer Science (FOCS 1979), 364–370,
  `doi:10.1109/sfcs.1979.16`.
* S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bulletin of the
  American Mathematical Society **43** (2006), no. 4, 439–561,
  `doi:10.1090/s0273-0979-06-01126-8`.

## Tags

pseudorandom generator, read-once branching program, expander graph, Gabber-Galil, INW generator,
hitting set
-/

public section

namespace PaperLib.Computability

open Finset Matrix
open scoped BigOperators Matrix

section BipartiteRecycling

/-! ### 1. Bipartite Spectral-Expander Operators and the Recycling Lemma -/

/-- A real matrix `W : Matrix L R ℝ` is a bipartite `λ`-spectral expander operator if `0 ≤ lam`,
`Fintype.card L = Fintype.card R`, `W` and `Wᵀ` are rectangular row-stochastic (doubly stochastic),
and `|⟨f, W g⟩| ≤ lam * ‖f‖₂ * ‖g‖₂` for all mean-zero `f : L → ℝ` and `g : R → ℝ`. -/
@[expose] def IsBipartiteSpectralExpanderOp {L R : Type*} [Fintype L] [Fintype R]
    (W : Matrix L R ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ Fintype.card L = Fintype.card R ∧
    W.IsRectRowStochastic ∧ Wᵀ.IsRectRowStochastic ∧
    ∀ (f : L → ℝ) (g : R → ℝ), ∑ u : L, f u = 0 → ∑ v : R, g v = 0 →
      |∑ u : L, ∑ v : R, f u * W u v * g v| ≤
        lam * Real.sqrt (∑ u : L, f u ^ 2) * Real.sqrt (∑ v : R, g v ^ 2)

/-- Definitional unfolding of `PaperLib.Computability.IsBipartiteSpectralExpanderOp`. -/
theorem isBipartiteSpectralExpanderOp_def {L R : Type*} [Fintype L] [Fintype R]
    (W : Matrix L R ℝ) (lam : ℝ) :
    IsBipartiteSpectralExpanderOp W lam =
      (0 ≤ lam ∧ Fintype.card L = Fintype.card R ∧
        W.IsRectRowStochastic ∧ Wᵀ.IsRectRowStochastic ∧
        ∀ (f : L → ℝ) (g : R → ℝ), ∑ u : L, f u = 0 → ∑ v : R, g v = 0 →
          |∑ u : L, ∑ v : R, f u * W u v * g v| ≤
            lam * Real.sqrt (∑ u : L, f u ^ 2) * Real.sqrt (∑ v : R, g v ^ 2)) :=
  rfl

/-- Characterization of `PaperLib.Computability.IsBipartiteSpectralExpanderOp`. -/
theorem isBipartiteSpectralExpanderOp_iff {L R : Type*} [Fintype L] [Fintype R]
    {W : Matrix L R ℝ} {lam : ℝ} :
    IsBipartiteSpectralExpanderOp W lam ↔
      0 ≤ lam ∧ Fintype.card L = Fintype.card R ∧
        W.IsRectRowStochastic ∧ Wᵀ.IsRectRowStochastic ∧
        ∀ (f : L → ℝ) (g : R → ℝ), ∑ u : L, f u = 0 → ∑ v : R, g v = 0 →
          |∑ u : L, ∑ v : R, f u * W u v * g v| ≤
            lam * Real.sqrt (∑ u : L, f u ^ 2) * Real.sqrt (∑ v : R, g v ^ 2) :=
  Iff.rfl

/-- Expander-recycled product `|L|⁻¹ • ∑ u, ∑ v, W u v • (A u * B v)` of two matrix families along
a bipartite transition matrix `W : Matrix L R ℝ`. -/
@[expose] noncomputable def recycledMat {L R S₀ S₁ S₂ : Type*} [Fintype L] [Fintype R] [Fintype S₁]
    (W : Matrix L R ℝ) (A : L → Matrix S₀ S₁ ℝ) (B : R → Matrix S₁ S₂ ℝ) : Matrix S₀ S₂ ℝ :=
  ((Fintype.card L : ℝ)⁻¹) • ∑ u : L, ∑ v : R, W u v • (A u * B v)

/-- The expander-recycled product of rectangular row-stochastic matrix families along a
row-stochastic matrix `W : Matrix L R ℝ` (with `Nonempty L`) is rectangular row-stochastic. -/
theorem isRectRowStochastic_recycledMat {L R S₀ S₁ S₂ : Type*} [Fintype L] [Nonempty L]
    [Fintype R] [Fintype S₁] [Fintype S₂] {W : Matrix L R ℝ}
    (hW : W.IsRectRowStochastic) {A : L → Matrix S₀ S₁ ℝ} {B : R → Matrix S₁ S₂ ℝ}
    (hA : ∀ u, (A u).IsRectRowStochastic) (hB : ∀ v, (B v).IsRectRowStochastic) :
    (recycledMat W A B).IsRectRowStochastic := by
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have heq : recycledMat W A B =
      ∑ p : L × R, ((Fintype.card L : ℝ)⁻¹ * W p.fst p.snd) • (A p.fst * B p.snd) := by
    rw [recycledMat, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul]
  rw [heq]
  refine isRectRowStochastic_finset_sum_smul Finset.univ _ _
    (fun p _ ↦ mul_nonneg (inv_nonneg.mpr hLpos.le) (hW.nonneg p.fst p.snd)) ?_
    (fun p _ ↦ isRectRowStochastic_mul (hA p.fst) (hB p.snd))
  rw [Fintype.sum_prod_type]
  have hrow : ∀ u : L, ∑ v : R, (Fintype.card L : ℝ)⁻¹ * W u v = (Fintype.card L : ℝ)⁻¹ :=
    fun u ↦ by rw [← Finset.mul_sum, hW.rowSum, mul_one]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hLpos.ne']

private lemma sum_centered_sq_le_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    ∑ i : ι, (a i - (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, a j) ^ 2 ≤ ∑ i : ι, a i := by
  set abar := (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, a j
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ i : ι, a i = (Fintype.card ι : ℝ) * abar := by dsimp [abar]; field_simp [hpos.ne']
  have hexp : ∑ i : ι, (a i - abar) ^ 2 =
      (∑ i : ι, a i ^ 2) - (Fintype.card ι : ℝ) * abar ^ 2 := by
    have h1 : ∀ i : ι, (a i - abar) ^ 2 = a i ^ 2 - 2 * abar * a i + abar ^ 2 := fun i ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum]; ring
  have hsq : ∑ i : ι, a i ^ 2 ≤ ∑ i : ι, a i :=
    Finset.sum_le_sum fun i _ ↦ by nlinarith [ha0 i, ha1 i]
  have hnn : 0 ≤ (Fintype.card ι : ℝ) * abar ^ 2 := by positivity
  linarith

private lemma abs_recycled_entry_sub_le {L R : Type*} [Fintype L] [Nonempty L]
    [Fintype R] [Nonempty R] {W : Matrix L R ℝ} {lam : ℝ}
    (hW : IsBipartiteSpectralExpanderOp W lam) (a : L → ℝ) (b : R → ℝ)
    (ha0 : ∀ u, 0 ≤ a u) (ha1 : ∀ u, a u ≤ 1) (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ 1) :
    let abar := (Fintype.card L : ℝ)⁻¹ * ∑ u : L, a u
    let bbar := (Fintype.card R : ℝ)⁻¹ * ∑ v : R, b v
    |(Fintype.card L : ℝ)⁻¹ * (∑ u : L, ∑ v : R, W u v * (a u * b v)) - abar * bbar| ≤
      lam * Real.sqrt (abar * bbar) := by
  intro abar bbar
  rcases hW with ⟨_, hcard, hWrow, hWcol, hspec⟩
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardR : (Fintype.card R : ℝ) = (Fintype.card L : ℝ) := by exact_mod_cast hcard.symm
  have hsum_a : ∑ u : L, a u = (Fintype.card L : ℝ) * abar := by
    dsimp [abar]; field_simp [hLpos.ne']
  have hsum_b : ∑ v : R, b v = (Fintype.card L : ℝ) * bbar := by
    dsimp [bbar]; rw [hcardR]; field_simp [hLpos.ne']
  have hfa : ∑ u : L, (a u - abar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_a, sub_self]
  have hgb : ∑ v : R, (b v - bbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardR, hsum_b,
      sub_self]
  have hcenter :
      ∑ u : L, ∑ v : R, (a u - abar) * W u v * (b v - bbar) =
        (∑ u : L, ∑ v : R, W u v * (a u * b v)) - (Fintype.card L : ℝ) * abar * bbar := by
    have hpt : ∀ u v, (a u - abar) * W u v * (b v - bbar) =
        W u v * (a u * b v) - a u * W u v * bbar - abar * W u v * b v + abar * W u v * bbar :=
      fun u v ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hT2 : ∑ u : L, ∑ v : R, a u * W u v * bbar = (Fintype.card L : ℝ) * abar * bbar := by
      have : ∀ u : L, ∑ v : R, a u * W u v * bbar = a u * bbar * ∑ v : R, W u v := fun u ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      simp_rw [this, hWrow.rowSum, mul_one, ← Finset.sum_mul, hsum_a]
    have hT3 : ∑ u : L, ∑ v : R, abar * W u v * b v = (Fintype.card L : ℝ) * abar * bbar := by
      rw [Finset.sum_comm]
      have : ∀ v : R, ∑ u : L, abar * W u v * b v = abar * b v * ∑ u : L, Wᵀ v u := fun v ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by simp only [Matrix.transpose_apply]; ring
      simp_rw [this, hWcol.rowSum, mul_one, ← Finset.mul_sum, hsum_b]; ring
    have hT4 : ∑ u : L, ∑ v : R, abar * W u v * bbar = (Fintype.card L : ℝ) * abar * bbar := by
      have : ∀ u : L, ∑ v : R, abar * W u v * bbar = abar * bbar * ∑ v : R, W u v := fun u ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      simp_rw [this, hWrow.rowSum, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hT2, hT3, hT4]; ring
  have hdiff : (Fintype.card L : ℝ)⁻¹ * (∑ u : L, ∑ v : R, W u v * (a u * b v)) - abar * bbar =
      (Fintype.card L : ℝ)⁻¹ * ∑ u : L, ∑ v : R, (a u - abar) * W u v * (b v - bbar) := by
    rw [hcenter]; field_simp [hLpos.ne']
  have habar_nn : 0 ≤ abar :=
    mul_nonneg (inv_nonneg.mpr hLpos.le) (Finset.sum_nonneg fun u _ ↦ ha0 u)
  have hnorm_a := Real.sqrt_le_sqrt ((sum_centered_sq_le_sum a ha0 ha1).trans_eq hsum_a)
  have hnorm_b := Real.sqrt_le_sqrt ((sum_centered_sq_le_sum b hb0 hb1).trans_eq hsum_b)
  have hsqrt_prod :
      Real.sqrt ((Fintype.card L : ℝ) * abar) * Real.sqrt ((Fintype.card L : ℝ) * bbar) =
        (Fintype.card L : ℝ) * Real.sqrt (abar * bbar) := by
    rw [Real.sqrt_mul hLpos.le abar, Real.sqrt_mul hLpos.le bbar, Real.sqrt_mul habar_nn bbar]
    calc Real.sqrt (Fintype.card L : ℝ) * Real.sqrt abar *
            (Real.sqrt (Fintype.card L : ℝ) * Real.sqrt bbar)
        = (Real.sqrt (Fintype.card L : ℝ) * Real.sqrt (Fintype.card L : ℝ)) *
            (Real.sqrt abar * Real.sqrt bbar) := by ring
      _ = (Fintype.card L : ℝ) * (Real.sqrt abar * Real.sqrt bbar) := by
          rw [Real.mul_self_sqrt hLpos.le]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hLpos)]
  calc (Fintype.card L : ℝ)⁻¹ * |∑ u : L, ∑ v : R, (a u - abar) * W u v * (b v - bbar)|
      ≤ (Fintype.card L : ℝ)⁻¹ * (lam * Real.sqrt (∑ u : L, (a u - abar) ^ 2) *
          Real.sqrt (∑ v : R, (b v - bbar) ^ 2)) := by gcongr; exact hspec _ _ hfa hgb
    _ ≤ (Fintype.card L : ℝ)⁻¹ * (lam * Real.sqrt ((Fintype.card L : ℝ) * abar) *
          Real.sqrt ((Fintype.card L : ℝ) * bbar)) := by gcongr
    _ = (Fintype.card L : ℝ)⁻¹ * (lam * ((Fintype.card L : ℝ) * Real.sqrt (abar * bbar))) := by
        rw [mul_assoc lam, hsqrt_prod]
    _ = lam * Real.sqrt (abar * bbar) := by field_simp [hLpos.ne']

/-- **Bipartite Spectral-Expander Recycling Lemma**: if `W : Matrix L R ℝ` is a bipartite
`λ`-spectral expander operator on nonempty finite sets `L, R`, and `A(u)`, `B(v)` are rectangular
row-stochastic matrices, then
`(recycledMat W A B - Abar * Bbar).linftyRowNorm ≤ lam * √(|S₁| * |S₂|)`. -/
theorem linftyRowNorm_recycledMat_sub_le {L R S₀ S₁ S₂ : Type*}
    [Fintype L] [Nonempty L] [Fintype R] [Nonempty R] [Fintype S₀] [Fintype S₁] [Fintype S₂]
    {W : Matrix L R ℝ} {lam : ℝ} (hW : IsBipartiteSpectralExpanderOp W lam)
    {A : L → Matrix S₀ S₁ ℝ} {B : R → Matrix S₁ S₂ ℝ}
    (hA : ∀ u, (A u).IsRectRowStochastic) (hB : ∀ v, (B v).IsRectRowStochastic) :
    (recycledMat W A B -
        (((Fintype.card L : ℝ)⁻¹) • ∑ u : L, A u) *
          (((Fintype.card R : ℝ)⁻¹) • ∑ v : R, B v)).linftyRowNorm ≤
      lam * Real.sqrt ((Fintype.card S₁ : ℝ) * (Fintype.card S₂ : ℝ)) := by
  have hlam : 0 ≤ lam := hW.left
  by_cases hS₀ : Nonempty S₀
  · rw [Matrix.linftyRowNorm_le_iff]
    intro i
    let Abar : Matrix S₀ S₁ ℝ := ((Fintype.card L : ℝ)⁻¹) • ∑ u : L, A u
    let Bbar : Matrix S₁ S₂ ℝ := ((Fintype.card R : ℝ)⁻¹) • ∑ v : R, B v
    have hAbar : Abar.IsRectRowStochastic := isRectRowStochastic_uniform_avg A hA
    have hBbar : Bbar.IsRectRowStochastic := isRectRowStochastic_uniform_avg B hB
    have hentry : ∀ j : S₂,
        |(recycledMat W A B - Abar * Bbar) i j| ≤
          ∑ z : S₁, lam * Real.sqrt (Abar i z * Bbar z j) := by
      intro j
      have hdecomp :
          (recycledMat W A B - Abar * Bbar) i j =
            ∑ z : S₁,
              ((Fintype.card L : ℝ)⁻¹ * (∑ u : L, ∑ v : R, W u v * (A u i z * B v z j)) -
                Abar i z * Bbar z j) := by
        simp only [Matrix.sub_apply, recycledMat, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.mul_apply, smul_eq_mul]
        have hswap : ∀ u : L, ∑ v : R, W u v * ∑ z : S₁, A u i z * B v z j =
            ∑ z : S₁, ∑ v : R, W u v * (A u i z * B v z j) := fun u ↦ by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hdecomp]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
      have hAz : Abar i z = (Fintype.card L : ℝ)⁻¹ * ∑ u : L, A u i z := by
        simp only [Abar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hBz : Bbar z j = (Fintype.card R : ℝ)⁻¹ * ∑ v : R, B v z j := by
        simp only [Bbar, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [hAz, hBz]
      exact abs_recycled_entry_sub_le hW (fun u ↦ A u i z) (fun v ↦ B v z j)
        (fun u ↦ (hA u).nonneg i z) (fun u ↦ (hA u).le_one i z)
        (fun v ↦ (hB v).nonneg z j) (fun v ↦ (hB v).le_one z j)
    have hsum_AB : ∑ z : S₁, ∑ j : S₂, Abar i z * Bbar z j = 1 := by
      simp_rw [← Finset.mul_sum, hBbar.rowSum, mul_one, hAbar.rowSum]
    have hcs_sq :
        (∑ p : S₁ × S₂, Real.sqrt (Abar i p.fst * Bbar p.fst p.snd)) ^ 2 ≤
          (Fintype.card S₁ : ℝ) * (Fintype.card S₂ : ℝ) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S₁ × S₂))
        (fun _ ↦ (1 : ℝ)) (fun p : S₁ × S₂ ↦ Real.sqrt (Abar i p.fst * Bbar p.fst p.snd))
      have hsq1 : ∑ _p : S₁ × S₂, (1 : ℝ) ^ 2 = (Fintype.card S₁ : ℝ) * (Fintype.card S₂ : ℝ) := by
        simp [Fintype.card_prod]
      have hsq2 : ∑ p : S₁ × S₂, Real.sqrt (Abar i p.fst * Bbar p.fst p.snd) ^ 2 = 1 := by
        rw [Fintype.sum_prod_type]
        calc ∑ z : S₁, ∑ j : S₂, Real.sqrt (Abar i z * Bbar z j) ^ 2
            = ∑ z : S₁, ∑ j : S₂, Abar i z * Bbar z j :=
              Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun j _ ↦
                Real.sq_sqrt (mul_nonneg (hAbar.nonneg i z) (hBbar.nonneg z j))
          _ = 1 := hsum_AB
      simpa only [one_mul, hsq1, hsq2, mul_one] using h1
    calc ∑ j : S₂, |(recycledMat W A B - Abar * Bbar) i j|
        ≤ ∑ j : S₂, ∑ z : S₁, lam * Real.sqrt (Abar i z * Bbar z j) :=
          Finset.sum_le_sum fun j _ ↦ hentry j
      _ = lam * ∑ p : S₁ × S₂, Real.sqrt (Abar i p.fst * Bbar p.fst p.snd) := by
          rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by rw [Finset.mul_sum]
      _ ≤ lam * Real.sqrt ((Fintype.card S₁ : ℝ) * (Fintype.card S₂ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs_sq) hlam
  · have hEmpty : (Finset.univ : Finset S₀) = ∅ := by ext i; exact (hS₀ ⟨i⟩).elim
    rw [Matrix.linftyRowNorm_def, hEmpty, Finset.sup_empty]
    exact mul_nonneg hlam (Real.sqrt_nonneg _)

end BipartiteRecycling

section GabberGalilBridge

/-! ### 2. Gabber–Galil Transition Matrix Bridge -/

/-- Normalized transition matrix of the `t`-fold iterated Gabber–Galil permutation family on
`ZMod m × ZMod m`: entry `(u, v)` is `8⁻ᵗ` times the number of words `w : Fin t → Fin 8`
mapping `u` to `v`. -/
@[expose] noncomputable def ggTransitionMatrix (m t : ℕ) :
    Matrix (ZMod m × ZMod m) (ZMod m × ZMod m) ℝ :=
  Matrix.of fun u v ↦
    ((8 ^ t : ℕ) : ℝ)⁻¹ *
      ∑ w : Fin t → Fin 8, if SimpleGraph.ggPowPerm m t w u = v then (1 : ℝ) else 0

/-- The `t`-fold iterated Gabber–Galil transition matrix on `ZMod m × ZMod m` (`[NeZero m]`) is a
bipartite `(199 / 200) ^ t`-spectral expander operator. -/
theorem isBipartiteSpectralExpanderOp_ggTransitionMatrix (m t : ℕ) [NeZero m] :
    IsBipartiteSpectralExpanderOp (ggTransitionMatrix m t) ((199 / 200 : ℝ) ^ t) := by
  have h8pos : (0 : ℝ) < ((8 ^ t : ℕ) : ℝ) := by positivity
  refine ⟨by positivity, rfl, ?_, ?_, ?_⟩
  · refine ⟨fun u v ↦ mul_nonneg (inv_nonneg.mpr h8pos.le)
        (Finset.sum_nonneg fun w _ ↦ by split_ifs <;> norm_num), fun u ↦ ?_⟩
    simp only [ggTransitionMatrix, Matrix.of_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ w : Fin t → Fin 8,
        ∑ v : ZMod m × ZMod m,
          (if SimpleGraph.ggPowPerm m t w u = v then (1 : ℝ) else 0) = 1 :=
      fun w ↦ by simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp [h8pos.ne']
  · refine ⟨fun v u ↦ mul_nonneg (inv_nonneg.mpr h8pos.le)
        (Finset.sum_nonneg fun w _ ↦ by split_ifs <;> norm_num), fun v ↦ ?_⟩
    simp only [Matrix.transpose_apply, ggTransitionMatrix, Matrix.of_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ w : Fin t → Fin 8, ∑ u : ZMod m × ZMod m,
        (if SimpleGraph.ggPowPerm m t w u = v then (1 : ℝ) else 0) = 1 := fun w ↦ by
      have hiff : ∀ u, SimpleGraph.ggPowPerm m t w u = v ↔
          u = (SimpleGraph.ggPowPerm m t w).symm v := fun u ↦ (Equiv.eq_symm_apply _).symm
      simp_rw [hiff]; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; field_simp [h8pos.ne']
  · intro f g _ hg
    let h : ZMod m × ZMod m → ℝ := fun u ↦ ∑ w : Fin t → Fin 8, g (SimpleGraph.ggPowPerm m t w u)
    have hbilin :
        ∑ u : ZMod m × ZMod m, ∑ v : ZMod m × ZMod m, f u * ggTransitionMatrix m t u v * g v =
          ((8 ^ t : ℕ) : ℝ)⁻¹ * ∑ u : ZMod m × ZMod m, f u * h u := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hstep : ∀ v : ZMod m × ZMod m, f u * ggTransitionMatrix m t u v * g v =
          ((8 ^ t : ℕ) : ℝ)⁻¹ * f u *
            ∑ w : Fin t → Fin 8, (if SimpleGraph.ggPowPerm m t w u = v then g v else 0) := by
        intro v; simp only [ggTransitionMatrix, Matrix.of_apply]
        calc f u * (((8 ^ t : ℕ) : ℝ)⁻¹ * ∑ w : Fin t → Fin 8,
                if SimpleGraph.ggPowPerm m t w u = v then (1 : ℝ) else 0) * g v
            = ((8 ^ t : ℕ) : ℝ)⁻¹ * f u * ((∑ w : Fin t → Fin 8,
                if SimpleGraph.ggPowPerm m t w u = v then (1 : ℝ) else 0) * g v) := by ring
          _ = ((8 ^ t : ℕ) : ℝ)⁻¹ * f u * ∑ w : Fin t → Fin 8,
                if SimpleGraph.ggPowPerm m t w u = v then g v else 0 := by
              congr 1; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      simp_rw [hstep]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hcol : ∀ w : Fin t → Fin 8, ∑ v : ZMod m × ZMod m,
          (if SimpleGraph.ggPowPerm m t w u = v then g v else 0) =
            g (SimpleGraph.ggPowPerm m t w u) := fun w ↦ by simp
      simp_rw [hcol]; dsimp [h]; ring
    have hgC : ∑ p : ZMod m × ZMod m, (g p : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hg, Complex.ofReal_zero]
    have hL2 : ∑ u : ZMod m × ZMod m, h u ^ 2 ≤
        (((199 / 25 : ℝ) ^ 2) ^ t) * ∑ p : ZMod m × ZMod m, g p ^ 2 := by
      have hbound := SimpleGraph.ggPowOp_norm_sq_le (m := m) (t := t) hgC
      have hL : ∑ u : ZMod m × ZMod m, ‖SimpleGraph.ggPowOp m t (fun p ↦ (g p : ℂ)) u‖ ^ 2 =
          ∑ u : ZMod m × ZMod m, h u ^ 2 := Finset.sum_congr rfl fun u _ ↦ by
        rw [SimpleGraph.ggPowOp_def, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
      have hR : ∑ p : ZMod m × ZMod m, ‖(g p : ℂ)‖ ^ 2 = ∑ p : ZMod m × ZMod m, g p ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rwa [hL, hR] at hbound
    have hcs : |∑ u : ZMod m × ZMod m, f u * h u| ≤
        Real.sqrt (∑ u : ZMod m × ZMod m, f u ^ 2) *
          Real.sqrt (∑ u : ZMod m × ZMod m, h u ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ f h)
    have hsqrt_h : Real.sqrt (∑ u : ZMod m × ZMod m, h u ^ 2) ≤
        (199 / 25 : ℝ) ^ t * Real.sqrt (∑ p : ZMod m × ZMod m, g p ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hL2
      rwa [Real.sqrt_mul (by positivity), ← pow_mul, mul_comm 2 t, pow_mul,
        Real.sqrt_sq (by positivity)] at h1
    have hratio : ((8 ^ t : ℕ) : ℝ)⁻¹ * (199 / 25 : ℝ) ^ t = (199 / 200 : ℝ) ^ t := by
      push_cast; rw [← inv_pow, ← mul_pow]; congr 1; norm_num
    rw [hbilin, abs_mul, abs_of_pos (inv_pos.mpr h8pos)]
    calc ((8 ^ t : ℕ) : ℝ)⁻¹ * |∑ u, f u * h u|
        ≤ ((8 ^ t : ℕ) : ℝ)⁻¹ * (Real.sqrt (∑ u, f u ^ 2) * Real.sqrt (∑ u, h u ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr h8pos.le)
      _ ≤ ((8 ^ t : ℕ) : ℝ)⁻¹ * (Real.sqrt (∑ u, f u ^ 2) *
          ((199 / 25 : ℝ) ^ t * Real.sqrt (∑ p, g p ^ 2))) := by gcongr
      _ = (((8 ^ t : ℕ) : ℝ)⁻¹ * (199 / 25 : ℝ) ^ t) *
          Real.sqrt (∑ u, f u ^ 2) * Real.sqrt (∑ p, g p ^ 2) := by ring
      _ = (199 / 200 : ℝ) ^ t * Real.sqrt (∑ u, f u ^ 2) *
          Real.sqrt (∑ p, g p ^ 2) := by rw [hratio]

/-- Expanding `recycledMat` along `ggTransitionMatrix m t` produces the uniform average of
`A p.fst * B (SimpleGraph.ggPowPerm m t p.snd p.fst)` over
`(ZMod m × ZMod m) × (Fin t → Fin 8)`. -/
theorem recycledMat_eq_gg {S₀ S₁ S₂ : Type*} [Fintype S₁] (m t : ℕ) [NeZero m]
    (A : ZMod m × ZMod m → Matrix S₀ S₁ ℝ) (B : ZMod m × ZMod m → Matrix S₁ S₂ ℝ) :
    recycledMat (ggTransitionMatrix m t) A B =
      ((Fintype.card ((ZMod m × ZMod m) × (Fin t → Fin 8)) : ℝ)⁻¹) •
        ∑ p : (ZMod m × ZMod m) × (Fin t → Fin 8),
          A p.fst * B (SimpleGraph.ggPowPerm m t p.snd p.fst) := by
  have hcard : (Fintype.card ((ZMod m × ZMod m) × (Fin t → Fin 8)) : ℝ) =
      (Fintype.card (ZMod m × ZMod m) : ℝ) * ((8 ^ t : ℕ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hinner : ∀ u : ZMod m × ZMod m,
      ∑ v : ZMod m × ZMod m, ggTransitionMatrix m t u v • (A u * B v) =
        ((8 ^ t : ℕ) : ℝ)⁻¹ •
          ∑ w : Fin t → Fin 8, A u * B (SimpleGraph.ggPowPerm m t w u) := fun u ↦ by
    have hpt : ∀ v : ZMod m × ZMod m, ggTransitionMatrix m t u v • (A u * B v) =
        ((8 ^ t : ℕ) : ℝ)⁻¹ • ∑ w : Fin t → Fin 8,
          if SimpleGraph.ggPowPerm m t w u = v then (A u * B v) else 0 := fun v ↦ by
      simp only [ggTransitionMatrix, Matrix.of_apply]; rw [← smul_smul, Finset.sum_smul]
      congr 1; exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
    simp_rw [hpt, ← Finset.smul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ by simp
  calc recycledMat (ggTransitionMatrix m t) A B
      = ((Fintype.card (ZMod m × ZMod m) : ℝ)⁻¹) • ∑ u : ZMod m × ZMod m,
          ((8 ^ t : ℕ) : ℝ)⁻¹ •
            ∑ w : Fin t → Fin 8, A u * B (SimpleGraph.ggPowPerm m t w u) := by
        rw [recycledMat]; simp_rw [hinner]
    _ = ((Fintype.card (ZMod m × ZMod m) : ℝ)⁻¹ * ((8 ^ t : ℕ) : ℝ)⁻¹) •
          ∑ u : ZMod m × ZMod m, ∑ w : Fin t → Fin 8,
            A u * B (SimpleGraph.ggPowPerm m t w u) := by rw [← Finset.smul_sum, smul_smul]
    _ = ((Fintype.card ((ZMod m × ZMod m) × (Fin t → Fin 8)) : ℝ)⁻¹) •
          ∑ p : (ZMod m × ZMod m) × (Fin t → Fin 8),
            A p.fst * B (SimpleGraph.ggPowPerm m t p.snd p.fst) := by
        rw [hcard, mul_inv, mul_comm]; congr 1
        exact (Fintype.sum_prod_type (fun p : (ZMod m × ZMod m) × (Fin t → Fin 8) ↦
          A p.fst * B (SimpleGraph.ggPowPerm m t p.snd p.fst))).symm

end GabberGalilBridge

section ComputableINW

/-! ### 3. Computable INW Expander-Recycling Generator and Parameter Schedules -/

/-- Seed type for the `k`-level INW expander-recycling generator with base torus size `2 ^ m₀`
and `2 * t` Gabber–Galil walk steps per recursion level. -/
abbrev inwSeed (m₀ t k : ℕ) : Type :=
  (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) × (Fin k → Fin (2 * t) → Fin 8)

/-- Seed bit-length `2 * m₀ + 6 * t * k` of `inwSeed m₀ t k`. -/
@[expose] def inwSeedBits (m₀ t k : ℕ) : ℕ :=
  2 * m₀ + 6 * t * k

/-- Cardinality of `inwSeed m₀ t k` equals `2 ^ inwSeedBits m₀ t k`. -/
theorem card_inwSeed (m₀ t k : ℕ) :
    Fintype.card (inwSeed m₀ t k) = 2 ^ inwSeedBits m₀ t k := by
  simp only [inwSeed, inwSeedBits, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card]
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1; ring

/-- Computable bijection identifying `inwSeed m₀ t k` with the 2D torus
`ZMod (2 ^ (m₀ + 3 * t * k)) × ZMod (2 ^ (m₀ + 3 * t * k))` via base-`2^a` digit encoding. -/
@[expose] def inwSeedEquiv (m₀ t k : ℕ) :
    inwSeed m₀ t k ≃ ZMod (2 ^ (m₀ + 3 * t * k)) × ZMod (2 ^ (m₀ + 3 * t * k)) :=
  let eZMod (n : ℕ) [NeZero n] : ZMod n ≃ Fin n :=
    { toFun := fun x ↦ ⟨x.val, x.val_lt⟩
      invFun := fun i ↦ (i.val : ZMod n)
      left_inv := fun x ↦ ZMod.natCast_zmod_val x
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  let eFinPow (m : ℕ) : (r : ℕ) → (Fin r → Fin m) ≃ Fin (m ^ r) :=
    Nat.rec
      { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
        invFun := fun _ i ↦ Fin.elim0 i
        left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
        right_inv := fun i ↦ Fin.ext (Nat.lt_one_iff.mp i.isLt).symm }
      fun r ih ↦
        let eSplit : (Fin (r + 1) → Fin m) ≃ Fin m × (Fin r → Fin m) :=
          { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
            invFun := fun p ↦ Fin.cons p.fst p.snd
            left_inv := fun f ↦ Fin.cons_self_tail f
            right_inv := fun _ ↦ Prod.ext rfl rfl }
        eSplit.trans <|
          (Equiv.prodCongr (Equiv.refl (Fin m)) ih).trans <|
            finProdFinEquiv.trans (finCongr (by rw [pow_succ']))
  let eBase : ZMod (2 ^ m₀) × ZMod (2 ^ m₀) ≃ Fin (2 ^ m₀ * 2 ^ m₀) :=
    (Equiv.prodCongr (eZMod (2 ^ m₀)) (eZMod (2 ^ m₀))).trans finProdFinEquiv
  let eWalks : (Fin k → Fin (2 * t) → Fin 8) ≃ Fin ((8 ^ (2 * t)) ^ k) :=
    (Equiv.piCongrRight fun _ ↦ eFinPow 8 (2 * t)).trans
      (eFinPow (8 ^ (2 * t)) k)
  let eOut : Fin (2 ^ (m₀ + 3 * t * k) * 2 ^ (m₀ + 3 * t * k)) ≃
      ZMod (2 ^ (m₀ + 3 * t * k)) × ZMod (2 ^ (m₀ + 3 * t * k)) :=
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (eZMod (2 ^ (m₀ + 3 * t * k))).symm
        (eZMod (2 ^ (m₀ + 3 * t * k))).symm)
  (Equiv.prodCongr eBase eWalks).trans <|
    finProdFinEquiv.trans <|
      (finCongr (by
        have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
        rw [h8, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; ring)).trans eOut

/-- Computable `k`-level INW expander-recycling block generator producing `2 ^ k` torus elements
in `ZMod (2 ^ m₀) × ZMod (2 ^ m₀)` from a seed in `inwSeed m₀ t k`. -/
@[expose] def inwBlockGen (m₀ t : ℕ) :
    (k : ℕ) → inwSeed m₀ t k → Fin (2 ^ k) → ZMod (2 ^ m₀) × ZMod (2 ^ m₀)
  | 0, z, _ => z.fst
  | k + 1, z, i =>
      let zPrev : inwSeed m₀ t k := (z.fst, fun j ↦ z.snd j.castSucc)
      let w : Fin (2 * t) → Fin 8 := z.snd (Fin.last k)
      let zNext : inwSeed m₀ t k :=
        (inwSeedEquiv m₀ t k).symm
          (SimpleGraph.ggPowPerm (2 ^ (m₀ + 3 * t * k)) (2 * t) w (inwSeedEquiv m₀ t k zPrev))
      if h : i.val < 2 ^ k then
        inwBlockGen m₀ t k zPrev ⟨i.val, h⟩
      else
        inwBlockGen m₀ t k zNext
          ⟨i.val - 2 ^ k, by have hp := Nat.pow_succ 2 k; have hi := i.isLt; omega⟩

/-- Base equation for `inwBlockGen` at recursion depth `0`. -/
@[simp]
theorem inwBlockGen_zero (m₀ t : ℕ) (z : inwSeed m₀ t 0) (i : Fin (2 ^ 0)) :
    inwBlockGen m₀ t 0 z i = z.fst := rfl

/-- Left-half recurrence for `inwBlockGen` at recursion depth `k + 1`. -/
theorem inwBlockGen_succ_left (m₀ t k : ℕ) (z : inwSeed m₀ t (k + 1)) {i : Fin (2 ^ (k + 1))}
    (hi : i.val < 2 ^ k) :
    inwBlockGen m₀ t (k + 1) z i =
      inwBlockGen m₀ t k (z.fst, fun j ↦ z.snd j.castSucc) ⟨i.val, hi⟩ := by
  simp [inwBlockGen, hi]

/-- Right-half recurrence for `inwBlockGen` at recursion depth `k + 1`. -/
theorem inwBlockGen_succ_right (m₀ t k : ℕ) (z : inwSeed m₀ t (k + 1)) {i : Fin (2 ^ (k + 1))}
    (hi : ¬ i.val < 2 ^ k) :
    inwBlockGen m₀ t (k + 1) z i =
      inwBlockGen m₀ t k
        ((inwSeedEquiv m₀ t k).symm
          (SimpleGraph.ggPowPerm (2 ^ (m₀ + 3 * t * k)) (2 * t) (z.snd (Fin.last k))
            (inwSeedEquiv m₀ t k (z.fst, fun j ↦ z.snd j.castSucc))))
        ⟨i.val - 2 ^ k, by have _hp := Nat.pow_succ 2 k; have _hlt := i.isLt; omega⟩ := by
  simp [inwBlockGen, hi]

/-- Computable bijective encoding of `ZMod (2 ^ m₀) × ZMod (2 ^ m₀)` into
`{0, ..., 2 ^ (2 * m₀) - 1}`. -/
@[expose] def torusToNat (m₀ : ℕ) (p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) : ℕ :=
  p.fst.val * 2 ^ m₀ + p.snd.val

/-- Computable modulo-`q` projection from `ZMod (2 ^ m₀) × ZMod (2 ^ m₀)` onto `Fin q`. -/
@[expose] def torusModProj (m₀ q : ℕ) [NeZero q] (p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) : Fin q :=
  ⟨torusToNat m₀ p % q, Nat.mod_lt _ (NeZero.pos q)⟩

/-- Computable INW expander-recycling generator outputting length-`n` strings over `Alph` by
applying `proj` coordinatewise to the `n`-element prefix of `inwBlockGen`. -/
@[expose] def inwGen (m₀ t n : ℕ) {Alph : Type*}
    (proj : ZMod (2 ^ m₀) × ZMod (2 ^ m₀) → Alph)
    (z : inwSeed m₀ t (Nat.clog 2 (max n 1))) (i : Fin n) : Alph :=
  proj (inwBlockGen m₀ t (Nat.clog 2 (max n 1)) z
    ⟨i.val, lt_of_lt_of_le i.isLt
      (le_trans (le_max_left n 1) (Nat.le_pow_clog (by decide : 1 < 2) (max n 1)))⟩)

/-- Recursion walk-step parameter `t` chosen so that
`(199 / 200) ^ (2 * t) * 2 ^ (Nat.clog 2 (max n 1)) * w ≤ ε / 2` whenever `0 < ε`. -/
@[expose] noncomputable def inwStepParam (n w : ℕ) (ε : ℝ) : ℕ :=
  100 * Nat.clog 2 (max 1 (Nat.ceil (2 * (2 ^ Nat.clog 2 (max n 1) : ℝ) * (max w 1 : ℝ) / ε)))

/-- Base torus exponent `m₀` chosen so that `n * q / 2 ^ (2 * m₀) ≤ ε / 2` whenever `0 < ε`. -/
@[expose] noncomputable def inwBaseParam (n q : ℕ) (ε : ℝ) : ℕ :=
  (Nat.clog 2 (max 1 (Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε))) + 1) / 2

end ComputableINW

section FoolingAndSeedBounds

/-! ### 4. Fooling, Seed-Length, and Hitting-Set Theorems -/

private lemma linftyRowNorm_zero {U V : Type*} [Fintype U] [Fintype V] :
    (0 : Matrix U V ℝ).linftyRowNorm = 0 := by
  simpa using Matrix.linftyRowNorm_smul (0 : ℝ) (0 : Matrix U V ℝ)

private lemma expectSegmentMatrix_eq_poly {n : ℕ} {Alph : Type*} {Z : Type*}
    {Seed : Type*} [Fintype Seed] (P : ROBP.{_, _, _} n Alph Z) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ n) (G : Seed → Fin (b - a) → Alph) :
    ROBP.expectSegmentMatrix P a b hab hb G =
      ((Fintype.card Seed : ℝ)⁻¹) • ∑ s : Seed, P.segmentMatrix a b hab hb (G s) := rfl

private lemma uniformSegmentMatrix_eq_poly {n : ℕ} {Alph : Type*} [Fintype Alph] {Z : Type*}
    (P : ROBP.{_, _, _} n Alph Z) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    ROBP.uniformSegmentMatrix P a b hab hb = ROBP.expectSegmentMatrix P a b hab hb id := rfl

private lemma genMatrix_eq_poly {n : ℕ} {Alph : Type*} {Z : Type*}
    {Seed : Type*} [Fintype Seed] (P : ROBP.{_, _, _} n Alph Z) (G : Seed → Fin n → Alph) :
    ROBP.genMatrix P G = ((Fintype.card Seed : ℝ)⁻¹) • ∑ s : Seed, P.wordMatrix (G s) := rfl

private lemma uniformMatrix_eq_poly {n : ℕ} {Alph : Type*} [Fintype Alph] {Z : Type*}
    (P : ROBP.{_, _, _} n Alph Z) :
    ROBP.uniformMatrix P = ROBP.genMatrix P id := rfl

private lemma wordMatrix_eq_poly {n : ℕ} {Alph : Type*} {Z : Type*}
    (P : ROBP.{_, _, _} n Alph Z) (x : Fin n → Alph) :
    P.wordMatrix x =
      P.segmentMatrix 0 n (Nat.zero_le n) le_rfl
        (fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.sub_zero n)⟩) := rfl

private lemma spectral_gap_pow_200_le_half : (199 / 200 : ℝ) ^ 200 ≤ 1 / 2 := by
  have h1 : (199 / 200 : ℝ) ≤ Real.exp (-1 / 200 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 200 : ℝ)]
  have h2 : (199 / 200 : ℝ) ^ 200 ≤ Real.exp (-1 : ℝ) := by
    calc (199 / 200 : ℝ) ^ 200
        ≤ (Real.exp (-1 / 200 : ℝ)) ^ 200 := by gcongr
      _ = Real.exp ((200 : ℕ) * (-1 / 200 : ℝ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-1 : ℝ) := by norm_num
  have h3 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  exact h2.trans h3

private lemma inwStepParam_error_le (n w : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((2 ^ Nat.clog 2 (max n 1) : ℕ) : ℝ) *
        ((199 / 200 : ℝ) ^ (2 * inwStepParam n w ε)) * (w : ℝ) ≤ ε / 2 := by
  set k := Nat.clog 2 (max n 1)
  set M := max 1 (Nat.ceil (2 * (2 ^ k : ℝ) * (max w 1 : ℝ) / ε))
  set r := Nat.clog 2 M
  have hpow : (199 / 200 : ℝ) ^ (2 * inwStepParam n w ε) ≤ (1 / 2 : ℝ) ^ r := by
    have hmul : 2 * inwStepParam n w ε = 200 * r := by dsimp [inwStepParam, r, M, k]; ring
    rw [hmul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) spectral_gap_pow_200_le_half r
  have hM_ge : 2 * (2 ^ k : ℝ) * max (w : ℝ) 1 / ε ≤ (2 ^ r : ℝ) := by
    have h1 : 2 * (2 ^ k : ℝ) * max (w : ℝ) 1 / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    exact h1.trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) M)
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hw_le : (w : ℝ) ≤ max (w : ℝ) 1 := le_max_left (w : ℝ) 1
  have hbound : (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ r * max (w : ℝ) 1 ≤ ε / 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    have hmul : 2 * (2 ^ k : ℝ) * max (w : ℝ) 1 ≤ ε * (2 ^ r : ℝ) := by
      linarith [(div_le_iff₀ hε).mp hM_ge]
    have hdiv : (2 ^ k : ℝ) * max (w : ℝ) 1 / (2 ^ r : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ h2r_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    calc (2 ^ k : ℝ) / (2 : ℝ) ^ r * max (w : ℝ) 1
        = (2 ^ k : ℝ) * max (w : ℝ) 1 / (2 ^ r : ℝ) := by ring
      _ ≤ ε / 2 := hdiv
  calc ((2 ^ k : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * inwStepParam n w ε)) * (w : ℝ)
      ≤ ((2 ^ k : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ r) * max (w : ℝ) 1 := by gcongr
    _ = (2 ^ k : ℝ) * (1 / 2 : ℝ) ^ r * max (w : ℝ) 1 := by push_cast; rfl
    _ ≤ ε / 2 := hbound

private lemma inwBaseParam_error_le (n q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * (q : ℝ) / ((2 ^ (2 * inwBaseParam n q ε) : ℕ) : ℝ) ≤ ε / 2 := by
  set M := max 1 (Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε))
  have hc_le : Nat.clog 2 M ≤ 2 * inwBaseParam n q ε := by dsimp [inwBaseParam, M]; omega
  have hM_ge : 2 * (n : ℝ) * (q : ℝ) / ε ≤ ((2 ^ (2 * inwBaseParam n q ε) : ℕ) : ℝ) := by
    have h1 : 2 * (n : ℝ) * (q : ℝ) / ε ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have h2 : M ≤ 2 ^ (2 * inwBaseParam n q ε) :=
      (Nat.le_pow_clog (by decide : 1 < 2) M).trans (Nat.pow_le_pow_right (by decide) hc_le)
    exact h1.trans (by exact_mod_cast h2)
  have hpow_pos : (0 : ℝ) < ((2 ^ (2 * inwBaseParam n q ε) : ℕ) : ℝ) := by positivity
  have hmul : 2 * (n : ℝ) * (q : ℝ) ≤ ε * ((2 ^ (2 * inwBaseParam n q ε) : ℕ) : ℝ) := by
    linarith [(div_le_iff₀ hε).mp hM_ge]
  rw [div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 2)]; linarith

private def inwSeedSplitEquiv (m₀ t k : ℕ) :
    inwSeed m₀ t (k + 1) ≃
      (ZMod (2 ^ (m₀ + 3 * t * k)) × ZMod (2 ^ (m₀ + 3 * t * k))) × (Fin (2 * t) → Fin 8) where
  toFun z := (inwSeedEquiv m₀ t k (z.fst, fun j ↦ z.snd j.castSucc), z.snd (Fin.last k))
  invFun p :=
    (((inwSeedEquiv m₀ t k).symm p.fst).fst,
      fun j : Fin (k + 1) ↦
        if h : j.val < k then ((inwSeedEquiv m₀ t k).symm p.fst).snd ⟨j.val, h⟩ else p.snd)
  left_inv z := by
    rcases z with ⟨u, ws⟩; dsimp only
    rw [(inwSeedEquiv m₀ t k).symm_apply_apply]
    refine Prod.ext rfl (funext fun j ↦ ?_)
    by_cases hj : j.val < k
    · simp only [hj, ↓reduceDIte]; rfl
    · have hjlast : j = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      subst hjlast; simp
  right_inv p := by
    rcases p with ⟨u, w⟩; dsimp only
    have hfun :
        (fun j : Fin k ↦
          if h : j.castSucc.val < k then ((inwSeedEquiv m₀ t k).symm u).snd ⟨j.castSucc.val, h⟩
          else w) = ((inwSeedEquiv m₀ t k).symm u).snd := by
      funext j; simp [j.isLt]
    rw [hfun, (inwSeedEquiv m₀ t k).apply_symm_apply]
    simp

private lemma inwBlockGen_segment_error_le_aux {N w : ℕ} {Z : Type*} (m₀ t : ℕ)
    (P : ROBP.{0, _, _} N (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) Z) (hP : P.width ≤ w) :
    ∀ (k a b : ℕ) (hba : b = a + 2 ^ k) (hb : b ≤ N),
      (ROBP.expectSegmentMatrix P a b (hba ▸ Nat.le_add_right a (2 ^ k)) hb
          (fun z i ↦ inwBlockGen m₀ t k z
            ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hba ▸ Nat.add_sub_cancel_left a (2 ^ k))⟩) -
        ROBP.uniformSegmentMatrix P a b (hba ▸ Nat.le_add_right a (2 ^ k)) hb).linftyRowNorm ≤
        ((2 ^ k - 1 : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) := by
  intro k
  induction k with
  | zero =>
      intro a b hba hb
      let e : inwSeed m₀ t 0 ≃ (Fin (b - a) → ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) :=
        { toFun := fun z _ ↦ z.fst
          invFun := fun x ↦ (x ⟨0, by omega⟩, fun i ↦ Fin.elim0 i)
          left_inv := fun _ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
          right_inv := fun x ↦ funext fun i ↦ congrArg x (Fin.ext (by omega)) }
      have heq :
          ROBP.expectSegmentMatrix P a b (hba ▸ Nat.le_add_right a (2 ^ 0)) hb
              (fun z i ↦ inwBlockGen m₀ t 0 z
                ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hba ▸ Nat.add_sub_cancel_left a (2 ^ 0))⟩) =
            ROBP.uniformSegmentMatrix P a b (hba ▸ Nat.le_add_right a (2 ^ 0)) hb := by
        rw [uniformSegmentMatrix_eq_poly, expectSegmentMatrix_eq_poly, expectSegmentMatrix_eq_poly,
          Fintype.card_congr e]
        congr 1; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [heq, sub_self, linftyRowNorm_zero]; simp
  | succ k ih =>
      intro a b hba hb
      set m := a + 2 ^ k
      have hmb_eq : b = m + 2 ^ k := by dsimp [m]; rw [hba, pow_succ]; omega
      have ham : a ≤ m := Nat.le_add_right a (2 ^ k)
      have hmb : m ≤ b := hmb_eq ▸ Nat.le_add_right m (2 ^ k)
      have hmN : m ≤ N := hmb.trans hb
      set mk := 2 ^ (m₀ + 3 * t * k)
      let φ := inwSeedEquiv m₀ t k
      let A : ZMod mk × ZMod mk → Matrix (P.V ⟨a, by omega⟩) (P.V ⟨m, by omega⟩) ℝ :=
        fun u ↦ P.segmentMatrix a m ham hmN (fun i ↦ inwBlockGen m₀ t k (φ.symm u)
          ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel_left a (2 ^ k))⟩)
      let B : ZMod mk × ZMod mk → Matrix (P.V ⟨m, by omega⟩) (P.V ⟨b, by omega⟩) ℝ :=
        fun v ↦ P.segmentMatrix m b hmb hb (fun i ↦ inwBlockGen m₀ t k (φ.symm v)
          ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hmb_eq ▸ Nat.add_sub_cancel_left m (2 ^ k))⟩)
      let Abar := ((Fintype.card (ZMod mk × ZMod mk) : ℝ)⁻¹) • ∑ u : ZMod mk × ZMod mk, A u
      let Bbar := ((Fintype.card (ZMod mk × ZMod mk) : ℝ)⁻¹) • ∑ v : ZMod mk × ZMod mk, B v
      have hMrec :
          ROBP.expectSegmentMatrix P a b (hba ▸ Nat.le_add_right a (2 ^ (k + 1))) hb
              (fun z i ↦ inwBlockGen m₀ t (k + 1) z ⟨i.val, Nat.lt_of_lt_of_eq i.isLt
                (hba ▸ Nat.add_sub_cancel_left a (2 ^ (k + 1)))⟩) =
            recycledMat (ggTransitionMatrix mk (2 * t)) A B := by
        rw [recycledMat_eq_gg mk (2 * t) A B, expectSegmentMatrix_eq_poly,
          Fintype.card_congr (inwSeedSplitEquiv m₀ t k)]
        congr 1; refine Fintype.sum_equiv (inwSeedSplitEquiv m₀ t k) _ _ fun z ↦ ?_
        rw [ROBP.segmentMatrix_split P ham hmb hb]
        congr 1
        · congr 1; funext i
          have hilt : i.val < 2 ^ k := by have := i.isLt; dsimp [m] at this; omega
          rw [inwBlockGen_succ_left m₀ t k z hilt]
          exact congrArg (fun s ↦ inwBlockGen m₀ t k s ⟨i.val, hilt⟩) (φ.symm_apply_apply _).symm
        · congr 1; funext i
          have hige : ¬ (m - a + i.val < 2 ^ k) := by dsimp [m]; omega
          rw [inwBlockGen_succ_right m₀ t k z hige]
          exact congrArg (inwBlockGen m₀ t k _) (Fin.ext (by dsimp [m]; omega))
      have hAbar_eq :
          Abar = ROBP.expectSegmentMatrix P a m ham hmN (fun z i ↦ inwBlockGen m₀ t k z
            ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (Nat.add_sub_cancel_left a (2 ^ k))⟩) := by
        dsimp only [Abar, A]; rw [expectSegmentMatrix_eq_poly, Fintype.card_congr φ]; congr 1; symm
        exact Fintype.sum_equiv φ _ _ fun z ↦ by
          congr 1; funext i; exact congrArg (inwBlockGen m₀ t k · _) (φ.symm_apply_apply z).symm
      have hBbar_eq :
          Bbar = ROBP.expectSegmentMatrix P m b hmb hb (fun z i ↦ inwBlockGen m₀ t k z
            ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (hmb_eq ▸ Nat.add_sub_cancel_left m (2 ^ k))⟩) := by
        dsimp only [Bbar, B]; rw [expectSegmentMatrix_eq_poly, Fintype.card_congr φ]; congr 1; symm
        exact Fintype.sum_equiv φ _ _ fun z ↦ by
          congr 1; funext i; exact congrArg (inwBlockGen m₀ t k · _) (φ.symm_apply_apply z).symm
      have hrec_err :
          (recycledMat (ggTransitionMatrix mk (2 * t)) A B - Abar * Bbar).linftyRowNorm ≤
            ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) := by
        have h1 := linftyRowNorm_recycledMat_sub_le
          (isBipartiteSpectralExpanderOp_ggTransitionMatrix mk (2 * t)) (A := A) (B := B)
          (fun u ↦ P.isRectRowStochastic_segmentMatrix a m ham hmN _)
          (fun v ↦ P.isRectRowStochastic_segmentMatrix m b hmb hb _)
        have hcm : (Fintype.card (P.V ⟨m, by omega⟩) : ℝ) ≤ (w : ℝ) := by
          exact_mod_cast (P.card_layer_le_width ⟨m, by omega⟩).trans hP
        have hcb : (Fintype.card (P.V ⟨b, by omega⟩) : ℝ) ≤ (w : ℝ) := by
          exact_mod_cast (P.card_layer_le_width ⟨b, by omega⟩).trans hP
        have hsqrt : Real.sqrt ((Fintype.card (P.V ⟨m, by omega⟩) : ℝ) *
            (Fintype.card (P.V ⟨b, by omega⟩) : ℝ)) ≤ (w : ℝ) :=
          (Real.sqrt_le_sqrt (mul_le_mul hcm hcb (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq
            (Real.sqrt_mul_self (Nat.cast_nonneg w))
        exact h1.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
      have hIH_L := hAbar_eq ▸ ih a m rfl hmN
      have hIH_R := hBbar_eq ▸ ih m b hmb_eq hb
      have hhybrid :
          (Abar * Bbar - ROBP.uniformSegmentMatrix P a m ham hmN *
              ROBP.uniformSegmentMatrix P m b hmb hb).linftyRowNorm ≤
            (Abar - ROBP.uniformSegmentMatrix P a m ham hmN).linftyRowNorm +
              (Bbar - ROBP.uniformSegmentMatrix P m b hmb hb).linftyRowNorm :=
        linftyRowNorm_mul_sub_mul_le (A₁ := Abar) (B₁ := Bbar)
          (isRectRowStochastic_uniform_avg A
            (fun u ↦ P.isRectRowStochastic_segmentMatrix a m ham hmN _))
          (ROBP.isRectRowStochastic_uniformSegmentMatrix P m b hmb hb)
      have htri :
          (recycledMat (ggTransitionMatrix mk (2 * t)) A B -
              ROBP.uniformSegmentMatrix P a m ham hmN *
                ROBP.uniformSegmentMatrix P m b hmb hb).linftyRowNorm ≤
            (recycledMat (ggTransitionMatrix mk (2 * t)) A B - Abar * Bbar).linftyRowNorm +
              (Abar * Bbar - ROBP.uniformSegmentMatrix P a m ham hmN *
                ROBP.uniformSegmentMatrix P m b hmb hb).linftyRowNorm := by
        have hsplit :
            recycledMat (ggTransitionMatrix mk (2 * t)) A B -
                ROBP.uniformSegmentMatrix P a m ham hmN *
                  ROBP.uniformSegmentMatrix P m b hmb hb =
              (recycledMat (ggTransitionMatrix mk (2 * t)) A B - Abar * Bbar) +
                (Abar * Bbar - ROBP.uniformSegmentMatrix P a m ham hmN *
                  ROBP.uniformSegmentMatrix P m b hmb hb) := by abel
        rw [hsplit]; exact linftyRowNorm_add_le _ _
      have hpow_arith : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = 2 * ((2 ^ k - 1 : ℕ) : ℝ) + 1 := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        exact_mod_cast (show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ]; omega)
      have hsum3 :
          ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) +
              (((2 ^ k - 1 : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) +
                ((2 ^ k - 1 : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ)) =
            ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) := by
        rw [hpow_arith]; ring
      rw [hMrec, ROBP.uniformSegmentMatrix_split P ham hmb hb]
      exact htri.trans <|
        (add_le_add hrec_err (hhybrid.trans (add_le_add hIH_L hIH_R))).trans_eq hsum3

/-- **Aligned-segment INW fooling bound**: for every aligned block `[a, a + 2^k)` (`a + 2^k ≤ N`)
of any length-`N` ROBP `P` over `ZMod (2 ^ m₀) × ZMod (2 ^ m₀)` with `P.width ≤ w`,
`(ROBP.expectSegmentMatrix ... - ROBP.uniformSegmentMatrix ...).linftyRowNorm ≤
  (2 ^ k - 1) * (199 / 200) ^ (2 * t) * w`. -/
theorem inwBlockGen_segment_error_le {N w : ℕ} {Z : Type*} (m₀ t k a : ℕ)
    (P : ROBP.{0, _, _} N (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) Z)
    (hP : P.width ≤ w) (ha : a + 2 ^ k ≤ N) :
    (ROBP.expectSegmentMatrix P a (a + 2 ^ k) (Nat.le_add_right a (2 ^ k)) ha
        (fun z i ↦ inwBlockGen m₀ t k z ⟨i.val, by omega⟩) -
      ROBP.uniformSegmentMatrix P a (a + 2 ^ k) (Nat.le_add_right a (2 ^ k)) ha).linftyRowNorm ≤
      ((2 ^ k - 1 : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) :=
  inwBlockGen_segment_error_le_aux m₀ t P hP k a (a + 2 ^ k) rfl ha

/-- Full-length INW block transition-matrix error bound: for any length-`2 ^ k` ROBP `P` over
`ZMod (2 ^ m₀) × ZMod (2 ^ m₀)` with `P.width ≤ w`,
`(ROBP.genMatrix P (inwBlockGen m₀ t k) - ROBP.uniformMatrix P).linftyRowNorm ≤
  (2 ^ k - 1) * (199 / 200) ^ (2 * t) * w`. -/
theorem inwBlockGen_linftyRowNorm_sub_le {w : ℕ} {Z : Type*} (m₀ t k : ℕ)
    (P : ROBP.{0, _, _} (2 ^ k) (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) Z) (hP : P.width ≤ w) :
    (ROBP.genMatrix P (inwBlockGen m₀ t k) - ROBP.uniformMatrix P).linftyRowNorm ≤
      ((2 ^ k - 1 : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) := by
  have h1 :
      ROBP.genMatrix P (inwBlockGen m₀ t k) =
        ROBP.expectSegmentMatrix P 0 (2 ^ k) (Nat.zero_le _) le_rfl
          (fun z i ↦ inwBlockGen m₀ t k z ⟨i.val, by omega⟩) := by
    rw [genMatrix_eq_poly, expectSegmentMatrix_eq_poly]; congr 1
  have h2 :
      ROBP.uniformMatrix P = ROBP.uniformSegmentMatrix P 0 (2 ^ k) (Nat.zero_le _) le_rfl := by
    rw [uniformMatrix_eq_poly, genMatrix_eq_poly, uniformSegmentMatrix_eq_poly,
      expectSegmentMatrix_eq_poly]; congr 1
  rw [h1, h2]
  exact inwBlockGen_segment_error_le_aux m₀ t P hP k 0 (2 ^ k) (zero_add _).symm le_rfl

private lemma acceptProb_comap_padLength_eq {n N : ℕ} (hN : n ≤ N) {Alph T : Type}
    [Fintype T] [Nonempty T] (P : ROBP.{0, 0, 0} n Alph Bool) (proj : T → Alph) :
    (Fintype.card (Fin N → T) : ℝ)⁻¹ *
        ∑ x : Fin N → T, (if ((P.comap proj).padLength hN).run x then (1 : ℝ) else 0) =
      (Fintype.card (Fin n → T) : ℝ)⁻¹ *
        ∑ y : Fin n → T, (if P.run (fun i ↦ proj (y i)) then (1 : ℝ) else 0) := by
  let e : (Fin N → T) ≃ (Fin n → T) × (Fin (N - n) → T) :=
    { toFun := fun x ↦
        (fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hN⟩, fun j ↦ x ⟨n + j.val, by omega⟩)
      invFun := fun p i ↦ if h : i.val < n then p.fst ⟨i.val, h⟩ else p.snd ⟨i.val - n, by omega⟩
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases h : i.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun j ↦ by
          have hnot : ¬ (n + j.val < n) := by omega
          dsimp only; split_ifs; exact congrArg p.snd (Fin.ext (by dsimp; omega))) }
  have hcard : (Fintype.card (Fin N → T) : ℝ) =
      (Fintype.card (Fin n → T) : ℝ) * (Fintype.card (Fin (N - n) → T) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hpos : (0 : ℝ) < (Fintype.card (Fin (N - n) → T) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ x : Fin N → T, (if ((P.comap proj).padLength hN).run x then (1 : ℝ) else 0) =
      (Fintype.card (Fin (N - n) → T) : ℝ) *
        ∑ y : Fin n → T, (if P.run (fun i ↦ proj (y i)) then (1 : ℝ) else 0) := by
    have hrew : ∑ x : Fin N → T, (if ((P.comap proj).padLength hN).run x then (1 : ℝ) else 0) =
        ∑ p : (Fin n → T) × (Fin (N - n) → T),
          (if P.run (fun i ↦ proj (p.fst i)) then (1 : ℝ) else 0) :=
      Fintype.sum_equiv e _ _ fun x ↦ by rw [ROBP.padLength_run, ROBP.comap_run]; rfl
    rw [hrew, Fintype.sum_prod_type]
    have hconst : ∀ y : Fin n → T,
        ∑ _z : Fin (N - n) → T, (if P.run (fun i ↦ proj (y i)) then (1 : ℝ) else 0) =
          (Fintype.card (Fin (N - n) → T) : ℝ) *
            (if P.run (fun i ↦ proj (y i)) then (1 : ℝ) else 0) :=
      fun y ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum]
  rw [hcard, hsum]; field_simp [hpos.ne']

private lemma linftyRowNorm_pushforward_uniform_sub_le {n : ℕ} {T Alph : Type}
    [Fintype T] [Nonempty T] [Fintype Alph] [Nonempty Alph]
    (P : ROBP.{0, 0, 0} n Alph Bool) (proj : T → Alph) {δ : ℝ}
    (hδ : ∀ i : Fin n,
      (((Fintype.card T : ℝ)⁻¹) • ∑ u : T, P.stepMatrix i (proj u) -
        ((Fintype.card Alph : ℝ)⁻¹) • ∑ a : Alph, P.stepMatrix i a).linftyRowNorm ≤ δ) :
    (ROBP.genMatrix P (fun (y : Fin n → T) i ↦ proj (y i)) -
        ROBP.uniformMatrix P).linftyRowNorm ≤ (n : ℝ) * δ := by
  have hseg : ∀ (m : ℕ) (hm : m ≤ n),
      (ROBP.expectSegmentMatrix P 0 m (Nat.zero_le m) hm
          (fun (y : Fin (m - 0) → T) i ↦ proj (y i)) -
        ROBP.uniformSegmentMatrix P 0 m (Nat.zero_le m) hm).linftyRowNorm ≤ (m : ℝ) * δ := by
    intro m
    induction m with
    | zero =>
        intro hm
        have h0 : ROBP.expectSegmentMatrix P 0 0 (Nat.zero_le 0) hm
              (fun (y : Fin (0 - 0) → T) i ↦ proj (y i)) =
            ROBP.uniformSegmentMatrix P 0 0 (Nat.zero_le 0) hm := by
          rw [uniformSegmentMatrix_eq_poly, expectSegmentMatrix_eq_poly,
            expectSegmentMatrix_eq_poly]
          let e0 : (Fin (0 - 0) → T) ≃ (Fin (0 - 0) → Alph) :=
            { toFun := fun _ i ↦ Fin.elim0 ⟨i.val, by omega⟩
              invFun := fun _ i ↦ Fin.elim0 ⟨i.val, by omega⟩
              left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 ⟨i.val, by omega⟩
              right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 ⟨i.val, by omega⟩ }
          rw [Fintype.card_congr e0]; congr 1
          exact Fintype.sum_equiv e0 _ _ fun _ ↦ by
            congr 1; funext i; exact Fin.elim0 ⟨i.val, by omega⟩
        rw [h0, sub_self, linftyRowNorm_zero]; simp
    | succ m ih =>
        intro hm
        have hm0 : 0 ≤ m := Nat.zero_le m; have hmm : m ≤ m + 1 := Nat.le_succ m
        have hmN : m ≤ n := Nat.le_of_succ_le hm
        have hL_split : ROBP.expectSegmentMatrix P 0 (m + 1) (Nat.zero_le (m + 1)) hm
              (fun (y : Fin (m + 1 - 0) → T) i ↦ proj (y i)) =
            ROBP.expectSegmentMatrix P 0 m hm0 hmN (fun (y : Fin (m - 0) → T) i ↦ proj (y i)) *
              ROBP.expectSegmentMatrix P m (m + 1) hmm hm (fun (u : T) _ ↦ proj u) := by
          let e : (Fin (m + 1 - 0) → T) ≃ (Fin (m - 0) → T) × T :=
            { toFun := fun y ↦ (fun i ↦ y ⟨i.val, by omega⟩, y ⟨m, by omega⟩)
              invFun := fun p i ↦ if h : i.val < m then p.fst ⟨i.val, by omega⟩ else p.snd
              left_inv := fun y ↦ funext fun i ↦ by
                by_cases h : i.val < m
                · simp [h]
                · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
              right_inv := fun p ↦ Prod.ext
                (funext fun i ↦ by
                  have hi : i.val < m := by omega
                  dsimp only; split_ifs; rfl)
                (by simp) }
          rw [← ROBP.expectSegmentMatrix_prod P hm0 hmm hm,
            expectSegmentMatrix_eq_poly, expectSegmentMatrix_eq_poly, Fintype.card_congr e]
          congr 1; refine Fintype.sum_equiv e _ _ fun y ↦ ?_
          congr 1; funext i
          by_cases h : i.val < m - 0
          · simp only [e, Equiv.coe_fn_mk, h, ↓reduceDIte]
          · simp only [e, Equiv.coe_fn_mk, h, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
        have hstep_norm : (ROBP.expectSegmentMatrix P m (m + 1) hmm hm (fun (u : T) _ ↦ proj u) -
            ROBP.uniformSegmentMatrix P m (m + 1) hmm hm).linftyRowNorm ≤ δ := by
          have hL1 : ROBP.expectSegmentMatrix P m (m + 1) hmm hm (fun (u : T) _ ↦ proj u) =
              ((Fintype.card T : ℝ)⁻¹) • ∑ u : T, P.stepMatrix ⟨m, hm⟩ (proj u) := by
            rw [expectSegmentMatrix_eq_poly]; congr 1
            exact Finset.sum_congr rfl fun u _ ↦ P.segmentMatrix_succ_eq_stepMatrix m hm _
          have hR1 : ROBP.uniformSegmentMatrix P m (m + 1) hmm hm =
              ((Fintype.card Alph : ℝ)⁻¹) • ∑ a : Alph, P.stepMatrix ⟨m, hm⟩ a := by
            let eA : (Fin (m + 1 - m) → Alph) ≃ Alph :=
              { toFun := fun x ↦ x ⟨0, by omega⟩, invFun := fun a _ ↦ a
                left_inv := fun x ↦ funext fun i ↦ congrArg x (Fin.ext (by omega))
                right_inv := fun _ ↦ rfl }
            rw [uniformSegmentMatrix_eq_poly, expectSegmentMatrix_eq_poly, Fintype.card_congr eA]
            congr 1
            exact Fintype.sum_equiv eA _ _ fun x ↦ P.segmentMatrix_succ_eq_stepMatrix m hm x
          rw [hL1, hR1]; exact hδ ⟨m, hm⟩
        rw [hL_split, ROBP.uniformSegmentMatrix_split P hm0 hmm hm]
        have hmul := linftyRowNorm_mul_sub_mul_le
          (A₂ := ROBP.uniformSegmentMatrix P 0 m hm0 hmN)
          (B₁ := ROBP.expectSegmentMatrix P m (m + 1) hmm hm (fun (u : T) _ ↦ proj u))
          (ROBP.isRectRowStochastic_expectSegmentMatrix P 0 m hm0 hmN
            (fun (y : Fin (m - 0) → T) i ↦ proj (y i)))
          (ROBP.isRectRowStochastic_uniformSegmentMatrix P m (m + 1) hmm hm)
        exact hmul.trans ((add_le_add (ih hmN) hstep_norm).trans_eq (by push_cast; ring))
  have hgen : ROBP.genMatrix P (fun (y : Fin n → T) i ↦ proj (y i)) =
      ROBP.expectSegmentMatrix P 0 n (Nat.zero_le n) le_rfl
        (fun (y : Fin (n - 0) → T) i ↦ proj (y i)) := by
    rw [genMatrix_eq_poly, expectSegmentMatrix_eq_poly]; congr 1
  have hunif : ROBP.uniformMatrix P = ROBP.uniformSegmentMatrix P 0 n (Nat.zero_le n) le_rfl := by
    rw [uniformMatrix_eq_poly, genMatrix_eq_poly, uniformSegmentMatrix_eq_poly,
      expectSegmentMatrix_eq_poly]; congr 1
  rw [hgen, hunif]; exact hseg n le_rfl

private def torusToFinEquiv (m₀ : ℕ) :
    ZMod (2 ^ m₀) × ZMod (2 ^ m₀) ≃ Fin (2 ^ (2 * m₀)) :=
  let e : ZMod (2 ^ m₀) ≃ Fin (2 ^ m₀) :=
    { toFun := fun x ↦ ⟨x.val, x.val_lt⟩
      invFun := fun i ↦ (i.val : ZMod (2 ^ m₀))
      left_inv := fun x ↦ ZMod.natCast_zmod_val x
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  ((Equiv.prodCongr e e).trans finProdFinEquiv).trans
    (finCongr (by rw [← pow_add]; congr 1; ring))

private lemma torusToNat_eq_val (m₀ : ℕ) (p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) :
    torusToNat m₀ p = (torusToFinEquiv m₀ p).val := by
  simp only [torusToNat, torusToFinEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, finProdFinEquiv, finCongr, Equiv.coe_fn_mk,
    Fin.val_cast]
  ring

private lemma card_fiber_mod_eq (N q : ℕ) [NeZero q] (a : Fin q) :
    (Finset.univ.filter fun k : Fin N ↦ k.val % q = a.val).card =
      N / q + if a.val < N % q then 1 else 0 := by
  have hqpos : 0 < q := NeZero.pos q
  let s := Finset.univ.filter fun k : Fin N ↦ k.val % q = a.val
  let m := N / q + if a.val < N % q then 1 else 0
  have hbij : s.card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun k _ ↦ ⟨k.val / q, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ ?_) (fun j _ ↦ ?_)
    · rename_i k hk
      have hdiv : k.val = q * (k.val / q) + a.val := by
        have := Nat.div_add_mod k.val q; have := (Finset.mem_filter.mp hk).right; omega
      have hN : N = q * (N / q) + N % q := (Nat.div_add_mod N q).symm
      dsimp only [m]; split_ifs with ha
      · by_contra hge
        have h2 : q * (N / q) + q ≤ q * (k.val / q) :=
          (show q * (N / q) + q = q * (N / q + 1) by ring) ▸ Nat.mul_le_mul_left q (by omega)
        have := k.isLt; have := Nat.mod_lt N hqpos; omega
      · by_contra hge
        have h2 : q * (N / q) ≤ q * (k.val / q) := Nat.mul_le_mul_left q (by omega)
        have := k.isLt; omega
    · have h1 := (Finset.mem_filter.mp hk₁).right
      have h2 := (Finset.mem_filter.mp hk₂).right
      have hmul : q * (k₁.val / q) = q * (k₂.val / q) := congrArg (q * ·) (congrArg Fin.val h)
      have := Nat.div_add_mod k₁.val q; have := Nat.div_add_mod k₂.val q; exact Fin.ext (by omega)
    · have hlt : q * j.val + a.val < N := by
        have hj : j.val < m := j.isLt
        have hN : N = q * (N / q) + N % q := (Nat.div_add_mod N q).symm
        dsimp only [m] at hj; split_ifs at hj with ha
        · by_cases hj2 : j.val < N / q
          · have hmul : q * j.val + q ≤ q * (N / q) :=
              (show q * j.val + q = q * (j.val + 1) by ring) ▸ Nat.mul_le_mul_left q (by omega)
            have := a.isLt; omega
          · have hjeq : j.val = N / q := by omega
            rw [hjeq]; omega
        · have hmul : q * j.val + q ≤ q * (N / q) :=
            (show q * j.val + q = q * (j.val + 1) by ring) ▸ Nat.mul_le_mul_left q (by omega)
          have := a.isLt; omega
      refine ⟨⟨q * j.val + a.val, hlt⟩, ?_, Fin.ext ?_⟩
      · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
      · dsimp only; rw [Nat.mul_add_div hqpos, Nat.div_eq_of_lt a.isLt, add_zero]
  simpa [s, m] using hbij

private lemma card_fiber_torusModProj (m₀ q : ℕ) [NeZero q] (a : Fin q) :
    (Finset.univ.filter fun p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀) ↦ torusModProj m₀ q p = a).card =
      2 ^ (2 * m₀) / q + if a.val < 2 ^ (2 * m₀) % q then 1 else 0 := by
  have heq :
      (Finset.univ.filter fun p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀) ↦ torusModProj m₀ q p = a).card =
        (Finset.univ.filter fun k : Fin (2 ^ (2 * m₀)) ↦ k.val % q = a.val).card := by
    refine Finset.card_bij (fun p _ ↦ torusToFinEquiv m₀ p) ?_
      (fun _ _ _ _ h ↦ (torusToFinEquiv m₀).injective h) ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← torusToNat_eq_val m₀ p]; exact congrArg Fin.val (Finset.mem_filter.mp hp).right
    · intro k hk
      refine ⟨(torusToFinEquiv m₀).symm k, ?_, (torusToFinEquiv m₀).apply_symm_apply k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine Fin.ext ?_; dsimp only [torusModProj]
      rw [torusToNat_eq_val, (torusToFinEquiv m₀).apply_symm_apply k]
      exact (Finset.mem_filter.mp hk).right
  rw [heq]; exact card_fiber_mod_eq (2 ^ (2 * m₀)) q a

private lemma stepMatrix_torusModProj_sub_le {n : ℕ} (m₀ q : ℕ) [NeZero q]
    (P : ROBP.{0, 0, 0} n (Fin q) Bool) (i : Fin n) :
    (((Fintype.card (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) : ℝ)⁻¹) •
        ∑ p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀), P.stepMatrix i (torusModProj m₀ q p) -
      ((Fintype.card (Fin q) : ℝ)⁻¹) • ∑ a : Fin q, P.stepMatrix i a).linftyRowNorm ≤
      if q ∣ 2 ^ (2 * m₀) then 0 else (q : ℝ) / ((2 ^ (2 * m₀) : ℕ) : ℝ) := by
  set N := 2 ^ (2 * m₀)
  have hNcard : Fintype.card (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) = N := by
    simp only [Fintype.card_prod, ZMod.card, N, ← pow_add]; congr 1; ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let c : Fin q → ℝ := fun a ↦
    ((Finset.univ.filter fun p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀) ↦
      torusModProj m₀ q p = a).card : ℝ) / (N : ℝ)
  have hfiber_sum :
      ((Fintype.card (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) : ℝ)⁻¹) •
          ∑ p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀), P.stepMatrix i (torusModProj m₀ q p) =
        ∑ a : Fin q, c a • P.stepMatrix i a := by
    rw [hNcard, ← Finset.sum_fiberwise_of_maps_to (g := torusModProj m₀ q)
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst : ∑ p ∈ Finset.univ.filter (fun p ↦ torusModProj m₀ q p = a),
        P.stepMatrix i (torusModProj m₀ q p) =
        ((Finset.univ.filter (fun p ↦ torusModProj m₀ q p = a)).card : ℝ) • P.stepMatrix i a := by
      calc ∑ p ∈ Finset.univ.filter (fun p ↦ torusModProj m₀ q p = a),
              P.stepMatrix i (torusModProj m₀ q p)
          = ∑ _p ∈ Finset.univ.filter (fun p ↦ torusModProj m₀ q p = a), P.stepMatrix i a :=
            Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).right]
        _ = (Finset.univ.filter (fun p ↦ torusModProj m₀ q p = a)).card • P.stepMatrix i a :=
            Finset.sum_const _
        _ = ((Finset.univ.filter (fun p ↦ torusModProj m₀ q p = a)).card : ℝ) •
              P.stepMatrix i a := (Nat.cast_smul_eq_nsmul ℝ _ _).symm
    dsimp only [c]; rw [hconst, smul_smul, div_eq_inv_mul]
  have hdiff :
      ((Fintype.card (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) : ℝ)⁻¹) •
          ∑ p : ZMod (2 ^ m₀) × ZMod (2 ^ m₀), P.stepMatrix i (torusModProj m₀ q p) -
        ((Fintype.card (Fin q) : ℝ)⁻¹) • ∑ a : Fin q, P.stepMatrix i a =
      ∑ a : Fin q, (c a - (q : ℝ)⁻¹) • P.stepMatrix i a := by
    rw [hfiber_sum, Fintype.card_fin, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [sub_smul]
  have hsum_le :
      (∑ a : Fin q, (c a - (q : ℝ)⁻¹) • P.stepMatrix i a).linftyRowNorm ≤
        ∑ a : Fin q, |c a - (q : ℝ)⁻¹| := by
    refine (linftyRowNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [Matrix.linftyRowNorm_smul]
    exact (mul_le_mul_of_nonneg_left
      (isRectRowStochastic_linftyRowNorm_le_one (P.isRectRowStochastic_stepMatrix i a))
      (abs_nonneg _)).trans_eq (mul_one _)
  rw [hdiff]; refine hsum_le.trans ?_
  split_ifs with hdvd
  · have hzero : ∀ a : Fin q, |c a - (q : ℝ)⁻¹| = 0 := fun a ↦ by
      dsimp only [c]; rw [card_fiber_torusModProj m₀ q a, Nat.mod_eq_zero_of_dvd hdvd]
      simp only [Nat.not_lt_zero, ite_false, add_zero]
      have hrat : ((N / q : ℕ) : ℝ) / (N : ℝ) = (q : ℝ)⁻¹ := by
        rw [div_eq_iff hNpos.ne']
        have : ((N / q : ℕ) : ℝ) * (q : ℝ) = (N : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
        field_simp [hqpos.ne']; linarith
      rw [hrat, sub_self, abs_zero]
    simp_rw [hzero, Finset.sum_const_zero]; exact le_rfl
  · have hpt : ∀ a : Fin q, |c a - (q : ℝ)⁻¹| ≤ 1 / (N : ℝ) := fun a ↦ by
      dsimp only [c]; rw [card_fiber_torusModProj m₀ q a]
      have hNdiv : q * (N / q) ≤ N ∧ N < q * (N / q + 1) := by
        have hdm := Nat.div_add_mod N q; have hmlt := Nat.mod_lt N (NeZero.pos q)
        constructor <;> [omega; (rw [mul_add, mul_one]; omega)]
      have hlo : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := (le_div_iff₀ hqpos).mpr <|
        (show ((N / q : ℕ) : ℝ) * (q : ℝ) = ((q * (N / q) : ℕ) : ℝ) by push_cast; ring) ▸
          (by exact_mod_cast hNdiv.left)
      have hhi : (N : ℝ) / (q : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := (div_le_iff₀ hqpos).mpr <|
        (show (((N / q : ℕ) : ℝ) + 1) * (q : ℝ) = ((q * (N / q + 1) : ℕ) : ℝ) by
          push_cast; ring) ▸ (by exact_mod_cast hNdiv.right.le)
      have hcb : ((N / q : ℕ) : ℝ) ≤ ((N / q + if a.val < N % q then 1 else 0 : ℕ) : ℝ) ∧
          ((N / q + if a.val < N % q then 1 else 0 : ℕ) : ℝ) ≤ ((N / q : ℕ) : ℝ) + 1 := by
        split_ifs <;> push_cast <;> constructor <;> linarith
      have habs : |((N / q + if a.val < N % q then 1 else 0 : ℕ) : ℝ) - (N : ℝ) / (q : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have heq : ((N / q + if a.val < N % q then 1 else 0 : ℕ) : ℝ) / (N : ℝ) - (q : ℝ)⁻¹ =
          (((N / q + if a.val < N % q then 1 else 0 : ℕ) : ℝ) - (N : ℝ) / (q : ℝ)) / (N : ℝ) := by
        field_simp [hNpos.ne', hqpos.ne']
      rw [heq, abs_div, abs_of_pos hNpos]; exact div_le_div_of_nonneg_right habs hNpos.le
    exact (Finset.sum_le_sum fun a _ ↦ hpt a).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div])

private lemma inwGen_fools_fin_aux {n w q m₀ : ℕ} [NeZero q] {ε : ℝ} (hε : 0 < ε)
    (hround : (n : ℝ) * (if q ∣ 2 ^ (2 * m₀) then 0 else (q : ℝ) / ((2 ^ (2 * m₀) : ℕ) : ℝ)) ≤
      ε / 2) :
    IsROBPPseudorandomGenerator
      (inwGen m₀ (inwStepParam n w ε) n (torusModProj m₀ q)) w ε := by
  intro P hP
  set k := Nat.clog 2 (max n 1); set t := inwStepParam n w ε; set proj := torusModProj m₀ q
  have hnk : n ≤ 2 ^ k :=
    le_trans (le_max_left n 1) (Nat.le_pow_clog (by decide : 1 < 2) (max n 1))
  let Q : ROBP.{0, 0, 0} (2 ^ k) (ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) Bool :=
    (P.comap proj).padLength hnk
  have hQw : Q.width ≤ w :=
    (ROBP.padLength_width_le hnk (P.comap proj)).trans ((P.comap_width_le proj).trans hP)
  have hgen_eq : ∑ z : inwSeed m₀ t k, (if P.run (inwGen m₀ t n proj z) then (1 : ℝ) else 0) =
      ∑ z : inwSeed m₀ t k, (if Q.run (inwBlockGen m₀ t k z) then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun z _ ↦ by
      have hrun : Q.run (inwBlockGen m₀ t k z) = P.run (inwGen m₀ t n proj z) := by
        dsimp only [Q]; rw [ROBP.padLength_run, ROBP.comap_run]; rfl
      rw [hrun]
  let pG := (Fintype.card (inwSeed m₀ t k) : ℝ)⁻¹ *
    ∑ z : inwSeed m₀ t k, (if Q.run (inwBlockGen m₀ t k z) then (1 : ℝ) else 0)
  let pQ := (Fintype.card (Fin (2 ^ k) → ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) : ℝ)⁻¹ *
    ∑ x : Fin (2 ^ k) → ZMod (2 ^ m₀) × ZMod (2 ^ m₀), (if Q.run x then (1 : ℝ) else 0)
  let pP := (Fintype.card (Fin n → Fin q) : ℝ)⁻¹ *
    ∑ x : Fin n → Fin q, (if P.run x then (1 : ℝ) else 0)
  have hterm1 : |pG - pQ| ≤ ε / 2 := by
    have h3 : ((2 ^ k - 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 ^ k) 1
    calc |pG - pQ| ≤ (ROBP.genMatrix Q (inwBlockGen m₀ t k) - ROBP.uniformMatrix Q).linftyRowNorm :=
          ROBP.abs_acceptProb_sub_le_linftyRowNorm Q (inwBlockGen m₀ t k)
      _ ≤ ((2 ^ k - 1 : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) :=
          inwBlockGen_linftyRowNorm_sub_le m₀ t k Q hQw
      _ ≤ ((2 ^ k : ℕ) : ℝ) * ((199 / 200 : ℝ) ^ (2 * t)) * (w : ℝ) := by gcongr
      _ ≤ ε / 2 := inwStepParam_error_le n w hε
  have hterm2 : |pQ - pP| ≤ ε / 2 := by
    dsimp only [pQ, pP]; rw [acceptProb_comap_padLength_eq hnk P proj]
    exact (ROBP.abs_acceptProb_sub_le_linftyRowNorm P
        (fun (y : Fin n → ZMod (2 ^ m₀) × ZMod (2 ^ m₀)) i ↦ proj (y i))).trans
      ((linftyRowNorm_pushforward_uniform_sub_le P proj
        (fun i ↦ stepMatrix_torusModProj_sub_le m₀ q P i)).trans hround)
  rw [ROBP.fools_def, hgen_eq]
  change |pG - pP| ≤ ε
  linarith [abs_sub_le pG pQ pP]

/-- **INW fooling theorem for power-of-two alphabets (zero rounding loss)**: whenever `b ≤ 2 * m₀`
and `0 < ε`, the computable INW generator with `t = inwStepParam n w ε` and
`torusModProj m₀ (2 ^ b)` is an `ε`-PRG for length-`n`, width-`w` Boolean ROBPs over
`Fin (2 ^ b)`. -/
theorem inwGen_fools_two_pow {n w b m₀ : ℕ} {ε : ℝ} (hb : b ≤ 2 * m₀) (hε : 0 < ε) :
    IsROBPPseudorandomGenerator
      (inwGen m₀ (inwStepParam n w ε) n (torusModProj m₀ (2 ^ b))) w ε := by
  refine inwGen_fools_fin_aux hε ?_
  have hdvd : 2 ^ b ∣ 2 ^ (2 * m₀) := Nat.pow_dvd_pow 2 hb
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hdvd).elim), mul_zero]; linarith

/-- **INW fooling theorem for Boolean ROBPs**: for any `m₀ ≥ 1` and `0 < ε`, projecting
`torusModProj m₀ 2` to `Bool` yields a computable `ε`-PRG for length-`n`, width-`w` Boolean ROBPs
over `Bool`. -/
theorem inwGen_fools_bool {n w m₀ : ℕ} {ε : ℝ} (hm₀ : 1 ≤ m₀) (hε : 0 < ε) :
    IsROBPPseudorandomGenerator
      (inwGen m₀ (inwStepParam n w ε) n (fun p ↦ decide ((torusModProj m₀ 2 p).val = 1))) w ε := by
  intro P hP
  let toBool : Fin (2 ^ 1) → Bool := fun a ↦ decide (a.val = 1)
  let e : Fin (2 ^ 1) ≃ Bool :=
    { toFun := toBool, invFun := fun b ↦ if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
      left_inv := fun a ↦ by fin_cases a <;> rfl, right_inv := fun b ↦ by cases b <;> rfl }
  have hQ := inwGen_fools_two_pow (n := n) (w := w) (b := 1) (m₀ := m₀) (by omega) hε
    (P.comap toBool) ((P.comap_width_le toBool).trans hP)
  rw [ROBP.fools_def] at hQ ⊢
  have hgen : ∑ s : inwSeed m₀ (inwStepParam n w ε) (Nat.clog 2 (max n 1)),
        (if (P.comap toBool).run (inwGen m₀ (inwStepParam n w ε) n (torusModProj m₀ (2 ^ 1)) s)
          then (1 : ℝ) else 0) =
      ∑ s : inwSeed m₀ (inwStepParam n w ε) (Nat.clog 2 (max n 1)),
        (if P.run (inwGen m₀ (inwStepParam n w ε) n
            (fun p ↦ decide ((torusModProj m₀ 2 p).val = 1)) s) then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [ROBP.comap_run]; rfl
  let eFun : (Fin n → Fin (2 ^ 1)) ≃ (Fin n → Bool) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  have hunif : (Fintype.card (Fin n → Fin (2 ^ 1)) : ℝ)⁻¹ *
        ∑ x : Fin n → Fin (2 ^ 1), (if (P.comap toBool).run x then (1 : ℝ) else 0) =
      (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
        ∑ x : Fin n → Bool, (if P.run x then (1 : ℝ) else 0) := by
    rw [Fintype.card_congr eFun]; congr 1
    exact Fintype.sum_equiv eFun _ _ fun x ↦ by rw [ROBP.comap_run]; rfl
  rwa [hgen, hunif] at hQ

/-- **INW fooling theorem for general finite alphabets `Fin q`**: for any `n, w : ℕ`, `[NeZero q]`,
and `0 < ε`, the computable INW generator with parameters `inwBaseParam n q ε` and
`inwStepParam n w ε` is an `ε`-PRG for length-`n`, width-`w` Boolean ROBPs over `Fin q`. -/
theorem inwGen_fools_fin {n w q : ℕ} [NeZero q] {ε : ℝ} (hε : 0 < ε) :
    IsROBPPseudorandomGenerator
      (inwGen (inwBaseParam n q ε) (inwStepParam n w ε) n
        (torusModProj (inwBaseParam n q ε) q)) w ε := by
  refine inwGen_fools_fin_aux hε ?_
  split_ifs
  · rw [mul_zero]; linarith
  · calc (n : ℝ) * ((q : ℝ) / ((2 ^ (2 * inwBaseParam n q ε) : ℕ) : ℝ))
        = (n : ℝ) * (q : ℝ) / ((2 ^ (2 * inwBaseParam n q ε) : ℕ) : ℝ) := by ring
      _ ≤ ε / 2 := inwBaseParam_error_le n q hε

private lemma pow_clog_two_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; decide
  · have h1m : 1 < m := by omega
    have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide : 1 < 2) h1m
    have hlt := Nat.pow_pred_clog_lt_self 2 h1m
    rw [Nat.pred_eq_sub_one] at hlt
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

private lemma max_one_ceil_le_add_one {x : ℝ} (hx : 0 ≤ x) :
    ((max 1 (Nat.ceil x) : ℕ) : ℝ) ≤ x + 1 := by
  rcases le_total 1 (Nat.ceil x) with h | h
  · rw [max_eq_right h]; exact (Nat.ceil_lt_add_one hx).le
  · rw [max_eq_left h]; push_cast; linarith

/-- Explicit logarithmic seed-length bound for the INW generator:
`inwSeedBits (inwBaseParam n q ε) (inwStepParam n w ε) (Nat.clog 2 (max n 1))` is bounded by
`601 * (log₂ n + 1) * (log₂ (4 * n * max q 1 * max w 1 / ε + 1) + 2)` for `1 ≤ n` and `0 < ε`. -/
theorem inwSeedBits_le_log_mul_log {n w q : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : 0 < ε) :
    (inwSeedBits (inwBaseParam n q ε) (inwStepParam n w ε) (Nat.clog 2 (max n 1)) : ℝ) ≤
      601 * (Real.logb 2 (n : ℝ) + 1) *
        (Real.logb 2 (4 * (n : ℝ) * max (q : ℝ) 1 * max (w : ℝ) 1 / ε + 1) + 2) := by
  set k := Nat.clog 2 (max n 1); set m₀ := inwBaseParam n q ε; set t := inwStepParam n w ε
  set X : ℝ := 4 * (n : ℝ) * max (q : ℝ) 1 * max (w : ℝ) 1 / ε + 1; set L : ℝ := Real.logb 2 X
  have hmaxn : max n 1 = n := max_eq_left hn
  have h0 : 0 ≤ 4 * (n : ℝ) * max (q : ℝ) 1 * max (w : ℝ) 1 / ε := by positivity
  have h1X : 1 ≤ X := by dsimp [X]; linarith
  have hL_nn : 0 ≤ L := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1X
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)
  have hk_le : (k : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    dsimp [k]; rw [hmaxn]; exact nat_clog_two_le_logb_add_one hn
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
    have : 2 ^ k ≤ 2 * n := by dsimp [k]; rw [hmaxn]; exact pow_clog_two_le_two_mul hn
    exact_mod_cast this
  have hq_le : (q : ℝ) ≤ max (q : ℝ) 1 := le_max_left _ _
  have h1q : (1 : ℝ) ≤ max (q : ℝ) 1 := le_max_right _ _
  have h1w : (1 : ℝ) ≤ max (w : ℝ) 1 := le_max_right _ _
  have hm₀_le : (2 * m₀ : ℝ) ≤ L + 2 := by
    set Mb := max 1 (Nat.ceil (2 * (n : ℝ) * (q : ℝ) / ε))
    have h2m₀ : 2 * m₀ ≤ Nat.clog 2 Mb + 1 := by dsimp [m₀, inwBaseParam, Mb]; omega
    have hMb_pos : 1 ≤ Mb := le_max_left 1 _
    have hnum : 2 * (n : ℝ) * (q : ℝ) ≤ 4 * (n : ℝ) * max (q : ℝ) 1 * max (w : ℝ) 1 :=
      (show 2 * (n : ℝ) * (q : ℝ) ≤ 4 * (n : ℝ) * max (q : ℝ) 1 by nlinarith [hq_le, h1q]).trans
        (le_mul_of_one_le_right (by positivity) h1w)
    have hMb_le : (Mb : ℝ) ≤ X :=
      (max_one_ceil_le_add_one (by positivity)).trans (by dsimp [X]; gcongr)
    have hcast : (2 * m₀ : ℝ) ≤ (Nat.clog 2 Mb : ℝ) + 1 := by exact_mod_cast h2m₀
    linarith [nat_clog_two_le_logb_add_one hMb_pos,
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hMb_pos) hMb_le]
  have ht_le : (t : ℝ) ≤ 100 * (L + 1) := by
    set Mt := max 1 (Nat.ceil (2 * (2 ^ k : ℝ) * (max w 1 : ℝ) / ε))
    have hMt_pos : 1 ≤ Mt := le_max_left 1 _
    have hnum : 2 * (2 ^ k : ℝ) * max (w : ℝ) 1 ≤ 4 * (n : ℝ) * max (q : ℝ) 1 * max (w : ℝ) 1 :=
      calc 2 * (2 ^ k : ℝ) * max (w : ℝ) 1 ≤ 2 * (2 * (n : ℝ)) * max (w : ℝ) 1 := by gcongr
        _ = 4 * (n : ℝ) * max (w : ℝ) 1 := by ring
        _ ≤ 4 * (n : ℝ) * max (w : ℝ) 1 * max (q : ℝ) 1 :=
            le_mul_of_one_le_right (by positivity) h1q
        _ = 4 * (n : ℝ) * max (q : ℝ) 1 * max (w : ℝ) 1 := by ring
    have hMt_le : (Mt : ℝ) ≤ X :=
      (max_one_ceil_le_add_one (by positivity)).trans (by dsimp [X]; gcongr)
    have hteq : (t : ℝ) = 100 * (Nat.clog 2 Mt : ℝ) := by
      dsimp [t, inwStepParam, Mt, k]; push_cast; ring
    linarith [nat_clog_two_le_logb_add_one hMt_pos,
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hMt_pos) hMt_le]
  have hbits : (inwSeedBits m₀ t k : ℝ) = (2 * m₀ : ℝ) + 6 * (t : ℝ) * (k : ℝ) := by
    dsimp [inwSeedBits]; push_cast; ring
  have htermA : (2 * m₀ : ℝ) ≤ 1 * (Real.logb 2 (n : ℝ) + 1) * (L + 2) := by
    nlinarith [hm₀_le, hlogn_nn, hL_nn]
  have htermB : 6 * (t : ℝ) * (k : ℝ) ≤ 600 * (Real.logb 2 (n : ℝ) + 1) * (L + 2) := by
    have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; have ht_nn : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
    calc 6 * (t : ℝ) * (k : ℝ) ≤ 6 * (100 * (L + 1)) * (Real.logb 2 (n : ℝ) + 1) := by gcongr
      _ = 600 * (Real.logb 2 (n : ℝ) + 1) * (L + 1) := by ring
      _ ≤ 600 * (Real.logb 2 (n : ℝ) + 1) * (L + 2) := by nlinarith [hlogn_nn]
  rw [hbits]; linarith

private lemma max_nat_le_poly {v d : ℕ} {C x : ℝ} (hC : 0 < C) (hx : 1 ≤ x)
    (hv : (v : ℝ) ≤ C * x ^ d) :
    max (v : ℝ) 1 ≤ max C 1 * (x + 2) ^ d := by
  have hx2 : 1 ≤ x + 2 := by linarith
  have hpow : x ^ d ≤ (x + 2) ^ d := by gcongr; linarith
  have h1 : (1 : ℝ) ≤ max C 1 * (x + 2) ^ d := by
    have hpow1 : (1 : ℝ) ≤ (x + 2) ^ d := one_le_pow₀ hx2
    nlinarith [le_max_right C 1]
  exact max_le (hv.trans (by gcongr; exact le_max_left C 1)) h1

/-- **Asymptotic `O((log n)^2)` seed length in the polynomial regime**: whenever the width `w(n)`,
alphabet size `q(n)`, and inverse error `1 / ε(n)` are polynomially bounded in `n` (with
eventually positive `ε(n)`), the INW generator seed bit-length is `O((Real.log n) ^ 2)`. -/
theorem inwSeedBits_poly_isBigO_log_sq {w q : ℕ → ℕ} {ε : ℕ → ℝ}
    (hw : Computability.IsPoly (fun n ↦ (w n : ℝ)))
    (hq : Computability.IsPoly (fun n ↦ (q n : ℝ)))
    (hε_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < ε n)
    (hε_inv : Computability.IsPoly (fun n ↦ (ε n)⁻¹)) :
    Computability.IsBigO
      (fun n : ℕ ↦
        (inwSeedBits (inwBaseParam n (q n) (ε n)) (inwStepParam n (w n) (ε n))
          (Nat.clog 2 (max n 1)) : ℝ))
      (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2) := by
  rw [Computability.isPoly_iff] at hw hq hε_inv
  rcases hw with ⟨Cw, dw, Nw, hCw, hwb⟩; rcases hq with ⟨Cq, dq, Nq, hCq, hqb⟩
  rcases hε_inv with ⟨Cε, dε, Nε, hCε, hεb⟩
  rcases Filter.eventually_atTop.mp hε_pos with ⟨Npos, hpos⟩
  let C : ℝ := 4 * max Cq 1 * max Cw 1 * Cε + 1; let D : ℕ := 1 + dq + dw + dε
  have hposC : 0 < 4 * max Cq 1 * max Cw 1 * Cε := by positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hlogC_nn : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hC1
  let A : ℝ := 601 * (2 * ((D : ℝ) + 1) + (Real.logb 2 C + 2) + 1)
  let B : ℝ := 601 * (Real.logb 2 C + 2)
  refine isBigO_log_sq_of_le_logb_sq (C := A) (D := B) (by positivity) (by positivity) ?_
  refine Filter.eventually_atTop.mpr ⟨max (max Nw Nq) (max Nε (max Npos 1)), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnpos : 0 < ε n := hpos n
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hnw : Nw ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hnq : Nq ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnε : Nε ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hseed := inwSeedBits_le_log_mul_log (n := n) (w := w n) (q := q n) hn1 hnpos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2_ge1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hw_bound : max (w n : ℝ) 1 ≤ max Cw 1 * (n + 2 : ℝ) ^ dw := max_nat_le_poly hCw hn_ge1
    (by have := hwb n hnw; rwa [abs_of_nonneg (Nat.cast_nonneg _)] at this)
  have hq_bound : max (q n : ℝ) 1 ≤ max Cq 1 * (n + 2 : ℝ) ^ dq := max_nat_le_poly hCq hn_ge1
    (by have := hqb n hnq; rwa [abs_of_nonneg (Nat.cast_nonneg _)] at this)
  have hε1 : (ε n)⁻¹ ≤ Cε * (n : ℝ) ^ dε := by
    have := hεb n hnε; rwa [abs_of_nonneg (inv_nonneg.mpr hnpos.le)] at this
  have hε_bound : (ε n)⁻¹ ≤ Cε * (n + 2 : ℝ) ^ dε :=
    hε1.trans (mul_le_mul_of_nonneg_left (by gcongr; linarith) hCε.le)
  have hX_le :
      4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 / ε n + 1 ≤ C * (n + 2 : ℝ) ^ D := by
    have hpowD : (n + 2 : ℝ) ^ D =
        (n + 2 : ℝ) * (n + 2 : ℝ) ^ dq * (n + 2 : ℝ) ^ dw * (n + 2 : ℝ) ^ dε := by
      dsimp [D]; simp only [pow_add, pow_one]
    have h1D : (1 : ℝ) ≤ (n + 2 : ℝ) ^ D := one_le_pow₀ hn2_ge1
    rw [div_eq_mul_inv]
    calc 4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 * (ε n)⁻¹ + 1
        ≤ 4 * (n + 2 : ℝ) * (max Cq 1 * (n + 2 : ℝ) ^ dq) *
            (max Cw 1 * (n + 2 : ℝ) ^ dw) * (Cε * (n + 2 : ℝ) ^ dε) + 1 := by gcongr; linarith
      _ = 4 * max Cq 1 * max Cw 1 * Cε * (n + 2 : ℝ) ^ D + 1 := by rw [hpowD]; ring
      _ ≤ 4 * max Cq 1 * max Cw 1 * Cε * (n + 2 : ℝ) ^ D + 1 * (n + 2 : ℝ) ^ D := by linarith
      _ = C * (n + 2 : ℝ) ^ D := by dsimp [C]; ring
  set y : ℝ := Real.logb 2 (n + 2 : ℝ)
  have hy_ge1 : 1 ≤ y := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_le
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith))
  have hlogn_le : Real.logb 2 (n : ℝ) ≤ y :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have h1X : (1 : ℝ) ≤ 4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 / ε n + 1 := by
    have hnn : 0 ≤ 4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 / ε n := by positivity
    linarith
  have hlogX_nn : 0 ≤ Real.logb 2 (4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 / ε n + 1) :=
    Real.logb_nonneg (by norm_num) h1X
  have hlogX_le :
      Real.logb 2 (4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 / ε n + 1) ≤
        Real.logb 2 C + (D : ℝ) * y := by
    calc Real.logb 2 (4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 / ε n + 1)
        ≤ Real.logb 2 (C * (n + 2 : ℝ) ^ D) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) hX_le
      _ = Real.logb 2 C + Real.logb 2 ((n + 2 : ℝ) ^ D) :=
          Real.logb_mul (by linarith) (by positivity)
      _ = Real.logb 2 C + (D : ℝ) * y := by rw [Real.logb_pow]
  have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn_ge1
  have hstep1 : 601 * (Real.logb 2 (n : ℝ) + 1) *
        (Real.logb 2 (4 * (n : ℝ) * max (q n : ℝ) 1 * max (w n : ℝ) 1 / ε n + 1) + 2) ≤
      601 * (y + 1) * (Real.logb 2 C + (D : ℝ) * y + 2) := by gcongr
  have hstep2 : 601 * (y + 1) * (Real.logb 2 C + (D : ℝ) * y + 2) ≤ A * y ^ 2 + B := by
    dsimp [A, B]; have hy_sq : y ≤ y ^ 2 := by nlinarith [hy_ge1]
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D; nlinarith [hy_ge1, hy_sq, hlogC_nn, hD_nn]
  exact hseed.trans (hstep1.trans hstep2)

/-- Explicit computable hitting set formed by taking the image of the INW generator `inwGen` over
all seeds in `inwSeed m₀ t (Nat.clog 2 (max n 1))`. -/
@[expose] def inwHittingSet (m₀ t n : ℕ) {Alph : Type*} [DecidableEq Alph]
    (proj : ZMod (2 ^ m₀) × ZMod (2 ^ m₀) → Alph) : Finset (Fin n → Alph) :=
  Finset.univ.image (inwGen m₀ t n proj)

/-- **INW hitting-set soundness**: for any `0 < ε < δ` and `[NeZero q]`, `inwHittingSet` with
parameters `inwBaseParam n q ε` and `inwStepParam n w ε` is a `δ`-hitting set for length-`n`,
width-`w` Boolean ROBPs over `Fin q`. -/
theorem isROBPHittingSet_inwHittingSet {n w q : ℕ} [NeZero q] {ε δ : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) :
    IsROBPHittingSet
      (inwHittingSet (inwBaseParam n q ε) (inwStepParam n w ε) n
        (torusModProj (inwBaseParam n q ε) q)) w δ :=
  ((inwGen_fools_fin (n := n) (w := w) (q := q) hε).to_isROBPHittingSet hεδ).left

/-- **INW hitting-set cardinality bound**: `inwHittingSet m₀ t n proj` has cardinality at most
`2 ^ inwSeedBits m₀ t (Nat.clog 2 (max n 1))`. -/
theorem card_inwHittingSet_le (m₀ t n : ℕ) {Alph : Type*} [DecidableEq Alph]
    (proj : ZMod (2 ^ m₀) × ZMod (2 ^ m₀) → Alph) :
    (inwHittingSet m₀ t n proj).card ≤ 2 ^ inwSeedBits m₀ t (Nat.clog 2 (max n 1)) := by
  calc (inwHittingSet m₀ t n proj).card
      ≤ (Finset.univ : Finset (inwSeed m₀ t (Nat.clog 2 (max n 1)))).card := Finset.card_image_le
    _ = Fintype.card (inwSeed m₀ t (Nat.clog 2 (max n 1))) := Finset.card_univ
    _ = 2 ^ inwSeedBits m₀ t (Nat.clog 2 (max n 1)) := card_inwSeed m₀ t _

end FoolingAndSeedBounds

section Witnesses

/-! ### 5. Non-Vacuity Witnesses -/

private example :
    IsBipartiteSpectralExpanderOp (ggTransitionMatrix 2 1) (199 / 200 : ℝ) := by
  simpa using isBipartiteSpectralExpanderOp_ggTransitionMatrix 2 1

private example :
    ROBP.Fools
      (inwGen 1 (inwStepParam 3 2 (1 / 4 : ℝ)) 3
        (fun p ↦ decide ((torusModProj 1 2 p).val = 1)))
      (1 / 4 : ℝ) ((parityROBP 3).reindex) := by
  refine inwGen_fools_bool (n := 3) (w := 2) (m₀ := 1) le_rfl (by norm_num)
    ((parityROBP 3).reindex) ?_
  simpa [ROBP.reindex_width] using parityROBP_width_le 3

private example :
    IsROBPHittingSet
      (inwHittingSet (inwBaseParam 3 3 (1 / 4 : ℝ)) (inwStepParam 3 2 (1 / 4 : ℝ)) 3
        (torusModProj (inwBaseParam 3 3 (1 / 4 : ℝ)) 3))
      2 (1 / 2 : ℝ) :=
  isROBPHittingSet_inwHittingSet (n := 3) (w := 2) (q := 3) (by norm_num) (by norm_num)

end Witnesses

end PaperLib.Computability
