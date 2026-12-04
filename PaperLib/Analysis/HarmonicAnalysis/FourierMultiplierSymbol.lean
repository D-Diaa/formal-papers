/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm

/-!
# Hörmander Fourier Multiplier Symbol Classes and Seminorms

This module develops the textbook Hörmander Fourier multiplier symbol class $S^m(E; V)$ on an
arbitrary real normed space $E$ with values in a real normed space $V$, its arbitrary-order
seminorms $\|\cdot\|_{S^m, N}$, and its one-dimensional specialization via `iteratedDeriv`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol`: the symbol class $S^m(E; V)$ of smooth
  functions $a \colon E \to V$ satisfying $(1 + \|\xi\|^2)^{(k - m)/2} \|D^k a(\xi)\| \le C_k$
  for every $k \in \mathbb{N}$.
* `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm`: the order-$N$ symbol seminorm
  $\max_{0 \le k \le N} \sup_{\xi \in E} (1 + \|\xi\|^2)^{(k - m)/2} \|D^k a(\xi)\|$.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbol_def`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.mono`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.zero`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.add`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.neg`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.sub`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.smul`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.const_of_nonneg`,
  `PaperLib.Analysis.HarmonicAnalysis.HormanderSymbol.mul`: order monotonicity, vector-space
  closure, nonnegative-order constants, and algebra multiplication in $S^m$.
* `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_def`,
  `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_nonneg`,
  `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_zero`,
  `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_mono_deg`,
  `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_mono_order`,
  `PaperLib.Analysis.HarmonicAnalysis.le_hormanderSymbolSeminorm`,
  `PaperLib.Analysis.HarmonicAnalysis.norm_iteratedFDeriv_le_rpow_mul_hormanderSymbolSeminorm`,
  `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_add_le`,
  `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_smul`: nonnegativity, monotonicity,
  pointwise derivative bounds, triangle inequality, and homogeneity for symbol seminorms.
* `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbol_iff_iteratedDeriv`,
  `PaperLib.Analysis.HarmonicAnalysis.hormanderSymbolSeminorm_eq_iteratedDeriv`,
  `PaperLib.Analysis.HarmonicAnalysis.le_hormanderSymbolSeminorm_iteratedDeriv`,
  `PaperLib.Analysis.HarmonicAnalysis.norm_iteratedDeriv_le_rpow_mul_hormanderSymbolSeminorm`:
  one-dimensional `iteratedDeriv` characterization and derivative estimates.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer Berlin
  Heidelberg, 2007, DOI: 10.1007/978-3-540-49938-1.
* M. E. Taylor, *Partial Differential Equations I*, Springer New York, 2010,
  DOI: 10.1007/978-1-4419-7055-8.
* H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, DOI: 10.1007/978-3-642-16830-7.
-/

public section

namespace PaperLib.Analysis.HarmonicAnalysis

/-! ### Hörmander Symbol Class `S^m(E; V)` -/

section SymbolClass

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function `a : E → V` belongs to the Hörmander Fourier multiplier symbol class
`S^m(E; V)` if `a` is `C^∞` on `E` and for every derivative order `k : ℕ`, the weighted
Fréchet derivative `(1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖` is uniformly
bounded over `ξ : E`. -/
@[expose]
def HormanderSymbol (m : ℝ) (a : E → V) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) a ∧
    ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : E,
      (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤ C

/-- Definitional unfolding of `HormanderSymbol`. -/
theorem hormanderSymbol_def (m : ℝ) (a : E → V) :
    HormanderSymbol m a ↔
      ContDiff ℝ (⊤ : ℕ∞) a ∧
        ∀ k : ℕ, ∃ C : ℝ, ∀ ξ : E,
          (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤ C :=
  Iff.rfl

omit [NormedSpace ℝ E] in
private lemma one_le_one_add_norm_sq (ξ : E) : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by
  linarith [sq_nonneg ‖ξ‖]

omit [NormedSpace ℝ E] in
private lemma one_add_norm_sq_pos (ξ : E) : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 :=
  zero_lt_one.trans_le (one_le_one_add_norm_sq ξ)

omit [NormedSpace ℝ E] in
private lemma symbolWeight_le_of_le {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (k : ℕ) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m₂) / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m₁) / 2) :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_sq ξ) (by linarith)

/-- Order monotonicity of the Hörmander symbol class: `S^{m₁}(E; V) ⊆ S^{m₂}(E; V)` for
`m₁ ≤ m₂`. -/
theorem HormanderSymbol.mono {m₁ m₂ : ℝ} {a : E → V} (hm : m₁ ≤ m₂)
    (ha : HormanderSymbol m₁ a) : HormanderSymbol m₂ a := by
  refine ⟨ha.1, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := ha.2 k
  refine ⟨C, fun ξ ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (symbolWeight_le_of_le hm k ξ) (norm_nonneg _)).trans (hC ξ)

/-- The zero map `0 : E → V` is a Hörmander symbol of every order `m : ℝ`. -/
theorem HormanderSymbol.zero (m : ℝ) : HormanderSymbol m (0 : E → V) := by
  refine ⟨contDiff_const, fun k ↦ ⟨0, fun ξ ↦ ?_⟩⟩
  change (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k (fun _ : E ↦ (0 : V)) ξ‖ ≤ 0
  simp

/-- Sum of two Hörmander symbols of order `m` is a Hörmander symbol of order `m`. -/
theorem HormanderSymbol.add {m : ℝ} {a b : E → V}
    (ha : HormanderSymbol m a) (hb : HormanderSymbol m b) : HormanderSymbol m (a + b) := by
  refine ⟨ha.1.add hb.1, fun k ↦ ?_⟩
  obtain ⟨Ca, hCa⟩ := ha.2 k
  obtain ⟨Cb, hCb⟩ := hb.2 k
  refine ⟨Ca + Cb, fun ξ ↦ ?_⟩
  have hadd : iteratedFDeriv ℝ k (a + b) ξ =
      iteratedFDeriv ℝ k a ξ + iteratedFDeriv ℝ k b ξ :=
    iteratedFDeriv_add_apply
      ((ha.1.contDiffAt (x := ξ)).of_le (mod_cast le_top))
      ((hb.1.contDiffAt (x := ξ)).of_le (mod_cast le_top))
  have hnorm : ‖iteratedFDeriv ℝ k (a + b) ξ‖ ≤
      ‖iteratedFDeriv ℝ k a ξ‖ + ‖iteratedFDeriv ℝ k b ξ‖ := by
    rw [hadd]
    exact norm_add_le _ _
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) :=
    Real.rpow_nonneg (one_add_norm_sq_pos ξ).le _
  calc (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k (a + b) ξ‖
      ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) *
          (‖iteratedFDeriv ℝ k a ξ‖ + ‖iteratedFDeriv ℝ k b ξ‖) :=
        mul_le_mul_of_nonneg_left hnorm hw
    _ = (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ +
          (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k b ξ‖ := by ring
    _ ≤ Ca + Cb := add_le_add (hCa ξ) (hCb ξ)

/-- Negation preserves the Hörmander symbol class `S^m(E; V)`. -/
theorem HormanderSymbol.neg {m : ℝ} {a : E → V} (ha : HormanderSymbol m a) :
    HormanderSymbol m (-a) := by
  refine ⟨ha.1.neg, fun k ↦ ?_⟩
  obtain ⟨C, hC⟩ := ha.2 k
  refine ⟨C, fun ξ ↦ ?_⟩
  have hneg : ‖iteratedFDeriv ℝ k (-a) ξ‖ = ‖iteratedFDeriv ℝ k a ξ‖ := by
    rw [iteratedFDeriv_neg_apply, norm_neg]
  rw [hneg]
  exact hC ξ

/-- Difference of two Hörmander symbols of order `m` is a Hörmander symbol of order `m`. -/
theorem HormanderSymbol.sub {m : ℝ} {a b : E → V}
    (ha : HormanderSymbol m a) (hb : HormanderSymbol m b) : HormanderSymbol m (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Scalar multiplication by `c : 𝕜` preserves `HormanderSymbol m` whenever the `𝕜`-action on `V`
is continuous and commutes with real scalar multiplication (in particular for `𝕜 = ℝ` or `𝕜 = ℂ`).
-/
theorem HormanderSymbol.smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
    {m : ℝ} (c : 𝕜) {a : E → V} (ha : HormanderSymbol m a) : HormanderSymbol m (c • a) := by
  let L : V →L[ℝ] V :=
    { toLinearMap :=
        { toFun := fun v ↦ c • v
          map_add' := fun u v ↦ smul_add c u v
          map_smul' := fun r v ↦ (smul_comm r c v).symm }
      cont := continuous_const_smul c }
  have hL_eq : c • a = L ∘ a := rfl
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hL_eq]
    exact L.contDiff.comp ha.1
  · obtain ⟨C, hC⟩ := ha.2 k
    refine ⟨‖c‖ * C, fun ξ ↦ ?_⟩
    have hsmul : iteratedFDeriv ℝ k (c • a) ξ = c • iteratedFDeriv ℝ k a ξ :=
      iteratedFDeriv_const_smul_apply ((ha.1.contDiffAt (x := ξ)).of_le (mod_cast le_top))
    rw [hsmul, norm_smul]
    calc (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * (‖c‖ * ‖iteratedFDeriv ℝ k a ξ‖)
        = ‖c‖ * ((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) := by ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC ξ) (norm_nonneg c)

/-- Every constant map `ξ ↦ c` belongs to `S^m(E; V)` whenever `0 ≤ m`. -/
theorem HormanderSymbol.const_of_nonneg {m : ℝ} (hm : 0 ≤ m) (c : V) :
    HormanderSymbol m (fun _ : E ↦ c) := by
  refine ⟨contDiff_const, fun k ↦ ?_⟩
  cases k with
  | zero =>
    refine ⟨‖c‖, fun ξ ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hpow : (1 + ‖ξ‖ ^ 2) ^ ((((0 : ℕ) : ℝ) - m) / 2) ≤ 1 := by
      have hexp : (((0 : ℕ) : ℝ) - m) / 2 ≤ 0 := by rw [Nat.cast_zero, zero_sub]; linarith
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_sq ξ) hexp
    calc (1 + ‖ξ‖ ^ 2) ^ ((((0 : ℕ) : ℝ) - m) / 2) * ‖c‖
        ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg c)
      _ = ‖c‖ := one_mul _
  | succ k =>
    refine ⟨0, fun ξ ↦ ?_⟩
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp

end SymbolClass

section SymbolAlgebra

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- Pointwise multiplication of Hörmander symbols in a normed `ℝ`-algebra adds orders:
if `a ∈ S^{m₁}(E; A)` and `b ∈ S^{m₂}(E; A)`, then `a * b ∈ S^{m₁ + m₂}(E; A)`. -/
theorem HormanderSymbol.mul {m₁ m₂ : ℝ} {a b : E → A}
    (ha : HormanderSymbol m₁ a) (hb : HormanderSymbol m₂ b) :
    HormanderSymbol (m₁ + m₂) (a * b) := by
  refine ⟨ha.1.mul hb.1, fun k ↦ ?_⟩
  choose Ca hCa using ha.2
  choose Cb hCb using hb.2
  let Ca' : ℕ → ℝ := fun j ↦ max (Ca j) 0
  let Cb' : ℕ → ℝ := fun j ↦ max (Cb j) 0
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Ca' j * Cb' (k - j), fun ξ ↦ ?_⟩
  have hmul_le := norm_iteratedFDeriv_mul_le ha.1 hb.1 ξ (n := k) (mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
  have hw_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - (m₁ + m₂)) / 2) :=
    Real.rpow_nonneg (one_add_norm_sq_pos ξ).le _
  have h1 : (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - (m₁ + m₂)) / 2) * ‖iteratedFDeriv ℝ k (a * b) ξ‖ ≤
      (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - (m₁ + m₂)) / 2) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a ξ‖ * ‖iteratedFDeriv ℝ (k - j) b ξ‖ :=
    mul_le_mul_of_nonneg_left hmul_le hw_nn
  rw [Finset.mul_sum] at h1
  refine h1.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : ((k : ℝ) - (m₁ + m₂)) / 2 =
      ((j : ℝ) - m₁) / 2 + (((k - j : ℕ) : ℝ) - m₂) / 2 := by
    rw [Nat.cast_sub hj_le]
    ring
  have hsplit : (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - (m₁ + m₂)) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ (((j : ℝ) - m₁) / 2) *
        (1 + ‖ξ‖ ^ 2) ^ ((((k - j : ℕ) : ℝ) - m₂) / 2) := by
    rw [hexp, Real.rpow_add (one_add_norm_sq_pos ξ)]
  have ha_le : (1 + ‖ξ‖ ^ 2) ^ (((j : ℝ) - m₁) / 2) * ‖iteratedFDeriv ℝ j a ξ‖ ≤ Ca' j :=
    (hCa j ξ).trans (le_max_left _ _)
  have hb_le : (1 + ‖ξ‖ ^ 2) ^ ((((k - j : ℕ) : ℝ) - m₂) / 2) *
      ‖iteratedFDeriv ℝ (k - j) b ξ‖ ≤ Cb' (k - j) :=
    (hCb (k - j) ξ).trans (le_max_left _ _)
  have hb_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((((k - j : ℕ) : ℝ) - m₂) / 2) *
      ‖iteratedFDeriv ℝ (k - j) b ξ‖ :=
    mul_nonneg (Real.rpow_nonneg (one_add_norm_sq_pos ξ).le _) (norm_nonneg _)
  calc (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - (m₁ + m₂)) / 2) *
        ((k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a ξ‖ * ‖iteratedFDeriv ℝ (k - j) b ξ‖)
      = (k.choose j : ℝ) *
          ((1 + ‖ξ‖ ^ 2) ^ (((j : ℝ) - m₁) / 2) * ‖iteratedFDeriv ℝ j a ξ‖) *
          ((1 + ‖ξ‖ ^ 2) ^ ((((k - j : ℕ) : ℝ) - m₂) / 2) *
            ‖iteratedFDeriv ℝ (k - j) b ξ‖) := by
        rw [hsplit]
        ring
    _ ≤ (k.choose j : ℝ) * Ca' j * Cb' (k - j) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ha_le (Nat.cast_nonneg _)) hb_le hb_nn ?_
        exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

end SymbolAlgebra

/-! ### Order-`N` Hörmander Symbol Seminorms -/

section SymbolSeminorm

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Order-`N` Hörmander symbol seminorm on `S^m(E; V)`, taking the finite supremum over derivative
orders `0 ≤ k ≤ N` of the `sSup` over `ξ : E` of
`(1 + ‖ξ‖ ^ 2) ^ ((k - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖`. -/
@[expose]
noncomputable def hormanderSymbolSeminorm (m : ℝ) (N : ℕ) (a : E → V) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun k ↦
    sSup (Set.range fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖)

/-- Definitional unfolding of `hormanderSymbolSeminorm`. -/
theorem hormanderSymbolSeminorm_def (m : ℝ) (N : ℕ) (a : E → V) :
    hormanderSymbolSeminorm m N a =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun k ↦
        sSup (Set.range fun ξ : E ↦
          (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) :=
  rfl

private lemma bddAbove_symbolTerm {m : ℝ} {a : E → V} (ha : HormanderSymbol m a) (k : ℕ) :
    BddAbove (Set.range fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) := by
  obtain ⟨C, hC⟩ := ha.2 k
  refine ⟨C, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact hC ξ

/-- Nonnegativity of `hormanderSymbolSeminorm m N a` for any function `a : E → V`. -/
theorem hormanderSymbolSeminorm_nonneg (m : ℝ) (N : ℕ) (a : E → V) :
    0 ≤ hormanderSymbolSeminorm m N a := by
  have h0 : 0 ≤ sSup (Set.range fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ ((((0 : ℕ) : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ 0 a ξ‖) := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨ξ, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (one_add_norm_sq_pos ξ).le _) (norm_nonneg _)
  exact h0.trans (Finset.le_sup' (fun k : ℕ ↦ sSup (Set.range fun ξ : E ↦
    (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖))
    (Finset.mem_range.2 (Nat.succ_pos N)))

/-- The symbol seminorm of the zero map vanishes. -/
@[simp]
theorem hormanderSymbolSeminorm_zero (m : ℝ) (N : ℕ) :
    hormanderSymbolSeminorm m N (0 : E → V) = 0 := by
  unfold hormanderSymbolSeminorm
  have hterm : ∀ k : ℕ, (sSup (Set.range fun ξ : E ↦
      (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k (0 : E → V) ξ‖)) = 0 := by
    intro k
    have hrange : (Set.range fun ξ : E ↦
        (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) *
          ‖iteratedFDeriv ℝ k (0 : E → V) ξ‖) = {0} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ξ, rfl⟩
        change (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) *
          ‖iteratedFDeriv ℝ k (fun _ : E ↦ (0 : V)) ξ‖ = 0
        simp
      · rintro rfl
        refine ⟨0, ?_⟩
        change (1 + ‖(0 : E)‖ ^ 2) ^ (((k : ℝ) - m) / 2) *
          ‖iteratedFDeriv ℝ k (fun _ : E ↦ (0 : V)) 0‖ = 0
        simp
    rw [hrange, csSup_singleton]
  simp_rw [hterm]
  exact Finset.sup'_const _ _

/-- Monotonicity of `hormanderSymbolSeminorm` in the derivative degree `N`. -/
@[gcongr]
theorem hormanderSymbolSeminorm_mono_deg {m : ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (a : E → V) :
    hormanderSymbolSeminorm m N₁ a ≤ hormanderSymbolSeminorm m N₂ a := by
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hk₂ : k ∈ Finset.range (N₂ + 1) :=
    Finset.range_mono (Nat.add_le_add_right hN 1) hk
  exact Finset.le_sup' (fun j : ℕ ↦ sSup (Set.range fun ξ : E ↦
    (1 + ‖ξ‖ ^ 2) ^ (((j : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ j a ξ‖)) hk₂

/-- Pointwise weighted derivative bound by `hormanderSymbolSeminorm` for `k ≤ N`. -/
theorem le_hormanderSymbolSeminorm {m : ℝ} {N k : ℕ} {a : E → V}
    (ha : HormanderSymbol m a) (hk : k ≤ N) (ξ : E) :
    (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤
      hormanderSymbolSeminorm m N a := by
  have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  have hsup : (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ ≤
      sSup (Set.range fun η : E ↦
        (1 + ‖η‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a η‖) :=
    le_csSup (bddAbove_symbolTerm ha k) ⟨ξ, rfl⟩
  exact hsup.trans (Finset.le_sup' (fun j : ℕ ↦ sSup (Set.range fun η : E ↦
    (1 + ‖η‖ ^ 2) ^ (((j : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ j a η‖)) hk_mem)

/-- Pointwise derivative decay bound `‖iteratedFDeriv ℝ k a ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) *
hormanderSymbolSeminorm m N a` for `a ∈ S^m(E; V)` and `k ≤ N`. -/
theorem norm_iteratedFDeriv_le_rpow_mul_hormanderSymbolSeminorm {m : ℝ} {N k : ℕ} {a : E → V}
    (ha : HormanderSymbol m a) (hk : k ≤ N) (ξ : E) :
    ‖iteratedFDeriv ℝ k a ξ‖ ≤
      (1 + ‖ξ‖ ^ 2) ^ ((m - (k : ℝ)) / 2) * hormanderSymbolSeminorm m N a := by
  have hw_pos : 0 < 1 + ‖ξ‖ ^ 2 := one_add_norm_sq_pos ξ
  have hw_inv_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ ((m - (k : ℝ)) / 2) :=
    Real.rpow_nonneg hw_pos.le _
  have hle := mul_le_mul_of_nonneg_left (le_hormanderSymbolSeminorm ha hk ξ) hw_inv_nn
  have hcancel : (1 + ‖ξ‖ ^ 2) ^ ((m - (k : ℝ)) / 2) *
      ((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) =
      ‖iteratedFDeriv ℝ k a ξ‖ := by
    rw [← mul_assoc, ← Real.rpow_add hw_pos,
      show (m - (k : ℝ)) / 2 + ((k : ℝ) - m) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rwa [hcancel] at hle

/-- Order antitonicity of `hormanderSymbolSeminorm`: for `m₁ ≤ m₂` and `a ∈ S^{m₁}(E; V)`,
`hormanderSymbolSeminorm m₂ N a ≤ hormanderSymbolSeminorm m₁ N a`. -/
theorem hormanderSymbolSeminorm_mono_order {m₁ m₂ : ℝ} {N : ℕ} {a : E → V}
    (hm : m₁ ≤ m₂) (ha : HormanderSymbol m₁ a) :
    hormanderSymbolSeminorm m₂ N a ≤ hormanderSymbolSeminorm m₁ N a := by
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨ξ, rfl⟩
  dsimp only
  have h1 := mul_le_mul_of_nonneg_right (symbolWeight_le_of_le hm k ξ)
    (norm_nonneg (iteratedFDeriv ℝ k a ξ))
  exact h1.trans (le_hormanderSymbolSeminorm ha hkN ξ)

/-- Triangle inequality for `hormanderSymbolSeminorm m N` on `S^m(E; V)`. -/
theorem hormanderSymbolSeminorm_add_le {m : ℝ} (N : ℕ) {a b : E → V}
    (ha : HormanderSymbol m a) (hb : HormanderSymbol m b) :
    hormanderSymbolSeminorm m N (a + b) ≤
      hormanderSymbolSeminorm m N a + hormanderSymbolSeminorm m N b := by
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨ξ, rfl⟩
  dsimp only
  have hadd : iteratedFDeriv ℝ k (a + b) ξ =
      iteratedFDeriv ℝ k a ξ + iteratedFDeriv ℝ k b ξ :=
    iteratedFDeriv_add_apply
      ((ha.1.contDiffAt (x := ξ)).of_le (mod_cast le_top))
      ((hb.1.contDiffAt (x := ξ)).of_le (mod_cast le_top))
  have hnorm : ‖iteratedFDeriv ℝ k (a + b) ξ‖ ≤
      ‖iteratedFDeriv ℝ k a ξ‖ + ‖iteratedFDeriv ℝ k b ξ‖ := by
    rw [hadd]
    exact norm_add_le _ _
  have hw_nn : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) :=
    Real.rpow_nonneg (one_add_norm_sq_pos ξ).le _
  calc (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k (a + b) ξ‖
      ≤ (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) *
          (‖iteratedFDeriv ℝ k a ξ‖ + ‖iteratedFDeriv ℝ k b ξ‖) :=
        mul_le_mul_of_nonneg_left hnorm hw_nn
    _ = (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ +
          (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k b ξ‖ := by ring
    _ ≤ hormanderSymbolSeminorm m N a + hormanderSymbolSeminorm m N b :=
        add_le_add (le_hormanderSymbolSeminorm ha hkN ξ) (le_hormanderSymbolSeminorm hb hkN ξ)

/-- Absolute homogeneity of `hormanderSymbolSeminorm m N` under scalar multiplication on
`S^m(E; V)`. -/
theorem hormanderSymbolSeminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
    [SMulCommClass ℝ 𝕜 V] {m : ℝ} (N : ℕ) (c : 𝕜) {a : E → V} (ha : HormanderSymbol m a) :
    hormanderSymbolSeminorm m N (fun ξ ↦ c • a ξ) = ‖c‖ * hormanderSymbolSeminorm m N a := by
  have hsmul_term : ∀ (k : ℕ) (ξ : E),
      (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) *
        ‖iteratedFDeriv ℝ k (fun y ↦ c • a y) ξ‖ =
      ‖c‖ * ((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖) := by
    intro k ξ
    have hder : iteratedFDeriv ℝ k (fun y ↦ c • a y) ξ = c • iteratedFDeriv ℝ k a ξ :=
      iteratedFDeriv_const_smul_apply ((ha.1.contDiffAt (x := ξ)).of_le (mod_cast le_top))
    rw [hder, norm_smul]
    ring
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ξ, rfl⟩
    dsimp only
    rw [hsmul_term k ξ]
    exact mul_le_mul_of_nonneg_left (le_hormanderSymbolSeminorm ha hkN ξ) (norm_nonneg c)
  · by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]
      exact hormanderSymbolSeminorm_nonneg m N _
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hca : HormanderSymbol m (fun y ↦ c • a y) := ha.smul c
      have hinv : hormanderSymbolSeminorm m N a ≤
          ‖c‖⁻¹ * hormanderSymbolSeminorm m N (fun ξ ↦ c • a ξ) := by
        refine Finset.sup'_le _ _ fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨ξ, rfl⟩
        dsimp only
        have hEq : (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ k a ξ‖ =
            ‖c‖⁻¹ * ((1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) - m) / 2) *
              ‖iteratedFDeriv ℝ k (fun y ↦ c • a y) ξ‖) := by
          rw [hsmul_term k ξ, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (le_hormanderSymbolSeminorm hca hkN ξ)
          (inv_nonneg.mpr hc_pos.le)
      calc ‖c‖ * hormanderSymbolSeminorm m N a
          ≤ ‖c‖ * (‖c‖⁻¹ * hormanderSymbolSeminorm m N (fun ξ ↦ c • a ξ)) :=
            mul_le_mul_of_nonneg_left hinv hc_pos.le
        _ = hormanderSymbolSeminorm m N (fun ξ ↦ c • a ξ) := by
            rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]

end SymbolSeminorm

/-! ### One-Dimensional `iteratedDeriv` Characterization -/

section OneDim

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma one_dim_term_eq (m : ℝ) (β : ℕ) (a : ℝ → V) (ξ : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ (((β : ℝ) - m) / 2) * ‖iteratedFDeriv ℝ β a ξ‖ =
      (1 + ξ ^ 2) ^ (((β : ℝ) - m) / 2) * ‖iteratedDeriv β a ξ‖ := by
  rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- One-dimensional characterization of `HormanderSymbol` in terms of `iteratedDeriv`. -/
theorem hormanderSymbol_iff_iteratedDeriv {m : ℝ} {a : ℝ → V} :
    HormanderSymbol m a ↔
      ContDiff ℝ (⊤ : ℕ∞) a ∧
        ∀ β : ℕ, ∃ C : ℝ, ∀ ξ : ℝ,
          (1 + ξ ^ 2) ^ (((β : ℝ) - m) / 2) * ‖iteratedDeriv β a ξ‖ ≤ C := by
  simp only [HormanderSymbol, one_dim_term_eq]

/-- Formula for `hormanderSymbolSeminorm` on `ℝ → V` in terms of `iteratedDeriv`. -/
theorem hormanderSymbolSeminorm_eq_iteratedDeriv (m : ℝ) (N : ℕ) (a : ℝ → V) :
    hormanderSymbolSeminorm m N a =
      (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun β ↦
        sSup (Set.range fun ξ : ℝ ↦
          (1 + ξ ^ 2) ^ (((β : ℝ) - m) / 2) * ‖iteratedDeriv β a ξ‖) := by
  unfold hormanderSymbolSeminorm
  simp_rw [one_dim_term_eq]

/-- One-dimensional weighted `iteratedDeriv` bound by `hormanderSymbolSeminorm` for `β ≤ N`. -/
theorem le_hormanderSymbolSeminorm_iteratedDeriv {m : ℝ} {N β : ℕ} {a : ℝ → V}
    (ha : HormanderSymbol m a) (hβ : β ≤ N) (ξ : ℝ) :
    (1 + ξ ^ 2) ^ (((β : ℝ) - m) / 2) * ‖iteratedDeriv β a ξ‖ ≤
      hormanderSymbolSeminorm m N a := by
  rw [← one_dim_term_eq]
  exact le_hormanderSymbolSeminorm ha hβ ξ

/-- One-dimensional derivative bound `‖iteratedDeriv β a ξ‖ ≤ (1 + ξ ^ 2) ^ ((m - β) / 2) *
hormanderSymbolSeminorm m N a` for `a ∈ S^m(ℝ; V)` and `β ≤ N`. -/
theorem norm_iteratedDeriv_le_rpow_mul_hormanderSymbolSeminorm {m : ℝ} {N β : ℕ} {a : ℝ → V}
    (ha : HormanderSymbol m a) (hβ : β ≤ N) (ξ : ℝ) :
    ‖iteratedDeriv β a ξ‖ ≤
      (1 + ξ ^ 2) ^ ((m - (β : ℝ)) / 2) * hormanderSymbolSeminorm m N a := by
  have h := norm_iteratedFDeriv_le_rpow_mul_hormanderSymbolSeminorm ha hβ ξ
  rwa [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h

end OneDim

example :
    HormanderSymbol (0 : ℝ) (fun _ : ℝ ↦ (1 : ℂ)) ∧
      hormanderSymbolSeminorm (0 : ℝ) 0 (fun _ : ℝ ↦ (1 : ℂ)) = 1 := by
  refine ⟨HormanderSymbol.const_of_nonneg le_rfl (1 : ℂ), ?_⟩
  rw [hormanderSymbolSeminorm_eq_iteratedDeriv]
  simp [Finset.range_one]

end PaperLib.Analysis.HarmonicAnalysis
