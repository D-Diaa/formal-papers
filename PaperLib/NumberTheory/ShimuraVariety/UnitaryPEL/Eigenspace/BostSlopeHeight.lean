/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.CurveSlopeAsymptotic.BostEvaluationSlope
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.AdelicSlopeBound
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.FramedLattice
public import PaperLib.AlgebraicGeometry.Arakelov.SymmetricTensorSlope.SymmetricPowerSlope

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Submodule.Primitive

/-!
# Arakelov–Bost Slope Inequalities, Symmetric/Tensor Subadditivity, and Iterated Degree Chains

Canonical textbook formalization of Jean-Benoît Bost's Arakelov slope method for metrized vector
bundles over number fields and Euclidean vector bundles over `Spec ℤ`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimal Arakelov Slope & Harder–Narasimhan Extremal Slopes (`MinimalArakelovSlope`)**:
   defines `minimalArakelovSlope d W` ($\widehat{\mu}_{\min}(\overline{W})$), proves boundedness
   below and attainment, establishes the slope sandwich $\widehat{\mu}_{\min} \le \widehat{\mu}
   \le \widehat{\mu}_{\max}$, characterizes slope-semistability by $\widehat{\mu}_{\min} =
   \widehat{\mu}_{\max}$, and identifies $\widehat{\mu}_{\min}(\top)$ with the final slope of the
   Harder–Narasimhan filtration.
2. **Bost's Slope Inequality & Vanishing Criterion (`BostMorphismSlope`)**:
   proves $\widehat{\mu}_{\max}(E) \le \widehat{\mu}_{\max}(F) + C$ for injective height-bounded
   morphisms, $\widehat{\mu}_{\min}(E) \le \widehat{\mu}_{\max}(F) + C$ for general nonzero
   evaluation maps, and Bost's vanishing criterion ($\widehat{\mu}_{\min}(E) > \widehat{\mu}_{\max}
   (F) + C \implies \varphi = 0$). Instantiates the height bound **constructively** for every
   injective and non-injective integral morphism `A : Matrix ι₂ ι₁ ℤ` between Euclidean vector
   bundles `FramedLattice` from the genuine Euclidean bundle operator norm via Loewner matrix
   determinant monotonicity (`Matrix.PosSemidef.det_le_det`) and Schur complements
   (`Matrix.det_fromBlocks₁₁`), plus number-field adelic frame-twist bounds on
   `AdelicHermitianLattice`.
3. **Tensor-Product & Symmetric-Power Slope Subadditivity (`TensorSymmetricSlope`)**:
   establishes Bost–Chen binary and iterated tensor-power slope subadditivity, exact rank-one
   additivity, subbundle `Sym^k E ↪ E^{⊗ k}` and quotient monomial-norm symmetric-power slope
   bounds with explicit defect `((k - 1) / 2) * log r + (1 / 2) * log(k!)`.
4. **Iterated Morphism Chains, Filtration Evaluation Bounds, & Witnesses (`IteratedChain`)**:
   proves iterated morphism-chain composition bounds, endomorphism power bounds, Bost's
   evaluation-filtration degree bound (Bost 1996, Prop. 4.3), and unconditional concrete
   non-vacuity, sharpness, and vanishing witnesses over `ℤ²` and `ℚ²`.

## References

* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. **82**
  (1996), no. 1, 21–70, DOI `10.1215/S0012-7094-96-08202-2`.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–221, DOI `10.1007/s10240-001-8191-3`.
* A. Chambert-Loir, *Théorèmes d'algébricité en géométrie diophantienne (d'après J.-B. Bost,
  Y. André, D. & G. Chudnovsky)*, Séminaire Bourbaki, Astérisque **282** (2002), Exp. 886,
  175–209.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Semin. Mat.
  Univ. Padova **119** (2008), 21–95, DOI `10.4171/RSMUP/119-2`.
* H. Chen, *Maximal slope of tensor product of Hermitian vector bundles*, J. Algebraic Geom. **19**
  (2010), 575–603, DOI `10.1090/S1056-3911-10-00531-9`.
-/

public section

noncomputable section

namespace PaperLib.BostSlopeHeight

open Finset Module Submodule Arakelov.SymmetricTensorSlope
open scoped BigOperators Matrix MatrixOrder

/-! ## Section 1: Minimal Arakelov Slope `μ_min` and Harder–Narasimhan Extremal Slopes -/

section MinimalArakelovSlope

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The *minimal Arakelov slope* `μ_min(W)` of a submodule `W`, defined as the infimum of relative
quotient slopes `quotientArakelovSlope d U W` over all proper submodules `U < W`. -/
def minimalArakelovSlope (d : Submodule K V → ℝ) (W : Submodule K V) : ℝ :=
  sInf ((fun U ↦ Submodule.quotientArakelovSlope d U W) '' {U : Submodule K V | U < W})

/-- Definitional unfolding of `minimalArakelovSlope`. -/
lemma minimalArakelovSlope_def (d : Submodule K V → ℝ) (W : Submodule K V) :
    minimalArakelovSlope d W =
      sInf ((fun U ↦ Submodule.quotientArakelovSlope d U W) '' {U : Submodule K V | U < W}) := by
  unfold minimalArakelovSlope; rfl

variable [FiniteDimensional K V]

private lemma finrank_pos_of_ne_bot {U : Submodule K V} (hU : U ≠ ⊥) :
    (0 : ℝ) < (Module.finrank K U : ℝ) := by
  exact_mod_cast Submodule.one_le_finrank_iff.mpr hU

private lemma finrank_sub_pos_of_lt {U W : Submodule K V} (hUW : U < W) :
    (0 : ℝ) < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) :=
  sub_pos.mpr (by exact_mod_cast Submodule.finrank_lt_finrank_of_lt hUW)

/-- The set of quotient slopes `quotientArakelovSlope d U W` (`U < W`) is bounded below for any
Arakelov degree functional `d`. -/
theorem bddBelow_image_quotientArakelovSlope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (W : Submodule K V) :
    BddBelow ((fun U ↦ Submodule.quotientArakelovSlope d U W) '' {U : Submodule K V | U < W}) := by
  by_cases hW : W = ⊥
  · subst hW
    have hemp : {U : Submodule K V | U < ⊥} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun U h ↦
      not_lt_bot (show U < ⊥ from h)
    rw [hemp, Set.image_empty]; exact bddBelow_empty
  · let M : ℝ := Submodule.maximalArakelovSlope d W
    refine ⟨d W - (Module.finrank K W : ℝ) * max M 0, ?_⟩
    rintro _ ⟨U, hUW, rfl⟩
    have hdiff_ge1 : (1 : ℝ) ≤ (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) := by
      have hlt : Module.finrank K U < Module.finrank K W := Submodule.finrank_lt_finrank_of_lt hUW
      have hnat : 1 ≤ Module.finrank K W - Module.finrank K U := by omega
      have hle : Module.finrank K U ≤ Module.finrank K W := hlt.le
      have hcast : ((Module.finrank K W - Module.finrank K U : ℕ) : ℝ) =
          (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) := Nat.cast_sub hle
      rw [← hcast]; exact_mod_cast hnat
    have hdU : d U ≤ (Module.finrank K U : ℝ) * max M 0 := by
      by_cases hU : U = ⊥
      · subst hU; simp [Submodule.IsArakelovDegree.map_bot (d := d)]
      · have hle := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d) hU hUW.le
        rw [Submodule.arakelovSlope_def, div_le_iff₀ (finrank_pos_of_ne_bot hU), mul_comm] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left M 0) (Nat.cast_nonneg _))
    have hdU_le : d U ≤ (Module.finrank K W : ℝ) * max M 0 :=
      hdU.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Submodule.finrank_lt_finrank_of_lt hUW).le) (le_max_right M 0))
    have hW_le : d W ≤ (Module.finrank K W : ℝ) * max M 0 := by
      have hle := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d) hW le_rfl
      rw [Submodule.arakelovSlope_def, div_le_iff₀ (finrank_pos_of_ne_bot hW), mul_comm] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left M 0) (Nat.cast_nonneg _))
    have hnum : d W - (Module.finrank K W : ℝ) * max M 0 ≤ d W - d U := by linarith
    dsimp only
    rw [Submodule.quotientArakelovSlope_def]
    refine le_trans ?_ (div_le_div_of_nonneg_right hnum (by linarith : (0 : ℝ) ≤ _))
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < _)]
    nlinarith

/-- **Attainment of Minimal Arakelov Slope**: for every nonzero submodule `W ≠ ⊥`, there exists a
proper submodule `U < W` attaining `quotientArakelovSlope d U W = minimalArakelovSlope d W`. -/
theorem exists_quotientArakelovSlope_eq_minimalArakelovSlope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {W : Submodule K V} (hW : W ≠ ⊥) :
    ∃ U : Submodule K V, U < W ∧ Submodule.quotientArakelovSlope d U W = minimalArakelovSlope d W :=
  by
  let μW : ℝ := Submodule.arakelovSlope d W
  let S : Set (Submodule K V) := {U | U < W ∧ Submodule.quotientArakelovSlope d U W ≤ μW}
  have hbot_mem : ⊥ ∈ S := ⟨bot_lt_iff_ne_bot.mpr hW, by simp [μW]⟩
  have hS_fin : S.Finite := by
    let c : ℝ := d W - (Module.finrank K W : ℝ) * max μW 0
    refine (Submodule.IsArakelovDegree.finite_ge (d := d) c).subset fun U ⟨hUW, hq⟩ ↦ ?_
    have hpos := finrank_sub_pos_of_lt hUW
    rw [Submodule.quotientArakelovSlope_def, div_le_iff₀ hpos] at hq
    have hrk : (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) ≤ (Module.finrank K W : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank K U)]
    have hmul : ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) * μW ≤
        (Module.finrank K W : ℝ) * max μW 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left μW 0) hpos.le).trans
        (mul_le_mul_of_nonneg_right hrk (le_max_right μW 0))
    change c ≤ d U; dsimp only [c]; linarith
  let S_fin : Finset (Submodule K V) := hS_fin.toFinset
  have hS_ne : S_fin.Nonempty := ⟨⊥, hS_fin.mem_toFinset.mpr hbot_mem⟩
  obtain ⟨U₀, hU₀_mem, hU₀_min⟩ :=
    Finset.exists_min_image S_fin (fun U ↦ Submodule.quotientArakelovSlope d U W) hS_ne
  obtain ⟨hU₀_lt, hU₀_le⟩ := hS_fin.mem_toFinset.mp hU₀_mem
  refine ⟨U₀, hU₀_lt, le_antisymm ?_ ?_⟩
  · rw [minimalArakelovSlope_def]
    refine le_csInf ⟨Submodule.quotientArakelovSlope d ⊥ W, ⊥, bot_lt_iff_ne_bot.mpr hW, rfl⟩ ?_
    rintro _ ⟨U, hUW, rfl⟩
    by_cases hle : Submodule.quotientArakelovSlope d U W ≤ μW
    · exact hU₀_min U (hS_fin.mem_toFinset.mpr ⟨hUW, hle⟩)
    · push Not at hle; exact hU₀_le.trans hle.le
  · rw [minimalArakelovSlope_def]
    exact csInf_le (bddBelow_image_quotientArakelovSlope W) ⟨U₀, hU₀_lt, rfl⟩

/-- Every proper submodule `U < W` satisfies
`minimalArakelovSlope d W ≤ quotientArakelovSlope d U W`. -/
theorem minimalArakelovSlope_le_quotientArakelovSlope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {U W : Submodule K V} (hUW : U < W) :
    minimalArakelovSlope d W ≤ Submodule.quotientArakelovSlope d U W :=
  csInf_le (bddBelow_image_quotientArakelovSlope W) ⟨U, hUW, rfl⟩

/-- **Arakelov Slope Sandwich**: for every nonzero submodule `W ≠ ⊥`,
`minimalArakelovSlope d W ≤ arakelovSlope d W ≤ maximalArakelovSlope d W`. -/
theorem minimalArakelovSlope_le_arakelovSlope_le_maximalArakelovSlope {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {W : Submodule K V} (hW : W ≠ ⊥) :
    minimalArakelovSlope d W ≤ Submodule.arakelovSlope d W ∧
      Submodule.arakelovSlope d W ≤ Submodule.maximalArakelovSlope d W :=
  ⟨by simpa using minimalArakelovSlope_le_quotientArakelovSlope (d := d)
        (bot_lt_iff_ne_bot.mpr hW),
   Submodule.arakelovSlope_le_maximalArakelovSlope hW le_rfl⟩

/-- **Semistability via `μ_min`**: for `W ≠ ⊥`, `IsSlopeSemistable d W` holds iff
`minimalArakelovSlope d W = arakelovSlope d W` iff
`minimalArakelovSlope d W = maximalArakelovSlope d W`. -/
theorem isSlopeSemistable_iff_minimalArakelovSlope_eq {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] {W : Submodule K V} (hW : W ≠ ⊥) :
    (Submodule.IsSlopeSemistable d W ↔ minimalArakelovSlope d W = Submodule.arakelovSlope d W) ∧
      (Submodule.IsSlopeSemistable d W ↔
        minimalArakelovSlope d W = Submodule.maximalArakelovSlope d W) := by
  have hsand := minimalArakelovSlope_le_arakelovSlope_le_maximalArakelovSlope (d := d) hW
  have h1 : Submodule.IsSlopeSemistable d W ↔
      minimalArakelovSlope d W = Submodule.arakelovSlope d W := by
    rw [Submodule.isSlopeSemistable_iff_le_quotientArakelovSlope]
    refine ⟨fun ⟨_, hq⟩ ↦ le_antisymm hsand.1 ?_, fun hEq ↦ ⟨hW, fun U _ hUW ↦ ?_⟩⟩
    · obtain ⟨U₀, hU₀_lt, hU₀_eq⟩ :=
        exists_quotientArakelovSlope_eq_minimalArakelovSlope (d := d) hW
      rw [← hU₀_eq]
      by_cases hU₀ : U₀ = ⊥
      · subst hU₀; simp
      · exact hq U₀ hU₀ hU₀_lt
    · rw [← hEq]; exact minimalArakelovSlope_le_quotientArakelovSlope hUW
  refine ⟨h1, ?_⟩
  rw [Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq hW]
  exact ⟨fun hmax ↦
      (h1.mp ((Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq hW).mpr hmax)).trans
        hmax.symm,
    fun hEq ↦ by linarith⟩

/-- **Final Harder–Narasimhan Slope Equals `minimalArakelovSlope d ⊤`**:
for any nontrivial finite-dimensional space `V`, letting
`F := Submodule.harderNarasimhanFiltration d` (with `0 < F.length`),
`minimalArakelovSlope d ⊤ = F.slope ⟨F.length - 1, ...⟩`. -/
theorem minimalArakelovSlope_top_eq_last_hn_slope [Nontrivial V] {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] :
    let F := Submodule.harderNarasimhanFiltration d
    minimalArakelovSlope d ⊤ = F.slope ⟨F.length - 1, Nat.sub_lt F.length_pos zero_lt_one⟩ := by
  intro F
  have hlen : 0 < F.length := F.length_pos
  let lastIdx : Fin F.length := ⟨F.length - 1, Nat.sub_lt hlen zero_lt_one⟩
  have hlast_succ : lastIdx.succ = Fin.last F.length := by
    ext; simp [lastIdx]; omega
  have hstep_lt : F.step lastIdx.castSucc < ⊤ := by
    rw [← F.step_last, ← hlast_succ]
    exact F.strictMono (Fin.castSucc_lt_succ (i := lastIdx))
  have hle : minimalArakelovSlope d ⊤ ≤ F.slope lastIdx := by
    rw [F.slope_def, hlast_succ, F.step_last]
    exact minimalArakelovSlope_le_quotientArakelovSlope hstep_lt
  refine le_antisymm hle ?_
  obtain ⟨U₀, hU₀_lt, hU₀_eq⟩ := exists_quotientArakelovSlope_eq_minimalArakelovSlope (d := d)
    (top_ne_bot : (⊤ : Submodule K V) ≠ ⊥)
  rw [← hU₀_eq, Submodule.quotientArakelovSlope_def, le_div_iff₀ (finrank_sub_pos_of_lt hU₀_lt)]
  have htop_sum : d ⊤ = ∑ i : Fin F.length,
      ((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) *
        F.slope i := by
    have hterm : ∀ i : Fin F.length,
        ((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) *
          F.slope i = d (F.step i.succ) - d (F.step i.castSucc) := fun i ↦ by
      have hpos_i := finrank_sub_pos_of_lt (F.strictMono (Fin.castSucc_lt_succ (i := i)))
      rw [F.slope_def, Submodule.quotientArakelovSlope_def, mul_div_cancel₀ _ hpos_i.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have htele : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
        ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
      intro m; induction m with
      | zero => intro g; simp
      | succ m ih =>
        intro g; rw [Fin.sum_univ_castSucc]
        simp_rw [Fin.succ_castSucc]
        rw [ih (fun j ↦ g j.castSucc)]; simp [Fin.succ_last, Fin.castSucc_zero]
    rw [htele F.length (fun j ↦ d (F.step j)), F.step_last, F.step_zero,
      Submodule.IsArakelovDegree.map_bot (d := d), sub_zero]
  have hU₀_le := F.le_sum_finrank_inf_mul_slope U₀
  have hmono_rank : ∀ i : Fin F.length,
      ((Module.finrank K (U₀ ⊓ F.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (U₀ ⊓ F.step i.castSucc : Submodule K V) : ℝ)) ≤
      ((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) := by
    intro i
    have hstep_i : F.step i.castSucc < F.step i.succ :=
      F.strictMono (Fin.castSucc_lt_succ (i := i))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F.step i.castSucc) (U₀ ⊓ F.step i.succ)
    have hinf_eq : F.step i.castSucc ⊓ (U₀ ⊓ F.step i.succ) = U₀ ⊓ F.step i.castSucc := by
      rw [inf_comm (F.step i.castSucc), inf_assoc, inf_eq_right.mpr hstep_i.le]
    have hsup_le : F.step i.castSucc ⊔ (U₀ ⊓ F.step i.succ) ≤ F.step i.succ :=
      sup_le hstep_i.le inf_le_right
    have hrk_sup : Module.finrank K (F.step i.castSucc ⊔ (U₀ ⊓ F.step i.succ) : Submodule K V) ≤
        Module.finrank K (F.step i.succ) := Submodule.finrank_mono hsup_le
    rw [hinf_eq] at hmod
    have hnat : Module.finrank K (F.step i.castSucc) +
        Module.finrank K (U₀ ⊓ F.step i.succ : Submodule K V) ≤
        Module.finrank K (F.step i.succ) +
        Module.finrank K (U₀ ⊓ F.step i.castSucc : Submodule K V) := by omega
    have hreal : (Module.finrank K (F.step i.castSucc) : ℝ) +
        (Module.finrank K (U₀ ⊓ F.step i.succ : Submodule K V) : ℝ) ≤
        (Module.finrank K (F.step i.succ) : ℝ) +
        (Module.finrank K (U₀ ⊓ F.step i.castSucc : Submodule K V) : ℝ) := by exact_mod_cast hnat
    linarith
  have hslope_ge : ∀ i : Fin F.length, F.slope lastIdx ≤ F.slope i := fun i ↦ by
    rcases eq_or_lt_of_le (show i ≤ lastIdx from Fin.le_def.mpr (by simp [lastIdx]; omega)) with
      rfl | hlt
    · exact le_rfl
    · have := (F.strictAnti_slope hlt).le
      simpa only [F.slope_def] using this
  have hsum_diff :
      ∑ i : Fin F.length,
        (((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) -
         ((Module.finrank K (U₀ ⊓ F.step i.succ : Submodule K V) : ℝ) -
          (Module.finrank K (U₀ ⊓ F.step i.castSucc : Submodule K V) : ℝ))) =
      (Module.finrank K (⊤ : Submodule K V) : ℝ) - (Module.finrank K U₀ : ℝ) := by
    have htele : ∀ (m : ℕ) (g : Fin (m + 1) → ℝ),
        ∑ i : Fin m, (g i.succ - g i.castSucc) = g (Fin.last m) - g 0 := by
      intro m; induction m with
      | zero => intro g; simp
      | succ m ih =>
        intro g; rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
        rw [ih (fun j ↦ g j.castSucc)]; simp [Fin.succ_last, Fin.castSucc_zero]
    rw [Finset.sum_sub_distrib, htele F.length (fun j ↦ (Module.finrank K (F.step j) : ℝ)),
      htele F.length (fun j ↦ (Module.finrank K (U₀ ⊓ F.step j : Submodule K V) : ℝ)),
      F.step_last, F.step_zero, inf_top_eq, inf_bot_eq]
    simp only [finrank_bot, Nat.cast_zero, sub_zero]
  have hbound : F.slope lastIdx *
      ((Module.finrank K (⊤ : Submodule K V) : ℝ) - (Module.finrank K U₀ : ℝ)) ≤
      ∑ i : Fin F.length,
        (((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) -
         ((Module.finrank K (U₀ ⊓ F.step i.succ : Submodule K V) : ℝ) -
          (Module.finrank K (U₀ ⊓ F.step i.castSucc : Submodule K V) : ℝ))) * F.slope i := by
    rw [← hsum_diff, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (F.slope lastIdx)]
    exact mul_le_mul_of_nonneg_left (hslope_ge i) (sub_nonneg.mpr (hmono_rank i))
  have hsplit : ∑ i : Fin F.length,
      (((Module.finrank K (F.step i.succ) : ℝ) - (Module.finrank K (F.step i.castSucc) : ℝ)) -
       ((Module.finrank K (U₀ ⊓ F.step i.succ : Submodule K V) : ℝ) -
        (Module.finrank K (U₀ ⊓ F.step i.castSucc : Submodule K V) : ℝ))) * F.slope i =
      d ⊤ - ∑ i : Fin F.length,
        ((Module.finrank K (U₀ ⊓ F.step i.succ : Submodule K V) : ℝ) -
         (Module.finrank K (U₀ ⊓ F.step i.castSucc : Submodule K V) : ℝ)) * F.slope i := by
    rw [htop_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
  rw [hsplit] at hbound; linarith

/-- **Line-Bundle Twist Law for `minimalArakelovSlope`**: twisting `d` by `rankShiftDegree d c`
shifts `minimalArakelovSlope d W` by `+ c`. -/
theorem minimalArakelovSlope_rankShiftDegree {d : Submodule K V → ℝ}
    [Submodule.IsArakelovDegree d] (c : ℝ) {W : Submodule K V} (hW : W ≠ ⊥) :
    minimalArakelovSlope (Submodule.rankShiftDegree d c) W = minimalArakelovSlope d W + c := by
  have : Submodule.IsArakelovDegree (Submodule.rankShiftDegree d c) :=
    Submodule.isArakelovDegree_rankShiftDegree c
  have hshift : ∀ U : Submodule K V, U < W →
      Submodule.quotientArakelovSlope (Submodule.rankShiftDegree d c) U W =
        Submodule.quotientArakelovSlope d U W + c := fun U hUW ↦
    Submodule.rankShiftDegree_quotientArakelovSlope d c hUW
  refine le_antisymm ?_ ?_
  · obtain ⟨U₀, hU₀_lt, hU₀_eq⟩ := exists_quotientArakelovSlope_eq_minimalArakelovSlope (d := d) hW
    rw [← hU₀_eq, ← hshift U₀ hU₀_lt]
    exact minimalArakelovSlope_le_quotientArakelovSlope hU₀_lt
  · obtain ⟨U₁, hU₁_lt, hU₁_eq⟩ :=
      exists_quotientArakelovSlope_eq_minimalArakelovSlope (d := Submodule.rankShiftDegree d c) hW
    rw [← hU₁_eq, hshift U₁ hU₁_lt]
    linarith [minimalArakelovSlope_le_quotientArakelovSlope (d := d) hU₁_lt]

end MinimalArakelovSlope

/-! ## Section 2: Bost's Slope Inequality, Vanishing, & Euclidean/Adelic Bundle Instantiations -/

section BostMorphismSlope

section AbstractBost

variable {K E F : Type*} [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]

/-- **Arakelov Height Bound for a Linear Map `φ : E →ₗ[K] F`**:
for every submodule `U ≤ E` strictly containing `ker φ`,
`dE U - dE (ker φ) ≤ dF (U.map φ) + (finrank U - finrank (ker φ)) * C`.
When `φ` is injective (`ker φ = ⊥`, `dE ⊥ = 0`), this reduces to
`dE U ≤ dF (U.map φ) + finrank U * C`. -/
def HasArakelovHeightBound (dE : Submodule K E → ℝ) (dF : Submodule K F → ℝ)
    (φ : E →ₗ[K] F) (C : ℝ) : Prop :=
  ∀ U : Submodule K E, LinearMap.ker φ < U →
    dE U - dE (LinearMap.ker φ) ≤
      dF (U.map φ) + ((Module.finrank K U : ℝ) - (Module.finrank K (LinearMap.ker φ) : ℝ)) * C

omit [FiniteDimensional K E] [FiniteDimensional K F] in
/-- For an injective map `φ : E →ₗ[K] F` with `[IsArakelovDegree dE]`, `HasArakelovHeightBound`
is equivalent to `∀ U ≠ ⊥, dE U ≤ dF (U.map φ) + finrank U * C`. -/
lemma hasArakelovHeightBound_iff_of_injective {dE : Submodule K E → ℝ} {dF : Submodule K F → ℝ}
    [Submodule.IsArakelovDegree dE] {φ : E →ₗ[K] F} (hinj : Function.Injective φ) (C : ℝ) :
    HasArakelovHeightBound dE dF φ C ↔
      ∀ U : Submodule K E, U ≠ ⊥ → dE U ≤ dF (U.map φ) + (Module.finrank K U : ℝ) * C := by
  have hker : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  unfold HasArakelovHeightBound
  rw [hker]
  simp only [bot_lt_iff_ne_bot, Submodule.IsArakelovDegree.map_bot (d := dE), finrank_bot,
    Nat.cast_zero, sub_zero]

omit [FiniteDimensional K F] in
private lemma finrank_map_eq_sub_ker (φ : E →ₗ[K] F) {U : Submodule K E}
    (hker : LinearMap.ker φ ≤ U) :
    (Module.finrank K (U.map φ) : ℝ) =
      (Module.finrank K U : ℝ) - (Module.finrank K (LinearMap.ker φ) : ℝ) := by
  let g : U →ₗ[K] F := φ.comp U.subtype
  have hker_g : (LinearMap.ker g).map U.subtype = LinearMap.ker φ := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, g, LinearMap.comp_apply,
      Submodule.coe_subtype]
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hker hx⟩, hx, rfl⟩⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_comp, Submodule.range_subtype,
    ← Submodule.finrank_map_subtype_eq U (LinearMap.ker g), hker_g] at hrn
  exact eq_sub_of_add_eq (by exact_mod_cast hrn)

omit [FiniteDimensional K E] [FiniteDimensional K F] in
private lemma finrank_map_of_injective {φ : E →ₗ[K] F} (hinj : Function.Injective φ)
    (U : Submodule K E) :
    Module.finrank K (U.map φ) = Module.finrank K U := by
  have h := (LinearEquiv.ofInjective (φ.comp U.subtype)
    (hinj.comp (Submodule.subtype_injective U))).finrank_eq
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  exact h.symm

/-- **Bost's Arakelov Slope Inequality for Injective Morphisms**:
if `φ : E →ₗ[K] F` is injective and satisfies `HasArakelovHeightBound dE dF φ C`, then for every
nonzero `W ≤ E`:
1. `arakelovSlope dE W ≤ arakelovSlope dF (W.map φ) + C`,
2. `maximalArakelovSlope dE W ≤ maximalArakelovSlope dF (W.map φ) + C`,
3. `maximalArakelovSlope dE W ≤ maximalArakelovSlope dF ⊤ + C`. -/
theorem bost_maximalArakelovSlope_le_of_injective {dE : Submodule K E → ℝ} {dF : Submodule K F → ℝ}
    [Submodule.IsArakelovDegree dE] [Submodule.IsArakelovDegree dF]
    {φ : E →ₗ[K] F} (hinj : Function.Injective φ) {C : ℝ}
    (hb : HasArakelovHeightBound dE dF φ C) {W : Submodule K E} (hW : W ≠ ⊥) :
    Submodule.arakelovSlope dE W ≤ Submodule.arakelovSlope dF (W.map φ) + C ∧
      Submodule.maximalArakelovSlope dE W ≤ Submodule.maximalArakelovSlope dF (W.map φ) + C ∧
      Submodule.maximalArakelovSlope dE W ≤ Submodule.maximalArakelovSlope dF ⊤ + C := by
  have hb' := (hasArakelovHeightBound_iff_of_injective hinj C).mp hb
  have hslope : ∀ U : Submodule K E, U ≠ ⊥ →
      Submodule.arakelovSlope dE U ≤ Submodule.arakelovSlope dF (U.map φ) + C := fun U hU ↦ by
    have hrk : Module.finrank K (U.map φ) = Module.finrank K U := finrank_map_of_injective hinj U
    have hpos : (0 : ℝ) < (Module.finrank K U : ℝ) := finrank_pos_of_ne_bot hU
    rw [Submodule.arakelovSlope_def, Submodule.arakelovSlope_def, hrk]
    have hdiv := div_le_div_of_nonneg_right (hb' U hU) hpos.le
    rwa [add_div, mul_div_cancel_left₀ C hpos.ne'] at hdiv
  obtain ⟨U₀, hU₀_ne, hU₀_le, hU₀_eq⟩ := Submodule.exists_arakelovSlope_eq_maximalArakelovSlope
    (d := dE) hW
  have hU₀_map_ne : U₀.map φ ≠ ⊥ := fun h0 ↦ hU₀_ne <| eq_bot_iff.mpr fun x hx ↦
    (Submodule.mem_bot K).mpr (hinj (by
      have : φ x ∈ (⊥ : Submodule K F) := h0 ▸ Submodule.mem_map_of_mem hx
      simpa using this))
  have hmax_img : Submodule.maximalArakelovSlope dE W ≤
      Submodule.maximalArakelovSlope dF (W.map φ) + C := by
    rw [← hU₀_eq]
    have h1 := hslope U₀ hU₀_ne
    have h2 := Submodule.arakelovSlope_le_maximalArakelovSlope (d := dF) hU₀_map_ne
      (Submodule.map_mono hU₀_le)
    linarith
  have hmax_top : Submodule.maximalArakelovSlope dE W ≤
      Submodule.maximalArakelovSlope dF ⊤ + C := by
    rw [← hU₀_eq]
    have h1 := hslope U₀ hU₀_ne
    have h2 := Submodule.arakelovSlope_le_maximalArakelovSlope (d := dF) hU₀_map_ne le_top
    linarith
  exact ⟨hslope W hW, hmax_img, hmax_top⟩

/-- **Bost's Slope Inequality for General Nonzero Evaluation Maps** (Bost 1996, Prop. 4.1):
for ANY nonzero linear map `φ : E →ₗ[K] F` (`φ ≠ 0`) satisfying `HasArakelovHeightBound dE dF φ C`,
`minimalArakelovSlope dE ⊤ ≤ maximalArakelovSlope dF (LinearMap.range φ) + C ≤
maximalArakelovSlope dF ⊤ + C`. -/
theorem bost_minimalArakelovSlope_le_of_nonzero {dE : Submodule K E → ℝ} {dF : Submodule K F → ℝ}
    [Submodule.IsArakelovDegree dE] [Submodule.IsArakelovDegree dF]
    {φ : E →ₗ[K] F} (hφ : φ ≠ 0) {C : ℝ} (hb : HasArakelovHeightBound dE dF φ C) :
    minimalArakelovSlope dE ⊤ ≤ Submodule.maximalArakelovSlope dF (LinearMap.range φ) + C ∧
      minimalArakelovSlope dE ⊤ ≤ Submodule.maximalArakelovSlope dF ⊤ + C := by
  have hker_lt : LinearMap.ker φ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hφ <| LinearMap.ext fun x ↦
    LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
  have hpos := finrank_sub_pos_of_lt hker_lt
  have hrange_eq : (⊤ : Submodule K E).map φ = LinearMap.range φ := Submodule.map_top φ
  have hrange_ne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ hφ <| LinearMap.ext fun x ↦
    (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self φ x)
  have hrk : (Module.finrank K (LinearMap.range φ) : ℝ) =
      (Module.finrank K (⊤ : Submodule K E) : ℝ) - (Module.finrank K (LinearMap.ker φ) : ℝ) := by
    rw [← hrange_eq]; exact finrank_map_eq_sub_ker φ le_top
  have hq : Submodule.quotientArakelovSlope dE (LinearMap.ker φ) ⊤ ≤
      Submodule.arakelovSlope dF (LinearMap.range φ) + C := by
    have hdeg := hb ⊤ hker_lt
    rw [hrange_eq] at hdeg
    rw [Submodule.quotientArakelovSlope_def, Submodule.arakelovSlope_def, hrk]
    have hdiv := div_le_div_of_nonneg_right hdeg hpos.le
    rwa [add_div, mul_div_cancel_left₀ C hpos.ne'] at hdiv
  have hmin_le := minimalArakelovSlope_le_quotientArakelovSlope (d := dE) hker_lt
  have hrg_self := Submodule.arakelovSlope_le_maximalArakelovSlope (d := dF) hrange_ne le_rfl
  have hrg_top := Submodule.arakelovSlope_le_maximalArakelovSlope (d := dF) hrange_ne le_top
  exact ⟨by linarith, by linarith⟩

/-- **Bost's Vanishing Criterion**: if `maximalArakelovSlope dF ⊤ + C < minimalArakelovSlope dE ⊤`,
then every height-bounded linear map `φ : E →ₗ[K] F` with `HasArakelovHeightBound dE dF φ C`
must be identically zero (`φ = 0`). -/
theorem bost_vanishing_of_minimalSlope_gt {dE : Submodule K E → ℝ} {dF : Submodule K F → ℝ}
    [Submodule.IsArakelovDegree dE] [Submodule.IsArakelovDegree dF]
    {φ : E →ₗ[K] F} {C : ℝ} (hb : HasArakelovHeightBound dE dF φ C)
    (hgt : Submodule.maximalArakelovSlope dF ⊤ + C < minimalArakelovSlope dE ⊤) :
    φ = 0 := by
  by_contra hne
  exact hgt.not_ge (bost_minimalArakelovSlope_le_of_nonzero hne hb).2

end AbstractBost

section EuclideanBundleBost

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Rational linear map `(ι₁ → ℚ) →ₗ[ℚ] (ι₂ → ℚ)` induced by an integer matrix `A : Matrix ι₂ ι₁ ℤ`.
-/
def intMatrixRatMap (A : Matrix ι₂ ι₁ ℤ) : (ι₁ → ℚ) →ₗ[ℚ] (ι₂ → ℚ) :=
  (A.map (Int.cast : ℤ → ℚ)).mulVecLin

omit [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
/-- The zero integer matrix induces the zero rational linear map. -/
@[simp]
lemma intMatrixRatMap_zero : intMatrixRatMap (0 : Matrix ι₂ ι₁ ℤ) = 0 := by
  ext x j; simp [intMatrixRatMap]

omit [DecidableEq ι₂] in
/-- The identity integer matrix induces the identity rational linear map. -/
@[simp]
lemma intMatrixRatMap_one : intMatrixRatMap (1 : Matrix ι₁ ι₁ ℤ) = LinearMap.id := by
  ext x j; simp [intMatrixRatMap]

private lemma framedLattice_degree_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) :
    E.degree U = -Real.log (E.subspaceCovolume U) := rfl

/-- Predicate expressing that the Euclidean bundle operator norm of an integer morphism
`A : Matrix ι₂ ι₁ ℤ` from `E : FramedLattice ι₁` to `F : FramedLattice ι₂` is bounded by `C > 0`:
`‖F.frame *ᵥ (A_ℝ *ᵥ x)‖₂ ≤ C * ‖E.frame *ᵥ x‖₂` for all `x : ι₁ → ℝ`. -/
def HasBundleOpNormBound (E : FramedLattice ι₁) (F : FramedLattice ι₂) (A : Matrix ι₂ ι₁ ℤ)
    (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ι₁ → ℝ,
    ∑ j : ι₂, (F.frame *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) j ^ 2 ≤
      C ^ 2 * ∑ i : ι₁, (E.frame *ᵥ x) i ^ 2

private lemma quad_eq_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (E : FramedLattice ι)
    (x : ι → ℝ) :
    x ⬝ᵥ (E.gram *ᵥ x) = ∑ i : ι, (E.frame *ᵥ x) i ^ 2 := by
  rw [E.gram_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

private lemma posSemidef_mul_transpose_self {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (M * Mᵀ).PosSemidef := by
  classical
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.one (n := n) (R := ℝ)).mul_mul_conjTranspose_same M

private lemma exists_int_clear_den {r : ℕ} (c : Fin r → ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ i : Fin r, ∃ a : ℤ, (m : ℚ) * c i = (a : ℚ) := by
  let D : ℕ := ∏ i : Fin r, (c i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
  refine ⟨(D : ℤ), by exact_mod_cast hD_pos.ne', fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun j ↦ (c j).den) (Finset.mem_univ i)
  refine ⟨(q : ℤ) * (c i).num, ?_⟩
  calc ((D : ℤ) : ℚ) * c i = (q : ℚ) * (c i * ((c i).den : ℚ)) := by
        dsimp only [D]; rw [hq]; push_cast; ring
    _ = (q : ℚ) * ((c i).num : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = (((q : ℤ) * (c i).num : ℤ) : ℚ) := by push_cast; ring

private lemma schur_gram_identity {p r : ℕ} (E : FramedLattice ι₁)
    (RK : Matrix (Fin p) ι₁ ℝ) (RT : Matrix (Fin r) ι₁ ℝ)
    (hGK_pos : ((RK * E.frameᵀ) * (RK * E.frameᵀ)ᵀ).PosDef) :
    let FK := RK * E.frameᵀ
    let FT := RT * E.frameᵀ
    let W_proj := (FT * FKᵀ) * (FK * FKᵀ)⁻¹
    let Rperp := RT - W_proj * RK
    Rperp * E.gram * Rperpᵀ = FT * FTᵀ - (FT * FKᵀ) * (FK * FKᵀ)⁻¹ * (FK * FTᵀ) := by
  intro FK FT W_proj Rperp
  have hFp : Rperp * E.frameᵀ = FT - W_proj * FK := by
    simp only [Rperp, FK, FT, Matrix.sub_mul, Matrix.mul_assoc]
  have hW_sym : (FK * FKᵀ)⁻¹ᵀ = (FK * FKᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : Rperp * E.gram * Rperpᵀ = (FT - W_proj * FK) * (FT - W_proj * FK)ᵀ := by
    rw [← hFp, Matrix.transpose_mul, Matrix.transpose_transpose, E.gram_def]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.transpose_mul W_proj FK]
  have hunit : IsUnit (FK * FKᵀ).det := isUnit_iff_ne_zero.mpr hGK_pos.det_pos.ne'
  have hcancel : W_proj * (FK * FKᵀ) = FT * FKᵀ := by
    calc W_proj * (FK * FKᵀ) = (FT * FKᵀ) * ((FK * FKᵀ)⁻¹ * (FK * FKᵀ)) := by
          simp only [W_proj, Matrix.mul_assoc]
      _ = FT * FKᵀ := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_one]
  have hW_T : W_projᵀ = (FK * FKᵀ)⁻¹ * (FK * FTᵀ) := by
    simp only [W_proj, Matrix.transpose_mul, hW_sym, Matrix.transpose_transpose]
  have hterm1 : FT * (FKᵀ * W_projᵀ) = (FT * FKᵀ) * (FK * FKᵀ)⁻¹ * (FK * FTᵀ) := by
    rw [hW_T]; simp only [Matrix.mul_assoc]
  have hterm2 : W_proj * FK * (FKᵀ * W_projᵀ) = (FT * FKᵀ) * (FK * FKᵀ)⁻¹ * (FK * FTᵀ) := by
    calc W_proj * FK * (FKᵀ * W_projᵀ)
        = (W_proj * (FK * FKᵀ)) * W_projᵀ := by simp only [Matrix.mul_assoc]
      _ = (FT * FKᵀ) * ((FK * FKᵀ)⁻¹ * (FK * FTᵀ)) := by rw [hcancel, hW_T]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hterm3 : W_proj * FK * FTᵀ = (FT * FKᵀ) * (FK * FKᵀ)⁻¹ * (FK * FTᵀ) := by
    simp only [W_proj, Matrix.mul_assoc]
  rw [hterm1, hterm2, hterm3]; abel

omit [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
private lemma int_comb_ker_of_transpose_mulVec_zero {r : ℕ} (A : Matrix ι₂ ι₁ ℤ)
    (u : Fin r → ι₁ → ℤ) (v : Fin r → ι₂ → ℤ) (P : Matrix (Fin r) (Fin r) ℤ)
    (hcomb : (fun i : Fin r ↦ A *ᵥ u i) = fun i ↦ ∑ k : Fin r, P i k • v k)
    (c : Fin r → ℚ) (hc0 : (P.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ c = 0) :
    intMatrixRatMap A (∑ i : Fin r, c i • fun k ↦ (u i k : ℚ)) = 0 := by
  rw [map_sum]; ext j
  have hrow : ∀ i : Fin r, (intMatrixRatMap A (fun k ↦ (u i k : ℚ))) j =
      ∑ k : Fin r, ((P i k : ℤ) : ℚ) * (v k j : ℚ) := fun i ↦ by
    have h2 := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hcomb i) j)
    simpa [intMatrixRatMap, Matrix.mulVec, dotProduct, Finset.sum_apply] using h2
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow, Finset.mul_sum,
    Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hck : ∑ i : Fin r, c i * ((P i k : ℤ) : ℚ) = 0 := by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hc0 k
  calc ∑ i : Fin r, c i * (((P i k : ℤ) : ℚ) * (v k j : ℚ))
      = (∑ i : Fin r, c i * ((P i k : ℤ) : ℚ)) * (v k j : ℚ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [hck, zero_mul]

private lemma loewner_of_hasBundleOpNormBound {E : FramedLattice ι₁} {F : FramedLattice ι₂}
    {A : Matrix ι₂ ι₁ ℤ} {C : ℝ} (hC : HasBundleOpNormBound E F A C) :
    let A_R : Matrix ι₂ ι₁ ℝ := A.map (Int.cast : ℤ → ℝ)
    A_Rᵀ * F.gram * A_R ≤ (C ^ 2) • E.gram := by
  intro A_R
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · change ((C ^ 2) • E.gram - A_Rᵀ * F.gram * A_R)ᵀ = _
    simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.mul_assoc]
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    have hL : x ⬝ᵥ ((A_Rᵀ * F.gram * A_R) *ᵥ x) =
        ∑ j : ι₂, (F.frame *ᵥ (A_R *ᵥ x)) j ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, quad_eq_sum_sq F (A_R *ᵥ x)]
    rw [hL, quad_eq_sum_sq E x]; exact hC.2 x

omit [DecidableEq ι₁] in
private lemma frameRowMatrix_mulVec_int (F : FramedLattice ι₂) (A : Matrix ι₂ ι₁ ℤ)
    {κ : Type*} (v : κ → ι₁ → ℤ) :
    F.frameRowMatrix (fun i ↦ A *ᵥ v i) =
      FramedLattice.intRowMatrix v * (A.map (Int.cast : ℤ → ℝ))ᵀ * F.frameᵀ := by
  rw [F.frameRowMatrix_eq_mul_transpose]
  congr 1; ext i j
  simp [FramedLattice.intRowMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- **Constructive Bost Height Bound for Injective Integral Morphisms of Euclidean Bundles**:
for any two Euclidean vector bundles `E : FramedLattice ι₁`, `F : FramedLattice ι₂` over `Spec ℤ`
and any injective integer matrix `A : Matrix ι₂ ι₁ ℤ` with Euclidean bundle operator norm `≤ C`
(`HasBundleOpNormBound E F A C`), `intMatrixRatMap A` unconditionally satisfies
`HasArakelovHeightBound E.degree F.degree (intMatrixRatMap A) (Real.log C)`. -/
theorem hasArakelovHeightBound_framedLattice_of_injective (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) {A : Matrix ι₂ ι₁ ℤ}
    (hinj : Function.Injective (intMatrixRatMap A)) {C : ℝ}
    (hC : HasBundleOpNormBound E F A C) :
    HasArakelovHeightBound E.degree F.degree (intMatrixRatMap A) (Real.log C) := by
  have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice E
  rw [hasArakelovHeightBound_iff_of_injective hinj]
  intro U _
  let r : ℕ := Module.finrank ℚ U
  let V : Submodule ℚ (ι₂ → ℚ) := U.map (intMatrixRatMap A)
  have hfinU : Module.finrank ℤ U.intPoints = r := Submodule.finrank_intPoints U
  have hfinV : Module.finrank ℤ V.intPoints = r := by
    rw [Submodule.finrank_intPoints V]
    exact finrank_map_of_injective hinj U
  let bU : Module.Basis (Fin r) ℤ U.intPoints := (Module.finBasis ℤ U.intPoints).reindex
    (finCongr hfinU)
  let bV : Module.Basis (Fin r) ℤ V.intPoints := (Module.finBasis ℤ V.intPoints).reindex
    (finCongr hfinV)
  have hmap_mem : ∀ i : Fin r, A *ᵥ (bU i : ι₁ → ℤ) ∈ V.intPoints := fun i ↦ by
    rw [Submodule.mem_intPoints]
    refine ⟨fun k ↦ ((bU i : ι₁ → ℤ) k : ℚ), (Submodule.mem_intPoints).mp (bU i).2, ?_⟩
    ext j; simp [intMatrixRatMap, Matrix.mulVec, dotProduct]
  let P : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i k ↦ bV.repr ⟨A *ᵥ (bU i : ι₁ → ℤ), hmap_mem i⟩ k
  have hcomb : (fun i : Fin r ↦ A *ᵥ (bU i : ι₁ → ℤ)) =
      fun i ↦ ∑ k : Fin r, P i k • (bV k : ι₂ → ℤ) := by
    ext i j
    have hsum := congrArg (fun z : V.intPoints ↦ (z : ι₂ → ℤ) j)
      (bV.sum_repr ⟨A *ᵥ (bU i : ι₁ → ℤ), hmap_mem i⟩).symm
    simpa only [P, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply] using hsum
  have hP_ne : P.det ≠ 0 := by
    intro hdet0
    have hP_rat_det : ((P.map (Int.cast : ℤ → ℚ))ᵀ).det = 0 := by
      rw [Matrix.det_transpose]
      simpa [hdet0] using (RingHom.map_det (Int.castRingHom ℚ) P).symm
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hP_rat_det
    have hlin := int_comb_ker_of_transpose_mulVec_zero A (fun i ↦ (bU i : ι₁ → ℤ))
      (fun k ↦ (bV k : ι₂ → ℤ)) P hcomb c hc0
    have hsum0 : (∑ i : Fin r, c i • fun k ↦ ((bU i : ι₁ → ℤ) k : ℚ)) = 0 :=
      hinj (hlin.trans (map_zero _).symm)
    obtain ⟨m, hm_ne, hm_int⟩ := exists_int_clear_den c
    choose a ha using hm_int
    have hZ0 : ∑ i : Fin r, a i • bU i = 0 := by
      apply Subtype.ext; ext k
      have hk := congrArg ((m : ℚ) * ·) (congrFun hsum0 k)
      rw [Pi.zero_apply, mul_zero, Finset.sum_apply, Finset.mul_sum] at hk
      have hk' : ((∑ i : Fin r, a i * (bU i : ι₁ → ℤ) k : ℤ) : ℚ) = 0 := by
        push_cast
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hk
        rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ha i]
      simpa [Finset.sum_apply] using Int.cast_eq_zero.mp hk'
    have ha0 : ∀ i : Fin r, a i = 0 := fun i ↦ by
      have h1 := congrArg (fun z ↦ bU.repr z i) hZ0
      simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h1
    apply hc_ne; ext i
    have hmul0 : (m : ℚ) * c i = 0 := by rw [ha i, ha0 i, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (Int.cast_ne_zero.mpr hm_ne)
  have hP_sq : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |P.det| := Int.one_le_abs hP_ne
    have hsq : (1 : ℤ) ≤ P.det ^ 2 := by nlinarith [sq_abs P.det]
    exact_mod_cast hsq
  let R : Matrix (Fin r) ι₁ ℝ := FramedLattice.intRowMatrix (fun i ↦ (bU i : ι₁ → ℤ))
  let A_R : Matrix ι₂ ι₁ ℝ := A.map (Int.cast : ℤ → ℝ)
  have hG_A : F.frameRowMatrix (fun i ↦ A *ᵥ (bU i : ι₁ → ℤ)) *
      (F.frameRowMatrix (fun i ↦ A *ᵥ (bU i : ι₁ → ℤ)))ᵀ =
      R * (A_Rᵀ * F.gram * A_R) * Rᵀ := by
    rw [frameRowMatrix_mulVec_int, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, F.gram_def]
    simp only [Matrix.mul_assoc, R, A_R]
  have hG_E : E.frameRowMatrix (fun i ↦ (bU i : ι₁ → ℤ)) *
      (E.frameRowMatrix (fun i ↦ (bU i : ι₁ → ℤ)))ᵀ = R * E.gram * Rᵀ :=
    E.frameRowMatrix_mul_transpose (fun i ↦ (bU i : ι₁ → ℤ))
  have hpsd_A : (R * (A_Rᵀ * F.gram * A_R) * Rᵀ).PosSemidef := by
    rw [← hG_A]
    exact posSemidef_mul_transpose_self (F.frameRowMatrix (fun i ↦ A *ᵥ (bU i : ι₁ → ℤ)))
  have hloew : R * (A_Rᵀ * F.gram * A_R) * Rᵀ ≤ (C ^ 2) • (R * E.gram * Rᵀ) := by
    have hdiff : ((C ^ 2) • E.gram - A_Rᵀ * F.gram * A_R).PosSemidef :=
      Matrix.le_iff.mp (loewner_of_hasBundleOpNormBound hC)
    rw [Matrix.le_iff]
    have hcong := hdiff.mul_mul_conjTranspose_same R
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul] using hcong
  have hdet_le := hpsd_A.det_le_det hloew
  rw [Matrix.det_smul, Fintype.card_fin, ← hG_A, ← hG_E] at hdet_le
  have hdet_V : (F.frameRowMatrix (fun i ↦ A *ᵥ (bU i : ι₁ → ℤ)) *
      (F.frameRowMatrix (fun i ↦ A *ᵥ (bU i : ι₁ → ℤ)))ᵀ).det =
      (P.det : ℝ) ^ 2 * (F.frameRowMatrix (fun i ↦ (bV i : ι₂ → ℤ)) *
        (F.frameRowMatrix (fun i ↦ (bV i : ι₂ → ℤ)))ᵀ).det := by
    rw [hcomb]; exact F.det_frameRowMatrix_sum_smul P (fun i ↦ (bV i : ι₂ → ℤ))
  have hcovV_sq : F.subspaceCovolume V ^ 2 =
      (F.frameRowMatrix (fun i ↦ (bV i : ι₂ → ℤ)) *
        (F.frameRowMatrix (fun i ↦ (bV i : ι₂ → ℤ)))ᵀ).det := F.subspaceCovolume_sq V bV
  have hcovU_sq : E.subspaceCovolume U ^ 2 =
      (E.frameRowMatrix (fun i ↦ (bU i : ι₁ → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (bU i : ι₁ → ℤ)))ᵀ).det := E.subspaceCovolume_sq U bU
  have hcov_sq_le : F.subspaceCovolume V ^ 2 ≤ (C ^ r * E.subspaceCovolume U) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, hcovU_sq]
    have h1 : F.subspaceCovolume V ^ 2 ≤ (P.det : ℝ) ^ 2 * F.subspaceCovolume V ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hP_sq
    exact h1.trans (by rwa [hcovV_sq, ← hdet_V])
  have hcov_le : F.subspaceCovolume V ≤ C ^ r * E.subspaceCovolume U :=
    le_of_sq_le_sq hcov_sq_le (mul_nonneg (pow_nonneg hC.1.le r) (E.subspaceCovolume_pos U).le)
  have hlog := Real.log_le_log (F.subspaceCovolume_pos V) hcov_le
  rw [Real.log_mul (pow_pos hC.1 r).ne' (E.subspaceCovolume_pos U).ne', Real.log_pow] at hlog
  rw [framedLattice_degree_eq E U, framedLattice_degree_eq F]
  dsimp only [V, r] at hlog ⊢; linarith

/-- **Bost's Slope Inequality for Injective Integral Morphisms of Euclidean Vector Bundles**:
for any `E : FramedLattice ι₁`, `F : FramedLattice ι₂`, and injective integer matrix
`A : Matrix ι₂ ι₁ ℤ` with Euclidean bundle operator norm `≤ C` (`HasBundleOpNormBound E F A C`):
`E.maxSlope ≤ F.maxSlope + Real.log C`. -/
theorem bost_framedLattice_maxSlope_le_of_injective [Nonempty ι₁] (E : FramedLattice ι₁)
    (F : FramedLattice ι₂) {A : Matrix ι₂ ι₁ ℤ}
    (hinj : Function.Injective (intMatrixRatMap A)) {C : ℝ}
    (hC : HasBundleOpNormBound E F A C) :
    E.maxSlope ≤ F.maxSlope + Real.log C := by
  have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice E
  have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice F
  exact (bost_maximalArakelovSlope_le_of_injective hinj
    (hasArakelovHeightBound_framedLattice_of_injective E F hinj hC)
    (top_ne_bot : (⊤ : Submodule ℚ (ι₁ → ℚ)) ≠ ⊥)).2.2

/-- **Bost's Slope Inequality & Vanishing Criterion for General Nonzero Integral Morphisms of
Euclidean Vector Bundles** (Bost 1996, Prop. 4.1 on `FramedLattice`):
for ANY nonzero integer matrix `A : Matrix ι₂ ι₁ ℤ` (`A ≠ 0`) with bundle operator norm `≤ C`:
`minimalArakelovSlope E.degree ⊤ ≤ F.maxSlope + Real.log C`.
In particular, if `F.maxSlope + Real.log C < minimalArakelovSlope E.degree ⊤`, then `A = 0`. -/
theorem bost_framedLattice_minSlope_le_of_nonzero (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    {A : Matrix ι₂ ι₁ ℤ} (hA : A ≠ 0) {C : ℝ} (hC : HasBundleOpNormBound E F A C) :
    minimalArakelovSlope E.degree ⊤ ≤ F.maxSlope + Real.log C := by
  have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice E
  have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice F
  let φ : (ι₁ → ℚ) →ₗ[ℚ] (ι₂ → ℚ) := intMatrixRatMap A
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hA <| Matrix.ext fun j i ↦ by
    have h1 := congrFun (LinearMap.congr_fun h0 (Pi.single i (1 : ℚ))) j
    simpa [φ, intMatrixRatMap, Matrix.mulVec, dotProduct, Pi.single_apply] using h1
  let K₀ : Submodule ℚ (ι₁ → ℚ) := LinearMap.ker φ
  have hK₀_lt : K₀ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hφ_ne <| LinearMap.ext fun x ↦
    LinearMap.mem_ker.mp (show x ∈ K₀ by rw [htop]; exact Submodule.mem_top)
  let p : ℕ := Module.finrank ℚ K₀
  let r : ℕ := Module.finrank ℚ (LinearMap.range φ)
  have hr_pos : 0 < r := Submodule.one_le_finrank_iff.mpr fun hbot ↦ hφ_ne <| LinearMap.ext fun x ↦
    (Submodule.mem_bot ℚ).mp (hbot ▸ LinearMap.mem_range_self φ x)
  have hpr : p + r = Fintype.card ι₁ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    dsimp only [p, r, K₀]; omega
  have hK_sat : ∀ (c : ℤ) (z : ι₁ → ℤ), c ≠ 0 → c • z ∈ K₀.intPoints → z ∈ K₀.intPoints := by
    intro c z hc hcz
    rw [Submodule.mem_intPoints] at hcz ⊢
    have h1 : ((c : ℚ) • (fun i ↦ (z i : ℚ))) ∈ K₀ := by
      convert hcz using 1; ext i; simp
    exact (K₀.smul_mem_iff (Int.cast_ne_zero.mpr hc)).mp h1
  let bK : Module.Basis (Fin p) ℤ K₀.intPoints :=
    (Module.finBasis ℤ K₀.intPoints).reindex (finCongr (Submodule.finrank_intPoints K₀))
  let S_sub : Submodule ℤ (ι₁ → ℤ) := K₀.intPoints
  have _ : Module.IsTorsionFree ℤ ((ι₁ → ℤ) ⧸ S_sub) :=
    S_sub.isTorsionFree_quotient_of_smul_mem hK_sat
  obtain ⟨T_sub, hST⟩ := S_sub.exists_isCompl_iff_isTorsionFree_quotient.mpr inferInstance
  have hT_rk : Module.finrank ℤ T_sub = r := by
    have hcard := LinearEquiv.finrank_eq (S_sub.prodEquivOfIsCompl T_sub hST)
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Submodule.finrank_intPoints K₀]
      at hcard
    dsimp only [p] at hpr; omega
  let bT : Module.Basis (Fin r) ℤ T_sub := (Module.finBasis ℤ T_sub).reindex (finCongr hT_rk)
  let bTop : Module.Basis (Fin p ⊕ Fin r) ℤ (⊤ : Submodule ℚ (ι₁ → ℚ)).intPoints :=
    (((bK.prod bT).map (S_sub.prodEquivOfIsCompl T_sub hST)).map
      { toFun := fun z ↦ ⟨z, by simp [Submodule.mem_intPoints]⟩
        invFun := fun z ↦ z.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl })
  let RK : Matrix (Fin p) ι₁ ℝ := FramedLattice.intRowMatrix (fun i ↦ (bK i : ι₁ → ℤ))
  let RT : Matrix (Fin r) ι₁ ℝ := FramedLattice.intRowMatrix (fun i ↦ (bT i : ι₁ → ℤ))
  let FK : Matrix (Fin p) ι₁ ℝ := E.frameRowMatrix (fun i ↦ (bK i : ι₁ → ℤ))
  let FT : Matrix (Fin r) ι₁ ℝ := E.frameRowMatrix (fun i ↦ (bT i : ι₁ → ℤ))
  have hTop_mat : E.frameRowMatrix (fun s : Fin p ⊕ Fin r ↦ (bTop s : ι₁ → ℤ)) *
      (E.frameRowMatrix (fun s : Fin p ⊕ Fin r ↦ (bTop s : ι₁ → ℤ)))ᵀ =
      Matrix.fromBlocks (FK * FKᵀ) (FK * FTᵀ) (FT * FKᵀ) (FT * FTᵀ) := by
    have hval : ∀ s : Fin p ⊕ Fin r, (bTop s : ι₁ → ℤ) =
        Sum.elim (fun i ↦ (bK i : ι₁ → ℤ)) (fun j ↦ (bT j : ι₁ → ℤ)) s := fun s ↦ by
      cases s <;> simp [bTop, Module.Basis.prod_apply]
    ext (i₁ | i₁) (i₂ | i₂) <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        FramedLattice.frameRowMatrix_apply, hval, Sum.elim_inl, Sum.elim_inr, FK, FT]
  have hGK_pos : (FK * FKᵀ).PosDef := by
    have hdet_pos : 0 < (FK * FKᵀ).det := by
      rw [← E.subspaceCovolume_sq K₀ bK]; exact pow_pos (E.subspaceCovolume_pos K₀) 2
    exact (posSemidef_mul_transpose_self FK).posDef_iff_det_ne_zero.mpr hdet_pos.ne'
  cases hGK_pos.isUnit.nonempty_invertible
  let Sch : Matrix (Fin r) (Fin r) ℝ := FT * FTᵀ - (FT * FKᵀ) * (FK * FKᵀ)⁻¹ * (FK * FTᵀ)
  have hdet_top : (E.subspaceCovolume ⊤) ^ 2 = (E.subspaceCovolume K₀) ^ 2 * Sch.det := by
    have hcovTop : E.subspaceCovolume ⊤ ^ 2 =
        (E.frameRowMatrix (fun s ↦ (bTop s : ι₁ → ℤ)) *
          (E.frameRowMatrix (fun s ↦ (bTop s : ι₁ → ℤ)))ᵀ).det := E.subspaceCovolume_sq ⊤ bTop
    have hcovK : E.subspaceCovolume K₀ ^ 2 = (FK * FKᵀ).det := E.subspaceCovolume_sq K₀ bK
    rw [hcovTop, hTop_mat, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hcovK]
  let W_proj : Matrix (Fin r) (Fin p) ℝ := (FT * FKᵀ) * (FK * FKᵀ)⁻¹
  let Rperp : Matrix (Fin r) ι₁ ℝ := RT - W_proj * RK
  have hSch_eq : Rperp * E.gram * Rperpᵀ = Sch := by
    have hFKe : FK = RK * E.frameᵀ := E.frameRowMatrix_eq_mul_transpose _
    have hFTe : FT = RT * E.frameᵀ := E.frameRowMatrix_eq_mul_transpose _
    have hGK_pos' : ((RK * E.frameᵀ) * (RK * E.frameᵀ)ᵀ).PosDef := hFKe ▸ hGK_pos
    simpa only [hFKe, hFTe, W_proj, Rperp, Sch] using schur_gram_identity E RK RT hGK_pos'
  let A_R : Matrix ι₂ ι₁ ℝ := A.map (Int.cast : ℤ → ℝ)
  have hRK_ker : RK * A_Rᵀ = 0 := by
    ext i j
    have hker_i : φ (fun k ↦ ((bK i : ι₁ → ℤ) k : ℚ)) = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_intPoints).mp (bK i).2)
    have hq := congrFun hker_i j
    have hr := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa [RK, A_R, φ, intMatrixRatMap, FramedLattice.intRowMatrix_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hr
  have hRperp_A : Rperp * A_Rᵀ = RT * A_Rᵀ := by
    simp only [Rperp, Matrix.sub_mul, Matrix.mul_assoc, hRK_ker, Matrix.mul_zero, sub_zero]
  have hG_A : F.frameRowMatrix (fun i ↦ A *ᵥ (bT i : ι₁ → ℤ)) *
      (F.frameRowMatrix (fun i ↦ A *ᵥ (bT i : ι₁ → ℤ)))ᵀ =
      Rperp * (A_Rᵀ * F.gram * A_R) * Rperpᵀ := by
    rw [frameRowMatrix_mulVec_int, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, F.gram_def]
    have hT_eq : A_R * Rperpᵀ = A_R * RTᵀ := by
      have := congrArg Matrix.transpose hRperp_A
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using this
    calc RT * A_Rᵀ * F.frameᵀ * (F.frame * (A_R * RTᵀ))
        = (RT * A_Rᵀ) * (F.frameᵀ * F.frame) * (A_R * RTᵀ) := by simp only [Matrix.mul_assoc]
      _ = (Rperp * A_Rᵀ) * (F.frameᵀ * F.frame) * (A_R * Rperpᵀ) := by rw [hRperp_A, hT_eq]
      _ = Rperp * (A_Rᵀ * (F.frameᵀ * F.frame) * A_R) * Rperpᵀ := by simp only [Matrix.mul_assoc]
  have hpsd_A : (Rperp * (A_Rᵀ * F.gram * A_R) * Rperpᵀ).PosSemidef := by
    rw [← hG_A]
    exact posSemidef_mul_transpose_self (F.frameRowMatrix (fun i ↦ A *ᵥ (bT i : ι₁ → ℤ)))
  have hloew : Rperp * (A_Rᵀ * F.gram * A_R) * Rperpᵀ ≤ (C ^ 2) • Sch := by
    rw [← hSch_eq, Matrix.le_iff]
    have hcong := (Matrix.le_iff.mp (loewner_of_hasBundleOpNormBound hC)).mul_mul_conjTranspose_same
      Rperp
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul] using hcong
  have hdet_le := hpsd_A.det_le_det hloew
  rw [Matrix.det_smul, Fintype.card_fin, ← hG_A] at hdet_le
  let Rg : Submodule ℚ (ι₂ → ℚ) := LinearMap.range φ
  let bR : Module.Basis (Fin r) ℤ Rg.intPoints :=
    (Module.finBasis ℤ Rg.intPoints).reindex (finCongr (Submodule.finrank_intPoints Rg))
  have hT_mem : ∀ i : Fin r, A *ᵥ (bT i : ι₁ → ℤ) ∈ Rg.intPoints := fun i ↦ by
    rw [Submodule.mem_intPoints]
    refine ⟨fun k ↦ ((bT i : ι₁ → ℤ) k : ℚ), ?_⟩
    ext j; simp [φ, intMatrixRatMap, Matrix.mulVec, dotProduct]
  let P : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i k ↦ bR.repr ⟨A *ᵥ (bT i : ι₁ → ℤ), hT_mem i⟩ k
  have hcomb : (fun i : Fin r ↦ A *ᵥ (bT i : ι₁ → ℤ)) =
      fun i ↦ ∑ k : Fin r, P i k • (bR k : ι₂ → ℤ) := by
    ext i j
    have hsum := congrArg (fun z : Rg.intPoints ↦ (z : ι₂ → ℤ) j)
      (bR.sum_repr ⟨A *ᵥ (bT i : ι₁ → ℤ), hT_mem i⟩).symm
    simpa only [P, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply] using hsum
  have hP_ne : P.det ≠ 0 := by
    intro hdet0
    have hP_rat_det : ((P.map (Int.cast : ℤ → ℚ))ᵀ).det = 0 := by
      rw [Matrix.det_transpose]
      simpa [hdet0] using (RingHom.map_det (Int.castRingHom ℚ) P).symm
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hP_rat_det
    have hlin : φ (∑ i : Fin r, c i • fun k ↦ ((bT i : ι₁ → ℤ) k : ℚ)) = 0 :=
      int_comb_ker_of_transpose_mulVec_zero A (fun i ↦ (bT i : ι₁ → ℤ))
        (fun k ↦ (bR k : ι₂ → ℤ)) P hcomb c hc0
    obtain ⟨m, hm_ne, hm_int⟩ := exists_int_clear_den c
    choose a ha using hm_int
    let zT : T_sub := ∑ i : Fin r, a i • bT i
    have hz_mem_S : (zT : ι₁ → ℤ) ∈ S_sub := by
      rw [Submodule.mem_intPoints]
      have heq_vec : (fun k ↦ ((zT : ι₁ → ℤ) k : ℚ)) =
          (m : ℚ) • ∑ i : Fin r, c i • fun k ↦ ((bT i : ι₁ → ℤ) k : ℚ) := by
        ext k
        simp only [zT, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ha i]
      rw [heq_vec]; exact K₀.smul_mem (m : ℚ) (LinearMap.mem_ker.mpr hlin)
    have hz0 : zT = 0 := by
      apply Subtype.ext
      exact (Submodule.mem_bot ℤ).mp (hST.inf_eq_bot ▸ ⟨hz_mem_S, zT.2⟩)
    have ha0 : ∀ i : Fin r, a i = 0 := fun i ↦ by
      have h1 := congrArg (fun z ↦ bT.repr z i) hz0
      simpa [zT, map_sum, map_smul, Module.Basis.repr_self, Finsupp.single_apply] using h1
    apply hc_ne; ext i
    have hmul0 : (m : ℚ) * c i = 0 := by rw [ha i, ha0 i, Int.cast_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (Int.cast_ne_zero.mpr hm_ne)
  have hP_sq : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |P.det| := Int.one_le_abs hP_ne
    have hsq : (1 : ℤ) ≤ P.det ^ 2 := by nlinarith [sq_abs P.det]
    exact_mod_cast hsq
  have hcovR_sq : F.subspaceCovolume Rg ^ 2 =
      (F.frameRowMatrix (fun i ↦ (bR i : ι₂ → ℤ)) *
        (F.frameRowMatrix (fun i ↦ (bR i : ι₂ → ℤ)))ᵀ).det := F.subspaceCovolume_sq Rg bR
  have hdet_R : (F.frameRowMatrix (fun i ↦ A *ᵥ (bT i : ι₁ → ℤ)) *
      (F.frameRowMatrix (fun i ↦ A *ᵥ (bT i : ι₁ → ℤ)))ᵀ).det =
      (P.det : ℝ) ^ 2 * F.subspaceCovolume Rg ^ 2 := by
    rw [hcomb, hcovR_sq]; exact F.det_frameRowMatrix_sum_smul P (fun i ↦ (bR i : ι₂ → ℤ))
  have hcov_ineq : (E.subspaceCovolume K₀ * F.subspaceCovolume Rg) ^ 2 ≤
      (C ^ r * E.subspaceCovolume ⊤) ^ 2 := by
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm r 2, pow_mul, hdet_top]
    have h1 : F.subspaceCovolume Rg ^ 2 ≤ (C ^ 2) ^ r * Sch.det :=
      (le_mul_of_one_le_left (sq_nonneg _) hP_sq).trans (hdet_R ▸ hdet_le)
    calc E.subspaceCovolume K₀ ^ 2 * F.subspaceCovolume Rg ^ 2
        ≤ E.subspaceCovolume K₀ ^ 2 * ((C ^ 2) ^ r * Sch.det) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (C ^ 2) ^ r * (E.subspaceCovolume K₀ ^ 2 * Sch.det) := by ring
  have hcov_le : E.subspaceCovolume K₀ * F.subspaceCovolume Rg ≤ C ^ r * E.subspaceCovolume ⊤ :=
    le_of_sq_le_sq hcov_ineq (mul_nonneg (pow_nonneg hC.1.le r) (E.subspaceCovolume_pos ⊤).le)
  have hlog := Real.log_le_log
    (mul_pos (E.subspaceCovolume_pos K₀) (F.subspaceCovolume_pos Rg)) hcov_le
  rw [Real.log_mul (E.subspaceCovolume_pos K₀).ne' (F.subspaceCovolume_pos Rg).ne',
    Real.log_mul (pow_pos hC.1 r).ne' (E.subspaceCovolume_pos ⊤).ne', Real.log_pow] at hlog
  have hdeg : E.degree ⊤ - E.degree K₀ ≤ F.degree Rg + (r : ℝ) * Real.log C := by
    rw [framedLattice_degree_eq E ⊤, framedLattice_degree_eq E K₀, framedLattice_degree_eq F Rg]
    linarith
  have hrk_sub : (Module.finrank ℚ (⊤ : Submodule ℚ (ι₁ → ℚ)) : ℝ) -
      (Module.finrank ℚ K₀ : ℝ) = (r : ℝ) := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    have : p + r = Fintype.card ι₁ := hpr
    have hreal : (p : ℝ) + (r : ℝ) = (Fintype.card ι₁ : ℝ) := by exact_mod_cast this
    dsimp only [p] at hreal; linarith
  have hr_rpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hq_le : Submodule.quotientArakelovSlope E.degree K₀ ⊤ ≤
      Submodule.arakelovSlope F.degree Rg + Real.log C := by
    rw [Submodule.quotientArakelovSlope_def, hrk_sub, Submodule.arakelovSlope_def]
    have hdiv := div_le_div_of_nonneg_right hdeg hr_rpos.le
    rwa [add_div, mul_div_cancel_left₀ (Real.log C) hr_rpos.ne'] at hdiv
  have hRg_ne : Rg ≠ ⊥ := Submodule.one_le_finrank_iff.mp hr_pos
  have hmin_le := minimalArakelovSlope_le_quotientArakelovSlope (d := E.degree) hK₀_lt
  have hmax_ge := Submodule.arakelovSlope_le_maximalArakelovSlope (d := F.degree) hRg_ne le_top
  change minimalArakelovSlope E.degree ⊤ ≤ Submodule.maximalArakelovSlope F.degree ⊤ + Real.log C
  linarith

/-- **Bost's Vanishing Theorem for Integral Morphisms of Euclidean Vector Bundles**:
if `F.maxSlope + Real.log C < minimalArakelovSlope E.degree ⊤`, then every integer matrix
`A : Matrix ι₂ ι₁ ℤ` with `HasBundleOpNormBound E F A C` vanishes (`A = 0`). -/
theorem bost_framedLattice_vanishing_of_minSlope_gt (E : FramedLattice ι₁) (F : FramedLattice ι₂)
    {A : Matrix ι₂ ι₁ ℤ} {C : ℝ} (hC : HasBundleOpNormBound E F A C)
    (hgt : F.maxSlope + Real.log C < minimalArakelovSlope E.degree ⊤) :
    A = 0 := by
  by_contra hne
  exact hgt.not_ge (bost_framedLattice_minSlope_le_of_nonzero E F hne hC)

end EuclideanBundleBost

section AdelicBundleBost

variable {K ι Ω κ : Type*} [Field K] [NumberField K] [LinearOrder ι] [Finite ι] [Fintype κ]

/-- **Bost Comparison Bound for Number-Field Adelic Hermitian Vector Bundles**:
for any two `AdelicHermitianLattice` bundles `B₁, B₂` over `Spec 𝒪_K` intertwined by the frame
isomorphism `φ := B₂.twist.symm.trans B₁.twist` (so `B₂.twist ∘ φ = B₁.twist`), the degree
difference is bounded by the shift difference plus normalized weight envelopes, yielding the
number-field Bost slope inequality for `B₁.maxSlope ⊤` against `B₂.maxSlope ⊤`. -/
theorem bost_adelicHermitianLattice_frameChange_maxSlope_le [Nonempty ι]
    (B₁ B₂ : AdelicHermitianLattice K ι Ω κ) :
    let φ : (ι → K) ≃ₗ[K] (ι → K) := B₁.twist.trans B₂.twist.symm
    let C : ℝ := (B₁.shift - B₂.shift) +
      (B₁.weightEnvelope + B₂.weightEnvelope) / (Module.finrank ℚ K : ℝ)
    HasArakelovHeightBound B₁.degree B₂.degree φ.toLinearMap C ∧
      B₁.maxSlope ⊤ ≤ B₂.maxSlope ⊤ + C := by
  intro φ C
  have := B₁.isArakelovDegree
  have := B₂.isArakelovDegree
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hb : HasArakelovHeightBound B₁.degree B₂.degree φ.toLinearMap C := by
    rw [hasArakelovHeightBound_iff_of_injective φ.injective]
    intro U hU
    have hrk_eq : Module.finrank K (U.map φ.toLinearMap) = Module.finrank K U :=
      finrank_map_of_injective φ.injective U
    have hmap_twist :
        (U.map φ.toLinearMap).map B₂.twist.toLinearMap = U.map B₁.twist.toLinearMap := by
      rw [← Submodule.map_comp]; congr 1; ext x; simp [φ]
    have h1 := B₁.abs_degree_sub_shift_add_subspaceLogHeight_le U
    have h2 := B₂.abs_degree_sub_shift_add_subspaceLogHeight_le (U.map φ.toLinearMap)
    rw [hmap_twist, hrk_eq] at h2
    have h1_le := (abs_le.mp h1).2
    have h2_ge := (abs_le.mp h2).1
    have hrk_ge1 : (1 : ℝ) ≤ (Module.finrank K U : ℝ) := by
      exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
    have hwnn : 0 ≤ (B₁.weightEnvelope + B₂.weightEnvelope) / (Module.finrank ℚ K : ℝ) :=
      div_nonneg (add_nonneg B₁.weightEnvelope_nonneg B₂.weightEnvelope_nonneg) hd_pos.le
    have hmul : (B₁.weightEnvelope + B₂.weightEnvelope) / (Module.finrank ℚ K : ℝ) ≤
        (Module.finrank K U : ℝ) *
          ((B₁.weightEnvelope + B₂.weightEnvelope) / (Module.finrank ℚ K : ℝ)) :=
      le_mul_of_one_le_left hwnn hrk_ge1
    have hadd_div : B₁.weightEnvelope / (Module.finrank ℚ K : ℝ) +
        B₂.weightEnvelope / (Module.finrank ℚ K : ℝ) =
        (B₁.weightEnvelope + B₂.weightEnvelope) / (Module.finrank ℚ K : ℝ) := (add_div _ _ _).symm
    dsimp only [C]; nlinarith
  exact ⟨hb, (bost_maximalArakelovSlope_le_of_injective φ.injective hb
    (top_ne_bot : (⊤ : Submodule K (ι → K)) ≠ ⊥)).2.2⟩

end AdelicBundleBost

end BostMorphismSlope

/-! ## Section 3: Tensor-Product and Symmetric-Power Slope Subadditivity -/

section TensorSymmetricSlope

/-- Binary Bost–Chen maximal-slope upper envelope `μ₁ + μ₂ + (1/2) log(min(r₁, r₂))`. -/
def tensorMaxSlopeBound (r₁ r₂ : ℕ) (μ₁ μ₂ : ℝ) : ℝ :=
  μ₁ + μ₂ + bostChenBinaryDefect r₁ r₂

/-- Symmetric-power maximal-slope upper envelope `k * μ + ((k - 1) / 2) * log r` (via
`Sym^k E ↪ E^{⊗ k}`). -/
def symPowerMaxSlopeBound (r k : ℕ) (μ : ℝ) : ℝ :=
  (k : ℝ) * μ + tensorPowerDefect r k

/-- Quotient monomial-norm symmetric-power maximal-slope upper envelope
`k * μ + ((k - 1) / 2) * log r + (1 / 2) * log(k!)`. -/
def symQuotMaxSlopeBound (r k : ℕ) (μ : ℝ) : ℝ :=
  symPowerMaxSlopeBound r k μ + (1 / 2 : ℝ) * Real.log (k.factorial : ℝ)

/-- Rank-one left zero-defect simplification of `tensorMaxSlopeBound`. -/
@[simp]
lemma tensorMaxSlopeBound_one_left (r₂ : ℕ) (μ₁ μ₂ : ℝ) :
    tensorMaxSlopeBound 1 r₂ μ₁ μ₂ = μ₁ + μ₂ := by
  simp only [tensorMaxSlopeBound, bostChenBinaryDefect_one_left, add_zero]

/-- Rank-one right zero-defect simplification of `tensorMaxSlopeBound`. -/
@[simp]
lemma tensorMaxSlopeBound_one_right (r₁ : ℕ) (μ₁ μ₂ : ℝ) :
    tensorMaxSlopeBound r₁ 1 μ₁ μ₂ = μ₁ + μ₂ := by
  simp only [tensorMaxSlopeBound, bostChenBinaryDefect_one_right, add_zero]

/-- First symmetric power leaves the maximal-slope envelope unchanged. -/
@[simp]
lemma symPowerMaxSlopeBound_one (r : ℕ) (μ : ℝ) : symPowerMaxSlopeBound r 1 μ = μ := by
  simp only [symPowerMaxSlopeBound, Nat.cast_one, one_mul, tensorPowerDefect_one_right, add_zero]

/-- First quotient symmetric power leaves the maximal-slope envelope unchanged. -/
@[simp]
lemma symQuotMaxSlopeBound_one (r : ℕ) (μ : ℝ) : symQuotMaxSlopeBound r 1 μ = μ := by
  simp only [symQuotMaxSlopeBound, symPowerMaxSlopeBound_one, Nat.factorial_one, Nat.cast_one,
    Real.log_one, mul_zero, add_zero]

private lemma tensorPowerDefect_eq (r k : ℕ) :
    tensorPowerDefect r k = ((k - 1 : ℝ) / 2) * Real.log (r : ℝ) := rfl

/-- Symmetry and rank-one zero-defect exactness of `tensorMaxSlopeBound`. -/
theorem tensorMaxSlopeBound_basic (r₁ r₂ : ℕ) (μ₁ μ₂ : ℝ) :
    tensorMaxSlopeBound r₁ r₂ μ₁ μ₂ = tensorMaxSlopeBound r₂ r₁ μ₂ μ₁ ∧
      tensorMaxSlopeBound 1 r₂ μ₁ μ₂ = μ₁ + μ₂ ∧
      tensorMaxSlopeBound r₁ 1 μ₁ μ₂ = μ₁ + μ₂ := by
  refine ⟨?_, tensorMaxSlopeBound_one_left r₂ μ₁ μ₂, tensorMaxSlopeBound_one_right r₁ μ₁ μ₂⟩
  simp only [tensorMaxSlopeBound, bostChenBinaryDefect_comm r₁ r₂]; ring

/-- **Exact Subadditivity Law for `tensorPowerDefect` and `symPowerMaxSlopeBound`**:
for every `r k₁ k₂ : ℕ` and `μ : ℝ`:
`tensorPowerDefect r (k₁ + k₂) = tensorPowerDefect r k₁ + tensorPowerDefect r k₂ + (1/2) log r`
and
`symPowerMaxSlopeBound r (k₁ + k₂) μ = symPowerMaxSlopeBound r k₁ μ + symPowerMaxSlopeBound r k₂ μ
+ (1/2) log r`. -/
theorem symPowerMaxSlopeBound_add_eq (r k₁ k₂ : ℕ) (μ : ℝ) :
    tensorPowerDefect r (k₁ + k₂) =
        tensorPowerDefect r k₁ + tensorPowerDefect r k₂ + (1 / 2 : ℝ) * Real.log (r : ℝ) ∧
      symPowerMaxSlopeBound r (k₁ + k₂) μ =
        symPowerMaxSlopeBound r k₁ μ + symPowerMaxSlopeBound r k₂ μ +
          (1 / 2 : ℝ) * Real.log (r : ℝ) := by
  have hdef : tensorPowerDefect r (k₁ + k₂) =
      tensorPowerDefect r k₁ + tensorPowerDefect r k₂ + (1 / 2 : ℝ) * Real.log (r : ℝ) := by
    rw [tensorPowerDefect_eq, tensorPowerDefect_eq, tensorPowerDefect_eq, Nat.cast_add]; ring
  refine ⟨hdef, ?_⟩
  simp only [symPowerMaxSlopeBound, hdef, Nat.cast_add]; ring

/-- **Bost–Chen Symmetric-Power Subbundle Slope Subadditivity** (`Sym^k E ↪ E^{⊗ k}`):
if a tower of tensor-power bundles `(E^{⊗ j}, dT j)` satisfies the Bost–Chen binary defect
recurrence and `ι_sym : S →ₗ[K] T_k` is an injective height-bounded embedding with logarithmic
operator norm `≤ C` (with `C = 0` for the canonical isometric embedding `Sym^k E ↪ E^{⊗ k}`),
then for every `1 ≤ k`,
`maximalArakelovSlope dS ⊤ ≤ symPowerMaxSlopeBound r k (maximalArakelovSlope (dT 1) ⊤) + C`. -/
theorem bost_symPower_maxSlope_le_of_tensor_embedding {K S : Type*} [DivisionRing K]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S] [Nontrivial S]
    {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)]
    [∀ j, FiniteDimensional K (T j)]
    {dS : Submodule K S → ℝ} [Submodule.IsArakelovDegree dS]
    {dT : ∀ j, Submodule K (T j) → ℝ} [∀ j, Submodule.IsArakelovDegree (dT j)]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hrec : ∀ j : ℕ, 1 ≤ j →
      Submodule.maximalArakelovSlope (dT (j + 1)) ⊤ ≤
        Submodule.maximalArakelovSlope (dT 1) ⊤ + Submodule.maximalArakelovSlope (dT j) ⊤ +
          bostChenBinaryDefect r (r ^ j))
    {ι_sym : S →ₗ[K] T k} (hinj : Function.Injective ι_sym) {C : ℝ}
    (hb : HasArakelovHeightBound dS (dT k) ι_sym C) :
    Submodule.maximalArakelovSlope dS ⊤ ≤
      symPowerMaxSlopeBound r k (Submodule.maximalArakelovSlope (dT 1) ⊤) + C := by
  have h1 := (bost_maximalArakelovSlope_le_of_injective hinj hb
    (top_ne_bot : (⊤ : Submodule K S) ≠ ⊥)).2.2
  have h2 := iterated_tensor_power_slope_le hr
    (fun j ↦ Submodule.maximalArakelovSlope (dT j) ⊤) hrec hk
  simp only [symPowerMaxSlopeBound]; linarith

/-- **Quotient Monomial-Norm Symmetric-Power Slope Bound**:
combining `bost_symPower_maxSlope_le_of_tensor_embedding` with the exact `(1/2) log(k!)`
subbundle-to-quotient metric distortion `log_symMonomialNorm_sub_log_tensorL2Norm_bounds`,
any height-`(1/2) log(k!)` comparison map yields `maximalArakelovSlope dQ ⊤ ≤
symQuotMaxSlopeBound r k (maximalArakelovSlope (dT 1) ⊤)`. -/
theorem bost_symQuot_maxSlope_le_of_tensor_embedding {K Q : Type*} [DivisionRing K]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q] [Nontrivial Q]
    {T : ℕ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module K (T j)]
    [∀ j, FiniteDimensional K (T j)]
    {dQ : Submodule K Q → ℝ} [Submodule.IsArakelovDegree dQ]
    {dT : ∀ j, Submodule K (T j) → ℝ} [∀ j, Submodule.IsArakelovDegree (dT j)]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hrec : ∀ j : ℕ, 1 ≤ j →
      Submodule.maximalArakelovSlope (dT (j + 1)) ⊤ ≤
        Submodule.maximalArakelovSlope (dT 1) ⊤ + Submodule.maximalArakelovSlope (dT j) ⊤ +
          bostChenBinaryDefect r (r ^ j))
    {ι_q : Q →ₗ[K] T k} (hinj : Function.Injective ι_q)
    (hb : HasArakelovHeightBound dQ (dT k) ι_q ((1 / 2 : ℝ) * Real.log (k.factorial : ℝ))) :
    Submodule.maximalArakelovSlope dQ ⊤ ≤
      symQuotMaxSlopeBound r k (Submodule.maximalArakelovSlope (dT 1) ⊤) :=
  bost_symPower_maxSlope_le_of_tensor_embedding hr hk hrec hinj hb

end TensorSymmetricSlope

/-! ## Section 4: Iterated Morphism Chains, Evaluation Filtrations, & Concrete Witnesses -/

section IteratedChain

variable {K : Type*} [DivisionRing K]

/-- Iterated composition `φ_{m-1} ∘ ⋯ ∘ φ_0 : E 0 →ₗ[K] E (Fin.last m)` along a chain of `m`
linear maps. -/
def chainComp : ∀ {m : ℕ} {E : Fin (m + 1) → Type*} [∀ i, AddCommGroup (E i)]
    [∀ i, Module K (E i)] (_φ : ∀ i : Fin m, E i.castSucc →ₗ[K] E i.succ),
    E 0 →ₗ[K] E (Fin.last m)
  | 0, _, _, _, _ => LinearMap.id
  | m + 1, E, _, _, φ =>
      (φ (Fin.last m)).comp
        (chainComp (E := fun i : Fin (m + 1) ↦ E i.castSucc) (fun i ↦ φ i.castSucc))

/-- Empty chain composition (`m = 0`) is the identity map. -/
@[simp]
lemma chainComp_zero {E : Fin 1 → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (φ : ∀ i : Fin 0, E i.castSucc →ₗ[K] E i.succ) :
    chainComp φ = LinearMap.id := by unfold chainComp; rfl

/-- **Iterated Morphism Chain Bost Slope & Arakelov Degree Bound**:
for any chain of `m` injective height-bounded linear maps `φ i : E i.castSucc →ₗ[K] E i.succ`
with height bounds `h i`, the composite `chainComp φ : E 0 →ₗ[K] E (Fin.last m)` is injective,
satisfies `HasArakelovHeightBound (d 0) (d (Fin.last m)) (chainComp φ) (∑ i, h i)`, and for every
nonzero `W ≤ E 0`:
1. `maximalArakelovSlope (d 0) W ≤ maximalArakelovSlope (d (Fin.last m)) (W.map (chainComp φ)) +
   ∑ i, h i`,
2. `d 0 W ≤ finrank K W * (maximalArakelovSlope (d (Fin.last m)) ⊤ + ∑ i, h i)`. -/
theorem bost_iterated_chain_degree_and_maxSlope_le :
    ∀ {m : ℕ} {E : Fin (m + 1) → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
      [∀ i, FiniteDimensional K (E i)]
      {d : ∀ i, Submodule K (E i) → ℝ} [∀ i, Submodule.IsArakelovDegree (d i)]
      (φ : ∀ i : Fin m, E i.castSucc →ₗ[K] E i.succ)
      (h : Fin m → ℝ),
      (∀ i : Fin m, Function.Injective (φ i)) →
      (∀ i : Fin m, HasArakelovHeightBound (d i.castSucc) (d i.succ) (φ i) (h i)) →
      Function.Injective (chainComp φ) ∧
        HasArakelovHeightBound (d 0) (d (Fin.last m)) (chainComp φ) (∑ i : Fin m, h i) ∧
        (∀ W : Submodule K (E 0), W ≠ ⊥ →
          Submodule.maximalArakelovSlope (d 0) W ≤
            Submodule.maximalArakelovSlope (d (Fin.last m)) (W.map (chainComp φ)) +
              ∑ i : Fin m, h i) ∧
        (∀ W : Submodule K (E 0),
          d 0 W ≤ (Module.finrank K W : ℝ) *
            (Submodule.maximalArakelovSlope (d (Fin.last m)) ⊤ + ∑ i : Fin m, h i))
  | 0, E, _, _, _, d, _, φ, h, _, _ => by
      have hb : HasArakelovHeightBound (d 0) (d (Fin.last 0)) (chainComp φ) (∑ i : Fin 0, h i) := by
        rw [hasArakelovHeightBound_iff_of_injective Function.injective_id]
        intro U _; simp [chainComp]
      refine ⟨Function.injective_id, hb, fun W _ ↦ by simp [chainComp], fun W ↦ ?_⟩
      by_cases hW : W = ⊥
      · subst hW; simp [Submodule.IsArakelovDegree.map_bot (d := d 0)]
      · have hle := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d 0) hW le_top
        rw [Submodule.arakelovSlope_def, div_le_iff₀ (finrank_pos_of_ne_bot hW), mul_comm] at hle
        simpa [Fin.last_zero] using hle
  | m + 1, E, _, _, _, d, _, φ, h, hinj, hb => by
      obtain ⟨hinj_prev, hb_prev, -, -⟩ := bost_iterated_chain_degree_and_maxSlope_le
        (E := fun i : Fin (m + 1) ↦ E i.castSucc) (d := fun i ↦ d i.castSucc)
        (fun i ↦ φ i.castSucc) (fun i ↦ h i.castSucc)
        (fun i ↦ hinj i.castSucc) (fun i ↦ hb i.castSucc)
      have hinj_all : Function.Injective (chainComp φ) :=
        (hinj (Fin.last m)).comp hinj_prev
      have hb_all : HasArakelovHeightBound (d 0) (d (Fin.last (m + 1))) (chainComp φ)
          (∑ i : Fin (m + 1), h i) := by
        rw [hasArakelovHeightBound_iff_of_injective hinj_all]
        intro U hU
        have h1 := (hasArakelovHeightBound_iff_of_injective hinj_prev _).mp hb_prev U hU
        let prevMap := chainComp (E := fun i : Fin (m + 1) ↦ E i.castSucc) fun i ↦ φ i.castSucc
        let U' : Submodule K (E (Fin.last m).castSucc) := U.map prevMap
        have hU'_ne : U' ≠ ⊥ := fun h0 ↦ hU <| eq_bot_iff.mpr fun x hx ↦
          (Submodule.mem_bot K).mpr (hinj_prev (by
            have hmem : prevMap x ∈ (⊥ : Submodule K _) := by
              rw [← h0]; exact Submodule.mem_map_of_mem hx
            exact ((Submodule.mem_bot K).mp hmem).trans (map_zero prevMap).symm))
        have h2 := (hasArakelovHeightBound_iff_of_injective (hinj (Fin.last m)) _).mp
          (hb (Fin.last m)) U' hU'_ne
        have hrk : Module.finrank K U' = Module.finrank K U :=
          finrank_map_of_injective hinj_prev U
        have hmap : U.map (chainComp φ) = U'.map (φ (Fin.last m)) := by
          ext y
          simp only [chainComp, U', prevMap, Submodule.mem_map]
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨prevMap x, ⟨x, hx, rfl⟩, hxy⟩,
            fun ⟨z, ⟨x, hx, hxz⟩, hzy⟩ ↦ ⟨x, hx, by
              change φ (Fin.last m) (prevMap x) = y
              rw [hxz, hzy]⟩⟩
        have h1' : d 0 U ≤ d (Fin.last m).castSucc U' +
            (Module.finrank K U : ℝ) * ∑ i : Fin m, h i.castSucc := h1
        have h2' : d (Fin.last m).castSucc U' ≤ d (Fin.last (m + 1)) (U'.map (φ (Fin.last m))) +
            (Module.finrank K U' : ℝ) * h (Fin.last m) := h2
        rw [hmap, Fin.sum_univ_castSucc, mul_add]
        rw [hrk] at h2'; linarith
      refine ⟨hinj_all, hb_all, fun W hW ↦
        (bost_maximalArakelovSlope_le_of_injective hinj_all hb_all hW).2.1, fun W ↦ ?_⟩
      by_cases hW : W = ⊥
      · subst hW; simp [Submodule.IsArakelovDegree.map_bot (d := d 0)]
      · have hle := (bost_maximalArakelovSlope_le_of_injective hinj_all hb_all hW).2.2
        have hW_le := Submodule.arakelovSlope_le_maximalArakelovSlope (d := d 0) hW le_rfl
        rw [Submodule.arakelovSlope_def, div_le_iff₀ (finrank_pos_of_ne_bot hW), mul_comm] at hW_le
        exact hW_le.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- **Iterated Endomorphism Power Slope & Degree Bound**:
for an injective endomorphism `φ : E →ₗ[K] E` with `HasArakelovHeightBound dE dE φ C`, every
iterate `φ ^ m` satisfies `HasArakelovHeightBound dE dE (φ ^ m) (m * C)` and
`maximalArakelovSlope dE W ≤ maximalArakelovSlope dE (W.map (φ ^ m)) + m * C`. -/
theorem bost_iterated_endomorphism_maxSlope_le {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {dE : Submodule K E → ℝ} [Submodule.IsArakelovDegree dE]
    {φ : E →ₗ[K] E} (hinj : Function.Injective φ) {C : ℝ}
    (hb : HasArakelovHeightBound dE dE φ C) (m : ℕ) :
    HasArakelovHeightBound dE dE (φ ^ m) ((m : ℝ) * C) ∧
      ∀ W : Submodule K E, W ≠ ⊥ →
        Submodule.maximalArakelovSlope dE W ≤
          Submodule.maximalArakelovSlope dE (W.map (φ ^ m)) + (m : ℝ) * C := by
  have hchain := bost_iterated_chain_degree_and_maxSlope_le (m := m) (E := fun _ ↦ E)
    (d := fun _ ↦ dE) (fun _ ↦ φ) (fun _ ↦ C) (fun _ ↦ hinj) (fun _ ↦ hb)
  have heq : ∀ k : ℕ, chainComp (K := K) (m := k) (E := fun _ ↦ E) (fun _ ↦ φ) = φ ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      change φ.comp (chainComp (K := K) (m := k) (E := fun _ ↦ E) (fun _ ↦ φ)) = φ ^ (k + 1)
      rw [ih, pow_succ']; rfl
  rw [heq m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hchain
  exact ⟨hchain.2.1, hchain.2.2.1⟩

/-- **Bost's Filtration-Evaluation Degree Bound** (Bost 1996, Prop. 4.3):
given a decreasing filtration `⊤ = F 0 ≥ F 1 ≥ ⋯ ≥ F m = ⊥` of `E` and evaluation maps
`φ i : E →ₗ[K] G i` with `F i.succ ≤ LinearMap.ker (φ i)` such that whenever
`F i.succ < F i.castSucc` the degree drop `dE (F i.castSucc) - dE (F i.succ)` is bounded by
`dG i ((F i.castSucc).map (φ i)) + (finrank (F i.castSucc) - finrank (F i.succ)) * h i`
and `finrank ((F i.castSucc).map (φ i)) = finrank (F i.castSucc) - finrank (F i.succ)`,
then:
`dE ⊤ ≤ ∑ i : Fin m, (finrank (F i.castSucc) - finrank (F i.succ)) *
  (maximalArakelovSlope (dG i) ⊤ + h i)`. -/
theorem bost_evaluation_filtration_degree_le {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {dE : Submodule K E → ℝ} [Submodule.IsArakelovDegree dE]
    {m : ℕ} {F : Fin (m + 1) → Submodule K E} (hF0 : F 0 = ⊤) (hFm : F (Fin.last m) = ⊥)
    (hanti : Antitone F)
    {G : Fin m → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module K (G i)]
    [∀ i, FiniteDimensional K (G i)]
    {dG : ∀ i, Submodule K (G i) → ℝ} [∀ i, Submodule.IsArakelovDegree (dG i)]
    (φ : ∀ i : Fin m, E →ₗ[K] G i) (h : Fin m → ℝ)
    (hstep : ∀ i : Fin m, F i.succ < F i.castSucc →
      dE (F i.castSucc) - dE (F i.succ) ≤
        dG i ((F i.castSucc).map (φ i)) +
          ((Module.finrank K (F i.castSucc) : ℝ) - (Module.finrank K (F i.succ) : ℝ)) * h i ∧
      Module.finrank K ((F i.castSucc).map (φ i)) =
        Module.finrank K (F i.castSucc) - Module.finrank K (F i.succ)) :
    dE ⊤ ≤ ∑ i : Fin m,
      ((Module.finrank K (F i.castSucc) : ℝ) - (Module.finrank K (F i.succ) : ℝ)) *
        (Submodule.maximalArakelovSlope (dG i) ⊤ + h i) := by
  have htele : dE ⊤ = ∑ i : Fin m, (dE (F i.castSucc) - dE (F i.succ)) := by
    have ht : ∀ (n : ℕ) (g : Fin (n + 1) → ℝ),
        ∑ i : Fin n, (g i.castSucc - g i.succ) = g 0 - g (Fin.last n) := by
      intro n; induction n with
      | zero => intro g; simp
      | succ n ih =>
        intro g; rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
        rw [ih (fun j ↦ g j.castSucc)]; simp [Fin.succ_last, Fin.castSucc_zero]
    rw [ht m (fun j ↦ dE (F j)), hF0, hFm, Submodule.IsArakelovDegree.map_bot (d := dE), sub_zero]
  rw [htele]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle_sub : F i.succ ≤ F i.castSucc := hanti (Fin.castSucc_lt_succ (i := i)).le
  rcases eq_or_lt_of_le hle_sub with hEq | hlt
  · rw [hEq, sub_self, sub_self, zero_mul]
  · obtain ⟨hdeg, hrk⟩ := hstep i hlt
    have hmap_ne : (F i.castSucc).map (φ i) ≠ ⊥ := by
      apply Submodule.one_le_finrank_iff.mp
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have hG_le := Submodule.arakelovSlope_le_maximalArakelovSlope (d := dG i) hmap_ne le_top
    rw [Submodule.arakelovSlope_def, div_le_iff₀ (finrank_pos_of_ne_bot hmap_ne)] at hG_le
    have hrk_real : (Module.finrank K ((F i.castSucc).map (φ i)) : ℝ) =
        (Module.finrank K (F i.castSucc) : ℝ) - (Module.finrank K (F i.succ) : ℝ) := by
      rw [hrk, Nat.cast_sub (Submodule.finrank_mono hle_sub)]
    rw [hrk_real] at hG_le
    linarith

end IteratedChain

/-! ## Section 5: Concrete Unconditional Non-Vacuity, Sharpness, & Vanishing Witnesses -/

section Witness

private lemma diag_det_two (a b : ℝ) : (Matrix.diagonal ![a, b]).det = a * b := by
  simp [Matrix.det_diagonal, Fin.prod_univ_two]

/-- Concrete witness 1: Bost's slope inequality on Euclidean vector bundles `E = diag(1, 2)` and
`F = diag(1, 1)` over `Spec ℤ` with integral morphism `A = diag(2, 1)` (`HasBundleOpNormBound` at
`C = 2`), verifying exact `E.maxSlope ≤ F.maxSlope + Real.log 2` unconditionally. -/
private example :
    let E : FramedLattice (Fin 2) := ⟨Matrix.diagonal ![(1 : ℝ), 2],
      by rw [diag_det_two]; norm_num⟩
    let F : FramedLattice (Fin 2) := ⟨1, by simp⟩
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![(2 : ℤ), 1]
    Function.Injective (intMatrixRatMap A) ∧
      HasBundleOpNormBound E F A 2 ∧
      E.maxSlope ≤ F.maxSlope + Real.log 2 := by
  intro E F A
  have hinj : Function.Injective (intMatrixRatMap A) := fun x y hxy ↦ by
    ext i; have hi := congrFun hxy i
    fin_cases i
    · change x 0 = y 0
      have : (2 : ℚ) * x 0 = 2 * y 0 := by
        simpa [intMatrixRatMap, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
      linarith
    · simpa [intMatrixRatMap, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi
  have hC : HasBundleOpNormBound E F A 2 := by
    refine ⟨by norm_num, fun x ↦ ?_⟩
    simp only [E, F, A, Fin.sum_univ_two, Matrix.one_mulVec, Matrix.mulVec_diagonal,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, Int.cast_zero,
      zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_ofNat, Int.cast_one, one_mul]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact ⟨hinj, hC, bost_framedLattice_maxSlope_le_of_injective E F hinj hC⟩

/-- Concrete witness 2: Bost's vanishing theorem on Euclidean vector bundles over `Spec ℤ`:
for `E = diag(1/4, 1/4)` (`minimalArakelovSlope E.degree ⊤ = Real.log 4`) and `F = diag(1, 1)`
(`F.maxSlope = 0`), every integral morphism `A : Matrix (Fin 2) (Fin 2) ℤ` with Euclidean bundle
operator norm `≤ 2` (`Real.log 2 < Real.log 4`) is forced to vanish (`A = 0`). -/
private example :
    let E : FramedLattice (Fin 2) := ⟨Matrix.diagonal ![(4⁻¹ : ℝ), 4⁻¹],
      by rw [diag_det_two]; norm_num⟩
    let F : FramedLattice (Fin 2) := ⟨1, by simp⟩
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ, HasBundleOpNormBound E F A 2 → A = 0 := by
  intro E F A hC
  have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice E
  have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice F
  have hF_max : F.maxSlope = 0 :=
    Arakelov.SymmetricTensorSlope.maxSlope_trivialFramedLattice (ι := Fin 2)
  have hE_scale : E = (trivialFramedLattice (Fin 2)).scale (4⁻¹ : ℝ) (by norm_num) := by
    ext i j
    change E.frame i j = (4⁻¹ : ℝ) * (trivialFramedLattice (Fin 2)).frame i j
    simp only [E, trivialFramedLattice_frame]
    fin_cases i <;> fin_cases j <;> simp
  have hE_deg : ∀ U : Submodule ℚ (Fin 2 → ℚ),
      E.degree U = (trivialFramedLattice (Fin 2)).degree U +
        Real.log 4 * (Module.finrank ℚ U : ℝ) := fun U ↦ by
    rw [hE_scale, FramedLattice.degree_scale, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹),
      Real.log_inv]
    ring
  have hE_eq : E.degree = Submodule.rankShiftDegree (trivialFramedLattice (Fin 2)).degree
      (Real.log 4) := funext fun U ↦ by
    rw [hE_deg U, Submodule.rankShiftDegree_def, mul_comm]
  have hE_min : minimalArakelovSlope E.degree ⊤ = Real.log 4 := by
    have := Arakelov.SymmetricTensorSlope.instIsArakelovDegreeFramedLattice
      (trivialFramedLattice (Fin 2))
    rw [hE_eq, minimalArakelovSlope_rankShiftDegree (Real.log 4)
      (top_ne_bot : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥)]
    have hsemi := Arakelov.SymmetricTensorSlope.isSlopeSemistable_trivialFramedLattice (ι := Fin 2)
    have hmin0 := (isSlopeSemistable_iff_minimalArakelovSlope_eq
      (d := (trivialFramedLattice (Fin 2)).degree)
      (top_ne_bot : (⊤ : Submodule ℚ (Fin 2 → ℚ)) ≠ ⊥)).1.mp hsemi
    have hslope0 : (trivialFramedLattice (Fin 2)).slope = 0 :=
      Arakelov.SymmetricTensorSlope.slope_trivialFramedLattice (ι := Fin 2)
    rw [hmin0]; change (trivialFramedLattice (Fin 2)).slope + Real.log 4 = Real.log 4
    rw [hslope0, zero_add]
  refine bost_framedLattice_vanishing_of_minSlope_gt E F hC ?_
  rw [hF_max, zero_add, hE_min]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Concrete witness 3: exact symmetric-power combinatorics and Bost–Chen defect at `r = 2, k = 3`.
-/
private example :
    symRank 2 3 = 4 ∧
      symDegreeCoeff 2 3 = 6 ∧
      tensorPowerDefect 2 3 = Real.log 2 ∧
      symPowerMaxSlopeBound 2 3 1 = 3 + Real.log 2 := by
  refine ⟨by decide, by decide, tensorPowerDefect_two_three, ?_⟩
  rw [symPowerMaxSlopeBound, tensorPowerDefect_two_three]; norm_num

end Witness

end PaperLib.BostSlopeHeight
