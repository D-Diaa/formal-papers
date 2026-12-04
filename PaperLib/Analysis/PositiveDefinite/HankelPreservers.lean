module

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Low-Rank Hankel Entrywise Positivity Preservers (BGKP Theorem)

This module establishes the Belton–Guillot–Khare–Putinar (BGKP) characterization of entrywise
positivity preservers on open symmetric intervals `(-ρ, ρ)` via low-rank Hankel matrices,
together with its shifted real-analyticity corollary, completely under standard Lean axioms.

## Main declarations

* `Matrix.IsHankel`, `Matrix.isHankel_def`, `Matrix.isHankel_iff`, `Matrix.isHankel_hankel`,
  `Matrix.isHankel_of_fin_two`: Hankel matrix predicate and `2 × 2` symmetric characterization.
* `Matrix.PreservesPosSemidefOn`, `Matrix.preservesPosSemidefOn_def`,
  `Matrix.preservesPosSemidefOn_iff`: entrywise positivity preservation on a set.
* `Matrix.PreservesPosSemidefOnHankelRankLe`, `Matrix.preservesPosSemidefOnHankelRankLe_def`,
  `Matrix.preservesPosSemidefOnHankelRankLe_iff`, `.mono_rank`,
  `Matrix.PreservesPosSemidefOn.preservesPosSemidefOnHankelRankLe`: rank-bounded Hankel
  positivity preservation.
* `Matrix.preservesPosSemidefOn_of_hasSum_nonneg`: sufficiency of a nonnegative power series.
* `Matrix.hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_two`,
  `Matrix.hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_three`,
  `Matrix.bgkp_hankel_positivity_preservers_tfae`: BGKP equivalence on `(-ρ, ρ)`.
* `Matrix.analyticAt_of_preservesPosSemidefOnHankelRankLe_shift`: shifted analyticity corollary.
* `Matrix.preservesPosSemidefOn_exp`, `Matrix.not_preservesPosSemidefOnHankelRankLe_abs`:
  non-vacuity (`Real.exp`) and sharpness (`fun x ↦ |x|`) witnesses.
-/

public section

noncomputable section

namespace Matrix

open Filter MeasureTheory Set
open scoped Convolution ContDiff ENNReal Matrix Topology

/-! ### 1. Hankel and Positivity-Preserver Predicates -/

section Predicates

/-- A square `n × n` matrix is *Hankel* if it equals `PaperLib.Matrix.hankel n n b` for some
sequence `b : ℕ → R`. -/
def IsHankel {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ b : ℕ → R, A = PaperLib.Matrix.hankel n n b

/-- Definitional expansion of `Matrix.IsHankel`. -/
theorem isHankel_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    A.IsHankel = ∃ b : ℕ → R, A = PaperLib.Matrix.hankel n n b := by rfl

/-- Characterization of `Matrix.IsHankel`. -/
@[simp, grind =]
theorem isHankel_iff {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    A.IsHankel ↔ ∃ b : ℕ → R, A = PaperLib.Matrix.hankel n n b := by rfl

/-- Every matrix constructed via `PaperLib.Matrix.hankel n n b` is Hankel. -/
theorem isHankel_hankel {n : ℕ} {R : Type*} (b : ℕ → R) :
    (PaperLib.Matrix.hankel n n b).IsHankel := ⟨b, rfl⟩

/-- Every `2 × 2` symmetric matrix is Hankel. -/
theorem isHankel_of_fin_two {R : Type*} {A : Matrix (Fin 2) (Fin 2) R} (hA : A.IsSymm) :
    A.IsHankel := by
  refine ⟨fun k ↦ match k with | 0 => A 0 0 | 1 => A 0 1 | _ => A 1 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact (hA.apply 1 0).symm

/-- Entrywise positivity preservation of `F : ℝ → ℝ` on all real PSD matrices with entries
in `I`. -/
def PreservesPosSemidefOn (F : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → (∀ i j, A i j ∈ I) → (A.map F).PosSemidef

/-- Definitional expansion of `Matrix.PreservesPosSemidefOn`. -/
theorem preservesPosSemidefOn_def (F : ℝ → ℝ) (I : Set ℝ) :
    PreservesPosSemidefOn F I =
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        A.PosSemidef → (∀ i j, A i j ∈ I) → (A.map F).PosSemidef := by rfl

/-- Characterization of `Matrix.PreservesPosSemidefOn`. -/
@[simp, grind =]
theorem preservesPosSemidefOn_iff {F : ℝ → ℝ} {I : Set ℝ} :
    PreservesPosSemidefOn F I ↔
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        A.PosSemidef → (∀ i j, A i j ∈ I) → (A.map F).PosSemidef := by rfl

/-- Entrywise positivity preservation of `F : ℝ → ℝ` on real PSD Hankel matrices of rank `≤ r`
with entries in `I`. -/
def PreservesPosSemidefOnHankelRankLe (F : ℝ → ℝ) (I : Set ℝ) (r : ℕ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → A.IsHankel → A.rank ≤ r → (∀ i j, A i j ∈ I) → (A.map F).PosSemidef

/-- Definitional expansion of `Matrix.PreservesPosSemidefOnHankelRankLe`. -/
theorem preservesPosSemidefOnHankelRankLe_def (F : ℝ → ℝ) (I : Set ℝ) (r : ℕ) :
    PreservesPosSemidefOnHankelRankLe F I r =
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        A.PosSemidef → A.IsHankel → A.rank ≤ r → (∀ i j, A i j ∈ I) →
          (A.map F).PosSemidef := by rfl

/-- Characterization of `Matrix.PreservesPosSemidefOnHankelRankLe`. -/
@[simp, grind =]
theorem preservesPosSemidefOnHankelRankLe_iff {F : ℝ → ℝ} {I : Set ℝ} {r : ℕ} :
    PreservesPosSemidefOnHankelRankLe F I r ↔
      ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
        A.PosSemidef → A.IsHankel → A.rank ≤ r → (∀ i j, A i j ∈ I) →
          (A.map F).PosSemidef := by rfl

/-- Rank-bounded Hankel positivity preservation is antitone in the rank bound `r`. -/
theorem PreservesPosSemidefOnHankelRankLe.mono_rank {F : ℝ → ℝ} {I : Set ℝ} {r₁ r₂ : ℕ}
    (hF : PreservesPosSemidefOnHankelRankLe F I r₂) (hr : r₁ ≤ r₂) :
    PreservesPosSemidefOnHankelRankLe F I r₁ :=
  fun n A hpsd hhank hrank hmem ↦ hF n A hpsd hhank (hrank.trans hr) hmem

/-- Full entrywise positivity preservation on `I` implies rank-`≤ r` Hankel preservation. -/
theorem PreservesPosSemidefOn.preservesPosSemidefOnHankelRankLe {F : ℝ → ℝ} {I : Set ℝ}
    (hF : PreservesPosSemidefOn F I) (r : ℕ) :
    PreservesPosSemidefOnHankelRankLe F I r :=
  fun n A hpsd _ _ hmem ↦ hF n A hpsd hmem

/-- Any function represented on `I` by a convergent power series with nonnegative coefficients
preserves positive semidefiniteness on `I`. -/
theorem preservesPosSemidefOn_of_hasSum_nonneg {F : ℝ → ℝ} {I : Set ℝ} {c : ℕ → ℝ}
    (hc : ∀ m, 0 ≤ c m) (hsum : ∀ x ∈ I, HasSum (fun m ↦ c m * x ^ m) (F x)) :
    PreservesPosSemidefOn F I := by
  intro n A hA hmem
  have hpsd := TauCeti.posSemidef_powerSeriesKernel hc hA
    fun i j ↦ (hsum (A i j) (hmem i j)).summable
  have heq : A.map F = TauCeti.powerSeriesKernel c fun i j ↦ A i j := by
    ext i j; simp only [Matrix.map_apply, TauCeti.powerSeriesKernel_def]
    exact (hsum (A i j) (hmem i j)).tsum_eq.symm
  exact heq ▸ hpsd

end Predicates

/-! ### 2. Quadratic Forms and Hankel Exponential-Sum Helpers -/

section Helpers

private lemma quadForm_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (A *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, v i * v j * A i j := by
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quadForm_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * v j * A i j :=
  (quadForm_eq_sum A v) ▸ hA.dotProduct_mulVec_nonneg v

private lemma posSemidef_of_isSymm_of_quadForm_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsym : A.IsSymm)
    (hquad : ∀ v : Fin n → ℝ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, v i * v j * A i j) :
    A.PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun v ↦ (quadForm_eq_sum A v).symm ▸ hquad v⟩

private lemma quadForm_hankel_expSumSeq {n M : ℕ} (α z : Fin M → ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n,
        v i * v j * PaperLib.Matrix.hankel n n (PaperLib.Matrix.expSumSeq α z) i j =
      ∑ m : Fin M, α m * (∑ i : Fin n, v i * z m ^ i.1) ^ 2 := by
  simp only [PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring

private lemma posSemidef_hankel_expSumSeq {n M : ℕ} {α z : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m) :
    (PaperLib.Matrix.hankel n n (PaperLib.Matrix.expSumSeq α z)).PosSemidef := by
  refine posSemidef_of_isSymm_of_quadForm_nonneg
    (PaperLib.Matrix.hankel_transpose n n _) fun v ↦ ?_
  rw [quadForm_hankel_expSumSeq]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hα m) (sq_nonneg _)

private lemma sq_le_mul_of_posSemidef_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef) :
    M 0 1 ^ 2 ≤ M 0 0 * M 1 1 := by
  have hsym : M 1 0 = M 0 1 := by simpa using hM.isHermitian.apply 0 1
  rcases eq_or_lt_of_le (hM.diag_nonneg (i := 0)) with h0 | hpos
  · have h01 : M 0 1 = 0 := by
      by_contra hne
      have hq := quadForm_nonneg_of_posSemidef hM ![-(M 1 1 + 1) / (2 * M 0 1), 1]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← h0, hsym] at hq
      have heq : -(M 1 1 + 1) / (2 * M 0 1) * 1 * M 0 1 +
          (1 * (-(M 1 1 + 1) / (2 * M 0 1)) * M 0 1 + 1 * 1 * M 1 1) = -1 := by
        field_simp; ring
      linarith
    simp [← h0, h01]
  · have hq := quadForm_nonneg_of_posSemidef hM ![M 0 1, -M 0 0]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      hsym] at hq
    have hid : M 0 1 * M 0 1 * M 0 0 + M 0 1 * -M 0 0 * M 0 1 +
        (-M 0 0 * M 0 1 * M 0 1 + -M 0 0 * -M 0 0 * M 1 1) =
        M 0 0 * (M 0 0 * M 1 1 - M 0 1 ^ 2) := by ring
    linarith [nonneg_of_mul_nonneg_right (hid ▸ hq) hpos]

/-! ### 3. Step 1: Nonnegativity, Monotonicity, and Continuity on `(0, ρ)` -/

private lemma nonneg_of_mem_Ico {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2)
    {x : ℝ} (hx : x ∈ Ico 0 ρ) : 0 ≤ F x := by
  let A := PaperLib.Matrix.hankel 1 1 (PaperLib.Matrix.expSumSeq ![x] ![1])
  have hpsd := hF 1 A (posSemidef_hankel_expSumSeq fun _ ↦ by simpa using hx.1)
    (isHankel_hankel _)
    ((PaperLib.Matrix.rank_hankel_expSumSeq_le 1 1 ![x] ![1]).trans (by decide))
    fun i j ↦ by
      fin_cases i; fin_cases j
      simp only [A, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply,
        Fin.sum_univ_one, Matrix.cons_val_fin_one, Nat.add_zero, pow_zero, mul_one]
      exact ⟨by linarith [hx.1, hρ], hx.2⟩
  simpa [A, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply] using
    hpsd.diag_nonneg (i := 0)

private lemma monotoneOn_Ico {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2) : MonotoneOn F (Ico 0 ρ) := by
  intro x hx y hy hxy
  let α : Fin 2 → ℝ := ![(y + x) / 2, (y - x) / 2]; let z : Fin 2 → ℝ := ![1, -1]
  let A := PaperLib.Matrix.hankel 2 2 (PaperLib.Matrix.expSumSeq α z)
  have hA : ∀ i j : Fin 2, A i j = if i = j then y else x := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [A, α, z, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply,
        Fin.sum_univ_two] <;> ring
  have hpsd := hF 2 A (posSemidef_hankel_expSumSeq fun m ↦ by
    fin_cases m <;> dsimp [α] <;> linarith [hx.1, hy.1, hxy]) (isHankel_hankel _)
    (PaperLib.Matrix.rank_hankel_expSumSeq_le 2 2 α z) fun i j ↦ by
      rw [hA]; split_ifs
      · exact ⟨by linarith [hy.1, hρ], hy.2⟩
      · exact ⟨by linarith [hx.1, hρ], hx.2⟩
  have hq := quadForm_nonneg_of_posSemidef hpsd ![1, -1]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.map_apply, hA, ↓reduceIte] at hq
  norm_num at hq; linarith

private lemma sq_le_mul_exp {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2)
    {u v : ℝ} (hu : Real.exp u < ρ) (hv : Real.exp v < ρ) :
    F (Real.exp ((u + v) / 2)) ^ 2 ≤ F (Real.exp u) * F (Real.exp v) := by
  let α : Fin 1 → ℝ := ![Real.exp u]; let z : Fin 1 → ℝ := ![Real.exp ((v - u) / 2)]
  let A := PaperLib.Matrix.hankel 2 2 (PaperLib.Matrix.expSumSeq α z)
  have hmid_lt : Real.exp ((u + v) / 2) < ρ := by
    rcases le_total u v with h | h
    · exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hv
    · exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hu
  have he01 : Real.exp u * Real.exp ((v - u) / 2) = Real.exp ((u + v) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have he11 : Real.exp u * Real.exp ((v - u) / 2) ^ 2 = Real.exp v := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpsd := hF 2 A (posSemidef_hankel_expSumSeq fun m ↦ by
    fin_cases m; exact (Real.exp_pos u).le) (isHankel_hankel _)
    ((PaperLib.Matrix.rank_hankel_expSumSeq_le 2 2 α z).trans (by decide)) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [A, α, z, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply,
          Fin.sum_univ_one, Matrix.cons_val_fin_one, Nat.zero_add, Nat.add_zero, pow_zero,
          mul_one, pow_one, show (1 : ℕ) + 1 = 2 from rfl, he01, he11]
      · exact ⟨by linarith [Real.exp_pos u, hρ], hu⟩
      · exact ⟨by linarith [Real.exp_pos ((u + v) / 2), hρ], hmid_lt⟩
      · exact ⟨by linarith [Real.exp_pos ((u + v) / 2), hρ], hmid_lt⟩
      · exact ⟨by linarith [Real.exp_pos v, hρ], hv⟩
  simpa [A, α, z, Matrix.map_apply, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply,
    he01, he11] using sq_le_mul_of_posSemidef_two hpsd

private lemma exp_lt_of_lt_log {ρ u : ℝ} (hρ : 0 < ρ) (hu : u < Real.log ρ) : Real.exp u < ρ := by
  simpa [Real.exp_log hρ] using Real.exp_lt_exp.mpr hu

private lemma exp_eq_zero_or_pos {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2) :
    (∀ u ∈ Iio (Real.log ρ), F (Real.exp u) = 0) ∨
      (∀ u ∈ Iio (Real.log ρ), 0 < F (Real.exp u)) := by
  by_cases hpos : ∃ u₁ ∈ Iio (Real.log ρ), 0 < F (Real.exp u₁)
  · right; obtain ⟨u₁, hu₁, hFu₁⟩ := hpos; intro u hu; by_contra hle
    have hnn := nonneg_of_mem_Ico hρ hF ⟨(Real.exp_pos u).le, exp_lt_of_lt_log hρ hu⟩
    let S : Set ℝ := {w ∈ Iio (Real.log ρ) | F (Real.exp w) = 0}
    have hSne : S.Nonempty := ⟨u, hu, le_antisymm (not_lt.mp hle) hnn⟩
    have hS_upper : ∀ w ∈ S, w ≤ u₁ := fun w hw ↦ by
      by_contra hlt
      have hmono := monotoneOn_Ico hρ hF ⟨(Real.exp_pos u₁).le, exp_lt_of_lt_log hρ hu₁⟩
        ⟨(Real.exp_pos w).le, exp_lt_of_lt_log hρ hw.1⟩ (Real.exp_le_exp.mpr (not_le.mp hlt).le)
      linarith [hw.2]
    set c : ℝ := sSup S; have hcu₁ : c ≤ u₁ := csSup_le hSne hS_upper
    set δ : ℝ := (Real.log ρ - c) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr (hcu₁.trans_lt hu₁))
    have hcδ : c + δ < Real.log ρ := by dsimp [δ]; linarith [hcu₁.trans_lt hu₁]
    obtain ⟨a, haS, ha_gt⟩ := (lt_csSup_iff ⟨u₁, hS_upper⟩ hSne).mp (by linarith : c - δ / 2 < c)
    have ha_le : a ≤ c := le_csSup ⟨u₁, hS_upper⟩ haS
    set m : ℝ := (a + (c + δ)) / 2
    have hm_lt : m < Real.log ρ := by dsimp [m]; linarith
    have hm_not : m ∉ S :=
      fun hmS ↦ not_lt_of_ge (le_csSup ⟨u₁, hS_upper⟩ hmS) (by dsimp [m]; linarith)
    have hm_pos : 0 < F (Real.exp m) := lt_of_le_of_ne
      (nonneg_of_mem_Ico hρ hF ⟨(Real.exp_pos m).le, exp_lt_of_lt_log hρ hm_lt⟩)
      fun heq ↦ hm_not ⟨hm_lt, heq.symm⟩
    have hsq := sq_le_mul_exp hρ hF (exp_lt_of_lt_log hρ haS.1) (exp_lt_of_lt_log hρ hcδ)
    rw [haS.2, zero_mul] at hsq; nlinarith [sq_pos_of_pos hm_pos]
  · left; intro u hu; by_contra hne
    have hnn := nonneg_of_mem_Ico hρ hF ⟨(Real.exp_pos u).le, exp_lt_of_lt_log hρ hu⟩
    exact hpos ⟨u, hu, lt_of_le_of_ne hnn (Ne.symm hne)⟩

private lemma dyadic_ineq_of_midpoint {s : Set ℝ} {φ : ℝ → ℝ} (hs : Convex ℝ s)
    (hmid : ∀ u ∈ s, ∀ v ∈ s, φ ((u + v) / 2) ≤ (φ u + φ v) / 2)
    {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (k : ℕ) :
    ∀ j : ℕ, j ≤ 2 ^ k →
      φ ((1 - (j : ℝ) / 2 ^ k) * u + ((j : ℝ) / 2 ^ k) * v) ≤
        (1 - (j : ℝ) / 2 ^ k) * φ u + ((j : ℝ) / 2 ^ k) * φ v := by
  induction k with
  | zero => intro j hj; interval_cases j <;> simp
  | succ k ih =>
    intro j hj; rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m ≤ 2 ^ k := by rw [pow_succ'] at hj; omega
      rw [show ((m + m : ℕ) : ℝ) / 2 ^ (k + 1) = (m : ℝ) / 2 ^ k by push_cast; rw [pow_succ']; ring]
      exact ih m hm
    · have hm0 : m ≤ 2 ^ k := by rw [pow_succ'] at hj; omega
      have hm1 : m + 1 ≤ 2 ^ k := by rw [pow_succ'] at hj; omega
      set t₀ : ℝ := (m : ℝ) / 2 ^ k; set t₁ : ℝ := ((m + 1 : ℕ) : ℝ) / 2 ^ k
      have ht₀ : t₀ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm0) (by positivity)
      have ht₁ : t₁ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm1) (by positivity)
      have hx₀ : (1 - t₀) * u + t₀ * v ∈ s := by
        simpa only [smul_eq_mul] using hs hu hv (sub_nonneg.mpr ht₀) (by positivity) (by ring)
      have hx₁ : (1 - t₁) * u + t₁ * v ∈ s := by
        simpa only [smul_eq_mul] using hs hu hv (sub_nonneg.mpr ht₁) (by positivity) (by ring)
      have hmx : (((1 - t₀) * u + t₀ * v) + ((1 - t₁) * u + t₁ * v)) / 2 =
          (1 - ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) * u +
            (((2 * m + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) * v := by
        dsimp [t₀, t₁]; push_cast; rw [pow_succ']; ring
      have hmr : ((1 - t₀) * φ u + t₀ * φ v + ((1 - t₁) * φ u + t₁ * φ v)) / 2 =
          (1 - ((2 * m + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) * φ u +
            (((2 * m + 1 : ℕ) : ℝ) / 2 ^ (k + 1)) * φ v := by
        dsimp [t₀, t₁]; push_cast; rw [pow_succ']; ring
      rw [← hmx, ← hmr]
      exact (hmid _ hx₀ _ hx₁).trans
        (div_le_div_of_nonneg_right (add_le_add (ih m hm0) (ih (m + 1) hm1)) (by norm_num))

private lemma convexOn_of_monotoneOn_midpoint {s : Set ℝ} {φ : ℝ → ℝ} (hs : Convex ℝ s)
    (hmono : MonotoneOn φ s)
    (hmid : ∀ u ∈ s, ∀ v ∈ s, φ ((u + v) / 2) ≤ (φ u + φ v) / 2) : ConvexOn ℝ s φ := by
  refine ⟨hs, ?_⟩
  suffices h : ∀ u ∈ s, ∀ v ∈ s, u ≤ v → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      φ (a * u + b * v) ≤ a * φ u + b * φ v by
    intro u hu v hv a b ha hb hab; rcases le_total u v with huv | hvu
    · simpa [smul_eq_mul] using h u hu v hv huv a b ha hb hab
    · simpa [smul_eq_mul, add_comm] using h v hv u hu hvu b a hb ha (by linarith)
  intro u hu v hv huv a b ha hb hab; have ha_eq : a = 1 - b := (by linarith); subst ha_eq
  let j : ℕ → ℕ := fun k ↦ min (Nat.floor (b * 2 ^ k) + 1) (2 ^ k)
  have hj_le : ∀ k, j k ≤ 2 ^ k := fun k ↦ min_le_right _ _
  have hb_le : ∀ k, b ≤ (j k : ℝ) / 2 ^ k := fun k ↦ by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total (Nat.floor (b * 2 ^ k) + 1) (2 ^ k) with hmin | hmin
    · simp only [j, min_eq_left hmin]; push_cast; exact (Nat.lt_floor_add_one (b * 2 ^ k)).le
    · simp only [j, min_eq_right hmin]; push_cast
      nlinarith [show (0 : ℝ) < 2 ^ k by positivity, show b ≤ 1 by linarith]
  have hj_bound : ∀ k, (j k : ℝ) / 2 ^ k ≤ b + 1 / 2 ^ k := fun k ↦ by
    have hj1 : (j k : ℝ) ≤ ((Nat.floor (b * 2 ^ k) + 1 : ℕ) : ℝ) := by
      dsimp only [j]; exact_mod_cast min_le_left (Nat.floor (b * 2 ^ k) + 1) (2 ^ k)
    have hj2 : (j k : ℝ) ≤ b * 2 ^ k + 1 :=
      hj1.trans (by push_cast; gcongr; exact Nat.floor_le (by positivity))
    rw [div_le_iff₀ (by positivity)]; linarith [show (b + 1 / 2 ^ k) * 2 ^ k =
      b * 2 ^ k + 1 by field_simp]
  have hpoint : ∀ k, φ ((1 - b) * u + b * v) ≤
      (1 - (j k : ℝ) / 2 ^ k) * φ u + ((j k : ℝ) / 2 ^ k) * φ v := fun k ↦ by
    have ht_le : (j k : ℝ) / 2 ^ k ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hj_le k) (by positivity)
    have hmem_l : (1 - b) * u + b * v ∈ s := by
      simpa only [smul_eq_mul] using hs hu hv ha hb (by linarith)
    have hmem_r : (1 - (j k : ℝ) / 2 ^ k) * u + ((j k : ℝ) / 2 ^ k) * v ∈ s := by
      simpa only [smul_eq_mul] using hs hu hv (sub_nonneg.mpr ht_le) (by positivity) (by ring)
    have hle_pt : (1 - b) * u + b * v ≤ (1 - (j k : ℝ) / 2 ^ k) * u + ((j k : ℝ) / 2 ^ k) * v := by
      have hdiff : ((1 - (j k : ℝ) / 2 ^ k) * u + ((j k : ℝ) / 2 ^ k) * v) -
          ((1 - b) * u + b * v) = ((j k : ℝ) / 2 ^ k - b) * (v - u) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr (hb_le k)) (sub_nonneg.mpr huv)]
    exact (hmono hmem_l hmem_r hle_pt).trans
      (dyadic_ineq_of_midpoint hs hmid hu hv k (j k) (hj_le k))
  have htend_j : Tendsto (fun k ↦ (j k : ℝ) / 2 ^ k) atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hb_le hj_bound
    simpa [one_div, add_zero, inv_pow] using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0))
  exact ge_of_tendsto (((tendsto_const_nhds.sub htend_j).mul_const _).add (htend_j.mul_const _))
    (Eventually.of_forall hpoint)

private lemma continuousOn_Ioo {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2) : ContinuousOn F (Ioo 0 ρ) := by
  rcases exp_eq_zero_or_pos hρ hF with hzero | hpos
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
    simpa [Real.exp_log hx.1] using hzero (Real.log x) (Real.log_lt_log hx.1 hx.2)
  · let φ : ℝ → ℝ := fun u ↦ Real.log (F (Real.exp u))
    have hmono : MonotoneOn φ (Iio (Real.log ρ)) := fun u hu v hv huv ↦
      Real.log_le_log (hpos u hu) <| monotoneOn_Ico hρ hF
        ⟨(Real.exp_pos u).le, exp_lt_of_lt_log hρ hu⟩
        ⟨(Real.exp_pos v).le, exp_lt_of_lt_log hρ hv⟩ (Real.exp_le_exp.mpr huv)
    have hmid : ∀ u ∈ Iio (Real.log ρ), ∀ v ∈ Iio (Real.log ρ),
        φ ((u + v) / 2) ≤ (φ u + φ v) / 2 := fun u hu v hv ↦ by
      have hsq := sq_le_mul_exp hρ hF (exp_lt_of_lt_log hρ hu) (exp_lt_of_lt_log hρ hv)
      have hm_mem : (u + v) / 2 < Real.log ρ := by linarith [mem_Iio.mp hu, mem_Iio.mp hv]
      have hlog := Real.log_le_log (sq_pos_of_pos (hpos ((u + v) / 2) hm_mem)) hsq
      rw [Real.log_pow, Real.log_mul (hpos u hu).ne' (hpos v hv).ne'] at hlog
      dsimp [φ]; linarith
    have hcont_φ :=
      (convexOn_of_monotoneOn_midpoint (convex_Iio _) hmono hmid).continuousOn isOpen_Iio
    have hcont_comp : ContinuousOn (fun x ↦ Real.exp (φ (Real.log x))) (Ioo 0 ρ) :=
      ContinuousOn.rexp (hcont_φ.comp (Real.continuousOn_log.mono fun _ hx ↦ hx.1.ne')
        fun _ hx ↦ Real.log_lt_log hx.1 hx.2)
    refine hcont_comp.congr fun x hx ↦ ?_
    have hx_pos : 0 < F x := by
      simpa [Real.exp_log hx.1] using hpos (Real.log x) (Real.log_lt_log hx.1 hx.2)
    simp [φ, Real.exp_log hx.1, Real.exp_log hx_pos]

/-! ### 4. Step 2: Power Series Representation on `(0, ρ)` via Mollification & Bernstein -/

private lemma summable_abs_of_summable_Ioo {c : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ m, 0 ≤ c m) (hsum : ∀ y ∈ Ioo 0 ρ, Summable fun m ↦ c m * y ^ m)
    {x : ℝ} (hx : x ∈ Ioo (-ρ) ρ) : Summable fun m ↦ c m * x ^ m := by
  set y : ℝ := max |x| (ρ / 2)
  refine Summable.of_norm_bounded (hsum y ⟨lt_of_lt_of_le (half_pos hρ) (le_max_right _ _),
    max_lt (abs_lt.mpr hx) (half_lt_self hρ)⟩) fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc m)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (le_max_left _ _) m) (hc m)

private lemma hasFPowerSeriesOnBall_tsum_of_nonneg {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ m, 0 ≤ c m) (hsum : ∀ x ∈ Ioo (-r) r, Summable fun m ↦ c m * x ^ m) :
    HasFPowerSeriesOnBall (fun x ↦ ∑' m, c m * x ^ m)
      (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal r) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    rcases eq_or_ne s 0 with rfl | hs0
    · exact bot_le
    · have hs_lt : (s : ℝ) < r := by
        rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr] at hs
      refine p.le_radius_of_summable_norm ((hsum (s : ℝ)
        ⟨by linarith [hr, NNReal.coe_nonneg s], hs_lt⟩).congr fun m ↦ ?_)
      simp [p, abs_of_nonneg (hc m)]
  have heq : p.sum = fun x ↦ ∑' m, c m * x ^ m :=
    funext fun x ↦ tsum_congr fun m ↦ by simp [p, smul_eq_mul, mul_comm]
  exact heq ▸ (p.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.mpr hr).trans_le hrad)).mono
    (ENNReal.ofReal_pos.mpr hr) hrad

private lemma analyticOnNhd_tsum_of_nonneg {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ m, 0 ≤ c m) (hsum : ∀ x ∈ Ioo (-r) r, Summable fun m ↦ c m * x ^ m) :
    AnalyticOnNhd ℝ (fun x ↦ ∑' m, c m * x ^ m) (Ioo (-r) r) := by
  have hball_eq : Metric.eball (0 : ℝ) (ENNReal.ofReal r) = Ioo (-r) r := by
    ext x; simp [Metric.eball_ofReal, Metric.mem_ball, abs_lt]
  exact hball_eq ▸ (hasFPowerSeriesOnBall_tsum_of_nonneg hr hc hsum).analyticOnNhd

private lemma iteratedDeriv_nonneg_tsum_of_nonneg {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ m, 0 ≤ c m) (hsum : ∀ x ∈ Ioo (-r) r, Summable fun m ↦ c m * x ^ m) :
    ∀ (k : ℕ) {y : ℝ}, y ∈ Ioo 0 r → 0 ≤ iteratedDeriv k (fun z ↦ ∑' m, c m * z ^ m) y := by
  intro k y hy
  have hy_e : ‖y‖ₑ < ENNReal.ofReal r := by
    rw [Real.eNorm_of_nonneg hy.1.le, ENNReal.ofReal_lt_ofReal_iff hr]; exact hy.2
  rw [(hasFPowerSeriesOnBall_tsum_of_nonneg hr hc hsum).iteratedDeriv_eq_tsum_descFactorial_mul_pow
    hy_e k]
  exact tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc m))
    (pow_nonneg hy.1.le _)

private lemma hasSum_taylor_of_contDiffOn_nonneg {g : ℝ → ℝ} {a b x₀ x : ℝ}
    (hcont : ContDiffOn ℝ (∞ : ℕ∞ω) g (Ioo a b))
    (hnn : ∀ k : ℕ, ∀ t ∈ Ioo a b, 0 ≤ iteratedDeriv k g t)
    (ha : a < x₀) (hx₀ : x₀ < x) (hb : x < b) :
    HasSum (fun k : ℕ ↦ (iteratedDeriv k g x₀ / (k.factorial : ℝ)) * (x - x₀) ^ k) (g x) := by
  set r : ℝ := (x + b) / 2; have hxr : x < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  have hid : ∀ y, x₀ < y → y < b → ∀ N : ℕ,
      g y - ∑ k ∈ Finset.range (N + 1), (iteratedDeriv k g x₀ / (k.factorial : ℝ)) * (y - x₀) ^ k =
        ∫ t in x₀..y, ((y - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t := by
    intro y hxy hyb N
    have hsub : uIcc x₀ y ⊆ Ioo a b := by
      rw [uIcc_of_le hxy.le]; exact fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hyb⟩
    have hle_inf : ((N + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
      by exact_mod_cast (le_top : ((N + 1 : ℕ) : ℕ∞) ≤ ⊤)
    have hrem := taylor_integral_remainder (f := g) (x := y) (x₀ := x₀) (n := N)
      ((hcont.mono hsub).of_le hle_inf)
    have hud := uniqueDiffOn_uIcc hxy.ne
    have hpoly : taylorWithinEval g N (uIcc x₀ y) x₀ y =
        ∑ k ∈ Finset.range (N + 1), (iteratedDeriv k g x₀ / (k.factorial : ℝ)) * (y - x₀) ^ k := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_inf : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
      have hcd := (hcont.contDiffAt (isOpen_Ioo.mem_nhds ⟨ha, hxy.trans hyb⟩)).of_le hk_inf
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd left_mem_uIcc, smul_eq_mul]; ring
    rw [hpoly] at hrem; rw [hrem]
    exact intervalIntegral.integral_congr fun t ht ↦ by
      have hcd := (hcont.contDiffAt (isOpen_Ioo.mem_nhds (hsub ht))).of_le hle_inf
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hud hcd ht]
  have hint : ∀ y, x₀ < y → y < b → ∀ N : ℕ,
      IntervalIntegrable (fun t ↦ ((y - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t)
        volume x₀ y := fun y hxy hyb N ↦ by
    have hle_inf : ((N + 1 : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
      by exact_mod_cast (le_top : ((N + 1 : ℕ) : ℕ∞) ≤ ⊤)
    have hcd_int : ContinuousOn (iteratedDeriv (N + 1) g) (Ioo a b) :=
      (hcont.continuousOn_iteratedDerivWithin hle_inf isOpen_Ioo.uniqueDiffOn).congr
        fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm
    have hmul : ContinuousOn
        (fun t ↦ ((y - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t)
        (Icc x₀ y) :=
      ContinuousOn.mul (by fun_prop)
        (hcd_int.mono fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hyb⟩)
    exact hmul.intervalIntegrable_of_Icc hxy.le
  have hsum_nn : ∀ k : ℕ, 0 ≤ (iteratedDeriv k g x₀ / (k.factorial : ℝ)) * (x - x₀) ^ k := fun k ↦
    mul_nonneg (div_nonneg (hnn k x₀ ⟨ha, hx₀.trans hb⟩) (Nat.cast_nonneg _))
      (pow_nonneg (sub_nonneg.mpr hx₀.le) k)
  rw [hasSum_iff_tendsto_nat_of_nonneg hsum_nn (g x), ← tendsto_add_atTop_iff_nat 1]
  have hq0 : 0 ≤ (x - x₀) / (r - x₀) := div_nonneg (by linarith) (by linarith)
  have hq1 : (x - x₀) / (r - x₀) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htend_rem : Tendsto (fun N : ℕ ↦
      g x - ∑ k ∈ Finset.range (N + 1),
        (iteratedDeriv k g x₀ / (k.factorial : ℝ)) * (x - x₀) ^ k) atTop (𝓝 0) :=
    squeeze_zero (g := fun N : ℕ ↦ ((x - x₀) / (r - x₀)) ^ N * g r) (fun N ↦ by
      rw [hid x hx₀ hb N]
      exact intervalIntegral.integral_nonneg hx₀.le fun t ht ↦ mul_nonneg
        (div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) N) (Nat.cast_nonneg _))
        (hnn (N + 1) t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩)) (fun N ↦ by
      rw [hid x hx₀ hb N]
      have hmono_int :
          ∫ t in x₀..x, ((x - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t ≤
            ((x - x₀) / (r - x₀)) ^ N *
              ∫ t in x₀..x, ((r - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t := by
        refine (intervalIntegral.integral_mono_on hx₀.le (hint x hx₀ hb N)
          (((hint r (hx₀.trans hxr) hrb N).mono_set
            (by rw [uIcc_of_le hx₀.le, uIcc_of_le (hx₀.trans hxr).le]
                exact Icc_subset_Icc_right hxr.le)).const_mul _)
          fun t ht ↦ ?_).trans_eq (intervalIntegral.integral_const_mul _ _)
        have hlin : x - t ≤ ((x - x₀) / (r - x₀)) * (r - t) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith [ht.1, hxr]
        have hpow : (x - t) ^ N ≤ ((x - x₀) / (r - x₀)) ^ N * (r - t) ^ N :=
          (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) hlin N).trans_eq (mul_pow _ _ _)
        have hdt := hnn (N + 1) t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
        calc ((x - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t
            ≤ ((((x - x₀) / (r - x₀)) ^ N * (r - t) ^ N) / (N.factorial : ℝ)) *
                iteratedDeriv (N + 1) g t := by gcongr
          _ = ((x - x₀) / (r - x₀)) ^ N *
                (((r - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t) := by ring
      have hint_split := (intervalIntegral.integral_add_adjacent_intervals
        ((hint r (hx₀.trans hxr) hrb N).mono_set
          (by rw [uIcc_of_le hx₀.le, uIcc_of_le (hx₀.trans hxr).le]
              exact Icc_subset_Icc_right hxr.le))
        ((hint r (hx₀.trans hxr) hrb N).mono_set
          (by rw [uIcc_of_le hxr.le, uIcc_of_le (hx₀.trans hxr).le]
              exact Icc_subset_Icc_left hx₀.le))).symm
      have htail_nn : 0 ≤
          ∫ t in x..r, ((r - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t :=
        intervalIntegral.integral_nonneg hxr.le fun t ht ↦ mul_nonneg
          (div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) N) (Nat.cast_nonneg _))
          (hnn (N + 1) t ⟨ha.trans_le (hx₀.le.trans ht.1), ht.2.trans_lt hrb⟩)
      have har_le :
          ∫ t in x₀..r, ((r - t) ^ N / (N.factorial : ℝ)) * iteratedDeriv (N + 1) g t ≤ g r := by
        rw [← hid r (hx₀.trans hxr) hrb N]
        have hsum_nn' : 0 ≤ ∑ k ∈ Finset.range (N + 1),
            (iteratedDeriv k g x₀ / (k.factorial : ℝ)) * (r - x₀) ^ k :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg
            (div_nonneg (hnn k x₀ ⟨ha, hx₀.trans hb⟩) (Nat.cast_nonneg _))
            (pow_nonneg (by linarith) k)
        linarith
      exact hmono_int.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq0 N)))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (g r))
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := g x)).sub htend_rem

private lemma bump_normed_zero_of_le {b : ContDiffBump (0 : ℝ)} {t : ℝ} (ht : b.rOut ≤ |t|) :
    b.normed volume t = 0 := by
  by_contra hne; have hmem : t ∈ Function.support (b.normed volume) := hne
  rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  exact (not_lt_of_ge ht) hmem

private lemma integrable_cut_mul_bump {F : ℝ → ℝ} {ρ η : ℝ} (hη : 0 < η) (_h4η : 4 * η < ρ)
    (hcont : ContinuousOn F (Ioo 0 ρ)) (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    Integrable (fun t ↦ Set.indicator (Icc η (ρ - η)) F (x + t) * b.normed volume t) volume := by
  have hsub : Icc η (ρ - η) ⊆ Ioo 0 ρ := fun t ht ↦ ⟨hη.trans_le ht.1, by linarith [ht.2]⟩
  have hcut : Integrable (Set.indicator (Icc η (ρ - η)) F) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((hcont.mono hsub).integrableOn_Icc)
  have hex := (b.hasCompactSupport_normed (μ := volume)).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ) hcut.locallyIntegrable (b.continuous_normed (μ := volume)) x
  refine (hex.comp_add_left x).congr (Eventually.of_forall fun t ↦ ?_)
  have hneg : b.normed volume (x - (x + t)) = b.normed volume t := by
    rw [show x - (x + t) = -t by ring, b.normed_neg t]
  dsimp only
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hneg]

private lemma vandermonde_dual_half (m : ℕ) :
    ∃ v : Fin (m + 1) → ℝ, ∀ k ≤ m,
      (∑ i : Fin (m + 1), v i * ((1 / 2 : ℝ) ^ (i : ℕ)) ^ k) = if k = m then 1 else 0 := by
  let u : Fin (m + 1) → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i : ℕ)
  have hdet : (Matrix.vandermonde u).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij ↦
    Fin.ext (pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hij)
  refine ⟨fun i ↦ (Matrix.vandermonde u)⁻¹ (Fin.last m) i, fun k hk ↦ ?_⟩
  let k' : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hentry := congr_arg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ ↦ M (Fin.last m) k')
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet))
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  have hite : (if Fin.last m = k' then (1 : ℝ) else 0) = if k = m then 1 else 0 := by
    by_cases hkm : k = m
    · have heq : Fin.last m = k' := Fin.ext (by simp [k', hkm])
      simp [heq, hkm]
    · have hne : Fin.last m ≠ k' := fun h ↦ hkm (by simpa [Fin.ext_iff, k'] using h.symm)
      simp [hne, hkm]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.vandermonde_apply, u, k']).trans (hentry.trans hite)

private lemma mollified_contDiff_and_iteratedDeriv_nonneg {F : ℝ → ℝ} {ρ η : ℝ}
    (_hρ : 0 < ρ) (hη : 0 < η) (h4η : 4 * η < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2)
    (hcont : ContinuousOn F (Ioo 0 ρ)) (b_n : ContDiffBump (0 : ℝ)) (hb_out : b_n.rOut ≤ η) :
    let F_cut := Set.indicator (Icc η (ρ - η)) F
    let F_n := F_cut ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (b_n.normed volume)
    ContDiff ℝ (∞ : ℕ∞ω) F_n ∧
      (∀ (m : ℕ) {x₀ : ℝ}, x₀ ∈ Ioo (2 * η) (ρ - 2 * η) → 0 ≤ iteratedDeriv m F_n x₀) ∧
      (∀ x : ℝ, F_n x = ∫ t, F_cut (x + t) * b_n.normed volume t) := by
  intro F_cut F_n
  have hsub_Icc : Icc η (ρ - η) ⊆ Ioo 0 ρ := fun t ht ↦ ⟨hη.trans_le ht.1, by linarith [ht.2]⟩
  have hF_cut : Integrable F_cut volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((hcont.mono hsub_Icc).integrableOn_Icc)
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) F_n :=
    (b_n.hasCompactSupport_normed (μ := volume)).contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hF_cut.locallyIntegrable
      (b_n.contDiff_normed (μ := volume) (n := ⊤))
  have hconv_eq : ∀ x : ℝ, F_n x = ∫ t, F_cut (x + t) * b_n.normed volume t := fun x ↦ by
    dsimp only [F_n]; rw [convolution_lsmul]
    conv_lhs => rw [← integral_add_left_eq_self
      (fun s ↦ F_cut s • b_n.normed volume (x - s)) x]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      have hneg : b_n.normed volume (x - (x + t)) = b_n.normed volume t := by
        rw [show x - (x + t) = -t by ring, b_n.normed_neg t]
      change F_cut (x + t) • b_n.normed volume (x - (x + t)) = F_cut (x + t) * b_n.normed volume t
      rw [smul_eq_mul, hneg])
  refine ⟨hcd, ?_, hconv_eq⟩
  intro m x₀ hx₀; obtain ⟨v, hv_prop⟩ := vandermonde_dual_half m
  let u : Fin (m + 1) → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i : ℕ)
  have hquad_pos : ∀ ε : ℝ, 0 < ε → x₀ + ε < ρ - 2 * η →
      0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), v i * v j * F_n (x₀ + ε * u i * u j) := by
    intro ε hε hε_ub; have hint_s := fun x ↦ integrable_cut_mul_bump hη h4η hcont b_n x
    have hsum_int : (∑ i, ∑ j, v i * v j * F_n (x₀ + ε * u i * u j)) =
        ∫ t, ∑ i, ∑ j, v i * v j * (F_cut (x₀ + ε * u i * u j + t) * b_n.normed volume t) := by
      simp_rw [hconv_eq]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hint_s (x₀ + ε * u i * u j)).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hint_s (x₀ + ε * u i * u j)).const_mul _]
      simp_rw [integral_const_mul]
      exact Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hsum_int]; refine integral_nonneg fun t ↦ ?_
    by_cases ht : |t| < b_n.rOut
    · have ht_lt_η : |t| < η := ht.trans_le hb_out
      let α : Fin 2 → ℝ := ![x₀ + t, ε]; let z : Fin 2 → ℝ := ![1, 1 / 2]
      let A := PaperLib.Matrix.hankel (m + 1) (m + 1) (PaperLib.Matrix.expSumSeq α z)
      have hA_eq : ∀ i j : Fin (m + 1), A i j = x₀ + ε * u i * u j + t := fun i j ↦ by
        simp only [A, α, z, u, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
          mul_one, pow_add]; ring
      have hA_Icc : ∀ i j : Fin (m + 1), A i j ∈ Icc η (ρ - η) := fun i j ↦ by
        rw [hA_eq i j]
        have hprod : 0 < u i * u j ∧ u i * u j ≤ 1 :=
          ⟨mul_pos (by positivity) (by positivity),
            (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
              (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (by norm_num)).trans_eq
              (one_mul 1)⟩
        exact ⟨by nlinarith [hx₀.1, (abs_lt.mp ht_lt_η).1], by nlinarith [hε_ub,
          (abs_lt.mp ht_lt_η).2]⟩
      have hpsd := hF (m + 1) A (posSemidef_hankel_expSumSeq fun q ↦ by
        fin_cases q <;> dsimp [α] <;> linarith [hx₀.1, (abs_lt.mp ht_lt_η).1, hε.le])
        (isHankel_hankel _) (PaperLib.Matrix.rank_hankel_expSumSeq_le _ _ α z)
        fun i j ↦ ⟨by linarith [(hsub_Icc (hA_Icc i j)).1], (hsub_Icc (hA_Icc i j)).2⟩
      have hq' : 0 ≤ ∑ i, ∑ j, v i * v j * F_cut (x₀ + ε * u i * u j + t) :=
        (quadForm_nonneg_of_posSemidef hpsd v).trans_eq <| Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.map_apply, hA_eq i j]; dsimp only [F_cut]
            rw [Set.indicator_of_mem (hA_eq i j ▸ hA_Icc i j)]
      simpa [Finset.sum_mul, mul_assoc] using mul_nonneg hq' (b_n.nonneg_normed t)
    · simp [bump_normed_zero_of_le (not_lt.mp ht)]
  have htend_rem : ∀ i j : Fin (m + 1),
      Tendsto (fun ε ↦ (F_n (x₀ + ε * u i * u j) -
        taylorWithinEval F_n m univ x₀ (x₀ + ε * u i * u j)) / ε ^ m) (𝓝[>] 0) (𝓝 0) := by
    intro i j
    have hm_inf : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hlim0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim_x : Tendsto (fun ε : ℝ ↦ x₀ + ε * u i * u j) (𝓝[>] 0) (𝓝 x₀) := by
      simpa using ((hlim0.mul_const (u i)).mul_const (u j)).const_add x₀
    have hlo := (taylor_isLittleO_univ (n := m) (x₀ := x₀) (hcd.of_le hm_inf)).comp_tendsto hlim_x
    dsimp only [Function.comp_def] at hlo
    rw [show (fun ε : ℝ ↦ (x₀ + ε * u i * u j - x₀) ^ m) = fun ε : ℝ ↦ (u i * u j) ^ m * ε ^ m
      from funext fun _ ↦ by ring] at hlo
    exact hlo.of_const_mul_right.tendsto_div_nhds_zero
  have hpoly_eq : ∀ ε : ℝ,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        v i * v j * taylorWithinEval F_n m univ x₀ (x₀ + ε * u i * u j)) =
          (m.factorial : ℝ)⁻¹ * iteratedDeriv m F_n x₀ * ε ^ m := fun ε ↦ by
    have hterm : ∀ i j, taylorWithinEval F_n m univ x₀ (x₀ + ε * u i * u j) =
        ∑ k ∈ Finset.range (m + 1),
          ((k.factorial : ℝ)⁻¹ * iteratedDeriv k F_n x₀ * ε ^ k) * (u i ^ k * u j ^ k) := by
      intro i j; rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [iteratedDerivWithin_univ, smul_eq_mul]; ring
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    trans ∑ k ∈ Finset.range (m + 1),
        if k = m then (m.factorial : ℝ)⁻¹ * iteratedDeriv m F_n x₀ * ε ^ m else 0
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hfact : (∑ i, ∑ j, v i * v j * (((k.factorial : ℝ)⁻¹ * iteratedDeriv k F_n x₀ *
          ε ^ k) * (u i ^ k * u j ^ k))) = ((k.factorial : ℝ)⁻¹ * iteratedDeriv k F_n x₀ *
          ε ^ k) * ((∑ i, v i * u i ^ k) * (∑ j, v j * u j ^ k)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfact, hv_prop k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      split_ifs with hkm <;> simp [hkm]
    · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) m]; simp
  have htend_lhs : Tendsto (fun ε ↦
      (∑ i, ∑ j, v i * v j * F_n (x₀ + ε * u i * u j)) / ε ^ m) (𝓝[>] 0)
      (𝓝 ((m.factorial : ℝ)⁻¹ * iteratedDeriv m F_n x₀)) := by
    have hsum_rem : Tendsto (fun ε ↦ ∑ i, ∑ j, v i * v j * ((F_n (x₀ + ε * u i * u j) -
        taylorWithinEval F_n m univ x₀ (x₀ + ε * u i * u j)) / ε ^ m)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ (htend_rem i j).const_mul (v i * v j)
    have hadd : Tendsto (fun ε ↦ (m.factorial : ℝ)⁻¹ * iteratedDeriv m F_n x₀ +
        ∑ i, ∑ j, v i * v j * ((F_n (x₀ + ε * u i * u j) -
          taylorWithinEval F_n m univ x₀ (x₀ + ε * u i * u j)) / ε ^ m)) (𝓝[>] 0)
        (𝓝 ((m.factorial : ℝ)⁻¹ * iteratedDeriv m F_n x₀)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (m.factorial : ℝ)⁻¹ * iteratedDeriv m F_n x₀)).add hsum_rem
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have h1 : ∑ i, ∑ j, v i * v j * F_n (x₀ + ε * u i * u j) =
        (∑ i, ∑ j, v i * v j * taylorWithinEval F_n m univ x₀ (x₀ + ε * u i * u j)) +
        ∑ i, ∑ j, v i * v j * (F_n (x₀ + ε * u i * u j) -
          taylorWithinEval F_n m univ x₀ (x₀ + ε * u i * u j)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hpoly_eq ε, add_div, mul_div_cancel_right₀ _ (pow_ne_zero m hε.ne'), Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hlim_nn := ge_of_tendsto htend_lhs <| by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx₀.2)] with ε hε
    exact div_nonneg (hquad_pos ε hε.1 (by linarith [hε.2])) (pow_nonneg hε.1.le m)
  nlinarith [inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m) : (0 : ℝ) < m.factorial)]

private lemma contDiffOn_and_iteratedDeriv_nonneg_Ioo {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2)
    (hcont : ContinuousOn F (Ioo 0 ρ)) :
    ContDiffOn ℝ (∞ : ℕ∞ω) F (Ioo 0 ρ) ∧ ∀ m : ℕ, ∀ x ∈ Ioo 0 ρ, 0 ≤ iteratedDeriv m F x := by
  suffices hloc : ∀ a' b' : ℝ, 0 < a' → a' < b' → b' < ρ →
      ContDiffOn ℝ (∞ : ℕ∞ω) F (Ioo a' b') ∧
        ∀ m : ℕ, ∀ x ∈ Ioo a' b', 0 ≤ iteratedDeriv m F x by
    refine ⟨fun x hx ↦ ?_, fun m x hx ↦ ?_⟩
    · have hx_mem : x ∈ Ioo (x / 2) ((x + ρ) / 2) := ⟨half_lt_self hx.1, by linarith [hx.2]⟩
      exact ((hloc (x / 2) ((x + ρ) / 2) (half_pos hx.1) (by linarith [hx.1, hx.2])
        (by linarith [hx.2])).1.contDiffAt (isOpen_Ioo.mem_nhds hx_mem)).contDiffWithinAt
    · exact (hloc (x / 2) ((x + ρ) / 2) (half_pos hx.1) (by linarith [hx.1, hx.2])
        (by linarith [hx.2])).2 m x ⟨half_lt_self hx.1, by linarith [hx.2]⟩
  intro a' b' ha' hab' hb'
  set η : ℝ := min (a' / 3) ((ρ - b') / 5)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have h4η : 4 * η < ρ := by linarith [min_le_right (a' / 3) ((ρ - b') / 5)]
  have ha_gt : 2 * η < a' := by linarith [min_le_left (a' / 3) ((ρ - b') / 5)]
  have hb_lt : b' < ρ - 2 * η := by linarith [min_le_right (a' / 3) ((ρ - b') / 5)]
  set x₀ : ℝ := (2 * η + a') / 2; have hx₀_gt : 2 * η < x₀ := (by dsimp [x₀]; linarith)
  have hx₀_lt : x₀ < a' := by dsimp [x₀]; linarith
  set r : ℝ := ((b' - x₀) + (ρ - 2 * η - x₀)) / 2
  have hbr : b' - x₀ < r := by dsimp [r]; linarith
  have hr_ub : x₀ + r < ρ - 2 * η := (by dsimp [r]; linarith); have hr_pos : 0 < r := by linarith
  let F_cut := Set.indicator (Icc η (ρ - η)) F
  let b_fun : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    ⟨η / (2 * (n + 1)), η / (n + 1), by positivity,
      div_lt_div_of_pos_left hη (by positivity) (by linarith)⟩
  let F_fun : ℕ → ℝ → ℝ :=
    fun n ↦ F_cut ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ((b_fun n).normed volume)
  let c_seq : ℕ → ℕ → ℝ := fun n m ↦ iteratedDeriv m (F_fun n) x₀ / (m.factorial : ℝ)
  have hb_out : ∀ n, (b_fun n).rOut ≤ η := fun n ↦
    div_le_self hη.le (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hFn_prop := fun n ↦
    mollified_contDiff_and_iteratedDeriv_nonneg hρ hη h4η hF hcont (b_fun n) (hb_out n)
  have hFn_sum : ∀ n y, y ∈ Ioo 0 (ρ - 2 * η - x₀) →
      HasSum (fun m ↦ c_seq n m * y ^ m) (F_fun n (x₀ + y)) := fun n y hy ↦ by
    simpa [c_seq, add_sub_cancel_left] using hasSum_taylor_of_contDiffOn_nonneg (x := x₀ + y)
      (hFn_prop n).1.contDiffOn (fun k t ht ↦ (hFn_prop n).2.1 k ht) hx₀_gt (by linarith [hy.1])
        (by linarith [hy.2])
  set M : ℝ := F (ρ - η)
  have hc_bound : ∀ n m, c_seq n m ∈ Icc 0 (M / r ^ m) := fun n m ↦ by
    have hc_nn : 0 ≤ c_seq n m := by
      have := (hFn_prop n).2.1 m ⟨hx₀_gt, by linarith⟩; positivity
    refine ⟨hc_nn, ?_⟩
    have hle_sum : c_seq n m * r ^ m ≤ F_fun n (x₀ + r) :=
      (hFn_sum n r ⟨hr_pos, by linarith⟩).summable.le_tsum m (fun k _ ↦ by
        have := (hFn_prop n).2.1 k ⟨hx₀_gt, by linarith⟩; positivity) |>.trans_eq
        (hFn_sum n r ⟨hr_pos, by linarith⟩).tsum_eq
    have hFn_le_M : F_fun n (x₀ + r) ≤ M := by
      dsimp only [F_fun, F_cut]; rw [(hFn_prop n).2.2 (x₀ + r)]
      refine (integral_mono (integrable_cut_mul_bump hη h4η hcont (b_fun n) (x₀ + r))
        ((b_fun n).integrable_normed.const_mul M) fun t ↦ ?_).trans_eq
        (by rw [integral_const_mul, (b_fun n).integral_normed, mul_one])
      by_cases ht : |t| < (b_fun n).rOut
      · have ht_lt_η : |t| < η := ht.trans_le (hb_out n)
        have hmem : x₀ + r + t ∈ Icc η (ρ - η) :=
          ⟨by linarith [(abs_lt.mp ht_lt_η).1], by linarith [(abs_lt.mp ht_lt_η).2]⟩
        rw [Set.indicator_of_mem hmem]
        exact mul_le_mul_of_nonneg_right (monotoneOn_Ico hρ hF
          ⟨by linarith [hmem.1], by linarith [hmem.2]⟩ ⟨by linarith, by linarith⟩ hmem.2)
          ((b_fun n).nonneg_normed t)
      · simp [bump_normed_zero_of_le (not_lt.mp ht)]
    rw [le_div_iff₀ (pow_pos hr_pos m)]; exact hle_sum.trans hFn_le_M
  let K : Set (ℕ → ℝ) := {c | ∀ m, c m ∈ Icc 0 (M / r ^ m)}
  obtain ⟨u, hu_le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨c, hcK, hcu⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_pi_infinite fun _ ↦ isCompact_Icc : IsCompact K) (u.map c_seq)
    (Filter.le_principal_iff.mpr
      (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n m ↦ hc_bound n m)))
  have htend_F : ∀ y ∈ Ioo 0 r, Tendsto (fun n ↦ F_fun n (x₀ + y)) atTop (𝓝 (F (x₀ + y))) :=
    fun y hy ↦ by
    have hcont_xy : ContinuousAt F (x₀ + y) :=
      hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ₀, hδ₀, hF_close⟩ := Metric.continuousAt_iff.mp hcont_xy (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ₀ hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]; dsimp only [F_fun, F_cut]; rw [(hFn_prop n).2.2 (x₀ + y)]
    have hint1 := integrable_cut_mul_bump hη h4η hcont (b_fun n) (x₀ + y)
    have hdiff : (∫ t, F_cut (x₀ + y + t) * (b_fun n).normed volume t) - F (x₀ + y) =
        ∫ t, (F_cut (x₀ + y + t) - F (x₀ + y)) * (b_fun n).normed volume t := by
      conv_lhs => rhs; rw [← show ∫ t, F (x₀ + y) * (b_fun n).normed volume t = F (x₀ + y) by
        rw [integral_const_mul, (b_fun n).integral_normed, mul_one]]
      rw [← integral_sub hint1 ((b_fun n).integrable_normed.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    rw [hdiff, ← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hint_norm : Integrable
        (fun t ↦ ‖(F_cut (x₀ + y + t) - F (x₀ + y)) * (b_fun n).normed volume t‖) volume :=
      ((hint1.sub ((b_fun n).integrable_normed.const_mul (F (x₀ + y)))).congr
        (Eventually.of_forall fun t ↦ by dsimp only [F_cut]; rw [Pi.sub_apply]; ring)).norm
    refine (integral_mono hint_norm ((b_fun n).integrable_normed.const_mul (ε / 2))
      fun t ↦ ?_).trans_lt
      (by rw [integral_const_mul, (b_fun n).integral_normed, mul_one]; exact half_lt_self hε)
    by_cases ht : |t| < (b_fun n).rOut
    · have hbn_lt : (b_fun n).rOut < δ₀ := by
        change η / ((n : ℝ) + 1) < δ₀
        calc η / ((n : ℝ) + 1) = η * (1 / ((n : ℝ) + 1)) := by ring
          _ ≤ η * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.succ_le_succ hn)) hη.le
          _ < η * (δ₀ / η) := mul_lt_mul_of_pos_left hN hη
          _ = δ₀ := mul_div_cancel₀ _ hη.ne'
      have ht_lt_η : |t| < η := ht.trans_le (hb_out n)
      have hmem : x₀ + y + t ∈ Icc η (ρ - η) :=
        ⟨by linarith [hx₀_gt, hy.1, (abs_lt.mp ht_lt_η).1],
         by linarith [hr_ub, hy.2, (abs_lt.mp ht_lt_η).2]⟩
      dsimp only [F_cut]
      rw [Set.indicator_of_mem hmem, norm_mul, Real.norm_of_nonneg ((b_fun n).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_right
        (hF_close (by rw [Real.dist_eq, add_sub_cancel_left]; exact ht.trans hbn_lt)).le
        ((b_fun n).nonneg_normed t)
    · have h0 := bump_normed_zero_of_le (not_lt.mp ht); simp [h0]
  have hFeq : ∀ y ∈ Ioo 0 r, F (x₀ + y) = ∑' m, c m * y ^ m := fun y hy ↦ by
    have h_dom := tendsto_tsum_of_dominated_convergence (𝓕 := (u : Filter ℕ))
      ((summable_geometric_of_lt_one (div_nonneg hy.1.le hr_pos.le)
        ((div_lt_one hr_pos).mpr hy.2)).mul_left M)
      (fun m ↦ (tendsto_pi_nhds.mp hcu m).mul_const (y ^ m))
      (Eventually.of_forall fun n m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc_bound n m).1, abs_of_pos hy.1]
        exact (mul_le_mul_of_nonneg_right (hc_bound n m).2 (pow_nonneg hy.1.le m)).trans_eq
          ((div_mul_eq_mul_div M (r ^ m) (y ^ m)).trans (by rw [mul_div_assoc, ← div_pow])))
    rw [show (fun n ↦ ∑' m, c_seq n m * y ^ m) = fun n ↦ F_fun n (x₀ + y) from
      funext fun n ↦ (hFn_sum n y ⟨hy.1, by linarith [hy.2]⟩).tsum_eq] at h_dom
    exact tendsto_nhds_unique ((htend_F y hy).mono_left hu_le) h_dom
  have hsum_G : ∀ z ∈ Ioo (-r) r, Summable fun m ↦ c m * z ^ m := fun z hz ↦
    summable_abs_of_summable_Ioo hr_pos (fun m ↦ (hcK m).1) (fun y hy ↦
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hcK m).1 (pow_nonneg hy.1.le m))
        (fun m ↦ (mul_le_mul_of_nonneg_right (hcK m).2 (pow_nonneg hy.1.le m)).trans_eq
          ((div_mul_eq_mul_div M (r ^ m) (y ^ m)).trans (by rw [mul_div_assoc, ← div_pow])))
        ((summable_geometric_of_lt_one (div_nonneg hy.1.le hr_pos.le)
          ((div_lt_one hr_pos).mpr hy.2)).mul_left M)) hz
  let G : ℝ → ℝ := fun z ↦ ∑' m, c m * z ^ m
  have hG_cd : ContDiffOn ℝ (∞ : ℕ∞ω) G (Ioo (-r) r) :=
    (analyticOnNhd_tsum_of_nonneg hr_pos (fun m ↦ (hcK m).1) hsum_G).contDiffOn
      isOpen_Ioo.uniqueDiffOn
  have hev_F : ∀ x ∈ Ioo a' b', F =ᶠ[𝓝 x] fun t ↦ G (-x₀ + t) := fun x hx ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨hx₀_lt.trans hx.1, lt_trans hx.2 (by linarith)⟩ :
        x ∈ Ioo x₀ (x₀ + r))] with t ht
    have ht_eq := hFeq (t - x₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [show x₀ + (t - x₀) = t by ring, show t - x₀ = -x₀ + t by ring] at ht_eq
  refine ⟨(hG_cd.comp (contDiffOn_const.add contDiffOn_id) fun x hx ↦ by
    dsimp only [id_eq]
    exact ⟨by linarith [hx₀_lt.trans hx.1, hr_pos], by linarith [hx.2, hbr]⟩).congr
      fun x hx ↦ (hev_F x hx).eq_of_nhds, fun m x hx ↦ ?_⟩
  rw [(hev_F x hx).iteratedDeriv_eq m, iteratedDeriv_comp_const_add]
  exact iteratedDeriv_nonneg_tsum_of_nonneg hr_pos (fun k ↦ (hcK k).1) hsum_G m
    ⟨by linarith [hx₀_lt.trans hx.1, hr_pos], by linarith [hx.2, hbr]⟩

private lemma hasSum_origin_of_contDiffOn_nonneg {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hcont : ContDiffOn ℝ (∞ : ℕ∞ω) F (Ioo 0 ρ))
    (hnn : ∀ m : ℕ, ∀ x ∈ Ioo 0 ρ, 0 ≤ iteratedDeriv m F x) :
    ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧ ∀ y ∈ Ioo 0 ρ, HasSum (fun m ↦ c m * y ^ m) (F y) := by
  let c : ℕ → ℝ := fun m ↦ sInf (iteratedDeriv m F '' Ioo 0 ρ) / (m.factorial : ℝ)
  have hc_nn : ∀ m, 0 ≤ c m := fun m ↦
    div_nonneg (Real.sInf_nonneg fun z ⟨x, hx, hzx⟩ ↦ hzx ▸ hnn m x hx) (Nat.cast_nonneg _)
  have hmono : ∀ m, MonotoneOn (iteratedDeriv m F) (Ioo 0 ρ) := fun m ↦ by
    have hcd_m : ContDiffOn ℝ (∞ : ℕ∞ω) (iteratedDeriv m F) (Ioo 0 ρ) := by
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hcont
      | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioo (by simp)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 ρ) hcd_m.continuousOn
      (by rw [isOpen_Ioo.interior_eq]; exact hcd_m.differentiableOn (by simp)) fun x hx ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hx; rw [← iteratedDeriv_succ]; exact hnn (m + 1) x hx
  have htend_d : ∀ m, Tendsto (iteratedDeriv m F) (𝓝[>] 0)
      (𝓝 (sInf (iteratedDeriv m F '' Ioo 0 ρ))) := fun m ↦ by
    rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hρ] with x hx
      exact ha.trans_le (csInf_le ⟨0, fun z ⟨w, hw, hzw⟩ ↦ hzw ▸ hnn m w hw⟩ ⟨x, hx, rfl⟩)
    · have hex : ∃ x₁ ∈ Ioo 0 ρ, iteratedDeriv m F x₁ < b := by
        by_contra! hge
        have hle : b ≤ sInf (iteratedDeriv m F '' Ioo 0 ρ) :=
          le_csInf ⟨_, ⟨ρ / 2, ⟨half_pos hρ, half_lt_self hρ⟩, rfl⟩⟩
            fun z ⟨w, hw, hzw⟩ ↦ hzw ▸ hge w hw
        linarith
      obtain ⟨x₁, hx₁, hlt⟩ := hex
      filter_upwards [Ioo_mem_nhdsGT hx₁.1] with x hx
      exact ((hmono m) ⟨hx.1, hx.2.trans hx₁.2⟩ hx₁ hx.2.le).trans_lt hlt
  refine ⟨c, hc_nn, fun y hy ↦ ?_⟩
  set r : ℝ := (y + ρ) / 2; have hyr : y < r := by dsimp [r]; linarith [hy.2]
  have hrρ : r < ρ := by dsimp [r]; linarith [hy.2]
  set δ₀ : ℝ := min (y / 2) ((r - y) / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hy.1) (half_pos (sub_pos.mpr hyr))
  set r₀ : ℝ := (y + r) / 2; have hyr₀ : y < r₀ := by dsimp [r₀]; linarith
  have hr₀_pos : 0 < r₀ := hy.1.trans hyr₀
  have hsum_q := (summable_geometric_of_lt_one (div_nonneg hy.1.le hr₀_pos.le)
    ((div_lt_one hr₀_pos).mpr hyr₀)).mul_left (F r)
  have htend_m : ∀ m, Tendsto (fun ε : ℝ ↦ (iteratedDeriv m F ε / (m.factorial : ℝ)) * (y - ε) ^ m)
      (𝓝[>] 0) (𝓝 (c m * y ^ m)) := fun m ↦ by
    have h1 := ((htend_d m).div_const (m.factorial : ℝ)).mul
      (((tendsto_const_nhds (x := y)).sub
        ((tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds)).pow m)
    simpa [c] using h1
  have hev_dom : ∀ᶠ ε in 𝓝[>] 0, ∀ m : ℕ,
      ‖(iteratedDeriv m F ε / (m.factorial : ℝ)) * (y - ε) ^ m‖ ≤ F r * (y / r₀) ^ m := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε m
    have hεy : ε < y := hε.2.trans_le ((min_le_left _ _).trans (half_le_self hy.1.le))
    have hεr : ε < r := hεy.trans hyr
    have hεr₀ : r₀ ≤ r - ε := by have := hε.2.trans_le (min_le_right _ _); dsimp [r₀]; linarith
    have hd_nn := hnn m ε ⟨hε.1, hεr.trans hrρ⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by have : 0 ≤ y - ε := sub_nonneg.mpr hεy.le; positivity)]
    have hsum_r := hasSum_taylor_of_contDiffOn_nonneg hcont hnn hε.1 hεr hrρ
    have hle_Fr : (iteratedDeriv m F ε / (m.factorial : ℝ)) * (r - ε) ^ m ≤ F r :=
      (hsum_r.summable.le_tsum m fun k _ ↦ by
        have := hnn k ε ⟨hε.1, hεr.trans hrρ⟩
        have : 0 ≤ r - ε := sub_nonneg.mpr hεr.le; positivity).trans_eq hsum_r.tsum_eq
    have hratio : (y - ε) / (r - ε) ≤ y / r₀ := by
      rw [div_le_div_iff₀ (sub_pos.mpr hεr) hr₀_pos]; nlinarith [hy.1, hε.1]
    have hpow : (y - ε) ^ m ≤ (y / r₀) ^ m * (r - ε) ^ m :=
      (pow_le_pow_left₀ (sub_nonneg.mpr hεy.le)
        ((div_le_iff₀ (sub_pos.mpr hεr)).mp hratio) m).trans_eq (mul_pow _ _ _)
    calc (iteratedDeriv m F ε / (m.factorial : ℝ)) * (y - ε) ^ m
        ≤ ((iteratedDeriv m F ε / (m.factorial : ℝ)) * (r - ε) ^ m) * (y / r₀) ^ m := by
          nlinarith [mul_le_mul_of_nonneg_left hpow
            (by positivity : 0 ≤ iteratedDeriv m F ε / (m.factorial : ℝ))]
      _ ≤ F r * (y / r₀) ^ m :=
          mul_le_mul_of_nonneg_right hle_Fr (pow_nonneg (div_nonneg hy.1.le hr₀_pos.le) m)
  have htend_sum := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ)) hsum_q htend_m hev_dom
  have hev_Fy : (fun ε : ℝ ↦ ∑' m : ℕ, (iteratedDeriv m F ε / (m.factorial : ℝ)) * (y - ε) ^ m)
      =ᶠ[𝓝[>] 0] fun _ ↦ F y := by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    exact (hasSum_taylor_of_contDiffOn_nonneg hcont hnn hε.1
      (hε.2.trans_le ((min_le_left _ _).trans (half_le_self hy.1.le))) hy.2).tsum_eq
  have hFy_eq := tendsto_nhds_unique (tendsto_const_nhds.congr' hev_Fy.symm) htend_sum
  have hsum_cy : Summable fun m ↦ c m * y ^ m := Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (hc_nn m) (pow_nonneg hy.1.le m))
    (fun m ↦ (Real.le_norm_self _).trans <| le_of_tendsto (tendsto_norm.comp (htend_m m))
      (hev_dom.mono fun ε h ↦ h m)) hsum_q
  exact hFy_eq ▸ hsum_cy.hasSum

/-! ### 5. Steps 3 & 4: Extension to `0` and `(-ρ, 0)` -/

private lemma eq_zero_of_preserves_rank_two {F : ℝ → ℝ} {ρ : ℝ} {c : ℕ → ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2)
    (hc : ∀ m, 0 ≤ c m) (hpos : ∀ x ∈ Ioo 0 ρ, HasSum (fun m ↦ c m * x ^ m) (F x)) :
    F 0 = c 0 := by
  have hsum_all : ∀ x ∈ Ioo (-ρ) ρ, Summable fun m ↦ c m * x ^ m :=
    fun x hx ↦ summable_abs_of_summable_Ioo hρ hc (fun y hy ↦ (hpos y hy).summable) hx
  have hG_cont := (analyticOnNhd_tsum_of_nonneg hρ hc hsum_all).continuousOn
  have htend_F : Tendsto F (𝓝[>] 0) (𝓝 (c 0)) := by
    have hG0 : (∑' m : ℕ, c m * (0 : ℝ) ^ m) = c 0 := by
      rw [show (fun m : ℕ ↦ c m * (0 : ℝ) ^ m) = fun m ↦ if m = 0 then c 0 else 0 from
        funext fun m ↦ by rcases m with _ | m <;> simp, tsum_ite_eq]
    have htend_G : Tendsto (fun x ↦ ∑' m, c m * x ^ m) (𝓝[>] 0) (𝓝 (c 0)) := by
      simpa [hG0] using
        (hG_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hρ⟩)).tendsto.mono_left
          nhdsWithin_le_nhds
    exact htend_G.congr'
      (by filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε using (hpos ε hε).tsum_eq)
  have hF0_nn := nonneg_of_mem_Ico hρ hF ⟨le_rfl, hρ⟩
  have hF0_le : F 0 ≤ c 0 := ge_of_tendsto htend_F <| by
    filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
    exact monotoneOn_Ico hρ hF ⟨le_rfl, hρ⟩ ⟨hε.1.le, hε.2⟩ hε.1.le
  rcases eq_or_lt_of_le (hc 0) with hc0 | hc0
  · linarith
  · have hlower : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ 2 * F ε + 2 * F 0 - 4 * F ε ^ 2 / F (2 * ε) := by
      filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with ε hε
      let B : Matrix (Fin 3) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ Real.sqrt ε * ![![1, 1], ![1, 0], ![0, 1]] i j
      let H := B * Bᵀ
      let b : ℕ → ℝ := fun k ↦ if k = 0 then 2 * ε else if k = 3 then 0 else ε
      have hH_eq : H = PaperLib.Matrix.hankel 3 3 b := by
        ext i j
        simp only [H, B, b, PaperLib.Matrix.hankel_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
        fin_cases i <;> fin_cases j <;> simp [Real.mul_self_sqrt hε.1.le, ← two_mul]
      have hpsd := hF 3 H (by simpa [H] using Matrix.posSemidef_self_mul_conjTranspose B)
        ⟨b, hH_eq⟩ ((Matrix.rank_mul_le_left B Bᵀ).trans (by simpa using Matrix.rank_le_width B))
        fun i j ↦ by
          rw [hH_eq]
          fin_cases i <;> fin_cases j <;>
            (simp only [PaperLib.Matrix.hankel_apply, b];
             split_ifs <;> exact ⟨by linarith [hρ, hε.1, hε.2], by linarith [hρ, hε.1, hε.2]⟩)
      have hF2ε_pos : 0 < F (2 * ε) := by
        have hsum2 := hpos (2 * ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩
        have hle2 := (hsum2.summable.le_tsum 0 fun k _ ↦
          mul_nonneg (hc k) (pow_nonneg (by linarith [hε.1]) k)).trans_eq hsum2.tsum_eq
        simp only [pow_zero, mul_one] at hle2; linarith
      have hq := quadForm_nonneg_of_posSemidef hpsd ![-2 * F ε / F (2 * ε), 1, 1]
      simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.map_apply, hH_eq, PaperLib.Matrix.hankel_apply, b] at hq
      norm_num at hq
      exact hq.trans_eq (by field_simp [hF2ε_pos.ne']; ring)
    have h2_lim : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨h2_lim, eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ mul_pos zero_lt_two hε⟩
    have htend_2F : Tendsto (fun ε : ℝ ↦ F (2 * ε)) (𝓝[>] 0) (𝓝 (c 0)) := htend_F.comp h2
    have hlim_nn : 0 ≤ 2 * c 0 + 2 * F 0 - 4 * c 0 ^ 2 / c 0 :=
      ge_of_tendsto ((((tendsto_const_nhds (x := (2 : ℝ))).mul htend_F).add
        (tendsto_const_nhds (x := 2 * F 0))).sub
        (((tendsto_const_nhds (x := (4 : ℝ))).mul (htend_F.pow 2)).div htend_2F hc0.ne'))
        hlower
    rw [show 4 * c 0 ^ 2 / c 0 = 4 * c 0 by field_simp] at hlim_nn; linarith

private lemma poly_witness_deg (s : ℝ) (N : ℕ) :
    (∏ r ∈ Finset.range N, (1 - Polynomial.C ((-s)⁻¹ ^ r) * Polynomial.X)).natDegree ≤ N :=
  (Polynomial.natDegree_prod_le _ _).trans <| (Finset.sum_le_card_nsmul _ _ 1 fun r _ ↦
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))).trans (by simp)

private lemma poly_witness_coeffs {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ) :
    let p : Polynomial ℝ := ∏ r ∈ Finset.range N, (1 - Polynomial.C ((-s)⁻¹ ^ r) * Polynomial.X)
    p.coeff 0 = 1 ∧ p.coeff 1 = ((-s⁻¹) ^ N - 1) / (s⁻¹ + 1) := by
  intro p
  have hc0 : p.coeff 0 = 1 := by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]; simp
  have hc1_sum : p.coeff 1 = -∑ r ∈ Finset.range N, (-s)⁻¹ ^ r := by
    suffices h : ∀ M : ℕ, (∏ r ∈ Finset.range M,
        (1 - Polynomial.C ((-s)⁻¹ ^ r) * Polynomial.X)).coeff 1 =
        -∑ r ∈ Finset.range M, (-s)⁻¹ ^ r from h N
    intro M; induction M with
    | zero => simp [Polynomial.coeff_one]
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      set q := ∏ r ∈ Finset.range k, (1 - Polynomial.C ((-s)⁻¹ ^ r) * Polynomial.X)
      have hq0 : q.coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]; simp
      have hmul : (q * (1 - Polynomial.C ((-s)⁻¹ ^ k) * Polynomial.X)).coeff 1 =
          q.coeff 0 * (-((-s)⁻¹ ^ k)) + q.coeff 1 * 1 := by
        rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl,
          Finset.sum_pair (by decide), Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_one, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_mul_X]; simp
      rw [hmul, hq0, ih]; ring
  refine ⟨hc0, ?_⟩; rw [hc1_sum]; simp_rw [inv_neg]
  rw [geom_sum_eq (by have := (one_lt_inv₀ hs0).mpr hs1; linarith : (-s⁻¹ : ℝ) ≠ 1),
    show (-s⁻¹ : ℝ) - 1 = -(s⁻¹ + 1) by ring, div_neg, neg_neg]

private lemma poly_witness_eval_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (N r : ℕ) :
    |(∏ k ∈ Finset.range N, (1 - Polynomial.C ((-s)⁻¹ ^ k) * Polynomial.X)).eval ((-s) ^ r)| ≤
      Real.exp (s / (1 - s)) := by
  rw [Polynomial.eval_prod]
  by_cases hrN : r < N
  · have hzero : (∏ k ∈ Finset.range N, (1 - (-s)⁻¹ ^ k * (-s) ^ r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hrN) <| by
        rw [← mul_pow, inv_mul_cancel₀ (neg_ne_zero.mpr hs0.ne'), one_pow, sub_self]
    have hpeq : (∏ k ∈ Finset.range N, Polynomial.eval ((-s) ^ r)
        (1 - Polynomial.C ((-s)⁻¹ ^ k) * Polynomial.X)) = 0 := by
      simpa [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] using hzero
    rw [hpeq, abs_zero]; exact (Real.exp_pos _).le
  · have hN_le : N ≤ r := not_lt.mp hrN
    have hprod_le : ∏ k ∈ Finset.range N, |Polynomial.eval ((-s) ^ r)
        (1 - Polynomial.C ((-s)⁻¹ ^ k) * Polynomial.X)| ≤
        ∏ k ∈ Finset.range N, Real.exp (s ^ (r - k)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k hk ↦ ?_
      have hkr := (Finset.mem_range.mp hk).le.trans hN_le
      have hpow : (-s)⁻¹ ^ k * (-s) ^ r = (-s) ^ (r - k) := by
        rw [← Nat.add_sub_of_le hkr, pow_add, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ (neg_ne_zero.mpr hs0.ne'), one_pow, one_mul]; congr 1; omega
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, hpow]
      exact ((abs_sub _ _).trans (by rw [abs_one, abs_pow, abs_neg, abs_of_pos hs0])).trans
        (by linarith [Real.add_one_le_exp (s ^ (r - k))])
    rw [Finset.abs_prod]
    refine hprod_le.trans ((Real.exp_sum _ _).symm ▸ Real.exp_le_exp.mpr ?_)
    have himg : (∑ k ∈ Finset.range N, s ^ (r - k)) ≤ ∑ m ∈ Finset.range r, s ^ (m + 1) := by
      let f : ℕ → ℕ := fun k ↦ r - 1 - k
      have hinj : Set.InjOn f (Finset.range N) := fun k₁ hk₁ k₂ hk₂ hfeq ↦ by
        have := (Finset.mem_range.mp hk₁).trans_le hN_le
        have := (Finset.mem_range.mp hk₂).trans_le hN_le; dsimp [f] at hfeq; omega
      have hsub : (Finset.range N).image f ⊆ Finset.range r := fun m hm ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have := (Finset.mem_range.mp hk).trans_le hN_le
        exact Finset.mem_range.mpr (by dsimp [f]; omega)
      rw [show ∑ k ∈ Finset.range N, s ^ (r - k) = ∑ m ∈ (Finset.range N).image f, s ^ (m + 1) by
        rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun k hk ↦ by
          have := (Finset.mem_range.mp hk).trans_le hN_le; congr 1; dsimp [f]; omega]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ pow_nonneg hs0.le _
    refine himg.trans ?_
    rw [show ∑ m ∈ Finset.range r, s ^ (m + 1) = s * ∑ m ∈ Finset.range r, s ^ m by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, geom_sum_eq hs1.ne,
      show (s ^ r - 1) / (s - 1) = (1 - s ^ r) / (1 - s) by
        rw [show s - 1 = -(1 - s) by ring, div_neg]; ring]
    have hnum : 1 - s ^ r ≤ 1 := by linarith [pow_nonneg hs0.le r]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (sub_pos.mpr hs1).le)
      hs0.le).trans_eq (by ring)

private lemma eq_zero_of_alt_bound {C d s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hbnd : ∀ N : ℕ, 1 ≤ N → 0 ≤ C + 2 * d * (((-s⁻¹) ^ N - 1) / (s⁻¹ + 1))) : d = 0 := by
  have hs_inv : 1 < s⁻¹ := (one_lt_inv₀ hs0).mpr hs1
  have hd_ge : 0 ≤ d := by
    by_contra hlt
    have htend_ev : Tendsto (fun k : ℕ ↦ s⁻¹ ^ (2 * (k + 1))) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hs_inv).comp
        (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
    obtain ⟨k, hk⟩ := (htend_ev.eventually_gt_atTop (C * (s⁻¹ + 1) / (2 * (-d)) + 1)).exists
    have hN := hbnd (2 * (k + 1)) (by omega)
    rw [show (-s⁻¹) ^ (2 * (k + 1)) = s⁻¹ ^ (2 * (k + 1)) by rw [pow_mul, neg_sq, ← pow_mul]] at hN
    have hk' : C * (s⁻¹ + 1) / (2 * (-d)) < s⁻¹ ^ (2 * (k + 1)) - 1 := by linarith
    rw [div_lt_iff₀ (by linarith)] at hk'
    have h3 : 0 ≤ (C + 2 * d * ((s⁻¹ ^ (2 * (k + 1)) - 1) / (s⁻¹ + 1))) * (s⁻¹ + 1) :=
      mul_nonneg hN (by positivity)
    have h4 : (C + 2 * d * ((s⁻¹ ^ (2 * (k + 1)) - 1) / (s⁻¹ + 1))) * (s⁻¹ + 1) =
        C * (s⁻¹ + 1) - (s⁻¹ ^ (2 * (k + 1)) - 1) * (2 * (-d)) := by field_simp; ring
    linarith
  have hd_le : d ≤ 0 := by
    by_contra hgt
    have htend_od : Tendsto (fun k : ℕ ↦ s⁻¹ ^ (2 * k + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hs_inv).comp
        (tendsto_atTop_mono (f := id) (g := fun k ↦ 2 * k + 1) (fun k ↦ by dsimp; omega) tendsto_id)
    obtain ⟨k, hk⟩ := (htend_od.eventually_gt_atTop (C * (s⁻¹ + 1) / (2 * d))).exists
    have hN := hbnd (2 * k + 1) (by omega)
    rw [Odd.neg_pow (by simp) _] at hN
    have hk' := hk; rw [div_lt_iff₀ (by linarith)] at hk'
    have h3 : 0 ≤ (C + 2 * d * ((-(s⁻¹ ^ (2 * k + 1)) - 1) / (s⁻¹ + 1))) * (s⁻¹ + 1) :=
      mul_nonneg hN (by positivity)
    have h4 : (C + 2 * d * ((-(s⁻¹ ^ (2 * k + 1)) - 1) / (s⁻¹ + 1))) * (s⁻¹ + 1) =
        C * (s⁻¹ + 1) - (s⁻¹ ^ (2 * k + 1) + 1) * (2 * d) := by field_simp; ring
    nlinarith
  exact le_antisymm hd_le hd_ge

private lemma eq_neg_of_hankel_match {F : ℝ → ℝ} {ρ : ℝ} {c : ℕ → ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2)
    (hc : ∀ m, 0 ≤ c m) (hpos : ∀ y ∈ Ioo 0 ρ, HasSum (fun m ↦ c m * y ^ m) (F y))
    {x a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a + b < ρ) (heq_x : a - b * s = -x)
    (hmatch : ∀ k : ℕ, k ≠ 1 →
      a + b * (-s) ^ k ∈ Ioo (-ρ) ρ ∧ F (a + b * (-s) ^ k) = ∑' m, c m * (a + b * (-s) ^ k) ^ m) :
    F (-x) = ∑' m, c m * (-x) ^ m := by
  let G : ℝ → ℝ := fun y ↦ ∑' m, c m * y ^ m
  have hsum_all : ∀ z ∈ Ioo (-ρ) ρ, Summable fun m ↦ c m * z ^ m :=
    fun z hz ↦ summable_abs_of_summable_Ioo hρ hc (fun y hy ↦ (hpos y hy).summable) hz
  set C : ℝ := Real.exp (2 * s / (1 - s)) * G (a + b)
  refine sub_eq_zero.mp (eq_zero_of_alt_bound (C := C) hs0 hs1 fun N hN ↦ ?_)
  let p : Polynomial ℝ := ∏ r ∈ Finset.range N, (1 - Polynomial.C ((-s)⁻¹ ^ r) * Polynomial.X)
  let v : Fin (N + 1) → ℝ := fun i ↦ p.coeff i.1
  let H := PaperLib.Matrix.hankel (N + 1) (N + 1) (PaperLib.Matrix.expSumSeq ![a, b] ![1, -s])
  have hH_entry : ∀ i j : Fin (N + 1), H i j = a + b * (-s) ^ (i.1 + j.1) := fun i j ↦ by
    simp [H, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply, Fin.sum_univ_two]
  have hH_mem : ∀ i j : Fin (N + 1), H i j ∈ Ioo (-ρ) ρ := fun i j ↦ by
    have hpow : |(-s) ^ (i.1 + j.1)| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_pos hs0]; exact pow_le_one₀ hs0.le hs1.le
    rw [hH_entry i j, mem_Ioo, ← abs_lt]
    exact (abs_add_le _ _).trans_lt (by rw [abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]; nlinarith)
  have hdeg := poly_witness_deg s N
  obtain ⟨hc0, hc1⟩ := poly_witness_coeffs hs0 hs1 N
  have hbound := poly_witness_eval_bound hs0 hs1 N
  have hq_G : ∑ i, ∑ j, v i * v j * G (H i j) ≤ C := by
    have hinner : ∀ i j : Fin (N + 1),
        v i * v j * G (H i j) = ∑' m, (v i * v j * (H i j) ^ m) * c m := fun i j ↦ by
      rw [← (hsum_all (H i j) (hH_mem i j)).tsum_mul_left]; exact tsum_congr fun m ↦ by ring
    have hsum_ij : ∀ i j : Fin (N + 1), Summable fun m ↦ (v i * v j * (H i j) ^ m) * c m :=
      fun i j ↦ ((hsum_all (H i j) (hH_mem i j)).mul_left (v i * v j)).congr fun m ↦ by ring
    have hG_swap : (∑ i, ∑ j, v i * v j * G (H i j)) =
        ∑' m, c m * ∑ i, ∑ j, v i * v j * (H i j) ^ m := by
      simp_rw [hinner, ← Summable.tsum_finsetSum fun j _ ↦ hsum_ij _ j]
      rw [← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hsum_ij i j]
      refine tsum_congr fun m ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbinom : ∀ m : ℕ, (∑ i, ∑ j, v i * v j * (H i j) ^ m) =
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * a ^ (m - r) * b ^ r * (p.eval ((-s) ^ r)) ^ 2 := fun m ↦ by
      have hexp : ∀ i j : Fin (N + 1), (H i j) ^ m = ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℝ) * a ^ (m - r) * b ^ r) * (((-s) ^ r) ^ i.1 * ((-s) ^ r) ^ j.1) :=
        fun i j ↦ by
        rw [hH_entry i j, add_comm a _, add_pow]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [mul_pow, ← pow_mul, mul_comm (i.1 + j.1) r, pow_mul, pow_add]; ring
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have heval : p.eval ((-s) ^ r) = ∑ i : Fin (N + 1), v i * ((-s) ^ r) ^ i.1 := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
      rw [heval, sq]; simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hm_bound : ∀ m, c m * (∑ i, ∑ j, v i * v j * (H i j) ^ m) ≤
        Real.exp (2 * s / (1 - s)) * (c m * (a + b) ^ m) := fun m ↦ by
      rw [hbinom m]
      have hsum_b : ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * a ^ (m - r) * b ^ r * (p.eval ((-s) ^ r)) ^ 2 ≤
          Real.exp (2 * s / (1 - s)) * (a + b) ^ m := by
        refine (Finset.sum_le_sum (g := fun r ↦
          ((m.choose r : ℝ) * a ^ (m - r) * b ^ r) * Real.exp (2 * s / (1 - s)))
            fun r _ ↦ ?_).trans_eq (by
          rw [← Finset.sum_mul, mul_comm _ (Real.exp _), add_comm a b, add_pow]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hbound r) 2
        rw [sq_abs, ← Real.exp_nat_mul] at h1
        exact mul_le_mul_of_nonneg_left (h1.trans_eq (by congr 1; push_cast; ring))
          (by positivity)
      exact (mul_le_mul_of_nonneg_left hsum_b (hc m)).trans_eq (by ring)
    have hsum_rhs := (hsum_all (a + b) ⟨by linarith, hab⟩).mul_left (Real.exp (2 * s / (1 - s)))
    have hsum_lhs : Summable fun m ↦ c m * ∑ i, ∑ j, v i * v j * (H i j) ^ m :=
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hc m)
        (hbinom m ▸ Finset.sum_nonneg fun _ _ ↦ by positivity)) hm_bound hsum_rhs
    rw [hG_swap]
    exact (hsum_lhs.tsum_le_tsum hm_bound hsum_rhs).trans_eq
      ((hsum_all (a + b) ⟨by linarith, hab⟩).tsum_mul_left (Real.exp (2 * s / (1 - s))))
  have hpsd := hF (N + 1) H (posSemidef_hankel_expSumSeq fun q ↦ by fin_cases q <;> assumption)
    (isHankel_hankel _) (PaperLib.Matrix.rank_hankel_expSumSeq_le _ _ ![a, b] ![1, -s]) hH_mem
  have hq_F := quadForm_nonneg_of_posSemidef hpsd v
  let i₁ : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
  have hi₁_ne : i₁ ≠ 0 := by simp [i₁, Fin.ext_iff]
  have hdiff_sum : (∑ i, ∑ j, v i * v j * F (H i j)) - (∑ i, ∑ j, v i * v j * G (H i j)) =
      2 * (F (-x) - G (-x)) * v i₁ := by
    have hterm : ∀ i j : Fin (N + 1), v i * v j * F (H i j) - v i * v j * G (H i j) =
        if (i = 0 ∧ j = i₁) ∨ (i = i₁ ∧ j = 0) then v 0 * v i₁ * (F (-x) - G (-x)) else 0 :=
      fun i j ↦ by
      by_cases h1 : i.1 + j.1 = 1
      · have hij : (i = 0 ∧ j = i₁) ∨ (i = i₁ ∧ j = 0) := by
          rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
          · exact Or.inl ⟨Fin.ext hi0, Fin.ext (by change j.1 = 1; omega)⟩
          · exact Or.inr ⟨Fin.ext (by change i.1 = 1; omega), Fin.ext (by change j.1 = 0; omega)⟩
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hij hn), hH_entry i j, h1, pow_one,
          show a + b * (-s) = -x by linarith]
        rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj] <;> ring
      · have hnot : ¬((i = 0 ∧ j = i₁) ∨ (i = i₁ ∧ j = 0)) := by
          rintro (⟨hi, hj⟩ | ⟨hi, hj⟩) <;> simp [hi, hj, i₁] at h1
        rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), hH_entry i j,
          (hmatch (i.1 + j.1) h1).2]; ring
    simp only [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    have hsplit : ∀ i : Fin (N + 1),
        (∑ j : Fin (N + 1), if (i = 0 ∧ j = i₁) ∨ (i = i₁ ∧ j = 0) then
          v 0 * v i₁ * (F (-x) - G (-x)) else 0) =
          (if i = 0 then v 0 * v i₁ * (F (-x) - G (-x)) else 0) +
          (if i = i₁ then v 0 * v i₁ * (F (-x) - G (-x)) else 0) := fun i ↦ by
      by_cases hi0 : i = 0 <;> by_cases hi1 : i = i₁
      · exact absurd (hi0.symm.trans hi1) hi₁_ne.symm
      · subst hi0; simp [hi₁_ne.symm]
      · subst hi1; simp [hi₁_ne]
      · simp [hi0, hi1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show v 0 = 1 from hc0]; ring
  simp only [Matrix.map_apply] at hq_F
  rw [show v i₁ = ((-s⁻¹) ^ N - 1) / (s⁻¹ + 1) from hc1] at hdiff_sum; linarith

private lemma eq_neg_of_preserves_rank_two {F : ℝ → ℝ} {ρ : ℝ} {c : ℕ → ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2)
    (hc : ∀ m, 0 ≤ c m) (hpos : ∀ y ∈ Ioo 0 ρ, HasSum (fun m ↦ c m * y ^ m) (F y))
    {x : ℝ} (hx0 : 0 < x) (hxρ : x < ρ) :
    F (-x) = ∑' m, c m * (-x) ^ m := by
  let P : ℕ → Prop := fun k ↦
    ∀ y ∈ Ioo 0 ρ, (y / ρ) ^ (3 ^ k) < 1 / 3 → F (-y) = ∑' m, c m * (-y) ^ m
  have hbase : P 0 := fun y hy hy_lt ↦ by
    rw [pow_zero, pow_one] at hy_lt
    have hy3 : 3 * y < ρ := by rw [div_lt_div_iff₀ hρ (by norm_num)] at hy_lt; linarith
    set a : ℝ := (ρ - y) / 6; set b : ℝ := (5 * y + ρ) / 3
    refine eq_neg_of_hankel_match hρ hF hc hpos (a := a) (b := b) (s := 1 / 2)
      (by dsimp [a]; linarith [hy.2]) (by dsimp [b]; linarith [hy.1]) (by norm_num) (by norm_num)
      (by dsimp [a, b]; linarith [hy.2]) (by dsimp [a, b]; ring) fun k hk ↦ ?_
    have hk_pos : 0 < a + b * (-((1 : ℝ) / 2)) ^ k := by
      rcases k with _ | _ | k
      · dsimp [a, b]; linarith [hy.1, hy.2]
      · exact False.elim (hk rfl)
      · have h1 : -((1 : ℝ) / 8) ≤ (-((1 : ℝ) / 2)) ^ (k + 1 + 1) := by
          rcases Nat.even_or_odd (k + 1 + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have : 0 ≤ (-((1 : ℝ) / 2)) ^ (k + 1 + 1) := by
              rw [hm, ← two_mul, pow_mul]; exact pow_nonneg (by norm_num) m
            linarith
          · have hm1 : 1 ≤ m := by omega
            have habs : |(-((1 : ℝ) / 2)) ^ (k + 1 + 1)| ≤ (1 / 2 : ℝ) ^ 3 := by
              rw [abs_pow, abs_neg, abs_of_pos (by norm_num)]
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            linarith [(abs_le.mp habs).1]
        have hmul := mul_le_mul_of_nonneg_left h1 (by linarith [hy.1, hy3] : 0 ≤ (5 * y + ρ) / 3)
        dsimp [a, b]; linarith
    have hk_lt : a + b * (-((1 : ℝ) / 2)) ^ k < ρ := by
      have hle1 : (-((1 : ℝ) / 2)) ^ k ≤ 1 := (abs_le.mp (show |(-((1 : ℝ) / 2)) ^ k| ≤ 1 by
        rw [abs_pow, abs_neg, abs_of_pos (by norm_num)]
        exact pow_le_one₀ (by norm_num) (by norm_num))).2
      dsimp [a, b]; nlinarith [hy.1, hy.2, hy3]
    exact ⟨⟨by linarith, hk_lt⟩, (hpos _ ⟨hk_pos, hk_lt⟩).tsum_eq.symm⟩
  have hstep : ∀ k, P k → P (k + 1) := fun k hk y hy hy_lt ↦ by
    set u : ℝ := y / ρ; have hu0 : 0 < u := div_pos hy.1 hρ; have hu1 : u < 1 :=
      (div_lt_one hρ).mpr hy.2
    have hcont_at : ContinuousAt (fun t : ℝ ↦ (u * t ^ 2) ^ (3 ^ k)) u := by fun_prop
    have hu3 : (u * u ^ 2) ^ (3 ^ k) < 1 / 3 := by
      rw [show u * u ^ 2 = u ^ 3 by ring, ← pow_mul, ← pow_succ']; exact hy_lt
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
      ((hcont_at.tendsto.eventually (gt_mem_nhds hu3)).and (eventually_lt_nhds hu1))
    set s : ℝ := u + min (δ / 2) ((1 - u) / 2)
    have hsu : u < s := by dsimp [s]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hu1))]
    have hs1 : s < 1 := by dsimp [s]; linarith [min_le_right (δ / 2) ((1 - u) / 2)]
    have hs_lt : (u * s ^ 2) ^ (3 ^ k) < 1 / 3 := (hδ_prop (by
      rw [Real.dist_eq, show s - u = min (δ / 2) ((1 - u) / 2) by dsimp [s]; ring,
        abs_of_nonneg (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))).1
    have hs0 : 0 < s := hu0.trans hsu; set b : ℝ := y / s; have hb0 : 0 < b := div_pos hy.1 hs0
    have hbρ : b < ρ := by rw [div_lt_iff₀ hs0]; rwa [div_lt_iff₀ hρ, mul_comm] at hsu
    refine eq_neg_of_hankel_match hρ hF hc hpos (a := 0) (b := b) (s := s) le_rfl hb0.le hs0 hs1
      (by linarith) (by dsimp [b]; field_simp; ring) fun m hm ↦ ?_
    rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hm_pos : 0 < b * (-s) ^ m := by
        rw [hq, ← two_mul, pow_mul, neg_sq]; exact mul_pos hb0 (pow_pos (sq_pos_of_pos hs0) q)
      have hm_lt : b * (-s) ^ m < ρ := by
        have hle1 : (-s) ^ m ≤ 1 := (abs_le.mp (show |(-s) ^ m| ≤ 1 by
          rw [abs_pow, abs_neg, abs_of_pos hs0]; exact pow_le_one₀ hs0.le hs1.le)).2
        exact (mul_le_of_le_one_right hb0.le hle1).trans_lt hbρ
      exact ⟨⟨by linarith, by linarith⟩, by simpa using (hpos _ ⟨hm_pos, hm_lt⟩).tsum_eq.symm⟩
    · rcases q with _ | q'
      · exact False.elim (hm (by omega))
      · have hm_eq : 0 + b * (-s) ^ m = -(y * s ^ (2 * q' + 2)) := by
          rw [hq, show 2 * (q' + 1) + 1 = (2 * q' + 2) + 1 by omega, pow_succ, zero_add,
            show (-s) ^ (2 * q' + 2) = s ^ (2 * q' + 2) by
              rw [show 2 * q' + 2 = 2 * (q' + 1) by omega, pow_mul, neg_sq, ← pow_mul]]
          dsimp [b]; field_simp
        set z : ℝ := y * s ^ (2 * q' + 2); have hz0 : 0 < z := mul_pos hy.1 (pow_pos hs0 _)
        have hz_le : z ≤ y * s ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1.le (by omega)) hy.1.le
        have hzρ : z < ρ :=
          (hz_le.trans (mul_le_of_le_one_right hy.1.le (pow_le_one₀ hs0.le hs1.le))).trans_lt hy.2
        have hz_lt : (z / ρ) ^ (3 ^ k) < 1 / 3 := by
          have hzr : z / ρ ≤ u * s ^ 2 :=
            (div_le_div_of_nonneg_right hz_le hρ.le).trans_eq (by dsimp [u]; ring)
          exact (pow_le_pow_left₀ (div_nonneg hz0.le hρ.le) hzr (3 ^ k)).trans_lt hs_lt
        rw [hm_eq]; exact ⟨⟨by linarith, by linarith⟩, hk z ⟨hz0, hzρ⟩ hz_lt⟩
  have hu0 : 0 < x / ρ := div_pos hx0 hρ; have hu1 : x / ρ < 1 := (div_lt_one hρ).mpr hxρ
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hu0.le hu1).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).exists
  have hpow_le : (x / ρ) ^ (3 ^ N) ≤ (x / ρ) ^ N := by
    refine pow_le_pow_of_le_one hu0.le hu1.le ?_
    clear hN; induction N with
    | zero => norm_num
    | succ k ih => have := Nat.one_le_pow k 3 (by decide); rw [pow_succ]; omega
  exact (Nat.rec (motive := fun k ↦ P k) hbase hstep N) x ⟨hx0, hxρ⟩ (hpow_le.trans_lt hN)

end Helpers

/-! ### 6. Main BGKP Theorems, Analyticity Corollary, and Sharpness Witnesses -/

section MainTheorems

/-- **BGKP low-rank Hankel positivity-preserver theorem (rank `≤ 2`).** If `0 < ρ` and
`F : ℝ → ℝ` preserves positive semidefiniteness on all Hankel matrices of rank at most `2` with
entries in `(-ρ, ρ)`, then `F` is represented on `(-ρ, ρ)` by a convergent power series with
nonnegative coefficients. -/
theorem hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_two {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2) :
    ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧ ∀ x ∈ Ioo (-ρ) ρ, HasSum (fun m ↦ c m * x ^ m) (F x) := by
  obtain ⟨hcd, hnn⟩ := contDiffOn_and_iteratedDeriv_nonneg_Ioo hρ hF (continuousOn_Ioo hρ hF)
  obtain ⟨c, hc, hpos⟩ := hasSum_origin_of_contDiffOn_nonneg hρ hcd hnn
  have h0 := eq_zero_of_preserves_rank_two hρ hF hc hpos
  have hsum_all : ∀ x ∈ Ioo (-ρ) ρ, Summable fun m ↦ c m * x ^ m :=
    fun x hx ↦ summable_abs_of_summable_Ioo hρ hc (fun y hy ↦ (hpos y hy).summable) hx
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have heq := eq_neg_of_preserves_rank_two hρ hF hc hpos (neg_pos.mpr hx_neg) (by linarith [hx.1])
    rw [neg_neg] at heq; exact heq ▸ (hsum_all x hx).hasSum
  · rw [h0, show (fun m : ℕ ↦ c m * (0 : ℝ) ^ m) = fun m ↦ if m = 0 then c 0 else 0 from by
      ext m; rcases m with _ | m <;> simp]
    exact hasSum_ite_eq 0 (c 0)
  · exact hpos x ⟨hx_pos, hx.2⟩

/-- **BGKP low-rank Hankel positivity-preserver theorem (rank `≤ 3`).** -/
theorem hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_three {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 3) :
    ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧ ∀ x ∈ Ioo (-ρ) ρ, HasSum (fun m ↦ c m * x ^ m) (F x) :=
  hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_two hρ (hF.mono_rank (by decide))

/-- **Schoenberg–Rudin characterization on `(-ρ, ρ)`.** -/
theorem hasSum_nonneg_of_preservesPosSemidefOn {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : PreservesPosSemidefOn F (Ioo (-ρ) ρ)) :
    ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧ ∀ x ∈ Ioo (-ρ) ρ, HasSum (fun m ↦ c m * x ^ m) (F x) :=
  hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_two hρ (hF.preservesPosSemidefOnHankelRankLe 2)

/-- **BGKP low-rank Hankel positivity-preserver equivalence** on `(-ρ, ρ)` (`0 < ρ`). -/
theorem bgkp_hankel_positivity_preservers_tfae {F : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    List.TFAE
      [PreservesPosSemidefOn F (Ioo (-ρ) ρ),
       PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 3,
       ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧
         ∀ x ∈ Ioo (-ρ) ρ, HasSum (fun m ↦ c m * x ^ m) (F x)] := by
  tfae_have 1 → 2 := fun h ↦ h.preservesPosSemidefOnHankelRankLe 3
  tfae_have 2 → 3 := fun h ↦ hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_three hρ h
  tfae_have 3 → 1 := fun ⟨c, hc, hsum⟩ ↦ preservesPosSemidefOn_of_hasSum_nonneg hc hsum
  tfae_finish

/-- Full entrywise positivity preservation on `(-ρ, ρ)` is equivalent to rank-`≤ 3` Hankel
positivity preservation. -/
theorem preservesPosSemidefOn_iff_preservesPosSemidefOnHankelRankLe_three {F : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) :
    PreservesPosSemidefOn F (Ioo (-ρ) ρ) ↔
      PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 3 :=
  ⟨fun h ↦ h.preservesPosSemidefOnHankelRankLe 3,
    fun h ↦ let ⟨_, hc, hsum⟩ := hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_three hρ h
      preservesPosSemidefOn_of_hasSum_nonneg hc hsum⟩

/-- Full entrywise positivity preservation on `(-ρ, ρ)` is equivalent to rank-`≤ 2` Hankel
positivity preservation. -/
theorem preservesPosSemidefOn_iff_preservesPosSemidefOnHankelRankLe_two {F : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) :
    PreservesPosSemidefOn F (Ioo (-ρ) ρ) ↔
      PreservesPosSemidefOnHankelRankLe F (Ioo (-ρ) ρ) 2 :=
  ⟨fun h ↦ h.preservesPosSemidefOnHankelRankLe 2,
    fun h ↦ let ⟨_, hc, hsum⟩ := hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_two hρ h
      preservesPosSemidefOn_of_hasSum_nonneg hc hsum⟩

/-- **Shifted analyticity corollary.** If `x ↦ F (ρ₀ + x)` preserves positive semidefiniteness on
rank-`≤ 3` Hankel matrices with entries in `(-η, η)` (`0 < η`), then `F` is real-analytic at
`ρ₀`. -/
theorem analyticAt_of_preservesPosSemidefOnHankelRankLe_shift {F : ℝ → ℝ} {ρ₀ η : ℝ}
    (hη : 0 < η)
    (hF : PreservesPosSemidefOnHankelRankLe (fun x ↦ F (ρ₀ + x)) (Ioo (-η) η) 3) :
    AnalyticAt ℝ F ρ₀ := by
  obtain ⟨c, hc, hsum⟩ := hasSum_nonneg_of_preservesPosSemidefOnHankelRankLe_three hη hF
  have hG0 := analyticOnNhd_tsum_of_nonneg hη hc (fun x hx ↦ (hsum x hx).summable) 0
    ⟨neg_lt_zero.mpr hη, hη⟩
  have hF0 : AnalyticAt ℝ (fun x ↦ F (ρ₀ + x)) 0 := hG0.congr <| by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hη, hη⟩] with x hx using
      (hsum x hx).tsum_eq
  have hcomp : AnalyticAt ℝ ((fun x ↦ F (ρ₀ + x)) ∘ fun x : ℝ ↦ x - ρ₀) ρ₀ :=
    AnalyticAt.comp (by simpa using hF0) (analyticAt_id.sub analyticAt_const)
  exact hcomp.congr (Eventually.of_forall fun x ↦ by simp [add_sub_cancel])

/-- **Non-vacuity witness:** `Real.exp` preserves positive semidefiniteness on every set `I ⊆ ℝ`. -/
theorem preservesPosSemidefOn_exp (I : Set ℝ) : PreservesPosSemidefOn Real.exp I :=
  preservesPosSemidefOn_of_hasSum_nonneg (c := fun m : ℕ ↦ (m.factorial : ℝ)⁻¹)
    (fun _ ↦ by positivity) fun x _ ↦ by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).congr_fun
        fun m ↦ by simp [div_eq_inv_mul]

/-- **Sharpness witness:** `fun x : ℝ ↦ |x|` fails
`PreservesPosSemidefOnHankelRankLe · (Ioo (-1) 1) 2`, witnessed by a `4 × 4` rank-`2` Hankel PSD
matrix with entries in `(-1, 1)`. -/
theorem not_preservesPosSemidefOnHankelRankLe_abs :
    ¬ PreservesPosSemidefOnHankelRankLe (fun x : ℝ ↦ |x|) (Ioo (-1) 1) 2 := by
  intro h
  let α : Fin 2 → ℝ := ![1 / 8, 1 / 2]; let z : Fin 2 → ℝ := ![1, -1 / 2]
  let A := PaperLib.Matrix.hankel 4 4 (PaperLib.Matrix.expSumSeq α z)
  have hpsd := h 4 A (posSemidef_hankel_expSumSeq fun m ↦ by fin_cases m <;> norm_num [α])
    (isHankel_hankel _) (PaperLib.Matrix.rank_hankel_expSumSeq_le 4 4 α z) fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [A, α, z, PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply,
          Fin.sum_univ_two] <;> norm_num
  have hq := quadForm_nonneg_of_posSemidef hpsd ![1, -1, -4, 4]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.map_apply, A, α, z,
    PaperLib.Matrix.hankel_apply, PaperLib.Matrix.expSumSeq_apply, Fin.sum_univ_two] at hq
  norm_num at hq

end MainTheorems

end Matrix

end
