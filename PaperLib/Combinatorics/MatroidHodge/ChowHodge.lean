module

public import PaperLib.Combinatorics.MatroidHodge.BinomialShift
public import PaperLib.Combinatorics.MatroidHodge.ChowRing
public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import PaperLib.Combinatorics.MatroidHodge.KahlerPackage
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.MatroidHodge.MixedLorentzian
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Combinatorial Hodge Theory of Matroid Chow Rings and Heron–Rota–Welsh Log-Concavity

Develops Lorentzian nef pairs (`GradedAlgebra.IsLorentzianNefPair`) on graded real algebras with
pure-algebraic perturbation internal-zero-freeness and unimodality, establishes (Lean with standard
axioms)
finite-dimensionality, rank-`1`/`2` base cases, and sharpness counterexamples for
`Matroid.HasChowKahlerPackage`, registers the Adiprasito–Huh–Katz megatheorem
(`Matroid.chowRing_kahlerPackage`), and derives Betti symmetry/unimodality and the
Heron–Rota–Welsh log-concavity and unimodality theorems for all finite matroids.

## Main declarations
- `GradedAlgebra.IsLorentzianNefPair`, `GradedAlgebra.IsLorentzianNefPair.mixedIntersection_nonneg`,
  `GradedAlgebra.IsLorentzianNefPair.isLogConcaveFin_mixedIntersection`,
  `GradedAlgebra.IsLorentzianNefPair.hasNoInternalZerosFin_mixedIntersection`,
  `GradedAlgebra.IsLorentzianNefPair.isUnimodalFin_mixedIntersection`,
  `GradedAlgebra.isLorentzianNefPair_truncPoly`,
  `GradedAlgebra.not_isLorentzianNefPair_neg_truncPoly`.
- `Matroid.instFiniteDimensionalChowPiece`, `Matroid.HasChowKahlerPackage`,
  `Matroid.hasChowKahlerPackage_of_rank_eq_one`, `Matroid.hasChowKahlerPackage_of_rank_eq_two`,
  `Matroid.not_hasChowKahlerPackage_loop_rank_one`, `Matroid.not_hasChowKahlerPackage_emptyOn`,
  `Matroid.reducedCharCoeff_top_eq_eval_one_zero_tuttePoly`,
  `Matroid.hasNoInternalZerosFin_unsignedWhitneyFirst`,
  `Matroid.hasNoInternalZerosFin_charPolyCoeff`.
- `Matroid.chowRing_kahlerPackage`, `Matroid.finrank_chowPiece_symm`,
  `Matroid.isUnimodalFin_finrank_chowPiece`, `Matroid.isLogConcaveFin_reducedCharCoeff`,
  `Matroid.isUnimodalFin_reducedCharCoeff`, `Matroid.isLogConcaveFin_unsignedWhitneyFirst`,
  `Matroid.isUnimodalFin_unsignedWhitneyFirst`, `Matroid.isLogConcaveFin_charPolyCoeff`,
  `Matroid.isUnimodalFin_charPolyCoeff`.
-/

@[expose] public section

open Set Finset Polynomial

/-! ### 1. standard Lean axioms Lorentzian Nef Pairs on Graded Real Algebras -/

namespace GradedAlgebra
section LorentzianNefPair
variable {A : Type*} [CommRing A] [Algebra ℝ A]
variable (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜] (d : ℕ)
/-- A pair `(α, β)` in `𝒜 1` is a **Lorentzian nef pair** for `(𝒜, d, deg)` if all mixed
intersection numbers `m_k = deg(α^{d - k} β^k)` are nonnegative and for every `t ≥ 0` and
`k + 2 ≤ d`, `mixedWeightBilin` for `(α + t • β, β)` at step `k` has `sigPos ≤ 1`. -/
def IsLorentzianNefPair (deg : 𝒜 d →ₗ[ℝ] ℝ) {α β : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1) : Prop :=
  (∀ (k : ℕ) (hk : k ≤ d), 0 ≤ mixedIntersection 𝒜 d deg hα hβ k hk) ∧
  (∀ (t : ℝ), 0 ≤ t → ∀ (k : ℕ) (hk : k + 2 ≤ d),
    sigPos (mixedWeightBilin 𝒜 d deg
      (Submodule.add_mem _ hα (Submodule.smul_mem _ t hβ)) hβ k hk).toQuadraticMap ≤ 1)

/-- Definitional equation for `GradedAlgebra.IsLorentzianNefPair`. -/
lemma isLorentzianNefPair_def (deg : 𝒜 d →ₗ[ℝ] ℝ) {α β : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1) :
    IsLorentzianNefPair 𝒜 d deg hα hβ =
      ((∀ (k : ℕ) (hk : k ≤ d), 0 ≤ mixedIntersection 𝒜 d deg hα hβ k hk) ∧
        (∀ (t : ℝ), 0 ≤ t → ∀ (k : ℕ) (hk : k + 2 ≤ d),
          sigPos (mixedWeightBilin 𝒜 d deg
            (Submodule.add_mem _ hα (Submodule.smul_mem _ t hβ)) hβ k hk).toQuadraticMap ≤ 1)) :=
  rfl

/-- Unfolding equivalence for `GradedAlgebra.IsLorentzianNefPair`. -/
@[simp, grind =]
lemma isLorentzianNefPair_iff {deg : 𝒜 d →ₗ[ℝ] ℝ} {α β : A} {hα : α ∈ 𝒜 1} {hβ : β ∈ 𝒜 1} :
    IsLorentzianNefPair 𝒜 d deg hα hβ ↔
      (∀ (k : ℕ) (hk : k ≤ d), 0 ≤ mixedIntersection 𝒜 d deg hα hβ k hk) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ (k : ℕ) (hk : k + 2 ≤ d),
        sigPos (mixedWeightBilin 𝒜 d deg
          (Submodule.add_mem _ hα (Submodule.smul_mem _ t hβ)) hβ k hk).toQuadraticMap ≤ 1) :=
  Iff.rfl

private lemma mixedIntersection_add_smul (deg : 𝒜 d →ₗ[ℝ] ℝ) {α β : A}
    (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1) (t : ℝ) (s : ℕ) (hs : s ≤ d) :
    mixedIntersection 𝒜 d deg (Submodule.add_mem _ hα (Submodule.smul_mem _ t hβ)) hβ s hs =
      ∑ r : Fin (d - s + 1), ((d - s).choose r.1 : ℝ) * t ^ r.1 *
        mixedIntersection 𝒜 d deg hα hβ (s + r.1) (by omega) := by
  let v : Fin (d - s + 1) → 𝒜 d := fun r ↦ (((d - s).choose r.1 : ℝ) * t ^ r.1) •
    ⟨α ^ (d - (s + r.1)) * β ^ (s + r.1), mixed_pow_mul_mem_top 𝒜 d hα hβ (by omega)⟩
  have hsum : (⟨(α + t • β) ^ (d - s) * β ^ s,
      mixed_pow_mul_mem_top 𝒜 d (Submodule.add_mem _ hα (Submodule.smul_mem _ t hβ)) hβ hs⟩ : 𝒜 d) =
      ∑ r : Fin (d - s + 1), v r := by
    apply Subtype.ext
    change (α + t • β) ^ (d - s) * β ^ s = ((∑ r : Fin (d - s + 1), v r : 𝒜 d) : A)
    rw [Submodule.coe_sum, add_comm α (t • β), add_pow, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change (t • β) ^ r.1 * α ^ (d - s - r.1) * ((d - s).choose r.1 : A) * β ^ s =
      (((d - s).choose r.1 : ℝ) * t ^ r.1) • (α ^ (d - (s + r.1)) * β ^ (s + r.1))
    rw [smul_pow, Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, Nat.sub_sub, pow_add]
    ring
  rw [mixedIntersection_apply, hsum, map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mixedIntersection_apply]
end LorentzianNefPair

section LorentzianNefPairLemmas
variable {A : Type*} [CommRing A] [Algebra ℝ A]
/-- Nonnegativity of all mixed intersection numbers of a Lorentzian nef pair. -/
theorem IsLorentzianNefPair.mixedIntersection_nonneg {𝒜 : ℕ → Submodule ℝ A}
    [SetLike.GradedMonoid 𝒜] {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ} {α β : A}
    {hα : α ∈ 𝒜 1} {hβ : β ∈ 𝒜 1} (h : IsLorentzianNefPair 𝒜 d deg hα hβ)
    (k : ℕ) (hk : k ≤ d) : 0 ≤ mixedIntersection 𝒜 d deg hα hβ k hk := h.1 k hk

/-- Log-concavity of the mixed intersection sequence of a Lorentzian nef pair. -/
theorem IsLorentzianNefPair.isLogConcaveFin_mixedIntersection {𝒜 : ℕ → Submodule ℝ A}
    [SetLike.GradedMonoid 𝒜] [FiniteDimensional ℝ (𝒜 1)] {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ}
    {α β : A} {hα : α ∈ 𝒜 1} {hβ : β ∈ 𝒜 1} (h : IsLorentzianNefPair 𝒜 d deg hα hβ) :
    IsLogConcaveFin (fun i : Fin (d + 1) ↦
      mixedIntersection 𝒜 d deg hα hβ i.1 (Nat.lt_succ_iff.mp i.2)) := by
  intro k hk; have hk' : k + 2 ≤ d := Nat.lt_succ_iff.mp hk
  have hB : mixedWeightBilin 𝒜 d deg
      (Submodule.add_mem _ hα (Submodule.smul_mem _ (0 : ℝ) hβ)) hβ k hk' =
      mixedWeightBilin 𝒜 d deg hα hβ k hk' := by
    ext u v; simp only [mixedWeightBilin_apply, zero_smul, add_zero]
  exact mixedIntersection_logConcave 𝒜 d deg hα hβ hk' (hB ▸ h.2 0 le_rfl k hk') (h.1 k (by omega))

/-- Absence of internal zeros in the mixed intersection sequence of a Lorentzian nef pair,
proved via the pure-algebraic perturbation `(α + ε • β, β)`. -/
theorem IsLorentzianNefPair.hasNoInternalZerosFin_mixedIntersection {𝒜 : ℕ → Submodule ℝ A}
    [SetLike.GradedMonoid 𝒜] [FiniteDimensional ℝ (𝒜 1)] {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ}
    {α β : A} {hα : α ∈ 𝒜 1} {hβ : β ∈ 𝒜 1} (h : IsLorentzianNefPair 𝒜 d deg hα hβ) :
    HasNoInternalZerosFin (fun i : Fin (d + 1) ↦
      mixedIntersection 𝒜 d deg hα hβ i.1 (Nat.lt_succ_iff.mp i.2)) := by
  let m : Fin (d + 1) → ℝ := fun i ↦ mixedIntersection 𝒜 d deg hα hβ i.1 (Nat.lt_succ_iff.mp i.2)
  intro i j k hij hjk hai hak; by_contra hj_not
  have hj0 : m j = 0 := le_antisymm (not_lt.mp hj_not) (h.1 j.1 (Nat.lt_succ_iff.mp j.2))
  have hij_lt : i < j := lt_of_le_of_ne hij fun hEq ↦ (hEq ▸ hai).ne' hj0
  have hjk_lt : j < k := lt_of_le_of_ne hjk fun hEq ↦ hak.ne' (hEq ▸ hj0)
  classical
  let sL := Finset.univ.filter fun r : Fin (d + 1) ↦ r < j ∧ 0 < m r
  let sR := Finset.univ.filter fun r : Fin (d + 1) ↦ j < r ∧ 0 < m r
  have hsL : sL.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt, hai⟩⟩
  have hsR : sR.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk_lt, hak⟩⟩
  let a : Fin (d + 1) := sL.max' hsL; let b : Fin (d + 1) := sR.min' hsR
  have ha_mem : a < j ∧ 0 < m a := (Finset.mem_filter.mp (Finset.max'_mem sL hsL)).2
  have hb_mem : j < b ∧ 0 < m b := (Finset.mem_filter.mp (Finset.min'_mem sR hsR)).2
  have hab : a.1 + 2 ≤ b.1 := by have := ha_mem.1; have := hb_mem.1; omega
  have hbd : b.1 ≤ d := Nat.lt_succ_iff.mp b.2
  have hzero_between : ∀ (r : ℕ) (hr1 : a.1 < r) (hr2 : r < b.1),
      mixedIntersection 𝒜 d deg hα hβ r (by omega) = 0 := fun r hr1 hr2 ↦ by
    refine le_antisymm (not_lt.mp fun hrpos ↦ ?_) (h.1 r (by omega))
    rcases lt_trichotomy (⟨r, by omega⟩ : Fin (d + 1)) j with hlt | heq | hgt
    · exact not_le_of_gt (show a < ⟨r, by omega⟩ from hr1)
        (Finset.le_max' sL _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hrpos⟩))
    · exact hrpos.ne' ((congrArg m heq).trans hj0)
    · exact not_le_of_gt (show (⟨r, by omega⟩ : Fin (d + 1)) < b from hr2)
        (Finset.min'_le sR _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hrpos⟩))
  let L : ℕ := b.1 - a.1
  let C : ℝ := ∑ r : Fin (d - (a.1 + 1) + 1),
    ((d - (a.1 + 1)).choose r.1 : ℝ) * mixedIntersection 𝒜 d deg hα hβ (a.1 + 1 + r.1) (by omega)
  let prod_pos : ℝ := m a * m b; have hprod_pos : 0 < prod_pos := mul_pos ha_mem.2 hb_mem.2
  let ε : ℝ := min 1 (prod_pos / (2 * (C ^ 2 + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hprod_pos (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  let hαε : α + ε • β ∈ 𝒜 1 := Submodule.add_mem _ hα (Submodule.smul_mem _ ε hβ)
  let P : ∀ (s : ℕ), s ≤ d → ℝ := fun s hs ↦ mixedIntersection 𝒜 d deg hαε hβ s hs
  have hterm_nn : ∀ (s : ℕ) (hs : s ≤ d) (r : Fin (d - s + 1)),
      0 ≤ ((d - s).choose r.1 : ℝ) * ε ^ r.1 * mixedIntersection 𝒜 d deg hα hβ (s + r.1)
        (by omega) := fun _ _ _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hε_pos.le _)) (h.1 _ (by omega))
  have hP_nn : ∀ (s : ℕ) (hs : s ≤ d), 0 ≤ P s hs := fun s hs ↦ by
    rw [show P s hs = _ from mixedIntersection_add_smul 𝒜 d deg hα hβ ε s hs]
    exact Finset.sum_nonneg fun r _ ↦ hterm_nn s hs r
  have hPa_ge : m a ≤ P a.1 (by omega) := by
    rw [show P a.1 (by omega) = _ from mixedIntersection_add_smul 𝒜 d deg hα hβ ε a.1 (by omega)]
    have h0 := Finset.single_le_sum (fun r _ ↦ hterm_nn a.1 (by omega) r)
      (Finset.mem_univ (⟨0, Nat.succ_pos _⟩ : Fin (d - a.1 + 1)))
    simpa only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, add_zero] using h0
  have hPa2_ge : ε ^ (L - 2) * m b ≤ P (a.1 + 2) (by omega) := by
    rw [show P (a.1 + 2) (by omega) = _ from
      mixedIntersection_add_smul 𝒜 d deg hα hβ ε (a.1 + 2) (by omega)]
    let r0 : Fin (d - (a.1 + 2) + 1) := ⟨L - 2, by omega⟩
    have hch : (1 : ℝ) ≤ ((d - (a.1 + 2)).choose (L - 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : L - 2 ≤ d - (a.1 + 2))
    have hidx : mixedIntersection 𝒜 d deg hα hβ (a.1 + 2 + r0.1) (by omega) = m b := by
      dsimp only [m, r0, L]; congr 1; omega
    have hge1 : ε ^ (L - 2) * m b ≤ ((d - (a.1 + 2)).choose (L - 2) : ℝ) * ε ^ (L - 2) * m b := by
      rw [mul_assoc]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hch
        (mul_nonneg (pow_nonneg hε_pos.le (L - 2)) hb_mem.2.le)
    exact hge1.trans (hidx ▸ Finset.single_le_sum (fun r _ ↦ hterm_nn (a.1 + 2) (by omega) r)
      (Finset.mem_univ r0))
  have hPa1_le : P (a.1 + 1) (by omega) ≤ ε ^ (L - 1) * C := by
    rw [show P (a.1 + 1) (by omega) = _ from
      mixedIntersection_add_smul 𝒜 d deg hα hβ ε (a.1 + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hr_lt : r.1 < L - 1
    · rw [hzero_between (a.1 + 1 + r.1) (by omega) (by omega), mul_zero, mul_zero, mul_zero]
    · rw [mul_right_comm ((d - (a.1 + 1)).choose r.1 : ℝ), mul_comm _ (ε ^ r.1)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε_pos.le hε_le_one (by omega))
        (mul_nonneg (Nat.cast_nonneg _) (h.1 _ (by omega)))
  have hchain : ε ^ (L - 2) * prod_pos ≤ ε ^ (L - 2) * (ε ^ L * C ^ 2) := calc
    ε ^ (L - 2) * prod_pos = m a * (ε ^ (L - 2) * m b) := by dsimp only [prod_pos]; ring
    _ ≤ P a.1 (by omega) * P (a.1 + 2) (by omega) := mul_le_mul hPa_ge hPa2_ge
        (mul_nonneg (pow_nonneg hε_pos.le _) hb_mem.2.le) (hP_nn a.1 (by omega))
    _ ≤ (P (a.1 + 1) (by omega)) ^ 2 := mixedIntersection_logConcave 𝒜 d deg hαε hβ (k := a.1)
        (by omega) (h.2 ε hε_pos.le a.1 (by omega)) (hP_nn a.1 (by omega))
    _ ≤ (ε ^ (L - 1) * C) ^ 2 := pow_le_pow_left₀ (hP_nn (a.1 + 1) (by omega)) hPa1_le 2
    _ = ε ^ (L - 2) * (ε ^ L * C ^ 2) := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add, show (L - 1) * 2 = L - 2 + L by omega]
  have hred := le_of_mul_le_mul_left hchain (pow_pos hε_pos (L - 2))
  have hpowL : ε ^ L ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε_pos.le hε_le_one (show 1 ≤ L by omega)
  have hbound : prod_pos ≤ ε * (C ^ 2 + 1) :=
    hred.trans ((mul_le_mul_of_nonneg_right hpowL (sq_nonneg C)).trans (by nlinarith))
  have hhalf : ε * (C ^ 2 + 1) ≤ prod_pos / 2 := by
    have hne : (C ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 (prod_pos / (2 * (C ^ 2 + 1))))
      (show (0 : ℝ) ≤ C ^ 2 + 1 by positivity)).trans_eq (by field_simp)
  linarith

/-- Unimodality of the mixed intersection sequence of a Lorentzian nef pair. -/
theorem IsLorentzianNefPair.isUnimodalFin_mixedIntersection {𝒜 : ℕ → Submodule ℝ A}
    [SetLike.GradedMonoid 𝒜] [FiniteDimensional ℝ (𝒜 1)] {d : ℕ} {deg : 𝒜 d →ₗ[ℝ] ℝ}
    {α β : A} {hα : α ∈ 𝒜 1} {hβ : β ∈ 𝒜 1} (h : IsLorentzianNefPair 𝒜 d deg hα hβ) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦
      mixedIntersection 𝒜 d deg hα hβ i.1 (Nat.lt_succ_iff.mp i.2)) :=
  h.isLogConcaveFin_mixedIntersection.isUnimodalFin (Nat.succ_pos d)
    (fun i ↦ h.mixedIntersection_nonneg i.1 (Nat.lt_succ_iff.mp i.2))
    h.hasNoInternalZerosFin_mixedIntersection
end LorentzianNefPairLemmas

section TruncPolyWitnesses
/-- Positive witness: `(truncPolyClass ℝ d, truncPolyClass ℝ d)` is a Lorentzian nef pair on
`TruncPoly ℝ d` for every `d : ℕ`. -/
theorem isLorentzianNefPair_truncPoly (d : ℕ) :
    IsLorentzianNefPair (truncPolyPiece ℝ d) d (truncPolyDeg ℝ d)
      (truncPolyClass_mem_one ℝ d) (truncPolyClass_mem_one ℝ d) := by
  refine ⟨fun k hk ↦ ?_, fun _ _ _ hk ↦ ?_⟩
  · rw [mixedIntersection_apply,
      show (⟨truncPolyClass ℝ d ^ (d - k) * truncPolyClass ℝ d ^ k,
        mixed_pow_mul_mem_top (truncPolyPiece ℝ d) d (truncPolyClass_mem_one ℝ d)
          (truncPolyClass_mem_one ℝ d) hk⟩ : truncPolyPiece ℝ d d) =
        ⟨truncPolyClass ℝ d ^ d, pow_mem_of_mem_one (truncPolyPiece ℝ d)
          (truncPolyClass_mem_one ℝ d) d⟩ by
        ext; change truncPolyClass ℝ d ^ (d - k) * truncPolyClass ℝ d ^ k = truncPolyClass ℝ d ^ d
        rw [← pow_add, Nat.sub_add_cancel hk], truncPolyDeg_pow]
    exact zero_le_one
  · have e1 : ℝ ≃ₗ[ℝ] truncPolyPiece ℝ d 1 := truncPolyPieceEquiv ℝ d 1 (by omega)
    let _ : FiniteDimensional ℝ (truncPolyPiece ℝ d 1) := e1.finiteDimensional
    have hfin : Module.finrank ℝ (truncPolyPiece ℝ d 1) = 1 := by
      rw [← e1.finrank_eq, Module.finrank_self]
    exact (_root_.sigPos_le_finrank _).trans hfin.le

/-- Negative witness: negating `truncPolyDeg ℝ d` destroys `IsLorentzianNefPair`. -/
theorem not_isLorentzianNefPair_neg_truncPoly (d : ℕ) :
    ¬ IsLorentzianNefPair (truncPolyPiece ℝ d) d (-truncPolyDeg ℝ d)
      (truncPolyClass_mem_one ℝ d) (truncPolyClass_mem_one ℝ d) := by
  intro h; have h0 := h.1 0 (Nat.zero_le d)
  rw [mixedIntersection_apply, LinearMap.neg_apply,
    show (⟨truncPolyClass ℝ d ^ (d - 0) * truncPolyClass ℝ d ^ 0,
      mixed_pow_mul_mem_top (truncPolyPiece ℝ d) d (truncPolyClass_mem_one ℝ d)
        (truncPolyClass_mem_one ℝ d) (Nat.zero_le d)⟩ : truncPolyPiece ℝ d d) =
      ⟨truncPolyClass ℝ d ^ d, pow_mem_of_mem_one (truncPolyPiece ℝ d)
        (truncPolyClass_mem_one ℝ d) d⟩ by ext; simp, truncPolyDeg_pow] at h0
  linarith
end TruncPolyWitnesses
end GradedAlgebra

/-! ### 2. standard Lean axioms Chow Ring Finite-Dimensionality, Base Cases, and Sharpness
Counterexamples -/

namespace Matroid
section StandardAxiomsChow
variable {α : Type*}
/-- Every graded piece `chowPiece K M k` of a finite matroid `M` over a field `K` is
finite-dimensional, since it is spanned by finitely many squarefree flag monomials. -/
instance instFiniteDimensionalChowPiece (K : Type*) [Field K] (M : Matroid α) [M.Finite] (k : ℕ) :
    FiniteDimensional K (chowPiece K M k) := by
  have hfin : {x : ChowRing K M | ∃ s : Finset M.ProperFlat,
      IsChain (· ≤ ·) (s : Set M.ProperFlat) ∧ s.card = k ∧ x = chowFlagMonomial K M s}.Finite :=
    ((Set.toFinite (Set.univ : Set (Finset M.ProperFlat))).image (chowFlagMonomial K M)).subset
      fun _ ⟨s, _, _, hEq⟩ ↦ ⟨s, Set.mem_univ s, hEq.symm⟩
  rw [chowPiece_eq_span_flagMonomials]; exact FiniteDimensional.span_of_finite K hfin

/-- A finite matroid `M` satisfies the **Chow ring Kähler package** in top degree `d` if
`(ChowRing ℝ M, chowPiece ℝ M)` admits `deg : chowPiece ℝ M d →ₗ[ℝ] ℝ` and an ample class
`ℓ ∈ chowPiece ℝ M 1` satisfying `SatisfiesKahlerPackage`, such that `(β_M, α_M)` is a
Lorentzian nef pair whose mixed intersection numbers equal `M.reducedCharCoeff k` (`k ≤ d`). -/
def HasChowKahlerPackage (M : Matroid α) [M.Finite] (d : ℕ) : Prop :=
  ∃ (deg : chowPiece ℝ M d →ₗ[ℝ] ℝ) (ℓ : ChowRing ℝ M) (hℓ : ℓ ∈ chowPiece ℝ M 1),
    GradedAlgebra.SatisfiesKahlerPackage (chowPiece ℝ M) d deg hℓ ∧
    GradedAlgebra.IsLorentzianNefPair (chowPiece ℝ M) d deg
      (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) ∧
    ∀ (k : ℕ) (hk : k ≤ d),
      GradedAlgebra.mixedIntersection (chowPiece ℝ M) d deg
        (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) k hk =
        (M.reducedCharCoeff k : ℝ)

/-- Definitional equation for `Matroid.HasChowKahlerPackage`. -/
lemma hasChowKahlerPackage_def (M : Matroid α) [M.Finite] (d : ℕ) :
    M.HasChowKahlerPackage d =
      (∃ (deg : chowPiece ℝ M d →ₗ[ℝ] ℝ) (ℓ : ChowRing ℝ M) (hℓ : ℓ ∈ chowPiece ℝ M 1),
        GradedAlgebra.SatisfiesKahlerPackage (chowPiece ℝ M) d deg hℓ ∧
        GradedAlgebra.IsLorentzianNefPair (chowPiece ℝ M) d deg
          (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) ∧
        ∀ (k : ℕ) (hk : k ≤ d),
          GradedAlgebra.mixedIntersection (chowPiece ℝ M) d deg
            (bergmanBetaClass_mem_chowPiece_one ℝ M)
            (bergmanAlphaClass_mem_chowPiece_one ℝ M) k hk = (M.reducedCharCoeff k : ℝ)) := rfl

/-- Unfolding equivalence for `Matroid.HasChowKahlerPackage`. -/
@[simp, grind =]
lemma hasChowKahlerPackage_iff {M : Matroid α} [M.Finite] {d : ℕ} :
    M.HasChowKahlerPackage d ↔
      ∃ (deg : chowPiece ℝ M d →ₗ[ℝ] ℝ) (ℓ : ChowRing ℝ M) (hℓ : ℓ ∈ chowPiece ℝ M 1),
        GradedAlgebra.SatisfiesKahlerPackage (chowPiece ℝ M) d deg hℓ ∧
        GradedAlgebra.IsLorentzianNefPair (chowPiece ℝ M) d deg
          (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) ∧
        ∀ (k : ℕ) (hk : k ≤ d),
          GradedAlgebra.mixedIntersection (chowPiece ℝ M) d deg
            (bergmanBetaClass_mem_chowPiece_one ℝ M)
            (bergmanAlphaClass_mem_chowPiece_one ℝ M) k hk = (M.reducedCharCoeff k : ℝ) := Iff.rfl

private lemma poincarePairing_bijective_of_oneDim {M : Matroid α} [M.Finite] {d k : ℕ}
    (hk : k ≤ d) {deg : chowPiece ℝ M d →ₗ[ℝ] ℝ}
    (eL : ℝ ≃ₗ[ℝ] chowPiece ℝ M k) (eR : ℝ ≃ₗ[ℝ] chowPiece ℝ M (d - k))
    (hmul : ∀ a b : ℝ, GradedAlgebra.poincarePairing (chowPiece ℝ M) d deg k hk (eL a) (eR b) =
      a * b) : Function.Bijective (GradedAlgebra.poincarePairing (chowPiece ℝ M) d deg k hk) := by
  refine ⟨fun x₁ x₂ hEq ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨a₁, rfl⟩ := eL.surjective x₁; obtain ⟨a₂, rfl⟩ := eL.surjective x₂
    have hv := LinearMap.congr_fun hEq (eR 1)
    rw [hmul a₁ 1, hmul a₂ 1, mul_one, mul_one] at hv; rw [hv]
  · refine ⟨eL (φ (eR 1)), LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨b, rfl⟩ := eR.surjective y
    have hb : eR b = b • eR 1 := by rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one]
    rw [hmul _ b, hb, map_smul, smul_eq_mul, mul_comm]

/-- **Base Case (under standard Lean axioms) 1 (Rank `1`, `d = 0`)**: every finite loopless matroid
`M` of rank `1`
satisfies `M.HasChowKahlerPackage 0`. -/
theorem hasChowKahlerPackage_of_rank_eq_one (M : Matroid α) [M.Finite] [M.Loopless]
    (hr : M.rank = 1) : M.HasChowKahlerPackage 0 := by
  let e0 : ℝ ≃ₗ[ℝ] chowPiece ℝ M 0 := chowPieceZeroLinearEquiv ℝ M
  let deg : chowPiece ℝ M 0 →ₗ[ℝ] ℝ := e0.symm.toLinearMap
  have hmix0 : GradedAlgebra.mixedIntersection (chowPiece ℝ M) 0 deg
      (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) 0
      le_rfl = 1 := by
    rw [GradedAlgebra.mixedIntersection_apply,
      show (⟨bergmanBetaClass ℝ M ^ (0 - 0) * bergmanAlphaClass ℝ M ^ 0,
        GradedAlgebra.mixed_pow_mul_mem_top (chowPiece ℝ M) 0
          (bergmanBetaClass_mem_chowPiece_one ℝ M)
          (bergmanAlphaClass_mem_chowPiece_one ℝ M) le_rfl⟩ : chowPiece ℝ M 0) = e0 1 by
        ext; simp [e0]]
    exact e0.symm_apply_apply 1
  refine ⟨deg, 0, (chowPiece ℝ M 1).zero_mem, ⟨?_, ?_, ?_⟩, ⟨?_, fun _ _ _ hk ↦ by omega⟩, ?_⟩
  · intro k hk; obtain rfl : k = 0 := by omega
    refine poincarePairing_bijective_of_oneDim hk e0 e0 fun a b ↦ ?_
    rw [GradedAlgebra.poincarePairing_apply, show (⟨(e0 a : ChowRing ℝ M) * (e0 b : ChowRing ℝ M),
        GradedAlgebra.mul_mem_top_of_le (chowPiece ℝ M) 0 hk (e0 a).2 (e0 b).2⟩ :
        chowPiece ℝ M 0) = e0 (a * b) by ext; simp [e0, map_mul]]
    exact e0.symm_apply_apply (a * b)
  · intro k hk; obtain rfl : k = 0 := by omega
    rw [show GradedAlgebra.lefschetzMap (chowPiece ℝ M) 0 (chowPiece ℝ M 1).zero_mem 0 hk =
      LinearMap.id by ext x; simp]; exact Function.bijective_id
  · intro k hk x _ hx0; obtain rfl : k = 0 := by omega
    obtain ⟨c, rfl⟩ := e0.surjective x; have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
    rw [pow_zero, one_mul, GradedAlgebra.lefschetzBilin_apply,
      show (⟨(0 : ChowRing ℝ M) ^ (0 - 2 * 0) * ((e0 c : ChowRing ℝ M) * (e0 c : ChowRing ℝ M)),
        GradedAlgebra.pow_sub_two_mul_mul_mem_top (chowPiece ℝ M) 0 (chowPiece ℝ M 1).zero_mem hk
          (e0 c).2 (e0 c).2⟩ : chowPiece ℝ M 0) = e0 (c * c) by ext; simp [e0, map_mul],
      show deg (e0 (c * c)) = c * c from e0.symm_apply_apply _]
    exact mul_self_pos.mpr hc0
  · intro k hk; obtain rfl : k = 0 := by omega
    rw [hmix0]; exact zero_le_one
  · intro k hk; obtain rfl : k = 0 := by omega
    rw [hmix0, reducedCharCoeff_zero M (by omega), Int.cast_one]

private lemma bergmanBetaClass_eq_chowFlatClass_of_rank_eq_two {M : Matroid α} [M.Finite]
    (hr : M.rank = 2) (P₀ : M.ProperFlat) : bergmanBetaClass ℝ M = chowFlatClass ℝ M P₀ := by
  obtain ⟨e, _, he_nl⟩ := P₀.exists_mem_sdiff_loops
  rw [← chowBetaClass_eq_bergmanBetaClass ℝ he_nl, chowBetaClass_def,
    chowIncidenceForm_eq_X_of_rank_eq_two ℝ hr he_nl, ← chowFlatClass_def]
  exact chowFlatClass_eq_of_rank_eq_two ℝ hr _ P₀

private lemma reducedCharCoeff_one_eq_card_properFlat_sub_one {M : Matroid α} [M.Finite]
    [M.Loopless] [Fintype M.ProperFlat] (hr : M.rank = 2) :
    M.reducedCharCoeff 1 = ((Fintype.card M.ProperFlat - 1 : ℕ) : ℤ) := by
  classical
  have hrec := unsignedWhitneyFirst_eq_add_reducedCharCoeff M (d := 1) hr le_rfl le_rfl
  rw [Nat.sub_self, reducedCharCoeff_zero M (by omega)] at hrec
  have hrk_bot : M.rk ((⊥ : M.Flat) : Set α) = 0 := by
    rw [Flat.coe_bot, loops, rk_closure_eq, rk_empty]
  have hmu_atom : ∀ F : M.Flat, M.rk (F : Set α) = 1 → M.flatMobius ⊥ F = -1 := fun F hF ↦ by
    have hne : (⊥ : M.Flat) ≠ F := fun h ↦ by rw [h, hF] at hrk_bot; omega
    have hsum := sum_Icc_flatMobius_right M ⊥ F
    rw [ite_eq_right hne, show Finset.Icc (⊥ : M.Flat) F = {⊥, F} by
      ext H; simp only [Finset.mem_Icc, bot_le, true_and, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hHF ↦ ?_, fun h ↦ h.elim (· ▸ bot_le) (· ▸ le_rfl)⟩
      by_contra hnot; push Not at hnot
      have h1 := grade_strictMono (𝕆 := ℕ) (bot_lt_iff_ne_bot.mpr hnot.1)
      have h2 := grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne hHF hnot.2)
      rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, hrk_bot] at h1
      rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, hF] at h2; omega,
      Finset.sum_pair hne, flatMobius_self] at hsum; linarith
  have hfin1 : {F : M.Flat | M.rk (F : Set α) = 1}.Finite := Set.toFinite _
  have hw1 : M.unsignedWhitneyFirst 1 = (Fintype.card M.ProperFlat : ℤ) := by
    rw [unsignedWhitneyFirst_def, pow_one, whitneyFirst_def,
      finsum_mem_eq_finite_toFinset_sum _ hfin1,
      Finset.sum_congr rfl fun F hF ↦ hmu_atom F (hfin1.mem_toFinset.mp hF),
      Finset.sum_const, nsmul_eq_mul, mul_neg_one, neg_one_mul, neg_neg, Nat.cast_inj]
    refine Finset.card_bij (fun F hF ↦ ⟨F,
        bot_lt_iff_ne_bot.mpr fun h0 ↦ by
          have hF1 : M.rk (F : Set α) = 1 := hfin1.mem_toFinset.mp hF
          rw [h0, hrk_bot] at hF1; omega,
        lt_top_iff_ne_top.mpr fun ht ↦ by
          have hF1 : M.rk (F : Set α) = 1 := hfin1.mem_toFinset.mp hF
          rw [ht, Flat.coe_top, rk_ground, hr] at hF1; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg ProperFlat.carrier h) fun P _ ↦ ?_
    refine ⟨P.carrier, hfin1.mem_toFinset.mpr ?_, rfl⟩
    have := P.one_le_rk; have := P.rk_lt_rank; change M.rk (P : Set α) = 1; omega
  obtain ⟨P₀, _, _⟩ := exists_pair_ne_properFlat_of_rank_eq_two hr
  have hcard : 1 ≤ Fintype.card M.ProperFlat := Fintype.card_pos_iff.mpr ⟨P₀⟩
  rw [Nat.cast_sub hcard, Nat.cast_one]; linarith

/-- **Base Case (under standard Lean axioms) 2 (Rank `2`, `d = 1`)**: every finite loopless matroid
`M` of rank `2`
satisfies `M.HasChowKahlerPackage 1`. -/
theorem hasChowKahlerPackage_of_rank_eq_two (M : Matroid α) [M.Finite] [M.Loopless]
    (hr : M.rank = 2) : M.HasChowKahlerPackage 1 := by
  classical
  let _ : Fintype M.ProperFlat := Fintype.ofFinite M.ProperFlat
  let P₀ : M.ProperFlat := (exists_pair_ne_properFlat_of_rank_eq_two hr).choose
  let e0 := chowPieceZeroLinearEquiv ℝ M; let e1 := chowPieceOneLinearEquivOfRankTwo ℝ hr P₀
  let deg : chowPiece ℝ M 1 →ₗ[ℝ] ℝ := e1.symm.toLinearMap
  have hbeta : bergmanBetaClass ℝ M = chowFlatClass ℝ M P₀ :=
    bergmanBetaClass_eq_chowFlatClass_of_rank_eq_two hr P₀
  have hmix0 : GradedAlgebra.mixedIntersection (chowPiece ℝ M) 1 deg
      (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) 0
      (Nat.zero_le 1) = 1 := by
    rw [GradedAlgebra.mixedIntersection_apply,
      show (⟨bergmanBetaClass ℝ M ^ (1 - 0) * bergmanAlphaClass ℝ M ^ 0,
        GradedAlgebra.mixed_pow_mul_mem_top (chowPiece ℝ M) 1
          (bergmanBetaClass_mem_chowPiece_one ℝ M)
          (bergmanAlphaClass_mem_chowPiece_one ℝ M) (Nat.zero_le 1)⟩ : chowPiece ℝ M 1) =
        e1 1 by ext; simp [e1, hbeta]]
    exact e1.symm_apply_apply 1
  have hmix1 : GradedAlgebra.mixedIntersection (chowPiece ℝ M) 1 deg
      (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) 1
      le_rfl = ((Fintype.card M.ProperFlat - 1 : ℕ) : ℝ) := by
    rw [GradedAlgebra.mixedIntersection_apply,
      show (⟨bergmanBetaClass ℝ M ^ (1 - 1) * bergmanAlphaClass ℝ M ^ 1,
        GradedAlgebra.mixed_pow_mul_mem_top (chowPiece ℝ M) 1
          (bergmanBetaClass_mem_chowPiece_one ℝ M)
          (bergmanAlphaClass_mem_chowPiece_one ℝ M) le_rfl⟩ : chowPiece ℝ M 1) =
        e1 ((Fintype.card M.ProperFlat - 1 : ℕ) : ℝ) by
        ext; simp only [Nat.sub_self, pow_zero, pow_one, one_mul, e1,
          coe_chowPieceOneLinearEquivOfRankTwo_apply,
          bergmanAlphaClass_eq_nsmul_of_rank_eq_two ℝ hr P₀, Nat.cast_smul_eq_nsmul]]
    exact e1.symm_apply_apply _
  refine ⟨deg, bergmanBetaClass ℝ M, bergmanBetaClass_mem_chowPiece_one ℝ M,
    ⟨?_, ?_, ?_⟩, ⟨?_, fun _ _ _ hk ↦ by omega⟩, ?_⟩
  · intro k hk; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · refine poincarePairing_bijective_of_oneDim hk e0 e1 fun a b ↦ ?_
      rw [GradedAlgebra.poincarePairing_apply, show (⟨(e0 a : ChowRing ℝ M) * (e1 b : ChowRing ℝ M),
          GradedAlgebra.mul_mem_top_of_le (chowPiece ℝ M) 1 hk (e0 a).2 (e1 b).2⟩ :
          chowPiece ℝ M 1) = e1 (a * b) by
          ext; change algebraMap ℝ (ChowRing ℝ M) a * (b • chowFlatClass ℝ M P₀) =
            (a * b) • chowFlatClass ℝ M P₀; rw [← Algebra.smul_def, smul_smul]]
      exact e1.symm_apply_apply (a * b)
    · refine poincarePairing_bijective_of_oneDim hk e1 e0 fun a b ↦ ?_
      rw [GradedAlgebra.poincarePairing_apply, show (⟨(e1 a : ChowRing ℝ M) * (e0 b : ChowRing ℝ M),
          GradedAlgebra.mul_mem_top_of_le (chowPiece ℝ M) 1 hk (e1 a).2 (e0 b).2⟩ :
          chowPiece ℝ M 1) = e1 (a * b) by
          ext; change (a • chowFlatClass ℝ M P₀) * algebraMap ℝ (ChowRing ℝ M) b =
            (a * b) • chowFlatClass ℝ M P₀; rw [mul_comm, ← Algebra.smul_def, smul_smul, mul_comm]]
      exact e1.symm_apply_apply (a * b)
  · intro k hk; obtain rfl : k = 0 := by omega
    have hcomp : ∀ c : ℝ,
        GradedAlgebra.lefschetzMap (chowPiece ℝ M) 1 (bergmanBetaClass_mem_chowPiece_one ℝ M) 0 hk
          (e0 c) = e1 c := fun c ↦ by
      ext; change bergmanBetaClass ℝ M ^ 1 * algebraMap ℝ (ChowRing ℝ M) c =
        c • chowFlatClass ℝ M P₀; rw [pow_one, hbeta, mul_comm, ← Algebra.smul_def]
    refine ⟨fun x₁ x₂ hEq ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨a₁, rfl⟩ := e0.surjective x₁; obtain ⟨a₂, rfl⟩ := e0.surjective x₂
      rw [hcomp, hcomp] at hEq; exact congrArg e0 (e1.injective hEq)
    · obtain ⟨c, rfl⟩ := e1.surjective y; exact ⟨e0 c, hcomp c⟩
  · intro k hk x _ hx0; obtain rfl : k = 0 := by omega
    obtain ⟨c, rfl⟩ := e0.surjective x; have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
    rw [pow_zero, one_mul, GradedAlgebra.lefschetzBilin_apply,
      show (⟨bergmanBetaClass ℝ M ^ (1 - 2 * 0) * ((e0 c : ChowRing ℝ M) * (e0 c : ChowRing ℝ M)),
        GradedAlgebra.pow_sub_two_mul_mul_mem_top (chowPiece ℝ M) 1
          (bergmanBetaClass_mem_chowPiece_one ℝ M) hk (e0 c).2 (e0 c).2⟩ : chowPiece ℝ M 1) =
        e1 (c * c) by
        ext; change bergmanBetaClass ℝ M ^ 1 * (algebraMap ℝ (ChowRing ℝ M) c *
          algebraMap ℝ (ChowRing ℝ M) c) = (c * c) • chowFlatClass ℝ M P₀
        rw [pow_one, hbeta, ← map_mul, mul_comm, ← Algebra.smul_def],
      show deg (e1 (c * c)) = c * c from e1.symm_apply_apply _]
    exact mul_self_pos.mpr hc0
  · intro k hk; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [hmix0]; exact zero_le_one
    · rw [hmix1]; exact Nat.cast_nonneg _
  · intro k hk; rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [hmix0, reducedCharCoeff_zero M (by omega), Int.cast_one]
    · rw [hmix1, reducedCharCoeff_one_eq_card_properFlat_sub_one hr, Int.cast_natCast]

private lemma not_hasChowKahlerPackage_zero_of_reducedCharCoeff_zero {M : Matroid α} [M.Finite]
    (hr : M.rank ≤ 1) (hmu0 : M.reducedCharCoeff 0 = 0) : ¬ M.HasChowKahlerPackage 0 := by
  rintro ⟨deg, ℓ, hℓ, hKP, _, hmix⟩
  have hvan : chowPiece ℝ M (0 + 1) = ⊥ := by
    rcases (show M.rank = 0 ∨ M.rank = 1 by omega) with hr0 | hr1
    · exact chowPiece_eq_bot_of_rank_eq_zero ℝ hr0 le_rfl
    · exact chowPiece_eq_bot_of_rank_le ℝ (by omega) (by omega)
  let _ : Nontrivial (ChowRing ℝ M) :=
    (chowRingAlgEquivOfRankLeOne ℝ hr).toEquiv.nontrivial_congr.mpr inferInstance
  have hpos := GradedAlgebra.deg_pow_pos_of_satisfiesKahlerPackage (chowPiece ℝ M) 0 hvan hKP
  have h0 := hmix 0 le_rfl
  rw [GradedAlgebra.mixedIntersection_apply, hmu0, Int.cast_zero] at h0
  rw [show (⟨ℓ ^ 0, GradedAlgebra.pow_mem_of_mem_one (chowPiece ℝ M) hℓ 0⟩ : chowPiece ℝ M 0) =
      ⟨bergmanBetaClass ℝ M ^ (0 - 0) * bergmanAlphaClass ℝ M ^ 0,
        GradedAlgebra.mixed_pow_mul_mem_top (chowPiece ℝ M) 0
          (bergmanBetaClass_mem_chowPiece_one ℝ M)
          (bergmanAlphaClass_mem_chowPiece_one ℝ M) le_rfl⟩ by ext; simp, h0] at hpos
  exact lt_irrefl 0 hpos

/-- **Sharpness Counterexample 1 (Loopless Hypothesis)**: there exists a finite rank-`1` matroid on
`Fin 2` with a loop (`¬ M.Loopless`) that fails `M.HasChowKahlerPackage 0`. -/
theorem not_hasChowKahlerPackage_loop_rank_one :
    ∃ M : Matroid (Fin 2), ∃ _ : M.Finite, M.rank = 1 ∧ ¬ M.Loopless ∧
      ¬ M.HasChowKahlerPackage 0 := by
  let v : Fin 2 → ℝ := Pi.single (1 : Fin 2) (1 : ℝ)
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h 1)
  let M : Matroid (Fin 2) := (Submodule.span ℝ {v}).realizedMatroid
  have hrk : M.rank = 1 := by
    rw [Submodule.realizedMatroid_rank_eq_finrank, finrank_span_singleton hv_ne]
  have hloop : M.IsLoop 0 := by
    rw [Submodule.realizedMatroid_isLoop_iff]; intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp [v]
  have hnotL : ¬ M.Loopless := fun hL ↦
    loopless_iff_forall_not_isLoop.mp hL 0 (Set.mem_univ 0) hloop
  have hmu0 : M.reducedCharCoeff 0 = 0 := by
    rw [reducedCharCoeff_def, reducedCharPoly_def, hloop.charPoly_eq_zero, zero_divByMonic,
      Polynomial.coeff_zero, mul_zero]
  exact ⟨M, inferInstance, hrk, hnotL,
    not_hasChowKahlerPackage_zero_of_reducedCharCoeff_zero hrk.le hmu0⟩

/-- **Sharpness Counterexample 2 (Positive-Rank Hypothesis)**: the rank-`0` empty matroid
`emptyOn Empty` is finite and loopless, yet fails `(emptyOn Empty).HasChowKahlerPackage 0`. -/
theorem not_hasChowKahlerPackage_emptyOn :
    (emptyOn Empty).rank = 0 ∧ (emptyOn Empty).Loopless ∧
      ¬ (emptyOn Empty).HasChowKahlerPackage 0 := by
  have hrk : (emptyOn Empty).rank = 0 := by rw [← rk_ground, emptyOn_ground, rk_empty]
  have hL : (emptyOn Empty).Loopless := loopless_iff_forall_not_isLoop.mpr fun _ he ↦ False.elim he
  have hmu0 : (emptyOn Empty).reducedCharCoeff 0 = 0 := by
    have hmon : (Polynomial.X - (1 : Polynomial ℤ)).Monic := by
      rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C 1
    have hdiv : (1 : Polynomial ℤ) /ₘ (Polynomial.X - 1) = 0 := by
      rw [Polynomial.divByMonic_eq_zero_iff hmon, Polynomial.degree_one,
        show (Polynomial.X - (1 : Polynomial ℤ)) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.degree_X_sub_C]
      exact WithBot.coe_lt_coe.mpr zero_lt_one
    rw [reducedCharCoeff_def, reducedCharPoly_def, emptyOn_charPoly, hdiv,
      Polynomial.coeff_zero, mul_zero]
  exact ⟨hrk, hL, not_hasChowKahlerPackage_zero_of_reducedCharCoeff_zero (by omega) hmu0⟩

/-- Under standard Lean axioms, top evaluation: `M.reducedCharCoeff d = MvPolynomial.eval ![1, 0]
M.tuttePoly` for
finite loopless `M` of rank `d + 1`. -/
theorem reducedCharCoeff_top_eq_eval_one_zero_tuttePoly (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) :
    M.reducedCharCoeff d = MvPolynomial.eval ![1, 0] M.tuttePoly := by
  rw [← unsignedWhitneyFirst_rank_eq_reducedCharCoeff M hd, ← hd,
    eval_one_zero_tuttePoly_eq_unsignedWhitneyFirst_rank]

/-- Under standard Lean axioms, internal zero-freeness of `(w_0^+(M), …, w_{r(M)}^+(M))` for
finite loopless `M`. -/
theorem hasNoInternalZerosFin_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] :
    HasNoInternalZerosFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) :=
  hasNoInternalZerosFin_of_pos fun i ↦ unsignedWhitneyFirst_pos M (Nat.lt_succ_iff.mp i.2)

private lemma charPolyCoeff_eq_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] :
    (fun i : Fin (M.rank + 1) ↦ (-1 : ℤ) ^ i.1 * M.charPoly.coeff (M.rank - i.1)) =
      fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1 := by
  funext i
  rw [coeff_charPoly_sub_eq_whitneyFirst M (Nat.lt_succ_iff.mp i.2), unsignedWhitneyFirst_def]

/-- Under standard Lean axioms, internal zero-freeness of unsigned characteristic polynomial
coefficients
`(-1)^i * M.charPoly.coeff (M.rank - i)` for every finite matroid `M`. -/
theorem hasNoInternalZerosFin_charPolyCoeff (M : Matroid α) [M.Finite] :
    HasNoInternalZerosFin (fun i : Fin (M.rank + 1) ↦
      (-1 : ℤ) ^ i.1 * M.charPoly.coeff (M.rank - i.1)) := by
  by_cases hL : M.Loopless
  · rw [charPolyCoeff_eq_unsignedWhitneyFirst M]; exact hasNoInternalZerosFin_unsignedWhitneyFirst M
  · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
    obtain ⟨_, _, he⟩ := hL; intro _ _ _ _ _ hi _
    dsimp only at hi; rw [he.charPoly_eq_zero, Polynomial.coeff_zero, mul_zero] at hi
    exact absurd hi (lt_irrefl 0)
end StandardAxiomsChow

/-! ### 3. Adiprasito–Huh–Katz Kähler Package Theorem -/

section Pillar
/-- **Adiprasito–Huh–Katz Kähler Package for Matroid Chow Rings**
(Adiprasito–Huh–Katz 2018, *Ann. of Math.* 188, 381–452; De Concini–Procesi 1995;
Huh–Katz 2012): for every finite loopless matroid `M` of rank `d + 1`, `ChowRing ℝ M` satisfies
the Kähler package in top degree `d` and `(β_M, α_M)` is a Lorentzian nef pair whose mixed
intersection numbers recover `M.reducedCharCoeff k` (`k ≤ d`). -/
theorem chowRing_kahlerPackage.{u} {α : Type u} (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) : M.HasChowKahlerPackage d := by
  obtain ⟨ℓ, hℓ⟩ := exists_isAmpleChowClass M
  refine ⟨chowDeg M hd, ℓ, hℓ.mem_chowPiece_one,
    satisfiesKahlerPackage_of_isAmpleChowClass hd hℓ, ⟨fun k hk ↦ ?_, fun t ht k hk ↦ ?_⟩,
    fun k hk ↦ mixedIntersection_chowDeg_eq_reducedCharCoeff M hd k hk⟩
  · rw [mixedIntersection_chowDeg_eq_reducedCharCoeff M hd k hk]
    exact_mod_cast reducedCharCoeff_nonneg M (by omega)
  · exact sigPos_mixedWeightBilin_bergmanBeta_bergmanAlpha_le_one M hd t ht k hk
end Pillar

/-! ### 4. Standard Consequences (under standard Lean axioms) -/

section Corollaries
variable {α : Type*}
/-- **Poincaré Symmetry of Chow Ring Betti Numbers**: `finrank ℝ (chowPiece ℝ M k) =
finrank ℝ (chowPiece ℝ M (d - k))` for finite loopless `M` of rank `d + 1` and `k ≤ d`. -/
theorem finrank_chowPiece_symm (M : Matroid α) [M.Finite] [M.Loopless]
    {d k : ℕ} (hd : M.rank = d + 1) (hk : k ≤ d) :
    Module.finrank ℝ (chowPiece ℝ M k) = Module.finrank ℝ (chowPiece ℝ M (d - k)) := by
  obtain ⟨_, _, _, hKP, _, _⟩ := chowRing_kahlerPackage M hd
  exact GradedAlgebra.finrank_eq_finrank_sub_of_satisfiesPoincareDuality
    (chowPiece ℝ M) d hKP.1 k hk

/-- **Unimodality of Chow Ring Betti Numbers**: `k ↦ finrank ℝ (chowPiece ℝ M k)` on `Fin (d + 1)`
is unimodal for every finite loopless matroid `M` of rank `d + 1`. -/
theorem isUnimodalFin_finrank_chowPiece (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) :
    IsUnimodalFin (fun i : Fin (d + 1) ↦ Module.finrank ℝ (chowPiece ℝ M i.1)) := by
  obtain ⟨_, _, _, hKP, _, _⟩ := chowRing_kahlerPackage M hd
  exact GradedAlgebra.isUnimodalFin_finrank_of_satisfiesHardLefschetz (chowPiece ℝ M) d hKP.2.1

/-- **Adiprasito–Huh–Katz Log-Concavity of Reduced Characteristic Coefficients**: for every finite
matroid `M`, `(μ^0(M), …, μ^{r(M) - 1}(M))` on `Fin M.rank → ℤ` is log-concave. -/
theorem isLogConcaveFin_reducedCharCoeff (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun i : Fin M.rank ↦ M.reducedCharCoeff i.1) := by
  by_cases hL : M.Loopless
  · rcases Nat.eq_zero_or_pos M.rank with hr0 | hrpos
    · exact isLogConcaveFin_of_le_two (by omega) _
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hrpos
      obtain ⟨_, _, _, _, hLNP, hmix⟩ := chowRing_kahlerPackage M hd
      have hlcR := hLNP.isLogConcaveFin_mixedIntersection
      intro k hk; have hstep := hlcR k (by omega); dsimp only at hstep ⊢
      rw [hmix k (by omega), hmix (k + 2) (by omega), hmix (k + 1) (by omega)] at hstep
      exact_mod_cast hstep
  · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
    obtain ⟨_, _, he⟩ := hL
    have hzero : ∀ k, M.reducedCharCoeff k = 0 := fun k ↦ by
      rw [reducedCharCoeff_def, reducedCharPoly_def, he.charPoly_eq_zero, zero_divByMonic,
        Polynomial.coeff_zero, mul_zero]
    intro k hk; simp [hzero]

/-- **Adiprasito–Huh–Katz Unimodality of Reduced Characteristic Coefficients**: for every finite
matroid `M` with `1 ≤ M.rank`, `(μ^0(M), …, μ^{r(M) - 1}(M))` on `Fin M.rank → ℤ` is unimodal. -/
theorem isUnimodalFin_reducedCharCoeff (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    IsUnimodalFin (fun i : Fin M.rank ↦ M.reducedCharCoeff i.1) :=
  (isLogConcaveFin_reducedCharCoeff M).isUnimodalFin hr
    (fun i ↦ reducedCharCoeff_nonneg M i.2) (hasNoInternalZerosFin_reducedCharCoeff M)

/-- **Heron–Rota–Welsh Log-Concavity of Unsigned Whitney Numbers** (Adiprasito–Huh–Katz 2018):
`(w_0^+(M), …, w_{r(M)}^+(M))` on `Fin (M.rank + 1) → ℤ` is log-concave for finite loopless `M`. -/
theorem isLogConcaveFin_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] :
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) := by
  rcases Nat.eq_zero_or_pos M.rank with hr0 | hrpos
  · exact isLogConcaveFin_of_le_two (by omega) _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hrpos
    have hlc := isLogConcaveFin_reducedCharCoeff M
    intro k hk; dsimp only
    exact unsignedWhitneyFirst_logConcave_of_reducedCharCoeff M hd
      (fun _ j _ _ _ hkd _ _ ↦ reducedCharCoeff_pos M hd (by omega))
      (fun j hj ↦ by simpa using hlc j (by omega)) (by omega)

/-- **Heron–Rota–Welsh Unimodality of Unsigned Whitney Numbers** (Adiprasito–Huh–Katz 2018):
`(w_0^+(M), …, w_{r(M)}^+(M))` on `Fin (M.rank + 1) → ℤ` is unimodal for finite loopless `M`. -/
theorem isUnimodalFin_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] :
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.1) :=
  (isLogConcaveFin_unsignedWhitneyFirst M).isUnimodalFin (Nat.succ_pos M.rank)
    (fun i ↦ (unsignedWhitneyFirst_pos M (Nat.lt_succ_iff.mp i.2)).le)
    (hasNoInternalZerosFin_unsignedWhitneyFirst M)

/-- **Heron–Rota–Welsh Log-Concavity of Characteristic Polynomial Coefficients**: for every finite
matroid `M` (with or without loops), `(-1)^i * M.charPoly.coeff (M.rank - i)` is log-concave. -/
theorem isLogConcaveFin_charPolyCoeff (M : Matroid α) [M.Finite] :
    IsLogConcaveFin (fun i : Fin (M.rank + 1) ↦
      (-1 : ℤ) ^ i.1 * M.charPoly.coeff (M.rank - i.1)) := by
  by_cases hL : M.Loopless
  · rw [charPolyCoeff_eq_unsignedWhitneyFirst M]; exact isLogConcaveFin_unsignedWhitneyFirst M
  · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
    obtain ⟨_, _, he⟩ := hL; intro k hk; simp [he.charPoly_eq_zero]

/-- **Heron–Rota–Welsh Unimodality of Characteristic Polynomial Coefficients**: for every finite
matroid `M` (with or without loops), `(-1)^i * M.charPoly.coeff (M.rank - i)` is unimodal. -/
theorem isUnimodalFin_charPolyCoeff (M : Matroid α) [M.Finite] :
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦
      (-1 : ℤ) ^ i.1 * M.charPoly.coeff (M.rank - i.1)) := by
  by_cases hL : M.Loopless
  · rw [charPolyCoeff_eq_unsignedWhitneyFirst M]; exact isUnimodalFin_unsignedWhitneyFirst M
  · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
    obtain ⟨_, _, he⟩ := hL
    rw [show (fun i : Fin (M.rank + 1) ↦ (-1 : ℤ) ^ i.1 * M.charPoly.coeff (M.rank - i.1)) =
      fun _ ↦ (0 : ℤ) by funext i; simp [he.charPoly_eq_zero]]
    exact IsUnimodalFin.const M.rank (0 : ℤ)
end Corollaries
end Matroid
