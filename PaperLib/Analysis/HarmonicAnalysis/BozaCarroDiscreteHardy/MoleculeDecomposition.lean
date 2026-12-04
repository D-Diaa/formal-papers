/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomicHardy
public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteMolecules

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Atomic Decomposition of Discrete Molecules on `ℤ^n`

Atomic decomposition of explicit-scale cube molecules
(`PaperLib.BozaCarroDiscreteHardy.IsDiscreteCubeMolecule`) and scale-free Coifman–Weiss molecules
(`PaperLib.BozaCarroDiscreteHardy.IsDiscreteMolecule`) in `H^{p, q, s}_{at}(ℤ^n)` (`1 ≤ n`,
`0 < p ≤ 1`, `1 ≤ q ≤ ∞`, `p < q`, `s ≥ ⌊n(p⁻¹ - 1)⌋`), together with admissible `(q', s')`
extensions, infinitely supported positive witnesses, and point-mass exclusions, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_le_of_cubeMolecule`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCubeMolecule.memDiscreteAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_admissible_le_of_cubeMolecule`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCubeMolecule.memDiscreteAtomicHardy_of_admissible`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_le_of_molecule`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteMolecule.memDiscreteAtomicHardy`,
  `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_admissible_le_of_molecule`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteMolecule.memDiscreteAtomicHardy_of_admissible`,
  `PaperLib.BozaCarroDiscreteHardy.exists_infiniteSupport_isDiscreteCubeMolecule`,
  `PaperLib.BozaCarroDiscreteHardy.exists_infiniteSupport_isDiscreteMolecule`,
  `PaperLib.BozaCarroDiscreteHardy.not_isDiscreteCubeMolecule_single`,
  `PaperLib.BozaCarroDiscreteHardy.not_isDiscreteMolecule_single`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull.
  Amer. Math. Soc. **83** (1977), 569–645.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

section CubeMoleculeDecomp

private lemma inv_q_toReal_lt_inv_p {p : ℝ} (hp₀ : 0 < p) {q : ℝ≥0∞} (hpq : ENNReal.ofReal p < q) :
    q.toReal⁻¹ < p⁻¹ := by
  by_cases hq_top : q = ∞
  · subst hq_top; simpa using inv_pos.mpr hp₀
  · have h := (ENNReal.ofReal_lt_iff_lt_toReal hp₀.le hq_top).mp hpq
    exact (inv_lt_inv₀ (hp₀.trans h) hp₀).mpr h

private lemma multiPow_sub_mem_polySubmodule {n s : ℕ} (x0 : Fin n → ℤ) {β : Fin n → ℕ}
    (hβ : β ∈ polyIdxFinset n s) : (fun j ↦ multiPow (j - x0) β) ∈ polySubmodule n s := by
  simpa [sub_eq_add_neg] using
    translate_mem_polySubmodule (multiPow_mem_polySubmodule (mem_polyIdxFinset.mp hβ)) (-x0)

private lemma sum_eq_zero_of_poly_orthogonal {n s : ℕ} (x0 : Fin n → ℤ) {Q : Finset (Fin n → ℤ)}
    {f : (Fin n → ℤ) → ℂ}
    (horth : ∀ γ ∈ polyIdxFinset n s, ∑ j ∈ Q, multiPow (j - x0) γ * f j = 0) :
    ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q, multiPow j β * f j = 0 := fun β hβ ↦ by
  obtain ⟨d, hd⟩ := isPolyOfDeg_iff.mp ((isPolyOfDeg_def s _).mpr
    (translate_mem_polySubmodule (multiPow_mem_polySubmodule hβ) x0))
  have hexp : ∀ j, multiPow j β = ∑ γ ∈ polyIdxFinset n s, d γ * multiPow (j - x0) γ :=
    fun j ↦ by simpa [sub_add_cancel] using congrFun hd (j - x0)
  simp_rw [hexp, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun γ hγ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, horth γ hγ, mul_zero]

private lemma tsum_poly_mul_eq_zero_of_moment {n s : ℕ} {M : (Fin n → ℤ) → ℂ}
    (hsumm : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → Summable fun j ↦ multiPow j β * M j)
    (hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∑' j : Fin n → ℤ, multiPow j β * M j = 0)
    {P : (Fin n → ℤ) → ℂ} (hP : P ∈ polySubmodule n s) :
    Summable (fun j ↦ P j * M j) ∧ ∑' j : Fin n → ℤ, P j * M j = 0 := by
  obtain ⟨d, rfl⟩ := isPolyOfDeg_iff.mp ((isPolyOfDeg_def s _).mp hP)
  have heq : (fun j ↦ (∑ β ∈ polyIdxFinset n s, d β * multiPow j β) * M j) =
      fun j ↦ ∑ β ∈ polyIdxFinset n s, d β * (multiPow j β * M j) := by
    ext j; simp_rw [Finset.sum_mul, mul_assoc]
  have hs : ∀ β ∈ polyIdxFinset n s, Summable fun j ↦ d β * (multiPow j β * M j) :=
    fun β hβ ↦ (hsumm β (mem_polyIdxFinset.mp hβ)).mul_left (d β)
  rw [heq]; refine ⟨summable_sum hs, (Summable.tsum_finsetSum hs).trans (Finset.sum_eq_zero
    fun β hβ ↦ by rw [tsum_mul_left, hmom β (mem_polyIdxFinset.mp hβ), mul_zero])⟩

private noncomputable def molL (s : ℕ) (R : ℝ) (k : ℕ) : ℕ := 2 ^ k * ((s + 1) * Nat.ceil R)

private noncomputable def molQ {n : ℕ} (x0 : Fin n → ℤ) (s : ℕ) (R : ℝ) (k : ℕ) :
    Finset (Fin n → ℤ) :=
  discreteCube (fun l ↦ x0 l - (molL s R k : ℤ)) (2 * molL s R k + 1)

private noncomputable def molPiece {n : ℕ} (x0 : Fin n → ℤ) (s : ℕ) (R : ℝ)
    (M : (Fin n → ℤ) → ℂ) : ℕ → (Fin n → ℤ) → ℂ
  | 0 => fun j ↦ if j ∈ molQ x0 s R 0 then M j else 0
  | m + 1 => fun j ↦ if j ∈ molQ x0 s R (m + 1) \ molQ x0 s R m then M j else 0

private noncomputable def molProjDiff {n : ℕ} (x0 : Fin n → ℤ) (s : ℕ) (R : ℝ)
    (M : (Fin n → ℤ) → ℂ) (k : ℕ) (j : Fin n → ℤ) : ℂ :=
  if j ∈ molQ x0 s R k then molPiece x0 s R M k j -
    discreteCubePolyProj (fun l ↦ x0 l - (molL s R k : ℤ)) (2 * molL s R k + 1) s
      (molPiece x0 s R M k) j else 0

private lemma molL_mono (s : ℕ) (R : ℝ) (k : ℕ) : molL s R k ≤ molL s R (k + 1) := by
  dsimp only [molL]; rw [pow_succ', mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

private lemma molL_ge_succ (s : ℕ) {R : ℝ} (hR : 1 ≤ R) (k : ℕ) : s + 1 ≤ molL s R k :=
  (Nat.le_mul_of_pos_right (s + 1) (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hR))).trans
    (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)

private lemma molL_ge_two_pow_mul (s : ℕ) (R : ℝ) (k : ℕ) :
    (2 : ℝ) ^ k * R ≤ (molL s R k : ℝ) := by
  dsimp only [molL]; push_cast
  exact mul_le_mul_of_nonneg_left ((Nat.le_ceil R).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (le_add_of_nonneg_left (Nat.cast_nonneg s)))) (by positivity)

private lemma molQ_subset {n : ℕ} (x0 : Fin n → ℤ) (s : ℕ) (R : ℝ) {m k : ℕ} (hmk : m ≤ k) :
    molQ x0 s R m ⊆ molQ x0 s R k := fun j hj ↦ by
  have hLk := monotone_nat_of_le_succ (molL_mono s R) hmk
  dsimp only [molQ] at hj ⊢; rw [mem_discreteCube] at hj ⊢; intro l; have := hj l; omega

private lemma molQ_tendsto_atTop {n : ℕ} (x0 : Fin n → ℤ) (s : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Tendsto (molQ x0 s R) atTop (atTop : Filter (Finset (Fin n → ℤ))) := by
  refine Filter.tendsto_atTop_atTop.mpr fun u ↦
    ⟨u.sup fun j ↦ Finset.univ.sup fun l : Fin n ↦ (j l - x0 l).natAbs, fun k hk j hj ↦ ?_⟩
  dsimp only [molQ]; rw [mem_discreteCube]; intro l
  have h1 : (j l - x0 l).natAbs ≤ k := ((Finset.le_sup (f := fun l : Fin n ↦
    (j l - x0 l).natAbs) (Finset.mem_univ l)).trans (Finset.le_sup (f := fun i ↦
    Finset.univ.sup fun l : Fin n ↦ (i l - x0 l).natAbs) hj)).trans hk
  have h2 : k < molL s R k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.succ_pos s) (Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hR))))
  omega

private lemma molPiece_eq_zero_or {n s : ℕ} (x0 : Fin n → ℤ) (R : ℝ) (M : (Fin n → ℤ) → ℂ) :
    ∀ k j, molPiece x0 s R M k j = 0 ∨ molPiece x0 s R M k j = M j
  | 0, _ => by dsimp only [molPiece]; split_ifs <;> simp
  | _ + 1, _ => by dsimp only [molPiece]; split_ifs <;> simp

private lemma molPiece_eq_zero_of_notMem {n s : ℕ} (x0 : Fin n → ℤ) (R : ℝ)
    (M : (Fin n → ℤ) → ℂ) : ∀ k j, j ∉ molQ x0 s R k → molPiece x0 s R M k j = 0
  | 0, _, hj => by simp [molPiece, hj]
  | _ + 1, _, hj => by simp [molPiece, Finset.mem_sdiff, hj]

private lemma molPiece_lower_bound {n s : ℕ} (x0 : Fin n → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (M : (Fin n → ℤ) → ℂ) (k : ℕ) (j : Fin n → ℤ) (hne : molPiece x0 s R M k j ≠ 0) :
    (2 : ℝ) ^ k / 2 ≤ 1 + discreteLatticeNorm (j - x0) / R := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le
  cases k with
  | zero => norm_num; linarith
  | succ m =>
    have hj_mem : j ∈ molQ x0 s R (m + 1) \ molQ x0 s R m := by
      by_contra hnot
      exact hne (by dsimp only [molPiece]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
    have hj_not := (Finset.mem_sdiff.mp hj_mem).2
    dsimp only [molQ] at hj_not; rw [mem_discreteCube] at hj_not; push Not at hj_not
    obtain ⟨l, hl⟩ := hj_not
    have hLm_z : (molL s R m : ℤ) ≤ |j l - x0 l| := by
      by_cases h : x0 l - (molL s R m : ℤ) ≤ j l
      · have := hl h; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    have hLm_le : (molL s R m : ℝ) ≤ discreteLatticeNorm (j - x0) :=
      (by exact_mod_cast hLm_z : (molL s R m : ℝ) ≤ |((j - x0) l : ℤ)|).trans
        (by simpa [Pi.sub_apply] using abs_coord_le_discreteLatticeNorm (j - x0) l)
    have hpow_le : (2 : ℝ) ^ (m + 1) / 2 ≤ discreteLatticeNorm (j - x0) / R := by
      rw [le_div_iff₀ hR_pos, show (2 : ℝ) ^ (m + 1) / 2 * R =
        (2 : ℝ) ^ m * R by rw [pow_succ]; ring]
      exact (molL_ge_two_pow_mul s R m).trans hLm_le
    linarith

private lemma molPiece_sum_range_eq {n s : ℕ} (x0 : Fin n → ℤ) (R : ℝ) (M : (Fin n → ℤ) → ℂ)
    (m : ℕ) (i : Fin n → ℤ) :
    ∑ k ∈ Finset.range (m + 1), molPiece x0 s R M k i = if i ∈ molQ x0 s R m then M i else 0 := by
  induction m with
  | zero => simp [molPiece]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    change (if i ∈ molQ x0 s R m then M i else 0) +
      (if i ∈ molQ x0 s R (m + 1) \ molQ x0 s R m then M i else 0) = _
    by_cases h1 : i ∈ molQ x0 s R m <;> by_cases h2 : i ∈ molQ x0 s R (m + 1) <;>
      [simp [h1, h2]; exact absurd (molQ_subset x0 s R (Nat.le_succ m) h1) h2;
        simp [h1, h2]; simp [h1, h2]]

private lemma molecule_weighted_piece_le {n : ℕ} {q : ℝ≥0∞} (x0 : Fin n → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (M : (Fin n → ℤ) → ℂ) {α r : ℝ} (hαr : α ≤ r) (k : ℕ) (M_piece : (Fin n → ℤ) → ℂ)
    (hsupp_M : ∀ j, M_piece j = 0 ∨ M_piece j = M j)
    (hlb : ∀ j, M_piece j ≠ 0 → (2 : ℝ) ^ k / 2 ≤ 1 + discreteLatticeNorm (j - x0) / R) :
    eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^ α : ℝ) : ℂ) * M_piece j)
        q Measure.count ≤
      ENNReal.ofReal ((2 : ℝ) ^ (r - α) * ((2 : ℝ) ^ (-(r - α))) ^ k) *
        eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^ r : ℝ) : ℂ) * M j)
          q Measure.count := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let K : ℝ := (2 : ℝ) ^ (r - α) * ((2 : ℝ) ^ (-(r - α))) ^ k
  let w : (Fin n → ℤ) → ℝ := fun j ↦ 1 + discreteLatticeNorm (j - x0) / R
  have hw_pos : ∀ j, 0 < w j := fun j ↦ by
    dsimp only [w]; linarith [div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le]
  have hpt : ∀ j, ‖((w j ^ α : ℝ) : ℂ) * M_piece j‖ ≤
      ‖((K : ℝ) : ℂ) * (((w j ^ r : ℝ) : ℂ) * M j)‖ := fun j ↦ by
    by_cases h0 : M_piece j = 0
    · simp only [h0, mul_zero, norm_zero]; positivity
    · have hpow2 : K = ((2 : ℝ) ^ k / 2) ^ (-(r - α)) := by
        dsimp only [K]; rw [div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num),
          ← pow_rpow_comm (by norm_num), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
      have h1 : 1 ≤ K * w j ^ (r - α) := by
        rw [hpow2, Real.rpow_neg (by positivity),
          le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by positivity) _), mul_one]
        exact Real.rpow_le_rpow (by positivity) (hlb j h0) (sub_nonneg.mpr hαr)
      have hrpow_inv : w j ^ α ≤ K * w j ^ r :=
        (le_mul_of_one_le_left (Real.rpow_nonneg (hw_pos j).le _) h1).trans_eq
          (by rw [mul_assoc, ← Real.rpow_add (hw_pos j), sub_add_cancel])
      rw [(hsupp_M j).resolve_left h0, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hw_pos j).le _), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.rpow_nonneg (hw_pos j).le _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrpow_inv (norm_nonneg _)
  exact (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable hpt).trans_eq
    (eLpNorm_ofReal_mul (by positivity) _)

private lemma rpow_neg_le_mul_molQ_card_rpow {n s : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (x0 : Fin n → ℤ) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    R ^ (-((n : ℝ) * c)) ≤
      (6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * c) * ((2 : ℝ) ^ ((n : ℝ) * c)) ^ k *
        (((molQ x0 s R k).card : ℝ) ^ (-c)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hceil : (Nat.ceil R : ℝ) ≤ 2 * R := by linarith [Nat.ceil_lt_add_one hR_pos.le]
  have hside : 2 * (molL s R k : ℝ) + 1 ≤ 6 * ((s : ℝ) + 1) * (2 : ℝ) ^ k * R := by
    have h3 : (molL s R k : ℝ) ≤ (2 : ℝ) ^ k * (((s : ℝ) + 1) * (2 * R)) := by
      dsimp only [molL]; push_cast; gcongr
    have h1m : 1 ≤ (2 : ℝ) ^ k * ((s : ℝ) + 1) * R := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)) hR
    linarith
  have hcard_le : ((molQ x0 s R k).card : ℝ) ≤ ((6 * ((s : ℝ) + 1)) * (2 : ℝ) ^ k * R) ^ n := by
    dsimp only [molQ]; rw [card_discreteCube]
    exact_mod_cast pow_le_pow_left₀ (by positivity) hside n
  have hQ_pos : (0 : ℝ) < ((molQ x0 s R k).card : ℝ) := by
    dsimp only [molQ]; rw [card_discreteCube]
    exact_mod_cast pow_pos (by omega : 0 < 2 * molL s R k + 1) n
  have hpow := Real.rpow_le_rpow_of_nonpos hQ_pos hcard_le (neg_nonpos.mpr hc)
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity), mul_neg,
    Real.mul_rpow (by positivity) hR_pos.le, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    pow_rpow_comm (by norm_num)] at hpow
  rw [Real.rpow_neg hR_pos.le]
  have hne1 : (6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * c) ≠ 0 := by positivity
  have hne2 : ((2 : ℝ) ^ ((n : ℝ) * c)) ^ k ≠ 0 := by positivity
  exact (le_of_eq (by field_simp [hne1,
    hne2])).trans (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma discreteAtomicHardyEPow_le_of_geometric {n s : ℕ} {p : ℝ} (hp₀ : 0 < p)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q.toReal⁻¹ ≤ p⁻¹) {C r : ℝ} (hC : 0 < C) (hr₀ : 0 < r)
    (hr₁ : r < 1) {Q : ℕ → Finset (Fin n → ℤ)} {f : ℕ → (Fin n → ℤ) → ℂ}
    (hQ : ∀ k, IsDiscreteCube (Q k)) (hsupp : ∀ k j, j ∉ Q k → f k j = 0)
    (hnorm : ∀ k, eLpNorm (f k) q Measure.count ≤
      ENNReal.ofReal ((C * r ^ k) * ((Q k).card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)))
    (hmom : ∀ k (β : Fin n → ℕ), (∑ l : Fin n, β l) ≤ s → ∑ j ∈ Q k, multiPow j β * f k j = 0) :
    (∀ j, Summable fun k ↦ f k j) ∧ discreteAtomicHardyEPow n p q s (fun j ↦ ∑' k, f k j) ≤
      ENNReal.ofReal (C ^ p * (1 - r ^ p)⁻¹) := by
  let lam : ℕ → ℂ := fun k ↦ ((C * r ^ k : ℝ) : ℂ)
  let atom : ℕ → (Fin n → ℤ) → ℂ := fun k ↦ (lam k)⁻¹ • f k
  have hlam_pos : ∀ k, 0 < C * r ^ k := fun k ↦ mul_pos hC (pow_pos hr₀ k)
  have hf_summ : ∀ j, Summable fun k ↦ f k j := fun j ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr₀.le hr₁).mul_left C) fun k ↦ by
      have h1 : (1 : ℝ) ≤ ((Q k).card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (hQ k).card_pos
      have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
      have he := (eNorm_le_eLpNorm_count (f k) j hq0).trans (hnorm k)
      rw [← ofReal_norm] at he
      exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he).trans (mul_le_of_le_one_right
        (hlam_pos k).le (Real.rpow_le_one_of_one_le_of_nonpos h1 (sub_nonpos.mpr hqp)))
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr₀ _
  have hrp_lt : r ^ p < 1 := Real.rpow_lt_one hr₀.le hr₁ hp₀
  have hnorm_pow : ∀ k, ‖lam k‖ ^ p = C ^ p * (r ^ p) ^ k := fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hlam_pos k).le,
      Real.mul_rpow hC.le (pow_nonneg hr₀.le k), pow_rpow_comm hr₀.le]
  have hdecomp : IsDiscreteAtomicDecomp p q s (fun j ↦ ∑' k, f k j) lam Q atom :=
    { atom := fun k ↦ (isDiscretePQAtom_def.mpr ⟨hQ k, fun j hj ↦ by simp [atom, hsupp k j hj], by
        dsimp only [atom]; rw [eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (hlam_pos k).le]
        refine (mul_le_mul_of_nonneg_left (hnorm k) bot_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hlam_pos k).le), ← mul_assoc,
          inv_mul_cancel₀ (hlam_pos k).ne', one_mul], fun β hβ ↦ by
        simp only [atom, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (lam k)⁻¹, ← Finset.mul_sum,
          hmom k β hβ, mul_zero]⟩)
      summable_rpow := by
        simp_rw [hnorm_pow]; exact (summable_geometric_of_lt_one hrp_pos.le hrp_lt).mul_left (C ^ p)
      hasSum := fun j ↦ by
        have heq : (fun k ↦ lam k * atom k j) = fun k ↦ f k j := funext fun k ↦ by
          dsimp only [atom]; rw [Pi.smul_apply, smul_eq_mul,
            mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hlam_pos k).ne')]
        simpa only [heq] using (hf_summ j).hasSum }
  refine ⟨hf_summ, (discreteAtomicHardyEPow_le_of_decomp hdecomp).trans ?_⟩
  have heq : (fun k : ℕ ↦ ‖lam k‖ₑ ^ p) = fun k ↦ ENNReal.ofReal (C ^ p * (r ^ p) ^ k) :=
    funext fun k ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le, hnorm_pow]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one hrp_pos.le hrp_lt).mul_left (C ^ p)),
    tsum_mul_left, tsum_geometric_of_lt_one hrp_pos.le hrp_lt]

private lemma cubeMolecule_projDiff_part {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) (s : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ C₁ > (0 : ℝ), ∀ (x0 : Fin n → ℤ) {R : ℝ}, 1 ≤ R → ∀ (M : (Fin n → ℤ) → ℂ),
      IsDiscreteCubeMolecule n p q s eps x0 R M →
      (∀ j, Summable fun k ↦ molProjDiff x0 s R M k j) ∧
        discreteAtomicHardyEPow n p q s (fun j ↦ ∑' k, molProjDiff x0 s R M k j) ≤
          ENNReal.ofReal C₁ := by
  obtain ⟨Cp, _, hproj⟩ := exists_discreteCubePolyProj_eLpNorm_le n s
  let μ : ℝ := moleculeExponent n p q s eps; let qd : ℝ := p⁻¹ - q.toReal⁻¹
  have hqd_pos : 0 < qd := sub_pos.mpr (inv_q_toReal_lt_inv_p hp₀ hpq)
  have hμ_ge : qd + eps ≤ μ := by
    have hm := le_max_left 0 ((s : ℝ) / n - (1 / p - 1))
    rw [one_div p] at hm; dsimp only [μ, qd]
    rw [moleculeExponent_def, one_div p, one_div q.toReal]; linarith
  have hμ_nn : 0 ≤ (n : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  let r_g : ℝ := (2 : ℝ) ^ (-((n : ℝ) * eps))
  have hr_g_pos : 0 < r_g := Real.rpow_pos_of_pos (by norm_num) _
  have hr_g_lt : r_g < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; nlinarith)
  let Cg : ℝ := (1 + (Cp : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * μ) * (6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * qd)
  refine ⟨Cg ^ p * (1 - r_g ^ p)⁻¹, mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one hr_g_pos.le hr_g_lt hp₀))), fun x0 R hR M hM ↦ ?_⟩
  have hg_norm : ∀ k, eLpNorm (molProjDiff x0 s R M k) q Measure.count ≤ ENNReal.ofReal
      ((Cg * r_g ^ k) * ((molQ x0 s R k).card : ℝ) ^ (q.toReal⁻¹ - p⁻¹)) := fun k ↦ by
    have hMp_le := molecule_weighted_piece_le (q := q) x0 hR M hμ_nn k (molPiece x0 s R M k)
      (molPiece_eq_zero_or x0 R M k) (molPiece_lower_bound x0 hR M k)
    simp only [Real.rpow_zero, Complex.ofReal_one, one_mul] at hMp_le
    have hMp_ind : (molQ x0 s R k : Set (Fin n → ℤ)).indicator (molPiece x0 s R M k) =
        molPiece x0 s R M k := funext fun j ↦ by
      rw [Set.indicator_apply]; simp only [Finset.mem_coe]
      split_ifs with h <;> [rfl; exact (molPiece_eq_zero_of_notMem x0 R M k j h).symm]
    have hg_eq : molProjDiff x0 s R M k =
        (molQ x0 s R k : Set (Fin n → ℤ)).indicator (molPiece x0 s R M k) -
          (molQ x0 s R k : Set (Fin n → ℤ)).indicator (discreteCubePolyProj
            (fun l ↦ x0 l - (molL s R k : ℤ)) (2 * molL s R k + 1) s (molPiece x0 s R M k)) :=
      funext fun j ↦ by
        dsimp only [molProjDiff]; simp only [Pi.sub_apply, Set.indicator_apply, Finset.mem_coe]
        split_ifs <;> simp
    have hg_eLp : eLpNorm (molProjDiff x0 s R M k) q Measure.count ≤
        ENNReal.ofReal (1 + (Cp : ℝ)) * eLpNorm (molPiece x0 s R M k) q Measure.count := calc
      eLpNorm (molProjDiff x0 s R M k) q Measure.count
          ≤ eLpNorm ((molQ x0 s R k : Set _).indicator (molPiece x0 s R M k)) q Measure.count +
              eLpNorm ((molQ x0 s R k : Set _).indicator (discreteCubePolyProj
                (fun l ↦ x0 l - (molL s R k : ℤ)) (2 * molL s R k + 1) s (molPiece x0 s R M k)))
                q Measure.count := by rw [hg_eq]; exact eLpNorm_sub_le hq
        _ ≤ eLpNorm (molPiece x0 s R M k) q Measure.count + (Cp : ℝ≥0∞) *
              eLpNorm ((molQ x0 s R k : Set _).indicator (molPiece x0 s R M k)) q Measure.count :=
            add_le_add (by rw [hMp_ind]) (hproj _ (2 * molL s R k + 1) (by omega) hq _)
        _ = ENNReal.ofReal (1 + (Cp : ℝ)) * eLpNorm (molPiece x0 s R M k) q Measure.count := by
            rw [hMp_ind, ENNReal.ofReal_add zero_le_one Cp.coe_nonneg, ENNReal.ofReal_one,
              ENNReal.ofReal_coe_nnreal, add_mul, one_mul]
    have hR_to_Q := rpow_neg_le_mul_molQ_card_rpow (s := s) hR x0 hqd_pos.le k
    have h2_decay : ((2 : ℝ) ^ (-((n : ℝ) * μ))) ^ k * ((2 : ℝ) ^ ((n : ℝ) * qd)) ^ k ≤
        r_g ^ k := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ k
      dsimp only [r_g]; rw [← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hMp_real := hMp_le.trans (mul_le_mul_of_nonneg_left hM.weighted_eLpNorm_le bot_le)
    rw [← ENNReal.ofReal_mul (by positivity)] at hMp_real
    refine ((hg_eLp.trans (mul_le_mul_of_nonneg_left hMp_real bot_le)).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show q.toReal⁻¹ - p⁻¹ = -qd by dsimp only [qd]; ring,
      show (n : ℝ) * -qd = -((n : ℝ) * qd) by ring, sub_zero]
    calc (1 + (Cp : ℝ)) * ((2 : ℝ) ^ ((n : ℝ) * μ) * ((2 : ℝ) ^ (-((n : ℝ) * μ))) ^ k *
          R ^ (-((n : ℝ) * qd)))
        ≤ (1 + (Cp : ℝ)) * ((2 : ℝ) ^ ((n : ℝ) * μ) * ((2 : ℝ) ^ (-((n : ℝ) * μ))) ^ k *
            ((6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * qd) * ((2 : ℝ) ^ ((n : ℝ) * qd)) ^ k *
              ((molQ x0 s R k).card : ℝ) ^ (-qd))) := by gcongr
      _ = Cg * (((2 : ℝ) ^ (-((n : ℝ) * μ))) ^ k * ((2 : ℝ) ^ ((n : ℝ) * qd)) ^ k) *
            ((molQ x0 s R k).card : ℝ) ^ (-qd) := by dsimp only [Cg]; ring
      _ ≤ Cg * r_g ^ k * ((molQ x0 s R k).card : ℝ) ^ (-qd) := by gcongr
  exact discreteAtomicHardyEPow_le_of_geometric hp₀ hq (by linarith) (by positivity) hr_g_pos
    hr_g_lt (fun k ↦ isDiscreteCube_discreteCube _ (by omega))
    (fun k j hj ↦ by dsimp only [molProjDiff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj)
    hg_norm (fun k β hβ ↦ by
      have hg_eq : ∀ j ∈ molQ x0 s R k, molProjDiff x0 s R M k j = molPiece x0 s R M k j -
          discreteCubePolyProj (fun l ↦ x0 l - (molL s R k : ℤ)) (2 * molL s R k + 1) s
            (molPiece x0 s R M k) j := fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
      have hdeg := (isPolyOfDeg_def s _).mpr (multiPow_mem_polySubmodule hβ)
      exact (Finset.sum_congr rfl fun j hj ↦ by rw [hg_eq j hj]).trans
        (sum_mul_sub_discreteCubePolyProj_eq_zero _ _ s _ hdeg))

private lemma multiPow_sub_norm_le {n : ℕ} (x0 : Fin n → ℤ) {R : ℝ} (hR : 1 ≤ R)
    (β : Fin n → ℕ) (j : Fin n → ℤ) : ‖multiPow (j - x0) β‖ ≤
    R ^ (∑ l : Fin n, β l) * (1 + discreteLatticeNorm (j - x0) / R) ^ (∑ l : Fin n, β l) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le
  rw [multiPow_def, norm_prod, ← mul_pow, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [norm_pow, Complex.norm_intCast]; gcongr with l
  calc |((j - x0) l : ℝ)| ≤ discreteLatticeNorm (j - x0) := abs_coord_le_discreteLatticeNorm _ l
    _ = R * (discreteLatticeNorm (j - x0) / R) := (mul_div_cancel₀ _ hR_pos.ne').symm
    _ ≤ R * (1 + discreteLatticeNorm (j - x0) / R) := by nlinarith

private lemma cubeMolecule_abel_part {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp₀ : 0 < p)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ C₂ > (0 : ℝ), ∀ (x0 : Fin n → ℤ) {R : ℝ}, 1 ≤ R → ∀ (M : (Fin n → ℤ) → ℂ),
      IsDiscreteCubeMolecule n p q s eps x0 R M →
      (∀ j, Summable fun k ↦ molProjDiff x0 s R M k j) →
      ∃ H : (Fin n → ℤ) → ℂ,
        discreteAtomicHardyEPow n p q s H ≤ ENNReal.ofReal C₂ ∧
          ∀ j, (∑' k, molProjDiff x0 s R M k j) + H j = M j := by
  obtain ⟨Cd, hCd, hdual⟩ := exists_dualPolyBasis_cube n s
  obtain ⟨Csh, hCsh, hsh⟩ := exists_tsum_norm_mul_le_of_weighted_eLpNorm hn hq (half_pos heps)
  let μ : ℝ := moleculeExponent n p q s eps
  have h1q_le : q.toReal⁻¹ ≤ 1 := by
    by_cases hq_top : q = ∞
    · subst hq_top; simp
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hq_top hq)
  have hp_max : (s : ℝ) / n ≤ 1 / p - 1 + max 0 ((s : ℝ) / n - (1 / p - 1)) := by
    rcases le_total ((s : ℝ) / n) (1 / p - 1) with hle | hle
    · rw [max_eq_left (sub_nonpos.mpr hle), add_zero]; exact hle
    · rw [max_eq_right (sub_nonneg.mpr hle), add_sub_cancel]
  let a₀ : ℝ := (n : ℝ) * (1 - q.toReal⁻¹ + eps / 2)
  let rh : ℝ := (2 : ℝ) ^ (-((n : ℝ) * (eps / 2)))
  have hrh_pos : 0 < rh := Real.rpow_pos_of_pos (by norm_num) _
  have hrh_lt : rh < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr hn) (half_pos heps)))
  let CS : ℝ := Csh * (2 : ℝ) ^ ((n : ℝ) * μ) * (1 - rh)⁻¹
  have hCS_pos : 0 < CS := mul_pos (mul_pos hCsh (Real.rpow_pos_of_pos (by norm_num) _))
    (inv_pos.mpr (sub_pos.mpr hrh_lt))
  let Ch : ℝ := ((polyIdxFinset n s).card : ℝ) * 2 * Cd * CS *
    (6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * p⁻¹) * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) + 1
  refine ⟨Ch ^ p * (1 - rh ^ p)⁻¹, mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one hrh_pos.le hrh_lt hp₀))),
      fun x0 R hR M hM hg_summ ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  classical
  choose ψ hψ_mem hψ_dual hψ_bd using fun k ↦ hdual x0 (molL s R k) (molL_ge_succ s hR k)
  let ψ_ext : ℕ → (Fin n → ℕ) → (Fin n → ℤ) → ℂ :=
    fun k β j ↦ if j ∈ molQ x0 s R k then ψ k β j else 0
  let c : ℕ → (Fin n → ℕ) → ℂ :=
    fun m β ↦ ∑ i ∈ molQ x0 s R m, multiPow (i - x0) β * molPiece x0 s R M m i
  let S : ℕ → (Fin n → ℕ) → ℂ := fun k β ↦ ∑' m : ℕ, c (k + 1 + m) β
  let h : ℕ → (Fin n → ℤ) → ℂ :=
    fun k j ↦ ∑ β ∈ polyIdxFinset n s, S k β * (ψ_ext (k + 1) β j - ψ_ext k β j)
  let rExp : (Fin n → ℕ) → ℝ := fun β ↦ (n : ℝ) * μ - (∑ l : Fin n, β l : ℕ) - a₀
  let w : (Fin n → ℤ) → ℝ := fun j ↦ 1 + discreteLatticeNorm (j - x0) / R
  have hw_pos : ∀ j, 0 < w j := fun j ↦
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le)
  have hr_bounds : ∀ β ∈ polyIdxFinset n s, (n : ℝ) * (eps / 2) ≤ rExp β ∧ rExp β ≤ (n : ℝ) * μ ∧
      (∀ m, ‖c m β‖ ≤ Csh * (2 : ℝ) ^ ((n : ℝ) * μ) *
        R ^ ((n : ℝ) + (∑ l, β l : ℕ) - (n : ℝ) / p) * ((2 : ℝ) ^ (-rExp β)) ^ m) := fun β hβ ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hβ_le : ((∑ l : Fin n, β l : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast mem_polyIdxFinset.mp hβ
    have hr_lb : (n : ℝ) * (eps / 2) ≤ rExp β := by
      have hns := (by field_simp [hn_pos.ne'] : (s : ℝ) = (n : ℝ) * ((s : ℝ) / n)).trans_le
        (mul_le_mul_of_nonneg_left hp_max hn_pos.le)
      have hrew : rExp β = (n : ℝ) * (eps / 2) +
          ((n : ℝ) * (1 / p - 1 + max 0 ((s : ℝ) / n - (1 / p - 1))) -
            ((∑ l : Fin n, β l : ℕ) : ℝ)) := by
        dsimp only [rExp, a₀, μ]; rw [moleculeExponent_def, one_div q.toReal]; ring
      rw [hrew]
      exact le_add_of_nonneg_right (sub_nonneg.mpr (hβ_le.trans hns))
    have hr_ub : rExp β ≤ (n : ℝ) * μ := by
      have h2 : 0 ≤ a₀ :=
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg (sub_nonneg.mpr h1q_le) (half_pos heps).le)
      dsimp only [rExp]
      linarith only [h2, show (0 : ℝ) ≤ ((∑ l : Fin n, β l : ℕ) : ℝ) by positivity]
    refine ⟨hr_lb, hr_ub, fun m ↦ ?_⟩
    let dβ : ℝ := (∑ l : Fin n, β l : ℕ); let αβ : ℝ := a₀ + dβ
    have hαr : αβ ≤ (n : ℝ) * μ := by
      have hr_nn : 0 ≤ rExp β := (mul_nonneg (Nat.cast_nonneg _) (half_pos heps).le).trans hr_lb
      dsimp only [αβ, dβ]; dsimp only [rExp] at hr_nn; linarith only [hr_nn]
    have hMp := molecule_weighted_piece_le (q := q) x0 hR M (α := αβ) (r := (n : ℝ) * μ) hαr m
      (molPiece x0 s R M m) (molPiece_eq_zero_or x0 R M m) (molPiece_lower_bound x0 hR M m)
    rw [show (n : ℝ) * μ - αβ = rExp β by dsimp only [αβ, dβ, rExp]; ring] at hMp
    let F : (Fin n → ℤ) → ℂ := fun j ↦ multiPow (j - x0) β * molPiece x0 s R M m j
    have hpt_F : ∀ j, ‖((w j ^ a₀ : ℝ) : ℂ) * F j‖ ≤
        ‖((R ^ dβ : ℝ) : ℂ) * (((w j ^ αβ : ℝ) : ℂ) * molPiece x0 s R M m j)‖ := fun j ↦ by
      dsimp only [F]; simp only [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (hw_pos j).le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hR_pos.le _)]
      have hpow : w j ^ a₀ * w j ^ (∑ l, β l) = w j ^ αβ := by
        rw [← Real.rpow_natCast _ (∑ l, β l), ← Real.rpow_add (hw_pos j)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (multiPow_sub_norm_le x0 hR β j) (norm_nonneg _))
          (Real.rpow_nonneg (hw_pos j).le _)).trans_eq
        (by rw [← Real.rpow_natCast R (∑ l, β l), ← mul_assoc, mul_left_comm (w j ^ a₀), hpow]
            dsimp only [dβ]; ring)
    have heLp_F : eLpNorm (fun j ↦ ((w j ^ a₀ : ℝ) : ℂ) * F j) q Measure.count ≤
        ENNReal.ofReal (R ^ dβ * (2 : ℝ) ^ rExp β * ((2 : ℝ) ^ (-rExp β)) ^ m *
          R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹))) := by
      have h1 := (eLpNorm_mono (p := q) (measurable_of_countable _).aestronglyMeasurable
        hpt_F).trans_eq (eLpNorm_ofReal_mul (Real.rpow_nonneg hR_pos.le _) _)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left
        (hMp.trans (mul_le_mul_of_nonneg_left hM.weighted_eLpNorm_le bot_le)) bot_le)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at h2
      exact h2.trans_eq (congrArg ENNReal.ofReal (by ring))
    obtain ⟨hF_summ, hF_ts⟩ := hsh x0 hR F (by positivity) heLp_F
    have h2r_le : (2 : ℝ) ^ rExp β ≤ (2 : ℝ) ^ ((n : ℝ) * μ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_ub
    have hR_exp : R ^ ((n : ℝ) * (1 - q.toReal⁻¹)) * (R ^ dβ * R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹))) =
        R ^ ((n : ℝ) + dβ - (n : ℝ) / p) := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
    calc ‖c m β‖ ≤ ∑' j, ‖F j‖ :=
          (norm_sum_le _ _).trans (hF_summ.sum_le_tsum (molQ x0 s R m) fun _ _ ↦ norm_nonneg _)
      _ ≤ Csh * R ^ ((n : ℝ) * (1 - q.toReal⁻¹)) * (R ^ dβ * (2 : ℝ) ^ rExp β *
            ((2 : ℝ) ^ (-rExp β)) ^ m * R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹))) := hF_ts
      _ ≤ Csh * (2 : ℝ) ^ ((n : ℝ) * μ) * R ^ ((n : ℝ) + dβ - (n : ℝ) / p) *
            ((2 : ℝ) ^ (-rExp β)) ^ m := by
          rw [← hR_exp]
          have : 0 ≤ Csh * (R ^ ((n : ℝ) * (1 - q.toReal⁻¹)) *
              (R ^ dβ * R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹)))) * ((2 : ℝ) ^ (-rExp β)) ^ m := by
            positivity
          nlinarith only [h2r_le, this]
  have hc_summ : ∀ β ∈ polyIdxFinset n s, Summable fun m ↦ c m β := fun β hβ ↦ by
    obtain ⟨hr_lb, _, hcm⟩ := hr_bounds β hβ
    have h2_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (neg_le_neg hr_lb : -rExp β ≤ -((n : ℝ) * (eps / 2)))
    exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hrh_pos.le hrh_lt).mul_left _)
      fun m ↦ (hcm m).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) h2_le m) (by positivity))
  have hS_bound : ∀ k, ∀ β ∈ polyIdxFinset n s, ‖S k β‖ ≤ CS *
      R ^ ((n : ℝ) + (∑ l, β l : ℕ) - (n : ℝ) / p) * ((2 : ℝ) ^ (-rExp β)) ^ k := fun k β hβ ↦ by
    obtain ⟨hr_lb, _, hcm⟩ := hr_bounds β hβ; let rβ := (2 : ℝ) ^ (-rExp β)
    have hrβ_pos : 0 < rβ := Real.rpow_pos_of_pos (by norm_num) _
    have hrβ_le : rβ ≤ rh :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hr_lb)
    have hrβ_lt : rβ < 1 := hrβ_le.trans_lt hrh_lt
    let K0 : ℝ := Csh * (2 : ℝ) ^ ((n : ℝ) * μ) * R ^ ((n : ℝ) + (∑ l, β l : ℕ) - (n : ℝ) / p)
    have hterm_eq : ∀ m, K0 * rβ ^ (k + 1 + m) = K0 * rβ ^ (k + 1) * rβ ^ m :=
      fun m ↦ by rw [pow_add]; ring
    have hs_tail : Summable fun m ↦ ‖c (k + 1 + m) β‖ := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hrβ_pos.le hrβ_lt).mul_left _) fun m ↦ by
        rw [norm_norm]; exact (hcm _).trans_eq (hterm_eq m)
    have hts_bd := (hs_tail.tsum_le_tsum (fun m ↦ (hcm _).trans_eq (hterm_eq m))
      ((summable_geometric_of_lt_one hrβ_pos.le hrβ_lt).mul_left _)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hrβ_pos.le hrβ_lt])
    have hpow_le : rβ ^ (k + 1) ≤ rβ ^ k :=
      (pow_succ _ _).le.trans (mul_le_of_le_one_right (pow_nonneg hrβ_pos.le k) hrβ_lt.le)
    have hinv_le : (1 - rβ)⁻¹ ≤ (1 - rh)⁻¹ :=
      (inv_le_inv₀ (sub_pos.mpr hrβ_lt) (sub_pos.mpr hrh_lt)).mpr (sub_le_sub_left hrβ_le 1)
    exact (norm_tsum_le_tsum_norm hs_tail).trans (hts_bd.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hinv_le (by positivity)
        (by positivity)).trans_eq (by dsimp only [CS, K0, rβ]; ring)))
  have hnorm_h : ∀ k, eLpNorm (h k) ∞ Measure.count ≤
      ENNReal.ofReal ((Ch * rh ^ k) * ((molQ x0 s R (k + 1)).card : ℝ) ^
        ((∞ : ℝ≥0∞).toReal⁻¹ - p⁻¹)) := fun k ↦ by
    have hpt : ∀ j : Fin n → ℤ,
        ‖h k j‖ ≤ (Ch * rh ^ k) * ((molQ x0 s R (k + 1)).card : ℝ) ^ (-p⁻¹) := fun j ↦ by
      have hψ_diff : ∀ β ∈ polyIdxFinset n s, ‖ψ_ext (k + 1) β j - ψ_ext k β j‖ ≤
          2 * Cd * ((2 : ℝ) ^ (-((n : ℝ) + (∑ l : Fin n, β l : ℕ)))) ^ k *
            R ^ (-((n : ℝ) + (∑ l : Fin n, β l : ℕ))) := fun β hβ ↦ by
        let uβ : ℝ := (n : ℝ) + (∑ l : Fin n, β l : ℕ)
        have huβ : 0 ≤ uβ := by dsimp only [uβ]; positivity
        have hbd_m : ∀ m, (2 : ℝ) ^ k * R ≤ (molL s R m : ℝ) →
            ‖ψ_ext m β j‖ ≤ Cd * ((2 : ℝ) ^ (-uβ)) ^ k * R ^ (-uβ) := fun m hm ↦ by
          by_cases hjm : j ∈ molQ x0 s R m
          · dsimp only [ψ_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h]
            have h2 : (molL s R m : ℝ) ^ (-((n + ∑ l : Fin n, β l : ℕ) : ℝ)) ≤
                ((2 : ℝ) ^ k * R) ^ (-uβ) := by
              rw [show -((n + ∑ l : Fin n, β l : ℕ) : ℝ) = -uβ by dsimp only [uβ]; push_cast; rfl]
              exact Real.rpow_le_rpow_of_nonpos (by positivity) hm (neg_nonpos.mpr huβ)
            have h3 : ((2 : ℝ) ^ k * R) ^ (-uβ) = ((2 : ℝ) ^ (-uβ)) ^ k * R ^ (-uβ) := by
              rw [Real.mul_rpow (by positivity) hR_pos.le, pow_rpow_comm (by norm_num)]
            exact (hψ_bd m β hβ j hjm).trans
              ((mul_le_mul_of_nonneg_left h2 hCd.le).trans_eq (by rw [h3]; ring))
          · simp only [ψ_ext, ite_eq_right_iff.mpr fun h ↦ absurd h hjm, norm_zero]; positivity
        exact (norm_sub_le _ _).trans ((add_le_add
          (hbd_m (k + 1) ((molL_ge_two_pow_mul s R k).trans (Nat.cast_le.mpr (molL_mono s R k))))
          (hbd_m k (molL_ge_two_pow_mul s R k))).trans_eq (by dsimp only [uβ]; ring))
      have hR_Q := rpow_neg_le_mul_molQ_card_rpow (s := s) hR x0 (inv_nonneg.mpr hp₀.le) (k + 1)
      have hterm : ∀ β ∈ polyIdxFinset n s, ‖S k β * (ψ_ext (k + 1) β j - ψ_ext k β j)‖ ≤
          2 * Cd * CS * (6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * p⁻¹) * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) *
            rh ^ k * ((molQ x0 s R (k + 1)).card : ℝ) ^ (-p⁻¹) := fun β hβ ↦ by
        rw [norm_mul]
        have h2_comb : ((2 : ℝ) ^ (-rExp β)) ^ k * ((2 : ℝ) ^ (-((n : ℝ) + (∑ l, β l : ℕ)))) ^ k *
            ((2 : ℝ) ^ ((n : ℝ) * p⁻¹)) ^ k ≤ rh ^ k := by
          rw [← mul_pow, ← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ k
          dsimp only [rh]; rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hm := le_max_left 0 ((s : ℝ) / n - (1 / p - 1))
          have h1 : -rExp β + -((n : ℝ) + (∑ l, β l : ℕ)) + (n : ℝ) * p⁻¹ =
              -((n : ℝ) * (eps / 2 + max 0 ((s : ℝ) / n - (1 / p - 1)))) := by
            dsimp only [rExp, a₀, μ]; rw [moleculeExponent_def, one_div p, one_div q.toReal]; ring
          rw [h1]
          exact neg_le_neg (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right hm) (Nat.cast_nonneg n))
        have hR_comb : R ^ ((n : ℝ) + (∑ l, β l : ℕ) - (n : ℝ) / p) *
            R ^ (-((n : ℝ) + (∑ l, β l : ℕ))) = R ^ (-((n : ℝ) * p⁻¹)) := by
          rw [← Real.rpow_add hR_pos]; congr 1; ring
        calc ‖S k β‖ * ‖ψ_ext (k + 1) β j - ψ_ext k β j‖
            ≤ (CS * R ^ ((n : ℝ) + (∑ l, β l : ℕ) - (n : ℝ) / p) * ((2 : ℝ) ^ (-rExp β)) ^ k) *
                (2 * Cd * ((2 : ℝ) ^ (-((n : ℝ) + (∑ l, β l : ℕ)))) ^ k *
                  R ^ (-((n : ℝ) + (∑ l, β l : ℕ)))) :=
              mul_le_mul (hS_bound k β hβ) (hψ_diff β hβ) (norm_nonneg _) (by positivity)
          _ = 2 * Cd * CS * (((2 : ℝ) ^ (-rExp β)) ^ k *
                ((2 : ℝ) ^ (-((n : ℝ) + (∑ l, β l : ℕ)))) ^ k) * R ^ (-((n : ℝ) * p⁻¹)) := by
              rw [← hR_comb]; ring
          _ ≤ 2 * Cd * CS * (((2 : ℝ) ^ (-rExp β)) ^ k *
                ((2 : ℝ) ^ (-((n : ℝ) + (∑ l, β l : ℕ)))) ^ k) *
                ((6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * p⁻¹) * ((2 : ℝ) ^ ((n : ℝ) * p⁻¹)) ^ (k + 1) *
                  ((molQ x0 s R (k + 1)).card : ℝ) ^ (-p⁻¹)) := by gcongr
          _ = 2 * Cd * CS * (6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * p⁻¹) * (2 : ℝ) ^ ((n : ℝ) * p⁻¹) *
                (((2 : ℝ) ^ (-rExp β)) ^ k * ((2 : ℝ) ^ (-((n : ℝ) + (∑ l, β l : ℕ)))) ^ k *
                  ((2 : ℝ) ^ ((n : ℝ) * p⁻¹)) ^ k) * ((molQ x0 s R (k + 1)).card : ℝ) ^ (-p⁻¹) := by
              rw [pow_succ]; ring
          _ ≤ _ := by gcongr
      calc ‖h k j‖ ≤ ∑ β ∈ polyIdxFinset n s, ‖S k β * (ψ_ext (k + 1) β j - ψ_ext k β j)‖ :=
            norm_sum_le _ _
        _ ≤ ((polyIdxFinset n s).card : ℝ) * (2 * Cd * CS * (6 * ((s : ℝ) + 1)) ^ ((n : ℝ) * p⁻¹) *
              (2 : ℝ) ^ ((n : ℝ) * p⁻¹) * rh ^ k * ((molQ x0 s R (k + 1)).card : ℝ) ^ (-p⁻¹)) :=
            (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (Ch * rh ^ k) * ((molQ x0 s R (k + 1)).card : ℝ) ^ (-p⁻¹) := by
            dsimp only [Ch]
            have : 0 ≤ rh ^ k * ((molQ x0 s R (k + 1)).card : ℝ) ^ (-p⁻¹) := by positivity
            nlinarith only [this]
    exact (eLpNorm_le_of_ae_bound (p := ∞) (μ := Measure.count)
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ hpt)).trans_eq
      (by simp only [ENNReal.toReal_top, inv_zero, zero_sub, ENNReal.rpow_zero, one_mul])
  have h_supp : ∀ k j, j ∉ molQ x0 s R (k + 1) → h k j = 0 := fun k j hj ↦ by
    have hj0 : j ∉ molQ x0 s R k := fun hm ↦ hj (molQ_subset x0 s R (Nat.le_succ k) hm)
    dsimp only [h]; exact Finset.sum_eq_zero fun β _ ↦ by simp [ψ_ext, hj, hj0]
  have h_mom : ∀ k (β : Fin n → ℕ), (∑ l : Fin n, β l) ≤ s →
      ∑ j ∈ molQ x0 s R (k + 1), multiPow j β * h k j = 0 := fun k β hβ ↦ by
    refine sum_eq_zero_of_poly_orthogonal x0 (fun γ hγ ↦ ?_) β hβ
    dsimp only [h]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    simp_rw [mul_left_comm _ (S k α), ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ j ∈ molQ x0 s R (k + 1), multiPow (j - x0) γ * ψ_ext (k + 1) α j =
        if α = γ then 1 else 0 :=
      (Finset.sum_congr rfl fun j hj ↦ by simp [ψ_ext, hj]).trans (hψ_dual (k + 1) α hα γ hγ)
    have h2 : ∑ j ∈ molQ x0 s R (k + 1), multiPow (j - x0) γ * ψ_ext k α j =
        if α = γ then 1 else 0 := by
      rw [← Finset.sum_subset (molQ_subset x0 s R (Nat.le_succ k)) fun j _ hj ↦ by simp [ψ_ext, hj]]
      exact (Finset.sum_congr rfl fun j hj ↦ by simp [ψ_ext, hj]).trans (hψ_dual k α hα γ hγ)
    rw [h1, h2, sub_self, mul_zero]
  obtain ⟨hh_summ, hH_epow⟩ := discreteAtomicHardyEPow_le_of_geometric (q := ∞) hp₀ le_top
    (by simp [hp₀.le]) (by positivity) hrh_pos hrh_lt
    (fun k ↦ isDiscreteCube_discreteCube _ (by omega)) h_supp hnorm_h h_mom
  refine ⟨fun j ↦ ∑' k, h k j,
    (discreteAtomicHardyEPow_le_of_le p hq le_top le_rfl _).trans hH_epow, fun j ↦ ?_⟩
  have htsum_c_zero : ∀ β ∈ polyIdxFinset n s, ∑' m : ℕ, c m β = 0 := fun β hβ ↦ by
    have hsum_part : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 1), c m β =
        ∑ i ∈ molQ x0 s R N, multiPow (i - x0) β * M i := fun N ↦ by
      have hsub : ∀ m ∈ Finset.range (N + 1),
          c m β = ∑ i ∈ molQ x0 s R N, multiPow (i - x0) β * molPiece x0 s R M m i := fun m hm ↦
        Finset.sum_subset (molQ_subset x0 s R (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
          fun i _ hi ↦ by rw [molPiece_eq_zero_of_notMem x0 R M m i hi, mul_zero]
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [← Finset.mul_sum, molPiece_sum_range_eq x0 R M N i,
          ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    obtain ⟨hsF, htsF⟩ := tsum_poly_mul_eq_zero_of_moment hM.summable_moment hM.moment_eq_zero
      (multiPow_sub_mem_polySubmodule x0 hβ)
    exact tendsto_nhds_unique ((hc_summ β hβ).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
      (by simpa only [Function.comp_def, hsum_part] using
        (htsF ▸ hsF.hasSum).comp (molQ_tendsto_atTop x0 s hR))
  have hg_dual : ∀ k, molProjDiff x0 s R M k j =
      molPiece x0 s R M k j - ∑ β ∈ polyIdxFinset n s, c k β * ψ_ext k β j := fun k ↦ by
    by_cases hjk : j ∈ molQ x0 s R k
    · dsimp only [molProjDiff]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h,
        discreteCubePolyProj_eqOn_dualBasis x0 (ψ k) (hψ_mem k) (hψ_dual k)
          (molPiece x0 s R M k) j hjk]
      congr 1; exact Finset.sum_congr rfl fun β _ ↦ by
        dsimp only [ψ_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h]; rfl
    · simp [molProjDiff, hjk, molPiece_eq_zero_of_notMem x0 R M k j hjk, ψ_ext]
  have hpart_sum : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), (molProjDiff x0 s R M k j + h k j) =
      (∑ k ∈ Finset.range (N + 1), molPiece x0 s R M k j) +
        ∑ β ∈ polyIdxFinset n s, S N β * ψ_ext (N + 1) β j := fun N ↦ by
    have htele : ∀ β ∈ polyIdxFinset n s, ∑ k ∈ Finset.range (N + 1),
        (S k β * (ψ_ext (k + 1) β j - ψ_ext k β j) - c k β * ψ_ext k β j) =
          S N β * ψ_ext (N + 1) β j := fun β hβ ↦ by
      induction N with
      | zero =>
        have h0 : c 0 β + S 0 β = 0 := by
          have hs0 := (hc_summ β hβ).tsum_eq_zero_add
          dsimp only [S]; rw [htsum_c_zero β hβ] at hs0
          simp_rw [Nat.add_comm _ 1] at hs0; exact hs0.symm
        rw [Finset.sum_range_one]; linear_combination -ψ_ext 0 β j * h0
      | succ m ih =>
        have hm : c (m + 1) β + S (m + 1) β = S m β := by
          have hsh_s : Summable fun r ↦ c (m + 1 + r) β :=
            (hc_summ β hβ).comp_injective fun _ _ h ↦ by omega
          dsimp only [S] at *; rw [hsh_s.tsum_eq_zero_add]
          exact (congrArg (c (m + 1) β + ·)
            (tsum_congr fun r ↦ congrArg (fun k ↦ c k β) (by omega))).symm
        rw [Finset.sum_range_succ, ih]; linear_combination -ψ_ext (m + 1) β j * hm
    have hinner : ∀ k, molProjDiff x0 s R M k j + h k j = molPiece x0 s R M k j +
        ∑ β ∈ polyIdxFinset n s, (S k β * (ψ_ext (k + 1) β j - ψ_ext k β j) -
          c k β * ψ_ext k β j) :=
      fun k ↦ by rw [hg_dual k]; dsimp only [h]; rw [Finset.sum_sub_distrib]; ring
    simp_rw [hinner, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun β hβ ↦ htele β hβ
  have ht_lhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (molProjDiff x0 s R M k j + h k j))
      atTop (𝓝 ((∑' k, molProjDiff x0 s R M k j) + ∑' k, h k j)) := by
    simpa only [Function.comp_def, Finset.sum_add_distrib] using
      ((hg_summ j).hasSum.add (hh_summ j).hasSum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht_rhs : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), molPiece x0 s R M k j) +
      ∑ β ∈ polyIdxFinset n s, S N β * ψ_ext (N + 1) β j) atTop (𝓝 (M j)) := by
    have ht_M : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), molPiece x0 s R M k j)
        atTop (𝓝 (M j)) := by
      obtain ⟨N0, hN0⟩ := Filter.tendsto_atTop_atTop.mp (molQ_tendsto_atTop x0 s hR) {j}
      refine tendsto_atTop_of_eventually_const fun N (hN : N0 ≤ N) ↦ ?_
      rw [molPiece_sum_range_eq x0 R M N j]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (hN0 N hN (Finset.mem_singleton_self j)) h
    have ht_term : ∀ β ∈ polyIdxFinset n s,
        Tendsto (fun N : ℕ ↦ S N β * ψ_ext (N + 1) β j) atTop (𝓝 0) :=
      fun β hβ ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (by
        have hψ_ub : ∀ N, ‖ψ_ext (N + 1) β j‖ ≤ Cd := fun N ↦ by
          by_cases hjN : j ∈ molQ x0 s R (N + 1)
          · dsimp only [ψ_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjN h]
            have hL1 : (1 : ℝ) ≤ (molL s R (N + 1) : ℝ) := by
              exact_mod_cast (by have := molL_ge_succ s hR (N + 1); omega : 1 ≤ molL s R (N + 1))
            exact (hψ_bd (N + 1) β hβ j hjN).trans (mul_le_of_le_one_right hCd.le
              (Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.mpr (Nat.cast_nonneg _))))
          · simp [ψ_ext, hjN, hCd.le]
        have hr_pos : 0 < rExp β :=
          (mul_pos (Nat.cast_pos.mpr hn) (half_pos heps)).trans_le (hr_bounds β hβ).1
        have ht_geom := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ) ^ (-rExp β))
          (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hr_pos))).const_mul
          (CS * R ^ ((n : ℝ) + (∑ l : Fin n, β l : ℕ) - (n : ℝ) / p) * Cd)
        rw [mul_zero] at ht_geom
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ (norm_mul _ _).trans_le (by
          have := mul_le_mul (hS_bound N β hβ) (hψ_ub N) (norm_nonneg _)
            (by positivity); exact this.trans_eq (by ring))) ht_geom)
    have ht_rem : Tendsto (fun N : ℕ ↦ ∑ β ∈ polyIdxFinset n s, S N β * ψ_ext (N + 1) β j)
        atTop (𝓝 0) :=
      (Finset.induction_on (motive := fun u ↦
          (∀ β ∈ u, Tendsto (fun N : ℕ ↦ S N β * ψ_ext (N + 1) β j) atTop (𝓝 0)) →
          Tendsto (fun N : ℕ ↦ ∑ β ∈ u, S N β * ψ_ext (N + 1) β j) atTop (𝓝 0))
        (polyIdxFinset n s) (fun _ ↦ by simp) fun β u hβu ih hu ↦ by
          simpa [Finset.sum_insert hβu] using (hu β (Finset.mem_insert_self β u)).add
            (ih fun γ hγ ↦ hu γ (Finset.mem_insert_of_mem hγ))) ht_term
    simpa only [add_zero] using ht_M.add ht_rem
  exact tendsto_nhds_unique ht_lhs (by simpa only [hpart_sum] using ht_rhs)

/-- Uniform atomic-`H^{p, q, s}_{at}(ℤ^n)` norm bound for any explicit-scale discrete
`(p, q, s, ε)`-molecule. -/
theorem exists_discreteAtomicHardyEPow_le_of_cubeMolecule {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (_hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (_hs : discreteHardyOrder n p ≤ s) {eps : ℝ} (heps : 0 < eps) :
    ∃ C > (0 : ℝ), ∀ (x0 : Fin n → ℤ) (R : ℝ) (M : (Fin n → ℤ) → ℂ),
      IsDiscreteCubeMolecule n p q s eps x0 R M →
      discreteAtomicHardyEPow n p q s M ≤ ENNReal.ofReal C := by
  obtain ⟨C₁, hC₁, hG⟩ := cubeMolecule_projDiff_part hn hp₀ hq hpq s heps
  obtain ⟨C₂, hC₂, hH⟩ := cubeMolecule_abel_part hn hp₀ hq s heps
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun x0 R M hM ↦ ?_⟩
  obtain ⟨hg_summ, hG_epow⟩ := hG x0 hM.one_le_scale M hM
  obtain ⟨H, hH_epow, hGH_eq⟩ := hH x0 hM.one_le_scale M hM hg_summ
  rw [show M = (fun j ↦ ∑' k, molProjDiff x0 s R M k j) + H from funext fun j ↦ (hGH_eq j).symm]
  calc discreteAtomicHardyEPow n p q s ((fun j ↦ ∑' k, molProjDiff x0 s R M k j) + H)
      ≤ discreteAtomicHardyEPow n p q s (fun j ↦ ∑' k, molProjDiff x0 s R M k j) +
          discreteAtomicHardyEPow n p q s H := discreteAtomicHardyEPow_add_le p q s _ H
    _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₂ := add_le_add hG_epow hH_epow
    _ = ENNReal.ofReal (C₁ + C₂) := (ENNReal.ofReal_add hC₁.le hC₂.le).symm

/-- Every explicit-scale discrete `(p, q, s, ε)`-molecule belongs to `H^{p, q, s}_{at}(ℤ^n)`. -/
theorem IsDiscreteCubeMolecule.memDiscreteAtomicHardy {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {eps : ℝ} (heps : 0 < eps)
    {x0 : Fin n → ℤ} {R : ℝ} {M : (Fin n → ℤ) → ℂ}
    (hM : IsDiscreteCubeMolecule n p q s eps x0 R M) :
    MemDiscreteAtomicHardy n p q s M := by
  obtain ⟨C, _, hC⟩ := exists_discreteAtomicHardyEPow_le_of_cubeMolecule hn hp₀ hp₁ hq hpq hs heps
  exact (hC x0 R M hM).trans_lt ENNReal.ofReal_lt_top

/-- Uniform atomic-`H^{p, q', s'}_{at}(ℤ^n)` norm bound for any explicit-scale discrete
`(p, q, s, ε)`-molecule across admissible `(q', s')` pairs via `AtomEquivalence`. -/
theorem exists_discreteAtomicHardyEPow_admissible_le_of_cubeMolecule {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q q' : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    (hq' : 1 ≤ q') (hpq' : ENNReal.ofReal p < q') {s s' : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {eps : ℝ} (heps : 0 < eps) :
    ∃ C > (0 : ℝ), ∀ (x0 : Fin n → ℤ) (R : ℝ) (M : (Fin n → ℤ) → ℂ),
      IsDiscreteCubeMolecule n p q s eps x0 R M →
      discreteAtomicHardyEPow n p q' s' M ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hM_le⟩ :=
    exists_discreteAtomicHardyEPow_le_of_cubeMolecule hn hp₀ hp₁ hq hpq hs heps
  obtain ⟨C₁, hC₁, _, _, heqv⟩ :=
    discreteAtomicHardyEPow_equiv_of_admissible hn hp₀ hp₁ hq' hpq' hq hpq hs' hs
  refine ⟨C₁ * C, mul_pos hC₁ hC, fun x0 R M hM ↦ ?_⟩
  exact ((heqv M).1.trans (mul_le_mul_of_nonneg_left (hM_le x0 R M hM) bot_le)).trans_eq
    (ENNReal.ofReal_mul hC₁.le).symm

/-- Every explicit-scale discrete `(p, q, s, ε)`-molecule belongs to `H^{p, q', s'}_{at}(ℤ^n)`
for every admissible pair `(q', s')`. -/
theorem IsDiscreteCubeMolecule.memDiscreteAtomicHardy_of_admissible {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q q' : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    (hq' : 1 ≤ q') (hpq' : ENNReal.ofReal p < q') {s s' : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {eps : ℝ} (heps : 0 < eps) {x0 : Fin n → ℤ} {R : ℝ} {M : (Fin n → ℤ) → ℂ}
    (hM : IsDiscreteCubeMolecule n p q s eps x0 R M) :
    MemDiscreteAtomicHardy n p q' s' M :=
  (memDiscreteAtomicHardy_iff_of_admissible hn hp₀ hp₁ hq hpq hq' hpq' hs hs' M).mp
    (hM.memDiscreteAtomicHardy hn hp₀ hp₁ hq hpq hs heps)

end CubeMoleculeDecomp

section CoifmanWeissMolecule

private lemma eLpNorm_ite_single {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (x0 : Fin n → ℤ) (c : ℂ) :
    eLpNorm (fun j : Fin n → ℤ ↦ if j = x0 then c else 0) q Measure.count = ‖c‖ₑ := by
  by_cases hq_top : q = ∞
  · subst hq_top
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable,
      eLpNormEssSup_eq_iSup (by simp)]
    refine le_antisymm (iSup_le fun j ↦ by split_ifs <;> simp) ?_
    simpa using le_iSup (fun j : Fin n → ℤ ↦ ‖if j = x0 then c else 0‖ₑ) x0
  · have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eLpNorm_count_eq_tsum hq0 hq_top,
      tsum_eq_single x0 (fun j hj ↦ by simp [hj, ENNReal.zero_rpow_of_pos hq_pos])]
    simp only [ite_true, ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

private lemma one_add_rpow_le_two_rpow {t α : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) :
    (1 + t) ^ α ≤ (2 : ℝ) ^ α * (1 + t ^ α) := by
  rcases le_total t 1 with ht1 | ht1
  · exact (Real.rpow_le_rpow (by linarith) (by linarith) hα).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _)
        (by linarith [Real.rpow_nonneg ht α]))
  · exact ((Real.rpow_le_rpow (by linarith) (by linarith : 1 + t ≤ 2 * t) hα).trans_eq
      (Real.mul_rpow (by norm_num) ht)).trans (by gcongr; linarith)

/-- Uniform atomic-`H^{p, q, s}_{at}(ℤ^n)` norm bound for any scale-free Coifman–Weiss discrete
`(p, q, s, ε)`-molecule. -/
theorem exists_discreteAtomicHardyEPow_le_of_molecule {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {eps : ℝ} (heps : 0 < eps)
    (hp_eps : 1 / p - 1 < eps) (hs_eps : (s : ℝ) / n < eps) :
    ∃ C > (0 : ℝ), ∀ (x0 : Fin n → ℤ) (M : (Fin n → ℤ) → ℂ),
      IsDiscreteMolecule n p q s eps x0 M →
      discreteAtomicHardyEPow n p q s M ≤ ENNReal.ofReal C := by
  let eps_cube : ℝ := eps - max (1 / p - 1) ((s : ℝ) / n)
  have heps_cube : 0 < eps_cube := sub_pos.mpr (max_lt hp_eps hs_eps)
  have hexp_eq : moleculeExponent n p q s eps_cube = moleculeParamB q eps := by
    dsimp only [eps_cube]; rw [moleculeExponent_def, moleculeParamB_def]
    rcases le_total ((s : ℝ) / n) (1 / p - 1) with hle | hle
    · rw [max_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
  obtain ⟨C_cube, hC_cube, hcube_bound⟩ :=
    exists_discreteAtomicHardyEPow_le_of_cubeMolecule hn hp₀ hp₁ hq hpq hs heps_cube
  obtain ⟨Csh, hCsh, hsh⟩ := exists_tsum_norm_mul_le_of_weighted_eLpNorm hn hq heps
  let a : ℝ := moleculeParamA p eps; let b : ℝ := moleculeParamB q eps
  have ha_pos : 0 < a := by dsimp only [a]; rw [moleculeParamA_def]; linarith
  have hqd_pos : 0 < p⁻¹ - q.toReal⁻¹ := sub_pos.mpr (inv_q_toReal_lt_inv_p hp₀ hpq)
  have hab_lt : a < b := by
    dsimp only [a, b]; rw [moleculeParamA_def, moleculeParamB_def, one_div p, one_div q.toReal]
    linarith
  have hb_pos : 0 < b := ha_pos.trans hab_lt
  let θ : ℝ := a / b
  have hθ_pos : 0 < θ := div_pos ha_pos hb_pos
  have hθ_lt : θ < 1 := (div_lt_one hb_pos).mpr hab_lt
  let C₁ : ℝ := 1 + Csh * (2 : ℝ) ^ ((n : ℝ) * b)
  have hC₁_ge : 1 ≤ C₁ := le_add_of_nonneg_right (by positivity)
  let C_mol : ℝ := (2 : ℝ) ^ ((n : ℝ) * b + 1) * C₁ ^ (1 - θ)
  have hC_mol_pos : 0 < C_mol := by positivity
  refine ⟨C_mol ^ p * C_cube, by positivity, fun x0 M hM ↦ ?_⟩
  by_cases hM0 : M = 0
  · subst hM0; rw [discreteAtomicHardyEPow_zero hp₀]; exact bot_le
  · let N₀_e : ℝ≥0∞ := eLpNorm M q Measure.count
    let Nw_e : ℝ≥0∞ := eLpNorm (fun j ↦
      ((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j) q Measure.count
    have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    have hN₀_pos : 0 < N₀_e := by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hM0
      exact (eNorm_pos.mpr hj₀).trans_le (eNorm_le_eLpNorm_count M j₀ hq0)
    have hNw_pos : 0 < Nw_e := by
      by_contra hnot
      have hNw0 : Nw_e = 0 := le_antisymm (not_lt.mp hnot) bot_le
      have hzero_ne : ∀ j ≠ x0, M j = 0 := fun j hj ↦ by
        have hw : 0 < discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) := Real.rpow_pos_of_pos
          (zero_lt_one.trans_le (one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hj))) _
        have he : ‖((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j‖ₑ ≤ 0 :=
          (eNorm_le_eLpNorm_count (fun j ↦
            ((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j) j hq0).trans_eq hNw0
        exact (mul_eq_zero.mp (eNorm_eq_zero.mp (le_antisymm he bot_le))).resolve_left
          (Complex.ofReal_ne_zero.mpr hw.ne')
      have hts0 : ∑' j : Fin n → ℤ, M j = 0 := by
        simpa [multiPow_zero_exp] using hM.moment_eq_zero 0 (by simp)
      have hx0 : M x0 = 0 := by rwa [tsum_eq_single x0 hzero_ne] at hts0
      exact hM0 (funext fun j ↦ by by_cases hj : j = x0 <;> [exact hj ▸ hx0; exact hzero_ne j hj])
    have hN₀_top : N₀_e ≠ ⊤ := fun htop ↦ by
      have hprod := hM.norm_rpow_mul_weighted_le
      change N₀_e ^ θ * Nw_e ^ (1 - θ) ≤ 1 at hprod
      rw [htop, ENNReal.top_rpow_of_pos hθ_pos, ENNReal.top_mul
        (by simp [ENNReal.rpow_eq_zero_iff, hNw_pos.ne', hθ_lt.le])] at hprod
      exact not_le_of_gt ENNReal.one_lt_top hprod
    have hNw_top : Nw_e ≠ ⊤ := fun htop ↦ by
      have hprod := hM.norm_rpow_mul_weighted_le
      change N₀_e ^ θ * Nw_e ^ (1 - θ) ≤ 1 at hprod
      rw [htop, ENNReal.top_rpow_of_pos (sub_pos.mpr hθ_lt), ENNReal.mul_top
        (by simp [ENNReal.rpow_eq_zero_iff, hN₀_pos.ne', hθ_pos.le])] at hprod
      exact not_le_of_gt ENNReal.one_lt_top hprod
    let N₀ : ℝ := N₀_e.toReal; let Nw : ℝ := Nw_e.toReal
    have hN₀_rpos : 0 < N₀ := ENNReal.toReal_pos hN₀_pos.ne' hN₀_top
    have hNw_rpos : 0 < Nw := ENNReal.toReal_pos hNw_pos.ne' hNw_top
    have hN₀_eq : ENNReal.ofReal N₀ = N₀_e := ENNReal.ofReal_toReal hN₀_top
    have hNw_eq : ENNReal.ofReal Nw = Nw_e := ENNReal.ofReal_toReal hNw_top
    have hprod_real : N₀ ^ θ * Nw ^ (1 - θ) ≤ 1 := by
      have hprod := hM.norm_rpow_mul_weighted_le
      change N₀_e ^ θ * Nw_e ^ (1 - θ) ≤ 1 at hprod
      rwa [← hN₀_eq, ← hNw_eq, ENNReal.ofReal_rpow_of_nonneg hN₀_rpos.le hθ_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hNw_rpos.le (sub_nonneg.mpr hθ_lt.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hN₀_rpos.le _), ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff zero_le_one] at hprod
    have hN₀_le_Nw : N₀ ≤ C₁ * Nw := by
      let M' : (Fin n → ℤ) → ℂ := fun j ↦ if j = x0 then 0 else M j
      let M_pt : (Fin n → ℤ) → ℂ := fun j ↦ if j = x0 then M x0 else 0
      have hM_split : M = M' + M_pt := funext fun j ↦ by
        dsimp only [M', M_pt, Pi.add_apply]; by_cases hj : j = x0 <;> simp [hj]
      have hM'_le : eLpNorm M' q Measure.count ≤ Nw_e := by
        refine eLpNorm_mono (p := q) (measurable_of_countable _).aestronglyMeasurable fun j ↦ ?_
        by_cases hj : j = x0
        · dsimp only [M']; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, norm_zero]; positivity
        · have hw1 : 1 ≤ discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) := Real.one_le_rpow
            (one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hj))
            (mul_nonneg (Nat.cast_nonneg _) hb_pos.le)
          dsimp only [M']
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (discreteLatticeNorm_nonneg _) _)]
          exact le_mul_of_one_le_left (norm_nonneg _) hw1
      have hM'_wt : eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / 1) ^
          ((n : ℝ) * (1 - q.toReal⁻¹ + eps)) : ℝ) : ℂ) * M' j) q Measure.count ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * b) * Nw) := by
        have hpt_wt : ∀ j, ‖(((1 + discreteLatticeNorm (j - x0) / 1) ^
              ((n : ℝ) * (1 - q.toReal⁻¹ + eps)) : ℝ) : ℂ) * M' j‖ ≤
            ‖(((2 : ℝ) ^ ((n : ℝ) * b) : ℝ) : ℂ) *
              (((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j)‖ := fun j ↦ by
          by_cases hj : j = x0
          · dsimp only [M']
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, mul_zero, norm_zero]; positivity
          · have hdn := one_le_discreteLatticeNorm_of_ne_zero (sub_ne_zero.mpr hj)
            have hex : 1 - q.toReal⁻¹ + eps = b := by
              dsimp only [b]; rw [moleculeParamB_def, one_div]
            have hrpow : (1 + discreteLatticeNorm (j - x0) / 1) ^ ((n : ℝ) * b) ≤
                (2 : ℝ) ^ ((n : ℝ) * b) * discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) := by
              rw [div_one, ← Real.mul_rpow (by norm_num) (discreteLatticeNorm_nonneg _)]
              exact Real.rpow_le_rpow (by positivity) (by linarith)
                (mul_nonneg (Nat.cast_nonneg _) hb_pos.le)
            dsimp only [M']
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, hex, norm_mul, norm_mul, norm_mul,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
              Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
              Real.norm_of_nonneg (Real.rpow_nonneg (discreteLatticeNorm_nonneg _) _), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
        refine (eLpNorm_mono (p := q) (measurable_of_countable _).aestronglyMeasurable
          hpt_wt).trans_eq ?_
        rw [eLpNorm_ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          show eLpNorm (fun j ↦ ((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j)
            q Measure.count = Nw_e from rfl, ← hNw_eq,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      obtain ⟨hM'_norm_summ, hM'_tsum⟩ := hsh x0 (le_refl 1) M' (by positivity) hM'_wt
      have hM_summ : Summable M := by
        simpa [multiPow_zero_exp] using hM.summable_moment 0 (by simp)
      have hM_tsum : ∑' j : Fin n → ℤ, M j = 0 := by
        simpa [multiPow_zero_exp] using hM.moment_eq_zero 0 (by simp)
      have hM_pt_summ : Summable M_pt := (hasSum_ite_eq x0 (M x0)).summable
      have hM'_summ : Summable M' := by
        have hsub : M' = M - M_pt := funext fun j ↦ by
          dsimp only [M', M_pt, Pi.sub_apply]; by_cases hj : j = x0 <;> simp [hj]
        rw [hsub]; exact hM_summ.sub hM_pt_summ
      have hsplit_pt : ∀ j, M' j + M_pt j = M j := fun j ↦ (congrFun hM_split j).symm
      have hx0_eq : M x0 = -∑' j : Fin n → ℤ, M' j := eq_neg_of_add_eq_zero_right <| by
        have := (hM'_summ.tsum_add hM_pt_summ).symm
        simp_rw [hsplit_pt] at this; rwa [hM_tsum, tsum_ite_eq] at this
      have hx0_norm : ‖M x0‖ ≤ Csh * ((2 : ℝ) ^ ((n : ℝ) * b) * Nw) := by
        rw [hx0_eq, norm_neg]
        exact (norm_tsum_le_tsum_norm hM'_norm_summ).trans (hM'_tsum.trans_eq (by simp))
      have hN₀_e_le : N₀_e ≤ ENNReal.ofReal (Nw + Csh * ((2 : ℝ) ^ ((n : ℝ) * b) * Nw)) := calc
        N₀_e = eLpNorm (M' + M_pt) q Measure.count := by rw [← hM_split]
        _ ≤ eLpNorm M' q Measure.count + eLpNorm M_pt q Measure.count := eLpNorm_add_le hq
        _ ≤ Nw_e + ‖M x0‖ₑ := add_le_add hM'_le (eLpNorm_ite_single hq x0 (M x0)).le
        _ = ENNReal.ofReal (Nw + ‖M x0‖) := by
            rw [← hNw_eq, ← ofReal_norm, ENNReal.ofReal_add hNw_rpos.le (norm_nonneg _)]
        _ ≤ ENNReal.ofReal (Nw + Csh * ((2 : ℝ) ^ ((n : ℝ) * b) * Nw)) :=
            ENNReal.ofReal_le_ofReal (add_le_add le_rfl hx0_norm)
      rw [← hN₀_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hN₀_e_le
      exact hN₀_e_le.trans_eq (by dsimp only [C₁]; ring)
    let R : ℝ := max 1 ((Nw / N₀) ^ (1 / ((n : ℝ) * b)))
    have hR : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    have hnb_pos : 0 < (n : ℝ) * b := mul_pos (Nat.cast_pos.mpr hn) hb_pos
    have hNw_div_pos : 0 < Nw / N₀ := div_pos hNw_rpos hN₀_rpos
    have hR_pow_ge : Nw / N₀ ≤ R ^ ((n : ℝ) * b) := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hNw_div_pos.le (1 / ((n : ℝ) * b)))
        (le_max_right 1 ((Nw / N₀) ^ (1 / ((n : ℝ) * b)))) hnb_pos.le
      rwa [← Real.rpow_mul hNw_div_pos.le, one_div_mul_cancel hnb_pos.ne', Real.rpow_one] at h2
    have hNw_le_R : Nw ≤ N₀ * R ^ ((n : ℝ) * b) :=
      ((div_le_iff₀ hN₀_rpos).mp hR_pow_ge).trans_eq (mul_comm _ _)
    have hR_pow_le : R ^ ((n : ℝ) * b) ≤ C₁ * (Nw / N₀) := by
      dsimp only [R]
      rcases le_total ((Nw / N₀) ^ (1 / ((n : ℝ) * b))) 1 with hle | hle
      · rw [max_eq_left hle, Real.one_rpow,
        ← mul_div_assoc]; exact (one_le_div hN₀_rpos).mpr hN₀_le_Nw
      · rw [max_eq_right hle, ← Real.rpow_mul hNw_div_pos.le,
          one_div_mul_cancel hnb_pos.ne', Real.rpow_one]
        exact le_mul_of_one_le_left hNw_div_pos.le hC₁_ge
    have hN₀_to_R : N₀ ≤ C₁ ^ (1 - θ) * R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹)) := by
      have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
      have hb_exp : b * (1 - θ) = p⁻¹ - q.toReal⁻¹ := by
        dsimp only [θ]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hb_pos.ne']
        dsimp only [a, b]
        rw [moleculeParamA_def, moleculeParamB_def, one_div p, one_div q.toReal]; ring
      have hexp_q : (n : ℝ) * (q.toReal⁻¹ - p⁻¹) = (n : ℝ) * b * -(1 - θ) := by
        have hneg : q.toReal⁻¹ - p⁻¹ = -(b * (1 - θ)) := by linarith
        rw [hneg]; ring
      have hN₀_step : N₀ ≤ (Nw / N₀) ^ (-(1 - θ)) := by
        have hNw_div : (Nw / N₀) ^ (-(1 - θ)) = Nw ^ (-(1 - θ)) * N₀ ^ (1 - θ) := by
          rw [Real.rpow_neg hNw_div_pos.le, Real.div_rpow hNw_rpos.le hN₀_rpos.le, inv_div,
            div_eq_mul_inv, Real.rpow_neg hNw_rpos.le, mul_comm]
        have hN₀_eq_pow : N₀ = (N₀ ^ θ * Nw ^ (1 - θ)) * (Nw / N₀) ^ (-(1 - θ)) := by
          rw [hNw_div, mul_assoc, ← mul_assoc (Nw ^ (1 - θ)), ← Real.rpow_add hNw_rpos,
            add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_add hN₀_rpos,
            add_sub_cancel, Real.rpow_one]
        calc N₀ = (N₀ ^ θ * Nw ^ (1 - θ)) * (Nw / N₀) ^ (-(1 - θ)) := hN₀_eq_pow
          _ ≤ (Nw / N₀) ^ (-(1 - θ)) :=
              mul_le_of_le_one_left (Real.rpow_nonneg hNw_div_pos.le _) hprod_real
      have hrpow_cmp : (C₁ * (Nw / N₀)) ^ (-(1 - θ)) ≤ R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR_pos _) hR_pow_le
          (neg_nonpos.mpr h1mθ_pos.le)
        rwa [← Real.rpow_mul hR_pos.le, ← hexp_q] at h1
      rw [Real.mul_rpow (zero_le_one.trans hC₁_ge) hNw_div_pos.le,
        Real.rpow_neg (zero_le_one.trans hC₁_ge)] at hrpow_cmp
      have hC₁_pow_pos : 0 < C₁ ^ (1 - θ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hC₁_ge) _
      calc N₀ ≤ (Nw / N₀) ^ (-(1 - θ)) := hN₀_step
        _ = C₁ ^ (1 - θ) * ((C₁ ^ (1 - θ))⁻¹ * (Nw / N₀) ^ (-(1 - θ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hC₁_pow_pos.ne', one_mul]
        _ ≤ C₁ ^ (1 - θ) * R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹)) :=
            mul_le_mul_of_nonneg_left hrpow_cmp hC₁_pow_pos.le
    have hcube_wt : eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
        ((n : ℝ) * b) : ℝ) : ℂ) * M j) q Measure.count ≤
        ENNReal.ofReal (C_mol * R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹))) := by
      let g₁ : (Fin n → ℤ) → ℂ := fun j ↦ (((2 : ℝ) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j
      let g₂ : (Fin n → ℤ) → ℂ := fun j ↦
        (((2 : ℝ) ^ ((n : ℝ) * b) * R ^ (-((n : ℝ) * b)) : ℝ) : ℂ) *
          (((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j)
      have hpt : ∀ j, ‖(((1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * b) : ℝ) : ℂ) *
          M j‖ ≤ ‖(g₁ + g₂) j‖ := fun j ↦ by
        have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le
        have hsum_eq : (g₁ + g₂) j = (((2 : ℝ) ^ ((n : ℝ) * b) *
            (1 + (discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * b)) : ℝ) : ℂ) * M j := by
          dsimp only [g₁, g₂, Pi.add_apply]
          rw [Real.div_rpow (discreteLatticeNorm_nonneg _) hR_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hR_pos.le, mul_comm _ (R ^ (-((n : ℝ) * b)))]; push_cast; ring
        rw [hsum_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (by linarith [Real.rpow_nonneg hdn ((n : ℝ) * b)]))]
        exact mul_le_mul_of_nonneg_right (one_add_rpow_le_two_rpow hdn hnb_pos.le) (norm_nonneg _)
      have hg₁ : eLpNorm g₁ q Measure.count = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * b) * N₀) := by
        dsimp only [g₁]; rw [eLpNorm_ofReal_mul (Real.rpow_nonneg (by norm_num) _),
          show eLpNorm M q Measure.count = N₀_e from rfl, ← hN₀_eq,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      have hg₂ : eLpNorm g₂ q Measure.count =
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * b) * R ^ (-((n : ℝ) * b)) * Nw) := by
        dsimp only [g₂]; rw [eLpNorm_ofReal_mul (by positivity),
          show eLpNorm (fun j ↦ ((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * b) : ℝ) : ℂ) * M j)
            q Measure.count = Nw_e from rfl, ← hNw_eq, ← ENNReal.ofReal_mul
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hR_pos.le _))]
      have hinv_Nw : R ^ (-((n : ℝ) * b)) * Nw ≤ N₀ := by
        rw [Real.rpow_neg hR_pos.le, mul_comm, ← div_eq_mul_inv,
          div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]; exact hNw_le_R
      calc eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
            ((n : ℝ) * b) : ℝ) : ℂ) * M j) q Measure.count
          ≤ eLpNorm (g₁ + g₂) q Measure.count :=
            eLpNorm_mono (p := q) (measurable_of_countable _).aestronglyMeasurable hpt
        _ ≤ eLpNorm g₁ q Measure.count + eLpNorm g₂ q Measure.count := eLpNorm_add_le hq
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * b) * (N₀ + R ^ (-((n : ℝ) * b)) * Nw)) := by
            rw [hg₁, hg₂, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact congrArg ENNReal.ofReal (by ring)
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * b + 1) * N₀) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n : ℝ) * b)]
        _ ≤ ENNReal.ofReal (C_mol * R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹))) :=
            ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hN₀_to_R (by positivity)).trans_eq
              (by dsimp only [C_mol]; ring))
    let M_cube : (Fin n → ℤ) → ℂ := ((C_mol⁻¹ : ℝ) : ℂ) • M
    have hmom_mul : ∀ β, (fun j ↦ multiPow j β * M_cube j) =
        fun j ↦ ((C_mol⁻¹ : ℝ) : ℂ) * (multiPow j β * M j) :=
      fun β ↦ funext fun j ↦ by simp only [M_cube, Pi.smul_apply, smul_eq_mul]; ring
    have hM_cube : IsDiscreteCubeMolecule n p q s eps_cube x0 R M_cube :=
      { one_le_scale := hR, eps_pos := heps_cube
        weighted_eLpNorm_le := by
          have heq : (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
              ((n : ℝ) * moleculeExponent n p q s eps_cube) : ℝ) : ℂ) * M_cube j) =
              fun j ↦ ((C_mol⁻¹ : ℝ) : ℂ) * ((((1 + discreteLatticeNorm (j - x0) / R) ^
                ((n : ℝ) * b) : ℝ) : ℂ) * M j) :=
            funext fun j ↦ by simp only [M_cube, Pi.smul_apply, smul_eq_mul, hexp_eq]; ring
          rw [heq, eLpNorm_ofReal_mul (inv_nonneg.mpr hC_mol_pos.le)]
          refine (mul_le_mul_of_nonneg_left hcube_wt bot_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC_mol_pos.le), ← mul_assoc,
            inv_mul_cancel₀ hC_mol_pos.ne', one_mul]
        summable_moment := fun β hβ ↦ by
          rw [hmom_mul β]; exact (hM.summable_moment β hβ).mul_left _
        moment_eq_zero := fun β hβ ↦ by
          rw [hmom_mul β, tsum_mul_left, hM.moment_eq_zero β hβ, mul_zero] }
    have hM_smul : M = ((C_mol : ℝ) : ℂ) • M_cube := by
      ext j; simp only [M_cube, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hC_mol_pos.ne', Complex.ofReal_one, one_mul]
    rw [hM_smul, discreteAtomicHardyEPow_smul hp₀ q s ((C_mol : ℝ) : ℂ) M_cube,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC_mol_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hC_mol_pos.le hp₀.le]
    refine (mul_le_mul_of_nonneg_left (hcube_bound x0 R M_cube hM_cube) bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC_mol_pos.le _)]

/-- Every scale-free Coifman–Weiss discrete `(p, q, s, ε)`-molecule belongs to
`H^{p, q, s}_{at}(ℤ^n)`. -/
theorem IsDiscreteMolecule.memDiscreteAtomicHardy {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) {eps : ℝ} (heps : 0 < eps)
    (hp_eps : 1 / p - 1 < eps) (hs_eps : (s : ℝ) / n < eps)
    {x0 : Fin n → ℤ} {M : (Fin n → ℤ) → ℂ} (hM : IsDiscreteMolecule n p q s eps x0 M) :
    MemDiscreteAtomicHardy n p q s M := by
  obtain ⟨C, _, hC⟩ :=
    exists_discreteAtomicHardyEPow_le_of_molecule hn hp₀ hp₁ hq hpq hs heps hp_eps hs_eps
  exact (hC x0 M hM).trans_lt ENNReal.ofReal_lt_top

/-- Uniform atomic-`H^{p, q', s'}_{at}(ℤ^n)` norm bound for any scale-free Coifman–Weiss discrete
`(p, q, s, ε)`-molecule across admissible `(q', s')` pairs via `AtomEquivalence`. -/
theorem exists_discreteAtomicHardyEPow_admissible_le_of_molecule {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q q' : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    (hq' : 1 ≤ q') (hpq' : ENNReal.ofReal p < q') {s s' : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {eps : ℝ} (heps : 0 < eps) (hp_eps : 1 / p - 1 < eps) (hs_eps : (s : ℝ) / n < eps) :
    ∃ C > (0 : ℝ), ∀ (x0 : Fin n → ℤ) (M : (Fin n → ℤ) → ℂ),
      IsDiscreteMolecule n p q s eps x0 M →
      discreteAtomicHardyEPow n p q' s' M ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hM_le⟩ :=
    exists_discreteAtomicHardyEPow_le_of_molecule hn hp₀ hp₁ hq hpq hs heps hp_eps hs_eps
  obtain ⟨C₁, hC₁, _, _, heqv⟩ :=
    discreteAtomicHardyEPow_equiv_of_admissible hn hp₀ hp₁ hq' hpq' hq hpq hs' hs
  refine ⟨C₁ * C, mul_pos hC₁ hC, fun x0 M hM ↦ ?_⟩
  exact ((heqv M).1.trans (mul_le_mul_of_nonneg_left (hM_le x0 M hM) bot_le)).trans_eq
    (ENNReal.ofReal_mul hC₁.le).symm

/-- Every scale-free Coifman–Weiss discrete `(p, q, s, ε)`-molecule belongs to
`H^{p, q', s'}_{at}(ℤ^n)` for every admissible pair `(q', s')`. -/
theorem IsDiscreteMolecule.memDiscreteAtomicHardy_of_admissible {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q q' : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    (hq' : 1 ≤ q') (hpq' : ENNReal.ofReal p < q') {s s' : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (hs' : discreteHardyOrder n p ≤ s')
    {eps : ℝ} (heps : 0 < eps) (hp_eps : 1 / p - 1 < eps) (hs_eps : (s : ℝ) / n < eps)
    {x0 : Fin n → ℤ} {M : (Fin n → ℤ) → ℂ} (hM : IsDiscreteMolecule n p q s eps x0 M) :
    MemDiscreteAtomicHardy n p q' s' M :=
  (memDiscreteAtomicHardy_iff_of_admissible hn hp₀ hp₁ hq hpq hq' hpq' hs hs' M).mp
    (hM.memDiscreteAtomicHardy hn hp₀ hp₁ hq hpq hs heps hp_eps hs_eps)

end CoifmanWeissMolecule

section MoleculeWitnesses

private noncomputable def raySeed1D (m : ℤ) : ℂ :=
  if 0 ≤ m then (((1 / 2 : ℝ) ^ m.toNat : ℝ) : ℂ) else 0

private noncomputable def diff1D (a : ℤ → ℂ) (m : ℤ) : ℂ := a m - a (m - 1)

private lemma diff1D_iter_eq_zero_of_neg :
    ∀ (k : ℕ) (m : ℤ), m < 0 → (diff1D^[k] raySeed1D) m = 0
  | 0, m, hm => by simp [raySeed1D, not_le.mpr hm]
  | k + 1, m, hm => by
    rw [Function.iterate_succ_apply', diff1D, diff1D_iter_eq_zero_of_neg k m hm,
      diff1D_iter_eq_zero_of_neg k (m - 1) (by omega), sub_zero]

private lemma norm_diff1D_iter_le :
    ∀ (k : ℕ) (m : ℤ), ‖(diff1D^[k] raySeed1D) m‖ ≤ (3 : ℝ) ^ k * (1 / 2 : ℝ) ^ m.toNat
  | 0, m => by
    dsimp only [Function.iterate_zero, id_eq, raySeed1D]; split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_zero, one_mul]
    · rw [norm_zero]; positivity
  | k + 1, m => by
    rw [Function.iterate_succ_apply']; dsimp only [diff1D]
    by_cases hm : m ≤ 0
    · rw [diff1D_iter_eq_zero_of_neg k (m - 1) (by omega), sub_zero]
      exact (norm_diff1D_iter_le k m).trans (mul_le_mul_of_nonneg_right
        (by rw [pow_succ']; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k]) (by positivity))
    · have hpow : (1 / 2 : ℝ) ^ (m - 1).toNat = 2 * (1 / 2 : ℝ) ^ m.toNat := by
        rw [← show (m - 1).toNat + 1 = m.toNat by omega, pow_succ']; ring
      calc ‖(diff1D^[k] raySeed1D) m - (diff1D^[k] raySeed1D) (m - 1)‖
          ≤ ‖(diff1D^[k] raySeed1D) m‖ + ‖(diff1D^[k] raySeed1D) (m - 1)‖ := norm_sub_le _ _
        _ ≤ (3 : ℝ) ^ k * (1 / 2 : ℝ) ^ m.toNat + (3 : ℝ) ^ k * (1 / 2 : ℝ) ^ (m - 1).toNat :=
            add_le_add (norm_diff1D_iter_le k m) (norm_diff1D_iter_le k (m - 1))
        _ = (3 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ m.toNat := by rw [hpow, pow_succ']; ring

private lemma diff1D_iter_nat : ∀ (k m : ℕ), k ≤ m →
    (diff1D^[k] raySeed1D) (m : ℤ) = (-1 : ℂ) ^ k * (((1 / 2 : ℝ) ^ m : ℝ) : ℂ)
  | 0, m, _ => by simp [raySeed1D]
  | k + 1, m, hkm => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hkm)
    rw [Function.iterate_succ_apply', diff1D, show ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) by omega,
      diff1D_iter_nat k (m' + 1) (by omega), diff1D_iter_nat k m' (by omega), pow_succ, pow_succ]
    push_cast; ring

private lemma summable_pow_diff1D_aux (N : ℕ) :
    Summable fun m : ℤ ↦ if 0 ≤ m then (m.toNat + 1 : ℝ) ^ N * (1 / 2 : ℝ) ^ m.toNat else 0 := by
  have h0 : Summable fun m : ℕ ↦ (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have h1d : Summable fun m : ℕ ↦ (m + 1 : ℝ) ^ N * (1 / 2 : ℝ) ^ m := by
    rw [show (fun m : ℕ ↦ (m + 1 : ℝ) ^ N * (1 / 2 : ℝ) ^ m) =
      fun m ↦ 2 * (((m + 1 : ℕ) : ℝ) ^ N * (1 / 2 : ℝ) ^ (m + 1)) from
      funext fun m ↦ by rw [pow_succ]; push_cast; ring]
    exact ((summable_nat_add_iff 1).mpr h0).mul_left 2
  refine (Nat.cast_injective.summable_iff (β := ℤ) fun m hm ↦ ?_).mp
    (by convert h1d using 1; ext m; simp)
  split_ifs with h0 <;> [exact absurd ⟨m.toNat, Int.toNat_of_nonneg h0⟩ hm; rfl]

private lemma summable_pow_mul_diff1D_iter (k d : ℕ) :
    Summable fun m : ℤ ↦ (m : ℂ) ^ d * (diff1D^[k] raySeed1D) m := by
  refine Summable.of_norm_bounded ((summable_pow_diff1D_aux d).mul_left ((3 : ℝ) ^ k)) fun m ↦ ?_
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, norm_mul, norm_pow, Complex.norm_intCast]
    have hm_le : |(m : ℝ)| ^ d ≤ (m.toNat + 1 : ℝ) ^ d := by
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ d
      rw [abs_of_nonneg (by exact_mod_cast hm)]; exact_mod_cast (by omega : m ≤ m.toNat + 1)
    exact ((mul_le_mul hm_le (norm_diff1D_iter_le k m) (norm_nonneg _) (by positivity)).trans_eq
      (by ring))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
      diff1D_iter_eq_zero_of_neg k m (not_le.mp hm), mul_zero, norm_zero, mul_zero]

private lemma tsum_pow_mul_diff1D_iter_eq_zero :
    ∀ (k d : ℕ), d < k → ∑' m : ℤ, (m : ℂ) ^ d * (diff1D^[k] raySeed1D) m = 0
  | 0, d, hd => absurd hd (Nat.not_lt_zero d)
  | k + 1, 0, _ => by
    have hs1 : Summable fun m : ℤ ↦ (diff1D^[k] raySeed1D) m := by
      simpa using summable_pow_mul_diff1D_iter k 0
    have hs2 : Summable fun m : ℤ ↦ (diff1D^[k] raySeed1D) (m - 1) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mp (by simpa [Function.comp_def] using hs1)
    have hts : ∑' m : ℤ, (diff1D^[k] raySeed1D) (m - 1) = ∑' m : ℤ, (diff1D^[k] raySeed1D) m := by
      simpa using ((Equiv.addRight (1 : ℤ)).tsum_eq (fun m ↦ (diff1D^[k] raySeed1D) (m - 1))).symm
    simp_rw [pow_zero, one_mul, Function.iterate_succ_apply', diff1D]
    rw [hs1.tsum_sub hs2, hts, sub_self]
  | k + 1, d + 1, hd => by
    have hs1 := summable_pow_mul_diff1D_iter k (d + 1)
    have hs2_shift :
        Summable fun m : ℤ ↦ ((m + 1 : ℤ) : ℂ) ^ (d + 1) * (diff1D^[k] raySeed1D) m := by
      have hbin : ∀ m : ℤ, ((m + 1 : ℤ) : ℂ) ^ (d + 1) * (diff1D^[k] raySeed1D) m =
          ∑ r ∈ Finset.range (d + 2), ((d + 1).choose r : ℂ) *
            ((m : ℂ) ^ r * (diff1D^[k] raySeed1D) m) := fun m ↦ by
        push_cast; rw [add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one]; ring
      simp_rw [hbin]
      exact summable_sum fun r _ ↦ (summable_pow_mul_diff1D_iter k r).mul_left _
    have hs2 : Summable fun m : ℤ ↦ (m : ℂ) ^ (d + 1) * (diff1D^[k] raySeed1D) (m - 1) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mp (by simpa [Function.comp_def] using hs2_shift)
    have hts2 : ∑' m : ℤ, (m : ℂ) ^ (d + 1) * (diff1D^[k] raySeed1D) (m - 1) =
        ∑' m : ℤ, ((m + 1 : ℤ) : ℂ) ^ (d + 1) * (diff1D^[k] raySeed1D) m := by
      simpa using ((Equiv.addRight (1 : ℤ)).tsum_eq
        (fun m ↦ (m : ℂ) ^ (d + 1) * (diff1D^[k] raySeed1D) (m - 1))).symm
    have hstep : ∑' m : ℤ, (m : ℂ) ^ (d + 1) * (diff1D^[k + 1] raySeed1D) m =
        ∑' m : ℤ, ((m : ℂ) ^ (d + 1) - ((m + 1 : ℤ) : ℂ) ^ (d + 1)) *
          (diff1D^[k] raySeed1D) m := by
      simp only [Function.iterate_succ_apply', diff1D]
      simp_rw [mul_sub, hs1.tsum_sub hs2, hts2, ← hs1.tsum_sub hs2_shift, sub_mul]
    have hpoly : ∀ m : ℤ, ((m : ℂ) ^ (d + 1) - ((m + 1 : ℤ) : ℂ) ^ (d + 1)) *
        (diff1D^[k] raySeed1D) m = ∑ r ∈ Finset.range (d + 1),
          -((d + 1).choose r : ℂ) * ((m : ℂ) ^ r * (diff1D^[k] raySeed1D) m) := fun m ↦ by
      push_cast; rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow,
        mul_one, mul_one, sub_add_eq_sub_sub_swap, sub_self, zero_sub, ← Finset.sum_neg_distrib,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [one_pow, mul_one]; ring
    rw [hstep]; simp_rw [hpoly]
    rw [Summable.tsum_finsetSum fun r _ ↦ (summable_pow_mul_diff1D_iter k r).mul_left _]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [tsum_mul_left, tsum_pow_mul_diff1D_iter_eq_zero k r
        ((Finset.mem_range.mp hr).trans_le (Nat.le_of_lt_succ hd)), mul_zero]

private lemma eLpNorm_ray_le_tsum_norm {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : (Fin n → ℤ) → ℂ} (hF : Summable fun j ↦ ‖F j‖) :
    eLpNorm F q Measure.count ≤ ENNReal.ofReal (∑' j : Fin n → ℤ, ‖F j‖) := by
  have hsum_en : (∑' j : Fin n → ℤ, ‖F j‖ₑ) = ENNReal.ofReal (∑' j : Fin n → ℤ, ‖F j‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hF]
    exact tsum_congr fun j ↦ (ofReal_norm (F j)).symm
  by_cases hq_top : q = ∞
  · subst hq_top
    rw [eLpNorm_exponent_top (measurable_of_countable F).aestronglyMeasurable,
      eLpNormEssSup_eq_iSup (by simp), ← hsum_en]
    exact iSup_le fun j ↦ le_tsum (fun k ↦ ‖F k‖ₑ) j
  · have hq_ge1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    rw [eLpNorm_count_eq_tsum (lt_of_lt_of_le zero_lt_one hq).ne' hq_top, ← hsum_en]
    simpa using ENNReal.Lq_le_Lp_tsum (fun j ↦ ‖F j‖ₑ) zero_lt_one hq_ge1

private lemma exists_ray_witness {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ)
    (α : ℝ) :
    ∃ M : (Fin n → ℤ) → ℂ, Set.Infinite (Function.support M) ∧
      eLpNorm (fun j ↦ (((1 + discreteLatticeNorm j / 1) ^ α : ℝ) : ℂ) * M j) q
        Measure.count ≤ 1 ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → Summable fun j ↦ multiPow j β * M j) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
        ∑' j : Fin n → ℤ, multiPow j β * M j = 0) := by
  let i0 : Fin n := ⟨0, hn⟩; let g₁ := diff1D^[s + 1] raySeed1D
  let g : (Fin n → ℤ) → ℂ := fun j ↦ if ∀ l ≠ i0, j l = 0 then g₁ (j i0) else 0
  let φ : ℤ → Fin n → ℤ := fun m ↦ Pi.single i0 m
  have hφ_inj : Function.Injective φ := fun m₁ m₂ h ↦ by
    have := congrArg (fun f : Fin n → ℤ ↦ f i0) h; simpa [φ, Pi.single_eq_same] using this
  have hφ_ne : ∀ m, ∀ l ≠ i0, (φ m) l = 0 := fun m l hl ↦ by simp [φ, Pi.single_eq_of_ne hl]
  have hmem_range : ∀ j : Fin n → ℤ, (∀ l ≠ i0, j l = 0) → j ∈ Set.range φ := fun j h0 ↦
    ⟨j i0, funext fun l ↦ by
      by_cases hl : l = i0
      · subst hl; simp [φ]
      · exact (hφ_ne _ l hl).trans (h0 l hl).symm⟩
  have hg_off : ∀ j : Fin n → ℤ, j ∉ Set.range φ → g j = 0 := fun j hj ↦ by
    dsimp only [g]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd (hmem_range j h0) hj
  let N : ℕ := Nat.ceil α
  have hmaj_summ : Summable fun j : Fin n → ℤ ↦
      if 0 ≤ j i0 ∧ ∀ l ≠ i0, j l = 0 then
        ((j i0).toNat + 1 : ℝ) ^ N * (1 / 2 : ℝ) ^ (j i0).toNat
      else 0 := by
    refine (hφ_inj.summable_iff fun j hj ↦ by
      split_ifs with h0 <;> [exact absurd (hmem_range j h0.2) hj; rfl]).mp ?_
    convert summable_pow_diff1D_aux N using 1
    ext m; dsimp only [Function.comp_def]
    rw [show (φ m) i0 = m by simp [φ], if_congr (and_iff_left (hφ_ne m)) rfl rfl]
  have hsumm_wt : Summable fun j : Fin n → ℤ ↦
      ‖(((1 + discreteLatticeNorm j / 1) ^ α : ℝ) : ℂ) * g j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hmaj_summ.mul_left ((3 : ℝ) ^ (s + 1)))
    by_cases hcond : 0 ≤ j i0 ∧ ∀ l ≠ i0, j l = 0
    · have hdn_eq : discreteLatticeNorm j = ((j i0).toNat : ℝ) := by
        have hsq : PaperLib.Lattice.latticeNormSq j = (j i0).toNat ^ 2 := by
          rw [PaperLib.Lattice.latticeNormSq_def,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
            Finset.sum_eq_zero fun l hl ↦ by simp [hcond.2 l (Finset.ne_of_mem_erase hl)],
            add_zero, show (j i0).natAbs = (j i0).toNat by omega]
        rw [discreteLatticeNorm_def, hsq, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]
      have hw_le : (1 + discreteLatticeNorm j / 1) ^ α ≤ ((j i0).toNat + 1 : ℝ) ^ N := by
        rw [div_one, hdn_eq, add_comm]
        exact (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.le_add_left 1 (j i0).toNat) (Nat.le_ceil α)).trans_eq
          (Real.rpow_natCast _ N)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg j]) _)]
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond.2 h]
      exact (mul_le_mul hw_le (norm_diff1D_iter_le (s + 1) (j i0)) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, mul_zero, show g j = 0 from by
        dsimp only [g]; split_ifs with h0
        · exact diff1D_iter_eq_zero_of_neg (s + 1) (j i0) (not_le.mp fun hge ↦ hcond ⟨hge, h0⟩)
        · rfl, mul_zero, norm_zero]
  let B : ℝ := ∑' j : Fin n → ℤ, ‖(((1 + discreteLatticeNorm j / 1) ^ α : ℝ) : ℂ) * g j‖
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ ↦ norm_nonneg _
  let c : ℝ := (B + 1)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  let M : (Fin n → ℤ) → ℂ := fun j ↦ ((c : ℝ) : ℂ) * g j
  have hmom_aux : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
      Summable (fun j ↦ multiPow j β * g j) ∧ ∑' j : Fin n → ℤ, multiPow j β * g j = 0 := by
    intro β hβ
    by_cases hother : ∀ l ≠ i0, β l = 0
    · have hβ_lt : β i0 < s + 1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i0)).trans_lt (Nat.lt_succ_of_le hβ)
      have hsupp : Function.support (fun j : Fin n → ℤ ↦ multiPow j β * g j) ⊆ Set.range φ :=
        fun j hj ↦ by_contra fun hnot ↦ hj (by simp [hg_off j hnot])
      have hcomp : (fun m : ℤ ↦ multiPow (φ m) β * g (φ m)) =
          fun m : ℤ ↦ (m : ℂ) ^ β i0 * g₁ m := funext fun m ↦ by
        have hmp : multiPow (φ m) β = (m : ℂ) ^ β i0 := by
          rw [multiPow_def]
          refine (Finset.prod_eq_single i0 (fun l _ hl ↦ ?_)
            (fun h ↦ absurd (Finset.mem_univ i0) h)).trans (by simp [φ, Pi.single_eq_same])
          simp [φ, Pi.single_eq_of_ne hl, hother l hl]
        have hgφ : g (φ m) = g₁ m := by
          dsimp only [g]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hφ_ne m) h, show (φ m) i0 = m by simp [φ]]
        rw [hmp, hgφ]
      refine ⟨(hφ_inj.summable_iff fun j hj ↦ by simp [hg_off j hj]).mp (by
          change Summable fun m : ℤ ↦ multiPow (φ m) β * g (φ m)
          rw [hcomp]; exact summable_pow_mul_diff1D_iter (s + 1) (β i0)), ?_⟩
      rw [← hφ_inj.tsum_eq hsupp, hcomp]
      exact tsum_pow_mul_diff1D_iter_eq_zero (s + 1) (β i0) hβ_lt
    · push Not at hother; obtain ⟨l, hl, hbl⟩ := hother
      have h0 : (fun j : Fin n → ℤ ↦ multiPow j β * g j) = 0 := funext fun j ↦ by
        by_cases hjl : j l = 0
        · rw [Pi.zero_apply, mul_eq_zero]; left; rw [multiPow_def]
          exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hjl, hbl])
        · dsimp only [g]; rw [Pi.zero_apply, ite_eq_right_iff.mpr fun h ↦ absurd (h l hl) hjl,
            mul_zero]
      rw [h0]; exact ⟨summable_zero, tsum_zero⟩
  refine ⟨M, ?_, ?_, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ φ ((m + s + 1 : ℕ) : ℤ))
      (fun m₁ m₂ h ↦ by have := Int.ofNat.inj (hφ_inj h); omega) fun m ↦ by
      rw [Function.mem_support]; dsimp only [M, g, g₁]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hφ_ne _) h,
        show φ ((m + s + 1 : ℕ) : ℤ) i0 = ((m + s + 1 : ℕ) : ℤ) by simp [φ],
        diff1D_iter_nat (s + 1) (m + s + 1) (by omega)]
      simp [hc_pos.ne']
  · have heq : (fun j : Fin n → ℤ ↦ (((1 + discreteLatticeNorm j / 1) ^ α : ℝ) : ℂ) * M j) =
        fun j ↦ ((c : ℝ) : ℂ) * ((((1 + discreteLatticeNorm j / 1) ^ α : ℝ) : ℂ) * g j) :=
      funext fun j ↦ by simp only [M]; ring
    rw [heq, eLpNorm_ofReal_mul hc_pos.le]
    refine (mul_le_mul_of_nonneg_left (eLpNorm_ray_le_tsum_norm hq hsumm_wt) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (by linarith : B ≤ B + 1)
      hc_pos.le).trans_eq (inv_mul_cancel₀ (by linarith)))
  · rw [show (fun j ↦ multiPow j β * M j) = fun j ↦ ((c : ℝ) : ℂ) * (multiPow j β * g j) from
      funext fun j ↦ by simp only [M]; ring]; exact (hmom_aux β hβ).1.mul_left _
  · rw [show (fun j ↦ multiPow j β * M j) = fun j ↦ ((c : ℝ) : ℂ) * (multiPow j β * g j) from
      funext fun j ↦ by simp only [M]; ring, tsum_mul_left, (hmom_aux β hβ).2, mul_zero]

/-- Positive infinite-support witness (`n ≥ 1`): the `(s + 1)`-st finite difference of the
exponentially decaying half-line sequence along coordinate `0` is an infinitely supported
explicit-scale discrete `(p, q, s, ε)`-molecule at center `0` and scale `R = 1`. -/
theorem exists_infiniteSupport_isDiscreteCubeMolecule {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (_hp₀ : 0 < p) (_hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ M : (Fin n → ℤ) → ℂ,
      Set.Infinite (Function.support M) ∧ IsDiscreteCubeMolecule n p q s eps 0 1 M := by
  obtain ⟨M, hinf, hwt, hsm, hmom⟩ :=
    exists_ray_witness hn hq s ((n : ℝ) * moleculeExponent n p q s eps)
  refine ⟨M, hinf, le_rfl, heps, ?_, hsm, hmom⟩
  simpa [sub_zero, Real.one_rpow] using hwt

/-- Positive infinite-support witness (`n ≥ 1`): the `(s + 1)`-st finite difference of the
exponentially decaying half-line sequence along coordinate `0` is an infinitely supported
scale-free Coifman–Weiss discrete `(p, q, s, ε)`-molecule at center `0`. -/
theorem exists_infiniteSupport_isDiscreteMolecule {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (s : ℕ)
    {eps : ℝ} (heps : 0 < eps) (hp_eps : 1 / p - 1 < eps) (hs_eps : (s : ℝ) / n < eps) :
    ∃ M : (Fin n → ℤ) → ℂ,
      Set.Infinite (Function.support M) ∧ IsDiscreteMolecule n p q s eps 0 M := by
  let a : ℝ := moleculeParamA p eps; let b : ℝ := moleculeParamB q eps
  have ha_pos : 0 < a := by dsimp only [a]; rw [moleculeParamA_def]; linarith
  have hqb : 1 / q.toReal ≤ 1 / p := by
    by_cases hq_top : q = ∞
    · subst hq_top; simp [hp₀.le]
    · exact one_div_le_one_div_of_le hp₀ (hp₁.trans (by simpa using ENNReal.toReal_mono hq_top hq))
  have hab_le : a ≤ b := by
    dsimp only [a, b]; rw [moleculeParamA_def, moleculeParamB_def]; linarith
  have hb_pos : 0 < b := ha_pos.trans_le hab_le
  have hnb_nn : 0 ≤ (n : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) hb_pos.le
  obtain ⟨M, hinf, hwt, hsm, hmom⟩ := exists_ray_witness hn hq s ((n : ℝ) * b)
  have hN₀_le1 : eLpNorm M q Measure.count ≤ 1 :=
    (eLpNorm_mono (p := q) (measurable_of_countable _).aestronglyMeasurable fun j ↦ by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg j]) _)]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_rpow (by linarith [discreteLatticeNorm_nonneg j]) hnb_nn)).trans hwt
  have hNw_le1 : eLpNorm (fun j ↦ ((discreteLatticeNorm (j - 0) ^
      ((n : ℝ) * b) : ℝ) : ℂ) * M j) q Measure.count ≤ 1 :=
    (eLpNorm_mono (p := q) (measurable_of_countable _).aestronglyMeasurable fun j ↦ by
      have h1 : discreteLatticeNorm (j - 0) ^ ((n : ℝ) * b) ≤
          (1 + discreteLatticeNorm j / 1) ^ ((n : ℝ) * b) := by
        rw [sub_zero, div_one]; exact Real.rpow_le_rpow (discreteLatticeNorm_nonneg _)
          (by linarith [discreteLatticeNorm_nonneg j]) hnb_nn
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (discreteLatticeNorm_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg j]) _)]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans hwt
  refine ⟨M, hinf, heps, hp_eps, hs_eps, ?_, hsm, hmom⟩
  exact (mul_le_mul' (ENNReal.rpow_le_rpow hN₀_le1 (div_nonneg ha_pos.le hb_pos.le))
    (ENNReal.rpow_le_rpow hNw_le1 (sub_nonneg.mpr ((div_le_one hb_pos).mpr hab_le)))).trans_eq
    (by simp)

/-- Negative witness: the Kronecker delta `δ₀` is not an explicit-scale discrete
`(p, q, s, ε)`-molecule for any center `x₀`, scale `R`, or exponents `(p, q, s, ε)`. -/
theorem not_isDiscreteCubeMolecule_single {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (eps : ℝ)
    (x0 : Fin n → ℤ) (R : ℝ) :
    ¬ IsDiscreteCubeMolecule n p q s eps x0 R (Pi.single (0 : Fin n → ℤ) (1 : ℂ)) := by
  intro hM; have hm := hM.moment_eq_zero 0 (by simp)
  simp only [multiPow_zero_exp, one_mul, Pi.single_apply] at hm
  rw [tsum_ite_eq] at hm; exact one_ne_zero hm

/-- Negative witness: the Kronecker delta `δ₀` is not a scale-free Coifman–Weiss discrete
`(p, q, s, ε)`-molecule for any center `x₀` or exponents `(p, q, s, ε)`. -/
theorem not_isDiscreteMolecule_single {n : ℕ} (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (eps : ℝ)
    (x0 : Fin n → ℤ) :
    ¬ IsDiscreteMolecule n p q s eps x0 (Pi.single (0 : Fin n → ℤ) (1 : ℂ)) := by
  intro hM; have hm := hM.moment_eq_zero 0 (by simp)
  simp only [multiPow_zero_exp, one_mul, Pi.single_apply] at hm
  rw [tsum_ite_eq] at hm; exact one_ne_zero hm

end MoleculeWitnesses

end PaperLib.BozaCarroDiscreteHardy
