module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartan Volume Growth and Harish-Chandra Xi Integrability on Local Unitary Pairs
Cartan double-coset volume growth versus Harish-Chandra spherical decay for codimension-one
local unitary pairs over non-archimedean local fields (q_v >= 2) and real archimedean signatures
U(p_1, q_1) x U(p_0, q_0), following A. Ichino and T. Ikeda (Geom. Funct. Anal. 19, 2010,
Prop. 1.1 and Sec. 2, pp. 1378-1425) and R. N. Harris (IMRN 2014, Prop. 2.4, pp. 303-389).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real Set
open scoped ENNReal InnerProductSpace Topology

namespace RepresentationTheory.ClassicalGroups.TemperedXiIntegrable

/-! ### 1. Codimension-one unitary embeddings, split ranks, and dominant Cartan cones -/

section UnitaryRanksAndCones

/-- Codimension-one block-diagonal matrix extending an n x n complex matrix by 1 at the last
diagonal entry and 0 off-diagonally along the last row and column. -/
def unitaryBlockMat (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j ↦ if hi : (i : ℕ) < n then
    (if hj : (j : ℕ) < n then U ⟨i, hi⟩ ⟨j, hj⟩ else 0) else (if (j : ℕ) < n then 0 else 1)
@[scoped simp] theorem unitaryBlockMat_castSucc (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : unitaryBlockMat n U i.castSucc j.castSucc = U i j := by
  simp [unitaryBlockMat, i.isLt, j.isLt]
@[scoped simp] theorem unitaryBlockMat_last_right (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) : unitaryBlockMat n U i.castSucc (Fin.last n) = 0 := by
  simp [unitaryBlockMat, i.isLt]
@[scoped simp] theorem unitaryBlockMat_last_left (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) : unitaryBlockMat n U (Fin.last n) j.castSucc = 0 := by
  simp [unitaryBlockMat, j.isLt]
@[scoped simp] theorem unitaryBlockMat_last_last (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    unitaryBlockMat n U (Fin.last n) (Fin.last n) = 1 := by simp [unitaryBlockMat]
theorem unitaryBlockMat_one (n : ℕ) : unitaryBlockMat n (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases (by simp) (fun j₀ ↦ ?_) j
    rw [unitaryBlockMat_last_left, Matrix.one_apply_ne (Fin.castSucc_ne_last j₀).symm]
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [unitaryBlockMat_last_right, Matrix.one_apply_ne (Fin.castSucc_ne_last i₀)]
    · rw [unitaryBlockMat_castSucc]
      by_cases hij : i₀ = j₀
      · subst hij
        simp
      · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (fun h ↦ hij (Fin.castSucc_inj.mp h))]
theorem unitaryBlockMat_mul (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) :
    unitaryBlockMat n (U * V) = unitaryBlockMat n U * unitaryBlockMat n V := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  · exact Fin.lastCases (by simp) (fun _ ↦ by simp [Matrix.mul_apply]) j
theorem unitaryBlockMat_star (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) :
    star (unitaryBlockMat n U) = unitaryBlockMat n (star U) := by
  ext i j
  change star (unitaryBlockMat n U j i) = unitaryBlockMat n (star U) i j
  refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
  · exact Fin.lastCases (by simp) (fun _ ↦ by
      rw [unitaryBlockMat_castSucc, unitaryBlockMat_castSucc]
      rfl) j
/-- Canonical codimension-one unitary subgroup homomorphism U(n) ->* U(n + 1). -/
def unitaryBlockHom (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin (n + 1)) ℂ where
  toFun U := ⟨unitaryBlockMat n U.1, by
    rw [Matrix.mem_unitaryGroup_iff, unitaryBlockMat_star, ← unitaryBlockMat_mul,
      Matrix.mem_unitaryGroup_iff.mp U.2, unitaryBlockMat_one]⟩
  map_one' := Subtype.ext (unitaryBlockMat_one n)
  map_mul' U V := Subtype.ext (unitaryBlockMat_mul n U.1 V.1)
@[scoped simp] theorem coe_unitaryBlockHom (n : ℕ) (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (unitaryBlockHom n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = unitaryBlockMat n U.1 := rfl
theorem unitaryBlockHom_injective (n : ℕ) : Function.Injective (unitaryBlockHom n) := by
  intro U V hUV
  apply Subtype.ext
  ext i j
  have hij := congr_arg (fun M : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc) hUV
  simpa using hij
/-- Real split rank min(p, q) of the indefinite real unitary group U(p, q). -/
def realSplitRank (p q : ℕ) : ℕ := min p q
/-- Quasi-split Witt rank floor(n / 2) of an n-dimensional Hermitian space. -/
def quasiSplitRank (n : ℕ) : ℕ := n / 2
theorem two_mul_realSplitRank_le (p q : ℕ) : 2 * realSplitRank p q ≤ p + q := by
  unfold realSplitRank
  omega
theorem two_mul_quasiSplitRank_le (n : ℕ) : 2 * quasiSplitRank n ≤ n := Nat.mul_div_le n 2
theorem realSplitRank_quasi_eq (k : ℕ) :
    realSplitRank k k = quasiSplitRank (2 * k) ∧
      realSplitRank (k + 1) k = quasiSplitRank (2 * k + 1) := by
  unfold realSplitRank quasiSplitRank
  omega
theorem realSplitRank_codimOne_step (p q : ℕ) :
    (realSplitRank (p + 1) q = realSplitRank p q ∨
      realSplitRank (p + 1) q = realSplitRank p q + 1) ∧
      realSplitRank p q ≤ realSplitRank (p + 1) q := by
  unfold realSplitRank
  omega
/-- Non-archimedean dominant Cartan cone condition a_0 >= a_1 >= ... >= a_{r-1} >= 0. -/
def IsPadicDominant (r : ℕ) (a : Fin r → ℕ) : Prop := Antitone a
/-- Real archimedean dominant Weyl chamber condition t_0 >= t_1 >= ... >= t_{r-1} >= 0. -/
def IsArchDominant (r : ℕ) (t : Fin r → ℝ) : Prop := (∀ i : Fin r, 0 ≤ t i) ∧ Antitone t
theorem isPadicDominant_const (r c : ℕ) : IsPadicDominant r (fun _ ↦ c) := fun _ _ _ ↦ le_rfl
theorem isArchDominant_const (r : ℕ) {c : ℝ} (hc : 0 ≤ c) : IsArchDominant r (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, fun _ _ _ ↦ le_rfl⟩
theorem isArchDominant_of_padic {r : ℕ} {a : Fin r → ℕ} (ha : IsPadicDominant r a) :
    IsArchDominant r (fun i ↦ (a i : ℝ)) :=
  ⟨fun i ↦ Nat.cast_nonneg (a i), fun _ _ hij ↦ Nat.cast_le.mpr (ha hij)⟩
/-- Codimension-one non-archimedean Cartan cocharacter embedding by zero-padding. -/
def padicCartanEmbed (r₀ r₁ : ℕ) (a : Fin r₀ → ℕ) : Fin r₁ → ℕ :=
  fun j ↦ if hj : (j : ℕ) < r₀ then a ⟨j, hj⟩ else 0
/-- Codimension-one real archimedean Cartan vector embedding by zero-padding. -/
def archCartanEmbed (r₀ r₁ : ℕ) (t : Fin r₀ → ℝ) : Fin r₁ → ℝ :=
  fun j ↦ if hj : (j : ℕ) < r₀ then t ⟨j, hj⟩ else 0
@[scoped simp] theorem padicCartanEmbed_castLE {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (a : Fin r₀ → ℕ)
    (i : Fin r₀) : padicCartanEmbed r₀ r₁ a (Fin.castLE hr i) = a i := by
  simp [padicCartanEmbed, i.isLt]
@[scoped simp] theorem archCartanEmbed_castLE {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (t : Fin r₀ → ℝ)
    (i : Fin r₀) : archCartanEmbed r₀ r₁ t (Fin.castLE hr i) = t i := by
  simp [archCartanEmbed, i.isLt]
theorem padicCartanEmbed_injective {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) :
    Function.Injective (padicCartanEmbed r₀ r₁) := fun _ _ hab ↦
  funext fun i ↦ by simpa using congr_fun hab (Fin.castLE hr i)
theorem archCartanEmbed_injective {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) :
    Function.Injective (archCartanEmbed r₀ r₁) := fun _ _ hst ↦
  funext fun i ↦ by simpa using congr_fun hst (Fin.castLE hr i)
theorem isPadicDominant_embed {r₀ r₁ : ℕ} {a : Fin r₀ → ℕ} (ha : IsPadicDominant r₀ a) :
    IsPadicDominant r₁ (padicCartanEmbed r₀ r₁ a) := by
  intro j₁ j₂ hj
  dsimp only [padicCartanEmbed]
  by_cases h₁ : (j₁ : ℕ) < r₀
  · by_cases h₂ : (j₂ : ℕ) < r₀
    · simp only [h₁, h₂, ↓reduceDIte]
      exact ha (Fin.mk_le_mk.mpr hj)
    · simp only [h₁, h₂, ↓reduceDIte]
      exact Nat.zero_le _
  · have h₂ : ¬ ((j₂ : ℕ) < r₀) := fun hlt ↦ h₁ (lt_of_le_of_lt hj hlt)
    simp only [h₁, h₂, ↓reduceDIte, le_rfl]
theorem isArchDominant_embed {r₀ r₁ : ℕ} {t : Fin r₀ → ℝ} (ht : IsArchDominant r₀ t) :
    IsArchDominant r₁ (archCartanEmbed r₀ r₁ t) := by
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · dsimp only [archCartanEmbed]
    split_ifs with hj₀
    · exact ht.1 ⟨j, hj₀⟩
    · exact le_rfl
  · dsimp only [archCartanEmbed]
    by_cases h₁ : (j₁ : ℕ) < r₀
    · by_cases h₂ : (j₂ : ℕ) < r₀
      · simp only [h₁, h₂, ↓reduceDIte]
        exact ht.2 (Fin.mk_le_mk.mpr hj)
      · simp only [h₁, h₂, ↓reduceDIte]
        exact ht.1 ⟨j₁, h₁⟩
    · have h₂ : ¬ ((j₂ : ℕ) < r₀) := fun hlt ↦ h₁ (lt_of_le_of_lt hj hlt)
      simp only [h₁, h₂, ↓reduceDIte, le_rfl]
/-- Discrete l^1 shell height sum_i a_i on Fin r -> Nat. -/
def padicShellNorm (r : ℕ) (a : Fin r → ℕ) : ℕ := ∑ i : Fin r, a i
/-- Continuous l^1 Cartan slab height sum_i t_i on Fin r -> Real. -/
def archSlabNorm (r : ℕ) (t : Fin r → ℝ) : ℝ := ∑ i : Fin r, t i
@[scoped simp] theorem padicShellNorm_zero (r : ℕ) : padicShellNorm r 0 = 0 := by
  simp [padicShellNorm]
@[scoped simp] theorem archSlabNorm_zero (r : ℕ) : archSlabNorm r 0 = 0 := by simp [archSlabNorm]
theorem archSlabNorm_nonneg {r : ℕ} {t : Fin r → ℝ} (ht : IsArchDominant r t) :
    0 ≤ archSlabNorm r t := Finset.sum_nonneg fun i _ ↦ ht.1 i
theorem padicShellNorm_pos {r : ℕ} {a : Fin r → ℕ} (ha : a ≠ 0) : 1 ≤ padicShellNorm r a := by
  have hex : ∃ i : Fin r, a i ≠ 0 := by
    by_contra hall
    simp only [not_exists, Decidable.not_not] at hall
    exact ha (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hle : a i₀ ≤ padicShellNorm r a :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  omega
private theorem sum_dite_prefix {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (f : Fin r₀ → ℝ) :
    (∑ j : Fin r₁, if hj : (j : ℕ) < r₀ then f ⟨j, hj⟩ else 0) = ∑ i : Fin r₀, f i := by
  let emb : Fin r₀ ↪ Fin r₁ := Fin.castLEEmb hr
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.map emb Finset.univ))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [emb, i.isLt]
  · intro j _ hj
    have hge : ¬ ((j : ℕ) < r₀) := fun hlt ↦
      hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]
theorem padicShellNorm_embed {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (a : Fin r₀ → ℕ) :
    padicShellNorm r₁ (padicCartanEmbed r₀ r₁ a) = padicShellNorm r₀ a := by
  apply Nat.cast_injective (R := ℝ)
  simp only [padicShellNorm, padicCartanEmbed, Nat.cast_sum]
  rw [← sum_dite_prefix hr (fun i ↦ (a i : ℝ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rfl
  · exact Nat.cast_zero
theorem archSlabNorm_embed {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (t : Fin r₀ → ℝ) :
    archSlabNorm r₁ (archCartanEmbed r₀ r₁ t) = archSlabNorm r₀ t :=
  sum_dite_prefix hr t

end UnitaryRanksAndCones

/-! ### 2. Borel modulus linear forms and the dominant-wall exponent inequality -/

section BorelModulusInequality

/-- Non-archimedean minimal-parabolic modulus linear form sum_i kappa (m - 2i - 1) a_i. -/
def padicBorelExp (r m : ℕ) (κ : ℝ) (a : Fin r → ℕ) : ℝ :=
  ∑ i : Fin r, κ * ((m : ℝ) - 2 * (i : ℕ) - 1) * (a i : ℝ)
/-- Real archimedean minimal-parabolic modulus linear form sum_i 2 (m - 2i - 1) t_i. -/
def archBorelExp (r m : ℕ) (t : Fin r → ℝ) : ℝ :=
  ∑ i : Fin r, 2 * ((m : ℝ) - 2 * (i : ℕ) - 1) * t i
@[scoped simp] theorem padicBorelExp_zero (r m : ℕ) (κ : ℝ) : padicBorelExp r m κ 0 = 0 := by
  simp [padicBorelExp]
@[scoped simp] theorem archBorelExp_zero (r m : ℕ) : archBorelExp r m 0 = 0 := by
  simp [archBorelExp]
private theorem root_factor_nonneg {r m : ℕ} (hm : 2 * r ≤ m) (i : Fin r) :
    0 ≤ (m : ℝ) - 2 * (i : ℕ) - 1 := by
  have hi : 2 * (i : ℕ) + 1 ≤ m := by
    have hlt := i.isLt
    omega
  have hcast : (2 * (i : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
  linarith
theorem padicBorelExp_nonneg {r m : ℕ} {κ : ℝ} (hm : 2 * r ≤ m) (hκ : 0 ≤ κ)
    (a : Fin r → ℕ) : 0 ≤ padicBorelExp r m κ a :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg hκ (root_factor_nonneg hm i)) (Nat.cast_nonneg (a i))
theorem archBorelExp_nonneg {r m : ℕ} (hm : 2 * r ≤ m) {t : Fin r → ℝ}
    (ht : IsArchDominant r t) : 0 ≤ archBorelExp r m t :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg zero_le_two (root_factor_nonneg hm i)) (ht.1 i)
/-- Exact codimension-one shift identity for p-adic Borel modulus exponents. -/
theorem padicBorelExp_codimOne_sub {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n : ℕ) (κ : ℝ)
    (a : Fin r₀ → ℕ) :
    padicBorelExp r₁ (n + 1) κ (padicCartanEmbed r₀ r₁ a) - padicBorelExp r₀ n κ a =
      κ * (padicShellNorm r₀ a : ℝ) := by
  have hlhs : padicBorelExp r₁ (n + 1) κ (padicCartanEmbed r₀ r₁ a) =
      ∑ i : Fin r₀, κ * (((n + 1 : ℕ) : ℝ) - 2 * (i : ℕ) - 1) * (a i : ℝ) := by
    rw [padicBorelExp, ← sum_dite_prefix hr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [padicCartanEmbed]
    split_ifs
    · rfl
    · simp
  rw [hlhs, padicBorelExp, padicShellNorm, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring
/-- Exact codimension-one shift identity for real archimedean Borel modulus exponents. -/
theorem archBorelExp_codimOne_sub {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n : ℕ) (t : Fin r₀ → ℝ) :
    archBorelExp r₁ (n + 1) (archCartanEmbed r₀ r₁ t) - archBorelExp r₀ n t =
      2 * archSlabNorm r₀ t := by
  have hlhs : archBorelExp r₁ (n + 1) (archCartanEmbed r₀ r₁ t) =
      ∑ i : Fin r₀, 2 * (((n + 1 : ℕ) : ℝ) - 2 * (i : ℕ) - 1) * t i := by
    rw [archBorelExp, ← sum_dite_prefix hr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [archCartanEmbed]
    split_ifs
    · rfl
    · simp
  rw [hlhs, archBorelExp, archSlabNorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring
/-- Net non-archimedean Cartan volume-versus-Xi exponent balance. -/
def padicNetExp (r₀ r₁ n : ℕ) (κ : ℝ) (a : Fin r₀ → ℕ) : ℝ :=
  padicBorelExp r₀ n κ a -
    (1 / 2 : ℝ) * (padicBorelExp r₁ (n + 1) κ (padicCartanEmbed r₀ r₁ a) + padicBorelExp r₀ n κ a)
/-- Net real archimedean Cartan volume-versus-Xi exponent balance. -/
def archNetExp (r₀ r₁ n : ℕ) (t : Fin r₀ → ℝ) : ℝ :=
  archBorelExp r₀ n t -
    (1 / 2 : ℝ) * (archBorelExp r₁ (n + 1) (archCartanEmbed r₀ r₁ t) + archBorelExp r₀ n t)
theorem padicNetExp_eq {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n : ℕ) (κ : ℝ) (a : Fin r₀ → ℕ) :
    padicNetExp r₀ r₁ n κ a = -(κ / 2) * (padicShellNorm r₀ a : ℝ) := by
  have hsub := padicBorelExp_codimOne_sub hr n κ a
  unfold padicNetExp
  linarith
/-- Ichino-Ikeda and Harris Proposition 2.4 dominant-wall exponent inequality (p-adic case). -/
theorem padicNetExp_le_neg_half {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n : ℕ) {κ : ℝ} (hκ : 1 ≤ κ)
    (a : Fin r₀ → ℕ) :
    padicNetExp r₀ r₁ n κ a ≤ -(1 / 2 : ℝ) * (padicShellNorm r₀ a : ℝ) := by
  rw [padicNetExp_eq hr n κ a]
  have hnorm : 0 ≤ (padicShellNorm r₀ a : ℝ) := Nat.cast_nonneg _
  nlinarith
theorem padicNetExp_le_neg_half_step {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n : ℕ) {κ : ℝ}
    (hκ : 1 ≤ κ) {a : Fin r₀ → ℕ} (ha : a ≠ 0) :
    padicNetExp r₀ r₁ n κ a ≤ -(1 / 2 : ℝ) := by
  have h1 : (1 : ℝ) ≤ (padicShellNorm r₀ a : ℝ) := by exact_mod_cast padicShellNorm_pos ha
  linarith [padicNetExp_le_neg_half hr n hκ a]
theorem archNetExp_eq {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n : ℕ) (t : Fin r₀ → ℝ) :
    archNetExp r₀ r₁ n t = -archSlabNorm r₀ t := by
  have hsub := archBorelExp_codimOne_sub hr n t
  unfold archNetExp
  linarith
/-- Real archimedean dominant-wall exponent inequality on the positive Weyl chamber. -/
theorem archNetExp_le_neg_half {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n : ℕ) {t : Fin r₀ → ℝ}
    (ht : IsArchDominant r₀ t) :
    archNetExp r₀ r₁ n t ≤ -(1 / 2 : ℝ) * archSlabNorm r₀ t := by
  rw [archNetExp_eq hr n t]
  linarith [archSlabNorm_nonneg ht]

end BorelModulusInequality

/-! ### 3. Multiplicative Borel moduli, Harish-Chandra Xi envelopes, and polynomial absorption -/

section MultiplicativeXiBounds

/-- Multiplicative non-archimedean Borel modulus q^{ell_m(a)}. -/
def padicBorelMod (q r m : ℕ) (κ : ℝ) (a : Fin r → ℕ) : ℝ := (q : ℝ) ^ padicBorelExp r m κ a
/-- Harish-Chandra spherical envelope (1 + ||a||_1)^d * delta_B(a)^{-1/2}. -/
def padicXiEnvelope (q r m d : ℕ) (κ : ℝ) (a : Fin r → ℕ) : ℝ :=
  ((1 : ℝ) + (padicShellNorm r a : ℝ)) ^ d * (padicBorelMod q r m κ a) ^ (-(1 / 2 : ℝ))
/-- Sigma-tempered spherical envelope multiplying padicXiEnvelope by q^{sigma * ||a||_1}. -/
def padicSigmaXi (q r m d : ℕ) (κ σ : ℝ) (a : Fin r → ℕ) : ℝ :=
  padicXiEnvelope q r m d κ a * (q : ℝ) ^ (σ * (padicShellNorm r a : ℝ))
/-- Multiplicative real archimedean Borel modulus exp(ell_m(t)). -/
def archBorelMod (r m : ℕ) (t : Fin r → ℝ) : ℝ := Real.exp (archBorelExp r m t)
/-- Real archimedean Harish-Chandra spherical envelope (1 + ||t||_1)^d * exp(-ell_m(t) / 2). -/
def archXiEnvelope (r m d : ℕ) (t : Fin r → ℝ) : ℝ :=
  ((1 : ℝ) + archSlabNorm r t) ^ d * Real.exp (-(1 / 2 : ℝ) * archBorelExp r m t)
/-- Real archimedean sigma-tempered spherical envelope. -/
def archSigmaXi (r m d : ℕ) (σ : ℝ) (t : Fin r → ℝ) : ℝ :=
  archXiEnvelope r m d t * Real.exp (σ * archSlabNorm r t)
@[scoped simp] theorem padicBorelMod_zero (q r m : ℕ) (κ : ℝ) : padicBorelMod q r m κ 0 = 1 := by
  simp [padicBorelMod]
@[scoped simp] theorem padicXiEnvelope_zero (q r m d : ℕ) (κ : ℝ) :
    padicXiEnvelope q r m d κ 0 = 1 := by simp [padicXiEnvelope]
@[scoped simp] theorem padicSigmaXi_zero_sigma (q r m d : ℕ) (κ : ℝ) (a : Fin r → ℕ) :
    padicSigmaXi q r m d κ 0 a = padicXiEnvelope q r m d κ a := by simp [padicSigmaXi]
@[scoped simp] theorem archBorelMod_zero (r m : ℕ) : archBorelMod r m 0 = 1 := by
  simp [archBorelMod]
@[scoped simp] theorem archSigmaXi_zero_sigma (r m d : ℕ) (t : Fin r → ℝ) :
    archSigmaXi r m d 0 t = archXiEnvelope r m d t := by simp [archSigmaXi]
private theorem q_pos_and_one_lt {q : ℕ} (hq : 2 ≤ q) :
    (0 : ℝ) < (q : ℝ) ∧ (1 : ℝ) < (q : ℝ) := by
  have hqcast : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact ⟨by linarith, by linarith⟩
theorem padicBorelMod_pos {q : ℕ} (hq : 2 ≤ q) (r m : ℕ) (κ : ℝ) (a : Fin r → ℕ) :
    0 < padicBorelMod q r m κ a := Real.rpow_pos_of_pos (q_pos_and_one_lt hq).1 _
theorem padicSigmaXi_nonneg {q : ℕ} (hq : 2 ≤ q) (r m d : ℕ) (κ σ : ℝ) (a : Fin r → ℕ) :
    0 ≤ padicSigmaXi q r m d κ σ a := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := (q_pos_and_one_lt hq).1.le
  have hmod : 0 ≤ padicBorelMod q r m κ a := (padicBorelMod_pos hq r m κ a).le
  unfold padicSigmaXi padicXiEnvelope
  positivity
private theorem padic_mod_xi_algebra {q : ℕ} (hq : 2 ≤ q) (N E₀ E₁ σ₁ σ₀ : ℝ) (d₁ d₀ : ℕ) :
    (q : ℝ) ^ E₀ * (((1 : ℝ) + N) ^ d₁ * ((q : ℝ) ^ E₁) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (σ₁ * N)) *
        (((1 : ℝ) + N) ^ d₀ * ((q : ℝ) ^ E₀) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (σ₀ * N)) =
      ((1 : ℝ) + N) ^ (d₁ + d₀) *
        (q : ℝ) ^ (E₀ - (1 / 2 : ℝ) * (E₁ + E₀) + (σ₁ + σ₀) * N) := by
  obtain ⟨hq0, _⟩ := q_pos_and_one_lt hq
  have hring :
      (q : ℝ) ^ E₀ * (((1 : ℝ) + N) ^ d₁ * ((q : ℝ) ^ E₁) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (σ₁ * N)) *
          (((1 : ℝ) + N) ^ d₀ * ((q : ℝ) ^ E₀) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (σ₀ * N)) =
        (((1 : ℝ) + N) ^ d₁ * ((1 : ℝ) + N) ^ d₀) *
          ((q : ℝ) ^ E₀ * ((q : ℝ) ^ E₁) ^ (-(1 / 2 : ℝ)) *
            ((q : ℝ) ^ E₀) ^ (-(1 / 2 : ℝ)) * (q : ℝ) ^ (σ₁ * N) * (q : ℝ) ^ (σ₀ * N)) := by
    ring
  rw [hring, ← pow_add, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0,
    ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
  congr 2
  ring
/-- Multiplicative Borel modulus inequality across a codimension-one p-adic unitary pair. -/
theorem padicBorelMod_le_half_prod {q r₀ r₁ : ℕ} (hq : 2 ≤ q) (hr : r₀ ≤ r₁) (n : ℕ)
    {κ : ℝ} (hκ : 1 ≤ κ) (a : Fin r₀ → ℕ) :
    padicBorelMod q r₀ n κ a ≤
      (padicBorelMod q r₁ (n + 1) κ (padicCartanEmbed r₀ r₁ a)) ^ (1 / 2 : ℝ) *
        (padicBorelMod q r₀ n κ a) ^ (1 / 2 : ℝ) *
        (q : ℝ) ^ (-(1 / 2 : ℝ) * (padicShellNorm r₀ a : ℝ)) := by
  obtain ⟨hq0, hq1⟩ := q_pos_and_one_lt hq
  unfold padicBorelMod
  rw [← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq1.le
  have hexp := padicNetExp_le_neg_half hr n hκ a
  unfold padicNetExp at hexp
  linarith
theorem padicMod_mul_sigmaXi_le {q r₀ r₁ : ℕ} (hq : 2 ≤ q) (hr : r₀ ≤ r₁) (n d₁ d₀ : ℕ)
    {κ : ℝ} (hκ : 1 ≤ κ) (σ₁ σ₀ : ℝ) (a : Fin r₀ → ℕ) :
    padicBorelMod q r₀ n κ a *
        padicSigmaXi q r₁ (n + 1) d₁ κ σ₁ (padicCartanEmbed r₀ r₁ a) *
        padicSigmaXi q r₀ n d₀ κ σ₀ a ≤
      ((1 : ℝ) + (padicShellNorm r₀ a : ℝ)) ^ (d₁ + d₀) *
        (q : ℝ) ^ ((σ₁ + σ₀ - 1 / 2) * (padicShellNorm r₀ a : ℝ)) := by
  obtain ⟨_, hq1⟩ := q_pos_and_one_lt hq
  unfold padicSigmaXi padicXiEnvelope padicBorelMod
  rw [padicShellNorm_embed hr a, padic_mod_xi_algebra hq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hq1.le
  have hexp := padicNetExp_le_neg_half hr n hκ a
  unfold padicNetExp at hexp
  linarith
theorem archMod_mul_sigmaXi_le {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n d₁ d₀ : ℕ) (σ₁ σ₀ : ℝ)
    {t : Fin r₀ → ℝ} (ht : IsArchDominant r₀ t) :
    archBorelMod r₀ n t *
        archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) *
        archSigmaXi r₀ n d₀ σ₀ t ≤
      ((1 : ℝ) + archSlabNorm r₀ t) ^ (d₁ + d₀) *
        Real.exp ((σ₁ + σ₀ - 1 / 2) * archSlabNorm r₀ t) := by
  unfold archSigmaXi archXiEnvelope archBorelMod
  rw [archSlabNorm_embed hr t]
  set N : ℝ := archSlabNorm r₀ t
  set E₀ : ℝ := archBorelExp r₀ n t
  set E₁ : ℝ := archBorelExp r₁ (n + 1) (archCartanEmbed r₀ r₁ t)
  have hN : 0 ≤ N := archSlabNorm_nonneg ht
  have hlhs :
      Real.exp E₀ * (((1 : ℝ) + N) ^ d₁ * Real.exp (-(1 / 2 : ℝ) * E₁) * Real.exp (σ₁ * N)) *
          (((1 : ℝ) + N) ^ d₀ * Real.exp (-(1 / 2 : ℝ) * E₀) * Real.exp (σ₀ * N)) =
        (((1 : ℝ) + N) ^ d₁ * ((1 : ℝ) + N) ^ d₀) *
          (Real.exp E₀ * Real.exp (-(1 / 2 : ℝ) * E₁) *
            Real.exp (-(1 / 2 : ℝ) * E₀) * Real.exp (σ₁ * N) * Real.exp (σ₀ * N)) := by
    ring
  rw [hlhs, ← pow_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hexp := archNetExp_le_neg_half hr n ht
  unfold archNetExp at hexp
  change E₀ - (1 / 2 : ℝ) * (E₁ + E₀) ≤ -(1 / 2 : ℝ) * N at hexp
  linarith
/-- Explicit log-free polynomial-to-geometric absorption constant for q >= 2 and eps > 0. -/
def polyGainFactor (q d : ℕ) (ε : ℝ) : ℝ :=
  (1 + ((q : ℝ) ^ (ε / ((d : ℝ) + 1)) - 1)⁻¹) ^ d
/-- Explicit log-free polynomial-to-exponential absorption constant for eps > 0. -/
def archPolyGain (d : ℕ) (ε : ℝ) : ℝ := (1 + ((d : ℝ) + 1) / ε) ^ d
@[scoped simp] theorem polyGainFactor_zero_deg (q : ℕ) (ε : ℝ) : polyGainFactor q 0 ε = 1 := by
  simp [polyGainFactor]
@[scoped simp] theorem archPolyGain_zero_deg (ε : ℝ) : archPolyGain 0 ε = 1 := by
  simp [archPolyGain]
theorem polyGainFactor_pos {q : ℕ} (hq : 2 ≤ q) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < polyGainFactor q d ε := by
  have hsub : 0 < (q : ℝ) ^ (ε / ((d : ℝ) + 1)) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (q_pos_and_one_lt hq).2 (by positivity))
  unfold polyGainFactor
  positivity
theorem archPolyGain_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < archPolyGain d ε := by
  unfold archPolyGain
  positivity
theorem poly_le_gain_mul_q_rpow {q : ℕ} (hq : 2 ≤ q) (d : ℕ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ((1 : ℝ) + (k : ℝ)) ^ d ≤ polyGainFactor q d ε * (q : ℝ) ^ (ε * (k : ℝ)) := by
  obtain ⟨hq0, hq1⟩ := q_pos_and_one_lt hq
  set δ : ℝ := ε / ((d : ℝ) + 1)
  set μ : ℝ := (q : ℝ) ^ δ
  have hμ1 : 1 < μ := Real.one_lt_rpow hq1 (by positivity)
  set η : ℝ := μ - 1
  have hη : 0 < η := sub_pos.mpr hμ1
  have hbern : 1 + (k : ℝ) * η ≤ μ ^ k := by
    have heq : 1 + η = μ := by ring
    rw [← heq]
    exact one_add_mul_le_pow (by linarith) k
  have hstep : (1 : ℝ) + (k : ℝ) ≤ (1 + η⁻¹) * (1 + (k : ℝ) * η) := by
    have hexpand : (1 + η⁻¹) * (1 + (k : ℝ) * η) - ((1 : ℝ) + (k : ℝ)) = η⁻¹ + (k : ℝ) * η := by
      field_simp [hη.ne']
      ring
    linarith [show 0 ≤ η⁻¹ + (k : ℝ) * η by positivity]
  have hpow : ((1 : ℝ) + (k : ℝ)) ^ d ≤ ((1 + η⁻¹) * μ ^ k) ^ d :=
    pow_le_pow_left₀ (by positivity)
      (hstep.trans (mul_le_mul_of_nonneg_left hbern (by positivity))) d
  rw [mul_pow, ← pow_mul] at hpow
  have hμpow : μ ^ (k * d) ≤ μ ^ (k * (d + 1)) :=
    pow_le_pow_right₀ hμ1.le (Nat.mul_le_mul_left k (Nat.le_succ d))
  have hμeq : μ ^ (k * (d + 1)) = (q : ℝ) ^ (ε * (k : ℝ)) := by
    rw [← Real.rpow_natCast μ (k * (d + 1)), ← Real.rpow_mul hq0.le]
    congr 1
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [δ]
    push_cast
    field_simp [hd1]
  have hfin : (1 + η⁻¹) ^ d * μ ^ (k * (d + 1)) =
      polyGainFactor q d ε * (q : ℝ) ^ (ε * (k : ℝ)) := by
    rw [hμeq]
    rfl
  exact hpow.trans ((mul_le_mul_of_nonneg_left hμpow (by positivity)).trans_eq hfin)
theorem poly_le_gain_mul_exp (d : ℕ) {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 0 ≤ x) :
    ((1 : ℝ) + x) ^ d ≤ archPolyGain d ε * Real.exp (ε * x) := by
  set δ : ℝ := ε / ((d : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hstep : (1 : ℝ) + x ≤ (1 + δ⁻¹) * (1 + δ * x) := by
    have hexpand : (1 + δ⁻¹) * (1 + δ * x) - ((1 : ℝ) + x) = δ⁻¹ + δ * x := by
      field_simp [hδ.ne']
      ring
    linarith [show 0 ≤ δ⁻¹ + δ * x by positivity]
  have hexp1 : 1 + δ * x ≤ Real.exp (δ * x) := by linarith [Real.add_one_le_exp (δ * x)]
  have hpow : ((1 : ℝ) + x) ^ d ≤ ((1 + δ⁻¹) * Real.exp (δ * x)) ^ d :=
    pow_le_pow_left₀ (by positivity)
      (hstep.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))) d
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hdle : (d : ℝ) * (δ * x) ≤ ε * x := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hx
    have hd1 : 0 < (d : ℝ) + 1 := by positivity
    have hd_step : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have hcalc : ((d : ℝ) + 1) * δ = ε := mul_div_cancel₀ ε hd1.ne'
    exact (mul_le_mul_of_nonneg_right hd_step hδ.le).trans_eq hcalc
  have hgain : (1 + δ⁻¹) ^ d = archPolyGain d ε := by
    unfold archPolyGain
    congr 2
    dsimp only [δ]
    rw [inv_div]
  have hfin : (1 + δ⁻¹) ^ d * Real.exp (ε * x) = archPolyGain d ε * Real.exp (ε * x) := by
    rw [hgain]
  exact hpow.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdle)
    (by positivity)).trans_eq hfin)
/-- Absorbed geometric shell decay bound across a codimension-one p-adic unitary pair. -/
theorem padicMod_mul_sigmaXi_geom_le {q r₀ r₁ : ℕ} (hq : 2 ≤ q) (hr : r₀ ≤ r₁)
    (n d₁ d₀ : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) (σ₁ σ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (a : Fin r₀ → ℕ) :
    padicBorelMod q r₀ n κ a *
        padicSigmaXi q r₁ (n + 1) d₁ κ σ₁ (padicCartanEmbed r₀ r₁ a) *
        padicSigmaXi q r₀ n d₀ κ σ₀ a ≤
      polyGainFactor q (d₁ + d₀) ε *
        ((q : ℝ) ^ (-(1 / 2 - σ₁ - σ₀ - ε))) ^ padicShellNorm r₀ a := by
  obtain ⟨hq0, _⟩ := q_pos_and_one_lt hq
  have h1 := padicMod_mul_sigmaXi_le hq hr n d₁ d₀ hκ σ₁ σ₀ a
  have h2 := poly_le_gain_mul_q_rpow hq (d₁ + d₀) hε (padicShellNorm r₀ a)
  have hmul := mul_le_mul_of_nonneg_right h2
    (Real.rpow_nonneg hq0.le ((σ₁ + σ₀ - 1 / 2) * (padicShellNorm r₀ a : ℝ)))
  refine (h1.trans hmul).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hq0, ← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq0.le]
  congr 2
  ring
/-- Absorbed exponential slab decay bound across a codimension-one archimedean unitary pair. -/
theorem archMod_mul_sigmaXi_exp_le {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) (n d₁ d₀ : ℕ) (σ₁ σ₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) {t : Fin r₀ → ℝ} (ht : IsArchDominant r₀ t) :
    archBorelMod r₀ n t *
        archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) *
        archSigmaXi r₀ n d₀ σ₀ t ≤
      archPolyGain (d₁ + d₀) ε *
        Real.exp (-(1 / 2 - σ₁ - σ₀ - ε) * archSlabNorm r₀ t) := by
  have h1 := archMod_mul_sigmaXi_le hr n d₁ d₀ σ₁ σ₀ ht
  have h2 := poly_le_gain_mul_exp (d₁ + d₀) hε (archSlabNorm_nonneg ht)
  refine (h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

end MultiplicativeXiBounds

/-! ### 4. Multi-dimensional Cartan shell summability and positive chamber integrability -/

section ShellSummabilityAndSlabIntegrals

theorem summable_geom_shell (r : ℕ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    Summable (fun a : Fin r → ℕ ↦ ξ ^ padicShellNorm r a) := by
  induction r with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.summable_iff]
    have hdecomp : ((fun a : Fin (m + 1) → ℕ ↦ ξ ^ padicShellNorm (m + 1) a) ∘ e) =
        fun p : ℕ × (Fin m → ℕ) ↦ ξ ^ p.1 * ξ ^ padicShellNorm m p.2 := by
      ext ⟨a₀, aTail⟩
      simp only [Function.comp_apply, e, padicShellNorm, Fin.sum_univ_succ, Fin.consEquiv_apply,
        Fin.cons_zero, Fin.cons_succ, pow_add]
    rw [hdecomp]
    have hf : Summable (fun k : ℕ ↦ ξ ^ k) := summable_geometric_of_lt_one hξ0 hξ1
    have hprod := Summable.mul_of_nonneg hf ih
      (fun k ↦ pow_nonneg hξ0 k) (fun _ ↦ pow_nonneg hξ0 _)
    exact hprod
/-- Closed-form geometric shell sum ((1 - xi)^{-1})^r on Fin r -> Nat for 0 <= xi < 1. -/
theorem tsum_geom_shell (r : ℕ) {ξ : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1) :
    (∑' a : Fin r → ℕ, ξ ^ padicShellNorm r a) = ((1 - ξ)⁻¹) ^ r := by
  induction r with
  | zero =>
    rw [tsum_fintype]
    simp [padicShellNorm]
  | succ m ih =>
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.tsum_eq]
    have hdecomp : (fun p : ℕ × (Fin m → ℕ) ↦ ξ ^ padicShellNorm (m + 1) (e p)) =
        fun p : ℕ × (Fin m → ℕ) ↦ ξ ^ p.1 * ξ ^ padicShellNorm m p.2 := by
      ext ⟨a₀, aTail⟩
      simp only [e, padicShellNorm, Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, pow_add]
    rw [hdecomp]
    have hf : Summable (fun k : ℕ ↦ ξ ^ k) := summable_geometric_of_lt_one hξ0 hξ1
    have hg := summable_geom_shell m hξ0 hξ1
    have hfg := Summable.mul_of_nonneg hf hg (fun k ↦ pow_nonneg hξ0 k) (fun _ ↦ pow_nonneg hξ0 _)
    rw [← hf.tsum_mul_tsum hg hfg, tsum_geometric_of_lt_one hξ0 hξ1, ih, pow_succ']
theorem q_rpow_neg_lt_one {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    0 < (q : ℝ) ^ (-δ) ∧ (q : ℝ) ^ (-δ) < 1 := by
  obtain ⟨hq0, hq1⟩ := q_pos_and_one_lt hq
  exact ⟨Real.rpow_pos_of_pos hq0 (-δ), Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hδ)⟩
/-- Summability of the sigma-tempered Borel-times-Xi shell envelope over A_{V_0}^+ under
sigma_1 + sigma_0 < 1 / 2. -/
theorem summable_padicSigmaXi_cone {q r₀ r₁ n d₁ d₀ : ℕ} {κ σ₁ σ₀ : ℝ}
    (hq : 2 ≤ q) (hr : r₀ ≤ r₁) (hκ : 1 ≤ κ) (hσ : σ₁ + σ₀ < 1 / 2) :
    Summable (fun a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} ↦
      padicBorelMod q r₀ n κ a.1 *
        padicSigmaXi q r₁ (n + 1) d₁ κ σ₁ (padicCartanEmbed r₀ r₁ a.1) *
        padicSigmaXi q r₀ n d₀ κ σ₀ a.1) := by
  set ε : ℝ := (1 / 2 - σ₁ - σ₀) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  have hδ : 0 < 1 / 2 - σ₁ - σ₀ - ε := by
    dsimp only [ε]
    linarith
  obtain ⟨hξpos, hξlt⟩ := q_rpow_neg_lt_one hq hδ
  have hgeom := (summable_geom_shell r₀ hξpos.le hξlt).mul_left (polyGainFactor q (d₁ + d₀) ε)
  refine Summable.of_nonneg_of_le (fun a ↦ ?_)
    (fun a ↦ padicMod_mul_sigmaXi_geom_le hq hr n d₁ d₀ hκ σ₁ σ₀ hε a.1)
    (hgeom.comp_injective Subtype.coe_injective)
  have hmod := (padicBorelMod_pos hq r₀ n κ a.1).le
  have hxi1 := padicSigmaXi_nonneg hq r₁ (n + 1) d₁ κ σ₁ (padicCartanEmbed r₀ r₁ a.1)
  have hxi0 := padicSigmaXi_nonneg hq r₀ n d₀ κ σ₀ a.1
  positivity
/-- Explicit geometric-series upper bound on the dominant Cartan shell sum. -/
theorem tsum_padicSigmaXi_cone_le {q r₀ r₁ n d₁ d₀ : ℕ} {κ σ₁ σ₀ ε : ℝ}
    (hq : 2 ≤ q) (hr : r₀ ≤ r₁) (hκ : 1 ≤ κ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2 - σ₁ - σ₀) :
    (∑' a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a},
        padicBorelMod q r₀ n κ a.1 *
          padicSigmaXi q r₁ (n + 1) d₁ κ σ₁ (padicCartanEmbed r₀ r₁ a.1) *
          padicSigmaXi q r₀ n d₀ κ σ₀ a.1) ≤
      polyGainFactor q (d₁ + d₀) ε *
        ((1 - (q : ℝ) ^ (-(1 / 2 - σ₁ - σ₀ - ε)))⁻¹) ^ r₀ := by
  have hσ : σ₁ + σ₀ < 1 / 2 := by linarith
  have hδ : 0 < 1 / 2 - σ₁ - σ₀ - ε := by linarith
  obtain ⟨hξpos, hξlt⟩ := q_rpow_neg_lt_one hq hδ
  set C : ℝ := polyGainFactor q (d₁ + d₀) ε
  set ξ : ℝ := (q : ℝ) ^ (-(1 / 2 - σ₁ - σ₀ - ε))
  have hC : 0 ≤ C := (polyGainFactor_pos hq (d₁ + d₀) hε0).le
  have hgeom : Summable (fun b : Fin r₀ → ℕ ↦ C * ξ ^ padicShellNorm r₀ b) :=
    (summable_geom_shell r₀ hξpos.le hξlt).mul_left C
  have hle := Summable.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
    (fun _ _ ↦ mul_nonneg hC (pow_nonneg hξpos.le _))
    (fun a ↦ padicMod_mul_sigmaXi_geom_le hq hr n d₁ d₀ hκ σ₁ σ₀ hε0 a.1)
    (summable_padicSigmaXi_cone hq hr hκ hσ) hgeom
  rw [tsum_mul_left, tsum_geom_shell r₀ hξpos.le hξlt] at hle
  exact hle
/-- Positive orthant product Lebesgue measure on Fin r -> Real. -/
def archOrthantMeasure (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi (fun _ : Fin r ↦ volume.restrict (Ici (0 : ℝ)))
/-- Closed subset of archimedean dominant Cartan vectors in Fin r -> Real. -/
def archChamberSet (r : ℕ) : Set (Fin r → ℝ) := {t : Fin r → ℝ | IsArchDominant r t}
/-- Lebesgue measure restricted to the positive Weyl chamber in Fin r -> Real. -/
def archChamberMeasure (r : ℕ) : Measure (Fin r → ℝ) :=
  (archOrthantMeasure r).restrict (archChamberSet r)
theorem measurableSet_archChamberSet (r : ℕ) : MeasurableSet (archChamberSet r) := by
  have heq : archChamberSet r =
      (⋂ i : Fin r, {t : Fin r → ℝ | (0 : ℝ) ≤ t i}) ∩
        ⋂ i : Fin r, ⋂ j : {j : Fin r // i ≤ j}, {t : Fin r → ℝ | t j.1 ≤ t i} := by
    ext t
    simp only [archChamberSet, IsArchDominant, Antitone, mem_inter_iff, mem_iInter, Subtype.forall]
    rfl
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦ (isClosed_le continuous_const
    (continuous_apply i)).measurableSet).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      (isClosed_le (continuous_apply j.1) (continuous_apply i)).measurableSet)
private theorem ae_archChamber {r : ℕ} {P : (Fin r → ℝ) → Prop}
    (hP : ∀ t : Fin r → ℝ, IsArchDominant r t → P t) :
    ∀ᵐ t ∂(archChamberMeasure r), P t := by
  rw [archChamberMeasure, ae_restrict_iff' (measurableSet_archChamberSet r)]
  exact Eventually.of_forall hP
private theorem integrable_exp_one_dim {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : ℝ ↦ Real.exp (-δ * x)) (volume.restrict (Ici (0 : ℝ))) := by
  change IntegrableOn (fun x : ℝ ↦ Real.exp (-δ * x)) (Ici (0 : ℝ)) volume
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0
private theorem integral_exp_one_dim {δ : ℝ} (hδ : 0 < δ) :
    (∫ x : ℝ, Real.exp (-δ * x) ∂(volume.restrict (Ici (0 : ℝ)))) = δ⁻¹ := by
  rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0]
  simp [div_eq_mul_inv]
theorem integrable_exp_archOrthant (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : Fin r → ℝ ↦ Real.exp (-δ * archSlabNorm r t))
      (archOrthantMeasure r) := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-δ * x)
  have heq : (fun t : Fin r → ℝ ↦ Real.exp (-δ * archSlabNorm r t)) =
      fun t : Fin r → ℝ ↦ ∏ i : Fin r, φ (t i) := by
    ext t
    rw [archSlabNorm, Finset.mul_sum, Real.exp_sum]
  rw [heq, archOrthantMeasure]
  exact MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_one_dim hδ
/-- Exact Fubini evaluation int_{[0, infinity)^r} exp(-delta * ||t||_1) dt = (delta^{-1})^r. -/
theorem integral_exp_archOrthant (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t : Fin r → ℝ, Real.exp (-δ * archSlabNorm r t) ∂(archOrthantMeasure r)) = (δ⁻¹) ^ r := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-δ * x)
  have heq : (fun t : Fin r → ℝ ↦ Real.exp (-δ * archSlabNorm r t)) =
      fun t : Fin r → ℝ ↦ ∏ i : Fin r, φ (t i) := by
    ext t
    rw [archSlabNorm, Finset.mul_sum, Real.exp_sum]
  rw [heq, archOrthantMeasure, MeasureTheory.integral_fintype_prod_eq_pow, Fintype.card_fin,
    integral_exp_one_dim hδ]
private theorem continuous_archEmbed (r₀ r₁ : ℕ) : Continuous (archCartanEmbed r₀ r₁) := by
  refine continuous_pi fun j ↦ ?_
  dsimp only [archCartanEmbed]
  split_ifs with hj
  · exact continuous_apply (⟨j, hj⟩ : Fin r₀)
  · exact continuous_const
/-- Lebesgue integrability of the sigma-tempered Borel-times-Xi integrand on the real
positive Weyl chamber under sigma_1 + sigma_0 < 1 / 2. -/
theorem integrable_archSigmaXi {r₀ r₁ n d₁ d₀ : ℕ} {σ₁ σ₀ : ℝ}
    (hr : r₀ ≤ r₁) (hσ : σ₁ + σ₀ < 1 / 2) :
    Integrable (fun t : Fin r₀ → ℝ ↦
        archBorelMod r₀ n t *
          archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) *
          archSigmaXi r₀ n d₀ σ₀ t)
      (archChamberMeasure r₀) := by
  set ε : ℝ := (1 / 2 - σ₁ - σ₀) / 2
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  have hδ : 0 < 1 / 2 - σ₁ - σ₀ - ε := by
    dsimp only [ε]
    linarith
  have hdom : Integrable (fun t : Fin r₀ → ℝ ↦
      archPolyGain (d₁ + d₀) ε * Real.exp (-(1 / 2 - σ₁ - σ₀ - ε) * archSlabNorm r₀ t))
      (archChamberMeasure r₀) :=
    ((integrable_exp_archOrthant r₀ hδ).const_mul (archPolyGain (d₁ + d₀) ε)).restrict
  have hcont : Continuous (fun t : Fin r₀ → ℝ ↦
      archBorelMod r₀ n t *
        archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) *
        archSigmaXi r₀ n d₀ σ₀ t) := by
    have hce := continuous_archEmbed r₀ r₁
    unfold archBorelMod archSigmaXi archXiEnvelope archBorelExp archSlabNorm
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (ae_archChamber fun t ht ↦ ?_)
  have ht1 : 0 ≤ (1 : ℝ) + archSlabNorm r₀ t := by linarith [archSlabNorm_nonneg ht]
  have ht2 : 0 ≤ (1 : ℝ) + archSlabNorm r₁ (archCartanEmbed r₀ r₁ t) := by
    rw [archSlabNorm_embed hr t]
    exact ht1
  have hnn : 0 ≤ archBorelMod r₀ n t *
      archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) *
      archSigmaXi r₀ n d₀ σ₀ t := by
    unfold archBorelMod archSigmaXi archXiEnvelope
    positivity
  rw [Real.norm_of_nonneg hnn]
  exact archMod_mul_sigmaXi_exp_le hr n d₁ d₀ σ₁ σ₀ hε ht
/-- Explicit upper bound on the real positive Weyl chamber integral. -/
theorem integral_archSigmaXi_le {r₀ r₁ n d₁ d₀ : ℕ} {σ₁ σ₀ ε : ℝ}
    (hr : r₀ ≤ r₁) (hε0 : 0 < ε) (hε1 : ε < 1 / 2 - σ₁ - σ₀) :
    (∫ t : Fin r₀ → ℝ,
        archBorelMod r₀ n t *
          archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) *
          archSigmaXi r₀ n d₀ σ₀ t ∂(archChamberMeasure r₀)) ≤
      archPolyGain (d₁ + d₀) ε * ((1 / 2 - σ₁ - σ₀ - ε)⁻¹) ^ r₀ := by
  have hσ : σ₁ + σ₀ < 1 / 2 := by linarith
  have hδ : 0 < 1 / 2 - σ₁ - σ₀ - ε := by linarith
  have hdom := (integrable_exp_archOrthant r₀ hδ).const_mul (archPolyGain (d₁ + d₀) ε)
  have hdom_ch : Integrable (fun t : Fin r₀ → ℝ ↦
      archPolyGain (d₁ + d₀) ε * Real.exp (-(1 / 2 - σ₁ - σ₀ - ε) * archSlabNorm r₀ t))
      (archChamberMeasure r₀) := hdom.restrict
  have hle1 := integral_mono_ae (integrable_archSigmaXi hr hσ) hdom_ch
    (ae_archChamber fun t ht ↦ archMod_mul_sigmaXi_exp_le hr n d₁ d₀ σ₁ σ₀ hε0 ht)
  have hg : 0 ≤ archPolyGain (d₁ + d₀) ε := (archPolyGain_pos (d₁ + d₀) hε0).le
  have hmeas_le : archChamberMeasure r₀ ≤ archOrthantMeasure r₀ := Measure.restrict_le_self
  have hexp_le := integral_mono_measure hmeas_le
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) (integrable_exp_archOrthant r₀ hδ)
  rw [integral_exp_archOrthant r₀ hδ] at hexp_le
  rw [integral_const_mul] at hle1
  exact hle1.trans (mul_le_mul_of_nonneg_left hexp_le hg)

end ShellSummabilityAndSlabIntegrals

/-! ### 5. Local unitary period integrals, structures, and Harris-Ichino-Ikeda convergence -/

section LocalUnitaryPeriods

/-- Non-archimedean Cartan shell specification for a codimension-one local unitary pair. -/
structure PadicCartanShell (r₀ r₁ : ℕ) where
  /-- Ambient Hermitian dimension n = dim V_0 (with dim V_1 = n + 1). -/
  ambientDim : ℕ
  /-- Local residue field cardinality q_v. -/
  residueCard : ℕ
  /-- Restricted root multiplicity scale kappa. -/
  rootScale : ℝ
  /-- Upper envelope constant C_{vol} for Cartan double-coset volumes. -/
  volConst : ℝ
  /-- Normalized Haar volume vol(K_0 a K_0) on cocharacter shells. -/
  shellVol : (Fin r₀ → ℕ) → ℝ
  /-- Spherical height polynomial degree d_1 on U(V_1)(F_v). -/
  degBig : ℕ
  /-- Spherical height polynomial degree d_0 on U(V_0)(F_v). -/
  degSmall : ℕ
/-- Rank and residue-cardinality bounds on a non-archimedean Cartan shell. -/
def ValidPadicRanks {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁) : Prop :=
  1 ≤ r₀ ∧ r₀ ≤ r₁ ∧ 2 * r₀ ≤ S.ambientDim ∧ 2 ≤ S.residueCard
/-- Root-scale and Cartan double-coset volume bounds on a non-archimedean Cartan shell. -/
def ValidPadicVolume {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁) : Prop :=
  1 ≤ S.rootScale ∧ 0 < S.volConst ∧
    ∀ a : Fin r₀ → ℕ, IsPadicDominant r₀ a → 0 ≤ S.shellVol a ∧
      S.shellVol a ≤ S.volConst * padicBorelMod S.residueCard r₀ S.ambientDim S.rootScale a
/-- Combined structural validity predicate for a non-archimedean Cartan shell. -/
def ValidPadicShell {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁) : Prop :=
  ValidPadicRanks S ∧ ValidPadicVolume S
/-- Real archimedean Cartan slab specification for U(p_1, q_1) x U(p_0, q_0). -/
structure ArchimedeanSlab (r₀ r₁ : ℕ) where
  /-- Positive definite signature rank p_0 of V_0. -/
  posSigSmall : ℕ
  /-- Negative definite signature rank q_0 of V_0. -/
  negSigSmall : ℕ
  /-- Positive definite signature rank p_1 of V_1. -/
  posSigBig : ℕ
  /-- Negative definite signature rank q_1 of V_1. -/
  negSigBig : ℕ
  /-- Combined spherical height polynomial degree d_1 + d_0. -/
  degTotal : ℕ
  /-- Upper constant C_J for the hyperbolic Cartan radial Weyl Jacobian. -/
  jacobianBound : ℝ
  /-- Radial Cartan Weyl Jacobian density J_{V_0}(t) on Fin r_0 -> Real. -/
  weylJacobian : (Fin r₀ → ℝ) → ℝ
/-- Signature and split-rank compatibility for a real archimedean Cartan slab. -/
def ValidArchSignature {r₀ r₁ : ℕ} (A : ArchimedeanSlab r₀ r₁) : Prop :=
  r₀ = realSplitRank A.posSigSmall A.negSigSmall ∧
    r₁ = realSplitRank A.posSigBig A.negSigBig ∧
    A.posSigBig + A.negSigBig = A.posSigSmall + A.negSigSmall + 1 ∧ 1 ≤ r₀
/-- Continuity and exponential Borel-modulus dominance for the real Cartan Weyl Jacobian. -/
def ValidArchJacobian {r₀ r₁ : ℕ} (A : ArchimedeanSlab r₀ r₁) : Prop :=
  0 < A.jacobianBound ∧ Continuous A.weylJacobian ∧
    ∀ t : Fin r₀ → ℝ, IsArchDominant r₀ t → 0 ≤ A.weylJacobian t ∧
      A.weylJacobian t ≤ A.jacobianBound * archBorelMod r₀ (A.posSigSmall + A.negSigSmall) t
/-- Combined validity predicate for a real archimedean Cartan slab. -/
def ValidArchSlab {r₀ r₁ : ℕ} (A : ArchimedeanSlab r₀ r₁) : Prop :=
  r₀ ≤ r₁ ∧ ValidArchSignature A ∧ ValidArchJacobian A
/-- Complex matrix-coefficient shell pair with sigma-tempered decay parameters. -/
structure XiDecayEnvelope (r₀ r₁ : ℕ) where
  /-- Matrix-coefficient norm constant C_1 on U(V_1)(F_v). -/
  coeffBoundBig : ℝ
  /-- Matrix-coefficient norm constant C_0 on U(V_0)(F_v). -/
  coeffBoundSmall : ℝ
  /-- Untemperedness exponent sigma_1 on U(V_1)(F_v). -/
  sigmaBig : ℝ
  /-- Untemperedness exponent sigma_0 on U(V_0)(F_v). -/
  sigmaSmall : ℝ
  /-- Radial shell average Phi_1 on cocharacters of U(V_1)(F_v). -/
  shellCoeffBig : (Fin r₁ → ℕ) → ℂ
  /-- Radial shell average Phi_0 on cocharacters of U(V_0)(F_v). -/
  shellCoeffSmall : (Fin r₀ → ℕ) → ℂ
/-- Scoped zero instance on matrix-coefficient decay envelopes. -/
scoped instance instZeroXiEnvelope (r₀ r₁ : ℕ) : Zero (XiDecayEnvelope r₀ r₁) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩
@[scoped simp] theorem shellCoeffSmall_zero (r₀ r₁ : ℕ) :
    (0 : XiDecayEnvelope r₀ r₁).shellCoeffSmall = 0 := rfl
/-- Sub-half-sum threshold condition sigma_1 + sigma_0 < 1 / 2 with nonnegative norm bounds. -/
def IsSubhalfPair {r₀ r₁ : ℕ} (E : XiDecayEnvelope r₀ r₁) : Prop :=
  0 ≤ E.coeffBoundBig ∧ 0 ≤ E.coeffBoundSmall ∧ E.sigmaBig + E.sigmaSmall < 1 / 2
/-- Purely tempered specialization sigma_1 = 0 and sigma_0 = 0 with positive norm constants. -/
def IsTemperedZero {r₀ r₁ : ℕ} (E : XiDecayEnvelope r₀ r₁) : Prop :=
  E.sigmaBig = 0 ∧ E.sigmaSmall = 0 ∧ 0 < E.coeffBoundBig ∧ 0 < E.coeffBoundSmall
theorem isSubhalfPair_of_tempered {r₀ r₁ : ℕ} {E : XiDecayEnvelope r₀ r₁}
    (hE : IsTemperedZero E) : IsSubhalfPair E := by
  rcases hE with ⟨h1, h0, hc1, hc0⟩
  exact ⟨hc1.le, hc0.le, by linarith⟩
/-- Pointwise Harish-Chandra sigma-tempered shell dominance for a decay envelope. -/
def ValidXiEnvelope {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁)
    (E : XiDecayEnvelope r₀ r₁) : Prop :=
  IsSubhalfPair E ∧
    (∀ b : Fin r₁ → ℕ, IsPadicDominant r₁ b → ‖E.shellCoeffBig b‖ ≤
      E.coeffBoundBig *
        padicSigmaXi S.residueCard r₁ (S.ambientDim + 1) S.degBig S.rootScale E.sigmaBig b) ∧
    (∀ a : Fin r₀ → ℕ, IsPadicDominant r₀ a → ‖E.shellCoeffSmall a‖ ≤
      E.coeffBoundSmall *
        padicSigmaXi S.residueCard r₀ S.ambientDim S.degSmall S.rootScale E.sigmaSmall a)
/-- Non-archimedean Cartan shell period summand vol(K_0 a K_0) * Phi_1(iota(a)) * Phi_0(a). -/
def padicPeriodTerm {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁)
    (E : XiDecayEnvelope r₀ r₁) (a : Fin r₀ → ℕ) : ℂ :=
  (S.shellVol a : ℂ) * E.shellCoeffBig (padicCartanEmbed r₀ r₁ a) * E.shellCoeffSmall a
/-- Non-archimedean Cartan shell period sum over A_{V_0}^+. -/
def padicShellPeriod {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁)
    (E : XiDecayEnvelope r₀ r₁) : ℂ :=
  ∑' a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a}, padicPeriodTerm S E a.1
@[scoped simp] theorem padicPeriodTerm_zero_env {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁)
    (a : Fin r₀ → ℕ) : padicPeriodTerm S 0 a = 0 := by simp [padicPeriodTerm]
theorem norm_padicPeriodTerm_le {r₀ r₁ : ℕ} {S : PadicCartanShell r₀ r₁}
    {E : XiDecayEnvelope r₀ r₁} (hS : ValidPadicShell S) (hE : ValidXiEnvelope S E)
    {a : Fin r₀ → ℕ} (ha : IsPadicDominant r₀ a) :
    ‖padicPeriodTerm S E a‖ ≤
      S.volConst * E.coeffBoundBig * E.coeffBoundSmall *
        (padicBorelMod S.residueCard r₀ S.ambientDim S.rootScale a *
          padicSigmaXi S.residueCard r₁ (S.ambientDim + 1) S.degBig S.rootScale E.sigmaBig
            (padicCartanEmbed r₀ r₁ a) *
          padicSigmaXi S.residueCard r₀ S.ambientDim S.degSmall S.rootScale E.sigmaSmall a) := by
  obtain ⟨hv0, hvle⟩ := hS.2.2.2 a ha
  have hq := hS.1.2.2.2
  have h1 := hE.2.1 (padicCartanEmbed r₀ r₁ a) (isPadicDominant_embed ha)
  have h0 := hE.2.2 a ha
  unfold padicPeriodTerm
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg hv0, mul_assoc]
  have hxi1 := padicSigmaXi_nonneg hq r₁ (S.ambientDim + 1) S.degBig S.rootScale E.sigmaBig
    (padicCartanEmbed r₀ r₁ a)
  have hprod := mul_le_mul h1 h0 (norm_nonneg _) (mul_nonneg hE.1.1 hxi1)
  have hmod := (padicBorelMod_pos hq r₀ S.ambientDim S.rootScale a).le
  refine (mul_le_mul hvle hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg hS.2.2.1.le hmod)).trans_eq ?_
  ring
/-- Absolute Cartan shell summability (Harris Prop. 2.4 and Ichino-Ikeda Prop. 1.1). -/
theorem summable_norm_padicPeriod {r₀ r₁ : ℕ} {S : PadicCartanShell r₀ r₁}
    {E : XiDecayEnvelope r₀ r₁} (hS : ValidPadicShell S) (hE : ValidXiEnvelope S E) :
    Summable (fun a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} ↦
      ‖padicPeriodTerm S E a.1‖) := by
  have hbase := summable_padicSigmaXi_cone hS.1.2.2.2 hS.1.2.1 hS.2.1 hE.1.2.2
    (n := S.ambientDim) (d₁ := S.degBig) (d₀ := S.degSmall)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun a ↦ norm_padicPeriodTerm_le hS hE a.2)
    (hbase.mul_left (S.volConst * E.coeffBoundBig * E.coeffBoundSmall))
theorem summable_padicPeriodTerm {r₀ r₁ : ℕ} {S : PadicCartanShell r₀ r₁}
    {E : XiDecayEnvelope r₀ r₁} (hS : ValidPadicShell S) (hE : ValidXiEnvelope S E) :
    Summable (fun a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} ↦ padicPeriodTerm S E a.1) :=
  (summable_norm_padicPeriod hS hE).of_norm
/-- Explicit geometric-series norm bound on the non-archimedean Cartan shell period sum. -/
theorem norm_padicShellPeriod_le {r₀ r₁ : ℕ} {S : PadicCartanShell r₀ r₁}
    {E : XiDecayEnvelope r₀ r₁} (hS : ValidPadicShell S) (hE : ValidXiEnvelope S E)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2 - E.sigmaBig - E.sigmaSmall) :
    ‖padicShellPeriod S E‖ ≤
      S.volConst * E.coeffBoundBig * E.coeffBoundSmall *
        polyGainFactor S.residueCard (S.degBig + S.degSmall) ε *
        ((1 - (S.residueCard : ℝ) ^ (-(1 / 2 - E.sigmaBig - E.sigmaSmall - ε)))⁻¹) ^ r₀ := by
  have hns := summable_norm_padicPeriod hS hE
  have hbase := summable_padicSigmaXi_cone hS.1.2.2.2 hS.1.2.1 hS.2.1 hE.1.2.2
    (n := S.ambientDim) (d₁ := S.degBig) (d₀ := S.degSmall)
  have h1 := (norm_tsum_le_tsum_norm hns).trans
    (hns.tsum_le_tsum (fun a ↦ norm_padicPeriodTerm_le hS hE a.2) (hbase.mul_left _))
  rw [tsum_mul_left] at h1
  have h2 := tsum_padicSigmaXi_cone_le hS.1.2.2.2 hS.1.2.1 hS.2.1 hε0 hε1
    (n := S.ambientDim) (d₁ := S.degBig) (d₀ := S.degSmall)
  have hc : 0 ≤ S.volConst * E.coeffBoundBig * E.coeffBoundSmall :=
    mul_nonneg (mul_nonneg hS.2.2.1.le hE.1.1) hE.1.2.1
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hc)).trans_eq (by ring)
/-- Real archimedean Cartan positive Weyl chamber period integral. -/
def archSlabPeriod {r₀ r₁ : ℕ} (A : ArchimedeanSlab r₀ r₁)
    (ψ₁ : (Fin r₁ → ℝ) → ℂ) (ψ₀ : (Fin r₀ → ℝ) → ℂ) : ℂ :=
  ∫ t : Fin r₀ → ℝ,
    (A.weylJacobian t : ℂ) * ψ₁ (archCartanEmbed r₀ r₁ t) * ψ₀ t ∂(archChamberMeasure r₀)
/-- Absolute integrability and explicit norm bound for the real archimedean Cartan period. -/
theorem archSlabPeriod_converges {r₀ r₁ d₁ d₀ : ℕ}
    {A : ArchimedeanSlab r₀ r₁} (hA : ValidArchSlab A) (hd : d₁ + d₀ = A.degTotal)
    {ψ₁ : (Fin r₁ → ℝ) → ℂ} {ψ₀ : (Fin r₀ → ℝ) → ℂ} (hψ₁ : Continuous ψ₁) (hψ₀ : Continuous ψ₀)
    {C₁ C₀ σ₁ σ₀ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) (hε0 : 0 < ε) (hε1 : ε < 1 / 2 - σ₁ - σ₀)
    (hb₁ : ∀ s : Fin r₁ → ℝ, IsArchDominant r₁ s →
      ‖ψ₁ s‖ ≤ C₁ * archSigmaXi r₁ (A.posSigBig + A.negSigBig) d₁ σ₁ s)
    (hb₀ : ∀ t : Fin r₀ → ℝ, IsArchDominant r₀ t →
      ‖ψ₀ t‖ ≤ C₀ * archSigmaXi r₀ (A.posSigSmall + A.negSigSmall) d₀ σ₀ t) :
    Integrable (fun t : Fin r₀ → ℝ ↦
        (A.weylJacobian t : ℂ) * ψ₁ (archCartanEmbed r₀ r₁ t) * ψ₀ t)
      (archChamberMeasure r₀) ∧
      ‖archSlabPeriod A ψ₁ ψ₀‖ ≤ A.jacobianBound * C₁ * C₀ * archPolyGain A.degTotal ε *
        ((1 / 2 - σ₁ - σ₀ - ε)⁻¹) ^ r₀ := by
  have hσ : σ₁ + σ₀ < 1 / 2 := by linarith
  rcases hA with ⟨hr, ⟨_, _, hdim, _⟩, ⟨hJpos, hJcont, hJle⟩⟩
  set n : ℕ := A.posSigSmall + A.negSigSmall
  have hdom := (integrable_archSigmaXi (r₀ := r₀) (r₁ := r₁) (n := n)
    (d₁ := d₁) (d₀ := d₀) hr hσ).const_mul (A.jacobianBound * C₁ * C₀)
  have hcont : Continuous (fun t : Fin r₀ → ℝ ↦
      (A.weylJacobian t : ℂ) * ψ₁ (archCartanEmbed r₀ r₁ t) * ψ₀ t) :=
    ((Complex.continuous_ofReal.comp hJcont).mul (hψ₁.comp (continuous_archEmbed r₀ r₁))).mul hψ₀
  have hpw : ∀ t : Fin r₀ → ℝ, IsArchDominant r₀ t →
      ‖(A.weylJacobian t : ℂ) * ψ₁ (archCartanEmbed r₀ r₁ t) * ψ₀ t‖ ≤
        (A.jacobianBound * C₁ * C₀) * (archBorelMod r₀ n t *
          archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) *
          archSigmaXi r₀ n d₀ σ₀ t) := by
    intro t ht
    obtain ⟨hJ0, hJb⟩ := hJle t ht
    have h1 := hb₁ (archCartanEmbed r₀ r₁ t) (isArchDominant_embed ht)
    rw [hdim] at h1
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hJ0, mul_assoc]
    have hxi1_nn : 0 ≤ archSigmaXi r₁ (n + 1) d₁ σ₁ (archCartanEmbed r₀ r₁ t) := by
      have hs : 0 ≤ (1 : ℝ) + archSlabNorm r₁ (archCartanEmbed r₀ r₁ t) := by
        rw [archSlabNorm_embed hr t]
        linarith [archSlabNorm_nonneg ht]
      unfold archSigmaXi archXiEnvelope
      positivity
    have hp10 := mul_le_mul h1 (hb₀ t ht) (norm_nonneg _) (mul_nonneg hC₁ hxi1_nn)
    exact (mul_le_mul hJb hp10 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg hJpos.le (Real.exp_nonneg _))).trans_eq (by ring)
  have hint := hdom.mono' hcont.aestronglyMeasurable (ae_archChamber hpw)
  refine ⟨hint, ?_⟩
  have hn1 := (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hint.norm hdom (ae_archChamber hpw))
  rw [integral_const_mul] at hn1
  have hn2 := integral_archSigmaXi_le (r₀ := r₀) (r₁ := r₁) (n := n) (d₁ := d₁) (d₀ := d₀)
    hr hε0 hε1
  rw [hd] at hn2
  have hc : 0 ≤ A.jacobianBound * C₁ * C₀ := by positivity
  exact (hn1.trans (mul_le_mul_of_nonneg_left hn2 hc)).trans_eq (by ring)
/-- Matrix coefficient <v_2, rho(h) v_1>_C of a representation on a complex inner product space. -/
def matrixCoeff {H W : Type*} [Monoid H] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (ρ : H →* (W →L[ℂ] W)) (v₁ v₂ : W) (h : H) : ℂ := ⟪v₂, ρ h v₁⟫_ℂ
/-- Local unitary period integral int_H <v_2, rho_1(h) v_1>_C <w_2, rho_0(h) w_1>_C d mu(h). -/
def localPeriod {H W₁ W₀ : Type*} [Group H] [MeasurableSpace H]
    [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
    [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀]
    (μ : Measure H) (ρ₁ : H →* (W₁ →L[ℂ] W₁)) (ρ₀ : H →* (W₀ →L[ℂ] W₀))
    (v₁ v₂ : W₁) (w₁ w₂ : W₀) : ℂ :=
  ∫ h : H, matrixCoeff ρ₁ v₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h ∂μ
@[scoped simp] theorem matrixCoeff_one {H W : Type*} [Monoid H] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (ρ : H →* (W →L[ℂ] W)) (v₁ v₂ : W) :
    matrixCoeff ρ v₁ v₂ 1 = ⟪v₂, v₁⟫_ℂ := by simp [matrixCoeff]
theorem norm_matrixCoeff_le {H W : Type*} [Monoid H] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (ρ : H →* (W →L[ℂ] W)) (v₁ v₂ : W) (h : H) :
    ‖matrixCoeff ρ v₁ v₂ h‖ ≤ ‖v₂‖ * ‖ρ h v₁‖ := norm_inner_le_norm v₂ (ρ h v₁)

section GroupPeriodProperties

variable {H W₁ W₀ : Type*} [Group H] [MeasurableSpace H]
  [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
  [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀]
theorem localPeriod_sesquilinear (μ : Measure H) (ρ₁ : H →* (W₁ →L[ℂ] W₁))
    (ρ₀ : H →* (W₀ →L[ℂ] W₀)) (c₁ c₂ d₁ d₂ : ℂ) (v₁ v₂ : W₁) (w₁ w₂ : W₀) :
    localPeriod μ ρ₁ ρ₀ (c₁ • v₁) (c₂ • v₂) (d₁ • w₁) (d₂ • w₂) =
      (c₁ * starRingEnd ℂ c₂ * d₁ * starRingEnd ℂ d₂) * localPeriod μ ρ₁ ρ₀ v₁ v₂ w₁ w₂ := by
  unfold localPeriod matrixCoeff
  have heq : (fun h : H ↦ ⟪c₂ • v₂, ρ₁ h (c₁ • v₁)⟫_ℂ * ⟪d₂ • w₂, ρ₀ h (d₁ • w₁)⟫_ℂ) =
      fun h : H ↦ (c₁ * starRingEnd ℂ c₂ * d₁ * starRingEnd ℂ d₂) *
        (⟪v₂, ρ₁ h v₁⟫_ℂ * ⟪w₂, ρ₀ h w₁⟫_ℂ) := by
    ext h
    rw [map_smul, map_smul, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left]
    ring
  rw [heq, integral_const_mul]
theorem localPeriod_add_v1 (μ : Measure H) (ρ₁ : H →* (W₁ →L[ℂ] W₁))
    (ρ₀ : H →* (W₀ →L[ℂ] W₀)) (u₁ v₁ v₂ : W₁) (w₁ w₂ : W₀)
    (hu : Integrable (fun h : H ↦ matrixCoeff ρ₁ u₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h) μ)
    (hv : Integrable (fun h : H ↦ matrixCoeff ρ₁ v₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h) μ) :
    localPeriod μ ρ₁ ρ₀ (u₁ + v₁) v₂ w₁ w₂ =
      localPeriod μ ρ₁ ρ₀ u₁ v₂ w₁ w₂ + localPeriod μ ρ₁ ρ₀ v₁ v₂ w₁ w₂ := by
  unfold localPeriod
  have heq : (fun h : H ↦ matrixCoeff ρ₁ (u₁ + v₁) v₂ h * matrixCoeff ρ₀ w₁ w₂ h) =
      fun h ↦ matrixCoeff ρ₁ u₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h +
        matrixCoeff ρ₁ v₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h := by
    ext h
    simp only [matrixCoeff, map_add, inner_add_right, add_mul]
  rw [heq, integral_add hu hv]
theorem localPeriod_diag_right [MeasurableMul H] (μ : Measure H)
    [Measure.IsMulRightInvariant μ] (ρ₁ : H →* (W₁ →L[ℂ] W₁)) (ρ₀ : H →* (W₀ →L[ℂ] W₀))
    (g : H) (v₁ v₂ : W₁) (w₁ w₂ : W₀) :
    localPeriod μ ρ₁ ρ₀ (ρ₁ g v₁) v₂ (ρ₀ g w₁) w₂ = localPeriod μ ρ₁ ρ₀ v₁ v₂ w₁ w₂ := by
  unfold localPeriod matrixCoeff
  let F : H → ℂ := fun h ↦ ⟪v₂, ρ₁ h v₁⟫_ℂ * ⟪w₂, ρ₀ h w₁⟫_ℂ
  have heq : (fun h : H ↦ ⟪v₂, ρ₁ h (ρ₁ g v₁)⟫_ℂ * ⟪w₂, ρ₀ h (ρ₀ g w₁)⟫_ℂ) =
      fun h : H ↦ F (h * g) := by
    ext h
    dsimp only [F]
    rw [ρ₁.map_mul, ρ₀.map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  rw [heq]
  exact integral_mul_right_eq_self F g
theorem localPeriod_diag_left [MeasurableMul H] (μ : Measure H)
    [Measure.IsMulLeftInvariant μ] (ρ₁ : H →* (W₁ →L[ℂ] W₁)) (ρ₀ : H →* (W₀ →L[ℂ] W₀))
    (hu₁ : ∀ (k : H) (x y : W₁), ⟪ρ₁ k x, ρ₁ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hu₀ : ∀ (k : H) (x y : W₀), ⟪ρ₀ k x, ρ₀ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : H) (v₁ v₂ : W₁) (w₁ w₂ : W₀) :
    localPeriod μ ρ₁ ρ₀ v₁ (ρ₁ g v₂) w₁ (ρ₀ g w₂) = localPeriod μ ρ₁ ρ₀ v₁ v₂ w₁ w₂ := by
  unfold localPeriod matrixCoeff
  let F : H → ℂ := fun h ↦ ⟪v₂, ρ₁ h v₁⟫_ℂ * ⟪w₂, ρ₀ h w₁⟫_ℂ
  have heq : (fun h : H ↦ ⟪ρ₁ g v₂, ρ₁ h v₁⟫_ℂ * ⟪ρ₀ g w₂, ρ₀ h w₁⟫_ℂ) =
      fun h : H ↦ F (g⁻¹ * h) := by
    ext h
    have h1 : ρ₁ h v₁ = ρ₁ g (ρ₁ (g⁻¹ * h) v₁) := by
      rw [← mul_apply_eq_comp, ← ρ₁.map_mul, mul_inv_cancel_left]
    have h0 : ρ₀ h w₁ = ρ₀ g (ρ₀ (g⁻¹ * h) w₁) := by
      rw [← mul_apply_eq_comp, ← ρ₀.map_mul, mul_inv_cancel_left]
    dsimp only [F]
    rw [h1, h0, hu₁, hu₀]
  rw [heq]
  exact integral_mul_left_eq_self F g⁻¹
/-- Two-sided diagonal H x H invariance of the local unitary period on unimodular groups. -/
theorem localPeriod_diag_both [MeasurableMul H] (μ : Measure H)
    [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (ρ₁ : H →* (W₁ →L[ℂ] W₁)) (ρ₀ : H →* (W₀ →L[ℂ] W₀))
    (hu₁ : ∀ (k : H) (x y : W₁), ⟪ρ₁ k x, ρ₁ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hu₀ : ∀ (k : H) (x y : W₀), ⟪ρ₀ k x, ρ₀ k y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g₁ g₂ : H) (v₁ v₂ : W₁) (w₁ w₂ : W₀) :
    localPeriod μ ρ₁ ρ₀ (ρ₁ g₁ v₁) (ρ₁ g₂ v₂) (ρ₀ g₁ w₁) (ρ₀ g₂ w₂) =
      localPeriod μ ρ₁ ρ₀ v₁ v₂ w₁ w₂ := by
  rw [localPeriod_diag_right μ ρ₁ ρ₀ g₁ v₁ (ρ₁ g₂ v₂) w₁ (ρ₀ g₂ w₂),
    localPeriod_diag_left μ ρ₁ ρ₀ hu₁ hu₀ g₂ v₁ v₂ w₁ w₂]

end GroupPeriodProperties
/-- Weighted counting measure on the dominant Cartan cone induced by a p-adic Cartan shell. -/
def padicShellMeasure {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁) :
    Measure {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} :=
  Measure.count.withDensity fun a ↦ ENNReal.ofReal (S.shellVol a.1)
@[scoped simp] theorem padicShellMeasure_singleton {r₀ r₁ : ℕ} (S : PadicCartanShell r₀ r₁)
    (a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a}) :
    padicShellMeasure S {a} = ENNReal.ofReal (S.shellVol a.1) := by
  rw [padicShellMeasure, withDensity_apply _ (MeasurableSet.singleton a),
    lintegral_singleton, Measure.count_singleton, mul_one]
/-- Group-level non-archimedean Harris-Ichino-Ikeda absolute integrability and norm bound. -/
theorem localPeriod_padic_converges
    {H W₁ W₀ : Type*} [Group H] [MeasurableSpace H]
    [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁]
    [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀]
    {r₀ r₁ : ℕ} {S : PadicCartanShell r₀ r₁} (hS : ValidPadicShell S)
    (μ : Measure H) (α : H → {a : Fin r₀ → ℕ // IsPadicDominant r₀ a}) (hα : Measurable α)
    (hmap : μ.map α ≤ padicShellMeasure S)
    (ρ₁ : H →* (W₁ →L[ℂ] W₁)) (ρ₀ : H →* (W₀ →L[ℂ] W₀)) (v₁ v₂ : W₁) (w₁ w₂ : W₀)
    (hm : AEStronglyMeasurable (fun h : H ↦ matrixCoeff ρ₁ v₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h) μ)
    {C₁ C₀ σ₁ σ₀ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2 - σ₁ - σ₀)
    (hb₁ : ∀ h : H, ‖matrixCoeff ρ₁ v₁ v₂ h‖ ≤
      C₁ * padicSigmaXi S.residueCard r₁ (S.ambientDim + 1) S.degBig S.rootScale σ₁
        (padicCartanEmbed r₀ r₁ (α h).1))
    (hb₀ : ∀ h : H, ‖matrixCoeff ρ₀ w₁ w₂ h‖ ≤
      C₀ * padicSigmaXi S.residueCard r₀ S.ambientDim S.degSmall S.rootScale σ₀ (α h).1) :
    Integrable (fun h : H ↦ matrixCoeff ρ₁ v₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h) μ ∧
      ‖localPeriod μ ρ₁ ρ₀ v₁ v₂ w₁ w₂‖ ≤
        S.volConst * C₁ * C₀ * polyGainFactor S.residueCard (S.degBig + S.degSmall) ε *
          ((1 - (S.residueCard : ℝ) ^ (-(1 / 2 - σ₁ - σ₀ - ε)))⁻¹) ^ r₀ := by
  have hσ : σ₁ + σ₀ < 1 / 2 := by linarith
  have hq : 2 ≤ S.residueCard := hS.1.2.2.2
  let B : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} → ℝ := fun a ↦
    C₁ * C₀ * (padicSigmaXi S.residueCard r₁ (S.ambientDim + 1) S.degBig S.rootScale σ₁
      (padicCartanEmbed r₀ r₁ a.1) *
      padicSigmaXi S.residueCard r₀ S.ambientDim S.degSmall S.rootScale σ₀ a.1)
  let wNN : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} → NNReal :=
    fun a ↦ Real.toNNReal (S.shellVol a.1)
  have hw_eq : padicShellMeasure S = Measure.count.withDensity (fun a ↦ (wNN a : ℝ≥0∞)) := rfl
  have hBnn : ∀ a, 0 ≤ B a := fun a ↦ by
    have h1 := padicSigmaXi_nonneg hq r₁ (S.ambientDim + 1) S.degBig S.rootScale σ₁
      (padicCartanEmbed r₀ r₁ a.1)
    have h0 := padicSigmaXi_nonneg hq r₀ S.ambientDim S.degSmall S.rootScale σ₀ a.1
    positivity
  have hsum_base := summable_padicSigmaXi_cone hq hS.1.2.1 hS.2.1 hσ
    (n := S.ambientDim) (d₁ := S.degBig) (d₀ := S.degSmall)
  have hmaj : ∀ a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a},
      (wNN a : ℝ) * B a ≤ (S.volConst * C₁ * C₀) *
        (padicBorelMod S.residueCard r₀ S.ambientDim S.rootScale a.1 *
          padicSigmaXi S.residueCard r₁ (S.ambientDim + 1) S.degBig S.rootScale σ₁
            (padicCartanEmbed r₀ r₁ a.1) *
          padicSigmaXi S.residueCard r₀ S.ambientDim S.degSmall S.rootScale σ₀ a.1) := by
    intro a
    obtain ⟨hv0, hvle⟩ := hS.2.2.2 a.1 a.2
    rw [Real.coe_toNNReal _ hv0]
    refine (mul_le_mul_of_nonneg_right hvle (hBnn a)).trans_eq ?_
    dsimp only [B]
    ring
  have hsum_wB : Summable (fun a ↦ (wNN a : ℝ) * B a) :=
    Summable.of_nonneg_of_le (fun a ↦ mul_nonneg (NNReal.coe_nonneg _) (hBnn a)) hmaj
      (hsum_base.mul_left _)
  have hint_count : Integrable (fun a ↦ (wNN a : ℝ) • B a) Measure.count :=
    integrable_count_iff.mpr (hsum_wB.congr fun a ↦
      (Real.norm_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hBnn a))).symm)
  have hint_shell : Integrable B (padicShellMeasure S) := by
    rw [hw_eq, integrable_withDensity_iff_integrable_coe_smul (measurable_of_countable wNN)]
    exact hint_count
  have hint_comp : Integrable (fun h : H ↦ B (α h)) μ :=
    (hint_shell.mono_measure hmap).comp_measurable hα
  have hpw : ∀ h : H, ‖matrixCoeff ρ₁ v₁ v₂ h * matrixCoeff ρ₀ w₁ w₂ h‖ ≤ B (α h) := fun h ↦ by
    rw [norm_mul]
    have hxi1 := padicSigmaXi_nonneg hq r₁ (S.ambientDim + 1) S.degBig S.rootScale σ₁
      (padicCartanEmbed r₀ r₁ (α h).1)
    refine (mul_le_mul (hb₁ h) (hb₀ h) (norm_nonneg _) (mul_nonneg hC₁ hxi1)).trans_eq ?_
    dsimp only [B]
    ring
  have hint_prod := hint_comp.mono' hm (Eventually.of_forall hpw)
  refine ⟨hint_prod, ?_⟩
  have hn1 := (norm_integral_le_integral_norm _).trans (integral_mono hint_prod.norm hint_comp hpw)
  rw [← integral_map hα.aemeasurable (measurable_of_countable B).aestronglyMeasurable] at hn1
  have hn2 := hn1.trans (integral_mono_measure hmap (Eventually.of_forall hBnn) hint_shell)
  have hn3 : (∫ a, B a ∂(padicShellMeasure S)) = ∑' a, (wNN a : ℝ) * B a := by
    rw [hw_eq, integral_withDensity_eq_integral_smul (measurable_of_countable wNN)]
    simp only [NNReal.smul_def, ← smul_eq_mul]
    rw [integral_countable hint_count]
    congr 1 with a
    simp [measureReal_def]
  rw [hn3] at hn2
  have hn4 := hn2.trans (hsum_wB.tsum_le_tsum hmaj (hsum_base.mul_left _))
  rw [tsum_mul_left] at hn4
  have hn5 := tsum_padicSigmaXi_cone_le hq hS.1.2.1 hS.2.1 hε0 hε1
    (n := S.ambientDim) (d₁ := S.degBig) (d₀ := S.degSmall)
  have hc : 0 ≤ S.volConst * C₁ * C₀ := mul_nonneg (mul_nonneg hS.2.2.1.le hC₁) hC₀
  exact (hn4.trans (mul_le_mul_of_nonneg_left hn5 hc)).trans_eq (by ring)

end LocalUnitaryPeriods

/-! ### 6. Concrete non-degenerate ground producers and sharpness counterexamples -/

section ProducersAndCounterexamples

/-- First closed p-adic Cartan shell producer: U(5) / U(4) of split ranks (2, 2) at q_v = 3. -/
def padicShellU5U4 : PadicCartanShell 2 2 :=
  ⟨4, 3, 1, 2, fun a ↦ (1 + (a 0 : ℝ) / ((a 0 : ℝ) + 1)) * padicBorelMod 3 2 4 1 a, 2, 1⟩
/-- Second closed p-adic Cartan shell producer: U(6) / U(5) of split ranks (2, 3) at q_v = 5. -/
def padicShellU6U5 : PadicCartanShell 2 3 :=
  ⟨5, 5, 2, 3, fun a ↦ (2 + (a 1 : ℝ) / ((a 1 : ℝ) + 1)) * padicBorelMod 5 2 5 2 a, 3, 2⟩
private theorem shell_vol_valid {q m : ℕ} (hq : 2 ≤ q) {κ c c' x : ℝ} (hc : 1 ≤ c)
    (hc' : c + 1 = c') (hx : 0 ≤ x) (a : Fin 2 → ℕ) :
    0 ≤ (c + x / (x + 1)) * padicBorelMod q 2 m κ a ∧
      (c + x / (x + 1)) * padicBorelMod q 2 m κ a ≤
        c' * padicBorelMod q 2 m κ a := by
  have hmod := (padicBorelMod_pos hq 2 m κ a).le
  have hf1 : x / (x + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) hmod⟩
theorem valid_padicShellU5U4 :
    ValidPadicRanks padicShellU5U4 ∧ ValidPadicVolume padicShellU5U4 ∧
      ValidPadicShell padicShellU5U4 ∧ padicShellU5U4.shellVol 0 = 1 := by
  have hrk : ValidPadicRanks padicShellU5U4 := by
    dsimp only [ValidPadicRanks, padicShellU5U4]
    omega
  have hvol : ValidPadicVolume padicShellU5U4 := ⟨by norm_num [padicShellU5U4],
    by norm_num [padicShellU5U4], fun a _ ↦ shell_vol_valid (by omega : 2 ≤ 3) (le_refl 1)
      (by norm_num [padicShellU5U4]) (Nat.cast_nonneg _) a⟩
  exact ⟨hrk, hvol, ⟨hrk, hvol⟩, by simp [padicShellU5U4]⟩
theorem validPadicRanks_u5u4 : ValidPadicRanks padicShellU5U4 := valid_padicShellU5U4.1
theorem valid_padicShellU6U5 :
    ValidPadicShell padicShellU6U5 ∧
      padicShellU6U5.ambientDim + padicShellU6U5.residueCard = 10 ∧
      padicShellU6U5.rootScale + padicShellU6U5.volConst = 5 ∧
      padicShellU6U5.degBig + padicShellU6U5.degSmall = 5 := by
  have hrk : ValidPadicRanks padicShellU6U5 := by
    dsimp only [ValidPadicRanks, padicShellU6U5]
    omega
  refine ⟨⟨hrk, ⟨by norm_num [padicShellU6U5], by norm_num [padicShellU6U5], fun a _ ↦ ?_⟩⟩,
    rfl, by norm_num [padicShellU6U5], rfl⟩
  exact shell_vol_valid (by omega : 2 ≤ 5) (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num [padicShellU6U5]) (Nat.cast_nonneg _) a
/-- First closed real Cartan slab producer: U(4, 2) x U(3, 2) of split ranks (2, 2). -/
def archSlabU42U32 : ArchimedeanSlab 2 2 :=
  ⟨3, 2, 4, 2, 3, 2, fun t ↦ (1 - Real.exp (-archSlabNorm 2 t)) * archBorelMod 2 5 t⟩
/-- Second closed real Cartan slab producer: U(3, 3) x U(3, 2) of split ranks (2, 3). -/
def archSlabU33U32 : ArchimedeanSlab 2 3 :=
  ⟨3, 2, 3, 3, 5, 3, fun t ↦ (2 - Real.exp (-archSlabNorm 2 t)) * archBorelMod 2 5 t⟩
private theorem slab_jac_valid {c c' : ℝ} (hc : 1 ≤ c) (hc' : c + 1 = c')
    {t : Fin 2 → ℝ} (ht : IsArchDominant 2 t) :
    0 ≤ (c - Real.exp (-archSlabNorm 2 t)) * archBorelMod 2 5 t ∧
      (c - Real.exp (-archSlabNorm 2 t)) * archBorelMod 2 5 t ≤
        c' * archBorelMod 2 5 t := by
  have hexp_le : Real.exp (-archSlabNorm 2 t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (archSlabNorm_nonneg ht))
  have hexp_pos : 0 < Real.exp (-archSlabNorm 2 t) := Real.exp_pos _
  have hmod : 0 ≤ archBorelMod 2 5 t := Real.exp_nonneg _
  exact ⟨mul_nonneg (by linarith) hmod, mul_le_mul_of_nonneg_right (by linarith) hmod⟩
theorem valid_archSlabU42U32 :
    ValidArchSignature archSlabU42U32 ∧ ValidArchJacobian archSlabU42U32 ∧
      ValidArchSlab archSlabU42U32 ∧ archSlabU42U32.weylJacobian 0 = 0 := by
  have hsig : ValidArchSignature archSlabU42U32 := by
    dsimp only [ValidArchSignature, archSlabU42U32, realSplitRank]
    omega
  have hjac : ValidArchJacobian archSlabU42U32 := by
    refine ⟨by norm_num [archSlabU42U32], ?_, fun t ht ↦ ?_⟩
    · dsimp only [archSlabU42U32, archBorelMod, archBorelExp, archSlabNorm]
      fun_prop
    · exact slab_jac_valid (le_refl (1 : ℝ)) (by norm_num [archSlabU42U32]) ht
  exact ⟨hsig, hjac, ⟨le_rfl, hsig, hjac⟩, by simp [archSlabU42U32]⟩
theorem validArchSignature_u42u32 : ValidArchSignature archSlabU42U32 := valid_archSlabU42U32.1
theorem valid_archSlabU33U32 :
    ValidArchSlab archSlabU33U32 ∧
      archSlabU33U32.posSigSmall + archSlabU33U32.negSigSmall = 5 ∧
      archSlabU33U32.posSigBig + archSlabU33U32.negSigBig = 6 ∧
      archSlabU33U32.jacobianBound + (archSlabU33U32.degTotal : ℝ) = 8 := by
  refine ⟨⟨by omega, ?_, ?_⟩, rfl, rfl, by norm_num [archSlabU33U32]⟩
  · dsimp only [ValidArchSignature, archSlabU33U32, realSplitRank]
    omega
  · refine ⟨by norm_num [archSlabU33U32], ?_, fun t ht ↦ ?_⟩
    · dsimp only [archSlabU33U32, archBorelMod, archBorelExp, archSlabNorm]
      fun_prop
    · exact slab_jac_valid (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [archSlabU33U32]) ht
/-- First closed decay-envelope producer: purely tempered pair on padicShellU5U4. -/
def xiTemperedU5U4 : XiDecayEnvelope 2 2 :=
  ⟨2, 1, 0, 0, fun b ↦ (padicXiEnvelope 3 2 5 2 1 b : ℂ),
    fun a ↦ Complex.I * (padicXiEnvelope 3 2 4 1 1 a : ℂ)⟩
/-- Second closed decay-envelope producer: sigma-tempered pair with sigma_1 + sigma_0 = 11 / 30
on padicShellU6U5. -/
def xiSigmaU6U5 : XiDecayEnvelope 2 3 :=
  ⟨3, 2, 1 / 5, 1 / 6, fun b ↦ (2 : ℂ) * (padicSigmaXi 5 3 6 3 2 (1 / 5) b : ℂ),
    fun a ↦ (1 + Complex.I) * (padicSigmaXi 5 2 5 2 2 (1 / 6) a : ℂ)⟩
theorem xiTemperedU5U4_summable :
    IsTemperedZero xiTemperedU5U4 ∧ ValidXiEnvelope padicShellU5U4 xiTemperedU5U4 ∧
      xiTemperedU5U4.shellCoeffBig 0 = 1 ∧
      Summable (fun a : {a : Fin 2 → ℕ // IsPadicDominant 2 a} ↦
        padicPeriodTerm padicShellU5U4 xiTemperedU5U4 a.1) := by
  have htemp : IsTemperedZero xiTemperedU5U4 := by norm_num [IsTemperedZero, xiTemperedU5U4]
  have hval : ValidXiEnvelope padicShellU5U4 xiTemperedU5U4 := by
    refine ⟨isSubhalfPair_of_tempered htemp, fun b _ ↦ ?_, fun a _ ↦ ?_⟩
    · have hnn := padicSigmaXi_nonneg (by omega : 2 ≤ 3) 2 5 2 1 0 b
      rw [padicSigmaXi_zero_sigma] at hnn
      dsimp only [xiTemperedU5U4, padicShellU5U4]
      rw [padicSigmaXi_zero_sigma, Complex.norm_of_nonneg hnn]
      linarith
    · have hnn := padicSigmaXi_nonneg (by omega : 2 ≤ 3) 2 4 1 1 0 a
      rw [padicSigmaXi_zero_sigma] at hnn
      dsimp only [xiTemperedU5U4, padicShellU5U4]
      rw [padicSigmaXi_zero_sigma, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hnn]
      linarith
  exact ⟨htemp, hval, by simp [xiTemperedU5U4],
    summable_padicPeriodTerm valid_padicShellU5U4.2.2.1 hval⟩
theorem isTemperedZero_u5u4 : IsTemperedZero xiTemperedU5U4 := xiTemperedU5U4_summable.1
theorem xiSigmaU6U5_summable :
    IsSubhalfPair xiSigmaU6U5 ∧ ValidXiEnvelope padicShellU6U5 xiSigmaU6U5 ∧
      xiSigmaU6U5.coeffBoundBig + xiSigmaU6U5.coeffBoundSmall +
        xiSigmaU6U5.sigmaBig + xiSigmaU6U5.sigmaSmall = 161 / 30 ∧
      ‖xiSigmaU6U5.shellCoeffSmall 0‖ ≤ 2 := by
  have hsub : IsSubhalfPair xiSigmaU6U5 := by norm_num [IsSubhalfPair, xiSigmaU6U5]
  have h1I : ‖(1 : ℂ) + Complex.I‖ ≤ 2 :=
    (norm_add_le (1 : ℂ) Complex.I).trans_eq (by norm_num)
  have hval : ValidXiEnvelope padicShellU6U5 xiSigmaU6U5 := by
    refine ⟨hsub, fun b _ ↦ ?_, fun a _ ↦ ?_⟩
    · dsimp only [xiSigmaU6U5, padicShellU6U5]
      have hnn := padicSigmaXi_nonneg (by omega : 2 ≤ 5) 3 6 3 2 (1 / 5) b
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hnn]
      linarith
    · dsimp only [xiSigmaU6U5, padicShellU6U5]
      have hnn := padicSigmaXi_nonneg (by omega : 2 ≤ 5) 2 5 2 2 (1 / 6) a
      rw [norm_mul, Complex.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right h1I hnn
  refine ⟨hsub, hval, by norm_num [xiSigmaU6U5], ?_⟩
  simpa [xiSigmaU6U5, padicSigmaXi] using h1I
private theorem const_ray_injective {r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (fun k : ℕ ↦ (⟨fun _ : Fin r ↦ k, isPadicDominant_const r k⟩ :
      {a : Fin r → ℕ // IsPadicDominant r a})) := fun _ _ hk ↦
  congr_fun (congr_arg Subtype.val hk) ⟨0, hr⟩
theorem not_summable_const_one : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := fun hs ↦
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
/-- Sharpness Counterexample 1: At untempered parameters sigma_1 + sigma_0 >= 1 / 2 (with root
scale kappa = 1), the Cartan shell sum diverges for every q >= 2 and r_0 >= 1. -/
theorem not_summable_untempered {q r₀ r₁ : ℕ} (hq : 2 ≤ q) (hr₀ : 1 ≤ r₀)
    (hr : r₀ ≤ r₁) (n d₁ d₀ : ℕ) {σ₁ σ₀ : ℝ} (hσ : 1 / 2 ≤ σ₁ + σ₀) :
    ¬ Summable (fun a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} ↦
      padicBorelMod q r₀ n 1 a.1 *
        padicSigmaXi q r₁ (n + 1) d₁ 1 σ₁ (padicCartanEmbed r₀ r₁ a.1) *
        padicSigmaXi q r₀ n d₀ 1 σ₀ a.1) := by
  intro hsum
  apply not_summable_const_one
  refine Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) (fun k ↦ ?_)
    (hsum.comp_injective (const_ray_injective hr₀))
  dsimp only [Function.comp_def]
  set a : Fin r₀ → ℕ := fun _ ↦ k
  unfold padicSigmaXi padicXiEnvelope padicBorelMod
  rw [padicShellNorm_embed hr a, padic_mod_xi_algebra hq]
  have hN0 : 0 ≤ (padicShellNorm r₀ a : ℝ) := Nat.cast_nonneg _
  have hP1 : 1 ≤ ((1 : ℝ) + (padicShellNorm r₀ a : ℝ)) ^ (d₁ + d₀) := one_le_pow₀ (by linarith)
  have hsub := padicBorelExp_codimOne_sub hr n 1 a
  have hexp_ge : 0 ≤ padicBorelExp r₀ n 1 a -
      (1 / 2 : ℝ) * (padicBorelExp r₁ (n + 1) 1 (padicCartanEmbed r₀ r₁ a) +
        padicBorelExp r₀ n 1 a) + (σ₁ + σ₀) * (padicShellNorm r₀ a : ℝ) := by nlinarith
  have hqr := Real.one_le_rpow (q_pos_and_one_lt hq).2.le hexp_ge
  nlinarith
/-- Sharpness Counterexample 2: For trivial representations (matrix coefficients identically 1),
the Cartan shell volume sum diverges for q >= 2, r_0 >= 1, 2 r_0 <= n, and kappa >= 0. -/
theorem not_summable_trivial_rep {q r₀ n : ℕ} (hq : 2 ≤ q) (hr₀ : 1 ≤ r₀)
    (hn : 2 * r₀ ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    ¬ Summable (fun a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} ↦
      padicBorelMod q r₀ n κ a.1) := by
  intro hsum
  apply not_summable_const_one
  refine Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) (fun k ↦ ?_)
    (hsum.comp_injective (const_ray_injective hr₀))
  exact Real.one_le_rpow (q_pos_and_one_lt hq).2.le (padicBorelExp_nonneg hn hκ _)
theorem equalRank_mod_mul_xi_eq {q : ℕ} (hq : 2 ≤ q) (r₀ n d₁ d₀ : ℕ) (κ : ℝ)
    (a : Fin r₀ → ℕ) :
    padicBorelMod q r₀ n κ a * padicXiEnvelope q r₀ n d₁ κ a *
        padicXiEnvelope q r₀ n d₀ κ a =
      ((1 : ℝ) + (padicShellNorm r₀ a : ℝ)) ^ (d₁ + d₀) := by
  have heq := padic_mod_xi_algebra hq (padicShellNorm r₀ a)
    (padicBorelExp r₀ n κ a) (padicBorelExp r₀ n κ a) 0 0 d₁ d₀
  unfold padicXiEnvelope padicBorelMod
  simp only [zero_mul, Real.rpow_zero, mul_one, add_zero] at heq
  rw [heq]
  have hzero : padicBorelExp r₀ n κ a -
      (1 / 2 : ℝ) * (padicBorelExp r₀ n κ a + padicBorelExp r₀ n κ a) = 0 := by ring
  rw [hzero, Real.rpow_zero, mul_one]
/-- Sharpness Counterexample 3: For equal-rank codimension-zero pairs U(n) x U(n), even purely
tempered Harish-Chandra envelopes fail to be Cartan-shell summable in split rank r_0 >= 1. -/
theorem not_summable_equalRank {q r₀ : ℕ} (hq : 2 ≤ q) (hr₀ : 1 ≤ r₀)
    (n d₁ d₀ : ℕ) (κ : ℝ) :
    ¬ Summable (fun a : {a : Fin r₀ → ℕ // IsPadicDominant r₀ a} ↦
      padicBorelMod q r₀ n κ a.1 * padicXiEnvelope q r₀ n d₁ κ a.1 *
        padicXiEnvelope q r₀ n d₀ κ a.1) := by
  intro hsum
  apply not_summable_const_one
  refine Summable.of_nonneg_of_le (fun _ ↦ zero_le_one) (fun k ↦ ?_)
    (hsum.comp_injective (const_ray_injective hr₀))
  dsimp only [Function.comp_def]
  rw [equalRank_mod_mul_xi_eq hq r₀ n d₁ d₀ κ _]
  have hN0 : 0 ≤ (padicShellNorm r₀ (fun _ ↦ k) : ℝ) := Nat.cast_nonneg _
  exact one_le_pow₀ (by linarith)

end ProducersAndCounterexamples

end RepresentationTheory.ClassicalGroups.TemperedXiIntegrable
