module

public import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Basic
public import PaperLib.InformationTheory.RateDistortion.HeegardBerger.Typicality

import TauCeti.Probability.ProbabilityMassFunction.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Achievability of the Heegard–Berger Rate-Distortion Function

Direct coding theorem for discrete memoryless source coding when side information may be absent at
the decoder (Heegard–Berger problem), proved under standard Lean axioms via a four-layer
non-i.i.d. Chebyshev likelihood-ratio typicality covering and conditional random-binning argument
built on `PaperLib.InformationTheory.RateDistortion.HeegardBerger.Typicality`:

- `InformationTheory.isHBAchievableRate_of_isHBAdmissible`: every single-letter admissible Markov
  encoder `(κ, g₁, g₂)` on finite nonempty auxiliary alphabets achieves its natural-base rate
  `hbChannelRateNat pXY κ = I(X; W) + I(X; U | Y, W)`.
- `InformationTheory.hbOperationalRateDistortion_le_hbInfoRateDistortion`: whenever
  `hbFeasibleRates pXY d₁ d₂ D₁ D₂` is nonempty, the operational Heegard–Berger rate-distortion
  function is bounded above by the single-letter information rate-distortion function.

## Main declarations

- `InformationTheory.isHBAchievableRate_of_isHBAdmissible`
- `InformationTheory.hbOperationalRateDistortion_le_hbInfoRateDistortion`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section RandomCodebook

private lemma sum_mul_ite_eq_sum_indicator {α : Type*} [Fintype α] (f : α → ℝ)
    (P : α → Prop) [DecidablePred P] :
    (∑ a : α, f a * (if P a then (1 : ℝ) else 0)) = ∑ a : α, {a | P a}.indicator f a :=
  Finset.sum_congr rfl fun a _ ↦ by
    by_cases ha : P a
    · have hmem : a ∈ {a | P a} := ha
      rw [ite_eq_left ha, mul_one, Set.indicator_of_mem hmem]
    · have hnot : a ∉ {a | P a} := ha
      rw [ite_eq_right ha, mul_zero, Set.indicator_of_notMem hnot]

private lemma sum_pmf_mul_ite_not_eq_one_sub {α : Type*} [Fintype α] (μ : PMF α)
    (S : Set α) [DecidablePred (fun a ↦ a ∈ S)] :
    (∑ a : α, (μ a).toReal * (if a ∉ S then (1 : ℝ) else 0)) =
      1 - ∑ a : α, S.indicator (fun a ↦ (μ a).toReal) a := by
  have h1 : ∀ a : α, (μ a).toReal * (if a ∉ S then (1 : ℝ) else 0) +
      S.indicator (fun a ↦ (μ a).toReal) a = (μ a).toReal := fun a ↦ by
    by_cases ha : a ∈ S
    · simp [ha]
    · simp [ha]
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ h1 a,
    μ.sum_toReal_eq_one]

private lemma sum_uniform_eq_inv {B : ℕ} [Nonempty (Fin B)] (hB : 0 < B) :
    ∑ bcb : Fin B × Fin B,
      (PMF.uniformFintype (Fin B) bcb.1).toReal *
        (PMF.uniformFintype (Fin B) bcb.2).toReal *
          (if bcb.1 = bcb.2 then (1 : ℝ) else 0) = (B : ℝ)⁻¹ := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : Fin B,
      (∑ b : Fin B, (PMF.uniformFintype (Fin B) a).toReal *
        (PMF.uniformFintype (Fin B) b).toReal * (if a = b then (1 : ℝ) else 0)) =
        (B : ℝ)⁻¹ * (B : ℝ)⁻¹ := fun a ↦ by
    have hpt : ∀ b : Fin B,
        (PMF.uniformFintype (Fin B) a).toReal * (PMF.uniformFintype (Fin B) b).toReal *
          (if a = b then (1 : ℝ) else 0) =
          if b = a then (B : ℝ)⁻¹ * (B : ℝ)⁻¹ else 0 := fun b ↦ by
      by_cases hab : b = a
      · subst hab; simp [PMF.uniformFintype_apply]
      · simp [hab, Ne.symm hab]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hB.ne']

section Construction

private lemma distortion1_word_le {X W Xhat₁ : Type*} {n : ℕ} (hn : 0 < n) (d₁ : X → Xhat₁ → ℝ)
    (g₁ : W → Xhat₁) (B₁ : ℝ) (hB₁ : ∀ x w, |d₁ x (g₁ w)| ≤ B₁)
    (x : Fin n → X) (w : Fin n → W) :
    (n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (x t) (g₁ (w t)) ≤ B₁ := by
  have hsum : ∑ t : Fin n, d₁ (x t) (g₁ (w t)) ≤ (n : ℝ) * B₁ :=
    (Finset.sum_le_sum fun t _ ↦ (le_abs_self _).trans (hB₁ (x t) (w t))).trans_eq (by simp)
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hsum

private lemma abs_distortion2_word_le {X Y W U Xhat₂ : Type*} {n : ℕ} (hn : 0 < n)
    (d₂ : X → Xhat₂ → ℝ) (g₂ : W → U → Y → Xhat₂) (B₂ : ℝ)
    (hB₂ : ∀ x w u y, |d₂ x (g₂ w u y)| ≤ B₂)
    (x : Fin n → X) (w : Fin n → W) (u : Fin n → U) (y : Fin n → Y) :
    |(n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (w t) (u t) (y t))| ≤ B₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  refine (inv_mul_le_iff₀ hn_pos).mpr ?_
  calc |∑ t : Fin n, d₂ (x t) (g₂ (w t) (u t) (y t))|
      ≤ ∑ t : Fin n, |d₂ (x t) (g₂ (w t) (u t) (y t))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin n, B₂ := Finset.sum_le_sum fun t _ ↦ hB₂ (x t) (w t) (u t) (y t)
    _ = (n : ℝ) * B₂ := by simp

variable {X Y W U Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]

private noncomputable def firstW {n M₁ : ℕ} (hM₁ : 0 < M₁) (u₀ : U) (y₀ : Y)
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U))
    (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (x : Fin n → X) : Fin M₁ := by
  classical
  exact if h : ∃ i : Fin M₁, (x, Wcb i) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
    then Classical.choose h else ⟨0, hM₁⟩

private lemma firstW_spec {n M₁ : ℕ} (hM₁ : 0 < M₁) (u₀ : U) (y₀ : Y)
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U))
    (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (x : Fin n → X)
    (h : ∃ i : Fin M₁, (x, Wcb i) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ) :
    (x, Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x)) ∈
      hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ := by
  classical
  unfold firstW; rw [dite_eq_left h]; exact Classical.choose_spec h

private noncomputable def firstU {n M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    (κ : X → PMF (W × U)) (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U)
    (x : Fin n → X) : Fin M₂ := by
  classical
  let i := firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x
  exact if h : ∃ j : Fin M₂, (x, Wcb i, Ucb i j) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
    then Classical.choose h else ⟨0, hM₂⟩

private lemma firstU_spec {n M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    (κ : X → PMF (W × U)) (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) (x : Fin n → X)
    (h : ∃ j : Fin M₂,
      (x, Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
        Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j) ∈
          hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ) :
    (x, Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
      Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x)
        (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x)) ∈
          hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ := by
  classical
  unfold firstU; dsimp only; rw [dite_eq_left h]; exact Classical.choose_spec h

private noncomputable def decU {n M₁ M₂ B : ℕ} (hM₂ : 0 < M₂)
    (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) (bcb : Fin M₂ → Fin B)
    (i : Fin M₁) (b : Fin B) (y : Fin n → Y) : Fin M₂ := by
  classical
  exact if h : ∃ j : Fin M₂, bcb j = b ∧ (Wcb i, Ucb i j, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
    then Classical.choose h else ⟨0, hM₂⟩

private lemma decU_eq_of_unique {n M₁ M₂ B : ℕ} (hM₂ : 0 < M₂)
    (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (κ : X → PMF (W × U)) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) (bcb : Fin M₂ → Fin B)
    {i : Fin M₁} {j : Fin M₂} {y : Fin n → Y}
    (hb2 : (Wcb i, Ucb i j, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ)
    (huniq : ¬ ∃ j' : Fin M₂, j' ≠ j ∧ bcb j' = bcb j ∧
      (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ) :
    decU hM₂ u₀ y₀ pXY κ δ Wcb Ucb bcb i (bcb j) y = j := by
  classical
  have hex : ∃ j' : Fin M₂, bcb j' = bcb j ∧ (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ :=
    ⟨j, rfl, hb2⟩
  unfold decU; rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  by_contra hne
  exact huniq ⟨Classical.choose hex, hne, hspec.1, hspec.2⟩

private noncomputable def hbRandomBlockCode {n M₁ M₂ B : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    (κ : X → PMF (W × U)) (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U)
    (bcb : Fin M₂ → Fin B) : HBBlockCode X Y Xhat₁ Xhat₂ n (M₁ * B) where
  encoder x :=
    let i := firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x
    let j := firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x
    finProdFinEquiv (i, bcb j)
  decoder1 m t := g₁ (Wcb (finProdFinEquiv.symm m).1 t)
  decoder2 m y t :=
    let ib := finProdFinEquiv.symm m
    g₂ (Wcb ib.1 t) (Ucb ib.1 (decU hM₂ u₀ y₀ pXY κ δ Wcb Ucb bcb ib.1 ib.2 y) t) (y t)

private noncomputable def hbCodeTotalErr {n M₁ M₂ B : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (u₀ : U) (y₀ : Y) (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ)
    (κ : X → PMF (W × U)) (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) (δ : ℝ)
    (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U)
    (bcb : Fin M₂ → Fin B) : ℝ := by
  classical
  let goodW (x : Fin n → X) := ∃ i : Fin M₁, (x, Wcb i) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
  let goodU (x : Fin n → X) :=
    ∃ j : Fin M₂, (x, Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
      Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j) ∈
        hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
  let goodEnc (x : Fin n → X) := goodW x ∧ goodU x
  let e0 (x : Fin n → X) : ℝ :=
    if x ∉ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then 1 else 0
  let e1 (x : Fin n → X) : ℝ :=
    if x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧ ¬ goodW x then 1 else 0
  let e2 (x : Fin n → X) : ℝ :=
    if x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧ goodW x ∧ ¬ goodU x then 1 else 0
  let e3 (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    if goodEnc x ∧
      (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
        Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x)
          (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x), y) ∉
        hbSetB2 u₀ y₀ pXY κ n δ then 1 else 0
  let e4 (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    if goodEnc x ∧
      ∃ j' : Fin M₂, j' ≠ firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x ∧
        bcb j' = bcb (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x) ∧
        (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
          Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
          hbSetB2 u₀ y₀ pXY κ n δ then 1 else 0
  let px (x : Fin n → X) : ℝ := (PMF.pi (fun _ : Fin n ↦ hbPX pXY) x).toReal
  let pyx (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal
  exact (∑ x, px x * e0 x) + (∑ x, px x * e1 x) + (∑ x, px x * e2 x) +
    (∑ x, px x * ∑ y, pyx x y * e3 x y) + (∑ x, px x * ∑ y, pyx x y * e4 x y)

private lemma hbBlockDistortions_randomCode_le {n M₁ M₂ B : ℕ} (hn : 0 < n)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (u₀ : U) (w₀ : W) (y₀ : Y) (pXY : PMF (X × Y))
    (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U))
    (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) {δ : ℝ} (hδ : 0 < δ)
    (B₁ B₂ : ℝ) (hB₁ : ∀ x w, |d₁ x (g₁ w)| ≤ B₁) (hB₂ : ∀ x w u y, |d₂ x (g₂ w u y)| ≤ B₂)
    (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) (bcb : Fin M₂ → Fin B) :
    let Ed₁ := hbExpectedDistortion1 pXY κ d₁ g₁
    let Ed₂ := hbExpectedDistortion2 pXY κ d₂ g₂
    let K₁ := B₁ + |Ed₁| + 1
    let K₂ := 2 * B₂ + |Ed₂| + 1
    let err := hbCodeTotalErr hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb bcb
    let C := hbRandomBlockCode hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb bcb
    hbBlockDistortion1 pXY d₁ C ≤ Ed₁ + δ + K₁ * err ∧
      hbBlockDistortion2 pXY d₂ C ≤ Ed₂ + 2 * δ + K₂ * err := by
  classical
  intro Ed₁ Ed₂ K₁ K₂ err C
  let goodW (x : Fin n → X) := ∃ i : Fin M₁, (x, Wcb i) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
  let goodU (x : Fin n → X) :=
    ∃ j : Fin M₂, (x, Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
      Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j) ∈
        hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
  let goodEnc (x : Fin n → X) := goodW x ∧ goodU x
  let e0 (x : Fin n → X) : ℝ :=
    if x ∉ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then 1 else 0
  let e1 (x : Fin n → X) : ℝ :=
    if x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧ ¬ goodW x then 1 else 0
  let e2 (x : Fin n → X) : ℝ :=
    if x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧ goodW x ∧ ¬ goodU x then 1 else 0
  let e3 (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    if goodEnc x ∧
      (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
        Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x)
          (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x), y) ∉
        hbSetB2 u₀ y₀ pXY κ n δ then 1 else 0
  let e4 (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    if goodEnc x ∧
      ∃ j' : Fin M₂, j' ≠ firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x ∧
        bcb j' = bcb (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x) ∧
        (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
          Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
          hbSetB2 u₀ y₀ pXY κ n δ then 1 else 0
  let px (x : Fin n → X) : ℝ := (PMF.pi (fun _ : Fin n ↦ hbPX pXY) x).toReal
  let pyx (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal
  let err' := (∑ x, px x * e0 x) + (∑ x, px x * e1 x) + (∑ x, px x * e2 x) +
    (∑ x, px x * ∑ y, pyx x y * e3 x y) + (∑ x, px x * ∑ y, pyx x y * e4 x y)
  have herr_eq : err = err' := rfl
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ pXY.support_nonempty.some.1 w₀)
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ pXY.support_nonempty.some.1 w₀ u₀ y₀)
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have he_nn : ∀ x y, 0 ≤ e0 x ∧ 0 ≤ e1 x ∧ 0 ≤ e2 x ∧ 0 ≤ e3 x y ∧ 0 ≤ e4 x y := fun x y ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [e0, e1, e2, e3, e4] <;> split_ifs <;> norm_num
  have hfail_enc : ∀ x, ¬ goodEnc x → 1 ≤ e0 x + e1 x + e2 x := fun x hnot ↦ by
    dsimp only [e0, e1, e2]
    by_cases hgx : x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
    · by_cases hw : goodW x
      · have hu : ¬ goodU x := fun hu ↦ hnot ⟨hw, hu⟩
        rw [ite_eq_right (not_not.mpr hgx), ite_eq_right (by tauto),
          ite_eq_left ⟨hgx, hw, hu⟩]
        norm_num
      · rw [ite_eq_right (not_not.mpr hgx), ite_eq_left ⟨hgx, hw⟩,
          ite_eq_right (by tauto)]
        norm_num
    · rw [ite_eq_left hgx, ite_eq_right (by tauto), ite_eq_right (by tauto)]; norm_num
  have hd1_bound : hbBlockDistortion1 pXY d₁ C ≤ Ed₁ + δ + K₁ * err' := by
    rw [hbBlockDistortion1_def]
    have htow := sum_pi_pXY_eq_tower y₀ pXY n fun x _ ↦
      (n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (x t) (C.decoder1 (C.encoder x) t)
    dsimp only at htow
    have hcollapse : ∀ x : Fin n → X,
        (∑ _y : Fin n → Y, pyx x _y *
          ((n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (x t) (C.decoder1 (C.encoder x) t))) =
          (n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (x t) (C.decoder1 (C.encoder x) t) := fun x ↦ by
      rw [← Finset.sum_mul]; dsimp only [pyx]
      rw [(PMF.pi (fun t ↦ hbPYGivenX y₀ pXY (x t))).sum_toReal_eq_one, one_mul]
    dsimp only [pyx] at hcollapse
    rw [htow]; simp_rw [hcollapse]
    have hpt1 : ∀ x : Fin n → X,
        (n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (x t) (C.decoder1 (C.encoder x) t) ≤
          Ed₁ + δ + K₁ * (e0 x + e1 x + e2 x) := fun x ↦ by
      have hdec1 : ∀ t, C.decoder1 (C.encoder x) t =
          g₁ (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) t) := fun t ↦ by
        dsimp only [C, hbRandomBlockCode]; rw [Equiv.symm_apply_apply]
      simp_rw [hdec1]
      by_cases henc : goodEnc x
      · have hw1 := firstW_spec hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x henc.1
        have hle := hbSetA1_block_distortion1_le hn hw1
        have hsum_nn : 0 ≤ K₁ * (e0 x + e1 x + e2 x) :=
          mul_nonneg hK₁_nn (by linarith [(he_nn x (fun _ ↦ y₀)).1, (he_nn x (fun _ ↦ y₀)).2.1,
            (he_nn x (fun _ ↦ y₀)).2.2.1])
        linarith
      · have hle := distortion1_word_le hn d₁ g₁ B₁ hB₁ x
          (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x))
        have h1 : B₁ ≤ Ed₁ + δ + K₁ := by
          have : -Ed₁ ≤ |Ed₁| := neg_le_abs Ed₁
          dsimp only [K₁]; linarith
        have hmul : K₁ ≤ K₁ * (e0 x + e1 x + e2 x) :=
          le_mul_of_one_le_right hK₁_nn (hfail_enc x henc)
        linarith
    have hsum_le : (∑ x : Fin n → X, px x *
          ((n : ℝ)⁻¹ * ∑ t : Fin n, d₁ (x t) (C.decoder1 (C.encoder x) t))) ≤
        ∑ x : Fin n → X, px x * (Ed₁ + δ + K₁ * (e0 x + e1 x + e2 x)) :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt1 x) ENNReal.toReal_nonneg
    have hsplit : (∑ x : Fin n → X, px x * (Ed₁ + δ + K₁ * (e0 x + e1 x + e2 x))) =
        (Ed₁ + δ) + K₁ * ((∑ x, px x * e0 x) + (∑ x, px x * e1 x) + (∑ x, px x * e2 x)) := by
      have hterm : ∀ x : Fin n → X, px x * (Ed₁ + δ + K₁ * (e0 x + e1 x + e2 x)) =
          px x * (Ed₁ + δ) + K₁ * (px x * e0 x + px x * e1 x + px x * e2 x) := fun x ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [px]
      rw [(PMF.pi (fun _ : Fin n ↦ hbPX pXY)).sum_toReal_eq_one, one_mul]
      simp_rw [Finset.sum_add_distrib]
    have htail_nn : 0 ≤ (∑ x, px x * ∑ y, pyx x y * e3 x y) +
        (∑ x, px x * ∑ y, pyx x y * e4 x y) :=
      add_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (he_nn x y).2.2.2.1))
        (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (he_nn x y).2.2.2.2))
    have herr_le : (∑ x, px x * e0 x) + (∑ x, px x * e1 x) + (∑ x, px x * e2 x) ≤ err' := by
      dsimp only [err']; linarith
    exact hsum_le.trans (hsplit ▸ add_le_add_right (mul_le_mul_of_nonneg_left herr_le hK₁_nn) _)
  have hd2_bound : hbBlockDistortion2 pXY d₂ C ≤ Ed₂ + 2 * δ + K₂ * err' := by
    rw [hbBlockDistortion2_def]
    have htow := sum_pi_pXY_eq_tower y₀ pXY n fun x y ↦
      (n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t)
    dsimp only at htow; rw [htow]
    have hpt_x : ∀ x : Fin n → X,
        (∑ y : Fin n → Y, pyx x y *
          ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t))) ≤
          Ed₂ + 2 * δ + K₂ * ((e0 x + e1 x + e2 x) +
            (∑ y : Fin n → Y, pyx x y * e3 x y) + (∑ y : Fin n → Y, pyx x y * e4 x y)) := by
      intro x
      have hdec2 : ∀ y t, C.decoder2 (C.encoder x) y t =
          g₂ (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) t)
            (Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x)
              (decU hM₂ u₀ y₀ pXY κ δ Wcb Ucb bcb
                (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x)
                (bcb (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x)) y) t) (y t) := by
        intro y t; dsimp only [C, hbRandomBlockCode]; rw [Equiv.symm_apply_apply]
      by_cases henc : goodEnc x
      · let i := firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x
        let j := firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x
        have hxwu := firstU_spec hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x henc.2
        have hEd2 := hbSetA12_expected_block_distortion2_le hn hxwu
        have hpt_y : ∀ y : Fin n → Y,
            (n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t) ≤
              (n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (Wcb i t) (Ucb i j t) (y t)) +
                K₂ * (e3 x y + e4 x y) := fun y ↦ by
          by_cases hb2 : (Wcb i, Ucb i j, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
          · by_cases hcoll : ∃ j' : Fin M₂, j' ≠ j ∧ bcb j' = bcb j ∧
                (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
            · have heq4 : e4 x y = 1 := by
                dsimp only [e4]; dsimp only [i, j] at hcoll; rw [ite_eq_left ⟨henc, hcoll⟩]
              have h1 := (le_abs_self _).trans (abs_distortion2_word_le hn d₂ g₂ B₂ hB₂ x
                (Wcb i) (Ucb i (decU hM₂ u₀ y₀ pXY κ δ Wcb Ucb bcb i (bcb j) y)) y)
              have h2 := (neg_le_abs _).trans (abs_distortion2_word_le hn d₂ g₂ B₂ hB₂ x
                (Wcb i) (Ucb i j) y)
              have h3 : (n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t) ≤ B₂ := by
                dsimp only [i, j] at h1 ⊢; simp_rw [hdec2]; exact h1
              have hK2_ge : 2 * B₂ ≤ K₂ * (e3 x y + e4 x y) := by
                have h2B : 2 * B₂ ≤ K₂ := by dsimp only [K₂]; linarith [abs_nonneg Ed₂]
                exact h2B.trans (le_mul_of_one_le_right hK₂_nn (by linarith [(he_nn x y).2.2.2.1]))
              linarith
            · have huniq : decU hM₂ u₀ y₀ pXY κ δ Wcb Ucb bcb i (bcb j) y = j :=
                decU_eq_of_unique hM₂ u₀ y₀ pXY κ δ Wcb Ucb bcb hb2 hcoll
              have heq_w : ∀ t, C.decoder2 (C.encoder x) y t = g₂ (Wcb i t) (Ucb i j t) (y t) :=
                fun t ↦ by dsimp only [i, j] at huniq ⊢; rw [hdec2, huniq]
              simp_rw [heq_w]
              exact le_add_of_nonneg_right (mul_nonneg hK₂_nn
                (add_nonneg (he_nn x y).2.2.2.1 (he_nn x y).2.2.2.2))
          · have heq3 : e3 x y = 1 := by
              dsimp only [e3]; dsimp only [i, j] at hb2; rw [ite_eq_left ⟨henc, hb2⟩]
            have h1 := (le_abs_self _).trans (abs_distortion2_word_le hn d₂ g₂ B₂ hB₂ x
              (Wcb i) (Ucb i (decU hM₂ u₀ y₀ pXY κ δ Wcb Ucb bcb i (bcb j) y)) y)
            have h2 := (neg_le_abs _).trans (abs_distortion2_word_le hn d₂ g₂ B₂ hB₂ x
              (Wcb i) (Ucb i j) y)
            have h3 : (n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t) ≤ B₂ := by
              dsimp only [i, j] at h1 ⊢; simp_rw [hdec2]; exact h1
            have hK2_ge : 2 * B₂ ≤ K₂ * (e3 x y + e4 x y) := by
              have h2B : 2 * B₂ ≤ K₂ := by dsimp only [K₂]; linarith [abs_nonneg Ed₂]
              exact h2B.trans (le_mul_of_one_le_right hK₂_nn (by linarith [(he_nn x y).2.2.2.2]))
            linarith
        have hsum_y : (∑ y : Fin n → Y, pyx x y *
              ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t))) ≤
            ∑ y : Fin n → Y, pyx x y *
              (((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (Wcb i t) (Ucb i j t) (y t))) +
                K₂ * (e3 x y + e4 x y)) :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hpt_y y) ENNReal.toReal_nonneg
        have hsplit_y : (∑ y : Fin n → Y, pyx x y *
              (((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (Wcb i t) (Ucb i j t) (y t))) +
                K₂ * (e3 x y + e4 x y))) =
            (∑ y : Fin n → Y, pyx x y *
              ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (Wcb i t) (Ucb i j t) (y t)))) +
              K₂ * ((∑ y, pyx x y * e3 x y) + (∑ y, pyx x y * e4 x y)) := by
          have hterm : ∀ y : Fin n → Y, pyx x y *
              (((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (Wcb i t) (Ucb i j t) (y t))) +
                K₂ * (e3 x y + e4 x y)) =
              pyx x y * ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (Wcb i t) (Ucb i j t) (y t))) +
                K₂ * (pyx x y * e3 x y + pyx x y * e4 x y) := fun y ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp_rw [Finset.sum_add_distrib]
        have hpre_nn : 0 ≤ K₂ * (e0 x + e1 x + e2 x) := mul_nonneg hK₂_nn
          (by linarith [(he_nn x (fun _ ↦ y₀)).1, (he_nn x (fun _ ↦ y₀)).2.1,
            (he_nn x (fun _ ↦ y₀)).2.2.1])
        have hEd2' : ∑ y : Fin n → Y, pyx x y *
              ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (g₂ (Wcb i t) (Ucb i j t) (y t))) ≤
            Ed₂ + 2 * δ := by
          dsimp only [pyx, i, j]; exact hEd2
        linarith
      · have hpt_y : ∀ y : Fin n → Y,
            (n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t) ≤ B₂ := fun y ↦ by
          simp_rw [hdec2]
          exact (le_abs_self _).trans (abs_distortion2_word_le hn d₂ g₂ B₂ hB₂ x _ _ y)
        have hsum_y : (∑ y : Fin n → Y, pyx x y *
              ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t))) ≤ B₂ := by
          calc (∑ y : Fin n → Y, pyx x y *
                ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t)))
              ≤ ∑ y : Fin n → Y, pyx x y * B₂ := Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left (hpt_y y) ENNReal.toReal_nonneg
            _ = B₂ := by
                rw [← Finset.sum_mul]; dsimp only [pyx]
                rw [(PMF.pi (fun t ↦ hbPYGivenX y₀ pXY (x t))).sum_toReal_eq_one, one_mul]
        have h1 : B₂ ≤ Ed₂ + 2 * δ + K₂ := by
          have : -Ed₂ ≤ |Ed₂| := neg_le_abs Ed₂
          dsimp only [K₂]; linarith
        have hmul : K₂ ≤ K₂ * (e0 x + e1 x + e2 x) :=
          le_mul_of_one_le_right hK₂_nn (hfail_enc x henc)
        have htail_nn : 0 ≤ K₂ * ((∑ y, pyx x y * e3 x y) + (∑ y, pyx x y * e4 x y)) :=
          mul_nonneg hK₂_nn (add_nonneg
            (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (he_nn x y).2.2.2.1)
            (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (he_nn x y).2.2.2.2))
        linarith
    have hsum_x : (∑ x : Fin n → X, px x *
          (∑ y : Fin n → Y, pyx x y *
            ((n : ℝ)⁻¹ * ∑ t : Fin n, d₂ (x t) (C.decoder2 (C.encoder x) y t)))) ≤
        ∑ x : Fin n → X, px x * (Ed₂ + 2 * δ + K₂ * ((e0 x + e1 x + e2 x) +
          (∑ y : Fin n → Y, pyx x y * e3 x y) + (∑ y : Fin n → Y, pyx x y * e4 x y))) :=
      Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (hpt_x x) ENNReal.toReal_nonneg
    have hsplit_x : (∑ x : Fin n → X, px x * (Ed₂ + 2 * δ + K₂ * ((e0 x + e1 x + e2 x) +
          (∑ y : Fin n → Y, pyx x y * e3 x y) + (∑ y : Fin n → Y, pyx x y * e4 x y)))) =
        Ed₂ + 2 * δ + K₂ * err' := by
      have hterm : ∀ x : Fin n → X, px x * (Ed₂ + 2 * δ + K₂ * ((e0 x + e1 x + e2 x) +
            (∑ y : Fin n → Y, pyx x y * e3 x y) + (∑ y : Fin n → Y, pyx x y * e4 x y))) =
          px x * (Ed₂ + 2 * δ) + K₂ * (px x * e0 x + px x * e1 x + px x * e2 x +
            px x * ∑ y, pyx x y * e3 x y + px x * ∑ y, pyx x y * e4 x y) := fun x ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [err', px]
      rw [(PMF.pi (fun _ : Fin n ↦ hbPX pXY)).sum_toReal_eq_one, one_mul]
      simp_rw [Finset.sum_add_distrib]
    exact hsum_x.trans_eq hsplit_x
  rw [herr_eq]
  exact ⟨hd1_bound, hd2_bound⟩

end Construction

section ExpectationBounds

variable {X Y W U Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y] [Fintype W] [Fintype U]

private lemma exists_good_codebook {n M₁ M₂ B : ℕ} (hn : 0 < n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hB : 0 < B) (u₀ : U) (w₀ : W) (y₀ : Y) (pXY : PMF (X × Y))
    (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (κ : X → PMF (W × U))
    (g₁ : W → Xhat₁) (g₂ : W → U → Y → Xhat₂) {δ : ℝ} (hδ : 0 < δ)
    (C₀ C₁ C₂ C₃ : ℝ) (hC₃ : 0 ≤ C₃)
    (hGX : ∑ x : Fin n → X, (hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ)ᶜ.indicator
      (fun x ↦ (PMF.pi (fun _ : Fin n ↦ hbPX pXY) x).toReal) x ≤ C₀ / (n : ℝ))
    (hA1 : ∀ x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ,
      (1 - C₁ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ))) ≤
        ∑ w : Fin n → W, {w | (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
          (fun w ↦ (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal) w)
    (hA12 : ∀ x w, (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ →
      (1 - C₂ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ))) ≤
        ∑ u : Fin n → U, {u | (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
          (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (w t)) u).toReal) u)
    (hB2c : ∀ x w u, (x, w, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ →
      ∑ y : Fin n → Y, {y | (w, u, y) ∉ hbSetB2 u₀ y₀ pXY κ n δ}.indicator
        (fun y ↦ (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal) y ≤ C₃ / (n : ℝ))
    (hnC1 : 2 * C₁ ≤ (n : ℝ)) (hnC2 : 2 * C₂ ≤ (n : ℝ))
    (hM1_ge : Real.exp ((n : ℝ) * (hbI1 pXY κ + 2 * δ)) ≤ (M₁ : ℝ))
    (hM2_ge : Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ)) ≤ (M₂ : ℝ))
    (hM2_le : (M₂ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ)))
    (hB_ge : Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ)) ≤ (B : ℝ))
    (B₁ B₂ : ℝ) (hB₁ : ∀ x w, |d₁ x (g₁ w)| ≤ B₁) (hB₂ : ∀ x w u y, |d₂ x (g₂ w u y)| ≤ B₂) :
    ∃ C : HBBlockCode X Y Xhat₁ Xhat₂ n (M₁ * B),
      hbBlockDistortion1 pXY d₁ C ≤ hbExpectedDistortion1 pXY κ d₁ g₁ + δ +
        (B₁ + |hbExpectedDistortion1 pXY κ d₁ g₁| + 1) * ((C₀ + C₃ + 6 / δ) / (n : ℝ)) ∧
      hbBlockDistortion2 pXY d₂ C ≤ hbExpectedDistortion2 pXY κ d₂ g₂ + 2 * δ +
        (2 * B₂ + |hbExpectedDistortion2 pXY κ d₂ g₂| + 1) * ((C₀ + C₃ + 6 / δ) / (n : ℝ)) := by
  classical
  let _ : Nonempty W := ⟨w₀⟩
  let _ : Nonempty U := ⟨u₀⟩
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let νW : PMF (Fin M₁ → Fin n → W) :=
    PMF.pi (fun _ : Fin M₁ ↦ PMF.pi (fun _ : Fin n ↦ hbPW pXY κ))
  let νU : (Fin M₁ → Fin n → W) → PMF (Fin M₁ → Fin M₂ → Fin n → U) := fun Wcb ↦
    PMF.pi (fun i : Fin M₁ ↦ PMF.pi (fun _ : Fin M₂ ↦ PMF.pi (fun t : Fin n ↦
      hbPUGivenW u₀ pXY κ (Wcb i t))))
  let νBin : PMF (Fin M₂ → Fin B) := PMF.pi (fun _ : Fin M₂ ↦ PMF.uniformFintype (Fin B))
  let px (x : Fin n → X) : ℝ := (PMF.pi (fun _ : Fin n ↦ hbPX pXY) x).toReal
  let pyx (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    (PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t)) y).toReal
  let goodW (Wcb : Fin M₁ → Fin n → W) (x : Fin n → X) :=
    ∃ i : Fin M₁, (x, Wcb i) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
  let goodU (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) (x : Fin n → X) :=
    ∃ j : Fin M₂, (x, Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
      Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j) ∈
        hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
  let e0 (x : Fin n → X) : ℝ :=
    if x ∉ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then 1 else 0
  let e1 (Wcb : Fin M₁ → Fin n → W) (x : Fin n → X) : ℝ :=
    if x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧ ¬ goodW Wcb x then 1 else 0
  let e2 (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) (x : Fin n → X) : ℝ :=
    if x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧ goodW Wcb x ∧ ¬ goodU Wcb Ucb x then 1 else 0
  let e3 (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U)
      (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    if (goodW Wcb x ∧ goodU Wcb Ucb x) ∧
      (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
        Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x)
          (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x), y) ∉
        hbSetB2 u₀ y₀ pXY κ n δ then 1 else 0
  let e4 (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) (bcb : Fin M₂ → Fin B)
      (x : Fin n → X) (y : Fin n → Y) : ℝ :=
    if (goodW Wcb x ∧ goodU Wcb Ucb x) ∧
      ∃ j' : Fin M₂, j' ≠ firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x ∧
        bcb j' = bcb (firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x) ∧
        (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
          Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
          hbSetB2 u₀ y₀ pXY κ n δ then 1 else 0
  let err (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U)
      (bcb : Fin M₂ → Fin B) : ℝ :=
    (∑ x, px x * e0 x) + (∑ x, px x * e1 Wcb x) + (∑ x, px x * e2 Wcb Ucb x) +
      (∑ x, px x * ∑ y, pyx x y * e3 Wcb Ucb x y) +
      (∑ x, px x * ∑ y, pyx x y * e4 Wcb Ucb bcb x y)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnd_pos : (0 : ℝ) < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hbnd0 : (∑ x, px x * e0 x) ≤ C₀ / (n : ℝ) := by
    simpa only [e0, px, Set.mem_compl_iff] using
      (sum_mul_ite_eq_sum_indicator px (fun x ↦ x ∈ (hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ)ᶜ)
        ).symm ▸ hGX
  have hbnd1 : ∑ Wcb, (νW Wcb).toReal * ∑ x, px x * e1 Wcb x ≤ 2 / ((n : ℝ) * δ) := by
    have hswap : (∑ Wcb, (νW Wcb).toReal * ∑ x, px x * e1 Wcb x) =
        ∑ x, px x * ∑ Wcb, (νW Wcb).toReal * e1 Wcb x := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpt : ∀ x : Fin n → X, px x * ∑ Wcb, (νW Wcb).toReal * e1 Wcb x ≤
        px x * (2 / ((n : ℝ) * δ)) := fun x ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hgx : x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
      · have he1' : ∀ Wcb, e1 Wcb x =
            if ∀ i : Fin M₁, (x, Wcb i) ∉ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then 1 else 0 :=
          fun Wcb ↦ by dsimp only [e1, goodW]; push Not; simp [hgx]
        simp_rw [he1']
        dsimp only [νW]
        have hfac1 :
            (∑ Wcb : Fin M₁ → Fin n → W,
              (PMF.pi (fun _ : Fin M₁ ↦ PMF.pi (fun _ : Fin n ↦ hbPW pXY κ)) Wcb).toReal *
                if ∀ i : Fin M₁, (x, Wcb i) ∉ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
                then (1 : ℝ) else 0) =
              ∏ _m : Fin M₁, ∑ a : Fin n → W,
                (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) a).toReal *
                  if (x, a) ∉ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then (1 : ℝ) else 0 := by
          convert sum_pi_prod_indicator
            (fun _ : Fin M₁ ↦ PMF.pi (fun _ : Fin n ↦ hbPW pXY κ))
            (fun _ w ↦ (x, w) ∉ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ)
        rw [hfac1]
        have hsing := sum_pmf_mul_ite_not_eq_one_sub (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ))
          {w : Fin n → W | (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}
        have hsing_eq : (∑ a : Fin n → W, (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) a).toReal *
              if (x, a) ∉ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then 1 else 0) =
            1 - ∑ w : Fin n → W,
              {w | (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
                (fun w ↦ (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal) w := by
          simpa only [Set.mem_ofPred_eq] using hsing
        simp_rw [hsing_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        let q₁ := ∑ w : Fin n → W,
          {w | (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
            (fun w ↦ (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal) w
        have hq1_le : q₁ ≤ 1 := by
          calc q₁ ≤ ∑ w : Fin n → W, (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ) w).toReal :=
                Finset.sum_le_sum fun w _ ↦ by
                  by_cases h : w ∈ {w | (x, w) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}
                  · rw [Set.indicator_of_mem h]
                  · rw [Set.indicator_of_notMem h]; exact ENNReal.toReal_nonneg
            _ = 1 := (PMF.pi (fun _ : Fin n ↦ hbPW pXY κ)).sum_toReal_eq_one
        have hlow := hA1 x hgx
        have hpow : (1 - q₁) ^ M₁ ≤
            (1 - (1 - C₁ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ)))) ^ M₁ :=
          pow_le_pow_left₀ (by linarith) (by linarith) M₁
        have hlow_le_1 : (1 - C₁ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ))) ≤ 1 :=
          hlow.trans hq1_le
        have hexp := one_sub_pow_le_exp_neg hlow_le_1 M₁
        have hc1_ge : (1 : ℝ) / 2 ≤ 1 - C₁ / (n : ℝ) := by
          have : C₁ / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          linarith
        have hprod_ge : ((n : ℝ) * δ) / 2 ≤
            (M₁ : ℝ) * ((1 - C₁ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ)))) := by
          have hexp_nd : (n : ℝ) * δ ≤ Real.exp ((n : ℝ) * δ) := by
            linarith [Real.add_one_le_exp ((n : ℝ) * δ)]
          have hM_exp : Real.exp ((n : ℝ) * δ) ≤
              (M₁ : ℝ) * Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ))) := by
            have hmul := mul_le_mul_of_nonneg_right hM1_ge
              (Real.exp_pos (-((n : ℝ) * (hbI1 pXY κ + δ)))).le
            rwa [← Real.exp_add, show (n : ℝ) * (hbI1 pXY κ + 2 * δ) +
              -((n : ℝ) * (hbI1 pXY κ + δ)) = (n : ℝ) * δ by ring] at hmul
          have h1 : (1 / 2 : ℝ) * Real.exp ((n : ℝ) * δ) ≤
              (1 - C₁ / (n : ℝ)) * ((M₁ : ℝ) * Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ)))) :=
            mul_le_mul hc1_ge hM_exp (Real.exp_pos _).le (by linarith)
          linarith
        have hexp_mon : Real.exp (-((M₁ : ℝ) * ((1 - C₁ / (n : ℝ)) *
              Real.exp (-((n : ℝ) * (hbI1 pXY κ + δ)))))) ≤
            Real.exp (-(((n : ℝ) * δ) / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hinv : Real.exp (-(((n : ℝ) * δ) / 2)) ≤ 2 / ((n : ℝ) * δ) :=
          (exp_neg_le_inv (by positivity : (0 : ℝ) < ((n : ℝ) * δ) / 2)).trans_eq
            (by field_simp)
        linarith
      · have he1' : ∀ Wcb, e1 Wcb x = 0 := fun Wcb ↦ by dsimp only [e1]; simp [hgx]
        simp_rw [he1', mul_zero, Finset.sum_const_zero]
        positivity
    rw [hswap]
    calc ∑ x, px x * ∑ Wcb, (νW Wcb).toReal * e1 Wcb x
        ≤ ∑ x, px x * (2 / ((n : ℝ) * δ)) := Finset.sum_le_sum fun x _ ↦ hpt x
      _ = 2 / ((n : ℝ) * δ) := by
          rw [← Finset.sum_mul]; dsimp only [px]
          rw [(PMF.pi (fun _ : Fin n ↦ hbPX pXY)).sum_toReal_eq_one, one_mul]
  have hbnd2 : ∀ Wcb : Fin M₁ → Fin n → W,
      ∑ Ucb, (νU Wcb Ucb).toReal * ∑ x, px x * e2 Wcb Ucb x ≤ 2 / ((n : ℝ) * δ) := by
    intro Wcb
    have hswap : (∑ Ucb, (νU Wcb Ucb).toReal * ∑ x, px x * e2 Wcb Ucb x) =
        ∑ x, px x * ∑ Ucb, (νU Wcb Ucb).toReal * e2 Wcb Ucb x := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpt : ∀ x : Fin n → X, px x * ∑ Ucb, (νU Wcb Ucb).toReal * e2 Wcb Ucb x ≤
        px x * (2 / ((n : ℝ) * δ)) := fun x ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hcond : x ∈ hbSetGX u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ ∧ goodW Wcb x
      · let i := firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x
        have hxw : (x, Wcb i) ∈ hbSetA1 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ :=
          firstW_spec hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x hcond.2
        have he2' : ∀ Ucb, e2 Wcb Ucb x =
            if ∀ j : Fin M₂, (x, Wcb i, Ucb i j) ∉ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
              then 1 else 0 := fun Ucb ↦ by
          dsimp only [e2, goodU]; push Not; simp [hcond.1, hcond.2, i]
        simp_rw [he2']
        let μU : Fin M₁ → PMF (Fin M₂ → Fin n → U) := fun i' ↦
          PMF.pi (fun _ : Fin M₂ ↦ PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i' t)))
        dsimp only [νU]
        rw [sum_pi_eval_mul μU i
          (fun row ↦ if ∀ j : Fin M₂, (x, Wcb i, row j) ∉
            hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then (1 : ℝ) else 0)]
        dsimp only [μU]
        have hfac2 :
            (∑ row : Fin M₂ → Fin n → U,
              (PMF.pi (fun _ : Fin M₂ ↦ PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)))
                row).toReal *
                if ∀ j : Fin M₂, (x, Wcb i, row j) ∉ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
                then (1 : ℝ) else 0) =
              ∏ _m : Fin M₂, ∑ a : Fin n → U,
                (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)) a).toReal *
                  if (x, Wcb i, a) ∉ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ
                  then (1 : ℝ) else 0 := by
          convert sum_pi_prod_indicator
            (fun _ : Fin M₂ ↦ PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)))
            (fun _ u ↦ (x, Wcb i, u) ∉ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ)
        rw [hfac2]
        have hsing := sum_pmf_mul_ite_not_eq_one_sub
          (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)))
          {u : Fin n → U | (x, Wcb i, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}
        have hsing_eq : (∑ a : Fin n → U,
              (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)) a).toReal *
                if (x, Wcb i, a) ∉ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ then 1 else 0) =
            1 - ∑ u : Fin n → U,
              {u | (x, Wcb i, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
                (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)) u).toReal) u := by
          simpa only [Set.mem_ofPred_eq] using hsing
        simp_rw [hsing_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        let q₂ := ∑ u : Fin n → U,
          {u | (x, Wcb i, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}.indicator
            (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)) u).toReal) u
        have hq2_le : q₂ ≤ 1 := by
          calc q₂ ≤ ∑ u : Fin n → U,
                (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)) u).toReal :=
                Finset.sum_le_sum fun u _ ↦ by
                  by_cases h : u ∈ {u | (x, Wcb i, u) ∈ hbSetA12 u₀ y₀ pXY d₁ d₂ κ g₁ g₂ n δ}
                  · rw [Set.indicator_of_mem h]
                  · rw [Set.indicator_of_notMem h]; exact ENNReal.toReal_nonneg
            _ = 1 := (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t))).sum_toReal_eq_one
        have hlow := hA12 x (Wcb i) hxw
        have hpow : (1 - q₂) ^ M₂ ≤
            (1 - (1 - C₂ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ)))) ^ M₂ :=
          pow_le_pow_left₀ (by linarith) (by linarith) M₂
        have hlow_le_1 : (1 - C₂ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ))) ≤ 1 :=
          hlow.trans hq2_le
        have hexp := one_sub_pow_le_exp_neg hlow_le_1 M₂
        have hc2_ge : (1 : ℝ) / 2 ≤ 1 - C₂ / (n : ℝ) := by
          have : C₂ / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          linarith
        have hprod_ge : ((n : ℝ) * δ) / 2 ≤
            (M₂ : ℝ) * ((1 - C₂ / (n : ℝ)) * Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ)))) := by
          have hexp_nd : (n : ℝ) * δ ≤ Real.exp ((n : ℝ) * δ) := by
            linarith [Real.add_one_le_exp ((n : ℝ) * δ)]
          have hM_exp : Real.exp ((n : ℝ) * δ) ≤
              (M₂ : ℝ) * Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ))) := by
            have hmul := mul_le_mul_of_nonneg_right hM2_ge
              (Real.exp_pos (-((n : ℝ) * (hbI2 u₀ pXY κ + δ)))).le
            rwa [← Real.exp_add, show (n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ) +
              -((n : ℝ) * (hbI2 u₀ pXY κ + δ)) = (n : ℝ) * δ by ring] at hmul
          have h1 : (1 / 2 : ℝ) * Real.exp ((n : ℝ) * δ) ≤
              (1 - C₂ / (n : ℝ)) * ((M₂ : ℝ) * Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ)))) :=
            mul_le_mul hc2_ge hM_exp (Real.exp_pos _).le (by linarith)
          linarith
        have hexp_mon : Real.exp (-((M₂ : ℝ) * ((1 - C₂ / (n : ℝ)) *
              Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ + δ)))))) ≤
            Real.exp (-(((n : ℝ) * δ) / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hinv : Real.exp (-(((n : ℝ) * δ) / 2)) ≤ 2 / ((n : ℝ) * δ) :=
          (exp_neg_le_inv (by positivity : (0 : ℝ) < ((n : ℝ) * δ) / 2)).trans_eq
            (by field_simp)
        linarith
      · have he2' : ∀ Ucb, e2 Wcb Ucb x = 0 := fun Ucb ↦ by
          dsimp only [e2]; rw [ite_eq_right (by tauto)]
        simp_rw [he2', mul_zero, Finset.sum_const_zero]
        positivity
    rw [hswap]
    calc ∑ x, px x * ∑ Ucb, (νU Wcb Ucb).toReal * e2 Wcb Ucb x
        ≤ ∑ x, px x * (2 / ((n : ℝ) * δ)) := Finset.sum_le_sum fun x _ ↦ hpt x
      _ = 2 / ((n : ℝ) * δ) := by
          rw [← Finset.sum_mul]; dsimp only [px]
          rw [(PMF.pi (fun _ : Fin n ↦ hbPX pXY)).sum_toReal_eq_one, one_mul]
  have hbnd3 : ∀ Wcb Ucb, (∑ x, px x * ∑ y, pyx x y * e3 Wcb Ucb x y) ≤ C₃ / (n : ℝ) := by
    intro Wcb Ucb
    have hpt_x : ∀ x : Fin n → X, px x * ∑ y, pyx x y * e3 Wcb Ucb x y ≤ px x * (C₃ / (n : ℝ)) :=
      fun x ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases henc : goodW Wcb x ∧ goodU Wcb Ucb x
      · let i := firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x
        let j := firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x
        have hxwu := firstU_spec hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x henc.2
        have he3' : ∀ y, e3 Wcb Ucb x y =
            if (Wcb i, Ucb i j, y) ∉ hbSetB2 u₀ y₀ pXY κ n δ then 1 else 0 := fun y ↦ by
          dsimp only [e3]; simp [henc, i, j]
        simp_rw [he3']
        simpa only [pyx, Set.mem_ofPred_eq] using
          (sum_mul_ite_eq_sum_indicator (pyx x)
            (fun y ↦ (Wcb i, Ucb i j, y) ∉ hbSetB2 u₀ y₀ pXY κ n δ)).trans_le
            (hB2c x (Wcb i) (Ucb i j) hxwu)
      · have he3' : ∀ y, e3 Wcb Ucb x y = 0 := fun y ↦ by
          dsimp only [e3]; rw [ite_eq_right (by tauto)]
        simp_rw [he3', mul_zero, Finset.sum_const_zero]
        exact div_nonneg hC₃ hn_pos.le
    calc ∑ x, px x * ∑ y, pyx x y * e3 Wcb Ucb x y
        ≤ ∑ x, px x * (C₃ / (n : ℝ)) := Finset.sum_le_sum fun x _ ↦ hpt_x x
      _ = C₃ / (n : ℝ) := by
          rw [← Finset.sum_mul]; dsimp only [px]
          rw [(PMF.pi (fun _ : Fin n ↦ hbPX pXY)).sum_toReal_eq_one, one_mul]
  have hbnd4 : ∀ Wcb : Fin M₁ → Fin n → W,
      ∑ Ucb, (νU Wcb Ucb).toReal * ∑ bcb, (νBin bcb).toReal *
        (∑ x, px x * ∑ y, pyx x y * e4 Wcb Ucb bcb x y) ≤ 2 / ((n : ℝ) * δ) := by
    intro Wcb
    have hbin_pt : ∀ Ucb x y,
        ∑ bcb, (νBin bcb).toReal * e4 Wcb Ucb bcb x y ≤
          if goodW Wcb x then (B : ℝ)⁻¹ * ∑ j' : Fin M₂,
            (if (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
              Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
                hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) else 0 := by
      intro Ucb x y
      by_cases henc : goodW Wcb x ∧ goodU Wcb Ucb x
      · rw [ite_eq_left henc.1]
        let i := firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x
        let j := firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x
        have hpt_bcb : ∀ bcb : Fin M₂ → Fin B, e4 Wcb Ucb bcb x y ≤
            ∑ j' : Fin M₂, (if j' ≠ j ∧ (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
              then (if bcb j' = bcb j then (1 : ℝ) else 0) else 0) := fun bcb ↦ by
          dsimp only [e4]; rw [show i = firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x from rfl,
            show j = firstU hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb x from rfl] at *
          by_cases hcoll : ∃ j' : Fin M₂, j' ≠ j ∧ bcb j' = bcb j ∧
              (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
          · dsimp only [i, j] at hcoll
            rw [ite_eq_left ⟨henc, hcoll⟩]
            obtain ⟨j', hj'ne, hj'eq, hj'b2⟩ := hcoll
            have hj'1 : (1 : ℝ) = if j' ≠ j ∧ (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
                then (if bcb j' = bcb j then (1 : ℝ) else 0) else 0 := by
              rw [ite_eq_left ⟨hj'ne, hj'b2⟩, ite_eq_left hj'eq]
            dsimp only [i, j] at hj'1
            refine hj'1.trans_le (Finset.single_le_sum
              (f := fun k : Fin M₂ ↦
                if k ≠ j ∧ (Wcb i, Ucb i k, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
                then (if bcb k = bcb j then (1 : ℝ) else 0) else 0)
              ?_ (Finset.mem_univ j'))
            intro _ _; split_ifs <;> norm_num
          · dsimp only [i, j] at hcoll
            rw [ite_eq_right (fun h ↦ hcoll h.2)]
            exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
        have hsum_le : ∑ bcb, (νBin bcb).toReal * e4 Wcb Ucb bcb x y ≤
            ∑ bcb, (νBin bcb).toReal * ∑ j' : Fin M₂,
              (if j' ≠ j ∧ (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
                then (if bcb j' = bcb j then (1 : ℝ) else 0) else 0) :=
          Finset.sum_le_sum fun bcb _ ↦ mul_le_mul_of_nonneg_left (hpt_bcb bcb)
            ENNReal.toReal_nonneg
        have hswap_j' : (∑ bcb, (νBin bcb).toReal * ∑ j' : Fin M₂,
              (if j' ≠ j ∧ (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
                then (if bcb j' = bcb j then (1 : ℝ) else 0) else 0)) =
            ∑ j' : Fin M₂, ∑ bcb, (νBin bcb).toReal *
              (if j' ≠ j ∧ (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
                then (if bcb j' = bcb j then (1 : ℝ) else 0) else 0) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        refine hsum_le.trans (hswap_j' ▸ ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j' _ ↦ ?_
        by_cases hj' : j' ≠ j ∧ (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ
        · have hj'r : (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
              Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
              hbSetB2 u₀ y₀ pXY κ n δ := hj'.2
          simp_rw [ite_eq_left hj', ite_eq_left hj'r]
          rw [mul_one]
          dsimp only [νBin]
          rw [sum_pi_pair_mul (fun _ : Fin M₂ ↦ PMF.uniformFintype (Fin B)) hj'.1.symm
            (fun a b ↦ if a = b then (1 : ℝ) else 0)]
          have hinv := sum_uniform_eq_inv hB
          rw [Fintype.sum_prod_type] at hinv
          exact hinv.le
        · simp_rw [ite_eq_right hj', mul_zero, Finset.sum_const_zero]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)) (by split_ifs <;> norm_num)
      · have he4' : ∀ bcb, e4 Wcb Ucb bcb x y = 0 := fun bcb ↦ by
          dsimp only [e4]; rw [ite_eq_right (by tauto)]
        simp_rw [he4', mul_zero, Finset.sum_const_zero]
        by_cases hw : goodW Wcb x
        · rw [ite_eq_left hw]
          exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
            (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
        · rw [ite_eq_right hw]
    have hbin_swap : ∀ Ucb,
        (∑ bcb, (νBin bcb).toReal * ∑ x, px x * ∑ y, pyx x y * e4 Wcb Ucb bcb x y) =
          ∑ x, px x * ∑ y, pyx x y * ∑ bcb, (νBin bcb).toReal * e4 Wcb Ucb bcb x y := by
      intro Ucb
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun bcb _ ↦ by ring
    have hstep1 : ∀ Ucb,
        (∑ bcb, (νBin bcb).toReal * ∑ x, px x * ∑ y, pyx x y * e4 Wcb Ucb bcb x y) ≤
          ∑ x, px x * ∑ y, pyx x y *
            (if goodW Wcb x then (B : ℝ)⁻¹ * ∑ j' : Fin M₂,
              (if (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
                Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
                  hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) else 0) := fun Ucb ↦
      (hbin_swap Ucb) ▸ Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hbin_pt Ucb x y)
          ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hU_swap : (∑ Ucb, (νU Wcb Ucb).toReal * ∑ x, px x * ∑ y, pyx x y *
          (if goodW Wcb x then (B : ℝ)⁻¹ * ∑ j' : Fin M₂,
            (if (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
              Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
                hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) else 0)) =
        ∑ x, px x * ∑ y, pyx x y * ∑ Ucb, (νU Wcb Ucb).toReal *
          (if goodW Wcb x then (B : ℝ)⁻¹ * ∑ j' : Fin M₂,
            (if (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
              Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
                hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) else 0) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun Ucb _ ↦ by ring
    have hU_pt : ∀ x y, ∑ Ucb, (νU Wcb Ucb).toReal *
          (if goodW Wcb x then (B : ℝ)⁻¹ * ∑ j' : Fin M₂,
            (if (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
              Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
                hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) else 0) ≤
          2 / ((n : ℝ) * δ) := fun x y ↦ by
      by_cases hw : goodW Wcb x
      · simp only [hw, ↓reduceIte]
        let i := firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x
        have hpull : (∑ Ucb, (νU Wcb Ucb).toReal * ((B : ℝ)⁻¹ * ∑ j' : Fin M₂,
              if (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0)) =
            (B : ℝ)⁻¹ * ∑ j' : Fin M₂, ∑ Ucb, (νU Wcb Ucb).toReal *
              (if (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) := by
          simp_rw [mul_left_comm _ (B : ℝ)⁻¹]
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
        rw [hpull]
        let μU : Fin M₁ → PMF (Fin M₂ → Fin n → U) := fun i' ↦
          PMF.pi (fun _ : Fin M₂ ↦ PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i' t)))
        have hfa : ∀ j' : Fin M₂,
            ∑ Ucb, (νU Wcb Ucb).toReal *
              (if (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) ≤
              Real.exp (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ))) := fun j' ↦ by
          dsimp only [νU]
          rw [sum_pi_eval_mul μU i (fun row ↦
                if (Wcb i, row j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0)]
          dsimp only [μU]
          rw [sum_pi_eval_mul (fun _ : Fin M₂ ↦ PMF.pi (fun t : Fin n ↦
                hbPUGivenW u₀ pXY κ (Wcb i t))) j'
              (fun u ↦ if (Wcb i, u, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0)]
          simpa only [Set.mem_ofPred_eq] using
            (sum_mul_ite_eq_sum_indicator
              (fun u ↦ (PMF.pi (fun t : Fin n ↦ hbPUGivenW u₀ pXY κ (Wcb i t)) u).toReal)
              (fun u ↦ (Wcb i, u, y) ∈ hbSetB2 u₀ y₀ pXY κ n δ)).trans_le
              (hbSetB2_false_alarm_le u₀ y₀ pXY κ n δ (Wcb i) y)
        have hsum_j' : ∑ j' : Fin M₂, ∑ Ucb, (νU Wcb Ucb).toReal *
              (if (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) ≤
            (M₂ : ℝ) * Real.exp (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ))) :=
          (Finset.sum_le_sum fun j' _ ↦ hfa j').trans_eq (by simp)
        have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
        have hBinv : (B : ℝ)⁻¹ ≤
            Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ))) := by
          rw [Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _) hB_ge
        calc (B : ℝ)⁻¹ * ∑ j' : Fin M₂, ∑ Ucb, (νU Wcb Ucb).toReal *
              (if (Wcb i, Ucb i j', y) ∈ hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0)
            ≤ (B : ℝ)⁻¹ * ((M₂ : ℝ) * Real.exp (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ)))) :=
              mul_le_mul_of_nonneg_left hsum_j' (inv_nonneg.mpr hB_pos.le)
          _ ≤ Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ))) *
                ((2 * Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ))) *
                  Real.exp (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ)))) := by
              refine mul_le_mul hBinv ?_ (mul_nonneg (Nat.cast_nonneg M₂) (Real.exp_pos _).le)
                (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_right hM2_le (Real.exp_pos _).le
          _ = 2 * (Real.exp (-((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ))) *
                (Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ)) *
                  Real.exp (-((n : ℝ) * (hbI3 u₀ y₀ pXY κ - 3 * δ))))) := by ring
          _ = 2 * Real.exp (-((n : ℝ) * δ)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
          _ ≤ 2 * (((n : ℝ) * δ)⁻¹) :=
            mul_le_mul_of_nonneg_left (exp_neg_le_inv hnd_pos) (by norm_num)
          _ = 2 / ((n : ℝ) * δ) := by ring
      · simp only [hw, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        positivity
    calc ∑ Ucb, (νU Wcb Ucb).toReal * ∑ bcb, (νBin bcb).toReal *
          (∑ x, px x * ∑ y, pyx x y * e4 Wcb Ucb bcb x y)
        ≤ ∑ Ucb, (νU Wcb Ucb).toReal * ∑ x, px x * ∑ y, pyx x y *
            (if goodW Wcb x then (B : ℝ)⁻¹ * ∑ j' : Fin M₂,
              (if (Wcb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x),
                Ucb (firstW hM₁ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb x) j', y) ∈
                  hbSetB2 u₀ y₀ pXY κ n δ then (1 : ℝ) else 0) else 0) :=
          Finset.sum_le_sum fun Ucb _ ↦ mul_le_mul_of_nonneg_left (hstep1 Ucb) ENNReal.toReal_nonneg
      _ ≤ ∑ x, px x * ∑ y, pyx x y * (2 / ((n : ℝ) * δ)) := by
          rw [hU_swap]
          exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hU_pt x y)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = 2 / ((n : ℝ) * δ) := by
          have hy1 : ∀ x : Fin n → X, ∑ y, pyx x y * (2 / ((n : ℝ) * δ)) = 2 / ((n : ℝ) * δ) :=
            fun x ↦ by
              rw [← Finset.sum_mul]; dsimp only [pyx]
              rw [(PMF.pi (fun t : Fin n ↦ hbPYGivenX y₀ pXY (x t))).sum_toReal_eq_one, one_mul]
          simp_rw [hy1, ← Finset.sum_mul]; dsimp only [px]
          rw [(PMF.pi (fun _ : Fin n ↦ hbPX pXY)).sum_toReal_eq_one, one_mul]
  let F₂ (Wcb : Fin M₁ → Fin n → W) (Ucb : Fin M₁ → Fin M₂ → Fin n → U) : ℝ :=
    ∑ bcb, (νBin bcb).toReal * err Wcb Ucb bcb
  let F₁ (Wcb : Fin M₁ → Fin n → W) : ℝ :=
    ∑ Ucb, (νU Wcb Ucb).toReal * F₂ Wcb Ucb
  have hF2_split : ∀ Wcb Ucb, F₂ Wcb Ucb =
      (∑ x, px x * e0 x) + (∑ x, px x * e1 Wcb x) + (∑ x, px x * e2 Wcb Ucb x) +
        (∑ x, px x * ∑ y, pyx x y * e3 Wcb Ucb x y) +
        ∑ bcb, (νBin bcb).toReal * (∑ x, px x * ∑ y, pyx x y * e4 Wcb Ucb bcb x y) := by
    intro Wcb Ucb
    dsimp only [F₂, err]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, νBin.sum_toReal_eq_one, one_mul]
  have hF1_split : ∀ Wcb, F₁ Wcb =
      (∑ x, px x * e0 x) + (∑ x, px x * e1 Wcb x) +
        (∑ Ucb, (νU Wcb Ucb).toReal * ∑ x, px x * e2 Wcb Ucb x) +
        (∑ Ucb, (νU Wcb Ucb).toReal * (∑ x, px x * ∑ y, pyx x y * e3 Wcb Ucb x y)) +
        ∑ Ucb, (νU Wcb Ucb).toReal *
          ∑ bcb, (νBin bcb).toReal * (∑ x, px x * ∑ y, pyx x y * e4 Wcb Ucb bcb x y) := by
    intro Wcb
    dsimp only [F₁]
    simp_rw [hF2_split, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      (νU Wcb).sum_toReal_eq_one, one_mul]
  have hF1_le : ∀ Wcb, F₁ Wcb ≤
      C₀ / (n : ℝ) + (∑ x, px x * e1 Wcb x) + 2 / ((n : ℝ) * δ) + C₃ / (n : ℝ) +
        2 / ((n : ℝ) * δ) := fun Wcb ↦ by
    rw [hF1_split Wcb]
    have h3 : ∑ Ucb, (νU Wcb Ucb).toReal * (∑ x, px x * ∑ y, pyx x y * e3 Wcb Ucb x y) ≤
        C₃ / (n : ℝ) :=
      calc ∑ Ucb, (νU Wcb Ucb).toReal * (∑ x, px x * ∑ y, pyx x y * e3 Wcb Ucb x y)
          ≤ ∑ Ucb, (νU Wcb Ucb).toReal * (C₃ / (n : ℝ)) :=
            Finset.sum_le_sum fun Ucb _ ↦ mul_le_mul_of_nonneg_left (hbnd3 Wcb Ucb)
              ENNReal.toReal_nonneg
        _ = C₃ / (n : ℝ) := by rw [← Finset.sum_mul, (νU Wcb).sum_toReal_eq_one, one_mul]
    linarith [hbnd0, hbnd2 Wcb, h3, hbnd4 Wcb]
  have htot_exp : ∑ Wcb, (νW Wcb).toReal * F₁ Wcb ≤ (C₀ + C₃ + 6 / δ) / (n : ℝ) := by
    have hsum1 : ∑ Wcb, (νW Wcb).toReal * F₁ Wcb ≤
        ∑ Wcb, (νW Wcb).toReal * (C₀ / (n : ℝ) + (∑ x, px x * e1 Wcb x) + 2 / ((n : ℝ) * δ) +
          C₃ / (n : ℝ) + 2 / ((n : ℝ) * δ)) :=
      Finset.sum_le_sum fun Wcb _ ↦ mul_le_mul_of_nonneg_left (hF1_le Wcb) ENNReal.toReal_nonneg
    have hsum2 : (∑ Wcb, (νW Wcb).toReal * (C₀ / (n : ℝ) + (∑ x, px x * e1 Wcb x) +
          2 / ((n : ℝ) * δ) + C₃ / (n : ℝ) + 2 / ((n : ℝ) * δ))) =
        C₀ / (n : ℝ) + (∑ Wcb, (νW Wcb).toReal * ∑ x, px x * e1 Wcb x) + 2 / ((n : ℝ) * δ) +
          C₃ / (n : ℝ) + 2 / ((n : ℝ) * δ) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, νW.sum_toReal_eq_one, one_mul]
    have halg : C₀ / (n : ℝ) + 2 / ((n : ℝ) * δ) + 2 / ((n : ℝ) * δ) + C₃ / (n : ℝ) +
          2 / ((n : ℝ) * δ) = (C₀ + C₃ + 6 / δ) / (n : ℝ) := by
      field_simp; ring
    linarith [hsum1, hsum2, hbnd1, halg]
  obtain ⟨Wcb, hWcb⟩ := exists_le_of_pmf_expectation_le νW htot_exp
  obtain ⟨Ucb, hUcb⟩ := exists_le_of_pmf_expectation_le (νU Wcb) hWcb
  obtain ⟨bcb, hbcb⟩ := exists_le_of_pmf_expectation_le νBin hUcb
  have hdist := hbBlockDistortions_randomCode_le hn hM₁ hM₂ u₀ w₀ y₀ pXY d₁ d₂ κ g₁ g₂ hδ
    B₁ B₂ hB₁ hB₂ Wcb Ucb bcb
  dsimp only at hdist
  have hbcb' : hbCodeTotalErr hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb bcb ≤
      (C₀ + C₃ + 6 / δ) / (n : ℝ) := hbcb
  have hEd1 : 0 ≤ B₁ + |hbExpectedDistortion1 pXY κ d₁ g₁| + 1 := by
    have hB1_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ pXY.support_nonempty.some.1 w₀)
    positivity
  have hEd2 : 0 ≤ 2 * B₂ + |hbExpectedDistortion2 pXY κ d₂ g₂| + 1 := by
    have hB2_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ pXY.support_nonempty.some.1 w₀ u₀ y₀)
    positivity
  refine ⟨hbRandomBlockCode hM₁ hM₂ u₀ y₀ pXY d₁ d₂ κ g₁ g₂ δ Wcb Ucb bcb, ?_, ?_⟩
  · exact hdist.1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbcb' hEd1) _)
  · exact hdist.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbcb' hEd2) _)

end ExpectationBounds

end RandomCodebook

/-! ### Main single-letter achievability and operational-vs-information inequality -/

section MainAchievability

/-- **Heegard–Berger achievability theorem**: every single-letter admissible Markov encoder
`(κ, g₁, g₂)` on finite nonempty auxiliary alphabets `(W, U)` achieves its natural-base rate
`hbChannelRateNat pXY κ = I(X; W) + I(X; U | Y, W)` at distortion thresholds `(D₁, D₂)`. -/
theorem isHBAchievableRate_of_isHBAdmissible
    {X Y W U Xhat₁ Xhat₂ : Type*}
    [Fintype X] [Fintype Y] [Fintype W] [Nonempty W] [Fintype U] [Nonempty U]
    {pXY : PMF (X × Y)} {d₁ : X → Xhat₁ → ℝ} {d₂ : X → Xhat₂ → ℝ} {D₁ D₂ : ℝ}
    {κ : X → PMF (W × U)} {g₁ : W → Xhat₁} {g₂ : W → U → Y → Xhat₂}
    (hadm : IsHBAdmissible pXY d₁ d₂ D₁ D₂ κ g₁ g₂) :
    IsHBAchievableRate pXY d₁ d₂ D₁ D₂ (hbChannelRateNat pXY κ) := by
  rw [isHBAchievableRate_def]
  intro ε hε
  obtain ⟨u₀⟩ := ‹Nonempty U›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let y₀ : Y := pXY.support_nonempty.some.2
  obtain ⟨hI1_nn, hI2_nn, hI23_nn⟩ := hbI_nonneg u₀ y₀ pXY κ
  have hrate_eq := hbChannelRateNat_eq_hbI u₀ y₀ pXY κ
  let δ : ℝ := ε / 10
  have hδ : 0 < δ := by positivity
  obtain ⟨C₀, _hC₀, hGX⟩ := exists_hbSetGX_compl_prob_le u₀ y₀ pXY d₁ d₂ κ g₁ g₂ hδ
  obtain ⟨C₁, hC₁, hA1⟩ := exists_hbSetA1_covering_prob_ge u₀ y₀ pXY d₁ d₂ κ g₁ g₂ hδ
  obtain ⟨C₂, hC₂, hA12⟩ := exists_hbSetA12_covering_prob_ge u₀ y₀ pXY d₁ d₂ κ g₁ g₂ hδ
  obtain ⟨C₃, hC₃, hB2c⟩ := exists_hbSetB2_compl_prob_le u₀ y₀ pXY d₁ d₂ κ g₁ g₂ hδ
  let B₁ : ℝ := ∑ x : X, ∑ w : W, |d₁ x (g₁ w)|
  let B₂ : ℝ := ∑ x : X, ∑ w : W, ∑ u : U, ∑ y : Y, |d₂ x (g₂ w u y)|
  have hB₁ : ∀ x w, |d₁ x (g₁ w)| ≤ B₁ := fun x w ↦ by
    calc |d₁ x (g₁ w)|
        ≤ ∑ w' : W, |d₁ x (g₁ w')| :=
          Finset.single_le_sum (f := fun w' : W ↦ |d₁ x (g₁ w')|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
      _ ≤ ∑ x' : X, ∑ w' : W, |d₁ x' (g₁ w')| :=
          Finset.single_le_sum (f := fun x' : X ↦ ∑ w' : W, |d₁ x' (g₁ w')|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ x)
  have hB₂ : ∀ x w u y, |d₂ x (g₂ w u y)| ≤ B₂ := fun x w u y ↦ by
    calc |d₂ x (g₂ w u y)|
        ≤ ∑ y' : Y, |d₂ x (g₂ w u y')| :=
          Finset.single_le_sum (f := fun y' : Y ↦ |d₂ x (g₂ w u y')|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y)
      _ ≤ ∑ u' : U, ∑ y' : Y, |d₂ x (g₂ w u' y')| :=
          Finset.single_le_sum (f := fun u' : U ↦ ∑ y' : Y, |d₂ x (g₂ w u' y')|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ u)
      _ ≤ ∑ w' : W, ∑ u' : U, ∑ y' : Y, |d₂ x (g₂ w' u' y')| :=
          Finset.single_le_sum (f := fun w' : W ↦ ∑ u' : U, ∑ y' : Y, |d₂ x (g₂ w' u' y')|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w)
      _ ≤ ∑ x' : X, ∑ w' : W, ∑ u' : U, ∑ y' : Y, |d₂ x' (g₂ w' u' y')| :=
          Finset.single_le_sum
            (f := fun x' : X ↦ ∑ w' : W, ∑ u' : U, ∑ y' : Y, |d₂ x' (g₂ w' u' y')|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ x)
  let K₁ : ℝ := B₁ + |hbExpectedDistortion1 pXY κ d₁ g₁| + 1
  let K₂ : ℝ := 2 * B₂ + |hbExpectedDistortion2 pXY κ d₂ g₂| + 1
  let K : ℝ := C₀ + C₃ + 6 / δ
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let T : ℝ := max 1 (max (2 * C₁) (max (2 * C₂)
    (max (Real.log 4 / δ) (max (K₁ * K / δ) (K₂ * K / δ)))))
  obtain ⟨n, hn_gt⟩ := exists_nat_gt T
  have hn_pos : (0 : ℝ) < n := (lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hn_gt)
  have hn : 0 < n := Nat.cast_pos.mp hn_pos
  have hnC1 : 2 * C₁ ≤ (n : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn_gt.le
  have hnC2 : 2 * C₂ ≤ (n : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hn_gt.le
  have hn_log : Real.log 4 / δ ≤ (n : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hn_gt.le
  have hn_d1 : K₁ * K / δ ≤ (n : ℝ) :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans
      hn_gt.le
  have hn_d2 : K₂ * K / δ ≤ (n : ℝ) :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans
      hn_gt.le
  let M₁ : ℕ := ⌈Real.exp ((n : ℝ) * (hbI1 pXY κ + 2 * δ))⌉₊
  let M₂ : ℕ := ⌈Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ))⌉₊
  let B : ℕ := ⌈Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ))⌉₊
  have hM1_exp_ge1 : 1 ≤ Real.exp ((n : ℝ) * (hbI1 pXY κ + 2 * δ)) :=
    Real.one_le_exp (mul_nonneg hn_pos.le (by linarith))
  have hM2_exp_ge1 : 1 ≤ Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ)) :=
    Real.one_le_exp (mul_nonneg hn_pos.le (by linarith))
  have hB_exp_ge1 : 1 ≤ Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ)) :=
    Real.one_le_exp (mul_nonneg hn_pos.le (by linarith))
  have hM1_ge : Real.exp ((n : ℝ) * (hbI1 pXY κ + 2 * δ)) ≤ (M₁ : ℝ) := Nat.le_ceil _
  have hM2_ge : Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ)) ≤ (M₂ : ℝ) := Nat.le_ceil _
  have hB_ge : Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ)) ≤ (B : ℝ) :=
    Nat.le_ceil _
  have hM₁ : 0 < M₁ := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) hM1_ge)
  have hM₂ : 0 < M₂ := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) hM2_ge)
  have hB : 0 < B := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) hB_ge)
  have hM1_le : (M₁ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * (hbI1 pXY κ + 2 * δ)) :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (by linarith)
  have hM2_le : (M₂ : ℝ) ≤ 2 * Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ + 2 * δ)) :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (by linarith)
  have hB_le : (B : ℝ) ≤ 2 * Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ)) :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (by linarith)
  obtain ⟨C, hCd1, hCd2⟩ := exists_good_codebook hn hM₁ hM₂ hB u₀ w₀ y₀ pXY d₁ d₂ κ g₁ g₂ hδ
    C₀ C₁ C₂ C₃ hC₃ (hGX hn) (fun x hx ↦ hA1 hn x hx) (fun x w hxw ↦ hA12 hn x w hxw)
    (fun x w u hxwu ↦ hB2c hn x w u hxwu) hnC1 hnC2 hM1_ge hM2_ge hM2_le hB_ge B₁ B₂ hB₁ hB₂
  refine ⟨n, M₁ * B, hn, mul_pos hM₁ hB, C, ?_, ?_, ?_⟩
  · have hM_pos : (0 : ℝ) < (M₁ * B : ℕ) := by exact_mod_cast mul_pos hM₁ hB
    have hM_le : ((M₁ * B : ℕ) : ℝ) ≤
        4 * Real.exp ((n : ℝ) * (hbI1 pXY κ + hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 8 * δ)) := by
      push_cast
      calc (M₁ : ℝ) * (B : ℝ)
          ≤ (2 * Real.exp ((n : ℝ) * (hbI1 pXY κ + 2 * δ))) *
              (2 * Real.exp ((n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ))) :=
            mul_le_mul hM1_le hB_le (Nat.cast_nonneg B) (by positivity)
        _ = 4 * Real.exp ((n : ℝ) * (hbI1 pXY κ + hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 8 * δ)) := by
            rw [mul_mul_mul_comm, ← Real.exp_add, show (n : ℝ) * (hbI1 pXY κ + 2 * δ) +
              (n : ℝ) * (hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 6 * δ) =
              (n : ℝ) * (hbI1 pXY κ + hbI2 u₀ pXY κ - hbI3 u₀ y₀ pXY κ + 8 * δ) by ring]
            norm_num
    have hlog_le : Real.log ((M₁ * B : ℕ) : ℝ) ≤
        Real.log 4 + (n : ℝ) * (hbChannelRateNat pXY κ + 8 * δ) := by
      have h1 := (Real.log_le_log hM_pos hM_le).trans_eq
        (Real.log_mul (by norm_num) (Real.exp_pos _).ne')
      rw [Real.log_exp, ← hrate_eq] at h1
      exact h1
    have hdiv_log : Real.log 4 / (n : ℝ) ≤ δ := by
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      exact (div_le_iff₀ hn_pos).mpr (by
        have h := (div_le_iff₀ hδ).mp hn_log
        linarith)
    have hrate_div : Real.log ((M₁ * B : ℕ) : ℝ) / (n : ℝ) ≤
        hbChannelRateNat pXY κ + 8 * δ + Real.log 4 / (n : ℝ) := by
      calc Real.log ((M₁ * B : ℕ) : ℝ) / (n : ℝ)
          ≤ (Real.log 4 + (n : ℝ) * (hbChannelRateNat pXY κ + 8 * δ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hn_pos.le
        _ = hbChannelRateNat pXY κ + 8 * δ + Real.log 4 / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
    dsimp only [δ] at hrate_div hdiv_log ⊢; linarith
  · have hadm1 := (isHBAdmissible_iff.mp hadm).1
    have htail1 : K₁ * (K / (n : ℝ)) ≤ δ := by
      have h := (div_le_iff₀ hδ).mp hn_d1
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      linarith
    dsimp only [K₁, K, δ] at htail1 hCd1 ⊢; linarith
  · have hadm2 := (isHBAdmissible_iff.mp hadm).2
    have htail2 : K₂ * (K / (n : ℝ)) ≤ δ := by
      have h := (div_le_iff₀ hδ).mp hn_d2
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      linarith
    dsimp only [K₂, K, δ] at htail2 hCd2 ⊢; linarith

/-- **Operational-to-informational upper bound**: whenever `hbFeasibleRates pXY d₁ d₂ D₁ D₂` is
nonempty, `hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ ≤ hbInfoRateDistortion pXY d₁ d₂ D₁ D₂`. -/
theorem hbOperationalRateDistortion_le_hbInfoRateDistortion
    {X Y Xhat₁ Xhat₂ : Type*} [Fintype X] [Fintype Y]
    (pXY : PMF (X × Y)) (d₁ : X → Xhat₁ → ℝ) (d₂ : X → Xhat₂ → ℝ) (D₁ D₂ : ℝ)
    (hne : (hbFeasibleRates pXY d₁ d₂ D₁ D₂).Nonempty) :
    hbOperationalRateDistortion pXY d₁ d₂ D₁ D₂ ≤
      hbInfoRateDistortion pXY d₁ d₂ D₁ D₂ := by
  rw [hbInfoRateDistortion_def]
  refine le_csInf hne ?_
  rintro r hr
  rw [mem_hbFeasibleRates_iff] at hr
  rcases hr with ⟨kW, kU, κ, g₁, g₂, hadm, rfl⟩
  rw [hbOperationalRateDistortion_def]
  exact csInf_le ⟨0, fun _ hR ↦ hR.nonneg⟩ (isHBAchievableRate_of_isHBAdmissible hadm)

end MainAchievability

end InformationTheory

end

