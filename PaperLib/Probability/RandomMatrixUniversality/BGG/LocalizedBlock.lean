/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockDisintegration
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockHolley
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity
public import PaperLib.Probability.RandomMatrixUniversality.BGG.HolleyFKG
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WallPotential
public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylLocalized
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Wall-Localized Conditional Block Measure

Constructs the smooth-wall localized conditional block Gibbs weight `wallBlockWeight` supported on
the open lattice `rigidBlockDomain = blockChamber ∩ rigidBlockBox`, proves its continuity,
log-supermodularity, total-variation / expectation proximity to `goeCondBlockMeasure`, and
wall-shell `L¹` suppression using `WallPotential.wallExpDeriv`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Rigid confinement domain and smooth-wall block weight -/

/-- Open hypercube of block configurations strictly within `Δ₀` of the classical locations
`classicalIncLoc N (blockIdx h j)`. -/
def rigidBlockBox (N a K : ℕ) (h : a + K ≤ N) (Δ₀ : ℝ) : Set (Fin K → ℝ) :=
  {u : Fin K → ℝ | ∀ j : Fin K, |u j - classicalIncLoc N (blockIdx h j)| < Δ₀}

/-- Definitional expansion of `ProbabilityTheory.rigidBlockBox`. -/
theorem rigidBlockBox_def (N a K : ℕ) (h : a + K ≤ N) (Δ₀ : ℝ) :
    rigidBlockBox N a K h Δ₀ =
      {u : Fin K → ℝ | ∀ j : Fin K, |u j - classicalIncLoc N (blockIdx h j)| < Δ₀} := (rfl)

/-- `rigidBlockBox` is open. -/
theorem isOpen_rigidBlockBox (N a K : ℕ) (h : a + K ≤ N) (Δ₀ : ℝ) :
    IsOpen (rigidBlockBox N a K h Δ₀) := by
  have heq : rigidBlockBox N a K h Δ₀ =
      ⋂ j : Fin K, {u : Fin K → ℝ | |u j - classicalIncLoc N (blockIdx h j)| < Δ₀} := by
    ext u; simp [rigidBlockBox_def]
  rw [heq]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_lt (((continuous_apply j).sub continuous_const).abs) continuous_const

/-- `rigidBlockBox` is convex. -/
theorem convex_rigidBlockBox (N a K : ℕ) (h : a + K ≤ N) (Δ₀ : ℝ) :
    Convex ℝ (rigidBlockBox N a K h Δ₀) := by
  intro u hu v hv s t hs ht hst
  rw [rigidBlockBox_def] at hu hv ⊢
  intro j
  set γ := classicalIncLoc N (blockIdx h j)
  have hrew : (s • u + t • v) j - γ = s * (u j - γ) + t * (v j - γ) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc s * u j + t * v j - γ = s * u j + t * v j - (s + t) * γ := by rw [hst, one_mul]
      _ = s * (u j - γ) + t * (v j - γ) := by ring
  rw [hrew]
  calc |s * (u j - γ) + t * (v j - γ)|
      ≤ |s * (u j - γ)| + |t * (v j - γ)| := abs_add_le _ _
    _ = s * |u j - γ| + t * |v j - γ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ < s * Δ₀ + t * Δ₀ := by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have ht1 : t = 1 := by linarith
          subst ht1; simpa using hv j
        · rcases eq_or_lt_of_le ht with rfl | ht_pos
          · have hs1 : s = 1 := by linarith
            subst hs1; simpa using hu j
          · exact add_lt_add (mul_lt_mul_of_pos_left (hu j) hs_pos)
              (mul_lt_mul_of_pos_left (hv j) ht_pos)
    _ = Δ₀ := by rw [← add_mul, hst, one_mul]

/-- `rigidBlockBox` is a lattice (closed under pointwise `⊔` and `⊓`). -/
theorem rigidBlockBox_sup_inf {N a K : ℕ} {h : a + K ≤ N} {Δ₀ : ℝ}
    {u v : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K h Δ₀)
    (hv : v ∈ rigidBlockBox N a K h Δ₀) :
    u ⊔ v ∈ rigidBlockBox N a K h Δ₀ ∧ u ⊓ v ∈ rigidBlockBox N a K h Δ₀ := by
  rw [rigidBlockBox_def] at hu hv ⊢
  constructor <;> intro j
  · dsimp only [Pi.sup_apply]
    rcases le_total (u j) (v j) with hle | hle
    · rw [max_eq_right hle]; exact hv j
    · rw [max_eq_left hle]; exact hu j
  · dsimp only [Pi.inf_apply]
    rcases le_total (u j) (v j) with hle | hle
    · rw [min_eq_left hle]; exact hu j
    · rw [min_eq_right hle]; exact hv j

/-- Open confinement domain `Ω_y^{rig} = blockChamber K yL yR ∩ rigidBlockBox`. -/
def rigidBlockDomain {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) : Set (Fin K → ℝ) :=
  blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ∩
    rigidBlockBox N a K (le_of_lt hN) Δ₀

/-- Definitional expansion of `ProbabilityTheory.rigidBlockDomain`. -/
theorem rigidBlockDomain_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) :
    rigidBlockDomain ha hN Δ₀ y =
      blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ∩
        rigidBlockBox N a K (le_of_lt hN) Δ₀ := (rfl)

/-- `rigidBlockDomain` is open. -/
theorem isOpen_rigidBlockDomain {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) : IsOpen (rigidBlockDomain ha hN Δ₀ y) :=
  (isOpen_blockChamber K _ _).inter (isOpen_rigidBlockBox N a K (le_of_lt hN) Δ₀)

/-- `rigidBlockDomain` is convex. -/
theorem convex_rigidBlockDomain {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) : Convex ℝ (rigidBlockDomain ha hN Δ₀ y) :=
  (convex_blockChamber K _ _).inter (convex_rigidBlockBox N a K (le_of_lt hN) Δ₀)

/-- `rigidBlockDomain` is a lattice (closed under pointwise `⊔` and `⊓`). -/
theorem rigidBlockDomain_sup_inf {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) {u v : Fin K → ℝ}
    (hu : u ∈ rigidBlockDomain ha hN Δ₀ y) (hv : v ∈ rigidBlockDomain ha hN Δ₀ y) :
    u ⊔ v ∈ rigidBlockDomain ha hN Δ₀ y ∧ u ⊓ v ∈ rigidBlockDomain ha hN Δ₀ y := by
  have hc := blockChamber_sup_inf (le_refl (y (blockLeftIdx ha hN)))
    (le_refl (y (blockRightIdx hN))) hu.1 hv.1
  have hb := rigidBlockBox_sup_inf hu.2 hv.2
  exact ⟨⟨hc.1, hb.1⟩, ⟨hc.2, hb.2⟩⟩

/-- `rigidBlockDomain` lies inside `closedBox K A B` whenever `A ≤ y_L` and `y_R ≤ B`. -/
theorem rigidBlockDomain_subset_closedBox {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) {A B : ℝ}
    (hA : A ≤ y (blockLeftIdx ha hN)) (hB : y (blockRightIdx hN) ≤ B) :
    rigidBlockDomain ha hN Δ₀ y ⊆ closedBox K A B := by
  intro u hu
  rw [closedBox_def]
  have hc := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu.1
  exact fun j _ ↦ ⟨le_trans hA (hc.2 j).1.le, le_trans (hc.2 j).2.le hB⟩

/-- Smooth product confinement factor `∏_j wallExp ((u_j - γ_{a+j}) / Δ₀)`. -/
def wallFactor {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (u : Fin K → ℝ) : ℝ :=
  ∏ j : Fin K, wallExp ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀)

/-- Definitional expansion of `ProbabilityTheory.wallFactor`. -/
theorem wallFactor_def {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (u : Fin K → ℝ) :
    wallFactor h Δ₀ u =
      ∏ j : Fin K, wallExp ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀) := (rfl)

/-- `wallFactor` is nonnegative. -/
theorem wallFactor_nonneg {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (u : Fin K → ℝ) :
    0 ≤ wallFactor h Δ₀ u :=
  Finset.prod_nonneg fun _ _ ↦ wallExp_nonneg _

/-- `wallFactor` is bounded above by `1`. -/
theorem wallFactor_le_one {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) (u : Fin K → ℝ) :
    wallFactor h Δ₀ u ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ wallExp_nonneg _) (fun _ _ ↦ wallExp_le_one _)

private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∏ j ∈ insert i s, f j x) =
        fun x ↦ f i x * ∏ j ∈ s, f j x :=
      funext fun x ↦ Finset.prod_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `wallFactor` is continuous on `Fin K → ℝ`. -/
theorem continuous_wallFactor {N a K : ℕ} (h : a + K ≤ N) (Δ₀ : ℝ) :
    Continuous (wallFactor h Δ₀) := by
  have heq : wallFactor h Δ₀ =
      fun u ↦ ∏ j : Fin K, wallExp ((u j - classicalIncLoc N (blockIdx h j)) / Δ₀) :=
    funext fun u ↦ wallFactor_def h Δ₀ u
  rw [heq]
  have hcw : Continuous wallExp := contDiff_one_wallExp.continuous
  exact continuous_finset_prod_real _ fun j _ ↦
    hcw.comp (((continuous_sub_right (classicalIncLoc N (blockIdx h j))).comp
      (continuous_apply j)).div_const Δ₀)

/-- Inside `rigidBlockBox`, `wallFactor` is strictly positive (for `0 < Δ₀`). -/
theorem wallFactor_pos_of_mem {N a K : ℕ} {h : a + K ≤ N} {Δ₀ : ℝ} (hΔ : 0 < Δ₀)
    {u : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K h Δ₀) : 0 < wallFactor h Δ₀ u := by
  rw [wallFactor_def]
  rw [rigidBlockBox_def] at hu
  refine Finset.prod_pos fun j _ ↦ ?_
  rw [wallExp_def]
  have hlt : |(u j - classicalIncLoc N (blockIdx h j)) / Δ₀| < 1 := by
    rw [abs_div, abs_of_pos hΔ, div_lt_one hΔ]; exact hu j
  simp only [hlt, ↓reduceIte]
  exact Real.exp_pos _

/-- Outside `rigidBlockBox`, `wallFactor` vanishes (for `0 < Δ₀`). -/
@[simp] theorem wallFactor_eq_zero_of_not_mem {N a K : ℕ} {h : a + K ≤ N} {Δ₀ : ℝ}
    (hΔ : 0 < Δ₀)
    {u : Fin K → ℝ} (hu : u ∉ rigidBlockBox N a K h Δ₀) : wallFactor h Δ₀ u = 0 := by
  simp only [rigidBlockBox_def, Set.mem_ofPred_eq, not_forall, not_lt] at hu
  obtain ⟨j, hj⟩ := hu
  rw [wallFactor_def]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [wallExp_def]
  have hnot : ¬|(u j - classicalIncLoc N (blockIdx h j)) / Δ₀| < 1 := by
    rw [abs_div, abs_of_pos hΔ, div_lt_one hΔ]; linarith
  simp only [hnot, ↓reduceIte]

/-- On the inner core `∀ j, |u j - γ_{a+j}| ≤ Δ₀ / 2`, `wallFactor` equals `1`. -/
theorem wallFactor_eq_one_of_abs_le {N a K : ℕ} {h : a + K ≤ N} {Δ₀ : ℝ} (hΔ : 0 < Δ₀)
    {u : Fin K → ℝ}
    (hu : ∀ j : Fin K, |u j - classicalIncLoc N (blockIdx h j)| ≤ Δ₀ / 2) :
    wallFactor h Δ₀ u = 1 := by
  rw [wallFactor_def]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hle : |(u j - classicalIncLoc N (blockIdx h j)) / Δ₀| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    linarith [hu j]
  have hlt : |(u j - classicalIncLoc N (blockIdx h j)) / Δ₀| < 1 := by linarith
  rw [wallExp_def]; simp only [hlt, ↓reduceIte]
  rw [wallPhi_of_abs_le hle, neg_zero, Real.exp_zero]

/-- Wall-localized unnormalized block Gibbs weight `condBlockWeightReal * wallFactor`. -/
def wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) : ℝ :=
  condBlockWeightReal ha hN y u * wallFactor (le_of_lt hN) Δ₀ u

/-- Definitional expansion of `ProbabilityTheory.wallBlockWeight`. -/
theorem wallBlockWeight_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    wallBlockWeight ha hN Δ₀ y u =
      condBlockWeightReal ha hN y u * wallFactor (le_of_lt hN) Δ₀ u := (rfl)

/-- `wallBlockWeight` is globally continuous on `Fin K → ℝ`. -/
theorem continuous_wallBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) : Continuous (wallBlockWeight ha hN Δ₀ y) :=
  (continuous_condBlockWeightReal ha hN y).mul (continuous_wallFactor (le_of_lt hN) Δ₀)

/-- `wallBlockWeight` is nonnegative everywhere when `y ∈ extWeylChamber`. -/
theorem wallBlockWeight_nonneg {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (u : Fin K → ℝ) :
    0 ≤ wallBlockWeight ha hN Δ₀ y u :=
  mul_nonneg (condBlockWeightReal_nonneg ha hN hy u) (wallFactor_nonneg (le_of_lt hN) Δ₀ u)

/-- `wallBlockWeight` is strictly positive inside `rigidBlockDomain`. -/
theorem wallBlockWeight_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) {Δ₀ : ℝ}
    (hΔ : 0 < Δ₀)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {u : Fin K → ℝ}
    (hu : u ∈ rigidBlockDomain ha hN Δ₀ y) : 0 < wallBlockWeight ha hN Δ₀ y u :=
  mul_pos (condBlockWeightReal_pos ha hN hy hu.1) (wallFactor_pos_of_mem hΔ hu.2)

/-- Outside `rigidBlockDomain`, `wallBlockWeight` vanishes (for `0 < Δ₀`). -/
@[simp] theorem wallBlockWeight_eq_zero_of_not_mem {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} {u : Fin K → ℝ}
    (hu : u ∉ rigidBlockDomain ha hN Δ₀ y) : wallBlockWeight ha hN Δ₀ y u = 0 := by
  rw [wallBlockWeight_def]
  rw [rigidBlockDomain_def] at hu
  by_cases h1 : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · have h2 : u ∉ rigidBlockBox N a K (le_of_lt hN) Δ₀ := fun hb ↦ hu ⟨h1, hb⟩
    rw [wallFactor_eq_zero_of_not_mem hΔ h2, mul_zero]
  · rw [condBlockWeightReal_of_not_mem ha hN h1, zero_mul]

/-- Log-supermodularity of `wallBlockWeight` across all `u, v : Fin K → ℝ`. -/
theorem wallBlockWeight_logSupermodular {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) (u v : Fin K → ℝ) :
    wallBlockWeight ha hN Δ₀ y u * wallBlockWeight ha hN Δ₀ y v ≤
      wallBlockWeight ha hN Δ₀ y (u ⊔ v) * wallBlockWeight ha hN Δ₀ y (u ⊓ v) := by
  have heq := holley_mul_coord_prod
    (p := condBlockWeightReal ha hN y) (q := condBlockWeightReal ha hN y)
    (w := fun j x ↦ wallExp ((x - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀))
    (fun j x ↦ wallExp_nonneg _)
    (fun x y' ↦ condBlockWeightReal_logSupermodular ha hN hy x y') u v
  simpa only [wallBlockWeight_def, wallFactor_def] using heq

/-- Normalization constant `Z_y^{rig}` of `wallBlockWeight` on `closedBox K y_L y_R`. -/
def wallBlockZ {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) : ℝ :=
  ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
    wallBlockWeight ha hN Δ₀ y u

/-- Definitional expansion of `ProbabilityTheory.wallBlockZ`. -/
theorem wallBlockZ_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) :
    wallBlockZ ha hN Δ₀ y =
      ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        wallBlockWeight ha hN Δ₀ y u := (rfl)

/-- Unnormalized integral of `f * wallBlockWeight` is independent of the enclosing box `[A, B]`
provided `A ≤ y_L` and `y_R ≤ B`. -/
theorem setIntegral_mul_wallBlockWeight_eq_box {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (Δ₀ : ℝ) (y : BlockExt N a K → ℝ) {A B : ℝ}
    (hA : A ≤ y (blockLeftIdx ha hN)) (hB : y (blockRightIdx hN) ≤ B)
    (f : (Fin K → ℝ) → ℝ) :
    (∫ u in closedBox K A B, f u * wallBlockWeight ha hN Δ₀ y u) =
      ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        f u * wallBlockWeight ha hN Δ₀ y u := by
  have hsub : closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ⊆ closedBox K A B := by
    rw [closedBox_def, closedBox_def]
    exact fun u hu j _ ↦ ⟨le_trans hA (hu j trivial).1, le_trans (hu j trivial).2 hB⟩
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_closedBox K A B).nullMeasurableSet hsub ?_
  filter_upwards with u hu
  have hnot : u ∉ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
    intro hc
    apply hu.2
    rw [blockChamber_def] at hc
    rw [closedBox_def]
    exact fun j _ ↦ ⟨(hc.2 j).1.le, (hc.2 j).2.le⟩
  rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hnot, zero_mul, mul_zero]

/-- `wallBlockZ` equals the integral over any larger box `closedBox K A B`. -/
theorem wallBlockZ_eq_setIntegral_box {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) {A B : ℝ}
    (hA : A ≤ y (blockLeftIdx ha hN)) (hB : y (blockRightIdx hN) ≤ B) :
    wallBlockZ ha hN Δ₀ y =
      ∫ u in closedBox K A B, wallBlockWeight ha hN Δ₀ y u := by
  have h := setIntegral_mul_wallBlockWeight_eq_box ha hN Δ₀ y hA hB (fun _ ↦ (1 : ℝ))
  simpa only [one_mul, wallBlockZ_def] using h.symm

/-- Wall-localized expectation `𝔼_{σ_y^{rig}}[F]`. -/
def wallBlockExpect {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (F : (Fin K → ℝ) → ℝ) : ℝ :=
  (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
    F u * wallBlockWeight ha hN Δ₀ y u) / wallBlockZ ha hN Δ₀ y

/-- Definitional expansion of `ProbabilityTheory.wallBlockExpect`. -/
theorem wallBlockExpect_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    (y : BlockExt N a K → ℝ) (F : (Fin K → ℝ) → ℝ) :
    wallBlockExpect ha hN Δ₀ y F =
      (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        F u * wallBlockWeight ha hN Δ₀ y u) / wallBlockZ ha hN Δ₀ y := (rfl)

/-! ### 2. Expectation ratio formula and total-variation proximity to `goeCondBlockMeasure` -/

/-- Exact Bochner integral ratio formula for `∫ u, F u ∂(goeCondBlockMeasure ha hN y)`. -/
theorem integral_goeCondBlockMeasure_eq_div_setIntegral {N a K : ℕ}
    (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {A B : ℝ}
    (hA : A ≤ y (blockLeftIdx ha hN)) (hB : y (blockRightIdx hN) ≤ B)
    {F : (Fin K → ℝ) → ℝ} (_hF_meas : Measurable F) {M : ℝ} (_hF_bd : ∀ u, |F u| ≤ M) :
    ∫ u, F u ∂(goeCondBlockMeasure ha hN y) =
      (∫ u in closedBox K A B, F u * condBlockWeightReal ha hN y u) /
        (∫ u in closedBox K A B, condBlockWeightReal ha hN y u) := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set Ω := blockChamber K yL yR
  have hZ_eq := condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy hA hB
  obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  rw [← hZ_eq, goeCondBlockMeasure_def, integral_smul_measure]
  have hcw_lt : ∀ᵐ u ∂(volume.restrict Ω), condBlockWeight ha hN y u < ⊤ :=
    ae_of_all _ fun u ↦ by
      rw [condBlockWeight_eq_ofReal_condBlockWeightReal]; exact ENNReal.ofReal_lt_top
  have hcw_meas : Measurable (condBlockWeight ha hN y) := by
    have : condBlockWeight ha hN y = fun u ↦ ENNReal.ofReal (condBlockWeightReal ha hN y u) :=
      funext (condBlockWeight_eq_ofReal_condBlockWeightReal ha hN y)
    rw [this]
    exact ENNReal.measurable_ofReal.comp (continuous_condBlockWeightReal ha hN y).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hcw_meas hcw_lt]
  have hinv_real : ((condBlockZ ha hN y)⁻¹).toReal = ((condBlockZ ha hN y).toReal)⁻¹ :=
    ENNReal.toReal_inv _
  rw [smul_eq_mul, hinv_real, inv_mul_eq_div]
  congr 1
  have hsub : Ω ⊆ closedBox K A B := by
    intro u hu
    dsimp only [Ω] at hu
    rw [blockChamber_def] at hu
    rw [closedBox_def]
    exact fun j _ ↦ ⟨le_trans hA (hu.2 j).1.le, le_trans (hu.2 j).2.le hB⟩
  have hcongr : ∀ u, (condBlockWeight ha hN y u).toReal • F u =
      F u * condBlockWeightReal ha hN y u := fun u ↦ by
    rw [condBlockWeight_eq_ofReal_condBlockWeightReal ha hN y u,
      ENNReal.toReal_ofReal (condBlockWeightReal_nonneg ha hN hy u), smul_eq_mul, mul_comm]
  simp_rw [hcongr]
  symm
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_closedBox K A B).nullMeasurableSet hsub ?_
  filter_upwards with u hu
  rw [condBlockWeightReal_of_not_mem ha hN hu.2, mul_zero]

/-- `wallBlockZ / Z_σ` equals the `goeCondBlockMeasure`-expectation of `wallFactor`. -/
theorem wallBlockZ_div_condBlockZ_eq {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (Δ₀ : ℝ)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    wallBlockZ ha hN Δ₀ y / (condBlockZ ha hN y).toReal =
      ∫ u, wallFactor (le_of_lt hN) Δ₀ u ∂(goeCondBlockMeasure ha hN y) := by
  have h := integral_goeCondBlockMeasure_eq_div_setIntegral ha hN hy
    (le_refl (y (blockLeftIdx ha hN))) (le_refl (y (blockRightIdx hN)))
    (continuous_wallFactor (le_of_lt hN) Δ₀).measurable (M := 1)
    (fun u ↦ by
      rw [abs_of_nonneg (wallFactor_nonneg (le_of_lt hN) Δ₀ u)]
      exact wallFactor_le_one (le_of_lt hN) Δ₀ u)
  rw [h, condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl le_rfl, wallBlockZ_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
  rw [wallBlockWeight_def, mul_comm]

/-- Lower bound `1 - p_bad ≤ 𝔼_{σ_y}[wallFactor] ≤ 1` in terms of the shell tail probability
`p_bad = σ_y({u | ∃ j, Δ₀ / 2 < |u j - γ_{a+j}|})`. -/
theorem one_sub_tail_le_integral_wallFactor {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    1 - (goeCondBlockMeasure ha hN y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      ∫ u, wallFactor (le_of_lt hN) Δ₀ u ∂(goeCondBlockMeasure ha hN y) ∧
    ∫ u, wallFactor (le_of_lt hN) Δ₀ u ∂(goeCondBlockMeasure ha hN y) ≤ 1 := by
  set σ := goeCondBlockMeasure ha hN y
  have _ : IsProbabilityMeasure σ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  set S : Set (Fin K → ℝ) :=
    {u : Fin K → ℝ | ∃ j : Fin K,
      Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}
  have hS_open : IsOpen S := by
    have heq : S = ⋃ j : Fin K,
        {u : Fin K → ℝ | Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
      ext u; simp [S]
    rw [heq]
    exact isOpen_iUnion fun j ↦
      isOpen_lt continuous_const (((continuous_apply j).sub continuous_const).abs)
  have hwf_int : Integrable (wallFactor (le_of_lt hN) Δ₀) σ :=
    Integrable.of_bound (continuous_wallFactor (le_of_lt hN) Δ₀).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (wallFactor_nonneg (le_of_lt hN) Δ₀ u)]
        exact wallFactor_le_one (le_of_lt hN) Δ₀ u)
  have hind_int : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) σ :=
    (integrable_const (1 : ℝ)).indicator hS_open.measurableSet
  have hle_ind : ∀ u,
      1 - wallFactor (le_of_lt hN) Δ₀ u ≤ S.indicator (fun _ ↦ (1 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      linarith [wallFactor_nonneg (le_of_lt hN) Δ₀ u]
    · rw [Set.indicator_of_notMem hu]
      have hcore : ∀ j : Fin K,
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ Δ₀ / 2 := by
        intro j
        by_contra hlt
        push Not at hlt
        exact hu ⟨j, hlt⟩
      rw [wallFactor_eq_one_of_abs_le hΔ hcore, sub_self]
  have h1 : 1 - ∫ u, wallFactor (le_of_lt hN) Δ₀ u ∂σ ≤ σ.real S := by
    calc 1 - ∫ u, wallFactor (le_of_lt hN) Δ₀ u ∂σ
        = ∫ u, (1 - wallFactor (le_of_lt hN) Δ₀ u) ∂σ := by
          rw [integral_sub (integrable_const 1) hwf_int, integral_const, probReal_univ,
            smul_eq_mul, mul_one]
      _ ≤ ∫ u, S.indicator (fun _ ↦ (1 : ℝ)) u ∂σ :=
          integral_mono ((integrable_const 1).sub hwf_int) hind_int hle_ind
      _ = σ.real S := by
          rw [integral_indicator_const _ hS_open.measurableSet, smul_eq_mul, mul_one]
  have h2 : ∫ u, wallFactor (le_of_lt hN) Δ₀ u ∂σ ≤ 1 := by
    calc ∫ u, wallFactor (le_of_lt hN) Δ₀ u ∂σ
        ≤ ∫ _u, (1 : ℝ) ∂σ := integral_mono hwf_int (integrable_const 1)
          (fun u ↦ wallFactor_le_one (le_of_lt hN) Δ₀ u)
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact ⟨by linarith, h2⟩

/-- Partition function lower/upper bounds `(1 - p_bad) * Z_σ ≤ Z_rig ≤ Z_σ`. -/
theorem wallBlockZ_bounds_of_tail {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    (1 - (goeCondBlockMeasure ha hN y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}) *
        (condBlockZ ha hN y).toReal ≤ wallBlockZ ha hN Δ₀ y ∧
      wallBlockZ ha hN Δ₀ y ≤ (condBlockZ ha hN y).toReal := by
  obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  have hZ_rpos : 0 < (condBlockZ ha hN y).toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_ne
  obtain ⟨hlo, hhi⟩ := one_sub_tail_le_integral_wallFactor ha hN hΔ hy
  rw [← wallBlockZ_div_condBlockZ_eq ha hN Δ₀ hy] at hlo hhi
  exact ⟨(le_div_iff₀ hZ_rpos).mp hlo, by simpa using (div_le_iff₀ hZ_rpos).mp hhi⟩

/-- **TV / expectation proximity** between `wallBlockExpect` (`σ_y^{rig}`) and
`goeCondBlockMeasure` (`σ_y`): if `|F| ≤ M` and the outer wall-shell probability is `p ≤ 1/2`,
then `|𝔼_{σ_y^{rig}}[F] - 𝔼_{σ_y}[F]| ≤ 4 * M * p`. -/
theorem abs_wallBlockExpect_sub_goeCondBlockMeasure_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {p : ℝ}
    (hp_ge : (goeCondBlockMeasure ha hN y).real
        {u : Fin K → ℝ | ∃ j : Fin K,
          Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤ p)
    (hp_half : p ≤ 1 / 2)
    {F : (Fin K → ℝ) → ℝ} (hF_meas : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hF_bd : ∀ u, |F u| ≤ M) :
    |wallBlockExpect ha hN Δ₀ y F - ∫ u, F u ∂(goeCondBlockMeasure ha hN y)| ≤
      4 * M * p := by
  set σ := goeCondBlockMeasure ha hN y
  have _ : IsProbabilityMeasure σ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  set W := wallFactor (le_of_lt hN) Δ₀
  set m := ∫ u, W u ∂σ
  obtain ⟨hlo, hhi⟩ := one_sub_tail_le_integral_wallFactor ha hN hΔ hy
  have hm_lo : 1 - p ≤ m := by linarith
  have hm_pos : 0 < m := by linarith
  have h1m_le : 1 - m ≤ p := by linarith
  have hZ_rpos : 0 < (condBlockZ ha hN y).toReal := by
    obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy
    exact ENNReal.toReal_pos hZp.ne' hZn
  have hm_eq : m = wallBlockZ ha hN Δ₀ y / (condBlockZ ha hN y).toReal :=
    (wallBlockZ_div_condBlockZ_eq ha hN Δ₀ hy).symm
  have hFW_bd : ∀ u, |F u * W u| ≤ M := fun u ↦ by
    rw [abs_mul, abs_of_nonneg (wallFactor_nonneg (le_of_lt hN) Δ₀ u)]
    calc |F u| * W u ≤ M * 1 := mul_le_mul (hF_bd u) (wallFactor_le_one (le_of_lt hN) Δ₀ u)
          (wallFactor_nonneg (le_of_lt hN) Δ₀ u) hM
      _ = M := mul_one M
  have hFW_eq : ∫ u, F u * W u ∂σ =
      (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        F u * wallBlockWeight ha hN Δ₀ y u) / (condBlockZ ha hN y).toReal := by
    have h := integral_goeCondBlockMeasure_eq_div_setIntegral ha hN hy le_rfl le_rfl
      (F := fun u ↦ F u * W u)
      (hF_meas.mul (continuous_wallFactor (le_of_lt hN) Δ₀).measurable) hFW_bd
    rw [h, condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl le_rfl]
    congr 1
    refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
    rw [wallBlockWeight_def]; ring
  have hrig_eq : wallBlockExpect ha hN Δ₀ y F = (∫ u, F u * W u ∂σ) / m := by
    rw [wallBlockExpect_def, hFW_eq, hm_eq, div_div_div_cancel_right₀ hZ_rpos.ne']
  have hF_int : Integrable F σ :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hF_bd u)
  have hW_int : Integrable W σ :=
    Integrable.of_bound (continuous_wallFactor (le_of_lt hN) Δ₀).aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (wallFactor_nonneg (le_of_lt hN) Δ₀ u)]
        exact wallFactor_le_one (le_of_lt hN) Δ₀ u)
  have hFW_int : Integrable (fun u ↦ F u * W u) σ :=
    Integrable.of_bound
      (hF_meas.mul (continuous_wallFactor (le_of_lt hN) Δ₀).measurable).aestronglyMeasurable M
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hFW_bd u)
  have hdiff_eq : wallBlockExpect ha hN Δ₀ y F - ∫ u, F u ∂σ =
      ((∫ u, F u * (W u - 1) ∂σ) + (1 - m) * ∫ u, F u ∂σ) / m := by
    rw [hrig_eq]
    have hsub : ∫ u, F u * (W u - 1) ∂σ = (∫ u, F u * W u ∂σ) - ∫ u, F u ∂σ := by
      have heq : (fun u ↦ F u * (W u - 1)) = fun u ↦ F u * W u - F u := by
        funext u; ring
      rw [heq, integral_sub hFW_int hF_int]
    rw [hsub]
    field_simp [hm_pos.ne']
    ring
  have h1 : |∫ u, F u * (W u - 1) ∂σ| ≤ M * (1 - m) := by
    have hpt : ∀ u, ‖F u * (W u - 1)‖ ≤ M * (1 - W u) := fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr (wallFactor_le_one _ _ u)),
        neg_sub]
      exact mul_le_mul_of_nonneg_right (hF_bd u) (sub_nonneg.mpr (wallFactor_le_one _ _ u))
    have hFWm_int : Integrable (fun u ↦ F u * (W u - 1)) σ :=
      (hFW_int.sub hF_int).congr (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)
    calc |∫ u, F u * (W u - 1) ∂σ|
        = ‖∫ u, F u * (W u - 1) ∂σ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u, ‖F u * (W u - 1)‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, M * (1 - W u) ∂σ := integral_mono hFWm_int.norm
          (((integrable_const 1).sub hW_int).const_mul M) hpt
      _ = M * (1 - m) := by
          rw [integral_const_mul, integral_sub (integrable_const 1) hW_int, integral_const,
            probReal_univ, smul_eq_mul, mul_one]
  have h2 : |(1 - m) * ∫ u, F u ∂σ| ≤ M * (1 - m) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hhi)]
    have hF_abs : |∫ u, F u ∂σ| ≤ M := by
      calc |∫ u, F u ∂σ| = ‖∫ u, F u ∂σ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u, ‖F u‖ ∂σ := norm_integral_le_integral_norm _
        _ ≤ ∫ _u, M ∂σ := integral_mono hF_int.norm (integrable_const M)
            (fun u ↦ by simpa [Real.norm_eq_abs] using hF_bd u)
        _ = M := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have := mul_le_mul_of_nonneg_left hF_abs (sub_nonneg.mpr hhi)
    linarith
  rw [hdiff_eq, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
  have hnum : |(∫ u, F u * (W u - 1) ∂σ) + (1 - m) * ∫ u, F u ∂σ| ≤ 2 * M * p := by
    calc |(∫ u, F u * (W u - 1) ∂σ) + (1 - m) * ∫ u, F u ∂σ|
        ≤ |∫ u, F u * (W u - 1) ∂σ| + |(1 - m) * ∫ u, F u ∂σ| := abs_add_le _ _
      _ ≤ M * (1 - m) + M * (1 - m) := add_le_add h1 h2
      _ = 2 * M * (1 - m) := by ring
      _ ≤ 2 * M * p := mul_le_mul_of_nonneg_left h1m_le (by positivity)
  have hm_ge_half : (1 / 2 : ℝ) ≤ m := by linarith
  have hp_nn : 0 ≤ p := le_trans ENNReal.toReal_nonneg hp_ge
  calc |(∫ u, F u * (W u - 1) ∂σ) + (1 - m) * ∫ u, F u ∂σ|
      ≤ 2 * M * p := hnum
    _ = 4 * M * p * (1 / 2) := by ring
    _ ≤ 4 * M * p * m := mul_le_mul_of_nonneg_left hm_ge_half (by positivity)

/-- Global uniform bound on `|wallExpDeriv v|`: there exists a universal constant `C_wall > 0`
such that `|wallExpDeriv v| ≤ C_wall` for all `v : ℝ`. -/
theorem exists_bound_abs_wallExpDeriv :
    ∃ C_wall > (0 : ℝ), ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_wallExpDeriv.continuousOn (s := Icc (-1 : ℝ) 1))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun v ↦ ?_⟩
  by_cases hv : |v| < 1
  · have hmem : v ∈ Icc (-1 : ℝ) 1 := by
      have := abs_lt.mp hv; exact ⟨this.1.le, this.2.le⟩
    have hbd := hC v hmem
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans (le_max_left _ _)
  · rw [wallExpDeriv_def]; simp only [hv, ↓reduceIte, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- **Wall-shell `L¹` suppression**: any divergence term
`∑ j, φ(u j) * (1 / Δ₀) * wallPhiDeriv ((u j - γ_{a+j}) / Δ₀)` weighted by
`wallBlockWeight` is bounded in `L¹` by `K * (M_φ / Δ₀) * C_wall * Z_σ * p_bad`. -/
theorem setIntegral_abs_wallDiv_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} (hΔ : 0 < Δ₀) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {C_wall : ℝ} (hCw : 0 ≤ C_wall) (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {M_φ : ℝ} (hMφ : 0 ≤ M_φ)
    (hφ_bd : ∀ j : Fin K, ∀ t : ℝ,
      |t - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ → |φ t| ≤ M_φ) :
    ∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
            wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
          wallBlockWeight ha hN Δ₀ y u ≤
      (K : ℝ) * (M_φ / Δ₀) * C_wall * (condBlockZ ha hN y).toReal *
        (goeCondBlockMeasure ha hN y).real
          {u : Fin K → ℝ | ∃ j : Fin K,
            Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set S : Set (Fin K → ℝ) :=
    {u : Fin K → ℝ | ∃ j : Fin K,
      Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}
  have hS_open : IsOpen S := by
    have heq : S = ⋃ j : Fin K,
        {u : Fin K → ℝ | Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
      ext u; simp [S]
    rw [heq]
    exact isOpen_iUnion fun j ↦
      isOpen_lt continuous_const (((continuous_apply j).sub continuous_const).abs)
  have hpt : ∀ u : Fin K → ℝ,
      |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
        wallBlockWeight ha hN Δ₀ y u ≤
      ((K : ℝ) * (M_φ / Δ₀) * C_wall) *
        (S.indicator (condBlockWeightReal ha hN y) u) := by
    intro u
    rw [wallBlockWeight_def]
    by_cases huS : u ∈ S
    · rw [Set.indicator_of_mem huS]
      have hsum_le :
          |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
            wallFactor (le_of_lt hN) Δ₀ u ≤ (K : ℝ) * (M_φ / Δ₀) * C_wall := by
        calc |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
                wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
              wallFactor (le_of_lt hN) Δ₀ u
            ≤ (∑ j : Fin K, |φ (u j) * (1 / Δ₀) *
                wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)|) *
                wallFactor (le_of_lt hN) Δ₀ u :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
                (wallFactor_nonneg _ _ _)
          _ = ∑ j : Fin K, |φ (u j) * (1 / Δ₀) *
                wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
                wallFactor (le_of_lt hN) Δ₀ u := Finset.sum_mul _ _ _
          _ ≤ ∑ _j : Fin K, (M_φ / Δ₀) * C_wall := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              set v := (u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀
              have hfac : wallFactor (le_of_lt hN) Δ₀ u =
                  wallExp v * ∏ i ∈ Finset.univ.erase j,
                    wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) := by
                rw [wallFactor_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
              have hrest_le : ∏ i ∈ Finset.univ.erase j,
                  wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) ≤ 1 :=
                Finset.prod_le_one₀ (fun _ _ ↦ wallExp_nonneg _) (fun _ _ ↦ wallExp_le_one _)
              have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j,
                  wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) :=
                Finset.prod_nonneg fun _ _ ↦ wallExp_nonneg _
              by_cases hv : |v| < 1
              · have hu_lt : |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| < Δ₀ := by
                  rwa [abs_div, abs_of_pos hΔ, div_lt_one hΔ] at hv
                have hprod_eq : |wallPhiDeriv v| * wallExp v = |wallExpDeriv v| := by
                  rw [wallExp_def, wallExpDeriv_def]
                  simp only [hv, ↓reduceIte]
                  rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
                rw [hfac, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hΔ)]
                calc |φ (u j)| * (1 / Δ₀) * |wallPhiDeriv v| *
                      (wallExp v * ∏ i ∈ Finset.univ.erase j,
                        wallExp ((u i - classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀))
                    = (|φ (u j)| * (1 / Δ₀)) * (|wallPhiDeriv v| * wallExp v) *
                        ∏ i ∈ Finset.univ.erase j,
                          wallExp ((u i -
                            classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) := by
                      ring
                  _ = (|φ (u j)| / Δ₀) * |wallExpDeriv v| *
                        ∏ i ∈ Finset.univ.erase j,
                          wallExp ((u i -
                            classicalIncLoc N (blockIdx (le_of_lt hN) i)) / Δ₀) := by
                      rw [hprod_eq, mul_one_div]
                  _ ≤ (M_φ / Δ₀) * C_wall * 1 := by
                      refine mul_le_mul ?_ hrest_le hrest_nn (by positivity)
                      exact mul_le_mul (div_le_div_of_nonneg_right (hφ_bd j (u j) hu_lt) hΔ.le)
                        (hCw_bd v) (abs_nonneg _) (div_nonneg hMφ hΔ.le)
                  _ = (M_φ / Δ₀) * C_wall := mul_one _
              · rw [hfac, wallExp_def]; simp only [hv, ↓reduceIte, zero_mul, mul_zero]
                positivity
          _ = (K : ℝ) * (M_φ / Δ₀) * C_wall := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hcw_nn := condBlockWeightReal_nonneg ha hN hy u
      calc |∑ j : Fin K, _| * (condBlockWeightReal ha hN y u * wallFactor (le_of_lt hN) Δ₀ u)
          = (|∑ j : Fin K, _| * wallFactor (le_of_lt hN) Δ₀ u) *
              condBlockWeightReal ha hN y u := by ring
        _ ≤ ((K : ℝ) * (M_φ / Δ₀) * C_wall) * condBlockWeightReal ha hN y u :=
            mul_le_mul_of_nonneg_right hsum_le hcw_nn
    · rw [Set.indicator_of_notMem huS, mul_zero]
      have hzero : ∑ j : Fin K, φ (u j) * (1 / Δ₀) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hle : |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ Δ₀ / 2 := by
          by_contra hlt; push Not at hlt; exact huS ⟨j, hlt⟩
        have hv : |(u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]; linarith
        rw [wallPhiDeriv_of_abs_le hv, mul_zero]
      rw [hzero, abs_zero, zero_mul]
  have hrhs_int : IntegrableOn (fun u ↦ ((K : ℝ) * (M_φ / Δ₀) * C_wall) *
      S.indicator (condBlockWeightReal ha hN y) u) (closedBox K yL yR) :=
    ((continuous_condBlockWeightReal ha hN y).continuousOn.integrableOn_compact
      (isCompact_closedBox K yL yR)).indicator hS_open.measurableSet |>.const_mul _
  have hwd_meas : Measurable wallPhiDeriv := by
    have heq : wallPhiDeriv = fun v ↦
        if |v| ≤ 1 / 2 then 0
        else if |v| < 1 then
          (if 0 ≤ v then (1 : ℝ) else -1) *
            (4 * (|v| - 1 / 2) ^ 3 / (1 - |v|) + (|v| - 1 / 2) ^ 4 / (1 - |v|) ^ 2)
        else 0 := funext wallPhiDeriv_def
    rw [heq]
    have hm1 : MeasurableSet {v : ℝ | |v| ≤ 1 / 2} :=
      isClosed_le continuous_abs continuous_const |>.measurableSet
    have hm2 : MeasurableSet {v : ℝ | |v| < 1} :=
      isOpen_lt continuous_abs continuous_const |>.measurableSet
    have hm3 : MeasurableSet {v : ℝ | (0 : ℝ) ≤ v} :=
      isClosed_le continuous_const continuous_id |>.measurableSet
    refine Measurable.ite hm1 measurable_const (Measurable.ite hm2 ?_ measurable_const)
    refine (Measurable.ite hm3 measurable_const measurable_const).mul ?_
    have habs : Measurable (fun v : ℝ ↦ |v|) := continuous_abs.measurable
    exact ((measurable_const.mul ((habs.sub measurable_const).pow_const 3)).div
        (measurable_const.sub habs)).add
      (((habs.sub measurable_const).pow_const 4).div
        ((measurable_const.sub habs).pow_const 2))
  have hlhs_meas : Measurable (fun u : Fin K → ℝ ↦
      |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
        wallBlockWeight ha hN Δ₀ y u) := by
    have hsum_m : Measurable (fun u : Fin K → ℝ ↦
        ∑ j : Fin K, φ (u j) * (1 / Δ₀) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)) :=
      Finset.measurable_sum _ fun j _ ↦ by
        have h1 : Measurable (fun u : Fin K → ℝ ↦
            (u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀) :=
          (((continuous_sub_right (classicalIncLoc N (blockIdx (le_of_lt hN) j))).comp
            (continuous_apply j)).div_const Δ₀).measurable
        exact ((hφ_meas.comp (measurable_pi_apply j)).mul measurable_const).mul (hwd_meas.comp h1)
    exact (continuous_abs.measurable.comp hsum_m).mul
      (continuous_wallBlockWeight ha hN Δ₀ y).measurable
  have hlhs_int : IntegrableOn (fun u : Fin K → ℝ ↦
      |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
          wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
        wallBlockWeight ha hN Δ₀ y u) (closedBox K yL yR) := by
    refine Integrable.mono' hrhs_int hlhs_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (wallBlockWeight_nonneg ha hN Δ₀ hy u))]
    exact hpt u
  calc ∫ u in closedBox K yL yR,
          |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
            wallBlockWeight ha hN Δ₀ y u
      ≤ ∫ u in closedBox K yL yR,
          ((K : ℝ) * (M_φ / Δ₀) * C_wall) *
            S.indicator (condBlockWeightReal ha hN y) u :=
        setIntegral_mono_on hlhs_int hrhs_int (measurableSet_closedBox K yL yR)
          fun u _ ↦ hpt u
    _ = ((K : ℝ) * (M_φ / Δ₀) * C_wall) *
          ∫ u in closedBox K yL yR, S.indicator (condBlockWeightReal ha hN y) u :=
        integral_const_mul _ _
    _ = ((K : ℝ) * (M_φ / Δ₀) * C_wall) *
          ∫ u in closedBox K yL yR ∩ S, condBlockWeightReal ha hN y u := by
        rw [setIntegral_indicator hS_open.measurableSet]
    _ = (K : ℝ) * (M_φ / Δ₀) * C_wall * (condBlockZ ha hN y).toReal *
          (goeCondBlockMeasure ha hN y).real S := by
        have hratio := goeCondBlockMeasure_real_eq_div_setIntegral ha hN hy le_rfl le_rfl
          hS_open.measurableSet
        have hZeq := condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl le_rfl
        obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy
        have hZ_rpos : 0 < (condBlockZ ha hN y).toReal := ENNReal.toReal_pos hZp.ne' hZn
        rw [hratio, ← hZeq]
        dsimp only [yL, yR]
        field_simp [hZ_rpos.ne']


end ProbabilityTheory
