module

public import PaperLib.MeasureTheory.Covering.StrongDifferentiation.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bohr–Saks Hyperbolic Rectangle Fans and Saks's Divergence Theorem

This module constructs discrete Bohr–Saks hyperbolic rectangle fans and establishes Saks's
divergence theorem showing that the planar Zygmund space `L(1 + log⁺ L)(ℝ²)` is optimal among all
planar Orlicz classes for strong differentiation with respect to
`PaperLib.MeasureTheory.allAxisRects`:

1. **Bohr–Saks hyperbolic rectangle fans**: individual fan rectangles
   `PaperLib.MeasureTheory.bohrSaksRect` and their finite union
   `PaperLib.MeasureTheory.bohrSaksFan`, exact area amplification
   `PaperLib.MeasureTheory.volume_real_bohrSaksFan` (`((M + 1) / 2) * 2 ^ (M - 1) * δ ^ 2` via
   dyadic lattice strip decomposition), and uniform corner-spike integral averages
   `PaperLib.MeasureTheory.rectAvg_corner_bohrSaksRect` and
   `PaperLib.MeasureTheory.exists_bohrSaksRect_rectAvg_eq`.
2. **Pointwise-everywhere amplified rectangle covering**:
   `PaperLib.MeasureTheory.exists_amplified_rect_spike` combines discrete anisotropic grid
   translation averaging with `2 * M`-stage measure halving to produce, for any
   `P₀ ∈ allAxisRects`, `2 ≤ M`, `1 ≤ A`, and `0 < η`, a finite-measure Borel set `W` with
   `volume.real W ≤ 11 * volume.real P₀ / ((M + 1) * 2 ^ (M - 1))` whose indicator of height
   `A * 2 ^ (M - 1)` achieves rectangle average `≥ A` on some rectangle in `allAxisRects` of
   diameter `< η` containing `z` at *every* point `z ∈ P₀`.
3. **Saks's divergence theorem**: for any monotone profile `Φ : ℝ → ℝ` on `[0, ∞)` satisfying
   `Φ 0 = 0` and `Φ t / (t * log t) → 0` as `t → ∞`,
   `PaperLib.MeasureTheory.exists_memPlanarOrlicz_rectOscillation_eq_top` constructs a nonnegative
   Borel measurable function `f₀ ∈ L¹(ℝ²) ∩ Φ(L)(ℝ²)` with `rectOscillation allAxisRects f₀ z = ⊤`
   at every `z ∈ ℝ × ℝ` (hence `f₀ ∉ rectDiffClass allAxisRects`), and under `Φ(t) → 0` as
   `t → 0⁺` (automatic when `Φ` is convex on `[0, ∞)`, proved in
   `PaperLib.MeasureTheory.tendsto_nhdsWithin_Ioi_zero_of_convexOn`),
   `PaperLib.MeasureTheory.exists_pos_memPlanarOrlicz_rectOscillation_eq_top` constructs a strictly
   positive witness `f : ℝ × ℝ → (0, ∞)` with the same properties.

## Main declarations

* `PaperLib.MeasureTheory.bohrSaksRect`, `PaperLib.MeasureTheory.volume_real_bohrSaksRect`,
  `PaperLib.MeasureTheory.diam_bohrSaksRect_le`, `PaperLib.MeasureTheory.bohrSaksFan`,
  `PaperLib.MeasureTheory.volume_real_bohrSaksFan`,
  `PaperLib.MeasureTheory.rectAvg_corner_bohrSaksRect`,
  `PaperLib.MeasureTheory.exists_bohrSaksRect_rectAvg_eq`.
* `PaperLib.MeasureTheory.exists_amplified_rect_spike`.
* `PaperLib.MeasureTheory.exists_memPlanarOrlicz_rectOscillation_eq_top`,
  `PaperLib.MeasureTheory.exists_memPlanarOrlicz_notMem_rectDiffClass`,
  `PaperLib.MeasureTheory.tendsto_nhdsWithin_Ioi_zero_of_convexOn`,
  `PaperLib.MeasureTheory.exists_pos_memPlanarOrlicz_rectOscillation_eq_top`,
  `PaperLib.MeasureTheory.exists_pos_memPlanarOrlicz_rectOscillation_eq_top_of_convexOn`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Section 1: Bohr–Saks Hyperbolic Rectangle Fans -/

section BohrSaksFan

/-- Elementary anisotropic half-open lattice cell
`[a + p.1 * δ₁, a + (p.1 + 1) * δ₁) × [c + p.2 * δ₂, c + (p.2 + 1) * δ₂)`. -/
private def gridCell (a δ₁ c δ₂ : ℝ) (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  axisRect (a + (p.1 : ℝ) * δ₁) (a + ((p.1 : ℝ) + 1) * δ₁)
    (c + (p.2 : ℝ) * δ₂) (c + ((p.2 : ℝ) + 1) * δ₂)

private lemma measurableSet_gridCell (a δ₁ c δ₂ : ℝ) (p : ℤ × ℤ) :
    MeasurableSet (gridCell a δ₁ c δ₂ p) :=
  measurableSet_axisRect _ _ _ _

private lemma gridCell_mem_allAxisRects {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (p : ℤ × ℤ) : gridCell a δ₁ c δ₂ p ∈ allAxisRects :=
  axisRect_mem_allAxisRects (by linarith) (by linarith)

private lemma volume_real_gridCell {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (p : ℤ × ℤ) : volume.real (gridCell a δ₁ c δ₂ p) = δ₁ * δ₂ := by
  rw [gridCell, volume_real_axisRect (by linarith) (by linarith)]; ring

private lemma diam_gridCell {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (p : ℤ × ℤ) :
    Metric.diam (gridCell a δ₁ c δ₂ p) = max δ₁ δ₂ := by
  rw [gridCell, diam_axisRect (by linarith) (by linarith)]; congr 1 <;> ring

private lemma disjoint_gridCell {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {p q : ℤ × ℤ} (hpq : p ≠ q) :
    Disjoint (gridCell a δ₁ c δ₂ p) (gridCell a δ₁ c δ₂ q) := by
  rw [Set.disjoint_left]
  intro z hzp hzq
  rw [gridCell, mem_axisRect_iff] at hzp hzq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hle : ((p.2 : ℝ) + 1) ≤ (q.2 : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      linarith [hzp.2.2, hzq.2.1, mul_le_mul_of_nonneg_right hle hδ₂.le]
    · have hle : ((q.2 : ℝ) + 1) ≤ (p.2 : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
      linarith [hzq.2.2, hzp.2.1, mul_le_mul_of_nonneg_right hle hδ₂.le]
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hle : ((p.1 : ℝ) + 1) ≤ (q.1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      linarith [hzp.1.2, hzq.1.1, mul_le_mul_of_nonneg_right hle hδ₁.le]
    · have hle : ((q.1 : ℝ) + 1) ≤ (p.1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
      linarith [hzq.1.2, hzp.1.1, mul_le_mul_of_nonneg_right hle hδ₁.le]

private lemma Ico_eq_biUnion_range {a δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Set.Ico a (a + (m : ℝ) * δ) =
      ⋃ i ∈ Finset.range m, Set.Ico (a + (i : ℝ) * δ) (a + ((i : ℝ) + 1) * δ) := by
  ext x
  simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxm⟩
    let i : ℕ := ⌊(x - a) / δ⌋₊
    have hdiv0 : 0 ≤ (x - a) / δ := div_nonneg (sub_nonneg.2 hax) hδ.le
    have hi_lt : i < m := (Nat.floor_lt hdiv0).2 ((div_lt_iff₀ hδ).2 (by linarith))
    have hi_le : (i : ℝ) * δ ≤ x - a := (le_div_iff₀ hδ).1 (Nat.floor_le hdiv0)
    have hlt_i1 : x - a < ((i : ℝ) + 1) * δ :=
      (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((x - a) / δ))
    exact ⟨i, hi_lt, by linarith, by linarith⟩
  · rintro ⟨i, hi_lt, h1, h2⟩
    have hi0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ.le
    have hi1 : ((i : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi_lt
    exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_right hi1 hδ.le]⟩

private lemma axisRect_eq_biUnion_gridCell {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (p : ℤ × ℤ) (m₁ m₂ : ℕ) :
    axisRect (a + (p.1 : ℝ) * δ₁) (a + ((p.1 : ℝ) + (m₁ : ℝ)) * δ₁)
        (c + (p.2 : ℝ) * δ₂) (c + ((p.2 : ℝ) + (m₂ : ℝ)) * δ₂) =
      ⋃ u ∈ Finset.range m₁ ×ˢ Finset.range m₂,
        gridCell a δ₁ c δ₂ (p.1 + (u.1 : ℤ), p.2 + (u.2 : ℤ)) := by
  have h1 : a + ((p.1 : ℝ) + (m₁ : ℝ)) * δ₁ = (a + (p.1 : ℝ) * δ₁) + (m₁ : ℝ) * δ₁ := by ring
  have h2 : c + ((p.2 : ℝ) + (m₂ : ℝ)) * δ₂ = (c + (p.2 : ℝ) * δ₂) + (m₂ : ℝ) * δ₂ := by ring
  rw [axisRect_def, h1, h2, Ico_eq_biUnion_range hδ₁ m₁, Ico_eq_biUnion_range hδ₂ m₂]
  ext z
  simp only [Set.mem_prod, Set.mem_iUnion, Finset.mem_product, Finset.mem_range, Prod.exists,
    gridCell, mem_axisRect_iff, Int.cast_add, Int.cast_natCast]
  constructor
  · rintro ⟨⟨i, hi, hzi⟩, ⟨l, hl, hzl⟩⟩
    exact ⟨i, l, ⟨hi, hl⟩, ⟨by linarith [hzi.1], by linarith [hzi.2]⟩,
      by linarith [hzl.1], by linarith [hzl.2]⟩
  · rintro ⟨i, l, ⟨hi, hl⟩, hz1, hz2⟩
    exact ⟨⟨i, hi, by linarith [hz1.1], by linarith [hz1.2]⟩,
      ⟨l, hl, by linarith [hz2.1], by linarith [hz2.2]⟩⟩

private lemma axisRect_eq_biUnion_div {a b c d : ℝ} (hab : a < b) (hcd : c < d) {K : ℕ}
    (hK : 0 < (K : ℝ)) :
    axisRect a b c d =
      ⋃ u ∈ Finset.range K ×ˢ Finset.range K,
        gridCell a ((b - a) / (K : ℝ)) c ((d - c) / (K : ℝ)) (u.1, u.2) := by
  have hb_eq : a + (K : ℝ) * ((b - a) / (K : ℝ)) = b := by simp [mul_div_cancel₀ _ hK.ne']
  have hd_eq : c + (K : ℝ) * ((d - c) / (K : ℝ)) = d := by simp [mul_div_cancel₀ _ hK.ne']
  have hgrid := axisRect_eq_biUnion_gridCell (div_pos (sub_pos.2 hab) hK)
    (div_pos (sub_pos.2 hcd) hK) (0, 0) K K (a := a) (c := c)
  dsimp only at hgrid
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at hgrid
  rwa [hb_eq, hd_eq] at hgrid

/-- Discrete unit-lattice Bohr–Saks fan `⋃_{j < M} {0, ..., 2^j - 1} × {0, ..., 2^{M-1-j} - 1}`. -/
private def discreteFan (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range M).biUnion fun j ↦ Finset.range (2 ^ j) ×ˢ Finset.range (2 ^ (M - 1 - j))

private lemma card_discreteFan_le (M : ℕ) : (discreteFan M).card ≤ (2 ^ (M - 1)) ^ 2 := by
  have hsub : discreteFan M ⊆ Finset.range (2 ^ (M - 1)) ×ˢ Finset.range (2 ^ (M - 1)) := by
    intro ⟨u₁, u₂⟩ hu
    simp only [discreteFan, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product] at hu ⊢
    rcases hu with ⟨j, hj, hu₁, hu₂⟩
    exact ⟨lt_of_lt_of_le hu₁ (Nat.pow_le_pow_right (by decide) (by omega)),
      lt_of_lt_of_le hu₂ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩
  exact (Finset.card_le_card hsub).trans_eq (by simp [sq])

private lemma two_mul_card_discreteFan {M : ℕ} (hM : 1 ≤ M) :
    2 * (discreteFan M).card = (M + 1) * 2 ^ (M - 1) := by
  let strip0 : Finset (ℕ × ℕ) := Finset.Ico 0 1 ×ˢ Finset.range (2 ^ (M - 1))
  let strip : ℕ → Finset (ℕ × ℕ) := fun j ↦
    Finset.Ico (2 ^ (j - 1)) (2 ^ j) ×ˢ Finset.range (2 ^ (M - 1 - j))
  have hdecomp : discreteFan M = strip0 ∪ (Finset.Ico 1 M).biUnion strip := by
    ext ⟨u₁, u₂⟩
    simp only [discreteFan, strip0, strip, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_union, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, hu₁, hu₂⟩
      by_cases hu0 : u₁ = 0
      · exact Or.inl ⟨⟨Nat.zero_le _, by omega⟩,
          lt_of_lt_of_le hu₂ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩
      · let j : ℕ := Nat.log 2 u₁ + 1
        have hj_le_k : j ≤ k := Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hu0).2 hu₁)
        refine Or.inr ⟨j, ⟨by omega, lt_of_le_of_lt hj_le_k hk⟩,
          ⟨by simpa [j] using Nat.pow_log_le_self 2 hu0, Nat.lt_pow_succ_log_self (by decide) u₁⟩,
          lt_of_lt_of_le hu₂ (Nat.pow_le_pow_right (by decide) (by omega))⟩
    · rintro (⟨⟨_, hu₁⟩, hu₂⟩ | ⟨j, ⟨_, hjM⟩, ⟨_, hu₁⟩, hu₂⟩)
      · exact ⟨0, hM, by simpa using hu₁, by simpa using hu₂⟩
      · exact ⟨j, hjM, hu₁, hu₂⟩
  have hdisj0 : Disjoint strip0 ((Finset.Ico 1 M).biUnion strip) := by
    rw [Finset.disjoint_left]
    intro ⟨u₁, u₂⟩ h0 h1
    simp only [strip0, strip, Finset.mem_product, Finset.mem_Ico, Finset.mem_biUnion] at h0 h1
    rcases h1 with ⟨j, _, ⟨hpow, _⟩, _⟩
    have : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
    omega
  have hdisj_strips : Set.PairwiseDisjoint (Finset.Ico 1 M : Set ℕ) strip := by
    intro j₁ _ j₂ _ hjne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨u₁, u₂⟩ hu1 hu2
    simp only [strip, Finset.mem_product, Finset.mem_Ico] at hu1 hu2
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have : 2 ^ j₁ ≤ 2 ^ (j₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ j₂ ≤ 2 ^ (j₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  rw [hdecomp, Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hdisj_strips]
  have hcard0 : strip0.card = 2 ^ (M - 1) := by simp [strip0]
  rw [hcard0, Nat.mul_add, Finset.mul_sum]
  have hstrip_card : ∀ j ∈ Finset.Ico 1 M, 2 * (strip j).card = 2 ^ (M - 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp only [strip, Finset.card_product, Nat.card_Ico, Finset.card_range]
    have hpow : 2 ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hj.1, Nat.pow_succ, Nat.mul_comm]
    have hsub : 2 ^ j - 2 ^ (j - 1) = 2 ^ (j - 1) := by omega
    calc
      2 * ((2 ^ j - 2 ^ (j - 1)) * 2 ^ (M - 1 - j))
          = 2 ^ j * 2 ^ (M - 1 - j) := by rw [hsub, ← Nat.mul_assoc, ← hpow]
      _ = 2 ^ (M - 1) := by rw [← Nat.pow_add]; congr 1; omega
  rw [Finset.sum_congr rfl hstrip_card, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
    ← Nat.add_mul]
  congr 1; omega

private lemma card_discreteFan_real {M : ℕ} (hM : 1 ≤ M) :
    ((discreteFan M).card : ℝ) = ((M : ℝ) + 1) / 2 * (2 : ℝ) ^ (M - 1) := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_card_discreteFan hM)
  push_cast at h; linarith

/-- Indicator integral average formula when a measurable subset `Q` lies inside `R`. -/
private lemma rectAvg_indicator_eq {Q R : Set (ℝ × ℝ)} (hQ : MeasurableSet Q) (hQR : Q ⊆ R)
    (c : ℝ) :
    rectAvg (Q.indicator fun _ ↦ c) R = (volume.real R)⁻¹ * (volume.real Q * c) := by
  rw [rectAvg_apply, setIntegral_indicator hQ, Set.inter_eq_self_of_subset_right hQR,
    setIntegral_const, smul_eq_mul]

/-- Monotonicity of `rectAvg` for nonnegative indicator spikes over `R ∈ allAxisRects`. -/
private lemma rectAvg_indicator_mono {W₁ W₂ R : Set (ℝ × ℝ)} (hW₁ : MeasurableSet W₁)
    (hW₂ : MeasurableSet W₂) (hR : R ∈ allAxisRects) (hsub : W₁ ⊆ W₂) {c : ℝ} (hc : 0 ≤ c) :
    rectAvg (W₁.indicator fun _ ↦ c) R ≤ rectAvg (W₂.indicator fun _ ↦ c) R := by
  rw [rectAvg_apply, rectAvg_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (volume_real_pos_of_mem_allAxisRects hR).le)
  have hfinR : volume R < ⊤ := volume_lt_top_of_mem_allAxisRects hR
  exact setIntegral_mono_on ((integrableOn_const hfinR.ne).indicator hW₁)
    ((integrableOn_const hfinR.ne).indicator hW₂) (measurableSet_of_mem_allAxisRects hR)
    fun z _ ↦ Set.indicator_le_indicator_of_subset hsub (fun _ ↦ hc) z

private lemma le_rectAvg_indicator_of_subset {Q W R : Set (ℝ × ℝ)} (hQ : MeasurableSet Q)
    (hW : MeasurableSet W) (hR : R ∈ allAxisRects) (hQR : Q ⊆ R) (hQW : Q ⊆ W) {c : ℝ}
    (hc : 0 ≤ c) :
    (volume.real R)⁻¹ * (volume.real Q * c) ≤ rectAvg (W.indicator fun _ ↦ c) R := by
  rw [← rectAvg_indicator_eq hQ hQR c]
  exact rectAvg_indicator_mono hQ hW hR hQW hc

/-- The `j`-th Bohr–Saks hyperbolic fan rectangle
`[z₀.1, z₀.1 + 2^j * δ) × [z₀.2, z₀.2 + 2^(M - 1 - j) * δ)` anchored at `z₀ ∈ ℝ × ℝ`. -/
def bohrSaksRect (z₀ : ℝ × ℝ) (δ : ℝ) (M j : ℕ) : Set (ℝ × ℝ) :=
  axisRect z₀.1 (z₀.1 + (2 : ℝ) ^ j * δ) z₀.2 (z₀.2 + (2 : ℝ) ^ (M - 1 - j) * δ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.bohrSaksRect`. -/
theorem bohrSaksRect_def (z₀ : ℝ × ℝ) (δ : ℝ) (M j : ℕ) :
    bohrSaksRect z₀ δ M j =
      axisRect z₀.1 (z₀.1 + (2 : ℝ) ^ j * δ) z₀.2 (z₀.2 + (2 : ℝ) ^ (M - 1 - j) * δ) :=
  (rfl)

/-- Every Bohr–Saks fan rectangle is Borel measurable. -/
theorem measurableSet_bohrSaksRect (z₀ : ℝ × ℝ) (δ : ℝ) (M j : ℕ) :
    MeasurableSet (bohrSaksRect z₀ δ M j) :=
  measurableSet_axisRect _ _ _ _

/-- For `0 < δ`, every Bohr–Saks fan rectangle belongs to `allAxisRects`. -/
theorem bohrSaksRect_mem_allAxisRects (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) (M j : ℕ) :
    bohrSaksRect z₀ δ M j ∈ allAxisRects :=
  axisRect_mem_allAxisRects (lt_add_of_pos_right z₀.1 (by positivity))
    (lt_add_of_pos_right z₀.2 (by positivity))

/-- The corner square `[z₀.1, z₀.1 + δ) × [z₀.2, z₀.2 + δ)` is contained in every Bohr–Saks fan
rectangle for `0 ≤ δ`. -/
theorem corner_subset_bohrSaksRect (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (M j : ℕ) :
    axisRect z₀.1 (z₀.1 + δ) z₀.2 (z₀.2 + δ) ⊆ bohrSaksRect z₀ δ M j := by
  intro z hz
  rw [bohrSaksRect_def]
  rw [mem_axisRect_iff] at hz ⊢
  have h1 : 1 * δ ≤ (2 : ℝ) ^ j * δ :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hδ
  have h2 : 1 * δ ≤ (2 : ℝ) ^ (M - 1 - j) * δ :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hδ
  exact ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2.1, by linarith [hz.2.2]⟩

/-- Every Bohr–Saks fan rectangle with `j < M` and `0 ≤ δ` lies inside the ambient square of side
length `2 ^ (M - 1) * δ`. -/
theorem bohrSaksRect_subset (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M j : ℕ} (hj : j < M) :
    bohrSaksRect z₀ δ M j ⊆
      axisRect z₀.1 (z₀.1 + (2 : ℝ) ^ (M - 1) * δ) z₀.2 (z₀.2 + (2 : ℝ) ^ (M - 1) * δ) := by
  intro z hz
  rw [bohrSaksRect_def] at hz
  rw [mem_axisRect_iff] at hz ⊢
  have h1 : (2 : ℝ) ^ j * δ ≤ (2 : ℝ) ^ (M - 1) * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_sub_one_of_lt hj)) hδ
  have h2 : (2 : ℝ) ^ (M - 1 - j) * δ ≤ (2 : ℝ) ^ (M - 1) * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) hδ
  exact ⟨⟨hz.1.1, hz.1.2.trans_le (by linarith)⟩, hz.2.1, hz.2.2.trans_le (by linarith)⟩

/-- Real planar Lebesgue measure of `bohrSaksRect z₀ δ M j` for `0 ≤ δ` and `j < M`. -/
@[simp]
theorem volume_real_bohrSaksRect (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M j : ℕ} (hj : j < M) :
    volume.real (bohrSaksRect z₀ δ M j) = (2 : ℝ) ^ (M - 1) * δ ^ 2 := by
  have h1 : 0 ≤ (2 : ℝ) ^ j * δ := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ (M - 1 - j) * δ := by positivity
  rw [bohrSaksRect_def, volume_real_axisRect (by linarith) (by linarith)]
  calc
    (z₀.1 + (2 : ℝ) ^ j * δ - z₀.1) * (z₀.2 + (2 : ℝ) ^ (M - 1 - j) * δ - z₀.2)
        = ((2 : ℝ) ^ j * (2 : ℝ) ^ (M - 1 - j)) * δ ^ 2 := by ring
    _ = (2 : ℝ) ^ (M - 1) * δ ^ 2 := by rw [← pow_add, show j + (M - 1 - j) = M - 1 by omega]

/-- Metric diameter bound on `bohrSaksRect z₀ δ M j` for `0 ≤ δ` and `j < M`. -/
theorem diam_bohrSaksRect_le (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M j : ℕ} (hj : j < M) :
    Metric.diam (bohrSaksRect z₀ δ M j) ≤ (2 : ℝ) ^ (M - 1) * δ := by
  have h1 : 0 ≤ (2 : ℝ) ^ j * δ := by positivity
  rw [bohrSaksRect_def]
  refine (diam_axisRect_le_max (.inl (by linarith))).trans ?_
  have hb1 : (2 : ℝ) ^ j * δ ≤ (2 : ℝ) ^ (M - 1) * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_sub_one_of_lt hj)) hδ
  have hb2 : (2 : ℝ) ^ (M - 1 - j) * δ ≤ (2 : ℝ) ^ (M - 1) * δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) hδ
  exact max_le (by linarith) (by linarith)

/-- The discrete Bohr–Saks hyperbolic rectangle fan `⋃_{0 ≤ j < M} bohrSaksRect z₀ δ M j`. -/
def bohrSaksFan (z₀ : ℝ × ℝ) (δ : ℝ) (M : ℕ) : Set (ℝ × ℝ) :=
  ⋃ j ∈ Finset.range M, bohrSaksRect z₀ δ M j

/-- Definitional unfolding of `PaperLib.MeasureTheory.bohrSaksFan`. -/
theorem bohrSaksFan_def (z₀ : ℝ × ℝ) (δ : ℝ) (M : ℕ) :
    bohrSaksFan z₀ δ M = ⋃ j ∈ Finset.range M, bohrSaksRect z₀ δ M j :=
  (rfl)

@[grind =]
theorem mem_bohrSaksFan_iff {z₀ z : ℝ × ℝ} {δ : ℝ} {M : ℕ} :
    z ∈ bohrSaksFan z₀ δ M ↔ ∃ j < M, z ∈ bohrSaksRect z₀ δ M j := by
  simp [bohrSaksFan_def]

/-- Every Bohr–Saks hyperbolic fan is Borel measurable. -/
theorem measurableSet_bohrSaksFan (z₀ : ℝ × ℝ) (δ : ℝ) (M : ℕ) :
    MeasurableSet (bohrSaksFan z₀ δ M) :=
  Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_bohrSaksRect z₀ δ M j

/-- Every Bohr–Saks hyperbolic fan with `0 ≤ δ` lies inside the square of side `2 ^ (M - 1) * δ`. -/
theorem bohrSaksFan_subset (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ) :
    bohrSaksFan z₀ δ M ⊆
      axisRect z₀.1 (z₀.1 + (2 : ℝ) ^ (M - 1) * δ) z₀.2 (z₀.2 + (2 : ℝ) ^ (M - 1) * δ) := by
  intro z hz
  obtain ⟨j, hj, hzj⟩ := mem_bohrSaksFan_iff.1 hz
  exact bohrSaksRect_subset z₀ hδ hj hzj

/-- Every Bohr–Saks hyperbolic fan has finite planar Lebesgue measure. -/
theorem volume_bohrSaksFan_lt_top (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (M : ℕ) :
    volume (bohrSaksFan z₀ δ M) < ⊤ :=
  (measure_mono (bohrSaksFan_subset z₀ hδ M)).trans_lt (volume_axisRect_lt_top _ _ _ _)

/-- Exact planar Lebesgue measure of the Bohr–Saks hyperbolic rectangle fan:
`volume.real (bohrSaksFan z₀ δ M) = ((M + 1) / 2) * 2 ^ (M - 1) * δ ^ 2` for `0 < δ` and `1 ≤ M`. -/
theorem volume_real_bohrSaksFan (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : 1 ≤ M) :
    volume.real (bohrSaksFan z₀ δ M) = ((M : ℝ) + 1) / 2 * (2 : ℝ) ^ (M - 1) * δ ^ 2 := by
  let cell : ℕ × ℕ → Set (ℝ × ℝ) := fun u ↦ gridCell z₀.1 δ z₀.2 δ (u.1, u.2)
  have hfan_eq : bohrSaksFan z₀ δ M = ⋃ u ∈ discreteFan M, cell u := by
    ext z
    simp only [bohrSaksFan_def, discreteFan, Set.mem_iUnion, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_product, Prod.exists, cell]
    constructor
    · rintro ⟨j, hj, hzj⟩
      have hrect := axisRect_eq_biUnion_gridCell hδ hδ (0, 0) (2 ^ j) (2 ^ (M - 1 - j))
        (a := z₀.1) (c := z₀.2)
      simp only [Int.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_pow, Nat.cast_ofNat] at hrect
      rw [bohrSaksRect_def, hrect] at hzj
      simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, Prod.exists] at hzj
      rcases hzj with ⟨u₁, u₂, ⟨hu₁, hu₂⟩, hzu⟩
      exact ⟨u₁, u₂, ⟨j, hj, hu₁, hu₂⟩, hzu⟩
    · rintro ⟨u₁, u₂, ⟨j, hj, hu₁, hu₂⟩, hzu⟩
      refine ⟨j, hj, ?_⟩
      have hrect := axisRect_eq_biUnion_gridCell hδ hδ (0, 0) (2 ^ j) (2 ^ (M - 1 - j))
        (a := z₀.1) (c := z₀.2)
      simp only [Int.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_pow, Nat.cast_ofNat] at hrect
      rw [bohrSaksRect_def, hrect]
      exact Set.mem_biUnion (x := (u₁, u₂))
        (Finset.mem_product.2 ⟨Finset.mem_range.2 hu₁, Finset.mem_range.2 hu₂⟩) hzu
  have hdisj : Set.PairwiseDisjoint (discreteFan M : Set (ℕ × ℕ)) cell := by
    intro u _ v _ huv
    refine disjoint_gridCell hδ hδ fun heq ↦ huv ?_
    exact Prod.ext (Int.ofNat.inj (Prod.mk.inj heq).1) (Int.ofNat.inj (Prod.mk.inj heq).2)
  rw [hfan_eq, measureReal_biUnion_finset hdisj (fun u _ ↦ measurableSet_gridCell _ _ _ _ _)
    (fun u _ ↦ (volume_axisRect_lt_top _ _ _ _).ne)]
  have hcell_vol : ∀ u ∈ discreteFan M, volume.real (cell u) = δ ^ 2 :=
    fun u _ ↦ by simpa [cell, sq] using volume_real_gridCell hδ.le hδ.le (u.1, u.2)
  rw [Finset.sum_congr rfl hcell_vol, Finset.sum_const, nsmul_eq_mul, card_discreteFan_real hM]

/-- Uniform average `A` of the corner-square indicator of height `A * 2 ^ (M - 1)` over every
rectangle `bohrSaksRect z₀ δ M j` (`j < M`, `0 < δ`). -/
theorem rectAvg_corner_bohrSaksRect (z₀ : ℝ × ℝ) {δ : ℝ} (hδ : 0 < δ) {M j : ℕ}
    (hj : j < M) (A : ℝ) :
    rectAvg ((axisRect z₀.1 (z₀.1 + δ) z₀.2 (z₀.2 + δ)).indicator
      (fun _ ↦ A * (2 : ℝ) ^ (M - 1))) (bohrSaksRect z₀ δ M j) = A := by
  rw [rectAvg_indicator_eq (measurableSet_axisRect _ _ _ _)
      (corner_subset_bohrSaksRect z₀ hδ.le M j),
    volume_real_bohrSaksRect z₀ hδ.le hj, volume_real_axisRect (by linarith) (by linarith)]
  have hpow_ne : (2 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hδ_ne : δ ≠ 0 := hδ.ne'
  field_simp [hpow_ne, hδ_ne]; ring

/-- Every point `z ∈ bohrSaksFan z₀ δ M` (`0 < δ`) belongs to a fan rectangle in `allAxisRects` of
diameter `≤ 2 ^ (M - 1) * δ` on which the corner-square spike of height `A * 2 ^ (M - 1)` has
integral average equal to `A`. -/
theorem exists_bohrSaksRect_rectAvg_eq {z₀ z : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (A : ℝ)
    (hz : z ∈ bohrSaksFan z₀ δ M) :
    ∃ j < M, bohrSaksRect z₀ δ M j ∈ allAxisRects ∧
      z ∈ bohrSaksRect z₀ δ M j ∧
      Metric.diam (bohrSaksRect z₀ δ M j) ≤ (2 : ℝ) ^ (M - 1) * δ ∧
      rectAvg ((axisRect z₀.1 (z₀.1 + δ) z₀.2 (z₀.2 + δ)).indicator
        (fun _ ↦ A * (2 : ℝ) ^ (M - 1))) (bohrSaksRect z₀ δ M j) = A := by
  obtain ⟨j, hj, hzj⟩ := mem_bohrSaksFan_iff.1 hz
  exact ⟨j, hj, bohrSaksRect_mem_allAxisRects z₀ hδ M j, hzj, diam_bohrSaksRect_le z₀ hδ.le hj,
    rectAvg_corner_bohrSaksRect z₀ hδ hj A⟩

end BohrSaksFan

/-! ### Section 2: Discrete Grid Translation Averaging and Amplified Rectangle Covering -/

section AmplifiedCovering

/-- Anisotropic grid Bohr–Saks rectangle anchored at lattice point `p ∈ ℤ × ℤ`. -/
private def anisoFanRect (a δ₁ c δ₂ : ℝ) (M : ℕ) (p : ℤ × ℤ) (j : ℕ) : Set (ℝ × ℝ) :=
  axisRect (a + (p.1 : ℝ) * δ₁) (a + ((p.1 : ℝ) + (2 : ℝ) ^ j) * δ₁)
    (c + (p.2 : ℝ) * δ₂) (c + ((p.2 : ℝ) + (2 : ℝ) ^ (M - 1 - j)) * δ₂)

private lemma anisoFanRect_mem_allAxisRects {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (M : ℕ) (p : ℤ × ℤ) (j : ℕ) : anisoFanRect a δ₁ c δ₂ M p j ∈ allAxisRects := by
  have h1 : 0 < (2 : ℝ) ^ j * δ₁ := by positivity
  have h2 : 0 < (2 : ℝ) ^ (M - 1 - j) * δ₂ := by positivity
  exact axisRect_mem_allAxisRects (by linarith) (by linarith)

private lemma volume_real_anisoFanRect {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {M j : ℕ} (hj : j < M) (p : ℤ × ℤ) :
    volume.real (anisoFanRect a δ₁ c δ₂ M p j) = (2 : ℝ) ^ (M - 1) * (δ₁ * δ₂) := by
  have h1 : 0 ≤ (2 : ℝ) ^ j * δ₁ := by positivity
  have h2 : 0 ≤ (2 : ℝ) ^ (M - 1 - j) * δ₂ := by positivity
  rw [anisoFanRect, volume_real_axisRect (by linarith) (by linarith)]
  calc
    (a + ((p.1 : ℝ) + (2 : ℝ) ^ j) * δ₁ - (a + (p.1 : ℝ) * δ₁)) *
        (c + ((p.2 : ℝ) + (2 : ℝ) ^ (M - 1 - j)) * δ₂ - (c + (p.2 : ℝ) * δ₂))
        = ((2 : ℝ) ^ j * (2 : ℝ) ^ (M - 1 - j)) * (δ₁ * δ₂) := by ring
    _ = (2 : ℝ) ^ (M - 1) * (δ₁ * δ₂) := by rw [← pow_add, show j + (M - 1 - j) = M - 1 by omega]

private lemma diam_anisoFanRect_le {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {M j : ℕ} (hj : j < M) (p : ℤ × ℤ) :
    Metric.diam (anisoFanRect a δ₁ c δ₂ M p j) ≤
      max ((2 : ℝ) ^ (M - 1) * δ₁) ((2 : ℝ) ^ (M - 1) * δ₂) := by
  have h1 : 0 ≤ (2 : ℝ) ^ j * δ₁ := by positivity
  rw [anisoFanRect]
  refine (diam_axisRect_le_max (.inl (by linarith))).trans ?_
  have hb1 : (2 : ℝ) ^ j * δ₁ ≤ (2 : ℝ) ^ (M - 1) * δ₁ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_sub_one_of_lt hj)) hδ₁
  have hb2 : (2 : ℝ) ^ (M - 1 - j) * δ₂ ≤ (2 : ℝ) ^ (M - 1) * δ₂ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) hδ₂
  exact max_le ((by linarith : _ ≤ (2 : ℝ) ^ j * δ₁).trans (hb1.trans (le_max_left _ _)))
    ((by linarith : _ ≤ (2 : ℝ) ^ (M - 1 - j) * δ₂).trans (hb2.trans (le_max_right _ _)))

private lemma gridCell_subset_anisoFanRect {a δ₁ c δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (M : ℕ) (p : ℤ × ℤ) (j : ℕ) {u₁ u₂ : ℕ} (hu₁ : u₁ < 2 ^ j) (hu₂ : u₂ < 2 ^ (M - 1 - j)) :
    gridCell a δ₁ c δ₂ (p.1 + (u₁ : ℤ), p.2 + (u₂ : ℤ)) ⊆ anisoFanRect a δ₁ c δ₂ M p j := by
  intro z hz
  rw [gridCell, mem_axisRect_iff] at hz
  rw [anisoFanRect, mem_axisRect_iff]
  simp only [Int.cast_add, Int.cast_natCast] at hz
  have h0_1 : 0 ≤ (u₁ : ℝ) * δ₁ := mul_nonneg (Nat.cast_nonneg u₁) hδ₁
  have h0_2 : 0 ≤ (u₂ : ℝ) * δ₂ := mul_nonneg (Nat.cast_nonneg u₂) hδ₂
  have h1_le : ((u₁ : ℝ) + 1) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.succ_le_of_lt hu₁
  have h2_le : ((u₂ : ℝ) + 1) ≤ (2 : ℝ) ^ (M - 1 - j) := by exact_mod_cast Nat.succ_le_of_lt hu₂
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2, mul_le_mul_of_nonneg_right h1_le hδ₁]⟩,
    by linarith [hz.2.1], by linarith [hz.2.2, mul_le_mul_of_nonneg_right h2_le hδ₂]⟩

/-- Discrete lattice fan viewed in `ℤ × ℤ`. -/
private def discreteFanZ (M : ℕ) : Finset (ℤ × ℤ) :=
  (discreteFan M).map
    ⟨fun u ↦ ((u.1 : ℤ), (u.2 : ℤ)), fun _ _ h ↦
      Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Int.ofNat.inj (Prod.mk.inj h).2)⟩

private lemma card_discreteFanZ (M : ℕ) : (discreteFanZ M).card = (discreteFan M).card :=
  Finset.card_map _

private lemma mem_discreteFanZ_bounds {M : ℕ} {u : ℤ × ℤ} (hu : u ∈ discreteFanZ M) :
    (0 ≤ u.1 ∧ u.1 < (2 ^ (M - 1) : ℕ)) ∧ 0 ≤ u.2 ∧ u.2 < (2 ^ (M - 1) : ℕ) := by
  rw [discreteFanZ, Finset.mem_map] at hu
  rcases hu with ⟨⟨u₁, u₂⟩, huM, rfl⟩
  simp only [discreteFan, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product] at huM
  rcases huM with ⟨j, hj, hu₁, hu₂⟩
  have h1 : u₁ < 2 ^ (M - 1) := lt_of_lt_of_le hu₁ (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : u₂ < 2 ^ (M - 1) :=
    lt_of_lt_of_le hu₂ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  change (0 ≤ (u₁ : ℤ) ∧ (u₁ : ℤ) < (2 ^ (M - 1) : ℕ)) ∧
    0 ≤ (u₂ : ℤ) ∧ (u₂ : ℤ) < (2 ^ (M - 1) : ℕ)
  exact ⟨⟨Int.natCast_nonneg u₁, by exact_mod_cast h1⟩, Int.natCast_nonneg u₂, by exact_mod_cast h2⟩

private lemma four_mul_card_discreteFan_le_sq {M K : ℕ} (hK : 2 * 2 ^ (M - 1) ≤ K) :
    4 * ((discreteFan M).card : ℝ) ≤ (K : ℝ) ^ 2 := by
  have hF_real : ((discreteFan M).card : ℝ) ≤ ((2 : ℝ) ^ (M - 1)) ^ 2 := by
    exact_mod_cast card_discreteFan_le M
  have hK_real : 2 * (2 : ℝ) ^ (M - 1) ≤ (K : ℝ) := by exact_mod_cast hK
  calc
    4 * ((discreteFan M).card : ℝ) ≤ 4 * ((2 : ℝ) ^ (M - 1)) ^ 2 := by linarith
    _ = (2 * (2 : ℝ) ^ (M - 1)) ^ 2 := by ring
    _ ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hK_real 2

/-- Single discrete greedy shift step on `{0, ..., K - 1}²`. -/
private lemma exists_shift_card_uncovered_le {M K : ℕ} (hK : 2 * 2 ^ (M - 1) ≤ K)
    (U : Finset (ℤ × ℤ)) (hU : U ⊆ Finset.Ico (0 : ℤ) (K : ℤ) ×ˢ Finset.Ico (0 : ℤ) (K : ℤ)) :
    ∃ t ∈ Finset.Ico (-(2 ^ (M - 1) : ℤ) + 1) (K : ℤ) ×ˢ
        Finset.Ico (-(2 ^ (M - 1) : ℤ) + 1) (K : ℤ),
      (({x ∈ U | x - t ∉ discreteFanZ M}).card : ℝ) ≤
        (1 - 4 * ((discreteFan M).card : ℝ) / (9 * (K : ℝ) ^ 2)) * (U.card : ℝ) := by
  let L : ℕ := 2 ^ (M - 1)
  let I : Finset ℤ := Finset.Ico (-(L : ℤ) + 1) (K : ℤ)
  let S : Finset (ℤ × ℤ) := I ×ˢ I
  have hL_pos : 1 ≤ L := Nat.one_le_two_pow
  have hK_pos : 1 ≤ K := by omega
  have hI_card : I.card = K + L - 1 := by simp only [I, Int.card_Ico]; omega
  have hS_nonempty : S.Nonempty :=
    ⟨(0, 0), by simp only [S, I, Finset.mem_product, Finset.mem_Ico]; omega⟩
  let cov : (ℤ × ℤ) → Finset (ℤ × ℤ) := fun t ↦ {x ∈ U | x - t ∈ discreteFanZ M}
  have hsum : ∑ t ∈ S, (cov t).card = U.card * (discreteFan M).card := by
    have hcard_eq : ∀ t ∈ S, (cov t).card = ∑ x ∈ U, if x - t ∈ discreteFanZ M then 1 else 0 :=
      fun t _ ↦ by simp [cov, Finset.sum_boole]
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
    have hfiber : ∀ x ∈ U, (∑ t ∈ S, if x - t ∈ discreteFanZ M then 1 else 0) =
        (discreteFanZ M).card := by
      intro x hxU
      have hx_mem := hU hxU
      simp only [Finset.mem_product, Finset.mem_Ico] at hx_mem
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun t _ ↦ x - t) (fun t ht ↦ (Finset.mem_filter.1 ht).2)
        (fun _ _ _ _ heq ↦ sub_right_inj.1 heq) fun u hu ↦ ?_
      have hub := mem_discreteFanZ_bounds hu
      refine ⟨x - u, Finset.mem_filter.2 ⟨?_, by simpa using hu⟩, sub_sub_cancel x u⟩
      simp only [S, I, Finset.mem_product, Finset.mem_Ico, Prod.fst_sub, Prod.snd_sub]
      have hL_eq : ((2 ^ (M - 1) : ℕ) : ℤ) = (L : ℤ) := rfl
      rw [hL_eq] at hub; omega
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, card_discreteFanZ]
  have hex : ∃ t ∈ S, U.card * (discreteFan M).card ≤ S.card * (cov t).card := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_nonempty hlt
    rw [Finset.sum_const, smul_eq_mul, mul_comm S.card, ← Finset.mul_sum, hsum,
      mul_comm S.card] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨t, htS, ht_le⟩ := hex
  refine ⟨t, htS, ?_⟩
  have hS_card_le : (S.card : ℝ) ≤ 9 / 4 * (K : ℝ) ^ 2 := by
    have hIL : (I.card : ℝ) ≤ 3 / 2 * (K : ℝ) := by
      have h1 : (I.card : ℝ) ≤ (K : ℝ) + (L : ℝ) := by
        rw [hI_card]; exact_mod_cast Nat.sub_le (K + L) 1
      have h2 : 2 * (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    rw [Finset.card_product, Nat.cast_mul]
    exact (mul_le_mul hIL hIL (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hK_sq_pos : (0 : ℝ) < 9 * (K : ℝ) ^ 2 := by
    have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    positivity
  have hcov_real : 4 * ((discreteFan M).card : ℝ) / (9 * (K : ℝ) ^ 2) * (U.card : ℝ) ≤
      ((cov t).card : ℝ) := by
    have ht_real : (U.card : ℝ) * ((discreteFan M).card : ℝ) ≤
        (S.card : ℝ) * ((cov t).card : ℝ) := by exact_mod_cast ht_le
    rw [div_mul_eq_mul_div, div_le_iff₀ hK_sq_pos]
    linarith [mul_le_mul_of_nonneg_right hS_card_le (Nat.cast_nonneg (cov t).card)]
  have hpart : ({x ∈ U | x - t ∉ discreteFanZ M}).card + (cov t).card = U.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ U, (if x - t ∉ discreteFanZ M then 1 else 0) +
        (if x - t ∈ discreteFanZ M then 1 else 0) = 1 :=
      fun x _ ↦ by by_cases hx : x - t ∈ discreteFanZ M <;> simp [hx]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hpart_real := congrArg (Nat.cast (R := ℝ)) hpart
  push_cast at hpart_real; linarith

/-- Iterated `N`-shift discrete greedy covering on `{0, ..., K - 1}²`. -/
private lemma exists_shifts_card_uncovered_le {M K : ℕ} (hK : 2 * 2 ^ (M - 1) ≤ K) :
    ∀ n : ℕ, ∃ T : Finset (ℤ × ℤ), T.card ≤ n ∧
      (({x ∈ Finset.Ico (0 : ℤ) (K : ℤ) ×ˢ Finset.Ico (0 : ℤ) (K : ℤ) |
          ∀ t ∈ T, x - t ∉ discreteFanZ M}).card : ℝ) ≤
        (1 - 4 * ((discreteFan M).card : ℝ) / (9 * (K : ℝ) ^ 2)) ^ n * ((K : ℝ) ^ 2) := by
  let Ω : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) (K : ℤ) ×ˢ Finset.Ico (0 : ℤ) (K : ℤ)
  let α : ℝ := 4 * ((discreteFan M).card : ℝ) / (9 * (K : ℝ) ^ 2)
  have h1_sub_nonneg : 0 ≤ 1 - α := by
    have hK_pos : (0 : ℝ) < 9 * (K : ℝ) ^ 2 := by
      have : 1 ≤ K := by have := @Nat.one_le_two_pow (M - 1); omega
      have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast this
      positivity
    have h4F := four_mul_card_discreteFan_le_sq hK
    have hα_le : α ≤ 1 := (div_le_one hK_pos).2 (by linarith)
    linarith
  intro n
  induction n with
  | zero =>
    have hΩ_card : Ω.card = K ^ 2 := by simp [Ω, sq]
    exact ⟨∅, le_rfl, by simp [Ω, hΩ_card]⟩
  | succ n ih =>
    rcases ih with ⟨T, hT_card, hU_card⟩
    let U : Finset (ℤ × ℤ) := {x ∈ Ω | ∀ t ∈ T, x - t ∉ discreteFanZ M}
    obtain ⟨t₀, _, ht₀_le⟩ := exists_shift_card_uncovered_le hK U (Finset.filter_subset _ _)
    refine ⟨insert t₀ T, (Finset.card_insert_le t₀ T).trans (Nat.succ_le_succ hT_card), ?_⟩
    have hfilter_eq : {x ∈ Ω | ∀ t ∈ insert t₀ T, x - t ∉ discreteFanZ M} =
        {x ∈ U | x - t₀ ∉ discreteFanZ M} := by
      ext x; simp only [U, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto
    rw [hfilter_eq]
    exact (ht₀_le.trans (mul_le_mul_of_nonneg_left hU_card h1_sub_nonneg)).trans_eq
      (by rw [pow_succ']; ring)

/-- Single-stage discrete grid measure-halving lemma on any rectangle `P ∈ allAxisRects`. -/
private lemma exists_single_stage_halving {P : Set (ℝ × ℝ)} (hP : P ∈ allAxisRects)
    {M : ℕ} (hM : 2 ≤ M) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ (W₁ : Set (ℝ × ℝ)) (k : ℕ) (C : Fin k → Set (ℝ × ℝ)),
      MeasurableSet W₁ ∧ volume W₁ < ⊤ ∧
      volume.real W₁ ≤ 5 * volume.real P / (((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)) ∧
      (∀ i : Fin k, C i ∈ allAxisRects ∧ C i ⊆ P ∧ Metric.diam (C i) < η) ∧
      (∑ i : Fin k, volume.real (C i)) ≤ 1 / 2 * volume.real P ∧
      ∀ z ∈ P \ ⋃ i : Fin k, C i, ∃ R ∈ allAxisRects, z ∈ R ∧ Metric.diam R < η ∧
        A ≤ rectAvg (W₁.indicator fun _ ↦ A * (2 : ℝ) ^ (M - 1)) R := by
  rcases mem_allAxisRects_iff.1 hP with ⟨a, b, c, d, hab, hcd, rfl⟩
  let w : ℝ := b - a
  let h : ℝ := d - c
  have hw : 0 < w := sub_pos.2 hab
  have hh : 0 < h := sub_pos.2 hcd
  let L : ℕ := 2 ^ (M - 1)
  have hM1 : 1 ≤ M := by omega
  let K : ℕ := max (2 * L) (⌊(L : ℝ) * max w h / η⌋₊ + 1)
  have hK_ge : 2 * 2 ^ (M - 1) ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 1 ≤ K := by have := @Nat.one_le_two_pow (M - 1); omega
    exact_mod_cast this
  let δ₁ : ℝ := w / (K : ℝ)
  let δ₂ : ℝ := h / (K : ℝ)
  have hδ₁ : 0 < δ₁ := div_pos hw hK_pos
  have hδ₂ : 0 < δ₂ := div_pos hh hK_pos
  have hL_diam : max ((2 : ℝ) ^ (M - 1) * δ₁) ((2 : ℝ) ^ (M - 1) * δ₂) < η := by
    have h1 : (L : ℝ) * max w h / η < (⌊(L : ℝ) * max w h / η⌋₊ + 1 : ℕ) := by
      simpa using Nat.lt_floor_add_one ((L : ℝ) * max w h / η)
    have hgt : (L : ℝ) * max w h / η < (K : ℝ) :=
      h1.trans_le (by exact_mod_cast le_max_right (2 * L) _)
    have hmul_lt : (2 : ℝ) ^ (M - 1) * max w h < (K : ℝ) * η := by
      simpa [L] using (div_lt_iff₀ hη).1 hgt
    refine max_lt ?_ ?_
    · rw [show δ₁ = w / (K : ℝ) from rfl, ← mul_div_assoc, div_lt_iff₀ hK_pos, mul_comm η]
      exact (mul_le_mul_of_nonneg_left (le_max_left w h) (by positivity)).trans_lt hmul_lt
    · rw [show δ₂ = h / (K : ℝ) from rfl, ← mul_div_assoc, div_lt_iff₀ hK_pos, mul_comm η]
      exact (mul_le_mul_of_nonneg_left (le_max_right w h) (by positivity)).trans_lt hmul_lt
  have hcell_diam : max δ₁ δ₂ < η := by
    have h1 : 1 * δ₁ ≤ (2 : ℝ) ^ (M - 1) * δ₁ :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hδ₁.le
    have h2 : 1 * δ₂ ≤ (2 : ℝ) ^ (M - 1) * δ₂ :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) hδ₂.le
    exact (max_le_max (by linarith) (by linarith)).trans_lt hL_diam
  let α : ℝ := 4 * ((discreteFan M).card : ℝ) / (9 * (K : ℝ) ^ 2)
  have hF_pos : 0 < ((discreteFan M).card : ℝ) := by rw [card_discreteFan_real hM1]; positivity
  have hα_pos : 0 < α := by positivity
  have hα_le_ninth : α ≤ 1 / 9 := by
    have h4F := four_mul_card_discreteFan_le_sq hK_ge
    rw [show α = 4 * ((discreteFan M).card : ℝ) / (9 * (K : ℝ) ^ 2) from rfl,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let N : ℕ := ⌈1 / α⌉₊
  obtain ⟨T, hT_card, hU_card⟩ := exists_shifts_card_uncovered_le hK_ge N
  let Ω : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) (K : ℤ) ×ˢ Finset.Ico (0 : ℤ) (K : ℤ)
  let U : Finset (ℤ × ℤ) := {x ∈ Ω | ∀ t ∈ T, x - t ∉ discreteFanZ M}
  let W₁ : Set (ℝ × ℝ) := ⋃ t ∈ T, gridCell a δ₁ c δ₂ t
  have hcell_vol_eq : δ₁ * δ₂ = volume.real (axisRect a b c d) / (K : ℝ) ^ 2 := by
    rw [volume_real_axisRect hab.le hcd.le]; dsimp only [δ₁, δ₂]; ring
  have hN_le : (N : ℝ) ≤ 5 * (K : ℝ) ^ 2 / (((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)) := by
    have hceil : (N : ℝ) < 1 / α + 1 := Nat.ceil_lt_add_one (by positivity)
    have h9 : 9 ≤ 1 / α := (le_div_iff₀ hα_pos).2 (by linarith)
    have h10 : 1 / α + 1 ≤ 10 / (9 * α) := by
      calc
        1 / α + 1 ≤ 1 / α + (1 / 9) * (1 / α) := by linarith
        _ = 10 / (9 * α) := by ring
    have h10_eq : 10 / (9 * α) = 5 * (K : ℝ) ^ 2 / (((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)) := by
      dsimp only [α]
      rw [card_discreteFan_real hM1]
      have hne1 : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hne2 : ((M : ℝ) + 1) ≠ 0 := by positivity
      have hne3 : (2 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [hne1, hne2, hne3]; ring
    linarith
  have hU_half : (U.card : ℝ) ≤ 1 / 2 * (K : ℝ) ^ 2 := by
    have hpow_exp : (1 - α) ^ N ≤ Real.exp (-((N : ℝ) * α)) := by
      calc
        (1 - α) ^ N ≤ (Real.exp (-α)) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-α)]) N
        _ = Real.exp (-((N : ℝ) * α)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hNα : 1 ≤ (N : ℝ) * α := (div_le_iff₀ hα_pos).1 (Nat.le_ceil (1 / α))
    have hexp_m1 : Real.exp (-((N : ℝ) * α)) ≤ 1 / 2 := by
      calc
        Real.exp (-((N : ℝ) * α)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 2⁻¹ := inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
        _ = 1 / 2 := by norm_num
    exact hU_card.trans (mul_le_mul_of_nonneg_right (hpow_exp.trans hexp_m1) (sq_nonneg _))
  let e : Fin U.card ≃ U := U.equivFin.symm
  let C : Fin U.card → Set (ℝ × ℝ) := fun i ↦ gridCell a δ₁ c δ₂ (e i).1
  have hW₁_meas : MeasurableSet W₁ :=
    Finset.measurableSet_biUnion T fun t _ ↦ measurableSet_gridCell a δ₁ c δ₂ t
  have hW₁_fin : volume W₁ < ⊤ :=
    (measure_biUnion_finset_le T _).trans_lt
      (ENNReal.sum_lt_top.2 fun _ _ ↦ volume_axisRect_lt_top _ _ _ _)
  have hdiv_nonneg : 0 ≤ volume.real (axisRect a b c d) / (K : ℝ) ^ 2 :=
    div_nonneg (volume_real_axisRect_pos hab hcd).le (sq_nonneg _)
  have hK_ne : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hK_pos.ne'
  refine ⟨W₁, U.card, C, hW₁_meas, hW₁_fin, ?_, ?_, ?_, ?_⟩
  · calc
      volume.real W₁ ≤ ∑ t ∈ T, volume.real (gridCell a δ₁ c δ₂ t) :=
        measureReal_biUnion_finset_le T _
      _ = (T.card : ℝ) * (volume.real (axisRect a b c d) / (K : ℝ) ^ 2) := by
        rw [Finset.sum_congr rfl fun t _ ↦ volume_real_gridCell hδ₁.le hδ₂.le t,
          Finset.sum_const, nsmul_eq_mul, hcell_vol_eq]
      _ ≤ (5 * (K : ℝ) ^ 2 / (((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1))) *
          (volume.real (axisRect a b c d) / (K : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right ((by exact_mod_cast hT_card : (T.card : ℝ) ≤ N).trans hN_le)
          hdiv_nonneg
      _ = 5 * volume.real (axisRect a b c d) / (((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)) := by
        field_simp [hK_ne]
  · intro i
    have hi_mem : (e i).1 ∈ Ω := (Finset.mem_filter.1 (e i).2).1
    simp only [Ω, Finset.mem_product, Finset.mem_Ico] at hi_mem
    refine ⟨gridCell_mem_allAxisRects hδ₁ hδ₂ (e i).1, fun z hz ↦ ?_, ?_⟩
    · dsimp only [C] at hz
      rw [gridCell, mem_axisRect_iff] at hz
      rw [mem_axisRect_iff]
      have hx0 : 0 ≤ ((e i).1.1 : ℝ) * δ₁ := mul_nonneg (by exact_mod_cast hi_mem.1.1) hδ₁.le
      have hy0 : 0 ≤ ((e i).1.2 : ℝ) * δ₂ := mul_nonneg (by exact_mod_cast hi_mem.2.1) hδ₂.le
      have hxK : (((e i).1.1 : ℝ) + 1) ≤ (K : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.2 hi_mem.1.2
      have hyK : (((e i).1.2 : ℝ) + 1) ≤ (K : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.2 hi_mem.2.2
      have hx1 : (((e i).1.1 : ℝ) + 1) * δ₁ ≤ w :=
        (mul_le_mul_of_nonneg_right hxK hδ₁.le).trans_eq (mul_div_cancel₀ w hK_pos.ne')
      have hy1 : (((e i).1.2 : ℝ) + 1) * δ₂ ≤ h :=
        (mul_le_mul_of_nonneg_right hyK hδ₂.le).trans_eq (mul_div_cancel₀ h hK_pos.ne')
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        by linarith [hz.2.1], by linarith [hz.2.2]⟩
    · dsimp only [C]; rw [diam_gridCell hδ₁ hδ₂]; exact hcell_diam
  · have hc : ∀ i : Fin U.card, volume.real (C i) = δ₁ * δ₂ :=
      fun i ↦ volume_real_gridCell hδ₁.le hδ₂.le (e i).1
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcell_vol_eq]
    exact (mul_le_mul_of_nonneg_right hU_half hdiv_nonneg).trans_eq (by field_simp [hK_ne])
  · intro z ⟨hzP, hz_notC⟩
    rw [axisRect_eq_biUnion_div hab hcd hK_pos] at hzP
    simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, Prod.exists] at hzP
    rcases hzP with ⟨i₁, i₂, ⟨hi₁, hi₂⟩, hz_cell⟩
    let x : ℤ × ℤ := ((i₁ : ℤ), (i₂ : ℤ))
    have hxΩ : x ∈ Ω := by
      simp only [Ω, x, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨Int.natCast_nonneg i₁, by exact_mod_cast hi₁⟩,
        Int.natCast_nonneg i₂, by exact_mod_cast hi₂⟩
    have hx_notU : x ∉ U := fun hxU ↦
      hz_notC (Set.mem_iUnion.2 ⟨e.symm ⟨x, hxU⟩, by simpa [C, x] using hz_cell⟩)
    simp only [U, Finset.mem_filter, hxΩ, true_and, not_forall, Classical.not_not] at hx_notU
    rcases hx_notU with ⟨t, htT, hxt⟩
    rw [discreteFanZ, Finset.mem_map] at hxt
    rcases hxt with ⟨⟨u₁, u₂⟩, hu_fan, htu_eq⟩
    simp only [discreteFan, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product] at hu_fan
    rcases hu_fan with ⟨j, hj, hu₁, hu₂⟩
    have hx_eq : (t.1 + (u₁ : ℤ), t.2 + (u₂ : ℤ)) = x := by
      have h1 : (u₁ : ℤ) = x.1 - t.1 := congrArg Prod.fst htu_eq
      have h2 : (u₂ : ℤ) = x.2 - t.2 := congrArg Prod.snd htu_eq
      ext <;> dsimp [x] at h1 h2 ⊢ <;> omega
    let R : Set (ℝ × ℝ) := anisoFanRect a δ₁ c δ₂ M t j
    have hR_mem : R ∈ allAxisRects := anisoFanRect_mem_allAxisRects hδ₁ hδ₂ M t j
    have hzR : z ∈ R := by
      have hsub := gridCell_subset_anisoFanRect hδ₁.le hδ₂.le M t j hu₁ hu₂ (a := a) (c := c)
      rw [hx_eq] at hsub; exact hsub hz_cell
    have hQ_sub_R : gridCell a δ₁ c δ₂ t ⊆ R := by
      simpa using gridCell_subset_anisoFanRect hδ₁.le hδ₂.le M t j
        (Nat.pos_of_ne_zero (pow_ne_zero j (by decide)))
        (Nat.pos_of_ne_zero (pow_ne_zero (M - 1 - j) (by decide))) (a := a) (c := c)
    refine ⟨R, hR_mem, hzR, (diam_anisoFanRect_le hδ₁.le hδ₂.le hj t).trans_lt hL_diam, ?_⟩
    have havg := le_rectAvg_indicator_of_subset (measurableSet_gridCell a δ₁ c δ₂ t) hW₁_meas
      hR_mem hQ_sub_R (Set.subset_biUnion_of_mem htT) (c := A * (2 : ℝ) ^ (M - 1)) (by positivity)
    have hcalc : (volume.real R)⁻¹ * (volume.real (gridCell a δ₁ c δ₂ t) *
        (A * (2 : ℝ) ^ (M - 1))) = A := by
      rw [volume_real_anisoFanRect hδ₁.le hδ₂.le hj t, volume_real_gridCell hδ₁.le hδ₂.le t]
      have h1 : (2 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have h2 : δ₁ * δ₂ ≠ 0 := (mul_pos hδ₁ hδ₂).ne'
      field_simp [h1, h2]
    rwa [hcalc] at havg

/-- `k`-stage inductive measure-halving lemma on any rectangle `P ∈ allAxisRects`. -/
private lemma exists_iterated_halving {M : ℕ} (hM : 2 ≤ M) {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∀ (k : ℕ) {P : Set (ℝ × ℝ)}, P ∈ allAxisRects →
      ∃ W_P U_P : Set (ℝ × ℝ),
        MeasurableSet W_P ∧ volume W_P < ⊤ ∧ MeasurableSet U_P ∧ U_P ⊆ P ∧
        volume.real U_P ≤ (1 / 2 : ℝ) ^ k * volume.real P ∧
        volume.real W_P ≤
          10 * (1 - (1 / 2 : ℝ) ^ k) * volume.real P / (((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)) ∧
        (∀ z ∈ U_P, ∃ R ∈ allAxisRects, R ⊆ U_P ∧ z ∈ R ∧ Metric.diam R < η) ∧
        ∀ z ∈ P \ U_P, ∃ R ∈ allAxisRects, z ∈ R ∧ Metric.diam R < η ∧
          A ≤ rectAvg (W_P.indicator fun _ ↦ A * (2 : ℝ) ^ (M - 1)) R := by
  intro k
  induction k with
  | zero =>
    intro P hP
    refine ⟨∅, P, MeasurableSet.empty, by simp, measurableSet_of_mem_allAxisRects hP,
      Subset.rfl, by simp, by simp, ?_, fun z hz ↦ (hz.2 hz.1).elim⟩
    rcases mem_allAxisRects_iff.1 hP with ⟨a, b, c, d, hab, hcd, rfl⟩
    intro z hz
    let K : ℕ := ⌊max (b - a) (d - c) / η⌋₊ + 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    let δ₁ : ℝ := (b - a) / (K : ℝ)
    let δ₂ : ℝ := (d - c) / (K : ℝ)
    have hδ₁ : 0 < δ₁ := div_pos (sub_pos.2 hab) hK_pos
    have hδ₂ : 0 < δ₂ := div_pos (sub_pos.2 hcd) hK_pos
    have hP_eq := axisRect_eq_biUnion_div hab hcd hK_pos
    have hz' : z ∈ ⋃ u ∈ Finset.range K ×ˢ Finset.range K, gridCell a δ₁ c δ₂ (u.1, u.2) :=
      hP_eq ▸ hz
    simp only [Set.mem_iUnion, Finset.mem_product, Finset.mem_range, Prod.exists] at hz'
    rcases hz' with ⟨u₁, u₂, hu, hzu⟩
    refine ⟨gridCell a δ₁ c δ₂ (u₁, u₂), gridCell_mem_allAxisRects hδ₁ hδ₂ _, ?_, hzu, ?_⟩
    · intro w hw; rw [hP_eq]
      exact Set.mem_biUnion (x := (u₁, u₂))
        (Finset.mem_product.2 ⟨Finset.mem_range.2 hu.1, Finset.mem_range.2 hu.2⟩) hw
    · rw [diam_gridCell hδ₁ hδ₂]
      have hgt : max (b - a) (d - c) / η < (K : ℝ) := by
        simpa [K] using Nat.lt_floor_add_one (max (b - a) (d - c) / η)
      have hmul : max (b - a) (d - c) < (K : ℝ) * η := (div_lt_iff₀ hη).1 hgt
      rw [mul_comm] at hmul
      exact max_lt ((div_lt_iff₀ hK_pos).2 ((le_max_left _ _).trans_lt hmul))
        ((div_lt_iff₀ hK_pos).2 ((le_max_right _ _).trans_lt hmul))
  | succ k ih =>
    intro P hP
    obtain ⟨W₁, m, C, hW₁_meas, hW₁_fin, hW₁_vol, hC_props, hC_sum, hW₁_cov⟩ :=
      exists_single_stage_halving hP hM hA hη
    choose W_sub U_sub hW_sub_meas hW_sub_fin hU_sub_meas hU_sub_C hU_sub_vol hW_sub_vol
      hU_sub_diam hW_sub_cov using fun i : Fin m ↦ ih (hC_props i).1
    let W_P : Set (ℝ × ℝ) := W₁ ∪ ⋃ i : Fin m, W_sub i
    let U_P : Set (ℝ × ℝ) := ⋃ i : Fin m, U_sub i
    have hW_P_meas : MeasurableSet W_P := hW₁_meas.union (MeasurableSet.iUnion hW_sub_meas)
    have hW_P_fin : volume W_P < ⊤ :=
      (measure_union_le W₁ _).trans_lt (ENNReal.add_lt_top.2 ⟨hW₁_fin,
        (measure_iUnion_fintype_le volume W_sub).trans_lt
          (ENNReal.sum_lt_top.2 fun i _ ↦ hW_sub_fin i)⟩)
    refine ⟨W_P, U_P, hW_P_meas, hW_P_fin, MeasurableSet.iUnion hU_sub_meas,
      Set.iUnion_subset fun i ↦ (hU_sub_C i).trans (hC_props i).2.1, ?_, ?_, ?_, ?_⟩
    · calc
        volume.real U_P ≤ ∑ i : Fin m, volume.real (U_sub i) := by
          simpa using measureReal_biUnion_finset_le (Finset.univ : Finset (Fin m)) U_sub
        _ ≤ ∑ i : Fin m, (1 / 2 : ℝ) ^ k * volume.real (C i) :=
          Finset.sum_le_sum fun i _ ↦ hU_sub_vol i
        _ = (1 / 2 : ℝ) ^ k * ∑ i : Fin m, volume.real (C i) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2 * volume.real P) :=
          mul_le_mul_of_nonneg_left hC_sum (by positivity)
        _ = (1 / 2 : ℝ) ^ (k + 1) * volume.real P := by rw [pow_succ]; ring
    · let D : ℝ := ((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)
      have hD_pos : 0 < D := by positivity
      have h1_2k : 0 ≤ 1 - (1 / 2 : ℝ) ^ k :=
        sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
      have hW_union_le : volume.real W_P ≤ volume.real W₁ + ∑ i : Fin m, volume.real (W_sub i) :=
        (measureReal_union_le W₁ _).trans (add_le_add_right
          (by simpa using measureReal_biUnion_finset_le (Finset.univ : Finset (Fin m)) W_sub) _)
      have hsum_W : (∑ i : Fin m, volume.real (W_sub i)) ≤
          10 * (1 - (1 / 2 : ℝ) ^ k) * (1 / 2 * volume.real P) / D := by
        calc ∑ i : Fin m, volume.real (W_sub i)
            ≤ ∑ i : Fin m, 10 * (1 - (1 / 2 : ℝ) ^ k) * volume.real (C i) / D :=
              Finset.sum_le_sum fun i _ ↦ hW_sub_vol i
          _ = (10 * (1 - (1 / 2 : ℝ) ^ k) / D) * ∑ i : Fin m, volume.real (C i) := by
              simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          _ ≤ (10 * (1 - (1 / 2 : ℝ) ^ k) / D) * (1 / 2 * volume.real P) :=
              mul_le_mul_of_nonneg_left hC_sum (div_nonneg (by positivity) hD_pos.le)
          _ = 10 * (1 - (1 / 2 : ℝ) ^ k) * (1 / 2 * volume.real P) / D := by ring
      calc volume.real W_P ≤ 5 * volume.real P / D +
            10 * (1 - (1 / 2 : ℝ) ^ k) * (1 / 2 * volume.real P) / D :=
          hW_union_le.trans (add_le_add hW₁_vol hsum_W)
        _ = 10 * (1 - (1 / 2 : ℝ) ^ (k + 1)) * volume.real P / D := by rw [pow_succ]; ring
    · intro z hzU
      obtain ⟨i, hzi⟩ := Set.mem_iUnion.1 hzU
      obtain ⟨R, hR, hRU, hzR, hdiam⟩ := hU_sub_diam i z hzi
      exact ⟨R, hR, hRU.trans (Set.subset_iUnion U_sub i), hzR, hdiam⟩
    · intro z ⟨hzP, hz_notU⟩
      by_cases hzC : z ∈ ⋃ i : Fin m, C i
      · obtain ⟨i, hzi⟩ := Set.mem_iUnion.1 hzC
        have hz_notUi : z ∉ U_sub i := fun h ↦ hz_notU (Set.mem_iUnion.2 ⟨i, h⟩)
        obtain ⟨R, hR, hzR, hdiam, havg⟩ := hW_sub_cov i z ⟨hzi, hz_notUi⟩
        exact ⟨R, hR, hzR, hdiam, havg.trans (rectAvg_indicator_mono (hW_sub_meas i) hW_P_meas hR
          ((Set.subset_iUnion W_sub i).trans Set.subset_union_right) (by positivity))⟩
      · obtain ⟨R, hR, hzR, hdiam, havg⟩ := hW₁_cov z ⟨hzP, hzC⟩
        exact ⟨R, hR, hzR, hdiam, havg.trans (rectAvg_indicator_mono hW₁_meas hW_P_meas hR
          Set.subset_union_left (by positivity))⟩

/-- **Pointwise-everywhere amplified rectangle covering lemma**: for any `P₀ ∈ allAxisRects`,
`2 ≤ M`, `1 ≤ A`, and `0 < η`, there exists a finite-measure Borel set `W ⊆ ℝ × ℝ` with
`volume.real W ≤ 11 * volume.real P₀ / ((M + 1) * 2 ^ (M - 1))` such that for every `z ∈ P₀`
there exists `R ∈ allAxisRects` with `z ∈ R`, `Metric.diam R < η`, and
`A ≤ rectAvg (W.indicator (fun _ ↦ A * 2 ^ (M - 1))) R`. -/
theorem exists_amplified_rect_spike {P₀ : Set (ℝ × ℝ)} (hP₀ : P₀ ∈ allAxisRects) {M : ℕ}
    (hM : 2 ≤ M) {A η : ℝ} (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ W : Set (ℝ × ℝ), MeasurableSet W ∧ volume W < ⊤ ∧
      volume.real W ≤ 11 * volume.real P₀ / (((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)) ∧
      ∀ z ∈ P₀, ∃ R ∈ allAxisRects, z ∈ R ∧ Metric.diam R < η ∧
        A ≤ rectAvg (W.indicator fun _ ↦ A * (2 : ℝ) ^ (M - 1)) R := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  obtain ⟨W₀, U₀, hW₀_meas, hW₀_fin, hU₀_meas, hU₀_sub, hU₀_vol, hW₀_vol, hU₀_diam, hW₀_cov⟩ :=
    exists_iterated_halving hM hA0 hη (2 * M) hP₀
  let W : Set (ℝ × ℝ) := W₀ ∪ U₀
  have hW_meas : MeasurableSet W := hW₀_meas.union hU₀_meas
  have hW_fin : volume W < ⊤ :=
    (measure_union_le W₀ U₀).trans_lt (ENNReal.add_lt_top.2 ⟨hW₀_fin,
      (measure_mono hU₀_sub).trans_lt (volume_lt_top_of_mem_allAxisRects hP₀)⟩)
  refine ⟨W, hW_meas, hW_fin, ?_, ?_⟩
  · let D : ℝ := ((M : ℝ) + 1) * (2 : ℝ) ^ (M - 1)
    have hD_pos : 0 < D := by positivity
    have hP₀_pos : 0 ≤ volume.real P₀ := (volume_real_pos_of_mem_allAxisRects hP₀).le
    have hW₀_le10 : volume.real W₀ ≤ 10 * volume.real P₀ / D := by
      refine hW₀_vol.trans (div_le_div_of_nonneg_right ?_ hD_pos.le)
      have hpow0 : 0 ≤ (1 / 2 : ℝ) ^ (2 * M) := pow_nonneg (by norm_num) (2 * M)
      nlinarith
    have hD_le_pow : D ≤ (2 : ℝ) ^ (2 * M) := by
      have hle : ((M : ℝ) + 1) ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      calc D ≤ (2 : ℝ) ^ (M + 1) * (2 : ℝ) ^ (M - 1) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℝ) ^ (2 * M) := by rw [← pow_add, show (M + 1) + (M - 1) = 2 * M by omega]
    have hU₀_le1 : volume.real U₀ ≤ volume.real P₀ / D := by
      calc volume.real U₀ ≤ (1 / 2 : ℝ) ^ (2 * M) * volume.real P₀ := hU₀_vol
        _ = volume.real P₀ / (2 : ℝ) ^ (2 * M) := by rw [one_div, inv_pow, div_eq_inv_mul]
        _ ≤ volume.real P₀ / D := div_le_div_of_nonneg_left hP₀_pos hD_pos hD_le_pow
    calc volume.real W ≤ volume.real W₀ + volume.real U₀ := measureReal_union_le W₀ U₀
      _ ≤ 10 * volume.real P₀ / D + volume.real P₀ / D := add_le_add hW₀_le10 hU₀_le1
      _ = 11 * volume.real P₀ / D := by ring
  · intro z hzP₀
    by_cases hzU : z ∈ U₀
    · obtain ⟨R, hR, hRU, hzR, hdiam⟩ := hU₀_diam z hzU
      refine ⟨R, hR, hzR, hdiam, ?_⟩
      have havg := le_rectAvg_indicator_of_subset (measurableSet_of_mem_allAxisRects hR) hW_meas
        hR Subset.rfl (hRU.trans Set.subset_union_right)
        (c := A * (2 : ℝ) ^ (M - 1)) (by positivity)
      have hpos : 0 < volume.real R := volume_real_pos_of_mem_allAxisRects hR
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at havg
      have h1 : A * 1 ≤ A * (2 : ℝ) ^ (M - 1) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hA0
      linarith
    · obtain ⟨R, hR, hzR, hdiam, havg⟩ := hW₀_cov z ⟨hzP₀, hzU⟩
      exact ⟨R, hR, hzR, hdiam, havg.trans
        (rectAvg_indicator_mono hW₀_meas hW_meas hR Set.subset_union_left (by positivity))⟩

end AmplifiedCovering

/-! ### Section 3: Saks's Divergence Theorem and Optimality of `L(1 + log⁺ L)(ℝ²)` -/

section SaksDivergence

/-- Monotone extension of `Φ` from `[0, ∞)` to `ℝ` by clamping `(-∞, 0]` to `Φ 0`, ensuring Borel
measurability on `ℝ` without requiring `Φ` to be monotone on `(-∞, 0)`. -/
private noncomputable def monotoneZeroExt (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then Φ 0 else Φ t

private lemma monotone_monotoneZeroExt {Φ : ℝ → ℝ} (hΦ : MonotoneOn Φ (Set.Ici 0)) :
    Monotone (monotoneZeroExt Φ) := by
  intro x y hxy; simp only [monotoneZeroExt]
  split_ifs with hx hy hy
  · exact le_rfl
  · push Not at hy; exact hΦ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy.le
  · linarith
  · push Not at hx hy; exact hΦ (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hy.le) hxy

private lemma monotoneZeroExt_of_nonneg {Φ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    monotoneZeroExt Φ t = Φ t := by
  simp only [monotoneZeroExt]; split_ifs with h
  · rw [le_antisymm h ht]
  · rfl

private lemma measurable_comp_norm_of_monotoneOn {Φ : ℝ → ℝ} (hΦ : MonotoneOn Φ (Set.Ici 0))
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) : Measurable fun z ↦ Φ ‖f z‖ := by
  have heq : (fun z ↦ Φ ‖f z‖) = fun z ↦ monotoneZeroExt Φ ‖f z‖ :=
    funext fun z ↦ (monotoneZeroExt_of_nonneg (norm_nonneg (f z))).symm
  rw [heq]; exact (monotone_monotoneZeroExt hΦ).measurable.comp hf.norm

private lemma nonneg_of_monotoneOn_zero {Φ : ℝ → ℝ} (hΦ : MonotoneOn Φ (Set.Ici 0))
    (hΦ0 : Φ 0 = 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Φ t :=
  hΦ0 ▸ hΦ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht

/-- Stagewise spike family `g_m = H_m * 1_{W_m}` (`n = m + 1`) used in Saks's theorem. -/
private lemma exists_saks_stage_spikes {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ0 : Φ 0 = 0)
    (hΦ_lim : Filter.Tendsto (fun t ↦ Φ t / (t * Real.log t)) Filter.atTop (𝓝 0)) :
    ∃ (W : ℕ → Set (ℝ × ℝ)) (H : ℕ → ℝ),
      (∀ m, MeasurableSet (W m) ∧ 0 ≤ H m ∧ volume (W m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) ∧
      (∀ m, (∫⁻ z, ENNReal.ofReal ((W m).indicator (fun _ ↦ H m) z)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) ∧
      (∀ m, (∫⁻ z, ENNReal.ofReal (Φ ((W m).indicator (fun _ ↦ H m) z))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) ∧
      ∀ (m : ℕ) (z : ℝ × ℝ),
        z ∈ axisRect (-((m : ℝ) + 1)) ((m : ℝ) + 1) (-((m : ℝ) + 1)) ((m : ℝ) + 1) →
          ∃ R ∈ allAxisRects, z ∈ R ∧ Metric.diam R < 1 / ((m : ℝ) + 1) ∧
            ((m : ℝ) + 1) ≤ rectAvg ((W m).indicator fun _ ↦ H m) R := by
  have hex : ∀ m : ℕ, ∃ (Wm : Set (ℝ × ℝ)) (Hm : ℝ),
      (MeasurableSet Wm ∧ 0 ≤ Hm ∧ volume Wm ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) ∧
      (∫⁻ z, ENNReal.ofReal (Wm.indicator (fun _ ↦ Hm) z)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ∧
      (∫⁻ z, ENNReal.ofReal (Φ (Wm.indicator (fun _ ↦ Hm) z))) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) ∧
      ∀ z ∈ axisRect (-((m : ℝ) + 1)) ((m : ℝ) + 1) (-((m : ℝ) + 1)) ((m : ℝ) + 1),
        ∃ R ∈ allAxisRects, z ∈ R ∧ Metric.diam R < 1 / ((m : ℝ) + 1) ∧
          ((m : ℝ) + 1) ≤ rectAvg (Wm.indicator fun _ ↦ Hm) R := by
    intro m
    let n : ℝ := (m : ℝ) + 1
    have hn1 : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) m]
    let P : Set (ℝ × ℝ) := axisRect (-n) n (-n) n
    have hP_mem : P ∈ allAxisRects := axisRect_mem_allAxisRects (by linarith) (by linarith)
    have hP_vol : volume.real P = 4 * n ^ 2 := by
      rw [volume_real_axisRect (by linarith) (by linarith)]; ring
    let ε : ℝ := (1 / 2 : ℝ) ^ m / (88 * n ^ 3)
    have hev := (Metric.tendsto_nhds.1 hΦ_lim ε (by positivity)).and
      (Filter.eventually_ge_atTop (Real.exp 1))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨T, hT⟩ := hev
    let B : ℝ := max (max n T) (44 * n ^ 3 / (1 / 2 : ℝ) ^ m)
    let M : ℕ := max 2 (⌈B⌉₊ + 1)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hB_le_M1 : B ≤ ((M - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ M - 1))
    have hB_le_pow : B ≤ (2 : ℝ) ^ (M - 1) :=
      hB_le_M1.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := M - 1)).le)
    have hn_le_pow : n ≤ (2 : ℝ) ^ (M - 1) :=
      ((le_max_left n T).trans (le_max_left _ _)).trans hB_le_pow
    have hT_le_pow : T ≤ (2 : ℝ) ^ (M - 1) :=
      ((le_max_right n T).trans (le_max_left _ _)).trans hB_le_pow
    have h44_le : 44 * n ^ 3 / ((M : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ m := by
      have hM_gt : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
        exact_mod_cast (by omega : M - 1 ≤ M + 1)
      have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)).1
        (((le_max_right _ _).trans hB_le_M1).trans hM_gt)
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).2 (by linarith)
    let H : ℝ := n * (2 : ℝ) ^ (M - 1)
    have hH_pos : 0 < H := by positivity
    have hT_le_H : T ≤ H :=
      hT_le_pow.trans ((one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right hn1 (by positivity)))
    have hexp_le_H : Real.exp 1 ≤ H := (hT H hT_le_H).2
    have hlogH_ge1 : 1 ≤ Real.log H := by
      simpa using Real.log_le_log (Real.exp_pos 1) hexp_le_H
    have hlogH_lt : Real.log H < 2 * ((M : ℝ) + 1) := by
      have hH_le_pow2 : H ≤ (2 : ℝ) ^ (2 * (M - 1)) :=
        (mul_le_mul_of_nonneg_right hn_le_pow (by positivity)).trans_eq
          (by rw [← pow_add, two_mul])
      have hlog_le : Real.log H ≤ (2 * (M - 1) : ℕ) * Real.log 2 :=
        (Real.log_le_log hH_pos hH_le_pow2).trans_eq (Real.log_pow 2 (2 * (M - 1)))
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      have hnat : ((2 * (M - 1) : ℕ) : ℝ) < 2 * ((M : ℝ) + 1) := by
        exact_mod_cast (by omega : 2 * (M - 1) < 2 * (M + 1))
      linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (2 * (M - 1)))]
    obtain ⟨Wm, hWm_meas, hWm_fin, hWm_vol, hWm_cov⟩ :=
      exists_amplified_rect_spike hP_mem hM2 hn1 (by positivity : (0 : ℝ) < 1 / n)
    rw [hP_vol] at hWm_vol
    have hWm_vol_eq : volume Wm = ENNReal.ofReal (volume.real Wm) :=
      (ENNReal.ofReal_toReal hWm_fin.ne).symm
    have hH_mul_vol : H * volume.real Wm ≤ 44 * n ^ 3 / ((M : ℝ) + 1) := by
      refine (mul_le_mul_of_nonneg_left hWm_vol hH_pos.le).trans_eq ?_
      dsimp only [H]
      have hne1 : ((M : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ (M - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [hne1, hne2]; ring
    have hWm_real_le : volume.real Wm ≤ (1 / 2 : ℝ) ^ m := by
      have h1_le_H : 1 ≤ H := (Real.one_lt_exp_iff.2 zero_lt_one).le.trans hexp_le_H
      linarith [mul_le_mul_of_nonneg_right h1_le_H (measureReal_nonneg (μ := volume) (s := Wm))]
    have hΦH_nonneg : 0 ≤ Φ H := nonneg_of_monotoneOn_zero hΦ_mono hΦ0 hH_pos.le
    refine ⟨Wm, H, ⟨hWm_meas, hH_pos.le, hWm_vol_eq ▸ ENNReal.ofReal_le_ofReal hWm_real_le⟩,
      ?_, ?_, hWm_cov⟩
    · have hind : (fun z ↦ ENNReal.ofReal (Wm.indicator (fun _ ↦ H) z)) =
          Wm.indicator fun _ ↦ ENNReal.ofReal H :=
        funext fun z ↦ by by_cases hz : z ∈ Wm <;> simp [hz]
      rw [hind, lintegral_indicator_const hWm_meas, hWm_vol_eq, ← ENNReal.ofReal_mul hH_pos.le]
      exact ENNReal.ofReal_le_ofReal (hH_mul_vol.trans h44_le)
    · have hind : (fun z ↦ ENNReal.ofReal (Φ (Wm.indicator (fun _ ↦ H) z))) =
          Wm.indicator fun _ ↦ ENNReal.ofReal (Φ H) :=
        funext fun z ↦ by by_cases hz : z ∈ Wm <;> simp [hz, hΦ0]
      rw [hind, lintegral_indicator_const hWm_meas, hWm_vol_eq, ← ENNReal.ofReal_mul hΦH_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have hvol_le : volume.real Wm ≤ 44 * n ^ 3 / (H * ((M : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).1 hH_mul_vol]
      have hdiv_log : 44 * n ^ 3 / (H * ((M : ℝ) + 1)) ≤
          44 * n ^ 3 / (H * (1 / 2 * Real.log H)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hH_pos.le)
      have hΦ_div : Φ H / (H * Real.log H) ≤ ε := by
        have hd := (hT H hT_le_H).1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hΦH_nonneg (by positivity))] at hd
        exact hd.le
      calc
        Φ H * volume.real Wm ≤ Φ H * (44 * n ^ 3 / (H * (1 / 2 * Real.log H))) :=
          mul_le_mul_of_nonneg_left (hvol_le.trans hdiv_log) hΦH_nonneg
        _ = 88 * n ^ 3 * (Φ H / (H * Real.log H)) := by
          have h1 : H ≠ 0 := hH_pos.ne'
          have h2 : Real.log H ≠ 0 := (zero_lt_one.trans_le hlogH_ge1).ne'
          field_simp [h1, h2]; ring
        _ ≤ 88 * n ^ 3 * ε := mul_le_mul_of_nonneg_left hΦ_div (by positivity)
        _ = (1 / 2 : ℝ) ^ m := by
          dsimp only [ε]
          have hne : 88 * n ^ 3 ≠ 0 := by positivity
          field_simp [hne]
  choose W H hW h_int1 h_intΦ h_cov using hex
  exact ⟨W, H, hW, h_int1, h_intΦ, h_cov⟩

/-- Core Borel–Cantelli assembly of the nonnegative witness `f₀` together with almost-everywhere
domination of every stage spike `g_m`. -/
private lemma exists_nonneg_saks_witness_with_spikes {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hΦ0 : Φ 0 = 0)
    (hΦ_lim : Filter.Tendsto (fun t ↦ Φ t / (t * Real.log t)) Filter.atTop (𝓝 0)) :
    ∃ (f₀ : ℝ × ℝ → ℝ) (W : ℕ → Set (ℝ × ℝ)) (H : ℕ → ℝ),
      Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ volume ∧ MemPlanarOrlicz Φ f₀ ∧
      (∀ m, MeasurableSet (W m) ∧ 0 ≤ H m) ∧
      (∀ m, (W m).indicator (fun _ ↦ H m) ≤ᵐ[volume] f₀) ∧
      ∀ (m : ℕ) (z : ℝ × ℝ),
        z ∈ axisRect (-((m : ℝ) + 1)) ((m : ℝ) + 1) (-((m : ℝ) + 1)) ((m : ℝ) + 1) →
          ∃ R ∈ allAxisRects, z ∈ R ∧ Metric.diam R < 1 / ((m : ℝ) + 1) ∧
            ((m : ℝ) + 1) ≤ rectAvg ((W m).indicator fun _ ↦ H m) R := by
  obtain ⟨W, H, hW, h_int1, h_intΦ, h_cov⟩ := exists_saks_stage_spikes hΦ_mono hΦ0 hΦ_lim
  let g : ℕ → ℝ × ℝ → ℝ := fun m ↦ (W m).indicator fun _ ↦ H m
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦ measurable_const.indicator (hW m).1
  have hg_nonneg : ∀ m z, 0 ≤ g m z :=
    fun m z ↦ Set.indicator_nonneg (fun _ _ ↦ (hW m).2.1) z
  have htsum_half : (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two]
    exact ENNReal.ofReal_lt_top
  let Z : Set (ℝ × ℝ) := Filter.limsup W Filter.atTop
  have hZ_eq : Z = ⋂ k : ℕ, ⋃ m ≥ k, W m := by
    simpa [Z] using Filter.limsup_eq_iInf_iSup_of_nat (u := W)
  have hZ_meas : MeasurableSet Z := by
    rw [hZ_eq]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.biUnion (Set.to_countable _)
      fun m _ ↦ (hW m).1
  have hZ_null : volume Z = 0 :=
    measure_limsup_atTop_eq_zero (((tsum_le_tsum fun m ↦ (hW m).2.2).trans_lt htsum_half).ne)
  let f₀ : ℝ × ℝ → ℝ := Zᶜ.indicator fun z ↦ (⨆ m : ℕ, ENNReal.ofReal (g m z)).toReal
  have hf₀_meas : Measurable f₀ :=
    ((Measurable.iSup fun m ↦ (hg_meas m).ennreal_ofReal).ennreal_toReal).indicator hZ_meas.compl
  have hf₀_nonneg : ∀ z, 0 ≤ f₀ z :=
    fun z ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) z
  have hf₀_outside : ∀ z ∉ Z, (f₀ z = 0 ∨ ∃ m₀ : ℕ, f₀ z = g m₀ z) ∧ ∀ m : ℕ, g m z ≤ f₀ z := by
    classical
    intro z hzZ
    have hzZ_mem : z ∈ Zᶜ := hzZ
    rw [hZ_eq, Set.mem_iInter, not_forall] at hzZ
    rcases hzZ with ⟨K, hzK⟩
    have hz_ge : ∀ m ≥ K, z ∉ W m := fun m hm hzm ↦ hzK (Set.mem_iUnion₂.2 ⟨m, hm, hzm⟩)
    have hg_zero : ∀ m ≥ K, g m z = 0 := fun m hm ↦ Set.indicator_of_notMem (hz_ge m hm) _
    let active : Finset ℕ := (Finset.range K).filter fun m ↦ z ∈ W m
    by_cases hact : active.Nonempty
    · obtain ⟨m₀, _, hm₀_max⟩ := active.exists_max_image (fun m ↦ g m z) hact
      have hsup_eq : (⨆ m : ℕ, ENNReal.ofReal (g m z)) = ENNReal.ofReal (g m₀ z) := by
        refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup (fun m ↦ ENNReal.ofReal (g m z)) m₀)
        by_cases hmK : m < K
        · by_cases hzm : z ∈ W m
          · exact ENNReal.ofReal_le_ofReal
              (hm₀_max m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hmK, hzm⟩))
          · simp [g, hzm]
        · simp [hg_zero m (le_of_not_gt hmK)]
      have hf₀_eq : f₀ z = g m₀ z := by
        rw [show f₀ z = (⨆ m : ℕ, ENNReal.ofReal (g m z)).toReal from
          Set.indicator_of_mem hzZ_mem _, hsup_eq, ENNReal.toReal_ofReal (hg_nonneg m₀ z)]
      refine ⟨Or.inr ⟨m₀, hf₀_eq⟩, fun m ↦ ?_⟩
      rw [hf₀_eq]
      by_cases hmK : m < K
      · by_cases hzm : z ∈ W m
        · exact hm₀_max m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hmK, hzm⟩)
        · simp [g, hzm, hg_nonneg m₀ z]
      · rw [hg_zero m (le_of_not_gt hmK)]; exact hg_nonneg m₀ z
    · rw [Finset.not_nonempty_iff_eq_empty] at hact
      have hg_all : ∀ m : ℕ, g m z = 0 := fun m ↦ by
        by_cases hmK : m < K
        · exact Set.indicator_of_notMem (fun hzm ↦
            Finset.notMem_empty m (hact ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hmK, hzm⟩)) _
        · exact hg_zero m (le_of_not_gt hmK)
      have hf₀_eq : f₀ z = 0 := by
        rw [show f₀ z = (⨆ m : ℕ, ENNReal.ofReal (g m z)).toReal from
          Set.indicator_of_mem hzZ_mem _]
        simp [hg_all]
      exact ⟨Or.inl hf₀_eq, fun m ↦ by rw [hg_all m, hf₀_eq]⟩
  have hf₀_int : Integrable f₀ volume := by
    refine ⟨hf₀_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hf₀_nonneg)]
    have hpt : ∀ z, ENNReal.ofReal (f₀ z) ≤ ∑' m : ℕ, ENNReal.ofReal (g m z) := fun z ↦ by
      by_cases hzZ : z ∈ Z
      · simp [show f₀ z = 0 from Set.indicator_of_notMem (by simpa using hzZ) _]
      · rcases (hf₀_outside z hzZ).1 with h0 | ⟨m₀, hm₀⟩
        · simp [h0]
        · rw [hm₀]; exact le_tsum (fun m ↦ ENNReal.ofReal (g m z)) m₀
    exact (lintegral_mono hpt).trans_lt ((lintegral_tsum fun m ↦
      (hg_meas m).ennreal_ofReal.aemeasurable).trans_le (tsum_le_tsum h_int1) |>.trans_lt
      htsum_half)
  have hf₀_orlicz : MemPlanarOrlicz Φ f₀ := by
    rw [memPlanarOrlicz_iff]
    refine ⟨hf₀_meas.aestronglyMeasurable, (measurable_comp_norm_of_monotoneOn hΦ_mono
      hf₀_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (.of_forall fun z ↦ nonneg_of_monotoneOn_zero hΦ_mono hΦ0 (norm_nonneg _))]
    have hpt : ∀ z, ENNReal.ofReal (Φ ‖f₀ z‖) ≤ ∑' m : ℕ, ENNReal.ofReal (Φ (g m z)) := fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf₀_nonneg z)]
      by_cases hzZ : z ∈ Z
      · simp [show f₀ z = 0 from Set.indicator_of_notMem (by simpa using hzZ) _, hΦ0]
      · rcases (hf₀_outside z hzZ).1 with h0 | ⟨m₀, hm₀⟩
        · simp [h0, hΦ0]
        · rw [hm₀]; exact le_tsum (fun m ↦ ENNReal.ofReal (Φ (g m z))) m₀
    have hae : ∀ m, AEMeasurable (fun z ↦ ENNReal.ofReal (Φ (g m z))) volume := fun m ↦ by
      have hgm : (fun z ↦ ENNReal.ofReal (Φ (g m z))) = fun z ↦ ENNReal.ofReal (Φ ‖g m z‖) :=
        funext fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg m z)]
      rw [hgm]
      exact (measurable_comp_norm_of_monotoneOn hΦ_mono (hg_meas m)).ennreal_ofReal.aemeasurable
    exact (lintegral_mono hpt).trans_lt
      (((lintegral_tsum hae).trans_le (tsum_le_tsum h_intΦ)).trans_lt htsum_half)
  have hg_ae_le : ∀ m, g m ≤ᵐ[volume] f₀ := fun m ↦ by
    rw [Filter.EventuallyLE, eventually_iff_exists_mem]
    exact ⟨Zᶜ, mem_ae_iff.2 (by simpa using hZ_null), fun z hz ↦ (hf₀_outside z hz).2 m⟩
  exact ⟨f₀, W, H, hf₀_meas, hf₀_nonneg, hf₀_int, hf₀_orlicz,
    fun m ↦ ⟨(hW m).1, (hW m).2.1⟩, hg_ae_le, h_cov⟩

/-- Pointwise-everywhere infinite strong oscillation whenever `f` dominates all stage spikes `g_m`
almost everywhere. -/
private lemma rectOscillation_eq_top_of_ae_ge_spikes {f : ℝ × ℝ → ℝ} (hf_int : Integrable f volume)
    {W : ℕ → Set (ℝ × ℝ)} {H : ℕ → ℝ} (hWH : ∀ m, MeasurableSet (W m) ∧ 0 ≤ H m)
    (h_le : ∀ m, ((W m).indicator fun _ ↦ H m) ≤ᵐ[volume] f)
    (h_cov : ∀ (m : ℕ) (z : ℝ × ℝ),
      z ∈ axisRect (-((m : ℝ) + 1)) ((m : ℝ) + 1) (-((m : ℝ) + 1)) ((m : ℝ) + 1) →
        ∃ R ∈ allAxisRects, z ∈ R ∧ Metric.diam R < 1 / ((m : ℝ) + 1) ∧
          ((m : ℝ) + 1) ≤ rectAvg ((W m).indicator fun _ ↦ H m) R)
    (z : ℝ × ℝ) : rectOscillation allAxisRects f z = ⊤ := by
  rw [rectOscillation_eq_top_iff]
  intro K
  rw [frequently_rectShrinkFilter_iff]
  intro r hr
  let B : ℝ := max (max |z.1| |z.2|) (max (1 / r) (K + f z))
  let m : ℕ := ⌊B⌋₊ + 1
  have hB1 : B < (⌊B⌋₊ + 1 : ℕ) := by simpa using Nat.lt_floor_add_one B
  have hB_lt : B < (m : ℝ) + 1 := hB1.trans (by exact_mod_cast Nat.lt_succ_self m)
  have hz1 : |z.1| < (m : ℝ) + 1 := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hB_lt
  have hz2 : |z.2| < (m : ℝ) + 1 := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hB_lt
  have h1r : 1 / r < (m : ℝ) + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB_lt
  have hKfz : K + f z < (m : ℝ) + 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hB_lt
  have hzP : z ∈ axisRect (-((m : ℝ) + 1)) ((m : ℝ) + 1) (-((m : ℝ) + 1)) ((m : ℝ) + 1) :=
    mem_axisRect_iff.2 ⟨⟨(abs_lt.1 hz1).1.le, (abs_lt.1 hz1).2⟩,
      (abs_lt.1 hz2).1.le, (abs_lt.1 hz2).2⟩
  obtain ⟨R, hR, hzR, hdiam, havg_g⟩ := h_cov m z hzP
  refine ⟨R, hR, hzR, hdiam.trans ((one_div_lt (by positivity) hr).2 h1r), ?_⟩
  have hint_f : IntegrableOn f R volume :=
    LocallyIntegrable.integrableOn_of_mem_allAxisRects hf_int.locallyIntegrable hR
  have hint_g : IntegrableOn ((W m).indicator fun _ ↦ H m) R volume := by
    refine Integrable.mono' hint_f.norm
      (measurable_const.indicator (hWH m).1).aestronglyMeasurable ?_
    refine (ae_restrict_of_ae (h_le m)).mono fun w hw ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (hWH m).2) w)]
    exact hw.trans (le_abs_self (f w))
  have havg_le : rectAvg ((W m).indicator fun _ ↦ H m) R ≤ rectAvg f R := by
    rw [rectAvg_apply, rectAvg_apply]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_ae hint_g hint_f (h_le m))
      (inv_nonneg.2 (volume_real_pos_of_mem_allAxisRects hR).le)
  exact (by linarith : K < rectAvg f R - f z).trans_le (le_abs_self _)

/-- **Saks's divergence theorem (nonnegative witness)**: if `Φ : ℝ → ℝ` is monotone on `[0, ∞)`
with `Φ 0 = 0` and `Φ t / (t * log t) → 0` as `t → ∞`, there exists a Borel measurable nonnegative
function `f₀ : ℝ × ℝ → ℝ` in `L¹(ℝ²) ∩ Φ(L)(ℝ²)` whose strong rectangle oscillation equals `⊤` at
every point of `ℝ × ℝ`. -/
theorem exists_memPlanarOrlicz_rectOscillation_eq_top {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hΦ0 : Φ 0 = 0)
    (hΦ_lim : Filter.Tendsto (fun t ↦ Φ t / (t * Real.log t)) Filter.atTop (𝓝 0)) :
    ∃ f₀ : ℝ × ℝ → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ volume ∧
      MemPlanarOrlicz Φ f₀ ∧ ∀ z : ℝ × ℝ, rectOscillation allAxisRects f₀ z = ⊤ := by
  obtain ⟨f₀, W, H, hf₀_meas, hf₀_nonneg, hf₀_int, hf₀_orlicz, hWH, hg_le, h_cov⟩ :=
    exists_nonneg_saks_witness_with_spikes hΦ_mono hΦ0 hΦ_lim
  exact ⟨f₀, hf₀_meas, hf₀_nonneg, hf₀_int, hf₀_orlicz,
    rectOscillation_eq_top_of_ae_ge_spikes hf₀_int hWH hg_le h_cov⟩

/-- Corollary of Saks's divergence theorem: no sub-Zygmund Orlicz class `Φ(L)(ℝ²) ∩ L¹(ℝ²)` is
contained in `rectDiffClass allAxisRects`. -/
theorem exists_memPlanarOrlicz_notMem_rectDiffClass {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hΦ0 : Φ 0 = 0)
    (hΦ_lim : Filter.Tendsto (fun t ↦ Φ t / (t * Real.log t)) Filter.atTop (𝓝 0)) :
    ∃ f₀ : ℝ × ℝ → ℝ, Measurable f₀ ∧ (∀ z, 0 ≤ f₀ z) ∧ Integrable f₀ volume ∧
      MemPlanarOrlicz Φ f₀ ∧ f₀ ∉ rectDiffClass allAxisRects := by
  obtain ⟨f₀, hf₀_meas, hf₀_nonneg, hf₀_int, hf₀_orlicz, hf₀_osc⟩ :=
    exists_memPlanarOrlicz_rectOscillation_eq_top hΦ_mono hΦ0 hΦ_lim
  refine ⟨f₀, hf₀_meas, hf₀_nonneg, hf₀_int, hf₀_orlicz, fun hmem ↦ ?_⟩
  have hne : (ae (volume : Measure (ℝ × ℝ))).NeBot := by
    rw [ae_neBot]
    intro hzero
    have hpos : 0 < (volume : Measure (ℝ × ℝ)) (axisRect 0 1 0 1) :=
      volume_pos_of_mem_allAxisRects (axisRect_mem_allAxisRects zero_lt_one zero_lt_one)
    simp [hzero] at hpos
  obtain ⟨z, hz⟩ := (mem_rectDiffClass_iff.1 hmem).2.exists
  rw [hf₀_osc z] at hz
  exact ENNReal.top_ne_zero hz

/-- Every nonnegative function `Φ` convex on `[0, ∞)` with `Φ 0 = 0` satisfies `Φ(t) → 0` as
`t → 0⁺`. -/
theorem tendsto_nhdsWithin_Ioi_zero_of_convexOn {Φ : ℝ → ℝ}
    (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ) (hΦ0 : Φ 0 = 0) (hΦ_nonneg : ∀ t ≥ 0, 0 ≤ Φ t) :
    Filter.Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
  have h0 : Filter.Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hupper : Filter.Tendsto (fun t : ℝ ↦ t * Φ 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using h0.mul_const (Φ 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hΦ_nonneg t ht.out.le
  · filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)] with t ht
    have hconv := hΦ_conv.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one)
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simpa [smul_eq_mul, hΦ0] using hconv

/-- Positive lattice-step background `g₀ > 0` in `L¹(ℝ²) ∩ Φ(L)(ℝ²)` when `Φ(t) → 0` as `t → 0⁺`. -/
private lemma exists_pos_step_background {Φ : ℝ → ℝ} (hΦ_mono : MonotoneOn Φ (Set.Ici 0))
    (hΦ0 : Φ 0 = 0) (hΦ_zero : Filter.Tendsto Φ (𝓝[>] 0) (𝓝 0)) :
    ∃ g₀ : ℝ × ℝ → ℝ, Measurable g₀ ∧ (∀ z, 0 < g₀ z) ∧ Integrable g₀ volume ∧
      MemPlanarOrlicz Φ g₀ := by
  have hex_c : ∀ k : ℕ, ∃ c : ℝ,
      0 < c ∧ c ≤ (1 / 2 : ℝ) ^ k ∧ Φ c ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.1 hΦ_zero ((1 / 2 : ℝ) ^ k) hε
    let c : ℝ := min (δ / 2) ((1 / 2 : ℝ) ^ k)
    have hc_pos : 0 < c := lt_min (half_pos hδ_pos) hε
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hΦc := hδ hc_pos hc_dist
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (nonneg_of_monotoneOn_zero hΦ_mono hΦ0 hc_pos.le)] at hΦc
    exact ⟨c, hc_pos, min_le_right _ _, hΦc.le⟩
  choose c hc_pos hc_le hcΦ_le using hex_c
  let idx : ℝ × ℝ → ℕ := fun z ↦ (⌊z.1⌋).natAbs + (⌊z.2⌋).natAbs
  let g₀ : ℝ × ℝ → ℝ := fun z ↦ c (idx z)
  have hidx_meas : Measurable idx :=
    ((measurable_of_countable Int.natAbs).comp (Int.measurable_floor.comp measurable_fst)).add
      ((measurable_of_countable Int.natAbs).comp (Int.measurable_floor.comp measurable_snd))
  have hg₀_meas : Measurable g₀ := (measurable_of_countable c).comp hidx_meas
  have hsum_Z : Summable fun p : ℤ ↦ (1 / 2 : ℝ) ^ p.natAbs :=
    Summable.of_nat_of_neg (by simpa using summable_geometric_two)
      (by simpa [Int.natAbs_neg] using summable_geometric_two)
  have hsum_Z2 : Summable fun pq : ℤ × ℤ ↦ (1 / 2 : ℝ) ^ (pq.1.natAbs + pq.2.natAbs) := by
    have heq : (fun pq : ℤ × ℤ ↦ (1 / 2 : ℝ) ^ (pq.1.natAbs + pq.2.natAbs)) =
        fun pq : ℤ × ℤ ↦ (1 / 2 : ℝ) ^ pq.1.natAbs * (1 / 2 : ℝ) ^ pq.2.natAbs :=
      funext fun pq ↦ pow_add (1 / 2 : ℝ) pq.1.natAbs pq.2.natAbs
    rw [heq]
    exact Summable.mul_of_nonneg hsum_Z hsum_Z (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have htsum_lt_top :
      (∑' pq : ℤ × ℤ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (pq.1.natAbs + pq.2.natAbs))) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_Z2]
    exact ENNReal.ofReal_lt_top
  let maj : (ℤ × ℤ) → ℝ × ℝ → ℝ≥0∞ := fun pq ↦
    (gridCell 0 1 0 1 pq).indicator fun _ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (pq.1.natAbs + pq.2.natAbs))
  have hlint_maj : (∫⁻ z, ∑' pq : ℤ × ℤ, maj pq z) < ⊤ := by
    rw [lintegral_tsum fun pq ↦
      (measurable_const.indicator (measurableSet_gridCell 0 1 0 1 pq)).aemeasurable]
    have hterm : ∀ pq : ℤ × ℤ,
        (∫⁻ z, maj pq z) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (pq.1.natAbs + pq.2.natAbs)) := by
      intro pq
      rw [lintegral_indicator_const (measurableSet_gridCell 0 1 0 1 pq), gridCell, volume_axisRect]
      have h1 : (0 : ℝ) + ((pq.1 : ℝ) + 1) * 1 - (0 + (pq.1 : ℝ) * 1) = 1 := by ring
      have h2 : (0 : ℝ) + ((pq.2 : ℝ) + 1) * 1 - (0 + (pq.2 : ℝ) * 1) = 1 := by ring
      rw [h1, h2]; simp
    rw [tsum_congr hterm]
    exact htsum_lt_top
  have hmem_cell : ∀ z : ℝ × ℝ, z ∈ gridCell 0 1 0 1 (⌊z.1⌋, ⌊z.2⌋) := fun z ↦ by
    rw [gridCell, mem_axisRect_iff]
    simp only [mul_one, zero_add]
    exact ⟨⟨Int.floor_le z.1, Int.lt_floor_add_one z.1⟩, Int.floor_le z.2, Int.lt_floor_add_one z.2⟩
  refine ⟨g₀, hg₀_meas, fun z ↦ hc_pos (idx z), ?_, ?_⟩
  · refine ⟨hg₀_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ (hc_pos (idx z)).le)]
    refine (lintegral_mono fun z ↦ ?_).trans_lt hlint_maj
    have hmz : maj (⌊z.1⌋, ⌊z.2⌋) z = ENNReal.ofReal ((1 / 2 : ℝ) ^ idx z) :=
      Set.indicator_of_mem (hmem_cell z) _
    exact (ENNReal.ofReal_le_ofReal (hc_le (idx z))).trans
      (hmz ▸ le_tsum (fun pq : ℤ × ℤ ↦ maj pq z) (⌊z.1⌋, ⌊z.2⌋))
  · rw [memPlanarOrlicz_iff]
    refine ⟨hg₀_meas.aestronglyMeasurable, (measurable_comp_norm_of_monotoneOn hΦ_mono
      hg₀_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (.of_forall fun z ↦ nonneg_of_monotoneOn_zero hΦ_mono hΦ0 (norm_nonneg _))]
    refine (lintegral_mono fun z ↦ ?_).trans_lt hlint_maj
    rw [Real.norm_eq_abs, abs_of_pos (hc_pos (idx z))]
    have hmz : maj (⌊z.1⌋, ⌊z.2⌋) z = ENNReal.ofReal ((1 / 2 : ℝ) ^ idx z) :=
      Set.indicator_of_mem (hmem_cell z) _
    exact (ENNReal.ofReal_le_ofReal (hcΦ_le (idx z))).trans
      (hmz ▸ le_tsum (fun pq : ℤ × ℤ ↦ maj pq z) (⌊z.1⌋, ⌊z.2⌋))

/-- **Saks's divergence theorem (strictly positive witness)**: if `Φ : ℝ → ℝ` is monotone on
`[0, ∞)` with `Φ 0 = 0`, `Φ(t) → 0` as `t → 0⁺`, and `Φ t / (t * log t) → 0` as `t → ∞`, there
exists a Borel measurable strictly positive function `f : ℝ × ℝ → (0, ∞)` in
`L¹(ℝ²) ∩ Φ(L)(ℝ²)` whose strong rectangle oscillation equals `⊤` at every point of `ℝ × ℝ`. -/
theorem exists_pos_memPlanarOrlicz_rectOscillation_eq_top {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hΦ0 : Φ 0 = 0)
    (hΦ_zero : Filter.Tendsto Φ (𝓝[>] 0) (𝓝 0))
    (hΦ_lim : Filter.Tendsto (fun t ↦ Φ t / (t * Real.log t)) Filter.atTop (𝓝 0)) :
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ (∀ z, 0 < f z) ∧ Integrable f volume ∧
      MemPlanarOrlicz Φ f ∧ ∀ z : ℝ × ℝ, rectOscillation allAxisRects f z = ⊤ := by
  obtain ⟨f₀, W, H, hf₀_meas, hf₀_nonneg, hf₀_int, hf₀_orlicz, hWH, hg_le, h_cov⟩ :=
    exists_nonneg_saks_witness_with_spikes hΦ_mono hΦ0 hΦ_lim
  obtain ⟨g₀, hg₀_meas, hg₀_pos, hg₀_int, hg₀_orlicz⟩ :=
    exists_pos_step_background hΦ_mono hΦ0 hΦ_zero
  let f : ℝ × ℝ → ℝ := fun z ↦ max (g₀ z) (f₀ z)
  have hf_meas : Measurable f := hg₀_meas.max hf₀_meas
  have hf_pos : ∀ z, 0 < f z := fun z ↦ (hg₀_pos z).trans_le (le_max_left _ _)
  have hf_int : Integrable f volume := by
    refine Integrable.mono' (hg₀_int.add hf₀_int) hf_meas.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hf_pos z)]
    exact max_le (le_add_of_nonneg_right (hf₀_nonneg z)) (le_add_of_nonneg_left (hg₀_pos z).le)
  have hf_orlicz : MemPlanarOrlicz Φ f := by
    rw [memPlanarOrlicz_iff]
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    refine Integrable.mono' ((memPlanarOrlicz_iff.1 hg₀_orlicz).2.add
        (memPlanarOrlicz_iff.1 hf₀_orlicz).2)
      (measurable_comp_norm_of_monotoneOn hΦ_mono hf_meas).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (nonneg_of_monotoneOn_zero hΦ_mono hΦ0 (norm_nonneg _)),
      Real.norm_eq_abs, abs_of_pos (hf_pos z)]
    dsimp only [f, Pi.add_apply]
    have h0 : 0 ≤ Φ (g₀ z) := nonneg_of_monotoneOn_zero hΦ_mono hΦ0 (hg₀_pos z).le
    have h1 : 0 ≤ Φ (f₀ z) := nonneg_of_monotoneOn_zero hΦ_mono hΦ0 (hf₀_nonneg z)
    simp only [Real.norm_eq_abs, abs_of_pos (hg₀_pos z), abs_of_nonneg (hf₀_nonneg z)]
    rcases max_cases (g₀ z) (f₀ z) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact le_add_of_nonneg_right h1
    · rw [heq]; exact le_add_of_nonneg_left h0
  have hg_le_f : ∀ m, ((W m).indicator fun _ ↦ H m) ≤ᵐ[volume] f :=
    fun m ↦ (hg_le m).mono fun z hz ↦ hz.trans (le_max_right _ _)
  exact ⟨f, hf_meas, hf_pos, hf_int, hf_orlicz,
    rectOscillation_eq_top_of_ae_ge_spikes hf_int hWH hg_le_f h_cov⟩

/-- Convex-profile corollary of Saks's divergence theorem: for any convex monotone profile `Φ` on
`[0, ∞)` with `Φ 0 = 0` and `Φ t / (t * log t) → 0` as `t → ∞`, there exists a Borel measurable
strictly positive witness `f ∈ L¹(ℝ²) ∩ Φ(L)(ℝ²)` with infinite strong rectangle oscillation
everywhere on `ℝ × ℝ`. -/
theorem exists_pos_memPlanarOrlicz_rectOscillation_eq_top_of_convexOn {Φ : ℝ → ℝ}
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) (hΦ_conv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hΦ0 : Φ 0 = 0)
    (hΦ_lim : Filter.Tendsto (fun t ↦ Φ t / (t * Real.log t)) Filter.atTop (𝓝 0)) :
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ (∀ z, 0 < f z) ∧ Integrable f volume ∧
      MemPlanarOrlicz Φ f ∧ ∀ z : ℝ × ℝ, rectOscillation allAxisRects f z = ⊤ :=
  exists_pos_memPlanarOrlicz_rectOscillation_eq_top hΦ_mono hΦ0
    (tendsto_nhdsWithin_Ioi_zero_of_convexOn hΦ_conv hΦ0
      fun _ ht ↦ nonneg_of_monotoneOn_zero hΦ_mono hΦ0 ht)
    hΦ_lim

end SaksDivergence

end PaperLib.MeasureTheory
