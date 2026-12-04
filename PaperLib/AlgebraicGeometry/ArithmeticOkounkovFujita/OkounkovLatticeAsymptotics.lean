module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Series
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Measure

/-!
# Polyhedral Level Approximation for Graded Valuation Semigroups

This module proves the polyhedral level-approximation theorem `exists_level_volume_gt_semigroup`
for bounded graded semigroups `S ⊆ (Fin d → ℤ) × ℕ`, complementing the Khovanskii–Lazarsfeld–Mustaţă
volume asymptotics in `PaperLib.AlgebraicGeometry.NewtonOkounkov.VolumeAsymptotics.Volume`.

## Main declarations

* `AlgebraicGeometry.ArithmeticOkounkovFujita.exists_level_volume_gt_semigroup`:
  if `b < volume.real (Δ(S))` for a bounded graded semigroup `S`, then there exists a positive
  level `q ≥ 1` whose rescaled convex hull `convexHull ℝ (S.scaledLevel (intPiCastAddHom d) q)`
  already has Lebesgue volume strictly greater than `b`.
-/

namespace AlgebraicGeometry.ArithmeticOkounkovFujita

open Set Filter MeasureTheory
open scoped Pointwise

public section

private lemma scaledLevel_subset_prod {M E α : Type*} [AddCommMonoid M] [AddCommMonoid E]
    [Module ℝ E] (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {t : Finset α} {f : α → ℕ}
    (hf : ∀ j ∈ t, 1 ≤ f j) {i : α} (hi : i ∈ t) :
    S.scaledLevel ι (f i) ⊆ S.scaledLevel ι (∏ j ∈ t, f j) := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem f hi
  have hp : 0 < ∏ j ∈ t, f j := Finset.prod_pos hf
  rw [hk, mul_comm]
  exact S.scaledLevel_subset_mul ι (hf i hi)
    (Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk; omega)

private lemma interior_core_subset_iUnion_scaledLevel {d : ℕ}
    {S : AddSubmonoid ((Fin d → ℤ) × ℕ)} :
    interior (S.newtonOkounkovCore (intPiCastAddHom d)) ⊆
      ⋃ q : {q : ℕ // 1 ≤ q},
        interior (convexHull ℝ (S.scaledLevel (intPiCastAddHom d) q.1)) := by
  intro z hz
  let ι := intPiCastAddHom d
  obtain ⟨B_aff, hzB, hBC⟩ :=
    exists_mem_interior_convexHull_affineBasis (isOpen_interior.mem_nhds hz)
  have hB : ∀ i, ∃ q : ℕ, 1 ≤ q ∧ B_aff i ∈ convexHull ℝ (S.scaledLevel ι q) := fun i ↦ by
    have huC : B_aff i ∈ S.newtonOkounkovCore ι := ((subset_convexHull ℝ _).trans
      (hBC.trans interior_subset)) (Set.mem_range_self i)
    rw [S.newtonOkounkovCore_eq_iUnion_convexHull ι, mem_iUnion₂] at huC
    obtain ⟨q, hq, huq⟩ := huC
    exact ⟨q, hq, huq⟩
  choose qf hqf1 hqf_mem using hB
  refine mem_iUnion.mpr ⟨⟨∏ i, qf i, Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ hqf1 i)⟩,
    interior_mono (convexHull_min ?_ (convex_convexHull ℝ _)) hzB⟩
  rintro _ ⟨i, rfl⟩
  exact convexHull_mono (scaledLevel_subset_prod S ι (fun w _ ↦ hqf1 w) (Finset.mem_univ i))
    (hqf_mem i)

/-- Polyhedral level approximation: if `b < volume.real (Δ(S))` for a bounded semigroup `S`,
some positive level `q ≥ 1` has `b < volume.real (convexHull ℝ (S.scaledLevel ι q))`. -/
theorem exists_level_volume_gt_semigroup {d : ℕ} {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hbdd : Bornology.IsBounded (S.rescaledPoints (intPiCastAddHom d))) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b < volume.real (S.newtonOkounkovBody (intPiCastAddHom d))) :
    ∃ q : ℕ, 1 ≤ q ∧
      b < volume.real (convexHull ℝ (S.scaledLevel (intPiCastAddHom d) q)) := by
  classical
  let ι := intPiCastAddHom d
  let Δ := S.newtonOkounkovBody ι
  let C₀ := S.newtonOkounkovCore ι
  have hvol_pos : 0 < volume Δ := pos_iff_ne_zero.mpr fun h0 ↦ by
    have h0' : volume (S.newtonOkounkovBody (intPiCastAddHom d)) = 0 := h0
    have hlt := lt_of_le_of_lt hb0 hb
    simp [Measure.real, h0'] at hlt
  have haff_Δ : affineSpan ℝ Δ = ⊤ :=
    ((S.convex_newtonOkounkovBody ι).addHaar_pos_iff_affineSpan_eq_top).mp hvol_pos
  have haff_C₀ : affineSpan ℝ C₀ = ⊤ := top_unique (haff_Δ ▸ affineSpan_le.mpr
    ((S.newtonOkounkovBody_def ι).trans_subset (closure_minimal (subset_affineSpan ℝ C₀)
      (AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ C₀)))))
  obtain ⟨p₀, hp₀⟩ :=
    ((S.convex_newtonOkounkovCore ι).interior_nonempty_iff_affineSpan_eq_top).mpr haff_C₀
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
      (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨k₀, hb_lam⟩ := ((tendsto_order.mp (by
    simpa only [one_pow, one_mul] using (h1.pow d).mul_const (volume.real Δ))).1 b hb).exists
  let lam : ℝ := 1 - 1 / ((k₀ : ℝ) + 2)
  have hlam1 : lam < 1 := sub_lt_self 1 (by positivity)
  have hlam0 : 0 < lam := sub_pos.mpr ((div_lt_one (by positivity)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) k₀]))
  let K₀ : Set (Fin d → ℝ) := ((1 - lam) • p₀) +ᵥ (lam • Δ)
  have hK₀_sub : K₀ ⊆ interior C₀ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (S.convex_newtonOkounkovCore ι).combo_interior_closure_mem_interior hp₀
      ((S.newtonOkounkovBody_def ι) ▸ hx) (sub_pos.mpr hlam1) hlam0.le (sub_add_cancel 1 lam)
  have hK₀_vol : volume.real K₀ = lam ^ d * volume.real Δ := by
    rw [measureReal_def, measure_vadd, Measure.addHaar_smul_of_nonneg volume hlam0.le]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hlam0.le d), ← measureReal_def]
  obtain ⟨t, ht⟩ := (((S.isCompact_newtonOkounkovBody hbdd).smul lam).vadd
    ((1 - lam) • p₀)).elim_finite_subcover _ (fun _ ↦ isOpen_interior)
      (hK₀_sub.trans interior_core_subset_iUnion_scaledLevel)
  let q : ℕ := ∏ i ∈ t, i.1
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ i.2)
  have hK₀_P : K₀ ⊆ convexHull ℝ (S.scaledLevel ι q) := ht.trans (iUnion₂_subset fun i hit ↦
    interior_subset.trans (convexHull_mono (scaledLevel_subset_prod S ι (fun j _ ↦ j.2) hit)))
  have hP_fin : volume (convexHull ℝ (S.scaledLevel ι q)) ≠ ⊤ := ne_top_of_le_ne_top
    (S.isBounded_newtonOkounkovBody hbdd).measure_lt_top.ne (measure_mono
      ((S.newtonOkounkovCore_def ι ▸ convexHull_mono (S.scaledLevel_subset_rescaledPoints ι hq1)
        ).trans (S.newtonOkounkovCore_subset_newtonOkounkovBody ι)))
  exact ⟨q, hq1, hb_lam.trans_le (hK₀_vol ▸ ENNReal.toReal_mono hP_fin (measure_mono hK₀_P))⟩

end

end AlgebraicGeometry.ArithmeticOkounkovFujita
