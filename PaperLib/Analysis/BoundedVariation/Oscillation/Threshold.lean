module

public import PaperLib.Analysis.BoundedVariation.Oscillation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.BoundedVariation.Oscillation.Embedding
import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import PaperLib.Analysis.BoundedVariation.PVariation.Regulated
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Sharp Exponent Threshold at $\alpha = 1$ and Nontrivial Witnesses for $H^{\alpha, 1}$

Exact interior ball oscillation and lower bounds for the identity map `id : ℝ → ℝ` on compact
intervals `Set.Icc a b`, supercritical blowup of `eOscHolderSeminorm` for `1 < α`, the sharp
membership characterization `MemOscHolder α ε₀ id (Set.Icc a b) volume ↔ α ≤ 1`, and active
non-vacuity / non-tautology witnesses on arbitrary nontrivial real normed spaces.

## Main declarations

- `MeasureTheory.localEssOsc_id_Icc_of_mem`, `MeasureTheory.le_eIntegratedEssOsc_id_Icc`: exact
  interior local essential oscillation and integrated oscillation lower bound for `id` on `[a, b]`.
- `MeasureTheory.memOscHolder_id_Icc_of_le_one`,
  `MeasureTheory.memOscHolder_id_Icc_zero_one_of_le_one`,
  `MeasureTheory.oscHolderSeminorm_id_Icc_pos`: membership and strict positivity of
  `oscHolderSeminorm` for `id` when `α ≤ 1`.
- `MeasureTheory.eOscHolderSeminorm_id_Icc_eq_top`,
  `MeasureTheory.eOscHolderSeminorm_id_Icc_zero_one_eq_top`,
  `MeasureTheory.not_memOscHolder_id_Icc_of_one_lt`,
  `MeasureTheory.not_memOscHolder_id_Icc_zero_one_of_one_lt`,
  `MeasureTheory.memOscHolder_id_Icc_iff`, `MeasureTheory.memOscHolder_id_Icc_zero_one_iff`:
  supercritical blowup and sharp exponent threshold `α ≤ 1`.
- `MeasureTheory.exists_memOscHolder_and_oscHolderSeminorm_pos`,
  `MeasureTheory.exists_continuous_integrableOn_and_not_memOscHolder`: active non-vacuity and
  non-tautology witnesses on any nontrivial real normed space.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Sharp exponent threshold at $\alpha = 1$ and nontrivial witnesses -/

namespace MeasureTheory

section ThresholdAndWitnesses
/-- Exact interior ball oscillation of `id : ℝ → ℝ` on `Set.Icc a b`: for `0 < ε` and
`x ∈ Set.Icc (a + ε) (b - ε)`, `localEssOsc id (Set.Icc a b) ε x volume` equals
`ENNReal.ofReal (2 * ε)`. -/
theorem localEssOsc_id_Icc_of_mem {a b ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (a + ε) (b - ε)) :
    localEssOsc (id : ℝ → ℝ) (Icc a b) ε x volume = ENNReal.ofReal (2 * ε) := by
  have hle : localEssOsc (id : ℝ → ℝ) (Icc a b) ε x volume ≤ ENNReal.ofReal (2 * ε) := by
    refine localEssOsc_le_of_forall_edist_le measurableSet_Icc fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hb1 := hy₁.1; have hb2 := hy₂.1
    rw [Metric.mem_ball] at hb1 hb2; rw [id_eq, edist_dist]
    exact ENNReal.ofReal_le_ofReal
      ((dist_triangle y₁ x y₂).trans (by rw [dist_comm x y₂]; linarith))
  refine le_antisymm hle ?_
  have hfin : localEssOsc (id : ℝ → ℝ) (Icc a b) ε x volume ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hfin]
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let η := min (δ / 4) (ε / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt : η < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  suffices hlow : 2 * ε - 2 * η ≤ (localEssOsc (id : ℝ → ℝ) (Icc a b) ε x volume).toReal by
    linarith [min_le_left (δ / 4) (ε / 2)]
  let ν := volume.restrict (Metric.ball x ε ∩ Icc a b)
  let R := Ioo (x + ε - η) (x + ε)
  let L := Ioo (x - ε) (x - ε + η)
  have hR_sub : R ⊆ Metric.ball x ε ∩ Icc a b := fun y hy ↦ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩⟩
  have hL_sub : L ⊆ Metric.ball x ε ∩ Icc a b := fun y hy ↦ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩⟩
  have hνR : ν R ≠ 0 := by
    rw [Measure.restrict_eq_self _ hR_sub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hνL : ν L ≠ 0 := by
    rw [Measure.restrict_eq_self _ hL_sub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
  by_contra hlt; push Not at hlt
  rw [localEssOsc_def] at hlt
  have hae_lt := ae_lt_of_essSup_lt hlt; rw [ae_iff] at hae_lt
  have h0 := measure_mono_null (s := R ×ˢ L) (fun ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ↦ by
    rw [mem_ofPred_eq, not_lt, id_eq, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal
      ((by linarith [hy₁.1, hy₂.2] : 2 * ε - 2 * η ≤ y₁ - y₂).trans (le_abs_self _))) hae_lt
  rw [Measure.prod_prod] at h0; exact mul_ne_zero hνR hνL h0

/-- Lower bound `(b - a) * ε` on `eIntegratedEssOsc` of `id : ℝ → ℝ` on `Set.Icc a b` for
`0 < ε ≤ (b - a) / 4`. -/
theorem le_eIntegratedEssOsc_id_Icc {a b ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ (b - a) / 4) :
    ENNReal.ofReal ((b - a) * ε) ≤ eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) ε volume := by
  calc ENNReal.ofReal ((b - a) * ε)
      ≤ ∫⁻ _x in Icc (a + ε) (b - ε), ENNReal.ofReal (2 * ε) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = ∫⁻ x in Icc (a + ε) (b - ε), localEssOsc (id : ℝ → ℝ) (Icc a b) ε x volume :=
        setLIntegral_congr_fun measurableSet_Icc fun x hx ↦
          (localEssOsc_id_Icc_of_mem hε0 hx).symm
    _ ≤ eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) ε volume := by
        rw [eIntegratedEssOsc_def]
        exact lintegral_mono'
          (Measure.restrict_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl) le_rfl

/-- For every `α ≤ 1` and `ε₀, a, b : ℝ`, the identity map `id : ℝ → ℝ` belongs to
$H^{\alpha, 1}_{\varepsilon_0}([a, b], \mathrm{volume})$. -/
theorem memOscHolder_id_Icc_of_le_one {α ε₀ a b : ℝ} (hα : α ≤ 1) :
    MemOscHolder α ε₀ (id : ℝ → ℝ) (Icc a b) volume := by
  have hid1 : HasFinitePVariationOn 1 (id : ℝ → ℝ) (Icc a b) :=
    (hasFinitePVariationOn_one_iff id (Icc a b)).mpr (BoundedVariationOn.id_Icc a b)
  by_cases hα0 : 0 < α
  · exact (hid1.of_le zero_lt_one (one_le_one_div hα0 hα)).memOscHolder_Icc hα0 hα
  · have hα_nonpos : α ≤ 0 := not_lt.mp hα0
    refine memOscHolder_iff.mpr ⟨hid1.integrableOn_Icc zero_lt_one Subset.rfl, ?_⟩
    by_cases hε₀ : ε₀ ≤ 0
    · simp [eOscHolderSeminorm_of_nonpos α hε₀]
    push Not at hε₀
    by_cases hab : b < a
    · simp [Icc_eq_empty_of_lt hab]
    have hle : eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume ≤
        ENNReal.ofReal (ε₀ ^ (-α)) * (ENNReal.ofReal (b - a) * volume (Icc a b)) := by
      rw [eOscHolderSeminorm_def]
      refine iSup₂_le fun ε hε ↦ ?_
      have hpow : ENNReal.ofReal (ε ^ (-α)) ≤ ENNReal.ofReal (ε₀ ^ (-α)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.1.le hε.2 (neg_nonneg.mpr hα_nonpos))
      have hint : eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) ε volume ≤
          ENNReal.ofReal (b - a) * volume (Icc a b) := by
        calc eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) ε volume
            ≤ ∫⁻ _x in Icc a b, ENNReal.ofReal (b - a) := by
              rw [eIntegratedEssOsc_def]
              exact lintegral_mono fun x ↦ localEssOsc_le_of_forall_edist_le measurableSet_Icc
                fun y₁ hy₁ y₂ hy₂ ↦ by
                  simp only [id_eq, edist_dist, Real.dist_eq]
                  exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
                    ⟨by linarith [hy₁.2.2, hy₂.2.1], by linarith [hy₂.2.2, hy₁.2.1]⟩)
          _ = ENNReal.ofReal (b - a) * volume (Icc a b) := setLIntegral_const _ _
      exact mul_le_mul' hpow hint
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne)) hle

/-- Specialization of `memOscHolder_id_Icc_of_le_one` to `Set.Icc 0 1`: for every `α ≤ 1` and
`ε₀ : ℝ`, `MemOscHolder α ε₀ (id : ℝ → ℝ) (Set.Icc 0 1) volume` holds. -/
theorem memOscHolder_id_Icc_zero_one_of_le_one {α ε₀ : ℝ} (hα : α ≤ 1) :
    MemOscHolder α ε₀ (id : ℝ → ℝ) (Icc 0 1) volume :=
  memOscHolder_id_Icc_of_le_one hα

/-- For `α ≤ 1`, `0 < ε₀`, and `a < b`, the real Keller seminorm of `id : ℝ → ℝ` on `Set.Icc a b`
is strictly positive. -/
theorem oscHolderSeminorm_id_Icc_pos {α ε₀ a b : ℝ} (hα : α ≤ 1) (hε₀ : 0 < ε₀) (hab : a < b) :
    0 < oscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume := by
  have hmem := memOscHolder_id_Icc_of_le_one (ε₀ := ε₀) (a := a) (b := b) hα
  rw [oscHolderSeminorm_def]
  refine ENNReal.toReal_pos ?_ hmem.eOscHolderSeminorm_ne_top
  let ε := min ε₀ ((b - a) / 4)
  have hε_pos : 0 < ε := lt_min hε₀ (by linarith)
  have hlow := le_eIntegratedEssOsc_id_Icc hε_pos (min_le_right _ _)
  have hpos_term : 0 < ENNReal.ofReal (ε ^ (-α)) * ENNReal.ofReal ((b - a) * ε) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε_pos _)).ne'
      (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hab) hε_pos)).ne'
  have hstep : ENNReal.ofReal (ε ^ (-α)) * ENNReal.ofReal ((b - a) * ε) ≤
      ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) ε volume := by gcongr
  have hε_mem : ε ∈ Ioc 0 ε₀ := ⟨hε_pos, min_le_left _ _⟩
  rw [eOscHolderSeminorm_def]
  exact (hpos_term.trans_le (hstep.trans (le_biSup (fun r ↦ ENNReal.ofReal (r ^ (-α)) *
    eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) r volume) hε_mem))).ne'

/-- **Supercritical blowup on `[a, b]`.** For `1 < α`, `0 < ε₀`, and `a < b`, the extended Keller
seminorm of `id : ℝ → ℝ` on `Set.Icc a b` equals `⊤`. -/
theorem eOscHolderSeminorm_id_Icc_eq_top {α ε₀ a b : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀)
    (hab : a < b) : eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume = ⊤ := by
  by_contra hne_top
  let K : ℝ≥0 := (eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume).toNNReal
  have hK_eq : (K : ℝ≥0∞) = eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume :=
    ENNReal.coe_toNNReal hne_top
  refine lt_irrefl (K : ℝ≥0∞) ?_; nth_rw 2 [hK_eq]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let target := (((K : ℝ) + 1) / (b - a)) ^ (-(1 / (α - 1)))
  let ε := min (min ε₀ ((b - a) / 4)) target
  have hε_pos : 0 < ε := lt_min (lt_min hε₀ (by linarith)) (Real.rpow_pos_of_pos (by positivity) _)
  have hε_mem : ε ∈ Ioc 0 ε₀ := ⟨hε_pos, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hlow_int := le_eIntegratedEssOsc_id_Icc hε_pos ((min_le_left _ _).trans (min_le_right _ _))
  have hpow_ge : ((K : ℝ) + 1) / (b - a) ≤ ε ^ (1 - α) := by
    have hle_pos : ε ^ (α - 1) ≤ (((K : ℝ) + 1) / (b - a))⁻¹ :=
      (Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hα1.le).trans_eq (by
        dsimp [target]
        rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hα1.ne',
          Real.rpow_neg_one])
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hε_pos (α - 1)) hle_pos
    rwa [inv_inv, ← Real.rpow_neg hε_pos.le, show -(α - 1) = 1 - α by ring] at hinv
  have hK_lt : (K : ℝ) < (b - a) * ε ^ (1 - α) := by linarith [(div_le_iff₀' hba).mp hpow_ge]
  calc (K : ℝ≥0∞)
      < ENNReal.ofReal ((b - a) * ε ^ (1 - α)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hK_lt
    _ = ENNReal.ofReal (ε ^ (-α)) * ENNReal.ofReal ((b - a) * ε) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]; congr 1
        have h1 : ε ^ (-α) * ε = ε ^ (1 - α) := by
          rw [← Real.rpow_add_one hε_pos.ne' (-α), show -α + 1 = 1 - α by ring]
        calc (b - a) * ε ^ (1 - α) = (b - a) * (ε ^ (-α) * ε) := by rw [h1]
          _ = ε ^ (-α) * ((b - a) * ε) := by ring
    _ ≤ ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) ε volume := by gcongr
    _ ≤ eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume := by
        rw [eOscHolderSeminorm_def]
        exact le_biSup (fun r ↦ ENNReal.ofReal (r ^ (-α)) *
          eIntegratedEssOsc (id : ℝ → ℝ) (Icc a b) r volume) hε_mem

/-- **Supercritical blowup on `[0, 1]`.** For `1 < α` and `0 < ε₀`,
`eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Set.Icc 0 1) volume = ⊤`. -/
theorem eOscHolderSeminorm_id_Icc_zero_one_eq_top {α ε₀ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) :
    eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc 0 1) volume = ⊤ :=
  eOscHolderSeminorm_id_Icc_eq_top hα hε₀ zero_lt_one

/-- For `1 < α`, `0 < ε₀`, and `a < b`, `id : ℝ → ℝ` does not belong to
$H^{\alpha, 1}_{\varepsilon_0}([a, b], \mathrm{volume})$. -/
theorem not_memOscHolder_id_Icc_of_one_lt {α ε₀ a b : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀)
    (hab : a < b) : ¬ MemOscHolder α ε₀ (id : ℝ → ℝ) (Icc a b) volume :=
  fun h ↦ h.eOscHolderSeminorm_ne_top (eOscHolderSeminorm_id_Icc_eq_top hα hε₀ hab)

/-- For `1 < α` and `0 < ε₀`, `id : ℝ → ℝ` does not belong to
$H^{\alpha, 1}_{\varepsilon_0}([0, 1], \mathrm{volume})$. -/
theorem not_memOscHolder_id_Icc_zero_one_of_one_lt {α ε₀ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) :
    ¬ MemOscHolder α ε₀ (id : ℝ → ℝ) (Icc 0 1) volume :=
  not_memOscHolder_id_Icc_of_one_lt hα hε₀ zero_lt_one

/-- **Sharp exponent threshold on `[a, b]`.** For `0 < ε₀`, `a < b`, and arbitrary `α : ℝ`,
`MemOscHolder α ε₀ (id : ℝ → ℝ) (Set.Icc a b) volume ↔ α ≤ 1`. -/
theorem memOscHolder_id_Icc_iff {α ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (hab : a < b) :
    MemOscHolder α ε₀ (id : ℝ → ℝ) (Icc a b) volume ↔ α ≤ 1 :=
  ⟨fun h ↦ le_of_not_gt fun hα ↦ not_memOscHolder_id_Icc_of_one_lt hα hε₀ hab h,
    memOscHolder_id_Icc_of_le_one⟩

/-- **Sharp exponent threshold on `[0, 1]`.** For `0 < ε₀` and arbitrary `α : ℝ` (in particular
for `0 < α`), `MemOscHolder α ε₀ (id : ℝ → ℝ) (Set.Icc 0 1) volume ↔ α ≤ 1`. -/
theorem memOscHolder_id_Icc_zero_one_iff {α ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    MemOscHolder α ε₀ (id : ℝ → ℝ) (Icc 0 1) volume ↔ α ≤ 1 :=
  memOscHolder_id_Icc_iff hε₀ zero_lt_one

private lemma eOscHolderSeminorm_smulRight_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α ε₀ : ℝ) (v : V) (s : Set ℝ) (μ : Measure ℝ) :
    eOscHolderSeminorm α ε₀ (fun x : ℝ ↦ x • v) s μ =
      ‖v‖ₑ * eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) s μ := by
  have hloc : ∀ (ε x : ℝ), localEssOsc (fun y : ℝ ↦ y • v) s ε x μ =
      ‖v‖ₑ * localEssOsc (id : ℝ → ℝ) s ε x μ := fun ε x ↦ by
    simp_rw [localEssOsc_def, id_eq, eDist_eq_eNorm_sub, ← sub_smul, eNorm_smul, mul_comm _ ‖v‖ₑ,
      ENNReal.essSup_const_mul]
  have hint : ∀ ε : ℝ, eIntegratedEssOsc (fun y : ℝ ↦ y • v) s ε μ =
      ‖v‖ₑ * eIntegratedEssOsc (id : ℝ → ℝ) s ε μ := fun ε ↦ by
    simp_rw [eIntegratedEssOsc_def, hloc, lintegral_const_mul' _ _ eNorm_ne_top]
  rw [eOscHolderSeminorm_def, eOscHolderSeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun ε ↦ ?_
  rw [ENNReal.mul_iSup]; exact iSup_congr fun _ ↦ by rw [hint, mul_left_comm]

/-- Active non-vacuity witness on any nontrivial real normed space `V`: for `α ≤ 1`, `0 < ε₀`,
and `a < b`, there exists a continuous map `f : ℝ → V` in
$H^{\alpha, 1}_{\varepsilon_0}([a, b], \mathrm{volume})$ with strictly positive
`oscHolderSeminorm`. -/
theorem exists_memOscHolder_and_oscHolderSeminorm_pos {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] {α ε₀ a b : ℝ} (hα : α ≤ 1) (hε₀ : 0 < ε₀) (hab : a < b) :
    ∃ f : ℝ → V, Continuous f ∧ MemOscHolder α ε₀ f (Icc a b) volume ∧
      0 < oscHolderSeminorm α ε₀ f (Icc a b) volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hid := memOscHolder_id_Icc_of_le_one (ε₀ := ε₀) (a := a) (b := b) hα
  have hsemi_eq : eOscHolderSeminorm α ε₀ (fun x : ℝ ↦ L x) (Icc a b) volume =
      ‖v‖ₑ * eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume :=
    eOscHolderSeminorm_smulRight_id α ε₀ v (Icc a b) volume
  refine ⟨fun x ↦ L x, L.continuous, memOscHolder_iff.mpr ⟨L.integrable_comp hid.integrableOn, ?_⟩,
    ?_⟩
  · rw [hsemi_eq]; exact ENNReal.mul_ne_top eNorm_ne_top hid.eOscHolderSeminorm_ne_top
  · rw [oscHolderSeminorm_def, hsemi_eq, ENNReal.toReal_mul, toReal_eNorm, ← oscHolderSeminorm_def]
    exact mul_pos (norm_pos_iff.mpr hv) (oscHolderSeminorm_id_Icc_pos hα hε₀ hab)

/-- Non-tautology witness on any nontrivial real normed space `V`: for `1 < α`, `0 < ε₀`, and
`a < b`, there exists a continuous, Bochner-integrable map `f : ℝ → V` on `Set.Icc a b` satisfying
`¬ MemOscHolder α ε₀ f (Set.Icc a b) volume`. -/
theorem exists_continuous_integrableOn_and_not_memOscHolder {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Nontrivial V] {α ε₀ a b : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hab : a < b) :
    ∃ f : ℝ → V, Continuous f ∧ IntegrableOn f (Icc a b) volume ∧
      ¬ MemOscHolder α ε₀ f (Icc a b) volume := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  have hid_int : IntegrableOn (id : ℝ → ℝ) (Icc a b) volume :=
    (memOscHolder_id_Icc_of_le_one (α := 1) (ε₀ := ε₀) (a := a) (b := b) le_rfl).integrableOn
  have hsemi_eq : eOscHolderSeminorm α ε₀ (fun x : ℝ ↦ L x) (Icc a b) volume =
      ‖v‖ₑ * eOscHolderSeminorm α ε₀ (id : ℝ → ℝ) (Icc a b) volume :=
    eOscHolderSeminorm_smulRight_id α ε₀ v (Icc a b) volume
  refine ⟨fun x ↦ L x, L.continuous, L.integrable_comp hid_int, fun hmem ↦
    hmem.eOscHolderSeminorm_ne_top ?_⟩
  rw [hsemi_eq, eOscHolderSeminorm_id_Icc_eq_top hα hε₀ hab,
    ENNReal.mul_top (eNorm_ne_zero.mpr hv)]
end ThresholdAndWitnesses

end MeasureTheory
