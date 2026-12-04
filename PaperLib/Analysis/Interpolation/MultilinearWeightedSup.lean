module

public import PaperLib.Analysis.Interpolation.MultilinearWeighted

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted Multilinear Complex Interpolation and Countable Maximal Extensions

This module completes the weighted multilinear complex interpolation theory built on
`PaperLib.Analysis.Interpolation.MultilinearWeighted`:

1. **Step 2 (Quantization and telescoping convergence)**: constructs simultaneous weight-level and
   value quantizations and applies `MeasureTheory.eLpNorm_multilinear_quantized_le` together with
   `MeasureTheory.eLpNorm_multilinear_le_of_approx_seq` to arbitrary functions in
   `MeasureTheory.boundedFiniteSupportSubmodule` and `MeasureTheory.boundedCompactSupportSubmodule`,
   proving weighted multilinear complex interpolation with change of measures for arbitrary
   positive exponents `0 < p₀ j, p₁ j, P₀, P₁ < ∞` (including the quasi-Banach target regime
   `0 < P < 1`) and arbitrary complex normed target spaces `B`.
2. **Step 3 (Countable maximal extensions)**: linearizes finite subfamilies into `PiLp ⊤`
   (`ℓ^∞(F; B)`) and applies monotone convergence to bound `y ↦ ⨆ i : ι, ‖T i f y‖ₑ` for any
   countable family `T : ι → MultilinearMap ℂ ... (β → B)`.
3. **Non-vacuity and sharpness witnesses**: concrete quasi-Banach bilinear witness
   (`m = 2`, `p_j = 3/2`, `P = 3/4 < 1`), countable maximal witness, negative membership witness
   (`(1 : ℝ → ℂ) ∉ boundedCompactSupportSubmodule volume`), and sharpness of `M₀^(1-θ) * M₁^θ`.

## Main declarations

- `MeasureTheory.multilinear_weighted_interpolation`: weighted multilinear complex interpolation
  for `B`-valued `m`-linear operators on `boundedFiniteSupportSubmodule` (allowing `0 < P < 1`).
- `MeasureTheory.multilinear_weighted_interpolation_compactSupport`,
  `MeasureTheory.multilinear_unweighted_weighted_interpolation_compactSupport`: specializations to
  `boundedCompactSupportSubmodule` on locally finite Borel spaces, including the unweighted-left
  change-of-measure formulation.
- `MeasureTheory.multisublinear_sup_weighted_interpolation`,
  `MeasureTheory.multisublinear_sup_weighted_interpolation_compactSupport`,
  `MeasureTheory.multisublinear_sup_unweighted_weighted_interpolation_compactSupport`: countable
  maximal extensions bounding `⨆ i : ι, ‖T i f y‖ₑ` via finite-subset `ℓ^∞(F)` linearizability and
  monotone convergence.
- `MeasureTheory.multilinear_weighted_quasiBanach_witness`,
  `MeasureTheory.multisublinear_sup_weighted_witness`,
  `MeasureTheory.const_one_notMem_boundedCompactSupportSubmodule_real`,
  `MeasureTheory.multilinear_weighted_sharp_const`: non-vacuity, negative membership, and
  sharpness witnesses.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace MeasureTheory

section MultilinearWeightedMain

/-! ### 1. Carrier-Based Weighted Multilinear Complex Interpolation -/

private def truncStep (δ a : ℝ) : ℤ :=
  if 0 ≤ a then ⌊a / δ⌋ else -⌊(-a) / δ⌋

private lemma measurable_truncStep (δ : ℝ) : Measurable (truncStep δ) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Int.measurable_floor.comp (measurable_id.div_const δ))
    ((Int.measurable_floor.comp (measurable_neg.div_const δ)).neg)

private lemma floor_div_mul_bounds {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) :
    0 ≤ (⌊a / δ⌋ : ℝ) * δ ∧ (⌊a / δ⌋ : ℝ) * δ ≤ a ∧ a - (⌊a / δ⌋ : ℝ) * δ ≤ δ := by
  have h1 := (mul_le_mul_of_nonneg_right (Int.floor_le (a / δ)) hδ.le).trans_eq
    (div_mul_cancel₀ a hδ.ne')
  have h2 : a < ((⌊a / δ⌋ : ℝ) + 1) * δ := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (a / δ)) hδ
    rwa [div_mul_cancel₀ a hδ.ne'] at this
  exact ⟨mul_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 (div_nonneg ha hδ.le))) hδ.le,
    h1, by linarith⟩

private lemma abs_truncStep_mul_le {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    |(truncStep δ a : ℝ) * δ| ≤ |a| := by
  dsimp only [truncStep]; split_ifs with ha
  · obtain ⟨h0, h1, _⟩ := floor_div_mul_bounds hδ ha
    rwa [abs_of_nonneg h0, abs_of_nonneg ha]
  · obtain ⟨h0, h1, _⟩ := floor_div_mul_bounds hδ (neg_nonneg.2 (not_le.1 ha).le)
    rwa [Int.cast_neg, neg_mul, abs_neg, abs_of_nonneg h0, abs_of_neg (not_le.1 ha)]

private lemma abs_sub_truncStep_mul_le {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    |a - (truncStep δ a : ℝ) * δ| ≤ δ := by
  dsimp only [truncStep]; split_ifs with ha
  · obtain ⟨_, h1, h2⟩ := floor_div_mul_bounds hδ ha
    rwa [abs_of_nonneg (sub_nonneg.2 h1)]
  · obtain ⟨_, h1, h2⟩ := floor_div_mul_bounds hδ (neg_nonneg.2 (not_le.1 ha).le)
    rw [Int.cast_neg, neg_mul, sub_neg_eq_add, abs_of_nonpos (by linarith)]; linarith

private lemma truncStep_mem_Icc {δ C : ℝ} (hδ : 0 < δ) {a : ℝ} (ha : |a| ≤ C) :
    truncStep δ a ∈ Finset.Icc (-⌈max C 0 / δ⌉) ⌈max C 0 / δ⌉ := by
  rw [Finset.mem_Icc]
  have h1 := abs_truncStep_mul_le hδ a
  rw [abs_mul, abs_of_pos hδ] at h1
  have habs := abs_le.1 (((le_div_iff₀ hδ).2 (h1.trans (ha.trans (le_max_left C 0)))).trans
    (Int.le_ceil _))
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

private def quantGrid (L M : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Finset.Ico (-(M : ℤ)) M) ×ˢ (Finset.Ico (-(M : ℤ)) M) ×ˢ
    (Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L)

private def quantVal (δ : ℝ) (k : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  (((k.2.2.1 : ℝ) * δ : ℝ) : ℂ) + (((k.2.2.2 : ℝ) * δ : ℝ) : ℂ) * I

private def quantPiece {α : Type*} (E Z : Set α) (f' : α → ℂ) (w₀' w₁' : α → ℝ≥0∞)
    (γ δ : ℝ) (k : ℤ × ℤ × ℤ × ℤ) : Set α :=
  (E \ Z) ∩
    {x | ENNReal.ofReal (γ ^ k.1) ≤ w₀' x ∧ w₀' x < ENNReal.ofReal (γ ^ (k.1 + 1))} ∩
    {x | ENNReal.ofReal (γ ^ k.2.1) ≤ w₁' x ∧ w₁' x < ENNReal.ofReal (γ ^ (k.2.1 + 1))} ∩
    {x | truncStep δ (f' x).re = k.2.2.1 ∧ truncStep δ (f' x).im = k.2.2.2}

private lemma measurableSet_quantPiece {α : Type*} [MeasurableSpace α] {E Z : Set α}
    (hE : MeasurableSet E) (hZ : MeasurableSet Z) {f' : α → ℂ} (hf' : Measurable f')
    {w₀' w₁' : α → ℝ≥0∞} (hw₀' : Measurable w₀') (hw₁' : Measurable w₁') (γ δ : ℝ)
    (k : ℤ × ℤ × ℤ × ℤ) : MeasurableSet (quantPiece E Z f' w₀' w₁' γ δ k) :=
  ((((hE.diff hZ).inter ((measurableSet_le measurable_const hw₀').inter
    (measurableSet_lt hw₀' measurable_const))).inter
    ((measurableSet_le measurable_const hw₁').inter (measurableSet_lt hw₁' measurable_const))).inter
    ((measurableSet_eq_fun ((measurable_truncStep δ).comp (Complex.measurable_re.comp hf'))
      measurable_const).inter
      (measurableSet_eq_fun ((measurable_truncStep δ).comp (Complex.measurable_im.comp hf'))
        measurable_const)))

private lemma pairwiseDisjoint_quantPiece {α : Type*} (E Z : Set α) (f' : α → ℂ)
    (w₀' w₁' : α → ℝ≥0∞) {γ : ℝ} (hγ : 1 < γ) (δ : ℝ) :
    (univ : Set (ℤ × ℤ × ℤ × ℤ)).PairwiseDisjoint (quantPiece E Z f' w₀' w₁' γ δ) := by
  intro k₁ _ k₂ _ hne
  refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne ?_
  have heq_z {r₁ r₂ : ℤ} {w : ℝ≥0∞}
      (h1 : ENNReal.ofReal (γ ^ r₁) ≤ w ∧ w < ENNReal.ofReal (γ ^ (r₁ + 1)))
      (h2 : ENNReal.ofReal (γ ^ r₂) ≤ w ∧ w < ENNReal.ofReal (γ ^ (r₂ + 1))) : r₁ = r₂ := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hlt
    · exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ hγ.le (by omega))).trans
        h2.1) h1.2
    · exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ hγ.le (by omega))).trans
        h1.1) h2.2
  exact Prod.ext (heq_z hx₁.1.1.2 hx₂.1.1.2) (Prod.ext (heq_z hx₁.1.2 hx₂.1.2)
    (Prod.ext (hx₁.2.1.symm.trans hx₂.2.1) (hx₁.2.2.symm.trans hx₂.2.2)))

private lemma norm_quantVal_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} {k : ℤ × ℤ × ℤ × ℤ}
    (hre : truncStep δ z.re = k.2.2.1) (him : truncStep δ z.im = k.2.2.2) :
    ‖quantVal δ k‖ ≤ ‖z‖ ∧ ‖z - quantVal δ k‖ ≤ 2 * δ := by
  have h1 : |((k.2.2.1 : ℝ) * δ)| ≤ |z.re| := hre ▸ abs_truncStep_mul_le hδ z.re
  have h2 : |((k.2.2.2 : ℝ) * δ)| ≤ |z.im| := him ▸ abs_truncStep_mul_le hδ z.im
  have h3 : |z.re - (k.2.2.1 : ℝ) * δ| ≤ δ := hre ▸ abs_sub_truncStep_mul_le hδ z.re
  have h4 : |z.im - (k.2.2.2 : ℝ) * δ| ≤ δ := him ▸ abs_sub_truncStep_mul_le hδ z.im
  have hq_re : (quantVal δ k).re = (k.2.2.1 : ℝ) * δ := by simp [quantVal]
  have hq_im : (quantVal δ k).im = (k.2.2.2 : ℝ) * δ := by simp [quantVal]
  refine ⟨?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, hq_re, hq_im]
    nlinarith [sq_le_sq.2 h1, sq_le_sq.2 h2]
  · calc ‖z - quantVal δ k‖
        ≤ |(z - quantVal δ k).re| + |(z - quantVal δ k).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |z.re - (k.2.2.1 : ℝ) * δ| + |z.im - (k.2.2.2 : ℝ) * δ| := by simp [hq_re, hq_im]
      _ ≤ 2 * δ := by linarith

private lemma exists_zpow_bin {γ t : ℝ} (hγ : 1 < γ) (ht : 0 < t) {M : ℕ}
    (hlo : γ ^ (-(M : ℤ)) ≤ t) (hhi : t < γ ^ (M : ℤ)) :
    ∃ r ∈ Finset.Ico (-(M : ℤ)) M, γ ^ r ≤ t ∧ t < γ ^ (r + 1) := by
  have hlogγ : 0 < Real.log γ := Real.log_pos hγ
  let r : ℤ := ⌊Real.log t / Real.log γ⌋
  have hpow_eq (z : ℤ) : γ ^ z = Real.exp ((z : ℝ) * Real.log γ) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (zero_lt_one.trans hγ), mul_comm]
  have hle : γ ^ r ≤ t := by
    rw [hpow_eq, ← Real.exp_log ht]
    exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (Int.floor_le _) hlogγ.le).trans_eq
      (div_mul_cancel₀ _ hlogγ.ne'))
  have hlt : t < γ ^ (r + 1) := by
    rw [hpow_eq, ← Real.exp_log ht]; refine Real.exp_lt_exp.2 ?_
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (Real.log t / Real.log γ)) hlogγ
    rw [div_mul_cancel₀ _ hlogγ.ne'] at this; simpa [Int.cast_add, Int.cast_one] using this
  have hr_ge : -(M : ℤ) ≤ r := by
    refine Int.le_floor.2 ((le_div_iff₀ hlogγ).2 ?_)
    have hlog := Real.log_le_log (zpow_pos (zero_lt_one.trans hγ) _) hlo
    rwa [hpow_eq, Real.log_exp] at hlog
  have hr_lt : r < (M : ℤ) := by
    by_contra hge; push Not at hge
    exact not_lt_of_ge ((zpow_le_zpow_right₀ hγ.le hge).trans hle) hhi
  exact ⟨r, Finset.mem_Ico.2 ⟨hr_ge, hr_lt⟩, hle, hlt⟩

private lemma one_add_inv_zpow_ge (n : ℕ) :
    (n : ℝ) + 2 ≤ (1 + 1 / ((n : ℝ) + 1)) ^ (((n + 1) ^ 2 : ℕ) : ℤ) := by
  rw [zpow_natCast]
  have hge : (-2 : ℝ) ≤ 1 / ((n : ℝ) + 1) :=
    (by norm_num : (-2 : ℝ) ≤ 0).trans (div_nonneg zero_le_one
      (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h1 := one_add_mul_le_pow hge ((n + 1) ^ 2)
  have hne : (n : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 1 + (((n + 1) ^ 2 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = (n : ℝ) + 2 := by
    push_cast; field_simp; ring
  linarith

private lemma interpExponent_symm (p₀ p₁ θ : ℝ) :
    interpExponent p₁ p₀ (1 - θ) = interpExponent p₀ p₁ θ := by
  simp only [interpExponent_def, sub_sub_cancel]; ring_nf

private lemma steinWeissWeight_symm {α : Type*} (p₀ p₁ θ : ℝ) (w₀ w₁ : α → ℝ≥0∞) :
    steinWeissWeight p₁ p₀ (1 - θ) w₁ w₀ = steinWeissWeight p₀ p₁ θ w₀ w₁ := by
  ext x; simp only [steinWeissWeight_def, sub_sub_cancel, interpExponent_symm]; rw [mul_comm]

/-- Core carrier-based weighted multilinear interpolation assuming endpoint-0 `MemLp`. -/
private theorem eLpNorm_multilinear_le_of_carrier_left
    {m : ℕ} {α : Type*} [MeasurableSpace α] {β B : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j))
    (hw₀_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₀ j x ∧ w₀ j x < ⊤)
    (hw₁_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₁ j x ∧ w₁ j x < ⊤)
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ g : ∀ j, W j, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₁) (ν.withDensity v₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    (f : ∀ j, W j)
    (hf_meas : ∀ j, AEStronglyMeasurable (f j : α → ℂ) (μ j))
    (hf_bd : ∀ j, ∃ C : ℝ, ∀ x, ‖(f j : α → ℂ) x‖ ≤ C)
    (E : Fin m → Set α) (hE_meas : ∀ j, MeasurableSet (E j)) (hE_fin : ∀ j, (μ j) (E j) < ⊤)
    (hE_zero : ∀ j x, x ∉ E j → (f j : α → ℂ) x = 0)
    (hA_memW : ∀ j (A : Set α), MeasurableSet A → A ⊆ E j → A.indicator (1 : α → ℂ) ∈ W j)
    (hf₀ : ∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) :
    eLpNorm (T f) (ENNReal.ofReal (interpExponent P₀ P₁ θ))
        (ν.withDensity (steinWeissWeight P₀ P₁ θ v₀ v₁)) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (interpExponent (p₀ j) (p₁ j) θ))
          ((μ j).withDensity (steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j))) := by
  classical
  let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
  let P : ℝ := interpExponent P₀ P₁ θ
  let w : Fin m → α → ℝ≥0∞ := fun j ↦ steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)
  let v : β → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hP : 0 < P := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hp : ∀ j, 0 < p j := fun j ↦ interpExponent_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  have hw_meas : ∀ j, AEMeasurable (w j) (μ j) := fun j ↦
    aemeasurable_steinWeissWeight (hw₀_meas j) (hw₁_meas j)
  by_cases hzero : ∃ j : Fin m,
      eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hwj₀_pos : ∀ᵐ x ∂(μ j₀), 0 < w j₀ x ∧ w j₀ x < ⊤ := by
      filter_upwards [hw₀_pos j₀, hw₁_pos j₀] with x h0 h1
      dsimp only [w]; rw [steinWeissWeight_def]
      have h0p : 0 < w₀ j₀ x ^ ((1 - θ) / p₀ j₀) := ENNReal.rpow_pos h0.1 h0.2.ne
      have h1p : 0 < w₁ j₀ x ^ (θ / p₁ j₀) := ENNReal.rpow_pos h1.1 h1.2.ne
      have hmul_top : w₀ j₀ x ^ ((1 - θ) / p₀ j₀) * w₁ j₀ x ^ (θ / p₁ j₀) < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (div_nonneg h1θ.le (hp₀ j₀).le) h0.2.ne)
          (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hθ.1.le (hp₁ j₀).le) h1.2.ne)
      exact ⟨ENNReal.rpow_pos (ENNReal.mul_pos h0p.ne' h1p.ne') hmul_top.ne,
        ENNReal.rpow_lt_top_of_nonneg (hp j₀).le hmul_top.ne⟩
    have hf_ae0 : (f j₀ : α → ℂ) =ᵐ[μ j₀] 0 :=
      (ae_withDensity_iff_of_pos_lt_top (hw_meas j₀) hwj₀_pos).1
        ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (hp j₀)).ne').1 hj₀)
    have hf0_norm : eLpNorm (f j₀ : α → ℂ) (ENNReal.ofReal (p₀ j₀))
        ((μ j₀).withDensity (w₀ j₀)) = 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 (hp₀ j₀)).ne').2
        ((ae_withDensity_iff_of_pos_lt_top (hw₀_meas j₀) (hw₀_pos j₀)).2 hf_ae0)
    have hT0 : eLpNorm (T f) (ENNReal.ofReal P₀) (ν.withDensity v₀) = 0 :=
      le_antisymm ((hbound₀ f hf₀).trans (by
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hf0_norm, mul_zero])) zero_le
    have hT_ae0 : T f =ᵐ[ν] 0 :=
      (ae_withDensity_iff_of_pos_lt_top hv₀_meas hv₀_pos).1
        ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hP₀).ne').1 hT0)
    rw [(eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hP).ne').2
      (withDensity_absolutelyContinuous ν v hT_ae0)]
    exact zero_le
  push Not at hzero
  choose C hC using hf_bd
  let f' (j : Fin m) : α → ℂ := (hf_meas j).mk (f j : α → ℂ)
  have hf'_meas (j : Fin m) : Measurable (f' j) := (hf_meas j).stronglyMeasurable_mk.measurable
  let w₀' (j : Fin m) : α → ℝ≥0∞ := (hw₀_meas j).mk (w₀ j)
  let w₁' (j : Fin m) : α → ℝ≥0∞ := (hw₁_meas j).mk (w₁ j)
  have hbad_null (j : Fin m) :
      ∃ Z : Set α, MeasurableSet Z ∧ (μ j) Z = 0 ∧
        ∀ x, x ∉ Z → (f j : α → ℂ) x = f' j x ∧ w₀ j x = w₀' j x ∧ w₁ j x = w₁' j x ∧
          0 < w₀ j x ∧ w₀ j x < ⊤ ∧ 0 < w₁ j x ∧ w₁ j x < ⊤ := by
    have hae : ∀ᵐ x ∂(μ j), (f j : α → ℂ) x = f' j x ∧ w₀ j x = w₀' j x ∧ w₁ j x = w₁' j x ∧
        0 < w₀ j x ∧ w₀ j x < ⊤ ∧ 0 < w₁ j x ∧ w₁ j x < ⊤ := by
      filter_upwards [(hf_meas j).ae_eq_mk, (hw₀_meas j).ae_eq_mk, (hw₁_meas j).ae_eq_mk,
        hw₀_pos j, hw₁_pos j] with x h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4.1, h4.2, h5.1, h5.2⟩
    obtain ⟨Z, hsub, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
    exact ⟨Z, hZm, hZ0, fun x hx ↦ by_contra fun hnot ↦ hx (hsub hnot)⟩
  choose Z hZ_meas hZ_zero hZ_good using hbad_null
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let γ (n : ℕ) : ℝ := 1 + δ n
  have hδ_pos (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hγ_gt1 (n : ℕ) : 1 < γ n := by dsimp only [γ]; linarith [hδ_pos n]
  have hγ_pos (n : ℕ) : 0 < γ n := zero_lt_one.trans (hγ_gt1 n)
  let S (n : ℕ) (j : Fin m) : Finset (ℤ × ℤ × ℤ × ℤ) :=
    quantGrid (Nat.ceil (max (C j) 0 / δ n)) ((n + 1) ^ 2)
  let A (n : ℕ) (j : Fin m) (k : ℤ × ℤ × ℤ × ℤ) : Set α :=
    quantPiece (E j) (Z j) (f' j) (w₀' j) (w₁' j) (γ n) (δ n) k
  let c (n : ℕ) (_j : Fin m) (k : ℤ × ℤ × ℤ × ℤ) : ℂ := quantVal (δ n) k
  let u₀ (n : ℕ) (_j : Fin m) (k : ℤ × ℤ × ℤ × ℤ) : ℝ := γ n ^ (k.1 + 1)
  let u₁ (n : ℕ) (_j : Fin m) (k : ℤ × ℤ × ℤ × ℤ) : ℝ := γ n ^ (k.2.1 + 1)
  have hA_meas (n : ℕ) (j : Fin m) (k : ℤ × ℤ × ℤ × ℤ) : MeasurableSet (A n j k) :=
    measurableSet_quantPiece (hE_meas j) (hZ_meas j) (hf'_meas j) (hw₀_meas j).measurable_mk
      (hw₁_meas j).measurable_mk _ _ k
  have hA_sub (n : ℕ) (j : Fin m) (k : ℤ × ℤ × ℤ × ℤ) : A n j k ⊆ E j := fun _ hx ↦ hx.1.1.1.1
  have hA_mem (n : ℕ) (j : Fin m) (k : ℤ × ℤ × ℤ × ℤ) : (A n j k).indicator (1 : α → ℂ) ∈ W j :=
    hA_memW j (A n j k) (hA_meas n j k) (hA_sub n j k)
  have hA_disj (n : ℕ) (j : Fin m) : (S n j : Set _).PairwiseDisjoint (A n j) :=
    (pairwiseDisjoint_quantPiece (E j) (Z j) (f' j) (w₀' j) (w₁' j) (hγ_gt1 n) (δ n)).subset
      (subset_univ _)
  let sW (n : ℕ) : ∀ j : Fin m, W j := fun j ↦
    ∑ k ∈ (S n j).attach, c n j k.1 • (⟨(A n j k.1).indicator 1, hA_mem n j k.1⟩ : W j)
  have hsW_val (n : ℕ) (j : Fin m) (x : α) :
      (sW n j : α → ℂ) x = ∑ k ∈ (S n j).attach, (A n j k.1).indicator (fun _ ↦ c n j k.1) x := by
    dsimp only [sW]; rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul, Pi.smul_apply]; by_cases hx : x ∈ A n j k.1 <;> simp [hx]
  have hsW_norm_le (n : ℕ) (j : Fin m) : ∀ᵐ x ∂(μ j), ‖(sW n j : α → ℂ) x‖ ≤ ‖(f j : α → ℂ) x‖ := by
    refine measure_mono_null (t := Z j) (fun x hx ↦ by_contra fun hnotZ ↦ hx ?_) (hZ_zero j)
    change ‖(sW n j : α → ℂ) x‖ ≤ ‖(f j : α → ℂ) x‖; rw [hsW_val n j x]
    by_cases hex : ∃ k ∈ (S n j).attach, x ∈ A n j k.1
    · obtain ⟨k, hk, hxk⟩ := hex
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ indicator_of_notMem (fun hx' ↦
          (hA_disj n j k'.2 k.2 (Subtype.coe_ne_coe.2 hne)).le_bot ⟨hx', hxk⟩) _)
          (fun hnot ↦ absurd hk hnot), indicator_of_mem hxk, (hZ_good j x hnotZ).1]
      exact (norm_quantVal_le (hδ_pos n) hxk.2.1 hxk.2.2).1
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hex k hk) _, norm_zero]
      exact norm_nonneg _
  have hsW_tendsto (j : Fin m) :
      ∀ᵐ x ∂(μ j), Tendsto (fun n ↦ (sW n j : α → ℂ) x) atTop (𝓝 ((f j : α → ℂ) x)) := by
    refine measure_mono_null (t := Z j) (fun x hx ↦ by_contra fun hnotZ ↦ hx ?_) (hZ_zero j)
    by_cases hxE : x ∈ E j
    · obtain ⟨hfx, hw0x, hw1x, hw0p, hw0t, hw1p, hw1t⟩ := hZ_good j x hnotZ
      have hw0r : 0 < (w₀ j x).toReal := ENNReal.toReal_pos hw0p.ne' hw0t.ne
      have hw1r : 0 < (w₁ j x).toReal := ENNReal.toReal_pos hw1p.ne' hw1t.ne
      obtain ⟨N, hN⟩ := exists_nat_gt (max (max (w₀ j x).toReal (w₀ j x).toReal⁻¹)
        (max (w₁ j x).toReal (w₁ j x).toReal⁻¹))
      have hdiff_le (n : ℕ) (hn : N ≤ n) : ‖(f j : α → ℂ) x - (sW n j : α → ℂ) x‖ ≤ 2 * δ n := by
        have hpow_gt : max (max (w₀ j x).toReal (w₀ j x).toReal⁻¹)
            (max (w₁ j x).toReal (w₁ j x).toReal⁻¹) < γ n ^ (((n + 1) ^ 2 : ℕ) : ℤ) :=
          hN.trans ((show (N : ℝ) < (n : ℝ) + 2 by exact_mod_cast (by omega : N < n + 2)).trans_le
            (one_add_inv_zpow_ge n))
        have hlo {t : ℝ} (ht : 0 < t) (hinv : t⁻¹ < γ n ^ (((n + 1) ^ 2 : ℕ) : ℤ)) :
            γ n ^ (-(((n + 1) ^ 2 : ℕ) : ℤ)) ≤ t := by
          rw [zpow_neg, inv_le_comm₀ (zpow_pos (hγ_pos n) _) ht]; exact hinv.le
        obtain ⟨r₀, hr₀, h0lo, h0hi⟩ := exists_zpow_bin (hγ_gt1 n) hw0r
          (hlo hw0r (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hpow_gt))
          (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hpow_gt)
        obtain ⟨r₁, hr₁, h1lo, h1hi⟩ := exists_zpow_bin (hγ_gt1 n) hw1r
          (hlo hw1r (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hpow_gt))
          (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hpow_gt)
        have hL_ge : (⌈max (C j) 0 / δ n⌉ : ℤ) ≤ (Nat.ceil (max (C j) 0 / δ n) : ℤ) :=
          Int.ceil_le.2 (by exact_mod_cast Nat.le_ceil (max (C j) 0 / δ n))
        have hre_mem : truncStep (δ n) (f' j x).re ∈
            Finset.Icc (-(Nat.ceil (max (C j) 0 / δ n) : ℤ)) (Nat.ceil (max (C j) 0 / δ n)) := by
          have h1 := Finset.mem_Icc.1 (truncStep_mem_Icc (hδ_pos n)
            ((Complex.abs_re_le_norm (f' j x)).trans (hfx ▸ hC j x)))
          exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
        have him_mem : truncStep (δ n) (f' j x).im ∈
            Finset.Icc (-(Nat.ceil (max (C j) 0 / δ n) : ℤ)) (Nat.ceil (max (C j) 0 / δ n)) := by
          have h1 := Finset.mem_Icc.1 (truncStep_mem_Icc (hδ_pos n)
            ((Complex.abs_im_le_norm (f' j x)).trans (hfx ▸ hC j x)))
          exact Finset.mem_Icc.2 ⟨by linarith, by linarith⟩
        let k : ℤ × ℤ × ℤ × ℤ := (r₀, r₁, truncStep (δ n) (f' j x).re, truncStep (δ n) (f' j x).im)
        have hkS : k ∈ S n j := Finset.mem_product.2 ⟨hr₀, Finset.mem_product.2 ⟨hr₁,
          Finset.mem_product.2 ⟨hre_mem, him_mem⟩⟩⟩
        have hxk : x ∈ A n j k := by
          refine ⟨⟨⟨⟨hxE, hnotZ⟩, ?_⟩, ?_⟩, rfl, rfl⟩
          · change ENNReal.ofReal (γ n ^ r₀) ≤ w₀' j x ∧ w₀' j x < ENNReal.ofReal (γ n ^ (r₀ + 1))
            rw [← hw0x, ← ENNReal.ofReal_toReal hw0t.ne]
            exact ⟨ENNReal.ofReal_le_ofReal h0lo,
              (ENNReal.ofReal_lt_ofReal_iff (zpow_pos (hγ_pos n) _)).2 h0hi⟩
          · change ENNReal.ofReal (γ n ^ r₁) ≤ w₁' j x ∧ w₁' j x < ENNReal.ofReal (γ n ^ (r₁ + 1))
            rw [← hw1x, ← ENNReal.ofReal_toReal hw1t.ne]
            exact ⟨ENNReal.ofReal_le_ofReal h1lo,
              (ENNReal.ofReal_lt_ofReal_iff (zpow_pos (hγ_pos n) _)).2 h1hi⟩
        rw [hsW_val n j x]
        let ks : {k // k ∈ S n j} := ⟨k, hkS⟩
        rw [Finset.sum_eq_single ks (fun k' _ hne ↦ indicator_of_notMem (fun hx' ↦
            (hA_disj n j k'.2 ks.2 (Subtype.coe_ne_coe.2 hne)).le_bot ⟨hx', hxk⟩) _)
            (fun hnot ↦ absurd (Finset.mem_attach _ ks) hnot), indicator_of_mem hxk, hfx]
        exact (norm_quantVal_le (hδ_pos n) rfl rfl).2
      change Tendsto (fun n ↦ (sW n j : α → ℂ) x) atTop (𝓝 ((f j : α → ℂ) x))
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N', hN'⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N N', fun n hn ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      refine (hdiff_le n ((le_max_left N N').trans hn)).trans_lt ?_
      dsimp only [δ]
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 2 / ε < (n : ℝ) + 1 :=
        hN'.trans (by exact_mod_cast (Nat.lt_succ_of_le ((le_max_right N N').trans hn)))
      calc 2 * (1 / ((n : ℝ) + 1)) = 2 / ((n : ℝ) + 1) := by ring
        _ < ε := (div_lt_iff₀ hnpos).2 (by have := (div_lt_iff₀ hε).1 h1; linarith)
    · have hfx0 : (f j : α → ℂ) x = 0 := hE_zero j x hxE
      have hs0 (n : ℕ) : (sW n j : α → ℂ) x = 0 := by
        rw [hsW_val n j x]
        exact Finset.sum_eq_zero fun k _ ↦
          indicator_of_notMem (fun hx' ↦ hxE (hA_sub n j k.1 hx')) _
      simp [hfx0, hs0]
  have hquant_step (n : ℕ) :
      eLpNorm (T (sW n)) (ENNReal.ofReal P) (ν.withDensity v) ≤
        ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
          ∏ j : Fin m, ENNReal.ofReal (γ n ^ (1 / p j)) *
            eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) := by
    refine (eLpNorm_multilinear_quantized_le T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hv₀_meas hv₁_meas
      hv₀_pos hv₁_pos hT_meas hbound₀ hbound₁ (S n) (A n) (c n) (u₀ n) (u₁ n)
      (fun j k _ ↦ hA_meas n j k) (fun j k _ ↦ (measure_mono (hA_sub n j k)).trans_lt (hE_fin j))
      (hA_disj n) (fun j k _ ↦ zpow_pos (hγ_pos n) _) (fun j k _ ↦ zpow_pos (hγ_pos n) _)
      (fun j k _ x hx ↦ by rw [(hZ_good j x hx.1.1.1.2).2.1]; exact hx.1.1.2.2.le)
      (fun j k _ x hx ↦ by rw [(hZ_good j x hx.1.1.1.2).2.2.1]; exact hx.1.2.2.le)
      (fun j k _ ↦ hA_mem n j k) hw₀_meas hw₁_meas).trans ?_
    gcongr with j _
    let uθ (k : ℤ × ℤ × ℤ × ℤ) : ℝ :=
      (u₀ n j k ^ ((1 - θ) / p₀ j) * u₁ n j k ^ (θ / p₁ j)) ^ p j
    have hQ_le : ∑ k ∈ S n j, ENNReal.ofReal (‖c n j k‖ ^ p j * uθ k) * (μ j) (A n j k) ≤
        ENNReal.ofReal (γ n) * ∫⁻ x, ‖(f j : α → ℂ) x‖ₑ ^ p j * w j x ∂(μ j) := by
      have hterm (k : ℤ × ℤ × ℤ × ℤ) (_hk : k ∈ S n j) :
          ENNReal.ofReal (‖c n j k‖ ^ p j * uθ k) * (μ j) (A n j k) ≤
            ∫⁻ x in A n j k, ENNReal.ofReal (γ n) * (‖(f j : α → ℂ) x‖ₑ ^ p j * w j x) ∂(μ j) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono_ae' (hA_meas n j k) (Eventually.of_forall fun x hx ↦ ?_)
        have hgood := hZ_good j x hx.1.1.1.2
        have hcn : ‖c n j k‖ₑ ≤ ‖(f j : α → ℂ) x‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (by
            rw [hgood.1]; exact (norm_quantVal_le (hδ_pos n) hx.2.1 hx.2.2).1)
        have hu0 : ENNReal.ofReal (u₀ n j k) ≤ ENNReal.ofReal (γ n) * w₀ j x := by
          dsimp only [u₀]
          rw [zpow_add_one₀ (hγ_pos n).ne', ENNReal.ofReal_mul (zpow_nonneg (hγ_pos n).le _),
            mul_comm, hgood.2.1]
          gcongr; exact hx.1.1.2.1
        have hu1 : ENNReal.ofReal (u₁ n j k) ≤ ENNReal.ofReal (γ n) * w₁ j x := by
          dsimp only [u₁]
          rw [zpow_add_one₀ (hγ_pos n).ne', ENNReal.ofReal_mul (zpow_nonneg (hγ_pos n).le _),
            mul_comm, hgood.2.2.1]
          gcongr; exact hx.1.2.1
        have huθ_le : ENNReal.ofReal (uθ k) ≤ ENNReal.ofReal (γ n) * w j x := by
          have hq0 : 0 ≤ (1 - θ) / p₀ j := div_nonneg h1θ.le (hp₀ j).le
          have hq1 : 0 ≤ θ / p₁ j := div_nonneg hθ.1.le (hp₁ j).le
          have hu0_nn : 0 ≤ u₀ n j k := zpow_nonneg (hγ_pos n).le _
          have hu1_nn : 0 ≤ u₁ n j k := zpow_nonneg (hγ_pos n).le _
          have heq : ENNReal.ofReal (uθ k) =
              ((ENNReal.ofReal (u₀ n j k)) ^ ((1 - θ) / p₀ j) *
                (ENNReal.ofReal (u₁ n j k)) ^ (θ / p₁ j)) ^ p j := by
            dsimp only [uθ]
            rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0_nn _)
                (Real.rpow_nonneg hu1_nn _)) (hp j).le,
              ENNReal.ofReal_mul (Real.rpow_nonneg hu0_nn _),
              ← ENNReal.ofReal_rpow_of_nonneg hu0_nn hq0,
              ← ENNReal.ofReal_rpow_of_nonneg hu1_nn hq1]
          rw [heq]
          calc ((ENNReal.ofReal (u₀ n j k)) ^ ((1 - θ) / p₀ j) *
                  (ENNReal.ofReal (u₁ n j k)) ^ (θ / p₁ j)) ^ p j
              ≤ ((ENNReal.ofReal (γ n) * w₀ j x) ^ ((1 - θ) / p₀ j) *
                  (ENNReal.ofReal (γ n) * w₁ j x) ^ (θ / p₁ j)) ^ p j :=
                ENNReal.rpow_le_rpow (mul_le_mul' (ENNReal.rpow_le_rpow hu0 hq0)
                  (ENNReal.rpow_le_rpow hu1 hq1)) (hp j).le
            _ = (ENNReal.ofReal (γ n) ^ ((1 - θ) / p₀ j) * ENNReal.ofReal (γ n) ^ (θ / p₁ j)) ^
                  p j * w j x := by
                dsimp only [w]
                rw [steinWeissWeight_def, ENNReal.mul_rpow_of_nonneg _ _ hq0,
                  ENNReal.mul_rpow_of_nonneg _ _ hq1,
                  show ENNReal.ofReal (γ n) ^ ((1 - θ) / p₀ j) * w₀ j x ^ ((1 - θ) / p₀ j) *
                    (ENNReal.ofReal (γ n) ^ (θ / p₁ j) * w₁ j x ^ (θ / p₁ j)) =
                    (ENNReal.ofReal (γ n) ^ ((1 - θ) / p₀ j) * ENNReal.ofReal (γ n) ^ (θ / p₁ j)) *
                    (w₀ j x ^ ((1 - θ) / p₀ j) * w₁ j x ^ (θ / p₁ j)) by ring,
                  ENNReal.mul_rpow_of_nonneg _ _ (hp j).le]
            _ = ENNReal.ofReal (γ n) * w j x := by
                rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 (hγ_pos n)).ne'
                    ENNReal.ofReal_ne_top, ← ENNReal.rpow_mul,
                  ← inv_interpExponent (p₀ j) (p₁ j) θ, inv_mul_cancel₀ (hp j).ne',
                  ENNReal.rpow_one]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (hp j).le, ofReal_norm]
        calc ‖c n j k‖ₑ ^ p j * ENNReal.ofReal (uθ k)
            ≤ ‖(f j : α → ℂ) x‖ₑ ^ p j * (ENNReal.ofReal (γ n) * w j x) :=
              mul_le_mul' (ENNReal.rpow_le_rpow hcn (hp j).le) huθ_le
          _ = ENNReal.ofReal (γ n) * (‖(f j : α → ℂ) x‖ₑ ^ p j * w j x) := by ring
      calc ∑ k ∈ S n j, ENNReal.ofReal (‖c n j k‖ ^ p j * uθ k) * (μ j) (A n j k)
          ≤ ∑ k ∈ S n j, ∫⁻ x in A n j k,
              ENNReal.ofReal (γ n) * (‖(f j : α → ℂ) x‖ₑ ^ p j * w j x) ∂(μ j) :=
            Finset.sum_le_sum hterm
        _ = ∫⁻ x in ⋃ k ∈ S n j, A n j k,
              ENNReal.ofReal (γ n) * (‖(f j : α → ℂ) x‖ₑ ^ p j * w j x) ∂(μ j) :=
            (lintegral_biUnion_finset (hA_disj n j) (fun k _ ↦ hA_meas n j k) _).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (γ n) * (‖(f j : α → ℂ) x‖ₑ ^ p j * w j x) ∂(μ j) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (γ n) * ∫⁻ x, ‖(f j : α → ℂ) x‖ₑ ^ p j * w j x ∂(μ j) :=
            lintegral_const_mul'' _ (((hf_meas j).eNorm.pow_const _).mul (hw_meas j))
    calc (∑ k ∈ S n j, ENNReal.ofReal (‖c n j k‖ ^ p j * uθ k) * (μ j) (A n j k)) ^ (1 / p j)
        ≤ (ENNReal.ofReal (γ n) * ∫⁻ x, ‖(f j : α → ℂ) x‖ₑ ^ p j * w j x ∂(μ j)) ^ (1 / p j) :=
          ENNReal.rpow_le_rpow hQ_le (one_div_nonneg.2 (hp j).le)
      _ = ENNReal.ofReal (γ n ^ (1 / p j)) *
            eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 (hp j).le),
            ← ENNReal.ofReal_rpow_of_nonneg (hγ_pos n).le (one_div_nonneg.2 (hp j).le),
            ← (eLpNorm_withDensity_rpow (hw_meas j) (hp j)
              ((hf_meas j).mono_ac (withDensity_absolutelyContinuous _ _))).1]
  have hsW_meas (n : ℕ) (j : Fin m) : AEStronglyMeasurable (sW n j : α → ℂ) (μ j) := by
    rw [show (sW n j : α → ℂ) = fun x ↦ ∑ k ∈ (S n j).attach,
      (A n j k.1).indicator (fun _ ↦ c n j k.1) x from funext (hsW_val n j)]
    exact (Finset.measurable_sum _ fun k _ ↦
      measurable_const.indicator (hA_meas n j k.1)).aestronglyMeasurable
  have hγ_tendsto : Tendsto γ atTop (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact eLpNorm_multilinear_le_of_approx_seq T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hw₀_meas hw₁_meas
    hv₀_meas hv₁_meas hv₀_pos hv₁_pos hT_meas hbound₀ f hf_meas hf₀ hzero sW hsW_meas
    hsW_norm_le hsW_tendsto γ hγ_tendsto hquant_step

/-- Symmetric carrier-based weighted multilinear interpolation allowing either endpoint `MemLp`. -/
private theorem eLpNorm_multilinear_le_of_carrier
    {m : ℕ} {α : Type*} [MeasurableSpace α] {β B : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j))
    (hw₀_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₀ j x ∧ w₀ j x < ⊤)
    (hw₁_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₁ j x ∧ w₁ j x < ⊤)
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ g : ∀ j, W j, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₁) (ν.withDensity v₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    (f : ∀ j, W j)
    (hf_meas : ∀ j, AEStronglyMeasurable (f j : α → ℂ) (μ j))
    (hf_bd : ∀ j, ∃ C : ℝ, ∀ x, ‖(f j : α → ℂ) x‖ ≤ C)
    (E : Fin m → Set α) (hE_meas : ∀ j, MeasurableSet (E j)) (hE_fin : ∀ j, (μ j) (E j) < ⊤)
    (hE_zero : ∀ j x, x ∉ E j → (f j : α → ℂ) x = 0)
    (hA_memW : ∀ j (A : Set α), MeasurableSet A → A ⊆ E j → A.indicator (1 : α → ℂ) ∈ W j)
    (hf_end : (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) ∨
      (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j)))) :
    eLpNorm (T f) (ENNReal.ofReal (interpExponent P₀ P₁ θ))
        (ν.withDensity (steinWeissWeight P₀ P₁ θ v₀ v₁)) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (interpExponent (p₀ j) (p₁ j) θ))
          ((μ j).withDensity (steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j))) := by
  rcases hf_end with hf₀ | hf₁
  · exact eLpNorm_multilinear_le_of_carrier_left T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hw₀_meas hw₁_meas
      hw₀_pos hw₁_pos hv₀_meas hv₁_meas hv₀_pos hv₁_pos hT_meas hbound₀ hbound₁ f hf_meas hf_bd
      E hE_meas hE_fin hE_zero hA_memW hf₀
  · have h := eLpNorm_multilinear_le_of_carrier_left T hp₁ hp₀ hP₁ hP₀
      ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩ hM₁ hM₀ hw₁_meas hw₀_meas hw₁_pos hw₀_pos
      hv₁_meas hv₀_meas hv₁_pos hv₀_pos hT_meas hbound₁ hbound₀ f hf_meas hf_bd
      E hE_meas hE_fin hE_zero hA_memW hf₁
    simpa only [interpExponent_symm, steinWeissWeight_symm, sub_sub_cancel,
      mul_comm (M₁ ^ θ)] using h

/-! ### 2. Main Weighted Multilinear Interpolation Theorems -/

/-- **Weighted multilinear complex interpolation with change of measures** on
`boundedFiniteSupportSubmodule`, valid for all positive exponents `0 < p₀ j, p₁ j, P₀, P₁ < ∞`
(including the quasi-Banach target regime `0 < P < 1`) and arbitrary complex normed target spaces
`B`. -/
theorem multilinear_weighted_interpolation
    {m : ℕ} {α : Type*} [MeasurableSpace α] {β B : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} {ν : Measure β}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedFiniteSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j))
    (hw₀_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₀ j x ∧ w₀ j x < ⊤)
    (hw₁_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₁ j x ∧ w₁ j x < ⊤)
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ g : ∀ j, boundedFiniteSupportSubmodule (μ j), AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g : ∀ j, boundedFiniteSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, boundedFiniteSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₁) (ν.withDensity v₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    (f : ∀ j, boundedFiniteSupportSubmodule (μ j))
    (hf_end : (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) ∨
      (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j)))) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    let w : Fin m → α → ℝ≥0∞ := fun j ↦ steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)
    let v : β → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
    eLpNorm (T f) (ENNReal.ofReal P) (ν.withDensity v) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) := by
  have hf_mem (j : Fin m) := (mem_boundedFiniteSupportSubmodule_iff (μ j)).1 (f j).2
  choose E hE_meas hE_fin hE_zero using fun j ↦ (hf_mem j).2.1
  refine eLpNorm_multilinear_le_of_carrier T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hw₀_meas hw₁_meas
    hw₀_pos hw₁_pos hv₀_meas hv₁_meas hv₀_pos hv₁_pos hT_meas hbound₀ hbound₁ f
    (fun j ↦ (hf_mem j).1) (fun j ↦ (hf_mem j).2.2) E hE_meas hE_fin hE_zero
    (fun j A hAm hAsub ↦ (mem_boundedFiniteSupportSubmodule_iff (μ j)).2
      ⟨aestronglyMeasurable_const.indicator hAm,
        ⟨A, hAm, (measure_mono hAsub).trans_lt (hE_fin j), fun x hx ↦ indicator_of_notMem hx _⟩,
        1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩) hf_end

/-- **Weighted multilinear complex interpolation on `boundedCompactSupportSubmodule`** for locally
finite Borel spaces, covering all positive exponents `0 < p₀ j, p₁ j, P₀, P₁ < ∞`. -/
theorem multilinear_weighted_interpolation_compactSupport
    {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {β B : Type*} [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} [∀ j, IsLocallyFiniteMeasure (μ j)] {ν : Measure β}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedCompactSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j))
    (hw₀_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₀ j x ∧ w₀ j x < ⊤)
    (hw₁_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₁ j x ∧ w₁ j x < ⊤)
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j), AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      eLpNorm (T g) (ENNReal.ofReal P₁) (ν.withDensity v₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    (f : ∀ j, boundedCompactSupportSubmodule (μ j))
    (hf_end : (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) ∨
      (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j)))) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    let w : Fin m → α → ℝ≥0∞ := fun j ↦ steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)
    let v : β → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
    eLpNorm (T f) (ENNReal.ofReal P) (ν.withDensity v) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) := by
  have hf_mem (j : Fin m) := (mem_boundedCompactSupportSubmodule_iff (μ j)).1 (f j).2
  choose U hU_sub hU_open hU_fin using fun j ↦
    (hf_mem j).2.1.exists_open_superset_measure_lt_top (μ j)
  exact eLpNorm_multilinear_le_of_carrier T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hw₀_meas hw₁_meas
    hw₀_pos hw₁_pos hv₀_meas hv₁_meas hv₀_pos hv₁_pos hT_meas hbound₀ hbound₁ f
    (fun j ↦ (hf_mem j).1) (fun j ↦ (hf_mem j).2.2) (fun j ↦ U j ∩ tsupport (f j : α → ℂ))
    (fun j ↦ (hU_open j).measurableSet.inter (isClosed_tsupport _).measurableSet)
    (fun j ↦ (measure_mono inter_subset_left).trans_lt (hU_fin j))
    (fun j x hx ↦ image_eq_zero_of_notMem_tsupport fun hxt ↦ hx ⟨hU_sub j hxt, hxt⟩)
    (fun j A hAm hAsub ↦ (mem_boundedCompactSupportSubmodule_iff (μ j)).2
      ⟨aestronglyMeasurable_const.indicator hAm,
        HasCompactSupport.intro' (hf_mem j).2.1 (isClosed_tsupport _)
          (fun _ hx ↦ indicator_of_notMem (fun hxA ↦ hx (hAsub hxA).2) _),
        1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩) hf_end

/-- **Unweighted-left / weighted-right multilinear complex interpolation** on
`boundedCompactSupportSubmodule`: interpolating an unweighted `L^{p₀} → L^{P₀}` estimate with a
weighted `L^{p₁}(w_j^{p₁/(θ p)}) → L^{P₁}(v^{P₁/(θ P)})` estimate yields the weighted
`L^{p}(w_j) → L^{P}(v)` bound unconditionally for all `f j ∈ boundedCompactSupportSubmodule (μ j)`.
-/
theorem multilinear_unweighted_weighted_interpolation_compactSupport
    {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {β B : Type*} [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} [∀ j, IsLocallyFiniteMeasure (μ j)] {ν : Measure β}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedCompactSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w : Fin m → α → ℝ≥0∞} {v : β → ℝ≥0∞}
    (hw_meas : ∀ j, AEMeasurable (w j) (μ j))
    (hw_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w j x ∧ w j x < ⊤)
    (hv_meas : AEMeasurable v ν) (hv_pos : ∀ᵐ y ∂ν, 0 < v y ∧ v y < ⊤)
    (hT_meas : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j), AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      eLpNorm (T g) (ENNReal.ofReal P₀) ν ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) (μ j))
    (hbound₁ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
        ((μ j).withDensity fun x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ)))) →
      eLpNorm (T g) (ENNReal.ofReal P₁)
          (ν.withDensity fun y ↦ v y ^ (P₁ / (θ * interpExponent P₀ P₁ θ))) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity fun x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ))))
    (f : ∀ j, boundedCompactSupportSubmodule (μ j)) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    eLpNorm (T f) (ENNReal.ofReal P) (ν.withDensity v) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) := by
  have hp (j : Fin m) : 0 < interpExponent (p₀ j) (p₁ j) θ :=
    interpExponent_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  have hP : 0 < interpExponent P₀ P₁ θ := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hmain := multilinear_weighted_interpolation_compactSupport T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁
    (w₀ := fun _ ↦ (1 : α → ℝ≥0∞))
    (w₁ := fun j x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ)))
    (v₀ := (1 : β → ℝ≥0∞)) (v₁ := fun y ↦ v y ^ (P₁ / (θ * interpExponent P₀ P₁ θ)))
    (fun _ ↦ aemeasurable_const) (fun j ↦ (hw_meas j).pow_const _)
    (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
    (fun j ↦ (hw_pos j).mono fun x hx ↦ ⟨ENNReal.rpow_pos hx.1 hx.2.ne,
      ENNReal.rpow_lt_top_of_nonneg (div_nonneg (hp₁ j).le (mul_nonneg hθ.1.le (hp j).le)) hx.2.ne⟩)
    aemeasurable_const (hv_meas.pow_const _)
    (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
    (hv_pos.mono fun y hy ↦ ⟨ENNReal.rpow_pos hy.1 hy.2.ne,
      ENNReal.rpow_lt_top_of_nonneg (div_nonneg hP₁.le (mul_nonneg hθ.1.le hP.le)) hy.2.ne⟩)
    hT_meas (fun g _ ↦ by simpa only [withDensity_one] using hbound₀ g) hbound₁ f
    (Or.inl fun j ↦ by
      rw [withDensity_one]
      exact memLp_of_mem_boundedCompactSupportSubmodule (μ j) (f j).2
        (ENNReal.ofReal_pos.2 (hp₀ j)).ne')
  have hw_eq (j : Fin m) : steinWeissWeight (p₀ j) (p₁ j) θ (1 : α → ℝ≥0∞)
      (fun x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ))) = w j :=
    steinWeissWeight_one_left (hp₀ j) (hp₁ j) hθ (w j)
  have hv_eq : steinWeissWeight P₀ P₁ θ (1 : β → ℝ≥0∞)
      (fun y ↦ v y ^ (P₁ / (θ * interpExponent P₀ P₁ θ))) = v :=
    steinWeissWeight_one_left hP₀ hP₁ hθ v
  simpa only [hw_eq, hv_eq] using hmain

end MultilinearWeightedMain

/-! ### 3. Countable Maximal Extensions via Finite `ℓ^∞` Linearization -/

section CountableMaximal

private def finsetEvalMultilinear {m : ℕ} {E : Fin m → Type*} {β B ι : Type*}
    [∀ j, AddCommMonoid (E j)] [∀ j, Module ℂ (E j)] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : ι → MultilinearMap (RingHom.id ℂ) E (β → B)) (F : Finset ι) :
    MultilinearMap (RingHom.id ℂ) E (β → PiLp ⊤ fun _ : F ↦ B) where
  toFun g y := WithLp.toLp ⊤ (fun i : F ↦ T i.1 g y)
  map_update_add' := by
    classical intro _ g j x x'; ext y i; simp [MultilinearMap.map_update_add]
  map_update_smul' := by
    classical intro _ g j c x; ext y i; simp [MultilinearMap.map_update_smul]

private lemma enorm_finsetEvalMultilinear {m : ℕ} {E : Fin m → Type*} {β B ι : Type*}
    [∀ j, AddCommMonoid (E j)] [∀ j, Module ℂ (E j)] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : ι → MultilinearMap (RingHom.id ℂ) E (β → B)) (F : Finset ι) (g : ∀ j, E j) (y : β) :
    ‖finsetEvalMultilinear T F g y‖ₑ = ⨆ i ∈ F, ‖T i g y‖ₑ := by
  change ‖WithLp.toLp ⊤ (fun i : F ↦ T i.1 g y)‖ₑ = ⨆ i ∈ F, ‖T i g y‖ₑ
  rw [← ofReal_norm, PiLp.norm_eq_ciSup]
  dsimp only [WithLp.ofLp_toLp]
  have h1 : ENNReal.ofReal (⨆ i : F, ‖T i.1 g y‖) = ⨆ i : F, ENNReal.ofReal ‖T i.1 g y‖ := by
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    · have : Nonempty F := hF.coe_sort
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i : F ↦ ‖T i.1 g y‖)
      exact le_antisymm (hi₀ ▸ le_iSup (fun i : F ↦ ENNReal.ofReal ‖T i.1 g y‖) i₀)
        (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal
          (le_ciSup (Finite.bddAbove_range fun j : F ↦ ‖T j.1 g y‖) i))
  rw [h1]; simp only [ofReal_norm, iSup_subtype]

private lemma aestronglyMeasurable_finsetEvalMultilinear {m : ℕ} {E : Fin m → Type*}
    {β B ι : Type*} [MeasurableSpace β] [∀ j, AddCommMonoid (E j)] [∀ j, Module ℂ (E j)]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {ν : Measure β}
    (T : ι → MultilinearMap (RingHom.id ℂ) E (β → B)) (F : Finset ι) (g : ∀ j, E j)
    (hT : ∀ i : ι, AEStronglyMeasurable (T i g) ν) :
    AEStronglyMeasurable (finsetEvalMultilinear T F g) ν := by
  classical
  have hpi : AEStronglyMeasurable (fun y (i : F) ↦ T i.1 g y) ν := by
    rw [show (fun y (i : F) ↦ T i.1 g y) = fun y ↦ ∑ i : F, Pi.single i (T i.1 g y) by ext; simp]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun (i : F) _ ↦
      (Isometry.single i).lipschitzWith.continuous.comp_aestronglyMeasurable (hT i.1)
  exact (PiLp.continuous_toLp ⊤ (fun _ : F ↦ B)).comp_aestronglyMeasurable hpi

private lemma iSup_rpow_of_pos {ι : Sort*} (g : ι → ℝ≥0∞) {P : ℝ} (hP : 0 < P) :
    (⨆ i, g i) ^ P = ⨆ i, g i ^ P := by
  apply le_antisymm
  · rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.2 hP), ← ENNReal.rpow_mul,
      mul_one_div_cancel hP.ne', ENNReal.rpow_one]
    refine iSup_le fun i ↦ ?_
    have hi := ENNReal.rpow_le_rpow (le_iSup (fun j ↦ g j ^ P) i) (one_div_nonneg.2 hP.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one] at hi
  · exact iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup g i) hP.le

private lemma countable_iSup_lintegral_rpow_le {β B ι : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [Countable ι] {ν : Measure β} {v : β → ℝ≥0∞}
    (hv_meas : AEMeasurable v ν) {P : ℝ} (hP : 0 < P) (u : ι → β → B)
    (hu : ∀ i : ι, AEStronglyMeasurable (u i) ν) {R : ℝ≥0∞}
    (hfin : ∀ F : Finset ι, (∫⁻ y, (⨆ i ∈ F, ‖u i y‖ₑ) ^ P * v y ∂ν) ^ (1 / P) ≤ R) :
    (∫⁻ y, (⨆ i : ι, ‖u i y‖ₑ) ^ P * v y ∂ν) ^ (1 / P) ≤ R := by
  classical
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simp [ENNReal.zero_rpow_of_pos hP, ENNReal.zero_rpow_of_pos (inv_pos.2 hP)]
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    let F (n : ℕ) : Finset ι := (Finset.range (n + 1)).image e
    have hF_mono : Monotone F := fun a b hab ↦
      Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hab))
    let supF (n : ℕ) (y : β) : ℝ≥0∞ := ⨆ i : F n, ‖u i.1 y‖ₑ
    have hsupF_eq (n : ℕ) (y : β) : supF n y = ⨆ i ∈ F n, ‖u i y‖ₑ := by simp [supF, iSup_subtype]
    have hsupF_mono (y : β) : Monotone (fun n ↦ supF n y) := fun a b hab ↦ by
      dsimp only; rw [hsupF_eq, hsupF_eq]
      exact iSup₂_le fun i hi ↦ le_biSup (fun j ↦ ‖u j y‖ₑ) (hF_mono hab hi)
    have hpt (y : β) : (⨆ i : ι, ‖u i y‖ₑ) ^ P * v y = ⨆ n : ℕ, supF n y ^ P * v y := by
      have hsup : (⨆ i : ι, ‖u i y‖ₑ) = ⨆ n : ℕ, supF n y :=
        le_antisymm (iSup_le fun i ↦ by
          obtain ⟨n, rfl⟩ := he i
          exact le_iSup_of_le n ((hsupF_eq n y).symm ▸ le_biSup (fun j ↦ ‖u j y‖ₑ)
            (Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_succ_self n)))))
          (iSup_le fun n ↦ iSup_le fun i ↦ le_iSup (fun j ↦ ‖u j y‖ₑ) i.1)
      rw [hsup, iSup_rpow_of_pos _ hP, ENNReal.iSup_mul]
    have hmeas (n : ℕ) : AEMeasurable (fun y ↦ supF n y ^ P * v y) ν :=
      ((AEMeasurable.iSup fun i : F n ↦ (hu i.1).eNorm).pow_const P).mul hv_meas
    have hmono : ∀ᵐ y ∂ν, Monotone fun n ↦ supF n y ^ P * v y :=
      Eventually.of_forall fun y a b hab ↦
        mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hsupF_mono y hab) hP.le) zero_le
    have hlint : ∫⁻ y, (⨆ i : ι, ‖u i y‖ₑ) ^ P * v y ∂ν ≤ R ^ P := by
      rw [lintegral_congr hpt, lintegral_iSup' hmeas hmono]
      refine iSup_le fun n ↦ ?_
      simp_rw [hsupF_eq]
      have hn := ENNReal.rpow_le_rpow (hfin (F n)) hP.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hP.ne', ENNReal.rpow_one] at hn
    calc (∫⁻ y, (⨆ i : ι, ‖u i y‖ₑ) ^ P * v y ∂ν) ^ (1 / P)
        ≤ (R ^ P) ^ (1 / P) := ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hP.le)
      _ = R := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hP.ne', ENNReal.rpow_one]

private theorem eLpNorm_multisublinear_sup_le_of_carrier
    {m : ℕ} {α : Type*} [MeasurableSpace α] {β B ι : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Countable ι]
    {μ : Fin m → Measure α} {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : ι → MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hT_meas : ∀ i (g : ∀ j, W j), AEStronglyMeasurable (T i g) ν)
    (hbound₀ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₀ * v₀ y ∂ν) ^ (1 / P₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, W j,
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₁ * v₁ y ∂ν) ^ (1 / P₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    (f : ∀ j, W j)
    (hinterp : ∀ F : Finset ι,
      (∀ g : ∀ j, W j, AEStronglyMeasurable (finsetEvalMultilinear T F g) ν) →
      (∀ g : ∀ j, W j,
        (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
        eLpNorm (finsetEvalMultilinear T F g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
          ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
            ((μ j).withDensity (w₀ j))) →
      (∀ g : ∀ j, W j,
        (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
        eLpNorm (finsetEvalMultilinear T F g) (ENNReal.ofReal P₁) (ν.withDensity v₁) ≤
          ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
            ((μ j).withDensity (w₁ j))) →
      eLpNorm (finsetEvalMultilinear T F f) (ENNReal.ofReal (interpExponent P₀ P₁ θ))
          (ν.withDensity (steinWeissWeight P₀ P₁ θ v₀ v₁)) ≤
        ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
          ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (interpExponent (p₀ j) (p₁ j) θ))
            ((μ j).withDensity (steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)))) :
    (∫⁻ y, (⨆ i : ι, ‖T i f y‖ₑ) ^ interpExponent P₀ P₁ θ *
        steinWeissWeight P₀ P₁ θ v₀ v₁ y ∂ν) ^ (1 / interpExponent P₀ P₁ θ) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (interpExponent (p₀ j) (p₁ j) θ))
          ((μ j).withDensity (steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j))) := by
  have hP : 0 < interpExponent P₀ P₁ θ := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hv_meas : AEMeasurable (steinWeissWeight P₀ P₁ θ v₀ v₁) ν :=
    aemeasurable_steinWeissWeight hv₀_meas hv₁_meas
  refine countable_iSup_lintegral_rpow_le hv_meas hP (fun i ↦ T i f)
    (fun i ↦ hT_meas i f) fun F ↦ ?_
  have hmeasF (g : ∀ j, W j) : AEStronglyMeasurable (finsetEvalMultilinear T F g) ν :=
    aestronglyMeasurable_finsetEvalMultilinear T F g fun i ↦ hT_meas i g
  have hmain := hinterp F hmeasF
    (fun g hg ↦ by
      rw [(eLpNorm_withDensity_rpow hv₀_meas hP₀
        ((hmeasF g).mono_ac (withDensity_absolutelyContinuous _ _))).1]
      refine (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (one_div_nonneg.2 hP₀.le)).trans
        (hbound₀ g hg)
      rw [enorm_finsetEvalMultilinear]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow
        (iSup₂_le fun i _ ↦ le_iSup (fun j ↦ ‖T j g y‖ₑ) i) hP₀.le) zero_le)
    (fun g hg ↦ by
      rw [(eLpNorm_withDensity_rpow hv₁_meas hP₁
        ((hmeasF g).mono_ac (withDensity_absolutelyContinuous _ _))).1]
      refine (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ?_) (one_div_nonneg.2 hP₁.le)).trans
        (hbound₁ g hg)
      rw [enorm_finsetEvalMultilinear]
      exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow
        (iSup₂_le fun i _ ↦ le_iSup (fun j ↦ ‖T j g y‖ₑ) i) hP₁.le) zero_le)
  rw [(eLpNorm_withDensity_rpow hv_meas hP
    ((hmeasF f).mono_ac (withDensity_absolutelyContinuous _ _))).1] at hmain
  simpa only [enorm_finsetEvalMultilinear] using hmain

/-- **Countable maximal weighted multilinear complex interpolation** on
`boundedFiniteSupportSubmodule`: given a countable family `T : ι → MultilinearMap ℂ ... (β → B)`
whose pointwise supremum `y ↦ ⨆ i : ι, ‖T i g y‖ₑ` satisfies the two endpoint `L^{P₀}(v₀)` and
`L^{P₁}(v₁)` bounds, the interpolated `L^P(v)` bound holds for `y ↦ ⨆ i : ι, ‖T i f y‖ₑ`. -/
theorem multisublinear_sup_weighted_interpolation
    {m : ℕ} {α : Type*} [MeasurableSpace α] {β B ι : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Countable ι]
    {μ : Fin m → Measure α} {ν : Measure β}
    (T : ι → MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedFiniteSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j))
    (hw₀_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₀ j x ∧ w₀ j x < ⊤)
    (hw₁_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₁ j x ∧ w₁ j x < ⊤)
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ i (g : ∀ j, boundedFiniteSupportSubmodule (μ j)), AEStronglyMeasurable (T i g) ν)
    (hbound₀ : ∀ g : ∀ j, boundedFiniteSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₀ * v₀ y ∂ν) ^ (1 / P₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, boundedFiniteSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₁ * v₁ y ∂ν) ^ (1 / P₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    (f : ∀ j, boundedFiniteSupportSubmodule (μ j))
    (hf_end : (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) ∨
      (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j)))) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    let w : Fin m → α → ℝ≥0∞ := fun j ↦ steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)
    let v : β → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
    (∫⁻ y, (⨆ i : ι, ‖T i f y‖ₑ) ^ P * v y ∂ν) ^ (1 / P) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) :=
  eLpNorm_multisublinear_sup_le_of_carrier T hP₀ hP₁ hθ hv₀_meas hv₁_meas hT_meas
    hbound₀ hbound₁ f fun F hmeasF hb₀ hb₁ ↦ multilinear_weighted_interpolation
      (finsetEvalMultilinear T F) hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hw₀_meas hw₁_meas hw₀_pos hw₁_pos
      hv₀_meas hv₁_meas hv₀_pos hv₁_pos hmeasF hb₀ hb₁ f hf_end

/-- **Countable maximal weighted multilinear complex interpolation on
`boundedCompactSupportSubmodule`** for locally finite Borel spaces. -/
theorem multisublinear_sup_weighted_interpolation_compactSupport
    {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {β B ι : Type*} [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B] [Countable ι]
    {μ : Fin m → Measure α} [∀ j, IsLocallyFiniteMeasure (μ j)] {ν : Measure β}
    (T : ι → MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedCompactSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w₀ w₁ : Fin m → α → ℝ≥0∞} {v₀ v₁ : β → ℝ≥0∞}
    (hw₀_meas : ∀ j, AEMeasurable (w₀ j) (μ j)) (hw₁_meas : ∀ j, AEMeasurable (w₁ j) (μ j))
    (hw₀_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₀ j x ∧ w₀ j x < ⊤)
    (hw₁_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w₁ j x ∧ w₁ j x < ⊤)
    (hv₀_meas : AEMeasurable v₀ ν) (hv₁_meas : AEMeasurable v₁ ν)
    (hv₀_pos : ∀ᵐ y ∂ν, 0 < v₀ y ∧ v₀ y < ⊤) (hv₁_pos : ∀ᵐ y ∂ν, 0 < v₁ y ∧ v₁ y < ⊤)
    (hT_meas : ∀ i (g : ∀ j, boundedCompactSupportSubmodule (μ j)), AEStronglyMeasurable (T i g) ν)
    (hbound₀ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) →
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₀ * v₀ y ∂ν) ^ (1 / P₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j))
          ((μ j).withDensity (w₀ j)))
    (hbound₁ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j))) →
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₁ * v₁ y ∂ν) ^ (1 / P₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity (w₁ j)))
    (f : ∀ j, boundedCompactSupportSubmodule (μ j))
    (hf_end : (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₀ j)) ((μ j).withDensity (w₀ j))) ∨
      (∀ j, MemLp (f j : α → ℂ) (ENNReal.ofReal (p₁ j)) ((μ j).withDensity (w₁ j)))) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    let w : Fin m → α → ℝ≥0∞ := fun j ↦ steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)
    let v : β → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
    (∫⁻ y, (⨆ i : ι, ‖T i f y‖ₑ) ^ P * v y ∂ν) ^ (1 / P) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) :=
  eLpNorm_multisublinear_sup_le_of_carrier T hP₀ hP₁ hθ hv₀_meas hv₁_meas hT_meas
    hbound₀ hbound₁ f fun F hmeasF hb₀ hb₁ ↦ multilinear_weighted_interpolation_compactSupport
      (finsetEvalMultilinear T F) hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hw₀_meas hw₁_meas hw₀_pos hw₁_pos
      hv₀_meas hv₁_meas hv₀_pos hv₁_pos hmeasF hb₀ hb₁ f hf_end

/-- **Countable maximal unweighted-left / weighted-right multilinear complex interpolation** on
`boundedCompactSupportSubmodule`, requiring no auxiliary endpoint `MemLp` hypothesis on `f`. -/
theorem multisublinear_sup_unweighted_weighted_interpolation_compactSupport
    {m : ℕ} {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    {β B ι : Type*} [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B] [Countable ι]
    {μ : Fin m → Measure α} [∀ j, IsLocallyFiniteMeasure (μ j)] {ν : Measure β}
    (T : ι → MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedCompactSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    {w : Fin m → α → ℝ≥0∞} {v : β → ℝ≥0∞}
    (hw_meas : ∀ j, AEMeasurable (w j) (μ j))
    (hw_pos : ∀ j, ∀ᵐ x ∂(μ j), 0 < w j x ∧ w j x < ⊤)
    (hv_meas : AEMeasurable v ν) (hv_pos : ∀ᵐ y ∂ν, 0 < v y ∧ v y < ⊤)
    (hT_meas : ∀ i (g : ∀ j, boundedCompactSupportSubmodule (μ j)), AEStronglyMeasurable (T i g) ν)
    (hbound₀ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₀ ∂ν) ^ (1 / P₀) ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₀ j)) (μ j))
    (hbound₁ : ∀ g : ∀ j, boundedCompactSupportSubmodule (μ j),
      (∀ j, MemLp (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
        ((μ j).withDensity fun x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ)))) →
      (∫⁻ y, (⨆ i : ι, ‖T i g y‖ₑ) ^ P₁ *
          (v y ^ (P₁ / (θ * interpExponent P₀ P₁ θ))) ∂ν) ^ (1 / P₁) ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (ENNReal.ofReal (p₁ j))
          ((μ j).withDensity fun x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ))))
    (f : ∀ j, boundedCompactSupportSubmodule (μ j)) :
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    (∫⁻ y, (⨆ i : ι, ‖T i f y‖ₑ) ^ P * v y ∂ν) ^ (1 / P) ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
        ∏ j : Fin m, eLpNorm (f j : α → ℂ) (ENNReal.ofReal (p j)) ((μ j).withDensity (w j)) := by
  have hp (j : Fin m) : 0 < interpExponent (p₀ j) (p₁ j) θ :=
    interpExponent_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  have hP : 0 < interpExponent P₀ P₁ θ := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hmain := multisublinear_sup_weighted_interpolation_compactSupport T hp₀ hp₁ hP₀ hP₁ hθ
    hM₀ hM₁ (w₀ := fun _ ↦ (1 : α → ℝ≥0∞))
    (w₁ := fun j x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ)))
    (v₀ := (1 : β → ℝ≥0∞)) (v₁ := fun y ↦ v y ^ (P₁ / (θ * interpExponent P₀ P₁ θ)))
    (fun _ ↦ aemeasurable_const) (fun j ↦ (hw_meas j).pow_const _)
    (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
    (fun j ↦ (hw_pos j).mono fun x hx ↦
      ⟨ENNReal.rpow_pos hx.1 hx.2.ne,
        ENNReal.rpow_lt_top_of_nonneg (div_nonneg (hp₁ j).le (mul_nonneg hθ.1.le (hp j).le))
          hx.2.ne⟩)
    aemeasurable_const (hv_meas.pow_const _)
    (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
    (hv_pos.mono fun y hy ↦
      ⟨ENNReal.rpow_pos hy.1 hy.2.ne,
        ENNReal.rpow_lt_top_of_nonneg (div_nonneg hP₁.le (mul_nonneg hθ.1.le hP.le)) hy.2.ne⟩)
    hT_meas
    (fun g _ ↦ by simpa only [Pi.one_apply, mul_one, withDensity_one] using hbound₀ g)
    hbound₁ f
    (Or.inl fun j ↦ by
      rw [withDensity_one]
      exact memLp_of_mem_boundedCompactSupportSubmodule (μ j) (f j).2
        (ENNReal.ofReal_pos.2 (hp₀ j)).ne')
  have hw_eq (j : Fin m) :
      steinWeissWeight (p₀ j) (p₁ j) θ (1 : α → ℝ≥0∞)
        (fun x ↦ w j x ^ (p₁ j / (θ * interpExponent (p₀ j) (p₁ j) θ))) = w j :=
    steinWeissWeight_one_left (hp₀ j) (hp₁ j) hθ (w j)
  have hv_eq :
      steinWeissWeight P₀ P₁ θ (1 : β → ℝ≥0∞)
        (fun y ↦ v y ^ (P₁ / (θ * interpExponent P₀ P₁ θ))) = v :=
    steinWeissWeight_one_left hP₀ hP₁ hθ v
  simpa only [hw_eq, hv_eq] using hmain

end CountableMaximal

/-! ### 4. Non-Vacuity, Negative Membership, and Sharpness Witnesses -/

section Witnesses

private def realBilinearProd :
    MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin 2 ↦ boundedCompactSupportSubmodule (volume : Measure ℝ)) (ℝ → ℂ) where
  toFun g x := (g 0 : ℝ → ℂ) x * (g 1 : ℝ → ℂ) x
  map_update_add' := by
    intro _ g j a b; ext x
    fin_cases j <;> simp [add_mul, mul_add]
  map_update_smul' := by
    intro _ g j c a; ext x
    fin_cases j <;> simp [mul_assoc, mul_left_comm]

private lemma eLpNorm_realBilinearProd_le {p : ℝ} (hp : 0 < p)
    (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) :
    eLpNorm (realBilinearProd g) (ENNReal.ofReal (p / 2)) (volume : Measure ℝ) ≤
      eLpNorm (g 0 : ℝ → ℂ) (ENNReal.ofReal p) volume *
        eLpNorm (g 1 : ℝ → ℂ) (ENNReal.ofReal p) volume := by
  have hp2 : 0 < p / 2 := half_pos hp
  have hm0 : AEStronglyMeasurable (g 0 : ℝ → ℂ) volume :=
    ((mem_boundedCompactSupportSubmodule_iff volume).1 (g 0).2).1
  have hm1 : AEStronglyMeasurable (g 1 : ℝ → ℂ) volume :=
    ((mem_boundedCompactSupportSubmodule_iff volume).1 (g 1).2).1
  have hprod : AEStronglyMeasurable (realBilinearProd g) volume := hm0.mul hm1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp2).ne' ENNReal.ofReal_ne_top
      hprod,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hm0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hm1,
    ENNReal.toReal_ofReal hp2.le, ENNReal.toReal_ofReal hp.le]
  have hcs : ∫⁻ x, ‖(g 0 : ℝ → ℂ) x * (g 1 : ℝ → ℂ) x‖ₑ ^ (p / 2) ∂volume ≤
      (∫⁻ x, ‖(g 0 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ ((1 : ℝ) / 2) *
        (∫⁻ x, ‖(g 1 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ ((1 : ℝ) / 2) := by
    have hconj : Real.HolderConjugate (2 : ℝ) 2 := by constructor <;> norm_num
    have hrewrite : (fun x ↦ ‖(g 0 : ℝ → ℂ) x * (g 1 : ℝ → ℂ) x‖ₑ ^ (p / 2)) =
        fun x ↦ ‖(g 0 : ℝ → ℂ) x‖ₑ ^ (p / 2) * ‖(g 1 : ℝ → ℂ) x‖ₑ ^ (p / 2) := by
      ext x; rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp2.le]
    rw [hrewrite]
    calc ∫⁻ x, ‖(g 0 : ℝ → ℂ) x‖ₑ ^ (p / 2) * ‖(g 1 : ℝ → ℂ) x‖ₑ ^ (p / 2) ∂volume
        ≤ (∫⁻ x, (‖(g 0 : ℝ → ℂ) x‖ₑ ^ (p / 2)) ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) *
            (∫⁻ x, (‖(g 1 : ℝ → ℂ) x‖ₑ ^ (p / 2)) ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (hm0.eNorm.pow_const _)
            (hm1.eNorm.pow_const _)
      _ = (∫⁻ x, ‖(g 0 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ ((1 : ℝ) / 2) *
            (∫⁻ x, ‖(g 1 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ ((1 : ℝ) / 2) := by
          simp_rw [← ENNReal.rpow_mul, div_mul_cancel₀ p (by norm_num : (2 : ℝ) ≠ 0)]
  calc (∫⁻ x, ‖realBilinearProd g x‖ₑ ^ (p / 2) ∂volume) ^ (1 / (p / 2))
      ≤ ((∫⁻ x, ‖(g 0 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ ((1 : ℝ) / 2) *
          (∫⁻ x, ‖(g 1 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ ((1 : ℝ) / 2)) ^ (1 / (p / 2)) :=
        ENNReal.rpow_le_rpow hcs (one_div_nonneg.2 hp2.le)
    _ = (∫⁻ x, ‖(g 0 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ (1 / p) *
          (∫⁻ x, ‖(g 1 : ℝ → ℂ) x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp2.le),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 : ℝ) / 2 * (1 / (p / 2)) = 1 / p by have := hp.ne'; field_simp]

private lemma indicator_Icc_mem_boundedCompactSupportSubmodule :
    (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℂ) ∈
      boundedCompactSupportSubmodule (volume : Measure ℝ) :=
  (mem_boundedCompactSupportSubmodule_iff volume).2
    ⟨aestronglyMeasurable_const.indicator measurableSet_Icc,
      HasCompactSupport.intro isCompact_Icc fun _ hx ↦ indicator_of_notMem hx _,
      1, fun x ↦ by by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]⟩

/-- **Quasi-Banach bilinear witness (`m = 2`, `p_j = 3/2`, `P = 3/4 < 1`)**: interpolating the
pointwise product on `(ℝ, volume)` between `L^1 × L^1 → L^{1/2}` and `L^3 × L^3 → L^{3/2}` at
`θ = 1/2` yields a genuine quasi-Banach target estimate `L^{3/2} × L^{3/2} → L^{3/4}` (`3/4 < 1`)
attained nontrivially with norm `1` on `1_{[0, 1]}`. -/
theorem multilinear_weighted_quasiBanach_witness :
    let p₀ : Fin 2 → ℝ := fun _ ↦ 1
    let p₁ : Fin 2 → ℝ := fun _ ↦ 3
    let P₀ : ℝ := 1 / 2
    let P₁ : ℝ := 3 / 2
    let θ : ℝ := 1 / 2
    interpExponent (p₀ 0) (p₁ 0) θ = 3 / 2 ∧
    interpExponent P₀ P₁ θ = 3 / 4 ∧
    interpExponent P₀ P₁ θ < 1 ∧
    (∀ f : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ),
      eLpNorm (fun x ↦ (f 0 : ℝ → ℂ) x * (f 1 : ℝ → ℂ) x) (ENNReal.ofReal (3 / 4)) volume ≤
        ∏ j : Fin 2, eLpNorm (f j : ℝ → ℂ) (ENNReal.ofReal (3 / 2)) volume) ∧
    (∃ f : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ),
      eLpNorm (fun x ↦ (f 0 : ℝ → ℂ) x * (f 1 : ℝ → ℂ) x) (ENNReal.ofReal (3 / 4)) volume = 1) := by
  intro p₀ p₁ P₀ P₁ θ
  have hp_eq : interpExponent (p₀ 0) (p₁ 0) θ = 3 / 2 := by
    simp only [interpExponent_def, p₀, p₁, θ]; norm_num
  have hP_eq : interpExponent P₀ P₁ θ = 3 / 4 := by
    simp only [interpExponent_def, P₀, P₁, θ]; norm_num
  refine ⟨hp_eq, hP_eq, by linarith, ?_, ?_⟩
  · intro f
    have hmain := multilinear_unweighted_weighted_interpolation_compactSupport realBilinearProd
      (p₀ := p₀) (p₁ := p₁) (P₀ := P₀) (P₁ := P₁) (θ := θ) (M₀ := 1) (M₁ := 1)
      (fun _ ↦ by dsimp only [p₀]; norm_num) (fun _ ↦ by dsimp only [p₁]; norm_num)
      (by dsimp only [P₀]; norm_num) (by dsimp only [P₁]; norm_num)
      (by dsimp only [θ]; constructor <;> norm_num) zero_le_one zero_le_one
      (w := fun _ _ ↦ 1) (v := fun _ ↦ 1)
      (fun _ ↦ aemeasurable_const)
      (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
      aemeasurable_const (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
      (fun g ↦ (((mem_boundedCompactSupportSubmodule_iff volume).1 (g 0).2).1).mul
        (((mem_boundedCompactSupportSubmodule_iff volume).1 (g 1).2).1))
      (fun g ↦ by
        simpa [Fin.prod_univ_two, p₀, P₀] using eLpNorm_realBilinearProd_le (p := 1) one_pos g)
      (fun g _ ↦ by
        simp only [ENNReal.one_rpow, show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
          ENNReal.ofReal_one, one_mul, Fin.prod_univ_two, p₁, P₁]
        exact eLpNorm_realBilinearProd_le (p := 3) (by norm_num) g)
      f
    have hpj (j : Fin 2) : interpExponent (p₀ j) (p₁ j) θ = 3 / 2 := by
      fin_cases j <;> exact hp_eq
    change eLpNorm (realBilinearProd f) (ENNReal.ofReal (3 / 4)) volume ≤ _
    simpa only [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one, Real.one_rpow,
      mul_one, ENNReal.ofReal_one, one_mul, hP_eq, hpj] using hmain
  · let χ : boundedCompactSupportSubmodule (volume : Measure ℝ) :=
      ⟨(Icc (0 : ℝ) 1).indicator 1, indicator_Icc_mem_boundedCompactSupportSubmodule⟩
    refine ⟨fun _ ↦ χ, ?_⟩
    have hmul : (fun x : ℝ ↦ (χ : ℝ → ℂ) x * (χ : ℝ → ℂ) x) =
        (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; dsimp only [χ]; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
    have hp_ne : ENNReal.ofReal (3 / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    rw [hmul, eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet hp_ne
      ENNReal.ofReal_ne_top]
    simp [Real.volume_Icc]

/-- **Countable maximal weighted multilinear witness**: for the countable family
`T_n(f₀, f₁)(x) = (1 - 1/(n+2)) f₀(x) f₁(x)` on `(ℝ, volume)`,
`multisublinear_sup_weighted_interpolation` bounds `⨆ n : ℕ, ‖T_n(f₀, f₁)(x)‖ₑ` in `L^{3/4}` by
`‖f₀‖_{3/2} ‖f₁‖_{3/2}`, attained nontrivially with value `1` on `1_{[0, 1]}`. -/
theorem multisublinear_sup_weighted_witness :
    ∃ T : ℕ → MultilinearMap (RingHom.id ℂ)
        (fun _ : Fin 2 ↦ boundedCompactSupportSubmodule (volume : Measure ℝ)) (ℝ → ℂ),
      (∀ n f x, T n f x = ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) *
        ((f 0 : ℝ → ℂ) x * (f 1 : ℝ → ℂ) x)) ∧
      (∀ f : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ),
        (∫⁻ x, (⨆ n : ℕ, ‖T n f x‖ₑ) ^ ((3 : ℝ) / 4) ∂volume) ^ (1 / ((3 : ℝ) / 4)) ≤
          ∏ j : Fin 2, eLpNorm (f j : ℝ → ℂ) (ENNReal.ofReal (3 / 2)) volume) ∧
      (∃ f : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ),
        (∫⁻ x, (⨆ n : ℕ, ‖T n f x‖ₑ) ^ ((3 : ℝ) / 4) ∂volume) ^ (1 / ((3 : ℝ) / 4)) = 1) := by
  let T : ℕ → MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin 2 ↦ boundedCompactSupportSubmodule (volume : Measure ℝ)) (ℝ → ℂ) :=
    fun n ↦ (((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ)) • realBilinearProd
  have hT_val (n : ℕ) (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) (x : ℝ) :
      T n g x = ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * ((g 0 : ℝ → ℂ) x * (g 1 : ℝ → ℂ) x) := rfl
  have hT_prod (n : ℕ) (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) (x : ℝ) :
      T n g x = ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * realBilinearProd g x := rfl
  have hcoef_enorm (n : ℕ) :
      ‖(((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ))‖ₑ = ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) := by
    have hnn : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
      have : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hsup_eq (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) (x : ℝ) :
      (⨆ n : ℕ, ‖T n g x‖ₑ) = ‖realBilinearProd g x‖ₑ := by
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      rw [hT_prod, eNorm_mul, hcoef_enorm]
      have hle : ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2)) ≤ 1 :=
        ENNReal.ofReal_le_one.2 (by
          have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
          linarith)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle zero_le
    · have htend : Tendsto (fun n : ℕ ↦ ‖T n g x‖ₑ) atTop (𝓝 ‖realBilinearProd g x‖ₑ) := by
        have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have h0' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            h0.congr fun n ↦ by push_cast; ring
          simpa only [sub_zero] using tendsto_const_nhds.sub h0'
        have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
          simpa only [Function.comp_def, ENNReal.ofReal_one] using
            (ENNReal.continuous_ofReal.tendsto 1).comp h1'
        have h3 := ENNReal.Tendsto.mul_const h2
          (Or.inr (eNorm_ne_top (x := realBilinearProd g x)))
        rw [one_mul] at h3
        exact h3.congr fun n ↦ by rw [hT_prod, eNorm_mul, hcoef_enorm]
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦ le_iSup (fun k ↦ ‖T k g x‖ₑ) n)
  refine ⟨T, hT_val, fun f ↦ ?_, ?_⟩
  · have hm (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) :
        AEStronglyMeasurable (realBilinearProd g) volume :=
      (((mem_boundedCompactSupportSubmodule_iff volume).1 (g 0).2).1).mul
        (((mem_boundedCompactSupportSubmodule_iff volume).1 (g 1).2).1)
    have hmain := multisublinear_sup_unweighted_weighted_interpolation_compactSupport T
      (p₀ := fun _ ↦ 1) (p₁ := fun _ ↦ 3) (P₀ := 1 / 2) (P₁ := 3 / 2) (θ := 1 / 2)
      (M₀ := 1) (M₁ := 1) (fun _ ↦ one_pos) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
      (by constructor <;> norm_num) zero_le_one zero_le_one (w := fun _ _ ↦ 1) (v := fun _ ↦ 1)
      (fun _ ↦ aemeasurable_const)
      (fun _ ↦ Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
      aemeasurable_const (Eventually.of_forall fun _ ↦ ⟨zero_lt_one, ENNReal.one_lt_top⟩)
      (fun n g ↦ (hm g).const_smul _)
      (fun g ↦ by
        simp_rw [hsup_eq]
        have h := eLpNorm_realBilinearProd_le (p := 1) one_pos g
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          ENNReal.ofReal_ne_top (hm g), ENNReal.toReal_ofReal (by norm_num)] at h
        simpa [Fin.prod_univ_two] using h)
      (fun g _ ↦ by
        simp_rw [hsup_eq, ENNReal.one_rpow, mul_one, show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl,
          withDensity_one]
        have h := eLpNorm_realBilinearProd_le (p := 3) (by norm_num) g
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          ENNReal.ofReal_ne_top (hm g), ENNReal.toReal_ofReal (by norm_num)] at h
        simpa [Fin.prod_univ_two] using h)
      f
    have hp_eq : interpExponent (1 : ℝ) 3 (1 / 2) = 3 / 2 := by
      simp only [interpExponent_def]; norm_num
    have hP_eq : interpExponent ((1 : ℝ) / 2) (3 / 2) (1 / 2) = 3 / 4 := by
      simp only [interpExponent_def]; norm_num
    simpa only [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one, mul_one,
      Real.one_rpow, ENNReal.ofReal_one, one_mul, hp_eq, hP_eq] using hmain
  · let χ : boundedCompactSupportSubmodule (volume : Measure ℝ) :=
      ⟨(Icc (0 : ℝ) 1).indicator 1, indicator_Icc_mem_boundedCompactSupportSubmodule⟩
    refine ⟨fun _ ↦ χ, ?_⟩
    simp_rw [hsup_eq]
    have hχm : AEStronglyMeasurable (realBilinearProd fun _ ↦ χ) volume :=
      (((mem_boundedCompactSupportSubmodule_iff volume).1 χ.2).1).mul
        (((mem_boundedCompactSupportSubmodule_iff volume).1 χ.2).1)
    have hmul : realBilinearProd (fun _ ↦ χ) = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; dsimp only [realBilinearProd, χ]; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [hx]
    have hp_ne : ENNReal.ofReal (3 / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    have heq : (∫⁻ x, ‖realBilinearProd (fun _ ↦ χ) x‖ₑ ^ ((3 : ℝ) / 4) ∂volume) ^
        (1 / ((3 : ℝ) / 4)) =
        eLpNorm (realBilinearProd (fun _ ↦ χ)) (ENNReal.ofReal (3 / 4)) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top hχm,
        ENNReal.toReal_ofReal (by norm_num)]
    rw [heq, hmul, eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet hp_ne
      ENNReal.ofReal_ne_top]
    simp [Real.volume_Icc]

/-- **Negative membership witness**: the constant function `1 : ℝ → ℂ` does not belong to
`boundedCompactSupportSubmodule (volume : Measure ℝ)`. -/
theorem const_one_notMem_boundedCompactSupportSubmodule_real :
    (1 : ℝ → ℂ) ∉ boundedCompactSupportSubmodule (volume : Measure ℝ) := by
  intro hmem
  have hcomp : IsCompact (tsupport (1 : ℝ → ℂ)) :=
    ((mem_boundedCompactSupportSubmodule_iff volume).1 hmem).2.1
  have huniv : tsupport (1 : ℝ → ℂ) = univ := by
    rw [tsupport, show support (1 : ℝ → ℂ) = univ by ext; simp, closure_univ]
  exact not_compactSpace_iff.2 (by infer_instance) (isCompact_univ_iff.1 (huniv ▸ hcomp))

/-- **Sharpness of `M₀^(1-θ) * M₁^θ`**: for arbitrary `0 < M₀, M₁`, `θ ∈ (0, 1)`, `m : ℕ`, and
arbitrary positive exponents `p₀, p₁, P₀, P₁`, there is an `m`-linear operator on one-point Dirac
spaces satisfying both endpoint inequalities with constants `M₀, M₁` for which the interpolated
weighted inequality holds with exact equality `M₀ ^ (1 - θ) * M₁ ^ θ` at constant `1` inputs. -/
theorem multilinear_weighted_sharp_const
    {m : ℕ} {p₀ p₁ : Fin m → ℝ} {P₀ P₁ θ M₀ M₁ : ℝ}
    (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) :
    let μ : Fin m → Measure Unit := fun _ ↦ Measure.dirac ()
    let ν : Measure Unit := Measure.dirac ()
    let w₀ : Fin m → Unit → ℝ≥0∞ := fun _ _ ↦ 1
    let w₁ : Fin m → Unit → ℝ≥0∞ := fun _ _ ↦ 1
    let v₀ : Unit → ℝ≥0∞ := fun _ ↦ 1
    let v₁ : Unit → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal ((M₁ / M₀) ^ P₁)
    let p : Fin m → ℝ := fun j ↦ interpExponent (p₀ j) (p₁ j) θ
    let P : ℝ := interpExponent P₀ P₁ θ
    let w : Fin m → Unit → ℝ≥0∞ := fun j ↦ steinWeissWeight (p₀ j) (p₁ j) θ (w₀ j) (w₁ j)
    let v : Unit → ℝ≥0∞ := steinWeissWeight P₀ P₁ θ v₀ v₁
    ∃ (T : MultilinearMap (RingHom.id ℂ)
        (fun j : Fin m ↦ boundedFiniteSupportSubmodule (μ j)) (Unit → ℂ))
      (f : ∀ j : Fin m, boundedFiniteSupportSubmodule (μ j)),
      (∀ g : ∀ j, boundedFiniteSupportSubmodule (μ j),
        eLpNorm (T g) (ENNReal.ofReal P₀) (ν.withDensity v₀) ≤
          ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : Unit → ℂ) (ENNReal.ofReal (p₀ j))
            ((μ j).withDensity (w₀ j))) ∧
      (∀ g : ∀ j, boundedFiniteSupportSubmodule (μ j),
        eLpNorm (T g) (ENNReal.ofReal P₁) (ν.withDensity v₁) ≤
          ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : Unit → ℂ) (ENNReal.ofReal (p₁ j))
            ((μ j).withDensity (w₁ j))) ∧
      eLpNorm (T f) (ENNReal.ofReal P) (ν.withDensity v) =
        ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
          ∏ j : Fin m, eLpNorm (f j : Unit → ℂ) (ENNReal.ofReal (p j))
            ((μ j).withDensity (w j)) := by
  intro μ ν w₀ w₁ v₀ v₁ p P w v
  have hP : 0 < P := interpExponent_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hp (j : Fin m) : 0 < p j := interpExponent_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  let evalUnit (j : Fin m) : boundedFiniteSupportSubmodule (μ j) →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ (h : Unit → ℂ) ()
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T : MultilinearMap (RingHom.id ℂ)
      (fun j : Fin m ↦ boundedFiniteSupportSubmodule (μ j)) (Unit → ℂ) :=
    ((MultilinearMap.mkPiRing ℂ (Fin m) ((M₀ : ℂ) • (1 : Unit → ℂ))).compLinearMap evalUnit)
  have hT_enorm (g : ∀ j : Fin m, boundedFiniteSupportSubmodule (μ j)) :
      ‖T g ()‖ₑ = ENNReal.ofReal M₀ * ∏ j : Fin m, ‖(g j : Unit → ℂ) ()‖ₑ := by
    have hT_eq : T g () = (M₀ : ℂ) * ∏ j : Fin m, (g j : Unit → ℂ) () := by
      simp [T, evalUnit, MultilinearMap.mkPiRing_apply, mul_comm]
    rw [hT_eq, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM₀.le,
      ← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp only [ofReal_norm]
  let f1 (j : Fin m) : boundedFiniteSupportSubmodule (μ j) :=
    ⟨1, (mem_boundedFiniteSupportSubmodule_iff (μ j)).2
      ⟨aestronglyMeasurable_const, ⟨univ, MeasurableSet.univ, by simp [μ],
        fun _ h ↦ absurd (mem_univ _) h⟩, 1, fun _ ↦ by simp⟩⟩
  have hdirac_norm {q : ℝ} (hq : 0 < q) (c : ℝ≥0∞) (h : Unit → ℂ) :
      eLpNorm h (ENNReal.ofReal q) ((Measure.dirac ()).withDensity fun _ ↦ c) =
        ‖h ()‖ₑ * c ^ (1 / q) := by
    have hm : AEStronglyMeasurable h ((Measure.dirac ()).withDensity fun _ ↦ c) :=
      (show h = fun _ ↦ h () by ext ⟨⟩; rfl) ▸ aestronglyMeasurable_const
    rw [(eLpNorm_withDensity_rpow aemeasurable_const hq hm).1, lintegral_dirac' _ (by fun_prop),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  have hprod_unit (q : Fin m → ℝ) (hq : ∀ j, 0 < q j)
      (g : ∀ j : Fin m, boundedFiniteSupportSubmodule (μ j)) :
      ∏ j : Fin m, eLpNorm (g j : Unit → ℂ) (ENNReal.ofReal (q j))
        ((Measure.dirac ()).withDensity fun _ ↦ (1 : ℝ≥0∞)) =
        ∏ j : Fin m, ‖(g j : Unit → ℂ) ()‖ₑ :=
    Finset.prod_congr rfl fun j _ ↦ by rw [hdirac_norm (hq j) 1, ENNReal.one_rpow, mul_one]
  refine ⟨T, f1, ?_, ?_, ?_⟩
  · intro g
    change eLpNorm (T g) (ENNReal.ofReal P₀) ((Measure.dirac ()).withDensity fun _ ↦ 1) ≤ _
    rw [hdirac_norm hP₀ 1, ENNReal.one_rpow, mul_one, hprod_unit p₀ hp₀ g, hT_enorm g]
  · intro g
    change eLpNorm (T g) (ENNReal.ofReal P₁)
      ((Measure.dirac ()).withDensity fun _ ↦ ENNReal.ofReal ((M₁ / M₀) ^ P₁)) ≤ _
    rw [hdirac_norm hP₁ (ENNReal.ofReal ((M₁ / M₀) ^ P₁)), hprod_unit p₁ hp₁ g, hT_enorm g,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg hM₁.le hM₀.le) _)
        (one_div_nonneg.2 hP₁.le),
      ← Real.rpow_mul (div_nonneg hM₁.le hM₀.le), mul_one_div_cancel hP₁.ne', Real.rpow_one,
      mul_right_comm, ← ENNReal.ofReal_mul hM₀.le, mul_div_cancel₀ M₁ hM₀.ne']
  · have hw_one (j : Fin m) : w j = fun _ ↦ 1 := by ext _; simp [w, w₀, w₁, steinWeissWeight_def]
    have hv_val : v = fun _ ↦ ENNReal.ofReal ((M₁ / M₀) ^ (θ * P)) := by
      ext _; dsimp only [v, v₀, v₁]
      rw [steinWeissWeight_def, ENNReal.one_rpow, one_mul,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg hM₁.le hM₀.le) _)
          (div_nonneg hθ.1.le hP₁.le),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
          (div_nonneg hM₁.le hM₀.le) _) _) hP.le,
        ← Real.rpow_mul (div_nonneg hM₁.le hM₀.le),
        ← Real.rpow_mul (div_nonneg hM₁.le hM₀.le),
        show P₁ * (θ / P₁) * P = θ * P by have := hP₁.ne'; field_simp]
    change eLpNorm (T f1) (ENNReal.ofReal P) ((Measure.dirac ()).withDensity v) = _
    rw [hv_val, hdirac_norm hP (ENNReal.ofReal ((M₁ / M₀) ^ (θ * P)))]
    have hprod_eq : ∏ j : Fin m, eLpNorm (f1 j : Unit → ℂ) (ENNReal.ofReal (p j))
        ((μ j).withDensity (w j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        change eLpNorm (f1 j : Unit → ℂ) (ENNReal.ofReal (p j))
          ((Measure.dirac ()).withDensity (w j)) = 1
        rw [hw_one j, hdirac_norm (hp j) 1, ENNReal.one_rpow, mul_one]; simp [f1]
    have hTf1 : ‖T f1 ()‖ₑ = ENNReal.ofReal M₀ := by
      rw [hT_enorm f1, Finset.prod_eq_one fun _ _ ↦ by simp [f1], mul_one]
    rw [hprod_eq, mul_one, hTf1,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg hM₁.le hM₀.le) _)
        (one_div_nonneg.2 hP.le),
      ← Real.rpow_mul (div_nonneg hM₁.le hM₀.le),
      show θ * P * (1 / P) = θ by have := hP.ne'; field_simp,
      ← ENNReal.ofReal_mul hM₀.le]
    congr 1
    rw [Real.div_rpow hM₁.le hM₀.le, Real.rpow_sub hM₀, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hM₀ θ).ne']

end Witnesses

end MeasureTheory
