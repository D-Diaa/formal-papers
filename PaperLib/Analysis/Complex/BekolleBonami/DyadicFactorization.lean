module

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicMaximal

import PaperLib.Analysis.Harmonic.Muckenhoupt.RubioDeFrancia
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Dyadic Békollé–Bonami Top-Half Constancy, Coifman–Rochberg Powers, and Factorization

This module establishes the structural properties of the dyadic Békollé–Bonami maximal operator
$M_{\mathcal{D}(\alpha), \Omega}$ and the Coifman–Rochberg and Coifman–Jones–Rubio de Francia
theorems for dyadic Békollé–Bonami weights:

1. Algebraic API for `dyadicBekolleBonamiMaximal` and `dyadicBekolleBonamiB1Char`.
2. Constancy of $M_{\mathcal{D}(\alpha), \Omega} f$ on standard dyadic $1/2$-top halves and
   $4$-almost-constancy on dyadic $3/4$-top halves.
3. The Coifman–Rochberg $B_1$ power theorem: for $0 < \delta < 1$,
   $(M_{\mathcal{D}(\alpha), \Omega} f)^\delta \in B_{1,\mathcal{D}(\alpha),\Omega}$ whenever
   $0 < M_{\mathcal{D}(\alpha), \Omega} f < \infty$ almost everywhere on $\Omega$, with
   $B_1$-constant at most $(2 - \delta) / (1 - \delta)$.
4. The Coifman–Jones–Rubio de Francia factorization theorem on the unit disc:
   $w \in B_{p,\mathcal{D}(\alpha)}$ ($1 < p < \infty$) if and only if
   $w = w_1 w_2^{1 - p}$ almost everywhere for weights $w_1, w_2 \in B_{1,\mathcal{D}(\alpha)}$.

## Main declarations

* `Complex.dyadicBekolleBonamiMaximal_congr_ae`, `Complex.dyadicBekolleBonamiMaximal_mono_ae`,
  `Complex.dyadicBekolleBonamiMaximal_mono`, `Complex.dyadicBekolleBonamiMaximal_const_mul`,
  `Complex.dyadicBekolleBonamiMaximal_add_le`: a.e. congruence, monotonicity, positive
  homogeneity, and subadditivity of $M_{\mathcal{D}(\alpha), \Omega}$.
* `Complex.IsDyadicBekolleBonamiB1.ae_dyadicBekolleBonamiMaximal_le`,
  `Complex.dyadicBekolleBonamiB1Char_le_iff`: sharp $B_1$ characteristic API.
* `Complex.dyadicBekolleBonamiMaximal_const_on_dyadicTopHalf`,
  `Complex.dyadicBekolleBonamiMaximal_le_four_mul_of_mem_dyadicTopHalf_three_quarters`,
  `Complex.isPointwiseAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal`,
  `Complex.isAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal`: top-half constancy and
  $3/4$-top-half almost-constancy of $M_{\mathcal{D}(\alpha), \Omega} f$.
* `Complex.isDyadicBekolleBonamiB1_dyadicBekolleBonamiMaximal_rpow`,
  `Complex.dyadicBekolleBonamiB1Char_dyadicBekolleBonamiMaximal_rpow_le`: Coifman–Rochberg $B_1$
  power theorem.
* `Complex.dyadicBekolleBonamiChar_mul_rpow_one_sub_le`,
  `Complex.isDyadicBekolleBonamiBp_of_factorization`,
  `Complex.exists_dyadicBekolleBonamiB1_factorization_ball`,
  `Complex.isDyadicBekolleBonamiBp_ball_iff_factorization`: Coifman–Jones–Rubio de Francia
  factorization theorem.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Maximal operator algebra and $B_1$ characteristic API -/

/-- Almost-everywhere congruence of `dyadicBekolleBonamiMaximal α Ω`. -/
theorem dyadicBekolleBonamiMaximal_congr_ae {α : ℝ} {Ω : Set ℂ} {f g : ℂ → ℝ≥0∞}
    (hfg : f =ᵐ[diskArea.restrict Ω] g) (z : ℂ) :
    dyadicBekolleBonamiMaximal α Ω f z = dyadicBekolleBonamiMaximal α Ω g z := by
  rw [dyadicBekolleBonamiMaximal_def, dyadicBekolleBonamiMaximal_def]
  refine iSup_congr fun n ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [lintegral_congr_ae (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hfg)]

/-- Almost-everywhere monotonicity of `dyadicBekolleBonamiMaximal α Ω`. -/
theorem dyadicBekolleBonamiMaximal_mono_ae {α : ℝ} {Ω : Set ℂ} {f g : ℂ → ℝ≥0∞}
    (hfg : ∀ᵐ u ∂diskArea.restrict Ω, f u ≤ g u) (z : ℂ) :
    dyadicBekolleBonamiMaximal α Ω f z ≤ dyadicBekolleBonamiMaximal α Ω g z := by
  rw [dyadicBekolleBonamiMaximal_def, dyadicBekolleBonamiMaximal_def]
  refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦
    le_iSup₂_of_le n k (le_iSup₂_of_le hk hz ?_)
  exact mul_le_mul_right
    (lintegral_mono_ae (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hfg)) _

/-- Pointwise monotonicity of `dyadicBekolleBonamiMaximal α Ω`. -/
theorem dyadicBekolleBonamiMaximal_mono {α : ℝ} {Ω : Set ℂ} {f g : ℂ → ℝ≥0∞}
    (hfg : ∀ u, f u ≤ g u) (z : ℂ) :
    dyadicBekolleBonamiMaximal α Ω f z ≤ dyadicBekolleBonamiMaximal α Ω g z :=
  dyadicBekolleBonamiMaximal_mono_ae (.of_forall hfg) z

/-- Positive homogeneity of `dyadicBekolleBonamiMaximal α Ω` for finite scalars `c ≠ ∞`. -/
theorem dyadicBekolleBonamiMaximal_const_mul {α : ℝ} {Ω : Set ℂ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (f : ℂ → ℝ≥0∞) (z : ℂ) :
    dyadicBekolleBonamiMaximal α Ω (fun u ↦ c * f u) z =
      c * dyadicBekolleBonamiMaximal α Ω f z := by
  simp only [dyadicBekolleBonamiMaximal_def, ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [lintegral_const_mul' c f hc, mul_left_comm]

/-- Subadditivity of `dyadicBekolleBonamiMaximal α Ω`. -/
theorem dyadicBekolleBonamiMaximal_add_le {α : ℝ} {Ω : Set ℂ} {f g : ℂ → ℝ≥0∞}
    (hf : AEMeasurable f (diskArea.restrict Ω)) (z : ℂ) :
    dyadicBekolleBonamiMaximal α Ω (f + g) z ≤
      dyadicBekolleBonamiMaximal α Ω f z + dyadicBekolleBonamiMaximal α Ω g z := by
  rw [dyadicBekolleBonamiMaximal_def]
  refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦ ?_
  have hf' : AEMeasurable f (diskArea.restrict (dyadicSquare α n k ∩ Ω)) :=
    hf.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  rw [show ∫⁻ u in dyadicSquare α n k ∩ Ω, (f + g) u ∂diskArea =
      ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea +
        ∫⁻ u in dyadicSquare α n k ∩ Ω, g u ∂diskArea from lintegral_add_left' hf' g,
    mul_add]
  refine add_le_add ?_ ?_ <;> rw [dyadicBekolleBonamiMaximal_def] <;>
    exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hz le_rfl)

/-- Equivalence characterizing `dyadicBekolleBonamiB1Char α Ω w ≤ C`. -/
theorem dyadicBekolleBonamiB1Char_le_iff {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} {C : ℝ≥0∞}
    (hw_pos : ∀ᵐ z ∂diskArea.restrict Ω, 0 < w z ∧ w z < ∞) :
    dyadicBekolleBonamiB1Char α Ω w ≤ C ↔
      ∀ᵐ z ∂diskArea.restrict Ω, dyadicBekolleBonamiMaximal α Ω w z ≤ C * w z := by
  refine ⟨fun hle ↦ ?_, fun hC ↦ by rw [dyadicBekolleBonamiB1Char_def]; exact sInf_le hC⟩
  rcases eq_or_ne C ∞ with rfl | hC_top
  · filter_upwards [hw_pos] with z hz; simp [ENNReal.top_mul hz.1.ne']
  have hB_lt : dyadicBekolleBonamiB1Char α Ω w < ∞ := hle.trans_lt hC_top.lt_top
  set B := dyadicBekolleBonamiB1Char α Ω w
  have hex : ∀ j : ℕ, ∃ C' : ℝ≥0∞,
      (∀ᵐ z ∂diskArea.restrict Ω, dyadicBekolleBonamiMaximal α Ω w z ≤ C' * w z) ∧
        C' < B + ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun j ↦ by
    have hltj :=
      ENNReal.lt_add_right hB_lt.ne (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (j + 1)))
    rwa [show B = dyadicBekolleBonamiB1Char α Ω w from rfl, dyadicBekolleBonamiB1Char_def,
      sInf_lt_iff] at hltj
  choose C' hC'_ae hC'_lt using hex
  filter_upwards [ae_all_iff.mpr hC'_ae, hw_pos] with z hz hz_pos
  have htend : Tendsto (fun j : ℕ ↦ B + ((j + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 B) := by
    simpa only [add_zero, Function.comp_def] using Tendsto.const_add B
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
  exact (ge_of_tendsto (ENNReal.Tendsto.mul_const htend (.inr hz_pos.2.ne))
    (.of_forall fun j ↦ (hz j).trans (mul_le_mul_left (hC'_lt j).le (w z)))).trans
    (mul_le_mul_left hle (w z))

/-- Sharp `B₁` eigen-inequality: `M_{\mathcal{D}(\alpha), \Omega} w ≤ [w]_{B₁} * w` a.e. -/
theorem IsDyadicBekolleBonamiB1.ae_dyadicBekolleBonamiMaximal_le {α : ℝ} {Ω : Set ℂ}
    {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiB1 α Ω w) :
    ∀ᵐ z ∂diskArea.restrict Ω,
      dyadicBekolleBonamiMaximal α Ω w z ≤ dyadicBekolleBonamiB1Char α Ω w * w z :=
  (dyadicBekolleBonamiB1Char_le_iff (isDyadicBekolleBonamiB1_iff.mp hw).1).mp le_rfl

/-! ### 2. Top-half constancy and `3 / 4`-top-half almost-constancy -/

private lemma dyadicTopHalf_subset_dyadicSquare {α ρ : ℝ} {n k : ℕ} :
    dyadicTopHalf α ρ n k ⊆ dyadicSquare α n k := by
  rw [dyadicTopHalf_def, dyadicSquare_def]; exact carlesonTopHalf_subset_carlesonSquare

private lemma mem_dyadicSquare_iff_of_mem_dyadicTopHalf {α : ℝ} {n k m j : ℕ}
    (hk : k < 2 ^ n) (hj : j < 2 ^ m) {z : ℂ} (hz : z ∈ dyadicTopHalf α (1 / 2) n k) :
    z ∈ dyadicSquare α m j ↔ m ≤ n ∧ j = k / 2 ^ (n - m) := by
  constructor
  · intro hzm
    have hr_lo : (2 : ℝ)⁻¹ ^ (n + 1) < 1 - ‖z‖ := by
      rw [dyadicTopHalf_def, mem_carlesonTopHalf_iff] at hz
      linarith [show (2 : ℝ)⁻¹ ^ (n + 1) = (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n by
        rw [pow_succ']; ring, hz.2.2.1]
    have hr_hi : 1 - ‖z‖ ≤ (2 : ℝ)⁻¹ ^ m := by
      rw [dyadicSquare_def, mem_carlesonSquare_iff] at hzm; exact hzm.2.2
    have hmn : m ≤ n := by
      by_contra! hgt
      have hle : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1) hgt
      linarith
    refine ⟨hmn, ?_⟩
    rcases dyadicSquare_subset_or_disjoint α hj hk hmn with ⟨heq, _⟩ | hdisj
    · exact heq
    · exact (Set.disjoint_left.mp hdisj hzm (dyadicTopHalf_subset_dyadicSquare hz)).elim
  · rintro ⟨hmn, rfl⟩
    exact dyadicSquare_subset_ancestor α hmn k (dyadicTopHalf_subset_dyadicSquare hz)

/-- Constancy of `dyadicBekolleBonamiMaximal α Ω f` on each standard dyadic `1 / 2`-top half
intersected with `Ω` (`\label{lem:weighted-dyadic-maximal}`). -/
theorem dyadicBekolleBonamiMaximal_const_on_dyadicTopHalf {α : ℝ} (Ω : Set ℂ)
    (f : ℂ → ℝ≥0∞) {n k : ℕ} (hk : k < 2 ^ n) {z ζ : ℂ}
    (hz : z ∈ dyadicTopHalf α (1 / 2) n k ∩ Ω)
    (hζ : ζ ∈ dyadicTopHalf α (1 / 2) n k ∩ Ω) :
    dyadicBekolleBonamiMaximal α Ω f z = dyadicBekolleBonamiMaximal α Ω f ζ := by
  rw [dyadicBekolleBonamiMaximal_def, dyadicBekolleBonamiMaximal_def]
  refine iSup_congr fun m ↦ iSup_congr fun j ↦ iSup_congr fun hj ↦ ?_
  have hiff : z ∈ dyadicSquare α m j ∩ Ω ↔ ζ ∈ dyadicSquare α m j ∩ Ω := by
    simp only [mem_inter_iff, hz.2, hζ.2, and_true,
      mem_dyadicSquare_iff_of_mem_dyadicTopHalf hk hj hz.1,
      mem_dyadicSquare_iff_of_mem_dyadicTopHalf hk hj hζ.1]
  exact iSup_congr_Prop hiff fun _ ↦ rfl

private lemma diskArea_dyadicSquare_le_four_mul_child (α : ℝ) (n k : ℕ) :
    diskArea (dyadicSquare α n (k / 2)) ≤ 4 * diskArea (dyadicSquare α (n + 1) k) := by
  have h2 : (2 : ℝ)⁻¹ ^ n = 2 * (2 : ℝ)⁻¹ ^ (n + 1) := by rw [pow_succ']; ring
  rw [dyadicSquare_def, dyadicSquare_def, h2]
  exact diskArea_carlesonSquare_two_mul_le _ _ (by positivity)
    (by rw [← h2]; exact pow_le_one₀ (by positivity) (by norm_num))

/-- Quantitative `4`-almost-constancy of `dyadicBekolleBonamiMaximal α Ω f` on every dyadic
`3 / 4`-top half intersected with `Ω` (`\label{lem:weighted-dyadic-maximal}`). -/
theorem dyadicBekolleBonamiMaximal_le_four_mul_of_mem_dyadicTopHalf_three_quarters
    {α : ℝ} (Ω : Set ℂ) (f : ℂ → ℝ≥0∞) {n k : ℕ} (hk : k < 2 ^ n) {z ζ : ℂ}
    (hz : z ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω)
    (hζ : ζ ∈ dyadicTopHalf α (3 / 4) n k ∩ Ω) :
    dyadicBekolleBonamiMaximal α Ω f z ≤ 4 * dyadicBekolleBonamiMaximal α Ω f ζ := by
  have hζ_sq : ζ ∈ dyadicSquare α n k ∩ Ω := ⟨dyadicTopHalf_subset_dyadicSquare hζ.1, hζ.2⟩
  rw [dyadicBekolleBonamiMaximal_def]
  refine iSup₂_le fun m j ↦ iSup₂_le fun hj hzm ↦ ?_
  have hcases : (z ∈ dyadicSquare α m j → ζ ∈ dyadicSquare α m j) ∨
      (m = n + 1 ∧ (j = 2 * k ∨ j = 2 * k + 1)) := by
    have hz_u := hz.1; rw [dyadicTopHalf_three_quarters_eq_union] at hz_u
    have hzm1 := hzm.1
    rcases hz_u with ((hz0 | hz1) | hz2)
    · rw [mem_dyadicSquare_iff_of_mem_dyadicTopHalf hk hj hz0] at hzm1
      exact Or.inl fun _ ↦ hzm1.2 ▸ dyadicSquare_subset_ancestor α hzm1.1 k hζ_sq.1
    · rw [mem_dyadicSquare_iff_of_mem_dyadicTopHalf (by rw [pow_succ']; omega) hj hz1] at hzm1
      rcases eq_or_lt_of_le hzm1.1 with rfl | hmlt
      · exact Or.inr ⟨rfl, Or.inl (by simpa using hzm1.2)⟩
      · have hdiv : 2 * k / 2 ^ (n + 1 - m) = k / 2 ^ (n - m) := by
          rw [show n + 1 - m = 1 + (n - m) by omega, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
            Nat.mul_div_right _ zero_lt_two]
        exact Or.inl fun _ ↦ hzm1.2 ▸ hdiv ▸
          dyadicSquare_subset_ancestor α (Nat.lt_succ_iff.mp hmlt) k hζ_sq.1
    · rw [mem_dyadicSquare_iff_of_mem_dyadicTopHalf (by rw [pow_succ']; omega) hj hz2] at hzm1
      rcases eq_or_lt_of_le hzm1.1 with rfl | hmlt
      · exact Or.inr ⟨rfl, Or.inr (by simpa using hzm1.2)⟩
      · have hdiv : (2 * k + 1) / 2 ^ (n + 1 - m) = k / 2 ^ (n - m) := by
          rw [show n + 1 - m = 1 + (n - m) by omega, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
            show (2 * k + 1) / 2 = k by omega]
        exact Or.inl fun _ ↦ hzm1.2 ▸ hdiv ▸
          dyadicSquare_subset_ancestor α (Nat.lt_succ_iff.mp hmlt) k hζ_sq.1
  rcases hcases with hmem | ⟨rfl, hj_eq⟩
  · refine (le_mul_of_one_le_left zero_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans
      (mul_le_mul_right (by rw [dyadicBekolleBonamiMaximal_def]
                            exact le_iSup₂_of_le m j (le_iSup_of_le hj
                              (le_iSup_of_le ⟨hmem hzm.1, hζ.2⟩ le_rfl))) 4)
  · have hpar : j / 2 = k := by rcases hj_eq with rfl | rfl <;> omega
    have harea : (diskArea (dyadicSquare α (n + 1) j))⁻¹ ≤
        4 * (diskArea (dyadicSquare α n k))⁻¹ := by
      have hle := hpar ▸ diskArea_dyadicSquare_le_four_mul_child α n j
      calc (diskArea (dyadicSquare α (n + 1) j))⁻¹
          = (diskArea (dyadicSquare α (n + 1) j))⁻¹ *
              (diskArea (dyadicSquare α n k) * (diskArea (dyadicSquare α n k))⁻¹) := by
            rw [ENNReal.mul_inv_cancel (diskArea_dyadicSquare_pos α n k).ne'
              (diskArea_dyadicSquare_ne_top α n k), mul_one]
        _ ≤ (diskArea (dyadicSquare α (n + 1) j))⁻¹ *
              ((4 * diskArea (dyadicSquare α (n + 1) j)) * (diskArea (dyadicSquare α n k))⁻¹) := by
            gcongr
        _ = 4 * (diskArea (dyadicSquare α n k))⁻¹ := by
            rw [← mul_assoc _ _ (diskArea (dyadicSquare α n k))⁻¹, mul_left_comm _ 4,
              ENNReal.inv_mul_cancel (diskArea_dyadicSquare_pos α (n + 1) j).ne'
                (diskArea_dyadicSquare_ne_top α (n + 1) j), mul_one]
    have hint := lintegral_mono_set (f := f) (μ := diskArea)
      (inter_subset_inter_left Ω (hpar ▸ dyadicSquare_subset_parent α n j))
    exact (mul_le_mul' harea hint).trans (by
      rw [mul_assoc, dyadicBekolleBonamiMaximal_def]
      gcongr; exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hζ_sq le_rfl))

/-- Pointwise `4`-almost-constancy of `(dyadicBekolleBonamiMaximal α Ω f · ^ δ)` (`0 < δ ≤ 1`,
in particular `δ = 1`) on dyadic `3 / 4`-top halves in `Ω`. -/
theorem isPointwiseAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal {α : ℝ} {Ω : Set ℂ}
    {f : ℂ → ℝ≥0∞} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfin : ∀ z ∈ Ω ∩ ball (0 : ℂ) 1,
      0 < dyadicBekolleBonamiMaximal α Ω f z ∧ dyadicBekolleBonamiMaximal α Ω f z < ∞) :
    IsPointwiseAlmostConstOnTopHalvesWith α Ω 4
      (fun z ↦ (dyadicBekolleBonamiMaximal α Ω f z) ^ δ) := by
  refine ⟨by norm_num, fun z hz ↦ ⟨ENNReal.rpow_pos (hfin z hz).1 (hfin z hz).2.ne,
    ENNReal.rpow_lt_top_of_nonneg hδ0.le (hfin z hz).2.ne⟩, fun n k hk z hz ζ hζ ↦ ?_⟩
  have hle := ENNReal.rpow_le_rpow
    (dyadicBekolleBonamiMaximal_le_four_mul_of_mem_dyadicTopHalf_three_quarters Ω f hk hz hζ) hδ0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hδ0.le] at hle
  exact hle.trans (mul_le_mul_left
    ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hδ1).trans_eq (ENNReal.rpow_one 4)) _)

/-- Almost-everywhere `4`-almost-constancy of `(dyadicBekolleBonamiMaximal α Ω f · ^ δ)`
(`0 < δ ≤ 1`, in particular `δ = 1`) on dyadic `3 / 4`-top halves in `Ω`. -/
theorem isAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {f : ℂ → ℝ≥0∞} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hfin : ∀ᵐ z ∂diskArea.restrict Ω,
      0 < dyadicBekolleBonamiMaximal α Ω f z ∧ dyadicBekolleBonamiMaximal α Ω f z < ∞) :
    IsAlmostConstOnTopHalvesWith α Ω 4
      (fun z ↦ (dyadicBekolleBonamiMaximal α Ω f z) ^ δ) := by
  refine ⟨by norm_num, hfin.mono fun z hz ↦ ⟨ENNReal.rpow_pos hz.1 hz.2.ne,
    ENNReal.rpow_lt_top_of_nonneg hδ0.le hz.2.ne⟩, fun n k hk ↦ ?_⟩
  have hmeas : MeasurableSet (dyadicTopHalf α (3 / 4) n k ∩ Ω) :=
    measurableSet_carlesonTopHalf.inter hΩ
  refine ae_restrict_of_forall_mem hmeas fun z hz ↦
    ae_restrict_of_forall_mem hmeas fun ζ hζ ↦ ?_
  have hle := ENNReal.rpow_le_rpow
    (dyadicBekolleBonamiMaximal_le_four_mul_of_mem_dyadicTopHalf_three_quarters Ω f hk hz hζ) hδ0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hδ0.le] at hle
  exact hle.trans (mul_le_mul_left
    ((ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hδ1).trans_eq (ENNReal.rpow_one 4)) _)

/-! ### 3. Coifman–Rochberg $B_1$ power theorem -/

private lemma ennreal_rpow_add_le_add_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a b : ℝ≥0∞) :
    (a + b) ^ δ ≤ a ^ δ + b ^ δ := by
  rcases eq_or_ne a ∞ with rfl | ha_top; · simp [ENNReal.top_rpow_of_pos hδ0]
  rcases eq_or_ne b ∞ with rfl | hb_top; · simp [ENNReal.top_rpow_of_pos hδ0]
  rcases eq_or_ne a 0 with rfl | ha0; · simp [ENNReal.zero_rpow_of_pos hδ0]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [ENNReal.zero_rpow_of_pos hδ0]
  set x := a.toReal; set y := b.toReal
  have hx : 0 < x := ENNReal.toReal_pos ha0 ha_top; have hy : 0 < y := ENNReal.toReal_pos hb0 hb_top
  rw [show a = ENNReal.ofReal x from (ENNReal.ofReal_toReal ha_top).symm,
    show b = ENNReal.ofReal y from (ENNReal.ofReal_toReal hb_top).symm,
    ← ENNReal.ofReal_add hx.le hy.le, ENNReal.ofReal_rpow_of_nonneg (add_pos hx hy).le hδ0.le,
    ENNReal.ofReal_rpow_of_nonneg hx.le hδ0.le, ENNReal.ofReal_rpow_of_nonneg hy.le hδ0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : x / (x + y) ≤ (x / (x + y)) ^ δ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by linarith)).mpr (by linarith)) hδ1
  have h2 : y / (x + y) ≤ (y / (x + y)) ^ δ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by linarith)).mpr (by linarith)) hδ1
  rw [Real.div_rpow hx.le (by linarith)] at h1; rw [Real.div_rpow hy.le (by linarith)] at h2
  have hsum : (1 : ℝ) ≤ x ^ δ / (x + y) ^ δ + y ^ δ / (x + y) ^ δ := by
    have : x / (x + y) + y / (x + y) = 1 := by field_simp
    linarith
  rwa [← add_div, one_le_div (Real.rpow_pos_of_pos (by linarith) δ)] at hsum

private def maxSubIndices (P : ℕ → ℕ → Prop) : Set (ℕ × ℕ) :=
  {p | p.2 < 2 ^ p.1 ∧ P p.1 p.2 ∧ ∀ m < p.1, ¬ P m (p.2 / 2 ^ (p.1 - m))}

private lemma pairwiseDisjoint_maxSubIndices (α : ℝ) (P : ℕ → ℕ → Prop) :
    (maxSubIndices P).PairwiseDisjoint (fun p ↦ dyadicSquare α p.1 p.2) := by
  have haux : ∀ {p q : ℕ × ℕ}, p ∈ maxSubIndices P → q ∈ maxSubIndices P →
      p ≠ q → p.1 ≤ q.1 → Disjoint (dyadicSquare α p.1 p.2) (dyadicSquare α q.1 q.2) := by
    intro p q hp hq hpq hle
    rcases dyadicSquare_subset_or_disjoint α hp.1 hq.1 hle with ⟨hk_eq, _⟩ | hdisj
    · rcases eq_or_lt_of_le hle with hm_eq | hm_lt
      · exact (hpq (Prod.ext hm_eq (by simpa [hm_eq] using hk_eq))).elim
      · exact (hq.2.2 p.1 hm_lt (hk_eq ▸ hp.2.1)).elim
    · exact hdisj
  intro p hp q hq hpq
  rcases le_total p.1 q.1 with hle | hle
  · exact haux hp hq hpq hle
  · exact (haux hq hp hpq.symm hle).symm

private lemma biUnion_maxSubIndices_eq (α : ℝ) (P : ℕ → ℕ → Prop) :
    (⋃ p ∈ maxSubIndices P, dyadicSquare α p.1 p.2) =
      ⋃ (n : ℕ) (k : ℕ) (_ : k < 2 ^ n) (_ : P n k), dyadicSquare α n k := by
  ext z; simp only [mem_iUnion, exists_prop]
  refine ⟨fun ⟨⟨n, k⟩, ⟨hk, hP, _⟩, hz⟩ ↦ ⟨n, k, hk, hP, hz⟩, ?_⟩
  rintro ⟨n, k, hk, hP, hz⟩; classical
  have hex : ∃ m : ℕ, m ≤ n ∧ P m (k / 2 ^ (n - m)) := ⟨n, le_rfl, by simpa using hP⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀_le, hm₀_P⟩ := Nat.find_spec hex
  have hk₀ : k / 2 ^ (n - m₀) < 2 ^ m₀ := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hm₀_le]; exact hk
  refine ⟨(m₀, k / 2 ^ (n - m₀)),
    ⟨hk₀, hm₀_P, fun m hm hmP ↦ Nat.find_min hex hm ⟨hm.le.trans hm₀_le, ?_⟩⟩,
    dyadicSquare_subset_ancestor α hm₀_le k hz⟩
  rwa [Nat.div_div_eq_div_mul, ← pow_add, show n - m₀ + (m₀ - m) = n - m by omega] at hmP

private lemma diskArea_dyadicBekolleBonamiMaximal_indicator_gt_le {α : ℝ} {Ω : Set ℂ}
    {f : ℂ → ℝ≥0∞} {n k : ℕ} (hk : k < 2 ^ n) {t : ℝ}
    (ht : (diskArea (dyadicSquare α n k))⁻¹ *
      ∫⁻ u in dyadicSquare α n k ∩ Ω, f u ∂diskArea < ENNReal.ofReal t) :
    let S := dyadicSquare α n k
    diskArea {w ∈ S ∩ Ω | ENNReal.ofReal t < dyadicBekolleBonamiMaximal α Ω (S.indicator f) w} ≤
      (ENNReal.ofReal t)⁻¹ * ∫⁻ u in S ∩ Ω, f u ∂diskArea := by
  intro S
  have ht_pos : 0 < t := by
    by_contra! hle; rw [ENNReal.ofReal_of_nonpos hle] at ht; exact not_lt_zero ht
  have ha0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht_pos).ne'
  let P : ℕ → ℕ → Prop := fun m j ↦ n < m ∧ dyadicSquare α m j ⊆ S ∧
    ENNReal.ofReal t < (diskArea (dyadicSquare α m j))⁻¹ *
      ∫⁻ u in dyadicSquare α m j ∩ Ω, f u ∂diskArea
  have hsub : {w ∈ S ∩ Ω | ENNReal.ofReal t < dyadicBekolleBonamiMaximal α Ω (S.indicator f) w} ⊆
      ⋃ q ∈ maxSubIndices P, dyadicSquare α q.1 q.2 := by
    intro w ⟨⟨hwS, _⟩, hlt⟩
    simp only [dyadicBekolleBonamiMaximal_def, lt_iSup_iff, exists_prop] at hlt
    rcases hlt with ⟨m, j, hj, ⟨hwmj, _⟩, hm_lt⟩
    have hmn : n < m := by
      by_contra! hm_le
      rcases dyadicSquare_subset_or_disjoint α hj hk hm_le with ⟨_, hS_sub⟩ | hdisj
      · have hint_le : ∫⁻ u in dyadicSquare α m j ∩ Ω, S.indicator f u ∂diskArea ≤
            ∫⁻ u in S ∩ Ω, f u ∂diskArea := by
          refine (lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl)
            le_rfl).trans_eq ?_
          rw [lintegral_indicator measurableSet_dyadicSquare,
            Measure.restrict_restrict measurableSet_dyadicSquare]
        exact ht.not_ge (hm_lt.le.trans (mul_le_mul' (ENNReal.inv_le_inv.mpr (measure_mono hS_sub))
          hint_le))
      · exact (Set.disjoint_left.mp hdisj hwmj hwS).elim
    rcases dyadicSquare_subset_or_disjoint α hk hj hmn.le with ⟨_, hsub_S⟩ | hdisj
    · have hint_eq : ∫⁻ u in dyadicSquare α m j ∩ Ω, S.indicator f u ∂diskArea =
          ∫⁻ u in dyadicSquare α m j ∩ Ω, f u ∂diskArea := by
        rw [← Measure.restrict_restrict measurableSet_dyadicSquare]
        exact lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_dyadicSquare fun u hu ↦
          S.indicator_of_mem (hsub_S hu) f)
      exact (biUnion_maxSubIndices_eq α P).symm.subset (by
        simp only [mem_iUnion, exists_prop]; exact ⟨m, j, hj, ⟨hmn, hsub_S, hint_eq ▸ hm_lt⟩, hwmj⟩)
    · exact (Set.disjoint_left.mp hdisj hwS hwmj).elim
  have hdisj := pairwiseDisjoint_maxSubIndices α P
  have hmeas_sq : ∀ q ∈ maxSubIndices P, MeasurableSet (dyadicSquare α q.1 q.2) :=
    fun _ _ ↦ measurableSet_dyadicSquare
  refine (measure_mono hsub).trans ?_
  rw [measure_biUnion (Set.to_countable _) hdisj hmeas_sq]
  have hterm : ∀ q : maxSubIndices P, diskArea (dyadicSquare α q.1.1 q.1.2) ≤
      (ENNReal.ofReal t)⁻¹ * ∫⁻ u in dyadicSquare α q.1.1 q.1.2 ∩ Ω, f u ∂diskArea := by
    rintro ⟨⟨m, j⟩, ⟨_, ⟨_, _, hlt⟩, _⟩⟩
    calc diskArea (dyadicSquare α m j)
        = (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * diskArea (dyadicSquare α m j)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal t)⁻¹ * (((diskArea (dyadicSquare α m j))⁻¹ *
            ∫⁻ u in dyadicSquare α m j ∩ Ω, f u ∂diskArea) * diskArea (dyadicSquare α m j)) := by
          gcongr
      _ = (ENNReal.ofReal t)⁻¹ * ∫⁻ u in dyadicSquare α m j ∩ Ω, f u ∂diskArea := by
          rw [mul_right_comm, ENNReal.inv_mul_cancel (diskArea_dyadicSquare_pos α m j).ne'
            (diskArea_dyadicSquare_ne_top α m j), one_mul]
  calc ∑' q : maxSubIndices P, diskArea (dyadicSquare α q.1.1 q.1.2)
      ≤ ∑' q : maxSubIndices P,
          (ENNReal.ofReal t)⁻¹ * ∫⁻ u in dyadicSquare α q.1.1 q.1.2 ∩ Ω, f u ∂diskArea :=
        tsum_le_tsum hterm
    _ = (ENNReal.ofReal t)⁻¹ * ∫⁻ u in (⋃ q ∈ maxSubIndices P, dyadicSquare α q.1 q.2),
          f u ∂(diskArea.restrict Ω) := by
        rw [ENNReal.tsum_mul_left, lintegral_biUnion (Set.to_countable _) hmeas_sq hdisj]
        congr 1
        exact tsum_congr fun q ↦ by rw [Measure.restrict_restrict measurableSet_dyadicSquare]
    _ ≤ (ENNReal.ofReal t)⁻¹ * ∫⁻ u in S ∩ Ω, f u ∂diskArea := by
        rw [← Measure.restrict_restrict measurableSet_dyadicSquare]
        gcongr; exact iUnion₂_subset fun _ hq ↦ hq.2.1.2.1

private lemma setLIntegral_dyadicBekolleBonamiMaximal_indicator_rpow_le {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {f : ℂ → ℝ≥0∞} {n k : ℕ} (hk : k < 2 ^ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {z : ℂ} (hz : z ∈ dyadicSquare α n k ∩ Ω)
    (hz_top : dyadicBekolleBonamiMaximal α Ω f z < ∞) :
    let S := dyadicSquare α n k
    (diskArea S)⁻¹ *
        ∫⁻ w in S ∩ Ω, (dyadicBekolleBonamiMaximal α Ω (S.indicator f) w) ^ δ ∂diskArea ≤
      ENNReal.ofReal (1 / (1 - δ)) * (dyadicBekolleBonamiMaximal α Ω f z) ^ δ := by
  intro S
  set M₁ := dyadicBekolleBonamiMaximal α Ω (S.indicator f)
  set A : ℝ≥0∞ := (diskArea S)⁻¹ * ∫⁻ u in S ∩ Ω, f u ∂diskArea
  have hA_le : A ≤ dyadicBekolleBonamiMaximal α Ω f z := by
    rw [dyadicBekolleBonamiMaximal_def]
    exact le_iSup₂_of_le n k (le_iSup_of_le hk (le_iSup_of_le hz le_rfl))
  have hA_top : A ≠ ∞ := (hA_le.trans_lt hz_top).ne
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hint0 : ∫⁻ u in S ∩ Ω, f u ∂diskArea = 0 := (mul_eq_zero.mp hA0).resolve_left
      (ENNReal.inv_ne_zero.mpr (diskArea_dyadicSquare_ne_top α n k))
    have hM₁0 : ∀ w ∈ S ∩ Ω, M₁ w = 0 := fun w _ ↦ by
      dsimp [M₁]; rw [dyadicBekolleBonamiMaximal_def]; simp only [ENNReal.iSup_eq_zero]
      intro m j _ _
      have hle : ∫⁻ u in dyadicSquare α m j ∩ Ω, S.indicator f u ∂diskArea ≤
          ∫⁻ u in S ∩ Ω, f u ∂diskArea :=
        (lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl) le_rfl).trans_eq
          (by rw [lintegral_indicator measurableSet_dyadicSquare,
            Measure.restrict_restrict measurableSet_dyadicSquare])
      rw [nonpos_iff_eq_zero.mp (hle.trans_eq hint0), mul_zero]
    rw [setLIntegral_congr_fun (g := fun _ ↦ (0 : ℝ≥0∞)) (measurableSet_dyadicSquare.inter hΩ)
      fun w hw ↦ by simp [hM₁0 w hw, ENNReal.zero_rpow_of_pos hδ0]]
    simp
  have hM₁_meas : Measurable M₁ := measurable_dyadicBekolleBonamiMaximal α hΩ _
  set μ := diskArea.restrict (S ∩ Ω)
  have hcake := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hM₁_meas.aemeasurable hδ0
  let F₁ : ℝ → ℝ≥0∞ :=
    {t : ℝ | ENNReal.ofReal (1 * t) < A}.indicator (fun t ↦ ENNReal.ofReal (t ^ (δ - 1)))
  let F₂ : ℝ → ℝ≥0∞ :=
    {t : ℝ | A ≤ ENNReal.ofReal (1 * t)}.indicator (fun t ↦ ENNReal.ofReal (t ^ (δ - 2)))
  have hF₁_meas : Measurable F₁ := ((measurable_id.pow measurable_const).ennreal_ofReal).indicator
    (measurableSet_lt ((measurable_id.const_mul 1).ennreal_ofReal) measurable_const)
  have hF₂_meas : Measurable F₂ := ((measurable_id.pow measurable_const).ennreal_ofReal).indicator
    (measurableSet_le measurable_const ((measurable_id.const_mul 1).ennreal_ofReal))
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      μ {w | ENNReal.ofReal t < M₁ w} * ENNReal.ofReal (t ^ (δ - 1)) ≤
        diskArea S * F₁ t + (diskArea S * A) * F₂ t := fun t (ht : 0 < t) ↦ by
    have hμ_eq : μ {w | ENNReal.ofReal t < M₁ w} =
        diskArea {w ∈ S ∩ Ω | ENNReal.ofReal t < M₁ w} := by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const hM₁_meas), inter_comm]; rfl
    rw [hμ_eq]
    by_cases hlt : ENNReal.ofReal t < A
    · refine le_trans ?_ le_self_add
      dsimp [F₁]; rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal (1 * t) < A} by
        simpa using hlt)]
      gcongr; exact (Set.sep_subset (S ∩ Ω) _).trans inter_subset_left
    · have hle : A ≤ ENNReal.ofReal t := not_lt.mp hlt
      have hF₂ : F₂ t = ENNReal.ofReal (t ^ (δ - 2)) :=
        Set.indicator_of_mem (show t ∈ {t : ℝ | A ≤ ENNReal.ofReal (1 * t)} by simpa using hle) _
      have hpow : t ^ (δ - 2) = t⁻¹ * t ^ (δ - 1) := by
        rw [show δ - 2 = -1 + (δ - 1) by ring, Real.rpow_add ht, Real.rpow_neg_one]
      by_cases hlt' : A < ENNReal.ofReal t
      · have hweak := diskArea_dyadicBekolleBonamiMaximal_indicator_gt_le hk hlt'
        have hint_eq : ∫⁻ u in S ∩ Ω, f u ∂diskArea = diskArea S * A := by
          dsimp [A]; rw [← mul_assoc, ENNReal.mul_inv_cancel (diskArea_dyadicSquare_pos α n k).ne'
            (diskArea_dyadicSquare_ne_top α n k), one_mul]
        dsimp at hweak; rw [hint_eq] at hweak
        refine le_trans (le_trans (mul_le_mul_left hweak _) (le_of_eq ?_)) le_add_self
        rw [hF₂, hpow, ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), ENNReal.ofReal_inv_of_pos ht]
        ring
      · have heq_t : A = ENNReal.ofReal t := le_antisymm hle (not_lt.mp hlt')
        refine le_trans (le_trans (mul_le_mul_left (measure_mono
          ((Set.sep_subset (S ∩ Ω) _).trans inter_subset_left)) _) ?_) le_add_self
        rw [hF₂, heq_t, hpow, ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
          ENNReal.ofReal_inv_of_pos ht, mul_assoc, ← mul_assoc (ENNReal.ofReal t),
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, one_mul]
  have hI₁ : ∫⁻ t in Ioi (0 : ℝ), diskArea S * F₁ t =
      diskArea S * (ENNReal.ofReal (1 / δ) * A ^ δ) := by
    rw [lintegral_const_mul _ hF₁_meas, TauCeti.lintegral_indicator_ofReal_rpow_Ioi
      (by linarith) one_pos A, show δ - 1 + 1 = δ by ring, Real.one_rpow]
  have hI₂ : ∫⁻ t in Ioi (0 : ℝ), (diskArea S * A) * F₂ t =
      (diskArea S * A) * (ENNReal.ofReal (1 / (1 - δ)) * A ^ (δ - 1)) := by
    rw [lintegral_const_mul _ hF₂_meas, TauCeti.lintegral_indicator_le_ofReal_rpow_Ioi
      (by linarith) one_pos A, show δ - 2 + 1 = δ - 1 by ring, Real.one_rpow, neg_sub]
  have hbd : ∫⁻ w in S ∩ Ω, (M₁ w) ^ δ ∂diskArea ≤
      ENNReal.ofReal (1 / (1 - δ)) * diskArea S * A ^ δ :=
    calc ∫⁻ w in S ∩ Ω, (M₁ w) ^ δ ∂diskArea
        = ENNReal.ofReal δ * ∫⁻ t in Ioi (0 : ℝ),
            μ {w | ENNReal.ofReal t < M₁ w} * ENNReal.ofReal (t ^ (δ - 1)) := hcake
      _ ≤ ENNReal.ofReal δ * ∫⁻ t in Ioi (0 : ℝ), (diskArea S * F₁ t + (diskArea S * A) * F₂ t) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi hslice) _
      _ = (ENNReal.ofReal δ * ENNReal.ofReal (1 / δ)) * (diskArea S * A ^ δ) +
            (ENNReal.ofReal δ * ENNReal.ofReal (1 / (1 - δ))) *
              (diskArea S * (A * A ^ (δ - 1))) := by
          rw [lintegral_add_left (hF₁_meas.const_mul _) _, hI₁, hI₂]; ring
      _ = ENNReal.ofReal (1 / (1 - δ)) * diskArea S * A ^ δ := by
          rw [← ENNReal.ofReal_mul hδ0.le, mul_one_div_cancel hδ0.ne', ENNReal.ofReal_one, one_mul,
            show A * A ^ (δ - 1) = A ^ δ by
              nth_rw 1 [← ENNReal.rpow_one A]
              rw [← ENNReal.rpow_add _ _ hA0 hA_top, show 1 + (δ - 1) = δ by ring],
            add_comm (diskArea S * A ^ δ), ← add_one_mul _ (diskArea S * A ^ δ),
            ← ENNReal.ofReal_mul hδ0.le, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (by positivity) zero_le_one,
            show δ * (1 / (1 - δ)) + 1 = 1 / (1 - δ) by field_simp; ring]; ring
  calc (diskArea S)⁻¹ * ∫⁻ w in S ∩ Ω, (M₁ w) ^ δ ∂diskArea
      ≤ (diskArea S)⁻¹ * (ENNReal.ofReal (1 / (1 - δ)) * diskArea S * A ^ δ) := by gcongr
    _ = ENNReal.ofReal (1 / (1 - δ)) * A ^ δ := by
        rw [mul_assoc, mul_left_comm (diskArea S)⁻¹, ← mul_assoc (diskArea S)⁻¹,
          ENNReal.inv_mul_cancel (diskArea_dyadicSquare_pos α n k).ne'
            (diskArea_dyadicSquare_ne_top α n k), one_mul]
    _ ≤ ENNReal.ofReal (1 / (1 - δ)) * (dyadicBekolleBonamiMaximal α Ω f z) ^ δ := by gcongr

private lemma dyadicBekolleBonamiMaximal_rpow_square_avg_le {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {f : ℂ → ℝ≥0∞} (hf : Measurable f) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {n k : ℕ} (hk : k < 2 ^ n) {z : ℂ} (hz : z ∈ dyadicSquare α n k ∩ Ω)
    (hz_top : dyadicBekolleBonamiMaximal α Ω f z < ∞) :
    (diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ w in dyadicSquare α n k ∩ Ω, (dyadicBekolleBonamiMaximal α Ω f w) ^ δ ∂diskArea ≤
      ENNReal.ofReal ((2 - δ) / (1 - δ)) * (dyadicBekolleBonamiMaximal α Ω f z) ^ δ := by
  set S := dyadicSquare α n k
  have h1 := setLIntegral_dyadicBekolleBonamiMaximal_indicator_rpow_le hΩ hk hδ0 hδ1 hz hz_top
  have h2 : ∀ w ∈ S ∩ Ω,
      dyadicBekolleBonamiMaximal α Ω (Sᶜ.indicator f) w ≤ dyadicBekolleBonamiMaximal α Ω f z := by
    intro w hw; rw [dyadicBekolleBonamiMaximal_def]
    refine iSup₂_le fun m j ↦ iSup₂_le fun hj ⟨hwm, _⟩ ↦ ?_
    rcases le_or_gt m n with hm_le | hm_gt
    · rcases dyadicSquare_subset_or_disjoint α hj hk hm_le with ⟨_, hS_sub⟩ | hdisj
      · refine (mul_le_mul_right (setLIntegral_mono_ae' (measurableSet_dyadicSquare.inter hΩ)
            (.of_forall fun u _ ↦ Set.indicator_le_self _ _ u)) _).trans ?_
        rw [dyadicBekolleBonamiMaximal_def]
        exact le_iSup₂_of_le m j (le_iSup_of_le hj (le_iSup_of_le ⟨hS_sub hz.1, hz.2⟩ le_rfl))
      · exact (Set.disjoint_left.mp hdisj hwm hw.1).elim
    · rcases dyadicSquare_subset_or_disjoint α hk hj hm_gt.le with ⟨_, hsub_S⟩ | hdisj
      · rw [setLIntegral_congr_fun (measurableSet_dyadicSquare.inter hΩ)
          fun u hu ↦ Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hsub_S hu.1)) f]
        simp
      · exact (Set.disjoint_left.mp hdisj hw.1 hwm).elim
  have hpt : ∀ w ∈ S ∩ Ω, (dyadicBekolleBonamiMaximal α Ω f w) ^ δ ≤
      (dyadicBekolleBonamiMaximal α Ω (S.indicator f) w) ^ δ +
        (dyadicBekolleBonamiMaximal α Ω f z) ^ δ := fun w hw ↦ by
    have hsplit : f = S.indicator f + Sᶜ.indicator f := by
      ext u; by_cases hu : u ∈ S <;> simp [hu]
    have hadd : dyadicBekolleBonamiMaximal α Ω f w ≤
        dyadicBekolleBonamiMaximal α Ω (S.indicator f) w +
          dyadicBekolleBonamiMaximal α Ω (Sᶜ.indicator f) w := by
      conv_lhs => rw [hsplit]
      exact dyadicBekolleBonamiMaximal_add_le
        ((hf.indicator measurableSet_dyadicSquare).aemeasurable) w
    exact (ENNReal.rpow_le_rpow
      (hadd.trans (add_le_add_right (h2 w hw) _)) hδ0.le).trans
      (ennreal_rpow_add_le_add_rpow hδ0 hδ1.le _ _)
  have hM₁_meas := measurable_dyadicBekolleBonamiMaximal α hΩ (S.indicator f)
  calc (diskArea S)⁻¹ * ∫⁻ w in S ∩ Ω, (dyadicBekolleBonamiMaximal α Ω f w) ^ δ ∂diskArea
      ≤ (diskArea S)⁻¹ * ∫⁻ w in S ∩ Ω,
          ((dyadicBekolleBonamiMaximal α Ω (S.indicator f) w) ^ δ +
            (dyadicBekolleBonamiMaximal α Ω f z) ^ δ) ∂diskArea :=
        mul_le_mul_right (setLIntegral_mono' (measurableSet_dyadicSquare.inter hΩ) hpt) _
    _ = (diskArea S)⁻¹ * ∫⁻ w in S ∩ Ω, (dyadicBekolleBonamiMaximal α Ω (S.indicator f) w) ^ δ
          ∂diskArea + ((diskArea S)⁻¹ * diskArea (S ∩ Ω)) *
            (dyadicBekolleBonamiMaximal α Ω f z) ^ δ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_add,
          mul_comm ((dyadicBekolleBonamiMaximal α Ω f z) ^ δ), ← mul_assoc]
    _ ≤ ENNReal.ofReal (1 / (1 - δ)) * (dyadicBekolleBonamiMaximal α Ω f z) ^ δ +
          1 * (dyadicBekolleBonamiMaximal α Ω f z) ^ δ :=
        add_le_add h1 (mul_le_mul_left ((mul_le_mul_right (measure_mono inter_subset_left)
          _).trans_eq (ENNReal.inv_mul_cancel (diskArea_dyadicSquare_pos α n k).ne'
            (diskArea_dyadicSquare_ne_top α n k))) _)
    _ = ENNReal.ofReal ((2 - δ) / (1 - δ)) * (dyadicBekolleBonamiMaximal α Ω f z) ^ δ := by
        rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
        congr 2; field_simp; ring

/-- **Coifman–Rochberg $B_1$ power theorem** (`\label{thm:rubio-de-francia-bekolle-bonami}`(i)):
for `0 < δ < 1` and measurable `f` with `0 < M_{D(α), Ω} f < ∞` almost everywhere on `Ω`,
the weight `u := (M_{D(α), Ω} f) ^ δ` belongs to `IsDyadicBekolleBonamiB1 α Ω`. -/
theorem isDyadicBekolleBonamiB1_dyadicBekolleBonamiMaximal_rpow {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {f : ℂ → ℝ≥0∞} (hf : Measurable f) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hfin : ∀ᵐ z ∂diskArea.restrict Ω,
      0 < dyadicBekolleBonamiMaximal α Ω f z ∧ dyadicBekolleBonamiMaximal α Ω f z < ∞) :
    IsDyadicBekolleBonamiB1 α Ω (fun z ↦ (dyadicBekolleBonamiMaximal α Ω f z) ^ δ) := by
  let u : ℂ → ℝ≥0∞ := fun z ↦ (dyadicBekolleBonamiMaximal α Ω f z) ^ δ
  have hC_nn : 0 ≤ (2 - δ) / (1 - δ) := div_nonneg (by linarith) (by linarith)
  let c : ℝ≥0 := ⟨(2 - δ) / (1 - δ), hC_nn⟩
  refine ⟨hfin.mono fun _ hz ↦ ⟨ENNReal.rpow_pos hz.1 hz.2.ne,
    ENNReal.rpow_lt_top_of_nonneg hδ0.le hz.2.ne⟩, ?_, c, ?_⟩
  · rcases eq_or_ne (diskArea Ω) 0 with hΩ0 | hΩ0
    · rw [Measure.restrict_eq_zero.mpr hΩ0]; simp
    · have hae : ∀ᵐ z ∂diskArea.restrict Ω,
          z ∈ dyadicSquare α 0 0 ∩ Ω ∧ dyadicBekolleBonamiMaximal α Ω f z < ∞ := by
        rw [dyadicSquare_zero_zero]
        exact ((ae_mem_ball_diskArea_restrict Ω).and
          ((ae_restrict_mem hΩ).and (hfin.mono fun _ h ↦ h.2))).mono
          fun _ hz ↦ ⟨⟨hz.1, hz.2.1⟩, hz.2.2⟩
      have : NeBot (ae (diskArea.restrict Ω)) :=
        ae_neBot.mpr (by simpa [Measure.restrict_apply' hΩ] using hΩ0)
      obtain ⟨z₀, hz₀, hz₀_top⟩ := hae.exists
      have havg := dyadicBekolleBonamiMaximal_rpow_square_avg_le hΩ hf hδ0 hδ1
        (n := 0) (k := 0) (by norm_num) hz₀ hz₀_top
      rw [dyadicSquare_zero_zero, diskArea_ball, inv_one, one_mul] at havg
      rw [← diskArea_restrict_ball, Measure.restrict_restrict hΩ, inter_comm]
      exact havg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hδ0.le hz₀_top.ne))
  · filter_upwards [hfin] with z hz
    rw [dyadicBekolleBonamiMaximal_def]
    refine iSup₂_le fun n k ↦ iSup₂_le fun hk hzk ↦ ?_
    exact (dyadicBekolleBonamiMaximal_rpow_square_avg_le hΩ hf hδ0 hδ1 hk hzk hz.2).trans_eq
      (by simp [c, ENNReal.ofReal_eq_coe_nnreal hC_nn]; rfl)

/-- Quantitative $B_1$-characteristic bound in the Coifman–Rochberg power theorem
(`\label{thm:rubio-de-francia-bekolle-bonami}`(i)). -/
theorem dyadicBekolleBonamiB1Char_dyadicBekolleBonamiMaximal_rpow_le {α : ℝ} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) {f : ℂ → ℝ≥0∞} (hf : Measurable f) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hfin : ∀ᵐ z ∂diskArea.restrict Ω,
      0 < dyadicBekolleBonamiMaximal α Ω f z ∧ dyadicBekolleBonamiMaximal α Ω f z < ∞) :
    dyadicBekolleBonamiB1Char α Ω (fun z ↦ (dyadicBekolleBonamiMaximal α Ω f z) ^ δ) ≤
      ENNReal.ofReal ((2 - δ) / (1 - δ)) := by
  rw [dyadicBekolleBonamiB1Char_def]; refine sInf_le ?_
  filter_upwards [hfin] with z hz; rw [dyadicBekolleBonamiMaximal_def]
  exact iSup₂_le fun n k ↦ iSup₂_le fun hk hzk ↦
    dyadicBekolleBonamiMaximal_rpow_square_avg_le hΩ hf hδ0 hδ1 hk hzk hz.2

/-! ### 4. Coifman–Jones–Rubio de Francia factorization -/

private lemma ennreal_rpow_le_mul_of_le_mul {A B w : ℝ≥0∞} {r : ℝ} (h : A ≤ B * w)
    (hB0 : B ≠ 0) (hB_top : B < ∞) (hw_top : w < ∞) (hr : r ≤ 0) :
    w ^ r ≤ B ^ (-r) * A ^ r := by
  have hle : (B * w) ^ r ≤ A ^ r := by
    rw [← neg_neg r, ENNReal.rpow_neg (B * w) (-r), ENNReal.rpow_neg A (-r)]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h (neg_nonneg.mpr hr))
  rw [ENNReal.mul_rpow_of_ne_top hB_top.ne hw_top.ne] at hle
  calc w ^ r = (B ^ (-r) * B ^ r) * w ^ r := by
        rw [← ENNReal.rpow_add _ _ hB0 hB_top.ne, neg_add_cancel, ENNReal.rpow_zero, one_mul]
    _ = B ^ (-r) * (B ^ r * w ^ r) := by ring
    _ ≤ B ^ (-r) * A ^ r := mul_le_mul_right hle _

private lemma setLIntegral_pos_of_ae_pos {E : Set ℂ} (hE_meas : MeasurableSet E)
    (hE0 : diskArea E ≠ 0) {g : ℂ → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_pos : ∀ᵐ u ∂diskArea.restrict E, 0 < g u) :
    0 < ∫⁻ u in E, g u ∂diskArea := by
  by_contra! hle
  have h0 := (lintegral_eq_zero_iff hg_meas).mp (nonpos_iff_eq_zero.mp hle)
  have hf : ∀ᵐ _ ∂diskArea.restrict E, False := by
    filter_upwards [hg_pos, h0] with u hu hu0; simp [hu0] at hu
  exact hE0 (by simpa [Measure.restrict_apply' hE_meas] using ae_iff.mp hf)

private lemma dyadicSquare_factorization_avgs {α : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {p : ℝ} (hp : 1 < p) {w w₁ w₂ : ℂ → ℝ≥0∞}
    (hw₁ : IsDyadicBekolleBonamiB1 α Ω w₁) (hw₂ : IsDyadicBekolleBonamiB1 α Ω w₂)
    (hw₁_meas : Measurable w₁) (hw₂_meas : Measurable w₂)
    (hw : w =ᵐ[diskArea.restrict Ω] fun z ↦ w₁ z * w₂ z ^ (1 - p))
    {n k : ℕ} (hk : k < 2 ^ n) (hE0 : diskArea (dyadicSquare α n k ∩ Ω) ≠ 0) :
    let S := dyadicSquare α n k; let E := S ∩ Ω
    ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) ≤
      dyadicBekolleBonamiB1Char α Ω w₂ ^ (p - 1) *
        ((diskArea S)⁻¹ * ∫⁻ z in E, w₂ z ∂diskArea) ^ (1 - p) *
        ((diskArea S)⁻¹ * ∫⁻ z in E, w₁ z ∂diskArea) ∧
      ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
        ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
        dyadicBekolleBonamiB1Char α Ω w₁ * dyadicBekolleBonamiB1Char α Ω w₂ ^ (p - 1) := by
  intro S E
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hE_meas : MeasurableSet E := measurableSet_dyadicSquare.inter hΩ
  set A₁ : ℝ≥0∞ := (diskArea S)⁻¹ * ∫⁻ u in E, w₁ u ∂diskArea
  set A₂ : ℝ≥0∞ := (diskArea S)⁻¹ * ∫⁻ u in E, w₂ u ∂diskArea
  set B₁ := dyadicBekolleBonamiB1Char α Ω w₁; set B₂ := dyadicBekolleBonamiB1Char α Ω w₂
  have hS0 : (diskArea S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (diskArea_dyadicSquare_ne_top α n k)
  have hres : diskArea.restrict E ≤ diskArea.restrict Ω :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hae_E : ∀ᵐ u ∂diskArea.restrict E,
      (0 < w₁ u ∧ w₁ u < ∞) ∧ (0 < w₂ u ∧ w₂ u < ∞) ∧
        A₁ ≤ B₁ * w₁ u ∧ A₂ ≤ B₂ * w₂ u ∧ w u = w₁ u * w₂ u ^ (1 - p) := by
    filter_upwards [ae_mono hres (isDyadicBekolleBonamiB1_iff.mp hw₁).1,
      ae_mono hres (isDyadicBekolleBonamiB1_iff.mp hw₂).1,
      ae_mono hres hw₁.ae_dyadicBekolleBonamiMaximal_le,
      ae_mono hres hw₂.ae_dyadicBekolleBonamiMaximal_le,
      ae_mono hres hw, ae_restrict_mem hE_meas] with u h1 h2 hM1 hM2 huw huE
    exact ⟨h1, h2,
      le_trans (by rw [dyadicBekolleBonamiMaximal_def]
                   exact le_iSup₂_of_le n k (le_iSup₂_of_le hk huE le_rfl)) hM1,
      le_trans (by rw [dyadicBekolleBonamiMaximal_def]
                   exact le_iSup₂_of_le n k (le_iSup₂_of_le hk huE le_rfl)) hM2, huw⟩
  have hA₁_pos : 0 < A₁ := ENNReal.mul_pos hS0
    (setLIntegral_pos_of_ae_pos hE_meas hE0 hw₁_meas (hae_E.mono fun _ h ↦ h.1.1)).ne'
  have hA₂_pos : 0 < A₂ := ENNReal.mul_pos hS0
    (setLIntegral_pos_of_ae_pos hE_meas hE0 hw₂_meas (hae_E.mono fun _ h ↦ h.2.1.1)).ne'
  have : NeBot (ae (diskArea.restrict E)) :=
    ae_neBot.mpr (by simpa [Measure.restrict_apply' hE_meas] using hE0)
  obtain ⟨u₀, hu₀⟩ := hae_E.exists
  have hB₁_lt := hw₁.dyadicBekolleBonamiB1Char_lt_top
  have hB₂_lt := hw₂.dyadicBekolleBonamiB1Char_lt_top
  have hB₁_ne0 : B₁ ≠ 0 := by rintro h0; rw [h0, zero_mul] at hu₀; exact hA₁_pos.not_ge hu₀.2.2.1
  have hB₂_ne0 : B₂ ≠ 0 := by rintro h0; rw [h0, zero_mul] at hu₀; exact hA₂_pos.not_ge hu₀.2.2.2.1
  have hA₁_lt : A₁ < ∞ := hu₀.2.2.1.trans_lt (ENNReal.mul_lt_top hB₁_lt hu₀.1.2)
  have hA₂_lt : A₂ < ∞ := hu₀.2.2.2.1.trans_lt (ENNReal.mul_lt_top hB₂_lt hu₀.2.1.2)
  have hW_avg : (diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea ≤
      B₂ ^ (p - 1) * A₂ ^ (1 - p) * A₁ := by
    have hae_w : ∀ᵐ z ∂diskArea.restrict E, w z ≤ (B₂ ^ (p - 1) * A₂ ^ (1 - p)) * w₁ z := by
      filter_upwards [hae_E] with z hz
      have hpow := (ennreal_rpow_le_mul_of_le_mul hz.2.2.2.1 hB₂_ne0 hB₂_lt hz.2.1.2
        (by linarith : 1 - p ≤ 0)).trans_eq (by rw [neg_sub])
      rw [hz.2.2.2.2, mul_comm (B₂ ^ (p - 1) * A₂ ^ (1 - p))]; exact mul_le_mul_right hpow _
    calc (diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea
        ≤ (diskArea S)⁻¹ * ∫⁻ z in E, (B₂ ^ (p - 1) * A₂ ^ (1 - p)) * w₁ z ∂diskArea :=
          mul_le_mul_right (lintegral_mono_ae hae_w) _
      _ = B₂ ^ (p - 1) * A₂ ^ (1 - p) * A₁ := by rw [lintegral_const_mul _ hw₁_meas]; ring
  refine ⟨hW_avg, ?_⟩
  have hσ_avg : ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) ≤
      B₁ * A₁⁻¹ * A₂ ^ (p - 1) := by
    have hpow_le : (diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea ≤
        B₁ ^ (1 / (p - 1)) * A₁ ^ (-1 / (p - 1)) * A₂ := by
      have hae_σ : ∀ᵐ ζ ∂diskArea.restrict E,
          w ζ ^ (-1 / (p - 1)) ≤ (B₁ ^ (1 / (p - 1)) * A₁ ^ (-1 / (p - 1))) * w₂ ζ := by
        filter_upwards [hae_E] with ζ hζ
        have hσ_eq : w ζ ^ (-1 / (p - 1)) = w₁ ζ ^ (-1 / (p - 1)) * w₂ ζ := by
          rw [hζ.2.2.2.2, ENNReal.mul_rpow_of_ne_zero hζ.1.1.ne'
              (ENNReal.rpow_pos hζ.2.1.1 hζ.2.1.2.ne).ne', ← ENNReal.rpow_mul,
            show (1 - p) * (-1 / (p - 1)) = 1 by field_simp; ring, ENNReal.rpow_one]
        have hpow₁ := (ennreal_rpow_le_mul_of_le_mul hζ.2.2.1 hB₁_ne0 hB₁_lt hζ.1.2
          (r := -1 / (p - 1)) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp1.le)).trans_eq
          (by rw [show -(-1 / (p - 1)) = 1 / (p - 1) by ring])
        rw [hσ_eq]; exact mul_le_mul_left hpow₁ _
      calc (diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea
          ≤ (diskArea S)⁻¹ * ∫⁻ ζ in E,
              (B₁ ^ (1 / (p - 1)) * A₁ ^ (-1 / (p - 1))) * w₂ ζ ∂diskArea :=
            mul_le_mul_right (lintegral_mono_ae hae_σ) _
        _ = B₁ ^ (1 / (p - 1)) * A₁ ^ (-1 / (p - 1)) * A₂ := by
            rw [lintegral_const_mul _ hw₂_meas]; ring
    calc ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
        ≤ (B₁ ^ (1 / (p - 1)) * A₁ ^ (-1 / (p - 1)) * A₂) ^ (p - 1) :=
          ENNReal.rpow_le_rpow hpow_le hp1.le
      _ = B₁ * A₁⁻¹ * A₂ ^ (p - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne',
            show (-1 / (p - 1)) * (p - 1) = -1 by field_simp, ENNReal.rpow_one,
            ENNReal.rpow_neg_one]
  calc ((diskArea S)⁻¹ * ∫⁻ z in E, w z ∂diskArea) *
          ((diskArea S)⁻¹ * ∫⁻ ζ in E, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
      ≤ (B₂ ^ (p - 1) * A₂ ^ (1 - p) * A₁) * (B₁ * A₁⁻¹ * A₂ ^ (p - 1)) :=
        mul_le_mul' hW_avg hσ_avg
    _ = B₁ * B₂ ^ (p - 1) * ((A₁ * A₁⁻¹) * (A₂ ^ (1 - p) * A₂ ^ (p - 1))) := by ring
    _ = B₁ * B₂ ^ (p - 1) := by
        rw [ENNReal.mul_inv_cancel hA₁_pos.ne' hA₁_lt.ne,
          ← ENNReal.rpow_add _ _ hA₂_pos.ne' hA₂_lt.ne,
          show (1 - p) + (p - 1) = 0 by ring, ENNReal.rpow_zero, mul_one, mul_one]

/-- Converse direction of the Coifman–Jones–Rubio de Francia factorization theorem on any
measurable set `Ω ⊆ ℂ`: quantitative $B_p$-characteristic estimate. -/
theorem dyadicBekolleBonamiChar_mul_rpow_one_sub_le {α : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {p : ℝ} (hp : 1 < p) {w w₁ w₂ : ℂ → ℝ≥0∞}
    (hw₁ : IsDyadicBekolleBonamiB1 α Ω w₁) (hw₂ : IsDyadicBekolleBonamiB1 α Ω w₂)
    (hw₁_meas : Measurable w₁) (hw₂_meas : Measurable w₂)
    (hw : w =ᵐ[diskArea.restrict Ω] fun z ↦ w₁ z * w₂ z ^ (1 - p)) :
    dyadicBekolleBonamiChar α Ω p w ≤
      dyadicBekolleBonamiB1Char α Ω w₁ * dyadicBekolleBonamiB1Char α Ω w₂ ^ (p - 1) := by
  rw [dyadicBekolleBonamiChar_def]
  refine iSup₂_le fun n k ↦ iSup_le fun hk ↦ ?_
  rcases eq_or_ne (diskArea (dyadicSquare α n k ∩ Ω)) 0 with hE0 | hE0
  · rw [Measure.restrict_eq_zero.mpr hE0]; simp
  · exact (dyadicSquare_factorization_avgs hΩ hp hw₁ hw₂ hw₁_meas hw₂_meas hw hk hE0).2

/-- Converse direction of the Coifman–Jones–Rubio de Francia factorization theorem on any
measurable set `Ω ⊆ ℂ`: `w₁ * w₂ ^ (1 - p) ∈ IsDyadicBekolleBonamiBp α Ω p`. -/
theorem isDyadicBekolleBonamiBp_of_factorization {α : ℝ} {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    {p : ℝ} (hp : 1 < p) {w w₁ w₂ : ℂ → ℝ≥0∞}
    (hw₁ : IsDyadicBekolleBonamiB1 α Ω w₁) (hw₂ : IsDyadicBekolleBonamiB1 α Ω w₂)
    (hw₁_meas : Measurable w₁) (hw₂_meas : Measurable w₂)
    (hw : w =ᵐ[diskArea.restrict Ω] fun z ↦ w₁ z * w₂ z ^ (1 - p)) :
    IsDyadicBekolleBonamiBp α Ω p w := by
  refine ⟨hp, ?_, ?_, ?_⟩
  · filter_upwards [(isDyadicBekolleBonamiB1_iff.mp hw₁).1,
      (isDyadicBekolleBonamiB1_iff.mp hw₂).1, hw] with z h1 h2 hzw
    rw [hzw]
    exact ⟨ENNReal.mul_pos h1.1.ne' (ENNReal.rpow_pos h2.1 h2.2.ne).ne',
      ENNReal.mul_lt_top h1.2 (ENNReal.rpow_ne_top_of_ne_zero h2.1.ne' h2.2.ne).lt_top⟩
  · rcases eq_or_ne (diskArea (dyadicSquare α 0 0 ∩ Ω)) 0 with hE0 | hE0
    · rw [dyadicSquare_zero_zero, inter_comm,
        ← Measure.restrict_apply' isOpen_ball.measurableSet, diskArea_restrict_ball] at hE0
      rw [Measure.restrict_eq_zero.mpr hE0]; simp
    · have havg := (dyadicSquare_factorization_avgs hΩ hp hw₁ hw₂ hw₁_meas hw₂_meas hw
        (n := 0) (k := 0) (by norm_num) hE0).1
      rw [dyadicSquare_zero_zero, diskArea_ball, inv_one, one_mul, one_mul, one_mul] at havg
      rw [← diskArea_restrict_ball, Measure.restrict_restrict hΩ, inter_comm]
      have hpos₂ := setLIntegral_pos_of_ae_pos (isOpen_ball.measurableSet.inter hΩ)
        (dyadicSquare_zero_zero α ▸ hE0) hw₂_meas
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
          ((isDyadicBekolleBonamiB1_iff.mp hw₂).1.mono fun _ h ↦ h.1))
      exact havg.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hp).le hw₂.dyadicBekolleBonamiB1Char_lt_top.ne)
        (ENNReal.rpow_ne_top_of_ne_zero hpos₂.ne' ((lintegral_mono_set inter_subset_right).trans_lt
          (isDyadicBekolleBonamiB1_iff.mp hw₂).2.1).ne).lt_top)
        ((lintegral_mono_set inter_subset_right).trans_lt (isDyadicBekolleBonamiB1_iff.mp hw₁).2.1))
  · exact (dyadicBekolleBonamiChar_mul_rpow_one_sub_le hΩ hp hw₁ hw₂ hw₁_meas hw₂_meas hw).trans_lt
      (ENNReal.mul_lt_top hw₁.dyadicBekolleBonamiB1Char_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_pos.mpr hp).le
          hw₂.dyadicBekolleBonamiB1Char_lt_top.ne))

/-- Duality for unit-disc dyadic Békollé–Bonami weights: if
`w ∈ IsDyadicBekolleBonamiBp α (ball 0 1) p`, then
`w ^ (-1 / (p - 1)) ∈ IsDyadicBekolleBonamiBp α (ball 0 1) (p / (p - 1))`. -/
theorem IsDyadicBekolleBonamiBp.dual {α : ℝ} {p : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w) (hw_meas : Measurable w) :
    IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) (p / (p - 1)) (fun z ↦ w z ^ (-1 / (p - 1))) := by
  obtain ⟨hp, hw_ae, hw_int, hchar⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨(one_lt_div hp1).mpr (by linarith), hw_ae.mono fun _ h ↦ ⟨ENNReal.rpow_pos h.1 h.2.ne,
      (ENNReal.rpow_ne_top_of_ne_zero h.1.ne' h.2.ne).lt_top⟩, ?_, ?_⟩
  · have h0 : ((diskArea (dyadicSquare α 0 0))⁻¹ * ∫⁻ z in dyadicSquare α 0 0 ∩ ball (0 : ℂ) 1,
        w z ∂diskArea) * ((diskArea (dyadicSquare α 0 0))⁻¹ *
        ∫⁻ ζ in dyadicSquare α 0 0 ∩ ball (0 : ℂ) 1, w ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1) <
        ∞ := (by rw [dyadicBekolleBonamiChar_def]
                 exact le_iSup₂_of_le 0 0
                   (le_iSup_of_le (by norm_num) le_rfl) : _ ≤ _).trans_lt hchar
    rw [dyadicSquare_zero_zero, inter_self, diskArea_ball, inv_one, one_mul, one_mul] at h0
    have hW_pos := setLIntegral_pos_of_ae_pos isOpen_ball.measurableSet
      (by simp [diskArea_ball]) hw_meas (hw_ae.mono fun _ h ↦ h.1)
    by_contra htop; push Not at htop
    rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top hW_pos.ne'] at h0
    exact lt_irrefl _ h0
  · rw [dyadicBekolleBonamiChar_dual α (ball (0 : ℂ) 1) hp w]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hchar.ne

private lemma continuousOn_of_mono_subadd_norm_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {S : Lp ℝ q diskArea → Lp ℝ q diskArea} {B : ℝ} (hB : 0 < B)
    (hmono : ∀ f g, f ≤ g → S f ≤ S g)
    (hadd : ∀ f g, 0 ≤ f → 0 ≤ g → S (f + g) ≤ S f + S g)
    (hnorm : ∀ f, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖) :
    ContinuousOn S {f : Lp ℝ q diskArea | 0 ≤ f} := by
  rw [Metric.continuousOn_iff]; intro f hf0 ε hε
  refine ⟨ε / B, div_pos hε hB, fun g hg0 hdist ↦ ?_⟩
  set d : Lp ℝ q diskArea := |f - g|
  have h1 : S g - S f ≤ S d := sub_le_iff_le_add'.mpr ((hmono g (f + d)
    (sub_le_iff_le_add'.mp ((neg_sub f g) ▸ neg_le_abs _))).trans (hadd f d hf0 (abs_nonneg _)))
  have h2 : -(S g - S f) ≤ S d := by
    rw [neg_sub]; exact sub_le_iff_le_add'.mpr ((hmono f (g + d)
      (sub_le_iff_le_add'.mp (le_abs_self _))).trans (hadd g d hg0 (abs_nonneg _)))
  have hnd : ‖d‖ ≤ ‖g - f‖ := by
    rw [← norm_neg (g - f), neg_sub]; exact HasSolidNorm.solid (le_of_eq (abs_abs _))
  calc dist (S g) (S f) = ‖S g - S f‖ := dist_eq_norm _ _
    _ ≤ ‖S d‖ := HasSolidNorm.solid ((sup_le h1 h2).trans (le_abs_self _))
    _ ≤ B * ‖g - f‖ := (hnorm d (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left hnd hB.le)
    _ < ε := (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hdist) hB).trans_eq
        (mul_div_cancel₀ _ hB.ne')

private lemma dyadicBekolleBonamiMaximal_Lp_add_le {α : ℝ} {b : ℝ} (hb1 : 1 ≤ b)
    {F G : ℂ → ℝ≥0∞} (hF : AEMeasurable F diskArea) (hG : AEMeasurable G diskArea) (z : ℂ) :
    (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (fun u ↦ (F u + G u) ^ b) z) ^ (1 / b) ≤
      (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (fun u ↦ F u ^ b) z) ^ (1 / b) +
        (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (fun u ↦ G u ^ b) z) ^ (1 / b) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  rw [← ENNReal.rpow_le_rpow_iff hb0, ← ENNReal.rpow_mul, one_div_mul_cancel hb0.ne',
    ENNReal.rpow_one, dyadicBekolleBonamiMaximal_def]
  refine iSup₂_le fun n k ↦ iSup₂_le fun hk hz ↦ ?_
  have hS_inv := ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.lintegral_Lp_add_le
    (hF.restrict : AEMeasurable F (diskArea.restrict (dyadicSquare α n k ∩ ball (0 : ℂ) 1)))
    hG.restrict hb1) ((diskArea (dyadicSquare α n k))⁻¹ ^ (1 / b))) hb0.le
  rw [mul_add] at hS_inv
  have hterm : ∀ H : ℂ → ℝ≥0∞, (diskArea (dyadicSquare α n k))⁻¹ ^ (1 / b) *
      (∫⁻ u in dyadicSquare α n k ∩ ball (0 : ℂ) 1, H u ^ b ∂diskArea) ^ (1 / b) ≤
      (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (fun u ↦ H u ^ b) z) ^ (1 / b) := fun H ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow (by rw [dyadicBekolleBonamiMaximal_def]
                                   exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hz le_rfl))
      (by positivity)
  calc (diskArea (dyadicSquare α n k))⁻¹ *
        ∫⁻ u in dyadicSquare α n k ∩ ball (0 : ℂ) 1, (F u + G u) ^ b ∂diskArea
      = ((diskArea (dyadicSquare α n k))⁻¹ ^ (1 / b) *
          (∫⁻ u in dyadicSquare α n k ∩ ball (0 : ℂ) 1,
            (F u + G u) ^ b ∂diskArea) ^ (1 / b)) ^ b := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          one_div_mul_cancel hb0.ne', ENNReal.rpow_one]
    _ ≤ _ := hS_inv.trans (ENNReal.rpow_le_rpow (add_le_add (hterm F) (hterm G)) hb0.le)

private noncomputable def rfT₁ (α p : ℝ) (w : ℂ → ℝ≥0∞) (f : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  w z ^ (-1 / p) * dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
    (fun u ↦ ENNReal.ofReal (f u) * w u ^ (1 / p)) z

private noncomputable def rfT₂ (α p : ℝ) (w : ℂ → ℝ≥0∞) (f : ℂ → ℝ) (z : ℂ) : ℝ≥0∞ :=
  w z ^ ((p - 1) / p) * (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
    (fun u ↦ ENNReal.ofReal (f u) ^ (1 / (p - 1)) * w u ^ (-1 / p)) z) ^ (p - 1)

private noncomputable def rfConst (α p : ℝ) (w : ℂ → ℝ≥0∞) : ℝ≥0∞ :=
  let q := p / (p - 1)
  let σ : ℂ → ℝ≥0∞ := fun z ↦ w z ^ (-1 / (p - 1))
  (ENNReal.ofReal ((4 : ℝ) ^ q * (q ^ 2 / (q - 1))) *
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) q σ ^ (q / (q - 1))) ^ (1 / q) +
    (ENNReal.ofReal ((4 : ℝ) ^ p * (p ^ 2 / (p - 1))) *
      dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ^ (p / (p - 1))) ^ (1 / q)

private lemma rfT_meas {α p : ℝ} {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w) (f : ℂ → ℝ) :
    Measurable (rfT₁ α p w f) ∧ Measurable (rfT₂ α p w f) :=
  ⟨(hw_meas.pow_const _).mul (measurable_dyadicBekolleBonamiMaximal α isOpen_ball.measurableSet _),
   (hw_meas.pow_const _).mul
     ((measurable_dyadicBekolleBonamiMaximal α isOpen_ball.measurableSet _).pow_const _)⟩

private lemma rfT_congr {α p : ℝ} {w : ℂ → ℝ≥0∞} {f g : ℂ → ℝ} (hfg : f =ᵐ[diskArea] g) :
    rfT₁ α p w f = rfT₁ α p w g ∧ rfT₂ α p w f = rfT₂ α p w g := by
  refine ⟨funext fun z ↦ ?_, funext fun z ↦ ?_⟩
  · dsimp [rfT₁]; congr 1; refine dyadicBekolleBonamiMaximal_congr_ae ?_ z
    rw [diskArea_restrict_ball]; exact hfg.mono fun u hu ↦ by simp [hu]
  · dsimp [rfT₂]; congr 2; refine dyadicBekolleBonamiMaximal_congr_ae ?_ z
    rw [diskArea_restrict_ball]; exact hfg.mono fun u hu ↦ by simp [hu]

private lemma rfT_bound {α p : ℝ} (hp : 1 < p) {w : ℂ → ℝ≥0∞}
    (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w) (hw_meas : Measurable w) :
    let q := p / (p - 1)
    rfConst α p w < ∞ ∧
      ∀ f : Lp ℝ (ENNReal.ofReal q) diskArea,
        eLpNorm (fun z ↦ (rfT₁ α p w f z + rfT₂ α p w f z).toReal)
            (ENNReal.ofReal q) diskArea ≤
          rfConst α p w * eLpNorm f (ENNReal.ofReal q) diskArea ∧
        ∀ᵐ z ∂diskArea, rfT₁ α p w f z + rfT₂ α p w f z < ∞ := by
  intro q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < q := (one_lt_div hp1).mpr (by linarith)
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  set σ : ℂ → ℝ≥0∞ := fun z ↦ w z ^ (-1 / (p - 1))
  have hσ : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) q σ := hw.dual hw_meas
  obtain ⟨_, hw_ae, _, hw_char⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  let C₁ : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ q * (q ^ 2 / (q - 1))) *
    dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) q σ ^ (q / (q - 1))
  let C₂ : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ p * (p ^ 2 / (p - 1))) *
    dyadicBekolleBonamiChar α (ball (0 : ℂ) 1) p w ^ (p / (p - 1))
  have hC_top : rfConst α p w < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (isDyadicBekolleBonamiBp_iff.mp hσ).2.2.2.ne)).ne,
     ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hw_char.ne)).ne⟩
  refine ⟨hC_top, fun f ↦ ?_⟩
  have hf_aem := Lp.aestronglyMeasurable f
  set f₀ := hf_aem.mk (⇑f); have hf₀_meas : Measurable f₀ := hf_aem.stronglyMeasurable_mk.measurable
  have hff₀ : ⇑f =ᵐ[diskArea] f₀ := hf_aem.ae_eq_mk
  obtain ⟨hT₁_eq, hT₂_eq⟩ := rfT_congr (α := α) (p := p) (w := w) hff₀
  have hnorm : (∫⁻ z, ENNReal.ofReal (f₀ z) ^ q ∂diskArea) ^ (1 / q) ≤
      eLpNorm f (ENNReal.ofReal q) diskArea := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hf_aem,
      ENNReal.toReal_ofReal (by positivity)]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hff₀.mono fun z hz ↦ ?_)) (by positivity)
    rw [← hz, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_abs_self _)) (by positivity)
  have h1 : (∫⁻ z, rfT₁ α p w f z ^ q ∂diskArea) ^ (1 / q) ≤
      C₁ ^ (1 / q) * eLpNorm f (ENNReal.ofReal q) diskArea := by
    have hM := hσ.lintegral_dyadicBekolleBonamiMaximal_rpow_le (hw_meas.pow_const _)
      (f := fun u ↦ ENNReal.ofReal (f₀ u) * w u ^ (1 / p))
      (hf₀_meas.ennreal_ofReal.mul (hw_meas.pow_const (1 / p)))
    have hL : ∫⁻ z, rfT₁ α p w f₀ z ^ q ∂diskArea = ∫⁻ z in ball (0 : ℂ) 1,
        (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
          (fun u ↦ ENNReal.ofReal (f₀ u) * w u ^ (1 / p)) z) ^ q * σ z ∂diskArea := by
      conv_lhs => rw [← diskArea_restrict_ball]
      refine lintegral_congr_ae (hw_ae.mono fun z _ ↦ ?_); dsimp [rfT₁, σ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (-1 / p) * q = -1 / (p - 1) by dsimp [q]; field_simp, mul_comm]
    have hR : ∫⁻ z in ball (0 : ℂ) 1,
          (ENNReal.ofReal (f₀ z) * w z ^ (1 / p)) ^ q * σ z ∂diskArea =
        ∫⁻ z, ENNReal.ofReal (f₀ z) ^ q ∂diskArea := by
      conv_rhs => rw [← diskArea_restrict_ball]
      refine lintegral_congr_ae (hw_ae.mono fun z hz ↦ ?_); dsimp [σ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne,
        show (1 / p) * q + -1 / (p - 1) = 0 by dsimp [q]; field_simp; ring,
        ENNReal.rpow_zero, mul_one]
    rw [hT₁_eq, hL]
    refine (ENNReal.rpow_le_rpow (hM.trans_eq (by rw [hR])) (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; exact mul_le_mul_right hnorm _
  have h2 : (∫⁻ z, rfT₂ α p w f z ^ q ∂diskArea) ^ (1 / q) ≤
      C₂ ^ (1 / q) * eLpNorm f (ENNReal.ofReal q) diskArea := by
    have hM := hw.lintegral_dyadicBekolleBonamiMaximal_rpow_le hw_meas
      (f := fun u ↦ ENNReal.ofReal (f₀ u) ^ (1 / (p - 1)) * w u ^ (-1 / p))
      ((hf₀_meas.ennreal_ofReal.pow_const _).mul (hw_meas.pow_const (-1 / p)))
    have hL : ∫⁻ z, rfT₂ α p w f₀ z ^ q ∂diskArea = ∫⁻ z in ball (0 : ℂ) 1,
        (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
          (fun u ↦ ENNReal.ofReal (f₀ u) ^ (1 / (p - 1)) * w u ^ (-1 / p)) z) ^ p *
          w z ∂diskArea := by
      conv_lhs => rw [← diskArea_restrict_ball]
      refine lintegral_congr_ae (hw_ae.mono fun z _ ↦ ?_); dsimp [rfT₂]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (p - 1) / p * q = 1 by dsimp [q]; field_simp, ENNReal.rpow_one,
        show (p - 1) * q = p by dsimp [q]; field_simp, mul_comm]
    have hR : ∫⁻ z in ball (0 : ℂ) 1,
          (ENNReal.ofReal (f₀ z) ^ (1 / (p - 1)) * w z ^ (-1 / p)) ^ p * w z ∂diskArea =
        ∫⁻ z, ENNReal.ofReal (f₀ z) ^ q ∂diskArea := by
      conv_rhs => rw [← diskArea_restrict_ball]
      refine lintegral_congr_ae (hw_ae.mono fun z hz ↦ ?_); dsimp only
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / (p - 1)) * p = q by dsimp [q]; ring, mul_assoc]
      nth_rw 2 [← ENNReal.rpow_one (w z)]
      rw [← ENNReal.rpow_add _ _ hz.1.ne' hz.2.ne,
        show (-1 / p) * p + 1 = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]
    rw [hT₂_eq, hL]
    refine (ENNReal.rpow_le_rpow (hM.trans_eq (by rw [hR])) (by positivity)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; exact mul_le_mul_right hnorm _
  have hm := rfT_meas (α := α) (p := p) hw_meas f
  have hT_bd : (∫⁻ z, (rfT₁ α p w f z + rfT₂ α p w f z) ^ q ∂diskArea) ^ (1 / q) ≤
      rfConst α p w * eLpNorm f (ENNReal.ofReal q) diskArea :=
    (ENNReal.lintegral_Lp_add_le hm.1.aemeasurable hm.2.aemeasurable hq.le).trans
      ((add_le_add h1 h2).trans_eq (by dsimp [rfConst, C₁, C₂, σ, q]; ring))
  refine ⟨?_, ?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top
      (f := fun z ↦ (rfT₁ α p w f z + rfT₂ α p w f z).toReal)
      ((hm.1.add hm.2).ennreal_toReal).aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity)]
    exact (ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow (by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le) (by positivity)) (by positivity)).trans hT_bd
  · have hfin : ∫⁻ z, (rfT₁ α p w f z + rfT₂ α p w f z) ^ q ∂diskArea < ∞ := by
      have hbd := hT_bd.trans_lt (ENNReal.mul_lt_top hC_top (Lp.eLpNorm_lt_top f))
      rwa [← ENNReal.rpow_lt_rpow_iff (by positivity : 0 < q), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by positivity : q ≠ 0), ENNReal.rpow_one,
        ENNReal.top_rpow_of_pos (by positivity)] at hbd
    exact (ae_lt_top ((hm.1.add hm.2).pow_const q) hfin.ne).mono fun z hz ↦ by
      by_contra! htop
      rw [Pi.add_apply, top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hz
      exact lt_irrefl _ hz

private lemma rfS_props {α p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) {w : ℂ → ℝ≥0∞}
    (hw_meas : Measurable w) [Fact (1 ≤ ENNReal.ofReal (p / (p - 1)))]
    (hC_top : rfConst α p w < ∞)
    (hmemLp : ∀ f : Lp ℝ (ENNReal.ofReal (p / (p - 1))) diskArea,
      MemLp (fun z ↦ (rfT₁ α p w f z + rfT₂ α p w f z).toReal)
        (ENNReal.ofReal (p / (p - 1))) diskArea)
    (heLp_le : ∀ f : Lp ℝ (ENNReal.ofReal (p / (p - 1))) diskArea,
      eLpNorm (fun z ↦ (rfT₁ α p w f z + rfT₂ α p w f z).toReal)
          (ENNReal.ofReal (p / (p - 1))) diskArea ≤
        rfConst α p w * eLpNorm f (ENNReal.ofReal (p / (p - 1))) diskArea)
    (hT_fin : ∀ f : Lp ℝ (ENNReal.ofReal (p / (p - 1))) diskArea,
      ∀ᵐ z ∂diskArea, rfT₁ α p w f z + rfT₂ α p w f z < ∞) :
    let q := p / (p - 1)
    let B : ℝ := (rfConst α p w).toReal + 1
    let S : Lp ℝ (ENNReal.ofReal q) diskArea → Lp ℝ (ENNReal.ofReal q) diskArea :=
      fun f ↦ (hmemLp f).toLp _
    0 < B ∧ (∀ f, 0 ≤ f → 0 ≤ S f) ∧ (∀ f g, 0 ≤ f → 0 ≤ g → S (f + g) ≤ S f + S g) ∧
      (∀ (c : ℝ) f, 0 ≤ c → 0 ≤ f → S (c • f) = c • S f) ∧ (∀ f, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖) ∧
      ContinuousOn S {f | 0 ≤ f} := by
  intro q B S
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hb1 : 1 ≤ 1 / (p - 1) := (one_le_div hp1).mpr (by linarith)
  have hb0 : 0 < 1 / (p - 1) := zero_lt_one.trans_le hb1
  have hB : 0 < B := by positivity
  have hS_norm : ∀ f, 0 ≤ f → ‖S f‖ ≤ B * ‖f‖ := fun f _ ↦ by
    rw [Lp.norm_toLp, Lp.norm_def]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top hC_top (Lp.eLpNorm_lt_top f)).ne (heLp_le f)
    rw [ENNReal.toReal_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) ENNReal.toReal_nonneg)
  have hS_mono : ∀ f g, f ≤ g → S f ≤ S g := fun f g hfg ↦ by
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [(hmemLp f).coeFn_toLp, (hmemLp g).coeFn_toLp, hT_fin g] with z hfz hgz hfin
    rw [hfz, hgz]; refine ENNReal.toReal_mono hfin.ne (add_le_add ?_ ?_)
    · dsimp [rfT₁]; gcongr; refine dyadicBekolleBonamiMaximal_mono_ae ?_ z
      rw [diskArea_restrict_ball]
      exact hfg.mono fun _ hu ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal hu) _
    · dsimp [rfT₂]; gcongr; refine dyadicBekolleBonamiMaximal_mono_ae ?_ z
      rw [diskArea_restrict_ball]
      exact hfg.mono fun _ hu ↦
        mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hu) hb0.le) _
  have hS_add : ∀ f g, 0 ≤ f → 0 ≤ g → S (f + g) ≤ S f + S g := fun f g hf0 hg0 ↦ by
    have hf_ae := (Lp.coeFn_nonneg f).mpr hf0; have hg_ae := (Lp.coeFn_nonneg g).mpr hg0
    have hfg_ae := Lp.coeFn_add f g
    have hT₁_add : ∀ z, rfT₁ α p w (⇑(f + g)) z ≤ rfT₁ α p w f z + rfT₁ α p w g z := fun z ↦ by
      dsimp [rfT₁]; rw [← mul_add]; refine mul_le_mul_right ?_ _
      refine (dyadicBekolleBonamiMaximal_congr_ae (g := fun u ↦
        ENNReal.ofReal (f u) * w u ^ (1 / p) + ENNReal.ofReal (g u) * w u ^ (1 / p))
        ?_ z).trans_le ?_
      · rw [diskArea_restrict_ball]; filter_upwards [hf_ae, hg_ae, hfg_ae] with u hfu hgu hu
        erw [hu]; simp only [Pi.add_apply, ENNReal.ofReal_add hfu hgu, add_mul]
      · exact dyadicBekolleBonamiMaximal_add_le
          (((Lp.aestronglyMeasurable f).aemeasurable.ennreal_ofReal).mul
            (hw_meas.pow_const _).aemeasurable).restrict z
    have hT₂_add : ∀ z, rfT₂ α p w (⇑(f + g)) z ≤ rfT₂ α p w f z + rfT₂ α p w g z := fun z ↦ by
      dsimp [rfT₂]; rw [← mul_add]; refine mul_le_mul_right ?_ _
      have hpow_eq : ∀ (h : ℂ → ℝ) u, (ENNReal.ofReal (h u) * w u ^ (-1 / q)) ^ (1 / (p - 1)) =
          ENNReal.ofReal (h u) ^ (1 / (p - 1)) * w u ^ (-1 / p) := fun h u ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ← ENNReal.rpow_mul,
          show (-1 / q) * (1 / (p - 1)) = -1 / p by dsimp [q]; field_simp]
      refine (congrArg (· ^ (p - 1)) (dyadicBekolleBonamiMaximal_congr_ae (g := fun u ↦
        (ENNReal.ofReal (f u) * w u ^ (-1 / q) + ENNReal.ofReal (g u) * w u ^ (-1 / q)) ^
          (1 / (p - 1))) ?_ z)).trans_le ?_
      · rw [diskArea_restrict_ball]; filter_upwards [hf_ae, hg_ae, hfg_ae] with u hfu hgu hu
        erw [hu]; rw [Pi.add_apply, ENNReal.ofReal_add hfu hgu, ← add_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ← ENNReal.rpow_mul,
          show (-1 / q) * (1 / (p - 1)) = -1 / p by dsimp [q]; field_simp]
      · simpa only [hpow_eq, show (1 : ℝ) / (1 / (p - 1)) = p - 1 by field_simp] using
          dyadicBekolleBonamiMaximal_Lp_add_le hb1
            (F := fun u ↦ ENNReal.ofReal (f u) * w u ^ (-1 / q))
            (G := fun u ↦ ENNReal.ofReal (g u) * w u ^ (-1 / q))
            (((Lp.aestronglyMeasurable f).aemeasurable.ennreal_ofReal).mul
              (hw_meas.pow_const (-1 / q)).aemeasurable)
            (((Lp.aestronglyMeasurable g).aemeasurable.ennreal_ofReal).mul
              (hw_meas.pow_const (-1 / q)).aemeasurable) z
    rw [← Lp.coeFn_le]
    filter_upwards [(hmemLp (f + g)).coeFn_toLp, (hmemLp f).coeFn_toLp, (hmemLp g).coeFn_toLp,
      Lp.coeFn_add (S f) (S g), hT_fin f, hT_fin g] with z hfg hfz hgz hadd hfinf hfing
    rw [hfg, hadd, Pi.add_apply, hfz, hgz, ← ENNReal.toReal_add hfinf.ne hfing.ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfinf, hfing⟩).ne
      ((add_le_add (hT₁_add z) (hT₂_add z)).trans_eq (add_add_add_comm _ _ _ _))
  have hS_smul : ∀ (c : ℝ) f, 0 ≤ c → 0 ≤ f → S (c • f) = c • S f := fun c f hc _ ↦ by
    have hcf_ae := Lp.coeFn_smul c f
    have hT₁_smul : ∀ z, rfT₁ α p w (⇑(c • f)) z = ENNReal.ofReal c * rfT₁ α p w f z := fun z ↦ by
      dsimp [rfT₁]
      refine (congrArg (w z ^ (-1 / p) * ·) (dyadicBekolleBonamiMaximal_congr_ae
        (g := fun u ↦ ENNReal.ofReal c * (ENNReal.ofReal (f u) * w u ^ (1 / p))) ?_ z)).trans ?_
      · rw [diskArea_restrict_ball]; filter_upwards [hcf_ae] with u hu
        erw [hu]; simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc, mul_assoc]
      · rw [dyadicBekolleBonamiMaximal_const_mul ENNReal.ofReal_ne_top]; ring
    have hT₂_smul : ∀ z, rfT₂ α p w (⇑(c • f)) z = ENNReal.ofReal c * rfT₂ α p w f z := fun z ↦ by
      dsimp [rfT₂]
      refine (congrArg (fun x ↦ w z ^ ((p - 1) / p) * x ^ (p - 1))
        (dyadicBekolleBonamiMaximal_congr_ae (g := fun u ↦ ENNReal.ofReal c ^ (1 / (p - 1)) *
          (ENNReal.ofReal (f u) ^ (1 / (p - 1)) * w u ^ (-1 / p))) ?_ z)).trans ?_
      · rw [diskArea_restrict_ball]; filter_upwards [hcf_ae] with u hu
        erw [hu]; simp only [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc,
          ENNReal.mul_rpow_of_nonneg _ _ hb0.le, mul_assoc]
      · rw [dyadicBekolleBonamiMaximal_const_mul
            (ENNReal.rpow_lt_top_of_nonneg hb0.le ENNReal.ofReal_ne_top).ne,
          ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp1.ne',
          ENNReal.rpow_one]; ring
    refine Lp.ext ?_
    filter_upwards [(hmemLp (c • f)).coeFn_toLp, (hmemLp f).coeFn_toLp,
      Lp.coeFn_smul c (S f)] with z hcfz hfz hsmul
    rw [hcfz, hsmul, Pi.smul_apply, smul_eq_mul, hfz, hT₁_smul z, hT₂_smul z, ← mul_add,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  exact ⟨hB, fun f _ ↦ (Lp.coeFn_nonneg (S f)).mp ((hmemLp f).coeFn_toLp.mono
    fun _ hz ↦ hz ▸ ENNReal.toReal_nonneg), hS_add, hS_smul, hS_norm,
    continuousOn_of_mono_subadd_norm_le hB hS_mono hS_add hS_norm⟩

private lemma exists_dyadicBekolleBonamiB1_factorization_Ioc {α : ℝ} {p : ℝ} (hp : 1 < p)
    (hp2 : p ≤ 2) {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hw_meas : Measurable w) :
    ∃ w₁ w₂ : ℂ → ℝ≥0∞, Measurable w₁ ∧ Measurable w₂ ∧
      IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₁ ∧
      IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₂ ∧
      w =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)] fun z ↦ w₁ z * w₂ z ^ (1 - p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1); set b : ℝ := 1 / (p - 1)
  have hq : 1 < q := (one_lt_div hp1).mpr (by linarith); have hb0 : 0 < b := by positivity
  have hq_fact : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨_, hw_ae, hw_int, _⟩ := isDyadicBekolleBonamiBp_iff.mp hw
  have hσ_int := (isDyadicBekolleBonamiBp_iff.mp (hw.dual hw_meas)).2.2.1
  have hw_ae' : ∀ᵐ z ∂diskArea, 0 < w z ∧ w z < ∞ := by rwa [diskArea_restrict_ball] at hw_ae
  obtain ⟨hC_top, hbd⟩ := rfT_bound (α := α) hp hw hw_meas
  have hmemLp : ∀ f : Lp ℝ (ENNReal.ofReal q) diskArea,
      MemLp (fun z ↦ (rfT₁ α p w f z + rfT₂ α p w f z).toReal) (ENNReal.ofReal q) diskArea :=
    fun f ↦ (hbd f).1.trans_lt (ENNReal.mul_lt_top hC_top (Lp.eLpNorm_lt_top f))
  set B : ℝ := (rfConst α p w).toReal + 1
  let S : Lp ℝ (ENNReal.ofReal q) diskArea → Lp ℝ (ENNReal.ofReal q) diskArea :=
    fun f ↦ (hmemLp f).toLp _
  obtain ⟨hB, hS_nonneg, hS_add, hS_smul, hS_norm, hS_cont⟩ :=
    rfS_props hp hp2 hw_meas hC_top hmemLp (fun f ↦ (hbd f).1) (fun f ↦ (hbd f).2)
  have hfin_disk : IsFiniteMeasure diskArea :=
    ⟨by rw [← diskArea_restrict_ball, Measure.restrict_apply' isOpen_ball.measurableSet,
      Set.univ_inter, diskArea_ball]; exact ENNReal.one_lt_top⟩
  let h : Lp ℝ (ENNReal.ofReal q) diskArea := (memLp_const (1 : ℝ)).toLp _
  have hh_ae : ⇑h =ᵐ[diskArea] fun _ ↦ (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  have hh0 : 0 ≤ h := (Lp.coeFn_nonneg h).mp (hh_ae.mono fun _ hz ↦ hz ▸ zero_le_one)
  let R := rubioDeFrancia S B h
  have hR_ae_ge1 : ∀ᵐ z ∂diskArea, 1 ≤ R z := by
    filter_upwards [(Lp.coeFn_le h R).mpr (le_rubioDeFrancia hB hS_nonneg hS_norm hh0),
      hh_ae] with z hz h1; linarith
  have hR_aem := Lp.aestronglyMeasurable R
  let R₀ : ℂ → ℝ := fun z ↦ max (hR_aem.mk (⇑R) z) 1
  have hR_eq_R₀ : ⇑R =ᵐ[diskArea] R₀ := by
    filter_upwards [hR_aem.ae_eq_mk, hR_ae_ge1] with z hmk hz1
    dsimp [R₀]; rw [← hmk, max_eq_left hz1]
  let r : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (R₀ z)
  have hr_meas : Measurable r :=
    (hR_aem.stronglyMeasurable_mk.measurable.max measurable_const).ennreal_ofReal
  have hr_ge1 : ∀ z, 1 ≤ r z := fun z ↦ ENNReal.one_le_ofReal.mpr (le_max_right _ _)
  have hT_le_R : ∀ᵐ z ∂diskArea, rfT₁ α p w R₀ z + rfT₂ α p w R₀ z ≤
      ENNReal.ofReal (2 * B) * r z := by
    obtain ⟨hT₁_eq, hT₂_eq⟩ := rfT_congr (α := α) (p := p) (w := w) hR_eq_R₀
    have hfin₀ : ∀ᵐ z ∂diskArea, rfT₁ α p w R₀ z + rfT₂ α p w R₀ z < ∞ :=
      (hbd R).2.mono fun z hz ↦ by rwa [← hT₁_eq, ← hT₂_eq]
    filter_upwards [(Lp.coeFn_le (S R) ((2 * B) • R)).mpr
        (map_rubioDeFrancia_le hB hS_nonneg hS_add hS_smul hS_norm hS_cont hh0),
      (hmemLp R).coeFn_toLp, Lp.coeFn_smul (2 * B) R, hR_eq_R₀, hfin₀] with
        z hle hSR hsmul hzR hfinz
    rw [hSR, hT₁_eq, hT₂_eq, hsmul, Pi.smul_apply, smul_eq_mul, hzR] at hle
    have hle' := ENNReal.ofReal_le_ofReal hle
    rwa [ENNReal.ofReal_toReal hfinz.ne, ENNReal.ofReal_mul (by positivity)] at hle'
  have hr_Lp : ∫⁻ z, r z ^ q ∂diskArea < ∞ := by
    have heq : (fun z ↦ r z ^ q) =ᵐ[diskArea] fun z ↦ ‖R z‖ₑ ^ q := by
      filter_upwards [hR_eq_R₀, hR_ae_ge1] with z hzR hz1
      dsimp [r]; rw [← hzR, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (zero_le_one.trans hz1)]
    rw [lintegral_congr_ae heq]
    have hlt := Lp.eLpNorm_lt_top R
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top hR_aem, ENNReal.toReal_ofReal (by positivity)] at hlt
    rwa [← ENNReal.rpow_lt_rpow_iff (by positivity : 0 < q), ← ENNReal.rpow_mul,
      one_div_mul_cancel (by positivity : q ≠ 0), ENNReal.rpow_one,
      ENNReal.top_rpow_of_pos (by positivity)] at hlt
  have hpq_conj : q.HolderConjugate p :=
    Real.holderConjugate_iff.mpr ⟨hq, by dsimp [q]; field_simp; ring⟩
  let w₁ : ℂ → ℝ≥0∞ := fun z ↦ r z * w z ^ (1 / p)
  let w₂ : ℂ → ℝ≥0∞ := fun z ↦ r z ^ b * w z ^ (-1 / p)
  have hw₁_B1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₁ := by
    refine ⟨?_, ?_, (ENNReal.ofReal (2 * B)).toNNReal, ?_⟩
    · rw [diskArea_restrict_ball]
      exact hw_ae'.mono fun z hz ↦ ⟨ENNReal.mul_pos (zero_lt_one.trans_le (hr_ge1 z)).ne'
          (ENNReal.rpow_pos hz.1 hz.2.ne).ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hz.2.ne)⟩
    · rw [diskArea_restrict_ball]
      have hwp : ∫⁻ z, (w z ^ (1 / p)) ^ p ∂diskArea < ∞ := by
        have heq : (fun z ↦ (w z ^ (1 / p)) ^ p) = w := by
          ext z; rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        rw [heq, ← diskArea_restrict_ball]; exact hw_int
      exact (ENNReal.lintegral_mul_le_Lp_mul_Lq diskArea hpq_conj hr_meas.aemeasurable
        (hw_meas.pow_const _).aemeasurable).trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hr_Lp.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hwp.ne))
    · rw [diskArea_restrict_ball]
      filter_upwards [hw_ae', hT_le_R] with z hzw hle
      have hmul := mul_le_mul_left (le_self_add.trans hle) (w z ^ (1 / p))
      dsimp [rfT₁, w₁] at hmul ⊢
      rw [mul_right_comm, ← ENNReal.rpow_add _ _ hzw.1.ne' hzw.2.ne,
        show -1 / p + 1 / p = 0 by ring, ENNReal.rpow_zero, one_mul] at hmul
      rw [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]; exact hmul.trans_eq (mul_assoc _ _ _)
  have hw₂_B1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₂ := by
    refine ⟨?_, ?_, ((ENNReal.ofReal (2 * B)) ^ b).toNNReal, ?_⟩
    · rw [diskArea_restrict_ball]
      exact hw_ae'.mono fun z hz ↦ ⟨ENNReal.mul_pos (ENNReal.rpow_pos
          (zero_lt_one.trans_le (hr_ge1 z)) ENNReal.ofReal_lt_top.ne).ne'
          (ENNReal.rpow_pos hz.1 hz.2.ne).ne', ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg hb0.le ENNReal.ofReal_lt_top.ne)
          (ENNReal.rpow_ne_top_of_ne_zero hz.1.ne' hz.2.ne).lt_top⟩
    · rw [diskArea_restrict_ball]
      have hrp : ∫⁻ z, (r z ^ b) ^ p ∂diskArea < ∞ := by
        simpa only [← ENNReal.rpow_mul, show b * p = q by dsimp [b, q]; field_simp] using hr_Lp
      have hwq : ∫⁻ z, (w z ^ (-1 / p)) ^ q ∂diskArea < ∞ := by
        have heq : (fun z ↦ (w z ^ (-1 / p)) ^ q) = fun z ↦ w z ^ (-1 / (p - 1)) := by
          ext z; rw [← ENNReal.rpow_mul, show (-1 / p) * q = -1 / (p - 1) by dsimp [q]; field_simp]
        rw [heq, ← diskArea_restrict_ball]; exact hσ_int
      exact (ENNReal.lintegral_mul_le_Lp_mul_Lq diskArea hpq_conj.symm
        (hr_meas.pow_const _).aemeasurable (hw_meas.pow_const _).aemeasurable).trans_lt
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hrp.ne)
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hwq.ne))
    · rw [diskArea_restrict_ball]
      filter_upwards [hw_ae', hT_le_R] with z hzw hle
      have hmul := mul_le_mul_left (le_add_self.trans hle) (w z ^ (-1 / q))
      dsimp [rfT₂, w₂] at hmul ⊢
      rw [mul_right_comm, ← ENNReal.rpow_add _ _ hzw.1.ne' hzw.2.ne,
        show (p - 1) / p + -1 / q = 0 by dsimp [q]; field_simp; ring,
        ENNReal.rpow_zero, one_mul] at hmul
      have hrpow := ENNReal.rpow_le_rpow hmul hb0.le
      rw [← ENNReal.rpow_mul, show (p - 1) * b = 1 by dsimp [b]; field_simp, ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ hb0.le, ENNReal.mul_rpow_of_nonneg _ _ hb0.le,
        ← ENNReal.rpow_mul, show (-1 / q) * b = -1 / p by dsimp [b, q]; field_simp] at hrpow
      rw [ENNReal.coe_toNNReal (ENNReal.rpow_lt_top_of_nonneg hb0.le ENNReal.ofReal_ne_top).ne]
      exact hrpow.trans_eq (mul_assoc _ _ _)
  refine ⟨w₁, w₂, hr_meas.mul (hw_meas.pow_const _),
    (hr_meas.pow_const _).mul (hw_meas.pow_const _), hw₁_B1, hw₂_B1, ?_⟩
  rw [diskArea_restrict_ball]; filter_upwards [hw_ae'] with z hzw; dsimp [w₁, w₂]
  rw [ENNReal.mul_rpow_of_ne_zero (ENNReal.rpow_pos (zero_lt_one.trans_le (hr_ge1 z))
      ENNReal.ofReal_lt_top.ne).ne' (ENNReal.rpow_pos hzw.1 hzw.2.ne).ne', ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show b * (1 - p) = -1 by dsimp [b]; field_simp; ring,
    show (-1 / p) * (1 - p) = 1 - 1 / p by field_simp; ring, mul_mul_mul_comm]
  nth_rw 1 [← ENNReal.rpow_one (r z)]
  rw [← ENNReal.rpow_add _ _ (zero_lt_one.trans_le (hr_ge1 z)).ne' ENNReal.ofReal_lt_top.ne,
    add_neg_cancel, ENNReal.rpow_zero, one_mul, ← ENNReal.rpow_add _ _ hzw.1.ne' hzw.2.ne,
    add_sub_cancel, ENNReal.rpow_one]

/-- Forward direction of the Coifman–Jones–Rubio de Francia factorization theorem on the unit disc
(`\label{thm:rubio-de-francia-bekolle-bonami}`(ii)): every measurable weight
`w ∈ IsDyadicBekolleBonamiBp α (ball 0 1) p` (`1 < p`) factors as `w = w₁ * w₂ ^ (1 - p)` a.e.
with measurable `w₁, w₂ ∈ IsDyadicBekolleBonamiB1 α (ball 0 1)`. -/
theorem exists_dyadicBekolleBonamiB1_factorization_ball {α : ℝ} {p : ℝ}
    {w : ℂ → ℝ≥0∞} (hw : IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w)
    (hw_meas : Measurable w) :
    ∃ w₁ w₂ : ℂ → ℝ≥0∞, Measurable w₁ ∧ Measurable w₂ ∧
      IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₁ ∧
      IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₂ ∧
      w =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)] fun z ↦ w₁ z * w₂ z ^ (1 - p) := by
  have hp := (isDyadicBekolleBonamiBp_iff.mp hw).1
  by_cases hp2 : p ≤ 2
  · exact exists_dyadicBekolleBonamiB1_factorization_Ioc hp hp2 hw hw_meas
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    set q : ℝ := p / (p - 1)
    obtain ⟨u₁, u₂, hu₁_meas, hu₂_meas, hu₁, hu₂, hfac⟩ :=
      exists_dyadicBekolleBonamiB1_factorization_Ioc
        ((one_lt_div hp1).mpr (by linarith)) ((div_le_iff₀ hp1).mpr (by linarith))
        (hw.dual hw_meas) (hw_meas.pow_const _)
    refine ⟨u₂, u₁, hu₂_meas, hu₁_meas, hu₂, hu₁, ?_⟩
    filter_upwards [(isDyadicBekolleBonamiBp_iff.mp hw).2.1,
      (isDyadicBekolleBonamiB1_iff.mp hu₁).1, (isDyadicBekolleBonamiB1_iff.mp hu₂).1,
      hfac] with z hzw h1 h2 hσz
    have h2' : u₂ z ^ (1 - q) ≠ 0 := (ENNReal.rpow_pos h2.1 h2.2.ne).ne'
    calc w z = (w z ^ (-1 / (p - 1))) ^ (-(p - 1)) := by
          rw [← ENNReal.rpow_mul, show (-1 / (p - 1)) * -(p - 1) = 1 by field_simp,
            ENNReal.rpow_one]
      _ = (u₁ z * u₂ z ^ (1 - q)) ^ (-(p - 1)) := by rw [hσz]
      _ = u₁ z ^ (-(p - 1)) * (u₂ z ^ (1 - q)) ^ (-(p - 1)) := by
          rw [ENNReal.mul_rpow_of_ne_zero h1.1.ne' h2']
      _ = u₂ z * u₁ z ^ (1 - p) := by
          rw [← ENNReal.rpow_mul, show (1 - q) * -(p - 1) = 1 by dsimp [q]; field_simp; ring,
            ENNReal.rpow_one, show -(p - 1) = 1 - p by ring, mul_comm]

/-- **Coifman–Jones–Rubio de Francia factorization theorem** on the unit disc
(`\label{thm:rubio-de-francia-bekolle-bonami}`(ii)): for `1 < p` and measurable `w`,
`w ∈ IsDyadicBekolleBonamiBp α (ball 0 1) p` if and only if there exist measurable
`w₁, w₂ ∈ IsDyadicBekolleBonamiB1 α (ball 0 1)` such that `w = w₁ * w₂ ^ (1 - p)` almost
everywhere on `ball 0 1`. -/
theorem isDyadicBekolleBonamiBp_ball_iff_factorization {α : ℝ} {p : ℝ} (hp : 1 < p)
    {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w) :
    IsDyadicBekolleBonamiBp α (ball (0 : ℂ) 1) p w ↔
      ∃ w₁ w₂ : ℂ → ℝ≥0∞, Measurable w₁ ∧ Measurable w₂ ∧
        IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₁ ∧
        IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) w₂ ∧
        w =ᵐ[diskArea.restrict (ball (0 : ℂ) 1)] fun z ↦ w₁ z * w₂ z ^ (1 - p) :=
  ⟨fun hw ↦ exists_dyadicBekolleBonamiB1_factorization_ball hw hw_meas,
    fun ⟨_, _, hw₁_meas, hw₂_meas, hw₁, hw₂, hfac⟩ ↦
      isDyadicBekolleBonamiBp_of_factorization isOpen_ball.measurableSet hp hw₁ hw₂ hw₁_meas
        hw₂_meas hfac⟩

end Complex
