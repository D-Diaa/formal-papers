module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FullShiftLivsic

import Mathlib.Topology.Order.Compact

/-!
# Periodic Birkhoff-Ratio Dichotomy on One-Sided Full Shifts

Closed-interval periodic Birkhoff-ratio characterization and constant-ratio / cohomology collapse
dichotomy for strictly negative Hölder potentials on finite-alphabet one-sided full shifts
`OneSidedMarkovSpace (FullRel ι)`, accompanied by explicit binary full-shift positive, negative,
and perturbed witnesses.

## Main declarations
- Birkhoff ratios & periodic-ratio dichotomy: `Dynamics.birkhoffRatioLower`,
  `Dynamics.birkhoffRatioUpper`, `Dynamics.periodicBirkhoffRatios`,
  `Dynamics.birkhoffRatioLower_le_birkhoffRatioUpper`,
  `Dynamics.Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios`,
  `Dynamics.exists_isFullShiftCohomologous_smul_of_finite_periodicBirkhoffRatios`,
  `Dynamics.birkhoffRatioLower_eq_birkhoffRatioUpper_iff`.
- Binary full-shift witnesses: `Dynamics.finTwoSwitchCoboundary`,
  `Dynamics.isFullShiftCoboundary_finTwoSwitchCoboundary`,
  `Dynamics.sftTopologicalPressure_finTwoSwitchCoboundary_eq_log_two`,
  `Dynamics.finTwoNegBasePotential`, `Dynamics.finTwoZeroOnePotential`,
  `Dynamics.Icc_birkhoffRatio_finTwo_witness`,
  `Dynamics.not_exists_isFullShiftCohomologous_smul_finTwo_witness`,
  `Dynamics.finTwoPerturbedPotential`,
  `Dynamics.isFullShiftCohomologous_finTwo_perturbed_witness`,
  `Dynamics.birkhoffRatio_finTwo_perturbed_witness`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace Dynamics

private lemma birkhoffSum_smul_apply {α : Type*} (f : α → α) (c : ℝ) (ψ : α → ℝ) (n : ℕ)
    (x : α) : birkhoffSum f (c • ψ) n x = c * birkhoffSum f ψ n x := by
  simp [birkhoffSum, Finset.mul_sum]

/-! ### 1. Birkhoff Ratios and the Periodic-Ratio Dichotomy -/

section BirkhoffRatioDichotomy

variable {ι : Type*}

/-- Lower Birkhoff ratio `α₋(φ, ψ) = inf_{ω} liminf_{n → ∞} S_n(ψ)(ω) / S_n(φ)(ω)`. -/
noncomputable def birkhoffRatioLower (φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ) : ℝ :=
  sInf (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
    Filter.liminf (fun n : ℕ ↦
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop)

lemma birkhoffRatioLower_def (φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    birkhoffRatioLower φ ψ = sInf (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
      Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop) := rfl

/-- Upper Birkhoff ratio `α₊(φ, ψ) = sup_{ω} limsup_{n → ∞} S_n(ψ)(ω) / S_n(φ)(ω)`. -/
noncomputable def birkhoffRatioUpper (φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ) : ℝ :=
  sSup (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
    Filter.limsup (fun n : ℕ ↦
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop)

lemma birkhoffRatioUpper_def (φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    birkhoffRatioUpper φ ψ = sSup (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
      Filter.limsup (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop) := rfl

/-- Set of periodic-orbit Birkhoff ratios `S_l(ψ)(w^∞) / S_l(φ)(w^∞)` over words of length
`l ≥ max l₀ 1`. -/
def periodicBirkhoffRatios (φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ) (l₀ : ℕ) : Set ℝ :=
  {r : ℝ | ∃ (l : ℕ) (hl : 0 < l), l₀ ≤ l ∧ ∃ w : Fin l → ι,
    r = birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l (periodicSeq hl w) /
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l (periodicSeq hl w)}

lemma periodicBirkhoffRatios_def (φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ) (l₀ : ℕ) :
    periodicBirkhoffRatios φ ψ l₀ =
      {r : ℝ | ∃ (l : ℕ) (hl : 0 < l), l₀ ≤ l ∧ ∃ w : Fin l → ι,
        r = birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l (periodicSeq hl w) /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l (periodicSeq hl w)} := rfl

@[simp, grind =] lemma mem_periodicBirkhoffRatios_iff
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} {l₀ : ℕ} {r : ℝ} :
    r ∈ periodicBirkhoffRatios φ ψ l₀ ↔
      ∃ (l : ℕ) (hl : 0 < l), l₀ ≤ l ∧ ∃ w : Fin l → ι,
        r = birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l (periodicSeq hl w) /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l (periodicSeq hl w) := Iff.rfl

private lemma exists_neg_upper_of_isOneSidedHolder_neg [Finite ι] {ρ : ℝ}
    {φ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ) (hρ1 : ρ < 1)
    (hφ_neg : ∀ x, φ x < 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, φ x ≤ -δ := by
  obtain ⟨δ, hδ, hlo⟩ := exists_pos_le_of_isOneSidedHolder (h := -φ)
    (by simpa [neg_one_smul] using hφ.smul (-1)) hρ1 (fun x ↦ neg_pos.mpr (hφ_neg x))
  exact ⟨δ, hδ, fun x ↦ by have := hlo x; dsimp only [Pi.neg_apply] at this; linarith⟩

private lemma birkhoffSum_neg_of_neg {f : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hf_neg : ∀ x, f x < 0) {l : ℕ} (hl : 0 < l) (ω : OneSidedMarkovSpace (FullRel ι)) :
    birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l ω < 0 := by
  rw [birkhoffSum]
  exact Finset.sum_neg (fun k _ ↦ hf_neg _) ⟨0, Finset.mem_range.mpr hl⟩

private lemma ratio_abs_le_of_neg_upper {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {Mψ δ : ℝ} (hδ : 0 < δ) (hMψ : ∀ x, |ψ x| ≤ Mψ) (hφ_le : ∀ x, φ x ≤ -δ)
    {n : ℕ} (hn : 1 ≤ n) (ω : OneSidedMarkovSpace (FullRel ι)) :
    |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω| ≤ Mψ / δ ∧
      (n : ℝ) * δ ≤ -birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω := by
  set σ := oneSidedMarkovShift (FullRel ι)
  have hSφ_le : birkhoffSum σ φ n ω ≤ -(n : ℝ) * δ := by
    rw [birkhoffSum]
    exact (Finset.sum_le_sum fun k _ ↦ hφ_le (σ^[k] ω)).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hSφ_neg : birkhoffSum σ φ n ω < 0 := by linarith [mul_pos hn_pos hδ]
  have hSψ_le : |birkhoffSum σ ψ n ω| ≤ (n : ℝ) * Mψ := by
    rw [birkhoffSum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hMψ (σ^[k] ω)).trans_eq (by simp))
  have habs_den : (n : ℝ) * δ ≤ |birkhoffSum σ φ n ω| := by rw [abs_of_neg hSφ_neg]; linarith
  have hMψ_nn : 0 ≤ Mψ := (abs_nonneg (ψ ω)).trans (hMψ ω)
  have hratio : |birkhoffSum σ ψ n ω / birkhoffSum σ φ n ω| ≤ Mψ / δ := by
    rw [abs_div]
    calc |birkhoffSum σ ψ n ω| / |birkhoffSum σ φ n ω|
        ≤ ((n : ℝ) * Mψ) / ((n : ℝ) * δ) :=
          div_le_div₀ (by positivity) hSψ_le (mul_pos hn_pos hδ) habs_den
      _ = Mψ / δ := mul_div_mul_left _ _ hn_pos.ne'
  exact ⟨hratio, by linarith⟩

private lemma birkhoffRatio_isBoundedUnder {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {Mψ δ : ℝ} (hδ : 0 < δ) (hMψ : ∀ x, |ψ x| ≤ Mψ) (hφ_le : ∀ x, φ x ≤ -δ)
    (ω : OneSidedMarkovSpace (FullRel ι)) :
    let r : ℕ → ℝ := fun n ↦
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω
    atTop.IsBoundedUnder (· ≤ ·) r ∧ atTop.IsBoundedUnder (· ≥ ·) r ∧
      Filter.liminf r atTop ∈ Set.Icc (-(Mψ / δ)) (Mψ / δ) ∧
      Filter.limsup r atTop ∈ Set.Icc (-(Mψ / δ)) (Mψ / δ) := by
  intro r
  have hbd : ∀ n ≥ 1, -(Mψ / δ) ≤ r n ∧ r n ≤ Mψ / δ := fun n hn ↦
    abs_le.mp (ratio_abs_le_of_neg_upper hδ hMψ hφ_le hn ω).1
  have hbu : atTop.IsBoundedUnder (· ≤ ·) r :=
    ⟨Mψ / δ, eventually_atTop.mpr ⟨1, fun n hn ↦ (hbd n hn).2⟩⟩
  have hbl : atTop.IsBoundedUnder (· ≥ ·) r :=
    ⟨-(Mψ / δ), eventually_atTop.mpr ⟨1, fun n hn ↦ (hbd n hn).1⟩⟩
  have hinf_lo : -(Mψ / δ) ≤ Filter.liminf r atTop :=
    le_liminf_of_le hbu.isCoboundedUnder_ge (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbd n hn).1⟩)
  have hsup_hi : Filter.limsup r atTop ≤ Mψ / δ :=
    limsup_le_of_le hbl.isCoboundedUnder_le (eventually_atTop.mpr ⟨1, fun n hn ↦ (hbd n hn).2⟩)
  have hinf_sup := liminf_le_limsup hbu hbl
  exact ⟨hbu, hbl, ⟨hinf_lo, hinf_sup.trans hsup_hi⟩, ⟨hinf_lo.trans hinf_sup, hsup_hi⟩⟩

private lemma bdd_birkhoffRatioLower_and_Upper [Finite ι] {ρ : ℝ}
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hρ1 : ρ < 1)
    (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) :
    BddBelow (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
      Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop) ∧
    BddAbove (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
      Filter.limsup (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop) := by
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hφ hρ1 hφ_neg
  have hMψ := abs_apply_le_oneSidedSupNorm hψ
  refine ⟨⟨-(oneSidedSupNorm ψ / δ), ?_⟩, ⟨oneSidedSupNorm ψ / δ, ?_⟩⟩
  · rintro _ ⟨ω, rfl⟩; exact (birkhoffRatio_isBoundedUnder hδ hMψ hφ_le ω).2.2.1.1
  · rintro _ ⟨ω, rfl⟩; exact (birkhoffRatio_isBoundedUnder hδ hMψ hφ_le ω).2.2.2.2

/-- Ordering `birkhoffRatioLower φ ψ ≤ birkhoffRatioUpper φ ψ` for strictly negative `ρ`-Hölder
`φ` and `ρ`-Hölder `ψ`. -/
theorem birkhoffRatioLower_le_birkhoffRatioUpper [Finite ι] [Nonempty ι] {ρ : ℝ} (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) :
    birkhoffRatioLower φ ψ ≤ birkhoffRatioUpper φ ψ := by
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hφ hρ1 hφ_neg
  obtain ⟨hbl, hbu⟩ := bdd_birkhoffRatioLower_and_Upper hρ1 hφ hψ hφ_neg
  let ω₀ := constOneSidedFull (Classical.arbitrary ι)
  have hpr := birkhoffRatio_isBoundedUnder hδ (abs_apply_le_oneSidedSupNorm hψ) hφ_le ω₀
  exact (csInf_le hbl ⟨ω₀, rfl⟩).trans
    ((liminf_le_limsup hpr.1 hpr.2.1).trans (le_csSup hbu ⟨ω₀, rfl⟩))

private lemma periodicSeq_tendsto_ratio {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {l : ℕ} (hl : 0 < l) (w : Fin l → ι) (hφ_neg : ∀ x, φ x < 0) :
    let ω := periodicSeq hl w
    let r₀ := birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l ω /
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l ω
    Tendsto (fun n : ℕ ↦
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop (𝓝 r₀) := by
  intro ω r₀
  have hper : Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) l ω :=
    isPeriodicPt_periodicSeq hl w
  have hden_neg : birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l ω < 0 :=
    birkhoffSum_neg_of_neg hφ_neg hl ω
  let Bψ := ∑ k ∈ Finset.range l, |ψ ((oneSidedMarkovShift (FullRel ι))^[k] ω)|
  let Bφ := ∑ k ∈ Finset.range l, |φ ((oneSidedMarkovShift (FullRel ι))^[k] ω)|
  have hrem_bd (f : OneSidedMarkovSpace (FullRel ι) → ℝ) (B : ℝ)
      (hB : B = ∑ k ∈ Finset.range l, |f ((oneSidedMarkovShift (FullRel ι))^[k] ω)|) (m : ℕ) :
      |birkhoffSum (oneSidedMarkovShift (FullRel ι)) f (m % l) ω| ≤ B := by
    rw [birkhoffSum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [hB]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.mod_lt m hl).le)
      (fun _ _ _ ↦ abs_nonneg _)
  have havg (f : OneSidedMarkovSpace (FullRel ι) → ℝ) (B : ℝ)
      (hB : B = ∑ k ∈ Finset.range l, |f ((oneSidedMarkovShift (FullRel ι))^[k] ω)|)
      {m : ℕ} (hm : 0 < m) :
      |birkhoffSum (oneSidedMarkovShift (FullRel ι)) f m ω / (m : ℝ) -
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l ω / (l : ℝ)| ≤
        (B + |birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l ω|) / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    set q := m / l; set rem := m % l
    have hmq : m = q * l + rem := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hS : birkhoffSum (oneSidedMarkovShift (FullRel ι)) f m ω =
        (q : ℝ) * birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l ω +
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) f rem ω := by
      conv_lhs => rw [hmq]
      rw [birkhoffSum_add_right_apply, birkhoffSum_mul_of_isPeriodicPt f hper q, nsmul_eq_mul,
        (hper.const_mul q).eq]
    have hid : birkhoffSum (oneSidedMarkovShift (FullRel ι)) f m ω / (m : ℝ) -
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l ω / (l : ℝ) =
        (birkhoffSum (oneSidedMarkovShift (FullRel ι)) f rem ω -
          ((rem : ℝ) / (l : ℝ)) * birkhoffSum (oneSidedMarkovShift (FullRel ι)) f l ω) /
            (m : ℝ) := by
      rw [hS]
      have hm_cast : (m : ℝ) = (q : ℝ) * (l : ℝ) + (rem : ℝ) := by exact_mod_cast hmq
      field_simp [hm_pos.ne', hl_pos.ne']; rw [hm_cast]; ring
    rw [hid, abs_div, abs_of_pos hm_pos]
    refine div_le_div_of_nonneg_right ?_ hm_pos.le
    refine (abs_sub _ _).trans (add_le_add (hrem_bd f B hB m) ?_)
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg rem) hl_pos.le)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one hl_pos).mpr (by exact_mod_cast (Nat.mod_lt m hl).le))
  have ht_num : Tendsto (fun m : ℕ ↦ birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ m ω / (m : ℝ))
      atTop (𝓝 (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l ω / (l : ℝ))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun m hm ↦ (Real.norm_eq_abs _).trans_le (havg ψ Bψ rfl hm)⟩) ?_
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht_den : Tendsto (fun m : ℕ ↦ birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ m ω / (m : ℝ))
      atTop (𝓝 (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l ω / (l : ℝ))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun m hm ↦ (Real.norm_eq_abs _).trans_le (havg φ Bφ rfl hm)⟩) ?_
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hden0 : birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l ω / (l : ℝ) ≠ 0 :=
    div_ne_zero hden_neg.ne hl0
  have hdiv : Tendsto (fun m : ℕ ↦
      (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ m ω / (m : ℝ)) /
        (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ m ω / (m : ℝ)))
      atTop (𝓝 r₀) := by
    have ht_div := ht_num.div ht_den hden0
    rwa [div_div_div_cancel_right₀ hl0] at ht_div
  exact hdiv.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [div_div_div_cancel_right₀ hm0]⟩)

private lemma periodicBirkhoffRatios_subset_Icc [Finite ι] {ρ : ℝ} (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) (l₀ : ℕ) :
    periodicBirkhoffRatios φ ψ l₀ ⊆ Set.Icc (birkhoffRatioLower φ ψ) (birkhoffRatioUpper φ ψ) := by
  rintro _ ⟨l, hl, _, w, rfl⟩
  let ω := periodicSeq hl w
  have ht := periodicSeq_tendsto_ratio (ψ := ψ) hl w hφ_neg
  have hbdd := bdd_birkhoffRatioLower_and_Upper hρ1 hφ hψ hφ_neg
  exact ⟨ht.liminf_eq ▸ csInf_le hbdd.1 ⟨ω, rfl⟩, ht.limsup_eq ▸ le_csSup hbdd.2 ⟨ω, rfl⟩⟩

private lemma birkhoffRatio_endpoints_eq_sInf_sSup [Finite ι] [Nonempty ι] {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) (l₀ : ℕ) :
    let S := periodicBirkhoffRatios φ ψ l₀
    S.Nonempty ∧ BddBelow S ∧ BddAbove S ∧
      birkhoffRatioLower φ ψ = sInf S ∧ birkhoffRatioUpper φ ψ = sSup S := by
  intro S
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hφ hρ1 hφ_neg
  have hMψ := abs_apply_le_oneSidedSupNorm hψ
  set Mψ := oneSidedSupNorm ψ
  set Dψ := oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ))
  set Dφ := oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ))
  set C := (Dψ + (Mψ / δ) * Dφ) / δ
  have hclose_n {n : ℕ} (hn : max l₀ 1 ≤ n) (ω : OneSidedMarkovSpace (FullRel ι)) :
      ∃ r ∈ S, |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω - r| ≤ C / (n : ℝ) := by
    have hn1 : 1 ≤ n := (le_max_right l₀ 1).trans hn
    have hnl₀ : l₀ ≤ n := (le_max_left l₀ 1).trans hn
    let w : Fin n → ι := fun j ↦ ω.1 j.1
    let p := periodicSeq hn1 w
    refine ⟨birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n p /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n p, ⟨n, hn1, hnl₀, w, rfl⟩, ?_⟩
    have hagr : OneSidedAgreesUpTo n ω p := oneSidedAgreesUpTo_periodicSeq hn1 w fun _ ↦ rfl
    have hdiff_ψ := abs_birkhoffSum_sub_le_of_agrees hρ0 hρ1 hψ hagr
    have hdiff_φ := abs_birkhoffSum_sub_le_of_agrees hρ0 hρ1 hφ hagr
    obtain ⟨hrat_p, _⟩ := ratio_abs_le_of_neg_upper hδ hMψ hφ_le hn1 p
    have hden_ω := (ratio_abs_le_of_neg_upper hδ hMψ hφ_le hn1 ω).2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hSφ_ω_ne : birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω ≠ 0 := by
      linarith [mul_pos hn_pos hδ]
    have hSφ_p_ne : birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n p ≠ 0 := by
      linarith [mul_pos hn_pos hδ]
    set Sψω := birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω
    set Sφω := birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω
    set Sψp := birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n p
    set Sφp := birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n p
    have hid : Sψω / Sφω - Sψp / Sφp =
        ((Sψω - Sψp) - (Sψp / Sφp) * (Sφω - Sφp)) / Sφω := by
      field_simp [hSφ_ω_ne, hSφ_p_ne]; ring
    rw [hid, abs_div, show |Sφω| = -Sφω from abs_of_neg (by linarith [mul_pos hn_pos hδ])]
    calc |(Sψω - Sψp) - (Sψp / Sφp) * (Sφω - Sφp)| / (-Sφω)
        ≤ (|Sψω - Sψp| + |Sψp / Sφp| * |Sφω - Sφp|) / ((n : ℝ) * δ) :=
          div_le_div₀ (by positivity) ((abs_sub _ _).trans (by rw [abs_mul]))
            (mul_pos hn_pos hδ) hden_ω
      _ ≤ (Dψ + (Mψ / δ) * Dφ) / ((n : ℝ) * δ) :=
          div_le_div_of_nonneg_right (add_le_add hdiff_ψ (mul_le_mul hrat_p hdiff_φ (abs_nonneg _)
            (div_nonneg (oneSidedSupNorm_nonneg ψ) hδ.le))) (mul_pos hn_pos hδ).le
      _ = C / (n : ℝ) := by dsimp [C]; ring
  have hS_ne : S.Nonempty :=
    ⟨_, max l₀ 1, le_max_right l₀ 1, le_max_left l₀ 1, fun _ ↦ Classical.arbitrary ι, rfl⟩
  have hS_sub := periodicBirkhoffRatios_subset_Icc hρ1 hφ hψ hφ_neg l₀
  have hS_bddBelow : BddBelow S := ⟨birkhoffRatioLower φ ψ, fun _ hx ↦ (hS_sub hx).1⟩
  have hS_bddAbove : BddAbove S := ⟨birkhoffRatioUpper φ ψ, fun _ hx ↦ (hS_sub hx).2⟩
  have h_le_infS (ω : OneSidedMarkovSpace (FullRel ι)) :
      sInf S ≤ Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop := by
    have hpr := birkhoffRatio_isBoundedUnder hδ hMψ hφ_le ω
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle : sInf S - ε ≤ Filter.liminf (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop := by
      refine le_liminf_of_le hpr.1.isCoboundedUnder_ge ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
      refine eventually_atTop.mpr ⟨max (max l₀ 1) (max N 1), fun n hn ↦ ?_⟩
      obtain ⟨r, hrS, hr_close⟩ := hclose_n ((le_max_left _ _).trans hn) ω
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hCn : C / (n : ℝ) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have hN_lt : C / ε < (n : ℝ) := hN.trans_le (by
          exact_mod_cast (le_max_left N 1).trans ((le_max_right _ _).trans hn))
        linarith [(div_lt_iff₀ hε).mp hN_lt]
      have hsInf_le : sInf S ≤ r := csInf_le hS_bddBelow hrS
      linarith [(abs_le.mp hr_close).1]
    linarith
  have h_supS_ge (ω : OneSidedMarkovSpace (FullRel ι)) :
      Filter.limsup (fun n : ℕ ↦
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop ≤ sSup S := by
    have hpr := birkhoffRatio_isBoundedUnder hδ hMψ hφ_le ω
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine limsup_le_of_le hpr.2.1.isCoboundedUnder_le ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    refine eventually_atTop.mpr ⟨max (max l₀ 1) (max N 1), fun n hn ↦ ?_⟩
    obtain ⟨r, hrS, hr_close⟩ := hclose_n ((le_max_left _ _).trans hn) ω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hCn : C / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hN_lt : C / ε < (n : ℝ) := hN.trans_le (by
        exact_mod_cast (le_max_left N 1).trans ((le_max_right _ _).trans hn))
      linarith [(div_lt_iff₀ hε).mp hN_lt]
    have hle_sSup : r ≤ sSup S := le_csSup hS_bddAbove hrS
    linarith [(abs_le.mp hr_close).2]
  have hne_sp : Nonempty (OneSidedMarkovSpace (FullRel ι)) :=
    ⟨constOneSidedFull (Classical.arbitrary ι)⟩
  refine ⟨hS_ne, hS_bddBelow, hS_bddAbove, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact le_csInf hS_ne fun _ hx ↦ (hS_sub hx).1
  · exact le_csInf (Set.range_nonempty _) fun r ⟨ω, hω⟩ ↦ hω ▸ h_le_infS ω
  · exact csSup_le (Set.range_nonempty _) fun r ⟨ω, hω⟩ ↦ hω ▸ h_supS_ge ω
  · exact csSup_le hS_ne fun _ hx ↦ (hS_sub hx).2

/-- **Closed-interval periodic-ratio characterization**: for a strictly negative `ρ`-Hölder
potential `φ`, any `ρ`-Hölder observable `ψ`, and any minimum word length `l₀ : ℕ`, the closure of
the periodic Birkhoff ratios `periodicBirkhoffRatios φ ψ l₀` equals the full closed interval
`[birkhoffRatioLower φ ψ, birkhoffRatioUpper φ ψ]`. -/
theorem Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios [Finite ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0)
    (l₀ : ℕ) :
    Set.Icc (birkhoffRatioLower φ ψ) (birkhoffRatioUpper φ ψ) =
      closure (periodicBirkhoffRatios φ ψ l₀) := by
  set S := periodicBirkhoffRatios φ ψ l₀
  obtain ⟨hS_ne, hS_bddBelow, hS_bddAbove, hinf_eq, hsup_eq⟩ :=
    birkhoffRatio_endpoints_eq_sInf_sSup hρ0 hρ1 hφ hψ hφ_neg l₀
  have hS_sub := periodicBirkhoffRatios_subset_Icc hρ1 hφ hψ hφ_neg l₀
  refine le_antisymm ?_ (closure_minimal hS_sub isClosed_Icc)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_lo
  · rw [hinf_eq]; exact csInf_mem_closure hS_ne hS_bddBelow
  rcases eq_or_lt_of_le ht.2 with rfl | ht_hi
  · rw [hsup_eq]; exact csSup_mem_closure hS_ne hS_bddAbove
  have hinf_mem : birkhoffRatioLower φ ψ ∈ closure S := by
    rw [hinf_eq]; exact csInf_mem_closure hS_ne hS_bddBelow
  have hsup_mem : birkhoffRatioUpper φ ψ ∈ closure S := by
    rw [hsup_eq]; exact csSup_mem_closure hS_ne hS_bddAbove
  obtain ⟨r₁, hr₁S, hr₁_dist⟩ := Metric.mem_closure_iff.mp hinf_mem (t - birkhoffRatioLower φ ψ)
    (sub_pos.mpr ht_lo)
  obtain ⟨r₂, hr₂S, hr₂_dist⟩ := Metric.mem_closure_iff.mp hsup_mem (birkhoffRatioUpper φ ψ - t)
    (sub_pos.mpr ht_hi)
  have hr₁_lt : r₁ < t := by rw [Real.dist_eq] at hr₁_dist; linarith [(abs_lt.mp hr₁_dist).1]
  have hr₂_gt : t < r₂ := by rw [Real.dist_eq] at hr₂_dist; linarith [(abs_lt.mp hr₂_dist).2]
  rcases hr₁S with ⟨l₁, hl₁, _, w₁, rfl⟩
  rcases hr₂S with ⟨l₂, hl₂, _, w₂, rfl⟩
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hφ hρ1 hφ_neg
  set σ := oneSidedMarkovShift (FullRel ι)
  set p₁ := periodicSeq hl₁ w₁; set p₂ := periodicSeq hl₂ w₂
  set A₁ := birkhoffSum σ ψ l₁ p₁; set B₁ := birkhoffSum σ φ l₁ p₁
  set A₂ := birkhoffSum σ ψ l₂ p₂; set B₂ := birkhoffSum σ φ l₂ p₂
  have hB₁_neg : B₁ < 0 := birkhoffSum_neg_of_neg hφ_neg hl₁ p₁
  have hB₂_neg : B₂ < 0 := birkhoffSum_neg_of_neg hφ_neg hl₂ p₂
  set Δ₁ := A₁ - t * B₁; set Δ₂ := t * B₂ - A₂
  have hΔ₁_pos : 0 < Δ₁ := by have h := (div_lt_iff_of_neg hB₁_neg).mp hr₁_lt; dsimp [Δ₁]; linarith
  have hΔ₂_pos : 0 < Δ₂ := by have h := (lt_div_iff_of_neg hB₂_neg).mp hr₂_gt; dsimp [Δ₂]; linarith
  set Dψ := oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ))
  set Dφ := oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ))
  set E := 2 * (Dψ + |t| * Dφ) + Δ₂
  have hE_nn : 0 < E := by
    have h1 : 0 ≤ Dψ := mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 ψ)
      (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
    have h2 : 0 ≤ Dφ := mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 φ)
      (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
    positivity
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := exists_nat_gt (max (max (l₀ : ℝ) (Δ₂ / Δ₁)) (E / (ε * (l₁ : ℝ) * δ)))
  have hΔ_nn : 0 ≤ Δ₂ / Δ₁ := div_nonneg hΔ₂_pos.le hΔ₁_pos.le
  have hp_gt_Δ : Δ₂ / Δ₁ < (p : ℝ) := lt_of_le_of_lt
    ((le_max_right _ _).trans (le_max_left _ _)) hp
  have hp1 : 1 ≤ p := Nat.cast_pos.mp (lt_of_le_of_lt hΔ_nn hp_gt_Δ)
  have hp_l₀ : l₀ ≤ p := Nat.le_of_lt (Nat.cast_lt.mp <|
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hp)
  let q : ℕ := ⌊(p : ℝ) * (Δ₁ / Δ₂)⌋₊
  have hq_pos : 0 < q := by
    have hle1 : (1 : ℝ) ≤ (p : ℝ) * (Δ₁ / Δ₂) := by
      rw [div_lt_iff₀ hΔ₁_pos] at hp_gt_Δ
      exact (one_le_div hΔ₂_pos).mpr hp_gt_Δ.le |>.trans_eq (by ring)
    exact Nat.floor_pos.mpr hle1
  have hq_diff : |(p : ℝ) * Δ₁ - (q : ℝ) * Δ₂| ≤ Δ₂ := by
    have hfl : (q : ℝ) ≤ (p : ℝ) * (Δ₁ / Δ₂) :=
      Nat.floor_le (by positivity : 0 ≤ (p : ℝ) * (Δ₁ / Δ₂))
    have hlt : (p : ℝ) * (Δ₁ / Δ₂) < (q : ℝ) + 1 := Nat.lt_floor_add_one ((p : ℝ) * (Δ₁ / Δ₂))
    have h1 : (q : ℝ) * Δ₂ ≤ (p : ℝ) * Δ₁ := by
      simpa [mul_div_assoc', div_mul_cancel₀ _ hΔ₂_pos.ne'] using
        mul_le_mul_of_nonneg_right hfl hΔ₂_pos.le
    have h2 : (p : ℝ) * Δ₁ < ((q : ℝ) + 1) * Δ₂ := by
      simpa [mul_div_assoc', div_mul_cancel₀ _ hΔ₂_pos.ne'] using
        mul_lt_mul_of_pos_right hlt hΔ₂_pos
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let L : ℕ := p * l₁ + q * l₂
  have hL_pos : 0 < L := by positivity
  have hL_ge : l₀ ≤ L := hp_l₀.trans (by
    calc p = p * 1 := (mul_one p).symm
      _ ≤ p * l₁ := Nat.mul_le_mul_left p hl₁
      _ ≤ L := Nat.le_add_right _ _)
  let W : Fin L → ι := fun j ↦
    if hj : j.1 < p * l₁ then w₁ ⟨j.1 % l₁, Nat.mod_lt _ hl₁⟩
    else w₂ ⟨(j.1 - p * l₁) % l₂, Nat.mod_lt _ hl₂⟩
  let z := periodicSeq hL_pos W
  have hz_agr₁ : OneSidedAgreesUpTo (p * l₁) z p₁ := fun i hi ↦ by
    have hiL : i < L := lt_of_lt_of_le hi (Nat.le_add_right _ _)
    simp only [z, periodicSeq_val_apply, Nat.mod_eq_of_lt hiL, W, dite_eq_left hi, p₁]
  have hz_agr₂ : OneSidedAgreesUpTo (q * l₂) (σ^[p * l₁] z) p₂ := fun i hi ↦ by
    have hiL : p * l₁ + i < L := by omega
    rw [oneSidedMarkovShift_iterate_val_apply, periodicSeq_val_apply, add_comm i (p * l₁)]
    have hW : W ⟨(p * l₁ + i) % L, Nat.mod_lt _ hL_pos⟩ =
        w₂ ⟨i % l₂, Nat.mod_lt _ hl₂⟩ := by
      dsimp only [W]
      simp only [Nat.mod_eq_of_lt hiL, show ¬ (p * l₁ + i < p * l₁) by omega, ↓reduceDIte,
        show p * l₁ + i - p * l₁ = i by omega]
    exact hW
  have hS₁_ψ : |birkhoffSum σ ψ (p * l₁) z - (p : ℝ) * A₁| ≤ Dψ := by
    have hmul := birkhoffSum_mul_of_isPeriodicPt ψ (isPeriodicPt_periodicSeq hl₁ w₁) p
    rw [nsmul_eq_mul] at hmul
    simpa only [σ, A₁, p₁, Dψ, hmul] using abs_birkhoffSum_sub_le_of_agrees hρ0 hρ1 hψ hz_agr₁
  have hS₁_φ : |birkhoffSum σ φ (p * l₁) z - (p : ℝ) * B₁| ≤ Dφ := by
    have hmul := birkhoffSum_mul_of_isPeriodicPt φ (isPeriodicPt_periodicSeq hl₁ w₁) p
    rw [nsmul_eq_mul] at hmul
    simpa only [σ, B₁, p₁, Dφ, hmul] using abs_birkhoffSum_sub_le_of_agrees hρ0 hρ1 hφ hz_agr₁
  have hS₂_ψ : |birkhoffSum σ ψ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * A₂| ≤ Dψ := by
    have hmul := birkhoffSum_mul_of_isPeriodicPt ψ (isPeriodicPt_periodicSeq hl₂ w₂) q
    rw [nsmul_eq_mul] at hmul
    simpa only [σ, A₂, p₂, Dψ, hmul] using abs_birkhoffSum_sub_le_of_agrees hρ0 hρ1 hψ hz_agr₂
  have hS₂_φ : |birkhoffSum σ φ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * B₂| ≤ Dφ := by
    have hmul := birkhoffSum_mul_of_isPeriodicPt φ (isPeriodicPt_periodicSeq hl₂ w₂) q
    rw [nsmul_eq_mul] at hmul
    simpa only [σ, B₂, p₂, Dφ, hmul] using abs_birkhoffSum_sub_le_of_agrees hρ0 hρ1 hφ hz_agr₂
  have hL_err : |birkhoffSum σ ψ L z - t * birkhoffSum σ φ L z| ≤ E := by
    rw [show L = p * l₁ + q * l₂ from rfl, birkhoffSum_add_right_apply, birkhoffSum_add_right_apply]
    have hsplit : (birkhoffSum σ ψ (p * l₁) z + birkhoffSum σ ψ (q * l₂) (σ^[p * l₁] z)) -
        t * (birkhoffSum σ φ (p * l₁) z + birkhoffSum σ φ (q * l₂) (σ^[p * l₁] z)) =
        (birkhoffSum σ ψ (p * l₁) z - (p : ℝ) * A₁) -
          t * (birkhoffSum σ φ (p * l₁) z - (p : ℝ) * B₁) +
        ((birkhoffSum σ ψ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * A₂) -
          t * (birkhoffSum σ φ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * B₂)) +
        ((p : ℝ) * Δ₁ - (q : ℝ) * Δ₂) := by dsimp [Δ₁, Δ₂]; ring
    rw [hsplit]
    have hb₁ : |(birkhoffSum σ ψ (p * l₁) z - (p : ℝ) * A₁) -
        t * (birkhoffSum σ φ (p * l₁) z - (p : ℝ) * B₁)| ≤ Dψ + |t| * Dφ :=
      (abs_sub _ _).trans (by
        rw [abs_mul]; exact add_le_add hS₁_ψ (mul_le_mul_of_nonneg_left hS₁_φ (abs_nonneg t)))
    have hb₂ : |(birkhoffSum σ ψ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * A₂) -
        t * (birkhoffSum σ φ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * B₂)| ≤ Dψ + |t| * Dφ :=
      (abs_sub _ _).trans (by
        rw [abs_mul]; exact add_le_add hS₂_ψ (mul_le_mul_of_nonneg_left hS₂_φ (abs_nonneg t)))
    calc _ ≤ |(birkhoffSum σ ψ (p * l₁) z - (p : ℝ) * A₁) -
            t * (birkhoffSum σ φ (p * l₁) z - (p : ℝ) * B₁) +
            ((birkhoffSum σ ψ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * A₂) -
              t * (birkhoffSum σ φ (q * l₂) (σ^[p * l₁] z) - (q : ℝ) * B₂))| +
          |(p : ℝ) * Δ₁ - (q : ℝ) * Δ₂| := abs_add_le _ _
      _ ≤ ((Dψ + |t| * Dφ) + (Dψ + |t| * Dφ)) + Δ₂ :=
          add_le_add ((abs_add_le _ _).trans (add_le_add hb₁ hb₂)) hq_diff
      _ = E := by dsimp [E]; ring
  have hden_ge : (p : ℝ) * (l₁ : ℝ) * δ ≤ -birkhoffSum σ φ L z := by
    have h1 := (ratio_abs_le_of_neg_upper hδ (abs_apply_le_oneSidedSupNorm hψ) hφ_le hL_pos z).2
    have h2 : (p : ℝ) * (l₁ : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Nat.le_add_right (p * l₁) (q * l₂))
    nlinarith
  have hden_pos : 0 < -birkhoffSum σ φ L z := lt_of_lt_of_le (by positivity) hden_ge
  have hSφ_ne : birkhoffSum σ φ L z ≠ 0 := by linarith
  refine ⟨birkhoffSum σ ψ L z / birkhoffSum σ φ L z, ⟨L, hL_pos, hL_ge, W, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_comm,
    show birkhoffSum σ ψ L z / birkhoffSum σ φ L z - t =
      (birkhoffSum σ ψ L z - t * birkhoffSum σ φ L z) / birkhoffSum σ φ L z by
      field_simp [hSφ_ne],
    abs_div, show |birkhoffSum σ φ L z| = -birkhoffSum σ φ L z from abs_of_neg (by linarith)]
  calc |birkhoffSum σ ψ L z - t * birkhoffSum σ φ L z| / (-birkhoffSum σ φ L z)
      ≤ E / ((p : ℝ) * (l₁ : ℝ) * δ) := div_le_div₀ hE_nn.le hL_err (by positivity) hden_ge
    _ < ε := by
        have hlt := (le_max_right _ _).trans_lt hp
        rw [div_lt_iff₀ (by positivity : 0 < ε * (l₁ : ℝ) * δ)] at hlt
        rw [div_lt_iff₀ (by positivity : 0 < (p : ℝ) * (l₁ : ℝ) * δ)]
        linarith

/-- **Finite-periodic-ratios collapse**: if `periodicBirkhoffRatios φ ψ l₀` is finite, then
`ψ` is cohomologous to a constant scalar multiple `c • φ` and the periodic ratios and lower/upper
Birkhoff ratios all collapse to `{c}` / `c`. -/
theorem exists_isFullShiftCohomologous_smul_of_finite_periodicBirkhoffRatios
    [Finite ι] [Nonempty ι] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) (l₀ : ℕ)
    (hfin : (periodicBirkhoffRatios φ ψ l₀).Finite) :
    ∃ c : ℝ, IsFullShiftCohomologous ψ (c • φ) ∧
      periodicBirkhoffRatios φ ψ l₀ = {c} ∧
      birkhoffRatioLower φ ψ = c ∧ birkhoffRatioUpper φ ψ = c := by
  have hIcc_eq : Set.Icc (birkhoffRatioLower φ ψ) (birkhoffRatioUpper φ ψ) =
      periodicBirkhoffRatios φ ψ l₀ := by
    rw [Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios hρ0 hρ1 hφ hψ hφ_neg l₀,
      hfin.isClosed.closure_eq]
  have hle : birkhoffRatioLower φ ψ ≤ birkhoffRatioUpper φ ψ :=
    birkhoffRatioLower_le_birkhoffRatioUpper hρ1 hφ hψ hφ_neg
  have heq : birkhoffRatioLower φ ψ = birkhoffRatioUpper φ ψ := by
    by_contra hne
    exact (Set.Icc_infinite (lt_of_le_of_ne hle hne)) (hIcc_eq ▸ hfin)
  set c := birkhoffRatioLower φ ψ
  have hS_sing : periodicBirkhoffRatios φ ψ l₀ = {c} := by
    rw [← hIcc_eq, ← heq, Set.Icc_self]
  refine ⟨c, ?_, hS_sing, rfl, heq.symm⟩
  rw [isFullShiftCohomologous_iff, isFullShiftCoboundary_iff_forall_periodicSeq hρ0 hρ1
    (hψ.sub (hφ.smul c))]
  intro l hl w
  let q := max l₀ 1
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one (le_max_right l₀ 1)
  have hql : 0 < q * l := Nat.mul_pos hq hl
  have hql_ge : l₀ ≤ q * l := (le_max_left l₀ 1).trans (Nat.le_mul_of_pos_right q hl)
  let wq : Fin (q * l) → ι := fun j ↦ w ⟨j.1 % l, Nat.mod_lt j.1 hl⟩
  have hmem : birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ (q * l) (periodicSeq hql wq) /
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ (q * l) (periodicSeq hql wq) ∈
      periodicBirkhoffRatios φ ψ l₀ := ⟨q * l, hql, hql_ge, wq, rfl⟩
  rw [hS_sing, Set.mem_singleton_iff] at hmem
  have hrep_ψ := (birkhoffSum_periodicSeq_repeat hl w q hq ψ).2
  have hrep_φ := (birkhoffSum_periodicSeq_repeat hl w q hq φ).2
  rw [hrep_ψ, hrep_φ, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq.ne')] at hmem
  have hden_neg := birkhoffSum_neg_of_neg hφ_neg hl (periodicSeq hl w)
  rw [birkhoffSum_sub_apply, birkhoffSum_smul_apply, sub_eq_zero]
  exact (div_eq_iff hden_neg.ne).mp hmem

/-- **Constant-ratio / cohomology equivalence**: for strictly negative `ρ`-Hölder `φ` and
`ρ`-Hölder `ψ`, `birkhoffRatioLower φ ψ = birkhoffRatioUpper φ ψ` iff `ψ` is cohomologous to a
constant scalar multiple `c • φ`. -/
theorem birkhoffRatioLower_eq_birkhoffRatioUpper_iff [Finite ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) :
    birkhoffRatioLower φ ψ = birkhoffRatioUpper φ ψ ↔
      ∃ c : ℝ, IsFullShiftCohomologous ψ (c • φ) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hS_eq : closure (periodicBirkhoffRatios φ ψ 1) = {birkhoffRatioLower φ ψ} := by
      rw [← Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios hρ0 hρ1 hφ hψ hφ_neg 1, ← heq,
        Set.Icc_self]
    have hfin : (periodicBirkhoffRatios φ ψ 1).Finite :=
      (Set.finite_singleton (birkhoffRatioLower φ ψ)).subset (hS_eq ▸ subset_closure)
    obtain ⟨c, hcoh, _⟩ := exists_isFullShiftCohomologous_smul_of_finite_periodicBirkhoffRatios
      hρ0 hρ1 hφ hψ hφ_neg 1 hfin
    exact ⟨c, hcoh⟩
  · rintro ⟨c, hcoh⟩
    obtain ⟨C, hC0, hC⟩ := hcoh.abs_birkhoffSum_sub_le
    obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hφ hρ1 hφ_neg
    have hMψ := abs_apply_le_oneSidedSupNorm hψ
    have ht_all (ω : OneSidedMarkovSpace (FullRel ι)) :
        Tendsto (fun n : ℕ ↦
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
            birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop (𝓝 c) := by
      have ht_bound : Tendsto (fun n : ℕ ↦ C / ((n : ℝ) * δ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
        ht_bound
      have hden_ge := (ratio_abs_le_of_neg_upper hδ hMψ hφ_le hn ω).2
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hSφ_ne : birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω ≠ 0 := by
        linarith [mul_pos hn_pos hδ]
      rw [Real.norm_eq_abs,
        show birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
            birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω - c =
          (birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω -
            birkhoffSum (oneSidedMarkovShift (FullRel ι)) (c • φ) n ω) /
            birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω by
          rw [birkhoffSum_smul_apply]; field_simp [hSφ_ne],
        abs_div, show |birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω| =
          -birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω from
            abs_of_neg (by linarith [mul_pos hn_pos hδ])]
      exact div_le_div₀ hC0 (hC n ω) (mul_pos hn_pos hδ) hden_ge
    have hlo : birkhoffRatioLower φ ψ = c := by
      rw [birkhoffRatioLower_def,
        show (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
          Filter.liminf (fun n : ℕ ↦
            birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
              birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop) = {c} by
          ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨ω, hω⟩ ↦ hω ▸ (ht_all ω).liminf_eq,
            fun hr ↦ ⟨constOneSidedFull (Classical.arbitrary ι), hr ▸ (ht_all _).liminf_eq⟩⟩,
        csInf_singleton]
    have hhi : birkhoffRatioUpper φ ψ = c := by
      rw [birkhoffRatioUpper_def,
        show (Set.range fun ω : OneSidedMarkovSpace (FullRel ι) ↦
          Filter.limsup (fun n : ℕ ↦
            birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n ω /
              birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n ω) atTop) = {c} by
          ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
          exact ⟨fun ⟨ω, hω⟩ ↦ hω ▸ (ht_all ω).limsup_eq,
            fun hr ↦ ⟨constOneSidedFull (Classical.arbitrary ι), hr ▸ (ht_all _).limsup_eq⟩⟩,
        csSup_singleton]
    rw [hlo, hhi]

end BirkhoffRatioDichotomy

/-! ### 2. Binary Full-Shift Witnesses and Sharpness -/

section Witnesses

private lemma isOneSidedHolder_of_locallyConstant_two
    {f : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B)
    (hlc : ∀ x y : OneSidedMarkovSpace (FullRel (Fin 2)), OneSidedAgreesUpTo 2 x y → f x = f y) :
    IsOneSidedHolder (1 / 2) f := by
  refine (isOneSidedHolder_of_bounds (by norm_num) hB0 (by positivity : 0 ≤ 8 * B) hB
    fun n x y hxy ↦ ?_).1
  by_cases hn : 2 ≤ n
  · rw [hlc x y fun k hk ↦ hxy k (lt_of_lt_of_le hk hn), sub_self, abs_zero]; positivity
  · have hlt : n < 2 := Nat.lt_of_not_ge hn
    have hpow : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
      · rw [Nat.lt_one_iff.mp h0, pow_zero]; norm_num
      · rw [h1, pow_one]; norm_num
    calc |f x - f y| ≤ 2 * B := (abs_sub (f x) (f y)).trans (by linarith [hB x, hB y])
      _ = 8 * B * (1 / 4 : ℝ) := by ring
      _ ≤ 8 * B * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Nonzero `(1/2)`-Hölder coboundary `(1_{x_0 = 0} - 1_{x_1 = 0})` on the binary full shift. -/
def finTwoSwitchCoboundary (x : OneSidedMarkovSpace (FullRel (Fin 2))) : ℝ :=
  (if x.1 0 = 0 then (1 : ℝ) else 0) - (if x.1 1 = 0 then (1 : ℝ) else 0)

lemma finTwoSwitchCoboundary_def (x : OneSidedMarkovSpace (FullRel (Fin 2))) :
    finTwoSwitchCoboundary x =
      (if x.1 0 = 0 then (1 : ℝ) else 0) - (if x.1 1 = 0 then (1 : ℝ) else 0) := rfl

theorem isOneSidedHolder_finTwoSwitchCoboundary :
    IsOneSidedHolder (1 / 2) finTwoSwitchCoboundary := by
  refine isOneSidedHolder_of_locallyConstant_two (B := 2) (by norm_num) (fun x ↦ ?_)
    fun x y hxy ↦ ?_
  · dsimp [finTwoSwitchCoboundary]; split_ifs <;> norm_num
  · simp only [finTwoSwitchCoboundary, hxy 0 (by decide), hxy 1 (by decide)]

theorem isFullShiftCoboundary_finTwoSwitchCoboundary :
    IsFullShiftCoboundary finTwoSwitchCoboundary ∧ finTwoSwitchCoboundary ≠ 0 := by
  refine ⟨⟨fun x ↦ if x.1 0 = 0 then (1 : ℝ) else 0,
    ⟨1, fun x ↦ by dsimp; split_ifs <;> norm_num⟩, fun x ↦ rfl⟩, ?_⟩
  intro h0
  have hval := congrFun h0 (periodicSeq (l := 2) (by decide) ![0, 1])
  simp only [finTwoSwitchCoboundary, periodicSeq_val_apply, Pi.zero_apply] at hval
  norm_num at hval

theorem sftTopologicalPressure_finTwoSwitchCoboundary_eq_log_two :
    sftTopologicalPressure (FullRel (Fin 2)) finTwoSwitchCoboundary = Real.log 2 ∧
      IsOneSidedGibbsMeasure (FullRel (Fin 2)) finTwoSwitchCoboundary (Real.log 2)
        bernoulliOneSidedFullFinTwo := by
  have hcoh : IsFullShiftCohomologous finTwoSwitchCoboundary 0 :=
    (isFullShiftCoboundary_iff_isFullShiftCohomologous_zero finTwoSwitchCoboundary).mp
      isFullShiftCoboundary_finTwoSwitchCoboundary.1
  refine ⟨(sftTopologicalPressure_eq_of_isFullShiftCohomologous_of_isOneSidedHolder
      (isOneSidedHolder_zero (T := FullRel (Fin 2)) (by norm_num : (0 : ℝ) < 1 / 2)) hcoh).trans
      sftTopologicalPressure_fullRel_fin_two_zero, ?_⟩
  exact (isOneSidedGibbsMeasure_iff_of_isFullShiftCohomologous hcoh (Real.log 2)
    bernoulliOneSidedFullFinTwo).mpr isOneSidedGibbsMeasure_bernoulliOneSidedFullFinTwo

/-- Strictly negative `(1/2)`-Hölder base potential `-1` on `[0]` and `-2` on `[1]`. -/
def finTwoNegBasePotential (x : OneSidedMarkovSpace (FullRel (Fin 2))) : ℝ :=
  if x.1 0 = 0 then -1 else -2

lemma finTwoNegBasePotential_neg (x : OneSidedMarkovSpace (FullRel (Fin 2))) :
    finTwoNegBasePotential x < 0 := by
  dsimp [finTwoNegBasePotential]; split_ifs <;> norm_num

theorem isOneSidedHolder_finTwoNegBasePotential :
    IsOneSidedHolder (1 / 2) finTwoNegBasePotential := by
  refine isOneSidedHolder_of_locallyConstant_two (B := 2) (by norm_num) (fun x ↦ ?_)
    fun x y hxy ↦ ?_
  · dsimp [finTwoNegBasePotential]; split_ifs <;> norm_num
  · simp only [finTwoNegBasePotential, hxy 0 (by decide)]

/-- Nonnegative `(1/2)`-Hölder potential `1` on `[0]` and `0` on `[1]`. -/
def finTwoZeroOnePotential (x : OneSidedMarkovSpace (FullRel (Fin 2))) : ℝ :=
  if x.1 0 = 0 then 1 else 0

theorem isOneSidedHolder_finTwoZeroOnePotential :
    IsOneSidedHolder (1 / 2) finTwoZeroOnePotential := by
  refine isOneSidedHolder_of_locallyConstant_two (B := 1) (by norm_num) (fun x ↦ ?_)
    fun x y hxy ↦ ?_
  · dsimp [finTwoZeroOnePotential]; split_ifs <;> norm_num
  · simp only [finTwoZeroOnePotential, hxy 0 (by decide)]

private lemma ratio_finTwo_mem_Icc (n : ℕ) (hn : 1 ≤ n)
    (ω : OneSidedMarkovSpace (FullRel (Fin 2))) :
    let r := birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) finTwoZeroOnePotential n ω /
      birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) finTwoNegBasePotential n ω
    r ∈ Set.Icc (-1 : ℝ) 0 := by
  set σ := oneSidedMarkovShift (FullRel (Fin 2))
  have hpt_nn (x) : 0 ≤ finTwoZeroOnePotential x := by
    dsimp [finTwoZeroOnePotential]; split_ifs <;> norm_num
  have hpt_le (x) : finTwoZeroOnePotential x ≤ -finTwoNegBasePotential x := by
    dsimp [finTwoZeroOnePotential, finTwoNegBasePotential]; split_ifs <;> norm_num
  have hS_nn : 0 ≤ birkhoffSum σ finTwoZeroOnePotential n ω := by
    rw [birkhoffSum]; exact Finset.sum_nonneg fun _ _ ↦ hpt_nn _
  have hS_le : birkhoffSum σ finTwoZeroOnePotential n ω ≤
      -birkhoffSum σ finTwoNegBasePotential n ω := by
    rw [birkhoffSum, birkhoffSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ hpt_le _
  have hS_neg : birkhoffSum σ finTwoNegBasePotential n ω < 0 :=
    birkhoffSum_neg_of_neg finTwoNegBasePotential_neg hn ω
  exact ⟨(le_div_iff_of_neg hS_neg).mpr (by linarith),
    div_nonpos_of_nonneg_of_nonpos hS_nn hS_neg.le⟩

/-- Full closed-interval Birkhoff-ratio witness `[-1, 0]` on the binary full shift. -/
theorem Icc_birkhoffRatio_finTwo_witness (l₀ : ℕ) :
    birkhoffRatioLower finTwoNegBasePotential finTwoZeroOnePotential = -1 ∧
      birkhoffRatioUpper finTwoNegBasePotential finTwoZeroOnePotential = 0 ∧
      closure (periodicBirkhoffRatios finTwoNegBasePotential finTwoZeroOnePotential l₀) =
        Set.Icc (-1 : ℝ) 0 := by
  have hφ := isOneSidedHolder_finTwoNegBasePotential
  have hψ := isOneSidedHolder_finTwoZeroOnePotential
  have hM01 : ∀ x, |finTwoZeroOnePotential x| ≤ 1 := fun x ↦ by
    dsimp [finTwoZeroOnePotential]; split_ifs <;> norm_num
  have hMneg : ∀ x, finTwoNegBasePotential x ≤ -1 := fun x ↦ by
    dsimp [finTwoNegBasePotential]; split_ifs <;> norm_num
  have h_ge : (-1 : ℝ) ≤ birkhoffRatioLower finTwoNegBasePotential finTwoZeroOnePotential := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    have hpr := birkhoffRatio_isBoundedUnder (Mψ := 1) (δ := 1) one_pos hM01 hMneg ω
    exact le_liminf_of_le hpr.1.isCoboundedUnder_ge
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (ratio_finTwo_mem_Icc n hn ω).1⟩)
  have h_le : birkhoffRatioUpper finTwoNegBasePotential finTwoZeroOnePotential ≤ 0 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    have hpr := birkhoffRatio_isBoundedUnder (Mψ := 1) (δ := 1) one_pos hM01 hMneg ω
    exact limsup_le_of_le hpr.2.1.isCoboundedUnder_le
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (ratio_finTwo_mem_Icc n hn ω).2⟩)
  have hsub := periodicBirkhoffRatios_subset_Icc (ρ := 1 / 2) (by norm_num) hφ hψ
    finTwoNegBasePotential_neg 1
  have hm1 : (-1 : ℝ) ∈ periodicBirkhoffRatios finTwoNegBasePotential finTwoZeroOnePotential 1 := by
    refine ⟨1, one_pos, le_rfl, fun _ ↦ 0, ?_⟩
    simp [birkhoffSum, finTwoZeroOnePotential, finTwoNegBasePotential]
  have h0 : (0 : ℝ) ∈ periodicBirkhoffRatios finTwoNegBasePotential finTwoZeroOnePotential 1 := by
    refine ⟨1, one_pos, le_rfl, fun _ ↦ 1, ?_⟩
    simp [birkhoffSum, finTwoZeroOnePotential, finTwoNegBasePotential]
  have hlo_eq : birkhoffRatioLower finTwoNegBasePotential finTwoZeroOnePotential = -1 :=
    le_antisymm (hsub hm1).1 h_ge
  have hhi_eq : birkhoffRatioUpper finTwoNegBasePotential finTwoZeroOnePotential = 0 :=
    le_antisymm h_le (hsub h0).2
  refine ⟨hlo_eq, hhi_eq, ?_⟩
  rw [← Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios (by norm_num) (by norm_num) hφ hψ
    finTwoNegBasePotential_neg l₀, hlo_eq, hhi_eq]

/-- Negative cohomology witness: `finTwoZeroOnePotential` is not cohomologous to any constant
multiple of `finTwoNegBasePotential`. -/
theorem not_exists_isFullShiftCohomologous_smul_finTwo_witness :
    ¬ ∃ c : ℝ, IsFullShiftCohomologous finTwoZeroOnePotential (c • finTwoNegBasePotential) := by
  rw [← birkhoffRatioLower_eq_birkhoffRatioUpper_iff (by norm_num) (by norm_num)
    isOneSidedHolder_finTwoNegBasePotential isOneSidedHolder_finTwoZeroOnePotential
    finTwoNegBasePotential_neg]
  obtain ⟨hlo, hhi, _⟩ := Icc_birkhoffRatio_finTwo_witness 1
  rw [hlo, hhi]; norm_num

/-- Perturbed binary potential `3 • finTwoNegBasePotential + finTwoSwitchCoboundary`. -/
def finTwoPerturbedPotential : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ :=
  (3 : ℝ) • finTwoNegBasePotential + finTwoSwitchCoboundary

theorem isOneSidedHolder_finTwoPerturbedPotential :
    IsOneSidedHolder (1 / 2) finTwoPerturbedPotential :=
  (isOneSidedHolder_finTwoNegBasePotential.smul 3).add isOneSidedHolder_finTwoSwitchCoboundary

theorem isFullShiftCohomologous_finTwo_perturbed_witness :
    IsFullShiftCohomologous finTwoPerturbedPotential ((3 : ℝ) • finTwoNegBasePotential) := by
  rw [isFullShiftCohomologous_iff, finTwoPerturbedPotential, add_sub_cancel_left]
  exact isFullShiftCoboundary_finTwoSwitchCoboundary.1

/-- Collapsed singleton Birkhoff-ratio witness for the cohomologous perturbation `3 φ + ξ`. -/
theorem birkhoffRatio_finTwo_perturbed_witness (l₀ : ℕ) :
    birkhoffRatioLower finTwoNegBasePotential finTwoPerturbedPotential = 3 ∧
      birkhoffRatioUpper finTwoNegBasePotential finTwoPerturbedPotential = 3 ∧
      periodicBirkhoffRatios finTwoNegBasePotential finTwoPerturbedPotential l₀ = {3} := by
  have hcoh := isFullShiftCohomologous_finTwo_perturbed_witness
  have heq : birkhoffRatioLower finTwoNegBasePotential finTwoPerturbedPotential =
      birkhoffRatioUpper finTwoNegBasePotential finTwoPerturbedPotential :=
    (birkhoffRatioLower_eq_birkhoffRatioUpper_iff (by norm_num) (by norm_num)
      isOneSidedHolder_finTwoNegBasePotential isOneSidedHolder_finTwoPerturbedPotential
      finTwoNegBasePotential_neg).mpr ⟨3, hcoh⟩
  have hsub := periodicBirkhoffRatios_subset_Icc (ρ := 1 / 2) (by norm_num)
    isOneSidedHolder_finTwoNegBasePotential isOneSidedHolder_finTwoPerturbedPotential
    finTwoNegBasePotential_neg l₀
  have hmem3 :
      (3 : ℝ) ∈ periodicBirkhoffRatios finTwoNegBasePotential finTwoPerturbedPotential l₀ := by
    let l := max l₀ 1
    have hl : 0 < l := lt_of_lt_of_le zero_lt_one (le_max_right l₀ 1)
    refine ⟨l, hl, le_max_left l₀ 1, fun _ ↦ 0, ?_⟩
    have hpeq := hcoh.birkhoffSum_periodicSeq_eq hl (fun _ ↦ 0)
    have hden_neg := birkhoffSum_neg_of_neg finTwoNegBasePotential_neg hl (periodicSeq hl fun _ ↦ 0)
    rw [hpeq, birkhoffSum_smul_apply, mul_div_cancel_right₀ _ hden_neg.ne]
  have hmem_Icc := hsub hmem3
  have hlo : birkhoffRatioLower finTwoNegBasePotential finTwoPerturbedPotential = 3 := by
    linarith [hmem_Icc.1, hmem_Icc.2]
  have hhi : birkhoffRatioUpper finTwoNegBasePotential finTwoPerturbedPotential = 3 := by
    linarith [heq]
  have hsing : periodicBirkhoffRatios finTwoNegBasePotential finTwoPerturbedPotential l₀ = {3} := by
    ext r; refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ hmem3⟩
    have h := hsub hr
    rw [hlo, hhi, Set.mem_Icc] at h
    exact Set.mem_singleton_iff.mpr (by linarith [h.1, h.2])
  exact ⟨hlo, hhi, hsing⟩

end Witnesses

end Dynamics
