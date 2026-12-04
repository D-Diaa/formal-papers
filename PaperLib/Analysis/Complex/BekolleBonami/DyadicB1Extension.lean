module

public import PaperLib.Analysis.Complex.BekolleBonami.DyadicFactorization
public import PaperLib.Analysis.Complex.BekolleBonami.DyadicOscillation

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Constructive Forward Dyadic $B_1$ Extension and Joint Measurability

This module constructs the quantitative forward dyadic $B_1$ extension operator
`Complex.dyadicB1Ext` from unions $\Omega \subseteq \mathbb{D}$ of dyadic $1/2$-top halves to
the full open unit disc `Metric.ball (0 : ℂ) 1`, together with joint $(\alpha, z)$-measurability
infrastructure for dyadic maximal operators, $B_p$ characteristics, and `Complex.dyadicB1Ext`.

## Main declarations

* `Complex.measurableSet_mem_dyadicSquare`, `Complex.measurable_dyadicBekolleBonamiMaximal_prod`,
  `Complex.measurable_dyadicBekolleBonamiChar_param`: joint $(\alpha, z)$-measurability for
  dyadic squares, dyadic maximal operators, and $B_p$ characteristics.
* `Complex.dyadicB1Ext`, `Complex.dyadicB1Ext_of_mem`, `Complex.dyadicB1Ext_of_notMem`,
  `Complex.measurable_dyadicB1Ext_prod`, `Complex.dyadicB1Ext_extension`: constructive $p = 1$
  dyadic extension operator and quantitative forward extension theorem.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Domain geometry and joint measurability infrastructure -/

lemma IsUnionOfDyadicTopHalves.subset_ball {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) : Ω ⊆ ball (0 : ℂ) 1 := by
  rcases isUnionOfDyadicTopHalves_iff.mp hΩ with ⟨G, _, rfl⟩
  exact iUnion₂_subset fun _ _ ↦
    (dyadicTopHalf_def α (1 / 2) _ _ ▸ carlesonTopHalf_subset_carlesonSquare).trans
      carlesonSquare_subset_ball

lemma IsUnionOfDyadicTopHalves.measurableSet {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) : MeasurableSet Ω := by
  rcases isUnionOfDyadicTopHalves_iff.mp hΩ with ⟨G, _, rfl⟩
  exact MeasurableSet.biUnion (Set.to_countable G) fun _ _ ↦
    dyadicTopHalf_def α (1 / 2) _ _ ▸ measurableSet_carlesonTopHalf

lemma IsUnionOfDyadicTopHalves.dyadicTopHalf_subset_of_mem {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) {z : ℂ} (hz : z ∈ Ω) :
    dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ⊆ Ω := by
  rcases isUnionOfDyadicTopHalves_iff.mp hΩ with ⟨G, hG, rfl⟩
  simp only [mem_iUnion, exists_prop] at hz
  rcases hz with ⟨⟨n, k⟩, hnk, hznk⟩
  obtain ⟨rfl, rfl⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (hG _ hnk) hznk
  exact fun _ hu ↦ Set.mem_biUnion hnk hu

lemma diskArea_dyadicTopHalf_pos {α ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (n k : ℕ) :
    0 < diskArea (dyadicTopHalf α ρ n k) := by
  have hlen0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlen1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  rw [dyadicTopHalf_def, diskArea_carlesonTopHalf hρ0.le hρ1 hlen0.le hlen1, ENNReal.ofReal_pos]
  set len : ℝ := (2 : ℝ)⁻¹ ^ n
  have hfac : len * ((1 - (1 - ρ) * len) ^ 2 - (1 - len) ^ 2) =
      ρ * len ^ 2 * (2 - (2 - ρ) * len) := by ring
  rw [hfac]
  have hle : (2 - ρ) * len ≤ 2 - ρ := mul_le_of_le_one_right (by linarith) hlen1
  exact mul_pos (mul_pos hρ0 (sq_pos_of_pos hlen0)) (by linarith)

lemma setLIntegral_pos_of_ae_pos_mem {E : Set ℂ} (hE_meas : MeasurableSet E)
    (hE_pos : 0 < diskArea E) {g : ℂ → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_pos : ∀ᵐ u ∂diskArea.restrict E, 0 < g u) :
    0 < ∫⁻ u in E, g u ∂diskArea := by
  by_contra! hle
  have h0 := (lintegral_eq_zero_iff hg_meas).mp (nonpos_iff_eq_zero.mp hle)
  have hf : ∀ᵐ _ ∂diskArea.restrict E, False := by
    filter_upwards [hg_pos, h0] with u hu hu0
    simp [hu0] at hu
  exact hE_pos.ne' (by simpa [Measure.restrict_apply' hE_meas] using ae_iff.mp hf)

private lemma measurable_argTurn : Measurable argTurn := by
  have hm_arg : Measurable (fun z : ℂ ↦ (argProj z).arg) :=
    Complex.measurable_arg.comp measurable_argProj
  rw [funext argTurn_def]
  exact Measurable.ite (measurableSet_lt hm_arg measurable_const)
    ((hm_arg.div_const _).add_const 1) (hm_arg.div_const _)

private lemma exp_two_pi_I_eq_iff_int {t₁ t₂ : ℝ} :
    Complex.exp (2 * Real.pi * I * t₁) = Complex.exp (2 * Real.pi * I * t₂) ↔
      ∃ m : ℤ, t₁ = t₂ + m := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  have h2piI : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact exists_congr fun m ↦ ⟨fun hm ↦ Complex.ofReal_injective <| mul_left_cancel₀ h2piI
    (hm.trans (by push_cast; ring)), fun hm ↦ by subst hm; push_cast; ring⟩

private lemma floor_turn_idx_lt_and_mem (α t : ℝ) (n : ℕ) :
    let j := ⌊(t - α - ⌊t - α⌋) * (2 : ℝ) ^ n⌋₊
    j < 2 ^ n ∧ Complex.exp (2 * Real.pi * I * t) ∈ dyadicArc α n j := by
  intro j
  set f := t - α - ⌊t - α⌋
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
  have hf1 : f < 1 := by linarith [Int.lt_floor_add_one (t - α)]
  have hj_lt : j < 2 ^ n := by
    rw [Nat.floor_lt (mul_nonneg hf0 hp.le)]
    calc f * (2 : ℝ) ^ n < 1 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hf1 hp
      _ = ((2 ^ n : ℕ) : ℝ) := by push_cast; ring
  have hk_le : (j : ℝ) ≤ f * (2 : ℝ) ^ n := Nat.floor_le (mul_nonneg hf0 hp.le)
  have hk_lt : f * (2 : ℝ) ^ n < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hj_lt, dyadicArc_def α n j ▸ mem_circleArc_iff.mpr ⟨α + f, ⟨?_, ?_⟩, ?_⟩⟩
  · linarith [(div_le_iff₀ hp).mpr hk_le]
  · have : f < (j : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n := by
      rw [inv_pow, show (j : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ =
        ((j : ℝ) + 1) / (2 : ℝ) ^ n by field_simp, lt_div_iff₀ hp]
      exact hk_lt
    linarith
  · exact exp_two_pi_I_eq_iff_int.mpr ⟨⌊t - α⌋, by simp only [f]; ring⟩

/-- Joint measurability of `p.2 ∈ dyadicSquare p.1 n k` for `p : ℝ × ℂ` and `k < 2 ^ n`. -/
lemma measurableSet_mem_dyadicSquare {n k : ℕ} (hk : k < 2 ^ n) :
    MeasurableSet {p : ℝ × ℂ | p.2 ∈ dyadicSquare p.1 n k} := by
  have heq : {p : ℝ × ℂ | p.2 ∈ dyadicSquare p.1 n k} =
      {p : ℝ × ℂ | p.2 ∈ ball (0 : ℂ) 1 ∧ 1 - ‖p.2‖ ≤ (2 : ℝ)⁻¹ ^ n ∧
        ⌊(argTurn p.2 - p.1 - ⌊argTurn p.2 - p.1⌋) * (2 : ℝ) ^ n⌋₊ = k} := by
    ext ⟨α, z⟩
    simp only [mem_ofPred_eq, dyadicSquare_def, mem_carlesonSquare_iff, ← dyadicArc_def]
    refine ⟨fun ⟨hb, ha, hr⟩ ↦ ⟨hb, hr, by_contra fun hne ↦ ?_⟩,
        fun ⟨hb, hr, hfl⟩ ↦ ⟨hb, ?_, hr⟩⟩
    · obtain ⟨hj_lt, hmem⟩ := floor_turn_idx_lt_and_mem α (argTurn z) n
      rw [exp_two_pi_I_mul_argTurn] at hmem
      exact Set.disjoint_left.mp (disjoint_dyadicArc α hj_lt hk hne) hmem ha
    · obtain ⟨_, hmem⟩ := floor_turn_idx_lt_and_mem α (argTurn z) n
      rwa [exp_two_pi_I_mul_argTurn, hfl] at hmem
  rw [heq]
  have hdiff : Measurable (fun p : ℝ × ℂ ↦ argTurn p.2 - p.1) :=
    (measurable_argTurn.comp measurable_snd).sub measurable_fst
  have hidx : Measurable (fun p : ℝ × ℂ ↦
      ⌊(argTurn p.2 - p.1 - ⌊argTurn p.2 - p.1⌋) * (2 : ℝ) ^ n⌋₊) :=
    Nat.measurable_floor.comp ((hdiff.sub
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (Int.measurable_floor.comp hdiff))).mul_const _)
  exact (isOpen_ball.measurableSet.preimage measurable_snd).inter <|
    (measurableSet_le (measurable_const.sub (measurable_norm.comp measurable_snd))
      measurable_const).inter (measurableSet_eq_fun hidx measurable_const)

/-- Joint measurability of `dyadicBekolleBonamiMaximal p.1 (Ω p.1) (f p.1) p.2` on `ℝ × ℂ`. -/
theorem measurable_dyadicBekolleBonamiMaximal_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1})
    {f : ℝ → ℂ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × ℂ ↦ dyadicBekolleBonamiMaximal p.1 (Ω p.1) (f p.1) p.2) := by
  let D : Set (ℝ × ℂ) := {p : ℝ × ℂ | p.2 ∈ Ω p.1}
  have hterm : ∀ n k : ℕ, k < 2 ^ n → Measurable (fun p : ℝ × ℂ ↦
      ⨆ (_ : p.2 ∈ dyadicSquare p.1 n k ∩ Ω p.1),
        (diskArea (dyadicSquare p.1 n k))⁻¹ *
          ∫⁻ u in dyadicSquare p.1 n k ∩ Ω p.1, f p.1 u ∂diskArea) := fun n k hk ↦ by
    let S : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ dyadicSquare q.1 n k}
    let E : Set (ℝ × ℂ) := S ∩ D
    have hE : MeasurableSet E := (measurableSet_mem_dyadicSquare hk).inter hΩ
    let c : ℝ≥0∞ :=
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * (1 - (1 - (2 : ℝ)⁻¹ ^ n) ^ 2)))⁻¹
    have hint_meas : Measurable (fun α : ℝ ↦
        ∫⁻ u, E.indicator (Function.uncurry f) (α, u) ∂diskArea) :=
      Measurable.lintegral_prod_right' (hf.indicator hE)
    have heq : (fun p : ℝ × ℂ ↦
          ⨆ (_ : p.2 ∈ dyadicSquare p.1 n k ∩ Ω p.1),
            (diskArea (dyadicSquare p.1 n k))⁻¹ *
              ∫⁻ u in dyadicSquare p.1 n k ∩ Ω p.1, f p.1 u ∂diskArea) =
        E.indicator (fun p ↦
          c * ∫⁻ u, E.indicator (Function.uncurry f) (p.1, u) ∂diskArea) := by
      ext ⟨α, z⟩
      have harea : (diskArea (dyadicSquare α n k))⁻¹ = c := by
        rw [dyadicSquare_def, diskArea_carlesonSquare (by positivity)
          (pow_le_one₀ (by positivity) (by norm_num))]
      have hΩα_meas : MeasurableSet (Ω α) := hΩ.preimage (measurable_const.prodMk measurable_id)
      have hlint : ∫⁻ u in dyadicSquare α n k ∩ Ω α, f α u ∂diskArea =
          ∫⁻ u, E.indicator (Function.uncurry f) (α, u) ∂diskArea := by
        rw [← lintegral_indicator (measurableSet_dyadicSquare.inter hΩα_meas)]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ dyadicSquare α n k ∩ Ω α
        · rw [indicator_of_mem hu,
            indicator_of_mem (show (α, u) ∈ E from ⟨hu.1, hu.2⟩)]; rfl
        · rw [indicator_of_notMem hu,
            indicator_of_notMem (show (α, u) ∉ E from fun h ↦ hu ⟨h.1, h.2⟩)]
      rw [harea, hlint]
      dsimp only
      by_cases hxz : (α, z) ∈ E
      · have hxz' : z ∈ dyadicSquare α n k ∩ Ω α := ⟨hxz.1, hxz.2⟩
        rw [indicator_of_mem hxz, ciSup_pos hxz']
      · have hxz' : z ∉ dyadicSquare α n k ∩ Ω α := fun h ↦ hxz ⟨h.1, h.2⟩
        rw [indicator_of_notMem hxz, iSup_neg hxz', bot_eq_zero]
    rw [heq]
    exact ((hint_meas.comp measurable_fst).const_mul c).indicator hE
  have hexpr : (fun p : ℝ × ℂ ↦ dyadicBekolleBonamiMaximal p.1 (Ω p.1) (f p.1) p.2) =
      fun p ↦ ⨆ n : ℕ, ⨆ k : ℕ, if hk : k < 2 ^ n then
        ⨆ (_ : p.2 ∈ dyadicSquare p.1 n k ∩ Ω p.1),
          (diskArea (dyadicSquare p.1 n k))⁻¹ *
            ∫⁻ u in dyadicSquare p.1 n k ∩ Ω p.1, f p.1 u ∂diskArea
      else 0 := by
    ext p
    rw [dyadicBekolleBonamiMaximal_def]
    refine iSup_congr fun n ↦ iSup_congr fun k ↦ ?_
    by_cases hk : k < 2 ^ n <;> simp [hk]
  rw [hexpr]
  exact Measurable.iSup fun n ↦ Measurable.iSup fun k ↦ by
    by_cases hk : k < 2 ^ n
    · simpa [hk] using hterm n k hk
    · simp [hk, measurable_const]

/-- Measurability of `α ↦ dyadicBekolleBonamiChar α (Ω α) p (w α)` for a jointly measurable
family `(Ω, w)`. -/
lemma measurable_dyadicBekolleBonamiChar_param {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1}) (p : ℝ)
    {w : ℝ → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) :
    Measurable (fun α : ℝ ↦ dyadicBekolleBonamiChar α (Ω α) p (w α)) := by
  let D : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ Ω q.1}
  have hexpr : (fun α : ℝ ↦ dyadicBekolleBonamiChar α (Ω α) p (w α)) = fun α ↦
      ⨆ n : ℕ, ⨆ k : ℕ, if hk : k < 2 ^ n then
        ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ z in dyadicSquare α n k ∩ Ω α, w α z ∂diskArea) *
        ((diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ ζ in dyadicSquare α n k ∩ Ω α, w α ζ ^ (-1 / (p - 1)) ∂diskArea) ^ (p - 1)
      else 0 := by
    ext α
    rw [dyadicBekolleBonamiChar_def]
    refine iSup_congr fun n ↦ iSup_congr fun k ↦ ?_
    by_cases hk : k < 2 ^ n <;> simp [hk]
  rw [hexpr]
  refine Measurable.iSup fun n ↦ Measurable.iSup fun k ↦ ?_
  by_cases hk : k < 2 ^ n
  · simp only [hk, ↓reduceDIte]
    let S : Set (ℝ × ℂ) := {q : ℝ × ℂ | q.2 ∈ dyadicSquare q.1 n k}
    let E : Set (ℝ × ℂ) := S ∩ D
    have hE : MeasurableSet E := (measurableSet_mem_dyadicSquare hk).inter hΩ
    let c : ℝ≥0∞ := (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * (1 - (1 - (2 : ℝ)⁻¹ ^ n) ^ 2)))⁻¹
    have harea : ∀ α : ℝ, (diskArea (dyadicSquare α n k))⁻¹ = c := fun α ↦ by
      rw [dyadicSquare_def, diskArea_carlesonSquare (by positivity)
        (pow_le_one₀ (by positivity) (by norm_num))]
    have hint1 : ∀ α : ℝ, ∫⁻ z in dyadicSquare α n k ∩ Ω α, w α z ∂diskArea =
        ∫⁻ z, E.indicator (Function.uncurry w) (α, z) ∂diskArea := fun α ↦ by
      have hΩα : MeasurableSet (Ω α) := hΩ.preimage (measurable_const.prodMk measurable_id)
      rw [← lintegral_indicator (measurableSet_dyadicSquare.inter hΩα)]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ dyadicSquare α n k ∩ Ω α
      · rw [indicator_of_mem hz, indicator_of_mem (show (α, z) ∈ E from ⟨hz.1, hz.2⟩)]; rfl
      · rw [indicator_of_notMem hz,
          indicator_of_notMem (show (α, z) ∉ E from fun h ↦ hz ⟨h.1, h.2⟩)]
    have hint2 : ∀ α : ℝ,
        ∫⁻ ζ in dyadicSquare α n k ∩ Ω α, w α ζ ^ (-1 / (p - 1)) ∂diskArea =
        ∫⁻ ζ, E.indicator (fun q ↦ Function.uncurry w q ^ (-1 / (p - 1))) (α, ζ) ∂diskArea :=
      fun α ↦ by
        have hΩα : MeasurableSet (Ω α) := hΩ.preimage (measurable_const.prodMk measurable_id)
        rw [← lintegral_indicator (measurableSet_dyadicSquare.inter hΩα)]
        refine lintegral_congr fun ζ ↦ ?_
        by_cases hζ : ζ ∈ dyadicSquare α n k ∩ Ω α
        · rw [indicator_of_mem hζ, indicator_of_mem (show (α, ζ) ∈ E from ⟨hζ.1, hζ.2⟩)]; rfl
        · rw [indicator_of_notMem hζ,
            indicator_of_notMem (show (α, ζ) ∉ E from fun h ↦ hζ ⟨h.1, h.2⟩)]
    simp_rw [harea, hint1, hint2]
    have hm1 : Measurable (fun α : ℝ ↦
        c * ∫⁻ z, E.indicator (Function.uncurry w) (α, z) ∂diskArea) :=
      (Measurable.lintegral_prod_right' (hw.indicator hE)).const_mul c
    have hm2 : Measurable (fun α : ℝ ↦
        (c * ∫⁻ ζ, E.indicator (fun q ↦ Function.uncurry w q ^ (-1 / (p - 1))) (α, ζ)
          ∂diskArea) ^ (p - 1)) :=
      ((Measurable.lintegral_prod_right'
        ((hw.pow_const (-1 / (p - 1))).indicator hE)).const_mul c).pow_const (p - 1)
    exact hm1.mul hm2
  · simp [hk, measurable_const]

lemma measurable_dyadicBekolleBonamiMaximal_ball_indicator_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1})
    {f : ℝ → ℂ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × ℂ ↦
      dyadicBekolleBonamiMaximal p.1 (ball (0 : ℂ) 1)
        ((Ω p.1).indicator (f p.1)) p.2) := by
  let D : Set (ℝ × ℂ) := {p : ℝ × ℂ | p.2 ∈ Ω p.1}
  have hf_ind : Measurable (Function.uncurry (fun α ↦ (Ω α).indicator (f α))) := by
    have heq : Function.uncurry (fun α ↦ (Ω α).indicator (f α)) =
        D.indicator (Function.uncurry f) := by
      ext ⟨α, u⟩
      rw [Function.uncurry_apply_pair]
      by_cases hu : u ∈ Ω α
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show (α, u) ∈ D from hu)]; rfl
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show (α, u) ∉ D from hu)]
    rw [heq]
    exact hf.indicator hΩ
  have hball : MeasurableSet {p : ℝ × ℂ | p.2 ∈ (fun _ : ℝ ↦ ball (0 : ℂ) 1) p.1} :=
    isOpen_ball.measurableSet.preimage measurable_snd
  exact measurable_dyadicBekolleBonamiMaximal_prod
    (Ω := fun _ ↦ ball (0 : ℂ) 1) (f := fun α ↦ (Ω α).indicator (f α)) hball hf_ind

lemma dyadicBekolleBonamiMaximal_ball_indicator_eq_of_mem {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) (f : ℂ → ℝ≥0∞)
    {z : ℂ} (hz : z ∈ Ω) :
    dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f) z =
      dyadicBekolleBonamiMaximal α Ω f z := by
  rw [dyadicBekolleBonamiMaximal_def, dyadicBekolleBonamiMaximal_def]
  refine iSup_congr fun n ↦ iSup_congr fun k ↦ iSup_congr fun _ ↦ ?_
  have hmem : z ∈ dyadicSquare α n k ∩ ball (0 : ℂ) 1 ↔ z ∈ dyadicSquare α n k ∩ Ω := by
    simp [hz, hΩ_sub hz]
  refine iSup_congr_Prop hmem fun _ ↦ ?_
  congr 1
  rw [Set.inter_eq_left.mpr dyadicSquare_subset_ball, lintegral_indicator hΩ_meas,
    Measure.restrict_restrict hΩ_meas, Set.inter_comm]

lemma dyadicBekolleBonamiMaximal_ball_indicator_at_zero {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) (f : ℂ → ℝ≥0∞) :
    dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f) 0 =
      ∫⁻ u in Ω, f u ∂diskArea := by
  rw [dyadicBekolleBonamiMaximal_def]
  refine le_antisymm (iSup₂_le fun n k ↦ iSup₂_le fun hk ⟨h0S, _⟩ ↦ ?_) ?_
  · have hn0 : n = 0 := by
      rw [dyadicSquare_def, mem_carlesonSquare_iff, norm_zero, sub_zero] at h0S
      by_contra hne
      have hle : (2 : ℝ)⁻¹ ^ n ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
          (Nat.pos_of_ne_zero hne)
      linarith [h0S.2.2]
    subst hn0
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    rw [dyadicSquare_zero_zero, diskArea_ball, inv_one, one_mul, Set.inter_self,
      lintegral_indicator hΩ_meas, Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr hΩ_sub]
  · refine le_iSup₂_of_le 0 0 (le_iSup₂_of_le one_pos
      ⟨by rw [dyadicSquare_zero_zero]; exact mem_ball_self one_pos, mem_ball_self one_pos⟩ ?_)
    rw [dyadicSquare_zero_zero, diskArea_ball, inv_one, one_mul, Set.inter_self,
      lintegral_indicator hΩ_meas, Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr hΩ_sub]

lemma dyadicBekolleBonamiMaximal_ball_pos_and_lt_top {α : ℝ} {Ω : Set ℂ}
    (hΩ_meas : MeasurableSet Ω) (hΩ_sub : Ω ⊆ ball (0 : ℂ) 1) (hΩ_pos : 0 < diskArea Ω)
    {f : ℂ → ℝ≥0∞} (hf_meas : Measurable f) (hf_pos : ∀ᵐ u ∂diskArea.restrict Ω, 0 < f u)
    (hf_int : ∫⁻ z in Ω, f z ∂diskArea < ∞) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f) z ∧
      dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f) z < ∞ := by
  have hint_pos : 0 < ∫⁻ u in Ω, f u ∂diskArea :=
    setLIntegral_pos_of_ae_pos_mem hΩ_meas hΩ_pos hf_meas hf_pos
  constructor
  · refine hint_pos.trans_le ?_
    rw [dyadicBekolleBonamiMaximal_def]
    refine le_iSup₂_of_le 0 0 (le_iSup₂_of_le one_pos
      ⟨by rw [dyadicSquare_zero_zero]; exact hz, hz⟩ ?_)
    rw [dyadicSquare_zero_zero, diskArea_ball, inv_one, one_mul, Set.inter_self,
      lintegral_indicator hΩ_meas, Measure.restrict_restrict hΩ_meas, Set.inter_eq_left.mpr hΩ_sub]
  · let S₀ := dyadicSquare α (dyadicGen z) (dyadicIdx α z)
    have hS₀_pos : 0 < diskArea S₀ := diskArea_dyadicSquare_pos α _ _
    have hbd : dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator f) z ≤
        (diskArea S₀)⁻¹ * ∫⁻ u in Ω, f u ∂diskArea := by
      rw [dyadicBekolleBonamiMaximal_def]
      refine iSup₂_le fun n k ↦ iSup₂_le fun hk ⟨hzS, _⟩ ↦ ?_
      have hmn : n ≤ dyadicGen z := by
        have hzT := mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz
        rw [dyadicTopHalf_def, mem_carlesonTopHalf_iff] at hzT
        rw [dyadicSquare_def, mem_carlesonSquare_iff] at hzS
        by_contra! hgt
        have hle : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (dyadicGen z + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
        linarith [show (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ dyadicGen z =
          (2 : ℝ)⁻¹ ^ (dyadicGen z + 1) by rw [pow_succ']; ring, hzT.2.2.1, hzS.2.2]
      have hsub_sq : S₀ ⊆ dyadicSquare α n k := by
        rcases dyadicSquare_subset_or_disjoint α hk (dyadicIdx_lt_two_pow α z) hmn with
          ⟨_, hsub⟩ | hdisj
        · exact hsub
        · have hzS₀ : z ∈ S₀ := by
            have hsubT : dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) ⊆ S₀ := by
              dsimp [S₀]; rw [dyadicTopHalf_def, dyadicSquare_def]
              exact carlesonTopHalf_subset_carlesonSquare
            exact hsubT (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz)
          exact (Set.disjoint_left.mp hdisj hzS hzS₀).elim
      have hint_le : ∫⁻ u in dyadicSquare α n k ∩ ball (0 : ℂ) 1, Ω.indicator f u ∂diskArea ≤
          ∫⁻ u in Ω, f u ∂diskArea := by
        calc ∫⁻ u in dyadicSquare α n k ∩ ball (0 : ℂ) 1, Ω.indicator f u ∂diskArea
            ≤ ∫⁻ u, Ω.indicator f u ∂diskArea := setLIntegral_le_lintegral _ _
          _ = ∫⁻ u in Ω, f u ∂diskArea := lintegral_indicator hΩ_meas _
      exact mul_le_mul' (ENNReal.inv_le_inv.mpr (measure_mono hsub_sq)) hint_le
    exact hbd.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hS₀_pos) hf_int)

lemma mem_dyadicTopHalf_ratio_le {α : ℝ} {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : HasDyadicBddHypOscOnWith α Ω L w) {z ζ : ℂ} (hz : z ∈ Ω) (hζ : ζ ∈ Ω)
    (hgen : dyadicGen z = dyadicGen ζ) (hidx : dyadicIdx α z = dyadicIdx α ζ)
    (hzb : z ∈ ball (0 : ℂ) 1) (hζb : ζ ∈ ball (0 : ℂ) 1) :
    w z ≤ ENNReal.ofReal (Real.exp L) * w ζ := by
  obtain ⟨_, hfin, hosc⟩ := hasDyadicBddHypOscOnWith_iff.mp hw
  obtain ⟨hz0, hztop⟩ := hfin z ⟨hz, hzb⟩
  obtain ⟨hζ0, hζtop⟩ := hfin ζ ⟨hζ, hζb⟩
  have hdist : dyadicHyperbolicDist α z ζ = 0 := by
    rw [dyadicHyperbolicDist_def, hgen]
    have hlca : dyadicGen ζ ≤ dyadicLCAGen α z ζ :=
      le_dyadicLCAGen (by rw [hgen, min_self]) (by rw [hgen, hidx, Nat.sub_self])
    have hlca_le : dyadicLCAGen α z ζ ≤ dyadicGen ζ :=
      (dyadicLCAGen_le_min α z ζ).trans (min_le_right _ _)
    rw [max_self, le_antisymm hlca_le hlca, Nat.sub_self, Nat.cast_zero]
  have hlog : Real.log (w z).toReal - Real.log (w ζ).toReal ≤ L := by
    have hbd := hosc z ⟨hz, hzb⟩ ζ ⟨hζ, hζb⟩
    rw [hdist, add_zero, mul_one] at hbd
    exact (le_abs_self _).trans hbd
  have hexp : (w z).toReal ≤ Real.exp L * (w ζ).toReal := by
    rw [← Real.exp_log (ENNReal.toReal_pos hz0.ne' hztop.ne),
      ← Real.exp_log (ENNReal.toReal_pos hζ0.ne' hζtop.ne), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [← ENNReal.ofReal_toReal hztop.ne, ← ENNReal.ofReal_toReal hζtop.ne,
    ← ENNReal.ofReal_mul (Real.exp_pos L).le]
  exact ENNReal.ofReal_le_ofReal hexp

lemma hasDyadicBddHypOscOnWith_rpow {α : ℝ} {Ω : Set ℂ} {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw : HasDyadicBddHypOscOnWith α Ω L w) (r : ℝ) :
    HasDyadicBddHypOscOnWith α Ω (|r| * L) (fun z ↦ w z ^ r) := by
  obtain ⟨hL0, hfin, hosc⟩ := hasDyadicBddHypOscOnWith_iff.mp hw
  refine ⟨mul_nonneg (abs_nonneg r) hL0, fun z hz ↦ ?_, fun z hz ζ hζ ↦ ?_⟩
  · obtain ⟨hz0, hztop⟩ := hfin z hz
    exact ⟨ENNReal.rpow_pos hz0 hztop.ne, (ENNReal.rpow_ne_top_of_ne_zero hz0.ne' hztop.ne).lt_top⟩
  · obtain ⟨hz0, hztop⟩ := hfin z hz
    obtain ⟨hζ0, hζtop⟩ := hfin ζ hζ
    have hzr : 0 < (w z).toReal := ENNReal.toReal_pos hz0.ne' hztop.ne
    have hζr : 0 < (w ζ).toReal := ENNReal.toReal_pos hζ0.ne' hζtop.ne
    dsimp only
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, Real.log_rpow hzr, Real.log_rpow hζr,
      ← mul_sub, abs_mul]
    calc |r| * |Real.log (w z).toReal - Real.log (w ζ).toReal|
        ≤ |r| * (L * (1 + dyadicHyperbolicDist α z ζ)) :=
          mul_le_mul_of_nonneg_left (hosc z hz ζ hζ) (abs_nonneg r)
      _ = (|r| * L) * (1 + dyadicHyperbolicDist α z ζ) := by ring

lemma dyadicTopHalf_avg_ge_of_topHalf_ratio {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) {L : ℝ} {g : ℂ → ℝ≥0∞}
    (hratio : ∀ z ∈ Ω, ∀ u ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z),
      g z ≤ ENNReal.ofReal (Real.exp L) * g u)
    {z : ℂ} (hzΩ : z ∈ Ω) :
    ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L)) * g z ≤
      dyadicBekolleBonamiMaximal α Ω g z := by
  have hΩ_sub := hΩ.subset_ball
  have hzb := hΩ_sub hzΩ
  let n := dyadicGen z
  let k := dyadicIdx α z
  let T := dyadicTopHalf α (1 / 2) n k
  let S := dyadicSquare α n k
  have hk : k < 2 ^ n := dyadicIdx_lt_two_pow α z
  have hT_sub_S : T ⊆ S := by
    dsimp [T, S]; rw [dyadicTopHalf_def, dyadicSquare_def]
    exact carlesonTopHalf_subset_carlesonSquare
  have hT_sub : T ⊆ S ∩ Ω := Set.subset_inter hT_sub_S (hΩ.dyadicTopHalf_subset_of_mem hzΩ)
  have hS_le_4T : diskArea S ≤ 4 * diskArea T := by
    have hlen0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
    have hlen1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    dsimp [T, S]; rw [dyadicTopHalf_def, dyadicSquare_def]
    exact diskArea_carlesonSquare_le_four_mul_topHalf hlen0 hlen1
  have hT_meas : MeasurableSet T := by
    dsimp [T]; rw [dyadicTopHalf_def]; exact measurableSet_carlesonTopHalf
  have hT_pos : 0 < diskArea T := diskArea_dyadicTopHalf_pos (by norm_num) (by norm_num) n k
  have hT_ne_top : diskArea T ≠ ∞ := measure_ne_top diskArea T
  have hpt : ∀ u ∈ T, ENNReal.ofReal (Real.exp (-L)) * g z ≤ g u := fun u huT ↦ by
    have hle := hratio z hzΩ u huT
    calc ENNReal.ofReal (Real.exp (-L)) * g z
        ≤ ENNReal.ofReal (Real.exp (-L)) * (ENNReal.ofReal (Real.exp L) * g u) := by gcongr
      _ = g u := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos (-L)).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  have hzS : z ∈ S ∩ Ω := ⟨hT_sub_S (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hzb), hzΩ⟩
  have havg : ENNReal.ofReal (Real.exp (-L)) * g z * diskArea T ≤
      ∫⁻ u in S ∩ Ω, g u ∂diskArea := by
    calc ENNReal.ofReal (Real.exp (-L)) * g z * diskArea T
        = ∫⁻ _ in T, ENNReal.ofReal (Real.exp (-L)) * g z ∂diskArea := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ u in T, g u ∂diskArea := setLIntegral_mono' hT_meas hpt
      _ ≤ ∫⁻ u in S ∩ Ω, g u ∂diskArea := lintegral_mono_set hT_sub
  have harea_inv : ((4 : ℝ≥0∞) * diskArea T)⁻¹ ≤ (diskArea S)⁻¹ :=
    ENNReal.inv_le_inv.mpr hS_le_4T
  calc ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L)) * g z
      = ((4 : ℝ≥0∞) * diskArea T)⁻¹ * (ENNReal.ofReal (Real.exp (-L)) * g z * diskArea T) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          show ENNReal.ofReal 4 = 4 by norm_num,
          ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
        symm
        rw [mul_assoc (4⁻¹ : ℝ≥0∞), mul_left_comm (diskArea T)⁻¹,
          ENNReal.inv_mul_cancel hT_pos.ne' hT_ne_top, mul_one, mul_assoc]
    _ ≤ (diskArea S)⁻¹ * ∫⁻ u in S ∩ Ω, g u ∂diskArea := mul_le_mul' harea_inv havg
    _ ≤ dyadicBekolleBonamiMaximal α Ω g z := by
        rw [dyadicBekolleBonamiMaximal_def]
        exact le_iSup₂_of_le n k (le_iSup₂_of_le hk hzS le_rfl)

lemma dyadicTopHalf_avg_ge_of_osc {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    {L : ℝ} {g : ℂ → ℝ≥0∞} (hg_osc : HasDyadicBddHypOscOnWith α Ω L g)
    {z : ℂ} (hzΩ : z ∈ Ω) :
    ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L)) * g z ≤
      dyadicBekolleBonamiMaximal α Ω g z := by
  have hΩ_sub := hΩ.subset_ball
  refine dyadicTopHalf_avg_ge_of_topHalf_ratio hΩ (fun w hw u huT ↦ ?_) hzΩ
  obtain ⟨hgu, hku⟩ :=
    eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (dyadicIdx_lt_two_pow α w) huT
  have huΩ : u ∈ Ω := hΩ.dyadicTopHalf_subset_of_mem hw huT
  exact mem_dyadicTopHalf_ratio_le hg_osc hw huΩ hgu hku (hΩ_sub hw) (hΩ_sub huΩ)

/-! ### 2. Constructive $p = 1$ dyadic extension (`dyadicB1Ext`) -/

/-- Constructive dyadic $B_1$ extension operator (`\label{thm:dyadic-b1-extension}`,
`\label{ExtensionDyadicB1}`), agreeing with `w` on `Ω` and given outside `Ω` by
`(M_{\mathcal{D}(\alpha), \mathbb{D}} (\mathbf{1}_\Omega w^q)) ^ (1 / q)`. -/
noncomputable def dyadicB1Ext (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) (q : ℝ) (z : ℂ) : ℝ≥0∞ := by
  classical
  exact if z ∈ Ω then w z else
    (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator (fun u ↦ w u ^ q)) z) ^ (1 / q)

/-- Definitional unfolding of `dyadicB1Ext`. -/
lemma dyadicB1Ext_def (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) (q : ℝ) :
    dyadicB1Ext α Ω w q = by
      classical
      exact fun z ↦ if z ∈ Ω then w z else
        (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
          (Ω.indicator (fun u ↦ w u ^ q)) z) ^ (1 / q) := rfl

/-- Pointwise evaluation formula for `dyadicB1Ext`. -/
lemma dyadicB1Ext_apply (α : ℝ) (Ω : Set ℂ) (w : ℂ → ℝ≥0∞) (q : ℝ) (z : ℂ) :
    dyadicB1Ext α Ω w q z = by
      classical
      exact if z ∈ Ω then w z else
        (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
          (Ω.indicator (fun u ↦ w u ^ q)) z) ^ (1 / q) := rfl

@[simp, grind =]
lemma dyadicB1Ext_of_mem {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} {q : ℝ} {z : ℂ}
    (hz : z ∈ Ω) : dyadicB1Ext α Ω w q z = w z := by
  classical
  simp [dyadicB1Ext_apply, hz]

@[simp, grind =]
lemma dyadicB1Ext_of_notMem {α : ℝ} {Ω : Set ℂ} {w : ℂ → ℝ≥0∞} {q : ℝ} {z : ℂ}
    (hz : z ∉ Ω) :
    dyadicB1Ext α Ω w q z =
      (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
        (Ω.indicator (fun u ↦ w u ^ q)) z) ^ (1 / q) := by
  classical
  simp [dyadicB1Ext_apply, hz]

/-- Joint measurability of `dyadicB1Ext` in `(α, z)` for a parameterized family `(Ω, w)`. -/
theorem measurable_dyadicB1Ext_prod {Ω : ℝ → Set ℂ}
    (hΩ : MeasurableSet {p : ℝ × ℂ | p.2 ∈ Ω p.1})
    {w : ℝ → ℂ → ℝ≥0∞} (hw : Measurable (Function.uncurry w)) (q : ℝ) :
    Measurable (fun p : ℝ × ℂ ↦ dyadicB1Ext p.1 (Ω p.1) (w p.1) q p.2) := by
  let D : Set (ℝ × ℂ) := {p : ℝ × ℂ | p.2 ∈ Ω p.1}
  have hmax :=
    (measurable_dyadicBekolleBonamiMaximal_ball_indicator_prod hΩ (f := fun α x ↦ w α x ^ q)
      (hw.pow_const q)).pow_const (1 / q)
  have hsum : Measurable (D.indicator (Function.uncurry w) +
      Dᶜ.indicator (fun p : ℝ × ℂ ↦
        (dyadicBekolleBonamiMaximal p.1 (ball (0 : ℂ) 1)
          ((Ω p.1).indicator (fun x ↦ w p.1 x ^ q)) p.2) ^ (1 / q))) :=
    (hw.indicator hΩ).add (hmax.indicator hΩ.compl)
  have heq : (fun p : ℝ × ℂ ↦ dyadicB1Ext p.1 (Ω p.1) (w p.1) q p.2) =
      D.indicator (Function.uncurry w) +
      Dᶜ.indicator (fun p : ℝ × ℂ ↦
        (dyadicBekolleBonamiMaximal p.1 (ball (0 : ℂ) 1)
          ((Ω p.1).indicator (fun x ↦ w p.1 x ^ q)) p.2) ^ (1 / q)) := by
    ext ⟨α, z⟩
    simp only [Pi.add_apply]
    by_cases hz : z ∈ Ω α
    · rw [dyadicB1Ext_of_mem hz, Set.indicator_of_mem (show (α, z) ∈ D from hz),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (show (α, z) ∈ D from hz)),
        add_zero]; rfl
    · rw [dyadicB1Ext_of_notMem hz, Set.indicator_of_notMem (show (α, z) ∉ D from hz),
        Set.indicator_of_mem (Set.mem_compl (show (α, z) ∉ D from hz)), zero_add]
  rwa [heq]

private lemma dyadicB1_B_pos {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hΩ_pos : 0 < diskArea Ω) {L : ℝ} {w : ℂ → ℝ≥0∞}
    (hw_osc : HasDyadicBddHypOscOnWith α Ω L w)
    {B : ℝ} (hw_B1 : IsDyadicBekolleBonamiB1 α Ω w)
    (hB : dyadicBekolleBonamiB1Char α Ω w ≤ ENNReal.ofReal B) :
    0 < B := by
  have hΩ_meas := hΩ.measurableSet
  have hΩ_sub := hΩ.subset_ball
  have hae : ∀ᵐ z ∂diskArea.restrict Ω,
      z ∈ Ω ∧ dyadicBekolleBonamiMaximal α Ω w z ≤ ENNReal.ofReal B * w z :=
    (ae_restrict_mem hΩ_meas).and
      ((dyadicBekolleBonamiB1Char_le_iff (isDyadicBekolleBonamiB1_iff.mp hw_B1).1).mp hB)
  have : NeBot (ae (diskArea.restrict Ω)) :=
    ae_neBot.mpr (by simpa [Measure.restrict_apply' hΩ_meas] using hΩ_pos.ne')
  obtain ⟨z, hzΩ, hz_max⟩ := hae.exists
  have hlo := (dyadicTopHalf_avg_ge_of_osc hΩ hw_osc hzΩ).trans hz_max
  obtain ⟨hz0, _⟩ := (hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 z ⟨hzΩ, hΩ_sub hzΩ⟩
  have hpos : 0 < ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-L)) * w z :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))).ne' hz0.ne'
  have hB_pos : 0 < ENNReal.ofReal B := by
    by_contra! h0
    rw [nonpos_iff_eq_zero.mp h0, zero_mul] at hlo
    exact (hpos.trans_le hlo).false
  exact ENNReal.ofReal_pos.mp hB_pos

private lemma dyadicB1Ext_ratio_sandwich {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hΩ_pos : 0 < diskArea Ω) {q L_w B : ℝ} (hq : 1 < q) {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    (hw_B1 : IsDyadicBekolleBonamiB1 α Ω (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiB1Char α Ω (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let W := dyadicB1Ext α Ω w q
    let W₀ : ℂ → ℝ≥0∞ := fun z ↦
      (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (Ω.indicator (fun u ↦ w u ^ q)) z) ^ (1 / q)
    let c₁ := (4 : ℝ) ^ (-(1 / q)) * Real.exp (-L_w)
    let C₁ := max 1 (B ^ (1 / q) * Real.exp L_w)
    0 < B ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧ 1 ≤ C₁ ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 < W₀ z ∧ W₀ z < ∞) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal c₁ * W z ≤ W₀ z ∧ W₀ z ≤ ENNReal.ofReal C₁ * W z) := by
  intro W W₀ c₁ C₁
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hΩ_meas := hΩ.measurableSet
  have hΩ_sub := hΩ.subset_ball
  have hL0 : 0 ≤ L_w := (hasDyadicBddHypOscOnWith_iff.mp hw_osc).1
  have hwq_osc : HasDyadicBddHypOscOnWith α Ω (q * L_w) (fun z ↦ w z ^ q) := by
    simpa [abs_of_pos hq0] using hasDyadicBddHypOscOnWith_rpow hw_osc q
  have hB0 : 0 < B := dyadicB1_B_pos hΩ hΩ_pos hwq_osc hw_B1 hB
  have hc₁_pos : 0 < c₁ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)
  have hc₁_le : c₁ ≤ 1 := by
    have h4 : (4 : ℝ) ^ (-(1 / q)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [show 0 < 1 / q by positivity])
    have hexp : Real.exp (-L_w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL0)
    exact (mul_le_mul h4 hexp (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hC₁_ge : 1 ≤ C₁ := le_max_left _ _
  have hpos_wq : ∀ᵐ u ∂diskArea.restrict Ω, 0 < w u ^ q :=
    (ae_restrict_mem hΩ_meas).mono fun u hu ↦
      ENNReal.rpow_pos ((hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩).1
        ((hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩).2.ne
  have hW₀_fin : ∀ z ∈ ball (0 : ℂ) 1, 0 < W₀ z ∧ W₀ z < ∞ := fun z hz ↦ by
    obtain ⟨h0, htop⟩ := dyadicBekolleBonamiMaximal_ball_pos_and_lt_top hΩ_meas hΩ_sub hΩ_pos
      (hw_meas.pow_const q) hpos_wq (isDyadicBekolleBonamiB1_iff.mp hw_B1).2.1 hz
    exact ⟨ENNReal.rpow_pos h0 htop.ne, ENNReal.rpow_lt_top_of_nonneg (by positivity) htop.ne⟩
  have hsand : ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal c₁ * W z ≤ W₀ z ∧ W₀ z ≤ ENNReal.ofReal C₁ * W z := fun z hz ↦ by
    by_cases hzΩ : z ∈ Ω
    · dsimp only [W]; rw [dyadicB1Ext_of_mem hzΩ]
      have hM_eq : dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1)
          (Ω.indicator (fun u ↦ w u ^ q)) z =
          dyadicBekolleBonamiMaximal α Ω (fun u ↦ w u ^ q) z :=
        dyadicBekolleBonamiMaximal_ball_indicator_eq_of_mem hΩ_meas hΩ_sub _ hzΩ
      have hlo_q : ENNReal.ofReal ((4 : ℝ)⁻¹ * Real.exp (-(q * L_w))) * w z ^ q ≤
          dyadicBekolleBonamiMaximal α Ω (fun u ↦ w u ^ q) z :=
        dyadicTopHalf_avg_ge_of_osc hΩ hwq_osc hzΩ
      have hhi_q : dyadicBekolleBonamiMaximal α Ω (fun u ↦ w u ^ q) z ≤
          ENNReal.ofReal (B * Real.exp (q * L_w)) * w z ^ q := by
        let n := dyadicGen z
        let k := dyadicIdx α z
        let T := dyadicTopHalf α (1 / 2) n k
        have hk : k < 2 ^ n := dyadicIdx_lt_two_pow α z
        have hT_sub : T ⊆ Ω := hΩ.dyadicTopHalf_subset_of_mem hzΩ
        have hT_meas : MeasurableSet T := by
          dsimp [T]; rw [dyadicTopHalf_def]; exact measurableSet_carlesonTopHalf
        have hT_pos : 0 < diskArea T := diskArea_dyadicTopHalf_pos (by norm_num) (by norm_num) n k
        have hae_B1 : ∀ᵐ ζ ∂diskArea.restrict T,
            ζ ∈ T ∧ dyadicBekolleBonamiMaximal α Ω (fun u ↦ w u ^ q) ζ ≤
              ENNReal.ofReal B * w ζ ^ q :=
          (ae_restrict_mem hT_meas).and
            (ae_mono (Measure.restrict_mono hT_sub le_rfl)
              ((dyadicBekolleBonamiB1Char_le_iff
                (isDyadicBekolleBonamiB1_iff.mp hw_B1).1).mp hB))
        have : NeBot (ae (diskArea.restrict T)) :=
          ae_neBot.mpr (by simpa [Measure.restrict_apply' hT_meas] using hT_pos.ne')
        obtain ⟨ζ, hζT, hζ_max⟩ := hae_B1.exists
        have hζΩ : ζ ∈ Ω := hT_sub hζT
        obtain ⟨hζg, hζk⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hk hζT
        have hzT : z ∈ T ∩ Ω := ⟨mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz, hzΩ⟩
        have hζT' : ζ ∈ T ∩ Ω := ⟨hζT, hζΩ⟩
        have hconst := dyadicBekolleBonamiMaximal_const_on_dyadicTopHalf Ω
          (fun u ↦ w u ^ q) hk hzT hζT'
        have hrat := mem_dyadicTopHalf_ratio_le hwq_osc hζΩ hzΩ hζg.symm hζk.symm (hΩ_sub hζΩ) hz
        calc dyadicBekolleBonamiMaximal α Ω (fun u ↦ w u ^ q) z
            = dyadicBekolleBonamiMaximal α Ω (fun u ↦ w u ^ q) ζ := hconst
          _ ≤ ENNReal.ofReal B * w ζ ^ q := hζ_max
          _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (Real.exp (q * L_w)) * w z ^ q) := by gcongr
          _ = ENNReal.ofReal (B * Real.exp (q * L_w)) * w z ^ q := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hB0.le]
      have hlo := ENNReal.rpow_le_rpow (hM_eq ▸ hlo_q) (by positivity : 0 ≤ 1 / q)
      have hhi := ENNReal.rpow_le_rpow (hM_eq ▸ hhi_q) (by positivity : 0 ≤ 1 / q)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos (mul_pos (by norm_num) (Real.exp_pos _)),
        Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
        show -(q * L_w) * (1 / q) = -L_w by field_simp,
        show (4 : ℝ)⁻¹ ^ (1 / q) = (4 : ℝ) ^ (-(1 / q)) by
          rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]] at hlo
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos (mul_pos hB0 (Real.exp_pos _)),
        Real.mul_rpow hB0.le (Real.exp_pos _).le, ← Real.exp_mul,
        show (q * L_w) * (1 / q) = L_w by field_simp] at hhi
      exact ⟨hlo, hhi.trans (by gcongr; exact le_max_right _ _)⟩
    · dsimp only [W]; rw [dyadicB1Ext_of_notMem hzΩ]
      exact ⟨mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hc₁_le),
        le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr hC₁_ge)⟩
  exact ⟨hB0, hc₁_pos, hc₁_le, hC₁_ge, hW₀_fin, hsand⟩

/-- **Constructive forward dyadic $B_1$ extension theorem** (`\label{thm:dyadic-b1-extension}`,
`\label{ExtensionDyadicB1}`): if `Ω` is a union of dyadic `1/2`-top halves with `0 < diskArea Ω`,
`1 < q`, `w` is measurable with pointwise dyadic bounded hyperbolic oscillation `L_w` on `Ω`, and
`w ^ q ∈ B_{1, D(α), Ω}` with characteristic `≤ B`, then `W := dyadicB1Ext α Ω w q`:
1. agrees everywhere with `w` on `Ω`,
2. satisfies `IsDyadicBekolleBonamiB1 α (ball 0 1) W` with characteristic controlled solely by
   `q`, `B`, and `L_w`,
3. satisfies pointwise `HasDyadicBddHypOscOnWith α (ball 0 1) L_out W` with `L_out` controlled
   solely by `q`, `B`, and `L_w`, and
4. satisfies explicit upper and lower bounds at `z = 0` in terms of `q`, `B`, `L_w`, and
   `(∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q)`. -/
theorem dyadicB1Ext_extension {α : ℝ} {Ω : Set ℂ} (hΩ : IsUnionOfDyadicTopHalves α Ω)
    (hΩ_pos : 0 < diskArea Ω) {q L_w B : ℝ} (hq : 1 < q) {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw_osc : HasDyadicBddHypOscOnWith α Ω L_w w)
    (hw_B1 : IsDyadicBekolleBonamiB1 α Ω (fun z ↦ w z ^ q))
    (hB : dyadicBekolleBonamiB1Char α Ω (fun z ↦ w z ^ q) ≤ ENNReal.ofReal B) :
    let W := dyadicB1Ext α Ω w q
    let c₁ := (4 : ℝ) ^ (-(1 / q)) * Real.exp (-L_w)
    let C₁ := max 1 (B ^ (1 / q) * Real.exp L_w)
    let K_out := ((2 * q - 1) / (q - 1)) * (C₁ / c₁)
    let L_out := 2 * Real.log (4 * (C₁ / c₁))
    (∀ z ∈ Ω, W z = w z) ∧
      IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) W ∧
      dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W ≤ ENNReal.ofReal K_out ∧
      HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_out W ∧
      (ENNReal.ofReal C₁⁻¹ * (∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q) ≤ W 0 ∧
        W 0 ≤ ENNReal.ofReal c₁⁻¹ * (∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q)) := by
  intro W c₁ C₁ K_out L_out
  obtain ⟨hB0, hc₁_pos, hc₁_le, hC₁_ge, hW₀_fin, hsand⟩ :=
    dyadicB1Ext_ratio_sandwich hΩ hΩ_pos hq hw_meas hw_osc hw_B1 hB
  set f : ℂ → ℝ≥0∞ := Ω.indicator (fun u ↦ w u ^ q)
  set W₀ : ℂ → ℝ≥0∞ := fun z ↦ (dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z) ^ (1 / q)
  have hΩ_meas := hΩ.measurableSet
  have hΩ_sub := hΩ.subset_ball
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hK_nonneg : 0 ≤ K_out :=
    mul_nonneg (div_nonneg (by linarith) hq1.le) (div_nonneg (zero_le_one.trans hC₁_ge) hc₁_pos.le)
  have hf_meas : Measurable f := (hw_meas.pow_const q).indicator hΩ_meas
  have hball_ae : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), z ∈ ball (0 : ℂ) 1 :=
    ae_restrict_mem isOpen_ball.measurableSet
  have hW₀_ae : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
      0 < dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z ∧
        dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) f z < ∞ := by
    filter_upwards [hball_ae] with z hz
    have hpos_wq : ∀ᵐ u ∂diskArea.restrict Ω, 0 < w u ^ q :=
      (ae_restrict_mem hΩ_meas).mono fun u hu ↦
        ENNReal.rpow_pos ((hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩).1
          ((hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩).2.ne
    exact dyadicBekolleBonamiMaximal_ball_pos_and_lt_top hΩ_meas hΩ_sub hΩ_pos
      (hw_meas.pow_const q) hpos_wq (isDyadicBekolleBonamiB1_iff.mp hw_B1).2.1 hz
  have hW₀_B1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) W₀ :=
    isDyadicBekolleBonamiB1_dyadicBekolleBonamiMaximal_rpow isOpen_ball.measurableSet hf_meas
      (by positivity) (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hq) hW₀_ae
  have hW₀_char : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W₀ ≤
      ENNReal.ofReal ((2 * q - 1) / (q - 1)) := by
    have hcr := dyadicBekolleBonamiB1Char_dyadicBekolleBonamiMaximal_rpow_le
      isOpen_ball.measurableSet hf_meas (δ := 1 / q) (by positivity)
      (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hq) hW₀_ae
    refine hcr.trans_eq ?_
    congr 1; field_simp
  have hW_fin_pt : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball (0 : ℂ) 1, 0 < W z ∧ W z < ∞ := fun z hz ↦ by
    obtain ⟨hlo, hhi⟩ := hsand z hz.1
    obtain ⟨hW₀0, hW₀top⟩ := hW₀_fin z hz.1
    constructor
    · by_contra! h0
      have h0' : dyadicB1Ext α Ω w q z = 0 := nonpos_iff_eq_zero.mp h0
      rw [h0', mul_zero] at hhi
      exact hW₀0.not_ge hhi
    · have hle : W z ≤ ENNReal.ofReal c₁⁻¹ * W₀ z := by
        calc W z = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * W z) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le),
                inv_mul_cancel₀ hc₁_pos.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal c₁⁻¹ * W₀ z := by gcongr
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW₀top)
  have hW_ae_fin : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), 0 < W z ∧ W z < ∞ :=
    hball_ae.mono fun z hz ↦ hW_fin_pt z ⟨hz, hz⟩
  have hW_int : ∫⁻ z in ball (0 : ℂ) 1, W z ∂diskArea < ∞ := by
    have hle : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), W z ≤ ENNReal.ofReal c₁⁻¹ * W₀ z :=
      hball_ae.mono fun z hz ↦ by
        calc W z = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * W z) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le),
                inv_mul_cancel₀ hc₁_pos.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal c₁⁻¹ * W₀ z := by gcongr; exact (hsand z hz).1
    calc ∫⁻ z in ball (0 : ℂ) 1, W z ∂diskArea
        ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal c₁⁻¹ * W₀ z ∂diskArea := lintegral_mono_ae hle
      _ = ENNReal.ofReal c₁⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, W₀ z ∂diskArea :=
          lintegral_const_mul _ ((measurable_dyadicBekolleBonamiMaximal α
            isOpen_ball.measurableSet f).pow_const (1 / q))
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isDyadicBekolleBonamiB1_iff.mp hW₀_B1).2.1
  have hW_max : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
      dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) W z ≤ ENNReal.ofReal K_out * W z := by
    have hW₀_max : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1),
        dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) W₀ z ≤
          ENNReal.ofReal ((2 * q - 1) / (q - 1)) * W₀ z :=
      (dyadicBekolleBonamiB1Char_le_iff (isDyadicBekolleBonamiB1_iff.mp hW₀_B1).1).mp hW₀_char
    filter_upwards [hball_ae, hW₀_max] with z hzb hzmax
    have hW_le_W₀ : ∀ᵐ u ∂diskArea.restrict (ball (0 : ℂ) 1),
        W u ≤ ENNReal.ofReal c₁⁻¹ * W₀ u :=
      hball_ae.mono fun u hu ↦ by
        calc W u = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * W u) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le),
                inv_mul_cancel₀ hc₁_pos.ne', ENNReal.ofReal_one, one_mul]
          _ ≤ ENNReal.ofReal c₁⁻¹ * W₀ u := by gcongr; exact (hsand u hu).1
    calc dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) W z
        ≤ dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) (fun u ↦ ENNReal.ofReal c₁⁻¹ * W₀ u) z :=
          dyadicBekolleBonamiMaximal_mono_ae hW_le_W₀ z
      _ = ENNReal.ofReal c₁⁻¹ * dyadicBekolleBonamiMaximal α (ball (0 : ℂ) 1) W₀ z :=
          dyadicBekolleBonamiMaximal_const_mul ENNReal.ofReal_ne_top W₀ z
      _ ≤ ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal ((2 * q - 1) / (q - 1)) * W₀ z) := by gcongr
      _ ≤ ENNReal.ofReal c₁⁻¹ *
            (ENNReal.ofReal ((2 * q - 1) / (q - 1)) * (ENNReal.ofReal C₁ * W z)) := by
          gcongr; exact (hsand z hzb).2
      _ = ENNReal.ofReal K_out * W z := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le),
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc₁_pos.le)
              (div_nonneg (by linarith) hq1.le))]
          congr 2; dsimp [K_out]; ring
  have hW_B1 : IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) W :=
    ⟨hW_ae_fin, hW_int, K_out.toNNReal, by
      refine hW_max.mono fun z hz ↦ hz.trans_eq ?_
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK_nonneg]⟩
  have hW_char : dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W ≤ ENNReal.ofReal K_out :=
    (dyadicBekolleBonamiB1Char_le_iff hW_ae_fin).mpr hW_max
  have hW₀_const : IsPointwiseAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) 4 W₀ :=
    isPointwiseAlmostConstOnTopHalvesWith_dyadicBekolleBonamiMaximal (by positivity)
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hq.le)
      (fun z hz ↦ by
        have hpos_wq : ∀ᵐ u ∂diskArea.restrict Ω, 0 < w u ^ q :=
          (ae_restrict_mem hΩ_meas).mono fun u hu ↦
            ENNReal.rpow_pos ((hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩).1
              ((hasDyadicBddHypOscOnWith_iff.mp hw_osc).2.1 u ⟨hu, hΩ_sub hu⟩).2.ne
        exact dyadicBekolleBonamiMaximal_ball_pos_and_lt_top hΩ_meas hΩ_sub hΩ_pos
          (hw_meas.pow_const q) hpos_wq (isDyadicBekolleBonamiB1_iff.mp hw_B1).2.1 hz.1)
  have hCconst_ge : (1 : ℝ) ≤ 4 * (C₁ / c₁) := by
    have : 1 ≤ C₁ / c₁ := (one_le_div hc₁_pos).mpr (hc₁_le.trans hC₁_ge)
    linarith
  let C_nn : ℝ≥0 := (4 * (C₁ / c₁)).toNNReal
  have hW_const : IsPointwiseAlmostConstOnTopHalvesWith α (ball (0 : ℂ) 1) C_nn W := by
    rw [isPointwiseAlmostConstOnTopHalvesWith_iff] at hW₀_const ⊢
    refine ⟨Real.one_le_toNNReal.mpr hCconst_ge, hW_fin_pt, fun n k hk z hz ζ hζ ↦ ?_⟩
    have hz_ball : z ∈ ball (0 : ℂ) 1 := hz.2
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := hζ.2
    have h4 : W₀ z ≤ (4 : ℝ≥0∞) * W₀ ζ := hW₀_const.2.2 n k hk z hz ζ hζ
    have hCnn_eq : (C_nn : ℝ≥0∞) = ENNReal.ofReal c₁⁻¹ * 4 * ENNReal.ofReal C₁ := by
      rw [show (C_nn : ℝ≥0∞) = ENNReal.ofReal (4 * (C₁ / c₁)) from rfl,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hc₁_pos.le) (by norm_num))]
      congr 1; ring
    rw [hCnn_eq]
    calc W z = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * W z) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le),
            inv_mul_cancel₀ hc₁_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c₁⁻¹ * W₀ z := by gcongr; exact (hsand z hz_ball).1
      _ ≤ ENNReal.ofReal c₁⁻¹ * (4 * W₀ ζ) := by gcongr
      _ ≤ ENNReal.ofReal c₁⁻¹ * (4 * (ENNReal.ofReal C₁ * W ζ)) := by
          gcongr; exact (hsand ζ hζ_ball).2
      _ = ENNReal.ofReal c₁⁻¹ * 4 * ENNReal.ofReal C₁ * W ζ := by ring
  have hW_osc : HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_out W := by
    have hosc := hW_const.hasDyadicBddHypOscOnWith
    rwa [show (C_nn : ℝ) = 4 * (C₁ / c₁) from
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) (div_nonneg (zero_le_one.trans hC₁_ge)
        hc₁_pos.le))] at hosc
  have h0_eq : W₀ 0 = (∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q) := by
    dsimp [W₀, f]
    rw [dyadicBekolleBonamiMaximal_ball_indicator_at_zero hΩ_meas hΩ_sub]
  obtain ⟨h0_lo, h0_hi⟩ := hsand 0 (mem_ball_self one_pos)
  rw [h0_eq] at h0_lo h0_hi
  have h0_lower : ENNReal.ofReal C₁⁻¹ * (∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q) ≤ W 0 := by
    calc ENNReal.ofReal C₁⁻¹ * (∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q)
        ≤ ENNReal.ofReal C₁⁻¹ * (ENNReal.ofReal C₁ * W 0) := by gcongr
      _ = W 0 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans_le hC₁_ge).le),
            inv_mul_cancel₀ (zero_lt_one.trans_le hC₁_ge).ne', ENNReal.ofReal_one, one_mul]
  have h0_upper : W 0 ≤ ENNReal.ofReal c₁⁻¹ * (∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q) := by
    calc W 0 = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * W 0) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁_pos.le),
            inv_mul_cancel₀ hc₁_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c₁⁻¹ * (∫⁻ u in Ω, w u ^ q ∂diskArea) ^ (1 / q) := by gcongr
  exact ⟨fun z hz ↦ dyadicB1Ext_of_mem hz, hW_B1, hW_char, hW_osc, h0_lower, h0_upper⟩

end Complex
