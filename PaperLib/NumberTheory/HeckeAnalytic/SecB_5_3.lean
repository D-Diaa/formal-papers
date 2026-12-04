module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_3.KroneckerDensity
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_3.LocalEulerFactor
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_5_3.UpperDensity

import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Strong Recurrence of Non-Archimedean Partial Euler Products

This module establishes strong recurrence for finite reciprocal partial Euler products of Hecke
characters over number fields and deduces the existence of unbounded monotone sequences of vertical
heights along which the corresponding partial Euler products are uniformly bounded.

## Main declarations

- `LFunctions.partialInvEulerProduct_eq_primePowerEulerProd`: identifies a Hecke character's
  finite partial inverse Euler product `χ.partialInvEulerProduct S` with `primePowerEulerProd`.
- `LFunctions.lowerDensity_pos_recurrenceSet_partialInvEulerProduct`,
  `LFunctions.lowerDensity_neg_recurrenceSet_partialInvEulerProduct`: for any number field `F`,
  finite set `S` of finite places of `F`, Hecke character `χ` of `F`, compact subset `K ⊆ ℂ`, and
  `ε > 0`, both the positive and negative recurrence sets of `χ.partialInvEulerProduct S` on `K`
  have strictly positive lower Lebesgue density.
- `LFunctions.isPosStronglyRecurrentOn_partialInvEulerProduct`,
  `LFunctions.isNegStronglyRecurrentOn_partialInvEulerProduct`,
  `LFunctions.isStronglyRecurrentOn_partialInvEulerProduct`: strong recurrence (on `[0, ∞)`,
  `(-∞, 0]`, and `ℝ`) of `χ.partialInvEulerProduct S` on every compact subset `K ⊆ ℂ`.
- `LFunctions.pos_upperDensity_pos_recurrenceSet_partialInvEulerProduct_of_uniformizer`,
  `LFunctions.pos_upperDensity_neg_recurrenceSet_partialInvEulerProduct_of_uniformizer`:
  explicit uniformizer-evaluated versions for a Hecke character unramified on `S`.
- `LFunctions.exists_pos_upperDensity_norm_partialEulerProduct_le`: positive upper density on both
  `[0, ∞)` and `(-∞, 0]` of real heights where all local factors in `S` are nonzero and the
  partial Euler product norm is uniformly bounded by a positive constant `N`.
- `LFunctions.exists_monotone_seq_partialEulerProduct_le`: given a number field `F`, a finite set
  `S` of places of `F`, and a Hecke character `χ` unramified at all finite places in `S`, there
  exist `N > 0` and a strictly increasing sequence `T : ℤ → ℝ` with `T k > 0` for `k ≥ 0`,
  `T k < 0` for `k < 0`, `|T k| → ∞` as `|k| → ∞`, nonvanishing local factors at every `T k`, and
  `∏ v ∈ finitePlacesOf S, ‖1 - χ_v(π_v) N(v) ^ (-i T k)‖⁻¹ ≤ N` for all `k ∈ ℤ`.
- `LFunctions.exists_monotone_seq_partialEulerProduct_le_zero_eq_zero`: refined statement with
  `T 0 = 0`, `T k ≥ 0` for `k ≥ 0`, and `T k ≤ 0` for `k ≤ 0` under the sharp nonvanishing
  hypothesis `∀ v ∈ finitePlacesOf S, (χ.finiteComponent v (π v) : ℂ) ≠ 1`.
- `LFunctions.localInvEulerFactor_one_zero`: sharpness check showing that the trivial Hecke
  character's local inverse Euler factor vanishes at `s = 0`.
- `LFunctions.rat_trivialCharacter_partialInvEulerProduct_strongRecurrence_witness`:
  intended-domain non-vacuity check on `ℚ` with a genuine finite place and the trivial Hecke
  character.
-/

public section

namespace LFunctions

open Filter IsDedekindDomain MeasureTheory Metric NumberField Set Topology
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ENNReal NNReal NumberField Pointwise

section PartialEulerStrongRecurrence

variable {F : Type*} [Field F] [NumberField F]

/-- Every finite partial inverse Euler product of a Hecke character is a `primePowerEulerProd`
with prime-power bases `Ideal.absNorm v.asIdeal`. -/
theorem partialInvEulerProduct_eq_primePowerEulerProd (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    χ.partialInvEulerProduct S =
      primePowerEulerProd S (fun v ↦ (χ.unramifiedLocalValue v : ℂ))
        (fun v ↦ Ideal.absNorm v.asIdeal) := by
  funext s
  rw [partialInvEulerProduct_def, primePowerEulerProd_def]
  exact Finset.prod_congr rfl fun v _ ↦ χ.localInvEulerFactor_def v s

/-- For any Hecke character `χ`, finite set `S` of finite places of `F`, compact subset `K ⊆ ℂ`,
and `ε > 0`, the positive recurrence set of `χ.partialInvEulerProduct S` on `K` has strictly
positive lower Lebesgue density. -/
theorem lowerDensity_pos_recurrenceSet_partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    0 < lowerDensity (Set.Ici 0 ∩ recurrenceSet (χ.partialInvEulerProduct S) K ε) := by
  have hq : ∀ v ∈ S, IsPrimePow (Ideal.absNorm v.asIdeal) :=
    fun v _ ↦ isPrimePow_absNorm_asIdeal v
  obtain ⟨g, c, hg_cont, hc, hg_nonneg, hg_le, hlim⟩ :=
    exists_pos_bump_primePowerEulerProd S (fun v ↦ (χ.unramifiedLocalValue v : ℂ))
      (fun v ↦ Ideal.absNorm v.asIdeal) hq hK hε
  have hmeas : MeasurableSet (recurrenceSet (χ.partialInvEulerProduct S) K ε) :=
    measurableSet_recurrenceSet (I := Set.univ) hK (by intro s _; simp [verticalStrip_def])
      (χ.differentiable_partialInvEulerProduct S).continuous.continuousOn
  have hle' : ∀ t, 0 ≤ t →
      g t ≤ (recurrenceSet (χ.partialInvEulerProduct S) K ε).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro t _
    have heq :
        recurrenceSet (χ.partialInvEulerProduct S) K ε =
          {t : ℝ | ∀ s ∈ K,
            ‖primePowerEulerProd S (fun v ↦ (χ.unramifiedLocalValue v : ℂ))
                (fun v ↦ Ideal.absNorm v.asIdeal) (s + Complex.I * (t : ℂ)) -
              primePowerEulerProd S (fun v ↦ (χ.unramifiedLocalValue v : ℂ))
                (fun v ↦ Ideal.absNorm v.asIdeal) s‖ < ε} := by
      rw [recurrenceSet_def, partialInvEulerProduct_eq_primePowerEulerProd]
    rw [heq]
    exact hg_le t
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hc))
    (le_lowerDensity_inter_Ici_of_tendsto_intervalIntegral
      hmeas hg_cont hg_nonneg hle' hc hlim)

/-- For any Hecke character `χ`, finite set `S` of finite places of `F`, compact subset `K ⊆ ℂ`,
and `ε > 0`, the negative recurrence set of `χ.partialInvEulerProduct S` on `K` has strictly
positive lower Lebesgue density. -/
theorem lowerDensity_neg_recurrenceSet_partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    0 < lowerDensity (Set.Iic 0 ∩ recurrenceSet (χ.partialInvEulerProduct S) K ε) := by
  have hq : ∀ v ∈ S, IsPrimePow (Ideal.absNorm v.asIdeal) :=
    fun v _ ↦ isPrimePow_absNorm_asIdeal v
  obtain ⟨g, c, hg_cont, hc, hg_nonneg, hg_le, hlim⟩ :=
    exists_neg_bump_primePowerEulerProd S (fun v ↦ (χ.unramifiedLocalValue v : ℂ))
      (fun v ↦ Ideal.absNorm v.asIdeal) hq hK hε
  have hmeas : MeasurableSet (recurrenceSet (χ.partialInvEulerProduct S) K ε) :=
    measurableSet_recurrenceSet (I := Set.univ) hK (by intro s _; simp [verticalStrip_def])
      (χ.differentiable_partialInvEulerProduct S).continuous.continuousOn
  have hle' : ∀ t, 0 ≤ t →
      g t ≤ (recurrenceSet (χ.partialInvEulerProduct S) K ε).indicator (fun _ ↦ (1 : ℝ)) (-t) := by
    intro t _
    have heq :
        recurrenceSet (χ.partialInvEulerProduct S) K ε =
          {t : ℝ | ∀ s ∈ K,
            ‖primePowerEulerProd S (fun v ↦ (χ.unramifiedLocalValue v : ℂ))
                (fun v ↦ Ideal.absNorm v.asIdeal) (s + Complex.I * (t : ℂ)) -
              primePowerEulerProd S (fun v ↦ (χ.unramifiedLocalValue v : ℂ))
                (fun v ↦ Ideal.absNorm v.asIdeal) s‖ < ε} := by
      rw [recurrenceSet_def, partialInvEulerProduct_eq_primePowerEulerProd]
    rw [heq]
    exact hg_le t
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (half_pos hc))
    (le_lowerDensity_inter_Iic_of_tendsto_intervalIntegral
      hmeas hg_cont hg_nonneg hle' hc hlim)

/-- Every finite reciprocal partial Euler product `χ.partialInvEulerProduct S` is positively
strongly recurrent on every compact subset `K ⊆ ℂ`. -/
theorem isPosStronglyRecurrentOn_partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {K : Set ℂ} (hK : IsCompact K) :
    IsPosStronglyRecurrentOn (χ.partialInvEulerProduct S) K := by
  rw [isPosStronglyRecurrentOn_def]
  intro ε hε
  exact (lowerDensity_pos_recurrenceSet_partialInvEulerProduct χ S hK hε).trans_le
    (lowerDensity_le_upperDensity _)

/-- Every finite reciprocal partial Euler product `χ.partialInvEulerProduct S` is negatively
strongly recurrent on every compact subset `K ⊆ ℂ`. -/
theorem isNegStronglyRecurrentOn_partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {K : Set ℂ} (hK : IsCompact K) :
    IsNegStronglyRecurrentOn (χ.partialInvEulerProduct S) K := by
  rw [isNegStronglyRecurrentOn_def]
  intro ε hε
  exact (lowerDensity_neg_recurrenceSet_partialInvEulerProduct χ S hK hε).trans_le
    (lowerDensity_le_upperDensity _)

/-- Every finite reciprocal partial Euler product `χ.partialInvEulerProduct S` is strongly
recurrent on every compact subset `K ⊆ ℂ`. -/
theorem isStronglyRecurrentOn_partialInvEulerProduct (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {K : Set ℂ} (hK : IsCompact K) :
    IsStronglyRecurrentOn (χ.partialInvEulerProduct S) K :=
  (isPosStronglyRecurrentOn_partialInvEulerProduct χ S hK).isStronglyRecurrentOn

/-- For a Hecke character `χ` unramified on a finite set `S` of finite places and any choice of
uniformizers `π` at the places of `S`, the positive recurrence set of the explicit partial
reciprocal Euler product `∏ v ∈ S, (1 - χ_v(π v) N(v) ^ (-s))` on a compact set `K ⊆ ℂ` has
positive upper Lebesgue density. -/
theorem pos_upperDensity_pos_recurrenceSet_partialInvEulerProduct_of_uniformizer
    (χ : HeckeCharacter F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hunram : ∀ v ∈ S, χ.conductorExponent v = 0)
    (π : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ)
    (hπ : ∀ v ∈ S, Valued.v ((π v : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp (-1))
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    0 < upperDensity (Set.Ici 0 ∩
      recurrenceSet (fun s ↦ ∏ v ∈ S,
        (1 - (χ.finiteComponent v (π v) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) K ε) := by
  have heq :
      (fun s : ℂ ↦ ∏ v ∈ S,
        (1 - (χ.finiteComponent v (π v) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      χ.partialInvEulerProduct S := by
    funext s
    rw [partialInvEulerProduct_def]
    exact Finset.prod_congr rfl fun v hv ↦
      (χ.localInvEulerFactor_eq_of_valued (hunram v hv) (hπ v hv) s).symm
  rw [heq]
  exact (isPosStronglyRecurrentOn_def _ _ ▸
    isPosStronglyRecurrentOn_partialInvEulerProduct χ S hK) ε hε

/-- For a Hecke character `χ` unramified on a finite set `S` of finite places and any choice of
uniformizers `π` at the places of `S`, the negative recurrence set of the explicit partial
reciprocal Euler product `∏ v ∈ S, (1 - χ_v(π v) N(v) ^ (-s))` on a compact set `K ⊆ ℂ` has
positive upper Lebesgue density. -/
theorem pos_upperDensity_neg_recurrenceSet_partialInvEulerProduct_of_uniformizer
    (χ : HeckeCharacter F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hunram : ∀ v ∈ S, χ.conductorExponent v = 0)
    (π : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ)
    (hπ : ∀ v ∈ S, Valued.v ((π v : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      WithZero.exp (-1))
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    0 < upperDensity (Set.Iic 0 ∩
      recurrenceSet (fun s ↦ ∏ v ∈ S,
        (1 - (χ.finiteComponent v (π v) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) K ε) := by
  have heq :
      (fun s : ℂ ↦ ∏ v ∈ S,
        (1 - (χ.finiteComponent v (π v) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) =
      χ.partialInvEulerProduct S := by
    funext s
    rw [partialInvEulerProduct_def]
    exact Finset.prod_congr rfl fun v hv ↦
      (χ.localInvEulerFactor_eq_of_valued (hunram v hv) (hπ v hv) s).symm
  rw [heq]
  exact (isNegStronglyRecurrentOn_def _ _ ▸
    isNegStronglyRecurrentOn_partialInvEulerProduct χ S hK) ε hε

end PartialEulerStrongRecurrence

section UnboundedBoundedEulerSequence

variable {F : Type*} [Field F] [NumberField F]

/-- Removing a bounded subset preserves strict positivity of `upperDensity`. -/
private theorem pos_upperDensity_of_diff_isBounded {X Y : Set ℝ}
    (hX : 0 < upperDensity X) (hdiff : Bornology.IsBounded (X \ Y)) :
    0 < upperDensity Y := by
  have hsub : X ⊆ Y ∪ (X \ Y) := fun t ht ↦ by
    by_cases hy : t ∈ Y
    · exact Or.inl hy
    · exact Or.inr ⟨ht, hy⟩
  by_contra hY0
  have hY_eq : upperDensity Y = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hY0)
  obtain ⟨R, hR⟩ := hdiff.subset_closedBall (0 : ℝ)
  have hvol_diff : volume (X \ Y) ≤ ENNReal.ofReal (2 * max R 0) := by
    have hsub_icc : X \ Y ⊆ Set.Icc (-(max R 0)) (max R 0) := by
      intro t ht
      have hdist : |t| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ht
      have hmax : |t| ≤ max R 0 := hdist.trans (le_max_left _ _)
      exact abs_le.mp hmax
    calc
      volume (X \ Y) ≤ volume (Set.Icc (-(max R 0)) (max R 0)) := measure_mono hsub_icc
      _ = ENNReal.ofReal (max R 0 - -(max R 0)) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * max R 0) := by ring_nf
  have hX_le_zero : upperDensity X ≤ 0 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne'
      ENNReal.ofNat_ne_top
    have hevY :
        ∀ᶠ T : ℝ in atTop,
          volume (Set.Icc (-T) T ∩ Y) / ENNReal.ofReal (2 * T) ≤ (ε : ℝ≥0∞) / 2 := by
      have hlt : upperDensity Y < (ε : ℝ≥0∞) / 2 := by simpa [hY_eq] using hε2
      rw [upperDensity_def] at hlt
      exact (Filter.eventually_lt_of_limsup_lt hlt).mono fun _ h ↦ h.le
    have hevD :
        ∀ᶠ T : ℝ in atTop,
          volume (Set.Icc (-T) T ∩ (X \ Y)) / ENNReal.ofReal (2 * T) ≤ (ε : ℝ≥0∞) / 2 := by
      have hε_real : 0 < ((ε : ℝ≥0) : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
      filter_upwards [eventually_gt_atTop (max 1 (max R 0 / (((ε : ℝ≥0) : ℝ) / 2)))] with T hT
      have hT_pos : 0 < T := zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hT)
      have hT_gt : max R 0 / (((ε : ℝ≥0) : ℝ) / 2) < T := lt_of_le_of_lt (le_max_right _ _) hT
      have hmul : 2 * max R 0 ≤ (((ε : ℝ≥0) : ℝ) / 2) * (2 * T) := by
        have h1 : max R 0 < T * (((ε : ℝ≥0) : ℝ) / 2) := (div_lt_iff₀ hε_real).mp hT_gt
        linarith
      calc
        volume (Set.Icc (-T) T ∩ (X \ Y)) / ENNReal.ofReal (2 * T)
            ≤ volume (X \ Y) / ENNReal.ofReal (2 * T) :=
            ENNReal.div_le_div_right (measure_mono Set.inter_subset_right) _
        _ ≤ ENNReal.ofReal (2 * max R 0) / ENNReal.ofReal (2 * T) :=
            ENNReal.div_le_div_right hvol_diff _
        _ ≤ ENNReal.ofReal ((((ε : ℝ≥0) : ℝ) / 2) * (2 * T)) / ENNReal.ofReal (2 * T) :=
            ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hmul) _
        _ = ENNReal.ofReal ((((ε : ℝ≥0) : ℝ) / 2)) := by
            rw [ENNReal.ofReal_mul hε_real.le,
              ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr (by linarith)).ne'
                ENNReal.ofReal_ne_top]
        _ = (ε : ℝ≥0∞) / 2 := by
            rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_coe_nnreal]
            norm_num
    refine (upperDensity_mono hsub).trans ?_
    rw [upperDensity_def]
    refine Filter.limsup_le_of_le ?_ ?_
    · exact isCoboundedUnder_le_of_le atTop (fun _ ↦ zero_le)
    · filter_upwards [hevY, hevD] with T hTY hTD
      calc
        volume (Set.Icc (-T) T ∩ (Y ∪ X \ Y)) / ENNReal.ofReal (2 * T)
            ≤ volume (Set.Icc (-T) T ∩ Y) / ENNReal.ofReal (2 * T) +
                volume (Set.Icc (-T) T ∩ (X \ Y)) / ENNReal.ofReal (2 * T) := by
            rw [← ENNReal.add_div, Set.inter_union_distrib_left]
            exact ENNReal.div_le_div_right (measure_union_le _ _) _
        _ ≤ (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := add_le_add hTY hTD
        _ = (ε : ℝ≥0∞) := ENNReal.add_halves _
  exact hX.not_ge hX_le_zero

/-- Build a strictly increasing positive sequence inside an unbounded subset of `ℝ` with step
at least `1`. -/
private theorem exists_pos_seq_of_unbounded {A : Set ℝ} (hA : ∀ M : ℝ, ∃ t ∈ A, M < t) :
    ∃ a : ℕ → ℝ, (∀ n : ℕ, a n ∈ A) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ a n) ∧
      ∀ n : ℕ, a n + 1 ≤ a (n + 1) := by
  choose f hf_mem hf_gt using hA
  let a : ℕ → ℝ := Nat.rec (f 1) (fun n prev ↦ f (max prev ((n : ℝ) + 1) + 1))
  refine ⟨a, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hf_mem 1
    | succ n => exact hf_mem _
  · intro n
    cases n with
    | zero =>
      have h1 : (1 : ℝ) < f 1 := hf_gt 1
      change ((0 : ℕ) : ℝ) + 1 ≤ f 1
      simp only [Nat.cast_zero, zero_add]
      exact h1.le
    | succ n =>
      have hgt := hf_gt (max (a n) ((n : ℝ) + 1) + 1)
      have hmax : (n : ℝ) + 1 ≤ max (a n) ((n : ℝ) + 1) := le_max_right _ _
      change ((n + 1 : ℕ) : ℝ) + 1 ≤ f (max (a n) ((n : ℝ) + 1) + 1)
      push_cast
      linarith
  · intro n
    have hgt := hf_gt (max (a n) ((n : ℝ) + 1) + 1)
    have hmax : a n ≤ max (a n) ((n : ℝ) + 1) := le_max_left _ _
    change a n + 1 ≤ f (max (a n) ((n : ℝ) + 1) + 1)
    linarith

/-- Build a strictly decreasing negative sequence inside a negatively unbounded subset of `ℝ` with
step at least `1`. -/
private theorem exists_neg_seq_of_unbounded {A : Set ℝ} (hA : ∀ M : ℝ, ∃ t ∈ A, t < M) :
    ∃ b : ℕ → ℝ, (∀ n : ℕ, b n ∈ A) ∧ (∀ n : ℕ, b n ≤ -((n : ℝ) + 1)) ∧
      ∀ n : ℕ, b (n + 1) ≤ b n - 1 := by
  have hneg : ∀ M : ℝ, ∃ t ∈ -A, M < t := by
    intro M
    obtain ⟨u, huA, huM⟩ := hA (-M)
    exact ⟨-u, by simpa using huA, by linarith⟩
  obtain ⟨a, ha_mem, ha_ge, ha_step⟩ := exists_pos_seq_of_unbounded hneg
  refine ⟨fun n ↦ -a n, ?_, ?_, ?_⟩
  · intro n
    have h := ha_mem n
    simpa using h
  · intro n
    linarith [ha_ge n]
  · intro n
    linarith [ha_step n]

/-- A sequence `T : ℤ → ℝ` whose absolute value dominates `|k|` satisfies `|T k| → ∞` along
`cofinite`. -/
private theorem tendsto_abs_cofinite_of_natAbs_le {T : ℤ → ℝ}
    (habs : ∀ k : ℤ, (k.natAbs : ℝ) ≤ |T k|) :
    Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  rw [Filter.eventually_cofinite]
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq, not_le] at hk
  have hnat : k.natAbs < N := by exact_mod_cast (habs k).trans_lt (hk.trans hN)
  exact ⟨by omega, by omega⟩

/-- Combine an unbounded positive sequence and an unbounded negative sequence into a strictly
increasing two-sided sequence `T : ℤ → ℝ` with `T k > 0` for `k ≥ 0`, `T k < 0` for `k < 0`,
and `|T k| → ∞`. -/
private theorem exists_twoSided_seq_of_pos_neg {A : Set ℝ}
    (hpos : ∀ M : ℝ, ∃ t ∈ A, M < t) (hneg : ∀ M : ℝ, ∃ t ∈ A, t < M) :
    ∃ T : ℤ → ℝ,
      (∀ k : ℤ, 0 ≤ k → 0 < T k) ∧
      (∀ k : ℤ, k < 0 → T k < 0) ∧
      StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      ∀ k : ℤ, T k ∈ A := by
  obtain ⟨a, ha_mem, ha_ge, ha_step⟩ := exists_pos_seq_of_unbounded hpos
  obtain ⟨b, hb_mem, hb_le, hb_step⟩ := exists_neg_seq_of_unbounded hneg
  let T : ℤ → ℝ := fun k ↦
    match k with
    | Int.ofNat n => a n
    | Int.negSucc n => b n
  have hT_pos : ∀ k : ℤ, 0 ≤ k → 0 < T k := fun k hk ↦ by
    cases k with
    | ofNat n => linarith [ha_ge n, Nat.cast_nonneg (α := ℝ) n]
    | negSucc n => exact absurd hk (not_le.mpr (Int.negSucc_lt_zero n))
  have hT_neg : ∀ k : ℤ, k < 0 → T k < 0 := fun k hk ↦ by
    cases k with
    | ofNat n => exact absurd hk (not_lt.mpr (Int.natCast_nonneg n))
    | negSucc n => linarith [hb_le n, Nat.cast_nonneg (α := ℝ) n]
  have hT_step : ∀ k : ℤ, T k < T (k + 1) := fun k ↦ by
    cases k with
    | ofNat n => change a n < a (n + 1); linarith [ha_step n]
    | negSucc n =>
      cases n with
      | zero => change b 0 < a 0; linarith [hb_le 0, ha_ge 0]
      | succ n => change b (n + 1) < b n; linarith [hb_step n]
  have hT_abs : ∀ k : ℤ, (k.natAbs : ℝ) ≤ |T k| := fun k ↦ by
    cases k with
    | ofNat n =>
      have h0 : 0 ≤ a n := by linarith [ha_ge n, Nat.cast_nonneg (α := ℝ) n]
      change (n : ℝ) ≤ |a n|
      rw [abs_of_nonneg h0]
      linarith [ha_ge n]
    | negSucc n =>
      have h0 : b n ≤ 0 := by linarith [hb_le n, Nat.cast_nonneg (α := ℝ) n]
      change ((n + 1 : ℕ) : ℝ) ≤ |b n|
      rw [abs_of_nonpos h0]
      push_cast
      linarith [hb_le n]
  refine ⟨T, hT_pos, hT_neg, strictMono_int_of_lt_succ hT_step,
    tendsto_abs_cofinite_of_natAbs_le hT_abs, fun k ↦ ?_⟩
  cases k with
  | ofNat n => exact ha_mem n
  | negSucc n => exact hb_mem n

/-- Variant of `exists_twoSided_seq_of_pos_neg` fixing `T 0 = 0` when `0 ∈ A`. -/
private theorem exists_twoSided_seq_zero_of_pos_neg {A : Set ℝ} (h0 : (0 : ℝ) ∈ A)
    (hpos : ∀ M : ℝ, ∃ t ∈ A, M < t) (hneg : ∀ M : ℝ, ∃ t ∈ A, t < M) :
    ∃ T : ℤ → ℝ,
      T 0 = 0 ∧
      (∀ k : ℤ, 0 ≤ k → 0 ≤ T k) ∧
      (∀ k : ℤ, k ≤ 0 → T k ≤ 0) ∧
      StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      ∀ k : ℤ, T k ∈ A := by
  obtain ⟨S, hS_pos, hS_neg, hS_mono, hS_tendsto, hS_mem⟩ :=
    exists_twoSided_seq_of_pos_neg hpos hneg
  let T : ℤ → ℝ := fun k ↦ if k = 0 then 0 else if 0 < k then S (k - 1) else S k
  have hT_step : ∀ k : ℤ, T k < T (k + 1) := fun k ↦ by
    by_cases hk0 : k = 0
    · subst hk0
      simpa [T] using hS_pos 0 le_rfl
    · by_cases hkneg1 : k = -1
      · subst hkneg1
        simpa [T] using hS_neg (-1) (by omega)
      · by_cases hkpos : 0 < k
        · simp only [T, hk0, ite_false, hkpos, ite_true, show k + 1 ≠ 0 by omega,
            show 0 < k + 1 by omega, add_sub_cancel_right]
          exact hS_mono (by omega)
        · have hklt : k + 1 < 0 := by omega
          simp only [T, hk0, ite_false, hkpos, show k + 1 ≠ 0 by omega,
            not_lt.mpr hklt.le]
          exact hS_mono (by omega)
  have hT_tendsto : Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have hS_ev := (Filter.tendsto_atTop.mp hS_tendsto) M
    rw [Filter.eventually_cofinite] at hS_ev ⊢
    let F : Set ℤ := {k | ¬ M ≤ |S k|}
    have hF_fin : F.Finite := hS_ev
    refine ((hF_fin.union (hF_fin.image (· + 1))).union (Set.finite_singleton (0 : ℤ))).subset ?_
    intro k hk
    rw [Set.mem_ofPred_eq] at hk
    by_cases hk0 : k = 0
    · exact Or.inr hk0
    · by_cases hkpos : 0 < k
      · refine Or.inl (Or.inr ⟨k - 1, ?_, sub_add_cancel k 1⟩)
        simpa [F, T, hk0, hkpos] using hk
      · exact Or.inl (Or.inl (by simpa [F, T, hk0, hkpos] using hk))
  refine ⟨T, by simp [T], ?_, ?_, strictMono_int_of_lt_succ hT_step, hT_tendsto, ?_⟩
  · intro k hk
    by_cases hk0 : k = 0
    · simp [T, hk0]
    · simp only [T, hk0, ite_false, show 0 < k by omega, ite_true]
      exact (hS_pos (k - 1) (by omega)).le
  · intro k hk
    by_cases hk0 : k = 0
    · simp [T, hk0]
    · simp only [T, hk0, ite_false, not_lt.mpr hk]
      exact (hS_neg k (by omega)).le
  · intro k
    by_cases hk0 : k = 0
    · simpa [T, hk0] using h0
    · by_cases hkpos : 0 < k
      · simpa [T, hk0, hkpos] using hS_mem (k - 1)
      · simpa [T, hk0, hkpos] using hS_mem k

/-- The set of real heights `t` at which every local inverse Euler factor in `S` is nonzero and the
partial Euler product norm `∏ v ∈ S, ‖1 - χ_v(π_v) N(v) ^ (-i t)‖⁻¹` is bounded above by a fixed
positive constant `N` has strictly positive upper density on both `[0, ∞)` and `(-∞, 0]`. -/
theorem exists_pos_upperDensity_norm_partialEulerProduct_le (χ : HeckeCharacter F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ N : ℝ, 0 < N ∧
      0 < upperDensity (Set.Ici 0 ∩
        {t : ℝ | (∀ v ∈ S, χ.localInvEulerFactor v (Complex.I * (t : ℂ)) ≠ 0) ∧
          ∏ v ∈ S, ‖χ.localInvEulerFactor v (Complex.I * (t : ℂ))‖⁻¹ ≤ N}) ∧
      0 < upperDensity (Set.Iic 0 ∩
        {t : ℝ | (∀ v ∈ S, χ.localInvEulerFactor v (Complex.I * (t : ℂ)) ≠ 0) ∧
          ∏ v ∈ S, ‖χ.localInvEulerFactor v (Complex.I * (t : ℂ))‖⁻¹ ≤ N}) := by
  obtain ⟨y₀, r, δ, hr, hδ, _, hlow⟩ :=
    χ.exists_closedBall_imagAxis_norm_partialInvEulerProduct_ge S isOpen_univ trivial
  let K : Set ℂ := Metric.closedBall (Complex.I * (y₀ : ℂ)) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcenter : Complex.I * (y₀ : ℂ) ∈ K := Metric.mem_closedBall_self hr.le
  let A : Set ℝ :=
    {t : ℝ | (∀ v ∈ S, χ.localInvEulerFactor v (Complex.I * (t : ℂ)) ≠ 0) ∧
      ∏ v ∈ S, ‖χ.localInvEulerFactor v (Complex.I * (t : ℂ))‖⁻¹ ≤ (δ / 2)⁻¹}
  have hpos_rec :
      0 < upperDensity (Set.Ici 0 ∩
        recurrenceSet (χ.partialInvEulerProduct S) K (δ / 2)) :=
    (isPosStronglyRecurrentOn_def _ _ ▸
      isPosStronglyRecurrentOn_partialInvEulerProduct χ S hK) (δ / 2) (half_pos hδ)
  have hneg_rec :
      0 < upperDensity (Set.Iic 0 ∩
        recurrenceSet (χ.partialInvEulerProduct S) K (δ / 2)) :=
    (isNegStronglyRecurrentOn_def _ _ ▸
      isNegStronglyRecurrentOn_partialInvEulerProduct χ S hK) (δ / 2) (half_pos hδ)
  have hshift_sub :
      (· + y₀) '' recurrenceSet (χ.partialInvEulerProduct S) K (δ / 2) ⊆ A := by
    rintro u ⟨t, ht, rfl⟩
    have ht0 : ‖χ.partialInvEulerProduct S (Complex.I * (y₀ : ℂ) + Complex.I * (t : ℂ)) -
        χ.partialInvEulerProduct S (Complex.I * (y₀ : ℂ))‖ < δ / 2 :=
      (mem_recurrenceSet_iff.mp ht) (Complex.I * (y₀ : ℂ)) hcenter
    have harg : Complex.I * (y₀ : ℂ) + Complex.I * (t : ℂ) =
        Complex.I * ((t + y₀ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg] at ht0
    have hlow0 : δ ≤ ‖χ.partialInvEulerProduct S (Complex.I * (y₀ : ℂ))‖ :=
      hlow (Complex.I * (y₀ : ℂ)) hcenter
    have htri :
        ‖χ.partialInvEulerProduct S (Complex.I * (y₀ : ℂ))‖ -
          ‖χ.partialInvEulerProduct S (Complex.I * ((t + y₀ : ℝ) : ℂ))‖ ≤
          ‖χ.partialInvEulerProduct S (Complex.I * ((t + y₀ : ℝ) : ℂ)) -
            χ.partialInvEulerProduct S (Complex.I * (y₀ : ℂ))‖ := by
      have h := norm_sub_norm_le
        (χ.partialInvEulerProduct S (Complex.I * (y₀ : ℂ)))
        (χ.partialInvEulerProduct S (Complex.I * ((t + y₀ : ℝ) : ℂ)))
      rwa [norm_sub_rev] at h
    have hge : δ / 2 ≤ ‖χ.partialInvEulerProduct S (Complex.I * ((t + y₀ : ℝ) : ℂ))‖ := by
      linarith
    have hne : χ.partialInvEulerProduct S (Complex.I * ((t + y₀ : ℝ) : ℂ)) ≠ 0 :=
      norm_pos_iff.mp ((half_pos hδ).trans_le hge)
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [partialInvEulerProduct_def, Finset.prod_ne_zero_iff] at hne
      exact hne v hv
    · have hprod_inv :
          ∏ v ∈ S, ‖χ.localInvEulerFactor v (Complex.I * ((t + y₀ : ℝ) : ℂ))‖⁻¹ =
            ‖χ.partialInvEulerProduct S (Complex.I * ((t + y₀ : ℝ) : ℂ))‖⁻¹ := by
        rw [partialInvEulerProduct_def, norm_prod, Finset.prod_inv_distrib]
      rw [hprod_inv]
      exact inv_anti₀ (half_pos hδ) hge
  have hpos_shift : 0 < upperDensity (Set.Ici 0 ∩ A) := by
    let B : Set ℝ := Set.Ici (max 0 (-y₀)) ∩ recurrenceSet (χ.partialInvEulerProduct S) K (δ / 2)
    have hdiff_bdd :
        Bornology.IsBounded
          ((Set.Ici 0 ∩ recurrenceSet (χ.partialInvEulerProduct S) K (δ / 2)) \ B) := by
      refine (Metric.isBounded_Icc 0 (max 0 (-y₀))).subset ?_
      intro t ht
      refine ⟨ht.1.1, ?_⟩
      by_contra hnot
      push Not at hnot
      exact ht.2 ⟨hnot.le, ht.1.2⟩
    have hB_pos : 0 < upperDensity B := pos_upperDensity_of_diff_isBounded hpos_rec hdiff_bdd
    have himg_sub : (· + y₀) '' B ⊆ Set.Ici 0 ∩ A := by
      rintro u ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨?_, hshift_sub ⟨t, ht2, rfl⟩⟩
      have : -y₀ ≤ t := (le_max_right 0 (-y₀)).trans ht1
      change 0 ≤ t + y₀
      linarith
    rw [← upperDensity_image_add B y₀] at hB_pos
    exact hB_pos.trans_le (upperDensity_mono himg_sub)
  have hneg_shift : 0 < upperDensity (Set.Iic 0 ∩ A) := by
    let B : Set ℝ := Set.Iic (min 0 (-y₀)) ∩ recurrenceSet (χ.partialInvEulerProduct S) K (δ / 2)
    have hdiff_bdd :
        Bornology.IsBounded
          ((Set.Iic 0 ∩ recurrenceSet (χ.partialInvEulerProduct S) K (δ / 2)) \ B) := by
      refine (Metric.isBounded_Icc (min 0 (-y₀)) 0).subset ?_
      intro t ht
      refine ⟨?_, ht.1.1⟩
      by_contra hnot
      push Not at hnot
      exact ht.2 ⟨hnot.le, ht.1.2⟩
    have hB_pos : 0 < upperDensity B := pos_upperDensity_of_diff_isBounded hneg_rec hdiff_bdd
    have himg_sub : (· + y₀) '' B ⊆ Set.Iic 0 ∩ A := by
      rintro u ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨?_, hshift_sub ⟨t, ht2, rfl⟩⟩
      have : t ≤ -y₀ := ht1.trans (min_le_right 0 (-y₀))
      change t + y₀ ≤ 0
      linarith
    rw [← upperDensity_image_add B y₀] at hB_pos
    exact hB_pos.trans_le (upperDensity_mono himg_sub)
  exact ⟨(δ / 2)⁻¹, inv_pos.mpr (half_pos hδ), hpos_shift, hneg_shift⟩

/-- For any number field `F`, finite set `S` of places of `F`, Hecke character `χ` unramified at
all finite places of `S`, and choice of uniformizers `π` at those finite places, there exist a real
constant `N > 0` and a strictly increasing sequence `T : ℤ → ℝ` such that `T k > 0` for `k ≥ 0`,
`T k < 0` for `k < 0`, `|T k| → ∞` as `|k| → ∞`, each local factor
`1 - χ_v(π_v) N(v) ^ (-i T k)` is nonzero, and
`∏ v ∈ finitePlacesOf S, ‖1 - χ_v(π_v) N(v) ^ (-i T k)‖⁻¹ ≤ N` for all `k ∈ ℤ`. -/
theorem exists_monotone_seq_partialEulerProduct_le
    (S : Finset (Place F)) (χ : HeckeCharacter F)
    (hunram : ∀ v ∈ finitePlacesOf S, χ.conductorExponent v = 0)
    (π : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ)
    (hπ : ∀ v ∈ finitePlacesOf S,
      Valued.v ((π v : (v.adicCompletion F)ˣ) : v.adicCompletion F) = WithZero.exp (-1)) :
    ∃ (N : ℝ) (T : ℤ → ℝ),
      0 < N ∧
      (∀ k : ℤ, 0 ≤ k → 0 < T k) ∧
      (∀ k : ℤ, k < 0 → T k < 0) ∧
      StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      (∀ k : ℤ, ∀ v ∈ finitePlacesOf S,
        1 - (χ.finiteComponent v (π v) : ℂ) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (T k : ℂ))) ≠ 0) ∧
      ∀ k : ℤ,
        ∏ v ∈ finitePlacesOf S,
          ‖1 - (χ.finiteComponent v (π v) : ℂ) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (T k : ℂ)))‖⁻¹ ≤ N := by
  let Sf := finitePlacesOf S
  obtain ⟨N, hN, hpos_dens, hneg_dens⟩ :=
    exists_pos_upperDensity_norm_partialEulerProduct_le χ Sf
  let A : Set ℝ :=
    {t : ℝ | (∀ v ∈ Sf, χ.localInvEulerFactor v (Complex.I * (t : ℂ)) ≠ 0) ∧
      ∏ v ∈ Sf, ‖χ.localInvEulerFactor v (Complex.I * (t : ℂ))‖⁻¹ ≤ N}
  have hpos : ∀ M : ℝ, ∃ t ∈ A, M < t :=
    exists_gt_of_pos_upperDensity_inter_Ici hpos_dens
  have hneg : ∀ M : ℝ, ∃ t ∈ A, t < M :=
    exists_lt_of_pos_upperDensity_inter_Iic hneg_dens
  obtain ⟨T, hT_pos, hT_neg, hT_mono, hT_tendsto, hT_mem⟩ :=
    exists_twoSided_seq_of_pos_neg hpos hneg
  refine ⟨N, T, hN, hT_pos, hT_neg, hT_mono, hT_tendsto, ?_, ?_⟩
  · intro k v hv
    rw [← χ.localInvEulerFactor_eq_of_valued (hunram v hv) (hπ v hv)]
    exact (hT_mem k).1 v hv
  · intro k
    have hrew :
        ∏ v ∈ Sf,
          ‖1 - (χ.finiteComponent v (π v) : ℂ) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (T k : ℂ)))‖⁻¹ =
          ∏ v ∈ Sf, ‖χ.localInvEulerFactor v (Complex.I * (T k : ℂ))‖⁻¹ := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [← χ.localInvEulerFactor_eq_of_valued (hunram v hv) (hπ v hv)]
    rw [hrew]
    exact (hT_mem k).2

/-- Strengthened version of `exists_monotone_seq_partialEulerProduct_le` with `T 0 = 0` (so that
`T k ≥ 0` for `k ≥ 0` and `T k ≤ 0` for `k ≤ 0` simultaneously), under the sharp nonvanishing
condition at `s = 0` that `χ_v(π_v) ≠ 1` for every finite place `v ∈ finitePlacesOf S`. -/
theorem exists_monotone_seq_partialEulerProduct_le_zero_eq_zero
    (S : Finset (Place F)) (χ : HeckeCharacter F)
    (hunram : ∀ v ∈ finitePlacesOf S, χ.conductorExponent v = 0)
    (π : ∀ v : HeightOneSpectrum (𝓞 F), (v.adicCompletion F)ˣ)
    (hπ : ∀ v ∈ finitePlacesOf S,
      Valued.v ((π v : (v.adicCompletion F)ˣ) : v.adicCompletion F) = WithZero.exp (-1))
    (hne_one : ∀ v ∈ finitePlacesOf S, (χ.finiteComponent v (π v) : ℂ) ≠ 1) :
    ∃ (N : ℝ) (T : ℤ → ℝ),
      0 < N ∧
      T 0 = 0 ∧
      (∀ k : ℤ, 0 ≤ k → 0 ≤ T k) ∧
      (∀ k : ℤ, k ≤ 0 → T k ≤ 0) ∧
      StrictMono T ∧
      Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
      (∀ k : ℤ, ∀ v ∈ finitePlacesOf S,
        1 - (χ.finiteComponent v (π v) : ℂ) *
          (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (T k : ℂ))) ≠ 0) ∧
      ∀ k : ℤ,
        ∏ v ∈ finitePlacesOf S,
          ‖1 - (χ.finiteComponent v (π v) : ℂ) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (T k : ℂ)))‖⁻¹ ≤ N := by
  let Sf := finitePlacesOf S
  obtain ⟨N₀, hN₀, hpos_dens, hneg_dens⟩ :=
    exists_pos_upperDensity_norm_partialEulerProduct_le χ Sf
  let N : ℝ := max N₀ (∏ v ∈ Sf, ‖χ.localInvEulerFactor v 0‖⁻¹)
  have hN : 0 < N := hN₀.trans_le (le_max_left _ _)
  let A : Set ℝ :=
    {t : ℝ | (∀ v ∈ Sf, χ.localInvEulerFactor v (Complex.I * (t : ℂ)) ≠ 0) ∧
      ∏ v ∈ Sf, ‖χ.localInvEulerFactor v (Complex.I * (t : ℂ))‖⁻¹ ≤ N}
  have h0_mem : (0 : ℝ) ∈ A := by
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [Complex.ofReal_zero, mul_zero,
        χ.localInvEulerFactor_eq_of_valued (hunram v hv) (hπ v hv)]
      simpa [sub_eq_zero] using (hne_one v hv).symm
    · simp only [Complex.ofReal_zero, mul_zero]
      exact le_max_right _ _
  have hA_sup :
      {t : ℝ | (∀ v ∈ Sf, χ.localInvEulerFactor v (Complex.I * (t : ℂ)) ≠ 0) ∧
        ∏ v ∈ Sf, ‖χ.localInvEulerFactor v (Complex.I * (t : ℂ))‖⁻¹ ≤ N₀} ⊆ A :=
    fun _ ht ↦ ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  have hpos : ∀ M : ℝ, ∃ t ∈ A, M < t :=
    exists_gt_of_pos_upperDensity_inter_Ici
      (hpos_dens.trans_le (upperDensity_mono (Set.inter_subset_inter_right _ hA_sup)))
  have hneg : ∀ M : ℝ, ∃ t ∈ A, t < M :=
    exists_lt_of_pos_upperDensity_inter_Iic
      (hneg_dens.trans_le (upperDensity_mono (Set.inter_subset_inter_right _ hA_sup)))
  obtain ⟨T, hT0, hT_nonneg, hT_nonpos, hT_mono, hT_tendsto, hT_mem⟩ :=
    exists_twoSided_seq_zero_of_pos_neg h0_mem hpos hneg
  refine ⟨N, T, hN, hT0, hT_nonneg, hT_nonpos, hT_mono, hT_tendsto, ?_, ?_⟩
  · intro k v hv
    rw [← χ.localInvEulerFactor_eq_of_valued (hunram v hv) (hπ v hv)]
    exact (hT_mem k).1 v hv
  · intro k
    have hrew :
        ∏ v ∈ Sf,
          ‖1 - (χ.finiteComponent v (π v) : ℂ) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-(Complex.I * (T k : ℂ)))‖⁻¹ =
          ∏ v ∈ Sf, ‖χ.localInvEulerFactor v (Complex.I * (T k : ℂ))‖⁻¹ := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [← χ.localInvEulerFactor_eq_of_valued (hunram v hv) (hπ v hv)]
    rw [hrew]
    exact (hT_mem k).2

/-- Sharpness check for the `T 0 = 0` refinement: for the trivial Hecke character on any number
field `F` and any finite place `v`, the local inverse Euler factor vanishes at `s = 0`. -/
theorem localInvEulerFactor_one_zero (v : HeightOneSpectrum (𝓞 F)) :
    (1 : HeckeCharacter F).localInvEulerFactor v 0 = 0 := by
  simp [localInvEulerFactor_def]

end UnboundedBoundedEulerSequence

section IntendedDomainWitness

/-- Intended-domain non-vacuity witness on `ℚ`: for any finite place `v` of `ℚ` and the trivial
Hecke character `1 : HeckeCharacter ℚ`, `partialInvEulerProduct {v}` is both positively and
negatively strongly recurrent on the closed unit disc around `0`, and admits an unbounded strictly
increasing sequence of heights with uniformly bounded nonvanishing local Euler factor. -/
theorem rat_trivialCharacter_partialInvEulerProduct_strongRecurrence_witness
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsPosStronglyRecurrentOn ((1 : HeckeCharacter ℚ).partialInvEulerProduct {v})
        (Metric.closedBall (0 : ℂ) 1) ∧
      IsNegStronglyRecurrentOn ((1 : HeckeCharacter ℚ).partialInvEulerProduct {v})
        (Metric.closedBall (0 : ℂ) 1) ∧
      ∃ (N : ℝ) (T : ℤ → ℝ),
        0 < N ∧ StrictMono T ∧ Tendsto (fun k : ℤ ↦ |T k|) cofinite atTop ∧
          ∀ k : ℤ,
            (1 : HeckeCharacter ℚ).localInvEulerFactor v (Complex.I * (T k : ℂ)) ≠ 0 ∧
            ‖(1 : HeckeCharacter ℚ).localInvEulerFactor v (Complex.I * (T k : ℂ))‖⁻¹ ≤ N := by
  refine ⟨isPosStronglyRecurrentOn_partialInvEulerProduct (1 : HeckeCharacter ℚ) {v}
      (isCompact_closedBall 0 1),
    isNegStronglyRecurrentOn_partialInvEulerProduct (1 : HeckeCharacter ℚ) {v}
      (isCompact_closedBall 0 1), ?_⟩
  obtain ⟨N, hN, hpos_dens, hneg_dens⟩ :=
    exists_pos_upperDensity_norm_partialEulerProduct_le (1 : HeckeCharacter ℚ) {v}
  obtain ⟨T, _, _, hmono, htendsto, hmem⟩ :=
    exists_twoSided_seq_of_pos_neg
      (exists_gt_of_pos_upperDensity_inter_Ici hpos_dens)
      (exists_lt_of_pos_upperDensity_inter_Iic hneg_dens)
  refine ⟨N, T, hN, hmono, htendsto, fun k ↦ ?_⟩
  exact ⟨(hmem k).1 v (Finset.mem_singleton_self v), by simpa using (hmem k).2⟩

end IntendedDomainWitness

end LFunctions
