module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Repetition Property and Pointwise, Topological, Metric, and Global Repetition

This module develops the repetition property of sequences and discrete-time dynamical systems in
pseudometric and metric spaces, following Boshernitzan--Damanik (2008):

1. **Sequence repetition property (`PaperLib.Dynamics.HasRepetitionProperty`) and pointwise
   repetition locus (`PaperLib.Dynamics.pointwiseRepetitionSet`)**: definition, `_def`/`_iff`
   unfolding API, natural-number `1/k` characterization
   (`PaperLib.Dynamics.mem_pointwiseRepetitionSet_iff_nat`), and inclusion of periodic points
   (`PaperLib.Dynamics.periodicPts_subset_pointwiseRepetitionSet`).
2. **Metric independence on compact spaces**: invariance of
   `PaperLib.Dynamics.HasRepetitionProperty` under continuous maps and homeomorphisms from compact
   pseudometric spaces (`PaperLib.Dynamics.hasRepetitionProperty_comp_of_continuous`,
   `PaperLib.Dynamics.hasRepetitionProperty_of_homeomorph`), and equality of
   `PaperLib.Dynamics.pointwiseRepetitionSet` across any two pseudometric structures inducing the
   same compact topology (`PaperLib.Dynamics.pointwiseRepetitionSet_eq_of_isHomeomorph`,
   `PaperLib.Dynamics.pointwiseRepetitionSet_eq_of_metricSpace_eq_top`).
3. **Divergence of repetition periods**: divergence `q k → ∞` for nonperiodic points
   (`PaperLib.Dynamics.tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt` and
   existential form
   `PaperLib.Dynamics.exists_seq_tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt`),
   together with a sharpness witness at `0 : AddCircle (1 : ℝ)` under `id`.
4. **Topological $G_\delta$ property and forward invariance**: `IsGδ (pointwiseRepetitionSet T)`
   for continuous maps (`PaperLib.Dynamics.isGDelta_pointwiseRepetitionSet`), Borel measurability
   (`PaperLib.Dynamics.measurableSet_pointwiseRepetitionSet`), and forward invariance
   (`PaperLib.Dynamics.mapsTo_pointwiseRepetitionSet`).
5. **Global repetition properties (`TRP`, `MRP`, `GRP`) and consequences**:
   `PaperLib.Dynamics.HasTopologicalRepetition`, `PaperLib.Dynamics.HasMetricRepetition`,
   `PaperLib.Dynamics.HasGlobalRepetition`, residuality under `TRP`
   (`PaperLib.Dynamics.pointwiseRepetitionSet_mem_residual_of_hasTopologicalRepetition`), `TRP` and
   shifted orbit density from a dense orbit in `PRP(T)`
   (`PaperLib.Dynamics.hasTopologicalRepetition_of_mem_dense_orbit`,
   `PaperLib.Dynamics.denseRange_zpow_add_of_dense_orbit`), full measure under ergodicity and `MRP`
   (`PaperLib.Dynamics.measure_pointwiseRepetitionSet_eq_univ_of_hasMetricRepetition`), `GRP`/`TRP`
   for minimal isometries (`PaperLib.Dynamics.hasGlobalRepetition_of_isMinimal_of_isometry`,
   `PaperLib.Dynamics.hasTopologicalRepetition_of_isMinimal_of_isometry`), and concrete positive and
   negative witnesses on `AddCircle (1 : ℝ)` and `unitInterval`.

## Main definitions

- `PaperLib.Dynamics.HasRepetitionProperty`, `PaperLib.Dynamics.pointwiseRepetitionSet`,
  `PaperLib.Dynamics.HasTopologicalRepetition`, `PaperLib.Dynamics.HasMetricRepetition`,
  `PaperLib.Dynamics.HasGlobalRepetition`.

## Main results

- `PaperLib.Dynamics.mem_pointwiseRepetitionSet_iff_nat`,
  `PaperLib.Dynamics.periodicPts_subset_pointwiseRepetitionSet`.
- `PaperLib.Dynamics.hasRepetitionProperty_of_homeomorph`,
  `PaperLib.Dynamics.pointwiseRepetitionSet_eq_of_isHomeomorph`,
  `PaperLib.Dynamics.pointwiseRepetitionSet_eq_of_metricSpace_eq_top`.
- `PaperLib.Dynamics.tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt`,
  `PaperLib.Dynamics.exists_seq_tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt`,
  `PaperLib.Dynamics.not_tendsto_atTop_id_addCircle`.
- `PaperLib.Dynamics.isGDelta_pointwiseRepetitionSet`,
  `PaperLib.Dynamics.measurableSet_pointwiseRepetitionSet`,
  `PaperLib.Dynamics.mapsTo_pointwiseRepetitionSet`.
- `PaperLib.Dynamics.pointwiseRepetitionSet_mem_residual_of_hasTopologicalRepetition`,
  `PaperLib.Dynamics.hasTopologicalRepetition_of_mem_dense_orbit`,
  `PaperLib.Dynamics.denseRange_zpow_add_of_dense_orbit`,
  `PaperLib.Dynamics.measure_pointwiseRepetitionSet_eq_univ_of_hasMetricRepetition`,
  `PaperLib.Dynamics.hasGlobalRepetition_of_isMinimal_of_isometry`,
  `PaperLib.Dynamics.hasTopologicalRepetition_of_isMinimal_of_isometry`.
- `PaperLib.Dynamics.hasGlobalRepetition_id_addCircle`,
  `PaperLib.Dynamics.hasGlobalRepetition_add_half_addCircle`,
  `PaperLib.Dynamics.not_hasTopologicalRepetition_const_addCircle`,
  `PaperLib.Dynamics.pointwiseRepetitionSet_sq_unitInterval`,
  `PaperLib.Dynamics.not_hasTopologicalRepetition_sq_unitInterval`.

## References

- Michael D. Boshernitzan and David Damanik, *Generic Continuous Spectrum for Ergodic Schrödinger
  Operators*, Comm. Math. Phys. (2008), DOI `10.1007/s00220-008-0537-y`.
- David Damanik and Jake Fillman, *One-Dimensional Ergodic Schrödinger Operators*, Graduate Studies
  in Mathematics **221**, Amer. Math. Soc., Providence, RI (2022), ISBN `978-1-4704-6540-7`,
  DOI `10.1090/gsm/221`.
- Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York (1982), ISBN `978-0-387-95152-2`,
  DOI `10.1007/978-1-4612-5775-2`.
-/

public section

namespace PaperLib.Dynamics

open Filter Function MeasureTheory Set
open scoped Topology

private lemma isometry_iterate {Ω : Type*} [PseudoEMetricSpace Ω] {T : Ω → Ω}
    (hT : Isometry T) (n : ℕ) : Isometry T^[n] := by
  induction n with
  | zero => exact isometry_id
  | succ n ih => simpa only [iterate_succ] using ih.comp hT

/-! ### 1. Repetition Property and Pointwise Repetition Set -/

section RepetitionProperty

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- A sequence `ω : ℕ → Ω` in a pseudometric space has the **repetition property (RP)** if for
every `ε > 0` and `r > 0`, there exists a period `q > 0` such that `dist (ω n) (ω (n + q)) < ε`
for all `n ≤ r * q`. -/
@[expose]
def HasRepetitionProperty (ω : ℕ → Ω) : Prop :=
  ∀ ε > 0, ∀ r : ℕ, 0 < r → ∃ q : ℕ, 0 < q ∧ ∀ n ≤ r * q, dist (ω n) (ω (n + q)) < ε

/-- Definitional unfolding of `PaperLib.Dynamics.HasRepetitionProperty`. -/
theorem hasRepetitionProperty_def (ω : ℕ → Ω) :
    HasRepetitionProperty ω =
      (∀ ε > 0, ∀ r : ℕ, 0 < r → ∃ q : ℕ, 0 < q ∧ ∀ n ≤ r * q, dist (ω n) (ω (n + q)) < ε) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.HasRepetitionProperty`. -/
@[grind =]
theorem hasRepetitionProperty_iff {ω : ℕ → Ω} :
    HasRepetitionProperty ω ↔
      ∀ ε > 0, ∀ r : ℕ, 0 < r → ∃ q : ℕ, 0 < q ∧ ∀ n ≤ r * q, dist (ω n) (ω (n + q)) < ε :=
  Iff.rfl

/-- Natural-number `1/k` characterization of `PaperLib.Dynamics.HasRepetitionProperty`. -/
theorem hasRepetitionProperty_iff_nat {ω : ℕ → Ω} :
    HasRepetitionProperty ω ↔
      ∀ k : ℕ, 0 < k → ∃ q : ℕ, 0 < q ∧ ∀ n ≤ k * q, dist (ω n) (ω (n + q)) < (k : ℝ)⁻¹ := by
  constructor
  · intro hω k hk
    exact hω (k : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hk)) k hk
  · intro h ε hε r hr
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    let k : ℕ := max r (m + 1)
    have hk_pos : 0 < k := lt_of_lt_of_le (Nat.succ_pos m) (le_max_right r (m + 1))
    have hrk : r ≤ k := le_max_left r (m + 1)
    have hmk : m + 1 ≤ k := le_max_right r (m + 1)
    have hk_inv : (k : ℝ)⁻¹ < ε := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hcast : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
      have hle : (k : ℝ)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := (inv_le_inv₀ (by positivity) hm_pos).mpr hcast
      rw [one_div] at hm
      exact hle.trans_lt hm
    obtain ⟨q, hq_pos, hq⟩ := h k hk_pos
    refine ⟨q, hq_pos, fun n hn ↦ ?_⟩
    have hnk : n ≤ k * q := hn.trans (Nat.mul_le_mul_right q hrk)
    exact (hq n hnk).trans hk_inv

/-- The repetition property is preserved by shifting a sequence by one step. -/
theorem HasRepetitionProperty.shift {ω : ℕ → Ω} (hω : HasRepetitionProperty ω) :
    HasRepetitionProperty (fun n : ℕ ↦ ω (n + 1)) := by
  intro ε hε r _
  obtain ⟨q, hq_pos, hq⟩ := hω ε hε (r + 1) (Nat.succ_pos r)
  refine ⟨q, hq_pos, fun n hn ↦ ?_⟩
  have hn1 : n + 1 ≤ (r + 1) * q := by
    calc
      n + 1 ≤ r * q + 1 := Nat.add_le_add_right hn 1
      _ ≤ r * q + q := Nat.add_le_add_left hq_pos _
      _ = (r + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
  simpa only [Nat.add_right_comm] using hq (n + 1) hn1

/-- The **pointwise repetition set** `PRP(T)` of `T : Ω → Ω`: the set of points whose forward
orbit `n ↦ T^[n] ω` satisfies `PaperLib.Dynamics.HasRepetitionProperty`. -/
@[expose]
def pointwiseRepetitionSet (T : Ω → Ω) : Set Ω :=
  {ω | HasRepetitionProperty (fun n : ℕ ↦ T^[n] ω)}

/-- Definitional unfolding of `PaperLib.Dynamics.pointwiseRepetitionSet`. -/
theorem pointwiseRepetitionSet_def (T : Ω → Ω) :
    pointwiseRepetitionSet T = {ω | HasRepetitionProperty (fun n : ℕ ↦ T^[n] ω)} :=
  rfl

/-- Membership characterization for `PaperLib.Dynamics.pointwiseRepetitionSet`. -/
@[simp, grind =]
theorem mem_pointwiseRepetitionSet_iff {T : Ω → Ω} {ω : Ω} :
    ω ∈ pointwiseRepetitionSet T ↔ HasRepetitionProperty (fun n : ℕ ↦ T^[n] ω) :=
  Iff.rfl

/-- Natural-number `1/k` characterization of membership in
`PaperLib.Dynamics.pointwiseRepetitionSet`. -/
theorem mem_pointwiseRepetitionSet_iff_nat {T : Ω → Ω} {ω : Ω} :
    ω ∈ pointwiseRepetitionSet T ↔
      ∀ k : ℕ, 0 < k →
        ∃ q : ℕ, 0 < q ∧ ∀ n ≤ k * q, dist (T^[n] ω) (T^[n + q] ω) < (k : ℝ)⁻¹ :=
  hasRepetitionProperty_iff_nat

/-- Every periodic point of positive period belongs to
`PaperLib.Dynamics.pointwiseRepetitionSet T`. -/
theorem mem_pointwiseRepetitionSet_of_isPeriodicPt {T : Ω → Ω} {ω : Ω} {q : ℕ}
    (hq : 0 < q) (hper : IsPeriodicPt T q ω) : ω ∈ pointwiseRepetitionSet T := by
  intro ε hε r _
  refine ⟨q, hq, fun n _ ↦ ?_⟩
  have hiter : T^[n + q] ω = T^[n] ω := by
    rw [iterate_add_apply, hper.eq]
  simpa only [hiter, dist_self] using hε

/-- Every periodic point belongs to `PaperLib.Dynamics.pointwiseRepetitionSet T`. -/
theorem periodicPts_subset_pointwiseRepetitionSet (T : Ω → Ω) :
    periodicPts T ⊆ pointwiseRepetitionSet T := by
  rintro ω ⟨q, hq, hper⟩
  exact mem_pointwiseRepetitionSet_of_isPeriodicPt hq hper

end RepetitionProperty

/-! ### 2. Metric Independence on Compact Spaces -/

section MetricIndependence

/-- Pushing forward a sequence with the repetition property along a continuous map from a compact
pseudometric space preserves `PaperLib.Dynamics.HasRepetitionProperty`. -/
theorem hasRepetitionProperty_comp_of_continuous {Ω₁ Ω₂ : Type*}
    [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] [CompactSpace Ω₁]
    {f : Ω₁ → Ω₂} (hf : Continuous f) {ω : ℕ → Ω₁} (hω : HasRepetitionProperty ω) :
    HasRepetitionProperty (f ∘ ω) := by
  intro ε hε r hr
  have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  obtain ⟨q, hq_pos, hq⟩ := hω δ hδ r hr
  exact ⟨q, hq_pos, fun n hn ↦ hδ_map (hq n hn)⟩

/-- Homeomorphisms between compact pseudometric spaces preserve
`PaperLib.Dynamics.HasRepetitionProperty`. -/
theorem hasRepetitionProperty_of_homeomorph {Ω₁ Ω₂ : Type*}
    [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] [CompactSpace Ω₁]
    (e : Ω₁ ≃ₜ Ω₂) {ω : ℕ → Ω₁} (hω : HasRepetitionProperty ω) :
    HasRepetitionProperty (e ∘ ω) :=
  hasRepetitionProperty_comp_of_continuous e.continuous hω

/-- Equivalence of `PaperLib.Dynamics.HasRepetitionProperty` under composition with a
homeomorphism from a compact pseudometric space. -/
theorem hasRepetitionProperty_homeomorph_iff {Ω₁ Ω₂ : Type*}
    [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] [CompactSpace Ω₁]
    (e : Ω₁ ≃ₜ Ω₂) (ω : ℕ → Ω₁) :
    HasRepetitionProperty (e ∘ ω) ↔ HasRepetitionProperty ω := by
  have hc2 : CompactSpace Ω₂ := Homeomorph.compactSpace e
  constructor
  · intro heω
    have hback := hasRepetitionProperty_of_homeomorph e.symm heω
    have hcomp : e.symm ∘ (e ∘ ω) = ω := by
      ext n
      simp
    rwa [hcomp] at hback
  · exact hasRepetitionProperty_of_homeomorph e

/-- Conjugating a self-map by a homeomorphism between compact pseudometric spaces sends
`PaperLib.Dynamics.pointwiseRepetitionSet` onto `PaperLib.Dynamics.pointwiseRepetitionSet`. -/
theorem image_pointwiseRepetitionSet_of_homeomorph {Ω₁ Ω₂ : Type*}
    [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] [CompactSpace Ω₁]
    (e : Ω₁ ≃ₜ Ω₂) {T₁ : Ω₁ → Ω₁} {T₂ : Ω₂ → Ω₂} (hsem : Semiconj e T₁ T₂) :
    e '' pointwiseRepetitionSet T₁ = pointwiseRepetitionSet T₂ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨x', hx', hxx'⟩
    have hxeq : x' = x := e.injective hxx'
    rw [hxeq] at hx'
    rw [mem_pointwiseRepetitionSet_iff]
    have hfun : (fun n : ℕ ↦ T₂^[n] (e x)) = e ∘ (fun n : ℕ ↦ T₁^[n] x) := by
      ext n
      exact (hsem.iterate_right n x).symm
    rw [hfun]
    exact hasRepetitionProperty_of_homeomorph e hx'
  · intro hy
    refine ⟨x, ?_, rfl⟩
    rw [mem_pointwiseRepetitionSet_iff, ← hasRepetitionProperty_homeomorph_iff e]
    have hfun : e ∘ (fun n : ℕ ↦ T₁^[n] x) = fun n : ℕ ↦ T₂^[n] (e x) := by
      ext n
      exact hsem.iterate_right n x
    rwa [hfun]

/-- Two pseudometric structures on `Ω` for which `id` is a compact homeomorphism induce the exact
same `PaperLib.Dynamics.pointwiseRepetitionSet T`. -/
theorem pointwiseRepetitionSet_eq_of_isHomeomorph {Ω : Type*}
    (m₁ m₂ : PseudoMetricSpace Ω)
    (hc : @CompactSpace Ω m₁.toUniformSpace.toTopologicalSpace)
    (hid : @IsHomeomorph Ω Ω m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id)
    (T : Ω → Ω) :
    @pointwiseRepetitionSet Ω m₁ T = @pointwiseRepetitionSet Ω m₂ T := by
  let e : @Homeomorph Ω Ω m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace :=
    @IsHomeomorph.homeomorph Ω Ω m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id hid
  have himg := @image_pointwiseRepetitionSet_of_homeomorph Ω Ω m₁ m₂ hc e T T (fun _ ↦ rfl)
  simpa only [e, IsHomeomorph.homeomorph_apply, id_eq, Set.image_id'] using himg

/-- Two pseudometric structures on `Ω` inducing the same compact topology yield the exact same
`PaperLib.Dynamics.pointwiseRepetitionSet T`. -/
theorem pointwiseRepetitionSet_eq_of_metricSpace_eq_top {Ω : Type*}
    (m₁ m₂ : PseudoMetricSpace Ω)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Ω m₁.toUniformSpace.toTopologicalSpace)
    (T : Ω → Ω) :
    @pointwiseRepetitionSet Ω m₁ T = @pointwiseRepetitionSet Ω m₂ T := by
  have hid : @IsHomeomorph Ω Ω m₁.toUniformSpace.toTopologicalSpace
      m₂.toUniformSpace.toTopologicalSpace id := by
    rw [htop]
    exact @IsHomeomorph.id Ω m₂.toUniformSpace.toTopologicalSpace
  exact pointwiseRepetitionSet_eq_of_isHomeomorph m₁ m₂ hc hid T

end MetricIndependence

/-! ### 3. Divergence of Repetition Periods for Nonperiodic Points -/

section Divergence

/-- If `ω` is not periodic under `T` (`∀ q > 0, T^[q] ω ≠ ω`) in a metric space and `q : ℕ → ℕ`
gives positive approximate repetition periods with `dist (T^[n] ω) (T^[n + q k] ω) < (k : ℝ)⁻¹`
for `n ≤ r * q k`, then `q k → ∞`. (This holds for all `r : ℕ`, using only `n = 0`; see
`PaperLib.Dynamics.exists_seq_tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt` for
the existence of such a sequence from `ω ∈ pointwiseRepetitionSet T` and `0 < r`.) -/
theorem tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt
    {Ω : Type*} [MetricSpace Ω] {T : Ω → Ω} {ω : Ω}
    (hper : ∀ q : ℕ, 0 < q → T^[q] ω ≠ ω) (r : ℕ) {q : ℕ → ℕ}
    (hq : ∀ k ≥ 1, 0 < q k ∧ ∀ n ≤ r * q k, dist (T^[n] ω) (T^[n + q k] ω) < (k : ℝ)⁻¹) :
    Tendsto q atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  by_cases hb : b ≤ 1
  · refine ⟨1, fun k hk ↦ ?_⟩
    exact le_trans hb (hq k hk).1
  · have hb1 : 1 < b := Nat.lt_of_not_ge hb
    let S : Finset ℕ := Finset.Ico 1 b
    have hS : S.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hb1⟩⟩
    let δ : ℝ := S.inf' hS (fun j ↦ dist ω (T^[j] ω))
    have hδ_pos : 0 < δ := by
      refine (Finset.lt_inf'_iff hS).mpr fun j hj ↦ ?_
      have hj_pos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hj).1
      exact dist_pos.mpr (hper j hj_pos).symm
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨m + 1, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := le_trans (Nat.succ_pos m) hk
    obtain ⟨hq_pos, hq_dist⟩ := hq k hk1
    have hdist0 : dist ω (T^[q k] ω) < (k : ℝ)⁻¹ := by
      simpa only [iterate_zero, id_eq, zero_add] using hq_dist 0 (Nat.zero_le _)
    have hk_inv : (k : ℝ)⁻¹ < δ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hcast : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      have hle : (k : ℝ)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ := (inv_le_inv₀ (by positivity) hm_pos).mpr hcast
      rw [one_div] at hm
      exact hle.trans_lt hm
    by_contra hlt
    have hqb : q k < b := Nat.lt_of_not_ge hlt
    have hmem : q k ∈ S := Finset.mem_Ico.mpr ⟨hq_pos, hqb⟩
    have hle_dist : δ ≤ dist ω (T^[q k] ω) := Finset.inf'_le (fun j ↦ dist ω (T^[j] ω)) hmem
    linarith [hdist0.trans hk_inv]

/-- For any nonperiodic point `ω ∈ pointwiseRepetitionSet T` and any `r > 0`, there exists a
sequence `q : ℕ → ℕ` of positive repetition periods for `1/k` over `0 ≤ n ≤ r * q k` such that
`q k → ∞`. -/
theorem exists_seq_tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt
    {Ω : Type*} [MetricSpace Ω] {T : Ω → Ω} {ω : Ω}
    (hω : ω ∈ pointwiseRepetitionSet T) (hper : ∀ q : ℕ, 0 < q → T^[q] ω ≠ ω)
    {r : ℕ} (hr : 0 < r) :
    ∃ q : ℕ → ℕ,
      (∀ k ≥ 1, 0 < q k ∧ ∀ n ≤ r * q k, dist (T^[n] ω) (T^[n + q k] ω) < (k : ℝ)⁻¹) ∧
        Tendsto q atTop atTop := by
  have hex : ∀ k : ℕ, ∃ q : ℕ,
      1 ≤ k → 0 < q ∧ ∀ n ≤ r * q, dist (T^[n] ω) (T^[n + q] ω) < (k : ℝ)⁻¹ := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨q, hq_pos, hq⟩ := hω (k : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hk)) r hr
      exact ⟨q, fun _ ↦ ⟨hq_pos, hq⟩⟩
    · exact ⟨1, fun hk1 ↦ absurd hk1 hk⟩
  choose q hq using hex
  exact ⟨q, hq, tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt hper r hq⟩

end Divergence

/-! ### 4. Topological `Gδ` Property and Forward Invariance -/

section GDeltaAndInvariance

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- For a continuous map `T : Ω → Ω` on a pseudometric space,
`PaperLib.Dynamics.pointwiseRepetitionSet T` is a $G_\delta$ set. -/
theorem isGDelta_pointwiseRepetitionSet {T : Ω → Ω} (hT : Continuous T) :
    IsGδ (pointwiseRepetitionSet T) := by
  let U : ℕ → ℕ → Set Ω := fun k q ↦
    ⋂ n ∈ Finset.range (k * q + 1), {ω : Ω | dist (T^[n] ω) (T^[n + q] ω) < (k : ℝ)⁻¹}
  have hU_open : ∀ k q : ℕ, IsOpen (U k q) := fun k q ↦ by
    refine isOpen_biInter_finset fun n _ ↦ ?_
    exact isOpen_Iio.preimage ((hT.iterate n).dist (hT.iterate (n + q)))
  let V : ℕ → Set Ω := fun k ↦ ⋂ (_ : 0 < k), ⋃ q : ℕ, ⋃ (_ : 0 < q), U k q
  have hV_open : ∀ k : ℕ, IsOpen (V k) := fun k ↦ by
    by_cases hk : 0 < k
    · simp only [V, hk, iInter_true]
      exact isOpen_iUnion fun q ↦ isOpen_iUnion fun _ ↦ hU_open k q
    · simp only [V, hk, iInter_of_empty, isOpen_univ]
  have hEq : pointwiseRepetitionSet T = ⋂ k : ℕ, V k := by
    ext ω
    rw [mem_pointwiseRepetitionSet_iff_nat, Set.mem_iInter]
    refine forall_congr' fun k ↦ ?_
    simp only [V, U, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      Set.mem_ofPred_eq, exists_prop]
  rw [hEq]
  exact IsGδ.iInter_of_isOpen hV_open

/-- For a continuous map `T : Ω → Ω` on a pseudometric space with open sets measurable,
`PaperLib.Dynamics.pointwiseRepetitionSet T` is measurable. -/
theorem measurableSet_pointwiseRepetitionSet [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {T : Ω → Ω} (hT : Continuous T) : MeasurableSet (pointwiseRepetitionSet T) :=
  (isGDelta_pointwiseRepetitionSet hT).measurableSet

/-- `PaperLib.Dynamics.pointwiseRepetitionSet T` is forward invariant under `T`. -/
theorem mapsTo_pointwiseRepetitionSet (T : Ω → Ω) :
    MapsTo T (pointwiseRepetitionSet T) (pointwiseRepetitionSet T) := by
  intro ω hω
  rw [mem_pointwiseRepetitionSet_iff] at hω ⊢
  simpa only [← iterate_succ_apply] using hω.shift

/-- Every forward iterate of a point in `PaperLib.Dynamics.pointwiseRepetitionSet T` remains in
`PaperLib.Dynamics.pointwiseRepetitionSet T`. -/
theorem iterate_mem_pointwiseRepetitionSet {T : Ω → Ω} {ω : Ω}
    (hω : ω ∈ pointwiseRepetitionSet T) (n : ℕ) : T^[n] ω ∈ pointwiseRepetitionSet T :=
  (mapsTo_pointwiseRepetitionSet T).iterate n hω

end GDeltaAndInvariance

/-! ### 5. Topological, Metric, and Global Repetition Properties -/

section GlobalRepetition

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- A map `T : Ω → Ω` satisfies the **topological repetition property (TRP)** if
`PaperLib.Dynamics.pointwiseRepetitionSet T` is dense in `Ω`. -/
@[expose]
def HasTopologicalRepetition (T : Ω → Ω) : Prop :=
  Dense (pointwiseRepetitionSet T)

/-- Definitional unfolding of `PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_def (T : Ω → Ω) :
    HasTopologicalRepetition T = Dense (pointwiseRepetitionSet T) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.HasTopologicalRepetition`. -/
@[grind =]
theorem hasTopologicalRepetition_iff {T : Ω → Ω} :
    HasTopologicalRepetition T ↔ Dense (pointwiseRepetitionSet T) :=
  Iff.rfl

/-- A map `T : Ω → Ω` satisfies the **metric repetition property (MRP)** with respect to a measure
`μ` if `0 < μ (pointwiseRepetitionSet T)`. -/
@[expose]
def HasMetricRepetition [MeasurableSpace Ω] (T : Ω → Ω) (μ : Measure Ω) : Prop :=
  0 < μ (pointwiseRepetitionSet T)

/-- Definitional unfolding of `PaperLib.Dynamics.HasMetricRepetition`. -/
theorem hasMetricRepetition_def [MeasurableSpace Ω] (T : Ω → Ω) (μ : Measure Ω) :
    HasMetricRepetition T μ = (0 < μ (pointwiseRepetitionSet T)) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.HasMetricRepetition`. -/
@[grind =]
theorem hasMetricRepetition_iff [MeasurableSpace Ω] {T : Ω → Ω} {μ : Measure Ω} :
    HasMetricRepetition T μ ↔ 0 < μ (pointwiseRepetitionSet T) :=
  Iff.rfl

/-- A map `T : Ω → Ω` satisfies the **global repetition property (GRP)** if
`PaperLib.Dynamics.pointwiseRepetitionSet T = Set.univ`. -/
@[expose]
def HasGlobalRepetition (T : Ω → Ω) : Prop :=
  pointwiseRepetitionSet T = Set.univ

/-- Definitional unfolding of `PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_def (T : Ω → Ω) :
    HasGlobalRepetition T = (pointwiseRepetitionSet T = Set.univ) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.HasGlobalRepetition`. -/
@[grind =]
theorem hasGlobalRepetition_iff {T : Ω → Ω} :
    HasGlobalRepetition T ↔ pointwiseRepetitionSet T = Set.univ :=
  Iff.rfl

/-- Global repetition implies topological repetition. -/
theorem HasGlobalRepetition.hasTopologicalRepetition {T : Ω → Ω} (h : HasGlobalRepetition T) :
    HasTopologicalRepetition T := by
  rw [hasTopologicalRepetition_iff, h]
  exact dense_univ

/-- Global repetition implies metric repetition for any nonzero measure. -/
theorem HasGlobalRepetition.hasMetricRepetition [MeasurableSpace Ω] {T : Ω → Ω}
    {μ : Measure Ω} [NeZero μ] (h : HasGlobalRepetition T) : HasMetricRepetition T μ := by
  rw [hasMetricRepetition_iff, h]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))

/-- For a continuous map `T` satisfying `TRP`, `PaperLib.Dynamics.pointwiseRepetitionSet T` is
residual in `Ω`. -/
theorem pointwiseRepetitionSet_mem_residual_of_hasTopologicalRepetition {T : Ω → Ω}
    (hT : Continuous T) (htrp : HasTopologicalRepetition T) :
    pointwiseRepetitionSet T ∈ residual Ω :=
  residual_of_dense_Gδ (isGDelta_pointwiseRepetitionSet hT) htrp

/-- If a point `α ∈ pointwiseRepetitionSet T` has a dense forward orbit, then `T` satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_of_mem_dense_orbit {T : Ω → Ω} {α : Ω}
    (hα : α ∈ pointwiseRepetitionSet T) (hd : DenseRange (fun n : ℕ ↦ T^[n] α)) :
    HasTopologicalRepetition T := by
  refine hd.mono ?_
  rintro _ ⟨n, rfl⟩
  exact iterate_mem_pointwiseRepetitionSet hα n

/-- On a Borel/open-measurable finite measure space, if `T` is continuous, ergodic for `μ`, and
satisfies `PaperLib.Dynamics.HasMetricRepetition T μ`, then
`PaperLib.Dynamics.pointwiseRepetitionSet T` has full measure `μ Set.univ`. -/
theorem measure_pointwiseRepetitionSet_eq_univ_of_hasMetricRepetition [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {T : Ω → Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hT : Continuous T) (hErg : Ergodic T μ) (hmrp : HasMetricRepetition T μ) :
    μ (pointwiseRepetitionSet T) = μ Set.univ := by
  have hm : MeasurableSet (pointwiseRepetitionSet T) := measurableSet_pointwiseRepetitionSet hT
  have hsub : pointwiseRepetitionSet T ⊆ T ⁻¹' pointwiseRepetitionSet T :=
    (mapsTo_pointwiseRepetitionSet T).subset_preimage
  rcases hErg.ae_empty_or_univ_of_ae_le_preimage hm.nullMeasurableSet hsub.eventuallySubset with
    h0 | h1
  · have hzero : μ (pointwiseRepetitionSet T) = 0 := by simpa using measure_congr h0
    exact absurd hzero (ne_of_gt hmrp)
  · exact measure_congr h1

/-- Every isometry with dense forward orbits on a pseudometric space satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_of_isMinimal_of_isometry {T : Ω → Ω} (hiso : Isometry T)
    (hmin : ∀ ω : Ω, DenseRange (fun n : ℕ ↦ T^[n] ω)) : HasGlobalRepetition T := by
  rw [hasGlobalRepetition_iff, Set.eq_univ_iff_forall]
  intro ω ε hε r _
  obtain ⟨m, hm⟩ :=
    (hmin (T ω)).exists_mem_open Metric.isOpen_ball ⟨ω, Metric.mem_ball_self hε⟩
  refine ⟨m + 1, Nat.succ_pos m, fun n _ ↦ ?_⟩
  have hdist : dist ω (T^[m + 1] ω) < ε := by
    rw [dist_comm]
    simpa only [iterate_succ_apply] using Metric.mem_ball.mp hm
  dsimp only
  rwa [iterate_add_apply, (isometry_iterate hiso n).dist_eq]

/-- Every isometry with dense forward orbits on a pseudometric space satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_of_isMinimal_of_isometry {T : Ω → Ω} (hiso : Isometry T)
    (hmin : ∀ ω : Ω, DenseRange (fun n : ℕ ↦ T^[n] ω)) : HasTopologicalRepetition T :=
  (hasGlobalRepetition_of_isMinimal_of_isometry hiso hmin).hasTopologicalRepetition

end GlobalRepetition

section ShiftedOrbitDensity

/-- If `α ∈ pointwiseRepetitionSet T` in a metric space has a dense forward orbit, then every
shifted forward orbit `j ↦ T^[m + j] α` (`m : ℕ`) is also dense. -/
theorem denseRange_add_nat_of_dense_orbit {Ω : Type*} [MetricSpace Ω] {T : Ω → Ω} {α : Ω}
    (hα : α ∈ pointwiseRepetitionSet T) (hd : DenseRange (fun n : ℕ ↦ T^[n] α)) (m : ℕ) :
    DenseRange (fun j : ℕ ↦ T^[m + j] α) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa only [zero_add] using hd
  rw [DenseRange, dense_iff_inter_open]
  intro U hUo hUne
  let A : Set Ω := (fun k : ℕ ↦ T^[k] α) '' (Finset.range m : Set ℕ)
  by_cases hdiff : (U \ A).Nonempty
  · have hA_closed : IsClosed A := ((Finset.range m).finite_toSet.image _).isClosed
    obtain ⟨n, hnU, hnA⟩ := hd.exists_mem_open (hUo.sdiff hA_closed) hdiff
    have hmn : m ≤ n := by
      by_contra hlt
      exact hnA ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt)), rfl⟩
    refine ⟨T^[n] α, hnU, n - m, ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel' hmn]
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hdiff
    obtain ⟨x, hxU⟩ := hUne
    obtain ⟨k, hk_mem, hkx⟩ := hdiff hxU
    have hkm : k < m := Finset.mem_range.mp (Finset.mem_coe.mp hk_mem)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    obtain ⟨p, hp_pos, hp⟩ := hα (ε / (m : ℝ)) (div_pos hε hm_pos) (2 * m) (by positivity)
    have hsum_dist : dist (T^[k] α) (T^[k + m * p] α) < ε := by
      have hpoly : dist (T^[k] α) (T^[k + m * p] α) ≤
          ∑ i ∈ Finset.range m, dist (T^[k + i * p] α) (T^[k + (i + 1) * p] α) := by
        simpa only [zero_mul, add_zero] using
          dist_le_range_sum_dist (fun i : ℕ ↦ T^[k + i * p] α) m
      have hlt_sum :
          (∑ i ∈ Finset.range m, dist (T^[k + i * p] α) (T^[k + (i + 1) * p] α)) <
            ∑ _i ∈ Finset.range m, (ε / (m : ℝ)) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne') fun i hi ↦ ?_
        have him : i < m := Finset.mem_range.mp hi
        have hle : k + i * p ≤ 2 * m * p := by
          have hk_le : k ≤ m * p :=
            le_trans hkm.le (Nat.le_mul_of_pos_right m hp_pos)
          have hip_le : i * p ≤ m * p := Nat.mul_le_mul_right p him.le
          linarith
        have hstep := hp (k + i * p) hle
        simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using hstep
      have hconst : (∑ _i ∈ Finset.range m, (ε / (m : ℝ))) = ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
      exact (hpoly.trans_lt hlt_sum).trans_eq hconst
    have hmem_U : T^[k + m * p] α ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_comm, ← hkx]
      exact hsum_dist
    have hmkp : m ≤ k + m * p :=
      le_trans (Nat.le_mul_of_pos_right m hp_pos) (Nat.le_add_left _ _)
    refine ⟨T^[k + m * p] α, hmem_U, k + m * p - m, ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel' hmkp]

/-- If `T : Ω ≃ₜ Ω` is a homeomorphism of a metric space and `α ∈ pointwiseRepetitionSet T` has
a dense forward orbit, then for every `q : ℤ`, the shifted orbit
`j ↦ (T.toEquiv ^ (q + (j : ℤ))) α` is dense in `Ω`. -/
theorem denseRange_zpow_add_of_dense_orbit {Ω : Type*} [MetricSpace Ω] (T : Ω ≃ₜ Ω) {α : Ω}
    (hα : α ∈ pointwiseRepetitionSet T) (hd : DenseRange (fun n : ℕ ↦ T^[n] α)) (q : ℤ) :
    DenseRange (fun j : ℕ ↦ (T.toEquiv ^ (q + (j : ℤ))) α) := by
  by_cases hq : 0 ≤ q
  · have hcast : ((q.toNat : ℕ) : ℤ) = q := Int.toNat_of_nonneg hq
    have hfun : (fun j : ℕ ↦ (T.toEquiv ^ (q + (j : ℤ))) α) =
        (fun j : ℕ ↦ T^[q.toNat + j] α) := by
      ext j
      conv_lhs => rw [← hcast, ← Nat.cast_add, zpow_natCast]
      rw [Equiv.Perm.coe_pow]
      rfl
    rw [hfun]
    exact denseRange_add_nat_of_dense_orbit hα hd q.toNat
  · have hneg : 0 ≤ -q := by omega
    let m : ℕ := (-q).toNat
    have hm_cast : (m : ℤ) = -q := Int.toNat_of_nonneg hneg
    refine hd.mono ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨n + m, ?_⟩
    have hidx : q + ((n + m : ℕ) : ℤ) = (n : ℤ) := by
      rw [Nat.cast_add, hm_cast]
      abel
    dsimp only
    rw [hidx, zpow_natCast, Equiv.Perm.coe_pow]
    rfl

end ShiftedOrbitDensity

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Any map for which every point is periodic of a common positive period `p > 0` satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_of_forall_isPeriodicPt {Ω : Type*} [PseudoMetricSpace Ω]
    {T : Ω → Ω} {p : ℕ} (hp : 0 < p) (hper : ∀ ω : Ω, IsPeriodicPt T p ω) :
    HasGlobalRepetition T := by
  rw [hasGlobalRepetition_iff, Set.eq_univ_iff_forall]
  intro ω
  exact mem_pointwiseRepetitionSet_of_isPeriodicPt hp (hper ω)

/-- The identity map on any pseudometric space satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_id {Ω : Type*} [PseudoMetricSpace Ω] :
    HasGlobalRepetition (id : Ω → Ω) :=
  hasGlobalRepetition_of_forall_isPeriodicPt Nat.zero_lt_one (fun ω ↦ is_periodic_id 1 ω)

/-- The identity map on any pseudometric space satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_id {Ω : Type*} [PseudoMetricSpace Ω] :
    HasTopologicalRepetition (id : Ω → Ω) :=
  hasGlobalRepetition_id.hasTopologicalRepetition

/-- For a constant map on a metric space, the pointwise repetition set is the singleton of the
target value. -/
theorem pointwiseRepetitionSet_const {Ω : Type*} [MetricSpace Ω] (c : Ω) :
    pointwiseRepetitionSet (Function.const Ω c) = {c} := by
  ext ω
  constructor
  · intro hω
    by_contra hne
    have hpos : 0 < dist ω c := dist_pos.mpr hne
    obtain ⟨q, hq_pos, hq⟩ := hω (dist ω c) hpos 1 Nat.zero_lt_one
    have h0 := hq 0 (Nat.zero_le _)
    have hiter : (Function.const Ω c)^[q] ω = c := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
      simp [iterate_succ_apply']
    dsimp only at h0
    rw [iterate_zero, id_eq, zero_add, hiter] at h0
    exact lt_irrefl _ h0
  · rintro rfl
    exact mem_pointwiseRepetitionSet_of_isPeriodicPt Nat.zero_lt_one rfl

/-- The identity map on `AddCircle (1 : ℝ)` satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_id_addCircle :
    HasGlobalRepetition (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) :=
  hasGlobalRepetition_id

/-- The identity map on `AddCircle (1 : ℝ)` satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_id_addCircle :
    HasTopologicalRepetition (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) :=
  hasTopologicalRepetition_id

/-- The half-rotation `x ↦ x + [1/2]` on `AddCircle (1 : ℝ)` satisfies
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem hasGlobalRepetition_add_half_addCircle :
    HasGlobalRepetition (fun x : AddCircle (1 : ℝ) ↦ x + ((2⁻¹ : ℝ) : AddCircle (1 : ℝ))) := by
  refine hasGlobalRepetition_of_forall_isPeriodicPt (p := 2) (by decide) fun ω ↦ ?_
  change (ω + ((2⁻¹ : ℝ) : AddCircle (1 : ℝ))) + ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = ω
  rw [add_assoc, ← AddCircle.coe_add]
  have h1 : ((2⁻¹ + 2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    norm_num [AddCircle.coe_period]
  rw [h1, add_zero]

/-- The half-rotation `x ↦ x + [1/2]` on `AddCircle (1 : ℝ)` satisfies
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem hasTopologicalRepetition_add_half_addCircle :
    HasTopologicalRepetition
      (fun x : AddCircle (1 : ℝ) ↦ x + ((2⁻¹ : ℝ) : AddCircle (1 : ℝ))) :=
  hasGlobalRepetition_add_half_addCircle.hasTopologicalRepetition

/-- Sharpness witness for
`PaperLib.Dynamics.tendsto_atTop_of_mem_pointwiseRepetitionSet_of_not_isPeriodicPt`:
at the fixed point `0 : AddCircle (1 : ℝ)` under `id`, the constant sequence `q _ = 1` satisfies
`0 ∈ pointwiseRepetitionSet id` and the uniform `1/k` repetition bound for `r = 1`, yet fails
`Tendsto q atTop atTop`. -/
theorem not_tendsto_atTop_id_addCircle :
    let T : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := id
    let ω : AddCircle (1 : ℝ) := 0
    let q : ℕ → ℕ := fun _ ↦ 1
    ω ∈ pointwiseRepetitionSet T ∧
      (∀ k ≥ 1, 0 < q k ∧ ∀ n ≤ 1 * q k, dist (T^[n] ω) (T^[n + q k] ω) < (k : ℝ)⁻¹) ∧
        ¬ Tendsto q atTop atTop := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hasGlobalRepetition_id_addCircle]
    exact Set.mem_univ _
  · intro k hk
    refine ⟨Nat.zero_lt_one, fun n _ ↦ ?_⟩
    simpa only [iterate_id, id_eq, dist_self, inv_pos, Nat.cast_pos] using
      lt_of_lt_of_le Nat.zero_lt_one hk
  · intro hlim
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp hlim) 2
    have hle := hk k le_rfl
    omega

/-- A constant map on `AddCircle (1 : ℝ)` fails
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem not_hasTopologicalRepetition_const_addCircle :
    ¬ HasTopologicalRepetition (Function.const (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))) := by
  rw [hasTopologicalRepetition_iff, pointwiseRepetitionSet_const]
  intro hdense
  have hcl : ({(0 : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) = Set.univ := by
    rw [← (Set.finite_singleton (0 : AddCircle (1 : ℝ))).isClosed.closure_eq]
    exact hdense.closure_eq
  have hmem : ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) ∈ ({(0 : AddCircle (1 : ℝ))} :
      Set (AddCircle (1 : ℝ))) := hcl ▸ Set.mem_univ _
  have hzero : ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = 0 := Set.mem_singleton_iff.mp hmem
  have hnorm : ‖((2⁻¹ : ℝ) : AddCircle (1 : ℝ))‖ = |1| / 2 := by
    simpa only [one_div] using AddCircle.norm_half_period_eq (1 : ℝ)
  rw [hzero, norm_zero, abs_one] at hnorm
  norm_num at hnorm

private lemma sq_iterate_coe (x : unitInterval) (n : ℕ) :
    (((fun y : unitInterval ↦ y ^ 2)^[n] x : unitInterval) : ℝ) = (x : ℝ) ^ (2 ^ n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, Set.Icc.coe_pow, ← pow_mul, mul_comm 2, ← pow_succ]

/-- For the squaring map `x ↦ x ^ 2` on `unitInterval`, the pointwise repetition set is exactly
`{0, 1}`. -/
theorem pointwiseRepetitionSet_sq_unitInterval :
    pointwiseRepetitionSet (fun x : unitInterval ↦ x ^ 2) = {(0 : unitInterval), 1} := by
  let T : unitInterval → unitInterval := fun x ↦ x ^ 2
  ext x
  constructor
  · intro hx
    by_contra hnot
    have hx0 : x ≠ 0 := fun h ↦ hnot (by simp [h])
    have hx1 : x ≠ 1 := fun h ↦ hnot (by simp [h])
    have hx_pos : (0 : ℝ) < (x : ℝ) :=
      lt_of_le_of_ne x.2.1 (Subtype.coe_ne_coe.mpr hx0).symm
    have hx_lt_one : (x : ℝ) < 1 :=
      lt_of_le_of_ne x.2.2 (Subtype.coe_ne_coe.mpr hx1)
    have hε : 0 < (x : ℝ) - (x : ℝ) ^ 2 := by nlinarith
    obtain ⟨q, hq_pos, hq⟩ := hx ((x : ℝ) - (x : ℝ) ^ 2) hε 1 Nat.zero_lt_one
    have h0 := hq 0 (Nat.zero_le _)
    have hpow2 : 2 ≤ 2 ^ q := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hq_pos
    have hpow_le : (x : ℝ) ^ (2 ^ q) ≤ (x : ℝ) ^ 2 :=
      pow_le_pow_of_le_one hx_pos.le hx_lt_one.le hpow2
    have hdist : (x : ℝ) - (x : ℝ) ^ 2 ≤ dist (T^[0] x) (T^[q] x) := by
      rw [Subtype.dist_eq, Real.dist_eq, iterate_zero, id_eq, sq_iterate_coe]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hlt : dist (T^[0] x) (T^[q] x) < (x : ℝ) - (x : ℝ) ^ 2 := by
      simpa only [zero_add] using h0
    linarith
  · rintro (rfl | rfl)
    · exact mem_pointwiseRepetitionSet_of_isPeriodicPt Nat.zero_lt_one
        (Subtype.ext (by simp))
    · exact mem_pointwiseRepetitionSet_of_isPeriodicPt Nat.zero_lt_one
        (Subtype.ext (by simp))

/-- The squaring map `x ↦ x ^ 2` on `unitInterval` fails
`PaperLib.Dynamics.HasTopologicalRepetition`. -/
theorem not_hasTopologicalRepetition_sq_unitInterval :
    ¬ HasTopologicalRepetition (fun x : unitInterval ↦ x ^ 2) := by
  rw [hasTopologicalRepetition_iff, pointwiseRepetitionSet_sq_unitInterval]
  intro hdense
  have hfin : ({(0 : unitInterval), 1} : Set unitInterval).Finite :=
    (Set.finite_singleton 1).insert 0
  have hcl : ({(0 : unitInterval), 1} : Set unitInterval) = Set.univ := by
    rw [← hfin.isClosed.closure_eq]
    exact hdense.closure_eq
  let half : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  have hmem : half ∈ ({(0 : unitInterval), 1} : Set unitInterval) := hcl ▸ Set.mem_univ half
  rcases hmem with h0 | h1
  · have := congrArg Subtype.val h0
    norm_num [half] at this
  · have := congrArg Subtype.val h1
    norm_num [half] at this

/-- The squaring map `x ↦ x ^ 2` on `unitInterval` fails
`PaperLib.Dynamics.HasGlobalRepetition`. -/
theorem not_hasGlobalRepetition_sq_unitInterval :
    ¬ HasGlobalRepetition (fun x : unitInterval ↦ x ^ 2) :=
  fun h ↦ not_hasTopologicalRepetition_sq_unitInterval h.hasTopologicalRepetition

end Witnesses

end PaperLib.Dynamics
