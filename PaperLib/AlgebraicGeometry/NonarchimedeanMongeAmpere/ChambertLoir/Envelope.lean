module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive

/-!
# Semipositive Envelopes and `[0, 1]`-Interpolation Stability

Defines `semipositiveEnvelopeShift`, `HasContinuousEnvelope`, and `semipositiveEnvelope`, proves
maximality among semipositive model metrics `≤ m`, monotonicity, idempotence, inclusion of small
sections, `[0, 1]`-interpolation stability `semipositiveEnvelope_interpolate_eq`, and the (Lean with
standard axioms) `Spec K` and affine-line `𝔸¹_K` witnesses.

## Main declarations

- `AlgebraicGeometry.semipositiveEnvelopeShift`, `HasContinuousEnvelope`, `semipositiveEnvelope`:
  semipositive envelope shift, existence/continuity predicate, and canonical envelope metric.
- `AlgebraicGeometry.semipositiveEnvelope_le`, `le_semipositiveEnvelope`,
  `semipositiveEnvelope_mono`, `semipositiveEnvelope_idempotent`: order and idempotence properties.
- `AlgebraicGeometry.smallSections_semipositiveEnvelope_subset`,
  `hasContinuousEnvelope_interpolate`, `semipositiveEnvelope_interpolate_eq`,
  `hasContinuousEnvelope_spec_self`, `not_hasContinuousEnvelope_affineLine`: small-section
  inclusion, interpolation stability, and `Spec K` / `𝔸¹_K` witnesses.
-/

@[expose] public section

universe u

open CategoryTheory Filter MeasureTheory TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

/-! ### Part 2: Semipositive Envelopes and `[0, 1]`-Interpolation Stability -/

section SemipositiveEnvelope

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- Pointwise potential shift `p ↦ inf {m₁.relPotential m p | m₁ semipositive model, m₁ ≤ m}`
defining the semipositive envelope `P(m) = m.twist (-semipositiveEnvelopeShift K m)`. -/
noncomputable def semipositiveEnvelopeShift {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L)
    (p : X.BerkovichAnalytification K) : ℝ :=
  sInf {r : ℝ | ∃ m₁ : ContinuousMetric K L,
    IsSemipositiveModelMetric K m₁ ∧ m₁ ≤ m ∧ r = m₁.relPotential m p}

/-- Definitional formula for the pointwise semipositive envelope shift
`semipositiveEnvelopeShift`. -/
theorem semipositiveEnvelopeShift_def {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L)
    (p : X.BerkovichAnalytification K) :
    semipositiveEnvelopeShift K m p =
      sInf {r : ℝ | ∃ m₁ : ContinuousMetric K L,
        IsSemipositiveModelMetric K m₁ ∧ m₁ ≤ m ∧ r = m₁.relPotential m p} := by rfl

/-- A continuous metric `m` **has a continuous semipositive envelope** if it dominates at least one
semipositive model metric and its pointwise envelope shift `semipositiveEnvelopeShift K m` is
continuous on `X^{\mathrm{an}}`. -/
def HasContinuousEnvelope {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) : Prop :=
  (∃ m₁ : ContinuousMetric K L, IsSemipositiveModelMetric K m₁ ∧ m₁ ≤ m) ∧
    Continuous (semipositiveEnvelopeShift K m)

/-- Definitional equality expanding `HasContinuousEnvelope`. -/
theorem hasContinuousEnvelope_def {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    HasContinuousEnvelope K m =
      ((∃ m₁ : ContinuousMetric K L, IsSemipositiveModelMetric K m₁ ∧ m₁ ≤ m) ∧
        Continuous (semipositiveEnvelopeShift K m)) := by rfl

/-- Characterization of `HasContinuousEnvelope` as domination of a semipositive model metric
together with continuity of `semipositiveEnvelopeShift`. -/
@[grind =]
theorem hasContinuousEnvelope_iff {X : Scheme.{u}} [X.Over (Spec (.of K))] {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    HasContinuousEnvelope K m ↔
      (∃ m₁ : ContinuousMetric K L, IsSemipositiveModelMetric K m₁ ∧ m₁ ≤ m) ∧
        Continuous (semipositiveEnvelopeShift K m) := by rfl

/-- The **semipositive envelope** `P(m)` of a continuous metric `m`: whenever
`HasContinuousEnvelope K m` holds, `P(m) = m.twist (-semipositiveEnvelopeShift K m)` is the
greatest metric dominated by `m` above all semipositive model metrics `m₁ ≤ m` (and defaults to `m`
otherwise). -/
noncomputable def semipositiveEnvelope {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) : ContinuousMetric K L :=
  let _ := Classical.dec (HasContinuousEnvelope K m)
  if h : HasContinuousEnvelope K m then
    m.twist (-⟨semipositiveEnvelopeShift K m, h.2⟩)
  else m

variable {K}

/-- The pointwise semipositive envelope shift is everywhere nonnegative. -/
theorem semipositiveEnvelopeShift_nonneg {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (p : X.BerkovichAnalytification K) :
    0 ≤ semipositiveEnvelopeShift K m p := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨m₁, _, hle, rfl⟩
  exact (ContinuousMetric.le_iff_relPotential_nonneg.mp hle) p

/-- The pointwise semipositive envelope shift is bounded above by `m₁.relPotential m p` for every
semipositive model metric `m₁ ≤ m`. -/
theorem semipositiveEnvelopeShift_le {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m m₁ : ContinuousMetric K L}
    (hm₁ : IsSemipositiveModelMetric K m₁) (hle : m₁ ≤ m) (p : X.BerkovichAnalytification K) :
    semipositiveEnvelopeShift K m p ≤ m₁.relPotential m p := by
  refine csInf_le ⟨0, ?_⟩ ⟨m₁, hm₁, hle, rfl⟩
  rintro _ ⟨m₂, _, hle₂, rfl⟩
  exact (ContinuousMetric.le_iff_relPotential_nonneg.mp hle₂) p

/-- Under `HasContinuousEnvelope K m`, the semipositive envelope `P(m)` equals `m` twisted by the
negated continuous envelope shift `-semipositiveEnvelopeShift K m`. -/
theorem semipositiveEnvelope_eq_twist {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m) :
    semipositiveEnvelope K m =
      m.twist (-⟨semipositiveEnvelopeShift K m, ((hasContinuousEnvelope_iff K m).mp h).2⟩) := by
  rw [semipositiveEnvelope, dite_eq_left_of_eq_true (eq_true h)]

/-- Under `HasContinuousEnvelope K m`, the relative potential
`(semipositiveEnvelope K m).relPotential m` evaluates pointwise to
`semipositiveEnvelopeShift K m`. -/
theorem relPotential_semipositiveEnvelope_apply {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m)
    (p : X.BerkovichAnalytification K) :
    (semipositiveEnvelope K m).relPotential m p = semipositiveEnvelopeShift K m p := by
  rw [semipositiveEnvelope_eq_twist h, ContinuousMetric.relPotential_symm m (m.twist _),
    ContinuousMetric.relPotential_twist]
  simp

/-- The semipositive envelope `P(m)` is dominated by `m`. -/
theorem semipositiveEnvelope_le {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m) :
    semipositiveEnvelope K m ≤ m := by
  rw [ContinuousMetric.le_iff_relPotential_nonneg]
  intro p
  rw [relPotential_semipositiveEnvelope_apply h p]
  exact semipositiveEnvelopeShift_nonneg p

/-- The semipositive envelope `P(m)` dominates every semipositive model metric `m₁ ≤ m`. -/
theorem le_semipositiveEnvelope {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m m₁ : ContinuousMetric K L} (h : HasContinuousEnvelope K m)
    (hm₁ : IsSemipositiveModelMetric K m₁) (hle : m₁ ≤ m) :
    m₁ ≤ semipositiveEnvelope K m := by
  rw [ContinuousMetric.le_iff_relPotential_nonneg]
  intro p
  have hadd := congrArg (fun g : C(X.BerkovichAnalytification K, ℝ) ↦ g p)
    (ContinuousMetric.relPotential_add_relPotential m₁ (semipositiveEnvelope K m) m)
  simp only [ContinuousMap.add_apply, relPotential_semipositiveEnvelope_apply h p] at hadd
  linarith [semipositiveEnvelopeShift_le hm₁ hle p]

/-- Monotonicity of the semipositive envelope: `m₁ ≤ m₂` implies `P(m₁) ≤ P(m₂)`. -/
theorem semipositiveEnvelope_mono {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m₁ m₂ : ContinuousMetric K L}
    (h₁ : HasContinuousEnvelope K m₁) (h₂ : HasContinuousEnvelope K m₂) (hle : m₁ ≤ m₂) :
    semipositiveEnvelope K m₁ ≤ semipositiveEnvelope K m₂ := by
  rw [ContinuousMetric.le_iff_relPotential_nonneg]
  intro p
  have hadd := congrArg (fun g : C(X.BerkovichAnalytification K, ℝ) ↦ g p)
    (ContinuousMetric.relPotential_add_relPotential
      (semipositiveEnvelope K m₁) (semipositiveEnvelope K m₂) m₂)
  have hadd2 := congrArg (fun g : C(X.BerkovichAnalytification K, ℝ) ↦ g p)
    (ContinuousMetric.relPotential_add_relPotential (semipositiveEnvelope K m₁) m₁ m₂)
  simp only [ContinuousMap.add_apply, relPotential_semipositiveEnvelope_apply h₁ p,
    relPotential_semipositiveEnvelope_apply h₂ p] at hadd hadd2
  have hsh : semipositiveEnvelopeShift K m₂ p ≤
      semipositiveEnvelopeShift K m₁ p + m₁.relPotential m₂ p := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨m₀, hm₀, hm₀_le⟩ := h₁.1
    have hne : ({r : ℝ | ∃ m' : ContinuousMetric K L,
        IsSemipositiveModelMetric K m' ∧ m' ≤ m₁ ∧ r = m'.relPotential m₁ p}).Nonempty :=
      ⟨m₀.relPotential m₁ p, m₀, hm₀, hm₀_le, rfl⟩
    obtain ⟨_, ⟨m', hm'_sp, hm'_le, rfl⟩, hm'_lt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (semipositiveEnvelopeShift K m₁ p) hδ)
    have htr := congrArg (fun g : C(X.BerkovichAnalytification K, ℝ) ↦ g p)
      (ContinuousMetric.relPotential_add_relPotential m' m₁ m₂)
    simp only [ContinuousMap.add_apply] at htr
    have hle2 : semipositiveEnvelopeShift K m₂ p ≤ m'.relPotential m₂ p :=
      semipositiveEnvelopeShift_le hm'_sp (hm'_le.trans hle) p
    linarith
  linarith

/-- The pointwise semipositive envelope shift of a semipositive model metric vanishes
identically. -/
@[simp]
theorem semipositiveEnvelopeShift_of_isSemipositiveModelMetric {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsSemipositiveModelMetric K m) (p : X.BerkovichAnalytification K) :
    semipositiveEnvelopeShift K m p = 0 :=
  le_antisymm (by
    have h := semipositiveEnvelopeShift_le hm le_rfl p
    rwa [ContinuousMetric.relPotential_self] at h) (semipositiveEnvelopeShift_nonneg p)

/-- Every semipositive model metric admits a continuous semipositive envelope. -/
theorem hasContinuousEnvelope_of_isSemipositiveModelMetric {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsSemipositiveModelMetric K m) : HasContinuousEnvelope K m :=
  ⟨⟨m, hm, le_rfl⟩, by
    have hfun : semipositiveEnvelopeShift K m = fun _ ↦ 0 :=
      funext (semipositiveEnvelopeShift_of_isSemipositiveModelMetric hm)
    rw [hfun]; exact continuous_const⟩

/-- Every semipositive model metric equals its own semipositive envelope: `P(m) = m`. -/
@[simp]
theorem semipositiveEnvelope_of_isSemipositiveModelMetric {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (hm : IsSemipositiveModelMetric K m) : semipositiveEnvelope K m = m := by
  have h := hasContinuousEnvelope_of_isSemipositiveModelMetric hm
  rw [semipositiveEnvelope_eq_twist h]
  have h0 : -⟨semipositiveEnvelopeShift K m, h.2⟩ =
      (0 : C(X.BerkovichAnalytification K, ℝ)) := by
    ext p; simp [semipositiveEnvelopeShift_of_isSemipositiveModelMetric hm p]
  rw [h0, ContinuousMetric.twist_zero]

/-- Small global sections of the semipositive envelope `P(m)` are small global sections of `m`. -/
theorem smallSections_semipositiveEnvelope_subset {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m) :
    (semipositiveEnvelope K m).smallSections ⊆ m.smallSections :=
  ContinuousMetric.smallSections_mono (semipositiveEnvelope_le h)

private lemma semipositiveEnvelopeShift_interpolate_aux {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf X} {m : ContinuousMetric K L}
    (h : HasContinuousEnvelope K m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let φ := (semipositiveEnvelope K m).relPotential m
    let mε := (semipositiveEnvelope K m).twist (ε • φ)
    (∃ m₁ : ContinuousMetric K L, IsSemipositiveModelMetric K m₁ ∧ m₁ ≤ mε) ∧
      ∀ p : X.BerkovichAnalytification K, semipositiveEnvelopeShift K mε p = ε * φ p := by
  intro φ mε
  have hle_env : semipositiveEnvelope K m ≤ m := semipositiveEnvelope_le h
  have hφ_nonneg : ∀ p, 0 ≤ φ p := ContinuousMetric.le_iff_relPotential_nonneg.mp hle_env
  have hrel_P_mε : (semipositiveEnvelope K m).relPotential mε = ε • φ :=
    ContinuousMetric.relPotential_twist _ _
  have hP_le_mε : semipositiveEnvelope K m ≤ mε := by
    rw [ContinuousMetric.le_iff_relPotential_nonneg, hrel_P_mε]
    intro p; exact mul_nonneg hε0 (hφ_nonneg p)
  have hrel_mε_m : mε.relPotential m = (1 - ε) • φ := by
    ext p
    have hadd := congrArg (fun g : C(X.BerkovichAnalytification K, ℝ) ↦ g p)
      (ContinuousMetric.relPotential_add_relPotential (semipositiveEnvelope K m) mε m)
    simp only [ContinuousMap.add_apply, hrel_P_mε, ContinuousMap.smul_apply, smul_eq_mul] at hadd ⊢
    linarith
  have hmε_le_m : mε ≤ m := by
    rw [ContinuousMetric.le_iff_relPotential_nonneg, hrel_mε_m]
    intro p; exact mul_nonneg (sub_nonneg.mpr hε1) (hφ_nonneg p)
  obtain ⟨m₁₀, hm₁₀_sp, hm₁₀_le⟩ := h.1
  have hm₁₀_le_mε : m₁₀ ≤ mε := (le_semipositiveEnvelope h hm₁₀_sp hm₁₀_le).trans hP_le_mε
  refine ⟨⟨m₁₀, hm₁₀_sp, hm₁₀_le_mε⟩, fun p ↦ le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hlt_sInf : semipositiveEnvelopeShift K m p < φ p + δ := by
      rw [← relPotential_semipositiveEnvelope_apply h p]; linarith
    have hne : ({r : ℝ | ∃ m₁ : ContinuousMetric K L,
        IsSemipositiveModelMetric K m₁ ∧ m₁ ≤ m ∧ r = m₁.relPotential m p}).Nonempty :=
      ⟨m₁₀.relPotential m p, m₁₀, hm₁₀_sp, hm₁₀_le, rfl⟩
    obtain ⟨_, ⟨m₁, hm₁_sp, hm₁_le, rfl⟩, hm₁_lt⟩ := exists_lt_of_csInf_lt hne hlt_sInf
    have hm₁_le_mε : m₁ ≤ mε := (le_semipositiveEnvelope h hm₁_sp hm₁_le).trans hP_le_mε
    have htr := congrArg (fun g : C(X.BerkovichAnalytification K, ℝ) ↦ g p)
      (ContinuousMetric.relPotential_add_relPotential m₁ mε m)
    simp only [ContinuousMap.add_apply, hrel_mε_m, ContinuousMap.smul_apply, smul_eq_mul] at htr
    have hcsInf : semipositiveEnvelopeShift K mε p ≤ m₁.relPotential mε p :=
      semipositiveEnvelopeShift_le hm₁_sp hm₁_le_mε p
    linarith
  · refine le_csInf ⟨m₁₀.relPotential mε p, m₁₀, hm₁₀_sp, hm₁₀_le_mε, rfl⟩ ?_
    rintro _ ⟨m₁, hm₁_sp, hm₁_le_mε, rfl⟩
    have hm₁_le_P : m₁ ≤ semipositiveEnvelope K m :=
      le_semipositiveEnvelope h hm₁_sp (hm₁_le_mε.trans hmε_le_m)
    have htr := congrArg (fun g : C(X.BerkovichAnalytification K, ℝ) ↦ g p)
      (ContinuousMetric.relPotential_add_relPotential m₁ (semipositiveEnvelope K m) mε)
    simp only [ContinuousMap.add_apply, hrel_P_mε, ContinuousMap.smul_apply, smul_eq_mul] at htr
    linarith [(ContinuousMetric.le_iff_relPotential_nonneg.mp hm₁_le_P) p]

/-- For `ε ∈ [0, 1]`, the interpolated metric `P(m).twist (ε • P(m).relPotential m)` admits a
continuous semipositive envelope. -/
theorem hasContinuousEnvelope_interpolate {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    HasContinuousEnvelope K
      ((semipositiveEnvelope K m).twist (ε • (semipositiveEnvelope K m).relPotential m)) := by
  obtain ⟨hex, hshift⟩ := semipositiveEnvelopeShift_interpolate_aux h hε0 hε1
  refine ⟨hex, ?_⟩
  have hfun : semipositiveEnvelopeShift K
      ((semipositiveEnvelope K m).twist (ε • (semipositiveEnvelope K m).relPotential m)) =
      fun p ↦ (ε • (semipositiveEnvelope K m).relPotential m) p := funext hshift
  rw [hfun]
  exact (ε • (semipositiveEnvelope K m).relPotential m).continuous

/-- **Envelope Stability Along `[0, 1]`-Interpolations**: for `ε ∈ [0, 1]`, the semipositive
envelope of `P(m).twist (ε • P(m).relPotential m)` equals `P(m)`. -/
theorem semipositiveEnvelope_interpolate_eq {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    semipositiveEnvelope K
      ((semipositiveEnvelope K m).twist (ε • (semipositiveEnvelope K m).relPotential m)) =
      semipositiveEnvelope K m := by
  have hint := hasContinuousEnvelope_interpolate h hε0 hε1
  obtain ⟨_, hshift⟩ := semipositiveEnvelopeShift_interpolate_aux h hε0 hε1
  rw [semipositiveEnvelope_eq_twist hint, ContinuousMetric.twist_twist]
  have h0 : ε • (semipositiveEnvelope K m).relPotential m +
      -⟨semipositiveEnvelopeShift K _, hint.2⟩ = 0 := by
    ext p
    simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply,
      smul_eq_mul, ContinuousMap.coe_mk, hshift p, ContinuousMap.zero_apply, add_neg_cancel]
  rw [h0, ContinuousMetric.twist_zero]

/-- **Idempotence of the Semipositive Envelope**: `HasContinuousEnvelope K m` implies
`HasContinuousEnvelope K (P(m))`. -/
theorem hasContinuousEnvelope_semipositiveEnvelope {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m) :
    HasContinuousEnvelope K (semipositiveEnvelope K m) := by
  simpa using hasContinuousEnvelope_interpolate h le_rfl zero_le_one

/-- **Idempotence of the Semipositive Envelope**: `P(P(m)) = P(m)` whenever
`HasContinuousEnvelope K m`. -/
@[simp]
theorem semipositiveEnvelope_idempotent {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m : ContinuousMetric K L} (h : HasContinuousEnvelope K m) :
    semipositiveEnvelope K (semipositiveEnvelope K m) = semipositiveEnvelope K m := by
  simpa using semipositiveEnvelope_interpolate_eq h le_rfl zero_le_one

end SemipositiveEnvelope

/-- Under standard Lean axioms, witness: over a nontrivially valued ultrametric field `K`, every
continuous metric on
`𝒪_{Spec K}` has a continuous semipositive envelope equal to itself. -/
theorem hasContinuousEnvelope_spec_self (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (m : ContinuousMetric K (InvertibleSheaf.trivial (Spec (.of K)))) :
    HasContinuousEnvelope K m ∧ semipositiveEnvelope K m = m := by
  have hsp : IsContinuousSemipositive K m := isContinuousSemipositive_spec_self K m
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; linarith
  let a : Kˣ := Units.mk0 x hx0
  have hlog : 0 < Real.log ‖(a : K)‖ := Real.log_pos hx
  let c : ℝ := (ContinuousMetric.trivialMetric K (Spec (.of K))).relPotential m default
  have hshift_zero : ∀ p, semipositiveEnvelopeShift K m p = 0 := fun p ↦ le_antisymm
    (le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn
        (show (c - δ) / Real.log ‖(a : K)‖ < c / Real.log ‖(a : K)‖ from
          div_lt_div_of_pos_right (by linarith) hlog)
      let m₁ := (ContinuousMetric.trivialMetric K (Spec (.of K))).twist
        (ContinuousMap.const _ ((q : ℝ) * Real.log ‖(a : K)‖))
      have hm₁_sp : IsSemipositiveModelMetric K m₁ :=
        isSemipositiveModelMetric_twist_rat_mul_log_norm_spec_self K q a
      have hrel : ∀ r, m₁.relPotential m r = c - (q : ℝ) * Real.log ‖(a : K)‖ := fun r ↦ by
        rw [Subsingleton.elim r default]
        have hadd := congrArg (fun g : C(_, ℝ) ↦ g default)
          (ContinuousMetric.relPotential_add_relPotential
            (ContinuousMetric.trivialMetric K (Spec (.of K))) m₁ m)
        simp only [ContinuousMap.add_apply, m₁, ContinuousMetric.relPotential_twist,
          ContinuousMap.const_apply] at hadd
        linarith
      have h1 : c - δ < (q : ℝ) * Real.log ‖(a : K)‖ := (div_lt_iff₀ hlog).mp hq_lt
      have h2 : (q : ℝ) * Real.log ‖(a : K)‖ < c := (lt_div_iff₀ hlog).mp hq_gt
      have hm₁_le : m₁ ≤ m := ContinuousMetric.le_iff_relPotential_nonneg.mpr fun r ↦ by
        rw [hrel r]; linarith
      have hle_sInf := semipositiveEnvelopeShift_le hm₁_sp hm₁_le p
      rw [hrel p] at hle_sInf; linarith)
    (semipositiveEnvelopeShift_nonneg p)
  obtain ⟨q₀, _, hq₀_gt⟩ := exists_rat_btwn
    (show (c - 1) / Real.log ‖(a : K)‖ < c / Real.log ‖(a : K)‖ from
      div_lt_div_of_pos_right (by linarith) hlog)
  let m₀ := (ContinuousMetric.trivialMetric K (Spec (.of K))).twist
    (ContinuousMap.const _ ((q₀ : ℝ) * Real.log ‖(a : K)‖))
  have hm₀_le : m₀ ≤ m := ContinuousMetric.le_iff_relPotential_nonneg.mpr fun r ↦ by
    rw [Subsingleton.elim r default]
    have hadd := congrArg (fun g : C(_, ℝ) ↦ g default)
      (ContinuousMetric.relPotential_add_relPotential
        (ContinuousMetric.trivialMetric K (Spec (.of K))) m₀ m)
    simp only [ContinuousMap.add_apply, m₀, ContinuousMetric.relPotential_twist,
      ContinuousMap.const_apply] at hadd
    have h2 : (q₀ : ℝ) * Real.log ‖(a : K)‖ < c := (lt_div_iff₀ hlog).mp hq₀_gt
    linarith
  have hhas : HasContinuousEnvelope K m :=
    ⟨⟨m₀, isSemipositiveModelMetric_twist_rat_mul_log_norm_spec_self K q₀ a, hm₀_le⟩, by
      have hfun : semipositiveEnvelopeShift K m = fun _ ↦ 0 := funext hshift_zero
      rw [hfun]; exact continuous_const⟩
  refine ⟨hhas, ?_⟩
  rw [semipositiveEnvelope_eq_twist hhas]
  have h0 : -⟨semipositiveEnvelopeShift K m, ((hasContinuousEnvelope_iff K m).mp hhas).2⟩ =
      (0 : C((Spec (.of K)).BerkovichAnalytification K, ℝ)) := by
    ext p; simp [hshift_zero p]
  rw [h0, ContinuousMetric.twist_zero]

/-- Under standard Lean axioms, negative witness: on the non-proper affine line `𝔸¹_K = Spec
K[X]`, no continuous
metric admits a continuous semipositive envelope because no proper flat model exists over
`Spec K°`. -/
theorem not_hasContinuousEnvelope_affineLine (K : Type u) [NormedField K] [IsUltrametricDist K]
    {L : InvertibleSheaf (Spec (.of (Polynomial K)))} (m : ContinuousMetric K L) :
    ¬ HasContinuousEnvelope K m := fun h ↦ by
  obtain ⟨m₁, hm₁, _⟩ := ((hasContinuousEnvelope_iff K m).mp h).1
  obtain ⟨n, _, halg⟩ := (isSemipositiveModelMetric_iff K m₁).mp hm₁
  obtain ⟨𝒳, _, j, h𝒳, _⟩ := (isAlgebraicSemipositiveModelMetric_iff K (m₁.pow n)).mp halg
  exact not_isProperFlatModelOver_affineLine K 𝒳 j h𝒳

end AlgebraicGeometry
