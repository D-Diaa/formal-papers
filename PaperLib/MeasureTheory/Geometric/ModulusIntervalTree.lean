module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Scale-Refined Interval Trees and Net Content for Modulus-Commensurate Spaces

This module defines modulus-commensurate parameterizations `φ : ℝ≥0 → X` of metric and
pseudometric spaces by a continuous strictly increasing modulus `γ : ℝ → ℝ` (`γ 0 = 0`), proves
their topological and Polish-space properties, and constructs a scale-refined dyadic-modulus
interval tree and net content on bounded parameter intervals without assuming concavity or a
doubling condition on `γ` (following J. D. Howroyd 1995, *Proc. London Math. Soc.* (3) 70,
581–604; S. J. Taylor and N. A. Watson 1985, *Math. Proc. Cambridge Philos. Soc.* 97, 325–344;
and P. Mörters and Y. Peres 2010, *Brownian Motion*, Ch. 4).

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

- `MeasureTheory.IsModulusCommensurate`, `MeasureTheory.isModulusCommensurate_def`,
  `MeasureTheory.isModulusCommensurate_iff`: two-sided comparability of `dist (φ s) (φ t)` with
  `γ (dist s t)` for a continuous strictly increasing modulus `γ` on `[0, ∞)` with `γ 0 = 0`.
- `MeasureTheory.IsModulusCommensurate.continuous`,
  `MeasureTheory.IsModulusCommensurate.injective`,
  `MeasureTheory.IsModulusCommensurate.isEmbedding`,
  `MeasureTheory.IsModulusCommensurate.homeomorph`,
  `MeasureTheory.IsModulusCommensurate.secondCountableTopology`,
  `MeasureTheory.IsModulusCommensurate.polishSpace`: topological embedding, homeomorphism
  `ℝ≥0 ≃ₜ X` under surjectivity, and second-countable Polish structure on `X`.
- `MeasureTheory.modulusBaseSet`, `MeasureTheory.ModulusLevelIdx`,
  `MeasureTheory.ModulusTreeCell`, `MeasureTheory.modulusCellSet`,
  `MeasureTheory.modulusRootCell`, `MeasureTheory.modulusCellAncestor`,
  `MeasureTheory.modulusCellWeight`: scale-refined interval tree cells, ancestry, diameters,
  and 1D ball-intersection multiplicity bound (`≤ 5`).
- `MeasureTheory.modulusTreeContent`,
  `MeasureTheory.modulusTreeContent_pos_of_hausdorffMeasure_pos`,
  `MeasureTheory.modulusTreeContent_iUnion_of_monotone`,
  `MeasureTheory.modulusTreeContent_inter_biUnion_ball_le`: dyadic-modulus net content,
  positivity from Hausdorff measure, upward continuity, and finite ball-union bounds.
- `MeasureTheory.isModulusCommensurate_id_nnreal`,
  `MeasureTheory.not_isModulusCommensurate_const`: positive and negative sharpness benchmarks.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### Modulus-Commensurate Parameterizations and Topological Consequences -/

section Pseudometric

variable {X : Type*} [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- A parameterization `φ : ℝ≥0 → X` into a pseudometric space is *modulus-commensurate* with
modulus `γ : ℝ → ℝ` and constants `0 < c₁ ≤ c₂` if `γ` is continuous and strictly increasing on
`[0, ∞)` with `γ 0 = 0` and `c₁ * γ (dist s t) ≤ dist (φ s) (φ t) ≤ c₂ * γ (dist s t)` for all
`s, t : ℝ≥0`. -/
def IsModulusCommensurate (φ : ℝ≥0 → X) (γ : ℝ → ℝ) (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ ContinuousOn γ (Ici 0) ∧ StrictMonoOn γ (Ici 0) ∧ γ 0 = 0 ∧
    ∀ s t : ℝ≥0, c₁ * γ (dist s t) ≤ dist (φ s) (φ t) ∧ dist (φ s) (φ t) ≤ c₂ * γ (dist s t)

theorem isModulusCommensurate_def (φ : ℝ≥0 → X) (γ : ℝ → ℝ) (c₁ c₂ : ℝ) :
    IsModulusCommensurate φ γ c₁ c₂ =
      (0 < c₁ ∧ c₁ ≤ c₂ ∧ ContinuousOn γ (Ici 0) ∧ StrictMonoOn γ (Ici 0) ∧ γ 0 = 0 ∧
        ∀ s t : ℝ≥0, c₁ * γ (dist s t) ≤ dist (φ s) (φ t) ∧
          dist (φ s) (φ t) ≤ c₂ * γ (dist s t)) := by
  rfl

@[simp, grind =]
theorem isModulusCommensurate_iff :
    IsModulusCommensurate φ γ c₁ c₂ ↔
      0 < c₁ ∧ c₁ ≤ c₂ ∧ ContinuousOn γ (Ici 0) ∧ StrictMonoOn γ (Ici 0) ∧ γ 0 = 0 ∧
        ∀ s t : ℝ≥0, c₁ * γ (dist s t) ≤ dist (φ s) (φ t) ∧
          dist (φ s) (φ t) ≤ c₂ * γ (dist s t) := by
  rfl

theorem IsModulusCommensurate.c₁_pos (h : IsModulusCommensurate φ γ c₁ c₂) : 0 < c₁ :=
  h.1

theorem IsModulusCommensurate.c₁_le_c₂ (h : IsModulusCommensurate φ γ c₁ c₂) : c₁ ≤ c₂ :=
  h.2.1

theorem IsModulusCommensurate.c₂_pos (h : IsModulusCommensurate φ γ c₁ c₂) : 0 < c₂ :=
  h.c₁_pos.trans_le h.c₁_le_c₂

theorem IsModulusCommensurate.continuousOn (h : IsModulusCommensurate φ γ c₁ c₂) :
    ContinuousOn γ (Ici 0) :=
  h.2.2.1

theorem IsModulusCommensurate.strictMonoOn (h : IsModulusCommensurate φ γ c₁ c₂) :
    StrictMonoOn γ (Ici 0) :=
  h.2.2.2.1

theorem IsModulusCommensurate.map_zero (h : IsModulusCommensurate φ γ c₁ c₂) : γ 0 = 0 :=
  h.2.2.2.2.1

theorem IsModulusCommensurate.le_dist (h : IsModulusCommensurate φ γ c₁ c₂) (s t : ℝ≥0) :
    c₁ * γ (dist s t) ≤ dist (φ s) (φ t) :=
  (h.2.2.2.2.2 s t).1

theorem IsModulusCommensurate.dist_le (h : IsModulusCommensurate φ γ c₁ c₂) (s t : ℝ≥0) :
    dist (φ s) (φ t) ≤ c₂ * γ (dist s t) :=
  (h.2.2.2.2.2 s t).2

theorem IsModulusCommensurate.gamma_pos_of_pos (h : IsModulusCommensurate φ γ c₁ c₂)
    {r : ℝ} (hr : 0 < r) : 0 < γ r :=
  h.map_zero ▸ h.strictMonoOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr

theorem IsModulusCommensurate.gamma_nonneg (h : IsModulusCommensurate φ γ c₁ c₂)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ γ r :=
  h.map_zero ▸ h.strictMonoOn.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr

/-- Every modulus-commensurate parameterization `φ : ℝ≥0 → X` is continuous. -/
theorem IsModulusCommensurate.continuous (h : IsModulusCommensurate φ γ c₁ c₂) :
    Continuous φ := by
  rw [Metric.continuous_iff]
  intro s ε hε
  have hc₂ : 0 < c₂ := h.c₂_pos
  have hεc : 0 < ε / c₂ := div_pos hε hc₂
  have hcont0 : ContinuousWithinAt γ (Ici 0) 0 := h.continuousOn 0 (mem_Ici.mpr le_rfl)
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨δ, hδ, hγδ⟩ := hcont0 (ε / c₂) hεc
  refine ⟨δ, hδ, fun t hts ↦ ?_⟩
  have hd_mem : dist t s ∈ Ici (0 : ℝ) := mem_Ici.mpr dist_nonneg
  have hd_lt : dist (dist t s) (0 : ℝ) < δ := by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hts
  have hγ_lt : γ (dist t s) < ε / c₂ := by
    have h1 := hγδ hd_mem hd_lt
    rw [h.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (h.gamma_nonneg dist_nonneg)] at h1
    exact h1
  calc dist (φ t) (φ s)
      ≤ c₂ * γ (dist t s) := h.dist_le t s
    _ < c₂ * (ε / c₂) := mul_lt_mul_of_pos_left hγ_lt hc₂
    _ = ε := mul_div_cancel₀ ε hc₂.ne'

end Pseudometric

section Metric

variable {X : Type*} [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}

/-- Every modulus-commensurate parameterization into a metric space is injective. -/
theorem IsModulusCommensurate.injective (h : IsModulusCommensurate φ γ c₁ c₂) :
    Function.Injective φ := by
  intro s t hst
  by_contra hne
  have hd_pos : 0 < dist s t := dist_pos.mpr hne
  have hpos : 0 < c₁ * γ (dist s t) := mul_pos h.c₁_pos (h.gamma_pos_of_pos hd_pos)
  have hle := h.le_dist s t
  rw [hst, dist_self] at hle
  exact not_lt_of_ge hle hpos

/-- Every modulus-commensurate parameterization into a metric space is a topological embedding. -/
theorem IsModulusCommensurate.isEmbedding (h : IsModulusCommensurate φ γ c₁ c₂) :
    Topology.IsEmbedding φ := by
  rw [Topology.isEmbedding_iff, Topology.isInducing_iff_nhds]
  refine ⟨fun s ↦ le_antisymm (h.continuous.tendsto s).le_comap ?_, h.injective⟩
  rw [(Metric.nhds_basis_ball.comap φ).le_basis_iff Metric.nhds_basis_ball]
  intro ε hε
  refine ⟨c₁ * γ ε, mul_pos h.c₁_pos (h.gamma_pos_of_pos hε), fun t hdt ↦ ?_⟩
  rw [mem_preimage, Metric.mem_ball] at hdt
  rw [Metric.mem_ball]
  have hγ_lt : γ (dist t s) < γ ε := by
    have h1 : c₁ * γ (dist t s) < c₁ * γ ε := (h.le_dist t s).trans_lt hdt
    exact lt_of_mul_lt_mul_left h1 h.c₁_pos.le
  by_contra hge
  push Not at hge
  exact not_le_of_gt hγ_lt
    (h.strictMonoOn.monotoneOn (mem_Ici.mpr hε.le) (mem_Ici.mpr dist_nonneg) hge)

/-- A surjective modulus-commensurate parameterization induces a canonical homeomorphism
`ℝ≥0 ≃ₜ X`. -/
noncomputable def IsModulusCommensurate.homeomorph (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) : ℝ≥0 ≃ₜ X :=
  h.isEmbedding.toHomeomorphOfSurjective hsurj

@[simp]
theorem IsModulusCommensurate.homeomorph_apply (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) (s : ℝ≥0) :
    h.homeomorph hsurj s = φ s := by
  rfl

@[simp]
theorem IsModulusCommensurate.homeomorph_symm_apply_apply (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) (s : ℝ≥0) :
    (h.homeomorph hsurj).symm (φ s) = s :=
  (h.homeomorph hsurj).symm_apply_apply s

theorem IsModulusCommensurate.apply_homeomorph_symm_apply (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) (x : X) :
    φ ((h.homeomorph hsurj).symm x) = x :=
  (h.homeomorph hsurj).apply_symm_apply x

/-- Any metric space admitting a surjective modulus-commensurate parameterization from `ℝ≥0` is
second countable. -/
theorem IsModulusCommensurate.secondCountableTopology (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) : SecondCountableTopology X :=
  (h.homeomorph hsurj).symm.isEmbedding.secondCountableTopology

/-- Any metric space admitting a surjective modulus-commensurate parameterization from `ℝ≥0` is a
Polish space. -/
theorem IsModulusCommensurate.polishSpace (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) : PolishSpace X := by
  have hpol_nnreal : PolishSpace ℝ≥0 :=
    (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici).polishSpace
  exact (h.homeomorph hsurj).symm.isClosedEmbedding.polishSpace

end Metric

/-! ### Scale-Refined Interval Tree and Net Content -/

section ScaleTree

variable {X : Type*}

/-- Image `φ '' {s : ℝ≥0 | (s : ℝ) ∈ [0, B)}` of the half-open parameter interval `[0, B)` under
`φ : ℝ≥0 → X`. -/
def modulusBaseSet (φ : ℝ≥0 → X) (B : ℝ) : Set X :=
  φ '' {s : ℝ≥0 | (s : ℝ) ∈ Ico 0 B}

theorem modulusBaseSet_def (φ : ℝ≥0 → X) (B : ℝ) :
    modulusBaseSet φ B = φ '' {s : ℝ≥0 | (s : ℝ) ∈ Ico 0 B} := by
  rfl

@[simp, grind =]
theorem mem_modulusBaseSet_iff {φ : ℝ≥0 → X} {B : ℝ} {x : X} :
    x ∈ modulusBaseSet φ B ↔ ∃ s : ℝ≥0, (s : ℝ) < B ∧ φ s = x := by
  simp only [modulusBaseSet, mem_image, mem_ofPred_eq, mem_Ico]
  exact ⟨fun ⟨s, ⟨_, hsB⟩, hx⟩ ↦ ⟨s, hsB, hx⟩, fun ⟨s, hsB, hx⟩ ↦ ⟨s, ⟨s.2, hsB⟩, hx⟩⟩

/-- For a surjective modulus-commensurate parameterization `φ` into a Borel metric space `X`,
every bounded parameter image `modulusBaseSet φ B` is Borel measurable (in fact open in `X`). -/
theorem IsModulusCommensurate.measurableSet_modulusBaseSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) (B : ℝ) :
    MeasurableSet (modulusBaseSet φ B) := by
  have heq : modulusBaseSet φ B =
      (h.homeomorph hsurj).symm ⁻¹' ((Subtype.val : ℝ≥0 → ℝ) ⁻¹' Ico 0 B) := by
    ext x
    simp only [modulusBaseSet, mem_image, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rwa [h.homeomorph_symm_apply_apply hsurj]
    · intro hx
      exact ⟨(h.homeomorph hsurj).symm x, hx, h.apply_homeomorph_symm_apply hsurj x⟩
  rw [heq]
  exact (measurableSet_Ico.preimage NNReal.continuous_coe.measurable).preimage
    (h.homeomorph hsurj).symm.continuous.measurable

/-- A surjective parameterization `φ : ℝ≥0 → X` exhausts `X` via the countable sequence
`modulusBaseSet φ (n + 1)` (`n : ℕ`). -/
theorem iUnion_modulusBaseSet_nat {φ : ℝ≥0 → X} (hsurj : Function.Surjective φ) :
    (⋃ n : ℕ, modulusBaseSet φ ((n : ℝ) + 1)) = univ := by
  ext x
  simp only [mem_iUnion, mem_modulusBaseSet_iff, mem_univ, iff_true]
  obtain ⟨s, rfl⟩ := hsurj x
  obtain ⟨n, hn⟩ := exists_nat_gt (s : ℝ)
  exact ⟨n, s, hn.trans (by linarith), rfl⟩

private lemma exists_scaleLen [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) :
    ∃ x ∈ Icc 0 B, γ x = (2 : ℝ) ^ (-(n : ℤ)) * γ B := by
  have hR₀ : 0 < γ B := h.gamma_pos_of_pos hB
  have h2le : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hmem : (2 : ℝ) ^ (-(n : ℤ)) * γ B ∈ Icc (γ 0) (γ B) := by
    rw [h.map_zero]
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right h2le hR₀.le).trans_eq (one_mul _)⟩
  exact intermediate_value_Icc hB.le (h.continuousOn.mono Icc_subset_Ici_self) hmem

private noncomputable def scaleLen [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) : ℝ :=
  Classical.choose (exists_scaleLen h hB n)

private lemma scaleLen_mem_Icc [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) :
    scaleLen h hB n ∈ Icc 0 B :=
  (Classical.choose_spec (exists_scaleLen h hB n)).1

private lemma gamma_scaleLen [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) :
    γ (scaleLen h hB n) = (2 : ℝ) ^ (-(n : ℤ)) * γ B :=
  (Classical.choose_spec (exists_scaleLen h hB n)).2

private lemma scaleLen_pos [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) :
    0 < scaleLen h hB n := by
  rcases eq_or_lt_of_le (scaleLen_mem_Icc h hB n).1 with hEq | hlt
  · exfalso
    have hγ := gamma_scaleLen h hB n
    rw [← hEq, h.map_zero] at hγ
    linarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ))) (h.gamma_pos_of_pos hB)]
  · exact hlt

private lemma scaleLen_zero [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) :
    scaleLen h hB 0 = B := by
  refine h.strictMonoOn.injOn (mem_Ici.mpr (scaleLen_mem_Icc h hB 0).1) (mem_Ici.mpr hB.le) ?_
  simpa using gamma_scaleLen h hB 0

private lemma scaleLen_succ_lt [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) :
    scaleLen h hB (n + 1) < scaleLen h hB n := by
  by_contra hge
  push Not at hge
  have hmono := h.strictMonoOn.monotoneOn (mem_Ici.mpr (scaleLen_mem_Icc h hB n).1)
    (mem_Ici.mpr (scaleLen_mem_Icc h hB (n + 1)).1) hge
  rw [gamma_scaleLen h hB n, gamma_scaleLen h hB (n + 1)] at hmono
  have hlt : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  linarith [mul_lt_mul_of_pos_right hlt (h.gamma_pos_of_pos hB)]

private noncomputable def refineInterval (L : ℝ) (p : ℝ × ℝ) : List (ℝ × ℝ) :=
  if p.2 - p.1 ≤ L then [p]
  else
    let m : ℕ := ⌈(p.2 - p.1) / L⌉₊
    (List.range m).map fun (j : ℕ) ↦
      (p.1 + (j : ℝ) * (p.2 - p.1) / (m : ℝ), p.1 + ((j : ℝ) + 1) * (p.2 - p.1) / (m : ℝ))

private lemma mem_refineInterval_bounds {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ}
    (hp : L / 2 < p.2 - p.1) {q : ℝ × ℝ} (hq : q ∈ refineInterval L p) :
    p.1 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ p.2 ∧ L / 2 < q.2 - q.1 ∧ q.2 - q.1 ≤ L := by
  dsimp only [refineInterval] at hq
  split_ifs at hq with hle
  · simp only [List.mem_singleton] at hq; subst hq; exact ⟨le_rfl, by linarith, le_rfl, hp, hle⟩
  · push Not at hle
    set m : ℕ := ⌈(p.2 - p.1) / L⌉₊
    have hx_gt : 1 < (p.2 - p.1) / L := (one_lt_div hL).mpr hle
    have hm2 : 2 ≤ m := by
      by_contra hm
      have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
      linarith [Nat.le_ceil ((p.2 - p.1) / L)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hdiff_pos : 0 < p.2 - p.1 := by linarith
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hj
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hd_eq : (p.1 + ((j : ℝ) + 1) * (p.2 - p.1) / (m : ℝ)) -
        (p.1 + (j : ℝ) * (p.2 - p.1) / (m : ℝ)) = (p.2 - p.1) / (m : ℝ) := by ring
    have hd_pos : 0 < (p.2 - p.1) / (m : ℝ) := div_pos hdiff_pos hm_pos
    have hd_le_L : (p.2 - p.1) / (m : ℝ) ≤ L := by
      rw [div_le_iff₀ hm_pos, mul_comm, ← div_le_iff₀ hL]; exact Nat.le_ceil _
    have hd_gt_half : L / 2 < (p.2 - p.1) / (m : ℝ) := by
      have hlt_ceil : ((m - 1 : ℕ) : ℝ) < (p.2 - p.1) / L := Nat.lt_ceil.mp (by omega)
      have hm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
      have hlt2 : (m : ℝ) < 2 * ((p.2 - p.1) / L) := hm_le.trans_lt (by linarith)
      rw [div_lt_div_iff₀ two_pos hm_pos]
      have hmul := mul_lt_mul_of_pos_left hlt2 hL
      linarith [mul_div_cancel₀ (p.2 - p.1) hL.ne']
    refine ⟨?_, by linarith, ?_, by rwa [hd_eq], by rwa [hd_eq]⟩
    · have : 0 ≤ (j : ℝ) * (p.2 - p.1) / (m : ℝ) := by positivity
      linarith
    · have h1 : ((j : ℝ) + 1) * (p.2 - p.1) / (m : ℝ) ≤ p.2 - p.1 := by
        rw [div_le_iff₀ hm_pos, mul_comm (p.2 - p.1)]
        exact mul_le_mul_of_nonneg_right hj_le hdiff_pos.le
      linarith

private lemma biUnion_range_Ico (u d : ℝ) (hd : 0 ≤ d) :
    ∀ k : ℕ, (⋃ j ∈ List.range k, Ico (u + (j : ℝ) * d) (u + ((j : ℝ) + 1) * d)) =
      Ico u (u + (k : ℝ) * d)
  | 0 => by simp
  | k + 1 => by
    have hsplit : (⋃ j ∈ List.range (k + 1), Ico (u + (j : ℝ) * d) (u + ((j : ℝ) + 1) * d)) =
        (⋃ j ∈ List.range k, Ico (u + (j : ℝ) * d) (u + ((j : ℝ) + 1) * d)) ∪
          Ico (u + (k : ℝ) * d) (u + ((k : ℝ) + 1) * d) := by
      ext t
      simp only [List.range_succ, List.mem_append, List.mem_singleton, List.mem_range,
        mem_iUnion, mem_union]
      exact ⟨fun ⟨j, hj, htj⟩ ↦ hj.elim (fun h ↦ Or.inl ⟨j, h, htj⟩)
          (fun h ↦ Or.inr (h ▸ htj)),
        fun h ↦ h.elim (fun ⟨j, hj, htj⟩ ↦ ⟨j, Or.inl hj, htj⟩) (fun h ↦ ⟨k, Or.inr rfl, h⟩)⟩
    rw [hsplit, biUnion_range_Ico u d hd k,
      Ico_union_Ico_eq_Ico (by nlinarith) (by linarith), Nat.cast_add, Nat.cast_one]

private lemma biUnion_refineInterval {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ} (_hp : p.1 < p.2) :
    (⋃ q ∈ refineInterval L p, Ico q.1 q.2) = Ico p.1 p.2 := by
  dsimp only [refineInterval]; split_ifs with hle
  · simp
  · push Not at hle
    set m : ℕ := ⌈(p.2 - p.1) / L⌉₊
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (by linarith) hL)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    let d : ℝ := (p.2 - p.1) / (m : ℝ)
    have heq : (⋃ q ∈ (List.range m).map (fun (j : ℕ) ↦
        (p.1 + (j : ℝ) * (p.2 - p.1) / (m : ℝ), p.1 + ((j : ℝ) + 1) * (p.2 - p.1) / (m : ℝ))),
        Ico q.1 q.2) =
        ⋃ j ∈ List.range m, Ico (p.1 + (j : ℝ) * d) (p.1 + ((j : ℝ) + 1) * d) := by
      simp [List.mem_map, d, mul_div_assoc]
    rw [heq, biUnion_range_Ico p.1 d (div_nonneg (by linarith) (Nat.cast_nonneg m)) m]
    dsimp only [d]; rw [mul_div_cancel₀ _ hm_ne, add_sub_cancel]

private lemma pairwise_disjoint_refineInterval {L : ℝ} {p : ℝ × ℝ} (_hp : p.1 < p.2) :
    (refineInterval L p).Pairwise (fun q₁ q₂ ↦ Disjoint (Ico q₁.1 q₁.2) (Ico q₂.1 q₂.2)) := by
  dsimp only [refineInterval]; split_ifs with hle
  · simp
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i j} hij ↦ ?_
    set m : ℕ := ⌈(p.2 - p.1) / L⌉₊
    have h1 : ((i : ℝ) + 1) * ((p.2 - p.1) / (m : ℝ)) ≤ (j : ℝ) * ((p.2 - p.1) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij)
        (div_nonneg (by linarith) (Nat.cast_nonneg m))
    rw [Set.disjoint_left]; intro t ht1 ht2
    linarith [ht1.2, ht2.1, mul_div_assoc ((i : ℝ) + 1) (p.2 - p.1) (m : ℝ),
      mul_div_assoc (j : ℝ) (p.2 - p.1) (m : ℝ)]

private noncomputable def levelList [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) : ℕ → List (ℝ × ℝ)
  | 0 => [(0, B)]
  | n + 1 => (levelList h hB n).flatMap (refineInterval (scaleLen h hB (n + 1)))

private lemma mem_levelList_bounds [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) :
    ∀ (n : ℕ) {p : ℝ × ℝ}, p ∈ levelList h hB n →
      0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ B ∧
        scaleLen h hB n / 2 < p.2 - p.1 ∧ p.2 - p.1 ≤ scaleLen h hB n
  | 0, p, hp => by
    simp only [levelList, List.mem_singleton] at hp; subst hp
    rw [scaleLen_zero h hB]; exact ⟨le_rfl, hB, le_rfl, by linarith, by linarith⟩
  | n + 1, q, hq => by
    simp only [levelList, List.mem_flatMap] at hq; obtain ⟨p, hp, hqp⟩ := hq
    obtain ⟨hp0, _, hpB, hplo, _⟩ := mem_levelList_bounds h hB n hp
    obtain ⟨hq1, hqlt, hq2, hqlo, hqhi⟩ := mem_refineInterval_bounds (scaleLen_pos h hB (n + 1))
      (by linarith [scaleLen_succ_lt h hB n]) hqp
    exact ⟨hp0.trans hq1, hqlt, hq2.trans hpB, hqlo, hqhi⟩

private lemma biUnion_levelList [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) :
    ∀ n : ℕ, (⋃ p ∈ levelList h hB n, Ico p.1 p.2) = Ico 0 B
  | 0 => by simp [levelList]
  | n + 1 => by
    ext t; simp only [levelList, mem_iUnion, List.mem_flatMap, exists_prop]
    constructor
    · rintro ⟨q, ⟨p, hp, hqp⟩, htq⟩
      have htp : t ∈ Ico p.1 p.2 := by
        rw [← biUnion_refineInterval (scaleLen_pos h hB (n + 1))
          (mem_levelList_bounds h hB n hp).2.1]
        exact mem_iUnion₂.mpr ⟨q, hqp, htq⟩
      rw [← biUnion_levelList h hB n]; exact mem_iUnion₂.mpr ⟨p, hp, htp⟩
    · intro ht; rw [← biUnion_levelList h hB n] at ht
      obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp ht
      rw [← biUnion_refineInterval (scaleLen_pos h hB (n + 1))
        (mem_levelList_bounds h hB n hp).2.1] at htp
      obtain ⟨q, hqp, htq⟩ := mem_iUnion₂.mp htp
      exact ⟨q, ⟨p, hp, hqp⟩, htq⟩

private lemma pairwise_disjoint_levelList [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) :
    ∀ n : ℕ, (levelList h hB n).Pairwise (fun p₁ p₂ ↦ Disjoint (Ico p₁.1 p₁.2) (Ico p₂.1 p₂.2))
  | 0 => by simp [levelList]
  | n + 1 => by
    dsimp only [levelList]; rw [List.pairwise_flatMap]
    have hL : 0 < scaleLen h hB (n + 1) := scaleLen_pos h hB (n + 1)
    refine ⟨fun p hp ↦ pairwise_disjoint_refineInterval (mem_levelList_bounds h hB n hp).2.1, ?_⟩
    refine (pairwise_disjoint_levelList h hB n).imp_of_mem
      fun {p₁ p₂} hp₁ hp₂ hdisj q₁ hq₁ q₂ hq₂ ↦ hdisj.mono ?_ ?_
    · rw [← biUnion_refineInterval hL (mem_levelList_bounds h hB n hp₁).2.1]
      exact fun _ ht ↦ mem_iUnion₂.mpr ⟨q₁, hq₁, ht⟩
    · rw [← biUnion_refineInterval hL (mem_levelList_bounds h hB n hp₂).2.1]
      exact fun _ ht ↦ mem_iUnion₂.mpr ⟨q₂, hq₂, ht⟩

/-- Number of generation-`n` cells in the scale-refined interval tree on `[0, B)`. -/
noncomputable def modulusLevelCard [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) : ℕ :=
  (levelList h hB n).length

/-- Index type for generation-`n` cells in the scale-refined interval tree on `[0, B)`. -/
abbrev ModulusLevelIdx [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (n : ℕ) : Type :=
  Fin (modulusLevelCard h hB n)

/-- Cell type of the scale-refined interval tree on `[0, B)`, pairing a generation `n : ℕ` with a
level index `ModulusLevelIdx h hB n`. -/
abbrev ModulusTreeCell [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) : Type :=
  Σ n : ℕ, ModulusLevelIdx h hB n

private noncomputable def cellEndpoints [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) : ℝ × ℝ :=
  (levelList h hB Q.1)[Q.2.1]'(by simpa [modulusLevelCard] using Q.2.2)

private noncomputable def cellRealSet [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) : Set ℝ :=
  Ico (cellEndpoints Q).1 (cellEndpoints Q).2

/-- Subset of `X` represented by a cell `Q` in the scale-refined interval tree on `[0, B)`. -/
noncomputable def modulusCellSet [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) : Set X :=
  φ '' {s : ℝ≥0 | (s : ℝ) ∈ cellRealSet Q}

/-- Dyadic-modulus `α`-weight `(2 ^ (-Q.1)) ^ α` of a tree cell `Q` at generation `Q.1`. -/
noncomputable def modulusCellWeight [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (α : ℝ) (Q : ModulusTreeCell h hB) : ℝ≥0∞ :=
  (ENNReal.ofReal ((2 : ℝ) ^ (-(Q.1 : ℤ)))) ^ α

theorem modulusCellWeight_def [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (α : ℝ) :
    modulusCellWeight (h := h) (hB := hB) α =
      fun Q ↦ (ENNReal.ofReal ((2 : ℝ) ^ (-(Q.1 : ℤ)))) ^ α := by
  rfl

@[simp, grind =]
theorem modulusCellWeight_apply [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (α : ℝ) (Q : ModulusTreeCell h hB) :
    modulusCellWeight α Q = (ENNReal.ofReal ((2 : ℝ) ^ (-(Q.1 : ℤ)))) ^ α := by
  rfl

private lemma cellEndpoints_bounds [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (Q : ModulusTreeCell h hB) :
    0 ≤ (cellEndpoints Q).1 ∧ (cellEndpoints Q).1 < (cellEndpoints Q).2 ∧
      (cellEndpoints Q).2 ≤ B ∧
      scaleLen h hB Q.1 / 2 < (cellEndpoints Q).2 - (cellEndpoints Q).1 ∧
      (cellEndpoints Q).2 - (cellEndpoints Q).1 ≤ scaleLen h hB Q.1 :=
  mem_levelList_bounds h hB Q.1
    (List.getElem_mem (by simpa [modulusLevelCard] using Q.2.2))

theorem modulusCellSet_nonempty [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (Q : ModulusTreeCell h hB) :
    (modulusCellSet Q).Nonempty :=
  let hb := cellEndpoints_bounds Q
  ⟨φ ⟨(cellEndpoints Q).1, hb.1⟩, ⟨(cellEndpoints Q).1, hb.1⟩, ⟨le_rfl, hb.2.1⟩, rfl⟩

theorem modulusCellSet_subset_modulusBaseSet [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) :
    modulusCellSet Q ⊆ modulusBaseSet φ B :=
  image_mono fun _ ht ↦
    ⟨(cellEndpoints_bounds Q).1.trans ht.1, ht.2.trans_le (cellEndpoints_bounds Q).2.2.1⟩

/-- Unique generation-`0` index of the root cell `[0, B)` in the scale-refined interval tree. -/
noncomputable def modulusRootIdx [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) : ModulusLevelIdx h hB 0 :=
  ⟨0, by simp [modulusLevelCard, levelList]⟩

/-- Root cell of the scale-refined interval tree at generation `0`. -/
@[expose]
noncomputable def modulusRootCell [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) : ModulusTreeCell h hB :=
  ⟨0, modulusRootIdx h hB⟩

theorem modulusRootCell_fst [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) :
    (modulusRootCell h hB).1 = 0 := by
  rfl

@[simp]
theorem modulusCellSet_rootCell [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) :
    modulusCellSet (modulusRootCell h hB) = modulusBaseSet φ B := by
  simp [modulusCellSet, cellRealSet, cellEndpoints, modulusRootCell, modulusRootIdx, levelList,
    modulusBaseSet]

theorem modulusCellWeight_rootCell [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (α : ℝ) :
    modulusCellWeight α (modulusRootCell h hB) = 1 := by
  simp [modulusCellWeight, modulusRootCell]

private lemma disjoint_cellRealSet_of_ne [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    {k : ℕ} {i₁ i₂ : ModulusLevelIdx h hB k} (hne : i₁ ≠ i₂) :
    Disjoint (cellRealSet (⟨k, i₁⟩ : ModulusTreeCell h hB))
      (cellRealSet (⟨k, i₂⟩ : ModulusTreeCell h hB)) := by
  have hp := List.pairwise_iff_getElem.mp (pairwise_disjoint_levelList h hB k)
  have hi₁ : i₁.1 < (levelList h hB k).length := by simpa [modulusLevelCard] using i₁.2
  have hi₂ : i₂.1 < (levelList h hB k).length := by simpa [modulusLevelCard] using i₂.2
  rcases lt_trichotomy i₁.1 i₂.1 with hlt | hEq | hgt
  · exact hp i₁.1 i₂.1 hi₁ hi₂ hlt
  · exact absurd (Fin.ext hEq) hne
  · exact (hp i₂.1 i₁.1 hi₂ hi₁ hgt).symm

theorem eq_of_level_eq_of_modulusCellSet_inter_nonempty [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    {Q R : ModulusTreeCell h hB} (hl : Q.1 = R.1)
    (hne : (modulusCellSet Q ∩ modulusCellSet R).Nonempty) : Q = R := by
  rcases Q with ⟨k, i₁⟩; rcases R with ⟨k', i₂⟩; dsimp only at hl; subst hl
  by_contra hQR
  have hne_idx : i₁ ≠ i₂ := fun hEq ↦ hQR (by subst hEq; rfl)
  obtain ⟨_, ⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, hEq⟩⟩ := hne
  have hsEq : s₂ = s₁ := h.injective hEq; subst hsEq
  exact Set.disjoint_left.mp (disjoint_cellRealSet_of_ne hne_idx) hs₁ hs₂

private lemma exists_ancestor_idx [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) {k m : ℕ} (hk : k ≤ m) :
    ∀ i : ModulusLevelIdx h hB m, ∃ j : ModulusLevelIdx h hB k,
      cellRealSet (⟨m, i⟩ : ModulusTreeCell h hB) ⊆
        cellRealSet (⟨k, j⟩ : ModulusTreeCell h hB) := by
  induction hk with
  | refl => exact fun i ↦ ⟨i, Subset.rfl⟩
  | @step m' _ ih =>
    intro i
    have hi : i.1 < (levelList h hB (m' + 1)).length := by simpa [modulusLevelCard] using i.2
    have hmem : (levelList h hB (m' + 1))[i.1] ∈ levelList h hB (m' + 1) := List.getElem_mem hi
    simp only [levelList, List.mem_flatMap] at hmem; obtain ⟨p, hp, hqp⟩ := hmem
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj₀' : j₀ < modulusLevelCard h hB m' := by simpa [modulusLevelCard] using hj₀
    obtain ⟨j, hj_sub⟩ := ih ⟨j₀, hj₀'⟩
    refine ⟨j, Subset.trans ?_ hj_sub⟩
    dsimp only [cellRealSet, cellEndpoints]
    rw [← biUnion_refineInterval (scaleLen_pos h hB (m' + 1))
      (mem_levelList_bounds h hB m' hp).2.1]
    exact fun _ ht ↦ mem_iUnion₂.mpr ⟨_, hqp, ht⟩

/-- Generation-`k` ancestor index of a tree cell `Q` for `k ≤ Q.1`. -/
noncomputable def modulusCellAncestorIdx [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) (k : ℕ) (hk : k ≤ Q.1) : ModulusLevelIdx h hB k :=
  Classical.choose (exists_ancestor_idx h hB hk Q.2)

/-- Generation-`k` ancestor cell of `Q` (`k ≤ Q.1`) in the scale-refined interval tree. -/
@[expose]
noncomputable def modulusCellAncestor [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) (k : ℕ) (hk : k ≤ Q.1) : ModulusTreeCell h hB :=
  ⟨k, modulusCellAncestorIdx Q k hk⟩

theorem modulusCellAncestor_fst [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) (k : ℕ) (hk : k ≤ Q.1) :
    (modulusCellAncestor Q k hk).1 = k := by
  rfl

theorem modulusCellSet_subset_modulusCellAncestor [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q : ModulusTreeCell h hB) {k : ℕ} (hk : k ≤ Q.1) :
    modulusCellSet Q ⊆ modulusCellSet (modulusCellAncestor Q k hk) :=
  image_mono fun _ hs ↦ Classical.choose_spec (exists_ancestor_idx h hB hk Q.2) hs

@[simp]
theorem modulusCellAncestor_self [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (Q : ModulusTreeCell h hB) :
    modulusCellAncestor Q Q.1 le_rfl = Q := by
  obtain ⟨x, hx⟩ := modulusCellSet_nonempty Q
  exact eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
    ⟨x, modulusCellSet_subset_modulusCellAncestor Q le_rfl hx, hx⟩

theorem modulusCellAncestor_trans [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (Q : ModulusTreeCell h hB)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ Q.1) :
    modulusCellAncestor (modulusCellAncestor Q k hk) j hjk =
      modulusCellAncestor Q j (hjk.trans hk) := by
  obtain ⟨x, hx⟩ := modulusCellSet_nonempty Q
  exact eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
    ⟨x, modulusCellSet_subset_modulusCellAncestor _ hjk
      (modulusCellSet_subset_modulusCellAncestor Q hk hx),
      modulusCellSet_subset_modulusCellAncestor Q (hjk.trans hk) hx⟩

theorem modulusCellSet_dichotomy [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (Q R : ModulusTreeCell h hB) :
    Disjoint (modulusCellSet Q) (modulusCellSet R) ∨
      modulusCellSet Q ⊆ modulusCellSet R ∨ modulusCellSet R ⊆ modulusCellSet Q := by
  by_cases hdisj : Disjoint (modulusCellSet Q) (modulusCellSet R)
  · exact Or.inl hdisj
  obtain ⟨x, hxQ, hxR⟩ := Set.not_disjoint_iff_nonempty_inter.mp hdisj
  rcases le_total Q.1 R.1 with hle | hle
  · have hEq : modulusCellAncestor R Q.1 hle = Q :=
      eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
        ⟨x, modulusCellSet_subset_modulusCellAncestor R hle hxR, hxQ⟩
    exact Or.inr (Or.inr (hEq ▸ modulusCellSet_subset_modulusCellAncestor R hle))
  · have hEq : modulusCellAncestor Q R.1 hle = R :=
      eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
        ⟨x, modulusCellSet_subset_modulusCellAncestor Q hle hxQ, hxR⟩
    exact Or.inr (Or.inl (hEq ▸ modulusCellSet_subset_modulusCellAncestor Q hle))

theorem exists_modulusLevelIdx_of_mem_modulusBaseSet [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (k : ℕ) {x : X} (hx : x ∈ modulusBaseSet φ B) :
    ∃ i : ModulusLevelIdx h hB k, x ∈ modulusCellSet (⟨k, i⟩ : ModulusTreeCell h hB) := by
  obtain ⟨s, hs, rfl⟩ := hx; rw [← biUnion_levelList h hB k] at hs
  obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.mp hs; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hi' : i < modulusLevelCard h hB k := by simpa [modulusLevelCard] using hi
  exact ⟨⟨i, hi'⟩, s, hsp, rfl⟩

theorem measurableSet_modulusCellSet [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    (hsurj : Function.Surjective φ) {B : ℝ} {hB : 0 < B} (Q : ModulusTreeCell h hB) :
    MeasurableSet (modulusCellSet Q) := by
  have heq : modulusCellSet Q =
      (h.homeomorph hsurj).symm ⁻¹' ((Subtype.val : ℝ≥0 → ℝ) ⁻¹' cellRealSet Q) := by
    ext x; simp only [modulusCellSet, mem_image, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [h.homeomorph_symm_apply_apply hsurj]
      exact hs
    · intro hx
      exact ⟨(h.homeomorph hsurj).symm x, hx, h.apply_homeomorph_symm_apply hsurj x⟩
  rw [heq]
  exact (measurableSet_Ico.preimage NNReal.continuous_coe.measurable).preimage
    (h.homeomorph hsurj).symm.continuous.measurable

/-- Extended metric diameter upper bound `ediam (modulusCellSet Q) ≤ c₂ * γ B * 2 ^ (-Q.1)` for
any tree cell `Q`. -/
theorem ediam_modulusCellSet_le [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (Q : ModulusTreeCell h hB) :
    Metric.ediam (modulusCellSet Q) ≤ ENNReal.ofReal (c₂ * γ B * (2 : ℝ) ^ (-(Q.1 : ℤ))) := by
  refine Metric.ediam_le_of_forall_dist_le ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hb := cellEndpoints_bounds Q
  have hd_le : dist s t ≤ scaleLen h hB Q.1 := by
    change |(s : ℝ) - (t : ℝ)| ≤ _
    exact abs_le.mpr ⟨by linarith [hs.1, ht.2, hb.2.2.2.2], by linarith [hs.2, ht.1, hb.2.2.2.2]⟩
  have hγ_le : γ (dist s t) ≤ (2 : ℝ) ^ (-(Q.1 : ℤ)) * γ B := by
    rw [← gamma_scaleLen h hB Q.1]
    exact h.strictMonoOn.monotoneOn (mem_Ici.mpr dist_nonneg)
      (mem_Ici.mpr (scaleLen_pos h hB Q.1).le) hd_le
  calc dist (φ s) (φ t) ≤ c₂ * γ (dist s t) := h.dist_le s t
    _ ≤ c₂ * ((2 : ℝ) ^ (-(Q.1 : ℤ)) * γ B) := mul_le_mul_of_nonneg_left hγ_le h.c₂_pos.le
    _ = c₂ * γ B * (2 : ℝ) ^ (-(Q.1 : ℤ)) := by ring

/-- At most `5` generation-`k` tree cells can meet any open metric ball `ball x r` of radius
`r ≤ c₁ * γ B * 2 ^ (-k)`. -/
theorem card_modulusLevelIdx_inter_ball_le [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} (hsurj : Function.Surjective φ) {B : ℝ} {hB : 0 < B}
    (k : ℕ) (x : X) {r : ℝ} (hr : r ≤ c₁ * γ B * (2 : ℝ) ^ (-(k : ℤ)))
    [DecidablePred fun i : ModulusLevelIdx h hB k ↦
      (Metric.ball x r ∩ modulusCellSet (⟨k, i⟩ : ModulusTreeCell h hB)).Nonempty] :
    (Finset.univ.filter fun i : ModulusLevelIdx h hB k ↦
      (Metric.ball x r ∩ modulusCellSet (⟨k, i⟩ : ModulusTreeCell h hB)).Nonempty).card ≤ 5 := by
  set ℱ : Finset (ModulusLevelIdx h hB k) :=
    Finset.univ.filter fun i ↦
      (Metric.ball x r ∩ modulusCellSet (⟨k, i⟩ : ModulusTreeCell h hB)).Nonempty
  by_cases hle2 : ℱ.card ≤ 2
  · omega
  push Not at hle2; obtain ⟨s₀, rfl⟩ := hsurj x
  set L : ℝ := scaleLen h hB k; have hL_pos : 0 < L := scaleLen_pos h hB k
  let a : ℝ := (s₀ : ℝ) - L; let b : ℝ := (s₀ : ℝ) + L
  have hmeet : ∀ i ∈ ℱ, (Ioo a b ∩ cellRealSet (⟨k, i⟩ : ModulusTreeCell h hB)).Nonempty :=
    fun i hi ↦ by
      simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨_, ⟨hyB, s, hs, rfl⟩⟩ := hi; rw [Metric.mem_ball] at hyB
      have hγ_lt : γ (dist s s₀) < γ L := lt_of_mul_lt_mul_left (by
        calc c₁ * γ (dist s s₀) ≤ dist (φ s) (φ s₀) := h.le_dist s s₀
          _ < r := hyB
          _ ≤ c₁ * γ B * (2 : ℝ) ^ (-(k : ℤ)) := hr
          _ = c₁ * γ L := by rw [gamma_scaleLen h hB k]; ring) h.c₁_pos.le
      have hd_lt : dist s s₀ < L := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hγ_lt
          (h.strictMonoOn.monotoneOn (mem_Ici.mpr hL_pos.le) (mem_Ici.mpr dist_nonneg) hge)
      have habs : |(s : ℝ) - (s₀ : ℝ)| < L := hd_lt; rw [abs_lt] at habs
      exact ⟨(s : ℝ), ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩, hs⟩
  have hℱ_ne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  let uFun : ModulusLevelIdx h hB k → ℝ :=
    fun i ↦ (cellEndpoints (⟨k, i⟩ : ModulusTreeCell h hB)).1
  obtain ⟨i₁, hi₁ℱ, hi₁min⟩ := ℱ.exists_min_image uFun hℱ_ne
  obtain ⟨i₂, hi₂ℱ, hi₂max⟩ := ℱ.exists_max_image uFun hℱ_ne
  let 𝒢 : Finset (ModulusLevelIdx h hB k) := (ℱ.erase i₁).erase i₂
  have h𝒢_card : ℱ.card - 2 ≤ 𝒢.card := by
    have h1 := Finset.card_erase_of_mem hi₁ℱ
    have h2 : (ℱ.erase i₁).card - 1 ≤ 𝒢.card := by
      dsimp only [𝒢]; by_cases hi₂ : i₂ ∈ ℱ.erase i₁
      · exact Nat.le_of_eq (Finset.card_erase_of_mem hi₂).symm
      · rw [Finset.erase_eq_of_notMem hi₂]; omega
    omega
  have h𝒢_sub : ∀ i ∈ 𝒢, cellRealSet (⟨k, i⟩ : ModulusTreeCell h hB) ⊆ Ioo a b := fun i hi ↦ by
    have hi_ne₂ : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi' : i ∈ ℱ.erase i₁ := (Finset.mem_erase.mp hi).2
    have hi_ne₁ : i ≠ i₁ := (Finset.mem_erase.mp hi').1
    have hiℱ : i ∈ ℱ := (Finset.mem_erase.mp hi').2
    set p₁ := cellEndpoints (⟨k, i₁⟩ : ModulusTreeCell h hB)
    set p₂ := cellEndpoints (⟨k, i₂⟩ : ModulusTreeCell h hB)
    set p := cellEndpoints (⟨k, i⟩ : ModulusTreeCell h hB)
    have hv₁_le : p₁.2 ≤ p.1 := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp (disjoint_cellRealSet_of_ne hi_ne₁.symm)
        ⟨hi₁min i hiℱ, hlt⟩ ⟨le_rfl, (cellEndpoints_bounds ⟨k, i⟩).2.1⟩
    have hv_le₂ : p.2 ≤ p₂.1 := by
      by_contra hlt; push Not at hlt
      exact Set.disjoint_left.mp (disjoint_cellRealSet_of_ne hi_ne₂)
        ⟨hi₂max i hiℱ, hlt⟩ ⟨le_rfl, (cellEndpoints_bounds ⟨k, i₂⟩).2.1⟩
    obtain ⟨z₁, hz₁_ab, hz₁_c⟩ := hmeet i₁ hi₁ℱ; obtain ⟨z₂, hz₂_ab, hz₂_c⟩ := hmeet i₂ hi₂ℱ
    exact fun t ht ↦
      ⟨by linarith [hz₁_ab.1, hz₁_c.2, ht.1], by linarith [hz₂_ab.2, hz₂_c.1, ht.2]⟩
  let lenFun : ModulusLevelIdx h hB k → ℝ := fun i ↦
    (cellEndpoints (⟨k, i⟩ : ModulusTreeCell h hB)).2 -
      (cellEndpoints (⟨k, i⟩ : ModulusTreeCell h hB)).1
  have hsum_real_lt : (𝒢.card : ℝ) * (L / 2) < ∑ i ∈ 𝒢, lenFun i := by
    rw [show (𝒢.card : ℝ) * (L / 2) = ∑ _i ∈ 𝒢, (L / 2) by simp]
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝒢.card)
    exact Finset.sum_lt_sum (fun i _ ↦ (cellEndpoints_bounds ⟨k, i⟩).2.2.2.1.le)
      ⟨i₀, hi₀, (cellEndpoints_bounds ⟨k, i₀⟩).2.2.2.1⟩
  have hvol_le : ENNReal.ofReal (∑ i ∈ 𝒢, lenFun i) ≤ ENNReal.ofReal (2 * L) := by
    have hsum_vol : ENNReal.ofReal (∑ i ∈ 𝒢, lenFun i) =
        ∑ i ∈ 𝒢, volume (cellRealSet (⟨k, i⟩ : ModulusTreeCell h hB)) := by
      rw [ENNReal.ofReal_sum_of_nonneg
        (fun i _ ↦ sub_nonneg.mpr (cellEndpoints_bounds ⟨k, i⟩).2.1.le)]
      exact Finset.sum_congr rfl fun i _ ↦ (Real.volume_Ico (a := _) (b := _)).symm
    rw [hsum_vol, ← measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_cellRealSet_of_ne hne)
      (fun _ _ ↦ measurableSet_Ico)]
    exact (measure_mono (iUnion₂_subset h𝒢_sub)).trans_eq (by
      rw [Real.volume_Ioo]; dsimp [a, b]; ring_nf)
  have hsum_le_2L : ∑ i ∈ 𝒢, lenFun i ≤ 2 * L :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  have hcard_le3 : 𝒢.card < 4 := by exact_mod_cast (show (𝒢.card : ℝ) < 4 by nlinarith)
  omega

/-- Every family `𝒰` of cells in the scale-refined interval tree admits a pairwise-disjoint
maximal subfamily `ℳ ⊆ 𝒰` covering the same union with no larger `α`-weight sum. -/
theorem exists_pairwiseDisjoint_modulusTreeSubcover [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B}
    (α : ℝ) (𝒰 : Set (ModulusTreeCell h hB)) :
    ∃ ℳ : Set (ModulusTreeCell h hB),
      ℳ ⊆ 𝒰 ∧ (⋃ Q ∈ 𝒰, modulusCellSet Q) ⊆ (⋃ Q ∈ ℳ, modulusCellSet Q) ∧
      ℳ.Pairwise (fun Q R ↦ Disjoint (modulusCellSet Q) (modulusCellSet R)) ∧
      (∀ M ∈ ℳ, ∀ R ∈ 𝒰, modulusCellSet M ⊆ modulusCellSet R →
        modulusCellSet R = modulusCellSet M) ∧
      (∑' Q : ℳ, modulusCellWeight α Q.1) ≤ ∑' Q : 𝒰, modulusCellWeight α Q.1 := by
  classical
  let ℳ : Set (ModulusTreeCell h hB) :=
    {M ∈ 𝒰 |
      (∀ R ∈ 𝒰, modulusCellSet M ⊆ modulusCellSet R → modulusCellSet R = modulusCellSet M) ∧
        (∀ R ∈ 𝒰, modulusCellSet R = modulusCellSet M → M.1 ≤ R.1)}
  refine ⟨ℳ, fun _ hM ↦ hM.1, ?_, ?_, fun _ hM ↦ hM.2.1, ?_⟩
  · intro x hx; obtain ⟨Q₀, hQ₀, hxQ₀⟩ := mem_iUnion₂.mp hx
    have hchar : ∀ R : ModulusTreeCell h hB, modulusCellSet Q₀ ⊆ modulusCellSet R →
        ∃ j, ∃ hj : j ≤ Q₀.1,
          modulusCellSet R = modulusCellSet (modulusCellAncestor Q₀ j hj) := fun R hQR ↦ by
      obtain ⟨y, hy⟩ := modulusCellSet_nonempty Q₀
      rcases le_total R.1 Q₀.1 with hle | hle
      · have hEq : modulusCellAncestor Q₀ R.1 hle = R :=
          eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
            ⟨y, modulusCellSet_subset_modulusCellAncestor Q₀ hle hy, hQR hy⟩
        exact ⟨R.1, hle, congrArg modulusCellSet hEq.symm⟩
      · have hEq : modulusCellAncestor R Q₀.1 hle = Q₀ :=
          eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
            ⟨y, modulusCellSet_subset_modulusCellAncestor R hle (hQR hy), hy⟩
        exact ⟨Q₀.1, le_rfl,
          (Subset.antisymm (hEq ▸ modulusCellSet_subset_modulusCellAncestor R hle) hQR).trans
            (congrArg modulusCellSet (modulusCellAncestor_self Q₀).symm)⟩
    let P₁ : ℕ → Prop := fun j ↦
      ∃ hj : j ≤ Q₀.1, ∃ R ∈ 𝒰,
        modulusCellSet R = modulusCellSet (modulusCellAncestor Q₀ j hj)
    have hP₁ : ∃ j, P₁ j :=
      ⟨Q₀.1, le_rfl, Q₀, hQ₀, congrArg modulusCellSet (modulusCellAncestor_self Q₀).symm⟩
    let j₀ := Nat.find hP₁; obtain ⟨hj₀, R₀, hR₀𝒰, hR₀eq⟩ := Nat.find_spec hP₁
    let P₂ : ℕ → Prop := fun l ↦
      ∃ M ∈ 𝒰, M.1 = l ∧ modulusCellSet M = modulusCellSet (modulusCellAncestor Q₀ j₀ hj₀)
    have hP₂ : ∃ l, P₂ l := ⟨R₀.1, R₀, hR₀𝒰, rfl, hR₀eq⟩
    obtain ⟨M, hM𝒰, hMl, hMeq⟩ := Nat.find_spec hP₂
    have hQ₀M : modulusCellSet Q₀ ⊆ modulusCellSet M :=
      hMeq ▸ modulusCellSet_subset_modulusCellAncestor Q₀ hj₀
    refine mem_iUnion₂.mpr ⟨M, ⟨hM𝒰, fun R hR𝒰 hMR ↦ ?_, fun R hR𝒰 hRM ↦ ?_⟩, hQ₀M hxQ₀⟩
    · obtain ⟨j, hj, hRj⟩ := hchar R (hQ₀M.trans hMR)
      have hj₀_le : j₀ ≤ j := Nat.find_min' hP₁ ⟨hj, R, hR𝒰, hRj⟩
      have hanc_eq : modulusCellAncestor (modulusCellAncestor Q₀ j hj) j₀ hj₀_le =
          modulusCellAncestor Q₀ j₀ hj₀ :=
        modulusCellAncestor_trans Q₀ hj₀_le hj
      refine Subset.antisymm ?_ hMR
      rw [hRj, hMeq, ← hanc_eq]; exact modulusCellSet_subset_modulusCellAncestor _ hj₀_le
    · rw [hMl]; exact Nat.find_min' hP₂ ⟨R, hR𝒰, rfl, hRM.trans hMeq⟩
  · intro Q hQ R hR hQR
    rcases modulusCellSet_dichotomy Q R with hdisj | hsub | hsub
    · exact hdisj
    · have hEqSet := hQ.2.1 R hR.1 hsub; obtain ⟨y, hy⟩ := modulusCellSet_nonempty Q
      exact absurd (eq_of_level_eq_of_modulusCellSet_inter_nonempty
        (le_antisymm (hQ.2.2 R hR.1 hEqSet) (hR.2.2 Q hQ.1 hEqSet.symm))
        ⟨y, hy, hEqSet ▸ hy⟩) hQR
    · have hEqSet := hR.2.1 Q hQ.1 hsub; obtain ⟨y, hy⟩ := modulusCellSet_nonempty R
      exact absurd (eq_of_level_eq_of_modulusCellSet_inter_nonempty
        (le_antisymm (hQ.2.2 R hR.1 hEqSet.symm) (hR.2.2 Q hQ.1 hEqSet))
        ⟨y, hEqSet ▸ hy, hy⟩) hQR
  · exact tsum_comp_le_tsum_of_injective
      (f := fun Q : ℳ ↦ (⟨Q.1, Q.2.1⟩ : 𝒰))
      (fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val (p := (· ∈ 𝒰))) hEq))
      (fun Q : 𝒰 ↦ modulusCellWeight α Q.1)

/-- Unlimited-scale dyadic-modulus net content of a subset `A ⊆ X` relative to the scale-refined
interval tree on `[0, B)` at exponent `α : ℝ`. -/
noncomputable def modulusTreeContent [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (α : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (𝒰 : Set (ModulusTreeCell h hB)) (_ : A ⊆ ⋃ Q ∈ 𝒰, modulusCellSet Q),
    ∑' Q : 𝒰, modulusCellWeight α Q.1

theorem modulusTreeContent_def [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (α : ℝ) (A : Set X) :
    modulusTreeContent h hB α A =
      ⨅ (𝒰 : Set (ModulusTreeCell h hB)) (_ : A ⊆ ⋃ Q ∈ 𝒰, modulusCellSet Q),
        ∑' Q : 𝒰, modulusCellWeight α Q.1 := by
  rfl

theorem modulusTreeContent_mono [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} {α : ℝ}
    {A₁ A₂ : Set X} (hsub : A₁ ⊆ A₂) :
    modulusTreeContent h hB α A₁ ≤ modulusTreeContent h hB α A₂ :=
  le_iInf₂ fun 𝒰 hcov ↦ iInf₂_le 𝒰 (hsub.trans hcov)

@[simp]
theorem modulusTreeContent_empty [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (α : ℝ) :
    modulusTreeContent h hB α ∅ = 0 := by
  refine le_antisymm ?_ zero_le
  refine (iInf₂_le
    (f := fun (𝒰 : Set (ModulusTreeCell h hB)) (_ : (∅ : Set X) ⊆ ⋃ Q ∈ 𝒰, modulusCellSet Q) ↦
      ∑' Q : 𝒰, modulusCellWeight α Q.1) ∅ (empty_subset _)).trans ?_
  simp

theorem modulusTreeContent_le_one [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (h : IsModulusCommensurate φ γ c₁ c₂) {B : ℝ} (hB : 0 < B) (α : ℝ)
    {A : Set X} (hA : A ⊆ modulusBaseSet φ B) : modulusTreeContent h hB α A ≤ 1 := by
  have hcov : A ⊆ ⋃ Q ∈ ({modulusRootCell h hB} : Set (ModulusTreeCell h hB)),
      modulusCellSet Q := by
    simpa [modulusCellSet_rootCell] using hA
  refine (iInf₂_le
    (f := fun (𝒰 : Set (ModulusTreeCell h hB)) (_ : A ⊆ ⋃ Q ∈ 𝒰, modulusCellSet Q) ↦
      ∑' Q : 𝒰, modulusCellWeight α Q.1) {modulusRootCell h hB} hcov).trans ?_
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  have hdef : (default : ({modulusRootCell h hB} : Set (ModulusTreeCell h hB))).1 =
      modulusRootCell h hB :=
    mem_singleton_iff.mp (default : ({modulusRootCell h hB} : Set (ModulusTreeCell h hB))).2
  rw [hdef, modulusCellWeight_rootCell]

private lemma tsum_finset_sum_ennreal {ι κ : Type*} (s : Finset κ) (f : κ → ι → ℝ≥0∞) :
    ∑' i : ι, ∑ k ∈ s, f k i = ∑ k ∈ s, ∑' i : ι, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]

private lemma tsum_union_le_add {ι : Type*} (A B : Set ι) (f : ι → ℝ≥0∞) :
    (∑' x : (A ∪ B : Set ι), f x.1) ≤ (∑' x : A, f x.1) + ∑' x : B, f x.1 := by
  rw [tsum_subtype (A ∪ B) f, tsum_subtype A f, tsum_subtype B f, ← tsum_add]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B
  · rw [indicator_of_mem (mem_union_left B hA), indicator_of_mem hA, indicator_of_mem hB]
    exact le_self_add
  · simp [indicator_of_mem (mem_union_left B hA), indicator_of_mem hA, indicator_of_notMem hB]
  · simp [indicator_of_mem (mem_union_right A hB), indicator_of_notMem hA, indicator_of_mem hB]
  · have hnot : x ∉ A ∪ B := fun hu ↦ hu.elim hA hB
    simp [indicator_of_notMem hnot, indicator_of_notMem hA, indicator_of_notMem hB]

theorem modulusTreeContent_union_le [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} {α : ℝ} (A₁ A₂ : Set X) :
    modulusTreeContent h hB α (A₁ ∪ A₂) ≤
      modulusTreeContent h hB α A₁ + modulusTreeContent h hB α A₂ := by
  classical
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  by_cases h1 : modulusTreeContent h hB α A₁ = ⊤
  · rw [h1, top_add, top_add]; exact le_top
  by_cases h2 : modulusTreeContent h hB α A₂ = ⊤
  · rw [h2, add_top, top_add]; exact le_top
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  have hlt₁ := ENNReal.lt_add_right h1 hε2.ne'; have hlt₂ := ENNReal.lt_add_right h2 hε2.ne'
  rw [modulusTreeContent, iInf_lt_iff] at hlt₁ hlt₂
  obtain ⟨𝒰₁, hlt₁⟩ := hlt₁; rw [iInf_lt_iff] at hlt₁; obtain ⟨hcov₁, hsum₁⟩ := hlt₁
  obtain ⟨𝒰₂, hlt₂⟩ := hlt₂; rw [iInf_lt_iff] at hlt₂; obtain ⟨hcov₂, hsum₂⟩ := hlt₂
  have hcov : A₁ ∪ A₂ ⊆ ⋃ Q ∈ (𝒰₁ ∪ 𝒰₂), modulusCellSet Q := by
    rintro x (hx | hx)
    · obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov₁ hx); exact mem_iUnion₂.mpr ⟨Q, Or.inl hQ, hxQ⟩
    · obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (hcov₂ hx); exact mem_iUnion₂.mpr ⟨Q, Or.inr hQ, hxQ⟩
  refine (iInf₂_le (𝒰₁ ∪ 𝒰₂) hcov).trans
    (((tsum_union_le_add 𝒰₁ 𝒰₂ (modulusCellWeight α)).trans
      (add_le_add hsum₁.le hsum₂.le)).trans_eq ?_)
  calc (modulusTreeContent h hB α A₁ + (ε : ℝ≥0∞) / 2) +
        (modulusTreeContent h hB α A₂ + (ε : ℝ≥0∞) / 2)
      = modulusTreeContent h hB α A₁ + modulusTreeContent h hB α A₂ +
          ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ac_rfl
    _ = modulusTreeContent h hB α A₁ + modulusTreeContent h hB α A₂ + (ε : ℝ≥0∞) := by
          rw [ENNReal.add_halves]

/-- Strict positivity of `α`-Hausdorff measure implies strict positivity of the dyadic-modulus net
content `modulusTreeContent h hB α A` (`0 ≤ α`). -/
theorem modulusTreeContent_pos_of_hausdorffMeasure_pos [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α) {A : Set X} (hH : 0 < μH[α] A) :
    0 < modulusTreeContent h hB α A := by
  classical
  by_contra hle0; have h0 : modulusTreeContent h hB α A = 0 := le_bot_iff.mp (not_lt.mp hle0)
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x, hxA⟩
    · simp at hH
    have h1 : (1 : ℝ≥0∞) ≤ modulusTreeContent h hB 0 A := le_iInf₂ fun 𝒰 h𝒰 ↦ by
      obtain ⟨Q, hQ, _⟩ := mem_iUnion₂.mp (h𝒰 hxA)
      simpa [modulusCellWeight] using le_tsum (fun R : 𝒰 ↦ modulusCellWeight 0 R.1) ⟨Q, hQ⟩
    exact not_lt_of_ge (h0 ▸ h1) zero_lt_one
  refine hH.ne' ?_; rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
  set D : ℝ := c₂ * γ B; have hD_pos : 0 < D := mul_pos h.c₂_pos (h.gamma_pos_of_pos hB)
  have hD_top : ENNReal.ofReal D ^ α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top
  have hD_ne0 : ENNReal.ofReal D ^ α ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hD_pos) ENNReal.ofReal_ne_top).ne'
  have hδ1 : (0 : ℝ≥0∞) < (r / ENNReal.ofReal D) ^ α := by
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.top_rpow_of_pos hα_pos]
      exact ENNReal.zero_lt_top
    · exact ENNReal.rpow_pos (ENNReal.div_pos hr.ne' ENNReal.ofReal_ne_top)
        (ENNReal.div_ne_top hr_top (ENNReal.ofReal_pos.mpr hD_pos).ne')
  have hlt : modulusTreeContent h hB α A < min ((r / ENNReal.ofReal D) ^ α)
      ((ε : ℝ≥0∞) / (ENNReal.ofReal D ^ α)) :=
    h0 ▸ lt_min hδ1 (ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hD_top)
  rw [modulusTreeContent, iInf_lt_iff] at hlt
  obtain ⟨𝒰, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; obtain ⟨h𝒰cov, h𝒰sum⟩ := hlt
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat 𝒰
  let t' : ℕ → Set X := fun k ↦
    if hex : ∃ Q : 𝒰, emb Q = k then modulusCellSet (Classical.choose hex).1 else ∅
  have ht'_cov : A ⊆ ⋃ k : ℕ, t' k := fun x hx ↦ by
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp (h𝒰cov hx)
    have hex : ∃ R : 𝒰, emb R = emb ⟨Q, hQ⟩ := ⟨⟨Q, hQ⟩, rfl⟩
    exact mem_iUnion.mpr ⟨emb ⟨Q, hQ⟩, by
      simp only [t', dite_eq_left hex, hemb (Classical.choose_spec hex)]; exact hxQ⟩
  have ht'_diam : ∀ k : ℕ, Metric.ediam (t' k) ≤ r := fun k ↦ by
    dsimp only [t']; split_ifs with hex
    · set Q := Classical.choose hex
      have hw_lt : modulusCellWeight α Q.1 < (r / ENNReal.ofReal D) ^ α :=
        (le_tsum (fun R : 𝒰 ↦ modulusCellWeight α R.1) Q).trans_lt
          (h𝒰sum.trans_le (min_le_left _ _))
      have hside : ENNReal.ofReal ((2 : ℝ) ^ (-(Q.1.1 : ℤ))) ≤ r / ENNReal.ofReal D := by
        by_contra hgt; push Not at hgt; exact hw_lt.not_ge (ENNReal.rpow_le_rpow hgt.le hα)
      exact ((ediam_modulusCellSet_le Q.1).trans_eq (ENNReal.ofReal_mul hD_pos.le)).trans
        ((mul_le_mul_right hside _).trans_eq
          (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hD_pos).ne' ENNReal.ofReal_ne_top))
    · simp
  refine iInf₂_le_of_le t' ht'_cov (iInf_le_of_le ht'_diam ?_)
  let g : ℕ → ℝ≥0∞ := fun k ↦
    if hex : ∃ Q : 𝒰, emb Q = k then
      ENNReal.ofReal D ^ α * modulusCellWeight α (Classical.choose hex).1
    else 0
  have hterm : ∀ k : ℕ, (⨆ (_ : (t' k).Nonempty), Metric.ediam (t' k) ^ α) ≤ g k := fun k ↦ by
    dsimp only [t', g]; split_ifs with hex
    · refine iSup_le fun _ ↦ (ENNReal.rpow_le_rpow (ediam_modulusCellSet_le _) hα).trans_eq ?_
      rw [ENNReal.ofReal_mul hD_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hα, modulusCellWeight]
    · simp
  have hsupp : Function.support g ⊆ range emb := fun k hk ↦ by
    rw [Function.mem_support] at hk; by_contra hnot; exact hk (dite_eq_right fun hex ↦ hnot hex)
  calc ∑' k : ℕ, ⨆ (_ : (t' k).Nonempty), Metric.ediam (t' k) ^ α
      ≤ ∑' Q : 𝒰, g (emb Q) :=
        (tsum_le_tsum hterm).trans_eq (Function.Injective.tsum_eq hemb hsupp).symm
    _ = ENNReal.ofReal D ^ α * ∑' Q : 𝒰, modulusCellWeight α Q.1 := by
        rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun Q ↦ ?_
        have hex : ∃ R : 𝒰, emb R = emb Q := ⟨Q, rfl⟩
        simp only [g, dite_eq_left hex, hemb (Classical.choose_spec hex)]
    _ ≤ ENNReal.ofReal D ^ α * ((ε : ℝ≥0∞) / ENNReal.ofReal D ^ α) :=
        mul_le_mul_right (h𝒰sum.trans_le (min_le_right _ _)).le _
    _ = (ε : ℝ≥0∞) := ENNReal.mul_div_cancel hD_ne0 hD_top

/-- **Upward continuity of dyadic-modulus net content** (Davies–Howroyd): along any monotone
increasing sequence `A : ℕ → Set X` of subsets of `modulusBaseSet φ B`,
`modulusTreeContent h hB α (⋃ k, A k) = ⨆ k, modulusTreeContent h hB α (A k)`. -/
theorem modulusTreeContent_iUnion_of_monotone [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} {α : ℝ}
    {A : ℕ → Set X} (hmono : Monotone A) (hsub : ∀ k, A k ⊆ modulusBaseSet φ B) :
    modulusTreeContent h hB α (⋃ k, A k) = ⨆ k, modulusTreeContent h hB α (A k) := by
  classical
  refine le_antisymm ?_ (iSup_le fun k ↦ modulusTreeContent_mono (subset_iUnion A k))
  set L : ℝ≥0∞ := ⨆ k, modulusTreeContent h hB α (A k)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hpick : ∀ k : ℕ, ∃ 𝒰 : Set (ModulusTreeCell h hB),
      A k ⊆ ⋃ Q ∈ 𝒰, modulusCellSet Q ∧ (∑' Q : 𝒰, modulusCellWeight α Q.1) ≤
        modulusTreeContent h hB α (A k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := fun k ↦ by
    have hη : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
      ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne'
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    have hlt := ENNReal.lt_add_right
      ((modulusTreeContent_le_one h hB α (hsub k)).trans_lt ENNReal.one_lt_top).ne hη.ne'
    rw [modulusTreeContent, iInf_lt_iff] at hlt
    obtain ⟨𝒰₀, hlt⟩ := hlt; rw [iInf_lt_iff] at hlt; obtain ⟨hcov₀, hsum₀⟩ := hlt
    obtain ⟨ℳ₀, _, hℳcov, _, _, hℳle⟩ := exists_pairwiseDisjoint_modulusTreeSubcover α 𝒰₀
    exact ⟨ℳ₀, hcov₀.trans hℳcov, hℳle.trans hsum₀.le⟩
  choose 𝒰 h𝒰cov h𝒰sum using hpick
  obtain ⟨ℳ, hℳsub, hℳcov, hℳdisj, hℳmax, _⟩ :=
    exists_pairwiseDisjoint_modulusTreeSubcover α (⋃ k, 𝒰 k)
  refine (iInf₂_le ℳ ((iUnion_subset fun k ↦
    (h𝒰cov k).trans (biUnion_subset_biUnion_left (subset_iUnion 𝒰 k))).trans hℳcov)).trans ?_
  rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
  have hQ_ex : ∀ Q : ℳ, ∃ k : ℕ, Q.1 ∈ 𝒰 k := fun Q ↦ mem_iUnion.mp (hℳsub Q.2)
  let idx : ℳ → ℕ := fun Q ↦ Nat.find (hQ_ex Q)
  have hidx_mem : ∀ Q : ℳ, Q.1 ∈ 𝒰 (idx Q) := fun Q ↦ Nat.find_spec (hQ_ex Q)
  let N : ℕ := F.sup idx
  let Fk : ℕ → Finset ℳ := fun k ↦ F.filter fun Q ↦ idx Q = k
  let subN : ℳ → Set (ModulusTreeCell h hB) := fun Q ↦
    {R ∈ 𝒰 N | modulusCellSet R ⊆ modulusCellSet Q.1}
  have hR_sub_Q : ∀ (Q : ℳ) (R : ModulusTreeCell h hB), R ∈ 𝒰 N →
      (modulusCellSet R ∩ modulusCellSet Q.1).Nonempty →
      modulusCellSet R ⊆ modulusCellSet Q.1 := fun Q R hRN hne ↦ by
    rcases modulusCellSet_dichotomy R Q.1 with hdisj | hRQ | hQR
    · exact ((Set.disjoint_iff_inter_eq_empty.mp hdisj ▸ hne).elim fun _ hfalse ↦ hfalse).elim
    · exact hRQ
    · exact (hℳmax Q.1 Q.2 R (mem_iUnion.mpr ⟨N, hRN⟩) hQR).le
  have hFk_bound : ∀ k ∈ Finset.range (N + 1),
      ∑ Q ∈ Fk k, modulusCellWeight α Q.1 ≤
        (∑ Q ∈ Fk k, ∑' R : subN Q, modulusCellWeight α R.1) +
          (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := fun k hk ↦ by
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let Fk_set : Set (ModulusTreeCell h hB) := Subtype.val '' (Fk k : Set ℳ)
    let keep : Set (ModulusTreeCell h hB) := 𝒰 k \ Fk_set
    let repl : Set (ModulusTreeCell h hB) := ⋃ Q ∈ Fk k, subN Q
    have hFk_sub : Fk_set ⊆ 𝒰 k := by
      rintro _ ⟨Q, hQ, rfl⟩; simpa [(Finset.mem_filter.mp hQ).2] using hidx_mem Q
    have hcov_k : A k ⊆ ⋃ R ∈ (keep ∪ repl), modulusCellSet R := fun x hxAk ↦ by
      obtain ⟨Q₀, hQ₀k, hxQ₀⟩ := mem_iUnion₂.mp (h𝒰cov k hxAk)
      by_cases hQ₀F : Q₀ ∈ Fk_set
      · obtain ⟨Q, hQFk, rfl⟩ := hQ₀F
        obtain ⟨R, hRN, hxR⟩ := mem_iUnion₂.mp (h𝒰cov N (hmono hkN hxAk))
        exact mem_iUnion₂.mpr ⟨R,
          Or.inr (mem_iUnion₂.mpr ⟨Q, hQFk, hRN, hR_sub_Q Q R hRN ⟨x, hxR, hxQ₀⟩⟩), hxR⟩
      · exact mem_iUnion₂.mpr ⟨Q₀, Or.inl ⟨hQ₀k, hQ₀F⟩, hxQ₀⟩
    have hrepl_le : (∑' R : repl, modulusCellWeight α R.1) ≤
        ∑ Q ∈ Fk k, ∑' R : subN Q, modulusCellWeight α R.1 := by
      simp_rw [tsum_subtype _ (modulusCellWeight α)]; rw [← tsum_finset_sum_ennreal]
      refine tsum_le_tsum fun R ↦ ?_
      by_cases hR : R ∈ repl
      · obtain ⟨Q, hQFk, hRQ⟩ := mem_iUnion₂.mp hR
        rw [indicator_of_mem hR, ← indicator_of_mem hRQ (modulusCellWeight α)]
        exact Finset.single_le_sum (f := fun Q' ↦ (subN Q').indicator (modulusCellWeight α) R)
          (fun _ _ ↦ zero_le) hQFk
      · simp [indicator_of_notMem hR]
    have hsplit_Uk : (∑' R : 𝒰 k, modulusCellWeight α R.1) =
        (∑ Q ∈ Fk k, modulusCellWeight α Q.1) + ∑' R : keep, modulusCellWeight α R.1 := by
      have hfin : ∑ Q ∈ Fk k, modulusCellWeight α Q.1 =
          ∑' R : ModulusTreeCell h hB, Fk_set.indicator (modulusCellWeight α) R := by
        rw [← Finset.sum_image (f := modulusCellWeight α) (g := Subtype.val)
            (fun _ _ _ _ hEq ↦ Subtype.ext hEq), tsum_eq_sum (s := (Fk k).image Subtype.val)]
        · exact Finset.sum_congr rfl fun R hR ↦
            (indicator_of_mem (by simpa [Fk_set] using hR : R ∈ Fk_set) _).symm
        · exact fun R hR ↦ indicator_of_notMem (by simpa [Fk_set] using hR : R ∉ Fk_set) _
      rw [tsum_subtype (𝒰 k) (modulusCellWeight α), tsum_subtype keep (modulusCellWeight α),
        hfin, ← tsum_add]
      refine tsum_congr fun R ↦ ?_
      by_cases hR : R ∈ Fk_set
      · have hnot : R ∉ keep := fun hk' ↦ hk'.2 hR
        simp [indicator_of_mem (hFk_sub hR), indicator_of_mem hR, indicator_of_notMem hnot]
      · by_cases hRU : R ∈ 𝒰 k
        · have hk' : R ∈ keep := ⟨hRU, hR⟩
          simp [indicator_of_mem hRU, indicator_of_notMem hR, indicator_of_mem hk']
        · have hnot : R ∉ keep := fun hk' ↦ hRU hk'.1
          simp [indicator_of_notMem hRU, indicator_of_notMem hR, indicator_of_notMem hnot]
    have hkeep_fin : ∑' R : keep, modulusCellWeight α R.1 ≠ ⊤ := by
      have hle : ∑' R : keep, modulusCellWeight α R.1 ≤ ∑' R : 𝒰 k, modulusCellWeight α R.1 :=
        hsplit_Uk ▸ le_add_self
      exact (hle.trans_lt ((h𝒰sum k).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(modulusTreeContent_le_one h hB α (hsub k)).trans_lt ENNReal.one_lt_top,
          ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.pow_lt_top (ENNReal.inv_ne_top.mpr two_ne_zero).lt_top)⟩))).ne
    refine (ENNReal.add_le_add_iff_right hkeep_fin).mp ?_
    calc (∑ Q ∈ Fk k, modulusCellWeight α Q.1) + ∑' R : keep, modulusCellWeight α R.1
        = ∑' R : 𝒰 k, modulusCellWeight α R.1 := hsplit_Uk.symm
      _ ≤ modulusTreeContent h hB α (A k) + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) := h𝒰sum k
      _ ≤ ((∑' R : keep, modulusCellWeight α R.1) +
            ∑ Q ∈ Fk k, ∑' R : subN Q, modulusCellWeight α R.1) +
            (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
          add_le_add_left ((iInf₂_le (keep ∪ repl) hcov_k).trans
            ((tsum_union_le_add keep repl (modulusCellWeight α)).trans
              (add_le_add_right hrepl_le _))) _
      _ = ((∑ Q ∈ Fk k, ∑' R : subN Q, modulusCellWeight α R.1) +
            (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2)) + ∑' R : keep, modulusCellWeight α R.1 := by
          ac_rfl
  have hsubN_sum : ∑ Q ∈ F, ∑' R : subN Q, modulusCellWeight α R.1 ≤
      ∑' R : 𝒰 N, modulusCellWeight α R.1 := by
    simp_rw [tsum_subtype _ (modulusCellWeight α)]; rw [← tsum_finset_sum_ennreal]
    refine tsum_le_tsum fun R ↦ ?_
    by_cases hex : ∃ Q ∈ F, R ∈ subN Q
    · obtain ⟨Q₀, hQ₀F, hRQ₀⟩ := hex
      have huniq : ∀ Q ∈ F, Q ≠ Q₀ → R ∉ subN Q := fun Q _ hne hRQ ↦ by
        obtain ⟨x, hxR⟩ := modulusCellSet_nonempty R
        exact Set.disjoint_left.mp (hℳdisj Q.2 Q₀.2 (fun hEq ↦ hne (Subtype.ext hEq)))
          (hRQ.2 hxR) (hRQ₀.2 hxR)
      rw [Finset.sum_eq_single Q₀ (fun Q hQF hne ↦ indicator_of_notMem (huniq Q hQF hne) _)
        (fun hnot ↦ (hnot hQ₀F).elim), indicator_of_mem hRQ₀, indicator_of_mem hRQ₀.1]
    · push Not at hex
      rw [Finset.sum_eq_zero fun Q hQF ↦ indicator_of_notMem (hex Q hQF) _]; exact zero_le
  have hgeom : ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
      (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2) ≤ (ε : ℝ≥0∞) := by
    have hpow : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
        ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) ≤ 1 := fun m ↦ by
      induction m with
      | zero => simp [ENNReal.inv_le_one]
      | succ m ih =>
        rw [Finset.sum_range_succ, add_assoc,
          show ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (m + 2) =
            ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) by
            rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]]
        exact ih
    rw [← Finset.mul_sum, ← mul_add]
    exact (mul_le_mul_right (hpow (N + 1)) _).trans_eq (mul_one _)
  have hmaps : ∀ Q ∈ F, idx Q ∈ Finset.range (N + 1) :=
    fun Q hQ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hQ))
  calc ∑ Q ∈ F, modulusCellWeight α Q.1
      = ∑ k ∈ Finset.range (N + 1), ∑ Q ∈ Fk k, modulusCellWeight α Q.1 :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ (∑ Q ∈ F, ∑' R : subN Q, modulusCellWeight α R.1) +
          ∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) :=
        (Finset.sum_le_sum hFk_bound).trans_eq (by
          rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to hmaps])
    _ ≤ modulusTreeContent h hB α (A N) +
          (∑ k ∈ Finset.range (N + 1), (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (k + 2) +
            (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (N + 2)) :=
        (add_le_add_left (hsubN_sum.trans (h𝒰sum N)) _).trans_eq (by ac_rfl)
    _ ≤ L + (ε : ℝ≥0∞) := add_le_add (le_iSup (fun k ↦ modulusTreeContent h hB α (A k)) N) hgeom

/-- Upper bound on the dyadic-modulus net content of the intersection of `modulusBaseSet φ B` with
an open metric ball `ball x r`. -/
theorem modulusTreeContent_inter_ball_le [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} (hsurj : Function.Surjective φ) {B : ℝ} {hB : 0 < B}
    {α : ℝ} (hα : 0 ≤ α) (x : X) {r : ℝ} (hr : 0 < r) :
    modulusTreeContent h hB α (modulusBaseSet φ B ∩ Metric.ball x r) ≤
      5 * ENNReal.ofReal (2 / (c₁ * γ B)) ^ α * ENNReal.ofReal r ^ α := by
  classical
  set cR : ℝ := c₁ * γ B; have hcR_pos : 0 < cR := mul_pos h.c₁_pos (h.gamma_pos_of_pos hB)
  by_cases hge : cR ≤ r
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / cR) ^ α * ENNReal.ofReal r ^ α := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.ofReal_mul (by positivity)]
      have h2 : (1 : ℝ) ≤ (2 / cR) * r := by
        have : cR / cR ≤ (2 / cR) * r := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]; nlinarith [inv_pos.mpr hcR_pos]
        rwa [div_self hcR_pos.ne'] at this
      simpa using ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2) hα
    exact ((modulusTreeContent_mono inter_subset_left).trans
      (modulusTreeContent_le_one h hB α Subset.rfl)).trans
      ((h1.trans (by simpa using mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 5) _)).trans_eq
        (mul_assoc ..).symm)
  push Not at hge
  have hS : ∃ k : ℕ, cR * (2 : ℝ) ^ (-(k : ℤ)) ≤ r := by
    have hpow : Tendsto (fun k : ℕ ↦ cR * (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
      rw [show (fun k : ℕ ↦ cR * (2 : ℝ) ^ (-(k : ℤ))) = fun k ↦ cR * ((2 : ℝ)⁻¹) ^ k from
        funext fun k ↦ by rw [zpow_neg, zpow_natCast, inv_pow]]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul cR
    exact (hpow.eventually (ge_mem_nhds hr)).exists
  let k := Nat.find hS; have hk_le : cR * (2 : ℝ) ^ (-(k : ℤ)) ≤ r := Nat.find_spec hS
  have hk_pos : 0 < k := by
    by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0] at hk_le; norm_num at hk_le; linarith
  let k' : ℕ := k - 1
  have hr_lt : r ≤ cR * (2 : ℝ) ^ (-(k' : ℤ)) :=
    le_of_not_ge (Nat.find_min hS (Nat.sub_lt hk_pos zero_lt_one))
  let ℱ : Finset (ModulusLevelIdx h hB k') :=
    Finset.univ.filter fun i ↦
      (Metric.ball x r ∩ modulusCellSet (⟨k', i⟩ : ModulusTreeCell h hB)).Nonempty
  let mkK : ModulusLevelIdx h hB k' → ModulusTreeCell h hB := fun i ↦ ⟨k', i⟩
  let 𝒰 : Set (ModulusTreeCell h hB) := (ℱ.image mkK : Set (ModulusTreeCell h hB))
  have hcov : modulusBaseSet φ B ∩ Metric.ball x r ⊆ ⋃ Q ∈ 𝒰, modulusCellSet Q :=
    fun y ⟨hyU, hyB⟩ ↦ by
      obtain ⟨i, hyi⟩ := exists_modulusLevelIdx_of_mem_modulusBaseSet k' hyU
      refine mem_iUnion₂.mpr ⟨⟨k', i⟩, ?_, hyi⟩
      simp only [𝒰, Finset.mem_coe, Finset.mem_image, ℱ, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨i, ⟨y, hyB, hyi⟩, rfl⟩
  have hcard : ℱ.card ≤ 5 := card_modulusLevelIdx_inter_ball_le hsurj k' x hr_lt
  have hw_le : (2 : ℝ) ^ (-(k' : ℤ)) ≤ (2 / cR) * r := by
    have heq : (2 : ℝ) ^ (-(k' : ℤ)) = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [show -(k' : ℤ) = -(k : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one, mul_comm]
    rw [heq, div_mul_eq_mul_div, le_div_iff₀ hcR_pos]; linarith
  refine (iInf₂_le 𝒰 hcov).trans ?_
  have hsum_sort : (∑ Q : (ℱ.image mkK : Set (ModulusTreeCell h hB)), modulusCellWeight α Q.1) =
      ∑ Q ∈ ℱ.image mkK, modulusCellWeight α Q :=
    Finset.sum_coe_sort (ℱ.image mkK) (modulusCellWeight α)
  dsimp only [𝒰]; rw [tsum_fintype, hsum_sort]
  calc ∑ Q ∈ ℱ.image mkK, modulusCellWeight α Q
      ≤ ∑ _Q ∈ ℱ.image mkK, ENNReal.ofReal ((2 / cR) * r) ^ α := Finset.sum_le_sum fun Q hQ ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hw_le) hα
    _ = ((ℱ.image mkK).card : ℝ≥0∞) * (ENNReal.ofReal (2 / cR) ^ α * ENNReal.ofReal r ^ α) := by
        simp [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / cR),
          ENNReal.mul_rpow_of_nonneg _ _ hα]
    _ ≤ 5 * (ENNReal.ofReal (2 / cR) ^ α * ENNReal.ofReal r ^ α) :=
        mul_le_mul_left (by exact_mod_cast Finset.card_image_le.trans hcard) _
    _ = 5 * ENNReal.ofReal (2 / cR) ^ α * ENNReal.ofReal r ^ α := (mul_assoc ..).symm

/-- Subadditive upper bound on the dyadic-modulus net content of the intersection of
`modulusBaseSet φ B` with any finite union of open metric balls. -/
theorem modulusTreeContent_inter_biUnion_ball_le [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} (hsurj : Function.Surjective φ)
    {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α) {ι : Type*} (s : Finset ι) (xb : ι → X)
    (rb : ι → ℝ) (hrb : ∀ j ∈ s, 0 < rb j) :
    modulusTreeContent h hB α (modulusBaseSet φ B ∩ ⋃ j ∈ s, Metric.ball (xb j) (rb j)) ≤
      ∑ j ∈ s, 5 * ENNReal.ofReal (2 / (c₁ * γ B)) ^ α * ENNReal.ofReal (rb j) ^ α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      show modulusBaseSet φ B ∩ ⋃ j ∈ insert a s, Metric.ball (xb j) (rb j) =
        (modulusBaseSet φ B ∩ Metric.ball (xb a) (rb a)) ∪
          (modulusBaseSet φ B ∩ ⋃ j ∈ s, Metric.ball (xb j) (rb j))
        from by ext y; simp [and_or_left]]
    exact (modulusTreeContent_union_le _ _).trans (add_le_add
      (modulusTreeContent_inter_ball_le hsurj hα (xb a) (hrb a (Finset.mem_insert_self a s)))
      (ih fun j hj ↦ hrb j (Finset.mem_insert_of_mem hj)))

end ScaleTree

/-! ### Concrete Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: the identity parameterization `id : ℝ≥0 → ℝ≥0` is modulus-commensurate
with the linear modulus `γ = id` and unit constants `c₁ = c₂ = 1`. -/
theorem isModulusCommensurate_id_nnreal :
    IsModulusCommensurate (id : ℝ≥0 → ℝ≥0) id 1 1 := by
  refine ⟨zero_lt_one, le_rfl, continuousOn_id, strictMono_id.strictMonoOn _, rfl, fun s t ↦ ?_⟩
  simp

/-- **Negative witness**: no constant map `fun _ : ℝ≥0 ↦ x₀` into any pseudometric space `X` can
be modulus-commensurate for any modulus `γ` and constants `c₁, c₂`. -/
theorem not_isModulusCommensurate_const {X : Type*} [PseudoMetricSpace X] (x₀ : X)
    {γ : ℝ → ℝ} {c₁ c₂ : ℝ} :
    ¬ IsModulusCommensurate (fun _ : ℝ≥0 ↦ x₀) γ c₁ c₂ := by
  intro h
  have hle := h.le_dist 0 1
  have hd : dist (0 : ℝ≥0) (1 : ℝ≥0) = 1 := by norm_num [NNReal.dist_eq]
  rw [hd, dist_self] at hle
  exact not_lt_of_ge hle (mul_pos h.c₁_pos (h.gamma_pos_of_pos zero_lt_one))

end Witnesses

end MeasureTheory
