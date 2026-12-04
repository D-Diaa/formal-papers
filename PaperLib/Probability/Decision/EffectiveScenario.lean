module

public import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.Probability.Decision.TotalVariationAmbiguity

/-!
# Easy-to-Check Conditions for Effective Scenarios in Total-Variation DRO

This module formalizes the static effective-scenario identification theory of
Rahimian–Bayraksan–Homem-de-Mello (2019, *Operations Research* 67(5):1409–1432) for finite-state
two-stage distributionally robust optimization with total-variation ambiguity sets.

## Main declarations

- `ProbabilityTheory.IsIdentifiablyEffective`, `ProbabilityTheory.IsIdentifiablyIneffective`:
  explicit easy-to-check primal-category conditions for scenario effectiveness and ineffectiveness.
- `ProbabilityTheory.not_isIdentifiablyEffective_and_isIdentifiablyIneffective`,
  `ProbabilityTheory.isIdentifiablyEffective_iff_forall_pos`,
  `ProbabilityTheory.isIdentifiablyIneffective_iff_forall_eq_zero`: mutual exclusivity and exact
  worst-case support characterizations (Rahimian et al. 2019, Lemma 1).
- `ProbabilityTheory.tvRisk_eq_of_single_coord_le`,
  `ProbabilityTheory.exists_pos_isIdentifiablyIneffective_of_abs_sub_lt`: single-coordinate
  downward perturbation invariance of `tvRisk` and `tvWorstCaseSet`, and $\ell_\infty$-openness of
  identifiable ineffectiveness.
- `ProbabilityTheory.droInnerSup`, `ProbabilityTheory.droObj`, `ProbabilityTheory.droOptVal`,
  `ProbabilityTheory.droAssessOptVal`, `ProbabilityTheory.IsEffectiveScenarioSet`: static
  two-stage DRO objective, assessment problem, and scenario-set effectiveness in `EReal`.
- `ProbabilityTheory.droObj_restricted_lt_droOptVal_of_isIdentifiablyEffective`,
  `ProbabilityTheory.isEffectiveScenarioSet_singleton_of_isIdentifiablyEffective`: sufficiency of
  `IsIdentifiablyEffective` for effectiveness (Rahimian et al. 2019, Theorems 2–3).
- `ProbabilityTheory.droAssessOptVal_eq_droOptVal_of_isIdentifiablyIneffective`,
  `ProbabilityTheory.not_isEffectiveScenarioSet_singleton_of_isIdentifiablyIneffective`: sufficiency
  of `IsIdentifiablyIneffective` for ineffectiveness via Sion's minimax theorem
  (Rahimian et al. 2019, Theorem 1).
- `ProbabilityTheory.unidentified_yet_effective_witness_fin2`: concrete `Fin 2` witness showing
  that an unidentified scenario can still be effective.
-/

@[expose] public section

open Set Topology
open scoped BigOperators

namespace ProbabilityTheory

/-! ### Easy-to-check primal-category conditions and worst-case support characterizations -/

section Identifiability
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Easy-to-check sufficient condition for a scenario `ω₀ : Ω` to be effective under nominal
distribution `q`, ambiguity radius `γ`, and loss vector `Z`. -/
noncomputable def IsIdentifiablyEffective (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) (ω₀ : Ω) : Prop :=
  (finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat4 Z ∧
      (0 < q ω₀ ∨ tvCat4 Z = {ω₀})) ∨
    (finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat3 q γ Z ∧ 0 < q ω₀) ∨
    (ω₀ ∈ tvCat2 q γ Z ∧
      (tvCat4 Z = {ω₀} ∨ γ < (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀))

/-- Easy-to-check sufficient condition for a scenario `ω₀ : Ω` to be ineffective under nominal
distribution `q`, ambiguity radius `γ`, and loss vector `Z`. -/
noncomputable def IsIdentifiablyIneffective (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) (ω₀ : Ω) : Prop :=
  ω₀ ∈ tvCat1 q γ Z ∨
    (finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat2 q γ Z ∧
      (q ω₀ = 0 ∨ finCdf q Z (finVaR q γ Z) = γ)) ∨
    (finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat3 q γ Z ∧ q ω₀ = 0)

/-- Unfolding formula for `ProbabilityTheory.IsIdentifiablyEffective`. -/
lemma isIdentifiablyEffective_def (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) (ω₀ : Ω) :
    IsIdentifiablyEffective q γ Z ω₀ =
      ((finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat4 Z ∧
          (0 < q ω₀ ∨ tvCat4 Z = {ω₀})) ∨
        (finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat3 q γ Z ∧ 0 < q ω₀) ∨
        (ω₀ ∈ tvCat2 q γ Z ∧
          (tvCat4 Z = {ω₀} ∨ γ < (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀))) := rfl

/-- Unfolding formula for `ProbabilityTheory.IsIdentifiablyIneffective`. -/
lemma isIdentifiablyIneffective_def (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) (ω₀ : Ω) :
    IsIdentifiablyIneffective q γ Z ω₀ =
      (ω₀ ∈ tvCat1 q γ Z ∨
        (finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat2 q γ Z ∧
          (q ω₀ = 0 ∨ finCdf q Z (finVaR q γ Z) = γ)) ∨
        (finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z ∧ ω₀ ∈ tvCat3 q γ Z ∧ q ω₀ = 0)) :=
  rfl

omit [Nonempty Ω] in
private lemma sum_indicator_tvCat1_add_tvCat2_eq_finCdf (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) :
    (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + (∑ ω : Ω, (tvCat2 q γ Z).indicator q ω) =
      finCdf q Z (finVaR q γ Z) := by
  rw [← Finset.sum_add_distrib, finCdf_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rcases lt_trichotomy (Z ω) (finVaR q γ Z) with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.not_ge, h.not_gt, h.ne']

omit [Nonempty Ω] in
private lemma sum_indicator_tvCat2_sub_singleton (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) {ω₀ : Ω}
    (h2 : ω₀ ∈ tvCat2 q γ Z) :
    ∑ ω : Ω, (tvCat2 q γ Z).indicator q ω =
      q ω₀ + ∑ ω : Ω, {ω | ω ∈ tvCat2 q γ Z ∧ ω ≠ ω₀}.indicator q ω := by
  classical
  have hind : ∀ ω : Ω, (tvCat2 q γ Z).indicator q ω =
      ({ω₀} : Set Ω).indicator q ω + {ω | ω ∈ tvCat2 q γ Z ∧ ω ≠ ω₀}.indicator q ω := fun ω ↦ by
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    by_cases heq : ω = ω₀
    · subst heq; simp [h2]
    · by_cases hmem : ω ∈ tvCat2 q γ Z <;> simp [hmem, heq]
  simp_rw [hind, Finset.sum_add_distrib]; simp

private lemma sup'_const_add_eq (c : ℝ) (Z : Ω → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun ω ↦ c + Z ω) =
      c + Finset.univ.sup' Finset.univ_nonempty Z := by
  refine le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun ω hω ↦ add_le_add_right (Finset.le_sup' Z hω) c) ?_
  obtain ⟨ω, hω, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
  exact heq ▸ Finset.le_sup' (fun ω ↦ c + Z ω) hω

omit [Nonempty Ω] in
private lemma finCdf_const_add_finVaR {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) (Z : Ω → ℝ) :
    finCdf q (fun ω ↦ c + Z ω) (finVaR q γ (fun ω ↦ c + Z ω)) = finCdf q Z (finVaR q γ Z) := by
  rw [finVaR_const_add hq hγ c Z, finCdf_apply, finCdf_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : Z ω ≤ finVaR q γ Z <;> simp [hω]

/-- Constant-shift invariance of `IsIdentifiablyEffective`. -/
theorem isIdentifiablyEffective_const_add_iff {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) (Z : Ω → ℝ) (ω₀ : Ω) :
    IsIdentifiablyEffective q γ (fun ω ↦ c + Z ω) ω₀ ↔ IsIdentifiablyEffective q γ Z ω₀ := by
  simp only [isIdentifiablyEffective_def, finVaR_const_add hq hγ c Z, sup'_const_add_eq c Z,
    tvCat4_const_add, tvCat3_const_add hq hγ c Z, tvCat2_const_add hq hγ c Z,
    tvCat1_const_add hq hγ c Z, add_lt_add_iff_left]

/-- Constant-shift invariance of `IsIdentifiablyIneffective`. -/
theorem isIdentifiablyIneffective_const_add_iff {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (c : ℝ) (Z : Ω → ℝ) (ω₀ : Ω) :
    IsIdentifiablyIneffective q γ (fun ω ↦ c + Z ω) ω₀ ↔ IsIdentifiablyIneffective q γ Z ω₀ := by
  rw [isIdentifiablyIneffective_def, tvCat1_const_add hq hγ c Z, tvCat2_const_add hq hγ c Z,
    tvCat3_const_add hq hγ c Z, finCdf_const_add_finVaR hq hγ c Z,
    finVaR_const_add hq hγ c Z, sup'_const_add_eq c Z]
  simp only [add_lt_add_iff_left, isIdentifiablyIneffective_def]

private lemma exists_tvWorstCase_nonFlat_zero_at {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z) {ω₀ : Ω}
    (h2 : ω₀ ∈ tvCat2 q γ Z)
    (hle : (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀ ≤ γ) :
    ∃ p ∈ tvWorstCaseSet q γ Z, p ω₀ = 0 := by
  classical
  obtain ⟨ωₘ, _, hωₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
  have hωₘ4 : ωₘ ∈ tvCat4 Z := mem_tvCat4_iff.mpr hωₘ.symm
  set v : ℝ := finVaR q γ Z
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty Z
  set m1 : ℝ := ∑ ω : Ω, (tvCat1 q γ Z).indicator q ω
  set S2' : Set Ω := {ω | ω ∈ tvCat2 q γ Z ∧ ω ≠ ω₀}
  set m2' : ℝ := ∑ ω : Ω, S2'.indicator q ω
  have hsum_cdf : finCdf q Z v = m1 + q ω₀ + m2' := by
    rw [← sum_indicator_tvCat1_add_tvCat2_eq_finCdf, add_assoc,
      sum_indicator_tvCat2_sub_singleton q γ Z h2]
  have hrem_ge : 0 ≤ finCdf q Z v - γ := by linarith [le_finCdf_finVaR hq hγ Z]
  have hrem_le : finCdf q Z v - γ ≤ m2' := by linarith
  have hm2'_nn : 0 ≤ m2' :=
    Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) _
  let θ : ℝ := if m2' = 0 then 0 else (finCdf q Z v - γ) / m2'
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]; split_ifs
    · exact le_rfl
    · exact div_nonneg hrem_ge hm2'_nn
  have hθ_le : θ ≤ 1 := by
    dsimp only [θ]; split_ifs with hm2z
    · exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne hm2'_nn (Ne.symm hm2z))).mpr hrem_le
  let p : Ω → ℝ := fun ω ↦
    if Z ω < v then 0
    else if ω = ω₀ then 0
    else if Z ω = v then θ * q ω
    else if Z ω < M then q ω
    else q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω
  have hd12 := Set.disjoint_left.mp (disjoint_tvCat1_tvCat2 q γ Z)
  have hd14 := Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)
  have hd23 := Set.disjoint_left.mp (disjoint_tvCat2_tvCat3 q γ Z)
  have hd24 := Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)
  have hd34 := Set.disjoint_left.mp (disjoint_tvCat3_tvCat4 q γ Z)
  have hω₀_v : Z ω₀ = v := mem_tvCat2_iff.mp h2
  have hp_c1 : ∀ ω ∈ tvCat1 q γ Z, p ω = 0 := fun ω h1 ↦ by
    have hlt1 : Z ω < v := mem_tvCat1_iff.mp h1
    dsimp only [p]; simp only [hlt1, ↓reduceIte]
  have hp_c0 : p ω₀ = 0 := by
    dsimp only [p]; simp only [hω₀_v, lt_self_iff_false, ↓reduceIte]
  have hp_c2' : ∀ ω ∈ S2', p ω = θ * q ω := fun ω ⟨ha, hb⟩ ↦ by
    have heq : Z ω = v := mem_tvCat2_iff.mp ha
    dsimp only [p]; simp only [heq, lt_self_iff_false, hb, ↓reduceIte]
  have hp_c3 : ∀ ω ∈ tvCat3 q γ Z, p ω = q ω := fun ω h3 ↦ by
    have hne : ω ≠ ω₀ := fun heq ↦ hd23 h2 (heq ▸ h3)
    have hgt : v < Z ω := (mem_tvCat3_iff.mp h3).1
    have hltM : Z ω < M := (mem_tvCat3_iff.mp h3).2
    dsimp only [p]; simp only [not_lt.mpr hgt.le, hne, ne_of_gt hgt, hltM, ↓reduceIte]
  have hp_c4 : ∀ ω ∈ tvCat4 Z, p ω = q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω :=
    fun ω h4 ↦ by
      have hne : ω ≠ ω₀ := fun heq ↦ hd24 h2 (heq ▸ h4)
      have hM : Z ω = M := mem_tvCat4_iff.mp h4
      dsimp only [p]; simp only [hM, not_lt.mpr hlt.le, hne, ne_of_gt hlt, lt_self_iff_false,
        ↓reduceIte]
  have hp_nn : ∀ ω : Ω, 0 ≤ p ω := fun ω ↦ by
    dsimp only [p]; split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact mul_nonneg hθ_nn (hq.nonneg ω)
    · exact hq.nonneg ω
    · exact add_nonneg (hq.nonneg ω) (Set.indicator_nonneg (fun _ _ ↦ hγ.1.le) ω)
  have hp_sum2 : ∑ ω : Ω, (tvCat2 q γ Z).indicator p ω = finCdf q Z v - γ := by
    have hind : ∀ ω : Ω, (tvCat2 q γ Z).indicator p ω = θ * S2'.indicator q ω := fun ω ↦ by
      simp only [Set.indicator_apply, S2', Set.mem_ofPred_eq]
      by_cases hmem : ω ∈ tvCat2 q γ Z
      · by_cases heq : ω = ω₀
        · subst heq; simp [hmem, hp_c0]
        · simp [hmem, heq, hp_c2' ω ⟨hmem, heq⟩]
      · simp [hmem]
    simp_rw [hind, ← Finset.mul_sum]; change θ * m2' = finCdf q Z v - γ
    dsimp only [θ]; split_ifs with hm2z
    · rw [hm2z] at hrem_le; linarith
    · exact div_mul_cancel₀ _ hm2z
  have hp_sum : ∑ ω : Ω, p ω = 1 := by
    have hsplit : ∀ ω : Ω, p ω = (tvCat2 q γ Z).indicator p ω + (tvCat3 q γ Z).indicator q ω +
        (tvCat4 Z).indicator q ω + ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω := fun ω ↦ by
      rcases lt_trichotomy (Z ω) v with h1 | h2' | h3'
      · have hne : ω ≠ ωₘ := fun heq ↦ hd14 h1 (heq ▸ hωₘ4)
        have hn2 : ω ∉ tvCat2 q γ Z := fun hb ↦ hd12 h1 hb
        have hn3 : ω ∉ tvCat3 q γ Z := fun hc ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat3 q γ Z)) h1 hc
        have hn4 : ω ∉ tvCat4 Z := fun hd ↦ hd14 h1 hd
        rw [hp_c1 ω h1, Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn3,
          Set.indicator_of_notMem hn4, Set.indicator_of_notMem (by simp [hne])]; ring
      · have h2'' : ω ∈ tvCat2 q γ Z := mem_tvCat2_iff.mpr h2'
        have hne : ω ≠ ωₘ := fun heq ↦ hd24 h2'' (heq ▸ hωₘ4)
        have hn3 : ω ∉ tvCat3 q γ Z := fun hc ↦ hd23 h2'' hc
        have hn4 : ω ∉ tvCat4 Z := fun hd ↦ hd24 h2'' hd
        rw [Set.indicator_of_mem h2'', Set.indicator_of_notMem hn3,
          Set.indicator_of_notMem hn4, Set.indicator_of_notMem (by simp [hne])]; ring
      · rcases (Finset.le_sup' Z (Finset.mem_univ ω)).eq_or_lt with h4' | hltM
        · have h4'' : ω ∈ tvCat4 Z := mem_tvCat4_iff.mpr h4'
          have hn2 : ω ∉ tvCat2 q γ Z := fun hb ↦ hd24 hb h4''
          have hn3 : ω ∉ tvCat3 q γ Z := fun hc ↦ hd34 hc h4''
          rw [hp_c4 ω h4'', Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn3,
            Set.indicator_of_mem h4'']; ring
        · have h3'' : ω ∈ tvCat3 q γ Z := ⟨h3', hltM⟩
          have hne : ω ≠ ωₘ := fun heq ↦ hd34 h3'' (heq ▸ hωₘ4)
          have hn2 : ω ∉ tvCat2 q γ Z := fun hb ↦ hd23 hb h3''
          have hn4 : ω ∉ tvCat4 Z := fun hd ↦ hd34 h3'' hd
          rw [hp_c3 ω h3'', Set.indicator_of_notMem hn2, Set.indicator_of_mem h3'',
            Set.indicator_of_notMem hn4, Set.indicator_of_notMem (by simp [hne])]; ring
    have htot : (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) +
        (∑ ω : Ω, (tvCat2 q γ Z).indicator q ω) + (∑ ω : Ω, (tvCat3 q γ Z).indicator q ω) +
        (∑ ω : Ω, (tvCat4 Z).indicator q ω) = 1 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← hq.sum_eq_one]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rcases lt_trichotomy (Z ω) v with h1 | h2' | h3'
      · have hn2 : ω ∉ tvCat2 q γ Z := fun hb ↦ hd12 h1 hb
        have hn3 : ω ∉ tvCat3 q γ Z := fun hc ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat3 q γ Z)) h1 hc
        have hn4 : ω ∉ tvCat4 Z := fun hd ↦ hd14 h1 hd
        simp [mem_tvCat1_iff.mpr h1, hn2, hn3, hn4]
      · have h2'' : ω ∈ tvCat2 q γ Z := mem_tvCat2_iff.mpr h2'
        have hn1 : ω ∉ tvCat1 q γ Z := fun ha ↦ hd12 ha h2''
        simp [hn1, h2'', hd23 h2'', hd24 h2'']
      · rcases (Finset.le_sup' Z (Finset.mem_univ ω)).eq_or_lt with h4' | hltM
        · have h4'' : ω ∈ tvCat4 Z := mem_tvCat4_iff.mpr h4'
          have hn1 : ω ∉ tvCat1 q γ Z := fun ha ↦ hd14 ha h4''
          have hn2 : ω ∉ tvCat2 q γ Z := fun hb ↦ hd24 hb h4''
          have hn3 : ω ∉ tvCat3 q γ Z := fun hc ↦ hd34 hc h4''
          simp [hn1, hn2, hn3, h4'']
        · have h3'' : ω ∈ tvCat3 q γ Z := ⟨h3', hltM⟩
          have hn1 : ω ∉ tvCat1 q γ Z := fun ha ↦
            (Set.disjoint_left.mp (disjoint_tvCat1_tvCat3 q γ Z)) ha h3''
          have hn2 : ω ∉ tvCat2 q γ Z := fun hb ↦ hd23 hb h3''
          simp [hn1, hn2, h3'', hd34 h3'']
    simp_rw [hsplit, Finset.sum_add_distrib, hp_sum2]
    have hsum_ind : ∑ ω : Ω, ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω = γ := by simp
    rw [hsum_ind]
    linarith [sum_indicator_tvCat1_add_tvCat2_eq_finCdf q γ Z]
  refine ⟨p, (mem_tvWorstCaseSet_iff_of_finVaR_lt hq hγ hlt p).mpr
    ⟨⟨hp_nn, hp_sum⟩, hp_c1, hp_c3, ⟨fun ω hb ↦ ?_, hp_sum2⟩, ⟨fun ω hd ↦ ?_, ?_⟩⟩, hp_c0⟩
  · by_cases heq : ω = ω₀
    · subst heq; rw [hp_c0]; exact hq.nonneg ω
    · rw [hp_c2' ω ⟨hb, heq⟩]; exact mul_le_of_le_one_left (hq.nonneg ω) hθ_le
  · rw [hp_c4 ω hd]; exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ hγ.1.le) ω)
  · have hind : ∀ ω : Ω, (tvCat4 Z).indicator (fun ω ↦ p ω - q ω) ω =
        ({ωₘ} : Set Ω).indicator (fun _ ↦ γ) ω := fun ω ↦ by
      by_cases hd : ω ∈ tvCat4 Z
      · rw [Set.indicator_of_mem hd, hp_c4 ω hd, add_sub_cancel_left]
      · rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem
          (fun (heq : ω ∈ ({ωₘ} : Set Ω)) ↦ hd (Set.mem_singleton_iff.mp heq ▸ hωₘ4))]
    simp_rw [hind, Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq' Finset.univ ωₘ]; simp

private lemma exists_tvWorstCase_flat_pos_at {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z : Ω → ℝ}
    (heq : finVaR q γ Z = Finset.univ.sup' Finset.univ_nonempty Z) {ω₀ : Ω}
    (hnot1 : ω₀ ∉ tvCat1 q γ Z) :
    ∃ p ∈ tvWorstCaseSet q γ Z, 0 < p ω₀ := by
  classical
  set m1 : ℝ := ∑ ω : Ω, (tvCat1 q γ Z).indicator q ω
  have hm1_lt : m1 < γ := sum_lt_finVaR_lt hq hγ Z
  by_cases hm1z : m1 = 0
  · by_cases hqpos : 0 < q ω₀
    · refine ⟨q, (mem_tvWorstCaseSet_iff_of_finVaR_eq q hγ heq q).mpr
        ⟨self_mem_tvAmbiguitySet hq hγ.1.le, fun ω h1 ↦ ?_⟩, hqpos⟩
      have hnn : ∀ ω' : Ω, 0 ≤ (tvCat1 q γ Z).indicator q ω' :=
        fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) ω'
      have hle : q ω ≤ m1 := by
        rw [← Set.indicator_of_mem h1 q]
        exact Finset.single_le_sum (fun ω' _ ↦ hnn ω') (Finset.mem_univ ω)
      exact le_antisymm (hle.trans_eq hm1z) (hq.nonneg ω)
    · have hq0 : q ω₀ = 0 := le_antisymm (not_lt.mp hqpos) (hq.nonneg ω₀)
      obtain ⟨ω₁, hq1⟩ := hq.exists_pos
      have hne : ω₁ ≠ ω₀ := fun heqω ↦ hq1.ne' (heqω ▸ hq0)
      have hnot1_1 : ω₁ ∉ tvCat1 q γ Z := fun h1 ↦ by
        have hnn : ∀ ω' : Ω, 0 ≤ (tvCat1 q γ Z).indicator q ω' :=
          fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) ω'
        have hle : q ω₁ ≤ m1 := by
          rw [← Set.indicator_of_mem h1 q]
          exact Finset.single_le_sum (fun ω' _ ↦ hnn ω') (Finset.mem_univ ω₁)
        linarith
      set δ : ℝ := min (q ω₁) γ
      have hδ_pos : 0 < δ := lt_min hq1 hγ.1
      let p : Ω → ℝ := fun ω ↦ if ω = ω₀ then δ else if ω = ω₁ then q ω₁ - δ else q ω
      have hp_nn : ∀ ω : Ω, 0 ≤ p ω := fun ω ↦ by
        dsimp only [p]; split_ifs
        · exact hδ_pos.le
        · exact sub_nonneg.mpr (min_le_left _ _)
        · exact hq.nonneg ω
      have hp_sum : ∑ ω : Ω, p ω = 1 := by
        have hdiff : ∀ ω : Ω, p ω - q ω =
            (if ω = ω₀ then δ else 0) - (if ω = ω₁ then δ else 0) := fun ω ↦ by
          dsimp only [p]; by_cases h0 : ω = ω₀
          · subst h0; simp [hne.symm, hq0]
          · by_cases h1 : ω = ω₁
            · subst h1; simp [hne]
            · simp [h0, h1]
        have hz : ∑ ω : Ω, (p ω - q ω) = 0 := by simp_rw [hdiff, Finset.sum_sub_distrib]; simp
        rw [Finset.sum_sub_distrib, hq.sum_eq_one, sub_eq_zero] at hz; exact hz
      have hp_prob : IsProbDist p := ⟨hp_nn, hp_sum⟩
      have htv : finTvDist p q ≤ γ := by
        rw [finTvDist_eq_sum_max_sub hp_prob hq]
        have hpt : ∀ ω : Ω, max (p ω - q ω) 0 = if ω = ω₀ then δ else 0 := fun ω ↦ by
          dsimp only [p]; by_cases h0 : ω = ω₀
          · subst h0; simp [hq0, hδ_pos.le]
          · by_cases h1 : ω = ω₁
            · subst h1; simp only [hne, ↓reduceIte, sub_sub_cancel_left,
                max_eq_right (neg_nonpos.mpr hδ_pos.le)]
            · simp [h0, h1]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact min_le_right (q ω₁) γ
      refine ⟨p, (mem_tvWorstCaseSet_iff_of_finVaR_eq q hγ heq p).mpr
        ⟨⟨hp_prob, htv⟩, fun ω h1 ↦ ?_⟩, by simp [p, hδ_pos]⟩
      have hne0 : ω ≠ ω₀ := fun heqω ↦ hnot1 (heqω ▸ h1)
      have hne1 : ω ≠ ω₁ := fun heqω ↦ hnot1_1 (heqω ▸ h1)
      have hnn : ∀ ω' : Ω, 0 ≤ (tvCat1 q γ Z).indicator q ω' :=
        fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) ω'
      have hle : q ω ≤ m1 := by
        rw [← Set.indicator_of_mem h1 q]
        exact Finset.single_le_sum (fun ω' _ ↦ hnn ω') (Finset.mem_univ ω)
      simp [p, hne0, hne1, le_antisymm (hle.trans_eq hm1z) (hq.nonneg ω)]
  · have hm1_pos : 0 < m1 := lt_of_le_of_ne
      (Finset.sum_nonneg fun ω _ ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) ω) (Ne.symm hm1z)
    let p : Ω → ℝ := fun ω ↦ if ω ∈ tvCat1 q γ Z then 0 else if ω = ω₀ then q ω₀ + m1 else q ω
    have hp_nn : ∀ ω : Ω, 0 ≤ p ω := fun ω ↦ by
      dsimp only [p]; split_ifs
      · exact le_rfl
      · exact add_nonneg (hq.nonneg ω₀) hm1_pos.le
      · exact hq.nonneg ω
    have hp_sum : ∑ ω : Ω, p ω = 1 := by
      have hdiff : ∀ ω : Ω, p ω - q ω =
          (if ω = ω₀ then m1 else 0) - (tvCat1 q γ Z).indicator q ω := fun ω ↦ by
        dsimp only [p]; by_cases h1 : ω ∈ tvCat1 q γ Z
        · have hne0 : ω ≠ ω₀ := fun heqω ↦ hnot1 (heqω ▸ h1)
          simp only [h1, ↓reduceIte, Set.indicator_of_mem h1, hne0]
        · by_cases h0 : ω = ω₀
          · subst h0; simp only [h1, ↓reduceIte, Set.indicator_of_notMem h1]; ring
          · simp only [h1, h0, ↓reduceIte, Set.indicator_of_notMem h1]; ring
      have hz : ∑ ω : Ω, (p ω - q ω) = 0 := by
        simp_rw [hdiff, Finset.sum_sub_distrib]; simp [m1]
      rw [Finset.sum_sub_distrib, hq.sum_eq_one, sub_eq_zero] at hz; exact hz
    have hp_prob : IsProbDist p := ⟨hp_nn, hp_sum⟩
    have htv : finTvDist p q ≤ γ := by
      rw [finTvDist_eq_sum_max_sub hp_prob hq]
      have hpt : ∀ ω : Ω, max (p ω - q ω) 0 = if ω = ω₀ then m1 else 0 := fun ω ↦ by
        dsimp only [p]; by_cases h1 : ω ∈ tvCat1 q γ Z
        · have hne0 : ω ≠ ω₀ := fun heqω ↦ hnot1 (heqω ▸ h1)
          simp only [h1, hne0, ↓reduceIte, zero_sub, max_eq_right (neg_nonpos.mpr (hq.nonneg ω))]
        · by_cases h0 : ω = ω₀
          · subst h0; simp only [h1, ↓reduceIte, add_sub_cancel_left, max_eq_left hm1_pos.le]
          · simp only [h1, h0, ↓reduceIte, sub_self, max_self]
      simp_rw [hpt]; simpa using hm1_lt.le
    refine ⟨p, (mem_tvWorstCaseSet_iff_of_finVaR_eq q hγ heq p).mpr
      ⟨⟨hp_prob, htv⟩, fun ω h1 ↦ by dsimp only [p]; simp only [h1, ↓reduceIte]⟩, ?_⟩
    dsimp only [p]; simp only [hnot1, ↓reduceIte]; linarith [hq.nonneg ω₀]

/-- **Worst-case positive support characterization**: for a probability distribution `q` and
`γ ∈ (0, 1]`, `ω₀` is identifiably effective if and only if every worst-case distribution
`p ∈ tvWorstCaseSet q γ Z` assigns strictly positive probability to `ω₀`. -/
theorem isIdentifiablyEffective_iff_forall_pos {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) (ω₀ : Ω) :
    IsIdentifiablyEffective q γ Z ω₀ ↔ ∀ p ∈ tvWorstCaseSet q γ Z, 0 < p ω₀ := by
  classical
  rcases (finVaR_le_sup' hq hγ Z).eq_or_lt with heq | hlt
  · have hcat24 : tvCat2 q γ Z = tvCat4 Z := tvCat2_eq_tvCat4_of_finVaR_eq heq
    refine ⟨fun heff p hp ↦ ?_, fun hall ↦ ?_⟩
    · rw [mem_tvWorstCaseSet_iff_of_finVaR_eq q hγ heq] at hp
      rcases heff with ⟨hlt', _⟩ | ⟨hlt', _⟩ | ⟨h2, hsing | hlt_mass⟩
      · exact absurd hlt' (not_lt_of_ge heq.ge)
      · exact absurd hlt' (not_lt_of_ge heq.ge)
      · by_contra! hle
        have hp0 : p ω₀ = 0 := le_antisymm hle (hp.1.1.nonneg ω₀)
        have hall0 : ∀ ω : Ω, p ω = 0 := fun ω ↦ by
          by_cases h1 : ω ∈ tvCat1 q γ Z
          · exact hp.2 ω h1
          · have h4 : ω ∈ tvCat4 Z := by
              rw [← hcat24, mem_tvCat2_iff]
              exact le_antisymm (heq ▸ Finset.le_sup' Z (Finset.mem_univ ω)) (not_lt.mp h1)
            rw [hsing, Set.mem_singleton_iff] at h4; exact h4 ▸ hp0
        linarith [Finset.sum_eq_zero (s := Finset.univ) fun ω _ ↦ hall0 ω, hp.1.1.sum_eq_one]
      · by_contra! hle
        have hp0 : p ω₀ = 0 := le_antisymm hle (hp.1.1.nonneg ω₀)
        have htv : finTvDist p q ≤ γ := hp.1.2
        rw [finTvDist_eq_sum_max_sub_symm hp.1.1 hq] at htv
        have hnot1 : ω₀ ∉ tvCat1 q γ Z :=
          fun h1 ↦ (Set.disjoint_left.mp (disjoint_tvCat1_tvCat2 q γ Z)) h1 h2
        have hle_sum : (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀ ≤
            ∑ ω : Ω, max (q ω - p ω) 0 := by
          calc (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀
              = ∑ ω : Ω, ((tvCat1 q γ Z).indicator q ω + ({ω₀} : Set Ω).indicator q ω) := by
                simp [Finset.sum_add_distrib]
            _ ≤ ∑ ω : Ω, max (q ω - p ω) 0 := Finset.sum_le_sum fun ω _ ↦ by
              by_cases heqω : ω = ω₀
              · subst heqω; simp [hnot1, hp0, max_eq_left (hq.nonneg ω)]
              · by_cases h1 : ω ∈ tvCat1 q γ Z
                · simp [h1, heqω, hp.2 ω h1, max_eq_left (hq.nonneg ω)]
                · simp [h1, heqω]
        linarith
    · rw [isIdentifiablyEffective_def]; refine Or.inr (Or.inr ?_)
      have h2 : ω₀ ∈ tvCat2 q γ Z := by
        by_contra hnot2
        have h1 : ω₀ ∈ tvCat1 q γ Z := by
          rw [mem_tvCat1_iff]
          exact lt_of_le_of_ne (heq ▸ Finset.le_sup' Z (Finset.mem_univ ω₀))
            (by simpa [mem_tvCat2_iff] using hnot2)
        obtain ⟨p, hp⟩ := tvWorstCaseSet_nonempty hq (Ioc_subset_Icc_self hγ) Z
        exact (hall p hp).ne' (((mem_tvWorstCaseSet_iff_of_finVaR_eq q hγ heq p).mp hp).2 ω₀ h1)
      refine ⟨h2, ?_⟩
      by_contra! hcon
      rcases hcon with ⟨hne_sing, hle_mass⟩
      have h4 : ω₀ ∈ tvCat4 Z := hcat24 ▸ h2
      have hex_ne : ∃ ω₁ : Ω, ω₁ ∉ tvCat1 q γ Z ∪ {ω₀} := by
        by_contra! hall_in; apply hne_sing; ext ω; simp only [Set.mem_singleton_iff]
        refine ⟨fun hω4 ↦ ?_, fun h ↦ h ▸ h4⟩
        have hmem := hall_in ω; simp only [Set.mem_union, Set.mem_singleton_iff] at hmem
        exact hmem.resolve_left fun h1 ↦
          (Set.disjoint_left.mp (disjoint_tvCat1_tvCat4 hq hγ Z)) h1 hω4
      have hnot1 : ω₀ ∉ tvCat1 q γ Z :=
        fun h1 ↦ (Set.disjoint_left.mp (disjoint_tvCat1_tvCat2 q γ Z)) h1 h2
      have hS_mass : ∑ ω : Ω, (tvCat1 q γ Z ∪ {ω₀}).indicator q ω ≤ γ := by
        have hsum_split : (∑ ω : Ω, (tvCat1 q γ Z ∪ {ω₀}).indicator q ω) =
            (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀ := by
          have hind : ∀ ω : Ω, (tvCat1 q γ Z ∪ {ω₀}).indicator q ω =
              (tvCat1 q γ Z).indicator q ω + ({ω₀} : Set Ω).indicator q ω := fun ω ↦ by
            by_cases heqω : ω = ω₀
            · subst heqω; simp [hnot1]
            · by_cases h1 : ω ∈ tvCat1 q γ Z <;> simp [h1, heqω]
          simp_rw [hind, Finset.sum_add_distrib]; simp
        exact hsum_split ▸ hle_mass
      obtain ⟨p, hp_mem, hp_zero⟩ :=
        (restrictedAmbiguitySet_tvAmbiguitySet_nonempty_iff hq γ (tvCat1 q γ Z ∪ {ω₀})).mpr
          ⟨hex_ne, hS_mass⟩
      have hp_wc : p ∈ tvWorstCaseSet q γ Z :=
        (mem_tvWorstCaseSet_iff_of_finVaR_eq q hγ heq p).mpr
          ⟨hp_mem, fun ω h1 ↦ hp_zero ω (Or.inl h1)⟩
      exact (hall p hp_wc).ne' (hp_zero ω₀ (Or.inr rfl))
  · refine ⟨fun heff p hp ↦ ?_, fun hall ↦ ?_⟩
    · have hp_char := (mem_tvWorstCaseSet_iff_of_finVaR_lt hq hγ hlt p).mp hp
      rcases hp_char with ⟨hpp, hp1, hp3, ⟨hp2_le, hp2_sum⟩, ⟨hp4_ge, hp4_sum⟩⟩
      rcases heff with ⟨_, h4, hq_or⟩ | ⟨_, h3, hqpos⟩ | ⟨h2, hsing_or⟩
      · rcases hq_or with hqpos | hsing
        · exact hqpos.trans_le (hp4_ge ω₀ h4)
        · have hsub : ∑ ω : Ω, (tvCat4 Z).indicator (fun ω ↦ p ω - q ω) ω = p ω₀ - q ω₀ := by
            rw [hsing]; simp
          rw [hsub] at hp4_sum; linarith [hpp.nonneg ω₀, hq.nonneg ω₀, hγ.1]
      · rw [hp3 ω₀ h3]; exact hqpos
      · rcases hsing_or with hsing | hlt_mass
        · exfalso; exact (Set.disjoint_left.mp (disjoint_tvCat2_tvCat4_of_lt hlt)) h2
            (hsing ▸ Set.mem_singleton ω₀)
        · set S2' : Set Ω := {ω | ω ∈ tvCat2 q γ Z ∧ ω ≠ ω₀}
          have hsum_diff : finCdf q Z (finVaR q γ Z) =
              (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀ + ∑ ω : Ω, S2'.indicator q ω := by
            rw [← sum_indicator_tvCat1_add_tvCat2_eq_finCdf, add_assoc,
              sum_indicator_tvCat2_sub_singleton q γ Z h2]
          have hsum_p2 : (∑ ω : Ω, (tvCat2 q γ Z).indicator p ω) ≤
              p ω₀ + ∑ ω : Ω, S2'.indicator q ω := by
            have hind : ∀ ω : Ω, (tvCat2 q γ Z).indicator p ω ≤
                ({ω₀} : Set Ω).indicator p ω + S2'.indicator q ω := fun ω ↦ by
              simp only [Set.indicator_apply, Set.mem_singleton_iff, S2', Set.mem_ofPred_eq]
              by_cases heqω : ω = ω₀
              · subst heqω; simp [h2]
              · by_cases hmem : ω ∈ tvCat2 q γ Z
                · simp [hmem, heqω, hp2_le ω hmem]
                · simp [hmem, heqω]
            have hle : (∑ ω : Ω, (tvCat2 q γ Z).indicator p ω) ≤
                ∑ ω : Ω, (({ω₀} : Set Ω).indicator p ω + S2'.indicator q ω) :=
              Finset.sum_le_sum fun ω _ ↦ hind ω
            simp_rw [Finset.sum_add_distrib] at hle; simpa using hle
          linarith
    · have hm : ω₀ ∈ tvCat1 q γ Z ∪ tvCat2 q γ Z ∪ tvCat3 q γ Z ∪ tvCat4 Z := by
        rw [tvCat1_union_tvCat2_union_tvCat3_union_tvCat4]; exact Set.mem_univ ω₀
      rcases hm with ((h1 | h2) | h3) | h4
      · exfalso; obtain ⟨p, hp⟩ := tvWorstCaseSet_nonempty hq (Ioc_subset_Icc_self hγ) Z
        exact (hall p hp).ne' (((mem_tvWorstCaseSet_iff_of_finVaR_lt hq hγ hlt p).mp hp).2.1 ω₀ h1)
      · refine Or.inr (Or.inr ⟨h2, Or.inr ?_⟩)
        by_contra! hle_mass
        obtain ⟨p, hp_wc, hp0⟩ := exists_tvWorstCase_nonFlat_zero_at hq hγ hlt h2 hle_mass
        exact (hall p hp_wc).ne' hp0
      · refine Or.inr (Or.inl ⟨hlt, h3, ?_⟩)
        obtain ⟨ωₘ, _, hωₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
        obtain ⟨p, hp_wc, _⟩ :=
          exists_tvWorstCase_nonFlat_at hq hγ Z hlt (mem_tvCat4_iff.mpr hωₘ.symm)
        have hp3 := ((mem_tvWorstCaseSet_iff_of_finVaR_lt hq hγ hlt p).mp hp_wc).2.2.1 ω₀ h3
        exact hp3 ▸ hall p hp_wc
      · refine Or.inl ⟨hlt, h4, ?_⟩
        by_contra! hcon; rcases hcon with ⟨hq_le, hne_sing⟩
        have hq0 : q ω₀ = 0 := le_antisymm hq_le (hq.nonneg ω₀)
        have hex4 : ∃ ω₁ ∈ tvCat4 Z, ω₁ ≠ ω₀ := by
          by_contra! hall4; apply hne_sing; ext ω
          exact ⟨fun hω ↦ Set.mem_singleton_iff.mpr (hall4 ω hω), fun hω ↦ hω ▸ h4⟩
        obtain ⟨ω₁, hω₁4, hne1⟩ := hex4
        obtain ⟨p, hp_wc, hp4_eq, _⟩ := exists_tvWorstCase_nonFlat_at hq hγ Z hlt hω₁4
        have hp0 : p ω₀ = 0 := by
          rw [hp4_eq ω₀ h4, hq0, Set.indicator_of_notMem (by simp [hne1.symm]), zero_add]
        exact (hall p hp_wc).ne' hp0

/-- **Worst-case zero support characterization**: for a probability distribution `q` and
`γ ∈ (0, 1]`, `ω₀` is identifiably ineffective if and only if every worst-case distribution
`p ∈ tvWorstCaseSet q γ Z` assigns probability `0` to `ω₀`. -/
theorem isIdentifiablyIneffective_iff_forall_eq_zero {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) (ω₀ : Ω) :
    IsIdentifiablyIneffective q γ Z ω₀ ↔ ∀ p ∈ tvWorstCaseSet q γ Z, p ω₀ = 0 := by
  classical
  rcases (finVaR_le_sup' hq hγ Z).eq_or_lt with heq | hlt
  · refine ⟨fun hineff p hp ↦ ?_, fun hall ↦ ?_⟩
    · have h1 : ω₀ ∈ tvCat1 q γ Z := by
        rcases hineff with h1 | ⟨hlt', _⟩ | ⟨hlt', _⟩
        · exact h1
        · exact absurd hlt' (not_lt_of_ge heq.ge)
        · exact absurd hlt' (not_lt_of_ge heq.ge)
      exact ((mem_tvWorstCaseSet_iff_of_finVaR_eq q hγ heq p).mp hp).2 ω₀ h1
    · refine Or.inl ?_; by_contra hnot1
      obtain ⟨p, hp_wc, hp_pos⟩ := exists_tvWorstCase_flat_pos_at hq hγ heq hnot1
      exact hp_pos.ne' (hall p hp_wc)
  · refine ⟨fun hineff p hp ↦ ?_, fun hall ↦ ?_⟩
    · have hp_char := (mem_tvWorstCaseSet_iff_of_finVaR_lt hq hγ hlt p).mp hp
      rcases hp_char with ⟨hpp, hp1, hp3, ⟨hp2_le, hp2_sum⟩, _⟩
      rcases hineff with h1 | ⟨_, h2, hq0 | hcdf⟩ | ⟨_, h3, hq0⟩
      · exact hp1 ω₀ h1
      · exact le_antisymm ((hp2_le ω₀ h2).trans_eq hq0) (hpp.nonneg ω₀)
      · rw [hcdf, sub_self] at hp2_sum
        have hnn : ∀ ω' : Ω, 0 ≤ (tvCat2 q γ Z).indicator p ω' :=
          fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ hpp.nonneg _) ω'
        have hle : p ω₀ ≤ ∑ ω : Ω, (tvCat2 q γ Z).indicator p ω := by
          rw [← Set.indicator_of_mem h2 p]
          exact Finset.single_le_sum (fun ω' _ ↦ hnn ω') (Finset.mem_univ ω₀)
        exact le_antisymm (hle.trans_eq hp2_sum) (hpp.nonneg ω₀)
      · rw [hp3 ω₀ h3, hq0]
    · have hm : ω₀ ∈ tvCat1 q γ Z ∪ tvCat2 q γ Z ∪ tvCat3 q γ Z ∪ tvCat4 Z := by
        rw [tvCat1_union_tvCat2_union_tvCat3_union_tvCat4]; exact Set.mem_univ ω₀
      rcases hm with ((h1 | h2) | h3) | h4
      · exact Or.inl h1
      · refine Or.inr (Or.inl ⟨hlt, h2, ?_⟩)
        by_contra! hcon; rcases hcon with ⟨hqne, hcdf_ne⟩
        have hqpos : 0 < q ω₀ := lt_of_le_of_ne (hq.nonneg ω₀) (Ne.symm hqne)
        have hcdf_gt : γ < finCdf q Z (finVaR q γ Z) :=
          lt_of_le_of_ne (le_finCdf_finVaR hq hγ Z) (Ne.symm hcdf_ne)
        obtain ⟨ωₘ, _, hωₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
        obtain ⟨p, hp_wc, _, hp2_eq⟩ :=
          exists_tvWorstCase_nonFlat_at hq hγ Z hlt (mem_tvCat4_iff.mpr hωₘ.symm)
        have hp_pos : 0 < p ω₀ := by
          rcases hp2_eq ω₀ h2 with hq0 | heqp
          · exact absurd hq0 hqne
          · rw [heqp]
            have hm2_pos : 0 < ∑ ω : Ω, (tvCat2 q γ Z).indicator q ω := by
              have hnn : ∀ ω' : Ω, 0 ≤ (tvCat2 q γ Z).indicator q ω' :=
                fun ω' ↦ Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) ω'
              have hle : q ω₀ ≤ ∑ ω : Ω, (tvCat2 q γ Z).indicator q ω := by
                rw [← Set.indicator_of_mem h2 q]
                exact Finset.single_le_sum (fun ω' _ ↦ hnn ω') (Finset.mem_univ ω₀)
              exact hqpos.trans_le hle
            exact mul_pos (div_pos (sub_pos.mpr hcdf_gt) hm2_pos) hqpos
        exact hp_pos.ne' (hall p hp_wc)
      · refine Or.inr (Or.inr ⟨hlt, h3, ?_⟩)
        obtain ⟨ωₘ, _, hωₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z
        obtain ⟨p, hp_wc, _⟩ :=
          exists_tvWorstCase_nonFlat_at hq hγ Z hlt (mem_tvCat4_iff.mpr hωₘ.symm)
        have hp3 := ((mem_tvWorstCaseSet_iff_of_finVaR_lt hq hγ hlt p).mp hp_wc).2.2.1 ω₀ h3
        exact hp3 ▸ hall p hp_wc
      · exfalso
        obtain ⟨p, hp_wc, hp4_eq, _⟩ := exists_tvWorstCase_nonFlat_at hq hγ Z hlt h4
        have hp_pos : 0 < p ω₀ := by
          rw [hp4_eq ω₀ h4, Set.indicator_of_mem rfl]
          linarith [hq.nonneg ω₀, hγ.1]
        exact hp_pos.ne' (hall p hp_wc)

/-- Mutual exclusivity of `IsIdentifiablyEffective` and `IsIdentifiablyIneffective` for
`hq : IsProbDist q` and `γ ∈ (0, 1]`. -/
theorem not_isIdentifiablyEffective_and_isIdentifiablyIneffective {q : Ω → ℝ} (hq : IsProbDist q)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) (ω₀ : Ω) :
    ¬ (IsIdentifiablyEffective q γ Z ω₀ ∧ IsIdentifiablyIneffective q γ Z ω₀) := by
  rintro ⟨heff, hineff⟩
  obtain ⟨p, hp⟩ := tvWorstCaseSet_nonempty hq (Ioc_subset_Icc_self hγ) Z
  have hpos := (isIdentifiablyEffective_iff_forall_pos hq hγ Z ω₀).mp heff p hp
  have hzero := (isIdentifiablyIneffective_iff_forall_eq_zero hq hγ Z ω₀).mp hineff p hp
  exact hpos.ne' hzero

/-- Positive-nominal specialization: in the non-flat-tail regime `finVaR q γ Z < sup' Z` with
strictly positive nominal probabilities, every scenario in `tvCat3 q γ Z ∪ tvCat4 Z` is
identifiably effective. -/
theorem isIdentifiablyEffective_of_mem_tvCat3_union_tvCat4 {q : Ω → ℝ}
    (hq_pos : ∀ ω : Ω, 0 < q ω) {γ : ℝ} {Z : Ω → ℝ}
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z) {ω₀ : Ω}
    (hω₀ : ω₀ ∈ tvCat3 q γ Z ∪ tvCat4 Z) :
    IsIdentifiablyEffective q γ Z ω₀ := by
  rcases hω₀ with h3 | h4
  · exact Or.inr (Or.inl ⟨hlt, h3, hq_pos ω₀⟩)
  · exact Or.inl ⟨hlt, h4, Or.inl (hq_pos ω₀)⟩

/-- Every scenario in `tvCat1 q γ Z` is identifiably ineffective. -/
theorem isIdentifiablyIneffective_of_mem_tvCat1 (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) {ω₀ : Ω}
    (hω₀ : ω₀ ∈ tvCat1 q γ Z) : IsIdentifiablyIneffective q γ Z ω₀ := Or.inl hω₀

/-- In the non-flat-tail regime `finVaR q γ Z < sup' Z`, any scenario in `tvCat2 q γ Z` with
`finCdf q Z (finVaR q γ Z) = γ` is identifiably ineffective. -/
theorem isIdentifiablyIneffective_of_mem_tvCat2_of_finCdf_eq (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ)
    (hlt : finVaR q γ Z < Finset.univ.sup' Finset.univ_nonempty Z) {ω₀ : Ω}
    (hω₀ : ω₀ ∈ tvCat2 q γ Z) (hcdf : finCdf q Z (finVaR q γ Z) = γ) :
    IsIdentifiablyIneffective q γ Z ω₀ := Or.inr (Or.inl ⟨hlt, hω₀, Or.inr hcdf⟩)

/-- A sole scenario in `tvCat2 q γ Z` with `γ < finCdf q Z (finVaR q γ Z)` is identifiably
effective. -/
theorem isIdentifiablyEffective_of_tvCat2_eq_singleton (q : Ω → ℝ) (γ : ℝ) (Z : Ω → ℝ) {ω₀ : Ω}
    (hsing : tvCat2 q γ Z = {ω₀}) (hlt : γ < finCdf q Z (finVaR q γ Z)) :
    IsIdentifiablyEffective q γ Z ω₀ := by
  have hmem : ω₀ ∈ tvCat2 q γ Z := hsing ▸ Set.mem_singleton ω₀
  have hsum2 : (∑ ω : Ω, (tvCat2 q γ Z).indicator q ω) = q ω₀ := by
    rw [hsing, Finset.sum_eq_single ω₀ (fun _ _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hcdf_eq : finCdf q Z (finVaR q γ Z) = (∑ ω : Ω, (tvCat1 q γ Z).indicator q ω) + q ω₀ := by
    rw [← sum_indicator_tvCat1_add_tvCat2_eq_finCdf, hsum2]
  exact Or.inr (Or.inr ⟨hmem, Or.inr (hcdf_eq ▸ hlt)⟩)

end Identifiability

/-! ### Single-coordinate downward perturbation invariance -/

section DownwardPerturbation
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- **Single-coordinate downward perturbation invariance**: if `Z'` agrees with `Z` outside `ω₀`,
`Z' ω₀ ≤ Z ω₀`, and `ω₀` is identifiably ineffective at `Z`, then both `tvRisk` and
`tvWorstCaseSet` are completely invariant under replacing `Z` by `Z'`. -/
theorem tvRisk_eq_of_single_coord_le {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z Z' : Ω → ℝ} {ω₀ : Ω}
    (h_eq : ∀ ω : Ω, ω ≠ ω₀ → Z' ω = Z ω) (h_le : Z' ω₀ ≤ Z ω₀)
    (hineff : IsIdentifiablyIneffective q γ Z ω₀) :
    tvRisk q γ Z' = tvRisk q γ Z ∧ tvWorstCaseSet q γ Z' = tvWorstCaseSet q γ Z := by
  have hle_pt : Z' ≤ Z := fun ω ↦ by
    by_cases h : ω = ω₀
    · subst h; exact h_le
    · exact (h_eq ω h).le
  have hrisk_le : tvRisk q γ Z' ≤ tvRisk q γ Z :=
    (isCoherentRiskMeasure_tvRisk hq (Ioc_subset_Icc_self hγ)).monotone hle_pt
  obtain ⟨pStar, hpStar⟩ := tvWorstCaseSet_nonempty hq (Ioc_subset_Icc_self hγ) Z
  have hpStar0 : pStar ω₀ = 0 :=
    (isIdentifiablyIneffective_iff_forall_eq_zero hq hγ Z ω₀).mp hineff pStar hpStar
  have hsum_pStar : ∑ ω : Ω, pStar ω * Z' ω = ∑ ω : Ω, pStar ω * Z ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : ω = ω₀
    · subst h; simp [hpStar0]
    · rw [h_eq ω h]
  have hrisk_ge : tvRisk q γ Z ≤ tvRisk q γ Z' := by
    rw [← hpStar.2, ← hsum_pStar]
    exact (isGreatest_sum_mul_tvAmbiguitySet hq (Ioc_subset_Icc_self hγ) Z').2
      ⟨pStar, hpStar.1, rfl⟩
  have hrisk_eq : tvRisk q γ Z' = tvRisk q γ Z := le_antisymm hrisk_le hrisk_ge
  refine ⟨hrisk_eq, ?_⟩; ext p; simp only [mem_tvWorstCaseSet_iff, hrisk_eq]
  refine ⟨fun ⟨hp, hsum'⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hsum⟩ ↦ ⟨hp, ?_⟩⟩
  · have h1 : ∑ ω : Ω, p ω * Z' ω ≤ ∑ ω : Ω, p ω * Z ω :=
      Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hle_pt ω) (hp.1.nonneg ω)
    have h2 : ∑ ω : Ω, p ω * Z ω ≤ tvRisk q γ Z :=
      (isGreatest_sum_mul_tvAmbiguitySet hq (Ioc_subset_Icc_self hγ) Z).2 ⟨p, hp, rfl⟩
    linarith
  · have hp0 : p ω₀ = 0 :=
      (isIdentifiablyIneffective_iff_forall_eq_zero hq hγ Z ω₀).mp hineff p ⟨hp, hsum⟩
    have hsame : ∑ ω : Ω, p ω * Z' ω = ∑ ω : Ω, p ω * Z ω := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ω = ω₀
      · subst h; simp [hp0]
      · rw [h_eq ω h]
    rw [hsame, hsum]

private lemma exists_pos_isIdentifiablyIneffective_of_mem_tvCat1 {q : Ω → ℝ} (hq : IsProbDist q)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z₀ : Ω → ℝ} {ω₀ : Ω}
    (h1 : ω₀ ∈ tvCat1 q γ Z₀) :
    ∃ δ > 0, ∀ Z : Ω → ℝ, (∀ ω : Ω, |Z ω - Z₀ ω| < δ) →
      IsIdentifiablyIneffective q γ Z ω₀ := by
  classical
  set v₀ : ℝ := finVaR q γ Z₀
  let s_lt : Finset Ω := Finset.univ.filter fun ω ↦ Z₀ ω < v₀
  have hs_ne : s_lt.Nonempty :=
    ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_tvCat1_iff.mp h1⟩⟩
  let m : ℝ := s_lt.sup' hs_ne Z₀
  have hm_lt : m < v₀ := (Finset.sup'_lt_iff hs_ne).mpr fun ω hω ↦ (Finset.mem_filter.mp hω).2
  let δ : ℝ := (v₀ - m) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  refine ⟨δ, hδ_pos, fun Z hZ ↦ Or.inl (mem_tvCat1_iff.mpr ?_)⟩
  let η : ℝ := m + δ
  have hZω₀_lt : Z ω₀ < η := by
    have hle_m : Z₀ ω₀ ≤ m :=
      Finset.le_sup' Z₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_tvCat1_iff.mp h1⟩)
    linarith [(abs_lt.mp (hZ ω₀)).2]
  have hsub : ∀ ω : Ω, Z ω ≤ η → Z₀ ω < v₀ := fun ω hle ↦ by
    by_contra! hge
    have hgt : Z₀ ω - δ < Z ω := by linarith [(abs_lt.mp (hZ ω)).1]
    dsimp only [η, δ] at hle hgt; linarith
  have hcdf_lt : finCdf q Z η < γ := by
    have hle_sum : finCdf q Z η ≤ ∑ ω : Ω, {ω | Z₀ ω < v₀}.indicator q ω := by
      rw [finCdf_apply]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hω : Z ω ≤ η
      · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ η} from hω),
          Set.indicator_of_mem (show ω ∈ {ω | Z₀ ω < v₀} from hsub ω hω)]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω ≤ η} from hω)]
        exact Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) _
    exact hle_sum.trans_lt (sum_lt_finVaR_lt hq hγ Z₀)
  have hη_lt : η < finVaR q γ Z := by
    by_contra! hge
    linarith [finCdf_mono hq.nonneg Z hge, le_finCdf_finVaR hq hγ Z]
  exact hZω₀_lt.trans hη_lt

private lemma exists_pos_isIdentifiablyIneffective_of_lt_sup'_of_eq_zero (q : Ω → ℝ) (γ : ℝ)
    {Z₀ : Ω → ℝ} {ω₀ : Ω} (hlt : Z₀ ω₀ < Finset.univ.sup' Finset.univ_nonempty Z₀)
    (hq0 : q ω₀ = 0) :
    ∃ δ > 0, ∀ Z : Ω → ℝ, (∀ ω : Ω, |Z ω - Z₀ ω| < δ) →
      IsIdentifiablyIneffective q γ Z ω₀ := by
  obtain ⟨ωₘ, hωₘ_mem, hωₘ_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z₀
  have hltₘ : Z₀ ω₀ < Z₀ ωₘ := hωₘ_eq ▸ hlt
  let δ : ℝ := (Z₀ ωₘ - Z₀ ω₀) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  refine ⟨δ, hδ_pos, fun Z hZ ↦ ?_⟩
  have hZ_lt : Z ω₀ < Finset.univ.sup' Finset.univ_nonempty Z := by
    have hZₘ_le : Z ωₘ ≤ Finset.univ.sup' Finset.univ_nonempty Z := Finset.le_sup' Z hωₘ_mem
    have h0 := abs_lt.mp (hZ ω₀)
    have hm := abs_lt.mp (hZ ωₘ)
    dsimp only [δ] at h0 hm; linarith
  rcases lt_trichotomy (Z ω₀) (finVaR q γ Z) with hcat1 | hcat2 | hcat3
  · exact Or.inl (mem_tvCat1_iff.mpr hcat1)
  · exact Or.inr (Or.inl ⟨hcat2 ▸ hZ_lt, mem_tvCat2_iff.mpr hcat2, Or.inl hq0⟩)
  · exact Or.inr (Or.inr ⟨hcat3.trans hZ_lt, ⟨hcat3, hZ_lt⟩, hq0⟩)

private lemma exists_pos_isIdentifiablyIneffective_of_mem_tvCat2_of_finCdf_eq {q : Ω → ℝ}
    (hq : IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z₀ : Ω → ℝ}
    (hlt : finVaR q γ Z₀ < Finset.univ.sup' Finset.univ_nonempty Z₀) {ω₀ : Ω}
    (h2 : ω₀ ∈ tvCat2 q γ Z₀) (hcdf : finCdf q Z₀ (finVaR q γ Z₀) = γ) :
    ∃ δ > 0, ∀ Z : Ω → ℝ, (∀ ω : Ω, |Z ω - Z₀ ω| < δ) →
      IsIdentifiablyIneffective q γ Z ω₀ := by
  classical
  set v₀ : ℝ := finVaR q γ Z₀
  obtain ⟨ωₘ, _, hωₘ_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty Z₀
  let s_gt : Finset Ω := Finset.univ.filter fun ω ↦ v₀ < Z₀ ω
  have hs_ne : s_gt.Nonempty :=
    ⟨ωₘ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωₘ_eq.symm ▸ hlt⟩⟩
  let m_gt : ℝ := s_gt.inf' hs_ne Z₀
  have hv₀_lt : v₀ < m_gt := (Finset.lt_inf'_iff hs_ne).mpr fun ω hω ↦ (Finset.mem_filter.mp hω).2
  let δ : ℝ := (m_gt - v₀) / 3
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  refine ⟨δ, hδ_pos, fun Z hZ ↦ ?_⟩
  set v : ℝ := finVaR q γ Z
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty Z
  have hZω₀_lt_v₀ : Z ω₀ < v₀ + δ := by
    have h0 := abs_lt.mp (hZ ω₀)
    have heq0 : Z₀ ω₀ = v₀ := mem_tvCat2_iff.mp h2
    linarith
  have hM_gt : v₀ + 2 * δ < M := by
    obtain ⟨ω₁, hω₁⟩ := hs_ne
    have hm_le : m_gt ≤ Z₀ ω₁ := Finset.inf'_le Z₀ hω₁
    have h1 := abs_lt.mp (hZ ω₁)
    have hle_M : Z ω₁ ≤ M := Finset.le_sup' Z (Finset.mem_univ ω₁)
    dsimp only [δ] at h1 ⊢; linarith
  rcases lt_or_ge (Z ω₀) v with hcat1 | hv_le
  · exact Or.inl (mem_tvCat1_iff.mpr hcat1)
  · have hZω₀_lt_M : Z ω₀ < M := by linarith
    have hv_lt_M : v < M := hv_le.trans_lt hZω₀_lt_M
    have hsub : ∀ ω : Ω, Z ω ≤ v → Z₀ ω ≤ v₀ := fun ω hle ↦ by
      by_contra! hgt
      have hm_le : m_gt ≤ Z₀ ω :=
        Finset.inf'_le Z₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have hω := abs_lt.mp (hZ ω)
      dsimp only [δ] at hω hZω₀_lt_v₀; linarith
    have hdiff_nn : ∀ ω : Ω,
        0 ≤ {ω | Z₀ ω ≤ v₀}.indicator q ω - {ω | Z ω ≤ v}.indicator q ω := fun ω ↦ by
      by_cases hω : Z ω ≤ v
      · rw [Set.indicator_of_mem (show ω ∈ {ω | Z ω ≤ v} from hω),
          Set.indicator_of_mem (show ω ∈ {ω | Z₀ ω ≤ v₀} from hsub ω hω), sub_self]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z ω ≤ v} from hω), sub_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) _
    have hsum_zero :
        ∑ ω : Ω, ({ω | Z₀ ω ≤ v₀}.indicator q ω - {ω | Z ω ≤ v}.indicator q ω) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun ω _ ↦ hdiff_nn ω)
      rw [Finset.sum_sub_distrib, ← finCdf_apply, ← finCdf_apply, hcdf]
      linarith [le_finCdf_finVaR hq hγ Z]
    rcases hv_le.eq_or_lt with hv_eq | hv_lt
    · have hcdf_eq : finCdf q Z v = γ := by
        rw [Finset.sum_sub_distrib, ← finCdf_apply, ← finCdf_apply, hcdf] at hsum_zero
        linarith
      exact Or.inr (Or.inl ⟨hv_lt_M, mem_tvCat2_iff.mpr hv_eq.symm, Or.inr hcdf_eq⟩)
    · have hpt0 : {ω | Z₀ ω ≤ v₀}.indicator q ω₀ - {ω | Z ω ≤ v}.indicator q ω₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hdiff_nn ω).mp hsum_zero ω₀
          (Finset.mem_univ ω₀)
      have hq0 : q ω₀ = 0 := by
        rwa [Set.indicator_of_mem (show ω₀ ∈ {ω | Z₀ ω ≤ v₀} from (mem_tvCat2_iff.mp h2).le),
          Set.indicator_of_notMem (show ω₀ ∉ {ω | Z ω ≤ v} from not_le.mpr hv_lt), sub_zero] at hpt0
      exact Or.inr (Or.inr ⟨hv_lt_M, ⟨hv_lt, hZω₀_lt_M⟩, hq0⟩)

/-- **$\ell_\infty$-openness of identifiable ineffectiveness**: for a probability distribution `q`
and `γ ∈ (0, 1]`, if `ω₀` is identifiably ineffective at `Z₀`, then there exists `δ > 0` such that
`ω₀` remains identifiably ineffective at every `Z` satisfying `∀ ω, |Z ω - Z₀ ω| < δ`. -/
theorem exists_pos_isIdentifiablyIneffective_of_abs_sub_lt {q : Ω → ℝ} (hq : IsProbDist q)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {Z₀ : Ω → ℝ} {ω₀ : Ω}
    (hineff : IsIdentifiablyIneffective q γ Z₀ ω₀) :
    ∃ δ > 0, ∀ Z : Ω → ℝ, (∀ ω : Ω, |Z ω - Z₀ ω| < δ) →
      IsIdentifiablyIneffective q γ Z ω₀ := by
  rcases hineff with h1 | ⟨hlt, h2, hq0 | hcdf⟩ | ⟨_, h3, hq0⟩
  · exact exists_pos_isIdentifiablyIneffective_of_mem_tvCat1 hq hγ h1
  · exact exists_pos_isIdentifiablyIneffective_of_lt_sup'_of_eq_zero q γ
      ((mem_tvCat2_iff.mp h2).trans_lt hlt) hq0
  · exact exists_pos_isIdentifiablyIneffective_of_mem_tvCat2_of_finCdf_eq hq hγ hlt h2 hcdf
  · exact exists_pos_isIdentifiablyIneffective_of_lt_sup'_of_eq_zero q γ (mem_tvCat3_iff.mp h3).2
      hq0

end DownwardPerturbation

/-! ### Static two-stage DRO effectiveness and Rahimian et al. (2019, Theorems 1–3) -/

section StaticDROEffectiveness
variable {E Ω : Type*}

/-- Inner worst-case expectation over an ambiguity set `P : Set (Ω → ℝ)` in `EReal` (returning
`⊥` when `P = ∅`). -/
noncomputable def droInnerSup [Fintype Ω] (P : Set (Ω → ℝ)) (f : Ω → ℝ) : EReal :=
  ⨆ p ∈ P, ((∑ ω : Ω, p ω * f ω : ℝ) : EReal)

/-- Unfolding formula for `ProbabilityTheory.droInnerSup`. -/
lemma droInnerSup_def [Fintype Ω] (P : Set (Ω → ℝ)) (f : Ω → ℝ) :
    droInnerSup P f = ⨆ p ∈ P, ((∑ ω : Ω, p ω * f ω : ℝ) : EReal) := rfl

/-- Evaluation formula for `ProbabilityTheory.droInnerSup`. -/
@[simp, grind =] lemma droInnerSup_apply [Fintype Ω] (P : Set (Ω → ℝ)) (f : Ω → ℝ) :
    droInnerSup P f = ⨆ p ∈ P, ((∑ ω : Ω, p ω * f ω : ℝ) : EReal) := rfl

/-- `droInnerSup ∅ f = ⊥`. -/
lemma droInnerSup_empty [Fintype Ω] (f : Ω → ℝ) : droInnerSup (∅ : Set (Ω → ℝ)) f = ⊥ := by
  simp

/-- Monotonicity of `droInnerSup` in the ambiguity set `P`. -/
lemma droInnerSup_mono [Fintype Ω] {P₁ P₂ : Set (Ω → ℝ)} (hP : P₁ ⊆ P₂) (f : Ω → ℝ) :
    droInnerSup P₁ f ≤ droInnerSup P₂ f :=
  iSup₂_le fun p hp ↦ le_iSup₂_of_le p (hP hp) le_rfl

/-- For `hq : IsProbDist q` and `γ ∈ [0, 1]`, `droInnerSup (tvAmbiguitySet q γ) f` equals
`tvRisk q γ f`. -/
theorem droInnerSup_tvAmbiguitySet_eq [Fintype Ω] [Nonempty Ω] {q : Ω → ℝ} (hq : IsProbDist q)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (f : Ω → ℝ) :
    droInnerSup (tvAmbiguitySet q γ) f = (tvRisk q γ f : EReal) := by
  obtain ⟨⟨p₀, hp₀, hsum₀⟩, hmax⟩ := isGreatest_sum_mul_tvAmbiguitySet hq hγ f
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr (hmax ⟨p, hp, rfl⟩)
  · dsimp only at hsum₀; rw [← hsum₀]; exact le_iSup₂_of_le p₀ hp₀ le_rfl

/-- Static two-stage DRO objective `g x + droInnerSup P (Q x)` in `EReal`. -/
noncomputable def droObj [Fintype Ω] (g : E → ℝ) (Q : E → Ω → ℝ) (P : Set (Ω → ℝ))
    (x : E) : EReal :=
  (g x : EReal) + droInnerSup P (Q x)

/-- Unfolding formula for `ProbabilityTheory.droObj`. -/
lemma droObj_def [Fintype Ω] (g : E → ℝ) (Q : E → Ω → ℝ) (P : Set (Ω → ℝ)) (x : E) :
    droObj g Q P x = (g x : EReal) + droInnerSup P (Q x) := rfl

/-- Evaluation formula for `ProbabilityTheory.droObj`. -/
@[simp, grind =] lemma droObj_apply [Fintype Ω] (g : E → ℝ) (Q : E → Ω → ℝ) (P : Set (Ω → ℝ))
    (x : E) : droObj g Q P x = (g x : EReal) + droInnerSup P (Q x) := rfl

/-- On `tvAmbiguitySet q γ` (`hq : IsProbDist q`, `γ ∈ [0, 1]`), `droObj` equals
`g x + tvRisk q γ (Q x)`. -/
theorem droObj_tvAmbiguitySet_eq [Fintype Ω] [Nonempty Ω] (g : E → ℝ) (Q : E → Ω → ℝ)
    {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : E) :
    droObj g Q (tvAmbiguitySet q γ) x = ((g x + tvRisk q γ (Q x) : ℝ) : EReal) := by
  rw [droObj_apply, droInnerSup_tvAmbiguitySet_eq hq hγ, EReal.coe_add]

/-- Static two-stage DRO optimal value `⨅ x ∈ X, droObj g Q P x` in `EReal`. -/
noncomputable def droOptVal [Fintype Ω] (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ)
    (P : Set (Ω → ℝ)) : EReal :=
  ⨅ x ∈ X, droObj g Q P x

/-- Unfolding formula for `ProbabilityTheory.droOptVal`. -/
lemma droOptVal_def [Fintype Ω] (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ) (P : Set (Ω → ℝ)) :
    droOptVal X g Q P = ⨅ x ∈ X, droObj g Q P x := rfl

/-- Assessment problem optimal value `droOptVal X g Q (restrictedAmbiguitySet P S)` obtained by
forcing `p ω = 0` for all `ω ∈ S`. -/
noncomputable def droAssessOptVal [Fintype Ω] (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ)
    (P : Set (Ω → ℝ)) (S : Set Ω) : EReal :=
  droOptVal X g Q (restrictedAmbiguitySet P S)

/-- Unfolding formula for `ProbabilityTheory.droAssessOptVal`. -/
lemma droAssessOptVal_def [Fintype Ω] (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ)
    (P : Set (Ω → ℝ)) (S : Set Ω) :
    droAssessOptVal X g Q P S = droOptVal X g Q (restrictedAmbiguitySet P S) := rfl

/-- A scenario subset `S : Set Ω` is **effective** for the static DRO problem `(X, g, Q, P)` if
its assessment optimal value is strictly less than the original optimal value. -/
def IsEffectiveScenarioSet [Fintype Ω] (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ)
    (P : Set (Ω → ℝ)) (S : Set Ω) : Prop :=
  droAssessOptVal X g Q P S < droOptVal X g Q P

/-- Unfolding formula for `ProbabilityTheory.IsEffectiveScenarioSet`. -/
lemma isEffectiveScenarioSet_def [Fintype Ω] (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ)
    (P : Set (Ω → ℝ)) (S : Set Ω) :
    IsEffectiveScenarioSet X g Q P S = (droAssessOptVal X g Q P S < droOptVal X g Q P) := rfl

/-- Characterization of `ProbabilityTheory.IsEffectiveScenarioSet`. -/
@[simp, grind =] lemma isEffectiveScenarioSet_iff [Fintype Ω] {X : Set E} {g : E → ℝ}
    {Q : E → Ω → ℝ} {P : Set (Ω → ℝ)} {S : Set Ω} :
    IsEffectiveScenarioSet X g Q P S ↔ droAssessOptVal X g Q P S < droOptVal X g Q P := Iff.rfl

/-- The assessment optimal value never exceeds the original DRO optimal value. -/
theorem droAssessOptVal_le_droOptVal [Fintype Ω] (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ)
    (P : Set (Ω → ℝ)) (S : Set Ω) :
    droAssessOptVal X g Q P S ≤ droOptVal X g Q P := by
  rw [droAssessOptVal_def, droOptVal_def, droOptVal_def]
  refine iInf₂_mono fun x _ ↦ ?_
  rw [droObj_apply, droObj_apply]
  exact add_le_add_right (droInnerSup_mono (restrictedAmbiguitySet_subset P S) (Q x)) (g x : EReal)

/-- **Strict drop of the restricted objective under identifiable effectiveness**: at any optimal
solution `xStar` of the static TV-DRO problem over `X`, if `ω₀` is identifiably effective at
`Q xStar`, then the restricted objective at `xStar` strictly drops below `droOptVal`. -/
theorem droObj_restricted_lt_droOptVal_of_isIdentifiablyEffective [Fintype Ω] [Nonempty Ω]
    (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ) {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {xStar : E}
    (hxStar_opt : droObj g Q (tvAmbiguitySet q γ) xStar = droOptVal X g Q (tvAmbiguitySet q γ))
    {ω₀ : Ω} (heff : IsIdentifiablyEffective q γ (Q xStar) ω₀) :
    droObj g Q (restrictedAmbiguitySet (tvAmbiguitySet q γ) {ω₀}) xStar <
      droOptVal X g Q (tvAmbiguitySet q γ) := by
  rw [← hxStar_opt, droObj_tvAmbiguitySet_eq g Q hq (Ioc_subset_Icc_self hγ), droObj_apply]
  set P_A := restrictedAmbiguitySet (tvAmbiguitySet q γ) {ω₀}
  by_cases hne : P_A.Nonempty
  · have hcomp : IsCompact P_A :=
      isCompact_restrictedAmbiguitySet (isCompact_tvAmbiguitySet q γ) {ω₀}
    have hcont : ContinuousOn (fun p : Ω → ℝ ↦ ∑ ω : Ω, p ω * Q xStar ω) P_A :=
      Continuous.continuousOn (by fun_prop)
    obtain ⟨p₀, hp₀, hp₀_max⟩ := hcomp.exists_isMaxOn hne hcont
    have hlt_real : ∑ ω : Ω, p₀ ω * Q xStar ω < tvRisk q γ (Q xStar) := by
      have hle := (isGreatest_sum_mul_tvAmbiguitySet hq (Ioc_subset_Icc_self hγ) (Q xStar)).2
        ⟨p₀, hp₀.1, rfl⟩
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hpos := (isIdentifiablyEffective_iff_forall_pos hq hγ (Q xStar) ω₀).mp heff p₀
        ⟨hp₀.1, heq⟩
      exact hpos.ne' (hp₀.2 ω₀ (Set.mem_singleton ω₀))
    have hsup_le : droInnerSup P_A (Q xStar) ≤ ((∑ ω : Ω, p₀ ω * Q xStar ω : ℝ) : EReal) := by
      rw [droInnerSup_apply]; exact iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr (hp₀_max hp)
    have hlt_ereal : droInnerSup P_A (Q xStar) < (tvRisk q γ (Q xStar) : EReal) :=
      hsup_le.trans_lt (EReal.coe_lt_coe_iff.mpr hlt_real)
    have hadd := EReal.add_lt_add_left_coe hlt_ereal (g xStar)
    rwa [← EReal.coe_add] at hadd
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, droInnerSup_empty, EReal.add_bot]; exact EReal.bot_lt_coe _

/-- **Sufficiency of identifiable effectiveness**: if `xStar ∈ X` minimizes
`droObj g Q (tvAmbiguitySet q γ)` on `X` and `ω₀` is identifiably effective at `Q xStar`, then
`{ω₀}` is an effective scenario set. -/
theorem isEffectiveScenarioSet_singleton_of_isIdentifiablyEffective [Fintype Ω] [Nonempty Ω]
    (X : Set E) (g : E → ℝ) (Q : E → Ω → ℝ) {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) {xStar : E} (hxStar_mem : xStar ∈ X)
    (hxStar_opt : droObj g Q (tvAmbiguitySet q γ) xStar = droOptVal X g Q (tvAmbiguitySet q γ))
    {ω₀ : Ω} (heff : IsIdentifiablyEffective q γ (Q xStar) ω₀) :
    IsEffectiveScenarioSet X g Q (tvAmbiguitySet q γ) {ω₀} := by
  rw [isEffectiveScenarioSet_iff, droAssessOptVal_def, droOptVal_def]
  exact (iInf₂_le xStar hxStar_mem).trans_lt
    (droObj_restricted_lt_droOptVal_of_isIdentifiablyEffective X g Q hq hγ hxStar_opt heff)

private lemma lowerSemicontinuousOn_const_mul [TopologicalSpace E] {X : Set E} {f : E → ℝ}
    (hf : LowerSemicontinuousOn f X) {c : ℝ} (hc : 0 ≤ c) :
    LowerSemicontinuousOn (fun x ↦ c * f x) X := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa using lowerSemicontinuousOn_const
  · intro x hx y hy
    filter_upwards [hf x hx (y / c) ((div_lt_iff₀' hpos).mpr hy)] with x' hx'
    exact (div_lt_iff₀' hpos).mp hx'

/-- **Assessment-value invariance under identifiable ineffectiveness**: on a convex subset `X` of
a real topological vector space `E`, if `g` and every `x ↦ Q x ω` are convex and lower
semicontinuous on `X`, `xStar ∈ X` minimizes `droObj g Q (tvAmbiguitySet q γ)` over `X`, and `ω₀`
is identifiably ineffective at `Q xStar`, then removing `{ω₀}` preserves the optimal value:
`droAssessOptVal X g Q (tvAmbiguitySet q γ) {ω₀} = droOptVal X g Q (tvAmbiguitySet q γ)`. -/
theorem droAssessOptVal_eq_droOptVal_of_isIdentifiablyIneffective [Fintype Ω] [Nonempty Ω]
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    {X : Set E} {g : E → ℝ} {Q : E → Ω → ℝ} {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hX_conv : Convex ℝ X)
    (hg_conv : ConvexOn ℝ X g) (hg_lsc : LowerSemicontinuousOn g X)
    (hQ_conv : ∀ ω : Ω, ConvexOn ℝ X (fun x ↦ Q x ω))
    (hQ_lsc : ∀ ω : Ω, LowerSemicontinuousOn (fun x ↦ Q x ω) X)
    {xStar : E} (hxStar_mem : xStar ∈ X)
    (hxStar_opt : droObj g Q (tvAmbiguitySet q γ) xStar = droOptVal X g Q (tvAmbiguitySet q γ))
    {ω₀ : Ω} (hineff : IsIdentifiablyIneffective q γ (Q xStar) ω₀) :
    droAssessOptVal X g Q (tvAmbiguitySet q γ) {ω₀} = droOptVal X g Q (tvAmbiguitySet q γ) := by
  let P := tvAmbiguitySet q γ
  let P_A := restrictedAmbiguitySet P {ω₀}
  let L : E → (Ω → ℝ) → ℝ := fun x p ↦ g x + ∑ ω : Ω, p ω * Q x ω
  have hP_ne : P.Nonempty := tvAmbiguitySet_nonempty hq hγ.1.le
  have hP_conv : Convex ℝ P := convex_tvAmbiguitySet q γ
  have hP_comp : IsCompact P := isCompact_tvAmbiguitySet q γ
  have hlsc : ∀ p ∈ P, LowerSemicontinuousOn (fun x ↦ L x p) X := fun p hp ↦ by
    have hsum_lsc : LowerSemicontinuousOn (fun x ↦ ∑ ω : Ω, p ω * Q x ω) X := by
      classical
      have hfin : ∀ s : Finset Ω, LowerSemicontinuousOn (fun x ↦ ∑ ω ∈ s, p ω * Q x ω) X := by
        intro s; induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuousOn_const.lowerSemicontinuousOn
        | @insert ω s hnot ih =>
          simp_rw [Finset.sum_insert hnot]
          exact (lowerSemicontinuousOn_const_mul (hQ_lsc ω) (hp.1.nonneg ω)).add ih
      exact hfin Finset.univ
    exact hg_lsc.add hsum_lsc
  have hqconv : ∀ p ∈ P, QuasiconvexOn ℝ X (fun x ↦ L x p) := fun p hp ↦ by
    have hconv : ConvexOn ℝ X (fun x ↦ L x p) := by
      classical
      have hsum_conv : ConvexOn ℝ X (fun x ↦ ∑ ω : Ω, p ω * Q x ω) := by
        have hfin : ∀ s : Finset Ω, ConvexOn ℝ X (fun x ↦ ∑ ω ∈ s, p ω * Q x ω) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact convexOn_const 0 hX_conv
          | @insert ω s hnot ih =>
            simp_rw [Finset.sum_insert hnot]
            exact ((hQ_conv ω).smul (hp.1.nonneg ω)).add ih
        exact hfin Finset.univ
      exact hg_conv.add hsum_conv
    exact hconv.quasiconvexOn
  have husc : ∀ x ∈ X, UpperSemicontinuousOn (fun p ↦ L x p) P :=
    fun x _ ↦ Continuous.continuousOn (by fun_prop) |>.upperSemicontinuousOn
  have hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ P (fun p ↦ L x p) := fun x _ ↦ by
    have hconc : ConcaveOn ℝ P (fun p ↦ L x p) := by
      refine ⟨hP_conv, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
      dsimp only [L]
      calc a * (g x + ∑ ω : Ω, p₁ ω * Q x ω) + b * (g x + ∑ ω : Ω, p₂ ω * Q x ω)
          = (a + b) * g x + ∑ ω : Ω, (a * (p₁ ω * Q x ω) + b * (p₂ ω * Q x ω)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ g x + ∑ ω : Ω, (a • p₁ + b • p₂) ω * Q x ω := by
            rw [hab, one_mul]
            refine add_le_add_right (le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)) (g x)
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact hconc.quasiconcaveOn
  obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ :=
    Optimization.exists_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn
      hP_ne hP_conv hP_comp hlsc hqconv husc hqconc
  have hobj_eq_iSup : ∀ x : E, droObj g Q P x = ⨆ p ∈ P, (L x p : EReal) := fun x ↦ by
    rw [droObj_tvAmbiguitySet_eq g Q hq (Ioc_subset_Icc_self hγ)]
    obtain ⟨⟨pₘ, hpₘ, hsumₘ⟩, hmax⟩ :=
      isGreatest_sum_mul_tvAmbiguitySet hq (Ioc_subset_Icc_self hγ) (Q x)
    dsimp only at hsumₘ
    refine le_antisymm ?_ (iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr
      (add_le_add_right (hmax ⟨p, hp, rfl⟩) (g x)))
    rw [← hsumₘ]; exact le_iSup₂_of_le pₘ hpₘ le_rfl
  have hopt_eq_inf_sup : droOptVal X g Q P = ⨅ x ∈ X, ⨆ p ∈ P, (L x p : EReal) := by
    rw [droOptVal_def]; exact iInf_congr fun x ↦ iInf_congr fun _ ↦ hobj_eq_iSup x
  have hpStar_wc : pStar ∈ tvWorstCaseSet q γ (Q xStar) := by
    refine ⟨hpStar_mem, ?_⟩
    have hle1 : (⨅ x ∈ X, (L x pStar : EReal)) ≤ (L xStar pStar : EReal) :=
      iInf₂_le xStar hxStar_mem
    have hle2 : (L xStar pStar : EReal) ≤ ⨆ p ∈ P, (L xStar p : EReal) :=
      le_iSup₂_of_le pStar hpStar_mem le_rfl
    have heq_both : (⨅ x ∈ X, (L x pStar : EReal)) = ⨆ p ∈ P, (L xStar p : EReal) := by
      rw [hpStar_eq, ← hopt_eq_inf_sup, ← hxStar_opt, hobj_eq_iSup xStar]
    have hreal : (L xStar pStar : EReal) = ⨆ p ∈ P, (L xStar p : EReal) :=
      le_antisymm hle2 (heq_both ▸ hle1)
    rw [← hobj_eq_iSup xStar, droObj_tvAmbiguitySet_eq g Q hq (Ioc_subset_Icc_self hγ)] at hreal
    have hcoe := EReal.coe_eq_coe_iff.mp hreal; dsimp only [L] at hcoe; linarith
  have hpStar0 : pStar ω₀ = 0 :=
    (isIdentifiablyIneffective_iff_forall_eq_zero hq hγ (Q xStar) ω₀).mp hineff pStar hpStar_wc
  have hpStar_PA : pStar ∈ P_A :=
    ⟨hpStar_mem, fun ω hω ↦ by rw [Set.mem_singleton_iff.mp hω, hpStar0]⟩
  have hassess_eq : droAssessOptVal X g Q P {ω₀} = ⨅ x ∈ X, ⨆ p ∈ P_A, (L x p : EReal) := by
    rw [droAssessOptVal_def, droOptVal_def]
    refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
    have hPA_comp : IsCompact P_A := isCompact_restrictedAmbiguitySet hP_comp {ω₀}
    have hcont : ContinuousOn (fun p : Ω → ℝ ↦ ∑ ω : Ω, p ω * Q x ω) P_A :=
      Continuous.continuousOn (by fun_prop)
    obtain ⟨pₘ, hpₘ, hpₘ_max⟩ := hPA_comp.exists_isMaxOn ⟨pStar, hpStar_PA⟩ hcont
    have hsup_real : droInnerSup P_A (Q x) = ((∑ ω : Ω, pₘ ω * Q x ω : ℝ) : EReal) := by
      rw [droInnerSup_apply]
      exact le_antisymm (iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr (hpₘ_max hp))
        (le_iSup₂_of_le pₘ hpₘ le_rfl)
    rw [droObj_apply, hsup_real, ← EReal.coe_add]
    exact le_antisymm (le_iSup₂_of_le pₘ hpₘ le_rfl)
      (iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.mpr (add_le_add_right (hpₘ_max hp) (g x)))
  refine le_antisymm (droAssessOptVal_le_droOptVal X g Q P {ω₀}) ?_
  rw [hassess_eq, hopt_eq_inf_sup, ← hpStar_eq]
  exact (le_iSup₂_of_le pStar hpStar_PA le_rfl).trans
    (Optimization.iSup_iInf_le_iInf_iSup X P_A fun x p ↦ (L x p : EReal))

/-- **Sufficiency of identifiable ineffectiveness**: on a convex subset `X` of a real topological
vector space `E`, if `g` and every `x ↦ Q x ω` are convex and lower semicontinuous on `X`,
`xStar ∈ X` minimizes `droObj g Q (tvAmbiguitySet q γ)` over `X`, and `ω₀` is identifiably
ineffective at `Q xStar`, then `{ω₀}` is not an effective scenario set. -/
theorem not_isEffectiveScenarioSet_singleton_of_isIdentifiablyIneffective [Fintype Ω] [Nonempty Ω]
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    {X : Set E} {g : E → ℝ} {Q : E → Ω → ℝ} {q : Ω → ℝ} (hq : IsProbDist q) {γ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hX_conv : Convex ℝ X)
    (hg_conv : ConvexOn ℝ X g) (hg_lsc : LowerSemicontinuousOn g X)
    (hQ_conv : ∀ ω : Ω, ConvexOn ℝ X (fun x ↦ Q x ω))
    (hQ_lsc : ∀ ω : Ω, LowerSemicontinuousOn (fun x ↦ Q x ω) X)
    {xStar : E} (hxStar_mem : xStar ∈ X)
    (hxStar_opt : droObj g Q (tvAmbiguitySet q γ) xStar = droOptVal X g Q (tvAmbiguitySet q γ))
    {ω₀ : Ω} (hineff : IsIdentifiablyIneffective q γ (Q xStar) ω₀) :
    ¬ IsEffectiveScenarioSet X g Q (tvAmbiguitySet q γ) {ω₀} := by
  rw [isEffectiveScenarioSet_iff,
    droAssessOptVal_eq_droOptVal_of_isIdentifiablyIneffective hq hγ hX_conv hg_conv hg_lsc hQ_conv
      hQ_lsc hxStar_mem hxStar_opt hineff]
  exact lt_irrefl _

end StaticDROEffectiveness

/-! ### Concrete `Fin 2` unidentified-yet-effective witness -/

section UnidentifiedWitness

/-- **Concrete `Fin 2` unidentified-yet-effective scenario witness**: on `Ω = Fin 2` with
uniform nominal `q = (1/2, 1/2)`, radius `γ = 1/2`, feasible set `X = [-1, 1]`, `g ≡ 0`, and
`Q x i = if i = 0 then 1 + x else 1 - x`, the point `xStar = 0` is the unique minimizer with optimal
value `1`, scenario `0` is neither identifiably effective nor identifiably ineffective at `Q 0`,
yet `{0}` is an effective scenario set with assessment optimal value `0 < 1`. -/
theorem unidentified_yet_effective_witness_fin2 :
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let γ : ℝ := 1 / 2
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    let g : ℝ → ℝ := fun _ ↦ 0
    let Q : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then 1 + x else 1 - x
    (0 : ℝ) ∈ X ∧
      (∀ x ∈ X, x ≠ 0 →
        droObj g Q (tvAmbiguitySet q γ) 0 < droObj g Q (tvAmbiguitySet q γ) x) ∧
      droOptVal X g Q (tvAmbiguitySet q γ) = 1 ∧
      ¬ IsIdentifiablyEffective q γ (Q 0) 0 ∧
      ¬ IsIdentifiablyIneffective q γ (Q 0) 0 ∧
      droAssessOptVal X g Q (tvAmbiguitySet q γ) {0} = 0 ∧
      IsEffectiveScenarioSet X g Q (tvAmbiguitySet q γ) {0} := by
  intro q γ X g Q
  have hq : IsProbDist q := ⟨fun _ ↦ by norm_num, by simp [q]⟩
  have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have htv_eq : tvAmbiguitySet q γ = {p : Fin 2 → ℝ | IsProbDist p} := by
    ext p; simp only [mem_tvAmbiguitySet_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro hp
    have hp01 : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.sum_eq_one
    rw [finTvDist_apply, Fin.sum_univ_two]
    have ha : |p 0 - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hp.le_one 0], by linarith [hp.nonneg 0]⟩
    have hb : |p 1 - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hp.le_one 1], by linarith [hp.nonneg 1]⟩
    change (1 / 2 : ℝ) * (|p 0 - 1 / 2| + |p 1 - 1 / 2|) ≤ 1 / 2; linarith
  have hrisk_x : ∀ x : ℝ, tvRisk q γ (Q x) = 1 + |x| := fun x ↦ by
    have hgreat := isGreatest_sum_mul_tvAmbiguitySet hq hγ (Q x)
    have hle : tvRisk q γ (Q x) ≤ 1 + |x| := by
      obtain ⟨p, hp, hsum⟩ := hgreat.1
      dsimp only at hsum; rw [← hsum, Fin.sum_univ_two]
      have h0 : Q x 0 ≤ 1 + |x| := by simp [Q]; linarith [le_abs_self x]
      have h1 : Q x 1 ≤ 1 + |x| := by simp [Q]; linarith [neg_le_abs x]
      calc p 0 * Q x 0 + p 1 * Q x 1 ≤ p 0 * (1 + |x|) + p 1 * (1 + |x|) :=
            add_le_add (mul_le_mul_of_nonneg_left h0 (hp.1.nonneg 0))
              (mul_le_mul_of_nonneg_left h1 (hp.1.nonneg 1))
        _ = (p 0 + p 1) * (1 + |x|) := by ring
        _ = 1 + |x| := by
            have hp01 : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.1.sum_eq_one
            rw [hp01, one_mul]
    have hge : 1 + |x| ≤ tvRisk q γ (Q x) := by
      rcases le_total 0 x with hx | hx
      · have hp0 : (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈ tvAmbiguitySet q γ := by
          rw [htv_eq]; exact isProbDist_ite_eq 0
        calc 1 + |x| = ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0) * Q x i := by
              rw [Fin.sum_univ_two]; simp [Q, abs_of_nonneg hx]
          _ ≤ tvRisk q γ (Q x) := hgreat.2 ⟨_, hp0, rfl⟩
      · have hp1 : (fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0) ∈ tvAmbiguitySet q γ := by
          rw [htv_eq]; exact isProbDist_ite_eq 1
        calc 1 + |x| = ∑ i : Fin 2, (if i = 1 then (1 : ℝ) else 0) * Q x i := by
              rw [Fin.sum_univ_two]; simp [Q, abs_of_nonpos hx, sub_eq_add_neg]
          _ ≤ tvRisk q γ (Q x) := hgreat.2 ⟨_, hp1, rfl⟩
    exact le_antisymm hle hge
  have hobj_x : ∀ x : ℝ, droObj g Q (tvAmbiguitySet q γ) x = ((1 + |x| : ℝ) : EReal) := fun x ↦ by
    rw [droObj_tvAmbiguitySet_eq g Q hq hγ, hrisk_x x]; simp [g]
  have hx0_mem : (0 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have huniq : ∀ x ∈ X, x ≠ 0 →
      droObj g Q (tvAmbiguitySet q γ) 0 < droObj g Q (tvAmbiguitySet q γ) x := fun x _ hxne ↦ by
    rw [hobj_x 0, hobj_x x, abs_zero, add_zero, EReal.coe_lt_coe_iff]; linarith [abs_pos.mpr hxne]
  have hopt : droOptVal X g Q (tvAmbiguitySet q γ) = 1 := by
    rw [droOptVal_def]
    refine le_antisymm
      ((iInf₂_le (0 : ℝ) hx0_mem).trans_eq (by rw [hobj_x 0, abs_zero, add_zero]; rfl))
      (le_iInf₂ fun x _ ↦ ?_)
    rw [hobj_x x]; change ((1 : ℝ) : EReal) ≤ _; rw [EReal.coe_le_coe_iff]; linarith [abs_nonneg x]
  have hQ0 : Q 0 = fun _ ↦ 1 := by ext i; fin_cases i <;> simp [Q]
  have hsup0 : Finset.univ.sup' Finset.univ_nonempty (Q 0) = 1 := by
    rw [hQ0]; exact le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin 2 ↦ (1 : ℝ)) (Finset.mem_univ 0))
  have hvar0 : finVaR q γ (Q 0) = 1 := by
    rw [finVaR_def, hQ0]
    have hset : {η : ℝ | γ ≤ finCdf q (fun _ ↦ (1 : ℝ)) η} = Set.Ici 1 := by
      ext η; simp only [Set.mem_ofPred_eq, Set.mem_Ici, finCdf_apply, Fin.sum_univ_two, q, γ]
      by_cases h1 : 1 ≤ η <;> simp [h1]
    rw [hset, csInf_Ici]
  have hnot_eff : ¬ IsIdentifiablyEffective q γ (Q 0) 0 := by
    rw [isIdentifiablyEffective_def, hsup0, hvar0]
    rintro (⟨hlt, _⟩ | ⟨hlt, _⟩ | ⟨_, hsing | hlt⟩)
    · exact (lt_irrefl (1 : ℝ)) hlt
    · exact (lt_irrefl (1 : ℝ)) hlt
    · have h1mem : (1 : Fin 2) ∈ tvCat4 (Q 0) := by rw [mem_tvCat4_iff, hsup0, hQ0]
      rw [hsing, Set.mem_singleton_iff] at h1mem; exact one_ne_zero h1mem
    · have h1empty : tvCat1 q γ (Q 0) = ∅ := by
        ext i; rw [mem_tvCat1_iff, hvar0, hQ0]; simp
      rw [h1empty] at hlt; simp [q, γ] at hlt
  have hnot_ineff : ¬ IsIdentifiablyIneffective q γ (Q 0) 0 := by
    rw [isIdentifiablyIneffective_def, hsup0, hvar0]
    rintro (h1 | ⟨hlt, _⟩ | ⟨hlt, _⟩)
    · rw [mem_tvCat1_iff, hvar0, hQ0] at h1; simp at h1
    · exact (lt_irrefl (1 : ℝ)) hlt
    · exact (lt_irrefl (1 : ℝ)) hlt
  have hPA_eq : restrictedAmbiguitySet (tvAmbiguitySet q γ) {0} =
      {fun i : Fin 2 ↦ if i = 1 then (1 : ℝ) else 0} := by
    ext p
    simp only [mem_restrictedAmbiguitySet_iff, htv_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hp, hp0⟩ ↦ ?_, ?_⟩
    · have hp00 : p 0 = 0 := hp0 0 rfl
      have hp11 : p 1 = 1 := by
        have hsum := hp.sum_eq_one; rwa [Fin.sum_univ_two, hp00, zero_add] at hsum
      ext i; fin_cases i <;> simp [hp00, hp11]
    · rintro rfl; refine ⟨isProbDist_ite_eq (1 : Fin 2), fun i hi ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp hi]; simp
  have hassess_x : ∀ x : ℝ,
      droObj g Q (restrictedAmbiguitySet (tvAmbiguitySet q γ) {0}) x = ((1 - x : ℝ) : EReal) :=
    fun x ↦ by rw [droObj_apply, droInnerSup_apply, hPA_eq]; simp [g, Q, Fin.sum_univ_two]
  have hassess_opt : droAssessOptVal X g Q (tvAmbiguitySet q γ) {0} = 0 := by
    rw [droAssessOptVal_def, droOptVal_def]
    refine le_antisymm
      ((iInf₂_le (1 : ℝ) ⟨by norm_num, le_rfl⟩).trans_eq (by rw [hassess_x 1, sub_self]; rfl))
      (le_iInf₂ fun x hx ↦ ?_)
    rw [hassess_x x, EReal.coe_nonneg]; linarith [hx.2]
  have heff_set : IsEffectiveScenarioSet X g Q (tvAmbiguitySet q γ) {0} := by
    rw [isEffectiveScenarioSet_iff, hassess_opt, hopt]
    exact EReal.coe_lt_coe_iff.mpr zero_lt_one
  exact ⟨hx0_mem, huniq, hopt, hnot_eff, hnot_ineff, hassess_opt, heff_set⟩

end UnidentifiedWitness

end ProbabilityTheory
