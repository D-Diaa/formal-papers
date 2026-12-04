module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FurstenbergMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BarycenterRigidity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzClassification

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CuspVolume
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Neumann Coset Covering, Maximal Atom Weight, and Non-Elementarity of Hyperbolic Lattices

This helper module establishes the structural ingredients for Furstenberg boundary rigidity
for discrete, freely acting lattices `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`):

1. **Neumann's coset-covering lemma** (`TauCeti.exists_finiteIndex_of_biUnion_leftCosets`):
   a group covered by finitely many left cosets contains at least one finite-index subgroup.
2. **Maximal atom weight and two-atom predicates** (`TauCeti.maxAtomWeight`,
   `TauCeti.exists_singleton_eq_maxAtomWeight`, `TauCeti.maxAtomWeight_lt_half_iff`,
   `TauCeti.maxAtomWeight_map_smul`, `TauCeti.measurable_maxAtomWeight`,
   `TauCeti.hasTwoHalfAtoms`, `TauCeti.measurableSet_hasTwoHalfAtoms`, `TauCeti.avgTwoProb`).
3. **Lattice non-elementarity** (`TauCeti.infinite_of_isMeasureLattice`,
   `TauCeti.exists_disjoint_open_cover_hyperboloid`,
   `TauCeti.not_exists_invariant_probMeasure_hyperboloid`,
   `TauCeti.not_exists_finite_invariant_sphere_set`).
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace TauCeti

section NeumannCosets

private theorem exists_finiteIndex_of_biUnion_leftCosets_aux {H : Type*} [Group H] :
    ∀ (n : ℕ) (S : Finset (Subgroup H)), S.card = n →
      ∀ (F : Finset (H × Subgroup H)),
        (∀ p ∈ F, p.2 ∈ S) →
        (⋃ p ∈ F, (p.1 • ·) '' (p.2 : Set H)) = Set.univ →
        ∃ p ∈ F, p.2.FiniteIndex := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS F hFS hcov
    have hF : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      Finset.notMem_empty _ (Finset.card_eq_zero.mp hS ▸ hFS p hp)
    have h1 : (1 : H) ∈ (⋃ p ∈ F, (p.1 • ·) '' (p.2 : Set H)) := hcov ▸ Set.mem_univ 1
    simp [hF] at h1
  | succ n ih =>
    intro S hS F hFS hcov
    have hFne : F.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 : (1 : H) ∈ (⋃ p ∈ F, (p.1 • ·) '' (p.2 : Set H)) := hcov ▸ Set.mem_univ 1
      simp [hempty] at h1
    obtain ⟨p₀, hp₀F⟩ := hFne
    let K₀ : Subgroup H := p₀.2
    by_cases hfin : K₀.FiniteIndex
    · exact ⟨p₀, hp₀F, hfin⟩
    · have _ : Infinite (H ⧸ K₀) := by
        by_contra hnot
        have _ : Finite (H ⧸ K₀) := not_infinite_iff_finite.mp hnot
        exact hfin Subgroup.finiteIndex_of_finite_quotient
      let F₀ := F.filter (fun p ↦ p.2 = K₀)
      let F₁ := F.filter (fun p ↦ p.2 ≠ K₀)
      let used : Finset (H ⧸ K₀) := F₀.image (fun p ↦ QuotientGroup.mk p.1)
      have hex_coset : ∃ q : H ⧸ K₀, q ∉ used := by
        by_contra hall; push Not at hall
        have _ : Finite (H ⧸ K₀) :=
          Set.finite_univ_iff.mp (used.finite_toSet.subset fun q _ ↦ hall q)
        exact not_finite (H ⧸ K₀)
      obtain ⟨q, hq_not⟩ := hex_coset
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      have hb_sub :
          (b • ·) '' (K₀ : Set H) ⊆ ⋃ p ∈ F₁, (p.1 • ·) '' (p.2 : Set H) := by
        rintro x ⟨k, hk, rfl⟩
        have hx : b • k ∈ ⋃ p ∈ F, (p.1 • ·) '' (p.2 : Set H) := hcov ▸ Set.mem_univ _
        simp only [mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨p, hpF, hxp⟩ := hx
        refine ⟨p, Finset.mem_filter.mpr ⟨hpF, fun heq ↦ hq_not ?_⟩, hxp⟩
        refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpF, heq⟩, ?_⟩
        rcases hxp with ⟨k', hk', hkk'⟩
        rw [heq] at hk'; rw [QuotientGroup.eq]
        change p.1 * k' = b * k at hkk'
        have hmem : p.1⁻¹ * b = k' * k⁻¹ := by
          calc p.1⁻¹ * b = p.1⁻¹ * (b * k) * k⁻¹ := by group
            _ = p.1⁻¹ * (p.1 * k') * k⁻¹ := by rw [hkk']
            _ = k' * k⁻¹ := by group
        exact hmem ▸ K₀.mul_mem hk' (K₀.inv_mem hk)
      let F' : Finset (H × Subgroup H) :=
        F₁ ∪ (F₀.product F₁).image (fun pq ↦ (pq.1.1 * b⁻¹ * pq.2.1, pq.2.2))
      have hF'S : ∀ p ∈ F', p.2 ∈ S.erase K₀ := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp₁ | hp₂
        · exact Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp hp₁).2, hFS p (Finset.mem_filter.mp hp₁).1⟩
        · obtain ⟨⟨_, p₂⟩, hp₁₂, rfl⟩ := Finset.mem_image.mp hp₂
          have hp₂F := Finset.mem_filter.mp (Finset.mem_product.mp hp₁₂).2
          exact Finset.mem_erase.mpr ⟨hp₂F.2, hFS p₂ hp₂F.1⟩
      have hF'cov : (⋃ p ∈ F', (p.1 • ·) '' (p.2 : Set H)) = Set.univ := by
        refine Set.eq_univ_of_forall fun x ↦ ?_
        have hx : x ∈ ⋃ p ∈ F, (p.1 • ·) '' (p.2 : Set H) := hcov ▸ Set.mem_univ x
        simp only [mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨p, hpF, k, hk, rfl⟩ := hx
        by_cases hpK : p.2 = K₀
        · have hmem1 := hb_sub ⟨k, hpK ▸ hk, rfl⟩
          simp only [mem_iUnion, exists_prop] at hmem1
          obtain ⟨q, hqF₁, k', hk', hqk'⟩ := hmem1
          refine ⟨(p.1 * b⁻¹ * q.1, q.2), Finset.mem_union_right _ ?_, k', hk', ?_⟩
          · exact Finset.mem_image.mpr ⟨(p, q),
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpF, hpK⟩, hqF₁⟩, rfl⟩
          · change p.1 * b⁻¹ * q.1 * k' = p.1 * k
            change q.1 * k' = b * k at hqk'
            calc p.1 * b⁻¹ * q.1 * k' = p.1 * b⁻¹ * (q.1 * k') := by group
              _ = p.1 * b⁻¹ * (b * k) := by rw [hqk']
              _ = p.1 * k := by group
        · exact ⟨p, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpF, hpK⟩), k, hk, rfl⟩
      have hcard : (S.erase K₀).card = n := by
        rw [Finset.card_erase_of_mem (hFS p₀ hp₀F), hS]; simp
      obtain ⟨p, hpF', hpfin⟩ := ih (S.erase K₀) hcard F' hF'S hF'cov
      rcases Finset.mem_union.mp hpF' with hp₁ | hp₂
      · exact ⟨p, (Finset.mem_filter.mp hp₁).1, hpfin⟩
      · obtain ⟨⟨_, p₂⟩, hp₁₂, rfl⟩ := Finset.mem_image.mp hp₂
        exact ⟨p₂, (Finset.mem_filter.mp (Finset.mem_product.mp hp₁₂).2).1, hpfin⟩

/-- **Neumann's coset-covering lemma**: if a group `H` is covered by finitely many left cosets
`(a i) • (K i)`, then at least one of the subgroups `K i` has finite index in `H`. -/
theorem exists_finiteIndex_of_biUnion_leftCosets {H : Type*} [Group H]
    {m : ℕ} (a : Fin m → H) (K : Fin m → Subgroup H)
    (hcov : (⋃ i : Fin m, (a i • ·) '' (K i : Set H)) = Set.univ) :
    ∃ i : Fin m, (K i).FiniteIndex := by
  classical
  let F : Finset (H × Subgroup H) := Finset.univ.image fun i : Fin m ↦ (a i, K i)
  let S : Finset (Subgroup H) := Finset.univ.image K
  have hFS : ∀ p ∈ F, p.2 ∈ S := fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hFcov : (⋃ p ∈ F, (p.1 • ·) '' (p.2 : Set H)) = Set.univ := by
    rw [← hcov]; ext x
    simp only [mem_iUnion, exists_prop, F, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩,
      fun ⟨i, hx⟩ ↦ ⟨(a i, K i), ⟨i, rfl⟩, hx⟩⟩
  obtain ⟨p, hpF, hpfin⟩ :=
    exists_finiteIndex_of_biUnion_leftCosets_aux S.card S rfl F hFS hFcov
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpF
  exact ⟨i, hpfin⟩

end NeumannCosets

section MaxAtomWeight

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]

local notation "SV" => Metric.sphere (0 : V) 1

/-- The maximal singleton atom weight of a Borel probability measure on `Metric.sphere 0 1`. -/
noncomputable def maxAtomWeight (σ : ProbabilityMeasure SV) : ℝ≥0∞ :=
  ⨆ ξ : SV, (σ : Measure SV) {ξ}

/-- A probability measure on `Metric.sphere 0 1` has two distinct atoms of weight `1 / 2`. -/
def hasTwoHalfAtoms (σ : ProbabilityMeasure SV) : Prop :=
  ∃ ξ₁ ξ₂ : SV, ξ₁ ≠ ξ₂ ∧
    (σ : Measure SV) {ξ₁} = 1 / 2 ∧ (σ : Measure SV) {ξ₂} = 1 / 2

/-- Average `(1 / 2) • σ₁ + (1 / 2) • σ₂` of two Borel probability measures on `SV`. -/
noncomputable def avgTwoProb (σ₁ σ₂ : ProbabilityMeasure SV) : ProbabilityMeasure SV :=
  ⟨(1 / 2 : ℝ≥0∞) • (σ₁ : Measure SV) + (1 / 2 : ℝ≥0∞) • (σ₂ : Measure SV),
    ⟨by simpa using ENNReal.add_halves (1 : ℝ≥0∞)⟩⟩

@[simp] theorem avgTwoProb_coe_apply (σ₁ σ₂ : ProbabilityMeasure SV) (A : Set SV) :
    ((avgTwoProb σ₁ σ₂ : ProbabilityMeasure SV) : Measure SV) A =
      (1 / 2 : ℝ≥0∞) * (σ₁ : Measure SV) A +
        (1 / 2 : ℝ≥0∞) * (σ₂ : Measure SV) A := by
  simp [avgTwoProb]

theorem measurable_avgTwoProb :
    Measurable (fun p : ProbabilityMeasure SV × ProbabilityMeasure SV ↦ avgTwoProb p.1 p.2) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
  change Measurable fun p : ProbabilityMeasure SV × ProbabilityMeasure SV ↦
    ((avgTwoProb p.1 p.2 : ProbabilityMeasure SV) : Measure SV) A
  simp_rw [avgTwoProb_coe_apply]
  exact (measurable_const.mul
      (((Measure.measurable_coe hA).comp measurable_subtype_coe).comp measurable_fst)).add
    (measurable_const.mul
      (((Measure.measurable_coe hA).comp measurable_subtype_coe).comp measurable_snd))

section Borel

variable [BorelSpace V]

private theorem tendsto_measure_closedBall_inv_succ (σ : ProbabilityMeasure SV) (ξ : SV) :
    Tendsto (fun m : ℕ ↦ (σ : Measure SV) (Metric.closedBall ξ (1 / (m + 1 : ℝ))))
      atTop (𝓝 ((σ : Measure SV) {ξ})) := by
  have hinter : ⋂ m : ℕ, Metric.closedBall ξ (1 / (m + 1 : ℝ)) = {ξ} := by
    ext z; simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
    refine ⟨fun h ↦ dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_),
      fun h m ↦ by rw [h, dist_self]; positivity⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    linarith [h m]
  rw [← hinter]
  exact tendsto_measure_iInter_atTop
    (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ hmn ↦ Metric.closedBall_subset_closedBall
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)))
    ⟨0, measure_ne_top _ _⟩

/-- If closed balls of radius `1 / (k + 1)` around `x k` all have mass `≥ c` and a subsequence
`x ∘ ψ` converges to `ξ`, then the singleton `{ξ}` has mass `≥ c`. -/
theorem le_singleton_of_tendsto_closedBall (σ : ProbabilityMeasure SV)
    {c : ℝ≥0∞} {x : ℕ → SV} {ψ : ℕ → ℕ} {ξ : SV}
    (hψ_mono : StrictMono ψ) (hψ_tend : Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 ξ))
    (hball : ∀ k : ℕ, c ≤ (σ : Measure SV) (Metric.closedBall (x k) (1 / (k + 1 : ℝ)))) :
    c ≤ (σ : Measure SV) {ξ} := by
  have hcb : ∀ m : ℕ,
      c ≤ (σ : Measure SV) (Metric.closedBall ξ (1 / (m + 1 : ℝ))) := fun m ↦ by
    have hev1 : ∀ᶠ k in atTop, dist (x (ψ k)) ξ < 1 / (2 * (m + 1 : ℝ)) :=
      Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hψ_tend) _ (by positivity))
    have hev2 : ∀ᶠ k in atTop, (1 : ℝ) / (ψ k + 1 : ℝ) < 1 / (2 * (m + 1 : ℝ)) := by
      refine Filter.eventually_atTop.mpr ⟨2 * (m + 1), fun k hk ↦ ?_⟩
      have hlt : (2 * (m + 1 : ℝ)) < (ψ k + 1 : ℝ) := by
        exact_mod_cast Nat.lt_succ_of_le (le_trans hk (hψ_mono.id_le k))
      exact one_div_lt_one_div_of_lt (by positivity) hlt
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    refine le_trans (hball (ψ k)) (measure_mono fun z hz ↦ ?_)
    rw [Metric.mem_closedBall] at hz ⊢
    have hsum : 1 / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) = 1 / (m + 1 : ℝ) := by
      field_simp; ring
    linarith [dist_triangle z (x (ψ k)) ξ]
  exact ge_of_tendsto (tendsto_measure_closedBall_inv_succ σ ξ) (Eventually.of_forall hcb)

theorem eq_zero_of_hasTwoHalfAtoms_of_ne {σ : ProbabilityMeasure SV}
    {ξ₁ ξ₂ ζ : SV} (hne : ξ₁ ≠ ξ₂) (h1 : (σ : Measure SV) {ξ₁} = 1 / 2)
    (h2 : (σ : Measure SV) {ξ₂} = 1 / 2) (hζ₁ : ζ ≠ ξ₁) (hζ₂ : ζ ≠ ξ₂) :
    (σ : Measure SV) {ζ} = 0 := by
  have h12 : (σ : Measure SV) ({ξ₁} ∪ {ξ₂}) = 1 := by
    rw [measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton _), h1, h2,
      ENNReal.add_halves]
  have hdisj : Disjoint ({ξ₁} ∪ {ξ₂} : Set SV) {ζ} := by
    rw [Set.disjoint_singleton_right, mem_union, mem_singleton_iff, mem_singleton_iff]
    push Not; exact ⟨hζ₁, hζ₂⟩
  have hle : (σ : Measure SV) ({ξ₁} ∪ {ξ₂}) + (σ : Measure SV) {ζ} ≤ 1 := by
    rw [← measure_union hdisj (measurableSet_singleton _)]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [h12] at hle
  refine le_antisymm ?_ bot_le
  by_contra hpos; push Not at hpos
  exact not_lt_of_ge hle (by simpa using ENNReal.add_lt_add_left ENNReal.one_ne_top hpos)

section Inner

variable [InnerProductSpace ℝ V]

/-- `maxAtomWeight` is invariant under pushforward by any `g : OrthochronousLorentz V`. -/
@[simp] theorem maxAtomWeight_map_smul (σ : ProbabilityMeasure SV) (g : OrthochronousLorentz V) :
    maxAtomWeight (σ.map (g • ·)) = maxAtomWeight σ := by
  have hg : Measurable (fun ξ : SV ↦ g • ξ) := (continuous_smul_sphere_const g).measurable
  change (⨆ ξ : SV, (Measure.map (g • ·) (σ : Measure SV)) {ξ}) = _
  have heval : ∀ ξ : SV,
      (Measure.map (g • ·) (σ : Measure SV)) {ξ} =
        (σ : Measure SV) {g⁻¹ • ξ} := fun ξ ↦ by
    rw [Measure.map_apply hg (measurableSet_singleton ξ)]
    congr 1; ext η; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩
  simp_rw [heval]
  refine le_antisymm
    (iSup_le fun ξ ↦ le_iSup (fun η : SV ↦ (σ : Measure SV) {η}) (g⁻¹ • ξ))
    (iSup_le fun η ↦ ?_)
  have h1 : (σ : Measure SV) {η} = (σ : Measure SV) {g⁻¹ • (g • η)} := by
    rw [inv_smul_smul]
  exact h1 ▸ le_iSup (fun ξ : SV ↦ (σ : Measure SV) {g⁻¹ • ξ}) (g • η)

theorem hasTwoHalfAtoms_of_map_smul (σ : ProbabilityMeasure SV)
    (g : OrthochronousLorentz V) (h : hasTwoHalfAtoms σ) :
    hasTwoHalfAtoms (σ.map (g • ·)) := by
  rcases h with ⟨ξ₁, ξ₂, hne, h1, h2⟩
  have hg : Measurable (fun ξ : SV ↦ g • ξ) := (continuous_smul_sphere_const g).measurable
  have hpre : ∀ ξ : SV, (g • ·) ⁻¹' ({g • ξ} : Set SV) = {ξ} := fun ξ ↦ by
    ext η; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ MulAction.injective g h, fun h ↦ by rw [h]⟩
  refine ⟨g • ξ₁, g • ξ₂, fun heq ↦ hne (MulAction.injective g heq), ?_, ?_⟩
  · change (Measure.map (g • ·) (σ : Measure SV)) {g • ξ₁} = 1 / 2
    rw [Measure.map_apply hg (measurableSet_singleton _), hpre, h1]
  · change (Measure.map (g • ·) (σ : Measure SV)) {g • ξ₂} = 1 / 2
    rw [Measure.map_apply hg (measurableSet_singleton _), hpre, h2]

@[simp] theorem hasTwoHalfAtoms_map_smul_iff (σ : ProbabilityMeasure SV)
    (g : OrthochronousLorentz V) :
    hasTwoHalfAtoms (σ.map (g • ·)) ↔ hasTwoHalfAtoms σ := by
  refine ⟨fun h ↦ ?_, hasTwoHalfAtoms_of_map_smul σ g⟩
  have h' := hasTwoHalfAtoms_of_map_smul (σ.map (g • ·)) g⁻¹ h
  have hback : (σ.map (g • ·)).map (g⁻¹ • ·) = σ := by
    apply Subtype.ext
    change Measure.map (g⁻¹ • ·) (Measure.map (g • ·) (σ : Measure SV)) =
      (σ : Measure SV)
    rw [Measure.map_map (continuous_smul_sphere_const g⁻¹).measurable
      (continuous_smul_sphere_const g).measurable]
    have hid : ((g⁻¹ • ·) ∘ (g • ·) : SV → SV) = id := funext (inv_smul_smul g)
    rw [hid, Measure.map_id]
  rwa [hback] at h'

theorem avgTwoProb_map_smul (σ₁ σ₂ : ProbabilityMeasure SV) (g : OrthochronousLorentz V) :
    avgTwoProb (σ₁.map (g • ·)) (σ₂.map (g • ·)) =
      (avgTwoProb σ₁ σ₂).map (g • ·) := by
  apply Subtype.ext
  have hg : Measurable (fun ξ : SV ↦ g • ξ) := (continuous_smul_sphere_const g).measurable
  ext A hA
  change (1 / 2 : ℝ≥0∞) * Measure.map (g • ·) (σ₁ : Measure SV) A +
      (1 / 2 : ℝ≥0∞) * Measure.map (g • ·) (σ₂ : Measure SV) A =
    Measure.map (g • ·) ((1 / 2 : ℝ≥0∞) • (σ₁ : Measure SV) +
      (1 / 2 : ℝ≥0∞) • (σ₂ : Measure SV)) A
  rw [Measure.map_apply hg hA, Measure.map_apply hg hA, Measure.map_apply hg hA]
  simp

section FinDim

variable [FiniteDimensional ℝ V]

/-- Every Borel probability measure on `Metric.sphere 0 1` attains `maxAtomWeight` at some point
(when the sphere is nonempty). -/
theorem exists_singleton_eq_maxAtomWeight [Nonempty SV] (σ : ProbabilityMeasure SV) :
    ∃ ξ : SV, (σ : Measure SV) {ξ} = maxAtomWeight σ := by
  by_cases h0 : maxAtomWeight σ = 0
  · obtain ⟨ξ⟩ := ‹Nonempty SV›
    refine ⟨ξ, ?_⟩
    rw [h0]
    refine le_antisymm ?_ bot_le
    rw [← h0]
    exact le_iSup (fun η : SV ↦ (σ : Measure SV) {η}) ξ
  · have hlt_top : maxAtomWeight σ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (iSup_le fun ξ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    let M : ℝ := (maxAtomWeight σ).toReal
    have hM_pos : 0 < M := ENNReal.toReal_pos h0 hlt_top
    have hseq : ∀ k : ℕ, ∃ ξ : SV,
        ENNReal.ofReal (M - M / (k + 2 : ℝ)) ≤ (σ : Measure SV) {ξ} := fun k ↦ by
      have hlt : ENNReal.ofReal (M - M / (k + 2 : ℝ)) < maxAtomWeight σ := by
        rw [← ENNReal.ofReal_toReal hlt_top]
        refine (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr ?_
        have : 0 < M / (k + 2 : ℝ) := by positivity
        linarith
      obtain ⟨ξ, hξ⟩ := lt_iSup_iff.mp hlt
      exact ⟨ξ, hξ.le⟩
    choose x hx using hseq
    obtain ⟨ξ₀, -, ψ, hψ_mono, hψ_tend⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set SV)).tendsto_subseq
        (x := x) fun _ ↦ Set.mem_univ _
    have hcb : ∀ m : ℕ, maxAtomWeight σ ≤
        (σ : Measure SV) (Metric.closedBall ξ₀ (1 / (m + 1 : ℝ))) := fun m ↦ by
      have hev : ∀ᶠ k in atTop, dist (x (ψ k)) ξ₀ < 1 / (m + 1 : ℝ) :=
        Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hψ_tend) _ (by positivity))
      have hle_k : ∀ᶠ k in atTop,
          ENNReal.ofReal (M - M / (ψ k + 2 : ℝ)) ≤
            (σ : Measure SV) (Metric.closedBall ξ₀ (1 / (m + 1 : ℝ))) := by
        filter_upwards [hev] with k hk
        refine le_trans (hx (ψ k)) (measure_mono ?_)
        rw [Set.singleton_subset_iff, Metric.mem_closedBall]; exact hk.le
      have htend_R : Tendsto (fun k : ℕ ↦ M - M / (ψ k + 2 : ℝ)) atTop (𝓝 M) := by
        have hdiv : Tendsto (fun k : ℕ ↦ M / (ψ k + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv
      have htend_E : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (M - M / (ψ k + 2 : ℝ)))
          atTop (𝓝 (maxAtomWeight σ)) := by
        rw [← ENNReal.ofReal_toReal hlt_top]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_R
      exact le_of_tendsto htend_E hle_k
    have hle_M : maxAtomWeight σ ≤ (σ : Measure SV) {ξ₀} :=
      ge_of_tendsto (tendsto_measure_closedBall_inv_succ σ ξ₀) (Eventually.of_forall hcb)
    exact ⟨ξ₀, le_antisymm (le_iSup (fun η : SV ↦ (σ : Measure SV) {η}) ξ₀) hle_M⟩

/-- `maxAtomWeight σ < 1 / 2` is equivalent to `HasNoHeavyAtom σ.toMeasure`. -/
theorem maxAtomWeight_lt_half_iff [Nonempty SV] (σ : ProbabilityMeasure SV) :
    maxAtomWeight σ < (1 / 2 : ℝ≥0∞) ↔ HasNoHeavyAtom σ.toMeasure :=
  ⟨fun h ξ ↦ lt_of_le_of_lt (le_iSup (fun η : SV ↦ (σ : Measure SV) {η}) ξ) h,
    fun h ↦ by
      obtain ⟨ξ, hξ⟩ := exists_singleton_eq_maxAtomWeight σ
      exact hξ ▸ h ξ⟩

/-- Borel measurability of `maxAtomWeight` on `ProbabilityMeasure (Metric.sphere 0 1)`. -/
theorem measurable_maxAtomWeight :
    Measurable (maxAtomWeight (V := V)) := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense SV
  have _ : Countable D := hD_cnt.to_subtype
  have heq : maxAtomWeight (V := V) = fun σ : ProbabilityMeasure SV ↦
      ⨅ k : ℕ, ⨆ x : D, (σ : Measure SV) (Metric.closedBall x.1 (1 / (k + 1 : ℝ))) := by
    ext σ
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ξ ↦ le_iInf fun k ↦ ?_
      obtain ⟨y, hy_ball, hyD⟩ :=
        Metric.dense_iff.mp hD_dense ξ (1 / (k + 1 : ℝ)) (by positivity)
      refine le_trans (measure_mono ?_)
        (le_iSup (fun x : D ↦
          (σ : Measure SV) (Metric.closedBall x.1 (1 / (k + 1 : ℝ)))) ⟨y, hyD⟩)
      rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_comm]
      exact (Metric.mem_ball.mp hy_ball).le
    · by_contra hlt; push Not at hlt
      obtain ⟨r, hr1, hr2⟩ := exists_between hlt
      have hex : ∀ k : ℕ, ∃ x : D,
          r ≤ (σ : Measure SV) (Metric.closedBall x.1 (1 / (k + 1 : ℝ))) := fun k ↦ by
        obtain ⟨x, hx⟩ := lt_iSup_iff.mp (lt_of_lt_of_le hr2 (iInf_le _ k))
        exact ⟨x, hx.le⟩
      choose x hx using hex
      obtain ⟨ξ, -, ψ, hψ_mono, hψ_tend⟩ :=
        (isCompact_univ : IsCompact (Set.univ : Set SV)).tendsto_subseq
          (x := fun k ↦ (x k).1) fun _ ↦ Set.mem_univ _
      exact not_lt_of_ge (le_trans (le_singleton_of_tendsto_closedBall σ hψ_mono hψ_tend hx)
        (le_iSup (fun η : SV ↦ (σ : Measure SV) {η}) ξ)) hr1
  rw [heq]
  exact Measurable.iInf fun _ ↦ Measurable.iSup fun _ ↦
    (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp measurable_subtype_coe

/-- Measurability of the locus of probability measures on `Metric.sphere 0 1` with two distinct
atoms of mass `1 / 2`. -/
theorem measurableSet_hasTwoHalfAtoms :
    MeasurableSet {σ : ProbabilityMeasure SV | hasTwoHalfAtoms σ} := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense SV
  have _ : Countable D := hD_cnt.to_subtype
  have heq : {σ : ProbabilityMeasure SV | hasTwoHalfAtoms σ} =
      ⋃ m : ℕ, ⋂ k : ℕ, ⋃ x : D, ⋃ y : D,
        {σ : ProbabilityMeasure SV |
          (1 / (m + 1 : ℝ)) ≤ dist x.1 y.1 ∧
          (1 / 2 : ℝ≥0∞) ≤
            (σ : Measure SV) (Metric.closedBall x.1 (1 / (k + 1 : ℝ))) ∧
          (1 / 2 : ℝ≥0∞) ≤
            (σ : Measure SV) (Metric.closedBall y.1 (1 / (k + 1 : ℝ)))} := by
    ext σ; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨ξ₁, ξ₂, hne, h1, h2⟩
      have hd : 0 < dist ξ₁ ξ₂ := dist_pos.mpr hne
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hd)
      refine ⟨m, fun k ↦ ?_⟩
      let r : ℝ := min (1 / (k + 1 : ℝ)) (dist ξ₁ ξ₂ / 4)
      have hr : 0 < r := lt_min (by positivity) (by positivity)
      obtain ⟨x, hx_ball, hxD⟩ := Metric.dense_iff.mp hD_dense ξ₁ r hr
      obtain ⟨y, hy_ball, hyD⟩ := Metric.dense_iff.mp hD_dense ξ₂ r hr
      have hxd : dist x ξ₁ < r := Metric.mem_ball.mp hx_ball
      have hyd : dist y ξ₂ < r := Metric.mem_ball.mp hy_ball
      refine ⟨⟨x, hxD⟩, ⟨y, hyD⟩, ?_, ?_, ?_⟩
      · have htri1 := dist_triangle ξ₁ x ξ₂
        have htri2 := dist_triangle x y ξ₂
        have hx4 : dist x ξ₁ < dist ξ₁ ξ₂ / 4 := lt_of_lt_of_le hxd (min_le_right _ _)
        have hy4 : dist y ξ₂ < dist ξ₁ ξ₂ / 4 := lt_of_lt_of_le hyd (min_le_right _ _)
        rw [dist_comm] at hx4; linarith
      · refine le_trans (le_of_eq h1.symm) (measure_mono ?_)
        rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_comm]
        exact (lt_of_lt_of_le hxd (min_le_left _ _)).le
      · refine le_trans (le_of_eq h2.symm) (measure_mono ?_)
        rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_comm]
        exact (lt_of_lt_of_le hyd (min_le_left _ _)).le
    · rintro ⟨m, hm⟩
      choose x y hdist hx hy using hm
      obtain ⟨⟨ξ₁, ξ₂⟩, -, ψ, hψ_mono, hψ_tend⟩ :=
        (isCompact_univ : IsCompact (Set.univ : Set (SV × SV))).tendsto_subseq
          (x := fun k ↦ ((x k).1, (y k).1)) fun _ ↦ Set.mem_univ _
      have hdist_lim : 1 / (m + 1 : ℝ) ≤ dist ξ₁ ξ₂ := ge_of_tendsto
        ((continuous_dist.comp (continuous_fst.prodMk continuous_snd)).continuousAt.tendsto.comp
          hψ_tend) (Eventually.of_forall fun k ↦ hdist (ψ k))
      have hne : ξ₁ ≠ ξ₂ := dist_pos.mp (lt_of_lt_of_le (by positivity) hdist_lim)
      have h1_ge : (1 / 2 : ℝ≥0∞) ≤ (σ : Measure SV) {ξ₁} :=
        le_singleton_of_tendsto_closedBall σ hψ_mono
          (continuous_fst.continuousAt.tendsto.comp hψ_tend) hx
      have h2_ge : (1 / 2 : ℝ≥0∞) ≤ (σ : Measure SV) {ξ₂} :=
        le_singleton_of_tendsto_closedBall σ hψ_mono
          (continuous_snd.continuousAt.tendsto.comp hψ_tend) hy
      have hsum_le : (σ : Measure SV) {ξ₁} + (σ : Measure SV) {ξ₂} ≤ 1 := by
        rw [← measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton ξ₂)]
        exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      have hhalf_add : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
      refine ⟨ξ₁, ξ₂, hne, le_antisymm ?_ h1_ge, le_antisymm ?_ h2_ge⟩
      · by_contra hgt; push Not at hgt
        exact not_lt_of_ge hsum_le
          (hhalf_add ▸ ENNReal.add_lt_add_of_lt_of_le (by simp) hgt h2_ge)
      · by_contra hgt; push Not at hgt
        exact not_lt_of_ge hsum_le
          (hhalf_add ▸ ENNReal.add_lt_add_of_le_of_lt (by simp) h1_ge hgt)
  rw [heq]
  refine MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact (MeasurableSet.const _).inter
    ((measurableSet_le measurable_const
        ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
          measurable_subtype_coe)).inter
      (measurableSet_le measurable_const
        ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
          measurable_subtype_coe)))

end FinDim

end Inner

end Borel

end MaxAtomWeight

section NonElementarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz V
local notation "S" => Metric.sphere (0 : V) 1

private theorem infinite_of_finiteIndex {H : Type*} [Group H] [Infinite H]
    (K : Subgroup H) [K.FiniteIndex] : Infinite K := by
  classical
  by_contra hnot
  have _ : Finite K := not_infinite_iff_finite.mp hnot
  have _ : Finite (H ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  choose rep hrep using QuotientGroup.mk_surjective (s := K)
  let f : H → (H ⧸ K) × K := fun h ↦
    (QuotientGroup.mk h, ⟨(rep (QuotientGroup.mk h))⁻¹ * h,
      QuotientGroup.eq.mp (hrep (QuotientGroup.mk h))⟩)
  have hf_inj : Function.Injective f := fun h₁ h₂ heq ↦ by
    have hq : QuotientGroup.mk (s := K) h₁ = QuotientGroup.mk h₂ := congrArg Prod.fst heq
    have hk :
        (rep (QuotientGroup.mk h₁))⁻¹ * h₁ = (rep (QuotientGroup.mk h₂))⁻¹ * h₂ :=
      congrArg (fun p : (H ⧸ K) × K ↦ p.2.1) heq
    rw [hq] at hk; exact mul_left_cancel hk
  have _ : Finite H := Finite.of_injective f hf_inj
  exact not_finite H

private theorem exists_pos_lower_bound_of_finite_le {ι : Type*} {P : ι → Prop}
    (f : ι → ℝ) (hfin : {i : ι | f i ≤ 1 ∧ P i}.Finite) (hpos : ∀ i, P i → 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, P i → δ ≤ f i := by
  classical
  let vals : Finset ℝ := insert 1 (hfin.toFinset.image f)
  refine ⟨vals.min' (Finset.insert_nonempty _ _), ?_, fun i hi ↦ ?_⟩
  · rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv'
      exact hpos i (hfin.mem_toFinset.mp hi).2
  · by_cases hle1 : f i ≤ 1
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i, hfin.mem_toFinset.mpr ⟨hle1, hi⟩, rfl⟩))
    · exact le_trans (Finset.min'_le _ _ (Finset.mem_insert_self 1 _)) (le_of_not_ge hle1)

private theorem image_mul_left_eq_preimage {H : Type*} [Group H] (a : H) (A : Set H) :
    (a * ·) '' A = (a⁻¹ * ·) ⁻¹' A := by
  ext x; simp only [mem_image, mem_preimage]
  exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [inv_mul_cancel_left],
    fun hx ↦ ⟨_, hx, mul_inv_cancel_left a x⟩⟩

private theorem image_smul_eq_preimage {H X : Type*} [Group H] [MulAction H X]
    (a : H) (A : Set X) : (a • ·) '' A = (a⁻¹ • ·) ⁻¹' A := by
  ext x; simp only [mem_image, mem_preimage]
  exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [inv_smul_smul],
    fun hx ↦ ⟨_, hx, smul_inv_smul a x⟩⟩

private theorem continuous_upperHalfSpace_height :
    Continuous (UpperHalfSpace.height (E := E)) := by
  have heq : (UpperHalfSpace.height (E := E)) = (WithLp.sndL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe :=
    funext fun p ↦ (UpperHalfSpace.snd_coe p).symm
  rw [heq]; exact (WithLp.sndL 2 ℝ E ℝ).continuous.comp UpperHalfSpace.contMDiff_coe.continuous

private theorem lorentzToUpperHalfSpaceIsom_mul_apply_eq
    (g₁ g₂ : OrthochronousLorentz V) (p : UpperHalfSpace E) :
    lorentzToUpperHalfSpaceIsom (g₁ * g₂) p =
      lorentzToUpperHalfSpaceIsom g₁ (lorentzToUpperHalfSpaceIsom g₂ p) := by
  simp only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace, mul_smul]

private theorem lorentzToUpperHalfSpaceIsom_similarity_apply
    (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) (p : UpperHalfSpace E) :
    lorentzToUpperHalfSpaceIsom (lorentzSimilarity c hc A b) p =
      UpperHalfSpace.similarity c hc A b p := by
  change (lorentzToUpperHalfSpaceIsomHom (lorentzSimilarity c hc A b)) p = _
  rw [lorentzToUpperHalfSpaceIsomHom_similarity]

private theorem smul_cayleyBasePoint_of_lorentzSimilarity_eq
    {g : OrthochronousLorentz V} {c : ℝ} {hc : 0 < c} {A : E ≃ₗᵢ[ℝ] E} {b : E}
    (hg : g = lorentzSimilarity c hc A b) (hc1 : c = 1) (hb0 : b = 0) :
    g • cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)) =
      cayleyToHyperboloid upperHalfSpaceBasePoint := by
  rw [hg, ← cayleyToHyperboloid_similarity]
  congr 1; apply UpperHalfSpace.ext_fst_height
  · simp [UpperHalfSpace.coe_similarity_apply, coe_upperHalfSpaceBasePoint, hb0]
  · simp [UpperHalfSpace.height_similarity_apply, height_upperHalfSpaceBasePoint, hc1]

variable [FiniteDimensional ℝ E]

private theorem discreteTopology_of_isMeasureLattice
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G]
    (Γ : Subgroup G) (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E))) :
    DiscreteTopology Γ := by
  rw [Subgroup.isMeasureLattice_iff] at hlat
  exact hlat.1

private theorem volume_univ_eq_top_of_finrank_pos
    [MeasurableSpace E] [BorelSpace E] (hdim : 1 ≤ Module.finrank ℝ E) :
    (volume : Measure E) Set.univ = ⊤ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let B : ℕ → Set E := fun k ↦ Metric.ball ((k : ℝ) • v) (‖v‖ / 2)
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball] at hx₁ hx₂
    have htri := dist_triangle ((k₁ : ℝ) • v) x ((k₂ : ℝ) • v)
    rw [dist_comm ((k₁ : ℝ) • v) x] at htri
    have hdist :
        dist ((k₁ : ℝ) • v) ((k₂ : ℝ) • v) = |(k₁ : ℝ) - k₂| * ‖v‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(k₁ : ℝ) - k₂| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  have hB_meas : ∀ k, (volume : Measure E) (B k) = volume (Metric.ball (0 : E) (‖v‖ / 2)) :=
    fun k ↦ Measure.addHaar_ball_center volume ((k : ℝ) • v) (‖v‖ / 2)
  have hpos : (volume : Measure E) (Metric.ball (0 : E) (‖v‖ / 2)) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E) (half_pos hv_pos)).ne'
  refine eq_top_iff.mpr ?_
  calc (⊤ : ℝ≥0∞)
      = ∑' _k : ℕ, (volume : Measure E) (Metric.ball (0 : E) (‖v‖ / 2)) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm
    _ = ∑' k : ℕ, (volume : Measure E) (B k) := by simp_rw [hB_meas]
    _ = (volume : Measure E) (⋃ k : ℕ, B k) :=
        (measure_iUnion hB_disj fun _ ↦ Metric.isOpen_ball.measurableSet).symm
    _ ≤ (volume : Measure E) Set.univ := measure_mono (Set.subset_univ _)

private theorem upperHalfSpaceVolume_slab_eq_top
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    upperHalfSpaceVolume
      {p : UpperHalfSpace E |
        (p : V).fst ∈ (Set.univ : Set E) ∧ UpperHalfSpace.height p ∈ Set.Ico a b} = ⊤ := by
  rw [upperHalfSpaceVolume_prod_eq MeasurableSet.univ measurableSet_Ico
    (fun _ ht ↦ lt_of_lt_of_le ha ht.1), volume_univ_eq_top_of_finrank_pos hdim]
  have hb_pos : 0 < b := lt_trans ha hab
  have hint_pos : 0 < ∫⁻ t in Set.Ico a b,
      ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := by
    have hle : ENNReal.ofReal (b⁻¹ ^ (Module.finrank ℝ E + 1)) * volume (Set.Ico a b) ≤
        ∫⁻ t in Set.Ico a b,
          ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Ico fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (lt_of_lt_of_le ha ht.1) ht.2.le) _
    refine lt_of_lt_of_le ?_ hle
    rw [Real.volume_Ico]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  rw [ENNReal.top_mul hint_pos.ne']

/-- Any lattice `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`) is infinite. -/
theorem infinite_of_isMeasureLattice
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E))) :
    Infinite Γ := by
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  obtain ⟨𝓕, -, h𝓕, -, htop⟩ := exists_measurable_fundamentalDomain_op hdim Γ hlat
  have huniv : μG Set.univ = ⊤ := by
    have hpre : μG Set.univ = upperHalfSpaceVolume (Set.univ : Set (UpperHalfSpace E)) := by
      rw [← preimage_univ (f := fun g : G ↦ (specialLorentzHomeomorphUpperHalfSpaceProdK g).1)]
      exact specialLorentzHaarMeasure_preimage_fst (E' := E) MeasurableSet.univ
    have huv : upperHalfSpaceVolume (Set.univ : Set (UpperHalfSpace E)) = ⊤ := eq_top_iff.mpr
      (upperHalfSpaceVolume_slab_eq_top (E := E) hdim zero_lt_one one_lt_two ▸
        measure_mono (Set.subset_univ _))
    exact hpre.trans huv
  by_contra hnot
  have _ : Finite Γ := not_infinite_iff_finite.mp hnot
  have _ : Finite Γ.op := Finite.of_equiv Γ
    { toFun := fun g ↦ ⟨MulOpposite.op g.1, g.2⟩
      invFun := fun g ↦ ⟨MulOpposite.unop g.1, g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype Γ.op := Fintype.ofFinite _
  have hcov : (Set.univ : Set G) ≤ᵐ[μG] ⋃ γ : Γ.op, (γ • ·) ⁻¹' 𝓕 := by
    filter_upwards [h𝓕.ae_covers] with g ⟨γ, hγ⟩ _
    exact mem_iUnion.mpr ⟨γ, hγ⟩
  have hle : μG Set.univ ≤ ∑ _γ : Γ.op, μG 𝓕 :=
    calc μG Set.univ ≤ μG (⋃ γ : Γ.op, (γ • ·) ⁻¹' 𝓕) := measure_mono_ae hcov
      _ ≤ ∑' γ : Γ.op, μG ((γ • ·) ⁻¹' 𝓕) := measure_iUnion_le _
      _ = ∑ γ : Γ.op, μG ((· * MulOpposite.unop γ.1) ⁻¹' 𝓕) := tsum_fintype _
      _ = ∑ _γ : Γ.op, μG 𝓕 := Finset.sum_congr rfl fun γ _ ↦
          measure_preimage_mul_right μG (MulOpposite.unop γ.1) 𝓕
  rw [huniv] at hle
  exact not_lt_of_ge hle (ENNReal.sum_lt_top.mpr fun _ _ ↦ htop.lt_top)

/-- Volume bound for disjoint conjugated translates of a measurable set in `UpperHalfSpace E`. -/
private theorem upperHalfSpaceVolume_lt_top_of_conj_pairwiseDisjoint
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G) (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex]
    (h : OrthochronousLorentz V)
    {D : Set (UpperHalfSpace E)} (hD_meas : MeasurableSet D)
    (hdisj : Pairwise fun (γ₁ γ₂ : Γ₀) ↦
      Disjoint (lorentzToUpperHalfSpaceIsom (h * γ₁.1.1.1 * h⁻¹) '' D)
        (lorentzToUpperHalfSpaceIsom (h * γ₂.1.1.1 * h⁻¹) '' D)) :
    upperHalfSpaceVolume D < ⊤ := by
  classical
  let μG := specialLorentzHaarMeasure (E' := E)
  have _ : μG.IsMulRightInvariant := isMulRightInvariant_specialLorentzHaarMeasure (E := E) hdim
  have _ : μG.IsInvInvariant := isInvInvariant_specialLorentzHaarMeasure (E := E) hdim
  have hcnt : Countable Γ := by
    have hlat' := hlat; rw [Subgroup.isMeasureLattice_iff] at hlat'; exact hlat'.2.1
  obtain ⟨𝓕, h𝓕_meas, h𝓕, -, htop⟩ :=
    exists_measurable_fundamentalDomain_op hdim Γ hlat
  let D' : Set (UpperHalfSpace E) := lorentzToUpperHalfSpaceIsom h⁻¹ '' D
  have hD'_meas : MeasurableSet D' :=
    (lorentzToUpperHalfSpaceIsom h⁻¹).toDiffeomorph.toHomeomorph.measurableEmbedding
      |>.measurableSet_image.mpr hD_meas
  let π : G → UpperHalfSpace E := fun g ↦ (specialLorentzHomeomorphUpperHalfSpaceProdK g).1
  let B : Set G := π ⁻¹' D'
  have hB_meas : MeasurableSet B := hD'_meas.preimage
    (continuous_fst.comp specialLorentzHomeomorphUpperHalfSpaceProdK.continuous).measurable
  have hB_vol : μG B = upperHalfSpaceVolume D := by
    rw [← upperHalfSpaceVolume_image_lorentzToUpperHalfSpaceIsom h⁻¹ D]
    exact specialLorentzHaarMeasure_preimage_fst hD'_meas
  have hB_disj : Pairwise fun (γ₁ γ₂ : Γ₀) ↦
      Disjoint ((γ₁.1.1 * ·) '' B) ((γ₂.1.1 * ·) '' B) := by
    intro γ₁ γ₂ hne; rw [Set.disjoint_left]
    rintro g ⟨g₁, ⟨x₁, hx₁, hπg₁⟩, rfl⟩ ⟨g₂, ⟨x₂, hx₂, hπg₂⟩, heq⟩
    change γ₂.1.1 * g₂ = γ₁.1.1 * g₁ at heq
    have hpt : lorentzToUpperHalfSpaceIsom (h * γ₁.1.1.1 * h⁻¹) x₁ =
        lorentzToUpperHalfSpaceIsom (h * γ₂.1.1.1 * h⁻¹) x₂ := by
      have h1 : lorentzToUpperHalfSpaceIsom h (π (γ₁.1.1 * g₁)) =
          lorentzToUpperHalfSpaceIsom (h * γ₁.1.1.1 * h⁻¹) x₁ := by
        dsimp only [π] at hπg₁ ⊢
        rw [specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst, ← hπg₁,
          ← lorentzToUpperHalfSpaceIsom_mul_apply_eq,
          ← lorentzToUpperHalfSpaceIsom_mul_apply_eq, mul_assoc]
      have h2 : lorentzToUpperHalfSpaceIsom h (π (γ₂.1.1 * g₂)) =
          lorentzToUpperHalfSpaceIsom (h * γ₂.1.1.1 * h⁻¹) x₂ := by
        dsimp only [π] at hπg₂ ⊢
        rw [specialLorentzHomeomorphUpperHalfSpaceProdK_mul_left_fst, ← hπg₂,
          ← lorentzToUpperHalfSpaceIsom_mul_apply_eq,
          ← lorentzToUpperHalfSpaceIsom_mul_apply_eq, mul_assoc]
      rw [← h1, ← h2, heq]
    exact Set.disjoint_left.mp (hdisj hne) ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hpt.symm⟩
  let 𝓕L : Set G := Inv.inv '' 𝓕
  have h𝓕L_eq : 𝓕L = Inv.inv ⁻¹' 𝓕 := by ext g; simp [𝓕L]
  have h𝓕L_meas : MeasurableSet 𝓕L := h𝓕L_eq ▸ h𝓕_meas.preimage measurable_inv
  have h𝓕L_vol : μG 𝓕L = μG 𝓕 := h𝓕L_eq ▸ Measure.measure_preimage_inv μG 𝓕
  have h𝓕L_cov : ∀ᵐ g ∂μG, ∃ γ : Γ, g ∈ (γ.1 * ·) '' 𝓕L := by
    filter_upwards [(Measure.measurePreserving_inv μG).quasiMeasurePreserving.ae h𝓕.ae_covers]
      with g ⟨γ, hγ⟩
    exact ⟨⟨MulOpposite.unop γ.1, γ.2⟩, (MulOpposite.unop γ.1)⁻¹ * g,
      ⟨g⁻¹ * MulOpposite.unop γ.1, hγ, by simp [mul_inv_rev]⟩,
      mul_inv_cancel_left (MulOpposite.unop γ.1) g⟩
  have _ : Finite (Γ ⧸ Γ₀) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (Γ ⧸ Γ₀) := Fintype.ofFinite _
  choose rep hrep using QuotientGroup.mk_surjective (s := Γ₀)
  have hcov_B : B ≤ᵐ[μG] ⋃ q : Γ ⧸ Γ₀, ⋃ h0 : Γ₀,
      B ∩ (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L) := by
    filter_upwards [h𝓕L_cov] with g ⟨γ, hg⟩ hgB
    let q : Γ ⧸ Γ₀ := QuotientGroup.mk γ⁻¹
    have hrel' : γ * rep q ∈ Γ₀ := by
      simpa [mul_inv_rev] using Γ₀.inv_mem (QuotientGroup.eq.mp (hrep q))
    refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨⟨γ * rep q, hrel'⟩, hgB, ?_⟩⟩
    simpa [mul_assoc] using hg
  have hB_le : μG B ≤ ∑ _q : Γ ⧸ Γ₀, μG 𝓕L :=
    calc μG B
        ≤ μG (⋃ q : Γ ⧸ Γ₀, ⋃ h0 : Γ₀,
            B ∩ (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L)) := measure_mono_ae hcov_B
      _ ≤ ∑ q : Γ ⧸ Γ₀,
            μG (⋃ h0 : Γ₀, B ∩ (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _q : Γ ⧸ Γ₀, μG 𝓕L := Finset.sum_le_sum fun q _ ↦ by
          let Rq : Set G := ((rep q)⁻¹.1 * ·) '' 𝓕L
          have hRq_eq : Rq = ((rep q).1 * ·) ⁻¹' 𝓕L := by
            rw [show Rq = ((rep q)⁻¹.1 * ·) '' 𝓕L from rfl, image_mul_left_eq_preimage]; simp
          have hRq_meas : MeasurableSet Rq :=
            hRq_eq ▸ h𝓕L_meas.preimage (measurable_const_mul _)
          have hpiece : ∀ h0 : Γ₀,
              μG (B ∩ (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L)) =
                μG ((((h0⁻¹).1.1 * ·) '' B) ∩ Rq) := fun h0 ↦ by
            have hpre : (h0.1.1 * ·) ⁻¹' (B ∩ (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L)) =
                ((((h0⁻¹).1.1 * ·) '' B) ∩ Rq) := by
              ext g
              simp only [mem_preimage, mem_inter_iff, mem_image, Rq, Subgroup.coe_mul,
                Subgroup.coe_inv]
              refine ⟨?_, ?_⟩
              · rintro ⟨hgB, x, hx, hgx⟩
                exact ⟨⟨h0.1.1 * g, hgB, by group⟩, x, hx,
                  mul_left_cancel (a := h0.1.1) (by simpa [mul_assoc] using hgx)⟩
              · rintro ⟨⟨y, hyB, hgy⟩, x, hx, hgx⟩
                have hy : h0.1.1 * g = y := by
                  calc h0.1.1 * g = h0.1.1 * (h0.1.1⁻¹ * y) := by rw [← hgy]
                    _ = y := by group
                exact ⟨hy ▸ hyB, x, hx, by rw [mul_assoc, hgx]⟩
            have hset_meas : MeasurableSet (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L) :=
              image_mul_left_eq_preimage _ 𝓕L ▸ h𝓕L_meas.preimage (measurable_const_mul _)
            rw [← hpre]
            exact ((measurePreserving_mul_left μG h0.1.1).measure_preimage
              (hB_meas.inter hset_meas).nullMeasurableSet).symm
          have hdisj_q : Pairwise fun (h1 h2 : Γ₀) ↦
              Disjoint ((((h1⁻¹).1.1 * ·) '' B) ∩ Rq)
                ((((h2⁻¹).1.1 * ·) '' B) ∩ Rq) := fun _ _ hne ↦
            Disjoint.mono inter_subset_left inter_subset_left
              (hB_disj fun h ↦ hne (inv_inj.mp h))
          have hmeas_q : ∀ h0 : Γ₀,
              MeasurableSet ((((h0⁻¹).1.1 * ·) '' B) ∩ Rq) := fun h0 ↦
            (image_mul_left_eq_preimage _ B ▸
              hB_meas.preimage (measurable_const_mul _)).inter hRq_meas
          calc μG (⋃ h0 : Γ₀, B ∩ (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L))
              ≤ ∑' h0 : Γ₀,
                  μG (B ∩ (((h0.1 * (rep q)⁻¹).1 * ·) '' 𝓕L)) := measure_iUnion_le _
            _ = ∑' h0 : Γ₀, μG ((((h0⁻¹).1.1 * ·) '' B) ∩ Rq) := by simp_rw [hpiece]
            _ = μG (⋃ h0 : Γ₀, ((((h0⁻¹).1.1 * ·) '' B) ∩ Rq)) :=
                (measure_iUnion hdisj_q hmeas_q).symm
            _ ≤ μG Rq := measure_mono (iUnion_subset fun _ ↦ inter_subset_right)
            _ = μG 𝓕L := hRq_eq ▸ measure_preimage_mul μG (rep q).1 𝓕L
  rw [← hB_vol]
  exact lt_of_le_of_lt hB_le (h𝓕L_vol ▸ ENNReal.sum_lt_top.mpr fun _ _ ↦ htop.lt_top)

/-- Finiteness of `{γ : Γ | hyperboloidDist x ((h * γ * h⁻¹) • x) ≤ R}` for any discrete
`Γ ≤ SO⁺(n, 1)` and any `h ∈ O⁺(n, 1)`. -/
private theorem finite_conj_hyperboloidDist_le (Γ : Subgroup G) [DiscreteTopology Γ]
    (h : OrthochronousLorentz V) (x : hyperboloid V) (R : ℝ) :
    {γ : Γ | Hyperboloid.hyperboloidDist x ((h * γ.1.1 * h⁻¹) • x) ≤ R}.Finite := by
  let q₀ : hyperboloid V := h⁻¹ • x
  let p₀ : UpperHalfSpace E := hyperboloidToUpperHalfSpace q₀
  let K_hyp : Set (hyperboloid V) := {q | Hyperboloid.hyperboloidDist q₀ q ≤ R}
  have hK_hyp_comp : IsCompact K_hyp := by
    let R₀ : ℝ := Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q₀ + max R 0
    have hsub : K_hyp ⊆
        Hyperboloid.parametrization '' Metric.closedBall (0 : V) (Real.cosh R₀) := by
      intro q hq
      refine ⟨(q : ℝ × V).2, ?_, Hyperboloid.parametrization_symm_apply q ▸
        Hyperboloid.parametrization.apply_symm_apply q⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri := Hyperboloid.hyperboloidDist_triangle (hyperboloidBasePoint V) q₀ q
      have hd : Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q ≤ R₀ := by
        have hle : Hyperboloid.hyperboloidDist q₀ q ≤ max R 0 := hq.trans (le_max_left R 0)
        dsimp only [R₀]; linarith
      have hcosh : (q : ℝ × V).1 =
          Real.cosh (Hyperboloid.hyperboloidDist (hyperboloidBasePoint V) q) := by
        rw [Hyperboloid.cosh_hyperboloidDist]; simp [lorentzForm_apply]
      have hle : ‖(q : ℝ × V).2‖ ≤ (q : ℝ × V).1 := by
        nlinarith [Hyperboloid.time_sq q, Hyperboloid.time_pos q, norm_nonneg (q : ℝ × V).2]
      have hmono := Real.cosh_strictMonoOn.monotoneOn (Hyperboloid.hyperboloidDist_nonneg _ _)
        (add_nonneg (Hyperboloid.hyperboloidDist_nonneg _ _) (le_max_right R 0)) hd
      linarith
    exact ((isCompact_closedBall (0 : V) (Real.cosh R₀)).image
        Hyperboloid.parametrization.continuous).of_isClosed_subset
      (isClosed_le (continuous_hyperboloidDist_left q₀) continuous_const) hsub
  let e := specialLorentzHomeomorphUpperHalfSpaceProdK (E := E)
  let σ₀ : G := upperHalfSpaceIwasawaSection p₀
  let K_G : Set G :=
    (· * σ₀⁻¹) '' (e ⁻¹' ((cayleyHomeomorph.symm '' K_hyp) ×ˢ Set.univ))
  have hK_G_comp : IsCompact K_G :=
    (e.isClosedEmbedding.isCompact_preimage
      ((hK_hyp_comp.image cayleyHomeomorph.symm.continuous).prod isCompact_univ)).image
      (continuous_mul_const σ₀⁻¹)
  refine ((finite_inter_of_isCompact_discrete Γ hK_G_comp).preimage
    Subtype.val_injective.injOn).subset fun γ hγ ↦ ?_
  refine ⟨⟨γ.1 * σ₀, ⟨⟨γ.1.1 • q₀, ?_, ?_⟩, trivial⟩, by group⟩, γ.2⟩
  · change Hyperboloid.hyperboloidDist (h⁻¹ • x) (γ.1.1 • (h⁻¹ • x)) ≤ R
    have h1 :=
      OrthochronousLorentz.hyperboloidDist_smul h (h⁻¹ • x) (γ.1.1 • (h⁻¹ • x))
    rw [smul_inv_smul, ← mul_smul, ← mul_smul] at h1
    exact h1 ▸ hγ
  · change hyperboloidToUpperHalfSpace (γ.1.1 • q₀) = (e (γ.1 * σ₀)).1
    rw [fst_specialLorentzHomeomorphUpperHalfSpaceProdK, Subgroup.coe_mul, mul_smul,
      upperHalfSpaceIwasawaSection_smul_base, cayley_hyperboloidToUpperHalfSpace]

/-- Every discrete, freely acting subgroup `Γ ≤ SO⁺(n, 1)` admits a countable open cover
`U : ℕ → Set (hyperboloid V)` of `ℍⁿ` such that each `U k` has pairwise disjoint
`Γ`-translates. -/
theorem exists_disjoint_open_cover_hyperboloid
    (Γ : Subgroup G) [DiscreteTopology Γ]
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : hyperboloid V, γ.1.1 • x ≠ x) :
    ∃ U : ℕ → Set (hyperboloid V),
      (∀ k, IsOpen (U k)) ∧
      (⋃ k, U k) = Set.univ ∧
      ∀ k, Pairwise fun (γ₁ γ₂ : Γ) ↦
        Disjoint ((γ₁.1.1 • ·) '' U k) ((γ₂.1.1 • ·) '' U k) := by
  classical
  have hex_ball : ∀ x : hyperboloid V, ∃ r : ℝ, 0 < r ∧
      Pairwise fun (γ₁ γ₂ : Γ) ↦
        Disjoint
          ((γ₁.1.1 • ·) '' {y : hyperboloid V | Hyperboloid.hyperboloidDist x y < r})
          ((γ₂.1.1 • ·) '' {y : hyperboloid V | Hyperboloid.hyperboloidDist x y < r}) :=
    fun x ↦ by
    obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_lower_bound_of_finite_le
      (fun γ : Γ ↦ Hyperboloid.hyperboloidDist x (γ.1.1 • x))
      ((finite_conj_hyperboloidDist_le Γ 1 x 1).subset fun γ hγ ↦ by simpa using hγ.1)
      (fun γ hγ ↦ hyperboloidDist_pos_of_ne (hfree γ hγ x).symm)
    refine ⟨δ / 2, half_pos hδ_pos, fun γ₁ γ₂ hne ↦ ?_⟩
    dsimp only; rw [Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    change γ₂.1.1 • y₂ = γ₁.1.1 • y₁ at heq
    change Hyperboloid.hyperboloidDist x y₁ < δ / 2 at hy₁
    change Hyperboloid.hyperboloidDist x y₂ < δ / 2 at hy₂
    have hmove : (γ₂⁻¹ * γ₁).1.1 • y₁ = y₂ := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, mul_smul,
        ← heq, inv_smul_smul]
    have htri := Hyperboloid.hyperboloidDist_triangle x y₂ ((γ₂⁻¹ * γ₁).1.1 • x)
    have hisom : Hyperboloid.hyperboloidDist y₂ ((γ₂⁻¹ * γ₁).1.1 • x) =
        Hyperboloid.hyperboloidDist y₁ x := by
      rw [← hmove, OrthochronousLorentz.hyperboloidDist_smul]
    rw [hisom, Hyperboloid.hyperboloidDist_comm y₁ x] at htri
    linarith [hδ_le (γ₂⁻¹ * γ₁) (fun h ↦ hne (inv_mul_eq_one.mp h).symm)]
  choose r hr_pos hr_disj using hex_ball
  let U₀ : hyperboloid V → Set (hyperboloid V) :=
    fun x ↦ {y | Hyperboloid.hyperboloidDist x y < r x}
  have hU₀_open : ∀ x, IsOpen (U₀ x) := fun x ↦
    isOpen_lt (continuous_hyperboloidDist_left x) continuous_const
  obtain ⟨t, ht_cnt, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U₀ hU₀_open
  have ht_univ : ⋃ x ∈ t, U₀ x = Set.univ := by
    rw [ht_cov]
    exact Set.eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, by
      change Hyperboloid.hyperboloidDist x x < r x
      rw [Hyperboloid.hyperboloidDist_self]; exact hr_pos x⟩
  have ht_ne : t.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hmem : hyperboloidBasePoint V ∈ ⋃ x ∈ t, U₀ x := ht_univ ▸ Set.mem_univ _
    simp [hempty] at hmem
  obtain ⟨f, hf_range⟩ := ht_cnt.exists_eq_range ht_ne
  exact ⟨fun k ↦ U₀ (f k), fun k ↦ hU₀_open (f k),
    by rw [← ht_univ, hf_range, biUnion_range], fun k ↦ hr_disj (f k)⟩

/-- No freely acting lattice `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`) preserves a probability measure
on `ℍⁿ`. -/
theorem not_exists_invariant_probMeasure_hyperboloid
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G)
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : hyperboloid V, γ.1.1 • x ≠ x)
    (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E))) :
    ¬ ∃ (ν : Measure (hyperboloid V)),
      IsProbabilityMeasure ν ∧ ∀ γ : Γ, ν.map (γ.1.1 • ·) = ν := by
  have _ : DiscreteTopology Γ := discreteTopology_of_isMeasureLattice Γ hlat
  have _ : Infinite Γ := infinite_of_isMeasureLattice hdim Γ hlat
  rintro ⟨ν, hprob, hinv⟩
  let _ := hprob
  obtain ⟨U, hU_open, hU_cov, hU_disj⟩ := exists_disjoint_open_cover_hyperboloid Γ hfree
  have hex_pos : ∃ k : ℕ, 0 < ν (U k) := by
    by_contra hall; push Not at hall
    have h0 : ν (⋃ k : ℕ, U k) = 0 :=
      measure_iUnion_null fun k ↦ le_antisymm (hall k) bot_le
    rw [hU_cov, measure_univ] at h0; exact one_ne_zero h0
  obtain ⟨k, hk_pos⟩ := hex_pos
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hk_pos.ne' ENNReal.one_ne_top
  obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq Γ N
  have hcont : ∀ g : OrthochronousLorentz V,
      Continuous (fun x : hyperboloid V ↦ g • x) := fun g ↦
    OrthochronousLorentz.continuous_smul_hyperboloid.comp (continuous_const.prodMk continuous_id)
  have hsum : ν (⋃ γ ∈ F, (γ.1.1 • ·) '' U k) = (N : ℝ≥0∞) * ν (U k) := by
    rw [measure_biUnion_finset (fun γ₁ _ γ₂ _ hne ↦ hU_disj k hne)
      (fun γ _ ↦ image_smul_eq_preimage γ.1.1 (U k) ▸
        (hU_open k).measurableSet.preimage (hcont _).measurable)]
    have hpiece : ∀ γ : Γ, ν ((γ.1.1 • ·) '' U k) = ν (U k) := fun γ ↦ by
      rw [image_smul_eq_preimage, ← Measure.map_apply (hcont γ.1.1⁻¹).measurable
        (hU_open k).measurableSet]
      simpa using congrArg (fun m : Measure (hyperboloid V) ↦ m (U k)) (hinv γ⁻¹)
    simp_rw [hpiece, Finset.sum_const, hF_card, nsmul_eq_mul]
  have hle1 : ν (⋃ γ ∈ F, (γ.1.1 • ·) '' U k) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  exact not_lt_of_ge (hsum ▸ hle1) hN

/-- Auxiliary: if `Γ₀ ≤ Γ` has finite index and `h ∈ O⁺(n, 1)` conjugates every `γ ∈ Γ₀` to
`lorentzSimilarity c A 0`, we obtain a contradiction with finite covolume and free action. -/
private theorem false_of_conj_fixes_sphereZero_sphereInfinity
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G)
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : hyperboloid V, γ.1.1 • x ≠ x)
    (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex]
    (h : OrthochronousLorentz V)
    (hfix : ∀ γ : Γ₀,
      (h * γ.1.1.1 * h⁻¹) • (sphereZero (E := E)) = sphereZero ∧
      (h * γ.1.1.1 * h⁻¹) • (sphereInfinity (E := E)) = sphereInfinity) :
    False := by
  have _ : DiscreteTopology Γ := discreteTopology_of_isMeasureLattice Γ hlat
  have _ : Infinite Γ := infinite_of_isMeasureLattice hdim Γ hlat
  have _ : Infinite Γ₀ := infinite_of_finiteIndex Γ₀
  have hsim : ∀ γ : Γ₀, ∃ (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E),
      h * γ.1.1.1 * h⁻¹ = lorentzSimilarity c hc A 0 := fun γ ↦ by
    obtain ⟨c, hc, A, b, hEq⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity (hfix γ).2
    have hb0 : b = 0 := by
      have hz := (hfix γ).1; rw [hEq, lorentzSimilarity_smul_sphereZero] at hz
      exact stereoToSphere_injective (hz.trans stereoToSphere_zero.symm)
    exact ⟨c, hc, A, hb0 ▸ hEq⟩
  choose c hc A hEq using hsim
  have hc_mul : ∀ γ₁ γ₂ : Γ₀, c (γ₁ * γ₂) = c γ₁ * c γ₂ := fun γ₁ γ₂ ↦ by
    have hmul : lorentzSimilarity (c (γ₁ * γ₂)) (hc (γ₁ * γ₂)) (A (γ₁ * γ₂)) 0 =
        lorentzSimilarity (c γ₁ * c γ₂) (mul_pos (hc γ₁) (hc γ₂))
          ((A γ₂).trans (A γ₁)) 0 := by
      calc lorentzSimilarity (c (γ₁ * γ₂)) (hc (γ₁ * γ₂)) (A (γ₁ * γ₂)) 0
          = h * (γ₁ * γ₂).1.1.1 * h⁻¹ := (hEq (γ₁ * γ₂)).symm
        _ = (h * γ₁.1.1.1 * h⁻¹) * (h * γ₂.1.1.1 * h⁻¹) := by
            simp only [Subgroup.coe_mul]; group
        _ = lorentzSimilarity (c γ₁) (hc γ₁) (A γ₁) 0 *
              lorentzSimilarity (c γ₂) (hc γ₂) (A γ₂) 0 := by rw [hEq γ₁, hEq γ₂]
        _ = _ := by rw [lorentzSimilarity_mul]; simp
    have hht := congrArg (fun g : OrthochronousLorentz V ↦
      UpperHalfSpace.height (lorentzToUpperHalfSpaceIsom g upperHalfSpaceBasePoint)) hmul
    simp only [lorentzToUpperHalfSpaceIsom_similarity_apply,
      UpperHalfSpace.height_similarity_apply, height_upperHalfSpaceBasePoint, mul_one] at hht
    exact hht
  have hc_inv : ∀ γ : Γ₀, c γ⁻¹ = (c γ)⁻¹ := fun γ ↦ by
    have h1 : c 1 = 1 := by have hm := hc_mul 1 1; rw [mul_one] at hm; nlinarith [hc 1]
    have hm := hc_mul γ γ⁻¹; rw [mul_inv_cancel, h1] at hm
    exact eq_inv_of_mul_eq_one_right hm.symm
  have hc_ne_one : ∀ γ : Γ₀, γ ≠ 1 → c γ ≠ 1 := fun γ hne h1 ↦ by
    have hfix_pt := smul_cayleyBasePoint_of_lorentzSimilarity_eq (hEq γ) h1 rfl
    refine hfree γ.1 (fun hγ1 ↦ hne (Subtype.ext hγ1))
      (h⁻¹ • cayleyToHyperboloid upperHalfSpaceBasePoint) ?_
    simpa [mul_smul] using congrArg (h⁻¹ • ·) hfix_pt
  have hdist_eq : ∀ γ : Γ₀,
      Hyperboloid.hyperboloidDist (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
        ((h * γ.1.1.1 * h⁻¹) • cayleyToHyperboloid upperHalfSpaceBasePoint) =
        |Real.log (c γ)| := fun γ ↦ by
    have hcosh := cosh_hyperboloidDist_lorentzSimilarity_eq (c γ) (hc γ) (A γ) 0
      (upperHalfSpaceBasePoint (E := E))
    rw [← hEq γ, coe_upperHalfSpaceBasePoint, height_upperHalfSpaceBasePoint] at hcosh
    simp only [WithLp.toLp_fst, map_zero, smul_zero, add_zero, sub_self, norm_zero, zero_pow
      two_ne_zero, zero_div] at hcosh
    exact Real.cosh_strictMonoOn.injOn (Hyperboloid.hyperboloidDist_nonneg _ _) (abs_nonneg _)
      (by rw [Real.cosh_abs]; exact hcosh)
  have hfin_bdd : {γ : Γ₀ | |Real.log (c γ)| ≤ 1 ∧ γ ≠ 1}.Finite := by
    have hfin := finite_conj_hyperboloidDist_le Γ h
      (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) 1
    refine (hfin.preimage Subtype.val_injective.injOn).subset fun γ hγ ↦ ?_
    change Hyperboloid.hyperboloidDist _ _ ≤ 1; rw [hdist_eq γ]; exact hγ.1
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_lower_bound_of_finite_le
    (fun γ : Γ₀ ↦ |Real.log (c γ)|) hfin_bdd fun γ hγ ↦
      abs_pos.mpr fun h0 ↦ hc_ne_one γ hγ
        ((Real.log_eq_zero.mp h0).resolve_left (hc γ).ne' |>.resolve_right (by linarith [hc γ]))
  let D : Set (UpperHalfSpace E) :=
    {p | (p : V).fst ∈ (Set.univ : Set E) ∧ UpperHalfSpace.height p ∈ Set.Ico 1 (Real.exp δ)}
  have hD_meas : MeasurableSet D := MeasurableSet.univ.inter
    (measurableSet_Ico.preimage continuous_upperHalfSpace_height.measurable)
  have hD_disj : Pairwise fun (γ₁ γ₂ : Γ₀) ↦
      Disjoint (lorentzToUpperHalfSpaceIsom (h * γ₁.1.1.1 * h⁻¹) '' D)
        (lorentzToUpperHalfSpaceIsom (h * γ₂.1.1.1 * h⁻¹) '' D) := by
    intro γ₁ γ₂ hne; rw [Set.disjoint_left]
    rintro y ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
    have hht := congrArg UpperHalfSpace.height heq
    rw [hEq γ₁, hEq γ₂, lorentzToUpperHalfSpaceIsom_similarity_apply,
      lorentzToUpperHalfSpaceIsom_similarity_apply, UpperHalfSpace.height_similarity_apply,
      UpperHalfSpace.height_similarity_apply] at hht
    have hlog_eq : Real.log (c γ₁) + Real.log (UpperHalfSpace.height p₁) =
        Real.log (c γ₂) + Real.log (UpperHalfSpace.height p₂) := by
      rw [← Real.log_mul (hc γ₁).ne' (UpperHalfSpace.height_pos p₁).ne',
        ← Real.log_mul (hc γ₂).ne' (UpperHalfSpace.height_pos p₂).ne', hht]
    have hdiff : Real.log (c (γ₂⁻¹ * γ₁)) =
        Real.log (UpperHalfSpace.height p₂) - Real.log (UpperHalfSpace.height p₁) := by
      rw [hc_mul, hc_inv, Real.log_mul (inv_pos.mpr (hc γ₂)).ne' (hc γ₁).ne', Real.log_inv]
      linarith
    have h1_lo : 0 ≤ Real.log (UpperHalfSpace.height p₁) := Real.log_nonneg hp₁.2.1
    have h1_hi : Real.log (UpperHalfSpace.height p₁) < δ :=
      Real.log_exp δ ▸ Real.log_lt_log (UpperHalfSpace.height_pos p₁) hp₁.2.2
    have h2_lo : 0 ≤ Real.log (UpperHalfSpace.height p₂) := Real.log_nonneg hp₂.2.1
    have h2_hi : Real.log (UpperHalfSpace.height p₂) < δ :=
      Real.log_exp δ ▸ Real.log_lt_log (UpperHalfSpace.height_pos p₂) hp₂.2.2
    have habs_lt : |Real.log (c (γ₂⁻¹ * γ₁))| < δ := by
      rw [hdiff, abs_lt]; constructor <;> linarith
    linarith [hδ_le (γ₂⁻¹ * γ₁) (fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm)]
  exact (upperHalfSpaceVolume_lt_top_of_conj_pairwiseDisjoint
      hdim Γ hlat Γ₀ h hD_meas hD_disj).ne
    (upperHalfSpaceVolume_slab_eq_top hdim zero_lt_one (Real.one_lt_exp_iff.mpr hδ_pos))

/-- No freely acting lattice `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`) stabilizes a finite nonempty subset of
`Metric.sphere 0 1`. -/
theorem not_exists_finite_invariant_sphere_set
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G)
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : hyperboloid V, γ.1.1 • x ≠ x)
    (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E))) :
    ¬ ∃ F : Set S, F.Finite ∧ F.Nonempty ∧ ∀ γ : Γ, (γ.1.1 • ·) '' F = F := by
  classical
  have _ : DiscreteTopology Γ := discreteTopology_of_isMeasureLattice Γ hlat
  have _ : Infinite Γ := infinite_of_isMeasureLattice hdim Γ hlat
  rintro ⟨F, hF_fin, hF_ne, hF_inv⟩
  have hact_mem : ∀ (γ : Γ) (y : S), y ∈ F → γ.1.1 • y ∈ F := fun γ y hy ↦ by
    rw [← hF_inv γ]; exact ⟨y, hy, rfl⟩
  let permHom : Γ →* Equiv.Perm F :=
    { toFun := fun γ ↦
        { toFun := fun x ↦ ⟨γ.1.1 • x.1, hact_mem γ x.1 x.2⟩
          invFun := fun x ↦ ⟨γ⁻¹.1.1 • x.1, hact_mem γ⁻¹ x.1 x.2⟩
          left_inv := fun x ↦ Subtype.ext (by simp)
          right_inv := fun x ↦ Subtype.ext (by simp) }
      map_one' := by ext x; simp
      map_mul' := fun γ₁ γ₂ ↦ by ext x; simp [mul_smul] }
  let Γ₀ : Subgroup Γ := permHom.ker
  have _ : Finite F := hF_fin.to_subtype
  have _ : Finite (Equiv.Perm F) := inferInstance
  have _ : Γ₀.FiniteIndex :=
    have _ : Finite (Γ ⧸ Γ₀) :=
      Finite.of_injective _ (QuotientGroup.kerLift_injective permHom)
    Subgroup.finiteIndex_of_finite_quotient
  have _ : Infinite Γ₀ := infinite_of_finiteIndex Γ₀
  have hΓ₀_fix : ∀ (γ : Γ₀) (ξ : S), ξ ∈ F → γ.1.1.1 • ξ = ξ :=
    fun γ ξ hξ ↦ congrArg (fun e : Equiv.Perm F ↦ (e ⟨ξ, hξ⟩).1) γ.2
  by_cases h3 : ∃ ξ₁ ∈ F, ∃ ξ₂ ∈ F, ∃ ξ₃ ∈ F,
      ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₂ ≠ ξ₃
  · obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, ξ₃, hξ₃, h12, h13, h23⟩ := h3
    obtain ⟨h, hh₁, hh₂⟩ :=
      OrthochronousLorentz.exists_smul_pair_eq_sphereZero_sphereInfinity (E := E) h12
    obtain ⟨x₀, hx₀⟩ := exists_stereoToSphere_eq
      (fun heq ↦ h23 (MulAction.injective h (hh₂.trans heq.symm)))
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦
      h13 (MulAction.injective h (hh₁.trans (by rwa [h0, stereoToSphere_zero] at hx₀)))
    obtain ⟨γ, hγ_ne⟩ := exists_ne (1 : Γ₀)
    have hfix_inf : (h * γ.1.1.1 * h⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
      rw [mul_smul, mul_smul, ← hh₂, inv_smul_smul, hΓ₀_fix γ ξ₂ hξ₂, hh₂]
    have hfix_zero : (h * γ.1.1.1 * h⁻¹) • (sphereZero (E := E)) = sphereZero := by
      rw [mul_smul, mul_smul, ← hh₁, inv_smul_smul, hΓ₀_fix γ ξ₁ hξ₁, hh₁]
    have hfix_x₀ : (h * γ.1.1.1 * h⁻¹) • stereoToSphere x₀ = stereoToSphere x₀ := by
      rw [hx₀, mul_smul, mul_smul, inv_smul_smul, hΓ₀_fix γ ξ₃ hξ₃]
    obtain ⟨c, hc, A, b, hsim⟩ := exists_lorentzSimilarity_of_smul_sphereInfinity hfix_inf
    have hb0 : b = 0 := by
      rw [hsim, lorentzSimilarity_smul_sphereZero] at hfix_zero
      exact stereoToSphere_injective (hfix_zero.trans stereoToSphere_zero.symm)
    rw [hsim, hb0, lorentzSimilarity_smul_stereoToSphere, add_zero] at hfix_x₀
    have hc1 : c = 1 := by
      have hn := congrArg norm (stereoToSphere_injective hfix_x₀)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, LinearIsometryEquiv.norm_map] at hn
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne) (by linarith)
    have hfix_base := smul_cayleyBasePoint_of_lorentzSimilarity_eq hsim hc1 hb0
    refine hfree γ.1 (fun h1 ↦ hγ_ne (Subtype.ext h1))
      (h⁻¹ • cayleyToHyperboloid upperHalfSpaceBasePoint) ?_
    simpa [mul_smul] using congrArg (h⁻¹ • ·) hfix_base
  · by_cases h2 : ∃ ξ₁ ∈ F, ∃ ξ₂ ∈ F, ξ₁ ≠ ξ₂
    · obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, h12⟩ := h2
      obtain ⟨h, hh₁, hh₂⟩ :=
        OrthochronousLorentz.exists_smul_pair_eq_sphereZero_sphereInfinity (E := E) h12
      exact false_of_conj_fixes_sphereZero_sphereInfinity hdim Γ hfree hlat Γ₀ h fun γ ↦
        ⟨by rw [mul_smul, mul_smul, ← hh₁, inv_smul_smul, hΓ₀_fix γ ξ₁ hξ₁, hh₁],
         by rw [mul_smul, mul_smul, ← hh₂, inv_smul_smul, hΓ₀_fix γ ξ₂ hξ₂, hh₂]⟩
    · obtain ⟨ξ, hξF⟩ := hF_ne
      have hΓ_fix : ∀ γ : Γ, γ.1.1 • ξ = ξ := fun γ ↦ by
        by_contra hne
        exact h2 ⟨ξ, hξF, γ.1.1 • ξ, hact_mem γ ξ hξF, Ne.symm hne⟩
      obtain ⟨h, hh⟩ := OrthochronousLorentz.exists_smul_sphere_eq ξ (sphereInfinity (E := E))
      have hsim : ∀ γ : Γ, ∃ (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E),
          h * γ.1.1 * h⁻¹ = lorentzSimilarity c hc A b := fun γ ↦
        exists_lorentzSimilarity_of_smul_sphereInfinity (by
          rw [mul_smul, mul_smul, ← hh, inv_smul_smul, hΓ_fix γ, hh])
      choose c hc A b hEq using hsim
      by_cases hlox : ∃ γ₀ : Γ, c γ₀ ≠ 1
      · obtain ⟨γ₀, hc₀_ne⟩ := hlox
        have hγ₀_ne : γ₀ ≠ 1 := fun h1 ↦ by
          have h1sim : lorentzSimilarity (c γ₀) (hc γ₀) (A γ₀) (b γ₀) =
              lorentzSimilarity 1 one_pos (.refl ℝ E) 0 := by
            rw [← hEq γ₀, h1, Subgroup.coe_one, Subgroup.coe_one, mul_one, mul_inv_cancel,
              lorentzSimilarity_one]
          have hht := congrArg (fun g : OrthochronousLorentz V ↦
            UpperHalfSpace.height (lorentzToUpperHalfSpaceIsom g upperHalfSpaceBasePoint)) h1sim
          simp only [lorentzToUpperHalfSpaceIsom_similarity_apply,
            UpperHalfSpace.height_similarity_apply, height_upperHalfSpaceBasePoint, mul_one] at hht
          exact hc₀_ne hht
        have hγ₀_lox : IsLoxodromic γ₀.1.1 :=
          ⟨hfree γ₀ hγ₀_ne, by
            rw [← translationLength_conj h γ₀.1.1, hEq γ₀,
              translationLength_lorentzSimilarity]
            exact abs_pos.mpr fun h0 ↦ hc₀_ne
              ((Real.log_eq_zero.mp h0).resolve_left (hc γ₀).ne'
                |>.resolve_right (by linarith [hc γ₀]))⟩
        obtain ⟨h₁, A₀, hconj₀⟩ := hγ₀_lox.exists_conj_similarity
        have hexp_ne : Real.exp (translationLength γ₀.1.1) ≠ 1 :=
          (Real.one_lt_exp_iff.mpr hγ₀_lox.2).ne'
        have hfix_ξ : (h₁ * γ₀.1.1 * h₁⁻¹) • (h₁ • ξ) = h₁ • ξ := by
          rw [mul_smul, mul_smul, inv_smul_smul, hΓ_fix γ₀]
        have hξ_or : h₁ • ξ = sphereInfinity ∨ h₁ • ξ = sphereZero := by
          by_cases hinf : h₁ • ξ = sphereInfinity
          · exact Or.inl hinf
          · right
            obtain ⟨z, hz⟩ := exists_stereoToSphere_eq hinf
            rw [hconj₀, ← hz, lorentzSimilarity_smul_stereoToSphere, add_zero] at hfix_ξ
            have hn := congrArg norm (stereoToSphere_injective hfix_ξ)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
              LinearIsometryEquiv.norm_map] at hn
            have hmul0 : (Real.exp (translationLength γ₀.1.1) - 1) * ‖z‖ = 0 := by linarith
            have hz0 : z = 0 :=
              norm_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hexp_ne))
            rw [← hz, hz0, stereoToSphere_zero]
        have hex_h' : ∃ (h' : OrthochronousLorentz V) (c₀ : ℝ) (hc₀ : 0 < c₀),
            c₀ ≠ 1 ∧ h' • ξ = sphereInfinity ∧
            h' * γ₀.1.1 * h'⁻¹ = lorentzSimilarity c₀ hc₀ A₀ 0 := by
          rcases hξ_or with hinf | hzero
          · exact ⟨h₁, Real.exp (translationLength γ₀.1.1), Real.exp_pos _,
              hexp_ne, hinf, hconj₀⟩
          · refine ⟨lorentzUnitInversion * h₁, (Real.exp (translationLength γ₀.1.1))⁻¹,
              inv_pos.mpr (Real.exp_pos _), inv_ne_one.mpr hexp_ne,
              by rw [mul_smul, hzero, lorentzUnitInversion_smul_sphereZero], ?_⟩
            calc (lorentzUnitInversion * h₁) * γ₀.1.1 * (lorentzUnitInversion * h₁)⁻¹
                = lorentzUnitInversion * (h₁ * γ₀.1.1 * h₁⁻¹) * lorentzUnitInversion := by
                  rw [mul_inv_rev, lorentzUnitInversion_inv]; group
              _ = lorentzUnitInversion *
                    lorentzSimilarity (Real.exp (translationLength γ₀.1.1))
                      (Real.exp_pos _) A₀ 0 * lorentzUnitInversion := by rw [hconj₀]
              _ = _ := lorentzUnitInversion_conj_similarity_zero _ _ _
        obtain ⟨h', c₀, hc₀, hc₀_ne', hh'ξ, hconj'⟩ := hex_h'
        have hΓ_fix2 : ∀ γ : Γ,
            (h' * γ.1.1 * h'⁻¹) • (sphereZero (E := E)) = sphereZero ∧
            (h' * γ.1.1 * h'⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := fun γ ↦ by
          have hinf : (h' * γ.1.1 * h'⁻¹) • (sphereInfinity (E := E)) = sphereInfinity := by
            rw [mul_smul, mul_smul, ← hh'ξ, inv_smul_smul, hΓ_fix γ, hh'ξ]
          refine ⟨?_, hinf⟩
          obtain ⟨cγ, hcγ, Aγ, bγ, hγ_sim⟩ :=
            exists_lorentzSimilarity_of_smul_sphereInfinity hinf
          by_contra hnotz
          have hbγ_ne : bγ ≠ 0 := fun hb0 ↦ hnotz (by
            rw [hγ_sim, hb0, lorentzSimilarity_smul_sphereZero, stereoToSphere_zero])
          let p : Γ := γ * γ₀ * γ⁻¹ * γ₀⁻¹
          have hp_tl : translationLength (h' * p.1.1 * h'⁻¹) = 0 := by
            have hconj_p : h' * p.1.1 * h'⁻¹ =
                (h' * γ.1.1 * h'⁻¹) * (h' * γ₀.1.1 * h'⁻¹) *
                (h' * γ.1.1 * h'⁻¹)⁻¹ * (h' * γ₀.1.1 * h'⁻¹)⁻¹ := by
              simp only [p, Subgroup.coe_mul, Subgroup.coe_inv]; group
            rw [hconj_p, hγ_sim, hconj', lorentzSimilarity_inv, lorentzSimilarity_inv,
              lorentzSimilarity_mul, lorentzSimilarity_mul, lorentzSimilarity_mul,
              translationLength_lorentzSimilarity]
            have hc1 : cγ * c₀ * cγ⁻¹ * c₀⁻¹ = 1 := by field_simp [hcγ.ne', hc₀.ne']
            rw [hc1, Real.log_one, abs_zero]
          have hp_ne : p ≠ 1 := fun hp1 ↦ by
            have h1 : γ * γ₀ = γ₀ * γ := by
              simpa [p, mul_assoc] using congrArg (· * (γ₀ * γ)) hp1
            have hcomm : (h' * γ.1.1 * h'⁻¹) * (h' * γ₀.1.1 * h'⁻¹) =
                (h' * γ₀.1.1 * h'⁻¹) * (h' * γ.1.1 * h'⁻¹) := by
              calc (h' * γ.1.1 * h'⁻¹) * (h' * γ₀.1.1 * h'⁻¹)
                  = h' * (γ * γ₀).1.1 * h'⁻¹ := by simp [Subgroup.coe_mul, mul_assoc]
                _ = h' * (γ₀ * γ).1.1 * h'⁻¹ := by rw [h1]
                _ = (h' * γ₀.1.1 * h'⁻¹) * (h' * γ.1.1 * h'⁻¹) := by
                    simp [Subgroup.coe_mul, mul_assoc]
            rw [hγ_sim, hconj', lorentzSimilarity_mul, lorentzSimilarity_mul] at hcomm
            have h0 :=
              congrArg (fun g : OrthochronousLorentz V ↦ g • (sphereZero (E := E))) hcomm
            simp only [lorentzSimilarity_smul_sphereZero, map_zero, smul_zero, add_zero,
              zero_add] at h0
            have hn := congrArg norm (stereoToSphere_injective h0)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc₀, LinearIsometryEquiv.norm_map] at hn
            have hmul0 : (c₀ - 1) * ‖bγ‖ = 0 := by linarith
            exact (mul_eq_zero.mp hmul0).elim
              (sub_ne_zero.mpr hc₀_ne') (norm_ne_zero_iff.mpr hbγ_ne)
          let Γ_O : Subgroup (OrthochronousLorentz V) :=
            Γ.map (specialOrthochronousLorentzSubgroup V).subtype
          have _ : DiscreteTopology Γ_O := by
            have hlift : ∀ g : Γ_O, ∃ x : Γ, x.1.1 = g.1 := fun g ↦ by
              rcases g.2 with ⟨x, hx, heq⟩; exact ⟨⟨x, hx⟩, heq⟩
            choose inv hinv using hlift
            have hinv_inj : Function.Injective inv := fun g₁ g₂ h12 ↦
              Subtype.ext (by rw [← hinv g₁, ← hinv g₂, h12])
            have hind : Topology.IsInducing (fun x : Γ ↦ (x.1.1 : OrthochronousLorentz V)) :=
              Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
            have hinv_cont : Continuous inv := hind.continuous_iff.mpr (by
              have heq :
                  ((fun x : Γ ↦ (x.1.1 : OrthochronousLorentz V)) ∘ inv) = Subtype.val :=
                funext hinv
              rw [heq]; exact continuous_subtype_val)
            rw [discreteTopology_iff_isOpen_singleton]
            intro g
            have heq : ({g} : Set Γ_O) = inv ⁻¹' {inv g} := by
              ext y; simp only [mem_singleton_iff, mem_preimage]
              exact ⟨fun hy ↦ by rw [hy], fun hy ↦ hinv_inj hy⟩
            exact heq ▸ (isOpen_discrete {inv g}).preimage hinv_cont
          exact not_exists_common_fixed_sphere_of_isParabolic_isLoxodromic Γ_O
            ⟨p.1, p.2, rfl⟩ ⟨γ₀.1, γ₀.2, rfl⟩
            ⟨hfree p hp_ne, by
              change translationLength p.1.1 = 0
              rw [← translationLength_conj h' p.1.1, hp_tl]⟩
            hγ₀_lox ⟨ξ, hΓ_fix p, hΓ_fix γ₀⟩
        exact false_of_conj_fixes_sphereZero_sphereInfinity hdim Γ hfree hlat ⊤ h' fun γ ↦
          hΓ_fix2 γ.1
      · push Not at hlox
        have hfin_b : {γ : Γ | ‖b γ‖ ≤ 1 ∧ γ ≠ 1}.Finite := by
          refine (finite_conj_hyperboloidDist_le Γ h
            (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E))) (Real.arcosh 2)).subset
            fun γ hγ ↦ ?_
          change Hyperboloid.hyperboloidDist _ _ ≤ Real.arcosh 2
          have hcosh := cosh_hyperboloidDist_lorentzSimilarity_eq (c γ) (hc γ) (A γ) (b γ)
            (upperHalfSpaceBasePoint (E := E))
          rw [← hEq γ, hlox γ, Real.log_one, Real.cosh_zero, coe_upperHalfSpaceBasePoint,
            height_upperHalfSpaceBasePoint] at hcosh
          simp only [WithLp.toLp_fst, map_zero, smul_zero, zero_add, zero_sub, norm_neg,
            one_pow, mul_one] at hcosh
          have hle2 : Real.cosh (Hyperboloid.hyperboloidDist
              (cayleyToHyperboloid (upperHalfSpaceBasePoint (E := E)))
              ((h * γ.1.1 * h⁻¹) • cayleyToHyperboloid upperHalfSpaceBasePoint)) ≤ 2 := by
            rw [hcosh]; have hγ1 : ‖b γ‖ ≤ 1 := hγ.1
            have hsq : ‖b γ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (b γ), hγ1]
            linarith
          have h1 : (1 : ℝ) ≤ 2 := by norm_num
          rw [← Real.cosh_arcosh h1] at hle2
          exact (Real.cosh_strictMonoOn.le_iff_le (Hyperboloid.hyperboloidDist_nonneg _ _)
            (Real.arcosh_nonneg h1)).mp hle2
        obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_lower_bound_of_finite_le
          (fun γ : Γ ↦ ‖b γ‖) hfin_b fun γ hγ ↦ norm_pos_iff.mpr fun hb0 ↦
            hfree γ hγ (h⁻¹ • cayleyToHyperboloid upperHalfSpaceBasePoint) (by
              simpa [mul_smul] using congrArg (h⁻¹ • ·)
                (smul_cayleyBasePoint_of_lorentzSimilarity_eq (hEq γ) (hlox γ) hb0))
        let D : Set (UpperHalfSpace E) :=
          {p | (p : V).fst ∈ Metric.ball (0 : E) (δ / 2) ∧
            UpperHalfSpace.height p ∈ Set.Ioo 0 1}
        have hD_meas : MeasurableSet D := by
          have h1 : Continuous fun p : UpperHalfSpace E ↦ (p : V).fst :=
            (WithLp.fstL 2 ℝ E ℝ).continuous.comp UpperHalfSpace.contMDiff_coe.continuous
          exact (Metric.isOpen_ball.measurableSet.preimage h1.measurable).inter
            (measurableSet_Ioo.preimage continuous_upperHalfSpace_height.measurable)
        have hD_disj : Pairwise fun (γ₁ γ₂ : (⊤ : Subgroup Γ)) ↦
            Disjoint (lorentzToUpperHalfSpaceIsom (h * γ₁.1.1.1 * h⁻¹) '' D)
              (lorentzToUpperHalfSpaceIsom (h * γ₂.1.1.1 * h⁻¹) '' D) := by
          intro γ₁ γ₂ hne; rw [Set.disjoint_left]
          rintro y ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
          have hmove : lorentzToUpperHalfSpaceIsom
              (h * (γ₂.1⁻¹ * γ₁.1).1.1 * h⁻¹) p₁ = p₂ := by
            have hmul : h * (γ₂.1⁻¹ * γ₁.1).1.1 * h⁻¹ =
                (h * γ₂.1.1.1 * h⁻¹)⁻¹ * (h * γ₁.1.1.1 * h⁻¹) := by
              simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
            rw [hmul, lorentzToUpperHalfSpaceIsom_mul_apply_eq, ← heq,
              ← lorentzToUpperHalfSpaceIsom_mul_apply_eq, inv_mul_cancel,
              lorentzToUpperHalfSpaceIsom_apply, one_smul, hyperboloidToUpperHalfSpace_cayley]
          have hfst := congrArg (fun p : UpperHalfSpace E ↦ (p : V).fst) hmove
          rw [hEq (γ₂.1⁻¹ * γ₁.1), lorentzToUpperHalfSpaceIsom_similarity_apply,
            UpperHalfSpace.coe_similarity_apply, hlox (γ₂.1⁻¹ * γ₁.1)] at hfst
          simp only [WithLp.toLp_fst, one_smul] at hfst
          have hbeq : b (γ₂.1⁻¹ * γ₁.1) =
              (p₂ : V).fst - A (γ₂.1⁻¹ * γ₁.1) (p₁ : V).fst := by rw [← hfst]; abel
          have hlt : ‖b (γ₂.1⁻¹ * γ₁.1)‖ < δ := by
            rw [hbeq]
            have h1 : ‖(p₁ : V).fst‖ < δ / 2 := by simpa [Metric.mem_ball] using hp₁.1
            have h2 : ‖(p₂ : V).fst‖ < δ / 2 := by simpa [Metric.mem_ball] using hp₂.1
            calc ‖(p₂ : V).fst - A (γ₂.1⁻¹ * γ₁.1) (p₁ : V).fst‖
                ≤ ‖(p₂ : V).fst‖ + ‖A (γ₂.1⁻¹ * γ₁.1) (p₁ : V).fst‖ :=
                  norm_sub_le _ _
              _ = ‖(p₂ : V).fst‖ + ‖(p₁ : V).fst‖ := by
                  rw [LinearIsometryEquiv.norm_map]
              _ < δ / 2 + δ / 2 := add_lt_add h2 h1
              _ = δ := add_halves δ
          have hne' : γ₂.1⁻¹ * γ₁.1 ≠ 1 := fun h1 ↦
            hne (Subtype.ext (inv_mul_eq_one.mp h1).symm)
          linarith [hδ_le (γ₂.1⁻¹ * γ₁.1) hne']
        have hD_top : upperHalfSpaceVolume D = ⊤ := by
          rw [upperHalfSpaceVolume_prod_eq Metric.isOpen_ball.measurableSet measurableSet_Ioo
            (fun _ ht ↦ ht.1)]
          have hball_pos : 0 < (volume : Measure E) (Metric.ball 0 (δ / 2)) :=
            Metric.measure_ball_pos volume 0 (half_pos hδ_pos)
          let I : ℕ → Set ℝ :=
            fun k ↦ Set.Ioc ((2 : ℝ)⁻¹ ^ (k + 2)) ((2 : ℝ)⁻¹ ^ (k + 1))
          have hI_sub : ∀ k, I k ⊆ Set.Ioo (0 : ℝ) 1 := fun k t ht ↦
            ⟨lt_trans (by positivity) ht.1, lt_of_le_of_lt ht.2
              (pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero k))⟩
          have hI_disj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂) := by
            intro k₁ k₂ hne
            wlog hlt : k₁ < k₂ generalizing k₁ k₂
            · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
            rw [Set.disjoint_left]; intro t ht₁ ht₂
            have hpow : ((2 : ℝ)⁻¹) ^ (k₂ + 1) ≤ ((2 : ℝ)⁻¹) ^ (k₁ + 2) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            linarith [ht₁.1, ht₂.2]
          have hge1 : ∀ k : ℕ, (1 : ℝ≥0∞) ≤
              ∫⁻ t in I k,
                ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := fun k ↦ by
            have hconst : ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) * volume (I k) ≤
                ∫⁻ t in I k,
                  ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume := by
              rw [← setLIntegral_const]
              refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
              have ht_pos : 0 < t := lt_trans (by positivity) ht.1
              have hinv : (2 : ℝ) ^ (k + 1) ≤ t⁻¹ := by
                have h1 : t ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := by simpa [inv_pow] using ht.2
                have h2p : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
                exact (le_inv_comm₀ ht_pos h2p).mp h1
              have h2_le : (2 : ℝ) ^ (k + 2) ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by
                rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
              have hpow_le : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^
                  (Module.finrank ℝ E + 1) :=
                pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
              exact le_trans (le_trans h2_le hpow_le) (pow_le_pow_left₀ (by positivity) hinv _)
            refine le_trans ?_ hconst
            rw [Real.volume_Ioc]
            have hdiff : (2 : ℝ)⁻¹ ^ (k + 1) - (2 : ℝ)⁻¹ ^ (k + 2) =
                (2 : ℝ)⁻¹ ^ (k + 2) := by rw [pow_succ]; ring
            rw [hdiff, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]; norm_num
          have hint_top : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume = ⊤ := by
            refine eq_top_iff.mpr ?_
            calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (1 : ℝ≥0∞) :=
                  (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
              _ ≤ ∑' k : ℕ, ∫⁻ t in I k,
                    ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume :=
                  tsum_le_tsum hge1
              _ = ∫⁻ t in ⋃ k : ℕ, I k,
                    ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume :=
                  (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hI_disj _).symm
              _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
                    ENNReal.ofReal (t⁻¹ ^ (Module.finrank ℝ E + 1)) ∂volume :=
                  lintegral_mono_set (iUnion_subset hI_sub)
          rw [hint_top, ENNReal.mul_top hball_pos.ne']
        exact (upperHalfSpaceVolume_lt_top_of_conj_pairwiseDisjoint
          hdim Γ hlat ⊤ h hD_meas hD_disj).ne hD_top

end NonElementarity

end TauCeti
