module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FurstenbergNonElem
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicErgodicity

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Furstenberg Boundary Maps and Trivial Centralizer for Hyperbolic Lattices

For discrete, freely acting lattices `Γ₁, Γ₂ ≤ SO⁺(n, 1)` (`n ≥ 2`) and an isomorphism
`φ : Γ₁ ≃* Γ₂`, this file completes the Furstenberg boundary rigidity pipeline:

1. **Exclusion of equivariant maps to `ℍⁿ`** (`not_exists_equivariant_map_to_hyperboloid`):
   using a countable open cover of `ℍⁿ` with pairwise disjoint `Γ₂`-translates, any
   measurable `φ`-equivariant map from a `Γ₁`-ergodic atomless probability space into `ℍⁿ`
   produces two disjoint `Γ₁`-invariant measurable sets of positive measure.
2. **Exclusion of a.e. two-atom Furstenberg maps** (`TauCeti.not_ae_two_half_atoms_of_equivariant`):
   for `μ : Sⁿ⁻¹ → ProbabilityMeasure Sⁿ⁻¹` measurable and `φ`-equivariant, the averaged map
   `μ₂ (θ₁, θ₂) = (1/2) (μ θ₁ + μ θ₂)` on `Sⁿ⁻¹ × Sⁿ⁻¹` either avoids heavy atoms a.e.
   (contradicting `not_exists_equivariant_map_to_hyperboloid` via the barycenter) or shares
   atoms a.e. (contradicting `not_exists_finite_invariant_sphere_set` via Neumann's coset lemma).
3. **Existence of an atomless equivariant boundary map**
   (`TauCeti.exists_equivariant_boundary_map`):
   combining `exists_equivariant_furstenbergMap`, ergodicity on `Sⁿ⁻¹` and `Sⁿ⁻¹ × Sⁿ⁻¹`,
   the barycenter map, `not_ae_two_half_atoms_of_equivariant`, and measurable extraction of
   unique atoms of mass `≥ 1 / 2`.
4. **Trivial centralizer** (`TauCeti.trivial_centralizer_of_lattice`):
   any `h ∈ O⁺(n, 1)` commuting with a freely acting lattice `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`) is `1`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace TauCeti

section FurstenbergBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (E × ℝ)
local notation "G" => SpecialOrthochronousLorentz V
local notation "S" => Metric.sphere (0 : V) 1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem nontrivial_V : Nontrivial V :=
  ⟨WithLp.toLp 2 (0, 0), WithLp.toLp 2 (0, 1), fun h ↦
    zero_ne_one (congrArg (fun v : V ↦ v.snd) h)⟩

/-- Any measurable set `A` of positive measure in a second-countable `T2` space with an atomless
Borel measure splits into two disjoint measurable subsets of positive measure. -/
private theorem exists_disjoint_pos_subsets
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) (hnull : ∀ x : X, ν {x} = 0)
    {A : Set X} (hA : MeasurableSet A) (hpos : 0 < ν A) :
    ∃ A₁ A₂ : Set X, MeasurableSet A₁ ∧ MeasurableSet A₂ ∧
      A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧ 0 < ν A₁ ∧ 0 < ν A₂ := by
  by_contra hnot
  have h01 : ∀ U : Set X, IsOpen U → ν (A ∩ U) = 0 ∨ ν (A \ U) = 0 := fun U hU ↦ by
    by_contra hboth; push Not at hboth
    exact hnot ⟨A ∩ U, A \ U, hA.inter hU.measurableSet, hA.diff hU.measurableSet,
      inter_subset_left, sdiff_subset, disjoint_sdiff_self_right.mono_left inter_subset_right,
      pos_iff_ne_zero.mpr hboth.1, pos_iff_ne_zero.mpr hboth.2⟩
  let 𝓤 : Set (Set X) := {U | IsOpen U ∧ ν (A ∩ U) = 0}
  obtain ⟨t, ht_cnt, ht_sub, ht_cov⟩ :=
    TopologicalSpace.isOpen_sUnion_countable 𝓤 fun _ hU ↦ hU.1
  have hnull_cov : ν (A ∩ ⋃₀ 𝓤) = 0 := by
    have heq : A ∩ ⋃₀ t = ⋃ U ∈ t, A ∩ U := by ext x; simp
    rw [← ht_cov, heq]
    exact (measure_biUnion_null_iff ht_cnt).mpr fun U hU ↦ (ht_sub hU).2
  have hne_compl : (A \ ⋃₀ 𝓤).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    have hle : ν A ≤ ν (A ∩ ⋃₀ 𝓤) := measure_mono fun x hx ↦ ⟨hx, hempty hx⟩
    rw [hnull_cov] at hle
    exact not_lt_of_ge hle hpos
  obtain ⟨x₀, hx₀A, hx₀_not⟩ := hne_compl
  have hsub_x₀ : A \ ⋃₀ 𝓤 ⊆ {x₀} := by
    intro y ⟨hyA, hy_not⟩
    by_contra hne
    obtain ⟨U, W, hU, hW, hxU, hyW, hUW⟩ := t2_separation (Ne.symm hne)
    have hU_not : U ∉ 𝓤 := fun hU' ↦ hx₀_not (mem_sUnion.mpr ⟨U, hU', hxU⟩)
    have hW_not : W ∉ 𝓤 := fun hW' ↦ hy_not (mem_sUnion.mpr ⟨W, hW', hyW⟩)
    have hU_pos : ν (A ∩ U) ≠ 0 := fun h0 ↦ hU_not ⟨hU, h0⟩
    have hW_pos : ν (A ∩ W) ≠ 0 := fun h0 ↦ hW_not ⟨hW, h0⟩
    have hAU_compl : ν (A \ U) = 0 := (h01 U hU).resolve_left hU_pos
    have hle : ν (A ∩ W) ≤ ν (A \ U) :=
      measure_mono fun z ⟨hzA, hzW⟩ ↦ ⟨hzA, fun hzU ↦ Set.disjoint_left.mp hUW hzU hzW⟩
    rw [hAU_compl] at hle
    exact hW_pos (le_antisymm hle bot_le)
  have hA_zero : ν A = 0 := by
    have hsub : A ⊆ (A ∩ ⋃₀ 𝓤) ∪ {x₀} := fun z hz ↦ by
      by_cases hmem : z ∈ ⋃₀ 𝓤
      · exact Or.inl ⟨hz, hmem⟩
      · exact Or.inr (hsub_x₀ ⟨hz, hmem⟩)
    have hle : ν A ≤ ν (A ∩ ⋃₀ 𝓤) + ν {x₀} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    rw [hnull_cov, hnull x₀, add_zero] at hle
    exact le_antisymm hle bot_le
  exact hpos.ne' hA_zero

/-- No `Γ₁`-ergodic atomless probability space admits a measurable `φ`-equivariant map into `ℍⁿ`
for a freely acting discrete lattice `Γ₂`. -/
private theorem not_exists_equivariant_map_to_hyperboloid
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace G]
    (Γ₁ Γ₂ : Subgroup G)
    (hfree₂ : ∀ η : Γ₂, η ≠ 1 → ∀ x : hyperboloid V, η.1.1 • x ≠ x)
    (hlat₁ : Γ₁.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (hlat₂ : Γ₂.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (φ : Γ₁ ≃* Γ₂)
    (act : Γ₁ → X → X)
    (hact_one : ∀ x, act 1 x = x)
    (hact_mul : ∀ γ₁ γ₂ x, act (γ₁ * γ₂) x = act γ₁ (act γ₂ x))
    (hact_meas : ∀ γ, Measurable (act γ))
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hν_null : ∀ x : X, ν {x} = 0)
    (hν_erg : ∀ {W : Set X}, MeasurableSet W →
      (∀ γ : Γ₁, act γ ⁻¹' W =ᵐ[ν] W) → ν W = 0 ∨ ν Wᶜ = 0) :
    ¬ ∃ B : X → hyperboloid V, Measurable B ∧
      ∀ γ : Γ₁, ∀ᵐ x ∂ν, B (act γ x) = (φ γ).1.1 • B x := by
  have hcnt₁ : Countable Γ₁ := by
    have h := hlat₁; rw [Subgroup.isMeasureLattice_iff] at h; exact h.2.1
  have hdisc₂ : DiscreteTopology Γ₂ := by
    have h := hlat₂; rw [Subgroup.isMeasureLattice_iff] at h; exact h.1
  let _ := hdisc₂
  rintro ⟨B, hB_meas, hB_equiv⟩
  obtain ⟨U, hU_open, hU_cov, hU_disj⟩ := exists_disjoint_open_cover_hyperboloid Γ₂ hfree₂
  have hex_k : ∃ k : ℕ, 0 < ν (B ⁻¹' U k) := by
    by_contra hall; push Not at hall
    have h0 : ν (⋃ k : ℕ, B ⁻¹' U k) = 0 :=
      measure_iUnion_null fun k ↦ le_antisymm (hall k) bot_le
    rw [← preimage_iUnion, hU_cov, preimage_univ, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨k, hk_pos⟩ := hex_k
  have hcont_smul : ∀ g : OrthochronousLorentz V,
      Continuous (fun x : hyperboloid V ↦ g • x) := fun g ↦
    OrthochronousLorentz.continuous_smul_hyperboloid.comp (continuous_const.prodMk continuous_id)
  let N : Set X := ⋃ γ : Γ₁, {x : X | B (act γ x) ≠ (φ γ).1.1 • B x}
  have hN_meas : MeasurableSet N := MeasurableSet.iUnion fun γ ↦
    isClosed_diagonal.isOpen_compl.measurableSet.preimage
      ((hB_meas.comp (hact_meas γ)).prodMk ((hcont_smul (φ γ).1.1).measurable.comp hB_meas))
  have hN_null : ν N = 0 := measure_iUnion_null fun γ ↦ ae_iff.mp (hB_equiv γ)
  let A : Set X := (B ⁻¹' U k) \ N
  have hA_meas : MeasurableSet A := ((hU_open k).measurableSet.preimage hB_meas).diff hN_meas
  have hA_pos : 0 < ν A := by
    have heq : ν A = ν (B ⁻¹' U k) := measure_sdiff_null hN_null
    rwa [heq]
  obtain ⟨A₁, A₂, hA₁_meas, -, hA₁_sub, hA₂_sub, hA_disj, hA₁_pos, hA₂_pos⟩ :=
    exists_disjoint_pos_subsets ν hν_null hA_meas hA_pos
  have himg : ∀ (γ : Γ₁) (S₀ : Set X), act γ '' S₀ = act γ⁻¹ ⁻¹' S₀ := fun γ S₀ ↦ by
    ext x; simp only [mem_image, mem_preimage]
    refine ⟨by rintro ⟨y, hy, rfl⟩; rwa [← hact_mul, inv_mul_cancel, hact_one], fun hx ↦
      ⟨act γ⁻¹ x, hx, by rw [← hact_mul, mul_inv_cancel, hact_one]⟩⟩
  let W₁ : Set X := ⋃ γ : Γ₁, act γ '' A₁
  let W₂ : Set X := ⋃ γ : Γ₁, act γ '' A₂
  have hW₁_meas : MeasurableSet W₁ := MeasurableSet.iUnion fun γ ↦
    himg γ A₁ ▸ hA₁_meas.preimage (hact_meas γ⁻¹)
  have hW₁_inv : ∀ γ₀ : Γ₁, act γ₀ ⁻¹' W₁ = W₁ := fun γ₀ ↦ by
    ext x; simp only [W₁, mem_preimage, mem_iUnion, himg]
    refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ₀⁻¹ * γ, by rwa [mul_inv_rev, inv_inv, hact_mul]⟩,
      fun ⟨γ', hγ'⟩ ↦ ⟨γ₀ * γ', by
        rwa [mul_inv_rev, ← hact_mul, mul_assoc, inv_mul_cancel, mul_one]⟩⟩
  have hW_disj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨γ₁, a₁, ha₁, rfl⟩ := mem_iUnion.mp hx₁
    obtain ⟨γ₂, a₂, ha₂, heq⟩ := mem_iUnion.mp hx₂
    have ha₁_notN : a₁ ∉ N := (hA₁_sub ha₁).2
    have ha₂_notN : a₂ ∉ N := (hA₂_sub ha₂).2
    have hB1 : B (act γ₁ a₁) = (φ γ₁).1.1 • B a₁ := by
      by_contra hne; exact ha₁_notN (mem_iUnion.mpr ⟨γ₁, hne⟩)
    have hB2 : B (act γ₂ a₂) = (φ γ₂).1.1 • B a₂ := by
      by_contra hne; exact ha₂_notN (mem_iUnion.mpr ⟨γ₂, hne⟩)
    have hγ_eq : γ₁ = γ₂ := by
      by_contra hne
      have hφ_ne : φ γ₁ ≠ φ γ₂ := fun h ↦ hne (φ.injective h)
      exact Set.disjoint_left.mp (hU_disj k hφ_ne)
        ⟨B a₁, (hA₁_sub ha₁).1, hB1.symm⟩
        ⟨B a₂, (hA₂_sub ha₂).1, (heq ▸ hB2).symm⟩
    subst hγ_eq
    have ha_eq : a₁ = a₂ := by
      have := congrArg (act γ₁⁻¹) heq
      simpa only [← hact_mul, inv_mul_cancel, hact_one] using this.symm
    exact Set.disjoint_left.mp hA_disj ha₁ (ha_eq ▸ ha₂)
  have hW₁_pos : 0 < ν W₁ := lt_of_lt_of_le hA₁_pos (measure_mono fun a ha ↦
    mem_iUnion.mpr ⟨1, a, ha, hact_one a⟩)
  have hW₁c_pos : 0 < ν W₁ᶜ := lt_of_lt_of_le hA₂_pos (measure_mono fun a ha ↦
    Set.disjoint_right.mp hW_disj (mem_iUnion.mpr ⟨1, a, ha, hact_one a⟩))
  rcases hν_erg hW₁_meas (fun γ ↦ by rw [hW₁_inv γ]) with h0 | h0
  · exact hW₁_pos.ne' h0
  · exact hW₁c_pos.ne' h0

/-- **Two-atom exclusion theorem**: for discrete, freely acting lattices `Γ₁, Γ₂ ≤ SO⁺(n, 1)`
(`n ≥ 2`) and `φ : Γ₁ ≃* Γ₂`, no measurable `φ`-equivariant map `μ : Sⁿ⁻¹ → ProbabilityMeasure Sⁿ⁻¹`
can have two distinct `1/2`-atoms almost everywhere. -/
theorem not_ae_two_half_atoms_of_equivariant
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ₁ Γ₂ : Subgroup G)
    (hfree₂ : ∀ γ : Γ₂, γ ≠ 1 → ∀ x : hyperboloid V, γ.1.1 • x ≠ x)
    (hlat₁ : Γ₁.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (hlat₂ : Γ₂.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (φ : Γ₁ ≃* Γ₂)
    (μ : S → ProbabilityMeasure S) (hμ_meas : Measurable μ)
    (hμ_equiv : ∀ γ : Γ₁, ∀ᵐ θ ∂sphereProbMeasure V,
      μ (γ.1.1 • θ) = (μ θ).map ((φ γ).1.1 • ·)) :
    ¬ (∀ᵐ θ ∂sphereProbMeasure V, hasTwoHalfAtoms (μ θ)) := by
  classical
  have _ : Nontrivial V := nontrivial_V
  have _ : Nonempty S := ⟨sphereInfinity (E := E)⟩
  have hcnt₁ : Countable Γ₁ := by
    have h := hlat₁; rw [Subgroup.isMeasureLattice_iff] at h; exact h.2.1
  intro htwo
  let νS : Measure S := sphereProbMeasure V
  have hsm_eq : sphereMeasure E = νS := sphereMeasure_eq_sphereProbMeasure hdim
  let μ₂ : S × S → ProbabilityMeasure S := fun p ↦ avgTwoProb (μ p.1) (μ p.2)
  have hμ₂_meas : Measurable μ₂ :=
    measurable_avgTwoProb.comp ((hμ_meas.comp measurable_fst).prodMk (hμ_meas.comp measurable_snd))
  have hμ₂_equiv : ∀ γ : Γ₁, ∀ᵐ p ∂(νS.prod νS),
      μ₂ (γ.1.1 • p.1, γ.1.1 • p.2) = (μ₂ p).map ((φ γ).1.1 • ·) := fun γ ↦ by
    have h1 : ∀ᵐ p ∂(νS.prod νS), μ (γ.1.1 • p.1) = (μ p.1).map ((φ γ).1.1 • ·) :=
      Measure.quasiMeasurePreserving_fst.ae (hμ_equiv γ)
    have h2 : ∀ᵐ p ∂(νS.prod νS), μ (γ.1.1 • p.2) = (μ p.2).map ((φ γ).1.1 • ·) :=
      Measure.quasiMeasurePreserving_snd.ae (hμ_equiv γ)
    filter_upwards [h1, h2] with p hp₁ hp₂
    change avgTwoProb (μ (γ.1.1 • p.1)) (μ (γ.1.1 • p.2)) = _
    rw [hp₁, hp₂, avgTwoProb_map_smul]
  let E_share : Set (S × S) := {p | (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight (μ₂ p)}
  have hE_meas : MeasurableSet E_share :=
    measurableSet_le measurable_const (measurable_maxAtomWeight.comp hμ₂_meas)
  have hE_inv : ∀ γ : Γ₁, (fun p : S × S ↦ (γ.1.1 • p.1, γ.1.1 • p.2)) ⁻¹' E_share
      =ᵐ[(sphereMeasure E).prod (sphereMeasure E)] E_share := fun γ ↦ by
    rw [hsm_eq]
    filter_upwards [hμ₂_equiv γ] with p hp
    simp only [E_share, mem_preimage, mem_ofPred_eq, hp, maxAtomWeight_map_smul]
  rcases ergodic_sphere_prod hdim Γ₁ hlat₁ hE_meas hE_inv with hnull | hconull
  · rw [hsm_eq] at hnull
    have hae_no : ∀ᵐ p ∂(νS.prod νS), HasNoHeavyAtom (μ₂ p).toMeasure := by
      have hnot : ∀ᵐ p ∂(νS.prod νS), p ∉ E_share :=
        ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hnull)
      filter_upwards [hnot] with p hp
      exact (maxAtomWeight_lt_half_iff (μ₂ p)).mp (lt_of_not_ge hp)
    let B : S × S → hyperboloid V := fun p ↦
      if HasNoHeavyAtom (μ₂ p).toMeasure then barycenter (μ₂ p).toMeasure
      else hyperboloidBasePoint V
    have hB_meas : Measurable B := measurable_barycenter_of_hasNoHeavyAtom.comp hμ₂_meas
    have hB_equiv : ∀ γ : Γ₁, ∀ᵐ p ∂(νS.prod νS),
        B (γ.1.1 • p.1, γ.1.1 • p.2) = (φ γ).1.1 • B p := fun γ ↦ by
      filter_upwards [hae_no, hμ₂_equiv γ] with p hp hpeq
      have hpg : HasNoHeavyAtom (μ₂ (γ.1.1 • p.1, γ.1.1 • p.2)).toMeasure := by
        rw [hpeq, ← maxAtomWeight_lt_half_iff, maxAtomWeight_map_smul, maxAtomWeight_lt_half_iff]
        exact hp
      change (if HasNoHeavyAtom (μ₂ (γ.1.1 • p.1, γ.1.1 • p.2)).toMeasure
          then barycenter (μ₂ (γ.1.1 • p.1, γ.1.1 • p.2)).toMeasure
          else hyperboloidBasePoint V) =
        (φ γ).1.1 • (if HasNoHeavyAtom (μ₂ p).toMeasure then barycenter (μ₂ p).toMeasure
          else hyperboloidBasePoint V)
      simp only [hpg, hp, ↓reduceIte]
      rw [hpeq]
      exact barycenter_map_smul hp (φ γ).1.1
    refine not_exists_equivariant_map_to_hyperboloid Γ₁ Γ₂ hfree₂ hlat₁ hlat₂ φ
      (fun γ p ↦ (γ.1.1 • p.1, γ.1.1 • p.2))
      (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_smul])
      (fun γ ↦ ((continuous_smul_sphere_const γ.1.1).comp continuous_fst).prodMk
        ((continuous_smul_sphere_const γ.1.1).comp continuous_snd) |>.measurable)
      (νS.prod νS) (fun p ↦ by
        have hsing : ({p} : Set (S × S)) = {p.1} ×ˢ {p.2} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
        rw [hsing, Measure.prod_prod, ← hsm_eq, sphereMeasure_singleton hdim, zero_mul])
      (fun hW hWinv ↦ by
        rw [← hsm_eq] at hWinv ⊢
        exact ergodic_sphere_prod hdim Γ₁ hlat₁ hW hWinv)
      ⟨B, hB_meas, hB_equiv⟩
  · rw [hsm_eq] at hconull
    have hae_share : ∀ᵐ p ∂(νS.prod νS), p ∈ E_share := mem_ae_iff.mpr hconull
    have hae_fub : ∀ᵐ θ₁ ∂νS, ∀ᵐ θ₂ ∂νS, (θ₁, θ₂) ∈ E_share :=
      (Measure.ae_prod_mem_iff_ae_ae_mem hE_meas).mp hae_share
    obtain ⟨θ₁, ⟨ξ₁, ξ₂, hξ_ne, hξ₁, hξ₂⟩, hθ₁_ae⟩ := (htwo.and hae_fub).exists
    let Good : Set S := {θ₂ | (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight (μ₂ (θ₁, θ₂))}
    have hGood_meas : MeasurableSet Good :=
      measurableSet_le measurable_const
        (measurable_maxAtomWeight.comp (hμ₂_meas.comp (measurable_const.prodMk measurable_id)))
    have hGood_conull : νS Goodᶜ = 0 := mem_ae_iff.mp (hθ₁_ae.mono fun _ h ↦ h)
    have hGood_shift : ∀ γ : Γ₁, ∀ᵐ θ ∂νS, γ.1.1 • θ ∈ Good := fun γ ↦ by
      rw [ae_iff]
      change νS ((γ.1.1 • ·) ⁻¹' Goodᶜ) = 0
      rw [← hsm_eq, sphereMeasure_preimage_smul_eq_zero_iff hdim γ.1.1 hGood_meas.compl, hsm_eq]
      exact hGood_conull
    have hall : ∀ᵐ θ ∂νS, hasTwoHalfAtoms (μ θ) ∧
        ∀ γ : Γ₁, γ.1.1 • θ ∈ Good ∧ μ (γ.1.1 • θ) = (μ θ).map ((φ γ).1.1 • ·) :=
      htwo.and (ae_all_iff.mpr fun γ ↦ (hGood_shift γ).and (hμ_equiv γ))
    obtain ⟨θ₀, ⟨a₀, b₀, hab_ne, ha₀, hb₀⟩, hθ₀_all⟩ := hall.exists
    have hhit : ∀ η : Γ₂,
        η.1.1 • a₀ = ξ₁ ∨ η.1.1 • a₀ = ξ₂ ∨ η.1.1 • b₀ = ξ₁ ∨ η.1.1 • b₀ = ξ₂ := fun η ↦ by
      let γ : Γ₁ := φ.symm η
      have ⟨hmem, heq⟩ := hθ₀_all γ
      rw [φ.apply_symm_apply η] at heq
      have hmax : (1 / 2 : ℝ≥0∞) ≤
          maxAtomWeight (avgTwoProb (μ θ₁) ((μ θ₀).map (η.1.1 • ·))) := by
        simpa only [Good, mem_ofPred_eq, μ₂, heq] using hmem
      obtain ⟨z, hz⟩ := exists_singleton_eq_maxAtomWeight
        (avgTwoProb (μ θ₁) ((μ θ₀).map (η.1.1 • ·)))
      rw [← hz] at hmax
      have hz_avg : (1 / 2 : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) * (μ θ₁ : Measure S) {z} +
          (1 / 2 : ℝ≥0∞) * ((μ θ₀).map (η.1.1 • ·) : Measure S) {z} := by
        simpa [avgTwoProb_coe_apply] using hmax
      have hz_le1 : (μ θ₁ : Measure S) {z} ≤ 1 / 2 := by
        by_cases h1 : z = ξ₁
        · rw [h1, hξ₁]
        · by_cases h2 : z = ξ₂
          · rw [h2, hξ₂]
          · rw [eq_zero_of_hasTwoHalfAtoms_of_ne hξ_ne hξ₁ hξ₂ h1 h2]; exact bot_le
      have hmap_sing : ∀ c : S,
          ((μ θ₀).map (η.1.1 • ·) : Measure S) {η.1.1 • c} = (μ θ₀ : Measure S) {c} := fun c ↦ by
        change (Measure.map (η.1.1 • ·) (μ θ₀ : Measure S)) {η.1.1 • c} = _
        rw [Measure.map_apply (continuous_smul_sphere_const η.1.1).measurable
          (measurableSet_singleton _)]
        congr 1; ext x; simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ MulAction.injective η.1.1 h, fun h ↦ by rw [h]⟩
      have hη_a : ((μ θ₀).map (η.1.1 • ·) : Measure S) {η.1.1 • a₀} = 1 / 2 :=
        (hmap_sing a₀).trans ha₀
      have hη_b : ((μ θ₀).map (η.1.1 • ·) : Measure S) {η.1.1 • b₀} = 1 / 2 :=
        (hmap_sing b₀).trans hb₀
      have hη_ne : η.1.1 • a₀ ≠ η.1.1 • b₀ := fun h ↦ hab_ne (MulAction.injective η.1.1 h)
      have hz_le2 : ((μ θ₀).map (η.1.1 • ·) : Measure S) {z} ≤ 1 / 2 := by
        by_cases h1 : z = η.1.1 • a₀
        · rw [h1, hη_a]
        · by_cases h2 : z = η.1.1 • b₀
          · rw [h2, hη_b]
          · rw [eq_zero_of_hasTwoHalfAtoms_of_ne hη_ne hη_a hη_b h1 h2]; exact bot_le
      have hlt_quarter : (1 / 2 : ℝ≥0∞) * (1 / 2) < 1 / 2 :=
        calc (1 / 2 : ℝ≥0∞) * (1 / 2) < 1 * (1 / 2 : ℝ≥0∞) :=
              ENNReal.mul_lt_mul_left (by simp) (by simp)
                (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)
          _ = 1 / 2 := one_mul _
      have hz_in1 : z = ξ₁ ∨ z = ξ₂ := by
        by_contra hnot; push Not at hnot
        rw [eq_zero_of_hasTwoHalfAtoms_of_ne hξ_ne hξ₁ hξ₂ hnot.1 hnot.2,
          mul_zero, zero_add] at hz_avg
        have hle4 : (1 / 2 : ℝ≥0∞) * ((μ θ₀).map (η.1.1 • ·) : Measure S) {z} ≤
            (1 / 2 : ℝ≥0∞) * (1 / 2) := by gcongr
        exact not_lt_of_ge (le_trans hz_avg hle4) hlt_quarter
      have hz_in2 : z = η.1.1 • a₀ ∨ z = η.1.1 • b₀ := by
        by_contra hnot; push Not at hnot
        rw [eq_zero_of_hasTwoHalfAtoms_of_ne hη_ne hη_a hη_b hnot.1 hnot.2,
          mul_zero, add_zero] at hz_avg
        have hle4 : (1 / 2 : ℝ≥0∞) * (μ θ₁ : Measure S) {z} ≤ (1 / 2 : ℝ≥0∞) * (1 / 2) := by
          gcongr
        exact not_lt_of_ge (le_trans hz_avg hle4) hlt_quarter
      rcases hz_in1 with rfl | rfl <;> rcases hz_in2 with heq | heq
      · exact Or.inl heq.symm
      · exact Or.inr (Or.inr (Or.inl heq.symm))
      · exact Or.inr (Or.inl heq.symm)
      · exact Or.inr (Or.inr (Or.inr heq.symm))
    let stab : S → Subgroup Γ₂ := fun c ↦
      { carrier := {η : Γ₂ | η.1.1 • c = c}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          change x.1.1 • c = c at hx; change y.1.1 • c = c at hy
          change (x * y).1.1 • c = c
          rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, hy, hx]
        inv_mem' := fun {x} hx ↦ by
          change x.1.1 • c = c at hx; change x.1.1⁻¹ • c = c
          calc x.1.1⁻¹ • c = x.1.1⁻¹ • (x.1.1 • c) := by rw [hx]
            _ = c := inv_smul_smul _ _ }
    let pairs : Fin 4 → S × S := ![⟨a₀, ξ₁⟩, ⟨a₀, ξ₂⟩, ⟨b₀, ξ₁⟩, ⟨b₀, ξ₂⟩]
    let active : Finset (Fin 4) :=
      Finset.univ.filter fun i ↦ ∃ η : Γ₂, η.1.1 • (pairs i).1 = (pairs i).2
    let rep : ∀ i : active, Γ₂ := fun i ↦ (Finset.mem_filter.mp i.2).2.choose
    have hrep : ∀ i : active, (rep i).1.1 • (pairs i.1).1 = (pairs i.1).2 :=
      fun i ↦ (Finset.mem_filter.mp i.2).2.choose_spec
    let eAct := (Fintype.equivFin active).symm
    have hcov : (⋃ j : Fin (Fintype.card active),
        (rep (eAct j) • ·) '' (stab (pairs (eAct j).1).1 : Set Γ₂)) = Set.univ := by
      refine Set.eq_univ_of_forall fun η ↦ ?_
      have hex_i : ∃ i : Fin 4, η.1.1 • (pairs i).1 = (pairs i).2 := by
        rcases hhit η with h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      obtain ⟨i, hi⟩ := hex_i
      have hi_act : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨η, hi⟩⟩
      let j : Fin (Fintype.card active) := Fintype.equivFin active ⟨i, hi_act⟩
      have he : eAct j = ⟨i, hi_act⟩ := (Fintype.equivFin active).symm_apply_apply _
      refine mem_iUnion.mpr ⟨j, (rep ⟨i, hi_act⟩)⁻¹ * η, ?_, ?_⟩
      · rw [he]
        change ((rep ⟨i, hi_act⟩)⁻¹ * η).1.1 • (pairs i).1 = (pairs i).1
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, mul_smul, hi,
          ← hrep ⟨i, hi_act⟩, inv_smul_smul]
      · rw [he]; change rep ⟨i, hi_act⟩ * ((rep ⟨i, hi_act⟩)⁻¹ * η) = η; group
    obtain ⟨j, hj_fin⟩ := exists_finiteIndex_of_biUnion_leftCosets
      (fun j ↦ rep (eAct j)) (fun j ↦ stab (pairs (eAct j).1).1) hcov
    let c₀ : S := (pairs (eAct j).1).1
    have _ : (stab c₀).FiniteIndex := hj_fin
    have _ : Finite (Γ₂ ⧸ stab c₀) := Subgroup.finite_quotient_of_finiteIndex
    let orb : Set S := Set.range (fun η : Γ₂ ↦ η.1.1 • c₀)
    have horb_fin : orb.Finite := by
      let qmap : (Γ₂ ⧸ stab c₀) → S :=
        Quotient.lift (fun η : Γ₂ ↦ η.1.1 • c₀) fun η₁ η₂ hrel ↦ by
          have hmem : η₁⁻¹ * η₂ ∈ stab c₀ := QuotientGroup.leftRel_apply.mp hrel
          change (η₁⁻¹ * η₂).1.1 • c₀ = c₀ at hmem
          simpa [mul_smul] using (congrArg (η₁.1.1 • ·) hmem).symm
      have heq : orb = Set.range qmap := by
        ext x; simp only [orb, mem_range]
        exact ⟨fun ⟨η, hη⟩ ↦ ⟨QuotientGroup.mk η, hη⟩, fun ⟨q, hq⟩ ↦ by
          obtain ⟨η, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨η, hq⟩⟩
      exact heq ▸ Set.finite_range qmap
    have horb_inv : ∀ η : Γ₂, (η.1.1 • ·) '' orb = orb := fun η ↦ by
      ext x; simp only [orb, mem_image, mem_range]
      exact ⟨by rintro ⟨_, ⟨η', rfl⟩, rfl⟩; exact ⟨η * η', by simp [mul_smul]⟩,
        by rintro ⟨η', rfl⟩; exact ⟨(η⁻¹ * η').1.1 • c₀, ⟨η⁻¹ * η', rfl⟩, by simp [mul_smul]⟩⟩
    exact not_exists_finite_invariant_sphere_set hdim Γ₂ hfree₂ hlat₂
      ⟨orb, horb_fin, ⟨c₀, 1, by simp⟩, horb_inv⟩

private theorem existsUnique_heavyAtom [MeasurableSpace V] [BorelSpace V]
    {σ : ProbabilityMeasure S}
    (hge : (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight σ) (hno2 : ¬ hasTwoHalfAtoms σ) :
    ∃! ξ : S, (1 / 2 : ℝ≥0∞) ≤ (σ : Measure S) {ξ} := by
  have _ : Nonempty S := ⟨sphereInfinity (E := E)⟩
  obtain ⟨ξ, hξ⟩ := exists_singleton_eq_maxAtomWeight σ
  refine ⟨ξ, show (1 / 2 : ℝ≥0∞) ≤ (σ : Measure S) {ξ} by rwa [hξ], fun η hη ↦ ?_⟩
  by_contra hne
  have hsum : (σ : Measure S) {η} + (σ : Measure S) {ξ} ≤ 1 := by
    rw [← measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton ξ)]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hξ_ge : (1 / 2 : ℝ≥0∞) ≤ (σ : Measure S) {ξ} := by rwa [hξ]
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  refine hno2 ⟨η, ξ, hne, le_antisymm ?_ hη, le_antisymm ?_ hξ_ge⟩
  · by_contra hgt; push Not at hgt
    exact not_lt_of_ge hsum (hhalf ▸ ENNReal.add_lt_add_of_lt_of_le (by simp) hgt hξ_ge)
  · by_contra hgt; push Not at hgt
    exact not_lt_of_ge hsum (hhalf ▸ ENNReal.add_lt_add_of_le_of_lt (by simp) hη hgt)

private noncomputable def heavyAtom [MeasurableSpace V] [BorelSpace V]
    (σ : ProbabilityMeasure S) : S :=
  @dite _ ((1 / 2 : ℝ≥0∞) ≤ maxAtomWeight σ ∧ ¬ hasTwoHalfAtoms σ) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_heavyAtom h.1 h.2).exists.choose)
    (fun _ ↦ sphereInfinity)

private theorem heavyAtom_spec [MeasurableSpace V] [BorelSpace V]
    {σ : ProbabilityMeasure S}
    (hge : (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight σ) (hno2 : ¬ hasTwoHalfAtoms σ) :
    (1 / 2 : ℝ≥0∞) ≤ (σ : Measure S) {heavyAtom σ} := by
  unfold heavyAtom
  split_ifs with h
  · exact (existsUnique_heavyAtom h.1 h.2).exists.choose_spec
  · exact absurd ⟨hge, hno2⟩ h

private theorem heavyAtom_eq_of_ge [MeasurableSpace V] [BorelSpace V]
    {σ : ProbabilityMeasure S}
    (hge : (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight σ) (hno2 : ¬ hasTwoHalfAtoms σ)
    {ξ : S} (hξ : (1 / 2 : ℝ≥0∞) ≤ (σ : Measure S) {ξ}) :
    heavyAtom σ = ξ :=
  (existsUnique_heavyAtom hge hno2).unique (heavyAtom_spec hge hno2) hξ

private theorem measurable_heavyAtom [MeasurableSpace V] [BorelSpace V] :
    Measurable (heavyAtom (E := E)) := by
  classical
  have _ : Nonempty S := ⟨sphereInfinity (E := E)⟩
  let U : Set (ProbabilityMeasure S) :=
    {σ | (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight σ ∧ ¬ hasTwoHalfAtoms σ}
  have hU_meas : MeasurableSet U :=
    (measurableSet_le measurable_const measurable_maxAtomWeight).inter
      measurableSet_hasTwoHalfAtoms.compl
  refine measurable_of_isClosed fun K hK ↦ ?_
  let S_K : Set (ProbabilityMeasure S) :=
    {σ | ∃ ξ ∈ K, (1 / 2 : ℝ≥0∞) ≤ (σ : Measure S) {ξ}}
  have hSK_meas : MeasurableSet S_K := by
    by_cases hKne : K.Nonempty
    · obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
      have _ : Countable D := hD_cnt.to_subtype
      have heq : S_K = ⋂ k : ℕ, ⋃ x : D,
          {σ : ProbabilityMeasure S |
            (1 / 2 : ℝ≥0∞) ≤ (σ : Measure S) (Metric.closedBall x.1.1 (1 / (k + 1 : ℝ)))} := by
        ext σ; simp only [S_K, mem_ofPred_eq, mem_iInter, mem_iUnion]
        constructor
        · rintro ⟨ξ, hξK, hξ_ge⟩ k
          obtain ⟨y, hy_ball, hyD⟩ :=
            Metric.dense_iff.mp hD_dense ⟨ξ, hξK⟩ (1 / (k + 1 : ℝ)) (by positivity)
          refine ⟨⟨y, hyD⟩, le_trans hξ_ge (measure_mono ?_)⟩
          rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_comm]
          exact (show dist y.1 ξ < 1 / (k + 1 : ℝ) from Metric.mem_ball.mp hy_ball).le
        · intro h
          choose x hx using h
          obtain ⟨ξ, hξK, ψ, hψ_mono, hψ_tend⟩ :=
            hK.isCompact.tendsto_subseq (x := fun k ↦ (x k).1.1) fun k ↦ (x k).1.2
          exact ⟨ξ, hξK, le_singleton_of_tendsto_closedBall σ hψ_mono hψ_tend hx⟩
      rw [heq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le measurable_const
          ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp
            measurable_subtype_coe)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      have heq : S_K = ∅ := by ext σ; simp [S_K, hKne]
      rw [heq]; exact MeasurableSet.empty
  have hpre : heavyAtom ⁻¹' K =
      (U ∩ S_K) ∪ (Uᶜ ∩ if (sphereInfinity (E := E)) ∈ K then Set.univ else ∅) := by
    ext σ; simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases hσ : σ ∈ U
    · simp only [hσ, not_true_eq_false, false_and, or_false, true_and]
      exact ⟨fun hmem ↦ ⟨heavyAtom σ, hmem, heavyAtom_spec hσ.1 hσ.2⟩,
        fun ⟨ξ, hξK, hξ_ge⟩ ↦ (heavyAtom_eq_of_ge hσ.1 hσ.2 hξ_ge).symm ▸ hξK⟩
    · simp only [hσ, not_false_eq_true, false_and, false_or, true_and]
      have heq : heavyAtom σ = sphereInfinity := by
        unfold heavyAtom
        split_ifs with h1
        · exact absurd h1 hσ
        · rfl
      rw [heq]
      split_ifs with h <;> simp [h]
  rw [hpre]
  exact (hU_meas.inter hSK_meas).union (hU_meas.compl.inter (by split_ifs <;> simp))

private theorem heavyAtom_map_smul [MeasurableSpace V] [BorelSpace V]
    {σ : ProbabilityMeasure S} (g : OrthochronousLorentz V)
    (hge : (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight σ) (hno2 : ¬ hasTwoHalfAtoms σ) :
    heavyAtom (σ.map (g • ·)) = g • heavyAtom σ := by
  have hge' : (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight (σ.map (g • ·)) := by
    rwa [maxAtomWeight_map_smul]
  have hno2' : ¬ hasTwoHalfAtoms (σ.map (g • ·)) := by
    rwa [hasTwoHalfAtoms_map_smul_iff]
  refine heavyAtom_eq_of_ge hge' hno2' ?_
  change (1 / 2 : ℝ≥0∞) ≤ (Measure.map (g • ·) (σ : Measure S)) {g • heavyAtom σ}
  rw [Measure.map_apply (continuous_smul_sphere_const g).measurable (measurableSet_singleton _)]
  have hpre : (g • ·) ⁻¹' ({g • heavyAtom σ} : Set S) = {heavyAtom σ} := by
    ext η; simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦ MulAction.injective g h, fun h ↦ by rw [h]⟩
  rw [hpre]
  exact heavyAtom_spec hge hno2

/-- **Existence of an atomless equivariant Furstenberg boundary map**: for discrete, freely acting
lattices `Γ₁, Γ₂ ≤ SO⁺(n, 1)` (`n ≥ 2`) and an isomorphism `φ : Γ₁ ≃* Γ₂`, there exists a
Borel measurable `φ`-equivariant map `f : Sⁿ⁻¹ → Sⁿ⁻¹` whose pushforward of the round spherical
measure has no atoms. -/
theorem exists_equivariant_boundary_map
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ₁ Γ₂ : Subgroup G)
    (hfree₂ : ∀ γ : Γ₂, γ ≠ 1 → ∀ x : hyperboloid V, γ.1.1 • x ≠ x)
    (hlat₁ : Γ₁.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (hlat₂ : Γ₂.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (φ : Γ₁ ≃* Γ₂) :
    ∃ f : S → S, Measurable f ∧
      (∀ γ : Γ₁, ∀ᵐ θ ∂sphereProbMeasure V, f (γ.1.1 • θ) = (φ γ).1.1 • f θ) ∧
      (∀ ξ : S, (Measure.map f (sphereProbMeasure V)) {ξ} = 0) := by
  classical
  have _ : Nontrivial V := nontrivial_V
  have _ : Nonempty S := ⟨sphereInfinity (E := E)⟩
  let νS : Measure S := sphereProbMeasure V
  have hsm_eq : sphereMeasure E = νS := sphereMeasure_eq_sphereProbMeasure hdim
  obtain ⟨μ, hμ_meas, hμ_equiv⟩ :=
    exists_equivariant_furstenbergMap hdim Γ₁ Γ₂ hlat₁ φ.toMonoidHom
  -- Step 1: Rule out `maxAtomWeight (μ θ) < 1 / 2` a.e. using ergodicity + barycenter.
  let E_lt : Set S := {θ | maxAtomWeight (μ θ) < (1 / 2 : ℝ≥0∞)}
  have hElt_meas : MeasurableSet E_lt :=
    measurableSet_lt (measurable_maxAtomWeight.comp hμ_meas) measurable_const
  have hElt_inv : ∀ γ : Γ₁, (γ.1.1 • ·) ⁻¹' E_lt =ᵐ[sphereMeasure E] E_lt := fun γ ↦ by
    rw [hsm_eq]
    filter_upwards [hμ_equiv γ] with θ hθ
    simp only [E_lt, mem_preimage, mem_ofPred_eq, hθ, maxAtomWeight_map_smul]
  have hge_ae : ∀ᵐ θ ∂νS, (1 / 2 : ℝ≥0∞) ≤ maxAtomWeight (μ θ) := by
    rcases ergodic_sphere hdim Γ₁ hlat₁ hElt_meas hElt_inv with h0 | h0
    · rw [hsm_eq] at h0
      have hnot : ∀ᵐ θ ∂νS, θ ∉ E_lt :=
        ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using h0)
      filter_upwards [hnot] with θ hθ
      exact le_of_not_gt hθ
    · exfalso
      rw [hsm_eq] at h0
      have hae_no : ∀ᵐ θ ∂νS, HasNoHeavyAtom (μ θ).toMeasure := by
        filter_upwards [mem_ae_iff.mpr h0] with θ hθ
        exact (maxAtomWeight_lt_half_iff (μ θ)).mp hθ
      let B : S → hyperboloid V := fun θ ↦
        if HasNoHeavyAtom (μ θ).toMeasure then barycenter (μ θ).toMeasure
        else hyperboloidBasePoint V
      have hB_meas : Measurable B := measurable_barycenter_of_hasNoHeavyAtom.comp hμ_meas
      have hB_equiv : ∀ γ : Γ₁, ∀ᵐ θ ∂νS, B (γ.1.1 • θ) = (φ γ).1.1 • B θ := fun γ ↦ by
        filter_upwards [hae_no, hμ_equiv γ] with θ hθ hθeq
        have hθg : HasNoHeavyAtom (μ (γ.1.1 • θ)).toMeasure := by
          rw [hθeq, ← maxAtomWeight_lt_half_iff, maxAtomWeight_map_smul, maxAtomWeight_lt_half_iff]
          exact hθ
        change (if HasNoHeavyAtom (μ (γ.1.1 • θ)).toMeasure
            then barycenter (μ (γ.1.1 • θ)).toMeasure else hyperboloidBasePoint V) =
          (φ γ).1.1 • (if HasNoHeavyAtom (μ θ).toMeasure then barycenter (μ θ).toMeasure
            else hyperboloidBasePoint V)
        simp only [hθg, hθ, ↓reduceIte]
        rw [hθeq]
        exact barycenter_map_smul hθ (φ.toMonoidHom γ).1.1
      exact not_exists_equivariant_map_to_hyperboloid Γ₁ Γ₂ hfree₂ hlat₁ hlat₂ φ
        (fun γ θ ↦ γ.1.1 • θ) (fun _ ↦ one_smul _ _) (fun _ _ _ ↦ mul_smul _ _ _)
        (fun γ ↦ (continuous_smul_sphere_const γ.1.1).measurable)
        νS (fun θ ↦ hsm_eq ▸ sphereMeasure_singleton hdim θ)
        (fun hW hWinv ↦ by rw [← hsm_eq] at hWinv ⊢; exact ergodic_sphere hdim Γ₁ hlat₁ hW hWinv)
        ⟨B, hB_meas, hB_equiv⟩
  -- Step 2: Rule out `hasTwoHalfAtoms (μ θ)` a.e. using `not_ae_two_half_atoms_of_equivariant`.
  let E_two : Set S := {θ | hasTwoHalfAtoms (μ θ)}
  have hEtwo_meas : MeasurableSet E_two := measurableSet_hasTwoHalfAtoms.preimage hμ_meas
  have hEtwo_inv : ∀ γ : Γ₁, (γ.1.1 • ·) ⁻¹' E_two =ᵐ[sphereMeasure E] E_two := fun γ ↦ by
    rw [hsm_eq]
    filter_upwards [hμ_equiv γ] with θ hθ
    simp only [E_two, mem_preimage, mem_ofPred_eq, hθ, hasTwoHalfAtoms_map_smul_iff]
  have hno2_ae : ∀ᵐ θ ∂νS, ¬ hasTwoHalfAtoms (μ θ) := by
    rcases ergodic_sphere hdim Γ₁ hlat₁ hEtwo_meas hEtwo_inv with h0 | h0
    · rw [hsm_eq] at h0
      exact ae_iff.mpr (by simpa only [E_two, not_not] using h0)
    · exfalso
      rw [hsm_eq] at h0
      exact not_ae_two_half_atoms_of_equivariant hdim Γ₁ Γ₂ hfree₂ hlat₁ hlat₂ φ μ hμ_meas
        hμ_equiv (mem_ae_iff.mpr h0)
  -- Step 3: Extract `f := heavyAtom ∘ μ` and verify measurability, equivariance, atomlessness.
  let f : S → S := fun θ ↦ heavyAtom (μ θ)
  have hf_meas : Measurable f := measurable_heavyAtom.comp hμ_meas
  have hf_equiv : ∀ γ : Γ₁, ∀ᵐ θ ∂νS, f (γ.1.1 • θ) = (φ γ).1.1 • f θ := fun γ ↦ by
    filter_upwards [hge_ae, hno2_ae, hμ_equiv γ] with θ hge hno2 hθeq
    change heavyAtom (μ (γ.1.1 • θ)) = (φ γ).1.1 • heavyAtom (μ θ)
    rw [hθeq, heavyAtom_map_smul _ hge hno2]
    rfl
  refine ⟨f, hf_meas, hf_equiv, fun ξ₀ ↦ ?_⟩
  by_contra hpos
  have hpre_pos : 0 < νS (f ⁻¹' {ξ₀}) := by
    rw [Measure.map_apply hf_meas (measurableSet_singleton ξ₀)] at hpos
    exact pos_iff_ne_zero.mpr hpos
  let Diag : Set (S × S) := {p | f p.1 = f p.2}
  have hDiag_meas : MeasurableSet Diag :=
    isClosed_diagonal.measurableSet.preimage
      ((hf_meas.comp measurable_fst).prodMk (hf_meas.comp measurable_snd))
  have hDiag_inv : ∀ γ : Γ₁, (fun p : S × S ↦ (γ.1.1 • p.1, γ.1.1 • p.2)) ⁻¹' Diag
      =ᵐ[(sphereMeasure E).prod (sphereMeasure E)] Diag := fun γ ↦ by
    rw [hsm_eq]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hf_equiv γ),
      Measure.quasiMeasurePreserving_snd.ae (hf_equiv γ)] with p hp₁ hp₂
    simp only [Diag, mem_preimage, mem_ofPred_eq, hp₁, hp₂]
    exact ⟨fun h ↦ MulAction.injective (φ γ).1.1 h, fun h ↦ by rw [h]⟩
  have hDiag_pos : 0 < (νS.prod νS) Diag := by
    have hsub : (f ⁻¹' {ξ₀}) ×ˢ (f ⁻¹' {ξ₀}) ⊆ Diag := by
      rintro ⟨θ₁, θ₂⟩ ⟨h1, h2⟩
      change f θ₁ = f θ₂
      rw [mem_preimage, mem_singleton_iff] at h1 h2
      rw [h1, h2]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hpre_pos.ne' hpre_pos.ne'
  have hDiag_conull : (νS.prod νS) Diagᶜ = 0 := by
    rcases ergodic_sphere_prod hdim Γ₁ hlat₁ hDiag_meas hDiag_inv with h0 | h0
    · rw [hsm_eq] at h0; exact absurd h0 hDiag_pos.ne'
    · rwa [hsm_eq] at h0
  have hae_eq : ∀ᵐ p ∂(νS.prod νS), p ∈ Diag := mem_ae_iff.mpr hDiag_conull
  obtain ⟨θ₁, hθ₁⟩ := ((Measure.ae_prod_mem_iff_ae_ae_mem hDiag_meas).mp hae_eq).exists
  let ξ_c : S := f θ₁
  have hf_const : ∀ᵐ θ ∂νS, f θ = ξ_c := by
    filter_upwards [hθ₁] with θ hθ; exact hθ.symm
  have hfix_all : ∀ η : Γ₂, η.1.1 • ξ_c = ξ_c := fun η ↦ by
    let γ : Γ₁ := φ.symm η
    have hshift : ∀ᵐ θ ∂νS, f (γ.1.1 • θ) = ξ_c := by
      rw [ae_iff]
      have hset : {θ : S | f (γ.1.1 • θ) ≠ ξ_c} = (γ.1.1 • ·) ⁻¹' {θ : S | f θ ≠ ξ_c} := rfl
      have hmeas : MeasurableSet {θ : S | f θ ≠ ξ_c} :=
        (isClosed_singleton.isOpen_compl.measurableSet).preimage hf_meas
      rw [hset, ← hsm_eq, sphereMeasure_preimage_smul_eq_zero_iff hdim γ.1.1 hmeas, hsm_eq]
      exact ae_iff.mp hf_const
    obtain ⟨θ, h1, h2, h3⟩ := (hf_const.and (hshift.and (hf_equiv γ))).exists
    rw [φ.apply_symm_apply η] at h3
    calc η.1.1 • ξ_c = η.1.1 • f θ := by rw [h1]
      _ = f (γ.1.1 • θ) := h3.symm
      _ = ξ_c := h2
  exact not_exists_finite_invariant_sphere_set hdim Γ₂ hfree₂ hlat₂
    ⟨{ξ_c}, Set.finite_singleton ξ_c, Set.singleton_nonempty ξ_c, fun η ↦ by
      rw [Set.image_singleton, hfix_all η]⟩

/-- **Trivial centralizer of a hyperbolic lattice**: if `Γ ≤ SO⁺(n, 1)` (`n ≥ 2`) is a freely
acting lattice and `h ∈ O⁺(n, 1)` commutes with every `γ ∈ Γ`, then `h = 1`. -/
theorem trivial_centralizer_of_lattice
    [MeasurableSpace (UpperHalfSpace E)] [BorelSpace (UpperHalfSpace E)]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace G] [BorelSpace G]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Γ : Subgroup G)
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : hyperboloid V, γ.1.1 • x ≠ x)
    (hlat : Γ.IsMeasureLattice (specialLorentzHaarMeasure (E' := E)))
    (h : OrthochronousLorentz V)
    (hcomm : ∀ γ : Γ, h * γ.1.1 = γ.1.1 * h) :
    h = 1 := by
  let νS : Measure S := sphereProbMeasure V
  have hsm_eq : sphereMeasure E = νS := sphereMeasure_eq_sphereProbMeasure hdim
  let E_fix : Set S := {θ | h • θ = θ}
  have hEfix_closed : IsClosed E_fix :=
    isClosed_eq (continuous_smul_sphere_const h) continuous_id
  have hEfix_inv : ∀ γ : Γ, (γ.1.1 • ·) ⁻¹' E_fix = E_fix := fun γ ↦ by
    ext θ; simp only [E_fix, mem_preimage, mem_ofPred_eq]
    rw [← mul_smul, hcomm γ, mul_smul]
    exact ⟨fun heq ↦ MulAction.injective γ.1.1 heq, fun heq ↦ by rw [heq]⟩
  have hall_fix : ∀ θ : S, h • θ = θ := by
    rcases ergodic_sphere hdim Γ hlat hEfix_closed.measurableSet
        (fun γ ↦ by rw [hEfix_inv γ]) with h0 | h0
    · exfalso
      rw [hsm_eq] at h0
      let diracProb : S → ProbabilityMeasure S := fun ξ ↦ ⟨Measure.dirac ξ, inferInstance⟩
      let μ : S → ProbabilityMeasure S := fun θ ↦ avgTwoProb (diracProb θ) (diracProb (h • θ))
      have hμ_meas : Measurable μ := by
        refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_)
        change Measurable fun θ : S ↦
          ((avgTwoProb (diracProb θ) (diracProb (h • θ)) : ProbabilityMeasure S) : Measure S) A
        simp_rw [avgTwoProb_coe_apply]
        have h1 : Measurable fun θ : S ↦ (diracProb θ : Measure S) A :=
          (Measure.measurable_coe hA).comp Measure.measurable_dirac
        exact (measurable_const.mul h1).add
          (measurable_const.mul (h1.comp (continuous_smul_sphere_const h).measurable))
      have hdirac_map : ∀ (g : OrthochronousLorentz V) (ξ : S),
          (diracProb ξ).map (g • ·) = diracProb (g • ξ) := fun g ξ ↦ Subtype.ext <| by
        change (Measure.dirac ξ).map (g • ·) = Measure.dirac (g • ξ)
        exact Measure.map_dirac' (continuous_smul_sphere_const g).measurable ξ
      have hμ_equiv : ∀ γ : Γ, ∀ᵐ θ ∂νS,
          μ (γ.1.1 • θ) = (μ θ).map ((MulEquiv.refl Γ γ).1.1 • ·) := fun γ ↦
        Eventually.of_forall fun θ ↦ by
          change avgTwoProb (diracProb (γ.1.1 • θ)) (diracProb (h • (γ.1.1 • θ))) =
            (avgTwoProb (diracProb θ) (diracProb (h • θ))).map (γ.1.1 • ·)
          rw [← avgTwoProb_map_smul, hdirac_map, hdirac_map, ← mul_smul, hcomm γ, mul_smul]
      have htwo : ∀ᵐ θ ∂νS, hasTwoHalfAtoms (μ θ) := by
        have hnot : ∀ᵐ θ ∂νS, θ ∉ E_fix :=
          ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using h0)
        filter_upwards [hnot] with θ hne
        change h • θ ≠ θ at hne
        refine ⟨θ, h • θ, Ne.symm hne, ?_, ?_⟩
        · change ((avgTwoProb (diracProb θ) (diracProb (h • θ)) : ProbabilityMeasure S) :
              Measure S) {θ} = 1 / 2
          rw [avgTwoProb_coe_apply]
          have h1 : (diracProb θ : Measure S) {θ} = 1 :=
            Measure.dirac_apply' θ (measurableSet_singleton θ) ▸ by simp
          have h2 : (diracProb (h • θ) : Measure S) {θ} = 0 := by
            change Measure.dirac (h • θ) {θ} = 0
            rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
            simp [hne]
          rw [h1, h2, mul_one, mul_zero, add_zero]
        · change ((avgTwoProb (diracProb θ) (diracProb (h • θ)) : ProbabilityMeasure S) :
              Measure S) {h • θ} = 1 / 2
          rw [avgTwoProb_coe_apply]
          have h1 : (diracProb θ : Measure S) {h • θ} = 0 := by
            change Measure.dirac θ {h • θ} = 0
            rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
            simp [Ne.symm hne]
          have h2 : (diracProb (h • θ) : Measure S) {h • θ} = 1 :=
            Measure.dirac_apply' (h • θ) (measurableSet_singleton (h • θ)) ▸ by simp
          rw [h1, h2, mul_zero, mul_one, zero_add]
      exact not_ae_two_half_atoms_of_equivariant hdim Γ Γ hfree hlat hlat
        (MulEquiv.refl Γ) μ hμ_meas hμ_equiv htwo
    · have _ : (sphereMeasure E).IsOpenPosMeasure := isOpenPosMeasure_sphereMeasure hdim
      intro θ
      by_contra hne
      have hpos : sphereMeasure E E_fixᶜ ≠ 0 :=
        hEfix_closed.isOpen_compl.measure_ne_zero (sphereMeasure E) ⟨θ, hne⟩
      exact hpos h0
  obtain ⟨c, hc, A, b, hsim⟩ :=
    exists_lorentzSimilarity_of_smul_sphereInfinity (hall_fix (sphereInfinity (E := E)))
  have hb0 : b = 0 := by
    have hz := hall_fix (sphereZero (E := E))
    rw [hsim, lorentzSimilarity_smul_sphereZero] at hz
    exact stereoToSphere_injective (hz.trans stereoToSphere_zero.symm)
  subst hb0
  have hAx : ∀ x : E, c • A x = x := fun x ↦ by
    have hx := hall_fix (stereoToSphere x)
    rw [hsim, lorentzSimilarity_smul_stereoToSphere, add_zero] at hx
    exact stereoToSphere_injective hx
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hc1 : c = 1 := by
    have hn := congrArg norm (hAx x₀)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, LinearIsometryEquiv.norm_map] at hn
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx₀) (by linarith)
  subst hc1
  have hA1 : A = LinearIsometryEquiv.refl ℝ E := by
    ext x; simpa using hAx x
  subst hA1
  exact hsim.trans lorentzSimilarity_one

end FurstenbergBoundary

end TauCeti
