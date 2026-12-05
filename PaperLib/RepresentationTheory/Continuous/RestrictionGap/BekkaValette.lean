module

public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.RepresentationTheory.Continuous.RestrictionGap.FiniteDimConjugate
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

import TauCeti.GroupTheory.Amenable.Int
import TauCeti.RepresentationTheory.Continuous.LeftRegular.Foelner

/-!
# Weakly Cocompact Lattices, Gram Weak Containment, and Bekka–Valette Restriction

Building on `PaperLib.RepresentationTheory.Continuous.RestrictionGap.FiniteDimConjugate`, this
module develops compact spectral gap, weakly cocompact lattices (`Subgroup.IsWeaklyCocompact`),
Gram-matrix weak containment (`ContRepresentation.IsGramWeaklyContained`), the Bekka–Valette
non-dense restriction property and conjecture (`TopologicalGroup.BekkaValetteConjectureFor`),
and the contragredient, Mackey–Margulis induction, and spectral-gap-absorption reductions.

## Main declarations

* `ContRepresentation.HasCompactSpectralGap`,
  `ContRepresentation.hasCompactSpectralGap_iff_hasSpectralGap`,
  `ContRepresentation.IsUnitary.hasCompactSpectralGap_of_compactSpace`,
  `ContRepresentation.hasCompactSpectralGap_expAddCharRep_and_not_count_int`,
  `MeasureTheory.hasCompactSpectralGap_koopmanRep_iff_meanZeroLp`
* `Subgroup.IsWeaklyCocompact`, `Subgroup.IsWeaklyCocompact.of_isFundamentalDomain`,
  `Subgroup.IsWeaklyCocompact.hasCompactSpectralGap_of_isFundamentalDomain`,
  `Subgroup.isWeaklyCocompact_top_count`,
  `Subgroup.isWeaklyCocompact_top_and_not_bot_multiplicative_int`
* `ContRepresentation.IsGramWeaklyContained`,
  `ContRepresentation.isGramWeaklyContained_iff_of_denseRange_isometry`,
  `ContRepresentation.IsUnitary.hasAlmostInvariantVectors_of_trivial_isGramWeaklyContained`,
  `ContRepresentation.trivial_isGramWeaklyContained_of_compact_almostInvariant`,
  `ContRepresentation.IsUnitary.trivial_isGramWeaklyContained_iff_hasAlmostInvariantVectors`,
  `ContRepresentation.trivial_isGramWeaklyContained_count_int_and_not_expAddCharRep`,
  `ContRepresentation.IsWeaklyContainedInRestriction`
* `OrthonormalBasis.isIrreducible_conjugate_iff`,
  `OrthonormalBasis.trivial_isGramWeaklyContained_conjugate_tprod`,
  `ContRepresentation.IsUnitary.isGramWeaklyContained_restrict_finiteIndexInd`,
  `IsUnitary.exists_contragredient_gap_and_tprod_weaklyContained_of_isGramWeaklyContained`,
  `ContRepresentation.IsUnitary.not_isGramWeaklyContained_restrict_of_bekkaValette_induction`
* `TopologicalGroup.HasNonDenseUnitaryRestriction`,
  `TopologicalGroup.BekkaValetteConjectureFor`,
  `TopologicalGroup.hasNonDenseUnitaryRestriction_of_bekkaValette_induction`,
  `TopologicalGroup.not_hasNonDenseUnitaryRestriction_bot`,
  `TopologicalGroup.not_hasNonDenseUnitaryRestriction_of_isOpen`,
  `TopologicalGroup.not_bekkaValetteConjectureFor_of_compactSpace`,
  `TopologicalGroup.not_bekkaValetteConjectureFor_multiplicative_int`
-/

public section

universe u

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise TensorProduct

namespace ContRepresentation

section CompactSpectralGap
variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
/-- A representation `ρ` of a topological monoid `G` has *compact spectral gap* if a compact set
`K ⊆ G` and `ε > 0` uniformly displace every unit vector orthogonal to `ρ.invariants`. -/
def HasCompactSpectralGap (ρ : ContRepresentation 𝕜 G V) : Prop :=
  ∃ (K : Set G) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
    ∀ v ∈ ρ.invariantsᗮ, ‖v‖ = 1 → ∃ g ∈ K, ε ≤ ‖ρ g v - v‖

/-- Propositional unfolding of `ContRepresentation.HasCompactSpectralGap`. -/
theorem hasCompactSpectralGap_def (ρ : ContRepresentation 𝕜 G V) :
    ρ.HasCompactSpectralGap = (∃ (K : Set G) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
      ∀ v ∈ ρ.invariantsᗮ, ‖v‖ = 1 → ∃ g ∈ K, ε ≤ ‖ρ g v - v‖) := by rfl

/-- Logical characterization of `ContRepresentation.HasCompactSpectralGap`. -/
theorem hasCompactSpectralGap_iff (ρ : ContRepresentation 𝕜 G V) :
    ρ.HasCompactSpectralGap ↔ ∃ (K : Set G) (ε : ℝ), IsCompact K ∧ 0 < ε ∧
      ∀ v ∈ ρ.invariantsᗮ, ‖v‖ = 1 → ∃ g ∈ K, ε ≤ ‖ρ g v - v‖ := Iff.rfl

/-- The trivial representation has compact spectral gap (`invariantsᗮ = ⊥`). -/
theorem hasCompactSpectralGap_trivial : (trivial 𝕜 G V).HasCompactSpectralGap := by
  refine ⟨∅, 1, isCompact_empty, zero_lt_one, fun v hv hnorm ↦ ?_⟩
  have h0 : v = 0 :=
    (Submodule.disjoint_def.mp (trivial 𝕜 G V).invariants.orthogonal_disjoint) v (by simp) hv
  simp [h0] at hnorm

/-- Finite-set `HasSpectralGap` implies `HasCompactSpectralGap` in any topology on `G`. -/
theorem HasSpectralGap.hasCompactSpectralGap {ρ : ContRepresentation 𝕜 G V}
    (h : ρ.HasSpectralGap) : ρ.HasCompactSpectralGap := by
  rcases (hasSpectralGap_def ρ).mp h with ⟨F, C, hC, hF⟩
  by_cases hne : F.Nonempty
  · have hCN : 0 < C * F.card := mul_pos hC (Nat.cast_pos.mpr hne.card_pos)
    let ε : ℝ := (Real.sqrt (C * F.card))⁻¹
    have hε : 0 < ε := inv_pos.mpr (Real.sqrt_pos.mpr hCN)
    refine ⟨(F : Set G), ε, F.finite_toSet.isCompact, hε, fun v hv hv1 ↦ ?_⟩
    by_contra! hall
    have hsum : ∑ g ∈ F, ‖ρ g v - v‖ ^ 2 < F.card * ε ^ 2 :=
      calc (∑ g ∈ F, ‖ρ g v - v‖ ^ 2)
          < ∑ _g ∈ F, ε ^ 2 := Finset.sum_lt_sum_of_nonempty hne fun g hg ↦
            (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr (hall g hg)
        _ = F.card * ε ^ 2 := by simp
    have hbound := hF v hv
    have heq : C * (F.card * ε ^ 2) = 1 := by
      dsimp [ε]; rw [inv_pow, Real.sq_sqrt hCN.le, ← mul_assoc, mul_inv_cancel₀ hCN.ne']
    have hlt : C * ∑ g ∈ F, ‖ρ g v - v‖ ^ 2 < 1 :=
      (mul_lt_mul_of_pos_left hsum hC).trans_eq heq
    rw [hv1, one_pow] at hbound; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    refine ⟨∅, 1, isCompact_empty, zero_lt_one, fun v hv hv1 ↦ ?_⟩
    have hbound := hF v hv; simp [hv1] at hbound; linarith

/-- Under `[DiscreteTopology G]`, `HasCompactSpectralGap` is equivalent to `HasSpectralGap`. -/
theorem hasCompactSpectralGap_iff_hasSpectralGap [DiscreteTopology G]
    (ρ : ContRepresentation 𝕜 G V) : ρ.HasCompactSpectralGap ↔ ρ.HasSpectralGap := by
  refine ⟨fun ⟨K, ε, hK, hε, hgap⟩ ↦ ?_, HasSpectralGap.hasCompactSpectralGap⟩
  classical
  let F : Finset G := hK.finite_of_discrete.toFinset
  refine (hasSpectralGap_def ρ).mpr ⟨F, (ε ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hε), fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  · obtain ⟨g, hgK, hg⟩ := hgap ((‖v‖⁻¹ : 𝕜) • v) (ρ.invariantsᗮ.smul_mem _ hv)
      (norm_smul_inv_norm hv0)
    have hnorm : ε * ‖v‖ ≤ ‖ρ g v - v‖ := by
      rw [map_smul, ← smul_sub, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm] at hg
      rw [mul_comm]; exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hv0)).mp hg
    have hsq : ε ^ 2 * ‖v‖ ^ 2 ≤ ∑ x ∈ F, ‖ρ x v - v‖ ^ 2 :=
      calc ε ^ 2 * ‖v‖ ^ 2 = (ε * ‖v‖) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ ‖ρ g v - v‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm 2
        _ ≤ ∑ x ∈ F, ‖ρ x v - v‖ ^ 2 := Finset.single_le_sum
            (fun i _ ↦ sq_nonneg ‖ρ i v - v‖) (hK.finite_of_discrete.mem_toFinset.mpr hgK)
    calc ‖v‖ ^ 2 = (ε ^ 2)⁻¹ * (ε ^ 2 * ‖v‖ ^ 2) := by field_simp [hε.ne']
      _ ≤ (ε ^ 2)⁻¹ * ∑ x ∈ F, ‖ρ x v - v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg ε))
end CompactSpectralGap
/-- **Compact-group spectral gap theorem.** Every strongly continuous unitary representation of a
compact Borel topological group `(G, μ)` (`[μ.IsHaarMeasure]`) on a complete Hilbert space `V` has
compact spectral gap with `K = Set.univ` and `ε = 1`. -/
theorem IsUnitary.hasCompactSpectralGap_of_compactSpace {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] {ρ : ContRepresentation 𝕜 G V} (hρ : ρ.IsUnitary)
    (hsc : ρ.IsJointlyContinuous) : ρ.HasCompactSpectralGap := by
  have : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ Set.univ_nonempty) (measure_ne_top μ Set.univ)
  refine ⟨Set.univ, 1, isCompact_univ, zero_lt_one, fun v hv hv1 ↦ ?_⟩
  have hbound_norm : ∀ (u : V) (g : G), ‖⟪ρ g v, u⟫_𝕜‖ ≤ ‖u‖ := fun u g ↦ by
    calc ‖⟪ρ g v, u⟫_𝕜‖ ≤ ‖ρ g v‖ * ‖u‖ := norm_inner_le_norm _ _
      _ = ‖u‖ := by rw [hρ.norm_map, hv1, one_mul]
  have hint : ∀ u : V, Integrable (fun g : G ↦ ⟪ρ g v, u⟫_𝕜) μ := fun u ↦
    Integrable.of_bound ((hsc.continuous_inner_apply v u).aestronglyMeasurable) ‖u‖
      (Eventually.of_forall (hbound_norm u))
  let L0 : V →ₗ[𝕜] 𝕜 :=
    { toFun u := ∫ g, ⟪ρ g v, u⟫_𝕜 ∂μ
      map_add' u₁ u₂ := by simp_rw [inner_add_right]; exact integral_add (hint u₁) (hint u₂)
      map_smul' c u := by simp_rw [inner_smul_right, RingHom.id_apply]; exact integral_smul c _ }
  let L : V →L[𝕜] 𝕜 := L0.mkContinuous (μ.real Set.univ) fun u ↦ by
    calc ‖∫ g, ⟪ρ g v, u⟫_𝕜 ∂μ‖ ≤ ∫ g, ‖⟪ρ g v, u⟫_𝕜‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : G, ‖u‖ ∂μ := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const ‖u‖) (Eventually.of_forall (hbound_norm u))
      _ = μ.real Set.univ * ‖u‖ := by simp [smul_eq_mul]
  let w₀ : V := (InnerProductSpace.toDual 𝕜 V).symm L
  have hw₀_inner : ∀ u : V, ⟪w₀, u⟫_𝕜 = ∫ g, ⟪ρ g v, u⟫_𝕜 ∂μ := fun _ ↦
    InnerProductSpace.toDual_symm_apply
  have hw₀_inv : w₀ ∈ ρ.invariants := (mem_invariants w₀).mpr fun h ↦ by
    apply ext_inner_right 𝕜; intro u
    have hadj : ⟪ρ h w₀, u⟫_𝕜 = ⟪w₀, ρ h⁻¹ u⟫_𝕜 := by
      rw [← hρ.inner_map_map h⁻¹ (ρ h w₀) u, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self]
    have hshift : (fun g : G ↦ ⟪ρ g v, ρ h⁻¹ u⟫_𝕜) = fun g : G ↦ ⟪ρ (h * g) v, u⟫_𝕜 :=
      funext fun g ↦ by
        rw [← hρ.inner_map_map h (ρ g v) (ρ h⁻¹ u), ← mul_apply_eq_comp, ← map_mul,
          ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [hadj, hw₀_inner, hshift, integral_mul_left_eq_self (fun g ↦ ⟪ρ g v, u⟫_𝕜) h, ← hw₀_inner]
  have hint_zero : ∫ g, RCLike.re ⟪ρ g v, v⟫_𝕜 ∂μ = 0 := by
    have h0 : ∫ g, ⟪ρ g v, v⟫_𝕜 ∂μ = 0 := by
      rw [← hw₀_inner]; exact (ρ.invariants.mem_orthogonal v).mp hv w₀ hw₀_inv
    have hre := (RCLike.reCLM (K := 𝕜)).integral_comp_comm (hint v)
    dsimp at hre; rw [hre, h0, map_zero]
  by_contra! hall
  have hge : ∀ g : G, (1 / 2 : ℝ) ≤ RCLike.re ⟪ρ g v, v⟫_𝕜 := fun g ↦ by
    have hsq : ‖ρ g v - v‖ ^ 2 < 1 := by
      simpa using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr (hall g (Set.mem_univ g))
    rw [hρ.norm_sub_sq_eq g v, hv1, one_pow] at hsq; linarith
  have hpos_int : μ.real Set.univ * (1 / 2 : ℝ) ≤ ∫ g, RCLike.re ⟪ρ g v, v⟫_𝕜 ∂μ :=
    calc μ.real Set.univ * (1 / 2 : ℝ) = ∫ _ : G, (1 / 2 : ℝ) ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ g, RCLike.re ⟪ρ g v, v⟫_𝕜 ∂μ := integral_mono (integrable_const _)
          ((RCLike.reCLM (K := 𝕜)).integrable_comp (hint v)) hge
  linarith

/-- `expAddCharRep 1` has compact spectral gap, whereas the left regular representation of
`Multiplicative ℤ` for counting measure does not. -/
theorem hasCompactSpectralGap_expAddCharRep_and_not_count_int :
    (expAddCharRep 1).HasCompactSpectralGap ∧
      ¬ ((Measure.count : Measure (Multiplicative ℤ)).leftRegular ℂ ℂ 2).HasCompactSpectralGap := by
  refine ⟨expAddCharRep_one_spectralGap_obstruction.1.hasCompactSpectralGap, ?_⟩
  rw [hasCompactSpectralGap_iff_hasSpectralGap,
    ((Measure.isUnitary_leftRegular (𝕜 := ℂ) (E := ℂ)
      (Measure.count : Measure (Multiplicative ℤ)))
      |>.hasSpectralGap_iff_not_hasAlmostInvariantVectors_of_invariants_eq_bot
        (Measure.invariants_count_leftRegular (by simp : (2 : ℝ≥0∞) ≠ ∞))), not_not]
  exact Measure.hasAlmostInvariantVectors_count_leftRegular
    TauCeti.hasFoelnerSets_multiplicative_int
end ContRepresentation
/-- On an ergodic probability space `(X, ν)`, compact spectral gap of `koopmanRep G ν 𝕜 𝕜` is
equivalent to compact spectral gap of `koopmanMeanZeroRep 𝕜 ν G`. -/
theorem MeasureTheory.hasCompactSpectralGap_koopmanRep_iff_meanZeroLp
    (𝕜 : Type*) [RCLike 𝕜] {G X : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν]
    [ErgodicSMul G X ν] :
    (MeasureTheory.koopmanRep G ν 𝕜 𝕜).HasCompactSpectralGap ↔
      (MeasureTheory.koopmanMeanZeroRep 𝕜 ν G).HasCompactSpectralGap := by
  have herg_top : ErgodicSMul (⊤ : Subgroup G) X ν :=
    ⟨fun {A} hA hinv ↦ ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq hA fun g ↦
      hinv ⟨g, Subgroup.mem_top g⟩⟩
  have horth_eq :
      (MeasureTheory.koopmanRep G ν 𝕜 𝕜).invariantsᗮ = MeasureTheory.meanZeroLp 𝕜 ν := by
    have h := (MeasureTheory.ergodicSMul_subgroup_iff_invariants_eq_span_one
      𝕜 ν (⊤ : Subgroup G)).mp herg_top
    have hspan : (MeasureTheory.koopmanRep G ν 𝕜 𝕜).invariants = Submodule.span 𝕜
        ({indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : 𝕜)} :
          Set (Lp 𝕜 2 ν)) := by
      ext φ; rw [ContRepresentation.mem_invariants, ← h, ContRepresentation.mem_invariants]
      exact ⟨fun hg k ↦ hg k.1, fun hk g ↦ hk ⟨g, Subgroup.mem_top g⟩⟩
    rw [hspan, MeasureTheory.meanZeroLp_eq_orthogonal_span_one]
  have hbot_mz : (MeasureTheory.koopmanMeanZeroRep 𝕜 ν G).invariants = ⊥ := by
    have h := (MeasureTheory.ergodicSMul_subgroup_iff_invariants_meanZeroLp_eq_bot 𝕜 ν
      (⊤ : Subgroup G)).mp herg_top
    rw [Submodule.eq_bot_iff] at h ⊢
    exact fun u hu ↦ h u ((ContRepresentation.mem_invariants u).mpr fun k ↦ hu k.1)
  rw [ContRepresentation.hasCompactSpectralGap_iff, ContRepresentation.hasCompactSpectralGap_iff]
  refine exists_congr fun K ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h u _ hu1 ↦ ?_, fun h φ hφ hφ1 ↦ ?_⟩
  · obtain ⟨g, hgK, hg⟩ := h (u : Lp 𝕜 2 ν) (horth_eq.symm ▸ u.2) (by simpa using hu1)
    exact ⟨g, hgK, by simpa [← Submodule.norm_coe] using hg⟩
  · let u : MeasureTheory.meanZeroLp 𝕜 ν := ⟨φ, horth_eq ▸ hφ⟩
    have hu_orth : u ∈ (MeasureTheory.koopmanMeanZeroRep 𝕜 ν G).invariantsᗮ :=
      ((MeasureTheory.koopmanMeanZeroRep 𝕜 ν G).invariants.mem_orthogonal u).mpr fun w hw ↦ by
        rw [hbot_mz, Submodule.mem_bot] at hw; simp [hw]
    obtain ⟨g, hgK, hg⟩ := h u hu_orth (by simpa [u, ← Submodule.norm_coe] using hφ1)
    exact ⟨g, hgK, by simpa [u, ← Submodule.norm_coe] using hg⟩

/-- A subgroup `Γ ≤ G` is a *weakly cocompact lattice* with respect to `μ` if `Γ` is a lattice in
`(G, μ)` and `G` acts with compact spectral gap on `L²₀(G ⧸ Γ)` (`koopmanMeanZeroRep`). -/
class Subgroup.IsWeaklyCocompact {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableMul G] (Γ : Subgroup G) (μ : Measure G := by volume_tac) : Prop
    extends Γ.IsLattice μ where
  /-- Existence of a right fundamental domain `𝓕` whose normalized left-invariant quotient
  probability measure `ν` on `G ⧸ Γ` has compact spectral gap on `meanZeroLp ℂ ν`. -/
  exists_meanZero_compactSpectralGap :
    ¬ ∀ (𝓕 : Set G) (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
        [SMulInvariantMeasure G (G ⧸ Γ) ν],
      IsFundamentalDomain Γ.op 𝓕 μ → ν = QuotientGroup.quotientProbMeasure Γ μ 𝓕 →
        ¬ (MeasureTheory.koopmanMeanZeroRep ℂ ν G).HasCompactSpectralGap
namespace Subgroup
section WeaklyCocompactAPI
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
/-- Propositional unfolding of `Subgroup.IsWeaklyCocompact`. -/
theorem isWeaklyCocompact_def (Γ : Subgroup G) (μ : Measure G) :
    Γ.IsWeaklyCocompact μ = (Γ.IsLattice μ ∧
      ¬ ∀ (𝓕 : Set G) (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
          [SMulInvariantMeasure G (G ⧸ Γ) ν],
        IsFundamentalDomain Γ.op 𝓕 μ → ν = QuotientGroup.quotientProbMeasure Γ μ 𝓕 →
          ¬ (MeasureTheory.koopmanMeanZeroRep ℂ ν G).HasCompactSpectralGap) :=
  propext ⟨fun h ↦ ⟨h.toIsLattice, h.exists_meanZero_compactSpectralGap⟩,
    fun ⟨hl, hex⟩ ↦ { toIsLattice := hl, exists_meanZero_compactSpectralGap := hex }⟩

/-- Logical characterization of `Subgroup.IsWeaklyCocompact`. -/
theorem isWeaklyCocompact_iff (Γ : Subgroup G) (μ : Measure G) :
    Γ.IsWeaklyCocompact μ ↔ Γ.IsLattice μ ∧
      ¬ ∀ (𝓕 : Set G) (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
          [SMulInvariantMeasure G (G ⧸ Γ) ν],
        IsFundamentalDomain Γ.op 𝓕 μ → ν = QuotientGroup.quotientProbMeasure Γ μ 𝓕 →
          ¬ (MeasureTheory.koopmanMeanZeroRep ℂ ν G).HasCompactSpectralGap :=
  ⟨fun h ↦ ⟨h.toIsLattice, h.exists_meanZero_compactSpectralGap⟩,
    fun ⟨hl, hex⟩ ↦ { toIsLattice := hl, exists_meanZero_compactSpectralGap := hex }⟩

/-- Construct `Subgroup.IsWeaklyCocompact` from a finite-nonzero-measure fundamental domain. -/
theorem IsWeaklyCocompact.of_isFundamentalDomain {Γ : Subgroup G} [Countable Γ] {μ : Measure G}
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (hlat : Γ.IsLattice μ) {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ.op 𝓕 μ) (h0 : μ 𝓕 ≠ 0) (htop : μ 𝓕 ≠ ∞)
    (hgap : ∀ (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν] [SMulInvariantMeasure G (G ⧸ Γ) ν],
      ν = QuotientGroup.quotientProbMeasure Γ μ 𝓕 →
        (MeasureTheory.koopmanMeanZeroRep ℂ ν G).HasCompactSpectralGap) :
    Γ.IsWeaklyCocompact μ := by
  have : IsProbabilityMeasure (QuotientGroup.quotientProbMeasure Γ μ 𝓕) :=
    QuotientGroup.isProbabilityMeasure_quotientProbMeasure h0 htop
  have : SMulInvariantMeasure G (G ⧸ Γ) (QuotientGroup.quotientProbMeasure Γ μ 𝓕) :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure h𝓕
  refine { toIsLattice := hlat, exists_meanZero_compactSpectralGap := ?_ }
  intro hall
  exact hall 𝓕 (QuotientGroup.quotientProbMeasure Γ μ 𝓕) h𝓕 rfl
    (hgap (QuotientGroup.quotientProbMeasure Γ μ 𝓕) rfl)

/-- Fundamental-domain independence of `Subgroup.IsWeaklyCocompact` under right invariance. -/
theorem IsWeaklyCocompact.hasCompactSpectralGap_of_isFundamentalDomain
    {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsMulRightInvariant]
    [h : Γ.IsWeaklyCocompact μ] {𝓕' : Set G} (h𝓕' : IsFundamentalDomain Γ.op 𝓕' μ)
    (ν' : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν'] [SMulInvariantMeasure G (G ⧸ Γ) ν']
    (hν' : ν' = QuotientGroup.quotientProbMeasure Γ μ 𝓕') :
    (MeasureTheory.koopmanMeanZeroRep ℂ ν' G).HasCompactSpectralGap := by
  by_contra hngap
  refine h.exists_meanZero_compactSpectralGap fun 𝓕 ν _ _ h𝓕 hν ↦ ?_
  have heq : ν = ν' := hν.trans ((QuotientGroup.quotientProbMeasure_eq h𝓕 h𝓕').trans hν'.symm)
  cases heq; exact hngap

/-- On any countable discrete Borel group `G`, `⊤` is weakly cocompact for counting measure. -/
theorem isWeaklyCocompact_top_count [Countable G] [DiscreteTopology G]
    [MeasurableSingletonClass G] :
    (⊤ : Subgroup G).IsWeaklyCocompact Measure.count := by
  have hfd_left : IsFundamentalDomain (⊤ : Subgroup G) ({1} : Set G) Measure.count :=
    ⟨(measurableSet_singleton 1).nullMeasurableSet,
      Eventually.of_forall fun x ↦ ⟨⟨x⁻¹, mem_top _⟩, by simp⟩,
      fun g₁ g₂ hne ↦ Disjoint.aedisjoint <| Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne <| by
        rcases hy₁ with ⟨z₁, hz₁, rfl⟩; rcases hy₂ with ⟨z₂, hz₂, heq⟩
        rw [Set.mem_singleton_iff] at hz₁ hz₂; subst hz₁ hz₂
        change (g₂ : G) * 1 = (g₁ : G) * 1 at heq
        exact Subtype.ext (by simpa using heq.symm)⟩
  have hfd_right : IsFundamentalDomain (⊤ : Subgroup G).op ({1} : Set G) Measure.count :=
    ⟨(measurableSet_singleton 1).nullMeasurableSet,
      Eventually.of_forall fun x ↦ ⟨⟨MulOpposite.op x⁻¹, mem_op.mpr (mem_top _)⟩, by
        change MulOpposite.op x⁻¹ • x ∈ ({1} : Set G); simp [MulOpposite.smul_eq_mul_unop]⟩,
      fun g₁ g₂ hne ↦ Disjoint.aedisjoint <| Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne <| by
        rcases hy₁ with ⟨z₁, hz₁, rfl⟩; rcases hy₂ with ⟨z₂, hz₂, heq⟩
        rw [Set.mem_singleton_iff] at hz₁ hz₂; subst hz₁ hz₂
        apply Subtype.ext; apply MulOpposite.unop_injective
        change 1 * MulOpposite.unop g₂.1 = 1 * MulOpposite.unop g₁.1 at heq
        simpa using heq.symm⟩
  have hcov : covolume (⊤ : Subgroup G) G Measure.count < ⊤ := by
    rw [hfd_left.covolume_eq_volume Measure.count, Measure.count_singleton]
    exact ENNReal.one_lt_top
  have hsub : ∀ x y : G ⧸ (⊤ : Subgroup G), x = y := fun x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (mem_top _)
  refine IsWeaklyCocompact.of_isFundamentalDomain ⟨inferInstance, ⟨{1}, hfd_left⟩, hcov⟩ hfd_right
    (by simp) (by simp) fun ν _ _ _ ↦ ⟨∅, 1, isCompact_empty, zero_lt_one, fun u hu hu1 ↦ ?_⟩
  have hu_inv : u ∈ (MeasureTheory.koopmanMeanZeroRep ℂ ν G).invariants :=
    (ContRepresentation.mem_invariants u).mpr fun g ↦ Subtype.ext <| by
      rw [MeasureTheory.coe_koopmanMeanZeroRep_apply]; apply Lp.ext
      filter_upwards [MeasureTheory.coeFn_koopmanRep (G := G) (𝕜 := ℂ) (V := ℂ) ν g u] with x hx
      rw [hx, hsub (g⁻¹ • x) x]
  have h0 : ⟪u, u⟫_ℂ = 0 :=
    ((MeasureTheory.koopmanMeanZeroRep ℂ ν G).invariants.mem_orthogonal u).mp hu u hu_inv
  rw [inner_self_eq_norm_sq_to_K, hu1] at h0; simp at h0

/-- On `(Multiplicative ℤ, Measure.count)`, the subgroup `⊤` is weakly cocompact whereas `⊥` is
not. -/
theorem isWeaklyCocompact_top_and_not_bot_multiplicative_int :
    (⊤ : Subgroup (Multiplicative ℤ)).IsWeaklyCocompact Measure.count ∧
      ¬ (⊥ : Subgroup (Multiplicative ℤ)).IsWeaklyCocompact Measure.count := by
  have : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.surjective.countable
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_surjective Multiplicative.toAdd Multiplicative.toAdd.surjective
  refine ⟨isWeaklyCocompact_top_count, fun h ↦ ?_⟩
  have hlt := h.toIsLattice.covolume_lt_top
  rw [MeasureTheory.covolume_of_subsingleton, Measure.count_apply_infinite Set.infinite_univ] at hlt
  exact lt_irrefl ⊤ hlt
end WeaklyCocompactAPI
end Subgroup
private lemma norm_star_mul_le_one_add_sum_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : Fin n → 𝕜) (i j : Fin n) : ‖star (u i) * u j‖ ≤ 1 + ∑ r : Fin n, ‖u r‖ ^ 2 := by
  rw [norm_mul, norm_star]
  have hi : ‖u i‖ ^ 2 ≤ ∑ r : Fin n, ‖u r‖ ^ 2 :=
    Finset.single_le_sum (f := fun r ↦ ‖u r‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hj : ‖u j‖ ^ 2 ≤ ∑ r : Fin n, ‖u r‖ ^ 2 :=
    Finset.single_le_sum (f := fun r ↦ ‖u r‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  rcases le_total ‖u i‖ ‖u j‖ with hle | hle
  · have := mul_le_mul_of_nonneg_right hle (norm_nonneg (u j)); rw [← sq] at this; linarith
  · have := mul_le_mul_of_nonneg_left hle (norm_nonneg (u i)); rw [← sq] at this; linarith
namespace ContRepresentation
section GramWeakContainment
variable {𝕜 G V W U : Type*} [RCLike 𝕜] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
/-- **Gram-matrix weak containment** `π ≺ σ`: every finite Gram matrix of matrix coefficients of `π`
can be approximated uniformly on compact subsets of `G` by finite sums of Gram matrices of `σ`. -/
def IsGramWeaklyContained (π : ContRepresentation 𝕜 G V) (σ : ContRepresentation 𝕜 G W) : Prop :=
  ∀ (n : ℕ) (u : Fin n → V) ⦃K : Set G⦄, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (w : Fin n → Fin m → W), ∀ (i j : Fin n), ∀ g ∈ K,
      ‖⟪π g (u i), u j⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w i k), w j k⟫_𝕜‖ < ε

/-- Propositional unfolding of `ContRepresentation.IsGramWeaklyContained`. -/
theorem isGramWeaklyContained_def (π : ContRepresentation 𝕜 G V) (σ : ContRepresentation 𝕜 G W) :
    π.IsGramWeaklyContained σ =
      (∀ (n : ℕ) (u : Fin n → V) ⦃K : Set G⦄, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (w : Fin n → Fin m → W), ∀ (i j : Fin n), ∀ g ∈ K,
          ‖⟪π g (u i), u j⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w i k), w j k⟫_𝕜‖ < ε) := by rfl

/-- Logical characterization of `ContRepresentation.IsGramWeaklyContained`. -/
theorem isGramWeaklyContained_iff (π : ContRepresentation 𝕜 G V)
    (σ : ContRepresentation 𝕜 G W) :
    π.IsGramWeaklyContained σ ↔
      ∀ (n : ℕ) (u : Fin n → V) ⦃K : Set G⦄, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ (m : ℕ) (w : Fin n → Fin m → W), ∀ (i j : Fin n), ∀ g ∈ K,
          ‖⟪π g (u i), u j⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w i k), w j k⟫_𝕜‖ < ε := Iff.rfl

/-- Reflexivity of `IsGramWeaklyContained`. -/
theorem IsGramWeaklyContained.refl (π : ContRepresentation 𝕜 G V) :
    π.IsGramWeaklyContained π := fun _ u _ _ ε hε ↦
  ⟨1, fun i _ ↦ u i, fun i j g _ ↦ by simpa using hε⟩

/-- Transitivity of `IsGramWeaklyContained`. -/
theorem IsGramWeaklyContained.trans {π : ContRepresentation 𝕜 G V}
    {ρ : ContRepresentation 𝕜 G W} {σ : ContRepresentation 𝕜 G U}
    (h₁ : π.IsGramWeaklyContained ρ) (h₂ : ρ.IsGramWeaklyContained σ) :
    π.IsGramWeaklyContained σ := by
  intro n u K hK ε hε
  obtain ⟨m₁, x, hx⟩ := h₁ n u hK (ε / 2) (half_pos hε)
  by_cases hm₁ : m₁ = 0
  · subst hm₁; refine ⟨0, fun _ k ↦ Fin.elim0 k, fun i j g hg ↦ ?_⟩
    have h1 := hx i j g hg; simp at h1 ⊢; linarith
  · have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₁)
    let e₁ : Fin n × Fin m₁ ≃ Fin (n * m₁) := finProdFinEquiv
    obtain ⟨m₂, y, hy⟩ := h₂ (n * m₁)
      (fun p ↦ x (e₁.symm p).1 (e₁.symm p).2) hK (ε / (2 * m₁)) (by positivity)
    let eqv : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
    refine ⟨m₁ * m₂, fun i q ↦ y (e₁ (i, (eqv.symm q).1)) (eqv.symm q).2, fun i j g hg ↦ ?_⟩
    have hsum_eq : (∑ q : Fin (m₁ * m₂),
          ⟪σ g (y (e₁ (i, (eqv.symm q).1)) (eqv.symm q).2),
            y (e₁ (j, (eqv.symm q).1)) (eqv.symm q).2⟫_𝕜) =
        ∑ k₁ : Fin m₁, ∑ k₂ : Fin m₂,
          ⟪σ g (y (e₁ (i, k₁)) k₂), y (e₁ (j, k₁)) k₂⟫_𝕜 := by
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by
        rw [eqv.symm_apply_apply]
    rw [hsum_eq]
    have hdiff : ‖(∑ k₁ : Fin m₁, ⟪ρ g (x i k₁), x j k₁⟫_𝕜) -
        ∑ k₁ : Fin m₁, ∑ k₂ : Fin m₂,
          ⟪σ g (y (e₁ (i, k₁)) k₂), y (e₁ (j, k₁)) k₂⟫_𝕜‖ < ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ k₁ : Fin m₁, (⟪ρ g (x i k₁), x j k₁⟫_𝕜 -
            ∑ k₂ : Fin m₂, ⟪σ g (y (e₁ (i, k₁)) k₂), y (e₁ (j, k₁)) k₂⟫_𝕜)‖
          ≤ ∑ k₁ : Fin m₁, ‖⟪ρ g (x i k₁), x j k₁⟫_𝕜 -
              ∑ k₂ : Fin m₂, ⟪σ g (y (e₁ (i, k₁)) k₂), y (e₁ (j, k₁)) k₂⟫_𝕜‖ := norm_sum_le _ _
        _ < ∑ _k₁ : Fin m₁, ε / (2 * m₁) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp
              (Nat.pos_of_ne_zero hm₁))) fun k₁ _ ↦ by
                have hhy := hy (e₁ (i, k₁)) (e₁ (j, k₁)) g hg
                rwa [e₁.symm_apply_apply, e₁.symm_apply_apply] at hhy
        _ = ε / 2 := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, hm₁_pos.ne']
    calc ‖⟪π g (u i), u j⟫_𝕜 - ∑ k₁ : Fin m₁, ∑ k₂ : Fin m₂,
          ⟪σ g (y (e₁ (i, k₁)) k₂), y (e₁ (j, k₁)) k₂⟫_𝕜‖
        ≤ ‖⟪π g (u i), u j⟫_𝕜 - ∑ k₁ : Fin m₁, ⟪ρ g (x i k₁), x j k₁⟫_𝕜‖ +
            ‖(∑ k₁ : Fin m₁, ⟪ρ g (x i k₁), x j k₁⟫_𝕜) - ∑ k₁ : Fin m₁, ∑ k₂ : Fin m₂,
              ⟪σ g (y (e₁ (i, k₁)) k₂), y (e₁ (j, k₁)) k₂⟫_𝕜‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hx i j g hg) hdiff
      _ = ε := add_halves ε

/-- Any subrepresentation of `π` is Gram-weakly contained in `π`. -/
theorem isGramWeaklyContained_subrepresentation (π : ContRepresentation 𝕜 G V)
    (S : Submodule 𝕜 V) (hS : ∀ g, ∀ v ∈ S, π g v ∈ S) :
    (π.subrepresentation S hS).IsGramWeaklyContained π := fun _ u _ _ ε hε ↦
  ⟨1, fun i _ ↦ (u i : V), fun i j g _ ↦ by simpa using hε⟩

/-- Restricting along a continuous monoid homomorphism preserves `IsGramWeaklyContained`. -/
theorem IsGramWeaklyContained.restrict {H : Type*} [Monoid H] [TopologicalSpace H]
    {π : ContRepresentation 𝕜 G V} {σ : ContRepresentation 𝕜 G W}
    (h : π.IsGramWeaklyContained σ) {φ : H →* G} (hφ : Continuous φ) :
    (π.restrict φ).IsGramWeaklyContained (σ.restrict φ) := by
  intro n u K hK ε hε; obtain ⟨m, w, hw⟩ := h n u (hK.image hφ) ε hε
  exact ⟨m, w, fun i j x hx ↦ hw i j (φ x) ⟨x, hx, rfl⟩⟩

/-- Dense-range isometric intertwining invariance of `IsGramWeaklyContained` on the right. -/
theorem isGramWeaklyContained_iff_of_denseRange_isometry
    {π : ContRepresentation 𝕜 G V} {σ₀ : ContRepresentation 𝕜 G W} {σ : ContRepresentation 𝕜 G U}
    (hσ : σ.IsUnitary) (j : W →ₗᵢ[𝕜] U) (hdense : DenseRange j)
    (hinter : ∀ (g : G) (w : W), j (σ₀ g w) = σ g (j w)) :
    π.IsGramWeaklyContained σ₀ ↔ π.IsGramWeaklyContained σ := by
  refine ⟨fun h n u K hK ε hε ↦ ?_, fun h n u K hK ε hε ↦ ?_⟩
  · obtain ⟨m, w, hw⟩ := h n u hK ε hε
    refine ⟨m, fun i k ↦ j (w i k), fun i r g hg ↦ ?_⟩
    have heq : ∀ k : Fin m, ⟪σ g (j (w i k)), j (w r k)⟫_𝕜 = ⟪σ₀ g (w i k), w r k⟫_𝕜 := fun k ↦ by
      rw [← hinter g (w i k), j.inner_map_map]
    simp_rw [heq]; exact hw i r g hg
  · obtain ⟨m, z, hz⟩ := h n u hK (ε / 2) (half_pos hε)
    by_cases hm : m = 0
    · subst hm; refine ⟨0, fun _ k ↦ Fin.elim0 k, fun i r g hg ↦ ?_⟩
      have h1 := hz i r g hg; simp at h1 ⊢; linarith
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      let M : ℝ := 1 + ∑ i : Fin n, ∑ k : Fin m, ‖z i k‖
      have hM : 0 < M := by
        have : 0 ≤ ∑ i : Fin n, ∑ k : Fin m, ‖z i k‖ :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith
      let δ : ℝ := min 1 (ε / (4 * m * M))
      have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
      have hex : ∀ (i : Fin n) (k : Fin m), ∃ w : W, ‖z i k - j w‖ < δ := fun i k ↦ by
        simpa [dist_eq_norm] using Metric.mem_closure_range_iff.mp (hdense (z i k)) δ hδ
      choose w hw using hex
      refine ⟨m, w, fun i r g hg ↦ ?_⟩
      have hterm : ∀ k : Fin m,
          ‖⟪σ g (z i k), z r k⟫_𝕜 - ⟪σ₀ g (w i k), w r k⟫_𝕜‖ < ε / (2 * m) := fun k ↦ by
        have hid : ⟪σ₀ g (w i k), w r k⟫_𝕜 = ⟪σ g (j (w i k)), j (w r k)⟫_𝕜 := by
          rw [← hinter g (w i k), j.inner_map_map]
        rw [hid]
        have hsplit : ⟪σ g (z i k), z r k⟫_𝕜 - ⟪σ g (j (w i k)), j (w r k)⟫_𝕜 =
            ⟪σ g (z i k - j (w i k)), z r k⟫_𝕜 + ⟪σ g (j (w i k)), z r k - j (w r k)⟫_𝕜 := by
          rw [map_sub, inner_sub_left, inner_sub_right]; ring
        have hzr : ‖z r k‖ ≤ M - 1 :=
          (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
            ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ r)).trans (by linarith))
        have hjw : ‖j (w i k)‖ ≤ M := by
          have hzi : ‖z i k‖ ≤ M - 1 :=
            (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
              ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.mem_univ i)).trans (by linarith))
          have htri : ‖j (w i k)‖ ≤ ‖z i k‖ + ‖z i k - j (w i k)‖ := by
            simpa [sub_sub_cancel] using norm_sub_le (z i k) (z i k - j (w i k))
          linarith [hw i k, min_le_left 1 (ε / (4 * m * M))]
        calc ‖⟪σ g (z i k), z r k⟫_𝕜 - ⟪σ g (j (w i k)), j (w r k)⟫_𝕜‖
            ≤ ‖⟪σ g (z i k - j (w i k)), z r k⟫_𝕜‖ + ‖⟪σ g (j (w i k)), z r k - j (w r k)⟫_𝕜‖ := by
              rw [hsplit]; exact norm_add_le _ _
          _ ≤ ‖z i k - j (w i k)‖ * ‖z r k‖ + ‖j (w i k)‖ * ‖z r k - j (w r k)‖ := by
              gcongr
              · calc ‖⟪σ g (z i k - j (w i k)), z r k⟫_𝕜‖
                    ≤ ‖σ g (z i k - j (w i k))‖ * ‖z r k‖ := norm_inner_le_norm _ _
                  _ = ‖z i k - j (w i k)‖ * ‖z r k‖ := by rw [hσ.norm_map]
              · calc ‖⟪σ g (j (w i k)), z r k - j (w r k)⟫_𝕜‖
                    ≤ ‖σ g (j (w i k))‖ * ‖z r k - j (w r k)‖ := norm_inner_le_norm _ _
                  _ = ‖j (w i k)‖ * ‖z r k - j (w r k)‖ := by rw [hσ.norm_map]
          _ < δ * M + M * δ := by
              have h1 : ‖z i k - j (w i k)‖ * ‖z r k‖ < δ * M :=
                (mul_le_mul (hw i k).le hzr (norm_nonneg _) hδ.le).trans_lt (by linarith)
              have h2 : ‖j (w i k)‖ * ‖z r k - j (w r k)‖ ≤ M * δ :=
                mul_le_mul hjw (hw r k).le (norm_nonneg _) hM.le
              linarith
          _ ≤ 2 * M * (ε / (4 * m * M)) := by nlinarith [min_le_right 1 (ε / (4 * m * M))]
          _ = ε / (2 * m) := by field_simp [hm_pos.ne', hM.ne']; ring
      have hsum : ‖(∑ k : Fin m, ⟪σ g (z i k), z r k⟫_𝕜) -
          ∑ k : Fin m, ⟪σ₀ g (w i k), w r k⟫_𝕜‖ < ε / 2 := by
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ k : Fin m, (⟪σ g (z i k), z r k⟫_𝕜 - ⟪σ₀ g (w i k), w r k⟫_𝕜)‖
            ≤ ∑ k : Fin m, ‖⟪σ g (z i k), z r k⟫_𝕜 - ⟪σ₀ g (w i k), w r k⟫_𝕜‖ := norm_sum_le _ _
          _ < ∑ _k : Fin m, ε / (2 * m) := Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)))
              fun k _ ↦ hterm k
          _ = ε / 2 := by simp [div_eq_mul_inv, mul_comm, mul_left_comm, hm_pos.ne']
      calc ‖⟪π g (u i), u r⟫_𝕜 - ∑ k : Fin m, ⟪σ₀ g (w i k), w r k⟫_𝕜‖
          ≤ ‖⟪π g (u i), u r⟫_𝕜 - ∑ k : Fin m, ⟪σ g (z i k), z r k⟫_𝕜‖ +
              ‖(∑ k : Fin m, ⟪σ g (z i k), z r k⟫_𝕜) - ∑ k : Fin m, ⟪σ₀ g (w i k), w r k⟫_𝕜‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hz i r g hg) hsum
        _ = ε := add_halves ε

/-- If `1_G ≺ ρ` for a unitary representation `ρ`, then `ρ` has almost invariant vectors. -/
theorem IsUnitary.hasAlmostInvariantVectors_of_trivial_isGramWeaklyContained
    {ρ : ContRepresentation 𝕜 G V} (hρ : ρ.IsUnitary)
    (htriv : (trivial 𝕜 G 𝕜).IsGramWeaklyContained ρ) : ρ.HasAlmostInvariantVectors := by
  rw [hasAlmostInvariantVectors_def]; intro F ε hε
  have hcard : (0 : ℝ) < (F.card : ℝ) + 1 := by positivity
  let δ : ℝ := min (1 / 2) (ε ^ 2 / (8 * ((F.card : ℝ) + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hK : IsCompact ((F : Set G) ∪ {1}) := F.finite_toSet.isCompact.union isCompact_singleton
  obtain ⟨m, w, hw⟩ := htriv 1 (fun _ ↦ (1 : 𝕜)) hK δ hδ
  have h1 : ‖(1 : 𝕜) - ∑ k : Fin m, ⟪w 0 k, w 0 k⟫_𝕜‖ < δ := by simpa using hw 0 0 1 (Or.inr rfl)
  have hre_le : ∀ z : 𝕜, |RCLike.re z| ≤ ‖z‖ := RCLike.abs_re_le_norm
  have hsum_norm : 1 - δ < ∑ k : Fin m, ‖w 0 k‖ ^ 2 ∧ ∑ k : Fin m, ‖w 0 k‖ ^ 2 < 1 + δ := by
    have habs : |1 - ∑ k : Fin m, ‖w 0 k‖ ^ 2| < δ := by
      have hre : RCLike.re ((1 : 𝕜) - ∑ k : Fin m, ⟪w 0 k, w 0 k⟫_𝕜) =
          1 - ∑ k : Fin m, ‖w 0 k‖ ^ 2 := by simp
      exact hre ▸ (hre_le _).trans_lt h1
    rw [abs_lt] at habs; constructor <;> linarith
  have hdisp_g : ∀ g ∈ F, ∑ k : Fin m, ‖ρ g (w 0 k) - w 0 k‖ ^ 2 < 4 * δ := fun g hg ↦ by
    have hg_approx : ‖(1 : 𝕜) - ∑ k : Fin m, ⟪ρ g (w 0 k), w 0 k⟫_𝕜‖ < δ := by
      simpa using hw 0 0 g (Or.inl hg)
    have hre_g : 1 - δ < ∑ k : Fin m, RCLike.re ⟪ρ g (w 0 k), w 0 k⟫_𝕜 := by
      have habs : |1 - ∑ k : Fin m, RCLike.re ⟪ρ g (w 0 k), w 0 k⟫_𝕜| < δ := by
        have hre : RCLike.re ((1 : 𝕜) - ∑ k : Fin m, ⟪ρ g (w 0 k), w 0 k⟫_𝕜) =
            1 - ∑ k : Fin m, RCLike.re ⟪ρ g (w 0 k), w 0 k⟫_𝕜 := by simp
        exact hre ▸ (hre_le _).trans_lt hg_approx
      rw [abs_lt] at habs; linarith
    have hid : (∑ k : Fin m, ‖ρ g (w 0 k) - w 0 k‖ ^ 2) =
        2 * (∑ k : Fin m, ‖w 0 k‖ ^ 2) - 2 * ∑ k : Fin m, RCLike.re ⟪ρ g (w 0 k), w 0 k⟫_𝕜 := by
      simp_rw [hρ.norm_sub_sq_eq]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [hsum_norm.2]
  have htot : (∑ k : Fin m, ∑ g ∈ F, ‖ρ g (w 0 k) - w 0 k‖ ^ 2) <
      ∑ k : Fin m, ε ^ 2 * ‖w 0 k‖ ^ 2 := by
    rw [Finset.sum_comm, ← Finset.mul_sum]
    have h1_bound : (∑ g ∈ F, ∑ k : Fin m, ‖ρ g (w 0 k) - w 0 k‖ ^ 2) ≤ (F.card : ℝ) * (4 * δ) :=
      calc (∑ g ∈ F, ∑ k : Fin m, ‖ρ g (w 0 k) - w 0 k‖ ^ 2)
          ≤ ∑ _g ∈ F, 4 * δ := Finset.sum_le_sum fun g hg ↦ (hdisp_g g hg).le
        _ = (F.card : ℝ) * (4 * δ) := by simp
    have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ ε ^ 2 / (8 * ((F.card : ℝ) + 1)) := min_le_right _ _
    have h2_bound : (F.card : ℝ) * (4 * δ) < ε ^ 2 * (1 - δ) := by
      have hle : (F.card : ℝ) * (4 * δ) ≤
          (F.card : ℝ) * (4 * (ε ^ 2 / (8 * ((F.card : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have hstrict : (F.card : ℝ) * (4 * (ε ^ 2 / (8 * ((F.card : ℝ) + 1)))) < ε ^ 2 / 2 := by
        rw [show (F.card : ℝ) * (4 * (ε ^ 2 / (8 * ((F.card : ℝ) + 1)))) =
          (ε ^ 2 / 2) * ((F.card : ℝ) / ((F.card : ℝ) + 1)) by field_simp [hcard.ne']; ring]
        exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hcard).mpr (by linarith))
      have hhalf : ε ^ 2 / 2 ≤ ε ^ 2 * (1 - δ) := by nlinarith [sq_pos_of_pos hε]
      linarith
    exact (h1_bound.trans_lt h2_bound).trans (mul_lt_mul_of_pos_left hsum_norm.1 (sq_pos_of_pos hε))
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_of_sum_lt htot
  have hwk : w 0 k ≠ 0 := fun h0 ↦ by simp [h0] at hk
  refine ⟨(‖w 0 k‖⁻¹ : 𝕜) • w 0 k, norm_smul_inv_norm hwk, fun g hg ↦ ?_⟩
  rw [map_smul, ← smul_sub, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_lt_iff₀ (norm_pos_iff.mpr hwk)]
  have hsingle : ‖ρ g (w 0 k) - w 0 k‖ ^ 2 < (‖w 0 k‖ * ε) ^ 2 := by
    rw [mul_pow, mul_comm (‖w 0 k‖ ^ 2)]
    exact (Finset.single_le_sum (fun x _ ↦ sq_nonneg ‖ρ x (w 0 k) - w 0 k‖) hg).trans_lt hk
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsingle

/-- Compact-subset almost-invariant unit vectors imply `1_G ≺ ρ`. -/
theorem trivial_isGramWeaklyContained_of_compact_almostInvariant {ρ : ContRepresentation 𝕜 G V}
    (hc : ∀ ⦃K : Set G⦄, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ v : V, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖ρ g v - v‖ < ε) :
    (trivial 𝕜 G 𝕜).IsGramWeaklyContained ρ := by
  intro n u K hK ε hε
  let M : ℝ := 1 + ∑ i : Fin n, ‖u i‖ ^ 2
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin n, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  obtain ⟨v, hv1, hKv⟩ := hc hK (ε / M) (div_pos hε hM)
  refine ⟨1, fun i _ ↦ (u i) • v, fun i j g hg ↦ ?_⟩
  have hid : ⟪trivial 𝕜 G 𝕜 g (u i), u j⟫_𝕜 - ∑ _k : Fin 1, ⟪ρ g ((u i) • v), (u j) • v⟫_𝕜 =
      (star (u i) * u j) * ((1 : 𝕜) - ⟪ρ g v, v⟫_𝕜) := by
    simp [inner_smul_left, inner_smul_right]; ring
  have hdiff : ‖(1 : 𝕜) - ⟪ρ g v, v⟫_𝕜‖ < ε / M := by
    have hv_self : (1 : 𝕜) = ⟪v, v⟫_𝕜 := by rw [inner_self_eq_norm_sq_to_K, hv1]; simp
    rw [hv_self, ← inner_sub_left]
    calc ‖⟪v - ρ g v, v⟫_𝕜‖ ≤ ‖v - ρ g v‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖ρ g v - v‖ := by rw [hv1, mul_one, norm_sub_rev]
      _ < ε / M := hKv g hg
  rw [hid, norm_mul]
  calc ‖star (u i) * u j‖ * ‖(1 : 𝕜) - ⟪ρ g v, v⟫_𝕜‖
      ≤ M * ‖(1 : 𝕜) - ⟪ρ g v, v⟫_𝕜‖ :=
        mul_le_mul_of_nonneg_right (norm_star_mul_le_one_add_sum_sq u i j) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdiff hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Under `[DiscreteTopology G]`, a unitary representation `ρ` Gram-weakly contains the trivial
representation if and only if `ρ` has almost invariant vectors. -/
theorem IsUnitary.trivial_isGramWeaklyContained_iff_hasAlmostInvariantVectors [DiscreteTopology G]
    {ρ : ContRepresentation 𝕜 G V} (hρ : ρ.IsUnitary) :
    (trivial 𝕜 G 𝕜).IsGramWeaklyContained ρ ↔ ρ.HasAlmostInvariantVectors := by
  refine ⟨hρ.hasAlmostInvariantVectors_of_trivial_isGramWeaklyContained, fun haiv ↦
    trivial_isGramWeaklyContained_of_compact_almostInvariant fun K hK ε hε ↦ ?_⟩
  classical
  obtain ⟨v, hv1, hvF⟩ :=
    (hasAlmostInvariantVectors_def ρ).mp haiv hK.finite_of_discrete.toFinset ε hε
  exact ⟨v, hv1, fun g hg ↦ hvF g (hK.finite_of_discrete.mem_toFinset.mpr hg)⟩
end GramWeakContainment
/-- Every representation of a discrete topological monoid is strongly continuous. -/
theorem isJointlyContinuous_of_discrete {R G E : Type*} [Ring R] [Monoid G] [TopologicalSpace G]
    [DiscreteTopology G] [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module R E] (π : ContRepresentation R G E) : π.IsJointlyContinuous :=
  isJointlyContinuous_iff.mpr (continuous_prod_of_discrete_left.mpr fun g ↦ (π g).continuous)

/-- The trivial representation is Gram-weakly contained in the left regular representation of
`Multiplicative ℤ` for counting measure, but not in `expAddCharRep 1`. -/
theorem trivial_isGramWeaklyContained_count_int_and_not_expAddCharRep :
    (trivial ℂ (Multiplicative ℤ) ℂ).IsGramWeaklyContained
        ((Measure.count : Measure (Multiplicative ℤ)).leftRegular ℂ ℂ 2) ∧
      ¬ (trivial ℂ (Multiplicative ℝ) ℂ).IsGramWeaklyContained (expAddCharRep 1) := by
  refine ⟨((Measure.isUnitary_leftRegular (𝕜 := ℂ) (E := ℂ)
      (Measure.count : Measure (Multiplicative ℤ)))
      |>.trivial_isGramWeaklyContained_iff_hasAlmostInvariantVectors).mpr
        (Measure.hasAlmostInvariantVectors_count_leftRegular
          TauCeti.hasFoelnerSets_multiplicative_int), fun h ↦ ?_⟩
  exact expAddCharRep_one_spectralGap_obstruction.2.1
    ((isUnitary_expAddCharRep 1).hasAlmostInvariantVectors_of_trivial_isGramWeaklyContained h)

/-- A representation `π` of `Γ ≤ G` is *weakly contained in a restriction from `G`* if `π` is
Gram-weakly contained in `σ.restrict Γ.subtype` for some strongly continuous unitary representation
`σ` of `G` on a complete complex Hilbert space. -/
def IsWeaklyContainedInRestriction (G : Type u) [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ Γ V) : Prop :=
  ¬ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (σ : ContRepresentation ℂ G W), σ.IsUnitary → σ.IsJointlyContinuous →
      ¬ π.IsGramWeaklyContained (σ.restrict Γ.subtype)

/-- Propositional unfolding of `ContRepresentation.IsWeaklyContainedInRestriction`. -/
theorem isWeaklyContainedInRestriction_def (G : Type u) [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ Γ V) :
    π.IsWeaklyContainedInRestriction G =
      (¬ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
        (σ : ContRepresentation ℂ G W), σ.IsUnitary → σ.IsJointlyContinuous →
          ¬ π.IsGramWeaklyContained (σ.restrict Γ.subtype)) := by rfl

/-- Logical characterization of `ContRepresentation.IsWeaklyContainedInRestriction`. -/
theorem isWeaklyContainedInRestriction_iff (G : Type u) [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : ContRepresentation ℂ Γ V) :
    π.IsWeaklyContainedInRestriction G ↔
      ¬ ∀ (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
        (σ : ContRepresentation ℂ G W), σ.IsUnitary → σ.IsJointlyContinuous →
          ¬ π.IsGramWeaklyContained (σ.restrict Γ.subtype) := Iff.rfl

/-- Witness `π.IsWeaklyContainedInRestriction G` via a strongly continuous unitary `σ` on `G`. -/
theorem IsWeaklyContainedInRestriction.of_restrict {G : Type u} [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {π : ContRepresentation ℂ Γ V} {σ : ContRepresentation ℂ G W}
    (hσu : σ.IsUnitary) (hσc : σ.IsJointlyContinuous)
    (hwc : π.IsGramWeaklyContained (σ.restrict Γ.subtype)) :
    π.IsWeaklyContainedInRestriction G := fun hall ↦ hall W σ hσu hσc hwc
end ContRepresentation

namespace OrthonormalBasis
section ConjugateWeakContainment
variable {𝕜 ι G V W : Type*} [RCLike 𝕜] [Fintype ι] [Monoid G] [TopologicalSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  (e : OrthonormalBasis ι 𝕜 V)
private def invConjugateSubrep {π : ContRepresentation 𝕜 G V}
    (U : Subrepresentation (e.conjugate π).toRepresentation) :
    Subrepresentation π.toRepresentation where
  toSubmodule :=
    { carrier := {v : V | e.conjugation v ∈ U.toSubmodule}
      add_mem' {a b} ha hb := by
        change e.conjugation (a + b) ∈ U.toSubmodule; rw [map_add]; exact add_mem ha hb
      zero_mem' := by
        change e.conjugation 0 ∈ U.toSubmodule; rw [map_zero]; exact U.toSubmodule.zero_mem
      smul_mem' c {v} hv := by
        change e.conjugation (c • v) ∈ U.toSubmodule
        rw [map_smulₛₗ]; exact U.toSubmodule.smul_mem (starRingEnd 𝕜 c) hv }
  apply_mem_toSubmodule g v hv := by
    change e.conjugation (π g v) ∈ U.toSubmodule
    have hmem := U.apply_mem_toSubmodule g (hv : e.conjugation v ∈ U.toSubmodule)
    change e.conjugate π g (e.conjugation v) ∈ U.toSubmodule at hmem
    rwa [e.conjugate_apply, e.conjCLM_apply, e.conjugation_conjugation] at hmem

omit [TopologicalSpace G] in
/-- `e.conjugate π` is algebraically irreducible if and only if `π` is irreducible. -/
theorem isIrreducible_conjugate_iff {π : ContRepresentation 𝕜 G V} :
    (e.conjugate π).toRepresentation.IsIrreducible ↔ π.toRepresentation.IsIrreducible := by
  have imp : ∀ {ρ : ContRepresentation 𝕜 G V}, ρ.toRepresentation.IsIrreducible →
      (e.conjugate ρ).toRepresentation.IsIrreducible := fun {ρ} hρ ↦ by
    have : IsSimpleOrder (Subrepresentation ρ.toRepresentation) := hρ
    have hnt : Nontrivial (Subrepresentation (e.conjugate ρ).toRepresentation) :=
      ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (α := Subrepresentation ρ.toRepresentation) <|
        Subrepresentation.ext <| Submodule.ext fun x ↦
          ⟨fun hx ↦ hx.symm ▸ (⊤ : Submodule 𝕜 V).zero_mem, fun _ ↦ by
            have hx : e.conjugation x ∈
                (⊤ : Subrepresentation (e.conjugate ρ).toRepresentation).toSubmodule :=
              Submodule.mem_top
            rw [← h] at hx; have h0 : e.conjugation x = 0 := hx
            rw [← e.conjugation_conjugation x, h0, map_zero]; exact Submodule.zero_mem _⟩⟩⟩
    refine { toNontrivial := hnt, eq_bot_or_eq_top := fun U ↦ ?_ }
    rcases eq_bot_or_eq_top (invConjugateSubrep e U) with hbot | htop
    · left; refine Subrepresentation.ext (Submodule.ext fun x ↦
        ⟨fun hx ↦ ?_, fun hx ↦ hx.symm ▸ U.toSubmodule.zero_mem⟩)
      have hx' : e.conjugation x ∈ (invConjugateSubrep e U).toSubmodule := by
        change e.conjugation (e.conjugation x) ∈ U.toSubmodule; rwa [e.conjugation_conjugation]
      rw [hbot] at hx'; have h0 : e.conjugation x = 0 := hx'
      rw [← e.conjugation_conjugation x, h0, map_zero]; exact Submodule.zero_mem _
    · right; refine Subrepresentation.ext (Submodule.ext fun x ↦
        ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩)
      have hx' : e.conjugation x ∈ (invConjugateSubrep e U).toSubmodule := by
        rw [htop]; exact Submodule.mem_top
      change e.conjugation (e.conjugation x) ∈ U.toSubmodule at hx'
      rwa [e.conjugation_conjugation] at hx'
  exact ⟨fun h ↦ e.conjugate_conjugate π ▸ imp h, imp⟩

/-- **Contragredient trace-tensor weak containment (`1 ≤ π̄ ⊗ π` and `π ≺ σ ⟹ 1 ≺ π̄ ⊗ σ`).** -/
theorem trivial_isGramWeaklyContained_conjugate_tprod [Nonempty ι]
    {π : ContRepresentation 𝕜 G V} {σ : ContRepresentation 𝕜 G W}
    (hπ : π.IsUnitary) (hwc : π.IsGramWeaklyContained σ) :
    (ContRepresentation.trivial 𝕜 G 𝕜).IsGramWeaklyContained ((e.conjugate π).tprod σ) := by
  intro n u K hK ε hε
  let d : ℕ := Fintype.card ι
  have hd : 0 < d := Fintype.card_pos
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  let idx : Fin d ≃ ι := (Fintype.equivFin ι).symm
  let M : ℝ := 1 + ∑ a : Fin n, ‖u a‖ ^ 2
  have hM : 0 < M := by
    have : 0 ≤ ∑ a : Fin n, ‖u a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  obtain ⟨m, w, hw⟩ := hwc d (fun r ↦ e (idx r)) hK (ε / (M * d)) (by positivity)
  let c : 𝕜 := (((d : ℝ).sqrt)⁻¹ : ℝ)
  let η : Fin n → Fin m → V ⊗[𝕜] W := fun a k ↦ (u a * c) • ∑ r : Fin d, e (idx r) ⊗ₜ[𝕜] w r k
  refine ⟨m, η, fun a b g hg ↦ ?_⟩
  have hc_mul : (starRingEnd 𝕜) c * c = (d : 𝕜)⁻¹ := by
    dsimp [c]
    rw [RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hdR.le,
      RCLike.ofReal_inv, RCLike.ofReal_natCast]
  have htrace : ∀ x : G, (∑ r : Fin d, ∑ s : Fin d,
      ⟪e.conjugate π x (e (idx r)), e (idx s)⟫_𝕜 * ⟪π x (e (idx r)), e (idx s)⟫_𝕜) = (d : 𝕜) :=
    fun x ↦ by
      have hz : (∑ r : Fin d, e (idx r) ⊗ₜ[𝕜] e (idx r)) = e.canonicalInvariantTensor :=
        (Equiv.sum_comp idx (fun i : ι ↦ e i ⊗ₜ[𝕜] e i)).trans e.canonicalInvariantTensor_def.symm
      have hin : ⟪((e.conjugate π).tprod π) x (∑ r : Fin d, e (idx r) ⊗ₜ[𝕜] e (idx r)),
          ∑ s : Fin d, e (idx s) ⊗ₜ[𝕜] e (idx s)⟫_𝕜 = (d : 𝕜) := by
        rw [hz, (e.canonicalInvariantTensor_mem_invariants_conjugate_tprod hπ) x,
          e.inner_canonicalInvariantTensor_self]
      rw [← hin, ContRepresentation.tprod_apply, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [TensorProduct.mapL_tmul, TensorProduct.inner_tmul]
  have hη_sum : (∑ k : Fin m, ⟪((e.conjugate π).tprod σ) g (η a k), η b k⟫_𝕜) =
      ((star (u a) * u b) * (d : 𝕜)⁻¹) * ∑ r : Fin d, ∑ s : Fin d,
        ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 * ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜 := by
    have hterm : ∀ k : Fin m, ⟪((e.conjugate π).tprod σ) g (η a k), η b k⟫_𝕜 =
        ((star (u a) * u b) * (d : 𝕜)⁻¹) * ∑ r : Fin d, ∑ s : Fin d,
          ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 * ⟪σ g (w r k), w s k⟫_𝕜 := fun k ↦ by
      dsimp [η]
      rw [map_smul, inner_smul_left, inner_smul_right, map_mul,
        show (starRingEnd 𝕜) (u a) * (starRingEnd 𝕜) c * (u b * c *
            ⟪((e.conjugate π).tprod σ) g (∑ r, e (idx r) ⊗ₜ[𝕜] w r k),
              ∑ r, e (idx r) ⊗ₜ[𝕜] w r k⟫_𝕜) =
          (((starRingEnd 𝕜) (u a) * u b) * ((starRingEnd 𝕜) c * c)) *
            ⟪((e.conjugate π).tprod σ) g (∑ r, e (idx r) ⊗ₜ[𝕜] w r k),
              ∑ r, e (idx r) ⊗ₜ[𝕜] w r k⟫_𝕜 by ring,
        hc_mul, ← RCLike.star_def]
      congr 1; rw [ContRepresentation.tprod_apply, map_sum, sum_inner]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [TensorProduct.mapL_tmul, TensorProduct.inner_tmul]
    simp_rw [hterm, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  have hid : ⟪ContRepresentation.trivial 𝕜 G 𝕜 g (u a), u b⟫_𝕜 -
      (∑ k : Fin m, ⟪((e.conjugate π).tprod σ) g (η a k), η b k⟫_𝕜) =
      (star (u a) * u b) * ((d : 𝕜)⁻¹ * ∑ r : Fin d, ∑ s : Fin d,
        ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
          (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)) := by
    have hd0 : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h1 : ⟪ContRepresentation.trivial 𝕜 G 𝕜 g (u a), u b⟫_𝕜 =
        ((star (u a) * u b) * (d : 𝕜)⁻¹) * ∑ r : Fin d, ∑ s : Fin d,
          ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 * ⟪π g (e (idx r)), e (idx s)⟫_𝕜 := by
      rw [htrace g, mul_assoc, inv_mul_cancel₀ hd0, mul_one]; simp; ring
    rw [h1, hη_sum, ← mul_sub, mul_assoc, ← Finset.sum_sub_distrib]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ (mul_sub _ _ _).symm
  have hdouble_lt : ‖(d : 𝕜)⁻¹ * ∑ r : Fin d, ∑ s : Fin d,
      ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
        (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖ < ε / M := by
    rw [norm_mul, norm_inv, RCLike.norm_natCast]
    have hinner_le : ∀ r s : Fin d, ‖⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜‖ ≤ 1 := fun r s ↦
      calc ‖⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜‖
          ≤ ‖e.conjugate π g (e (idx r))‖ * ‖e (idx s)‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [(e.isUnitary_conjugate hπ).norm_map, e.norm_eq_one, e.norm_eq_one, mul_one]
    have hsum_lt : ‖∑ r : Fin d, ∑ s : Fin d,
        ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
          (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖ <
        (d : ℝ) * ((d : ℝ) * (ε / (M * d))) :=
      calc ‖∑ r : Fin d, ∑ s : Fin d,
            ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
              (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖
          ≤ ∑ r : Fin d, ‖∑ s : Fin d,
              ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
                (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖ :=
            norm_sum_le _ _
        _ < ∑ _r : Fin d, (d : ℝ) * (ε / (M * d)) :=
            Finset.sum_lt_sum_of_nonempty hne_fin fun r _ ↦
              calc ‖∑ s : Fin d,
                    ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
                      (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖
                  ≤ ∑ s : Fin d, ‖⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
                      (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖ :=
                    norm_sum_le _ _
                _ < ∑ _s : Fin d, ε / (M * d) :=
                    Finset.sum_lt_sum_of_nonempty hne_fin fun s _ ↦ by
                      rw [norm_mul]
                      calc ‖⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜‖ *
                            ‖⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜‖
                          ≤ 1 * ‖⟪π g (e (idx r)), e (idx s)⟫_𝕜 -
                              ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜‖ :=
                            mul_le_mul_of_nonneg_right (hinner_le r s) (norm_nonneg _)
                        _ < ε / (M * d) := by rw [one_mul]; exact hw r s g hg
                _ = (d : ℝ) * (ε / (M * d)) := by simp
        _ = (d : ℝ) * ((d : ℝ) * (ε / (M * d))) := by simp
    calc (d : ℝ)⁻¹ * ‖∑ r : Fin d, ∑ s : Fin d,
          ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
            (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖
        < (d : ℝ)⁻¹ * ((d : ℝ) * ((d : ℝ) * (ε / (M * d)))) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hdR)
      _ = ε / M := by field_simp [hdR.ne', hM.ne']
  rw [hid, norm_mul]
  calc ‖star (u a) * u b‖ * ‖(d : 𝕜)⁻¹ * ∑ r : Fin d, ∑ s : Fin d,
        ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
          (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖
      ≤ M * ‖(d : 𝕜)⁻¹ * ∑ r : Fin d, ∑ s : Fin d,
          ⟪e.conjugate π g (e (idx r)), e (idx s)⟫_𝕜 *
            (⟪π g (e (idx r)), e (idx s)⟫_𝕜 - ∑ k : Fin m, ⟪σ g (w r k), w s k⟫_𝕜)‖ :=
        mul_le_mul_of_nonneg_right (norm_star_mul_le_one_add_sum_sq u a b) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdouble_lt hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

end ConjugateWeakContainment

end OrthonormalBasis

namespace ContRepresentation.IsUnitary

/-- **Mackey identity-coset embedding.** Every unitary representation `τ` of a subgroup `N ≤ G` is
Gram-weakly contained in `(finiteIndexInd N hτ).restrict N.subtype`. -/
theorem isGramWeaklyContained_restrict_finiteIndexInd {𝕜 G H : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (N : Subgroup G)
    {τ : ContRepresentation 𝕜 N H} (hτ : τ.IsUnitary) :
    τ.IsGramWeaklyContained ((finiteIndexInd N hτ).restrict N.subtype) := by
  classical
  let q₀ : G ⧸ N := ((1 : G) : G ⧸ N)
  have hmem₀ : N.cosetRep q₀ ∈ N := by simpa using QuotientGroup.eq.mp (N.mk_cosetRep q₀).symm
  let n₀ : N := ⟨N.cosetRep q₀, hmem₀⟩
  let embed : H → lp (fun _ : G ⧸ N ↦ H) 2 := fun v ↦ lp.single 2 q₀ (τ n₀⁻¹ v)
  have hsmul_q₀ : ∀ x : N, (x : G) • q₀ = q₀ := fun x ↦ by
    change (((x : G) * (1 : G) : G) : G ⧸ N) = ((1 : G) : G ⧸ N)
    exact QuotientGroup.eq.mpr (by simp)
  have hcocycle_q₀ : ∀ x : N, N.schreierCocycle (x : G) q₀ = n₀⁻¹ * x * n₀ := fun x ↦ by
    ext; have hmul := N.cosetRep_mul_schreierCocycle (x : G) q₀
    rw [show (x : G)⁻¹ • q₀ = q₀ from hsmul_q₀ x⁻¹] at hmul
    change (n₀ : G) * (N.schreierCocycle (x : G) q₀ : G) = (x : G) * (n₀ : G) at hmul
    calc (N.schreierCocycle (x : G) q₀ : G)
        = (n₀ : G)⁻¹ * ((n₀ : G) * (N.schreierCocycle (x : G) q₀ : G)) := by group
      _ = (n₀ : G)⁻¹ * ((x : G) * (n₀ : G)) := by rw [hmul]
      _ = ((n₀⁻¹ * x * n₀ : N) : G) := by simp [mul_assoc]
  have hinter : ∀ (x : N) (v : H), finiteIndexInd N hτ (x : G) (embed v) = embed (τ x v) :=
    fun x v ↦ by
      have hcancel : τ n₀ (τ n₀⁻¹ v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      dsimp [embed]
      rw [finiteIndexInd_single, hsmul_q₀ x, hcocycle_q₀ x, mul_assoc, map_mul, mul_apply_eq_comp,
        map_mul, mul_apply_eq_comp, hcancel]
  intro m u _ _ ε hε
  refine ⟨1, fun i _ ↦ embed (u i), fun i j x _ ↦ ?_⟩
  have heq : ⟪finiteIndexInd N hτ (x : G) (embed (u i)), embed (u j)⟫_𝕜 = ⟪τ x (u i), u j⟫_𝕜 := by
    rw [hinter x (u i)]; dsimp [embed]
    rw [lp.inner_single_left, lp.single_apply_self, hτ.inner_map_map]
  rw [Fin.sum_univ_one, restrict_apply, Subgroup.coe_subtype, heq, sub_self, norm_zero]; exact hε

/-- **Unconditional Bekka–Valette Steps 1–3 reduction** onto `EuclideanSpace ℂ (Fin d)`. -/
theorem exists_contragredient_gap_and_tprod_weaklyContained_of_isGramWeaklyContained
    {G V₀ W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V₀]
    [InnerProductSpace ℂ V₀] [FiniteDimensional ℂ V₀] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {Γ : Subgroup G} {π₀ : ContRepresentation ℂ Γ V₀}
    {σ : ContRepresentation ℂ G W} (hπ₀ : π₀.IsUnitary) (hnt : ∃ γ : Γ, π₀ γ ≠ 1)
    (hwc : π₀.IsGramWeaklyContained (σ.restrict Γ.subtype)) :
    ∃ (d : ℕ) (π' : ContRepresentation ℂ Γ (EuclideanSpace ℂ (Fin d))),
      0 < d ∧ π'.IsUnitary ∧ π'.toRepresentation.IsIrreducible ∧ π'.invariants = ⊥ ∧
        π'.HasSpectralGap ∧ (ContRepresentation.trivial ℂ Γ ℂ).IsGramWeaklyContained
          (π'.tprod (σ.restrict Γ.subtype)) := by
  obtain ⟨τ, hirr, hbot⟩ := hπ₀.exists_irreducible_subrepresentation_invariants_eq_bot hnt
  let π_τ := π₀.subrepresentation τ.toSubmodule fun g _ hv ↦ τ.apply_mem_toSubmodule g hv
  have hπ_τ : π_τ.IsUnitary := hπ₀.subrepresentation _
  have hirr_τ : π_τ.toRepresentation.IsIrreducible := by
    rwa [← τ.toRepresentation_subrepresentation_toSubmodule] at hirr
  have : Nontrivial τ.toSubmodule := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : IsSimpleOrder (Subrepresentation τ.toRepresentation) := hirr
    exact bot_ne_top (α := Subrepresentation τ.toRepresentation)
      (Subrepresentation.ext (Submodule.ext fun x ↦ ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩))
  let d : ℕ := Module.finrank ℂ τ.toSubmodule
  have hd : 0 < d := Module.finrank_pos
  let iso : τ.toSubmodule ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
    (stdOrthonormalBasis ℂ τ.toSubmodule).repr
  let π₁ := ContinuousLinearEquiv.congr iso.toContinuousLinearEquiv π_τ
  have hπ₁ : π₁.IsUnitary := hπ_τ.congr iso
  have hπ₁_irr : π₁.toRepresentation.IsIrreducible :=
    ContinuousLinearEquiv.isIrreducible_congr iso.toContinuousLinearEquiv hirr_τ
  have hπ₁_inv : π₁.invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hx' : iso.symm x ∈ π_τ.invariants := (mem_invariants _).mpr fun g ↦
      iso.injective (by simpa [π₁] using hx g)
    rw [hbot, Submodule.mem_bot] at hx'; exact iso.symm.injective (by simpa using hx')
  have hπ₁_wc : π₁.IsGramWeaklyContained (σ.restrict Γ.subtype) := by
    have hiso_wc : π₁.IsGramWeaklyContained π_τ := fun n u _ _ ε hε ↦
      ⟨1, fun i _ ↦ iso.symm (u i), fun i j g _ ↦ by
        have heq : ⟪π_τ g (iso.symm (u i)), iso.symm (u j)⟫_ℂ = ⟪π₁ g (u i), u j⟫_ℂ := by
          rw [← iso.inner_map_map]; simp [π₁]
        simpa [heq] using hε⟩
    exact hiso_wc.trans ((isGramWeaklyContained_subrepresentation π₀ τ.toSubmodule
      (fun g _ hv ↦ τ.apply_mem_toSubmodule g hv)).trans hwc)
  let ed : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℂ
  let π' := ed.conjugate π₁
  have hπ' : π'.IsUnitary := ed.isUnitary_conjugate hπ₁
  have hπ'_inv : π'.invariants = ⊥ := (ed.invariants_conjugate_eq_bot_iff π₁).mpr hπ₁_inv
  have hπ'_gap : π'.HasSpectralGap :=
    (hπ'.hasSpectralGap_iff_not_hasAlmostInvariantVectors_of_invariants_eq_bot hπ'_inv).mpr
      (ed.not_hasAlmostInvariantVectors_conjugate_of_invariants_eq_bot hπ₁_inv)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  exact ⟨d, π', hd, hπ', ed.isIrreducible_conjugate_iff.mpr hπ₁_irr, hπ'_inv, hπ'_gap,
    ed.trivial_isGramWeaklyContained_conjugate_tprod hπ₁ hπ₁_wc⟩
end ContRepresentation.IsUnitary

namespace TopologicalGroup
/-- The unitary restriction map `Res^G_Γ` has **non-dense image** in the Fell topology
(`Bekka–Valette`, 1995) if `Γ` admits a strongly continuous unitary representation `π` on a complete
complex Hilbert space that is not weakly contained in any restriction from `G`. -/
def HasNonDenseUnitaryRestriction (G : Type u) [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) : Prop :=
  ¬ ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : ContRepresentation ℂ Γ V), π.IsUnitary → π.IsJointlyContinuous →
      π.IsWeaklyContainedInRestriction G

/-- Propositional unfolding of `TopologicalGroup.HasNonDenseUnitaryRestriction`. -/
theorem hasNonDenseUnitaryRestriction_def (G : Type u) [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) :
    HasNonDenseUnitaryRestriction G Γ =
      (¬ ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (π : ContRepresentation ℂ Γ V), π.IsUnitary → π.IsJointlyContinuous →
          π.IsWeaklyContainedInRestriction G) := by rfl

/-- Logical characterization of `TopologicalGroup.HasNonDenseUnitaryRestriction`. -/
@[simp, grind =] theorem hasNonDenseUnitaryRestriction_iff (G : Type u) [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) :
    HasNonDenseUnitaryRestriction G Γ ↔
      ¬ ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (π : ContRepresentation ℂ Γ V), π.IsUnitary → π.IsJointlyContinuous →
          π.IsWeaklyContainedInRestriction G := Iff.rfl

/-- Construct `HasNonDenseUnitaryRestriction G Γ` from a strongly continuous unitary representation
not weakly contained in any restriction from `G`. -/
theorem HasNonDenseUnitaryRestriction.of_not_isWeaklyContainedInRestriction
    {G : Type u} [Group G] [TopologicalSpace G] {Γ : Subgroup G}
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {π : ContRepresentation ℂ Γ V} (hπu : π.IsUnitary) (hπc : π.IsJointlyContinuous)
    (hnot : ¬ π.IsWeaklyContainedInRestriction G) : HasNonDenseUnitaryRestriction G Γ :=
  fun hall ↦ hnot (hall V π hπu hπc)

/-- **Bekka–Valette Restriction Conjecture** (`Bekka–Valette`, 1995; `[BaderFraczykGelander2025]`,
Section 5) for `(G, μ)`: for every lattice `Γ` in `(G, μ)`, the unitary restriction map from `G` to
`Γ` has non-dense image in the Fell topology (`HasNonDenseUnitaryRestriction G Γ`). -/
def BekkaValetteConjectureFor (G : Type u) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G := by volume_tac) : Prop :=
  ∀ (Γ : Subgroup G), Γ.IsLattice μ → HasNonDenseUnitaryRestriction G Γ

/-- Propositional unfolding of `TopologicalGroup.BekkaValetteConjectureFor`. -/
theorem bekkaValetteConjectureFor_def (G : Type u) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) :
    BekkaValetteConjectureFor G μ =
      (∀ (Γ : Subgroup G), Γ.IsLattice μ → HasNonDenseUnitaryRestriction G Γ) := by rfl

/-- Logical characterization of `TopologicalGroup.BekkaValetteConjectureFor`. -/
@[simp, grind =] theorem bekkaValetteConjectureFor_iff (G : Type u) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) :
    BekkaValetteConjectureFor G μ ↔
      ∀ (Γ : Subgroup G), Γ.IsLattice μ → HasNonDenseUnitaryRestriction G Γ := Iff.rfl
end TopologicalGroup

section BekkaValetteInduction
variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} {Γ : Subgroup G} [h_wc : Γ.IsWeaklyCocompact μ]
  {IndSpace : Set G → ℕ → Type u} [∀ 𝓕 d, NormedAddCommGroup (IndSpace 𝓕 d)]
  [∀ 𝓕 d, InnerProductSpace ℂ (IndSpace 𝓕 d)] [∀ 𝓕 d, CompleteSpace (IndSpace 𝓕 d)]
  (Ind : ∀ (𝓕 : Set G) (d : ℕ), ContRepresentation ℂ Γ (EuclideanSpace ℂ (Fin d)) →
    ContRepresentation ℂ G (IndSpace 𝓕 d))
  (hind_unit : ∀ (𝓕 : Set G), IsFundamentalDomain Γ.op 𝓕 μ →
    ∀ (d : ℕ), 0 < d → ∀ (ρ : ContRepresentation ℂ Γ (EuclideanSpace ℂ (Fin d))),
      ρ.IsUnitary → (Ind 𝓕 d ρ).IsUnitary ∧ (Ind 𝓕 d ρ).IsJointlyContinuous)
  (hmargulis : ∀ (𝓕 : Set G) (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
      [SMulInvariantMeasure G (G ⧸ Γ) ν],
    IsFundamentalDomain Γ.op 𝓕 μ → ν = QuotientGroup.quotientProbMeasure Γ μ 𝓕 →
    (MeasureTheory.koopmanMeanZeroRep ℂ ν G).HasCompactSpectralGap →
    ∀ (d : ℕ), 0 < d → ∀ (ρ : ContRepresentation ℂ Γ (EuclideanSpace ℂ (Fin d))),
      ρ.IsUnitary → ρ.invariants = ⊥ → ρ.HasSpectralGap →
      ¬ (ContRepresentation.trivial ℂ G ℂ).IsGramWeaklyContained (Ind 𝓕 d ρ))
  (hmackey : ∀ (𝓕 : Set G) (ν : Measure (G ⧸ Γ)) [IsProbabilityMeasure ν]
      [SMulInvariantMeasure G (G ⧸ Γ) ν],
    IsFundamentalDomain Γ.op 𝓕 μ → ν = QuotientGroup.quotientProbMeasure Γ μ 𝓕 →
    ∀ (d : ℕ), 0 < d → ∀ (ρ : ContRepresentation ℂ Γ (EuclideanSpace ℂ (Fin d)))
      {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
      (σ : ContRepresentation ℂ G W), ρ.IsUnitary → σ.IsUnitary → σ.IsJointlyContinuous →
      (ContRepresentation.trivial ℂ Γ ℂ).IsGramWeaklyContained (ρ.tprod (σ.restrict Γ.subtype)) →
      (ContRepresentation.trivial ℂ G ℂ).IsGramWeaklyContained ((Ind 𝓕 d ρ).tprod σ))
  (habsorb : ∀ {U W : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (α : ContRepresentation ℂ G U) (β : ContRepresentation ℂ G W),
    α.IsUnitary → α.IsJointlyContinuous → β.IsUnitary → β.IsJointlyContinuous →
    ¬ (ContRepresentation.trivial ℂ G ℂ).IsGramWeaklyContained α →
    ¬ (ContRepresentation.trivial ℂ G ℂ).IsGramWeaklyContained (α.tprod β))

include h_wc hind_unit hmargulis hmackey habsorb in
/-- **standard Lean axioms Bekka–Valette non-containment deduction**
(`[BaderFraczykGelander2025]`,
Theorem 5.1). Given a weakly cocompact lattice `Γ` in `(G, μ)`, a unitary induction family `Ind`
satisfying Margulis spectral-gap inheritance and Mackey–Frobenius tensor weak-containment transfer,
and spectral gap absorption on `G`, no nontrivial finite-dimensional unitary representation `π₀` of
`Γ` is Gram-weakly contained in `σ.restrict Γ.subtype` for any strongly continuous unitary `σ`. -/
theorem ContRepresentation.IsUnitary.not_isGramWeaklyContained_restrict_of_bekkaValette_induction
    {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [FiniteDimensional ℂ V₀]
    {π₀ : ContRepresentation ℂ Γ V₀} (hπ₀ : π₀.IsUnitary) (hnt : ∃ γ : Γ, π₀ γ ≠ 1)
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ G W} (hσ : σ.IsUnitary) (hσc : σ.IsJointlyContinuous) :
    ¬ π₀.IsGramWeaklyContained (σ.restrict Γ.subtype) := by
  intro hwc
  obtain ⟨d, π', hd, hπ', _, hπ'_inv, hπ'_gap, htriv_tprod⟩ :=
    hπ₀.exists_contragredient_gap_and_tprod_weaklyContained_of_isGramWeaklyContained hnt hwc
  refine h_wc.exists_meanZero_compactSpectralGap fun 𝓕 ν _ _ h𝓕 hν ↦ ?_
  intro hgap_L20
  obtain ⟨hInd_u, hInd_c⟩ := hind_unit 𝓕 h𝓕 d hd π' hπ'
  have hno_triv_ind := hmargulis 𝓕 ν h𝓕 hν hgap_L20 d hd π' hπ' hπ'_inv hπ'_gap
  have htriv_prod := hmackey 𝓕 ν h𝓕 hν d hd π' σ hπ' hσ hσc htriv_tprod
  exact habsorb (Ind 𝓕 d π') σ hInd_u hInd_c hσ hσc hno_triv_ind htriv_prod

include h_wc hind_unit hmargulis hmackey habsorb in
/-- **Under standard Lean axioms, deduction of `HasNonDenseUnitaryRestriction G Γ`** from a
nontrivial
finite-dimensional unitary representation of a weakly cocompact lattice `Γ`, Mackey–Margulis
unitary induction, and spectral gap absorption on `G`. -/
theorem TopologicalGroup.hasNonDenseUnitaryRestriction_of_bekkaValette_induction
    {V₀ : Type u} [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀] [FiniteDimensional ℂ V₀]
    (π₀ : ContRepresentation ℂ Γ V₀) (hπ₀ : π₀.IsUnitary) (hnt : ∃ γ : Γ, π₀ γ ≠ 1) :
    TopologicalGroup.HasNonDenseUnitaryRestriction G Γ := by
  have : DiscreteTopology Γ := h_wc.toIsLattice.discreteTopology
  have : CompleteSpace V₀ := FiniteDimensional.completeSpace ℂ V₀
  refine .of_not_isWeaklyContainedInRestriction hπ₀
    (ContRepresentation.isJointlyContinuous_of_discrete π₀) fun hres ↦
      hres fun W _ _ _ σ hσ hσc ↦ ?_
  exact ContRepresentation.IsUnitary.not_isGramWeaklyContained_restrict_of_bekkaValette_induction
    Ind hind_unit hmargulis hmackey habsorb hπ₀ hnt hσ hσc
end BekkaValetteInduction

namespace TopologicalGroup
/-- The trivial subgroup `⊥ ≤ G` never satisfies `HasNonDenseUnitaryRestriction`. -/
theorem not_hasNonDenseUnitaryRestriction_bot (G : Type u) [Group G] [TopologicalSpace G] :
    ¬ HasNonDenseUnitaryRestriction G (⊥ : Subgroup G) := by
  rw [hasNonDenseUnitaryRestriction_iff, not_not]; intro V _ _ _ π _ _
  refine .of_restrict ContRepresentation.isUnitary_trivial
    (ContRepresentation.isJointlyContinuous_iff.mpr (by simpa using continuous_snd))
    fun n u _ _ ε hε ↦ ⟨1, fun i _ ↦ u i, fun i j x _ ↦ ?_⟩
  have hx : x = 1 := Subsingleton.elim x 1
  subst hx; simpa using hε

/-- **Open-subgroup sharpness.** For any open subgroup `Γ` of a topological group `G`, unitary
induction `finiteIndexInd Γ hπ` is strongly continuous on `G` and contains `π` upon restriction, so
`¬ HasNonDenseUnitaryRestriction G Γ`. -/
theorem not_hasNonDenseUnitaryRestriction_of_isOpen {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {Γ : Subgroup G} (hΓ : IsOpen (Γ : Set G)) :
    ¬ HasNonDenseUnitaryRestriction G Γ := by
  rw [hasNonDenseUnitaryRestriction_iff, not_not]; intro V _ _ _ π hπu hπc
  exact .of_restrict (ContRepresentation.isUnitary_finiteIndexInd Γ hπu)
    (ContRepresentation.isJointlyContinuous_finiteIndexInd hΓ hπu hπc)
    (hπu.isGramWeaklyContained_restrict_finiteIndexInd Γ)

/-- **Compact-group sharpness of the Bekka–Valette Conjecture.** No compact measurable group
`(G, μ)` with `[IsFiniteMeasure μ]` satisfies `BekkaValetteConjectureFor G μ`, since `⊥` is a
lattice in `(G, μ)` whose restriction map has dense image. -/
theorem not_bekkaValetteConjectureFor_of_compactSpace (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ] :
    ¬ BekkaValetteConjectureFor G μ := by
  intro hbv
  have hcov : covolume (⊥ : Subgroup G) G μ < ⊤ := by
    rw [MeasureTheory.covolume_of_subsingleton]; exact measure_lt_top μ Set.univ
  exact not_hasNonDenseUnitaryRestriction_bot G (hbv ⊥ ⟨inferInstance, inferInstance, hcov⟩)

/-- Concrete `[Nontrivial]` sharpness witness: `(Multiplicative ℤ, Measure.count)` admits lattices
(`⊤`), yet `¬ BekkaValetteConjectureFor (Multiplicative ℤ) Measure.count` because `⊤` is open. -/
theorem not_bekkaValetteConjectureFor_multiplicative_int :
    ¬ BekkaValetteConjectureFor (Multiplicative ℤ) Measure.count := fun hbv ↦ by
  have : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.surjective.countable
  exact not_hasNonDenseUnitaryRestriction_of_isOpen isOpen_univ
    (hbv ⊤ Subgroup.isWeaklyCocompact_top_count.toIsLattice)
end TopologicalGroup
