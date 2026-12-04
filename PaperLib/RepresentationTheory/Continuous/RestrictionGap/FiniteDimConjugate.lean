module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.RepresentationTheory.Continuous.StronglyContinuous
public import TauCeti.RepresentationTheory.Continuous.Conjugate
public import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
public import TauCeti.RepresentationTheory.Continuous.SpectralGap
public import TauCeti.RepresentationTheory.Continuous.TensorProduct

/-!
# Finite-Dimensional Contragredient Gaps, Schreier Cocycles, and Finite-Index Coset Transfer

This module develops (under standard Lean axioms) representation-theoretic infrastructure for
finite-dimensional
unitary contragredient representations and finite-index subgroup coset transfer:

* **Compact-sphere invariant-vector equivalence**: on any finite-dimensional normed space over an
  `RCLike` field `𝕜`, both `ContRepresentation.HasAlmostInvariantVectors` and compact-subset
  almost-invariant unit vectors are equivalent to existence of a nonzero invariant vector.
* **Contragredient invariants and canonical trace tensors**: for any finite orthonormal basis
  `e : OrthonormalBasis ι 𝕜 V`, invariant vectors of `e.conjugate π` correspond anti-linearly to
  invariant vectors of `π`, while the canonical trace tensor `∑ i, e i ⊗ₜ[𝕜] e i` (and its
  completed image in `HilbertTensor 𝕜 V V`) has squared norm `Fintype.card ι` and is invariant
  under both `π ⊗ (e.conjugate π)` and `(e.conjugate π) ⊗ π` whenever `π` is unitary.
* **Orthogonal irreducible summand reduction**: every nontrivial finite-dimensional unitary
  representation `π` of a group `Γ` (`∃ γ : Γ, π γ ≠ 1`) contains an irreducible
  `Γ`-subrepresentation whose restricted continuous representation has trivial invariants.
* **Character counterexample and Schreier coset transfer**: nontrivial `1`-dimensional unitary
  representations have spectral gap yet lose spectral gap upon tensoring with their conjugate;
  unitary induction `ContRepresentation.finiteIndexInd` via Schreier left-coset cocycles and tensor
  products with `ContRepresentation.quotientQuasiRegular` characterize finite-index subgroup
  spectral-gap absorption.

## Main declarations

* `ContRepresentation.hasAlmostInvariantVectors_iff_exists_invariant_ne_zero_of_finiteDimensional`,
  `ContRepresentation.compact_almostInvariant_iff_exists_invariant_ne_zero_of_finiteDimensional`,
  `IsUnitary.hasSpectralGap_iff_not_hasAlmostInvariantVectors_of_invariants_eq_bot`
* `OrthonormalBasis.canonicalInvariantTensor`,
  `OrthonormalBasis.canonicalInvariantHilbertTensor`,
  `OrthonormalBasis.invariants_conjugate_eq_bot_iff`,
  `OrthonormalBasis.not_hasAlmostInvariantVectors_conjugate_of_invariants_eq_bot`,
  `OrthonormalBasis.canonicalInvariantTensor_mem_invariants_tprod_conjugate`,
  `OrthonormalBasis.canonicalInvariantTensor_mem_invariants_conjugate_tprod`,
  `ContRepresentation.IsUnitary.exists_irreducible_subrepresentation_invariants_eq_bot`
* `OrthonormalBasis.scalarUnit`,
  `ContRepresentation.not_hasAlmostInvariantVectors_of_ne_one_scalar`,
  `ContRepresentation.hasAlmostInvariantVectors_tprod_conjugate_scalar`,
  `ContRepresentation.expAddCharRep_one_spectralGap_obstruction`
* `Subgroup.cosetRep`, `Subgroup.schreierCocycle`, `Subgroup.continuous_schreierCocycle`,
  `ContRepresentation.quotientQuasiRegular`, `ContRepresentation.quotientConstOne`,
  `ContRepresentation.finiteIndexInd`, `ContRepresentation.isJointlyContinuous_finiteIndexInd`,
  `ContRepresentation.IsUnitary.hasAlmostInvariantVectors_tprod_quotientQuasiRegular`,
  `ContRepresentation.IsUnitary.compact_almostInvariant_tprod_quotientQuasiRegular`,
  `ContRepresentation.IsUnitary.forall_not_hasAlmostInvariantVectors_tprod_iff_restrict`
-/

public section

universe u v

open Filter Set Topology
open scoped ENNReal InnerProductSpace TensorProduct

/-! ### Finite-dimensional compact-sphere invariants and contragredient trace tensors -/

namespace ContRepresentation

section FiniteDimensionalInvariants
variable {𝕜 Γ V : Type*} [RCLike 𝕜] [Monoid Γ] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Any compact-subset almost-invariant-vector property implies finite-set
`HasAlmostInvariantVectors`, because finite subsets of any topological space are compact. -/
theorem hasAlmostInvariantVectors_of_compact [TopologicalSpace Γ] {ρ : ContRepresentation 𝕜 Γ V}
    (hc : ∀ ⦃K : Set Γ⦄, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ v : V, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖ρ g v - v‖ < ε) : ρ.HasAlmostInvariantVectors := by
  rw [hasAlmostInvariantVectors_def]; intro F ε hε
  obtain ⟨v, hv, hF⟩ := hc F.finite_toSet.isCompact ε hε
  exact ⟨v, hv, fun g hg ↦ hF g hg⟩

variable [FiniteDimensional 𝕜 V]

/-- On a finite-dimensional normed space over an `RCLike` field, having almost invariant vectors
produces a nonzero invariant vector via compactness of the unit sphere and the finite intersection
property. -/
theorem HasAlmostInvariantVectors.exists_invariant_ne_zero_of_finiteDimensional
    {ρ : ContRepresentation 𝕜 Γ V} (hρ : ρ.HasAlmostInvariantVectors) :
    ∃ v : V, v ≠ 0 ∧ v ∈ ρ.invariants := by
  have : ProperSpace V := FiniteDimensional.proper 𝕜 V
  let S : Set V := Metric.sphere (0 : V) 1
  have hS : IsCompact S := isCompact_sphere (0 : V) 1
  let C : Γ → Set V := fun g ↦ {v : V | ρ g v = v}
  have hC : ∀ g : Γ, IsClosed (C g) := fun g ↦ isClosed_eq (ρ g).continuous continuous_id
  have hfin : ∀ F : Finset Γ, (S ∩ ⋂ g ∈ F, C g).Nonempty := fun F ↦ by
    have hex : ∀ n : ℕ, ∃ u ∈ S, ∀ g ∈ F, ‖ρ g u - u‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨u, hu, hF⟩ :=
        (hasAlmostInvariantVectors_def ρ).mp hρ F (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, by simpa [S] using hu, hF⟩
    choose u huS huF using hex
    obtain ⟨v, hvS, φ, hφ_mono, hφ_lim⟩ := hS.tendsto_subseq huS
    refine ⟨v, hvS, Set.mem_iInter₂.mpr fun g hg ↦ ?_⟩
    have hlim1 : Tendsto (fun k : ℕ ↦ ‖ρ g (u (φ k)) - u (φ k)‖) atTop (𝓝 ‖ρ g v - v‖) :=
      (((ρ g).continuous.tendsto v).comp hφ_lim |>.sub hφ_lim).norm
    have hlim0 : Tendsto (fun k : ℕ ↦ ‖ρ g (u (φ k)) - u (φ k)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (fun _ ↦ norm_nonneg _) (fun k ↦ (huF (φ k) g hg).le)
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0))
  obtain ⟨w, hwS, hwI⟩ := hS.inter_iInter_nonempty C hC hfin
  have hnorm : ‖w‖ = 1 := by simpa [S] using hwS
  exact ⟨w, fun h0 ↦ by simp [h0] at hnorm, (mem_invariants w).mpr fun g ↦ Set.mem_iInter.mp hwI g⟩

/-- On a finite-dimensional normed space over `𝕜`, having almost invariant vectors is equivalent
to having a nonzero invariant vector, for any acting monoid `Γ`. -/
theorem hasAlmostInvariantVectors_iff_exists_invariant_ne_zero_of_finiteDimensional
    (ρ : ContRepresentation 𝕜 Γ V) :
    ρ.HasAlmostInvariantVectors ↔ ∃ v : V, v ≠ 0 ∧ v ∈ ρ.invariants :=
  ⟨fun h ↦ h.exists_invariant_ne_zero_of_finiteDimensional,
    fun ⟨_, hv, hfixed⟩ ↦ hasAlmostInvariantVectors_of_invariant hv hfixed⟩

/-- On a finite-dimensional normed space over `𝕜`, existence of almost invariant unit vectors on
all compact subsets of a topological monoid `Γ` is equivalent to existence of a nonzero invariant
vector. -/
theorem compact_almostInvariant_iff_exists_invariant_ne_zero_of_finiteDimensional
    [TopologicalSpace Γ] (ρ : ContRepresentation 𝕜 Γ V) :
    (∀ K : Set Γ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ v : V, ‖v‖ = 1 ∧ ∀ g ∈ K, ‖ρ g v - v‖ < ε) ↔ ∃ v : V, v ≠ 0 ∧ v ∈ ρ.invariants := by
  refine ⟨fun hc ↦ (hasAlmostInvariantVectors_of_compact (fun K hK ↦ hc K hK)
      |>.exists_invariant_ne_zero_of_finiteDimensional), fun ⟨v, hv, hfixed⟩ _ _ ε hε ↦
      ⟨(‖v‖⁻¹ : 𝕜) • v, norm_smul_inv_norm hv, fun g _ ↦ ?_⟩⟩
  simpa [(ρ.invariants.smul_mem (‖v‖⁻¹ : 𝕜) hfixed) g] using hε

end FiniteDimensionalInvariants

/-- When a unitary representation has no nonzero invariant vectors (`ρ.invariants = ⊥`),
`ρ.HasSpectralGap` is equivalent to `¬ ρ.HasAlmostInvariantVectors`. -/
theorem IsUnitary.hasSpectralGap_iff_not_hasAlmostInvariantVectors_of_invariants_eq_bot
    {𝕜 Γ V : Type*} [RCLike 𝕜] [Monoid Γ] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {ρ : ContRepresentation 𝕜 Γ V} (hρ : ρ.IsUnitary) (hbot : ρ.invariants = ⊥) :
    ρ.HasSpectralGap ↔ ¬ ρ.HasAlmostInvariantVectors := by
  rw [hasSpectralGap_iff_not_hasAlmostInvariantVectors ρ hρ]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hasAlmostInvariantVectors_def] at h ⊢; intro F ε hε
    obtain ⟨u, hu, hF⟩ := h F ε hε
    exact ⟨(u : V), by simpa using hu, fun g hg ↦ by simpa [← Submodule.norm_coe] using hF g hg⟩
  · rw [hasAlmostInvariantVectors_def] at h ⊢; intro F ε hε
    obtain ⟨v, hv, hF⟩ := h F ε hε
    have hv_orth : v ∈ ρ.invariantsᗮ := (ρ.invariants.mem_orthogonal v).mpr fun w hw ↦ by
      rw [hbot, Submodule.mem_bot] at hw; simp [hw]
    refine ⟨⟨v, hv_orth⟩, by simpa [← Submodule.norm_coe] using hv, fun g hg ↦ ?_⟩
    simpa [← Submodule.norm_coe] using hF g hg

end ContRepresentation

namespace OrthonormalBasis

open ContRepresentation

section ContragredientTraceTensor
variable {𝕜 ι Γ V : Type*} [RCLike 𝕜] [Fintype ι] [Monoid Γ] [TopologicalSpace Γ]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (e : OrthonormalBasis ι 𝕜 V)

omit [TopologicalSpace Γ] in
/-- A vector `v` is fixed by `e.conjugate π` iff `e.conjugation v` is fixed by `π`. -/
theorem mem_invariants_conjugate_iff (π : ContRepresentation 𝕜 Γ V) {v : V} :
    v ∈ (e.conjugate π).invariants ↔ e.conjugation v ∈ π.invariants := by
  rw [mem_invariants, mem_invariants]
  exact ⟨fun h g ↦ by simpa using congrArg e.conjugation (h g), fun h g ↦ by simp [h g]⟩

omit [TopologicalSpace Γ] in
/-- The conjugate representation has trivial invariants iff `π` has trivial invariants. -/
@[simp, grind =]
theorem invariants_conjugate_eq_bot_iff (π : ContRepresentation 𝕜 Γ V) :
    (e.conjugate π).invariants = ⊥ ↔ π.invariants = ⊥ := by
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦
    (map_eq_zero_iff e.conjugation e.conjugation.injective).mp
      (h _ ((e.mem_invariants_conjugate_iff π).mp hv))⟩
  have hmem : e.conjugation w ∈ (e.conjugate π).invariants := by
    rwa [e.mem_invariants_conjugate_iff, e.conjugation_conjugation]
  simpa using congrArg e.conjugation (h (e.conjugation w) hmem)

omit [TopologicalSpace Γ] in
/-- Having almost invariant vectors is preserved under passing to `e.conjugate π`. -/
theorem hasAlmostInvariantVectors_conjugate_iff (π : ContRepresentation 𝕜 Γ V) :
    (e.conjugate π).HasAlmostInvariantVectors ↔ π.HasAlmostInvariantVectors := by
  have : FiniteDimensional 𝕜 V := e.toBasis.finiteDimensional_of_finite
  rw [hasAlmostInvariantVectors_iff_exists_invariant_ne_zero_of_finiteDimensional,
    hasAlmostInvariantVectors_iff_exists_invariant_ne_zero_of_finiteDimensional]
  refine ⟨fun ⟨v, hv, hinv⟩ ↦ ⟨e.conjugation v, fun h0 ↦
      hv ((map_eq_zero_iff e.conjugation e.conjugation.injective).mp h0),
      (e.mem_invariants_conjugate_iff π).mp hinv⟩,
    fun ⟨w, hw, hinv⟩ ↦ ⟨e.conjugation w, fun h0 ↦
      hw ((map_eq_zero_iff e.conjugation e.conjugation.injective).mp h0), by
      rwa [e.mem_invariants_conjugate_iff, e.conjugation_conjugation]⟩⟩

omit [TopologicalSpace Γ] in
/-- When `π.invariants = ⊥`, the contragredient `e.conjugate π` has no almost invariant vectors. -/
theorem not_hasAlmostInvariantVectors_conjugate_of_invariants_eq_bot
    {π : ContRepresentation 𝕜 Γ V} (hbot : π.invariants = ⊥) :
    ¬ (e.conjugate π).HasAlmostInvariantVectors := by
  have : FiniteDimensional 𝕜 V := e.toBasis.finiteDimensional_of_finite
  rw [hasAlmostInvariantVectors_iff_exists_invariant_ne_zero_of_finiteDimensional]
  rintro ⟨v, hv, hinv⟩
  rw [(e.invariants_conjugate_eq_bot_iff π).mpr hbot, Submodule.mem_bot] at hinv
  exact hv hinv

/-- **Canonical invariant trace tensor** `∑ i, e i ⊗ₜ[𝕜] e i` in `V ⊗[𝕜] V`. -/
noncomputable def canonicalInvariantTensor : V ⊗[𝕜] V := ∑ i : ι, e i ⊗ₜ[𝕜] e i

/-- Definitional unfolding of `OrthonormalBasis.canonicalInvariantTensor`. -/
theorem canonicalInvariantTensor_def :
    e.canonicalInvariantTensor = ∑ i : ι, e i ⊗ₜ[𝕜] e i := by rfl

/-- **Completed canonical invariant trace tensor** `∑ i, HilbertTensor.tmul 𝕜 (e i) (e i)`. -/
noncomputable def canonicalInvariantHilbertTensor : HilbertTensor 𝕜 V V :=
  ∑ i : ι, HilbertTensor.tmul 𝕜 (e i) (e i)

/-- Definitional unfolding of `OrthonormalBasis.canonicalInvariantHilbertTensor`. -/
theorem canonicalInvariantHilbertTensor_def :
    e.canonicalInvariantHilbertTensor = ∑ i : ι, HilbertTensor.tmul 𝕜 (e i) (e i) := by rfl

/-- Coercing `e.canonicalInvariantTensor` to `HilbertTensor 𝕜 V V` yields
`e.canonicalInvariantHilbertTensor`. -/
@[simp, grind =]
theorem coe_canonicalInvariantTensor :
    (e.canonicalInvariantTensor : HilbertTensor 𝕜 V V) = e.canonicalInvariantHilbertTensor := by
  classical
  rw [canonicalInvariantTensor_def, canonicalInvariantHilbertTensor_def]
  simp_rw [HilbertTensor.tmul_def]
  exact Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ by
    rw [Finset.sum_insert hi, Finset.sum_insert hi, UniformSpace.Completion.coe_add, ih]

/-- Self-inner product of `e.canonicalInvariantTensor` equals the basis cardinality. -/
@[grind =]
theorem inner_canonicalInvariantTensor_self :
    ⟪e.canonicalInvariantTensor, e.canonicalInvariantTensor⟫_𝕜 = (Fintype.card ι : 𝕜) := by
  classical
  rw [canonicalInvariantTensor_def, sum_inner]
  simp only [inner_sum, TensorProduct.inner_tmul, orthonormal_iff_ite.mp e.orthonormal]
  simp [mul_ite]

/-- Squared norm of `e.canonicalInvariantTensor` equals `Fintype.card ι`. -/
theorem norm_sq_canonicalInvariantTensor :
    ‖e.canonicalInvariantTensor‖ ^ 2 = (Fintype.card ι : ℝ) := by
  have h := congrArg RCLike.re e.inner_canonicalInvariantTensor_self
  rwa [inner_self_eq_norm_sq (𝕜 := 𝕜), RCLike.natCast_re] at h

/-- When `ι` is nonempty, `e.canonicalInvariantTensor` is nonzero. -/
theorem canonicalInvariantTensor_ne_zero [Nonempty ι] : e.canonicalInvariantTensor ≠ 0 := by
  intro h0; have hsq := e.norm_sq_canonicalInvariantTensor
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  exact (Nat.cast_pos.mpr Fintype.card_pos).ne hsq

/-- When `ι` is nonempty, `e.canonicalInvariantHilbertTensor` is nonzero. -/
theorem canonicalInvariantHilbertTensor_ne_zero [Nonempty ι] :
    e.canonicalInvariantHilbertTensor ≠ 0 := by
  rw [← e.coe_canonicalInvariantTensor]; intro h0
  have hnorm : ‖(e.canonicalInvariantTensor : HilbertTensor 𝕜 V V)‖ = 0 := by simp [h0]
  rw [UniformSpace.Completion.norm_coe, norm_eq_zero] at hnorm
  exact e.canonicalInvariantTensor_ne_zero hnorm

omit [TopologicalSpace Γ] in
/-- For any unitary representation `π`, the canonical trace tensor `∑ i, e i ⊗ₜ e i` is invariant
under `π ⊗ (e.conjugate π)`. -/
theorem canonicalInvariantTensor_mem_invariants_tprod_conjugate
    {π : ContRepresentation 𝕜 Γ V} (hπ : π.IsUnitary) :
    e.canonicalInvariantTensor ∈ (π.tprod (e.conjugate π)).invariants := by
  classical
  have : FiniteDimensional 𝕜 V := e.toBasis.finiteDimensional_of_finite
  rw [ContRepresentation.mem_invariants]; intro g
  let U : V ≃ₗᵢ[𝕜] V := LinearIsometryEquiv.ofSurjective
    { toLinearMap := (π g : V →ₗ[𝕜] V), norm_map' := hπ.norm_map g }
    (LinearMap.injective_iff_surjective.mp (hπ.injective g))
  let e' : OrthonormalBasis ι 𝕜 V := e.map U
  have he' : ∀ i : ι, e' i = π g (e i) := fun i ↦ by simp [e', U]
  rw [ContRepresentation.tprod_apply, canonicalInvariantTensor_def, map_sum]
  have hterm : ∀ i : ι, TensorProduct.mapL (π g) (e.conjugate π g) (e i ⊗ₜ[𝕜] e i) =
      ∑ j : ι, ∑ k : ι, (⟪e j, e' i⟫_𝕜 * ⟪e' i, e k⟫_𝕜) • (e j ⊗ₜ[𝕜] e k) := fun i ↦ by
    rw [TensorProduct.mapL_tmul, e.conjugate_apply, e.conjCLM_apply, e.conjugation_basis, ← he' i]
    conv_lhs => rw [← e.sum_repr' (e' i)]
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smulₛₗ, e.conjugation_basis]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm,
      inner_conj_symm (e' i) (e k)]
  simp_rw [hterm]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  have hcollapse : ∀ j k : ι,
      (∑ i : ι, (⟪e j, e' i⟫_𝕜 * ⟪e' i, e k⟫_𝕜) • (e j ⊗ₜ[𝕜] e k)) =
        ⟪e j, e k⟫_𝕜 • (e j ⊗ₜ[𝕜] e k) := fun j k ↦ by
    rw [← Finset.sum_smul, e'.sum_inner_mul_inner]
  simp_rw [hcollapse, orthonormal_iff_ite.mp e.orthonormal]; simp

omit [TopologicalSpace Γ] in
/-- For any unitary representation `π`, the canonical trace tensor `∑ i, e i ⊗ₜ e i` is also
invariant under `(e.conjugate π) ⊗ π`. -/
theorem canonicalInvariantTensor_mem_invariants_conjugate_tprod
    {π : ContRepresentation 𝕜 Γ V} (hπ : π.IsUnitary) :
    e.canonicalInvariantTensor ∈ ((e.conjugate π).tprod π).invariants := by
  have h1 := e.canonicalInvariantTensor_mem_invariants_tprod_conjugate (e.isUnitary_conjugate hπ)
  rwa [e.conjugate_conjugate] at h1

omit [TopologicalSpace Γ] in
/-- Completed Hilbert-tensor invariance under `HilbertTensor.mapL (π g) (e.conjugate π g)`. -/
theorem mapL_canonicalInvariantHilbertTensor_conjugate_right
    {π : ContRepresentation 𝕜 Γ V} (hπ : π.IsUnitary) (g : Γ) :
    HilbertTensor.mapL (π g) (e.conjugate π g) e.canonicalInvariantHilbertTensor =
      e.canonicalInvariantHilbertTensor := by
  rw [← e.coe_canonicalInvariantTensor, HilbertTensor.mapL_def,
    ContinuousLinearMap.completion_apply_coe, ← ContRepresentation.tprod_apply,
    (e.canonicalInvariantTensor_mem_invariants_tprod_conjugate hπ) g]

omit [TopologicalSpace Γ] in
/-- Completed Hilbert-tensor invariance under `HilbertTensor.mapL (e.conjugate π g) (π g)`. -/
theorem mapL_canonicalInvariantHilbertTensor_conjugate_left
    {π : ContRepresentation 𝕜 Γ V} (hπ : π.IsUnitary) (g : Γ) :
    HilbertTensor.mapL (e.conjugate π g) (π g) e.canonicalInvariantHilbertTensor =
      e.canonicalInvariantHilbertTensor := by
  have h1 := e.mapL_canonicalInvariantHilbertTensor_conjugate_right (e.isUnitary_conjugate hπ) g
  rwa [e.conjugate_conjugate] at h1

omit [TopologicalSpace Γ] in
/-- Every finite-dimensional unitary representation `π` on `[Nonempty ι]` satisfies
`(π.tprod (e.conjugate π)).HasAlmostInvariantVectors` (`1 ≤ π ⊗ π̄`). -/
theorem hasAlmostInvariantVectors_tprod_conjugate [Nonempty ι]
    {π : ContRepresentation 𝕜 Γ V} (hπ : π.IsUnitary) :
    (π.tprod (e.conjugate π)).HasAlmostInvariantVectors :=
  hasAlmostInvariantVectors_of_invariant e.canonicalInvariantTensor_ne_zero
    (e.canonicalInvariantTensor_mem_invariants_tprod_conjugate hπ)

omit [TopologicalSpace Γ] in
/-- Every finite-dimensional unitary representation `π` on `[Nonempty ι]` satisfies
`((e.conjugate π).tprod π).HasAlmostInvariantVectors` (`1 ≤ π̄ ⊗ π`). -/
theorem hasAlmostInvariantVectors_conjugate_tprod [Nonempty ι]
    {π : ContRepresentation 𝕜 Γ V} (hπ : π.IsUnitary) :
    ((e.conjugate π).tprod π).HasAlmostInvariantVectors :=
  hasAlmostInvariantVectors_of_invariant e.canonicalInvariantTensor_ne_zero
    (e.canonicalInvariantTensor_mem_invariants_conjugate_tprod hπ)

end ContragredientTraceTensor

end OrthonormalBasis

namespace ContRepresentation.IsUnitary

/-- **Orthogonal reduction to nontrivial irreducible summands.** Every nontrivial
finite-dimensional unitary representation `π` of a group `Γ` (`∃ γ : Γ, π γ ≠ 1`) contains an
irreducible `Γ`-subrepresentation `τ` whose restricted continuous representation has trivial
invariants (`invariants = ⊥`). -/
theorem exists_irreducible_subrepresentation_invariants_eq_bot
    {𝕜 Γ V : Type*} [RCLike 𝕜] [Group Γ] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] {π : ContRepresentation 𝕜 Γ V}
    (hπ : π.IsUnitary) (hnt : ∃ γ : Γ, π γ ≠ 1) :
    ∃ τ : Subrepresentation π.toRepresentation, τ.toRepresentation.IsIrreducible ∧
      (π.subrepresentation τ.toSubmodule
        (fun g _ hv ↦ τ.apply_mem_toSubmodule g hv)).invariants = ⊥ := by
  obtain ⟨n, U, hirr, _, hinternal, _⟩ := hπ.exists_orthogonal_irreducible_decomposition
  by_contra! hall
  obtain ⟨_, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hinternal
  have hle_inv : ∀ i : Fin n, (U i).toSubmodule ≤ π.invariants := fun i ↦ by
    let π_i := π.subrepresentation (U i).toSubmodule fun g _ hv ↦ (U i).apply_mem_toSubmodule g hv
    have hne : π_i.invariants ≠ ⊥ := hall (U i) (hirr i)
    let W_i : Subrepresentation (U i).toRepresentation :=
      { toSubmodule := π_i.invariants
        apply_mem_toSubmodule := fun g v hv ↦ by
          have hv' : π_i g v = v := hv g
          have hg : (U i).toRepresentation g v = π_i g v := by
            rw [← (U i).toRepresentation_subrepresentation_toSubmodule]; rfl
          rwa [hg, hv'] }
    have : (U i).toRepresentation.IsIrreducible := hirr i
    rcases IsSimpleOrder.eq_bot_or_eq_top W_i with hbot | htop_i
    · exact (hne (congrArg Subrepresentation.toSubmodule hbot)).elim
    · intro x hx
      have hx_mem : (⟨x, hx⟩ : (U i).toSubmodule) ∈ π_i.invariants := by
        change (⟨x, hx⟩ : (U i).toSubmodule) ∈ W_i.toSubmodule
        rw [htop_i, Subrepresentation.toSubmodule_top]; trivial
      exact ContRepresentation.mem_invariants_subrepresentation.mp hx_mem
  have hall_inv : (⊤ : Submodule 𝕜 V) ≤ π.invariants := htop ▸ iSup_le hle_inv
  obtain ⟨γ, hγ⟩ := hnt
  exact hγ (ContinuousLinearMap.ext fun v ↦ hall_inv Submodule.mem_top γ)

end ContRepresentation.IsUnitary

/-! ### Character obstruction, Schreier cocycles, and finite-index coset transfer -/

/-- Canonical `1`-element orthonormal basis `() ↦ 1` of an `RCLike` scalar field `𝕜`. -/
noncomputable def OrthonormalBasis.scalarUnit (𝕜 : Type*) [RCLike 𝕜] :
    OrthonormalBasis Unit 𝕜 𝕜 :=
  OrthonormalBasis.mk (v := fun _ : Unit ↦ (1 : 𝕜))
    (orthonormal_iff_ite.mpr fun i j ↦ by simp [Subsingleton.elim i j])
    fun x _ ↦ by
      rw [Set.range_const]
      exact Submodule.mem_span_singleton.mpr ⟨x, by simp⟩

/-- Evaluation of `OrthonormalBasis.scalarUnit 𝕜` at `()` equals `1`. -/
@[simp, grind =]
theorem OrthonormalBasis.scalarUnit_apply (𝕜 : Type*) [RCLike 𝕜] (u : Unit) :
    OrthonormalBasis.scalarUnit 𝕜 u = (1 : 𝕜) := by
  rw [OrthonormalBasis.scalarUnit, OrthonormalBasis.coe_mk (ι := Unit) (𝕜 := 𝕜) (E := 𝕜)]

/-- Canonical trace tensor of `OrthonormalBasis.scalarUnit 𝕜` equals `1 ⊗ₜ 1`. -/
@[simp, grind =]
theorem OrthonormalBasis.canonicalInvariantTensor_scalarUnit (𝕜 : Type*) [RCLike 𝕜] :
    (OrthonormalBasis.scalarUnit 𝕜).canonicalInvariantTensor = (1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜) := by
  simp [OrthonormalBasis.canonicalInvariantTensor_def]

namespace ContRepresentation

section ScalarCharacterObstruction
variable {𝕜 G : Type*} [RCLike 𝕜] [Monoid G]

/-- Any nontrivial `1`-dimensional continuous representation `χ : ContRepresentation 𝕜 G 𝕜`
(`∃ g : G, χ g ≠ 1`) has trivial invariant subspace `χ.invariants = ⊥`. -/
theorem invariants_eq_bot_of_ne_one_scalar {χ : ContRepresentation 𝕜 G 𝕜}
    (hnt : ∃ g : G, χ g ≠ 1) : χ.invariants = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro z hz; by_contra hz0
  obtain ⟨g, hg⟩ := hnt; apply hg; apply ContinuousLinearMap.ext; intro w
  have hw : w = (w * z⁻¹) • z := by simp [mul_assoc, inv_mul_cancel₀ hz0]
  rw [hw, map_smul, hz g, one_apply_eq_self]

/-- Any nontrivial `1`-dimensional representation `χ` has no almost invariant vectors. -/
theorem not_hasAlmostInvariantVectors_of_ne_one_scalar {χ : ContRepresentation 𝕜 G 𝕜}
    (hnt : ∃ g : G, χ g ≠ 1) : ¬ χ.HasAlmostInvariantVectors := by
  rw [hasAlmostInvariantVectors_iff_exists_invariant_ne_zero_of_finiteDimensional]
  rintro ⟨v, hv, hinv⟩
  rw [invariants_eq_bot_of_ne_one_scalar hnt, Submodule.mem_bot] at hinv
  exact hv hinv

/-- Any nontrivial `1`-dimensional unitary representation `χ` has spectral gap. -/
theorem IsUnitary.hasSpectralGap_of_ne_one_scalar {χ : ContRepresentation 𝕜 G 𝕜}
    (hχ : χ.IsUnitary) (hnt : ∃ g : G, χ g ≠ 1) : χ.HasSpectralGap :=
  (hχ.hasSpectralGap_iff_not_hasAlmostInvariantVectors_of_invariants_eq_bot
    (invariants_eq_bot_of_ne_one_scalar hnt)).mpr
    (not_hasAlmostInvariantVectors_of_ne_one_scalar hnt)

/-- Tensoring any `1`-dimensional unitary representation `χ` with its conjugate fixes `1 ⊗ₜ 1` and
therefore produces almost invariant vectors, obstructing naive spectral-gap absorption. -/
theorem hasAlmostInvariantVectors_tprod_conjugate_scalar
    {χ : ContRepresentation 𝕜 G 𝕜} (hχ : χ.IsUnitary) :
     (1 : 𝕜) ⊗ₜ[𝕜] (1 : 𝕜) ∈ (χ.tprod ((OrthonormalBasis.scalarUnit 𝕜).conjugate χ)).invariants ∧
      (χ.tprod ((OrthonormalBasis.scalarUnit 𝕜).conjugate χ)).HasAlmostInvariantVectors := by
  refine ⟨?_, (OrthonormalBasis.scalarUnit 𝕜).hasAlmostInvariantVectors_tprod_conjugate hχ⟩
  simpa using
    (OrthonormalBasis.scalarUnit 𝕜).canonicalInvariantTensor_mem_invariants_tprod_conjugate hχ

/-- Concrete `[Nontrivial]` character counterexample on `Multiplicative ℝ`: `expAddCharRep 1` has
spectral gap and no almost invariant vectors, yet tensoring with its conjugate produces almost
invariant vectors. -/
theorem expAddCharRep_one_spectralGap_obstruction :
    (expAddCharRep 1).HasSpectralGap ∧ ¬ (expAddCharRep 1).HasAlmostInvariantVectors ∧
      ((expAddCharRep 1).tprod ((OrthonormalBasis.scalarUnit ℂ).conjugate
        (expAddCharRep 1))).HasAlmostInvariantVectors := by
  have hnt : ∃ g : Multiplicative ℝ, expAddCharRep 1 g ≠ 1 :=
    ⟨Multiplicative.ofAdd Real.pi, expAddCharRep_one_pi_ne_id⟩
  exact ⟨(isUnitary_expAddCharRep 1).hasSpectralGap_of_ne_one_scalar hnt,
    not_hasAlmostInvariantVectors_of_ne_one_scalar hnt,
    (hasAlmostInvariantVectors_tprod_conjugate_scalar (isUnitary_expAddCharRep 1)).2⟩

end ScalarCharacterObstruction

end ContRepresentation

namespace Subgroup

/-- Left-coset space `G ⧸ N` of an open subgroup `N` of a topological group `G` is discrete. -/
theorem discreteTopology_quotient_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsOpen (N : Set G)) :
    DiscreteTopology (G ⧸ N) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hset : ({(x : G ⧸ N)} : Set (G ⧸ N)) =
      (@QuotientGroup.mk G _ N) '' ((x * ·) '' (N : Set G)) := by
    ext y; constructor
    · rintro rfl; exact ⟨x * 1, ⟨1, N.one_mem, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩; exact QuotientGroup.mk_mul_of_mem x hn
  rw [hset]
  exact QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft x).isOpenMap _ hN)

/-- Canonical right-inverse coset representative `G ⧸ N → G` of `QuotientGroup.mk`. -/
noncomputable def cosetRep {G : Type*} [Group G] (N : Subgroup G) (q : G ⧸ N) : G :=
  Function.surjInv (QuotientGroup.mk_surjective (s := N)) q

/-- Definitional unfolding of `Subgroup.cosetRep`. -/
theorem cosetRep_def {G : Type*} [Group G] (N : Subgroup G) (q : G ⧸ N) :
    N.cosetRep q = Function.surjInv (QuotientGroup.mk_surjective (s := N)) q := by rfl

/-- Projecting `N.cosetRep q` to `G ⧸ N` recovers `q`. -/
@[simp, grind =]
theorem mk_cosetRep {G : Type*} [Group G] (N : Subgroup G) (q : G ⧸ N) :
    (N.cosetRep q : G ⧸ N) = q :=
  Function.surjInv_eq (QuotientGroup.mk_surjective (s := N)) q

/-- **Schreier left-coset cocycle** `c(g, q) = (cosetRep q)⁻¹ * (g * cosetRep (g⁻¹ • q)) ∈ N`. -/
noncomputable def schreierCocycle {G : Type*} [Group G] (N : Subgroup G) (g : G) (q : G ⧸ N) : N :=
  ⟨(N.cosetRep q)⁻¹ * (g * N.cosetRep (g⁻¹ • q)), QuotientGroup.eq.mp <| by
    change (N.cosetRep q : G ⧸ N) = g • (N.cosetRep (g⁻¹ • q) : G ⧸ N)
    rw [N.mk_cosetRep, N.mk_cosetRep, smul_inv_smul]⟩

/-- Definitional unfolding of `Subgroup.schreierCocycle`. -/
theorem schreierCocycle_def {G : Type*} [Group G] (N : Subgroup G) (g : G) (q : G ⧸ N) :
    (N.schreierCocycle g q : G) = (N.cosetRep q)⁻¹ * (g * N.cosetRep (g⁻¹ • q)) := by rfl

/-- Coercion of `Subgroup.schreierCocycle` to the ambient group `G`. -/
@[simp, grind =]
theorem coe_schreierCocycle {G : Type*} [Group G] (N : Subgroup G) (g : G) (q : G ⧸ N) :
    (N.schreierCocycle g q : G) = (N.cosetRep q)⁻¹ * (g * N.cosetRep (g⁻¹ • q)) := by rfl

/-- Coset factorization `cosetRep q * schreierCocycle N g q = g * cosetRep (g⁻¹ • q)`. -/
@[grind =]
theorem cosetRep_mul_schreierCocycle {G : Type*} [Group G] (N : Subgroup G) (g : G) (q : G ⧸ N) :
    N.cosetRep q * (N.schreierCocycle g q : G) = g * N.cosetRep (g⁻¹ • q) := by simp

/-- Identity normalization `N.schreierCocycle 1 q = 1`. -/
@[simp, grind =]
theorem schreierCocycle_one {G : Type*} [Group G] (N : Subgroup G) (q : G ⧸ N) :
    N.schreierCocycle 1 q = 1 := by ext; simp

/-- Multiplicative cocycle law `c(g₁ * g₂, q) = c(g₁, q) * c(g₂, g₁⁻¹ • q)`. -/
theorem schreierCocycle_mul {G : Type*} [Group G] (N : Subgroup G) (g₁ g₂ : G) (q : G ⧸ N) :
    N.schreierCocycle (g₁ * g₂) q =
      N.schreierCocycle g₁ q * N.schreierCocycle g₂ (g₁⁻¹ • q) := by
  ext; simp [Subgroup.coe_mul, mul_inv_rev, mul_smul, mul_assoc]

/-- When `N` is an open subgroup of a topological group `G`, `g ↦ N.schreierCocycle g q` is
continuous on `G` for every coset `q : G ⧸ N`. -/
theorem continuous_schreierCocycle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsOpen (N : Set G)) (q : G ⧸ N) :
    Continuous fun g : G ↦ N.schreierCocycle g q := by
  have : DiscreteTopology (G ⧸ N) := discreteTopology_quotient_of_isOpen hN
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  have hsmul : Continuous fun g : G ↦ g⁻¹ • q := by
    have heq : (fun g : G ↦ g⁻¹ • q) = fun g : G ↦ ((g⁻¹ * N.cosetRep q : G) : G ⧸ N) :=
      funext fun g ↦ by change g⁻¹ • q = g⁻¹ • (N.cosetRep q : G ⧸ N); rw [N.mk_cosetRep]
    rw [heq]; exact QuotientGroup.continuous_mk.comp (continuous_inv.mul continuous_const)
  exact continuous_const.mul
    (continuous_id.mul ((continuous_of_discreteTopology (f := N.cosetRep)).comp hsmul))

end Subgroup

namespace ContRepresentation

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp

private lemma isJointlyContinuous_lp_of_continuousAt_one_single
    {𝕜 G α H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DecidableEq α] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {ρ : ContRepresentation 𝕜 G (lp (fun _ : α ↦ H) 2)} (hρ : ρ.IsUnitary)
    (hsingle : ∀ (a : α) (v : H), ContinuousAt (fun g : G ↦ ρ g (lp.single 2 a v)) 1) :
    ρ.IsJointlyContinuous := by
  let W : Submodule 𝕜 (lp (fun _ : α ↦ H) 2) :=
    { carrier := {f | ContinuousAt (fun g : G ↦ ρ g f) 1}
      zero_mem' := by
        change ContinuousAt (fun g : G ↦ ρ g 0) 1
        simpa only [map_zero] using continuousAt_const
      add_mem' := fun {f₁ f₂} h₁ h₂ ↦ by
        have h₁' : ContinuousAt (fun g : G ↦ ρ g f₁) 1 := h₁
        have h₂' : ContinuousAt (fun g : G ↦ ρ g f₂) 1 := h₂
        exact (h₁'.add h₂').congr (Eventually.of_forall fun g ↦ (map_add (ρ g) f₁ f₂).symm)
      smul_mem' := fun c {f} hf ↦ by
        have hf' : ContinuousAt (fun g : G ↦ ρ g f) 1 := hf
        exact (hf'.const_smul c).congr (Eventually.of_forall fun g ↦ (map_smul (ρ g) c f).symm) }
  have hW_closed : IsClosed (W : Set (lp (fun _ : α ↦ H) 2)) := by
    refine isClosed_of_closure_subset fun f hf ↦ ?_
    change ContinuousAt (fun g : G ↦ ρ g f) 1
    rw [ContinuousAt, map_one, one_apply_eq_self, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨w, hwW, hfw⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
    have hwW' : ContinuousAt (fun g : G ↦ ρ g w) 1 := hwW
    have hw1 : ∀ᶠ g in 𝓝 (1 : G), dist (ρ g w) w < ε / 3 := by
      simpa using Metric.tendsto_nhds.mp hwW'.tendsto (ε / 3) (by positivity)
    filter_upwards [hw1] with g hg
    calc dist (ρ g f) f ≤ dist (ρ g f) (ρ g w) + dist (ρ g w) w + dist w f :=
          dist_triangle4 _ _ _ _
      _ = dist f w + dist (ρ g w) w + dist f w := by rw [(hρ.isometry g).dist_eq, dist_comm w f]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hW_top : W = ⊤ := by
    rw [← hW_closed.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro u hu; ext a
    have h0 := (W.mem_orthogonal u).mp hu (lp.single 2 a (u a)) (hsingle a (u a))
    rw [lp.inner_single_left, inner_self_eq_zero] at h0; simp [h0]
  refine hρ.isJointlyContinuous_of_continuousAt_one fun f ↦ ?_
  have hfW : f ∈ W := by rw [hW_top]; trivial
  exact hfW

/-- **Quasi-regular coset representation** of `G` on `ℓ²(G ⧸ N, 𝕜)` acting by left translation. -/
noncomputable def quotientQuasiRegular (𝕜 G : Type*) [RCLike 𝕜] [Group G] (N : Subgroup G) :
    ContRepresentation 𝕜 G (lp (fun _ : G ⧸ N ↦ 𝕜) 2) :=
  lpPerm 𝕜 G (G ⧸ N)

/-- Definitional unfolding of `ContRepresentation.quotientQuasiRegular`. -/
theorem quotientQuasiRegular_def (𝕜 G : Type*) [RCLike 𝕜] [Group G] (N : Subgroup G) :
    quotientQuasiRegular 𝕜 G N = lpPerm 𝕜 G (G ⧸ N) := by rfl

/-- Pointwise evaluation of `ContRepresentation.quotientQuasiRegular`. -/
@[simp, grind =]
theorem quotientQuasiRegular_apply_apply {𝕜 G : Type*} [RCLike 𝕜] [Group G] {N : Subgroup G}
    (g : G) (f : lp (fun _ : G ⧸ N ↦ 𝕜) 2) (q : G ⧸ N) :
    (quotientQuasiRegular 𝕜 G N g f : G ⧸ N → 𝕜) q = f (g⁻¹ • q) := by
  rw [quotientQuasiRegular_def, lpPerm_apply_apply]

/-- `ContRepresentation.quotientQuasiRegular 𝕜 G N` is unitary. -/
theorem isUnitary_quotientQuasiRegular (𝕜 G : Type*) [RCLike 𝕜] [Group G] (N : Subgroup G) :
    (quotientQuasiRegular 𝕜 G N).IsUnitary :=
  isUnitary_lpPerm 𝕜 G (G ⧸ N)

/-- Action of `quotientQuasiRegular` on `lp.single 2 q c`. -/
@[simp]
theorem quotientQuasiRegular_single {𝕜 G : Type*} [RCLike 𝕜] [Group G] {N : Subgroup G}
    [DecidableEq (G ⧸ N)] (g : G) (q : G ⧸ N) (c : 𝕜) :
    quotientQuasiRegular 𝕜 G N g (lp.single 2 q c) = lp.single 2 (g • q) c := by
  rw [quotientQuasiRegular_def, lpPerm_single]

/-- When `N` is an open subgroup of a topological group `G`, `quotientQuasiRegular 𝕜 G N` is
strongly continuous. -/
theorem isJointlyContinuous_quotientQuasiRegular (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {N : Subgroup G} (hN : IsOpen (N : Set G)) :
    (quotientQuasiRegular 𝕜 G N).IsJointlyContinuous := by
  classical
  have : DiscreteTopology (G ⧸ N) := N.discreteTopology_quotient_of_isOpen hN
  refine isJointlyContinuous_lp_of_continuousAt_one_single
    (isUnitary_quotientQuasiRegular 𝕜 G N) fun q c ↦ ?_
  have hsmul : Continuous fun g : G ↦ g • q := by
    have heq : (fun g : G ↦ g • q) = fun g : G ↦ ((g * N.cosetRep q : G) : G ⧸ N) :=
      funext fun g ↦ by change g • q = g • (N.cosetRep q : G ⧸ N); rw [N.mk_cosetRep]
    rw [heq]; exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  have hloc : (fun g : G ↦ quotientQuasiRegular 𝕜 G N g (lp.single 2 q c)) =ᶠ[𝓝 1]
      fun _ ↦ lp.single 2 q c := by
    filter_upwards [(isOpen_discrete ({q} : Set (G ⧸ N))).preimage hsmul |>.mem_nhds
      (by simp : (1 : G) • q ∈ ({q} : Set (G ⧸ N)))] with g hg
    have hgq : g • q = q := Set.mem_singleton_iff.mp hg
    rw [quotientQuasiRegular_single, hgq]
  exact continuousAt_const.congr_of_eventuallyEq hloc

private lemma memℓp_quotientConstOne (𝕜 G : Type*) [RCLike 𝕜] [Group G] (N : Subgroup G)
    [Finite (G ⧸ N)] : Memℓp (fun _ : G ⧸ N ↦ (1 : 𝕜)) 2 := by
  cases nonempty_fintype (G ⧸ N)
  rw [memℓp_gen_iff two_toReal_pos]; exact Summable.of_finite

/-- Constant vector `q ↦ 1` in `ℓ²(G ⧸ N, 𝕜)` for a finite-index subgroup `N ≤ G`. -/
noncomputable def quotientConstOne (𝕜 G : Type*) [RCLike 𝕜] [Group G] (N : Subgroup G)
    [Finite (G ⧸ N)] : lp (fun _ : G ⧸ N ↦ 𝕜) 2 :=
  ⟨fun _ ↦ 1, memℓp_quotientConstOne 𝕜 G N⟩

/-- Definitional unfolding of `ContRepresentation.quotientConstOne`. -/
theorem quotientConstOne_def (𝕜 G : Type*) [RCLike 𝕜] [Group G] (N : Subgroup G)
    [Finite (G ⧸ N)] : (quotientConstOne 𝕜 G N : G ⧸ N → 𝕜) = fun _ ↦ 1 := by rfl

/-- Coordinate evaluation of `quotientConstOne 𝕜 G N`. -/
@[simp, grind =]
theorem quotientConstOne_apply {𝕜 G : Type*} [RCLike 𝕜] [Group G] {N : Subgroup G}
    [Finite (G ⧸ N)] (q : G ⧸ N) : (quotientConstOne 𝕜 G N : G ⧸ N → 𝕜) q = 1 := by rfl

/-- `quotientConstOne 𝕜 G N` is nonzero and fixed by `quotientQuasiRegular 𝕜 G N`. -/
theorem quotientConstOne_ne_zero_and_mem_invariants (𝕜 G : Type*) [RCLike 𝕜] [Group G]
    (N : Subgroup G) [Finite (G ⧸ N)] :
    quotientConstOne 𝕜 G N ≠ 0 ∧
      quotientConstOne 𝕜 G N ∈ (quotientQuasiRegular 𝕜 G N).invariants := by
  refine ⟨fun h0 ↦ ?_, (mem_invariants _).mpr fun g ↦ by ext q; simp⟩
  have h1 : (quotientConstOne 𝕜 G N : G ⧸ N → 𝕜) ((1 : G) : G ⧸ N) = 0 := by rw [h0]; rfl
  simp at h1

/-- For `[Finite (G ⧸ N)]`, `quotientQuasiRegular 𝕜 G N` has almost invariant vectors. -/
theorem quotientQuasiRegular_hasAlmostInvariantVectors (𝕜 G : Type*) [RCLike 𝕜] [Group G]
    (N : Subgroup G) [Finite (G ⧸ N)] :
    (quotientQuasiRegular 𝕜 G N).HasAlmostInvariantVectors :=
  hasAlmostInvariantVectors_of_invariant (quotientConstOne_ne_zero_and_mem_invariants 𝕜 G N).1
    (quotientConstOne_ne_zero_and_mem_invariants 𝕜 G N).2

private lemma memℓp_schreierInd {𝕜 G H : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (N : Subgroup G)
    {τ : ContRepresentation 𝕜 N H} (hτ : τ.IsUnitary) (g : G) (f : lp (fun _ : G ⧸ N ↦ H) 2) :
    Memℓp (fun q : G ⧸ N ↦ τ (N.schreierCocycle g q) (f (g⁻¹ • q))) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  simp_rw [hτ.norm_map]
  exact (Equiv.summable_iff (f := fun q : G ⧸ N ↦ ‖f q‖ ^ (2 : ℝ≥0∞).toReal)
    (MulAction.toPerm g⁻¹)).mpr ((lp.memℓp f).summable two_toReal_pos)

private noncomputable def schreierIndIsometry {𝕜 G H : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (N : Subgroup G)
    {τ : ContRepresentation 𝕜 N H} (hτ : τ.IsUnitary) (g : G) :
    lp (fun _ : G ⧸ N ↦ H) 2 →ₗᵢ[𝕜] lp (fun _ : G ⧸ N ↦ H) 2 where
  toFun f := ⟨fun q ↦ τ (N.schreierCocycle g q) (f (g⁻¹ • q)), memℓp_schreierInd N hτ g f⟩
  map_add' f₁ f₂ := by
    ext q; exact map_add (τ (N.schreierCocycle g q)) (f₁ (g⁻¹ • q)) (f₂ (g⁻¹ • q))
  map_smul' c f := by ext q; exact map_smul (τ (N.schreierCocycle g q)) c (f (g⁻¹ • q))
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    refine congrArg (· ^ _) <| (tsum_congr fun q ↦ ?_).trans
      (Equiv.tsum_eq (MulAction.toPerm g⁻¹) (fun q : G ⧸ N ↦ ‖f q‖ ^ (2 : ℝ≥0∞).toReal))
    change ‖τ (N.schreierCocycle g q) (f (g⁻¹ • q))‖ ^ (2 : ℝ≥0∞).toReal =
      ‖f (g⁻¹ • q)‖ ^ (2 : ℝ≥0∞).toReal
    rw [hτ.norm_map]

/-- **Unitary Schreier-induced representation** `Ind_N^G τ` on `ℓ²(G ⧸ N, H)` of a unitary
representation `τ` of `N ≤ G`. -/
noncomputable def finiteIndexInd {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (N : Subgroup G) {τ : ContRepresentation 𝕜 N H} (hτ : τ.IsUnitary) :
    ContRepresentation 𝕜 G (lp (fun _ : G ⧸ N ↦ H) 2) :=
  .ofMonoidHom
    { toFun g := (schreierIndIsometry N hτ g).toContinuousLinearMap
      map_one' := by ext f q; simp [schreierIndIsometry]
      map_mul' g₁ g₂ := by
        ext f q
        simp [schreierIndIsometry, N.schreierCocycle_mul, map_mul, mul_smul] }

/-- Definitional coordinate formula for `ContRepresentation.finiteIndexInd`. -/
theorem finiteIndexInd_def {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (N : Subgroup G) {τ : ContRepresentation 𝕜 N H} (hτ : τ.IsUnitary)
    (g : G) (f : lp (fun _ : G ⧸ N ↦ H) 2) :
    (finiteIndexInd N hτ g f : G ⧸ N → H) = fun q ↦ τ (N.schreierCocycle g q) (f (g⁻¹ • q)) := by
  rfl

/-- Pointwise evaluation of `ContRepresentation.finiteIndexInd`. -/
@[simp, grind =]
theorem finiteIndexInd_apply_apply {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {N : Subgroup G} {τ : ContRepresentation 𝕜 N H} (hτ : τ.IsUnitary)
    (g : G) (f : lp (fun _ : G ⧸ N ↦ H) 2) (q : G ⧸ N) :
    (finiteIndexInd N hτ g f : G ⧸ N → H) q = τ (N.schreierCocycle g q) (f (g⁻¹ • q)) := by rfl

/-- `ContRepresentation.finiteIndexInd N hτ` is unitary. -/
theorem isUnitary_finiteIndexInd {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (N : Subgroup G) {τ : ContRepresentation 𝕜 N H} (hτ : τ.IsUnitary) :
    (finiteIndexInd N hτ).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun g f ↦ (schreierIndIsometry N hτ g).norm_map f

/-- Action of `finiteIndexInd N hτ` on `lp.single 2 q v`. -/
@[simp]
theorem finiteIndexInd_single {𝕜 G H : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {N : Subgroup G} [DecidableEq (G ⧸ N)] {τ : ContRepresentation 𝕜 N H}
    (hτ : τ.IsUnitary) (g : G) (q : G ⧸ N) (v : H) :
    finiteIndexInd N hτ g (lp.single 2 q v) =
      lp.single 2 (g • q) (τ (N.schreierCocycle g (g • q)) v) := by
  ext r; rw [finiteIndexInd_apply_apply, lp.single_apply, lp.single_apply]
  by_cases hr : r = g • q
  · subst hr; simp [inv_smul_smul]
  · have hne : g⁻¹ • r ≠ q := fun h ↦ hr (by rw [← h, smul_inv_smul])
    simp [hr, hne]

/-- When `N` is an open subgroup of `G`, `H` is complete, and `τ` is strongly continuous,
`finiteIndexInd N hτ` is strongly continuous on `G`. -/
theorem isJointlyContinuous_finiteIndexInd {𝕜 G H : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {N : Subgroup G} (hN : IsOpen (N : Set G)) {τ : ContRepresentation 𝕜 N H}
    (hτ : τ.IsUnitary) (hsc : τ.IsJointlyContinuous) :
    (finiteIndexInd N hτ).IsJointlyContinuous := by
  classical
  have : DiscreteTopology (G ⧸ N) := N.discreteTopology_quotient_of_isOpen hN
  refine isJointlyContinuous_lp_of_continuousAt_one_single (isUnitary_finiteIndexInd N hτ)
    fun q v ↦ ?_
  have hsmul : Continuous fun g : G ↦ g • q := by
    have heq : (fun g : G ↦ g • q) = fun g : G ↦ ((g * N.cosetRep q : G) : G ⧸ N) :=
      funext fun g ↦ by change g • q = g • (N.cosetRep q : G ⧸ N); rw [N.mk_cosetRep]
    rw [heq]; exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  have hsingle_cont : Continuous fun w : H ↦ (lp.single 2 q w : lp (fun _ : G ⧸ N ↦ H) 2) := by
    refine Isometry.continuous (isometry_iff_dist_eq.mpr fun w₁ w₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← lp.single_sub,
      lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  have hmap_cont : Continuous fun g : G ↦
      (lp.single 2 q (τ (N.schreierCocycle g q) v) : lp (fun _ : G ⧸ N ↦ H) 2) :=
    hsingle_cont.comp (hsc.continuous_comp (N.continuous_schreierCocycle hN q) continuous_const)
  have hloc : (fun g : G ↦ finiteIndexInd N hτ g (lp.single 2 q v)) =ᶠ[𝓝 1]
      fun g : G ↦ lp.single 2 q (τ (N.schreierCocycle g q) v) := by
    filter_upwards [(isOpen_discrete ({q} : Set (G ⧸ N))).preimage hsmul |>.mem_nhds
      (by simp : (1 : G) • q ∈ ({q} : Set (G ⧸ N)))] with g hg
    have hgq : g • q = q := Set.mem_singleton_iff.mp hg
    rw [finiteIndexInd_single, hgq]
  exact hmap_cont.continuousAt.congr_of_eventuallyEq hloc

end ContRepresentation

namespace ContRepresentation.IsUnitary

private lemma norm_sq_sum_tmul_single {𝕜 α V : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (w : α → V) :
    ‖∑ a : α, w a ⊗ₜ[𝕜] (lp.single 2 a (1 : 𝕜) : lp (fun _ : α ↦ 𝕜) 2)‖ ^ 2 =
      ∑ a : α, ‖w a‖ ^ 2 := by
  have hinner : ⟪∑ a : α, w a ⊗ₜ[𝕜] (lp.single 2 a (1 : 𝕜) : lp (fun _ : α ↦ 𝕜) 2),
      ∑ b : α, w b ⊗ₜ[𝕜] (lp.single 2 b (1 : 𝕜) : lp (fun _ : α ↦ 𝕜) 2)⟫_𝕜 =
      ∑ a : α, ⟪w a, w a⟫_𝕜 := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ b : α,
        ⟪w a ⊗ₜ[𝕜] (lp.single 2 a (1 : 𝕜) : lp (fun _ : α ↦ 𝕜) 2),
          w b ⊗ₜ[𝕜] (lp.single 2 b (1 : 𝕜) : lp (fun _ : α ↦ 𝕜) 2)⟫_𝕜 =
          if a = b then ⟪w a, w b⟫_𝕜 else 0 := fun b ↦ by
      rw [TensorProduct.inner_tmul, lp.inner_single_left, lp.single_apply]
      by_cases hab : a = b <;> simp [hab]
    simp_rw [hterm]; simp
  have hre := congrArg RCLike.re hinner
  simpa only [inner_self_eq_norm_sq (𝕜 := 𝕜), map_sum] using hre

private lemma tprod_quotientQuasiRegular_sub_sum {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (N : Subgroup G) [Fintype (G ⧸ N)]
    [DecidableEq (G ⧸ N)] (π : ContRepresentation 𝕜 G V) (g : G) (v : V) :
    (π.tprod (quotientQuasiRegular 𝕜 G N)) g
        (∑ q : G ⧸ N, π (N.cosetRep q) v ⊗ₜ[𝕜] lp.single 2 q (1 : 𝕜)) -
      (∑ q : G ⧸ N, π (N.cosetRep q) v ⊗ₜ[𝕜] lp.single 2 q (1 : 𝕜)) =
      ∑ q : G ⧸ N, π (N.cosetRep q) ((π.restrict N.subtype) (N.schreierCocycle g q) v - v) ⊗ₜ[𝕜]
        lp.single 2 q (1 : 𝕜) := by
  rw [tprod_apply, map_sum]
  let f : G ⧸ N → V ⊗[𝕜] lp (fun _ : G ⧸ N ↦ 𝕜) 2 :=
    fun r ↦ π (g * N.cosetRep (g⁻¹ • r)) v ⊗ₜ[𝕜] lp.single 2 r (1 : 𝕜)
  have h1 : (∑ q : G ⧸ N, TensorProduct.mapL (π g) (quotientQuasiRegular 𝕜 G N g)
        (π (N.cosetRep q) v ⊗ₜ[𝕜] lp.single 2 q (1 : 𝕜))) =
      ∑ q : G ⧸ N, f ((MulAction.toPerm g) q) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [f]
    rw [MulAction.toPerm_apply, TensorProduct.mapL_tmul, quotientQuasiRegular_single,
      inv_smul_smul, map_mul, mul_apply_eq_comp]
  have h2 : (∑ r : G ⧸ N, f r) =
      ∑ r : G ⧸ N, π (N.cosetRep r) ((π.restrict N.subtype) (N.schreierCocycle g r) v) ⊗ₜ[𝕜]
        lp.single 2 r (1 : 𝕜) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [f]
    rw [← N.cosetRep_mul_schreierCocycle g r, map_mul, mul_apply_eq_comp]
  rw [h1, Equiv.sum_comp (MulAction.toPerm g) f, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← TensorProduct.sub_tmul, ← map_sub]

private lemma norm_schreierTransferVec {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (N : Subgroup G) [Fintype (G ⧸ N)]
    [DecidableEq (G ⧸ N)] {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary) {v : V} (hv : ‖v‖ = 1) :
    ‖(((Real.sqrt (Fintype.card (G ⧸ N) : ℝ))⁻¹ : ℝ) : 𝕜) •
        ∑ q : G ⧸ N, π (N.cosetRep q) v ⊗ₜ[𝕜] lp.single 2 q (1 : 𝕜)‖ = 1 ∧
      ∀ (g : G) {ε : ℝ}, 0 < ε →
        (∀ q : G ⧸ N, ‖(π.restrict N.subtype) (N.schreierCocycle g q) v - v‖ < ε) →
        ‖(π.tprod (quotientQuasiRegular 𝕜 G N)) g
            ((((Real.sqrt (Fintype.card (G ⧸ N) : ℝ))⁻¹ : ℝ) : 𝕜) •
              ∑ q : G ⧸ N, π (N.cosetRep q) v ⊗ₜ[𝕜] lp.single 2 q (1 : 𝕜)) -
          (((Real.sqrt (Fintype.card (G ⧸ N) : ℝ))⁻¹ : ℝ) : 𝕜) •
            ∑ q : G ⧸ N, π (N.cosetRep q) v ⊗ₜ[𝕜] lp.single 2 q (1 : 𝕜)‖ < ε := by
  have hc : (0 : ℝ) < Fintype.card (G ⧸ N) := Nat.cast_pos.mpr Fintype.card_pos
  have hrt : 0 < Real.sqrt (Fintype.card (G ⧸ N) : ℝ) := Real.sqrt_pos.mpr hc
  let ξ₀ : V ⊗[𝕜] lp (fun _ : G ⧸ N ↦ 𝕜) 2 :=
    ∑ q : G ⧸ N, π (N.cosetRep q) v ⊗ₜ[𝕜] lp.single 2 q (1 : 𝕜)
  have hnorm₀ : ‖ξ₀‖ = Real.sqrt (Fintype.card (G ⧸ N) : ℝ) := by
    have hsq : ‖ξ₀‖ ^ 2 = (Fintype.card (G ⧸ N) : ℝ) := by
      rw [norm_sq_sum_tmul_single]; simp [hπ.norm_map, hv]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hrt), hnorm₀,
      inv_mul_cancel₀ hrt.ne'], fun g ε hε hq ↦ ?_⟩
  rw [map_smul, ← smul_sub, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hrt),
    inv_mul_lt_iff₀ hrt]
  have hdisp_sq : ‖(π.tprod (quotientQuasiRegular 𝕜 G N)) g ξ₀ - ξ₀‖ ^ 2 <
      (Real.sqrt (Fintype.card (G ⧸ N) : ℝ) * ε) ^ 2 := by
    rw [tprod_quotientQuasiRegular_sub_sum, norm_sq_sum_tmul_single, mul_pow, Real.sq_sqrt hc.le]
    simp_rw [hπ.norm_map]
    calc (∑ q : G ⧸ N, ‖(π.restrict N.subtype) (N.schreierCocycle g q) v - v‖ ^ 2)
        < ∑ _q : G ⧸ N, ε ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦
          (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr (hq q)
      _ = (Fintype.card (G ⧸ N) : ℝ) * ε ^ 2 := by simp
  exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hdisp_sq

/-- **Schreier finite-index coset transfer.** For any finite-index subgroup `N ≤ G`
(`[Finite (G ⧸ N)]`) and unitary representation `π : ContRepresentation 𝕜 G V`, almost invariant
vectors on `π|_N` produce almost invariant vectors on `π ⊗ quotientQuasiRegular 𝕜 G N`. -/
theorem hasAlmostInvariantVectors_tprod_quotientQuasiRegular {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {N : Subgroup G} [Finite (G ⧸ N)]
    {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary)
    (hres : (π.restrict N.subtype).HasAlmostInvariantVectors) :
    (π.tprod (quotientQuasiRegular 𝕜 G N)).HasAlmostInvariantVectors := by
  classical
  cases nonempty_fintype (G ⧸ N)
  rw [hasAlmostInvariantVectors_def] at hres ⊢
  intro F ε hε
  let FN : Finset N := F.biUnion fun g ↦ Finset.univ.image fun q : G ⧸ N ↦ N.schreierCocycle g q
  obtain ⟨v, hv, hFN⟩ := hres FN ε hε
  have hvec := norm_schreierTransferVec N hπ hv
  refine ⟨_, hvec.1, fun g hg ↦ hvec.2 g hε fun q ↦ hFN _ ?_⟩
  exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩

/-- **Topological Schreier coset transfer for open finite-index subgroups.** When `N ≤ G` is open
and `[Finite (G ⧸ N)]`, compact-subset almost-invariant vectors on `π|_N` lift to compact-subset
almost-invariant vectors on `π ⊗ quotientQuasiRegular 𝕜 G N`. -/
theorem compact_almostInvariant_tprod_quotientQuasiRegular {𝕜 G V : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {N : Subgroup G} [Finite (G ⧸ N)] (hN : IsOpen (N : Set G)) {π : ContRepresentation 𝕜 G V}
    (hπ : π.IsUnitary)
    (hres : ∀ ⦃K : Set N⦄, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ v : V, ‖v‖ = 1 ∧ ∀ n ∈ K, ‖(π.restrict N.subtype) n v - v‖ < ε) :
    ∀ ⦃K : Set G⦄, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ w : V ⊗[𝕜] lp (fun _ : G ⧸ N ↦ 𝕜) 2,
      ‖w‖ = 1 ∧ ∀ g ∈ K, ‖(π.tprod (quotientQuasiRegular 𝕜 G N)) g w - w‖ < ε := by
  classical
  cases nonempty_fintype (G ⧸ N)
  intro K hK ε hε
  let KN : Set N := ⋃ q : G ⧸ N, (fun g : G ↦ N.schreierCocycle g q) '' K
  have hKN : IsCompact KN := isCompact_iUnion fun q ↦ hK.image (N.continuous_schreierCocycle hN q)
  obtain ⟨v, hv, hKN_v⟩ := hres hKN ε hε
  have hvec := norm_schreierTransferVec N hπ hv
  exact ⟨_, hvec.1, fun g hg ↦ hvec.2 g hε fun q ↦ hKN_v _ (Set.mem_iUnion.mpr ⟨q, g, hg, rfl⟩)⟩

/-- **Finite-index subgroup spectral-gap absorption equivalence.** Given a finite-index subgroup
`N ≤ G` (`[Finite (G ⧸ N)]`) on which tensor products preserve absence of almost invariant vectors,
a unitary representation `π` of `G` satisfies `¬ (π.tprod ρ).HasAlmostInvariantVectors` for all
unitary Hilbert representations `ρ` iff `¬ (π.restrict N.subtype).HasAlmostInvariantVectors`. -/
theorem forall_not_hasAlmostInvariantVectors_tprod_iff_restrict
    {𝕜 : Type u} {G : Type v} {V : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {N : Subgroup G} [Finite (G ⧸ N)]
    {π : ContRepresentation 𝕜 G V} (hπ : π.IsUnitary)
    (habs : ¬ (π.restrict N.subtype).HasAlmostInvariantVectors →
      ∀ (W : Type (max u v)) [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
        (ρ : ContRepresentation 𝕜 G W), ρ.IsUnitary →
        ¬ ((π.restrict N.subtype).tprod (ρ.restrict N.subtype)).HasAlmostInvariantVectors) :
    (∀ (W : Type (max u v)) [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
      (ρ : ContRepresentation 𝕜 G W), ρ.IsUnitary → ¬ (π.tprod ρ).HasAlmostInvariantVectors) ↔
      ¬ (π.restrict N.subtype).HasAlmostInvariantVectors := by
  refine ⟨fun hall hres ↦ hall (lp (fun _ : G ⧸ N ↦ 𝕜) 2) (quotientQuasiRegular 𝕜 G N)
      (isUnitary_quotientQuasiRegular 𝕜 G N)
      (hπ.hasAlmostInvariantVectors_tprod_quotientQuasiRegular hres),
    fun hnot W _ _ _ ρ hρ htprod ↦ habs hnot W ρ hρ ?_⟩
  have hres := htprod.restrict N.subtype
  have heq : (π.tprod ρ).restrict N.subtype = (π.restrict N.subtype).tprod (ρ.restrict N.subtype) :=
    DFunLike.ext _ _ fun _ ↦ by
      rw [restrict_apply, tprod_apply, tprod_apply, restrict_apply, restrict_apply]
  rwa [heq] at hres

end ContRepresentation.IsUnitary
