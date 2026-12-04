module

public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.InnerProductSpace.HodgeLaplacian

/-!
# Closed-Range Hilbert Complexes and Bounded Commuting Projections

Unbundled three-term closed-range Hilbert complexes `V₀ →[d₀] V₁ →[d₁] V₂`, their harmonic
subspaces `ker (d₀ d₀† + d₁† d₁)` and cohomology quotients `ker d₁ ⧸ (range d₀ ∩ ker d₁)`, the
three-way Hodge decomposition, closed subcomplexes with discrete asymmetry (`B_h¹ ≤ B¹` vs
`(B*)_h ⊈ B*` and `𝔥_h¹ ≠ 𝔥¹`), and the Arnold–Falk–Winther bounded commuting-projection theorem.

## Main declarations

* `ContinuousLinearMap.hodgeHarmonicSubspace`, `ContinuousLinearMap.hodgeHarmonicSubspace_def`,
  `ContinuousLinearMap.mem_hodgeHarmonicSubspace_iff`,
  `ContinuousLinearMap.isClosed_hodgeHarmonicSubspace`,
  `ContinuousLinearMap.hodgeHarmonicSubspace_eq_orthogonal_range_inf_ker`: harmonic subspace of
  two composable operators between Hilbert spaces.
* `ContinuousLinearMap.cocycleExactSubmodule`, `ContinuousLinearMap.cohomologySpace`,
  `ContinuousLinearMap.mem_cocycleExactSubmodule_iff`: exact cocycles and middle cohomology.
* `ContinuousLinearMap.ker_eq_range_sup_hodgeHarmonicSubspace`,
  `ContinuousLinearMap.existsUnique_cocycle_split`,
  `ContinuousLinearMap.harmonicCohomologyEquiv`,
  `ContinuousLinearMap.finrank_hodgeHarmonicSubspace_eq_finrank_cohomologySpace`: cocycle splitting
  and canonical harmonic-to-cohomology isomorphism under closed `range d₀`.
* `ContinuousLinearMap.sup_hodge_subspaces_eq_top`,
  `ContinuousLinearMap.existsUnique_hodge_decomposition`,
  `ContinuousLinearMap.starProjection_range_add_hodgeHarmonicSubspace_add_range_adjoint`,
  `ContinuousLinearMap.norm_sq_eq_hodge_components`, `ContinuousLinearMap.hodgeEquiv`,
  `ContinuousLinearMap.conj_hodgeEquiv_hodgeLaplacian`: three-way orthogonal Hodge decomposition
  and unitary equivalence under closed `range d₀` and `range d₁`.
* `ContinuousLinearMap.subcomplexDiff`, `ContinuousLinearMap.subcomplexDiff_range_map_le`,
  `ContinuousLinearMap.cohomologyInclusionMap`, `ContinuousLinearMap.cohomologyProjMap`,
  `ContinuousLinearMap.subcomplexCohomologyEquivOfDefect`,
  `ContinuousLinearMap.subcomplexCohomologyEquivOfHarmonicGap`,
  `ContinuousLinearMap.finrank_subcomplex_hodgeHarmonicSubspace_eq_of_harmonicGap`:
  closed subcomplex differentials, natural inclusion and projection cohomology maps, and
  Arnold–Falk–Winther cohomological isomorphism under either cochain-homotopy defect or the harmonic
  gap condition.
-/

@[expose] public section

noncomputable section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### Section 1: Harmonic Subspaces, Cohomology Quotients, and Cocycle Splitting -/

section HodgeHarmonicSubspace

variable {𝕜 V₀ V₁ V₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂] [CompleteSpace V₂]

/-- The harmonic subspace `ker (d₀ d₀† + d₁† d₁)` of two composable continuous linear maps
`d₀ : V₀ →L[𝕜] V₁` and `d₁ : V₁ →L[𝕜] V₂` between Hilbert spaces. -/
def hodgeHarmonicSubspace (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) : Submodule 𝕜 V₁ :=
  (d₀.hodgeLaplacian d₁).ker

/-- Unfolds `ContinuousLinearMap.hodgeHarmonicSubspace` as the kernel of the Hodge Laplacian. -/
theorem hodgeHarmonicSubspace_def (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.hodgeHarmonicSubspace d₁ = (d₀.hodgeLaplacian d₁).ker := rfl

/-- Membership characterization for `ContinuousLinearMap.hodgeHarmonicSubspace`. -/
@[simp, grind =]
theorem mem_hodgeHarmonicSubspace_iff (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (v : V₁) :
    v ∈ d₀.hodgeHarmonicSubspace d₁ ↔ adjoint d₀ v = 0 ∧ d₁ v = 0 := by
  rw [hodgeHarmonicSubspace_def, ker_hodgeLaplacian]; simp

/-- The harmonic subspace `d₀.hodgeHarmonicSubspace d₁` is closed in `V₁`. -/
theorem isClosed_hodgeHarmonicSubspace (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    IsClosed (d₀.hodgeHarmonicSubspace d₁ : Set V₁) := (d₀.hodgeLaplacian d₁).isClosed_ker

/-- The harmonic subspace `d₀.hodgeHarmonicSubspace d₁` is complete. -/
instance completeSpace_hodgeHarmonicSubspace (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    CompleteSpace ↥(d₀.hodgeHarmonicSubspace d₁) :=
  (isClosed_hodgeHarmonicSubspace d₀ d₁).completeSpace_coe

/-- The harmonic subspace equals `(range d₀)ᗮ ⊓ ker d₁`. -/
theorem hodgeHarmonicSubspace_eq_orthogonal_range_inf_ker (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.hodgeHarmonicSubspace d₁ = d₀.rangeᗮ ⊓ d₁.ker := by
  rw [hodgeHarmonicSubspace_def, ker_hodgeLaplacian, d₀.orthogonal_range]

/-- Every harmonic vector lies in `ker d₁`. -/
theorem hodgeHarmonicSubspace_le_ker (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.hodgeHarmonicSubspace d₁ ≤ d₁.ker := by
  rw [hodgeHarmonicSubspace_eq_orthogonal_range_inf_ker]; exact inf_le_right

/-- Every harmonic vector lies in `(range d₀)ᗮ`. -/
theorem hodgeHarmonicSubspace_le_orthogonal_range (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.hodgeHarmonicSubspace d₁ ≤ d₀.rangeᗮ := by
  rw [hodgeHarmonicSubspace_eq_orthogonal_range_inf_ker]; exact inf_le_left

/-- The adjoint pair `d₁† : V₂ →L[𝕜] V₁` and `d₀† : V₁ →L[𝕜] V₀` has the same harmonic subspace. -/
@[simp]
theorem hodgeHarmonicSubspace_adjoint (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    (adjoint d₁).hodgeHarmonicSubspace (adjoint d₀) = d₀.hodgeHarmonicSubspace d₁ := by
  rw [hodgeHarmonicSubspace_def, hodgeHarmonicSubspace_def, hodgeLaplacian_adjoint_adjoint]

/-- The coboundary space `range d₀` and the harmonic subspace `d₀.hodgeHarmonicSubspace d₁` are
mutually orthogonal. -/
theorem orthogonal_range_hodgeHarmonicSubspace (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.range ⟂ d₀.hodgeHarmonicSubspace d₁ :=
  (Submodule.isOrtho_iff_le.mpr (hodgeHarmonicSubspace_le_orthogonal_range d₀ d₁)).symm

/-- The coboundary space `range d₀` and the harmonic subspace `d₀.hodgeHarmonicSubspace d₁` are
disjoint. -/
theorem disjoint_range_hodgeHarmonicSubspace (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    Disjoint d₀.range (d₀.hodgeHarmonicSubspace d₁) :=
  (orthogonal_range_hodgeHarmonicSubspace d₀ d₁).disjoint

end HodgeHarmonicSubspace

section CohomologyDefs

variable {𝕜 V₀ V₁ V₂ : Type*} [Ring 𝕜]
  [AddCommGroup V₀] [Module 𝕜 V₀] [TopologicalSpace V₀]
  [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
  [AddCommGroup V₂] [Module 𝕜 V₂] [TopologicalSpace V₂]

/-- The exact cocycles inside `ker d₁`, namely `(range d₀).comap d₁.ker.subtype`. -/
def cocycleExactSubmodule (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) : Submodule 𝕜 d₁.ker :=
  (LinearMap.range (d₀ : V₀ →ₗ[𝕜] V₁)).comap d₁.ker.subtype

/-- Unfolds `ContinuousLinearMap.cocycleExactSubmodule`. -/
theorem cocycleExactSubmodule_def (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.cocycleExactSubmodule d₁ = (LinearMap.range (d₀ : V₀ →ₗ[𝕜] V₁)).comap d₁.ker.subtype := rfl

/-- Membership characterization for `ContinuousLinearMap.cocycleExactSubmodule`. -/
@[simp, grind =]
theorem mem_cocycleExactSubmodule_iff (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (v : d₁.ker) :
    v ∈ d₀.cocycleExactSubmodule d₁ ↔ (v : V₁) ∈ LinearMap.range (d₀ : V₀ →ₗ[𝕜] V₁) := Iff.rfl

/-- The middle cohomology space `ker d₁ ⧸ (range d₀ ∩ ker d₁)` of two composable operators
`d₀ : V₀ →L[𝕜] V₁` and `d₁ : V₁ →L[𝕜] V₂`. -/
abbrev cohomologySpace (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) : Type _ :=
  d₁.ker ⧸ d₀.cocycleExactSubmodule d₁

/-- Unfolds `ContinuousLinearMap.cohomologySpace`. -/
theorem cohomologySpace_def (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.cohomologySpace d₁ = (d₁.ker ⧸ d₀.cocycleExactSubmodule d₁) := rfl

/-- If `d₁ ∘L d₀ = 0`, then `range d₀ ≤ ker d₁`. -/
theorem range_le_ker_of_comp_eq_zero {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) : d₀.range ≤ d₁.ker := by
  rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker]; exact DFunLike.congr_fun hcomp u

/-- The image of `d₀.cocycleExactSubmodule d₁` in `V₁` is always contained in `range d₀`. -/
theorem map_subtype_cocycleExactSubmodule_le (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    (d₀.cocycleExactSubmodule d₁).map d₁.ker.subtype ≤ d₀.range := by
  rintro _ ⟨v, hv, rfl⟩; exact hv

/-- When `d₁ ∘L d₀ = 0`, the image of `d₀.cocycleExactSubmodule d₁` in `V₁` equals `range d₀`. -/
theorem map_subtype_cocycleExactSubmodule_eq {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) : (d₀.cocycleExactSubmodule d₁).map d₁.ker.subtype = d₀.range := by
  rw [cocycleExactSubmodule_def, Submodule.map_comap_eq, Submodule.range_subtype]
  exact inf_of_le_right (range_le_ker_of_comp_eq_zero hcomp)

end CohomologyDefs

section CocycleSplit

variable {𝕜 V₀ V₁ V₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂] [CompleteSpace V₂]

/-- For a complex `d₁ ∘L d₀ = 0` with closed `range d₀`, the cocycle space `ker d₁` splits as the
orthogonal supremum `range d₀ ⊔ d₀.hodgeHarmonicSubspace d₁`. -/
theorem ker_eq_range_sup_hodgeHarmonicSubspace {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁)) :
    d₁.ker = d₀.range ⊔ d₀.hodgeHarmonicSubspace d₁ := by
  have : CompleteSpace d₀.range := hd₀.completeSpace_coe
  rw [hodgeHarmonicSubspace_eq_orthogonal_range_inf_ker]
  exact (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    (range_le_ker_of_comp_eq_zero hcomp)).symm

/-- For a complex `d₁ ∘L d₀ = 0` with closed `range d₀`, every cocycle `v ∈ ker d₁` decomposes
uniquely as `v = b + h` with `b ∈ range d₀` and `h ∈ d₀.hodgeHarmonicSubspace d₁`. -/
theorem existsUnique_cocycle_split {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁)) {v : V₁} (hv : v ∈ d₁.ker) :
    ∃! p : ↥d₀.range × ↥(d₀.hodgeHarmonicSubspace d₁), (p.1 : V₁) + (p.2 : V₁) = v := by
  have : CompleteSpace d₀.range := hd₀.completeSpace_coe
  let b : d₀.range := d₀.range.orthogonalProjectionOnto v
  have hsub : v - (b : V₁) ∈ d₁.ker :=
    d₁.ker.sub_mem hv (range_le_ker_of_comp_eq_zero hcomp b.2)
  have horth : v - (b : V₁) ∈ d₀.rangeᗮ := by simp [b]
  have hh : v - (b : V₁) ∈ d₀.hodgeHarmonicSubspace d₁ := by
    rw [hodgeHarmonicSubspace_eq_orthogonal_range_inf_ker]; exact ⟨horth, hsub⟩
  refine ⟨(b, ⟨v - (b : V₁), hh⟩), add_sub_cancel _ _, ?_⟩
  rintro ⟨b', h'⟩ hsum
  have hdiff : (b' : V₁) - (b : V₁) = (v - (b : V₁)) - (h' : V₁) := by rw [← hsum]; abel
  have hmem : (b' : V₁) - (b : V₁) ∈ d₀.range ⊓ d₀.hodgeHarmonicSubspace d₁ :=
    ⟨d₀.range.sub_mem b'.2 b.2, hdiff ▸ (d₀.hodgeHarmonicSubspace d₁).sub_mem hh h'.2⟩
  rw [(disjoint_range_hodgeHarmonicSubspace d₀ d₁).eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
  ext
  · exact hmem
  · simp [← hsum, hmem]

/-- On a cocycle `v ∈ ker d₁`, the orthogonal projection onto `d₀.hodgeHarmonicSubspace d₁`
equals `v - d₀.range.starProjection v`. -/
theorem starProjection_hodgeHarmonicSubspace_eq_sub {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) [d₀.range.HasOrthogonalProjection] {v : V₁} (hv : v ∈ d₁.ker) :
    (d₀.hodgeHarmonicSubspace d₁).starProjection v = v - d₀.range.starProjection v := by
  have hsub : v - d₀.range.starProjection v ∈ d₀.hodgeHarmonicSubspace d₁ := by
    rw [hodgeHarmonicSubspace_eq_orthogonal_range_inf_ker]
    exact ⟨d₀.range.sub_starProjection_mem_orthogonal v,
      d₁.ker.sub_mem hv (range_le_ker_of_comp_eq_zero hcomp (d₀.range.starProjection_apply_mem v))⟩
  have horth : v - (v - d₀.range.starProjection v) ∈ (d₀.hodgeHarmonicSubspace d₁)ᗮ := by
    rw [sub_sub_cancel]
    exact Submodule.isOrtho_iff_le.mp (orthogonal_range_hodgeHarmonicSubspace d₀ d₁)
      (d₀.range.starProjection_apply_mem v)
  exact Submodule.eq_starProjection_of_mem_orthogonal hsub horth

/-- Canonical linear equivalence `d₀.hodgeHarmonicSubspace d₁ ≃ₗ[𝕜] d₀.cohomologySpace d₁` for a
complex `d₁ ∘L d₀ = 0` with closed `range d₀`. -/
def harmonicCohomologyEquiv (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁)) :
    ↥(d₀.hodgeHarmonicSubspace d₁) ≃ₗ[𝕜] d₀.cohomologySpace d₁ where
  toFun h := Submodule.Quotient.mk ⟨(h : V₁), hodgeHarmonicSubspace_le_ker d₀ d₁ h.2⟩
  invFun := Submodule.liftQ (d₀.cocycleExactSubmodule d₁)
    (((d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto :
      V₁ →ₗ[𝕜] d₀.hodgeHarmonicSubspace d₁).comp d₁.ker.subtype)
    (fun v hv ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, coe_coe,
        Submodule.orthogonalProjectionOnto_eq_zero_iff]
      exact Submodule.isOrtho_iff_le.mp (orthogonal_range_hodgeHarmonicSubspace d₀ d₁)
        ((mem_cocycleExactSubmodule_iff d₀ d₁ v).mp hv))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv h := by
    change (d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto (h : V₁) = h
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self h
  right_inv q := by
    have : CompleteSpace d₀.range := hd₀.completeSpace_coe
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change Submodule.Quotient.mk
          ⟨((d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto (v : V₁) : V₁),
            hodgeHarmonicSubspace_le_ker d₀ d₁
              ((d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto (v : V₁)).2⟩ =
        Submodule.Quotient.mk v
      rw [Submodule.Quotient.eq, mem_cocycleExactSubmodule_iff]
      change ((d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto (v : V₁) : V₁) - (v : V₁) ∈
        d₀.range
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        starProjection_hodgeHarmonicSubspace_eq_sub hcomp v.2]
      simp

/-- Evaluation of `ContinuousLinearMap.harmonicCohomologyEquiv`. -/
@[simp, grind =]
theorem harmonicCohomologyEquiv_apply (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁))
    (h : d₀.hodgeHarmonicSubspace d₁) :
    d₀.harmonicCohomologyEquiv d₁ hcomp hd₀ h =
      Submodule.Quotient.mk ⟨(h : V₁), hodgeHarmonicSubspace_le_ker d₀ d₁ h.2⟩ :=
  rfl

/-- Evaluation of `(ContinuousLinearMap.harmonicCohomologyEquiv).symm` on a cohomology class. -/
@[simp, grind =]
theorem harmonicCohomologyEquiv_symm_apply (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁)) (v : d₁.ker) :
    (d₀.harmonicCohomologyEquiv d₁ hcomp hd₀).symm (Submodule.Quotient.mk v) =
      (d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto (v : V₁) :=
  rfl

/-- Coerced to `V₁`, the inverse of `harmonicCohomologyEquiv` acts on `[v]` by
`(v : V₁) - d₀.range.starProjection (v : V₁)`. -/
theorem coe_harmonicCohomologyEquiv_symm_apply (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hcomp : d₁ ∘L d₀ = 0) [d₀.range.HasOrthogonalProjection] (v : d₁.ker) :
    ((d₀.harmonicCohomologyEquiv d₁ hcomp
      (by rw [← d₀.range.orthogonal_orthogonal]; exact d₀.rangeᗮ.isClosed_orthogonal)).symm
        (Submodule.Quotient.mk v) : V₁) =
      (v : V₁) - d₀.range.starProjection (v : V₁) := by
  rw [harmonicCohomologyEquiv_symm_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    starProjection_hodgeHarmonicSubspace_eq_sub hcomp v.2]

/-- The harmonic subspace and the middle cohomology space have the same `Module.finrank`. -/
theorem finrank_hodgeHarmonicSubspace_eq_finrank_cohomologySpace (d₀ : V₀ →L[𝕜] V₁)
    (d₁ : V₁ →L[𝕜] V₂) (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁)) :
    Module.finrank 𝕜 ↥(d₀.hodgeHarmonicSubspace d₁) = Module.finrank 𝕜 (d₀.cohomologySpace d₁) :=
  (d₀.harmonicCohomologyEquiv d₁ hcomp hd₀).finrank_eq

end CocycleSplit

/-! ### Section 2: Three-Way Hodge Decomposition -/

section HodgeDecomposition

variable {𝕜 V₀ V₁ V₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂] [CompleteSpace V₂]

omit [CompleteSpace V₀] in
/-- When `d₁ ∘L d₀ = 0`, `range d₀` and `range (adjoint d₁)` are mutually orthogonal. -/
theorem orthogonal_range_range_adjoint {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) :
    d₀.range ⟂ (adjoint d₁).range := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨u, rfl⟩ _ ⟨y, rfl⟩
  change ⟪d₀ u, adjoint d₁ y⟫_𝕜 = 0
  rw [adjoint_inner_right, ← comp_apply, hcomp, zero_apply, inner_zero_left]

/-- The harmonic subspace `d₀.hodgeHarmonicSubspace d₁` and `range (adjoint d₁)` are mutually
orthogonal. -/
theorem orthogonal_hodgeHarmonicSubspace_range_adjoint (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    d₀.hodgeHarmonicSubspace d₁ ⟂ (adjoint d₁).range := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro h hh _ ⟨y, rfl⟩
  have hd : d₁ h = 0 := (mem_hodgeHarmonicSubspace_iff d₀ d₁ h).mp hh |>.2
  change ⟪h, adjoint d₁ y⟫_𝕜 = 0
  rw [adjoint_inner_right, hd, inner_zero_left]

/-- For a closed-range complex (`d₁ ∘L d₀ = 0`, `range d₀` and `range d₁` closed), the three
Hodge subspaces span `V₁`. -/
theorem sup_hodge_subspaces_eq_top {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁))
    (hd₁ : IsClosed (d₁.range : Set V₂)) :
    d₀.range ⊔ d₀.hodgeHarmonicSubspace d₁ ⊔ (adjoint d₁).range = ⊤ := by
  have : CompleteSpace d₁.ker := d₁.isClosed_ker.completeSpace_coe
  rw [← ker_eq_range_sup_hodgeHarmonicSubspace hcomp hd₀,
    range_adjoint_eq_orthogonal_ker_of_isClosed_range d₁ hd₁]
  exact d₁.ker.sup_orthogonal_of_hasOrthogonalProjection

/-- Existence and uniqueness of the three-way Hodge decomposition of any vector `v : V₁` for a
closed-range complex. -/
theorem existsUnique_hodge_decomposition {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁))
    (hd₁ : IsClosed (d₁.range : Set V₂)) (v : V₁) :
    ∃! p : ↥d₀.range × ↥(d₀.hodgeHarmonicSubspace d₁) × ↥(adjoint d₁).range,
      (p.1 : V₁) + (p.2.1 : V₁) + (p.2.2 : V₁) = v := by
  have : CompleteSpace d₀.range := hd₀.completeSpace_coe
  have : CompleteSpace (adjoint d₁).range :=
    (isClosed_range_adjoint_of_isClosed_range d₁ hd₁).completeSpace_coe
  have : CompleteSpace d₁.ker := d₁.isClosed_ker.completeSpace_coe
  let vKer : d₁.ker := d₁.ker.orthogonalProjectionOnto v
  let c : (adjoint d₁).range := ⟨v - (vKer : V₁), by
    rw [range_adjoint_eq_orthogonal_ker_of_isClosed_range d₁ hd₁]; simp [vKer]⟩
  obtain ⟨⟨b, h⟩, hbh, _⟩ := existsUnique_cocycle_split hcomp hd₀ vKer.2
  refine ⟨(b, h, c), by simp only [c, hbh, add_sub_cancel], ?_⟩
  rintro ⟨b', h', c'⟩ hsum
  have h01 := orthogonal_range_hodgeHarmonicSubspace d₀ d₁
  have hbh' : (b' : V₁) + (h' : V₁) ∈ d₁.ker := d₁.ker.add_mem
    (range_le_ker_of_comp_eq_zero hcomp b'.2) (hodgeHarmonicSubspace_le_ker d₀ d₁ h'.2)
  have hc' : (c' : V₁) ∈ d₁.kerᗮ := by
    rw [← range_adjoint_eq_orthogonal_ker_of_isClosed_range d₁ hd₁]; exact c'.2
  have hvker_eq : (vKer : V₁) = (b' : V₁) + (h' : V₁) :=
    Submodule.eq_starProjection_of_mem_orthogonal' hbh' hc' hsum.symm
  have hc_eq : (c' : V₁) = (c : V₁) := by
    change (c' : V₁) = v - (vKer : V₁); rw [hvker_eq, ← hsum]; abel
  have hbh_eq : (b' : V₁) + (h' : V₁) = (b : V₁) + (h : V₁) := by rw [← hvker_eq, hbh]
  have hbh_diff : (b' : V₁) - (b : V₁) = (h : V₁) - (h' : V₁) :=
    sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hbh_eq)
  have hbot : (b' : V₁) - (b : V₁) ∈ d₀.range ⊓ d₀.hodgeHarmonicSubspace d₁ :=
    ⟨d₀.range.sub_mem b'.2 b.2, hbh_diff ▸ (d₀.hodgeHarmonicSubspace d₁).sub_mem h.2 h'.2⟩
  rw [h01.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
  have hh_eq : (h' : V₁) = (h : V₁) :=
    (sub_eq_zero.mp (by rw [← hbh_diff, hbot, sub_self])).symm
  exact Prod.ext (Subtype.ext hbot) (Prod.ext (Subtype.ext hh_eq) (Subtype.ext hc_eq))

/-- Pythagorean norm-squared identity for any decomposition along the three mutually orthogonal
Hodge subspaces. -/
theorem norm_sq_eq_add_add_of_hodge_split {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) {b h c : V₁} (hb : b ∈ d₀.range)
    (hh : h ∈ d₀.hodgeHarmonicSubspace d₁) (hc : c ∈ (adjoint d₁).range) :
    ‖b + h + c‖ ^ 2 = ‖b‖ ^ 2 + ‖h‖ ^ 2 + ‖c‖ ^ 2 := by
  have hbh_ortho : ⟪b, h⟫_𝕜 = 0 := (orthogonal_range_hodgeHarmonicSubspace d₀ d₁).inner_eq hb hh
  have hbc_ortho : ⟪b, c⟫_𝕜 = 0 := (orthogonal_range_range_adjoint hcomp).inner_eq hb hc
  have hhc_ortho : ⟪h, c⟫_𝕜 = 0 :=
    (orthogonal_hodgeHarmonicSubspace_range_adjoint d₀ d₁).inner_eq hh hc
  have h1 : ⟪b + h, c⟫_𝕜 = 0 := by rw [inner_add_left, hbc_ortho, hhc_ortho, add_zero]
  have hpy1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (b + h) c h1
  have hpy2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero b h hbh_ortho
  simp only [sq]
  linarith [hpy1, hpy2]

/-- The sum of the orthogonal projections onto `range d₀` and `d₀.hodgeHarmonicSubspace d₁` equals
the orthogonal projection onto `ker d₁`. -/
theorem starProjection_range_add_hodgeHarmonicSubspace_eq {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) [d₀.range.HasOrthogonalProjection] :
    d₀.range.starProjection + (d₀.hodgeHarmonicSubspace d₁).starProjection =
      have : CompleteSpace d₁.ker := d₁.isClosed_ker.completeSpace_coe
      d₁.ker.starProjection := by
  have : CompleteSpace d₁.ker := d₁.isClosed_ker.completeSpace_coe
  have hd₀ : IsClosed (d₀.range : Set V₁) := by
    rw [← d₀.range.orthogonal_orthogonal]; exact d₀.rangeᗮ.isClosed_orthogonal
  have hker := ker_eq_range_sup_hodgeHarmonicSubspace hcomp hd₀
  have : (d₀.range ⊔ d₀.hodgeHarmonicSubspace d₁).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho
      (orthogonal_range_hodgeHarmonicSubspace d₀ d₁)
  rw [← Submodule.starProjection_sup_of_isOrtho (orthogonal_range_hodgeHarmonicSubspace d₀ d₁)]
  congr 1; exact hker.symm

/-- Partition of unity for the three Hodge orthogonal projections on `V₁`. -/
theorem starProjection_range_add_hodgeHarmonicSubspace_add_range_adjoint {d₀ : V₀ →L[𝕜] V₁}
    {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0) [d₀.range.HasOrthogonalProjection]
    [(adjoint d₁).range.HasOrthogonalProjection] :
    d₀.range.starProjection + (d₀.hodgeHarmonicSubspace d₁).starProjection +
        (adjoint d₁).range.starProjection =
      ContinuousLinearMap.id 𝕜 V₁ := by
  have : CompleteSpace d₁.ker := d₁.isClosed_ker.completeSpace_coe
  have hd₁_adj : IsClosed ((adjoint d₁).range : Set V₁) := by
    rw [← (adjoint d₁).range.orthogonal_orthogonal]
    exact (adjoint d₁).rangeᗮ.isClosed_orthogonal
  have hd₁ : IsClosed (d₁.range : Set V₂) := (isClosed_range_adjoint_iff d₁).mp hd₁_adj
  rw [starProjection_range_add_hodgeHarmonicSubspace_eq hcomp]
  have hr : (adjoint d₁).range = d₁.kerᗮ :=
    range_adjoint_eq_orthogonal_ker_of_isClosed_range d₁ hd₁
  ext v
  simp only [add_apply, id_apply]
  have hr' : (adjoint d₁).range.starProjection v = d₁.kerᗮ.starProjection v := by
    have hmem : d₁.kerᗮ.starProjection v ∈ (adjoint d₁).range := by
      rw [hr]; exact d₁.kerᗮ.starProjection_apply_mem v
    have horth : v - d₁.kerᗮ.starProjection v ∈ (adjoint d₁).rangeᗮ := by
      rw [hr, d₁.ker.starProjection_orthogonal_val, sub_sub_cancel]
      exact d₁.ker.le_orthogonal_orthogonal (d₁.ker.starProjection_apply_mem v)
    exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth
  rw [hr', d₁.ker.starProjection_add_starProjection_orthogonal v]

/-- Pointwise three-way Hodge projection decomposition `v = P_{B¹} v + P_{𝔥¹} v + P_{B*} v`. -/
theorem starProjection_range_add_hodgeHarmonicSubspace_add_range_adjoint_apply {d₀ : V₀ →L[𝕜] V₁}
    {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0) [d₀.range.HasOrthogonalProjection]
    [(adjoint d₁).range.HasOrthogonalProjection] (v : V₁) :
    d₀.range.starProjection v + (d₀.hodgeHarmonicSubspace d₁).starProjection v +
        (adjoint d₁).range.starProjection v =
      v := by
  simpa using
    DFunLike.congr_fun
      (starProjection_range_add_hodgeHarmonicSubspace_add_range_adjoint hcomp) v

/-- Pythagorean norm-squared identity for the three Hodge orthogonal projections. -/
theorem norm_sq_eq_hodge_components {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) [d₀.range.HasOrthogonalProjection]
    [(adjoint d₁).range.HasOrthogonalProjection] (v : V₁) :
    ‖v‖ ^ 2 =
      ‖d₀.range.starProjection v‖ ^ 2 +
        ‖(d₀.hodgeHarmonicSubspace d₁).starProjection v‖ ^ 2 +
        ‖(adjoint d₁).range.starProjection v‖ ^ 2 := by
  conv_lhs =>
    rw [← starProjection_range_add_hodgeHarmonicSubspace_add_range_adjoint_apply hcomp v]
  exact norm_sq_eq_add_add_of_hodge_split hcomp
    (d₀.range.starProjection_apply_mem v)
    ((d₀.hodgeHarmonicSubspace d₁).starProjection_apply_mem v)
    ((adjoint d₁).range.starProjection_apply_mem v)

/-- Unitary Hodge decomposition equivalence
`V₁ ≃ₗᵢ[𝕜] WithLp 2 (↥d₀.range × WithLp 2 (↥(d₀.hodgeHarmonicSubspace d₁) × ↥(adjoint d₁).range))`
for a closed-range complex. -/
def hodgeEquiv (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hd₁ : IsClosed (d₁.range : Set V₂)) :
    V₁ ≃ₗᵢ[𝕜]
      WithLp 2 (↥d₀.range × WithLp 2 (↥(d₀.hodgeHarmonicSubspace d₁) × ↥(adjoint d₁).range)) :=
  have : CompleteSpace d₀.range := hd₀.completeSpace_coe
  have : CompleteSpace (adjoint d₁).range :=
    (isClosed_range_adjoint_of_isClosed_range d₁ hd₁).completeSpace_coe
  Submodule.orthogonalSumThreeEquiv d₀.range (d₀.hodgeHarmonicSubspace d₁) (adjoint d₁).range
    (orthogonal_range_hodgeHarmonicSubspace d₀ d₁)
    (orthogonal_range_range_adjoint hcomp)
    (orthogonal_hodgeHarmonicSubspace_range_adjoint d₀ d₁)
    (sup_hodge_subspaces_eq_top hcomp hd₀ hd₁)

/-- Unfolds `ContinuousLinearMap.hodgeEquiv` in terms of `Submodule.orthogonalSumThreeEquiv`. -/
theorem hodgeEquiv_def (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hd₁ : IsClosed (d₁.range : Set V₂)) :
    hodgeEquiv d₀ d₁ hcomp hd₀ hd₁ =
      have : CompleteSpace d₀.range := hd₀.completeSpace_coe
      have : CompleteSpace (adjoint d₁).range :=
        (isClosed_range_adjoint_of_isClosed_range d₁ hd₁).completeSpace_coe
      Submodule.orthogonalSumThreeEquiv d₀.range (d₀.hodgeHarmonicSubspace d₁) (adjoint d₁).range
        (orthogonal_range_hodgeHarmonicSubspace d₀ d₁)
        (orthogonal_range_range_adjoint hcomp)
        (orthogonal_hodgeHarmonicSubspace_range_adjoint d₀ d₁)
        (sup_hodge_subspaces_eq_top hcomp hd₀ hd₁) :=
  rfl

/-- First coordinate (exact component in `range d₀`) of `ContinuousLinearMap.hodgeEquiv`. -/
@[simp, grind =]
theorem hodgeEquiv_apply_fst (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hd₁ : IsClosed (d₁.range : Set V₂))
    [d₀.range.HasOrthogonalProjection] (v : V₁) :
    (hodgeEquiv d₀ d₁ hcomp hd₀ hd₁ v).fst = d₀.range.orthogonalProjectionOnto v := by
  rw [hodgeEquiv_def, Submodule.orthogonalSumThreeEquiv_apply_fst]

/-- Second coordinate (harmonic component in `d₀.hodgeHarmonicSubspace d₁`) of
`ContinuousLinearMap.hodgeEquiv`. -/
@[simp, grind =]
theorem hodgeEquiv_apply_snd_fst (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hd₁ : IsClosed (d₁.range : Set V₂)) (v : V₁) :
    (hodgeEquiv d₀ d₁ hcomp hd₀ hd₁ v).snd.fst =
      (d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto v := by
  rw [hodgeEquiv_def, Submodule.orthogonalSumThreeEquiv_apply_snd_fst]

/-- Third coordinate (coexact component in `range (adjoint d₁)`) of
`ContinuousLinearMap.hodgeEquiv`. -/
@[simp, grind =]
theorem hodgeEquiv_apply_snd_snd (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hd₁ : IsClosed (d₁.range : Set V₂))
    [(adjoint d₁).range.HasOrthogonalProjection] (v : V₁) :
    (hodgeEquiv d₀ d₁ hcomp hd₀ hd₁ v).snd.snd =
      (adjoint d₁).range.orthogonalProjectionOnto v := by
  rw [hodgeEquiv_def, Submodule.orthogonalSumThreeEquiv_apply_snd_snd]

/-- Inverse of `ContinuousLinearMap.hodgeEquiv`, summing the three orthogonal components. -/
@[simp, grind =]
theorem hodgeEquiv_symm_apply (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hd₁ : IsClosed (d₁.range : Set V₂))
    (p : WithLp 2 (↥d₀.range × WithLp 2 (↥(d₀.hodgeHarmonicSubspace d₁) × ↥(adjoint d₁).range))) :
    (hodgeEquiv d₀ d₁ hcomp hd₀ hd₁).symm p = (p.fst : V₁) + (p.snd.fst : V₁) + (p.snd.snd : V₁) :=
  rfl

private lemma hodgeLaplacian_mapsTo_range {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) : ∀ x ∈ d₀.range, (d₀.hodgeLaplacian d₁) x ∈ d₀.range := by
  intro x hx
  have hxker : d₁ x = 0 := range_le_ker_of_comp_eq_zero hcomp hx
  rw [hodgeLaplacian_apply, hxker, map_zero, add_zero]
  exact LinearMap.mem_range_self _ _

private lemma hodgeLaplacian_mapsTo_hodgeHarmonicSubspace (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) :
    ∀ x ∈ d₀.hodgeHarmonicSubspace d₁,
      (d₀.hodgeLaplacian d₁) x ∈ d₀.hodgeHarmonicSubspace d₁ := by
  intro x hx
  have h0 : (d₀.hodgeLaplacian d₁) x = 0 := LinearMap.mem_ker.mp hx
  rw [h0]
  exact zero_mem _

private lemma hodgeLaplacian_mapsTo_range_adjoint {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) :
    ∀ x ∈ (adjoint d₁).range, (d₀.hodgeLaplacian d₁) x ∈ (adjoint d₁).range := by
  intro x hx
  have horth : x ∈ d₀.rangeᗮ :=
    Submodule.isOrtho_iff_le.mp (orthogonal_range_range_adjoint hcomp).symm hx
  rw [d₀.orthogonal_range] at horth
  have hadj : adjoint d₀ x = 0 := LinearMap.mem_ker.mp horth
  rw [hodgeLaplacian_apply, hadj, map_zero, zero_add]
  exact LinearMap.mem_range_self _ _

/-- Conjugating `d₀.hodgeLaplacian d₁` by `ContinuousLinearMap.hodgeEquiv` yields a
block-diagonal `3 × 3` operator with vanishing middle harmonic block. -/
theorem conj_hodgeEquiv_hodgeLaplacian (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁))
    (hd₁ : IsClosed (d₁.range : Set V₂))
    [CompleteSpace d₀.range] [CompleteSpace (adjoint d₁).range] :
    (hodgeEquiv d₀ d₁ hcomp hd₀ hd₁ :
        V₁ →L[𝕜] WithLp 2 (↥d₀.range ×
          WithLp 2 (↥(d₀.hodgeHarmonicSubspace d₁) × ↥(adjoint d₁).range))) ∘L
        d₀.hodgeLaplacian d₁ ∘L
        ((hodgeEquiv d₀ d₁ hcomp hd₀ hd₁).symm :
          WithLp 2 (↥d₀.range ×
            WithLp 2 (↥(d₀.hodgeHarmonicSubspace d₁) × ↥(adjoint d₁).range)) →L[𝕜] V₁) =
      blockOp3
        (d₀.range.subtypeL.adjoint ∘L d₀.hodgeLaplacian d₁ ∘L d₀.range.subtypeL) 0 0
        0 0 0
        0 0 ((adjoint d₁).range.subtypeL.adjoint ∘L d₀.hodgeLaplacian d₁ ∘L
          (adjoint d₁).range.subtypeL) := by
  have h01 := orthogonal_range_hodgeHarmonicSubspace d₀ d₁
  have h02 := orthogonal_range_range_adjoint hcomp
  have h12 := orthogonal_hodgeHarmonicSubspace_range_adjoint d₀ d₁
  have zero_proj : ∀ {U V W : Submodule 𝕜 V₁} [CompleteSpace U], U.IsOrtho W →
      (∀ x ∈ V, (d₀.hodgeLaplacian d₁) x ∈ W) →
      ∀ x : V, U.orthogonalProjectionOnto ((d₀.hodgeLaplacian d₁) (x : V₁)) = 0 :=
    fun hUW hVW x ↦ by
      simpa [Submodule.adjoint_subtypeL] using
        DFunLike.congr_fun (subspaceBlock_eq_zero_of_mapsTo_of_isOrtho (d₀.hodgeLaplacian d₁)
          hUW hVW) x
  have app01 := zero_proj h01 (hodgeLaplacian_mapsTo_hodgeHarmonicSubspace d₀ d₁)
  have app02 := zero_proj h02 (hodgeLaplacian_mapsTo_range_adjoint hcomp)
  have app10 := zero_proj h01.symm (hodgeLaplacian_mapsTo_range hcomp)
  have app11 : ∀ x : d₀.hodgeHarmonicSubspace d₁,
      (d₀.hodgeHarmonicSubspace d₁).orthogonalProjectionOnto ((d₀.hodgeLaplacian d₁) (x : V₁)) =
        0 :=
    fun x ↦ by
      have hx : (d₀.hodgeLaplacian d₁) (x : V₁) = 0 := LinearMap.mem_ker.mp x.2
      simp [hx]
  have app12 := zero_proj h12 (hodgeLaplacian_mapsTo_range_adjoint hcomp)
  have app20 := zero_proj h02.symm (hodgeLaplacian_mapsTo_range hcomp)
  have app21 := zero_proj h12.symm (hodgeLaplacian_mapsTo_hodgeHarmonicSubspace d₀ d₁)
  have h_three : ∀ {p q : WithLp 2 (↥d₀.range ×
        WithLp 2 (↥(d₀.hodgeHarmonicSubspace d₁) × ↥(adjoint d₁).range))},
      p.fst = q.fst → p.snd.fst = q.snd.fst → p.snd.snd = q.snd.snd → p = q :=
    fun h0 h1 h2 ↦
      WithLp.ofLp_injective 2 <| Prod.ext h0 <| WithLp.ofLp_injective 2 <| Prod.ext h1 h2
  ext p
  refine h_three ?_ ?_ ?_
  · simp only [comp_apply, LinearIsometryEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      hodgeEquiv_symm_apply, map_add, WithLp.add_fst, hodgeEquiv_apply_fst, app01, app02,
      add_zero, blockOp3_apply_fst, zero_apply, Submodule.adjoint_subtypeL,
      Submodule.subtypeL_apply]
  · simp only [comp_apply, LinearIsometryEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      hodgeEquiv_symm_apply, map_add, WithLp.add_snd, WithLp.add_fst, hodgeEquiv_apply_snd_fst,
      app10, app11, app12, add_zero, blockOp3_apply_snd_fst, zero_apply]
  · simp only [comp_apply, LinearIsometryEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      hodgeEquiv_symm_apply, map_add, WithLp.add_snd, hodgeEquiv_apply_snd_snd, app20, app21,
      zero_add, blockOp3_apply_snd_snd, zero_apply, Submodule.adjoint_subtypeL,
      Submodule.subtypeL_apply]

end HodgeDecomposition

/-! ### Section 3: Closed Subcomplexes, Discrete Asymmetry, and Commuting Projections -/

section SubcomplexDiff

variable {𝕜 V₀ V₁ V₂ : Type*} [Semiring 𝕜]
  [AddCommMonoid V₀] [Module 𝕜 V₀] [TopologicalSpace V₀]
  [AddCommMonoid V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
  [AddCommMonoid V₂] [Module 𝕜 V₂] [TopologicalSpace V₂]

/-- Restricted differential `W₀ →L[𝕜] W₁` of `d₀ : V₀ →L[𝕜] V₁` on a subcomplex satisfying
`∀ w ∈ W₀, d₀ w ∈ W₁`. -/
def subcomplexDiff {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    (d₀ : V₀ →L[𝕜] V₁) (hW : ∀ w ∈ W₀, d₀ w ∈ W₁) : W₀ →L[𝕜] W₁ :=
  (d₀.domRestrict W₀).codRestrict W₁ fun w ↦ hW w.1 w.2

/-- Unfolds `ContinuousLinearMap.subcomplexDiff`. -/
theorem subcomplexDiff_def {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    (d₀ : V₀ →L[𝕜] V₁) (hW : ∀ w ∈ W₀, d₀ w ∈ W₁) :
    subcomplexDiff d₀ hW = (d₀.domRestrict W₀).codRestrict W₁ fun w ↦ hW w.1 w.2 := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.subcomplexDiff`. -/
@[simp, grind =]
theorem subcomplexDiff_apply {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    (d₀ : V₀ →L[𝕜] V₁) (hW : ∀ w ∈ W₀, d₀ w ∈ W₁) (w : W₀) :
    subcomplexDiff d₀ hW w = ⟨d₀ w, hW w.1 w.2⟩ := rfl

/-- Coercing `subcomplexDiff d₀ hW w` to `V₁` yields `d₀ (w : V₀)`. -/
theorem coe_subcomplexDiff_apply {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    (d₀ : V₀ →L[𝕜] V₁) (hW : ∀ w ∈ W₀, d₀ w ∈ W₁) (w : W₀) :
    (subcomplexDiff d₀ hW w : V₁) = d₀ w := rfl

/-- Restricting a complex `d₁ ∘L d₀ = 0` to invariant submodules yields a complex
`subcomplexDiff d₁ hW₁ ∘L subcomplexDiff d₀ hW₀ = 0`. -/
theorem subcomplexDiff_comp_eq_zero {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) :
    subcomplexDiff d₁ hW₁ ∘L subcomplexDiff d₀ hW₀ = 0 := by
  ext w; exact DFunLike.congr_fun hcomp (w : V₀)

end SubcomplexDiff

section SubcomplexRange

variable {𝕜 V₀ V₁ V₂ : Type*} [Ring 𝕜]
  [AddCommGroup V₀] [Module 𝕜 V₀] [TopologicalSpace V₀]
  [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
  [AddCommGroup V₂] [Module 𝕜 V₂] [TopologicalSpace V₂]

/-- Discrete boundary inclusion `B_h¹ ≤ B¹`: the range of `subcomplexDiff d₀ hW₀` embedded in `V₁`
is contained in `range d₀`. -/
theorem subcomplexDiff_range_map_le {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    (d₀ : V₀ →L[𝕜] V₁) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) :
    (subcomplexDiff d₀ hW₀).range.map W₁.subtype ≤ d₀.range := by
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨(w : V₀), rfl⟩

/-- Every element of `(subcomplexDiff d₀ hW₀).range` coerces to an element of `range d₀`. -/
theorem mem_range_of_mem_range_subcomplexDiff {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {d₀ : V₀ →L[𝕜] V₁} {hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁} {w : W₁}
    (hw : w ∈ (subcomplexDiff d₀ hW₀).range) : (w : V₁) ∈ d₀.range :=
  subcomplexDiff_range_map_le d₀ hW₀ ⟨w, hw, rfl⟩

end SubcomplexRange

section SubcomplexFiniteDim

variable {𝕜 V₀ V₁ V₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂] [CompleteSpace V₂]

omit [CompleteSpace V₀] [CompleteSpace V₁] in
/-- When `W₁` is finite-dimensional, the range of `subcomplexDiff d₀ hW₀` is closed in `W₁`. -/
theorem isClosed_range_subcomplexDiff_of_finiteDimensional_cod {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} (d₀ : V₀ →L[𝕜] V₁) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    [FiniteDimensional 𝕜 W₁] :
    IsClosed ((subcomplexDiff d₀ hW₀).range : Set W₁) :=
  Submodule.isClosed_of_finiteDimensional _

omit [CompleteSpace V₁] [CompleteSpace V₂] in
/-- When `W₁` is finite-dimensional, the range of `subcomplexDiff d₁ hW₁` is closed in `W₂`. -/
theorem isClosed_range_subcomplexDiff_of_finiteDimensional_dom {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₁ : V₁ →L[𝕜] V₂) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    [FiniteDimensional 𝕜 W₁] :
    IsClosed ((subcomplexDiff d₁ hW₁).range : Set W₂) :=
  Submodule.isClosed_of_finiteDimensional _

/-- Finite-dimensional subcomplex harmonic-to-cohomology equivalence, automatically discharging
closedness of `(subcomplexDiff d₀ hW₀).range`. -/
def subcomplexHarmonicCohomologyEquivOfFiniteDimensional {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂] [FiniteDimensional 𝕜 W₁]
    {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) :
    ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) ≃ₗ[𝕜]
      (subcomplexDiff d₀ hW₀).cohomologySpace (subcomplexDiff d₁ hW₁) :=
  harmonicCohomologyEquiv (subcomplexDiff d₀ hW₀) (subcomplexDiff d₁ hW₁)
    (subcomplexDiff_comp_eq_zero hcomp hW₀ hW₁)
    (isClosed_range_subcomplexDiff_of_finiteDimensional_cod d₀ hW₀)

/-- Finite-dimensional subcomplex three-way Hodge equivalence, automatically discharging
closedness of both restricted ranges. -/
def subcomplexHodgeEquivOfFiniteDimensional {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂] [FiniteDimensional 𝕜 W₁]
    {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) :
    ↥W₁ ≃ₗᵢ[𝕜]
      WithLp 2 (↥(subcomplexDiff d₀ hW₀).range ×
        WithLp 2 (↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) ×
          ↥(adjoint (subcomplexDiff d₁ hW₁)).range)) :=
  hodgeEquiv (subcomplexDiff d₀ hW₀) (subcomplexDiff d₁ hW₁)
    (subcomplexDiff_comp_eq_zero hcomp hW₀ hW₁)
    (isClosed_range_subcomplexDiff_of_finiteDimensional_cod d₀ hW₀)
    (isClosed_range_subcomplexDiff_of_finiteDimensional_dom d₁ hW₁)

end SubcomplexFiniteDim

section CohomologyMaps

variable {𝕜 V₀ V₁ V₂ : Type*} [Ring 𝕜]
  [AddCommGroup V₀] [Module 𝕜 V₀] [TopologicalSpace V₀]
  [AddCommGroup V₁] [Module 𝕜 V₁] [TopologicalSpace V₁]
  [AddCommGroup V₂] [Module 𝕜 V₂] [TopologicalSpace V₂]

/-- Elements of `ker (subcomplexDiff d₁ hW₁)` coerce to elements of `ker d₁`. -/
theorem mem_ker_coe_subcomplexDiff {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    {d₁ : V₁ →L[𝕜] V₂} {hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂} {w : W₁}
    (hw : w ∈ (subcomplexDiff d₁ hW₁).ker) : (w : V₁) ∈ d₁.ker := by
  have h0 := LinearMap.mem_ker.mp hw
  rw [LinearMap.mem_ker, coe_coe, ← coe_subcomplexDiff_apply d₁ hW₁]
  exact congrArg Subtype.val h0

/-- A commuting cochain projection `(π₁, π₂)` maps `ker d₁` into `ker (subcomplexDiff d₁ hW₁)`. -/
theorem map_mem_ker_subcomplexDiff {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    (d₁ : V₁ →L[𝕜] V₂) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    {v : V₁} (hv : v ∈ d₁.ker) :
    π₁ v ∈ (subcomplexDiff d₁ hW₁).ker := by
  rw [LinearMap.mem_ker, coe_coe]
  ext
  rw [coe_subcomplexDiff_apply, Submodule.coe_zero, ← hcomm₁ v]
  have hv0 : d₁ v = 0 := LinearMap.mem_ker.mp hv
  rw [hv0, map_zero, Submodule.coe_zero]

/-- Natural linear map in cohomology induced by a subcomplex inclusion
`(W₀, W₁, W₂) ↪ (V₀, V₁, V₂)`. -/
def cohomologyInclusionMap {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) :
    (subcomplexDiff d₀ hW₀).cohomologySpace (subcomplexDiff d₁ hW₁) →ₗ[𝕜]
      d₀.cohomologySpace d₁ :=
  Submodule.mapQ _ _
    { toFun w := ⟨(w.1 : V₁), mem_ker_coe_subcomplexDiff w.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (by
      rw [← Submodule.map_le_iff_le_comap]
      rintro _ ⟨w, hw, rfl⟩
      rw [mem_cocycleExactSubmodule_iff]
      exact mem_range_of_mem_range_subcomplexDiff (d₀ := d₀) (hW₀ := hW₀)
        ((mem_cocycleExactSubmodule_iff (d₀.subcomplexDiff hW₀)
          (d₁.subcomplexDiff hW₁) w).mp hw))

/-- Unfolds `ContinuousLinearMap.cohomologyInclusionMap`. -/
theorem cohomologyInclusionMap_def {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) :
    cohomologyInclusionMap d₀ d₁ hW₀ hW₁ =
      Submodule.mapQ _ _
        { toFun w := ⟨(w.1 : V₁), mem_ker_coe_subcomplexDiff w.2⟩
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
        (by
          rw [← Submodule.map_le_iff_le_comap]
          rintro _ ⟨w, hw, rfl⟩
          rw [mem_cocycleExactSubmodule_iff]
          exact mem_range_of_mem_range_subcomplexDiff (d₀ := d₀) (hW₀ := hW₀)
            ((mem_cocycleExactSubmodule_iff (d₀.subcomplexDiff hW₀)
              (d₁.subcomplexDiff hW₁) w).mp hw)) :=
  rfl

/-- Evaluation of `ContinuousLinearMap.cohomologyInclusionMap` on a subcomplex cocycle class. -/
@[simp, grind =]
theorem cohomologyInclusionMap_apply_mk {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (w : (subcomplexDiff d₁ hW₁).ker) :
    cohomologyInclusionMap d₀ d₁ hW₀ hW₁ (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨(w.1 : V₁), mem_ker_coe_subcomplexDiff w.2⟩ :=
  rfl

/-- Injectivity of `cohomologyInclusionMap` whenever a commuting pair `(π₀, π₁)` satisfies
`π₁ w = w` on `W₁` and `(π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀)`. -/
theorem injective_cohomologyInclusionMap {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀)) :
    Function.Injective (cohomologyInclusionMap d₀ d₁ hW₀ hW₁) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H w =>
    rw [cohomologyInclusionMap_apply_mk, Submodule.Quotient.mk_eq_zero,
      mem_cocycleExactSubmodule_iff] at hq
    obtain ⟨u₀, hu₀⟩ := hq
    change d₀ u₀ = (w.1 : V₁) at hu₀
    rw [Submodule.Quotient.mk_eq_zero, mem_cocycleExactSubmodule_iff]
    refine ⟨π₀ u₀, ?_⟩
    ext; change d₀ (π₀ u₀ : V₀) = (w.1 : V₁); rw [← hcomm₀ u₀, hu₀, hπ₁ w.1]

/-- Cohomology projection map induced by commuting cochain maps `(π₀, π₁, π₂)`. -/
def cohomologyProjMap {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁)) :
    d₀.cohomologySpace d₁ →ₗ[𝕜]
      (subcomplexDiff d₀ hW₀).cohomologySpace (subcomplexDiff d₁ hW₁) :=
  Submodule.mapQ _ _
    { toFun v := ⟨π₁ (v : V₁), map_mem_ker_subcomplexDiff d₁ hW₁ π₁ π₂ hcomm₁ v.2⟩
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
    (by
      rw [← Submodule.map_le_iff_le_comap]
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_cocycleExactSubmodule_iff]
      obtain ⟨u₀, hu₀⟩ := (mem_cocycleExactSubmodule_iff d₀ d₁ v).mp hv
      change d₀ u₀ = (v : V₁) at hu₀
      refine ⟨π₀ u₀, ?_⟩
      ext; change d₀ (π₀ u₀ : V₀) = (π₁ (v : V₁) : V₁); rw [← hcomm₀ u₀, hu₀])

/-- Unfolds `ContinuousLinearMap.cohomologyProjMap`. -/
theorem cohomologyProjMap_def {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁)) :
    cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁ =
      Submodule.mapQ _ _
        { toFun v := ⟨π₁ (v : V₁), map_mem_ker_subcomplexDiff d₁ hW₁ π₁ π₂ hcomm₁ v.2⟩
          map_add' x y := by ext; simp
          map_smul' c x := by ext; simp }
        (by
          rw [← Submodule.map_le_iff_le_comap]
          rintro _ ⟨v, hv, rfl⟩
          rw [mem_cocycleExactSubmodule_iff]
          obtain ⟨u₀, hu₀⟩ := (mem_cocycleExactSubmodule_iff d₀ d₁ v).mp hv
          change d₀ u₀ = (v : V₁) at hu₀
          refine ⟨π₀ u₀, ?_⟩
          ext; change d₀ (π₀ u₀ : V₀) = (π₁ (v : V₁) : V₁); rw [← hcomm₀ u₀, hu₀]) :=
  rfl

/-- Evaluation of `ContinuousLinearMap.cohomologyProjMap` on a cocycle class. -/
@[simp, grind =]
theorem cohomologyProjMap_apply_mk {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁)) (v : d₁.ker) :
    cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        ⟨π₁ (v : V₁), map_mem_ker_subcomplexDiff d₁ hW₁ π₁ π₂ hcomm₁ v.2⟩ :=
  rfl

/-- When `π₁` fixes `W₁` pointwise, `cohomologyProjMap` is a left inverse to
`cohomologyInclusionMap`. -/
theorem cohomologyProjMap_comp_cohomologyInclusionMap {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂) (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁)) :
    (cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁).comp
        (cohomologyInclusionMap d₀ d₁ hW₀ hW₁) =
      LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H w =>
    simp only [LinearMap.comp_apply, cohomologyInclusionMap_apply_mk, cohomologyProjMap_apply_mk,
      LinearMap.id_apply]
    congr 1; exact Subtype.ext (hπ₁ w.1)

/-- When `π₁` fixes `W₁` pointwise, `cohomologyProjMap` is surjective. -/
theorem surjective_cohomologyProjMap {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂) (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁)) :
    Function.Surjective (cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁) := by
  intro y
  exact ⟨cohomologyInclusionMap d₀ d₁ hW₀ hW₁ y, DFunLike.congr_fun
    (cohomologyProjMap_comp_cohomologyInclusionMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁) y⟩

/-- Under the cochain-homotopy defect condition `∀ v ∈ ker d₁, v - π₁ v ∈ range d₀`,
`cohomologyProjMap` is injective. -/
theorem injective_cohomologyProjMap_of_defect {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hdefect : ∀ v ∈ d₁.ker, (v : V₁) - (π₁ v : V₁) ∈ d₀.range) :
    Function.Injective (cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    rw [cohomologyProjMap_apply_mk, Submodule.Quotient.mk_eq_zero,
      mem_cocycleExactSubmodule_iff] at hq
    have hpi_mem : (π₁ (v : V₁) : V₁) ∈ d₀.range := mem_range_of_mem_range_subcomplexDiff hq
    have hdiff_mem : (v : V₁) - (π₁ (v : V₁) : V₁) ∈ d₀.range := hdefect (v : V₁) v.2
    rw [Submodule.Quotient.mk_eq_zero, mem_cocycleExactSubmodule_iff]
    simpa using d₀.range.add_mem hdiff_mem hpi_mem

/-- Cohomology isomorphism `d₀.cohomologySpace d₁ ≃ₗ[𝕜] subcomplex cohomology` under commuting
projections and the cochain-homotopy defect hypothesis. -/
def subcomplexCohomologyEquivOfDefect {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂)
    (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂) (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hdefect : ∀ v ∈ d₁.ker, (v : V₁) - (π₁ v : V₁) ∈ d₀.range) :
    d₀.cohomologySpace d₁ ≃ₗ[𝕜]
      (subcomplexDiff d₀ hW₀).cohomologySpace (subcomplexDiff d₁ hW₁) :=
  let proj := cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁
  let incl := cohomologyInclusionMap d₀ d₁ hW₀ hW₁
  let hinj := injective_cohomologyProjMap_of_defect d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁ hdefect
  let hcomp_id :=
    cohomologyProjMap_comp_cohomologyInclusionMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁
  { toLinearMap := proj
    invFun := incl
    left_inv x := hinj (by simpa [proj, incl] using DFunLike.congr_fun hcomp_id (proj x))
    right_inv y := by simpa [proj, incl] using DFunLike.congr_fun hcomp_id y }

/-- Forward evaluation of `ContinuousLinearMap.subcomplexCohomologyEquivOfDefect`. -/
@[simp, grind =]
theorem subcomplexCohomologyEquivOfDefect_apply {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w) (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hdefect : ∀ v ∈ d₁.ker, (v : V₁) - (π₁ v : V₁) ∈ d₀.range)
    (x : d₀.cohomologySpace d₁) :
    subcomplexCohomologyEquivOfDefect d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁ hdefect x =
      cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁ x :=
  rfl

/-- Inverse evaluation of `ContinuousLinearMap.subcomplexCohomologyEquivOfDefect`. -/
@[simp, grind =]
theorem subcomplexCohomologyEquivOfDefect_symm_apply {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} (d₀ : V₀ →L[𝕜] V₁) (d₁ : V₁ →L[𝕜] V₂) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w) (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hdefect : ∀ v ∈ d₁.ker, (v : V₁) - (π₁ v : V₁) ∈ d₀.range)
    (y : (subcomplexDiff d₀ hW₀).cohomologySpace (subcomplexDiff d₁ hW₁)) :
    (subcomplexCohomologyEquivOfDefect d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁ hdefect).symm y =
      cohomologyInclusionMap d₀ d₁ hW₀ hW₁ y :=
  rfl

end CohomologyMaps

section AFW

variable {𝕜 V₀ V₁ V₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂] [CompleteSpace V₂]

/-- Equal harmonic dimensions under the cochain-homotopy defect condition when both ambient and
discrete complexes have closed `d₀` ranges. -/
theorem finrank_subcomplex_hodgeHarmonicSubspace_eq_of_defect {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂]
    {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (hW₀_closed : IsClosed ((subcomplexDiff d₀ hW₀).range : Set W₁))
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂) (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hdefect : ∀ v ∈ d₁.ker, (v : V₁) - (π₁ v : V₁) ∈ d₀.range) :
    Module.finrank 𝕜 ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) =
      Module.finrank 𝕜 ↥(d₀.hodgeHarmonicSubspace d₁) := by
  rw [finrank_hodgeHarmonicSubspace_eq_finrank_cohomologySpace (subcomplexDiff d₀ hW₀)
      (subcomplexDiff d₁ hW₁) (subcomplexDiff_comp_eq_zero hcomp hW₀ hW₁) hW₀_closed,
    finrank_hodgeHarmonicSubspace_eq_finrank_cohomologySpace d₀ d₁ hcomp hd₀]
  exact (subcomplexCohomologyEquivOfDefect d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁
    hdefect).symm.finrank_eq

/-- Uniform contraction `‖h - π₁ h‖ ≤ c * ‖h‖` with `c < 1` on `d₀.hodgeHarmonicSubspace d₁` implies
the pointwise Arnold–Falk–Winther harmonic gap condition. -/
theorem harmonicGap_of_forall_norm_sub_le {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    {W₁ : Submodule 𝕜 V₁} (π₁ : V₁ →L[𝕜] W₁) {c : ℝ} (hc : c < 1)
    (hbound : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, ‖h - (π₁ h : V₁)‖ ≤ c * ‖h‖) :
    ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : V₁)‖ < ‖h‖ :=
  fun h hh hne ↦ (hbound h hh).trans_lt (by
    simpa [one_mul] using mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr hne))

/-- **Arnold–Falk–Winther Harmonic Gap Injectivity**: if a bounded commuting cochain projection
satisfies `‖h - π₁ h‖ < ‖h‖` for every nonzero `h ∈ d₀.hodgeHarmonicSubspace d₁`, then
`cohomologyProjMap` is injective (even in infinite dimensions). -/
theorem injective_cohomologyProjMap_of_harmonicGap {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂} {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁)) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : V₁)‖ < ‖h‖) :
    Function.Injective (cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    rw [cohomologyProjMap_apply_mk, Submodule.Quotient.mk_eq_zero,
      mem_cocycleExactSubmodule_iff] at hq
    have hpi_v : (π₁ (v : V₁) : V₁) ∈ d₀.range := mem_range_of_mem_range_subcomplexDiff hq
    obtain ⟨⟨b, h⟩, hbh, _⟩ := existsUnique_cocycle_split hcomp hd₀ v.2
    obtain ⟨u₀, hu₀⟩ := b.2
    change d₀ u₀ = (b : V₁) at hu₀
    have hpi_b : (π₁ (b : V₁) : V₁) ∈ d₀.range := by
      rw [← hu₀, hcomm₀ u₀]; exact ⟨(π₀ u₀ : V₀), rfl⟩
    have hpi_h : (π₁ (h : V₁) : V₁) ∈ d₀.range := by
      have hsplit_pi : (π₁ (v : V₁) : V₁) = (π₁ (b : V₁) : V₁) + (π₁ (h : V₁) : V₁) := by
        rw [← hbh, map_add, Submodule.coe_add]
      rw [eq_sub_of_add_eq' hsplit_pi.symm]
      exact d₀.range.sub_mem hpi_v hpi_b
    have horth : ⟪(h : V₁), -(π₁ (h : V₁) : V₁)⟫_𝕜 = 0 := by
      rw [inner_neg_right, neg_eq_zero, inner_eq_zero_symm]
      exact (orthogonal_range_hodgeHarmonicSubspace d₀ d₁).inner_eq hpi_h h.2
    have hpyth : ‖(h : V₁) - (π₁ (h : V₁) : V₁)‖ ^ 2 =
        ‖(h : V₁)‖ ^ 2 + ‖(π₁ (h : V₁) : V₁)‖ ^ 2 := by
      have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (h : V₁)
        (-(π₁ (h : V₁) : V₁)) horth
      simp only [← sub_eq_add_neg, norm_neg] at h0
      simpa only [sq] using h0
    have hle : ‖(h : V₁)‖ ≤ ‖(h : V₁) - (π₁ (h : V₁) : V₁)‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hpyth]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hh0 : (h : V₁) = 0 := by
      by_contra hne
      exact absurd (hgap (h : V₁) h.2 hne) (not_lt.mpr hle)
    rw [Submodule.Quotient.mk_eq_zero, mem_cocycleExactSubmodule_iff, ← hbh, hh0, add_zero]
    exact b.2

/-- **Arnold–Falk–Winther Commuting-Projection Isomorphism**: under `d₁ ∘L d₀ = 0`, closed
`range d₀`, and the harmonic gap hypothesis `∀ h ∈ 𝔥¹, h ≠ 0 → ‖h - π₁ h‖ < ‖h‖`, any bounded
commuting projection with `∀ w ∈ W₁, π₁ w = w` induces a linear isomorphism in cohomology. -/
def subcomplexCohomologyEquivOfHarmonicGap {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w) (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : V₁)‖ < ‖h‖) :
    d₀.cohomologySpace d₁ ≃ₗ[𝕜]
      (subcomplexDiff d₀ hW₀).cohomologySpace (subcomplexDiff d₁ hW₁) :=
  let proj := cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁
  let incl := cohomologyInclusionMap d₀ d₁ hW₀ hW₁
  let hinj := injective_cohomologyProjMap_of_harmonicGap hcomp hd₀ hW₀ hW₁ π₀ π₁ π₂
    hcomm₀ hcomm₁ hgap
  let hcomp_id :=
    cohomologyProjMap_comp_cohomologyInclusionMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁
  { toLinearMap := proj
    invFun := incl
    left_inv x := hinj (by simpa [proj, incl] using DFunLike.congr_fun hcomp_id (proj x))
    right_inv y := by simpa [proj, incl] using DFunLike.congr_fun hcomp_id y }

/-- Forward evaluation of `ContinuousLinearMap.subcomplexCohomologyEquivOfHarmonicGap`. -/
@[simp, grind =]
theorem subcomplexCohomologyEquivOfHarmonicGap_apply {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁}
    {W₂ : Submodule 𝕜 V₂} {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w) (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : V₁)‖ < ‖h‖)
    (x : d₀.cohomologySpace d₁) :
    subcomplexCohomologyEquivOfHarmonicGap hcomp hd₀ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁ hgap x =
      cohomologyProjMap d₀ d₁ hW₀ hW₁ π₀ π₁ π₂ hcomm₀ hcomm₁ x :=
  rfl

/-- Inverse evaluation of `ContinuousLinearMap.subcomplexCohomologyEquivOfHarmonicGap`. -/
@[simp, grind =]
theorem subcomplexCohomologyEquivOfHarmonicGap_symm_apply {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂} {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂}
    (hcomp : d₁ ∘L d₀ = 0) (hd₀ : IsClosed (d₀.range : Set V₁)) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w) (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : V₁)‖ < ‖h‖)
    (y : (subcomplexDiff d₀ hW₀).cohomologySpace (subcomplexDiff d₁ hW₁)) :
    (subcomplexCohomologyEquivOfHarmonicGap hcomp hd₀ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁
        hgap).symm y =
      cohomologyInclusionMap d₀ d₁ hW₀ hW₁ y :=
  rfl

/-- Equal harmonic dimensions under the Arnold–Falk–Winther harmonic gap condition (without
requiring finite dimensionality). -/
theorem finrank_subcomplex_hodgeHarmonicSubspace_eq_of_harmonicGap {W₀ : Submodule 𝕜 V₀}
    {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂]
    {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (hW₀_closed : IsClosed ((subcomplexDiff d₀ hW₀).range : Set W₁))
    (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂) (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w)
    (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : V₁)‖ < ‖h‖) :
    Module.finrank 𝕜 ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) =
      Module.finrank 𝕜 ↥(d₀.hodgeHarmonicSubspace d₁) := by
  rw [finrank_hodgeHarmonicSubspace_eq_finrank_cohomologySpace (subcomplexDiff d₀ hW₀)
      (subcomplexDiff d₁ hW₁) (subcomplexDiff_comp_eq_zero hcomp hW₀ hW₁) hW₀_closed,
    finrank_hodgeHarmonicSubspace_eq_finrank_cohomologySpace d₀ d₁ hcomp hd₀]
  exact (subcomplexCohomologyEquivOfHarmonicGap hcomp hd₀ hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁
    hgap).symm.finrank_eq

/-- Finite-dimensional specialization of
`ContinuousLinearMap.finrank_subcomplex_hodgeHarmonicSubspace_eq_of_harmonicGap`, discharging
closedness of `(subcomplexDiff d₀ hW₀).range` automatically from `[FiniteDimensional 𝕜 W₁]`. -/
theorem finrank_subcomplex_hodgeHarmonicSubspace_eq_of_harmonicGap_of_finiteDimensional
    {W₀ : Submodule 𝕜 V₀} {W₁ : Submodule 𝕜 V₁} {W₂ : Submodule 𝕜 V₂}
    [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂] [FiniteDimensional 𝕜 W₁]
    {d₀ : V₀ →L[𝕜] V₁} {d₁ : V₁ →L[𝕜] V₂} (hcomp : d₁ ∘L d₀ = 0)
    (hd₀ : IsClosed (d₀.range : Set V₁)) (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁)
    (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂) (π₀ : V₀ →L[𝕜] W₀) (π₁ : V₁ →L[𝕜] W₁) (π₂ : V₂ →L[𝕜] W₂)
    (hπ₁ : ∀ w : W₁, π₁ (w : V₁) = w) (hcomm₀ : ∀ u₀ : V₀, (π₁ (d₀ u₀) : V₁) = d₀ (π₀ u₀ : V₀))
    (hcomm₁ : ∀ u₁ : V₁, (π₂ (d₁ u₁) : V₂) = d₁ (π₁ u₁ : V₁))
    (hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : V₁)‖ < ‖h‖) :
    Module.finrank 𝕜 ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) =
      Module.finrank 𝕜 ↥(d₀.hodgeHarmonicSubspace d₁) :=
  finrank_subcomplex_hodgeHarmonicSubspace_eq_of_harmonicGap hcomp hd₀ hW₀ hW₁
    (isClosed_range_subcomplexDiff_of_finiteDimensional_cod d₀ hW₀)
    π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁ hgap

end AFW

/-! ### Section 4: Concrete Witnesses on Euclidean Spaces -/

section Witnesses

private def rankOneCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    E →L[ℝ] E :=
  (innerSL ℝ u).smulRight v

@[simp]
private lemma rankOneCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v x : E) : rankOneCLM u v x = ⟪u, x⟫_ℝ • v := rfl

private lemma adjoint_rankOneCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u v : E) : adjoint (rankOneCLM u v) = rankOneCLM v u := by
  symm
  refine (eq_adjoint_iff (rankOneCLM v u) (rankOneCLM u v)).mpr fun x y ↦ ?_
  simp only [rankOneCLM_apply, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm y u, real_inner_comm x v]; ring

private lemma range_rankOneCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : u ≠ 0) : (rankOneCLM u v).range = ℝ ∙ v := by
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem _ _ (by simp)) ?_
  rw [Submodule.span_singleton_le_iff_mem]
  refine ⟨(1 / ‖u‖ ^ 2) • u, ?_⟩
  simp only [coe_coe, rankOneCLM_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [one_div, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)), one_smul]

private def projSpanLine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u w : E) :
    E →L[ℝ] ↥(ℝ ∙ w) :=
  (rankOneCLM u w).codRestrict (ℝ ∙ w)
    fun _ ↦ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)

private lemma projSpanLine_apply_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (huw : ⟪u, w⟫_ℝ = 1) (y : ℝ ∙ w) : projSpanLine u w (y : E) = y := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.2
  ext; change ⟪u, (y : E)⟫_ℝ • w = (y : E); rw [← hc, inner_smul_right, huw, mul_one]

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private lemma finTwo_split (x : E₂) :
    x = x.ofLp 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      x.ofLp 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma finTwo_span_ne_bot {v : E₂} (hv : v ≠ 0) : ℝ ∙ v ≠ ⊥ := fun hbot ↦ hv <| by
  have : v ∈ (⊥ : Submodule ℝ E₂) := hbot ▸ Submodule.mem_span_singleton_self v
  simpa using this

private lemma finTwo_span_ne_top_of_coord1 {v : E₂} (hv1 : v.ofLp 1 ≠ 0) : ℝ ∙ v ≠ ⊤ := by
  intro htop
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (htop ▸ trivial : EuclideanSpace.basisFun (Fin 2) ℝ 0 ∈ ℝ ∙ v)
  have h0 := congrArg (fun x : E₂ ↦ x.ofLp 0) hc
  have h1 := congrArg (fun x : E₂ ↦ x.ofLp 1) hc
  simp only [EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    Fin.isValue] at h0 h1
  have hc0 : c = 0 := (mul_eq_zero.mp (by simpa using h1)).resolve_right hv1
  simp [hc0] at h0

private lemma finTwo_orth_e0_eq_span_e1 :
    (ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 0)ᗮ =
      ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  ext x
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · intro hx
    have hcoord : x.ofLp 0 = 0 := by
      simpa [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hx
    have hx1 : x = x.ofLp 1 • b 1 := by simpa [b, hcoord] using finTwo_split x
    rw [hx1]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [inner_smul_right, b.orthonormal.2 (by decide), mul_zero]

private lemma finTwo_harmonic_zero_rankOne :
    (0 : E₂ →L[ℝ] E₂).hodgeHarmonicSubspace
        (rankOneCLM (EuclideanSpace.basisFun (Fin 2) ℝ 0)
          (EuclideanSpace.basisFun (Fin 2) ℝ 0)) =
      ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← finTwo_orth_e0_eq_span_e1]
  ext x
  rw [mem_hodgeHarmonicSubspace_iff, Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [map_zero, zero_apply, true_and, rankOneCLM_apply]
  exact ⟨fun hx ↦ by
      by_contra hne; exact b.orthonormal.ne_zero 0 ((smul_eq_zero.mp hx).resolve_left hne),
    fun hx ↦ by simpa [EuclideanSpace.basisFun_apply] using hx⟩

private lemma finTwo_harmonic_rankOne_zero :
    (rankOneCLM (EuclideanSpace.basisFun (Fin 2) ℝ 0)
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)).hodgeHarmonicSubspace (0 : E₂ →L[ℝ] E₂) =
      ℝ ∙ EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  rw [← hodgeHarmonicSubspace_adjoint
    (d₀ := rankOneCLM (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (d₁ := (0 : E₂ →L[ℝ] E₂)), map_zero, adjoint_rankOneCLM]
  exact finTwo_harmonic_zero_rankOne

/-- Combined positive, tilted coexact-asymmetry, and degenerate commuting-projection witnesses on
the same nontrivial ambient Hilbert complex over `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_hilbertComplex_finTwo_witnesses :
    ∃ (d₀ d₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      d₁ ∘L d₀ = 0 ∧ d₁ ≠ 0 ∧ Module.finrank ℝ ↥(d₀.hodgeHarmonicSubspace d₁) = 1 ∧
      (∃ (W₀ W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
          (π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₀) (π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₁)
          (π₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₂),
          W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ ∧ (∀ w : W₁, π₁ (w : EuclideanSpace ℝ (Fin 2)) = w) ∧
          (∀ u₀, (π₁ (d₀ u₀) : EuclideanSpace ℝ (Fin 2)) = d₀ (π₀ u₀ : EuclideanSpace ℝ (Fin 2))) ∧
          (∀ u₁, (π₂ (d₁ u₁) : EuclideanSpace ℝ (Fin 2)) = d₁ (π₁ u₁ : EuclideanSpace ℝ (Fin 2))) ∧
          (∀ h ∈ d₀.hodgeHarmonicSubspace d₁,
            h ≠ 0 → ‖h - (π₁ h : EuclideanSpace ℝ (Fin 2))‖ < ‖h‖) ∧
          Module.finrank ℝ
            ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) = 1) ∧
      (∃ (W₀ W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂),
          W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ ∧
          ¬ (W₁.subtype '' ((adjoint (subcomplexDiff d₁ hW₁)).range : Set W₁) ⊆
              ((adjoint d₁).range : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          W₁.subtype ''
              ((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁) : Set W₁) ≠
            (d₀.hodgeHarmonicSubspace d₁ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∃ (W₀ W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
          (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
          (π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₀) (π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₁)
          (π₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₂),
          W₁ = ⊥ ∧ (∀ w : W₁, π₁ (w : EuclideanSpace ℝ (Fin 2)) = w) ∧
          (∀ u₀, (π₁ (d₀ u₀) : EuclideanSpace ℝ (Fin 2)) = d₀ (π₀ u₀ : EuclideanSpace ℝ (Fin 2))) ∧
          (∀ u₁, (π₂ (d₁ u₁) : EuclideanSpace ℝ (Fin 2)) = d₁ (π₁ u₁ : EuclideanSpace ℝ (Fin 2))) ∧
          Module.finrank ℝ
            ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) <
            Module.finrank ℝ ↥(d₀.hodgeHarmonicSubspace d₁)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ := b 0; let e₁ := b 1
  have he₀ : e₀ ≠ 0 := b.orthonormal.ne_zero 0
  have he₁ : e₁ ≠ 0 := b.orthonormal.ne_zero 1
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀, b.orthonormal.norm_eq_one]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁, b.orthonormal.norm_eq_one]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  let d₀ : E₂ →L[ℝ] E₂ := 0; let d₁ : E₂ →L[ℝ] E₂ := rankOneCLM e₀ e₀
  have hcomp : d₁ ∘L d₀ = 0 := by simp [d₀]
  have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ he₀ <| by simpa [d₁, h00] using DFunLike.congr_fun h0 e₀
  have hharm_eq : d₀.hodgeHarmonicSubspace d₁ = ℝ ∙ e₁ := finTwo_harmonic_zero_rankOne
  have hfin_harm : Module.finrank ℝ ↥(d₀.hodgeHarmonicSubspace d₁) = 1 := by
    rw [hharm_eq, finrank_span_singleton he₁]
  refine ⟨d₀, d₁, hcomp, hd₁_ne, hfin_harm, ?_, ?_, ?_⟩
  · -- Positive AFW witness on `W₁ = ℝ ∙ e₁`
    let W₀ : Submodule ℝ E₂ := ⊥; let W₁ : Submodule ℝ E₂ := ℝ ∙ e₁; let W₂ : Submodule ℝ E₂ := ⊥
    have hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁ := fun w _ ↦ by simp [d₀]
    have hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂ := fun w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; simp [d₁, h01, W₂]
    let π₀ : E₂ →L[ℝ] ↥W₀ := 0; let π₁ : E₂ →L[ℝ] ↥W₁ := projSpanLine e₁ e₁
    let π₂ : E₂ →L[ℝ] ↥W₂ := 0
    have hW₁_top : W₁ ≠ ⊤ := finTwo_span_ne_top_of_coord1 (by
      simp [e₁, b, EuclideanSpace.basisFun_apply])
    have hπ₁ : ∀ w : W₁, π₁ (w : E₂) = w := projSpanLine_apply_mem h11
    have hcomm₀ : ∀ u₀, (π₁ (d₀ u₀) : E₂) = d₀ (π₀ u₀ : E₂) := fun u₀ ↦ by simp [d₀]
    have hcomm₁ : ∀ u₁, (π₂ (d₁ u₁) : E₂) = d₁ (π₁ u₁ : E₂) := fun u₁ ↦ by
      change (0 : E₂) = d₁ (⟪e₁, u₁⟫_ℝ • e₁); simp [d₁, h01]
    have hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : E₂)‖ < ‖h‖ :=
      fun h hh hne ↦ by
        rw [hharm_eq] at hh
        simpa [congrArg Subtype.val (hπ₁ ⟨h, hh⟩), sub_self] using norm_pos_iff.mpr hne
    have hdim := finrank_subcomplex_hodgeHarmonicSubspace_eq_of_harmonicGap_of_finiteDimensional
      hcomp (Submodule.isClosed_of_finiteDimensional _) hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁ hgap
    exact ⟨W₀, W₁, W₂, hW₀, hW₁, π₀, π₁, π₂, finTwo_span_ne_bot he₁, hW₁_top,
      hπ₁, hcomm₀, hcomm₁, hgap, hdim.trans hfin_harm⟩
  · -- Tilted coexact asymmetry witness on `W₁ = ℝ ∙ (e₀ + e₁)`
    let v₁ : E₂ := e₀ + e₁
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun x : E₂ ↦ x.ofLp 0) h0
      simp [v₁, e₀, e₁, b, EuclideanSpace.basisFun_apply] at hc
    let W₀ : Submodule ℝ E₂ := ⊥; let W₁ : Submodule ℝ E₂ := ℝ ∙ v₁
    let W₂ : Submodule ℝ E₂ := ℝ ∙ e₀
    have hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁ := fun w _ ↦ by simp [d₀]
    have hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂ := fun w _ ↦
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)
    have hW₁_top : W₁ ≠ ⊤ := finTwo_span_ne_top_of_coord1 (by
      simp [v₁, e₀, e₁, b, EuclideanSpace.basisFun_apply])
    have hcoexact_not_sub :
        ¬ (W₁.subtype '' ((adjoint (subcomplexDiff d₁ hW₁)).range : Set W₁) ⊆
            ((adjoint d₁).range : Set E₂)) := by
      intro hsub
      let y : W₂ := ⟨e₀, Submodule.mem_span_singleton_self e₀⟩
      let w : W₁ := ⟨v₁, Submodule.mem_span_singleton_self v₁⟩
      let adjy : W₁ := adjoint (subcomplexDiff d₁ hW₁) y
      have hadj_mem : (adjy : E₂) ∈ (adjoint d₁).range := hsub ⟨adjy, ⟨y, rfl⟩, rfl⟩
      rw [adjoint_rankOneCLM, range_rankOneCLM he₀] at hadj_mem
      obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hadj_mem
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp adjy.2
      have h1' : (0 : ℝ) = c₂ := by
        simpa [v₁, e₀, e₁, b, EuclideanSpace.basisFun_apply] using
          congrArg (fun x : E₂ ↦ x.ofLp 1) (hc₁.trans hc₂.symm)
      have hadj0 : adjy = 0 := Subtype.ext (by rw [← hc₂, ← h1', zero_smul]; rfl)
      have hinner : ⟪w, adjy⟫_ℝ = 1 := by
        change ⟪w, adjoint (subcomplexDiff d₁ hW₁) y⟫_ℝ = 1
        rw [adjoint_inner_right]
        change ⟪(subcomplexDiff d₁ hW₁ w : E₂), (y : E₂)⟫_ℝ = 1
        simp only [subcomplexDiff_apply, d₁, rankOneCLM_apply, w, y, v₁, inner_add_right, h01,
          add_zero, h00, one_smul]
      rw [hadj0, inner_zero_right] at hinner; norm_num at hinner
    have hharm_ne :
        W₁.subtype ''
            ((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁) : Set W₁) ≠
          (d₀.hodgeHarmonicSubspace d₁ : Set E₂) := by
      intro heq
      have he₁_in : e₁ ∈ (d₀.hodgeHarmonicSubspace d₁ : Set E₂) := by
        rw [SetLike.mem_coe, hharm_eq]; exact Submodule.mem_span_singleton_self e₁
      rw [← heq] at he₁_in
      obtain ⟨w, _, hw⟩ := he₁_in
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w.2
      have h0' := congrArg (fun x : E₂ ↦ x.ofLp 0) (hc.trans hw)
      have h1' := congrArg (fun x : E₂ ↦ x.ofLp 1) (hc.trans hw)
      simp [v₁, e₀, e₁, b, EuclideanSpace.basisFun_apply] at h0' h1'; linarith
    exact ⟨W₀, W₁, W₂, hW₀, hW₁, finTwo_span_ne_bot hv₁_ne, hW₁_top, hcoexact_not_sub, hharm_ne⟩
  · -- Degenerate commuting projection `W₁ = ⊥, π₁ = 0` strictly drops dimension `0 < 1`
    let W₀ : Submodule ℝ E₂ := ⊥; let W₁ : Submodule ℝ E₂ := ⊥; let W₂ : Submodule ℝ E₂ := ⊥
    have hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁ := fun w _ ↦ by simp [d₀]
    have hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂ := fun w hw ↦ by simp [show w = 0 from hw]
    let π₀ : E₂ →L[ℝ] ↥W₀ := 0; let π₁ : E₂ →L[ℝ] ↥W₁ := 0; let π₂ : E₂ →L[ℝ] ↥W₂ := 0
    have hπ₁ : ∀ w : W₁, π₁ (w : E₂) = w := fun w ↦
      Subtype.ext (show (w : E₂) = 0 from w.2).symm
    have hcomm₀ : ∀ u₀, (π₁ (d₀ u₀) : E₂) = d₀ (π₀ u₀ : E₂) := fun u₀ ↦ by simp [π₁, d₀]
    have hcomm₁ : ∀ u₁, (π₂ (d₁ u₁) : E₂) = d₁ (π₁ u₁ : E₂) := fun u₁ ↦ by simp [π₁, π₂, d₁]
    have hsub : Subsingleton ↥W₁ := ⟨fun x y ↦ Subtype.ext <| by
      rw [show (x : E₂) = 0 from x.2, show (y : E₂) = 0 from y.2]⟩
    have hzero : Module.finrank ℝ
        ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) = 0 :=
      Module.finrank_zero_of_subsingleton
    refine ⟨W₀, W₁, W₂, hW₀, hW₁, π₀, π₁, π₂, rfl, hπ₁, hcomm₀, hcomm₁, ?_⟩
    rw [hzero, hfin_harm]; exact Nat.zero_lt_one

/-- Tilted proper subcomplex on `EuclideanSpace ℝ (Fin 2)` with commuting oblique projection
satisfying the AFW harmonic gap (hence `dim 𝔥_h¹ = dim 𝔥¹ = 1`), yet `W₁.subtype '' 𝔥_h¹ ≠ 𝔥¹`. -/
theorem exists_hilbertComplex_finTwo_harmonic_mismatch_equal_dim :
    ∃ (d₀ d₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (W₀ W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁) (hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂)
      (π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₀) (π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₁)
      (π₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥W₂),
      d₁ ∘L d₀ = 0 ∧ d₀ ≠ 0 ∧ W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ ∧
      (∀ w : W₁, π₁ (w : EuclideanSpace ℝ (Fin 2)) = w) ∧
      (∀ u₀, (π₁ (d₀ u₀) : EuclideanSpace ℝ (Fin 2)) = d₀ (π₀ u₀ : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ u₁, (π₂ (d₁ u₁) : EuclideanSpace ℝ (Fin 2)) = d₁ (π₁ u₁ : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ h ∈ d₀.hodgeHarmonicSubspace d₁,
        h ≠ 0 → ‖h - (π₁ h : EuclideanSpace ℝ (Fin 2))‖ < ‖h‖) ∧
      Module.finrank ℝ
        ↥((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁)) = 1 ∧
      Module.finrank ℝ ↥(d₀.hodgeHarmonicSubspace d₁) = 1 ∧
      W₁.subtype ''
          ((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁) : Set W₁) ≠
        (d₀.hodgeHarmonicSubspace d₁ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let e₀ := b 0; let e₁ := b 1
  have he₀ : e₀ ≠ 0 := b.orthonormal.ne_zero 0
  have he₁ : e₁ ≠ 0 := b.orthonormal.ne_zero 1
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀, b.orthonormal.norm_eq_one]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁, b.orthonormal.norm_eq_one]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  let d₀ : E₂ →L[ℝ] E₂ := rankOneCLM e₀ e₀; let d₁ : E₂ →L[ℝ] E₂ := 0
  have hcomp : d₁ ∘L d₀ = 0 := by simp [d₁]
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ he₀ <| by simpa [d₀, h00] using DFunLike.congr_fun h0 e₀
  have hharm_eq : d₀.hodgeHarmonicSubspace d₁ = ℝ ∙ e₁ := finTwo_harmonic_rankOne_zero
  have hfin_harm : Module.finrank ℝ ↥(d₀.hodgeHarmonicSubspace d₁) = 1 := by
    rw [hharm_eq, finrank_span_singleton he₁]
  let vt : E₂ := e₀ + (2 : ℝ) • e₁
  have hvt_ne : vt ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun x : E₂ ↦ x.ofLp 0) h0
    simp [vt, e₀, e₁, b, EuclideanSpace.basisFun_apply] at hc
  let W₀ : Submodule ℝ E₂ := ⊥; let W₁ : Submodule ℝ E₂ := ℝ ∙ vt; let W₂ : Submodule ℝ E₂ := ⊥
  have hW₀ : ∀ w ∈ W₀, d₀ w ∈ W₁ := fun w hw ↦ by simp [show w = 0 from hw]
  have hW₁ : ∀ w ∈ W₁, d₁ w ∈ W₂ := fun w _ ↦ by simp [d₁]
  have hW₁_top : W₁ ≠ ⊤ := finTwo_span_ne_top_of_coord1 (by
    simp [vt, e₀, e₁, b, EuclideanSpace.basisFun_apply])
  have hdot : ⟪(1 / 2 : ℝ) • e₁, vt⟫_ℝ = 1 := by
    rw [inner_smul_left, inner_add_right, inner_smul_right, h10, h11]; norm_num
  let π₀ : E₂ →L[ℝ] ↥W₀ := 0
  let π₁ : E₂ →L[ℝ] ↥W₁ := projSpanLine ((1 / 2 : ℝ) • e₁) vt
  let π₂ : E₂ →L[ℝ] ↥W₂ := 0
  have hπ₁ : ∀ w : W₁, π₁ (w : E₂) = w := projSpanLine_apply_mem hdot
  have hcomm₀ : ∀ u₀, (π₁ (d₀ u₀) : E₂) = d₀ (π₀ u₀ : E₂) := fun u₀ ↦ by
    simp [π₁, π₀, projSpanLine, d₀, inner_smul_left, h10]
  have hcomm₁ : ∀ u₁, (π₂ (d₁ u₁) : E₂) = d₁ (π₁ u₁ : E₂) := fun u₁ ↦ by simp [d₁]
  have hgap : ∀ h ∈ d₀.hodgeHarmonicSubspace d₁, h ≠ 0 → ‖h - (π₁ h : E₂)‖ < ‖h‖ :=
    fun h hh hne ↦ by
      rw [hharm_eq] at hh
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hh
      have hc : c ≠ 0 := fun hc0 ↦ hne (by simp [hc0])
      have hdiff : c • e₁ - (π₁ (c • e₁) : E₂) = (-(c / 2)) • e₀ := by
        change c • e₁ - ⟪(1 / 2 : ℝ) • e₁, c • e₁⟫_ℝ • (e₀ + (2 : ℝ) • e₁) = (-(c / 2)) • e₀
        rw [inner_smul_left, inner_smul_right, h11]; simp only [conj_trivial, mul_one]
        ext i; fin_cases i <;> simp [e₀, e₁, b, EuclideanSpace.basisFun_apply] <;> ring
      rw [hdiff, norm_smul, norm_smul, b.orthonormal.norm_eq_one 0, b.orthonormal.norm_eq_one 1,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact half_lt_self (abs_pos.mpr hc)
  have hdim := finrank_subcomplex_hodgeHarmonicSubspace_eq_of_harmonicGap_of_finiteDimensional
    hcomp (Submodule.isClosed_of_finiteDimensional _) hW₀ hW₁ π₀ π₁ π₂ hπ₁ hcomm₀ hcomm₁ hgap
  have hharm_ne :
      W₁.subtype ''
          ((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁) : Set W₁) ≠
        (d₀.hodgeHarmonicSubspace d₁ : Set E₂) := by
    intro heq
    have hvt_mem : (⟨vt, Submodule.mem_span_singleton_self vt⟩ : W₁) ∈
        (subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁) := by
      rw [mem_hodgeHarmonicSubspace_iff]
      have hsubW₀ : Subsingleton ↥W₀ := ⟨fun x y ↦ Subtype.ext <| by
        rw [show (x : E₂) = 0 from x.2, show (y : E₂) = 0 from y.2]⟩
      exact ⟨Subsingleton.elim _ 0, by ext⟩
    have hvt_amb : vt ∈ d₀.hodgeHarmonicSubspace d₁ := by
      have : vt ∈ W₁.subtype ''
          ((subcomplexDiff d₀ hW₀).hodgeHarmonicSubspace (subcomplexDiff d₁ hW₁) : Set W₁) :=
        ⟨⟨vt, Submodule.mem_span_singleton_self vt⟩, hvt_mem, rfl⟩
      rw [heq] at this; exact this
    rw [hharm_eq] at hvt_amb
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvt_amb
    have h0' := congrArg (fun x : E₂ ↦ x.ofLp 0) hc
    simp [vt, e₀, e₁, b, EuclideanSpace.basisFun_apply] at h0'
  exact ⟨d₀, d₁, W₀, W₁, W₂, hW₀, hW₁, π₀, π₁, π₂, hcomp, hd₀_ne, finTwo_span_ne_bot hvt_ne,
    hW₁_top, hπ₁, hcomm₀, hcomm₁, hgap, hdim.trans hfin_harm, hfin_harm, hharm_ne⟩

end Witnesses

end ContinuousLinearMap

end
