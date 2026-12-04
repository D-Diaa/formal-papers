module

public import PaperLib.Geometry.Diffeomorphism.Basic
public import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.RigidStabilizer
public import TauCeti.Geometry.Diffeomorphism.Congr
public import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

import TauCeti.Geometry.Manifold.Diffeomorph.Extend
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

/-!
# Compactly Supported Diffeomorphisms, Open Extensions, and Separation on `ℝ`

Support conjugation under diffeomorphisms, the normal subgroup `Diff_c^n(M)` of compactly
supported self-diffeomorphisms with compact collapse and Hausdorff directed union over compact
rigid stabilizers, open-submanifold extension isomorphism for rigid stabilizers and injective
homomorphism for compactly supported diffeomorphisms, and explicit smooth separation witnesses on
`ℝ` establishing `{1} ⊊ Diff_c^∞(ℝ) ⊊ Diff^∞(ℝ)`.

## Main declarations

- `Diffeomorph.movedPoints_diffCongr`, `Diffeomorph.closedActionSupport_diffCongr`,
  `Diffeomorph.HasCompactActionSupport`, `Diffeomorph.compactSupportSubgroup`,
  `Diffeomorph.instNormalCompactSupportSubgroup`, `Diffeomorph.compactSupportCongr`,
  `Diffeomorph.compactSupportSubgroup_eq_top`,
  `Diffeomorph.mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer`,
  `Diffeomorph.compactSupportSubgroup_eq_iSup_rigidStabilizer`,
  `Diffeomorph.coe_compactSupportSubgroup_eq_biUnion_rigidStabilizer`:
  support conjugation, normality of compactly supported diffeomorphisms, compact collapse, and
  Hausdorff union over compact rigid stabilizers.
- `Diffeomorph.extendOpenRigidDiffeomorph`, `Diffeomorph.rigidStabilizerOpenExtendMulEquiv`,
  `Diffeomorph.extendOpenCompactSupportDiffeomorph`, `Diffeomorph.extendOpenCompactSupportHom`,
  `Diffeomorph.extendOpenCompactSupportHom_injective`,
  `Diffeomorph.mem_range_extendOpenCompactSupportHom_iff`:
  open-submanifold rigid-stabilizer isomorphism and compact-support identity extension.
- `Diffeomorph.realAddRightOne`, `Diffeomorph.realCompactBump`,
  `Diffeomorph.instNontrivialCompactSupportSubgroupReal`,
  `Diffeomorph.compactSupportSubgroup_real_ne_bot`,
  `Diffeomorph.compactSupportSubgroup_real_ne_top`:
  unit translation and smooth bump diffeomorphism on `ℝ`, witnessing nontriviality and properness
  of `compactSupportSubgroup 𝓘(ℝ) ℝ ∞`.
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace PaperLib
open scoped Manifold ContDiff

namespace Diffeomorph

/-! ### 1. Compactly Supported Diffeomorphism Subgroup -/

section CompactSupport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω}

/-- Conjugating `f` by `e : M ≃ₘ^n⟮I, J⟯ N` transports `MulAction.movedPoints M f` by `e`. -/
@[simp] theorem movedPoints_diffCongr (e : M ≃ₘ^n⟮I, J⟯ N) (f : M ≃ₘ^n⟮I, I⟯ M) :
    MulAction.movedPoints N (diffCongr e f) = e '' MulAction.movedPoints M f := by
  ext y
  rw [MulAction.mem_movedPoints, smul_def, diffCongr_apply_apply, e.image_eq_preimage_symm,
    mem_preimage, MulAction.mem_movedPoints, smul_def, ne_eq, ne_eq]
  exact ⟨fun h hf ↦ h (by rw [hf, e.apply_symm_apply]),
    fun h he ↦ h (by simpa using congrArg e.symm he)⟩

/-- Conjugating `f` by `e : M ≃ₘ^n⟮I, J⟯ N` transports `MulAction.closedActionSupport M f` by
`e`. -/
@[simp] theorem closedActionSupport_diffCongr (e : M ≃ₘ^n⟮I, J⟯ N) (f : M ≃ₘ^n⟮I, I⟯ M) :
    MulAction.closedActionSupport N (diffCongr e f) = e '' MulAction.closedActionSupport M f := by
  rw [MulAction.closedActionSupport_def, movedPoints_diffCongr, ← coe_toHomeomorph e,
    ← e.toHomeomorph.image_closure, ← MulAction.closedActionSupport_def]

/-- Predicate that `MulAction.closedActionSupport M f` is compact in `M`. -/
def HasCompactActionSupport (f : M ≃ₘ^n⟮I, I⟯ M) : Prop :=
  IsCompact (MulAction.closedActionSupport M f)

/-- Explicit unfolding of `Diffeomorph.HasCompactActionSupport`. -/
theorem hasCompactActionSupport_def (f : M ≃ₘ^n⟮I, I⟯ M) :
    f.HasCompactActionSupport = IsCompact (MulAction.closedActionSupport M f) := rfl

/-- Characterization of `Diffeomorph.HasCompactActionSupport` as compactness of the closed action
support. -/
@[simp, grind =] theorem hasCompactActionSupport_iff {f : M ≃ₘ^n⟮I, I⟯ M} :
    f.HasCompactActionSupport ↔ IsCompact (MulAction.closedActionSupport M f) := Iff.rfl

/-- Conjugation by `e : M ≃ₘ^n⟮I, J⟯ N` preserves `HasCompactActionSupport`. -/
theorem hasCompactActionSupport_diffCongr_iff (e : M ≃ₘ^n⟮I, J⟯ N) (f : M ≃ₘ^n⟮I, I⟯ M) :
    (diffCongr e f).HasCompactActionSupport ↔ f.HasCompactActionSupport := by
  rw [hasCompactActionSupport_iff, hasCompactActionSupport_iff, closedActionSupport_diffCongr,
    ← coe_toHomeomorph e, e.toHomeomorph.isCompact_image]

variable (I M n) in
/-- Subgroup `Diff_c^n(M) ≤ M ≃ₘ^n⟮I, I⟯ M` of compactly supported `C^n` self-diffeomorphisms. -/
def compactSupportSubgroup : Subgroup (M ≃ₘ^n⟮I, I⟯ M) where
  carrier := {f : M ≃ₘ^n⟮I, I⟯ M | f.HasCompactActionSupport}
  one_mem' := by
    rw [mem_ofPred_eq, hasCompactActionSupport_iff, MulAction.closedActionSupport_one]
    exact isCompact_empty
  mul_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, hasCompactActionSupport_iff] at hf hg ⊢
    exact (hf.union hg).of_isClosed_subset (MulAction.isClosed_closedActionSupport (f * g))
      (MulAction.closedActionSupport_mul_subset f g)
  inv_mem' {f} hf := by
    rwa [mem_ofPred_eq, hasCompactActionSupport_iff, MulAction.closedActionSupport_inv]

variable (I M n) in
/-- Explicit carrier description of `Diffeomorph.compactSupportSubgroup`. -/
theorem compactSupportSubgroup_def :
    (compactSupportSubgroup I M n : Set (M ≃ₘ^n⟮I, I⟯ M)) =
      {f : M ≃ₘ^n⟮I, I⟯ M | f.HasCompactActionSupport} := rfl

/-- Membership in `Diffeomorph.compactSupportSubgroup` is equivalent to
`Diffeomorph.HasCompactActionSupport`. -/
@[simp, grind =] theorem mem_compactSupportSubgroup_iff {f : M ≃ₘ^n⟮I, I⟯ M} :
    f ∈ compactSupportSubgroup I M n ↔ f.HasCompactActionSupport := Iff.rfl

/-- Group isomorphism `compactSupportSubgroup I M n ≃* compactSupportSubgroup J N n` induced by
conjugation along `e : M ≃ₘ^n⟮I, J⟯ N`. -/
def compactSupportCongr (e : M ≃ₘ^n⟮I, J⟯ N) :
    compactSupportSubgroup I M n ≃* compactSupportSubgroup J N n where
  toFun f := ⟨diffCongr e f.1, (hasCompactActionSupport_diffCongr_iff e f.1).mpr f.2⟩
  invFun g := ⟨diffCongr e.symm g.1, (hasCompactActionSupport_diffCongr_iff e.symm g.1).mpr g.2⟩
  left_inv f := by ext x; simp [diffCongr_apply_apply]
  right_inv g := by ext y; simp [diffCongr_apply_apply]
  map_mul' f₁ f₂ := Subtype.ext (map_mul (diffCongr e) f₁.1 f₂.1)

/-- Explicit coercion description of `Diffeomorph.compactSupportCongr`. -/
theorem compactSupportCongr_def (e : M ≃ₘ^n⟮I, J⟯ N) (f : compactSupportSubgroup I M n) :
    compactSupportCongr e f =
      ⟨diffCongr e f.1, (hasCompactActionSupport_diffCongr_iff e f.1).mpr f.2⟩ := rfl

/-- Applying `compactSupportCongr e` evaluates as `diffCongr e` on the underlying diffeomorphism. -/
@[simp, grind =] theorem coe_compactSupportCongr_apply (e : M ≃ₘ^n⟮I, J⟯ N)
    (f : compactSupportSubgroup I M n) :
    (compactSupportCongr e f : N ≃ₘ^n⟮J, J⟯ N) = diffCongr e f.1 := rfl

/-- Pointwise action formula for `Diffeomorph.compactSupportCongr`. -/
@[grind =] theorem compactSupportCongr_apply_apply (e : M ≃ₘ^n⟮I, J⟯ N)
    (f : compactSupportSubgroup I M n) (y : N) :
    (compactSupportCongr e f : N ≃ₘ^n⟮J, J⟯ N) y = e (f.1 (e.symm y)) := by
  rw [coe_compactSupportCongr_apply, diffCongr_apply_apply]

/-- The inverse of `Diffeomorph.compactSupportCongr e` conjugates by `e.symm`. -/
@[simp] theorem compactSupportCongr_symm (e : M ≃ₘ^n⟮I, J⟯ N) :
    (compactSupportCongr e).symm = compactSupportCongr e.symm := by ext g y; rfl

/-- Conjugating `compactSupportSubgroup I M n` by `Diffeomorph.refl` is the identity isomorphism. -/
@[simp] theorem compactSupportCongr_refl :
    compactSupportCongr (Diffeomorph.refl I M n) =
      MulEquiv.refl (compactSupportSubgroup I M n) := by ext f x; simp

/-- Functoriality of `Diffeomorph.compactSupportCongr` under `Diffeomorph.trans`. -/
@[simp] theorem compactSupportCongr_trans (e : M ≃ₘ^n⟮I, J⟯ N) (e' : N ≃ₘ^n⟮J, K⟯ P) :
    compactSupportCongr (e.trans e') =
      (compactSupportCongr e).trans (compactSupportCongr e') := by ext f z; simp

/-- `compactSupportSubgroup I M n` is normal in `M ≃ₘ^n⟮I, I⟯ M`. -/
instance instNormalCompactSupportSubgroup : (compactSupportSubgroup I M n).Normal where
  conj_mem f hf g := by
    have hconj : g * f * g⁻¹ = diffCongr g f := by ext x; simp [diffCongr_apply_apply]
    rwa [mem_compactSupportSubgroup_iff, hconj, hasCompactActionSupport_diffCongr_iff]

/-- On a compact manifold `M`, `compactSupportSubgroup I M n = ⊤`. -/
@[simp] theorem compactSupportSubgroup_eq_top [CompactSpace M] : compactSupportSubgroup I M n = ⊤ :=
  by ext f; simp [(MulAction.isClosed_closedActionSupport f).isCompact]

/-- For closed `C : Set M`, `MulAction.closedActionSupport M f ⊆ C` iff `f` lies in
`MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) C`. -/
theorem closedActionSupport_subset_iff_mem_rigidStabilizer {C : Set M} (hC : IsClosed C)
    {f : M ≃ₘ^n⟮I, I⟯ M} :
    MulAction.closedActionSupport M f ⊆ C ↔ f ∈ MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) C := by
  rw [MulAction.closedActionSupport_def, hC.closure_subset_iff, MulAction.mem_rigidStabilizer_iff]

/-- On a Hausdorff manifold `M`, `f ∈ compactSupportSubgroup I M n` iff `f` belongs to the rigid
stabilizer of some compact subset `K ⊆ M`. -/
theorem mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer [T2Space M]
    {f : M ≃ₘ^n⟮I, I⟯ M} :
    f ∈ compactSupportSubgroup I M n ↔
      ∃ K : Set M, IsCompact K ∧ f ∈ MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) K := by
  refine ⟨fun hf ↦ ⟨MulAction.closedActionSupport M f, hf,
    (closedActionSupport_subset_iff_mem_rigidStabilizer
      (MulAction.isClosed_closedActionSupport f)).mp Subset.rfl⟩, ?_⟩
  rintro ⟨K, hK, hfK⟩
  exact hK.of_isClosed_subset (MulAction.isClosed_closedActionSupport f)
    ((closedActionSupport_subset_iff_mem_rigidStabilizer hK.isClosed).mpr hfK)

/-- On a Hausdorff manifold `M`, `compactSupportSubgroup I M n` is the supremum of
`MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) K` over all compact subsets `K ⊆ M`. -/
theorem compactSupportSubgroup_eq_iSup_rigidStabilizer [T2Space M] :
    compactSupportSubgroup I M n =
      ⨆ K : {K : Set M // IsCompact K}, MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) K.1 := by
  refine le_antisymm (fun f hf ↦ ?_) (iSup_le fun K f hfK ↦
    mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer.mpr ⟨K.1, K.2, hfK⟩)
  obtain ⟨K, hK, hfK⟩ := mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer.mp hf
  exact Subgroup.mem_iSup_of_mem ⟨K, hK⟩ hfK

/-- Set-level directed union over compact rigid stabilizers on a Hausdorff manifold `M`. -/
theorem coe_compactSupportSubgroup_eq_biUnion_rigidStabilizer [T2Space M] :
    (compactSupportSubgroup I M n : Set (M ≃ₘ^n⟮I, I⟯ M)) =
      ⋃ K : {K : Set M // IsCompact K},
        (MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) K.1 : Set (M ≃ₘ^n⟮I, I⟯ M)) := by
  ext f; simp only [SetLike.mem_coe, mem_iUnion, Subtype.exists, exists_prop,
    mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer]

end CompactSupport

/-! ### 2. Open-Submanifold Extension for Rigid Stabilizers and Compact Support -/

section OpenExtension

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

private theorem image_open_eq_of_mem_rigidStabilizer {U : Opens M} {C : Set M} (hCU : C ⊆ U)
    {f : M ≃ₘ^n⟮I, I⟯ M} (hf : f ∈ MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) C) :
    f '' (U : Set M) = (U : Set M) := by
  have hfix : ∀ x ∉ (U : Set M), f x = x := fun x hxU ↦
    MulAction.mem_rigidStabilizer_iff_forall.mp hf x fun hxC ↦ hxU (hCU hxC)
  have hcompl : f '' (U : Set M)ᶜ = (U : Set M)ᶜ := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hfix x hx], fun hy ↦ ⟨y, hy, hfix y hy⟩⟩
  rw [← compl_compl (U : Set M), ← coe_toEquiv f, f.toEquiv.image_compl, coe_toEquiv, hcompl,
    compl_compl]

private theorem contMDiff_extendById (U : Opens M) {C : Set M} (hC : IsClosed C)
    (hCU : C ⊆ (U : Set M)) (L : U ≃ₘ^n⟮I, I⟯ U) (hL : ∀ z : U, z.1 ∉ C → L z = z) :
    ContMDiff I I n (Subtype.val.extend (fun z : U ↦ (L z : M)) id) := by
  let F : M → M := Subtype.val.extend (fun z : U ↦ (L z : M)) id
  have hFU (z : U) : F z = L z := Subtype.val_injective.extend_apply _ _ z
  have hFC {y : M} (hy : y ∉ C) : F y = y := by
    by_cases hyU : y ∈ U
    · exact (hFU ⟨y, hyU⟩).trans (congrArg Subtype.val (hL ⟨y, hyU⟩ hy))
    · exact extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hyU (hz ▸ z.2)
  intro y
  by_cases hyU : y ∈ U
  · refine ((TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := n) (U := U)
      ⟨y, hyU⟩).contMDiffAt_comp_iff le_rfl).mp ?_
    rw [show F ∘ (Subtype.val : U → M) = Subtype.val ∘ L from funext hFU]
    exact (contMDiff_subtype_val.comp L.contMDiff).contMDiffAt
  · exact contMDiffAt_id.congr_of_eventuallyEq
      (eventually_of_mem (hC.isOpen_compl.mem_nhds fun hmem ↦ hyU (hCU hmem)) fun _ hw ↦ hFC hw)

/-- Extension by the identity outside `U : Opens M` of an element `g` of
`MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)` for closed `C ⊆ U`. -/
noncomputable def extendOpenRigidDiffeomorph (U : Opens M) {C : Set M} (hC : IsClosed C)
    (hCU : C ⊆ (U : Set M))
    (g : MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)) :
    M ≃ₘ^n⟮I, I⟯ M where
  toFun := Subtype.val.extend (fun z : U ↦ (g.1 z : M)) id
  invFun := Subtype.val.extend (fun z : U ↦ (g.1.symm z : M)) id
  left_inv x := by
    by_cases hxU : x ∈ U
    · change Subtype.val.extend (fun z : U ↦ (g.1.symm z : M)) id
        (Subtype.val.extend (fun z : U ↦ (g.1 z : M)) id (⟨x, hxU⟩ : U)) = x
      rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply,
        g.1.symm_apply_apply]
    · have hnot : ¬ ∃ z : U, (z : M) = x := fun ⟨z, hz⟩ ↦ hxU (hz ▸ z.2)
      simp [extend_apply' _ _ _ hnot]
  right_inv x := by
    by_cases hxU : x ∈ U
    · change Subtype.val.extend (fun z : U ↦ (g.1 z : M)) id
        (Subtype.val.extend (fun z : U ↦ (g.1.symm z : M)) id (⟨x, hxU⟩ : U)) = x
      rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply,
        g.1.apply_symm_apply]
    · have hnot : ¬ ∃ z : U, (z : M) = x := fun ⟨z, hz⟩ ↦ hxU (hz ▸ z.2)
      simp [extend_apply' _ _ _ hnot]
  contMDiff_toFun := by
    exact contMDiff_extendById U hC hCU g.1 (MulAction.mem_rigidStabilizer_iff_forall.mp g.2)
  contMDiff_invFun := by
    exact contMDiff_extendById U hC hCU g.1.symm
      (MulAction.mem_rigidStabilizer_iff_forall.mp (Subgroup.inv_mem _ g.2))

/-- On `U`, `extendOpenRigidDiffeomorph U hC hCU g` agrees with `g.1`. -/
@[simp, grind =] theorem extendOpenRigidDiffeomorph_apply_coe (U : Opens M) {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (g : MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)) (z : U) :
    extendOpenRigidDiffeomorph U hC hCU g z = g.1 z :=
  Subtype.val_injective.extend_apply (fun w : U ↦ (g.1 w : M)) id z

/-- `extendOpenRigidDiffeomorph U hC hCU g` fixes every point outside `U`. -/
theorem extendOpenRigidDiffeomorph_apply_of_notMem_opens (U : Opens M) {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (g : MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)) {y : M}
    (hy : y ∉ U) : extendOpenRigidDiffeomorph U hC hCU g y = y :=
  extend_apply' (fun w : U ↦ (g.1 w : M)) id y fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)

/-- `extendOpenRigidDiffeomorph U hC hCU g` fixes every point outside `C`. -/
theorem extendOpenRigidDiffeomorph_apply_of_notMem_closed (U : Opens M) {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (g : MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)) {y : M}
    (hy : y ∉ C) : extendOpenRigidDiffeomorph U hC hCU g y = y := by
  by_cases hyU : y ∈ U
  · exact (extendOpenRigidDiffeomorph_apply_coe U hC hCU g ⟨y, hyU⟩).trans
      (congrArg Subtype.val (MulAction.mem_rigidStabilizer_iff_forall.mp g.2 ⟨y, hyU⟩ hy))
  · exact extendOpenRigidDiffeomorph_apply_of_notMem_opens U hC hCU g hyU

/-- **Open-submanifold extension isomorphism for rigid stabilizers**: for `U : Opens M` and closed
`C ⊆ U`, extending by the identity outside `U` gives an isomorphism between rigid stabilizers. -/
noncomputable def rigidStabilizerOpenExtendMulEquiv (U : Opens M) {C : Set M} (hC : IsClosed C)
    (hCU : C ⊆ (U : Set M)) :
    MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C) ≃*
      MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) C where
  toFun g := ⟨extendOpenRigidDiffeomorph U hC hCU g, MulAction.mem_rigidStabilizer_iff_forall.mpr
    fun _ hy ↦ extendOpenRigidDiffeomorph_apply_of_notMem_closed U hC hCU g hy⟩
  invFun f := ⟨f.1.restrictOpens U U (by exact image_open_eq_of_mem_rigidStabilizer hCU f.2),
    MulAction.mem_rigidStabilizer_iff_forall.mpr fun z hz ↦ Subtype.ext (by
      simpa only [smul_def, coe_restrictOpens_apply] using
        MulAction.mem_rigidStabilizer_iff_forall.mp f.2 z.1 hz)⟩
  left_inv g := by
    ext z
    simpa only [coe_restrictOpens_apply] using extendOpenRigidDiffeomorph_apply_coe U hC hCU g z
  right_inv f := by
    ext y
    by_cases hyU : y ∈ U
    · exact (extendOpenRigidDiffeomorph_apply_coe U hC hCU _ ⟨y, hyU⟩).trans
        (coe_restrictOpens_apply f.1 U U (image_open_eq_of_mem_rigidStabilizer hCU f.2) ⟨y, hyU⟩)
    · exact (extendOpenRigidDiffeomorph_apply_of_notMem_opens U hC hCU _ hyU).trans
        (MulAction.mem_rigidStabilizer_iff_forall.mp f.2 y fun hyC ↦ hyU (hCU hyC)).symm
  map_mul' g₁ g₂ := by
    ext y
    by_cases hyU : y ∈ U
    · change extendOpenRigidDiffeomorph U hC hCU (g₁ * g₂) (⟨y, hyU⟩ : U) =
        extendOpenRigidDiffeomorph U hC hCU g₁
          (extendOpenRigidDiffeomorph U hC hCU g₂ (⟨y, hyU⟩ : U))
      rw [extendOpenRigidDiffeomorph_apply_coe, extendOpenRigidDiffeomorph_apply_coe,
        extendOpenRigidDiffeomorph_apply_coe]; rfl
    · simp only [Subgroup.coe_mul, mul_apply,
        extendOpenRigidDiffeomorph_apply_of_notMem_opens U hC hCU _ hyU]

/-- Explicit coercion description of `Diffeomorph.rigidStabilizerOpenExtendMulEquiv`. -/
theorem rigidStabilizerOpenExtendMulEquiv_def (U : Opens M) {C : Set M} (hC : IsClosed C)
    (hCU : C ⊆ (U : Set M))
    (g : MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)) :
    (rigidStabilizerOpenExtendMulEquiv U hC hCU g : M ≃ₘ^n⟮I, I⟯ M) =
      extendOpenRigidDiffeomorph U hC hCU g := rfl

/-- On `U`, `rigidStabilizerOpenExtendMulEquiv U hC hCU g` agrees with `g.1`. -/
@[simp, grind =] theorem rigidStabilizerOpenExtendMulEquiv_apply_coe (U : Opens M) {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (g : MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)) (z : U) :
    (rigidStabilizerOpenExtendMulEquiv U hC hCU g : M ≃ₘ^n⟮I, I⟯ M) z = g.1 z :=
  extendOpenRigidDiffeomorph_apply_coe U hC hCU g z

/-- `rigidStabilizerOpenExtendMulEquiv U hC hCU g` fixes every point outside `U`. -/
theorem rigidStabilizerOpenExtendMulEquiv_apply_of_notMem (U : Opens M) {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (g : MulAction.rigidStabilizer (U ≃ₘ^n⟮I, I⟯ U) ((Subtype.val : U → M) ⁻¹' C)) {y : M}
    (hy : y ∉ U) : (rigidStabilizerOpenExtendMulEquiv U hC hCU g : M ≃ₘ^n⟮I, I⟯ M) y = y :=
  extendOpenRigidDiffeomorph_apply_of_notMem_opens U hC hCU g hy

/-- The inverse of `rigidStabilizerOpenExtendMulEquiv U hC hCU` restricts ambient diffeomorphisms
to `U`. -/
@[simp] theorem coe_rigidStabilizerOpenExtendMulEquiv_symm_apply (U : Opens M) {C : Set M}
    (hC : IsClosed C) (hCU : C ⊆ (U : Set M))
    (f : MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) C) (z : U) :
    (((rigidStabilizerOpenExtendMulEquiv U hC hCU).symm f : U ≃ₘ^n⟮I, I⟯ U) z : M) = f.1 z :=
  coe_restrictOpens_apply f.1 U U (image_open_eq_of_mem_rigidStabilizer hCU f.2) z

section HausdorffOpenCompactSupport

variable [T2Space M]

/-- Ambient `C^n` diffeomorphism extending `g : compactSupportSubgroup I U n` by the identity
outside `U : Opens M` on a Hausdorff manifold `M`. -/
noncomputable def extendOpenCompactSupportDiffeomorph (U : Opens M)
    (g : compactSupportSubgroup I U n) : M ≃ₘ^n⟮I, I⟯ M :=
  extendOpenRigidDiffeomorph U (g.2.image continuous_subtype_val).isClosed
    (by rintro _ ⟨z, _, rfl⟩; exact z.2)
    ⟨g.1, MulAction.mem_rigidStabilizer_iff_forall.mpr fun z hz ↦
      MulAction.apply_eq_self_of_notMem_closedActionSupport fun hmem ↦ hz ⟨z, hmem, rfl⟩⟩

/-- On `U`, `extendOpenCompactSupportDiffeomorph U g` agrees with `g.1`. -/
@[simp, grind =] theorem extendOpenCompactSupportDiffeomorph_apply_coe (U : Opens M)
    (g : compactSupportSubgroup I U n) (z : U) :
    extendOpenCompactSupportDiffeomorph U g z = g.1 z :=
  extendOpenRigidDiffeomorph_apply_coe U _ _ _ z

/-- `extendOpenCompactSupportDiffeomorph U g` fixes every point outside `U`. -/
theorem extendOpenCompactSupportDiffeomorph_apply_of_notMem (U : Opens M)
    (g : compactSupportSubgroup I U n) {y : M} (hy : y ∉ U) :
    extendOpenCompactSupportDiffeomorph U g y = y :=
  extendOpenRigidDiffeomorph_apply_of_notMem_opens U _ _ _ hy

/-- Moving points of `extendOpenCompactSupportDiffeomorph U g` in `M` equal the image of the moving
points of `g.1` in `U`. -/
@[simp] theorem movedPoints_extendOpenCompactSupportDiffeomorph (U : Opens M)
    (g : compactSupportSubgroup I U n) :
    MulAction.movedPoints M (extendOpenCompactSupportDiffeomorph U g) =
      (Subtype.val : U → M) '' MulAction.movedPoints U g.1 := by
  ext y
  rw [MulAction.mem_movedPoints, smul_def]
  refine ⟨fun hy ↦ ?_, fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ?_⟩
  · have hyU : y ∈ U := by
      by_contra hnot; exact hy (extendOpenCompactSupportDiffeomorph_apply_of_notMem U g hnot)
    exact ⟨⟨y, hyU⟩, MulAction.mem_movedPoints.mpr fun hfix ↦
      hy ((extendOpenCompactSupportDiffeomorph_apply_coe U g ⟨y, hyU⟩).trans
        (congrArg Subtype.val hfix)), rfl⟩
  · rw [extendOpenCompactSupportDiffeomorph_apply_coe]
    exact fun h ↦ MulAction.mem_movedPoints.mp hz (Subtype.ext h)

/-- On a Hausdorff manifold `M`, `MulAction.closedActionSupport M` of the open extension equals the
subtype image of `MulAction.closedActionSupport U g.1`. -/
@[simp] theorem closedActionSupport_extendOpenCompactSupportDiffeomorph (U : Opens M)
    (g : compactSupportSubgroup I U n) :
    MulAction.closedActionSupport M (extendOpenCompactSupportDiffeomorph U g) =
      (Subtype.val : U → M) '' MulAction.closedActionSupport U g.1 := by
  have hK : IsCompact ((Subtype.val : U → M) '' MulAction.closedActionSupport U g.1) :=
    g.2.image continuous_subtype_val
  apply Subset.antisymm
  · rw [MulAction.closedActionSupport_def, movedPoints_extendOpenCompactSupportDiffeomorph]
    exact hK.isClosed.closure_subset_iff.mpr (image_mono (MulAction.subset_closedActionSupport g.1))
  · rintro _ ⟨z, hz, rfl⟩
    rw [MulAction.closedActionSupport_def] at hz
    rw [MulAction.closedActionSupport_def, movedPoints_extendOpenCompactSupportDiffeomorph,
      mem_closure_iff]
    intro W hW hzW
    obtain ⟨w, hwW, hwMov⟩ := (mem_closure_iff.mp hz) (Subtype.val ⁻¹' W)
      (hW.preimage continuous_subtype_val) hzW
    exact ⟨w.1, hwW, w, hwMov, rfl⟩

/-- Group homomorphism `compactSupportSubgroup I U n →* compactSupportSubgroup I M n` extending
compactly supported diffeomorphisms of `U : Opens M` by the identity outside `U`. -/
noncomputable def extendOpenCompactSupportHom (U : Opens M) :
    compactSupportSubgroup I U n →* compactSupportSubgroup I M n where
  toFun g := ⟨extendOpenCompactSupportDiffeomorph U g, by
    rw [mem_compactSupportSubgroup_iff, hasCompactActionSupport_iff,
      closedActionSupport_extendOpenCompactSupportDiffeomorph]
    exact g.2.image continuous_subtype_val⟩
  map_one' := by
    ext y
    by_cases hyU : y ∈ U
    · exact extendOpenCompactSupportDiffeomorph_apply_coe U 1 ⟨y, hyU⟩
    · exact extendOpenCompactSupportDiffeomorph_apply_of_notMem U 1 hyU
  map_mul' g₁ g₂ := by
    ext y
    by_cases hyU : y ∈ U
    · change extendOpenCompactSupportDiffeomorph U (g₁ * g₂) (⟨y, hyU⟩ : U) =
        extendOpenCompactSupportDiffeomorph U g₁
          (extendOpenCompactSupportDiffeomorph U g₂ (⟨y, hyU⟩ : U))
      rw [extendOpenCompactSupportDiffeomorph_apply_coe,
        extendOpenCompactSupportDiffeomorph_apply_coe,
        extendOpenCompactSupportDiffeomorph_apply_coe]; rfl
    · simp only [Subgroup.coe_mul, mul_apply,
        extendOpenCompactSupportDiffeomorph_apply_of_notMem U _ hyU]

/-- Explicit coercion description of `Diffeomorph.extendOpenCompactSupportHom`. -/
theorem extendOpenCompactSupportHom_def (U : Opens M) (g : compactSupportSubgroup I U n) :
    (extendOpenCompactSupportHom U g : M ≃ₘ^n⟮I, I⟯ M) = extendOpenCompactSupportDiffeomorph U g :=
  rfl

/-- On `U`, `extendOpenCompactSupportHom U g` agrees with `g.1`. -/
@[simp, grind =] theorem extendOpenCompactSupportHom_apply_coe (U : Opens M)
    (g : compactSupportSubgroup I U n) (z : U) :
    (extendOpenCompactSupportHom U g : M ≃ₘ^n⟮I, I⟯ M) z = g.1 z :=
  extendOpenCompactSupportDiffeomorph_apply_coe U g z

/-- `extendOpenCompactSupportHom U g` fixes every point outside `U`. -/
theorem extendOpenCompactSupportHom_apply_of_notMem (U : Opens M)
    (g : compactSupportSubgroup I U n) {y : M} (hy : y ∉ U) :
    (extendOpenCompactSupportHom U g : M ≃ₘ^n⟮I, I⟯ M) y = y :=
  extendOpenCompactSupportDiffeomorph_apply_of_notMem U g hy

/-- `extendOpenCompactSupportHom U` is injective on any Hausdorff manifold `M`. -/
theorem extendOpenCompactSupportHom_injective (U : Opens M) :
    Injective (extendOpenCompactSupportHom (I := I) (n := n) U) := fun _ _ h ↦ by
  ext z
  simpa only [extendOpenCompactSupportHom_apply_coe] using
    congrArg (fun f : compactSupportSubgroup I M n ↦ (f : M ≃ₘ^n⟮I, I⟯ M) z.1) h

/-- Image characterization of `extendOpenCompactSupportHom U` on a Hausdorff manifold `M`: an
element `f : compactSupportSubgroup I M n` lies in the range iff its closed action support in `M`
is contained in `U`. -/
theorem mem_range_extendOpenCompactSupportHom_iff (U : Opens M)
    {f : compactSupportSubgroup I M n} :
    f ∈ MonoidHom.range (extendOpenCompactSupportHom (I := I) (n := n) U) ↔
      MulAction.closedActionSupport M f.1 ⊆ (U : Set M) := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [extendOpenCompactSupportHom_def, closedActionSupport_extendOpenCompactSupportDiffeomorph]
    rintro _ ⟨z, _, rfl⟩; exact z.2
  · intro hsub
    set C : Set M := MulAction.closedActionSupport M f.1
    have hC : IsClosed C := MulAction.isClosed_closedActionSupport f.1
    have hfC : f.1 ∈ MulAction.rigidStabilizer (M ≃ₘ^n⟮I, I⟯ M) C :=
      (closedActionSupport_subset_iff_mem_rigidStabilizer hC).mp Subset.rfl
    let gU : U ≃ₘ^n⟮I, I⟯ U :=
      f.1.restrictOpens U U (image_open_eq_of_mem_rigidStabilizer hsub hfC)
    have himg : (Subtype.val : U → M) '' ((Subtype.val : U → M) ⁻¹' C) = C :=
      (Subtype.image_preimage_coe (U : Set M) C).trans (inter_eq_self_of_subset_right hsub)
    have hemb : IsInducing (Subtype.val : U → M) := IsInducing.subtypeVal
    have hK_U : IsCompact ((Subtype.val : U → M) ⁻¹' C) := by
      rw [hemb.isCompact_iff, himg]; exact f.2
    have hgU_cs : gU.HasCompactActionSupport := by
      rw [hasCompactActionSupport_iff, MulAction.closedActionSupport_def]
      exact hK_U.of_isClosed_subset isClosed_closure
        ((hC.preimage continuous_subtype_val).closure_subset_iff.mpr fun z hz ↦
          MulAction.subset_closedActionSupport f.1 (MulAction.mem_movedPoints.mpr fun h ↦
            MulAction.mem_movedPoints.mp hz (Subtype.ext <| by
              simpa only [gU, smul_def, coe_restrictOpens_apply] using h)))
    refine ⟨⟨gU, hgU_cs⟩, ?_⟩
    ext y
    by_cases hyU : y ∈ U
    · simpa only [gU, coe_restrictOpens_apply] using
        extendOpenCompactSupportHom_apply_coe U ⟨gU, hgU_cs⟩ ⟨y, hyU⟩
    · exact (extendOpenCompactSupportHom_apply_of_notMem U ⟨gU, hgU_cs⟩ hyU).trans
        (MulAction.apply_eq_self_of_notMem_closedActionSupport fun hmem ↦ hyU (hsub hmem)).symm

end HausdorffOpenCompactSupport

end OpenExtension

/-! ### 3. Explicit Separation Witnesses on `ℝ` at Smoothness `∞` -/

section RealSeparationWitnesses

/-- The smooth unit translation `x ↦ x + 1` on `ℝ` as an element of `ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ`. -/
noncomputable def realAddRightOne : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  Diffeomorph.smulAdd ∞ (1 : ℝ) (1 : ℝ) one_ne_zero

/-- Explicit definition of `Diffeomorph.realAddRightOne` via `Diffeomorph.smulAdd`. -/
theorem realAddRightOne_def :
    realAddRightOne = Diffeomorph.smulAdd ∞ (1 : ℝ) (1 : ℝ) one_ne_zero := rfl

/-- Evaluating `Diffeomorph.realAddRightOne` at `x` yields `x + 1`. -/
@[simp, grind =] theorem realAddRightOne_apply (x : ℝ) : realAddRightOne x = x + 1 := by
  simp [realAddRightOne_def]

/-- Evaluating `Diffeomorph.realAddRightOne.symm` at `x` yields `x - 1`. -/
@[simp] theorem realAddRightOne_symm_apply (x : ℝ) : realAddRightOne.symm x = x - 1 := by
  simp [realAddRightOne_def]

/-- Every real number is moved by `realAddRightOne`. -/
@[simp] theorem movedPoints_realAddRightOne : MulAction.movedPoints ℝ realAddRightOne = univ := by
  ext x; simp only [MulAction.mem_movedPoints, smul_def, realAddRightOne_apply, mem_univ, iff_true]
  linarith

/-- The closed action support of `realAddRightOne` is `univ : Set ℝ`. -/
@[simp] theorem closedActionSupport_realAddRightOne :
    MulAction.closedActionSupport ℝ realAddRightOne = univ := by
  rw [MulAction.closedActionSupport_def, movedPoints_realAddRightOne, closure_univ]

/-- `realAddRightOne` does not have compact action support on `ℝ`. -/
theorem not_hasCompactActionSupport_realAddRightOne :
    ¬ realAddRightOne.HasCompactActionSupport := by
  rw [hasCompactActionSupport_iff, closedActionSupport_realAddRightOne]
  intro hcomp; obtain ⟨B, hB⟩ := hcomp.bddAbove; linarith [hB (mem_univ (B + 1))]

/-- `realAddRightOne` does not belong to `compactSupportSubgroup 𝓘(ℝ) ℝ ∞`. -/
theorem realAddRightOne_notMem_compactSupportSubgroup :
    realAddRightOne ∉ compactSupportSubgroup 𝓘(ℝ) ℝ ∞ :=
  not_hasCompactActionSupport_realAddRightOne

/-- Existence of a smooth (`C^∞`) self-diffeomorphism of `ℝ` moving `0` and fixing every point
outside `[-2, 2]`. -/
theorem exists_realCompactBump :
    ∃ β : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, β 0 ≠ 0 ∧ ∀ x ∉ Icc (-2 : ℝ) 2, β x = x := by
  obtain ⟨δ, hδ, τ, -, hball, -, hτc⟩ :=
    TauCeti.exists_diffeomorph_family_apply_eq_add (0 : ℝ) (r := 2) (by norm_num) (n := (⊤ : ℕ∞))
      le_top
  set d : ℝ := min (δ / 2) 1
  have hd0 : 0 < d := lt_min (half_pos hδ) one_pos
  have hdδ : ‖d‖ < δ := by
    rw [Real.norm_of_nonneg hd0.le]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨τ d, by rw [hτc d hdδ, zero_add]; exact hd0.ne', fun x hx ↦ hball d x fun hxb ↦ hx ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hxb
  exact ⟨hxb.1.le, hxb.2.le⟩

/-- Smooth (`C^∞`) self-diffeomorphism of `ℝ` moving `0` and fixing every point outside
`[-2, 2]`. -/
noncomputable def realCompactBump : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := exists_realCompactBump.choose

/-- `realCompactBump` moves `0`. -/
theorem realCompactBump_apply_zero_ne_zero : realCompactBump 0 ≠ 0 :=
  exists_realCompactBump.choose_spec.1

/-- `realCompactBump` fixes every point outside `[-2, 2]`. -/
theorem realCompactBump_apply_eq_self_of_notMem_Icc {x : ℝ} (hx : x ∉ Icc (-2 : ℝ) 2) :
    realCompactBump x = x := exists_realCompactBump.choose_spec.2 x hx

/-- `realCompactBump` has compact action support in `ℝ` (contained in `[-2, 2]`). -/
theorem hasCompactActionSupport_realCompactBump : realCompactBump.HasCompactActionSupport :=
  isCompact_Icc.of_isClosed_subset (MulAction.isClosed_closedActionSupport realCompactBump)
    ((closedActionSupport_subset_iff_mem_rigidStabilizer isClosed_Icc).mpr
      (MulAction.mem_rigidStabilizer_iff_forall.mpr fun _ ↦
        realCompactBump_apply_eq_self_of_notMem_Icc))

/-- `realCompactBump` belongs to `compactSupportSubgroup 𝓘(ℝ) ℝ ∞`. -/
theorem realCompactBump_mem_compactSupportSubgroup :
    realCompactBump ∈ compactSupportSubgroup 𝓘(ℝ) ℝ ∞ := hasCompactActionSupport_realCompactBump

/-- `realCompactBump` is not the identity diffeomorphism `1` of `ℝ`. -/
theorem realCompactBump_ne_one : realCompactBump ≠ 1 := fun h ↦
  realCompactBump_apply_zero_ne_zero (congrArg (fun f : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ ↦ f 0) h)

/-- `compactSupportSubgroup 𝓘(ℝ) ℝ ∞` is nontrivial. -/
scoped instance instNontrivialCompactSupportSubgroupReal :
    Nontrivial (compactSupportSubgroup 𝓘(ℝ) ℝ ∞) :=
  ⟨⟨realCompactBump, realCompactBump_mem_compactSupportSubgroup⟩, 1,
    Subtype.coe_ne_coe.mp realCompactBump_ne_one⟩

/-- On `ℝ`, `compactSupportSubgroup 𝓘(ℝ) ℝ ∞ ≠ ⊥`. -/
theorem compactSupportSubgroup_real_ne_bot : compactSupportSubgroup 𝓘(ℝ) ℝ ∞ ≠ ⊥ := fun hbot ↦
  realCompactBump_ne_one (Subgroup.mem_bot.mp (hbot ▸ realCompactBump_mem_compactSupportSubgroup))

/-- On `ℝ`, `compactSupportSubgroup 𝓘(ℝ) ℝ ∞ ≠ ⊤`. -/
theorem compactSupportSubgroup_real_ne_top : compactSupportSubgroup 𝓘(ℝ) ℝ ∞ ≠ ⊤ := fun htop ↦
  realAddRightOne_notMem_compactSupportSubgroup (htop ▸ Subgroup.mem_top realAddRightOne)

end RealSeparationWitnesses


end Diffeomorph
