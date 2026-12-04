module

public import PaperLib.Geometry.Lie.HomogeneousSpace.Submersion
public import PaperLib.Geometry.Lie.SymmetricPair
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm

/-!
# Orthogonal Reductive Complements, Isotropy Invariance, and Natural Reductivity

Let `G` be a finite-dimensional smooth real Lie group (`[LieGroup I ∞ G] [T2Space G]`),
`K : Subgroup G` a subgroup, and `B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ` a
symmetric, positive-definite continuous bilinear form on `GroupLieAlgebra I G`.

1. **Orthogonal complements**:
   `LieGroup.normalComplement B K` (`= B.toBilinForm.orthogonal (tangentSubalgebra K)`) complements
   `LieGroup.tangentSubalgebra K` in `GroupLieAlgebra I G`, while its derivation-level preimage
   `LieGroup.normalDerivComplement B K` complements `(lieSubalgebraOfSubgroup K).toSubmodule` in
   `LeftInvariantDerivation I G`.
2. **Adjoint isotropy invariance and reductive decomposition**:
   When `B` is `Ad(G)`-invariant, both `tangentSubalgebra K` and `normalComplement B K` are
   `Ad(K)`-invariant (`LieGroup.adjoint_mem_tangentSubalgebra`,
   `LieGroup.adjoint_mem_normalComplement`), and infinitesimal `ad`-invariance of `B` yields
   `⁅K, M⁆ ⊆ M`, giving `LieAlgebra.IsReductiveDecomposition` both on `LeftInvariantDerivation I G`
   (`LieGroup.isReductiveDecomposition_tangentSubalgebra_normalComplement`) and on
   `GroupLieAlgebra I G`
   (`LieGroup.isReductiveDecomposition_tangentLieSubalgebra_normalComplement`).
3. **Canonical vertical/horizontal projections and natural reductivity**:
   Associated to `tangentSubalgebra K ⊕ normalComplement B K = GroupLieAlgebra I G` are the
   canonical linear projections `LieGroup.projVertical` and `LieGroup.projHorizontal`, which are
   `B`-orthogonal and satisfy the natural-reductivity identity
   `B (projHorizontal ⁅Z, X⁆) Y + B X (projHorizontal ⁅Z, Y⁆) = 0` for all `Z ∈ GroupLieAlgebra I G`
   and `X, Y ∈ normalComplement B K` (`LieGroup.bilinForm_projHorizontal_lie_add_eq_zero`).

## Main declarations

* `LieGroup.normalComplement`, `LieGroup.normalDerivComplement`,
  `LieGroup.isCompl_tangentSubalgebra_normalComplement`,
  `LieGroup.isCompl_lieSubalgebraOfSubgroup_normalDerivComplement`
* `LieGroup.adjoint_mem_tangentSubalgebra`, `LieGroup.adjoint_mem_normalComplement`,
  `LieGroup.lie_mem_normalComplement_of_mem_tangentSubalgebra`,
  `LieGroup.lie_mem_normalDerivComplement_of_mem_lieSubalgebraOfSubgroup`,
  `LieGroup.isReductiveDecomposition_tangentSubalgebra_normalComplement`,
  `LieGroup.isReductiveDecomposition_tangentLieSubalgebra_normalComplement`
* `LieGroup.projVertical`, `LieGroup.projHorizontal`, `LieGroup.projVertical_add_projHorizontal`,
  `LieGroup.bilinForm_projVertical_projHorizontal`,
  `LieGroup.bilinForm_projHorizontal_projVertical`,
  `LieGroup.bilinForm_projHorizontal_lie_add_eq_zero`
-/

public section

noncomputable section

open Bundle Function Manifold Set Topology TauCeti TauCeti.Lie
open scoped ContDiff Manifold Topology

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Normal orthogonal complements on `GroupLieAlgebra` and `LeftInvariantDerivation` -/

/-- The `B`-orthogonal complement of `tangentSubalgebra K` inside `GroupLieAlgebra I G`. -/
def normalComplement (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (K : Subgroup G) : Submodule ℝ (GroupLieAlgebra I G) :=
  B.toBilinForm.orthogonal (tangentSubalgebra (I := I) K)

/-- Defining equation for `normalComplement`. -/
theorem normalComplement_def (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (K : Subgroup G) :
    normalComplement B K = B.toBilinForm.orthogonal (tangentSubalgebra (I := I) K) := by
  rfl

/-- Membership characterization for `normalComplement`. -/
@[simp, grind =]
theorem mem_normalComplement_iff {B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}
    {K : Subgroup G} {X : GroupLieAlgebra I G} :
    X ∈ normalComplement B K ↔ ∀ Y ∈ tangentSubalgebra (I := I) K, B Y X = 0 := by
  rw [normalComplement_def, LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

/-- The derivation-level normal complement in `LeftInvariantDerivation I G`, obtained as the
preimage of `normalComplement B K` under `leftInvariantDerivationEquivGroupLieAlgebra`. -/
def normalDerivComplement (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (K : Subgroup G) : Submodule ℝ (LeftInvariantDerivation I G) :=
  (normalComplement B K).comap
    (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearMap

/-- Defining equation for `normalDerivComplement`. -/
theorem normalDerivComplement_def (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (K : Subgroup G) :
    normalDerivComplement B K =
      (normalComplement B K).comap
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearMap := by
  rfl

/-- Membership characterization for `normalDerivComplement`. -/
@[simp, grind =]
theorem mem_normalDerivComplement_iff
    {B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ} {K : Subgroup G}
    {D : LeftInvariantDerivation I G} :
    D ∈ normalDerivComplement B K ↔
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint D ∈ normalComplement B K := by
  rfl

/-- Mapping `normalDerivComplement B K` to `GroupLieAlgebra I G` recovers `normalComplement B K`. -/
@[simp]
theorem tangentComplement_normalDerivComplement
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ) (K : Subgroup G) :
    tangentComplement (I := I) (normalDerivComplement B K) = normalComplement B K := by
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  ext X
  rw [mem_tangentComplement_iff, mem_normalDerivComplement_iff, e.apply_symm_apply]

/-- For a symmetric positive-definite bilinear form `B`, `tangentSubalgebra K` and
`normalComplement B K` are complementary subspaces of `GroupLieAlgebra I G`. -/
theorem isCompl_tangentSubalgebra_normalComplement
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G) :
    IsCompl (tangentSubalgebra (I := I) K) (normalComplement B K) := by
  let _ : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have hBsymm : B.toBilinForm.IsSymm := ⟨hsymm⟩
  rw [normalComplement_def, B.toBilinForm.isCompl_orthogonal_iff_disjoint hBsymm.isRefl,
    disjoint_iff, Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨hvK, hvM⟩ := Submodule.mem_inf.mp hv
  have hv0 : B v v = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hvM v hvK
  by_contra hne
  exact (hpos v hne).ne' hv0

/-- For a symmetric positive-definite bilinear form `B`, `(lieSubalgebraOfSubgroup K).toSubmodule`
and `normalDerivComplement B K` are complementary subspaces of `LeftInvariantDerivation I G`. -/
theorem isCompl_lieSubalgebraOfSubgroup_normalDerivComplement
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G) :
    IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule (normalDerivComplement B K) := by
  let e := leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have hc := isCompl_tangentSubalgebra_normalComplement B hsymm hpos K
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro D hD
    obtain ⟨hDK, hDM⟩ := Submodule.mem_inf.mp hD
    have heK : e D ∈ tangentSubalgebra (I := I) K := by
      rw [mem_tangentSubalgebra_iff, e.symm_apply_apply]
      exact hDK
    have he0 : e D = 0 := hc.disjoint.le_bot ⟨heK, mem_normalDerivComplement_iff.mp hDM⟩
    exact e.injective (he0.trans (map_zero e).symm)
  · rw [eq_top_iff]
    intro D _
    have htop : e D ∈ tangentSubalgebra (I := I) K ⊔ normalComplement B K := by
      rw [hc.sup_eq_top]
      trivial
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp htop
    refine Submodule.mem_sup.mpr ⟨e.symm u, ?_, e.symm v, ?_, ?_⟩
    · exact (mem_tangentSubalgebra_iff (I := I)).mp hu
    · rw [mem_normalDerivComplement_iff, e.apply_symm_apply]
      exact hv
    · calc
        e.symm u + e.symm v = e.symm (u + v) := (e.symm.map_add u v).symm
        _ = e.symm (e D) := congrArg e.symm huv
        _ = D := e.symm_apply_apply D

/-! ### 2. Adjoint isotropy invariance and `LieAlgebra.IsReductiveDecomposition` -/

/-- `tangentSubalgebra K` is invariant under `adjointContinuousLinearMap k` for every `k ∈ K`. -/
theorem adjoint_mem_tangentSubalgebra {K : Subgroup G} {k : G} (hk : k ∈ K)
    {Y : GroupLieAlgebra I G} (hY : Y ∈ tangentSubalgebra (I := I) K) :
    adjointContinuousLinearMap (I := I) k Y ∈ tangentSubalgebra (I := I) K := by
  let h₁ : I.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  have hsymm (Z : GroupLieAlgebra I G) :
      (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G) h₁).symm Z = e.symm Z := by
    apply (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G) h₁).injective
    simp [e]
  rw [mem_tangentSubalgebra_iff] at hY ⊢
  rw [hsymm] at hY ⊢
  rw [adjointContinuousLinearMap_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_symm_mfderiv_conjDiffeomorph]
  exact Ad_mem_lieSubalgebraOfSubgroup (Subgroup.le_normalizer hk) hY

/-- If `B` is `Ad(G)`-invariant, then `normalComplement B K` is invariant under
`adjointContinuousLinearMap k` for every `k ∈ K`. -/
theorem adjoint_mem_normalComplement
    {B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} {k : G} (hk : k ∈ K)
    {X : GroupLieAlgebra I G} (hX : X ∈ normalComplement B K) :
    adjointContinuousLinearMap (I := I) k X ∈ normalComplement B K := by
  rw [mem_normalComplement_iff]
  intro Y hY
  have hY' : adjointContinuousLinearMap (I := I) k⁻¹ Y ∈ tangentSubalgebra (I := I) K :=
    adjoint_mem_tangentSubalgebra (K.inv_mem hk) hY
  have hkY : adjointContinuousLinearMap (I := I) k
      (adjointContinuousLinearMap (I := I) k⁻¹ Y) = Y := by
    have hcomp := congrArg (fun L ↦ L Y) (adjointContinuousLinearMap_mul (I := I) k k⁻¹).symm
    simpa [mul_inv_cancel] using hcomp
  rw [← hkY, hAd]
  exact mem_normalComplement_iff.mp hX _ hY'

/-- Infinitesimal reductivity on `GroupLieAlgebra I G`: if `B` is `Ad(G)`-invariant, then
`⁅X, Y⁆ ∈ normalComplement B K` for all `X ∈ tangentSubalgebra K` and `Y ∈ normalComplement B K`. -/
theorem lie_mem_normalComplement_of_mem_tangentSubalgebra
    {B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} {X Y : GroupLieAlgebra I G}
    (hX : X ∈ tangentSubalgebra (I := I) K) (hY : Y ∈ normalComplement B K) :
    ⁅X, Y⁆ ∈ normalComplement B K := by
  rw [mem_normalComplement_iff]
  intro Z hZ
  have hinv := lieInvariant_of_adjoint_invariant (I := I) (G := G) hAd X Z Y
  simp only [ContinuousLinearMap.toBilinForm_apply] at hinv
  have hXZY : B ⁅X, Z⁆ Y = 0 :=
    mem_normalComplement_iff.mp hY _ (lie_mem_tangentSubalgebra hX hZ)
  linarith

/-- Infinitesimal reductivity on `LeftInvariantDerivation I G`: if `B` is `Ad(G)`-invariant, then
`⁅D, M⁆ ∈ normalDerivComplement B K` for all `D ∈ lieSubalgebraOfSubgroup K` and
`M ∈ normalDerivComplement B K`. -/
theorem lie_mem_normalDerivComplement_of_mem_lieSubalgebraOfSubgroup
    {B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} {D M : LeftInvariantDerivation I G}
    (hD : D ∈ lieSubalgebraOfSubgroup (I := I) K) (hM : M ∈ normalDerivComplement B K) :
    ⁅D, M⁆ ∈ normalDerivComplement B K := by
  let h₁ : I.IsInteriorPoint (1 : G) := BoundarylessManifold.isInteriorPoint
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁
  have heq (W : LeftInvariantDerivation I G) :
      leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G) h₁ W = e W := by simp [e]
  rw [mem_normalDerivComplement_iff, heq, e.map_lie]
  apply lie_mem_normalComplement_of_mem_tangentSubalgebra hAd
  · rw [mem_tangentSubalgebra_iff]
    have hsymm : (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G) h₁).symm (e D) =
        D := by rw [← heq]; exact LinearEquiv.symm_apply_apply _ D
    rwa [hsymm]
  · rw [← heq]
    exact mem_normalDerivComplement_iff.mp hM

/-- For a symmetric positive-definite `Ad(G)`-invariant bilinear form `B` and any subgroup
`K : Subgroup G`, `(lieSubalgebraOfSubgroup K, normalDerivComplement B K)` is a reductive
Lie-algebra decomposition (`LieAlgebra.IsReductiveDecomposition`) of
`LeftInvariantDerivation I G`. -/
theorem isReductiveDecomposition_tangentSubalgebra_normalComplement
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    (K : Subgroup G) :
    LieAlgebra.IsReductiveDecomposition
      (lieSubalgebraOfSubgroup (I := I) K) (normalDerivComplement B K) :=
  ⟨isCompl_lieSubalgebraOfSubgroup_normalDerivComplement B hsymm hpos K,
    fun _ hD _ hM ↦ lie_mem_normalDerivComplement_of_mem_lieSubalgebraOfSubgroup hAd hD hM⟩

/-- Tangent-level reductive decomposition: for a symmetric positive-definite `Ad(G)`-invariant
bilinear form `B` and any subgroup `K : Subgroup G`,
`(tangentLieSubalgebra K, normalComplement B K)` is a reductive Lie-algebra decomposition of
`GroupLieAlgebra I G`. -/
theorem isReductiveDecomposition_tangentLieSubalgebra_normalComplement
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    (K : Subgroup G) :
    LieAlgebra.IsReductiveDecomposition
      (tangentLieSubalgebra (I := I) K) (normalComplement B K) :=
  ⟨by simpa only [tangentLieSubalgebra_toSubmodule] using
      isCompl_tangentSubalgebra_normalComplement B hsymm hpos K,
    fun _ hX _ hY ↦ lie_mem_normalComplement_of_mem_tangentSubalgebra hAd
      (mem_tangentLieSubalgebra_iff.mp hX) hY⟩

/-! ### 3. Canonical vertical/horizontal projections and natural reductivity -/

/-- Canonical linear projection `GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G` onto
`tangentSubalgebra K` along `normalComplement B K`. -/
def projVertical (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G) :
    GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
  (tangentSubalgebra (I := I) K).projection (normalComplement B K)
    (isCompl_tangentSubalgebra_normalComplement B hsymm hpos K)

/-- Defining equation for `projVertical`. -/
theorem projVertical_def (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G) :
    projVertical B hsymm hpos K =
      (tangentSubalgebra (I := I) K).projection (normalComplement B K)
        (isCompl_tangentSubalgebra_normalComplement B hsymm hpos K) := by
  rfl

/-- Canonical linear projection `GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G` onto
`normalComplement B K` along `tangentSubalgebra K`. -/
def projHorizontal (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G) :
    GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
  (normalComplement B K).projection (tangentSubalgebra (I := I) K)
    (isCompl_tangentSubalgebra_normalComplement B hsymm hpos K).symm

/-- Defining equation for `projHorizontal`. -/
theorem projHorizontal_def (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G) :
    projHorizontal B hsymm hpos K =
      (normalComplement B K).projection (tangentSubalgebra (I := I) K)
        (isCompl_tangentSubalgebra_normalComplement B hsymm hpos K).symm := by
  rfl

/-- `projVertical` takes values in `tangentSubalgebra K`. -/
theorem projVertical_mem (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G)
    (X : GroupLieAlgebra I G) :
    projVertical B hsymm hpos K X ∈ tangentSubalgebra (I := I) K := by
  rw [projVertical_def]
  exact Submodule.projection_apply_mem _ X

/-- `projHorizontal` takes values in `normalComplement B K`. -/
theorem projHorizontal_mem (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G)
    (X : GroupLieAlgebra I G) :
    projHorizontal B hsymm hpos K X ∈ normalComplement B K := by
  rw [projHorizontal_def]
  exact Submodule.projection_apply_mem _ X

/-- `projVertical` acts as the identity on `tangentSubalgebra K`. -/
@[simp]
theorem projVertical_of_mem_tangentSubalgebra
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) {K : Subgroup G}
    {X : GroupLieAlgebra I G} (hX : X ∈ tangentSubalgebra (I := I) K) :
    projVertical B hsymm hpos K X = X := by
  rw [projVertical_def]
  exact Submodule.projection_apply_of_mem_left _ hX

/-- `projVertical` vanishes on `normalComplement B K`. -/
@[simp]
theorem projVertical_of_mem_normalComplement
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) {K : Subgroup G}
    {X : GroupLieAlgebra I G} (hX : X ∈ normalComplement B K) :
    projVertical B hsymm hpos K X = 0 := by
  rw [projVertical_def]
  exact Submodule.projection_apply_of_mem_right _ hX

/-- `projHorizontal` acts as the identity on `normalComplement B K`. -/
@[simp]
theorem projHorizontal_of_mem_normalComplement
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) {K : Subgroup G}
    {X : GroupLieAlgebra I G} (hX : X ∈ normalComplement B K) :
    projHorizontal B hsymm hpos K X = X := by
  rw [projHorizontal_def]
  exact Submodule.projection_apply_of_mem_left _ hX

/-- `projHorizontal` vanishes on `tangentSubalgebra K`. -/
@[simp]
theorem projHorizontal_of_mem_tangentSubalgebra
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) {K : Subgroup G}
    {X : GroupLieAlgebra I G} (hX : X ∈ tangentSubalgebra (I := I) K) :
    projHorizontal B hsymm hpos K X = 0 := by
  rw [projHorizontal_def]
  exact Submodule.projection_apply_of_mem_right _ hX

/-- Every `X ∈ GroupLieAlgebra I G` decomposes as `projVertical X + projHorizontal X = X`. -/
theorem projVertical_add_projHorizontal
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G)
    (X : GroupLieAlgebra I G) :
    projVertical B hsymm hpos K X + projHorizontal B hsymm hpos K X = X := by
  rw [projVertical_def, projHorizontal_def]
  exact Submodule.projection_add_projection_eq_self _ X

/-- `projVertical X` and `projHorizontal Y` are `B`-orthogonal. -/
theorem bilinForm_projVertical_projHorizontal
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G)
    (X Y : GroupLieAlgebra I G) :
    B (projVertical B hsymm hpos K X) (projHorizontal B hsymm hpos K Y) = 0 :=
  mem_normalComplement_iff.mp (projHorizontal_mem B hsymm hpos K Y) _
    (projVertical_mem B hsymm hpos K X)

/-- `projHorizontal X` and `projVertical Y` are `B`-orthogonal. -/
theorem bilinForm_projHorizontal_projVertical
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (K : Subgroup G)
    (X Y : GroupLieAlgebra I G) :
    B (projHorizontal B hsymm hpos K X) (projVertical B hsymm hpos K Y) = 0 := by
  rw [hsymm]
  exact bilinForm_projVertical_projHorizontal B hsymm hpos K Y X

/-- **Natural reductivity** of the normal orthogonal decomposition: for any
`Z ∈ GroupLieAlgebra I G` (in particular `Z ∈ normalComplement B K`) and
`X, Y ∈ normalComplement B K`,
`B (projHorizontal ⁅Z, X⁆) Y + B X (projHorizontal ⁅Z, Y⁆) = 0`. -/
theorem bilinForm_projHorizontal_lie_add_eq_zero
    (B : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hAd : ∀ g v w, B (adjointContinuousLinearMap g v) (adjointContinuousLinearMap g w) = B v w)
    {K : Subgroup G} (Z : GroupLieAlgebra I G)
    {X Y : GroupLieAlgebra I G} (hX : X ∈ normalComplement B K)
    (hY : Y ∈ normalComplement B K) :
    B (projHorizontal B hsymm hpos K ⁅Z, X⁆) Y +
      B X (projHorizontal B hsymm hpos K ⁅Z, Y⁆) = 0 := by
  have hinv := lieInvariant_of_adjoint_invariant (I := I) (G := G) hAd Z X Y
  have h1 : B (projHorizontal B hsymm hpos K ⁅Z, X⁆) Y = B ⁅Z, X⁆ Y := by
    conv_rhs => rw [← projVertical_add_projHorizontal B hsymm hpos K ⁅Z, X⁆]
    rw [map_add, add_apply,
      mem_normalComplement_iff.mp hY _ (projVertical_mem B hsymm hpos K ⁅Z, X⁆), zero_add]
  have h2 : B X (projHorizontal B hsymm hpos K ⁅Z, Y⁆) = B X ⁅Z, Y⁆ := by
    conv_rhs => rw [← projVertical_add_projHorizontal B hsymm hpos K ⁅Z, Y⁆]
    rw [map_add, hsymm X (projVertical B hsymm hpos K ⁅Z, Y⁆),
      mem_normalComplement_iff.mp hX _ (projVertical_mem B hsymm hpos K ⁅Z, Y⁆), zero_add]
  rw [h1, h2]
  simp only [ContinuousLinearMap.toBilinForm_apply] at hinv
  linarith

end LieGroup

end
