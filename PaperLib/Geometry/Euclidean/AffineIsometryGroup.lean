module

public import PaperLib.Geometry.Euclidean.Bieberbach.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import TauCeti.Analysis.Normed.Affine.Isometry.SemidirectProduct

/-!
# Affine Isometry Groups, Point Groups, and Translation Subspaces

This module develops the general algebraic and geometric interface for subgroups of the affine
isometry group $\mathrm{E}(V) = V \simeq^{\mathrm{ai}}_{\mathbb{R}} V$ of a real normed vector
space $V$ (and, for orthogonality statements, a real inner product space $V$), building on the
semidirect-product decomposition
$\mathrm{E}(V) \simeq \mathbb{R}^V_{\mathrm{trans}} \rtimes \mathrm{O}(V)$ and the Mazur--Ulam
theorem, using only standard Lean axioms:

* **Point-group projection**: defines `EuclideanGeometry.pointGroupHom` as the canonical
  surjective homomorphism
  $\pi \colon (V \simeq^{\mathrm{ai}}_{\mathbb{R}} V) \to (V \simeq^{\mathrm{li}}_{\mathbb{R}} V)$,
  characterizes its kernel as the subgroup of pure translations, proves the affine decomposition
  $g(x) = \pi(g)(x) + g(0)$, and establishes the conjugation formula
  $g \tau_v g^{-1} = \tau_{\pi(g) v}$.
* **Translation inclusion and subgroup invariants**: defines the injective homomorphism
  `EuclideanGeometry.constVAddHom`, the point group `EuclideanGeometry.pointGroup`, and the
  additive translation subgroup `EuclideanGeometry.translationAddSubgroup`, and proves invariance
  of the translation subgroup under the point-group action.
* **Subspace-translation subgroups and orthogonal invariance**: defines the predicate
  `EuclideanGeometry.IsSubspaceTranslation` and the associated $\mathbb{R}$-linear subspace
  `EuclideanGeometry.translationSubspace`, and proves that both the translation subspace and its
  orthogonal complement (in an inner product space) are invariant under the point group.
* **Mazur--Ulam bridge**: constructs the group isomorphism
  `EuclideanGeometry.isometryEquivMulEquivAffine` between `V ≃ᵢ V` and `V ≃ᵃⁱ[ℝ] V`, and shows
  that on `EuclideanSpace ℝ (Fin k)` the point-group projection recovers
  `EuclideanGeometry.eucRot`.
* **Concrete witnesses**: verifies that the full translation subgroup on $\mathbb{R}$ satisfies
  `EuclideanGeometry.IsSubspaceTranslation` with trivial point group, whereas the integer
  translation subgroup on $\mathbb{R}$ does not.

## Main declarations

* `EuclideanGeometry.pointGroupHom`, `EuclideanGeometry.pointGroupHom_surjective`,
  `EuclideanGeometry.mem_ker_pointGroupHom_iff`,
  `EuclideanGeometry.apply_eq_pointGroupHom_add_zero`, `EuclideanGeometry.conj_constVAdd`.
* `EuclideanGeometry.constVAddHom`, `EuclideanGeometry.constVAddHom_injective`,
  `EuclideanGeometry.range_constVAddHom`.
* `EuclideanGeometry.pointGroup`, `EuclideanGeometry.mem_pointGroup_iff`.
* `EuclideanGeometry.translationAddSubgroup`,
  `EuclideanGeometry.translationAddSubgroup_smul_invariant`.
* `EuclideanGeometry.IsSubspaceTranslation`, `EuclideanGeometry.translationSubspace`,
  `EuclideanGeometry.translationSubspace_pointGroup_invariant`,
  `EuclideanGeometry.translationSubspace_orthogonal_pointGroup_invariant`.
* `EuclideanGeometry.isometryEquivMulEquivAffine`,
  `EuclideanGeometry.pointGroupHom_comp_isometryEquivMulEquivAffine_euclidean`.
* `EuclideanGeometry.isSubspaceTranslation_ker_pointGroupHom_real`,
  `EuclideanGeometry.not_isSubspaceTranslation_zpowers_constVAdd_real`.
-/

public section

open scoped InnerProductSpace

namespace EuclideanGeometry

/-! ### Point-group projection and pure translations -/

section PointGroupHom

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The canonical point-group projection $\pi \colon \mathrm{E}(V) \to \mathrm{O}(V)$ sending an
affine isometry of a real normed space $V$ to its underlying linear isometry equivalence. -/
@[expose]
noncomputable def pointGroupHom : (V ≃ᵃⁱ[ℝ] V) →* (V ≃ₗᵢ[ℝ] V) where
  toFun := AffineIsometryEquiv.linearIsometryEquiv
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Definitional unfolding of `EuclideanGeometry.pointGroupHom`. -/
theorem pointGroupHom_def :
    ⇑(pointGroupHom V) = AffineIsometryEquiv.linearIsometryEquiv :=
  rfl

variable {V}

/-- Evaluating `EuclideanGeometry.pointGroupHom` returns the linear isometry part. -/
@[simp]
theorem pointGroupHom_apply (g : V ≃ᵃⁱ[ℝ] V) :
    pointGroupHom V g = g.linearIsometryEquiv :=
  rfl

/-- Compatibility of `EuclideanGeometry.pointGroupHom` with the semidirect-product decomposition
of `V ≃ᵃⁱ[ℝ] V`. -/
theorem pointGroupHom_eq_semidirectProductMulEquiv (g : V ≃ᵃⁱ[ℝ] V) :
    pointGroupHom V g = (AffineIsometryEquiv.semidirectProductMulEquiv g).right :=
  (AffineIsometryEquiv.semidirectProductMulEquiv_right g).symm

/-- The point-group projection sends a linear isometry equivalence (viewed as an affine isometry)
to itself. -/
theorem pointGroupHom_toAffineIsometryEquiv (A : V ≃ₗᵢ[ℝ] V) :
    pointGroupHom V A.toAffineIsometryEquiv = A := by
  ext x
  rfl

/-- The point-group projection sends every pure translation to the identity linear isometry. -/
theorem pointGroupHom_constVAdd (v : V) :
    pointGroupHom V (AffineIsometryEquiv.constVAdd ℝ V v) = 1 := by
  rw [pointGroupHom_eq_semidirectProductMulEquiv,
    AffineIsometryEquiv.semidirectProductMulEquiv_constVAdd]
  rfl

variable (V)

/-- The point-group projection $\pi \colon \mathrm{E}(V) \to \mathrm{O}(V)$ is surjective. -/
theorem pointGroupHom_surjective : Function.Surjective (pointGroupHom V) :=
  fun A ↦ ⟨A.toAffineIsometryEquiv, pointGroupHom_toAffineIsometryEquiv A⟩

variable {V}

/-- Every affine isometry decomposes canonically as $g(x) = \pi(g)(x) + g(0)$. -/
theorem apply_eq_pointGroupHom_add_zero (g : V ≃ᵃⁱ[ℝ] V) (x : V) :
    g x = pointGroupHom V g x + g 0 := by
  simpa using g.map_vadd (0 : V) x

/-- The kernel of `EuclideanGeometry.pointGroupHom` consists precisely of pure translations. -/
theorem mem_ker_pointGroupHom_iff {g : V ≃ᵃⁱ[ℝ] V} :
    g ∈ (pointGroupHom V).ker ↔ ∃ v : V, g = AffineIsometryEquiv.constVAdd ℝ V v := by
  constructor
  · intro hg
    refine ⟨g 0, AffineIsometryEquiv.ext fun x ↦ ?_⟩
    rw [apply_eq_pointGroupHom_add_zero g x, MonoidHom.mem_ker.mp hg]
    simp [add_comm]
  · rintro ⟨v, rfl⟩
    exact pointGroupHom_constVAdd v

/-- Conjugating a pure translation by an affine isometry $g$ transforms its translation vector
by the linear part $\pi(g)$. -/
theorem conj_constVAdd (g : V ≃ᵃⁱ[ℝ] V) (v : V) :
    g * AffineIsometryEquiv.constVAdd ℝ V v * g⁻¹ =
      AffineIsometryEquiv.constVAdd ℝ V (pointGroupHom V g v) := by
  refine AffineIsometryEquiv.ext fun x ↦ ?_
  change g (v + g⁻¹ x) = pointGroupHom V g v + x
  have h := g.map_vadd (g⁻¹ x) v
  simpa [AffineIsometryEquiv.apply_symm_apply] using h

variable (V)

/-- The canonical group homomorphism embedding `Multiplicative V` into the affine isometry group
as pure translations. -/
@[expose]
noncomputable def constVAddHom : Multiplicative V →* (V ≃ᵃⁱ[ℝ] V) where
  toFun v := AffineIsometryEquiv.constVAdd ℝ V (Multiplicative.toAdd v)
  map_one' := by
    refine AffineIsometryEquiv.ext fun x ↦ ?_
    simp
  map_mul' u v := by
    refine AffineIsometryEquiv.ext fun x ↦ ?_
    simp [add_assoc]

/-- Definitional unfolding of `EuclideanGeometry.constVAddHom`. -/
theorem constVAddHom_def :
    ⇑(constVAddHom V) = fun v ↦ AffineIsometryEquiv.constVAdd ℝ V (Multiplicative.toAdd v) :=
  rfl

variable {V}

/-- Evaluating `EuclideanGeometry.constVAddHom` produces the corresponding pure translation. -/
@[simp]
theorem constVAddHom_apply (v : Multiplicative V) :
    constVAddHom V v = AffineIsometryEquiv.constVAdd ℝ V (Multiplicative.toAdd v) :=
  rfl

variable (V)

/-- The translation embedding `EuclideanGeometry.constVAddHom` is injective. -/
theorem constVAddHom_injective : Function.Injective (constVAddHom V) := by
  intro u v h
  have h0 : (constVAddHom V u) (0 : V) = (constVAddHom V v) (0 : V) :=
    DFunLike.congr_fun h 0
  have hadd : Multiplicative.toAdd u = Multiplicative.toAdd v := by
    simpa using h0
  exact Multiplicative.toAdd.injective hadd

/-- The range of `EuclideanGeometry.constVAddHom` equals the kernel of
`EuclideanGeometry.pointGroupHom`. -/
theorem range_constVAddHom : (constVAddHom V).range = (pointGroupHom V).ker := by
  ext g
  rw [MonoidHom.mem_range, mem_ker_pointGroupHom_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨Multiplicative.toAdd v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨Multiplicative.ofAdd v, rfl⟩

end PointGroupHom

/-! ### Point group and translation subgroup of an affine isometry subgroup -/

section Subgroups

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point group of a subgroup $\Gamma \le \mathrm{E}(V)$, defined as its image under the
point-group projection $\pi \colon \mathrm{E}(V) \to \mathrm{O}(V)$. -/
@[expose]
noncomputable def pointGroup (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Subgroup (V ≃ₗᵢ[ℝ] V) :=
  Γ.map (pointGroupHom V)

/-- Definitional unfolding of `EuclideanGeometry.pointGroup`. -/
theorem pointGroup_def (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) :
    pointGroup Γ = Γ.map (pointGroupHom V) :=
  rfl

/-- Membership characterization for `EuclideanGeometry.pointGroup`. -/
@[simp]
theorem mem_pointGroup_iff {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} {A : V ≃ₗᵢ[ℝ] V} :
    A ∈ pointGroup Γ ↔ ∃ g ∈ Γ, pointGroupHom V g = A :=
  Subgroup.mem_map

/-- The additive subgroup of translation vectors $v \in V$ whose pure translation belongs to
$\Gamma \le \mathrm{E}(V)$. -/
@[expose]
noncomputable def translationAddSubgroup (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : AddSubgroup V where
  carrier := {v : V | AffineIsometryEquiv.constVAdd ℝ V v ∈ Γ}
  zero_mem' := by
    change AffineIsometryEquiv.constVAdd ℝ V (0 : V) ∈ Γ
    have h1 : AffineIsometryEquiv.constVAdd ℝ V (0 : V) = 1 :=
      (constVAddHom V).map_one
    rw [h1]
    exact Γ.one_mem
  add_mem' {u v} hu hv := by
    change AffineIsometryEquiv.constVAdd ℝ V (u + v) ∈ Γ
    have hmul : AffineIsometryEquiv.constVAdd ℝ V (u + v) =
        AffineIsometryEquiv.constVAdd ℝ V u * AffineIsometryEquiv.constVAdd ℝ V v :=
      (constVAddHom V).map_mul (Multiplicative.ofAdd u) (Multiplicative.ofAdd v)
    rw [hmul]
    exact Γ.mul_mem hu hv
  neg_mem' {v} hv := by
    change AffineIsometryEquiv.constVAdd ℝ V (-v) ∈ Γ
    have hinv : AffineIsometryEquiv.constVAdd ℝ V (-v) =
        (AffineIsometryEquiv.constVAdd ℝ V v)⁻¹ :=
      (constVAddHom V).map_inv (Multiplicative.ofAdd v)
    rw [hinv]
    exact Γ.inv_mem hv

/-- Definitional unfolding of the carrier of `EuclideanGeometry.translationAddSubgroup`. -/
theorem translationAddSubgroup_def (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) :
    (translationAddSubgroup Γ : Set V) = {v : V | AffineIsometryEquiv.constVAdd ℝ V v ∈ Γ} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.translationAddSubgroup`. -/
@[simp]
theorem mem_translationAddSubgroup_iff {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} {v : V} :
    v ∈ translationAddSubgroup Γ ↔ AffineIsometryEquiv.constVAdd ℝ V v ∈ Γ :=
  Iff.rfl

/-- The translation subgroup of $\Gamma \le \mathrm{E}(V)$ is invariant under the action of its
point group. -/
theorem translationAddSubgroup_smul_invariant {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} {A : V ≃ₗᵢ[ℝ] V}
    (hA : A ∈ pointGroup Γ) {v : V} (hv : v ∈ translationAddSubgroup Γ) :
    A v ∈ translationAddSubgroup Γ := by
  rcases mem_pointGroup_iff.mp hA with ⟨g, hg, rfl⟩
  rw [mem_translationAddSubgroup_iff, ← conj_constVAdd]
  exact Γ.mul_mem (Γ.mul_mem hg hv) (Γ.inv_mem hg)

end Subgroups

/-! ### Subspace-translation subgroups and orthogonal invariance -/

section TranslationSubspace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Predicate asserting that the translation subgroup of $\Gamma \le \mathrm{E}(V)$ is closed
under real scalar multiplication, i.e., forms a real linear subspace of $V$. -/
@[expose]
def IsSubspaceTranslation (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) : Prop :=
  ∀ (c : ℝ) (v : V), v ∈ translationAddSubgroup Γ → c • v ∈ translationAddSubgroup Γ

/-- Definitional unfolding of `EuclideanGeometry.IsSubspaceTranslation`. -/
theorem isSubspaceTranslation_def (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) :
    IsSubspaceTranslation Γ =
      ∀ (c : ℝ) (v : V), v ∈ translationAddSubgroup Γ → c • v ∈ translationAddSubgroup Γ :=
  rfl

/-- Characterization of `EuclideanGeometry.IsSubspaceTranslation`. -/
theorem isSubspaceTranslation_iff {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} :
    IsSubspaceTranslation Γ ↔
      ∀ (c : ℝ) (v : V), v ∈ translationAddSubgroup Γ → c • v ∈ translationAddSubgroup Γ :=
  Iff.rfl

/-- The real linear subspace of translation vectors of $\Gamma \le \mathrm{E}(V)$ when
`EuclideanGeometry.IsSubspaceTranslation Γ` holds. -/
@[expose]
noncomputable def translationSubspace (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ) :
    Submodule ℝ V where
  toAddSubmonoid := (translationAddSubgroup Γ).toAddSubmonoid
  smul_mem' c v hv := hT c v hv

/-- Definitional unfolding of the carrier of `EuclideanGeometry.translationSubspace`. -/
theorem translationSubspace_def (Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)) (hT : IsSubspaceTranslation Γ) :
    (translationSubspace Γ hT : Set V) = (translationAddSubgroup Γ : Set V) :=
  rfl

/-- Membership characterization for `EuclideanGeometry.translationSubspace`. -/
@[simp]
theorem mem_translationSubspace_iff {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)} (hT : IsSubspaceTranslation Γ)
    {v : V} : v ∈ translationSubspace Γ hT ↔ v ∈ translationAddSubgroup Γ :=
  Iff.rfl

/-- The translation subspace of $\Gamma$ is invariant under the point group of $\Gamma$. -/
theorem translationSubspace_pointGroup_invariant {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
    (hT : IsSubspaceTranslation Γ) {A : V ≃ₗᵢ[ℝ] V} (hA : A ∈ pointGroup Γ) {v : V}
    (hv : v ∈ translationSubspace Γ hT) : A v ∈ translationSubspace Γ hT :=
  translationAddSubgroup_smul_invariant hA hv

end TranslationSubspace

section OrthogonalInvariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- In a real inner product space $V$, the orthogonal complement of the translation subspace of
$\Gamma \le \mathrm{E}(V)$ is invariant under the point group of $\Gamma$. -/
theorem translationSubspace_orthogonal_pointGroup_invariant {Γ : Subgroup (V ≃ᵃⁱ[ℝ] V)}
    (hT : IsSubspaceTranslation Γ) {A : V ≃ₗᵢ[ℝ] V} (hA : A ∈ pointGroup Γ) {v : V}
    (hv : v ∈ (translationSubspace Γ hT)ᗮ) :
    A v ∈ (translationSubspace Γ hT)ᗮ := by
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  have hw' : A⁻¹ w ∈ translationSubspace Γ hT :=
    translationSubspace_pointGroup_invariant hT ((pointGroup Γ).inv_mem hA) hw
  have hinner : ⟪A (A⁻¹ w), A v⟫_ℝ = ⟪A⁻¹ w, v⟫_ℝ := A.inner_map_map (A⁻¹ w) v
  have hAA : A (A⁻¹ w) = w := A.apply_symm_apply w
  rw [hAA] at hinner
  rw [hinner]
  exact hv (A⁻¹ w) hw'

end OrthogonalInvariance

/-! ### Mazur--Ulam bridge and compatibility with `EuclideanSpace` -/

section MazurUlamBridge

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Mazur--Ulam group isomorphism identifying surjective isometries `V ≃ᵢ V` of a real normed
space $V$ with affine isometry equivalences `V ≃ᵃⁱ[ℝ] V`. -/
@[expose]
noncomputable def isometryEquivMulEquivAffine : (V ≃ᵢ V) ≃* (V ≃ᵃⁱ[ℝ] V) where
  toFun g := g.toRealAffineIsometryEquiv
  invFun f := f.toIsometryEquiv
  left_inv g := g.coe_toRealAffineIsometryEquiv
  right_inv f := by
    refine AffineIsometryEquiv.ext fun x ↦ ?_
    simp
  map_mul' g h := by
    refine AffineIsometryEquiv.ext fun x ↦ ?_
    simp

/-- Definitional unfolding of `EuclideanGeometry.isometryEquivMulEquivAffine`. -/
theorem isometryEquivMulEquivAffine_def :
    ⇑(isometryEquivMulEquivAffine V) = IsometryEquiv.toRealAffineIsometryEquiv :=
  rfl

variable {V}

/-- Evaluating `EuclideanGeometry.isometryEquivMulEquivAffine` applies the Mazur--Ulam upgrade
to an affine isometry equivalence. -/
@[simp]
theorem isometryEquivMulEquivAffine_apply (g : V ≃ᵢ V) :
    isometryEquivMulEquivAffine V g = g.toRealAffineIsometryEquiv :=
  rfl

/-- Evaluating the inverse of `EuclideanGeometry.isometryEquivMulEquivAffine` forgets the affine
structure to retain the underlying metric isometry equivalence. -/
@[simp]
theorem isometryEquivMulEquivAffine_symm_apply (f : V ≃ᵃⁱ[ℝ] V) :
    (isometryEquivMulEquivAffine V).symm f = f.toIsometryEquiv :=
  rfl

/-- On finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin k)`, the point-group projection
composed with the Mazur--Ulam isomorphism agrees with `EuclideanGeometry.eucRot`. -/
theorem pointGroupHom_comp_isometryEquivMulEquivAffine_euclidean (k : ℕ)
    (g : EuclideanSpace ℝ (Fin k) ≃ᵢ EuclideanSpace ℝ (Fin k)) :
    pointGroupHom (EuclideanSpace ℝ (Fin k))
      (isometryEquivMulEquivAffine (EuclideanSpace ℝ (Fin k)) g) = eucRot g := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  have h := apply_eq_pointGroupHom_add_zero
    (isometryEquivMulEquivAffine (EuclideanSpace ℝ (Fin k)) g) x
  simp only [isometryEquivMulEquivAffine_apply, IsometryEquiv.coeFn_toRealAffineIsometryEquiv] at h
  rw [eucRot_apply]
  exact eq_sub_of_add_eq h.symm

end MazurUlamBridge

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

/-- The full translation subgroup $\ker \pi \le \mathrm{E}(V)$ satisfies
`EuclideanGeometry.IsSubspaceTranslation`. -/
theorem isSubspaceTranslation_ker_pointGroupHom (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] : IsSubspaceTranslation (pointGroupHom V).ker := by
  intro c v _
  rw [mem_translationAddSubgroup_iff, MonoidHom.mem_ker]
  exact pointGroupHom_constVAdd (c • v)

/-- The point group of the full translation subgroup $\ker \pi \le \mathrm{E}(V)$ is trivial. -/
theorem pointGroup_ker_pointGroupHom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    pointGroup (pointGroupHom V).ker = ⊥ := by
  ext A
  rw [mem_pointGroup_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact MonoidHom.mem_ker.mp hg
  · rintro rfl
    exact ⟨1, (pointGroupHom V).ker.one_mem, (pointGroupHom V).map_one⟩

/-- Concrete witness on $\mathbb{R}$: the full translation subgroup has the subspace-translation
property and trivial point group. -/
theorem isSubspaceTranslation_ker_pointGroupHom_real :
    IsSubspaceTranslation (pointGroupHom ℝ).ker ∧ pointGroup (pointGroupHom ℝ).ker = ⊥ :=
  ⟨isSubspaceTranslation_ker_pointGroupHom ℝ, pointGroup_ker_pointGroupHom ℝ⟩

/-- Concrete negative witness on $\mathbb{R}$: the discrete integer translation subgroup generated
by $x \mapsto x + 1$ does not satisfy `EuclideanGeometry.IsSubspaceTranslation`. -/
theorem not_isSubspaceTranslation_zpowers_constVAdd_real :
    ¬ IsSubspaceTranslation
      (Subgroup.zpowers (AffineIsometryEquiv.constVAdd ℝ ℝ (1 : ℝ))) := by
  intro hT
  have h1 : (1 : ℝ) ∈ translationAddSubgroup
      (Subgroup.zpowers (AffineIsometryEquiv.constVAdd ℝ ℝ (1 : ℝ))) :=
    Subgroup.mem_zpowers _
  have hhalf := hT (1 / 2 : ℝ) 1 h1
  rw [smul_eq_mul, mul_one, mem_translationAddSubgroup_iff, Subgroup.mem_zpowers_iff] at hhalf
  rcases hhalf with ⟨n, hn⟩
  have hpow : (AffineIsometryEquiv.constVAdd ℝ ℝ (1 : ℝ)) ^ n =
      AffineIsometryEquiv.constVAdd ℝ ℝ (n : ℝ) := by
    change (constVAddHom ℝ (Multiplicative.ofAdd (1 : ℝ))) ^ n = _
    rw [← (constVAddHom ℝ).map_zpow, constVAddHom_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul,
      mul_one]
  rw [hpow] at hn
  have h0 : (n : ℝ) = 1 / 2 := by
    have := DFunLike.congr_fun hn (0 : ℝ)
    simpa using this
  have h2n : (2 * n : ℤ) = 1 := by
    have hreal : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  omega

end Witnesses

end EuclideanGeometry
