module

public import PaperLib.Analysis.QCalculus.OmegaProductBounds
public import PaperLib.GroupTheory.FiniteSimpleGroup.Aschbacher.Classes
public import PaperLib.Topology.Algebra.GaloisActionSymplectic.Similitude
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import PaperLib.LinearAlgebra.BilinearForm.WittExtension
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Nondegenerate Symplectic Subspaces, Witt Transitivity, and Cardinalities

This module develops the subspace geometry and enumeration theory for finite-dimensional
nondegenerate alternating bilinear spaces `(V, B)` over a field `K`:

1. **Nondegenerate symplectic `e`-subspaces**
   (`LinearMap.BilinForm.symplecticNondegenerateSubspaces`):
   bridge to `Aschbacher.IsNondegenerateSubspace`, orthogonal-complement decomposition and
   nondegeneracy, parity and dimension bounds, existence by slicing a symplectic basis, and
   transport equivalences.
2. **Witt transitivity and stabilizer structure**: action of `similitudeAutSubgroup B` and
   `B.isometryGroup` on `B.symplecticNondegenerateSubspaces e`, Witt transitivity for any subgroup
   `G` containing `B.isometryGroup`, characterization of the setwise stabilizer
   `B.symplecticSubspaceStabilizer U`, product decomposition
   `B.symplecticStabilizerMulEquiv` onto
   `(B.restrict U).isometryGroup × (B.restrict (B.orthogonal U)).isometryGroup`,
   and surjectivity of restriction onto `(B.restrict U).isometryGroup`.
3. **Order of $\mathrm{Sp}_{2m}(q)$ and subspace count**: inductive proof of
   `Nat.card B.isometryGroup` over finite fields via transitive action on hyperbolic pairs,
   real-valued formulation via `QCalculus.omegaProd`, the exact count of nondegenerate
   `e`-subspaces via `QCalculus.qBinomRatio`, and an explicit verification on
   $\mathrm{Sp}_4(2)$.

## Main declarations

* `LinearMap.BilinForm.symplecticNondegenerateSubspaces`,
  `LinearMap.BilinForm.restrict_nondegenerate_iff_isNondegenerateSubspace`,
  `LinearMap.BilinForm.symplecticNondegenerateSubspaces_nonempty_iff`.
* `LinearMap.BilinForm.exists_isometryGroup_map_eq`,
  `LinearMap.BilinForm.symplecticSubspaceStabilizer`,
  `LinearMap.BilinForm.symplecticStabilizerMulEquiv`,
  `LinearMap.BilinForm.symplectic_stabilizer_restrict_surjective`.
* `LinearMap.BilinForm.natCard_isometryGroup_symplectic`,
  `LinearMap.BilinForm.natCard_isometryGroup_symplectic_omegaProd`,
  `LinearMap.BilinForm.natCard_symplecticNondegenerateSubspaces`.
* `LinearMap.BilinForm.stdSymplecticFormZModTwo`,
  `LinearMap.BilinForm.natCard_stdSymplecticFormZModTwo_isometryGroup`,
  `LinearMap.BilinForm.natCard_stdSymplecticFormZModTwo_subspaces_two`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm
open Module TauCeti.BilinForm

/-! ### 1. Nondegenerate symplectic subspaces -/

section Subspaces

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The set of `e`-dimensional subspaces `U ≤ V` on which the restriction `B.restrict U` of a
bilinear form `B` is nondegenerate. -/
def symplecticNondegenerateSubspaces (B : BilinForm K V) (e : ℕ) : Set (Submodule K V) :=
  {U : Submodule K V | Module.finrank K U = e ∧ (B.restrict U).Nondegenerate}

/-- Explicit set-comprehension definition of `symplecticNondegenerateSubspaces`. -/
theorem symplecticNondegenerateSubspaces_def (B : BilinForm K V) (e : ℕ) :
    B.symplecticNondegenerateSubspaces e =
      {U : Submodule K V | Module.finrank K U = e ∧ (B.restrict U).Nondegenerate} := by rfl

/-- Membership characterization for `symplecticNondegenerateSubspaces`. -/
@[simp, grind =]
theorem mem_symplecticNondegenerateSubspaces_iff {B : BilinForm K V} {e : ℕ}
    {U : Submodule K V} :
    U ∈ B.symplecticNondegenerateSubspaces e ↔
      Module.finrank K U = e ∧ (B.restrict U).Nondegenerate := by rfl

/-- Dimension projection for `U ∈ B.symplecticNondegenerateSubspaces e`. -/
theorem finrank_of_mem_symplecticNondegenerateSubspaces {B : BilinForm K V} {e : ℕ}
    {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    Module.finrank K U = e :=
  (mem_symplecticNondegenerateSubspaces_iff.mp hU).1

/-- Nondegeneracy projection for `U ∈ B.symplecticNondegenerateSubspaces e`. -/
theorem restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces {B : BilinForm K V} {e : ℕ}
    {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    (B.restrict U).Nondegenerate :=
  (mem_symplecticNondegenerateSubspaces_iff.mp hU).2

/-- Bridge between `(B.restrict U).Nondegenerate` and `Aschbacher.IsNondegenerateSubspace` for a
reflexive bilinear form `B`. -/
theorem restrict_nondegenerate_iff_isNondegenerateSubspace_of_isRefl
    {B : BilinForm K V} (hB : B.IsRefl) (U : Submodule K V) :
    (B.restrict U).Nondegenerate ↔ Aschbacher.IsNondegenerateSubspace (fun u v ↦ B u v) U := by
  have hrefl : (B.restrict U).IsRefl := fun x y hxy ↦ hB x y hxy
  change LinearMap.Nondegenerate (B.restrict U) ↔ _
  rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl]
  constructor
  · intro h u hu huv
    exact congrArg Subtype.val <| h ⟨u, hu⟩ fun v ↦ huv v v.2
  · intro h ⟨u, hu⟩ huv
    exact Subtype.ext <| h u hu fun v hv ↦ huv ⟨v, hv⟩

/-- Bridge between `(B.restrict U).Nondegenerate` and `Aschbacher.IsNondegenerateSubspace` for an
alternating bilinear form `B`. -/
theorem restrict_nondegenerate_iff_isNondegenerateSubspace
    {B : BilinForm K V} (hB : B.IsAlt) (U : Submodule K V) :
    (B.restrict U).Nondegenerate ↔ Aschbacher.IsNondegenerateSubspace (fun u v ↦ B u v) U :=
  restrict_nondegenerate_iff_isNondegenerateSubspace_of_isRefl hB.isRefl U

private lemma map_mem_symplecticNondegenerateSubspaces_of_isometryEquiv
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {B₁ : BilinForm K V₁} {B₂ : BilinForm K V₂} (Φ : B₁.IsometryEquiv B₂)
    {e : ℕ} {U : Submodule K V₁} (hU : U ∈ B₁.symplecticNondegenerateSubspaces e) :
    U.map Φ.toLinearEquiv.toLinearMap ∈ B₂.symplecticNondegenerateSubspaces e := by
  have hfin : Module.finrank K (U.map Φ.toLinearEquiv.toLinearMap) = e := by
    rw [(Submodule.equivMapOfInjective Φ.toLinearEquiv.toLinearMap
      Φ.toLinearEquiv.injective U).symm.finrank_eq]
    exact finrank_of_mem_symplecticNondegenerateSubspaces hU
  have hnd := restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU
  refine ⟨hfin, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨u, hu, hux'⟩ := x.2
    have hux : ∀ w : U, B₁ u w = 0 := fun w ↦ by
      have h0 : B₂ (x : V₂) (Φ w) = 0 := hx ⟨Φ w, Submodule.mem_map_of_mem w.2⟩
      have h1 : B₂ (Φ u) (Φ w) = 0 := by
        rw [show (Φ u : V₂) = (x : V₂) from hux']
        exact h0
      rwa [Φ.map_app] at h1
    have hu0 : u = 0 := congrArg Subtype.val (hnd.1 ⟨u, hu⟩ hux)
    exact Subtype.ext (hux'.symm.trans (by simp [hu0]))
  · obtain ⟨u, hu, hux'⟩ := x.2
    have hux : ∀ w : U, B₁ w u = 0 := fun w ↦ by
      have h0 : B₂ (Φ w) (x : V₂) = 0 := hx ⟨Φ w, Submodule.mem_map_of_mem w.2⟩
      have h1 : B₂ (Φ w) (Φ u) = 0 := by
        rw [show (Φ u : V₂) = (x : V₂) from hux']
        exact h0
      rwa [Φ.map_app] at h1
    have hu0 : u = 0 := congrArg Subtype.val (hnd.2 ⟨u, hu⟩ hux)
    exact Subtype.ext (hux'.symm.trans (by simp [hu0]))

/-- Transport of nondegenerate subspaces along a bilinear-form isometry equivalence
`Φ : B₁.IsometryEquiv B₂`. -/
noncomputable def symplecticNondegenerateSubspacesEquiv
    {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {B₁ : BilinForm K V} {B₂ : BilinForm K V₂} (Φ : B₁.IsometryEquiv B₂) (e : ℕ) :
    B₁.symplecticNondegenerateSubspaces e ≃ B₂.symplecticNondegenerateSubspaces e where
  toFun U := ⟨U.1.map Φ.toLinearEquiv.toLinearMap,
    map_mem_symplecticNondegenerateSubspaces_of_isometryEquiv Φ U.2⟩
  invFun W := ⟨W.1.map Φ.symm.toLinearEquiv.toLinearMap,
    map_mem_symplecticNondegenerateSubspaces_of_isometryEquiv Φ.symm W.2⟩
  left_inv U := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : Φ.symm (Φ u) = x := h
      rw [Φ.symm_apply_apply] at h'
      rwa [← h']
    · intro hx
      refine ⟨Φ x, Submodule.mem_map_of_mem hx, ?_⟩
      exact Φ.symm_apply_apply x
  right_inv W := by
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      have h' : Φ (Φ.symm w) = y := h
      rw [Φ.apply_symm_apply] at h'
      rwa [← h']
    · intro hy
      refine ⟨Φ.symm y, Submodule.mem_map_of_mem hy, ?_⟩
      exact Φ.apply_symm_apply y

section FiniteDim

variable [FiniteDimensional K V]

/-- For a reflexive bilinear form `B`, every `U ∈ B.symplecticNondegenerateSubspaces e` is
complementary to its `B`-orthogonal complement `B.orthogonal U`. -/
theorem isCompl_orthogonal_of_mem_symplecticNondegenerateSubspaces {B : BilinForm K V}
    (hB : B.IsRefl) {e : ℕ} {U : Submodule K V}
    (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    IsCompl U (B.orthogonal U) :=
  B.isCompl_orthogonal_of_restrict_nondegenerate hB
    (restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU)

/-- For a nondegenerate bilinear form `B`, the orthogonal complement of
`U ∈ B.symplecticNondegenerateSubspaces e` has dimension `Module.finrank K V - e`. -/
theorem finrank_orthogonal_of_mem_symplecticNondegenerateSubspaces {B : BilinForm K V}
    (hnd : B.Nondegenerate) {e : ℕ} {U : Submodule K V}
    (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    Module.finrank K (B.orthogonal U) = Module.finrank K V - e := by
  rw [B.finrank_orthogonal hnd U, finrank_of_mem_symplecticNondegenerateSubspaces hU]

/-- For a nondegenerate reflexive bilinear form `B`, the restriction of `B` to the orthogonal
complement of `U ∈ B.symplecticNondegenerateSubspaces e` is again nondegenerate. -/
theorem restrict_nondegenerate_orthogonal_of_mem_symplecticNondegenerateSubspaces
    {B : BilinForm K V} (hB : B.IsRefl) (hnd : B.Nondegenerate) {e : ℕ} {U : Submodule K V}
    (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    (B.restrict (B.orthogonal U)).Nondegenerate :=
  B.nondegenerate_restrict_orthogonal_of_isCompl hB hnd
    (isCompl_orthogonal_of_mem_symplecticNondegenerateSubspaces hB hU)

/-- For a nondegenerate reflexive bilinear form `B`, taking the orthogonal complement carries
`B.symplecticNondegenerateSubspaces e` into
`B.symplecticNondegenerateSubspaces (Module.finrank K V - e)`. -/
theorem orthogonal_mem_symplecticNondegenerateSubspaces {B : BilinForm K V}
    (hB : B.IsRefl) (hnd : B.Nondegenerate) {e : ℕ} {U : Submodule K V}
    (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    B.orthogonal U ∈ B.symplecticNondegenerateSubspaces (Module.finrank K V - e) :=
  ⟨finrank_orthogonal_of_mem_symplecticNondegenerateSubspaces hnd hU,
    restrict_nondegenerate_orthogonal_of_mem_symplecticNondegenerateSubspaces hB hnd hU⟩

/-- For an alternating bilinear form `B`, any `U ∈ B.symplecticNondegenerateSubspaces e` has even
dimension `Even e`. -/
theorem even_of_mem_symplecticNondegenerateSubspaces {B : BilinForm K V}
    (hB : B.IsAlt) {e : ℕ} {U : Submodule K V}
    (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    Even e := by
  have hAltU : (B.restrict U).IsAlt := fun x ↦ hB x
  rw [← finrank_of_mem_symplecticNondegenerateSubspaces hU]
  exact hAltU.even_finrank (restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU)

/-- Every `U ∈ B.symplecticNondegenerateSubspaces e` satisfies `e ≤ Module.finrank K V`. -/
theorem le_finrank_of_mem_symplecticNondegenerateSubspaces {B : BilinForm K V}
    {e : ℕ} {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    e ≤ Module.finrank K V :=
  (finrank_of_mem_symplecticNondegenerateSubspaces hU) ▸ Submodule.finrank_le U

/-- In a finite-dimensional nondegenerate alternating space `(V, B)`, a nondegenerate `e`-subspace
exists whenever `Even e` and `e ≤ Module.finrank K V` (constructed by slicing a symplectic
basis). -/
theorem exists_mem_symplecticNondegenerateSubspaces {B : BilinForm K V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {e : ℕ} (he : Even e)
    (hle : e ≤ Module.finrank K V) :
    ∃ U : Submodule K V, U ∈ B.symplecticNondegenerateSubspaces e := by
  obtain ⟨k, hk⟩ := he
  have hek : e = 2 * k := by omega
  obtain ⟨m, b, hb⟩ := hB.exists_basis_toMatrix_eq_J hnd
  have hdim : Module.finrank K V = 2 * m := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin]
    omega
  have hkm : k ≤ m := by omega
  let ι : Fin k ⊕ Fin k → Fin m ⊕ Fin m := Sum.map (Fin.castLE hkm) (Fin.castLE hkm)
  have hι : Function.Injective ι :=
    (Fin.castLE_injective hkm).sumMap (Fin.castLE_injective hkm)
  let U : Submodule K V := Submodule.span K (Set.range (b ∘ ι))
  have hli : LinearIndependent K (b ∘ ι) := b.linearIndependent.comp ι hι
  let c : Basis (Fin k ⊕ Fin k) K U := Basis.span hli
  have hc_apply (x : Fin k ⊕ Fin k) : (c x : V) = b (ι x) :=
    congrArg Subtype.val (Basis.span_apply hli x)
  have hU_dim : Module.finrank K U = e := by
    rw [Module.finrank_eq_card_basis c, Fintype.card_sum, Fintype.card_fin, hek]
    omega
  have htoMat : BilinForm.toMatrix c (B.restrict U) = Matrix.J (Fin k) K := by
    ext x y
    rw [BilinForm.toMatrix_apply, restrict_apply, LinearMap.domRestrict_apply, hc_apply, hc_apply]
    have hxy := congrFun₂ hb (ι x) (ι y)
    rw [BilinForm.toMatrix_apply] at hxy
    rw [hxy]
    rcases x with x | x <;> rcases y with y | y <;>
      simp [ι, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, Fin.ext_iff]
  have hU_nd : (B.restrict U).Nondegenerate := by
    refine BilinForm.nondegenerate_of_det_ne_zero (B.restrict U) c ?_
    rw [htoMat]
    exact (Matrix.isUnit_det_J (Fin k) K).ne_zero
  exact ⟨U, hU_dim, hU_nd⟩

/-- Equivalence characterizing when `B.symplecticNondegenerateSubspaces e` is nonempty:
precisely when `Even e` and `e ≤ Module.finrank K V`. -/
theorem symplecticNondegenerateSubspaces_nonempty_iff {B : BilinForm K V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {e : ℕ} :
    (B.symplecticNondegenerateSubspaces e).Nonempty ↔ Even e ∧ e ≤ Module.finrank K V :=
  ⟨fun ⟨_, hU⟩ ↦ ⟨even_of_mem_symplecticNondegenerateSubspaces hB hU,
      le_finrank_of_mem_symplecticNondegenerateSubspaces hU⟩,
    fun ⟨he, hle⟩ ↦ exists_mem_symplecticNondegenerateSubspaces hB hnd he hle⟩

/-- Orthogonal complement induces an involution equivalence between
`B.symplecticNondegenerateSubspaces e` and
`B.symplecticNondegenerateSubspaces (Module.finrank K V - e)`. -/
noncomputable def symplecticNondegenerateSubspacesOrthogonalEquiv {B : BilinForm K V}
    (hB : B.IsRefl) (hnd : B.Nondegenerate) {e : ℕ} (hle : e ≤ Module.finrank K V) :
    B.symplecticNondegenerateSubspaces e ≃
      B.symplecticNondegenerateSubspaces (Module.finrank K V - e) where
  toFun U := ⟨B.orthogonal U.1, orthogonal_mem_symplecticNondegenerateSubspaces hB hnd U.2⟩
  invFun W := ⟨B.orthogonal W.1, by
    have hmem := orthogonal_mem_symplecticNondegenerateSubspaces hB hnd W.2
    rwa [Nat.sub_sub_self hle] at hmem⟩
  left_inv U := Subtype.ext (B.orthogonal_orthogonal hnd hB U.1)
  right_inv W := Subtype.ext (B.orthogonal_orthogonal hnd hB W.1)

end FiniteDim

end Subspaces

/-! ### 2. Witt transitivity and stabilizer structure -/

section WittAndStabilizer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma isometryGroup_le_similitudeAutSubgroup (B : BilinForm K V) :
    B.isometryGroup ≤ similitudeAutSubgroup B := by
  intro g hg
  rw [mem_similitudeAutSubgroup_iff]
  exact ⟨1, (isSimilitudeWith_one_iff).mpr (mem_isometryGroup.mp hg)⟩

/-- A linear equivalence scaling a bilinear form by a nonzero scalar preserves nondegenerate
`e`-subspaces. -/
theorem map_mem_symplecticNondegenerateSubspaces_of_similitude
    {V₂ : Type*} [AddCommGroup V₂] [Module K V₂]
    {B₁ : BilinForm K V} {B₂ : BilinForm K V₂} (Φ : V ≃ₗ[K] V₂) {c : K} (hc : c ≠ 0)
    (hΦ : ∀ x y, B₂ (Φ x) (Φ y) = c * B₁ x y) {e : ℕ} {U : Submodule K V}
    (hU : U ∈ B₁.symplecticNondegenerateSubspaces e) :
    U.map Φ.toLinearMap ∈ B₂.symplecticNondegenerateSubspaces e := by
  have hfin : Module.finrank K (U.map Φ.toLinearMap) = e := by
    rw [(Submodule.equivMapOfInjective Φ.toLinearMap Φ.injective U).symm.finrank_eq]
    exact finrank_of_mem_symplecticNondegenerateSubspaces hU
  have hnd := restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU
  refine ⟨hfin, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨u, hu, hux'⟩ := x.2
    have hux : ∀ w : U, B₁ u w = 0 := fun w ↦ by
      have h0 : B₂ (x : V₂) (Φ w) = 0 := hx ⟨Φ w, Submodule.mem_map_of_mem w.2⟩
      have h1 : B₂ (Φ u) (Φ w) = 0 := by
        rw [show (Φ u : V₂) = (x : V₂) from hux']
        exact h0
      rw [hΦ u w, mul_eq_zero] at h1
      exact h1.resolve_left hc
    have hu0 : u = 0 := congrArg Subtype.val (hnd.1 ⟨u, hu⟩ hux)
    exact Subtype.ext (hux'.symm.trans (by simp [hu0]))
  · obtain ⟨u, hu, hux'⟩ := x.2
    have hux : ∀ w : U, B₁ w u = 0 := fun w ↦ by
      have h0 : B₂ (Φ w) (x : V₂) = 0 := hx ⟨Φ w, Submodule.mem_map_of_mem w.2⟩
      have h1 : B₂ (Φ w) (Φ u) = 0 := by
        rw [show (Φ u : V₂) = (x : V₂) from hux']
        exact h0
      rw [hΦ w u, mul_eq_zero] at h1
      exact h1.resolve_left hc
    have hu0 : u = 0 := congrArg Subtype.val (hnd.2 ⟨u, hu⟩ hux)
    exact Subtype.ext (hux'.symm.trans (by simp [hu0]))

/-- Any invertible similitude with nonzero multiplier maps `B.symplecticNondegenerateSubspaces e`
to itself. -/
theorem map_mem_symplecticNondegenerateSubspaces_of_isSimilitudeWith {B : BilinForm K V}
    {c : K} (hc : c ≠ 0) {g : V ≃ₗ[K] V} (hg : IsSimilitudeWith B c g.toLinearMap) {e : ℕ}
    {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    U.map (g : V →ₗ[K] V) ∈ B.symplecticNondegenerateSubspaces e :=
  map_mem_symplecticNondegenerateSubspaces_of_similitude g hc hg.apply hU

/-- Every element of `similitudeAutSubgroup B` preserves `B.symplecticNondegenerateSubspaces e`. -/
theorem map_mem_symplecticNondegenerateSubspaces_of_mem_similitudeAutSubgroup
    {B : BilinForm K V} {g : V ≃ₗ[K] V} (hg : g ∈ similitudeAutSubgroup B) {e : ℕ}
    {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    U.map (g : V →ₗ[K] V) ∈ B.symplecticNondegenerateSubspaces e := by
  obtain ⟨u, hu⟩ := (mem_similitudeAutSubgroup_iff).mp hg
  exact map_mem_symplecticNondegenerateSubspaces_of_isSimilitudeWith u.ne_zero hu hU

/-- Every isometry in `B.isometryGroup` preserves `B.symplecticNondegenerateSubspaces e`. -/
theorem map_mem_symplecticNondegenerateSubspaces_of_mem_isometryGroup
    {B : BilinForm K V} {g : V ≃ₗ[K] V} (hg : g ∈ B.isometryGroup) {e : ℕ}
    {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    U.map (g : V →ₗ[K] V) ∈ B.symplecticNondegenerateSubspaces e :=
  map_mem_symplecticNondegenerateSubspaces_of_mem_similitudeAutSubgroup
    (isometryGroup_le_similitudeAutSubgroup B hg) hU

/-- Any subgroup `G ≤ similitudeAutSubgroup B` preserves `B.symplecticNondegenerateSubspaces e`. -/
theorem map_mem_symplecticNondegenerateSubspaces_of_mem_subgroup
    {B : BilinForm K V} {G : Subgroup (V ≃ₗ[K] V)} (hG : G ≤ similitudeAutSubgroup B)
    {g : V ≃ₗ[K] V} (hg : g ∈ G) {e : ℕ} {U : Submodule K V}
    (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    U.map (g : V →ₗ[K] V) ∈ B.symplecticNondegenerateSubspaces e :=
  map_mem_symplecticNondegenerateSubspaces_of_mem_similitudeAutSubgroup (hG hg) hU

/-- Scoped group action of `similitudeAutSubgroup B` on `B.symplecticNondegenerateSubspaces e`
by subspace pushforward. -/
scoped instance instMulActionSimilitudeAutSubgroupSymplecticNondegenerateSubspaces
    {B : BilinForm K V} {e : ℕ} :
    MulAction (similitudeAutSubgroup B) (B.symplecticNondegenerateSubspaces e) where
  smul g U := ⟨U.1.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V),
    map_mem_symplecticNondegenerateSubspaces_of_mem_similitudeAutSubgroup g.2 U.2⟩
  one_smul U := Subtype.ext (by
    have hid : (((1 : similitudeAutSubgroup B) : V ≃ₗ[K] V) : V →ₗ[K] V) = LinearMap.id := by
      ext x; rfl
    change U.1.map (((1 : similitudeAutSubgroup B) : V ≃ₗ[K] V) : V →ₗ[K] V) = U.1
    rw [hid, Submodule.map_id])
  mul_smul g₁ g₂ U := Subtype.ext (by
    have hcomp : (((g₁ * g₂ : similitudeAutSubgroup B) : V ≃ₗ[K] V) : V →ₗ[K] V) =
        ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V).comp ((g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) := by
      ext x; rfl
    change U.1.map (((g₁ * g₂ : similitudeAutSubgroup B) : V ≃ₗ[K] V) : V →ₗ[K] V) =
      (U.1.map ((g₂ : V ≃ₗ[K] V) : V →ₗ[K] V)).map ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V)
    rw [hcomp, Submodule.map_comp])

/-- Scoped group action of `B.isometryGroup` on `B.symplecticNondegenerateSubspaces e` by subspace
pushforward. -/
scoped instance instMulActionIsometryGroupSymplecticNondegenerateSubspaces
    {B : BilinForm K V} {e : ℕ} :
    MulAction B.isometryGroup (B.symplecticNondegenerateSubspaces e) where
  smul g U := ⟨U.1.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V),
    map_mem_symplecticNondegenerateSubspaces_of_mem_isometryGroup g.2 U.2⟩
  one_smul U := Subtype.ext (by
    have hid : (((1 : B.isometryGroup) : V ≃ₗ[K] V) : V →ₗ[K] V) = LinearMap.id := by
      ext x; rfl
    change U.1.map (((1 : B.isometryGroup) : V ≃ₗ[K] V) : V →ₗ[K] V) = U.1
    rw [hid, Submodule.map_id])
  mul_smul g₁ g₂ U := Subtype.ext (by
    have hcomp : (((g₁ * g₂ : B.isometryGroup) : V ≃ₗ[K] V) : V →ₗ[K] V) =
        ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V).comp ((g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) := by
      ext x; rfl
    change U.1.map (((g₁ * g₂ : B.isometryGroup) : V ≃ₗ[K] V) : V →ₗ[K] V) =
      (U.1.map ((g₂ : V ≃ₗ[K] V) : V →ₗ[K] V)).map ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V)
    rw [hcomp, Submodule.map_comp])

open scoped LinearMap.BilinForm

/-- Coercion of `g • U` for `g : similitudeAutSubgroup B` acting on
`B.symplecticNondegenerateSubspaces e`. -/
@[simp]
theorem smul_coe_similitudeAutSubgroup {B : BilinForm K V} {e : ℕ}
    (g : similitudeAutSubgroup B) (U : B.symplecticNondegenerateSubspaces e) :
    ((g • U : B.symplecticNondegenerateSubspaces e) : Submodule K V) =
      U.1.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V) := by rfl

/-- Coercion of `g • U` for `g : B.isometryGroup` acting on
`B.symplecticNondegenerateSubspaces e`. -/
@[simp]
theorem smul_coe_isometryGroup {B : BilinForm K V} {e : ℕ}
    (g : B.isometryGroup) (U : B.symplecticNondegenerateSubspaces e) :
    ((g • U : B.symplecticNondegenerateSubspaces e) : Submodule K V) =
      U.1.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V) := by rfl

/-- Witt transitivity on nondegenerate `e`-subspaces: in a finite-dimensional nondegenerate
alternating space `(V, B)`, any two `U₁, U₂ ∈ B.symplecticNondegenerateSubspaces e` are conjugate
under `B.isometryGroup`. -/
theorem exists_isometryGroup_map_eq [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {e : ℕ} {U₁ U₂ : Submodule K V}
    (hU₁ : U₁ ∈ B.symplecticNondegenerateSubspaces e)
    (hU₂ : U₂ ∈ B.symplecticNondegenerateSubspaces e) :
    ∃ g ∈ B.isometryGroup, U₁.map (g : V →ₗ[K] V) = U₂ := by
  have hAlt₁ : (B.restrict U₁).IsAlt := fun x ↦ hB x
  have hAlt₂ : (B.restrict U₂).IsAlt := fun x ↦ hB x
  obtain ⟨k₁, b₁, hb₁⟩ := hAlt₁.exists_basis_toMatrix_eq_J
    (restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU₁)
  obtain ⟨k₂, b₂, hb₂⟩ := hAlt₂.exists_basis_toMatrix_eq_J
    (restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU₂)
  have hk₁ : 2 * k₁ = e := by
    have hd := finrank_of_mem_symplecticNondegenerateSubspaces hU₁
    rw [Module.finrank_eq_card_basis b₁, Fintype.card_sum, Fintype.card_fin] at hd
    omega
  have hk₂ : 2 * k₂ = e := by
    have hd := finrank_of_mem_symplecticNondegenerateSubspaces hU₂
    rw [Module.finrank_eq_card_basis b₂, Fintype.card_sum, Fintype.card_fin] at hd
    omega
  have hk : k₁ = k₂ := by omega
  subst hk
  let φ : (B.restrict U₁).IsometryEquiv (B.restrict U₂) :=
    b₁.isometryEquivOfToMatrixEq b₂ (hb₁.trans hb₂.symm)
  obtain ⟨Φ, hΦ⟩ := hB.exists_isometryGroup_extend_restrict hnd φ
  refine ⟨Φ.1, Φ.2, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨u, hu, rfl⟩
    change ((Φ : V ≃ₗ[K] V) u) ∈ U₂
    rw [hΦ ⟨u, hu⟩]
    exact (φ ⟨u, hu⟩).2
  · rw [(Submodule.equivMapOfInjective (Φ : V ≃ₗ[K] V).toLinearMap
      (Φ : V ≃ₗ[K] V).injective U₁).symm.finrank_eq]
    rw [finrank_of_mem_symplecticNondegenerateSubspaces hU₁,
      finrank_of_mem_symplecticNondegenerateSubspaces hU₂]

/-- Witt transitivity as `MulAction.IsPretransitive` for `B.isometryGroup` acting on
`B.symplecticNondegenerateSubspaces e`. -/
theorem isPretransitive_isometryGroup_symplecticNondegenerateSubspaces
    [FiniteDimensional K V] {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) (e : ℕ) :
    MulAction.IsPretransitive B.isometryGroup (B.symplecticNondegenerateSubspaces e) where
  exists_smul_eq U₁ U₂ := by
    obtain ⟨g, hg, hmap⟩ := exists_isometryGroup_map_eq hB hnd U₁.2 U₂.2
    exact ⟨⟨g, hg⟩, Subtype.ext hmap⟩

/-- Any subgroup `G ≤ GL(V)` containing `B.isometryGroup` acts transitively on
`B.symplecticNondegenerateSubspaces e`. -/
theorem exists_mem_subgroup_map_eq [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {G : Subgroup (V ≃ₗ[K] V)}
    (hG : B.isometryGroup ≤ G) {e : ℕ} {U₁ U₂ : Submodule K V}
    (hU₁ : U₁ ∈ B.symplecticNondegenerateSubspaces e)
    (hU₂ : U₂ ∈ B.symplecticNondegenerateSubspaces e) :
    ∃ g ∈ G, U₁.map (g : V →ₗ[K] V) = U₂ := by
  obtain ⟨g, hg, hmap⟩ := exists_isometryGroup_map_eq hB hnd hU₁ hU₂
  exact ⟨g, hG hg, hmap⟩

/-- The setwise stabilizer in `GL(V)` (`V ≃ₗ[K] V`) of a subspace `U ≤ V`. -/
def linearSubspaceStabilizer (U : Submodule K V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {g | U.map (g : V →ₗ[K] V) = U}
  one_mem' := Submodule.map_id U
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change U.map ((g₁ * g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) = U
    have hcomp : ((g₁ * g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) =
        (g₁ : V →ₗ[K] V).comp (g₂ : V →ₗ[K] V) := rfl
    rw [hcomp, Submodule.map_comp, h₂, h₁]
  inv_mem' {g} hg := by
    change U.map ((g⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V) = U
    have hsymm : ((g⁻¹ : V ≃ₗ[K] V) : V →ₗ[K] V) = g.symm.toLinearMap := rfl
    rw [hsymm]
    conv_lhs => rw [← hg]
    rw [← Submodule.map_comp]
    have hid : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hid, Submodule.map_id]

/-- Membership characterization for `linearSubspaceStabilizer`. -/
@[simp, grind =]
theorem mem_linearSubspaceStabilizer_iff {U : Submodule K V} {g : V ≃ₗ[K] V} :
    g ∈ linearSubspaceStabilizer U ↔ U.map (g : V →ₗ[K] V) = U := by rfl

/-- The setwise stabilizer in `B.isometryGroup` of a subspace `U ≤ V`. -/
def symplecticSubspaceStabilizer (B : BilinForm K V) (U : Submodule K V) :
    Subgroup B.isometryGroup :=
  (linearSubspaceStabilizer U).subgroupOf B.isometryGroup

/-- Membership characterization for `symplecticSubspaceStabilizer`. -/
@[simp, grind =]
theorem mem_symplecticSubspaceStabilizer_iff {B : BilinForm K V} {U : Submodule K V}
    {g : B.isometryGroup} :
    g ∈ B.symplecticSubspaceStabilizer U ↔
      U.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = U := by rfl

/-- Under `IsCompl U (B.orthogonal U)`, an isometry `g ∈ B.isometryGroup` stabilizes `U` setwise
if and only if it maps both `U` into `U` and `B.orthogonal U` into `B.orthogonal U`. -/
theorem mem_symplecticSubspaceStabilizer_iff_forall_mem_of_isCompl {B : BilinForm K V}
    {U : Submodule K V} (hcompl : IsCompl U (B.orthogonal U)) {g : B.isometryGroup} :
    g ∈ B.symplecticSubspaceStabilizer U ↔
      (∀ x ∈ U, (g : V ≃ₗ[K] V) x ∈ U) ∧
        (∀ y ∈ B.orthogonal U, (g : V ≃ₗ[K] V) y ∈ B.orthogonal U) := by
  constructor
  · intro hg
    have hmap : U.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V) = U := hg
    refine ⟨fun x hx ↦ hmap ▸ Submodule.mem_map_of_mem hx, fun y hy ↦ ?_⟩
    have hiso : IsIsometry B ((g : V ≃ₗ[K] V) : V →ₗ[K] V) := mem_isometryGroup.mp g.2
    have hsurj : Function.Surjective ((g : V ≃ₗ[K] V) : V →ₗ[K] V) := (g : V ≃ₗ[K] V).surjective
    have horth := hiso.map_orthogonal hsurj U
    rw [hmap] at horth
    exact horth ▸ Submodule.mem_map_of_mem hy
  · rintro ⟨hU, hW⟩
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hU x hx
    · intro u hu
      let e := Submodule.prodEquivOfIsCompl U (B.orthogonal U) hcompl
      let p := e.symm ((g : V ≃ₗ[K] V).symm u)
      have hp : (p.1 : V) + (p.2 : V) = (g : V ≃ₗ[K] V).symm u := e.apply_symm_apply _
      have hgu : (g : V ≃ₗ[K] V) (p.1 : V) + (g : V ≃ₗ[K] V) (p.2 : V) = u := by
        rw [← LinearEquiv.map_add, hp, LinearEquiv.apply_symm_apply]
      have hgp2_U : (g : V ≃ₗ[K] V) (p.2 : V) ∈ U := by
        have hsub : u - (g : V ≃ₗ[K] V) (p.1 : V) ∈ U := U.sub_mem hu (hU p.1.1 p.1.2)
        have heq : (g : V ≃ₗ[K] V) (p.2 : V) = u - (g : V ≃ₗ[K] V) (p.1 : V) :=
          eq_sub_of_add_eq' hgu
        rwa [heq]
      have hgp2_W : (g : V ≃ₗ[K] V) (p.2 : V) ∈ B.orthogonal U := hW p.2.1 p.2.2
      have hgp2_0 : (g : V ≃ₗ[K] V) (p.2 : V) = 0 :=
        hcompl.disjoint.le_bot ⟨hgp2_U, hgp2_W⟩
      have hu_eq : (g : V ≃ₗ[K] V) (p.1 : V) = u := by
        simpa [hgp2_0] using hgu
      exact ⟨p.1.1, p.1.2, hu_eq⟩

/-- In a finite-dimensional reflexive bilinear space, an isometry `g ∈ B.isometryGroup` stabilizes
`U` if and only if `g` maps `U` into `U`. -/
theorem mem_symplecticSubspaceStabilizer_iff_forall_mem [FiniteDimensional K V]
    {B : BilinForm K V} {U : Submodule K V} {g : B.isometryGroup} :
    g ∈ B.symplecticSubspaceStabilizer U ↔ ∀ x ∈ U, (g : V ≃ₗ[K] V) x ∈ U := by
  constructor
  · intro hg x hx
    exact (mem_symplecticSubspaceStabilizer_iff.mp hg) ▸ Submodule.mem_map_of_mem hx
  · intro hg
    rw [mem_symplecticSubspaceStabilizer_iff]
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, hx, rfl⟩
      exact hg x hx
    · exact (Submodule.equivMapOfInjective ((g : V ≃ₗ[K] V) : V →ₗ[K] V)
        (g : V ≃ₗ[K] V).injective U).symm.finrank_eq

private def restrictLinearEquivOfMapEq {U : Submodule K V} (g : V ≃ₗ[K] V)
    (hmap : U.map (g : V →ₗ[K] V) = U) : U ≃ₗ[K] U where
  toFun x := ⟨g x.1, by
    have hmem : (g : V →ₗ[K] V) x.1 ∈ U.map (g : V →ₗ[K] V) := Submodule.mem_map_of_mem x.2
    rwa [hmap] at hmem⟩
  invFun x := ⟨g.symm x.1, by
    have hx : x.1 ∈ U.map (g : V →ₗ[K] V) := hmap.symm ▸ x.2
    obtain ⟨u, hu, hu'⟩ := hx
    have hu'' : g.symm x.1 = u := (g.symm_apply_eq).mpr hu'.symm
    rwa [hu'']⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.1)
  right_inv x := Subtype.ext (g.apply_symm_apply x.1)
  map_add' x y := Subtype.ext (g.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (g.map_smul c x.1)

private lemma coe_restrictLinearEquivOfMapEq {U : Submodule K V} (g : V ≃ₗ[K] V)
    (hmap : U.map (g : V →ₗ[K] V) = U) (x : U) :
    (restrictLinearEquivOfMapEq g hmap x : V) = g x.1 := rfl

private lemma restrictLinearEquivOfMapEq_mem_isometryGroup {B : BilinForm K V}
    {U : Submodule K V} {g : V ≃ₗ[K] V} (hg : g ∈ B.isometryGroup)
    (hmap : U.map (g : V →ₗ[K] V) = U) :
    restrictLinearEquivOfMapEq g hmap ∈ (B.restrict U).isometryGroup := by
  rw [mem_isometryGroup_iff]
  intro x y
  exact mem_isometryGroup_iff.mp hg x.1 y.1

/-- Restriction homomorphism from the setwise stabilizer `B.symplecticSubspaceStabilizer U` onto
`(B.restrict U).isometryGroup`. -/
def symplecticStabilizerRestrictHom (B : BilinForm K V) (U : Submodule K V) :
    B.symplecticSubspaceStabilizer U →* (B.restrict U).isometryGroup where
  toFun g := ⟨restrictLinearEquivOfMapEq (g.1 : V ≃ₗ[K] V) g.2,
    restrictLinearEquivOfMapEq_mem_isometryGroup g.1.2 g.2⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)

/-- Evaluating `symplecticStabilizerRestrictHom` recovers the ambient action of `g` on `U`. -/
@[simp]
theorem coe_symplecticStabilizerRestrictHom_apply {B : BilinForm K V} {U : Submodule K V}
    (g : B.symplecticSubspaceStabilizer U) (x : U) :
    ((B.symplecticStabilizerRestrictHom U g : U ≃ₗ[K] U) x : V) =
      ((g : B.isometryGroup) : V ≃ₗ[K] V) x.1 := by rfl

/-- Product decomposition `stab U ≃* Sp(U) × Sp(U^⊥)` assuming `IsCompl U (B.orthogonal U)` and
`B.IsRefl`. -/
noncomputable def symplecticStabilizerMulEquivOfIsCompl {B : BilinForm K V} (hB : B.IsRefl)
    {U : Submodule K V} (hcompl : IsCompl U (B.orthogonal U)) :
    B.symplecticSubspaceStabilizer U ≃*
      (B.restrict U).isometryGroup × (B.restrict (B.orthogonal U)).isometryGroup where
  toFun g :=
    let horth : (B.orthogonal U).map ((g.1 : V ≃ₗ[K] V) : V →ₗ[K] V) = B.orthogonal U := by
      have hiso := mem_isometryGroup.mp g.1.2
      rw [hiso.map_orthogonal (g.1 : V ≃ₗ[K] V).surjective U,
        mem_symplecticSubspaceStabilizer_iff.mp g.2]
    (B.symplecticStabilizerRestrictHom U g,
      ⟨restrictLinearEquivOfMapEq (g.1 : V ≃ₗ[K] V) horth,
        restrictLinearEquivOfMapEq_mem_isometryGroup g.1.2 horth⟩)
  invFun gh :=
    let e := Submodule.prodEquivOfIsCompl U (B.orthogonal U) hcompl
    let gProd := (gh.1 : U ≃ₗ[K] U).prodCongr
      (gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U)
    let φ : V ≃ₗ[K] V := (e.symm.trans gProd).trans e
    have hφ_apply (u : U) (w : B.orthogonal U) :
        φ ((u : V) + (w : V)) =
          ((gh.1 : U ≃ₗ[K] U) u : V) +
            ((gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) w : V) := by
      have he : ((u : V) + (w : V)) = e (u, w) := rfl
      rw [he]
      simp [φ, gProd, e]
    have hφ_iso : φ ∈ B.isometryGroup := by
      rw [mem_isometryGroup_iff]
      intro x y
      obtain ⟨p, hp⟩ : ∃ p : U × B.orthogonal U, (p.1 : V) + (p.2 : V) = x :=
        ⟨e.symm x, e.apply_symm_apply x⟩
      obtain ⟨q, hq⟩ : ∃ q : U × B.orthogonal U, (q.1 : V) + (q.2 : V) = y :=
        ⟨e.symm y, e.apply_symm_apply y⟩
      rw [← hp, ← hq, hφ_apply p.1 p.2, hφ_apply q.1 q.2]
      have hp1q2 : B p.1.1 q.2.1 = 0 := mem_orthogonal_iff.mp q.2.2 _ p.1.2
      have hp2q1 : B p.2.1 q.1.1 = 0 := hB _ _ (mem_orthogonal_iff.mp p.2.2 _ q.1.2)
      have hgp1gq2 : B ((gh.1 : U ≃ₗ[K] U) p.1 : V)
          ((gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) q.2 : V) = 0 :=
        mem_orthogonal_iff.mp ((gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) q.2).2 _
          ((gh.1 : U ≃ₗ[K] U) p.1).2
      have hgp2gq1 : B ((gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) p.2 : V)
          ((gh.1 : U ≃ₗ[K] U) q.1 : V) = 0 :=
        hB _ _ (mem_orthogonal_iff.mp ((gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) p.2).2 _
          ((gh.1 : U ≃ₗ[K] U) q.1).2)
      have h1 := mem_isometryGroup_iff.mp gh.1.2 p.1 q.1
      have h2 := mem_isometryGroup_iff.mp gh.2.2 p.2 q.2
      simp only [restrict_apply, LinearMap.domRestrict_apply] at h1 h2
      simp only [map_add, LinearMap.add_apply, hp1q2, hp2q1, hgp1gq2, hgp2gq1, add_zero, zero_add]
      rw [h1, h2]
    have hφ_stab : U.map (φ : V →ₗ[K] V) = U := by
      apply le_antisymm
      · rintro _ ⟨u, hu, rfl⟩
        have h := hφ_apply ⟨u, hu⟩ 0
        simp only [ZeroMemClass.coe_zero, add_zero, map_zero] at h
        change φ u ∈ U
        rw [h]
        exact ((gh.1 : U ≃ₗ[K] U) ⟨u, hu⟩).2
      · intro u hu
        let u' := (gh.1 : U ≃ₗ[K] U).symm ⟨u, hu⟩
        refine ⟨u'.1, u'.2, ?_⟩
        have h := hφ_apply u' 0
        simp only [ZeroMemClass.coe_zero, add_zero, map_zero] at h
        change φ u'.1 = u
        rw [h]
        exact congrArg Subtype.val ((gh.1 : U ≃ₗ[K] U).apply_symm_apply ⟨u, hu⟩)
    ⟨⟨φ, hφ_iso⟩, hφ_stab⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    let e := Submodule.prodEquivOfIsCompl U (B.orthogonal U) hcompl
    have he_add (a : U) (b : B.orthogonal U) : (e (a, b) : V) = (a : V) + (b : V) := rfl
    dsimp only
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      he_add, B.coe_symplecticStabilizerRestrictHom_apply,
      coe_restrictLinearEquivOfMapEq, ← LinearEquiv.map_add, ← he_add, e.apply_symm_apply]
  right_inv gh := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearEquiv.ext
      intro u
      apply Subtype.ext
      let e := Submodule.prodEquivOfIsCompl U (B.orthogonal U) hcompl
      have heu : e (u, 0) = (u : V) := by
        change (u : V) + (0 : V) = u
        exact add_zero (u : V)
      have hsymm : e.symm (u : V) = (u, 0) := (e.symm_apply_eq).mpr heu.symm
      dsimp only
      rw [B.coe_symplecticStabilizerRestrictHom_apply]
      dsimp only
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, hsymm]
      change (e ((gh.1 : U ≃ₗ[K] U) u,
        (gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) 0) : V) =
        ((gh.1 : U ≃ₗ[K] U) u : V)
      have he_add (a : U) (b : B.orthogonal U) : (e (a, b) : V) = (a : V) + (b : V) := rfl
      rw [he_add]
      simp
    · apply Subtype.ext
      apply LinearEquiv.ext
      intro w
      apply Subtype.ext
      let e := Submodule.prodEquivOfIsCompl U (B.orthogonal U) hcompl
      have hew : e (0, w) = (w : V) := by
        change (0 : V) + (w : V) = w
        exact zero_add (w : V)
      have hsymm : e.symm (w : V) = (0, w) := (e.symm_apply_eq).mpr hew.symm
      rw [coe_restrictLinearEquivOfMapEq]
      dsimp only
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, hsymm]
      change (e ((gh.1 : U ≃ₗ[K] U) 0,
        (gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) w) : V) =
        ((gh.2 : B.orthogonal U ≃ₗ[K] B.orthogonal U) w : V)
      have he_add (a : U) (b : B.orthogonal U) : (e (a, b) : V) = (a : V) + (b : V) := rfl
      rw [he_add]
      simp
  map_mul' _ _ := by
    apply Prod.ext
    · apply Subtype.ext; apply LinearEquiv.ext; intro _; apply Subtype.ext; rfl
    · apply Subtype.ext; apply LinearEquiv.ext; intro _; apply Subtype.ext; rfl

/-- First projection of `symplecticStabilizerMulEquivOfIsCompl` agrees with
`symplecticStabilizerRestrictHom`. -/
@[simp]
theorem symplecticStabilizerMulEquivOfIsCompl_apply_fst {B : BilinForm K V} (hB : B.IsRefl)
    {U : Submodule K V} (hcompl : IsCompl U (B.orthogonal U))
    (g : B.symplecticSubspaceStabilizer U) :
    (B.symplecticStabilizerMulEquivOfIsCompl hB hcompl g).1 =
      B.symplecticStabilizerRestrictHom U g := by rfl

/-- Product decomposition `stab U ≃* Sp(U) × Sp(U^⊥)` for any finite-dimensional reflexive
bilinear space `(V, B)` and nondegenerate subspace `U ≤ V`. -/
noncomputable def symplecticStabilizerMulEquiv [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsRefl) {U : Submodule K V} (hU : (B.restrict U).Nondegenerate) :
    B.symplecticSubspaceStabilizer U ≃*
      (B.restrict U).isometryGroup × (B.restrict (B.orthogonal U)).isometryGroup :=
  B.symplecticStabilizerMulEquivOfIsCompl hB (B.isCompl_orthogonal_of_restrict_nondegenerate hB hU)

/-- First projection of `symplecticStabilizerMulEquiv` agrees with
`symplecticStabilizerRestrictHom`. -/
@[simp]
theorem symplecticStabilizerMulEquiv_apply_fst [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsRefl) {U : Submodule K V} (hU : (B.restrict U).Nondegenerate)
    (g : B.symplecticSubspaceStabilizer U) :
    (B.symplecticStabilizerMulEquiv hB hU g).1 = B.symplecticStabilizerRestrictHom U g := by rfl

/-- Surjectivity of restriction `stab U →* Sp(U)` for `B.isometryGroup`. -/
theorem symplecticStabilizerRestrictHom_surjective [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsRefl) {U : Submodule K V} (hU : (B.restrict U).Nondegenerate) :
    Function.Surjective (B.symplecticStabilizerRestrictHom U) := by
  intro h
  refine ⟨(B.symplecticStabilizerMulEquiv hB hU).symm (h, 1), ?_⟩
  rw [← B.symplecticStabilizerMulEquiv_apply_fst hB hU, MulEquiv.apply_symm_apply]

/-- For any subgroup `G` containing `B.isometryGroup`, every isometry of a nondegenerate subspace
`U` extends to an element of `G ∩ linearSubspaceStabilizer U`. -/
theorem symplectic_stabilizer_restrict_surjective [FiniteDimensional K V] {B : BilinForm K V}
    (hB : B.IsRefl) {G : Subgroup (V ≃ₗ[K] V)} (hG : B.isometryGroup ≤ G)
    {U : Submodule K V} (hU : (B.restrict U).Nondegenerate)
    (h : (B.restrict U).isometryGroup) :
    ∃ g ∈ G ⊓ linearSubspaceStabilizer U,
      ∀ x : U, (g : V ≃ₗ[K] V) x.1 = ((h : U ≃ₗ[K] U) x : V) := by
  obtain ⟨g₀, hg₀⟩ := B.symplecticStabilizerRestrictHom_surjective hB hU h
  refine ⟨g₀.1.1, ⟨hG g₀.1.2, g₀.2⟩, fun x ↦ ?_⟩
  have hx := B.coe_symplecticStabilizerRestrictHom_apply g₀ x
  rw [hg₀] at hx
  exact hx.symm

/-- For `G ≤ B.isometryGroup`, restriction induces a group homomorphism
`G ⊓ linearSubspaceStabilizer U →* (B.restrict U).isometryGroup`. -/
def symplecticSubgroupStabilizerRestrictHom {B : BilinForm K V} {G : Subgroup (V ≃ₗ[K] V)}
    (hG : G ≤ B.isometryGroup) (U : Submodule K V) :
    ↥(G ⊓ linearSubspaceStabilizer U) →* (B.restrict U).isometryGroup where
  toFun g := ⟨restrictLinearEquivOfMapEq g.1 g.2.2,
    restrictLinearEquivOfMapEq_mem_isometryGroup (hG g.2.1) g.2.2⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)

/-- When `G = B.isometryGroup` (given `B.isometryGroup ≤ G` and `G ≤ B.isometryGroup`),
`symplecticSubgroupStabilizerRestrictHom` is surjective onto `(B.restrict U).isometryGroup`. -/
theorem symplecticSubgroupStabilizerRestrictHom_surjective [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsRefl) {G : Subgroup (V ≃ₗ[K] V)}
    (hG_le : G ≤ B.isometryGroup) (hG_ge : B.isometryGroup ≤ G)
    {U : Submodule K V} (hU : (B.restrict U).Nondegenerate) :
    Function.Surjective (B.symplecticSubgroupStabilizerRestrictHom hG_le U) := by
  intro h
  obtain ⟨g, hg, hgx⟩ := B.symplectic_stabilizer_restrict_surjective hB hG_ge hU h
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact hgx x

end WittAndStabilizer

/-! ### 3. Order of $\mathrm{Sp}_{2m}(q)$ and count of nondegenerate subspaces -/

section Cardinalities

private lemma isometryGroup_card_eq_one_of_finrank_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : BilinForm K V) (hdim : Module.finrank K V = 0) :
    Nat.card B.isometryGroup = 1 := by
  have hsubV : Subsingleton V := Module.finrank_zero_iff.mp hdim
  have hsub : Subsingleton B.isometryGroup := ⟨fun _ _ ↦ by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact @Subsingleton.elim V hsubV _ _⟩
  exact Nat.card_unique

private lemma natCard_isometryGroup_symplectic_aux {K : Type*} [Field K] [Finite K] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      {B : BilinForm K V}, B.IsAlt → B.Nondegenerate → Module.finrank K V = 2 * m →
      Nat.card B.isometryGroup =
        (Nat.card K) ^ (m ^ 2) *
          ∏ i ∈ Finset.range m, ((Nat.card K) ^ (2 * (i + 1)) - 1)
  | 0, V, _, _, _, B, _, _, hdim => by
      rw [isometryGroup_card_eq_one_of_finrank_zero B hdim]
      simp
  | m + 1, V, _, _, _, B, hB, hnd, hdim => by
      classical
      let q : ℕ := Nat.card K
      let S : Type _ := {p : V × V // B p.1 p.2 = 1}
      have hFinV : Finite V := Module.finite_of_finite K
      have hFinK : Finite K := inferInstance
      have hq1 : 1 < q := Finite.one_lt_card
      -- 1. Count pairs in S via fiber decomposition over V \ {0}.
      let eFib : S ≃ Σ e : {v : V // v ≠ 0}, {w : V // B e.1 w = 1} :=
        { toFun := fun p ↦ ⟨⟨p.1.1, fun h0 ↦ by
            have h1 := p.2
            simp [h0] at h1⟩, ⟨p.1.2, p.2⟩⟩
          invFun := fun ⟨e, w⟩ ↦ ⟨(e.1, w.1), w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hFibCard (e : {v : V // v ≠ 0}) :
          Nat.card {w : V // B e.1 w = 1} = q ^ (2 * m + 1) := by
        have ⟨w₀, hw₀⟩ : ∃ w₀ : V, B e.1 w₀ ≠ 0 := by
          by_contra! h0
          exact e.2 (hnd.1 e.1 h0)
        let w₁ : V := (B e.1 w₀)⁻¹ • w₀
        have hw₁ : B e.1 w₁ = 1 := by
          simp [w₁, inv_mul_cancel₀ hw₀]
        let eKer : {w : V // B e.1 w = 1} ≃ LinearMap.ker (B e.1) :=
          { toFun := fun w ↦ ⟨w.1 - w₁, by
              rw [LinearMap.mem_ker, map_sub, w.2, hw₁, sub_self]⟩
            invFun := fun z ↦ ⟨z.1 + w₁, by
              have hz : (B e.1) z.1 = 0 := LinearMap.mem_ker.mp z.2
              rw [map_add, hz, hw₁, zero_add]⟩
            left_inv := fun w ↦ Subtype.ext (sub_add_cancel w.1 w₁)
            right_inv := fun z ↦ Subtype.ext (add_sub_cancel_right z.1 w₁) }
        have hrange : LinearMap.range (B e.1) = ⊤ := by
          rw [eq_top_iff]
          intro c _
          exact ⟨c • w₁, by simp [hw₁]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker (B e.1)
        have hrf : Module.finrank K (LinearMap.range (B e.1)) = 1 := by
          rw [hrange, finrank_top, Module.finrank_self]
        have hker : Module.finrank K (LinearMap.ker (B e.1)) = 2 * m + 1 := by
          omega
        rw [Nat.card_congr eKer, Module.natCard_eq_pow_finrank (K := K), hker]
      have hVne : Nat.card {v : V // v ≠ 0} = q ^ (2 * m + 2) - 1 := by
        let eSum : {v : V // v ≠ 0} ⊕ Unit ≃ V :=
          { toFun := fun x ↦ Sum.elim Subtype.val (fun _ ↦ 0) x
            invFun := fun v ↦ if hv : v = 0 then Sum.inr () else Sum.inl ⟨v, hv⟩
            left_inv := by
              rintro (⟨v, hv⟩ | ⟨⟩)
              · simp [hv]
              · simp
            right_inv := fun v ↦ by
              by_cases hv : v = 0
              · simp [hv]
              · simp [hv] }
        have hcardSum := Nat.card_congr eSum
        have hunit : Nat.card Unit = 1 := Nat.card_unique
        rw [Nat.card_sum, hunit, Module.natCard_eq_pow_finrank (K := K) (V := V),
          hdim] at hcardSum
        have hmul : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [hmul] at hcardSum
        dsimp only [q]
        omega
      have hS_card : Nat.card S = (q ^ (2 * m + 2) - 1) * q ^ (2 * m + 1) := by
        have hFintype : Fintype {v : V // v ≠ 0} := Fintype.ofFinite _
        have hFinFiber : ∀ e : {v : V // v ≠ 0}, Finite {w : V // B e.1 w = 1} :=
          fun _ ↦ inferInstance
        rw [Nat.card_congr eFib, Nat.card_sigma]
        simp only [hFibCard, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card]
        rw [hVne]
      -- 2. Nonemptiness and transitivity of B.isometryGroup on S.
      have hS_nonempty : Nonempty S := by
        have hpos : 0 < Module.finrank K V := by omega
        have hnt : Nontrivial V := Module.finrank_pos_iff.mp hpos
        obtain ⟨e₀, he₀⟩ := exists_ne (0 : V)
        have ⟨w₀, hw₀⟩ : ∃ w₀ : V, B e₀ w₀ ≠ 0 := by
          by_contra! h0
          exact he₀ (hnd.1 e₀ h0)
        exact ⟨⟨(e₀, (B e₀ w₀)⁻¹ • w₀), by simp [inv_mul_cancel₀ hw₀]⟩⟩
      let act (g : B.isometryGroup) (p : S) : S :=
        ⟨((g : V ≃ₗ[K] V) p.1.1, (g : V ≃ₗ[K] V) p.1.2), by
          rw [mem_isometryGroup_iff.mp g.2, p.2]⟩
      have htrans : ∀ p₁ p₂ : S, ∃ g : B.isometryGroup, act g p₁ = p₂ := by
        intro p₁ p₂
        let e₁ := p₁.1.1
        let f₁ := -p₁.1.2
        let e₂ := p₂.1.1
        let f₂ := -p₂.1.2
        have hf₁e₁ : B f₁ e₁ = 1 := by
          change B (-p₁.1.2) p₁.1.1 = 1
          rw [map_neg, LinearMap.neg_apply, hB.neg_eq, p₁.2]
        have hf₂e₂ : B f₂ e₂ = 1 := by
          change B (-p₂.1.2) p₂.1.1 = 1
          rw [map_neg, LinearMap.neg_apply, hB.neg_eq, p₂.2]
        have hli₁ : LinearIndependent K ![e₁, f₁] :=
          hB.linearIndependent_pair_of_apply_eq_one hf₁e₁
        have hli₂ : LinearIndependent K ![e₂, f₂] :=
          hB.linearIndependent_pair_of_apply_eq_one hf₂e₂
        let H₁ := Submodule.span K (Set.range ![e₁, f₁])
        let H₂ := Submodule.span K (Set.range ![e₂, f₂])
        let b₁ : Basis (Fin 2) K H₁ := Basis.span hli₁
        let b₂ : Basis (Fin 2) K H₂ := Basis.span hli₂
        have hb₁_apply (i : Fin 2) : (b₁ i : V) = ![e₁, f₁] i :=
          congrArg Subtype.val (Basis.span_apply hli₁ i)
        have hb₂_apply (i : Fin 2) : (b₂ i : V) = ![e₂, f₂] i :=
          congrArg Subtype.val (Basis.span_apply hli₂ i)
        have htoMat : BilinForm.toMatrix b₁ (B.restrict H₁) =
            BilinForm.toMatrix b₂ (B.restrict H₂) := by
          ext i j
          rw [BilinForm.toMatrix_apply, BilinForm.toMatrix_apply, restrict_apply,
            restrict_apply, LinearMap.domRestrict_apply, LinearMap.domRestrict_apply,
            hb₁_apply, hb₁_apply, hb₂_apply, hb₂_apply]
          have he₁f₁ : B e₁ f₁ = -1 := by
            rw [← hB.neg_eq, hf₁e₁]
          have he₂f₂ : B e₂ f₂ = -1 := by
            rw [← hB.neg_eq, hf₂e₂]
          fin_cases i <;> fin_cases j <;> simp [hB e₁, hB f₁, hB e₂, hB f₂,
            hf₁e₁, hf₂e₂, he₁f₁, he₂f₂]
        let φ : (B.restrict H₁).IsometryEquiv (B.restrict H₂) :=
          b₁.isometryEquivOfToMatrixEq b₂ htoMat
        obtain ⟨Φ, hΦ⟩ := hB.exists_isometryGroup_extend_restrict hnd φ
        refine ⟨Φ, Subtype.ext (Prod.ext ?_ ?_)⟩
        · have h0 := hΦ (b₁ 0)
          rw [hb₁_apply 0] at h0
          have hφ0 : (φ (b₁ 0) : V) = e₂ := by
            change (b₁.isometryEquivOfToMatrixEq b₂ htoMat (b₁ 0) : V) = e₂
            rw [Module.Basis.isometryEquivOfToMatrixEq_apply_basis, hb₂_apply 0]
            rfl
          simpa [e₁, e₂, hφ0] using h0
        · have h1 := hΦ (b₁ 1)
          rw [hb₁_apply 1] at h1
          have hφ1 : (φ (b₁ 1) : V) = f₂ := by
            change (b₁.isometryEquivOfToMatrixEq b₂ htoMat (b₁ 1) : V) = f₂
            rw [Module.Basis.isometryEquivOfToMatrixEq_apply_basis, hb₂_apply 1]
            rfl
          have hneg : (Φ : V ≃ₗ[K] V) f₁ = f₂ := by simpa [hφ1] using h1
          have hneg' : -((Φ : V ≃ₗ[K] V) p₁.1.2) = -p₂.1.2 := by
            simpa [f₁, f₂, map_neg] using hneg
          exact neg_inj.mp hneg'
      -- 3. Stabilizer of a basepoint p₀ ∈ S is isomorphic to Sp(W₀).
      obtain ⟨p₀⟩ := hS_nonempty
      let e₀ := p₀.1.1
      let f₀ := -p₀.1.2
      have hf₀e₀ : B f₀ e₀ = 1 := by
        change B (-p₀.1.2) p₀.1.1 = 1
        rw [map_neg, LinearMap.neg_apply, hB.neg_eq, p₀.2]
      let H₀ : Submodule K V := Submodule.span K {e₀, f₀}
      let W₀ : Submodule K V := B.orthogonal H₀
      have hW₀_nd : (B.restrict W₀).Nondegenerate :=
        hB.restrict_nondegenerate_orthogonal_span_pair hf₀e₀ hnd
      have hW₀_dim : Module.finrank K W₀ = 2 * m := by
        have hadd := hB.finrank_orthogonal_span_pair_add_two hf₀e₀
        change Module.finrank K W₀ + 2 = Module.finrank K V at hadd
        rw [hdim] at hadd
        omega
      have hW₀_alt : (B.restrict W₀).IsAlt := fun x ↦ hB x
      let stab₀ : Subgroup B.isometryGroup :=
        { carrier := {g | (g : V ≃ₗ[K] V) p₀.1.1 = p₀.1.1 ∧ (g : V ≃ₗ[K] V) p₀.1.2 = p₀.1.2}
          one_mem' := ⟨rfl, rfl⟩
          mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ ⟨by simp [h₁.1, h₂.1], by simp [h₁.2, h₂.2]⟩
          inv_mem' := fun {g} hg ↦
            ⟨(g.1.symm_apply_eq).mpr hg.1.symm, (g.1.symm_apply_eq).mpr hg.2.symm⟩ }
      have hOrbitStab : Nat.card B.isometryGroup = Nat.card S * Nat.card stab₀ := by
        let qFun : B.isometryGroup ⧸ stab₀ → S :=
          Quotient.lift (fun g ↦ act g p₀) fun g₁ g₂ hrel ↦ by
            have hg : g₁⁻¹ * g₂ ∈ stab₀ := (QuotientGroup.leftRel_apply).mp hrel
            apply Subtype.ext
            apply Prod.ext
            · have h1 := hg.1
              change ((g₁ : V ≃ₗ[K] V).symm ((g₂ : V ≃ₗ[K] V) p₀.1.1)) = p₀.1.1 at h1
              exact ((g₁ : V ≃ₗ[K] V).symm_apply_eq.mp h1).symm
            · have h2 := hg.2
              change ((g₁ : V ≃ₗ[K] V).symm ((g₂ : V ≃ₗ[K] V) p₀.1.2)) = p₀.1.2 at h2
              exact ((g₁ : V ≃ₗ[K] V).symm_apply_eq.mp h2).symm
        have hqBij : Function.Bijective qFun := by
          constructor
          · intro x y hxy
            refine Quotient.inductionOn₂ x y (fun g₁ g₂ hxy' ↦ ?_) hxy
            apply QuotientGroup.eq.mpr
            refine ⟨?_, ?_⟩
            · have h1 : (g₂ : V ≃ₗ[K] V) p₀.1.1 = (g₁ : V ≃ₗ[K] V) p₀.1.1 :=
                (congrArg (fun p : S ↦ p.1.1) hxy').symm
              change ((g₁ : V ≃ₗ[K] V).symm ((g₂ : V ≃ₗ[K] V) p₀.1.1)) = p₀.1.1
              exact (g₁ : V ≃ₗ[K] V).symm_apply_eq.mpr h1
            · have h2 : (g₂ : V ≃ₗ[K] V) p₀.1.2 = (g₁ : V ≃ₗ[K] V) p₀.1.2 :=
                (congrArg (fun p : S ↦ p.1.2) hxy').symm
              change ((g₁ : V ≃ₗ[K] V).symm ((g₂ : V ≃ₗ[K] V) p₀.1.2)) = p₀.1.2
              exact (g₁ : V ≃ₗ[K] V).symm_apply_eq.mpr h2
          · intro p
            obtain ⟨g, hg⟩ := htrans p₀ p
            exact ⟨QuotientGroup.mk g, hg⟩
        rw [Subgroup.card_eq_card_quotient_mul_card_subgroup stab₀,
          Nat.card_congr (Equiv.ofBijective qFun hqBij)]
      have hH₀_nd : (B.restrict H₀).Nondegenerate := by
        have hli₀ : LinearIndependent K ![e₀, f₀] :=
          hB.linearIndependent_pair_of_apply_eq_one hf₀e₀
        have hspan : Submodule.span K (Set.range ![e₀, f₀]) = H₀ := by
          simp [H₀, Set.pair_comm]
        let b₀ : Basis (Fin 2) K H₀ :=
          (Basis.span hli₀).map (LinearEquiv.ofEq _ _ hspan)
        have hb₀_apply (i : Fin 2) : (b₀ i : V) = ![e₀, f₀] i := by
          have := congrArg Subtype.val (Basis.span_apply hli₀ i)
          simp [b₀]
        refine BilinForm.nondegenerate_of_det_ne_zero (B.restrict H₀) b₀ ?_
        have hmat : BilinForm.toMatrix b₀ (B.restrict H₀) = !![0, -1; 1, 0] := by
          ext i j
          rw [BilinForm.toMatrix_apply, restrict_apply, LinearMap.domRestrict_apply,
            hb₀_apply, hb₀_apply]
          have he₀f₀ : B e₀ f₀ = -1 := by
            rw [← hB.neg_eq, hf₀e₀]
          fin_cases i <;> fin_cases j <;> simp [hB e₀, hB f₀, hf₀e₀, he₀f₀]
        rw [hmat, Matrix.det_fin_two]
        simp
      have hcompl₀ : IsCompl H₀ W₀ :=
        B.isCompl_orthogonal_of_restrict_nondegenerate hB.isRefl hH₀_nd
      have hStabCard : Nat.card stab₀ = Nat.card (B.restrict W₀).isometryGroup := by
        let fStab : stab₀ → (B.restrict W₀).isometryGroup := fun g ↦
          let hgH : H₀.map ((g.1 : V ≃ₗ[K] V) : V →ₗ[K] V) = H₀ := by
            apply Submodule.eq_of_le_of_finrank_eq
            · rintro _ ⟨x, hx, rfl⟩
              dsimp only [H₀] at hx ⊢
              rw [SetLike.mem_coe, Submodule.mem_span_pair] at hx
              rw [Submodule.mem_span_pair]
              obtain ⟨a, b, rfl⟩ := hx
              refine ⟨a, b, ?_⟩
              have hf₀_fix : (g.1 : V ≃ₗ[K] V) f₀ = f₀ := by
                simp [f₀, map_neg, g.2.2]
              have he₀_fix : (g.1 : V ≃ₗ[K] V) e₀ = e₀ := g.2.1
              symm
              change (g.1 : V ≃ₗ[K] V) (a • e₀ + b • f₀) = a • e₀ + b • f₀
              rw [map_add, map_smul, map_smul, he₀_fix, hf₀_fix]
            · exact (Submodule.equivMapOfInjective ((g.1 : V ≃ₗ[K] V) : V →ₗ[K] V)
                (g.1 : V ≃ₗ[K] V).injective H₀).symm.finrank_eq
          let gStab : B.symplecticSubspaceStabilizer H₀ := ⟨g.1, hgH⟩
          (B.symplecticStabilizerMulEquivOfIsCompl hB.isRefl hcompl₀ gStab).2
        let gStabInv : (B.restrict W₀).isometryGroup → stab₀ := fun h ↦
          let g0 := (B.symplecticStabilizerMulEquivOfIsCompl hB.isRefl hcompl₀).symm (1, h)
          ⟨g0.1, by
            have h1 := congrArg Prod.fst
              ((B.symplecticStabilizerMulEquivOfIsCompl hB.isRefl hcompl₀).apply_symm_apply
                (1, h))
            have hfix : ∀ u : H₀, ((g0.1 : V ≃ₗ[K] V) u.1) = u.1 := fun u ↦ by
              have hu := congrArg (fun t : (B.restrict H₀).isometryGroup ↦
                ((t : H₀ ≃ₗ[K] H₀) u : V)) h1
              rw [B.symplecticStabilizerMulEquivOfIsCompl_apply_fst,
                B.coe_symplecticStabilizerRestrictHom_apply] at hu
              exact hu
            exact ⟨hfix ⟨e₀, Submodule.subset_span (Set.mem_insert _ _)⟩, by
              have hf := hfix ⟨f₀, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
              have hf' : -((g0.1 : V ≃ₗ[K] V) p₀.1.2) = -p₀.1.2 := by
                simpa [f₀, map_neg] using hf
              exact neg_inj.mp hf'⟩⟩
        have hEquiv : stab₀ ≃ (B.restrict W₀).isometryGroup :=
          { toFun := fStab
            invFun := gStabInv
            left_inv := fun g ↦ by
              apply Subtype.ext
              have hgH : ∀ u : H₀, (g.1 : V ≃ₗ[K] V) u.1 = u.1 := fun u ↦ by
                have hu := u.2
                dsimp only [H₀] at hu
                rw [Submodule.mem_span_pair] at hu
                obtain ⟨a, b, hab⟩ := hu
                have hf₀_fix : (g.1 : V ≃ₗ[K] V) f₀ = f₀ := by
                  simp [f₀, map_neg, g.2.2]
                rw [← hab, map_add, map_smul, map_smul, g.2.1, hf₀_fix]
              let gStab : B.symplecticSubspaceStabilizer H₀ := ⟨g.1, by
                apply Submodule.eq_of_le_of_finrank_eq
                · rintro _ ⟨u, hu, rfl⟩
                  change (g.1 : V ≃ₗ[K] V) u ∈ H₀
                  rw [hgH ⟨u, hu⟩]
                  exact hu
                · exact (Submodule.equivMapOfInjective ((g.1 : V ≃ₗ[K] V) : V →ₗ[K] V)
                    (g.1 : V ≃ₗ[K] V).injective H₀).symm.finrank_eq⟩
              have hp1 :
                  (B.symplecticStabilizerMulEquivOfIsCompl hB.isRefl hcompl₀ gStab).1 = 1 := by
                apply Subtype.ext
                apply LinearEquiv.ext
                intro u
                apply Subtype.ext
                exact hgH u
              have hp : (1, fStab g) =
                  B.symplecticStabilizerMulEquivOfIsCompl hB.isRefl hcompl₀ gStab :=
                Prod.ext hp1.symm rfl
              have hleft :=
                (B.symplecticStabilizerMulEquivOfIsCompl hB.isRefl hcompl₀).symm_apply_apply
                  gStab
              rw [← hp] at hleft
              exact congrArg (fun z : B.symplecticSubspaceStabilizer H₀ ↦ z.1) hleft
            right_inv := fun h ↦ by
              have h2 := congrArg Prod.snd
                ((B.symplecticStabilizerMulEquivOfIsCompl hB.isRefl hcompl₀).apply_symm_apply
                  (1, h))
              exact h2 }
        exact Nat.card_congr hEquiv
      have hIH := natCard_isometryGroup_symplectic_aux m hW₀_alt hW₀_nd hW₀_dim
      rw [hOrbitStab, hS_card, hStabCard, hIH]
      have hpow : q ^ (2 * m + 1) * q ^ (m ^ 2) = q ^ ((m + 1) ^ 2) := by
        rw [← pow_add]
        congr 1
        ring
      calc
        (q ^ (2 * m + 2) - 1) * q ^ (2 * m + 1) *
            (q ^ (m ^ 2) * ∏ i ∈ Finset.range m, (q ^ (2 * (i + 1)) - 1))
          = (q ^ (2 * m + 1) * q ^ (m ^ 2)) *
              ((∏ i ∈ Finset.range m, (q ^ (2 * (i + 1)) - 1)) * (q ^ (2 * (m + 1)) - 1)) := by
              have h2m : 2 * m + 2 = 2 * (m + 1) := by ring
              rw [h2m]
              ring
        _ = q ^ ((m + 1) ^ 2) * ∏ i ∈ Finset.range (m + 1), (q ^ (2 * (i + 1)) - 1) := by
              rw [hpow, Finset.prod_range_succ]

/-- Order of the finite symplectic group `B.isometryGroup` in dimension `2 * m` over a finite
field `K`:
`|\mathrm{Sp}_{2m}(q)| = q^{m^2} \prod_{i=0}^{m-1} (q^{2(i+1)} - 1)`. -/
theorem natCard_isometryGroup_symplectic {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m) :
    Nat.card B.isometryGroup =
      (Nat.card K) ^ (m ^ 2) *
        ∏ i ∈ Finset.range m, ((Nat.card K) ^ (2 * (i + 1)) - 1) :=
  natCard_isometryGroup_symplectic_aux m hB hnd hdim

private lemma sum_two_mul_succ (m : ℕ) :
    ∑ i ∈ Finset.range m, 2 * (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- Real-valued order formula for `B.isometryGroup` in dimension `2 * m` via
`QCalculus.omegaProd`:
`|\mathrm{Sp}_{2m}(q)| = q^{\binom{2m+1}{2}} \omega_m(q^2)`. -/
theorem natCard_isometryGroup_symplectic_omegaProd {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m) :
    (Nat.card B.isometryGroup : ℝ) =
      (Nat.card K : ℝ) ^ (Nat.choose (2 * m + 1) 2) *
        QCalculus.omegaProd m ((Nat.card K : ℝ) ^ 2) := by
  rw [natCard_isometryGroup_symplectic hB hnd hdim, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
  have hq1 : (1 : ℝ) < (Nat.card K : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := K))
  have hq0 : (Nat.card K : ℝ) ≠ 0 := by linarith
  have hprod : ∏ i ∈ Finset.range m, (((Nat.card K ^ (2 * (i + 1)) - 1 : ℕ) : ℝ)) =
      (Nat.card K : ℝ) ^ (m * (m + 1)) * QCalculus.omegaProd m ((Nat.card K : ℝ) ^ 2) := by
    rw [QCalculus.omegaProd_def]
    have hsum : ∑ i ∈ Finset.range m, 2 * (i + 1) = m * (m + 1) := sum_two_mul_succ m
    have hpow_prod : (Nat.card K : ℝ) ^ (m * (m + 1)) =
        ∏ i ∈ Finset.range m, (Nat.card K : ℝ) ^ (2 * (i + 1)) := by
      rw [← hsum, Finset.prod_pow_eq_pow_sum]
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1le : 1 ≤ Nat.card K ^ (2 * (i + 1)) :=
      Nat.one_le_pow _ _ (Nat.zero_lt_of_lt Finite.one_lt_card)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one]
    have hinv : (((Nat.card K : ℝ) ^ 2)⁻¹ ^ (i + 1)) =
        ((Nat.card K : ℝ) ^ (2 * (i + 1)))⁻¹ := by
      rw [← inv_pow, ← pow_mul, inv_pow]
    rw [hinv, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hq0)]
  have hchoose : Nat.choose (2 * m + 1) 2 = m ^ 2 + m * (m + 1) := by
    rw [Nat.choose_two_right]
    have hsimp : (2 * m + 1) * (2 * m) = 2 * (m ^ 2 + m * (m + 1)) := by ring
    rw [Nat.add_sub_cancel, hsimp, Nat.mul_div_right _ (by decide)]
  rw [hprod, hchoose, pow_add, mul_assoc]

/-- Orbit-stabilizer identity for `B.symplecticNondegenerateSubspaces e`:
for any fixed `U ∈ B.symplecticNondegenerateSubspaces e`,
`|\mathcal{S}_e(V)| \cdot |\mathrm{Sp}(U)| \cdot |\mathrm{Sp}(U^\perp)| = |\mathrm{Sp}(V)|`. -/
theorem natCard_symplecticNondegenerateSubspaces_mul_stabilizer {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {e : ℕ}
    {U : Submodule K V} (hU : U ∈ B.symplecticNondegenerateSubspaces e) :
    Nat.card (B.symplecticNondegenerateSubspaces e) *
        (Nat.card (B.restrict U).isometryGroup *
          Nat.card (B.restrict (B.orthogonal U)).isometryGroup) =
      Nat.card B.isometryGroup := by
  let U₀ : B.symplecticNondegenerateSubspaces e := ⟨U, hU⟩
  let f : B.isometryGroup ⧸ B.symplecticSubspaceStabilizer U →
      B.symplecticNondegenerateSubspaces e :=
    Quotient.lift (fun g ↦ ⟨U.map ((g : V ≃ₗ[K] V) : V →ₗ[K] V),
      map_mem_symplecticNondegenerateSubspaces_of_mem_isometryGroup g.2 hU⟩) fun g₁ g₂ hrel ↦ by
      have hg : g₁⁻¹ * g₂ ∈ B.symplecticSubspaceStabilizer U :=
        (QuotientGroup.leftRel_apply).mp hrel
      apply Subtype.ext
      have hmap : U.map ((g₁⁻¹ * g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) = U := hg
      have hcomp : ((g₁⁻¹ * g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) =
          (g₁ : V ≃ₗ[K] V).symm.toLinearMap.comp (g₂ : V ≃ₗ[K] V).toLinearMap := rfl
      rw [hcomp, Submodule.map_comp] at hmap
      have happly := congrArg (Submodule.map ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V)) hmap
      rw [← Submodule.map_comp] at happly
      have hid : ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V).comp (g₁ : V ≃ₗ[K] V).symm.toLinearMap =
          LinearMap.id := by
        ext x; simp
      rw [hid, Submodule.map_id] at happly
      exact happly.symm
  have hfBij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun g₁ g₂ hxy' ↦ ?_) hxy
      apply QuotientGroup.eq.mpr
      change U.map ((g₁⁻¹ * g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) = U
      have hmapEq : U.map ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V) =
          U.map ((g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) := congrArg Subtype.val hxy'
      have hcomp : ((g₁⁻¹ * g₂ : V ≃ₗ[K] V) : V →ₗ[K] V) =
          (g₁ : V ≃ₗ[K] V).symm.toLinearMap.comp (g₂ : V ≃ₗ[K] V).toLinearMap := rfl
      rw [hcomp, Submodule.map_comp, ← hmapEq, ← Submodule.map_comp]
      have hid : (g₁ : V ≃ₗ[K] V).symm.toLinearMap.comp ((g₁ : V ≃ₗ[K] V) : V →ₗ[K] V) =
          LinearMap.id := by
        ext z; simp
      rw [hid, Submodule.map_id]
    · intro W
      obtain ⟨g, hg, hmap⟩ := exists_isometryGroup_map_eq hB hnd hU W.2
      exact ⟨QuotientGroup.mk ⟨g, hg⟩, Subtype.ext hmap⟩
  have hcardStab : Nat.card (B.symplecticSubspaceStabilizer U) =
      Nat.card (B.restrict U).isometryGroup *
        Nat.card (B.restrict (B.orthogonal U)).isometryGroup := by
    rw [Nat.card_congr (B.symplecticStabilizerMulEquiv hB.isRefl
      (restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU)).toEquiv, Nat.card_prod]
  rw [← hcardStab, ← Nat.card_congr (Equiv.ofBijective f hfBij),
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup (B.symplecticSubspaceStabilizer U)]

/-- Real-valued exact count of nondegenerate `e`-subspaces of `(V, B)` over a finite field `K`:
`|\mathcal{S}_e(V)| = q^{e (\dim V - e)} \binom{\dim V / 2}{e / 2}_{q^{-2}}`. -/
theorem natCard_symplecticNondegenerateSubspaces {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {B : BilinForm K V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {e : ℕ}
    (he : Even e) (hle : e ≤ Module.finrank K V) :
    (Nat.card (B.symplecticNondegenerateSubspaces e) : ℝ) =
      (Nat.card K : ℝ) ^ (e * (Module.finrank K V - e)) *
        QCalculus.qBinomRatio ((Nat.card K : ℝ) ^ 2) (Module.finrank K V / 2) (e / 2) := by
  obtain ⟨U, hU⟩ := exists_mem_symplecticNondegenerateSubspaces hB hnd he hle
  obtain ⟨m, hm⟩ := hB.even_finrank hnd
  have hdim : Module.finrank K V = 2 * m := by omega
  obtain ⟨k, hk⟩ := he
  have hek : e = 2 * k := by omega
  have hkm : k ≤ m := by omega
  have hW_dim : Module.finrank K (B.orthogonal U) = 2 * (m - k) := by
    rw [finrank_orthogonal_of_mem_symplecticNondegenerateSubspaces hnd hU, hdim, hek]
    omega
  have hU_dim : Module.finrank K U = 2 * k := by
    rw [finrank_of_mem_symplecticNondegenerateSubspaces hU, hek]
  have hU_alt : (B.restrict U).IsAlt := fun x ↦ hB x
  have hW_alt : (B.restrict (B.orthogonal U)).IsAlt := fun x ↦ hB x
  have hU_nd := restrict_nondegenerate_of_mem_symplecticNondegenerateSubspaces hU
  have hW_nd := restrict_nondegenerate_orthogonal_of_mem_symplecticNondegenerateSubspaces hB.isRefl
    hnd hU
  have hMul := natCard_symplecticNondegenerateSubspaces_mul_stabilizer hB hnd hU
  have hMulR : (Nat.card (B.symplecticNondegenerateSubspaces e) : ℝ) *
      ((Nat.card (B.restrict U).isometryGroup : ℝ) *
        (Nat.card (B.restrict (B.orthogonal U)).isometryGroup : ℝ)) =
      (Nat.card B.isometryGroup : ℝ) := by
    exact_mod_cast hMul
  rw [natCard_isometryGroup_symplectic_omegaProd hB hnd hdim,
    natCard_isometryGroup_symplectic_omegaProd hU_alt hU_nd hU_dim,
    natCard_isometryGroup_symplectic_omegaProd hW_alt hW_nd hW_dim] at hMulR
  have hq1 : (1 : ℝ) < (Nat.card K : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := K))
  have hq2_gt1 : (1 : ℝ) < (Nat.card K : ℝ) ^ 2 := by nlinarith
  have hq0 : (Nat.card K : ℝ) ≠ 0 := by linarith
  have hωk : QCalculus.omegaProd k ((Nat.card K : ℝ) ^ 2) ≠ 0 :=
    (QCalculus.omegaProd_pos hq2_gt1 k).ne'
  have hωmk : QCalculus.omegaProd (m - k) ((Nat.card K : ℝ) ^ 2) ≠ 0 :=
    (QCalculus.omegaProd_pos hq2_gt1 (m - k)).ne'
  have hchoose_eq : Nat.choose (2 * m + 1) 2 =
      e * (Module.finrank K V - e) +
        (Nat.choose (2 * k + 1) 2 + Nat.choose (2 * (m - k) + 1) 2) := by
    rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right, hdim, hek]
    have h1 : (2 * m + 1) * (2 * m + 1 - 1) / 2 = m * (2 * m + 1) := by
      rw [Nat.add_sub_cancel]
      have : (2 * m + 1) * (2 * m) = 2 * (m * (2 * m + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have h2 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = k * (2 * k + 1) := by
      rw [Nat.add_sub_cancel]
      have : (2 * k + 1) * (2 * k) = 2 * (k * (2 * k + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    have h3 : (2 * (m - k) + 1) * (2 * (m - k) + 1 - 1) / 2 =
        (m - k) * (2 * (m - k) + 1) := by
      rw [Nat.add_sub_cancel]
      have : (2 * (m - k) + 1) * (2 * (m - k)) = 2 * ((m - k) * (2 * (m - k) + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [h1, h2, h3]
    zify [hkm, show 2 * k ≤ 2 * m by omega]
    ring
  rw [hdim, hek, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
    QCalculus.qBinomRatio_def]
  rw [← hdim, ← hek]
  have hden_ne : ((Nat.card K : ℝ) ^ Nat.choose (2 * k + 1) 2 *
        QCalculus.omegaProd k ((Nat.card K : ℝ) ^ 2)) *
      ((Nat.card K : ℝ) ^ Nat.choose (2 * (m - k) + 1) 2 *
        QCalculus.omegaProd (m - k) ((Nat.card K : ℝ) ^ 2)) ≠ 0 := by
    positivity
  have hRHS : (Nat.card K : ℝ) ^ (e * (Module.finrank K V - e)) *
      (QCalculus.omegaProd m ((Nat.card K : ℝ) ^ 2) /
        (QCalculus.omegaProd k ((Nat.card K : ℝ) ^ 2) *
          QCalculus.omegaProd (m - k) ((Nat.card K : ℝ) ^ 2))) =
      ((Nat.card K : ℝ) ^ Nat.choose (2 * m + 1) 2 *
        QCalculus.omegaProd m ((Nat.card K : ℝ) ^ 2)) /
      (((Nat.card K : ℝ) ^ Nat.choose (2 * k + 1) 2 *
          QCalculus.omegaProd k ((Nat.card K : ℝ) ^ 2)) *
        ((Nat.card K : ℝ) ^ Nat.choose (2 * (m - k) + 1) 2 *
          QCalculus.omegaProd (m - k) ((Nat.card K : ℝ) ^ 2))) := by
    rw [hchoose_eq, pow_add, pow_add]
    field_simp [hq0, hωk, hωmk]
  rw [hRHS]
  exact eq_div_of_mul_eq hden_ne hMulR

section Witness

/-- The standard alternating bilinear form on `𝔽₂⁴` (`(Fin 2 ⊕ Fin 2) → ZMod 2`). -/
def stdSymplecticFormZModTwo :
    BilinForm (ZMod 2) ((Fin 2 ⊕ Fin 2) → ZMod 2) :=
  Matrix.toBilin' (Matrix.J (Fin 2) (ZMod 2))

/-- Explicit definition of `stdSymplecticFormZModTwo`. -/
theorem stdSymplecticFormZModTwo_def :
    stdSymplecticFormZModTwo = Matrix.toBilin' (Matrix.J (Fin 2) (ZMod 2)) := by rfl

/-- Evaluation of `stdSymplecticFormZModTwo` via `Matrix.J`. -/
@[simp]
theorem stdSymplecticFormZModTwo_apply (x y : (Fin 2 ⊕ Fin 2) → ZMod 2) :
    stdSymplecticFormZModTwo x y = x ⬝ᵥ (Matrix.J (Fin 2) (ZMod 2)).mulVec y := by
  rw [stdSymplecticFormZModTwo_def, Matrix.toBilin'_apply']

/-- `stdSymplecticFormZModTwo` is alternating. -/
theorem isAlt_stdSymplecticFormZModTwo : stdSymplecticFormZModTwo.IsAlt := by
  intro x
  rw [stdSymplecticFormZModTwo_apply, Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add]
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Function.comp_apply, add_zero, mul_neg,
    Finset.sum_neg_distrib]
  simp only [mul_comm (x (Sum.inr _)) (x (Sum.inl _)), neg_add_cancel]

/-- `stdSymplecticFormZModTwo` is nondegenerate. -/
theorem nondegenerate_stdSymplecticFormZModTwo :
    stdSymplecticFormZModTwo.Nondegenerate := by
  let b := Pi.basisFun (ZMod 2) (Fin 2 ⊕ Fin 2)
  refine BilinForm.nondegenerate_of_det_ne_zero stdSymplecticFormZModTwo b ?_
  have hmat : BilinForm.toMatrix b stdSymplecticFormZModTwo = Matrix.J (Fin 2) (ZMod 2) := by
    ext i j
    rw [BilinForm.toMatrix_apply, stdSymplecticFormZModTwo_apply]
    simp only [b, Pi.basisFun_apply, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
      single_dotProduct, one_mul, Matrix.col_apply]
  rw [hmat]
  exact (Matrix.isUnit_det_J (Fin 2) (ZMod 2)).ne_zero

/-- Explicit cardinality check: $|\mathrm{Sp}_4(2)| = 720$. -/
theorem natCard_stdSymplecticFormZModTwo_isometryGroup :
    Nat.card stdSymplecticFormZModTwo.isometryGroup = 720 := by
  have hdim : Module.finrank (ZMod 2) ((Fin 2 ⊕ Fin 2) → ZMod 2) = 2 * 2 := by
    simp
  rw [natCard_isometryGroup_symplectic isAlt_stdSymplecticFormZModTwo
    nondegenerate_stdSymplecticFormZModTwo hdim]
  norm_num [ZMod.card, Finset.prod_range_succ]

/-- Explicit cardinality check: there are `20` nondegenerate `2`-dimensional subspaces of
`(𝔽₂⁴, stdSymplecticFormZModTwo)`. -/
theorem natCard_stdSymplecticFormZModTwo_subspaces_two :
    Nat.card (stdSymplecticFormZModTwo.symplecticNondegenerateSubspaces 2) = 20 := by
  have hdim : Module.finrank (ZMod 2) ((Fin 2 ⊕ Fin 2) → ZMod 2) = 4 := by
    simp
  have hz2 : Nat.card (ZMod 2) = 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have hreal := natCard_symplecticNondegenerateSubspaces isAlt_stdSymplecticFormZModTwo
    nondegenerate_stdSymplecticFormZModTwo (e := 2) (by decide) (by omega)
  rw [hdim, hz2] at hreal
  norm_num [QCalculus.qBinomRatio_def, QCalculus.omegaProd_def, Finset.prod_range_succ] at hreal
  exact_mod_cast hreal

end Witness

end Cardinalities

end LinearMap.BilinForm
