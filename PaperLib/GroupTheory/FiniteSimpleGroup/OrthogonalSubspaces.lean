module

public import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticSign
public import PaperLib.GroupTheory.FiniteSimpleGroup.AschbacherSpaces
public import PaperLib.GroupTheory.FiniteSimpleGroup.SymplecticSubspaces
public import PaperLib.LinearAlgebra.QuadraticForm.DicksonInvariant
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinorNorm.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoClassification
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoPlanes
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.CharTwoTransitivity
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.QuadraticCounting
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.Structure
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import TauCeti.FieldTheory.SquareClassGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.LowRank
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant

/-!
# Nondegenerate Orthogonal Subspaces, `Ω(Q)`, Stabilizers, and Witt Transitivity

Subspace geometry, Cartan--Dieudonné characterization of $\Omega(Q) = [\mathrm{O}(Q),
\mathrm{O}(Q)]$, Witt transitivity, stabilizer decomposition for
finite-dimensional polar-nondegenerate quadratic spaces $(V, Q)$ over finite fields $K$ (both odd
and even characteristic), proved under standard Lean axioms.
-/

public section

namespace QuadraticForm

open TauCeti

/-! ### 1. Subspace sets, orthogonal complement, and stabilizer decomposition -/

section Subspaces
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- Subspaces `U ≤ V` of dimension `e` on which `Q.polarBilin` restricts nondegenerately. -/
def orthogonalAllNondegenerateSubspaces (Q : QuadraticForm K V) (e : ℕ) : Set (Submodule K V) :=
  {U : Submodule K V | Module.finrank K U = e ∧ (Q.restrict U).polarBilin.Nondegenerate}

/-- Explicit set-comprehension definition of `orthogonalAllNondegenerateSubspaces`. -/
theorem orthogonalAllNondegenerateSubspaces_def (Q : QuadraticForm K V) (e : ℕ) :
    orthogonalAllNondegenerateSubspaces Q e = {U : Submodule K V |
      Module.finrank K U = e ∧ (Q.restrict U).polarBilin.Nondegenerate} := by rfl

/-- Membership characterization for `orthogonalAllNondegenerateSubspaces`. -/
@[simp, grind =] theorem mem_orthogonalAllNondegenerateSubspaces_iff {Q : QuadraticForm K V}
    {e : ℕ} {U : Submodule K V} : U ∈ orthogonalAllNondegenerateSubspaces Q e ↔
      Module.finrank K U = e ∧ (Q.restrict U).polarBilin.Nondegenerate := by rfl

/-- Dimension projection for `U ∈ orthogonalAllNondegenerateSubspaces Q e`. -/
theorem finrank_of_mem_orthogonalAllNondegenerateSubspaces {Q : QuadraticForm K V} {e : ℕ}
    {U : Submodule K V} (hU : U ∈ orthogonalAllNondegenerateSubspaces Q e) :
    Module.finrank K U = e := hU.1

/-- Polar-nondegeneracy projection for `U ∈ orthogonalAllNondegenerateSubspaces Q e`. -/
theorem restrict_polarBilin_nondegenerate_of_mem_orthogonalAllNondegenerateSubspaces
    {Q : QuadraticForm K V} {e : ℕ} {U : Submodule K V}
    (hU : U ∈ orthogonalAllNondegenerateSubspaces Q e) :
    (Q.restrict U).polarBilin.Nondegenerate := hU.2

/-- Subspaces `U ≤ V` of dimension `e`, nondegenerate polar form, and Witt sign `σ`. -/
def orthogonalNondegenerateSubspaces (Q : QuadraticForm K V) (e : ℕ)
    (σ : Aschbacher.OrthogonalSign) : Set (Submodule K V) :=
  {U : Submodule K V | Module.finrank K U = e ∧ (Q.restrict U).polarBilin.Nondegenerate ∧
    orthogonalSign (Q.restrict U) = σ}

/-- Explicit set-comprehension definition of `orthogonalNondegenerateSubspaces`. -/
theorem orthogonalNondegenerateSubspaces_def (Q : QuadraticForm K V) (e : ℕ)
    (σ : Aschbacher.OrthogonalSign) :
    orthogonalNondegenerateSubspaces Q e σ = {U : Submodule K V | Module.finrank K U = e ∧
      (Q.restrict U).polarBilin.Nondegenerate ∧ orthogonalSign (Q.restrict U) = σ} := by rfl

/-- Membership characterization for `orthogonalNondegenerateSubspaces`. -/
@[simp, grind =] theorem mem_orthogonalNondegenerateSubspaces_iff {Q : QuadraticForm K V} {e : ℕ}
    {σ : Aschbacher.OrthogonalSign} {U : Submodule K V} :
    U ∈ orthogonalNondegenerateSubspaces Q e σ ↔ Module.finrank K U = e ∧
      (Q.restrict U).polarBilin.Nondegenerate ∧ orthogonalSign (Q.restrict U) = σ := by rfl

/-- Dimension projection for `U ∈ orthogonalNondegenerateSubspaces Q e σ`. -/
theorem finrank_of_mem_orthogonalNondegenerateSubspaces {Q : QuadraticForm K V} {e : ℕ}
    {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) : Module.finrank K U = e := hU.1

/-- Polar-nondegeneracy projection for `U ∈ orthogonalNondegenerateSubspaces Q e σ`. -/
theorem restrict_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces
    {Q : QuadraticForm K V} {e : ℕ} {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    (Q.restrict U).polarBilin.Nondegenerate := hU.2.1

/-- Sign projection for `U ∈ orthogonalNondegenerateSubspaces Q e σ`. -/
theorem orthogonalSign_of_mem_orthogonalNondegenerateSubspaces {Q : QuadraticForm K V} {e : ℕ}
    {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    orthogonalSign (Q.restrict U) = σ := hU.2.2

/-- Inclusion `orthogonalNondegenerateSubspaces Q e σ ⊆
orthogonalAllNondegenerateSubspaces Q e`. -/
theorem orthogonalNondegenerateSubspaces_subset_all (Q : QuadraticForm K V) (e : ℕ)
    (σ : Aschbacher.OrthogonalSign) :
    orthogonalNondegenerateSubspaces Q e σ ⊆ orthogonalAllNondegenerateSubspaces Q e :=
  fun _ hU ↦ ⟨hU.1, hU.2.1⟩

/-- Hyperbolic (`+`) and elliptic (`-`) nondegenerate `e`-subspaces are disjoint. -/
theorem disjoint_orthogonalNondegenerateSubspaces_plus_minus (Q : QuadraticForm K V) (e : ℕ) :
    Disjoint (orthogonalNondegenerateSubspaces Q e .plus)
      (orthogonalNondegenerateSubspaces Q e .minus) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by cases h1.2.2.symm.trans h2.2.2

/-- For even `e`, every polar-nondegenerate `e`-subspace has sign `.plus` or `.minus`. -/
theorem orthogonalAllNondegenerateSubspaces_eq_union (Q : QuadraticForm K V) {e : ℕ}
    (he : Even e) : orthogonalAllNondegenerateSubspaces Q e =
      orthogonalNondegenerateSubspaces Q e .plus ∪
        orthogonalNondegenerateSubspaces Q e .minus := by
  ext U; refine ⟨fun ⟨hd, hnd⟩ ↦ ?_, fun h ↦ h.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)⟩
  have hne : orthogonalSign (Q.restrict U) ≠ .zero :=
    mt orthogonalSign_eq_zero_iff.mp (hd ▸ Nat.not_odd_iff_even.mpr he)
  cases hs : orthogonalSign (Q.restrict U) <;>
    [exact absurd hs hne; exact .inl ⟨hd, hnd, hs⟩; exact .inr ⟨hd, hnd, hs⟩]
section FiniteDim
variable [FiniteDimensional K V]
/-- Every `U ∈ orthogonalNondegenerateSubspaces Q e σ` is complementary to `U^⊥`. -/
theorem isCompl_orthogonal_of_mem_orthogonalNondegenerateSubspaces (Q : QuadraticForm K V)
    {e : ℕ} {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    IsCompl U (LinearMap.BilinForm.orthogonal Q.polarBilin U) :=
  isCompl_orthogonal_of_polarBilin_nondegenerate Q U hU.2.1

/-- Dimension of `Q.polarBilin.orthogonal U` for `U ∈ orthogonalNondegenerateSubspaces Q e σ`. -/
theorem finrank_orthogonal_of_mem_orthogonalNondegenerateSubspaces (Q : QuadraticForm K V)
    {e : ℕ} {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    Module.finrank K (LinearMap.BilinForm.orthogonal Q.polarBilin U) =
      Module.finrank K V - e := by
  have h := Submodule.finrank_add_eq_of_isCompl
    (isCompl_orthogonal_of_mem_orthogonalNondegenerateSubspaces Q hU); rw [hU.1] at h; omega

/-- Nondegeneracy of `Q.polarBilin` restricted to `U^⊥` for `U ∈ ... Q e σ`. -/
theorem restrict_orthogonal_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {e : ℕ}
    {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin U)).polarBilin.Nondegenerate :=
  nondegenerate_polarBilin_restrict_orthogonal hQ U hU.2.1

/-- Orthogonal-complement sign formula: when `Even e` and `σ ≠ .zero`, `U^⊥` has sign
`σ.mul Q.orthogonalSign`. -/
theorem orthogonalSign_orthogonal_of_mem_orthogonalNondegenerateSubspaces [Finite K]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {e : ℕ} (he : Even e)
    {σ : Aschbacher.OrthogonalSign} (hσ : σ ≠ .zero) {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    orthogonalSign (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin U)) =
      σ.mul Q.orthogonalSign := by
  have hm := orthogonalSign_eq_mul_restrict_orthogonal hQ U hU.2.1 (.inl (hU.1.symm ▸ he))
  rw [hU.2.2] at hm; have hl := congrArg (Aschbacher.OrthogonalSign.mul σ) hm
  rwa [← Aschbacher.OrthogonalSign.mul_assoc,
    Aschbacher.OrthogonalSign.mul_self_eq_plus_of_ne_zero hσ,
    Aschbacher.OrthogonalSign.plus_mul, eq_comm] at hl

/-- Taking `Q.polarBilin.orthogonal` sends `orthogonalNondegenerateSubspaces Q e σ` into
`orthogonalNondegenerateSubspaces Q (finrank K V - e) (σ.mul Q.orthogonalSign)`. -/
theorem orthogonal_mem_orthogonalNondegenerateSubspaces [Finite K]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {e : ℕ} (he : Even e)
    {σ : Aschbacher.OrthogonalSign} (hσ : σ ≠ .zero) {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    LinearMap.BilinForm.orthogonal Q.polarBilin U ∈
      orthogonalNondegenerateSubspaces Q (Module.finrank K V - e) (σ.mul Q.orthogonalSign) :=
  ⟨finrank_orthogonal_of_mem_orthogonalNondegenerateSubspaces Q hU,
    restrict_orthogonal_polarBilin_nondegenerate_of_mem_orthogonalNondegenerateSubspaces hQ hU,
    orthogonalSign_orthogonal_of_mem_orthogonalNondegenerateSubspaces hQ he hσ hU⟩
end FiniteDim
end Subspaces

section Bridges
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
/-- Canonical equivalence `Aschbacher.orthogonalSubgroup Q ≃* TauCeti.QuadraticMap.orthogonalGroup
Q`. -/
def orthogonalSubgroupEquivTauCeti (Q : QuadraticForm R V) :
    Aschbacher.orthogonalSubgroup Q ≃* TauCeti.QuadraticMap.orthogonalGroup Q :=
  ⟨⟨fun g ↦ ⟨g.1, QuadraticMap.mem_orthogonalGroup_iff.mpr
      ((Aschbacher.mem_orthogonalSubgroup_iff Q).mp g.2)⟩,
    fun g ↦ ⟨g.1, (Aschbacher.mem_orthogonalSubgroup_iff Q).mpr
      (QuadraticMap.mem_orthogonalGroup_iff.mp g.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

/-- Underlying linear equivalence of `orthogonalSubgroupEquivTauCeti Q g`. -/
@[simp, grind =] theorem coe_orthogonalSubgroupEquivTauCeti (Q : QuadraticForm R V)
    (g : Aschbacher.orthogonalSubgroup Q) : ((orthogonalSubgroupEquivTauCeti Q g :
      TauCeti.QuadraticMap.orthogonalGroup Q) : V ≃ₗ[R] V) = (g : V ≃ₗ[R] V) := by rfl

/-- Underlying linear equivalence of `(orthogonalSubgroupEquivTauCeti Q).symm g`. -/
@[simp, grind =] theorem coe_orthogonalSubgroupEquivTauCeti_symm (Q : QuadraticForm R V)
    (g : TauCeti.QuadraticMap.orthogonalGroup Q) : (((orthogonalSubgroupEquivTauCeti Q).symm g :
      Aschbacher.orthogonalSubgroup Q) : V ≃ₗ[R] V) = (g : V ≃ₗ[R] V) := by rfl

/-- Membership equivalence between `Aschbacher.orthogonalSubgroup Q` and `orthogonalGroup Q`. -/
theorem mem_orthogonalSubgroup_iff_mem_tauCeti (Q : QuadraticForm R V) {g : V ≃ₗ[R] V} :
    g ∈ Aschbacher.orthogonalSubgroup Q ↔ g ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
  rw [Aschbacher.mem_orthogonalSubgroup_iff, TauCeti.QuadraticMap.mem_orthogonalGroup_iff]

/-- Equality `Aschbacher.orthogonalSubgroup Q = TauCeti.QuadraticMap.orthogonalGroup Q`. -/
theorem orthogonalSubgroup_eq_tauCeti (Q : QuadraticForm R V) :
    Aschbacher.orthogonalSubgroup Q = TauCeti.QuadraticMap.orthogonalGroup Q :=
  SetLike.ext fun _ ↦ mem_orthogonalSubgroup_iff_mem_tauCeti Q

/-- Definitional identification `Aschbacher.omegaSubgroup Q = commutator
(Aschbacher.orthogonalSubgroup Q)`. -/
theorem omegaSubgroup_eq_commutator (Q : QuadraticForm R V) :
    Aschbacher.omegaSubgroup Q = commutator (Aschbacher.orthogonalSubgroup Q) := by rfl

/-- Membership characterization for `Aschbacher.omegaSubgroup Q`. -/
@[simp, grind =] theorem omegaSubgroup_eq_commutator_apply (Q : QuadraticForm R V)
    (g : Aschbacher.orthogonalSubgroup Q) :
    g ∈ Aschbacher.omegaSubgroup Q ↔ g ∈ commutator (Aschbacher.orthogonalSubgroup Q) := by rfl

/-- Transporting `Aschbacher.omegaSubgroup Q` along `orthogonalSubgroupEquivTauCeti Q`. -/
theorem map_omegaSubgroup_equiv_tauCeti (Q : QuadraticForm R V) :
    (Aschbacher.omegaSubgroup Q).map (orthogonalSubgroupEquivTauCeti Q).toMonoidHom =
      commutator (TauCeti.QuadraticMap.orthogonalGroup Q) := by
  rw [omegaSubgroup_eq_commutator, commutator_def, commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ (orthogonalSubgroupEquivTauCeti Q).surjective]

/-- `Aschbacher.omegaSubgroup Q` is normal in `Aschbacher.orthogonalSubgroup Q`. -/
theorem omegaSubgroup_normal (Q : QuadraticForm R V) :
    (Aschbacher.omegaSubgroup Q).Normal := Subgroup.commutator_normal ⊤ ⊤
end Bridges

section SubspaceActions
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private noncomputable def isometryEquivRestrictOfMap {Q : QuadraticForm K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ Aschbacher.orthogonalSubgroup Q) (U : Submodule K V) :
    (Q.restrict U).IsometryEquiv (Q.restrict (U.map g.toLinearMap)) :=
  ⟨g.submoduleMap U, fun u ↦ (Aschbacher.mem_orthogonalSubgroup_iff Q).mp hg u.1⟩

private lemma polarBilin_nondegenerate_of_equiv {W : Type*} [AddCommGroup W] [Module K W]
    {Q₁ : QuadraticForm K V} {Q₂ : QuadraticForm K W} (h₁ : Q₁.polarBilin.Nondegenerate)
    (e : Q₁.IsometryEquiv Q₂) : Q₂.polarBilin.Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (QuadraticMap.isSymm_polarBilin Q₂).isRefl
    ).mpr fun x hx ↦ e.symm.injective <| (map_zero e.symm).symm ▸ h₁.1 (e.symm x) fun y ↦ by
      have h0 := hx (e y); rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        ← e.apply_symm_apply x, ← map_add, e.map_app, e.map_app, e.map_app] at h0

/-- An orthogonal automorphism maps `orthogonalAllNondegenerateSubspaces Q e` to itself. -/
theorem map_mem_orthogonalAllNondegenerateSubspaces_of_mem_orthogonalSubgroup
    {Q : QuadraticForm K V} {g : V ≃ₗ[K] V} (hg : g ∈ Aschbacher.orthogonalSubgroup Q) {e : ℕ}
    {U : Submodule K V} (hU : U ∈ orthogonalAllNondegenerateSubspaces Q e) :
    U.map g.toLinearMap ∈ orthogonalAllNondegenerateSubspaces Q e :=
  let eU := isometryEquivRestrictOfMap hg U
  ⟨eU.toLinearEquiv.finrank_eq.symm.trans hU.1, polarBilin_nondegenerate_of_equiv hU.2 eU⟩

/-- An orthogonal automorphism maps `orthogonalNondegenerateSubspaces Q e σ` to itself. -/
theorem map_mem_orthogonalNondegenerateSubspaces_of_mem_orthogonalSubgroup
    {Q : QuadraticForm K V} {g : V ≃ₗ[K] V} (hg : g ∈ Aschbacher.orthogonalSubgroup Q) {e : ℕ}
    {σ : Aschbacher.OrthogonalSign} {U : Submodule K V}
    (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    U.map g.toLinearMap ∈ orthogonalNondegenerateSubspaces Q e σ :=
  let eU := isometryEquivRestrictOfMap hg U
  ⟨eU.toLinearEquiv.finrank_eq.symm.trans hU.1, polarBilin_nondegenerate_of_equiv hU.2.1 eU,
    (orthogonalSign_congr eU).symm.trans hU.2.2⟩

/-- Elements of `Aschbacher.omegaSubgroup Q` preserve `orthogonalNondegenerateSubspaces Q e σ`. -/
theorem map_mem_orthogonalNondegenerateSubspaces_of_mem_omegaSubgroup
    {Q : QuadraticForm K V} {g : Aschbacher.orthogonalSubgroup Q}
    (_hg : g ∈ Aschbacher.omegaSubgroup Q) {e : ℕ} {σ : Aschbacher.OrthogonalSign}
    {U : Submodule K V} (hU : U ∈ orthogonalNondegenerateSubspaces Q e σ) :
    U.map (g : V ≃ₗ[K] V).toLinearMap ∈ orthogonalNondegenerateSubspaces Q e σ :=
  map_mem_orthogonalNondegenerateSubspaces_of_mem_orthogonalSubgroup g.2 hU

/-- Canonical action of `Aschbacher.orthogonalSubgroup Q` on
`orthogonalNondegenerateSubspaces Q e σ`. -/
scoped instance instMulActionOrthogonalSubgroupNondegenerateSubspaces (Q : QuadraticForm K V)
    (e : ℕ) (σ : Aschbacher.OrthogonalSign) :
    MulAction (Aschbacher.orthogonalSubgroup Q) (orthogonalNondegenerateSubspaces Q e σ) where
  smul g U := ⟨U.1.map (g : V ≃ₗ[K] V).toLinearMap,
    map_mem_orthogonalNondegenerateSubspaces_of_mem_orthogonalSubgroup g.2 U.2⟩
  one_smul U := Subtype.ext (Submodule.map_id U.1)
  mul_smul _ _ U := Subtype.ext (Submodule.map_comp _ _ U.1)
open scoped QuadraticForm
/-- Coercion formula for the action of `Aschbacher.orthogonalSubgroup Q` on
`orthogonalNondegenerateSubspaces Q e σ`. -/
@[simp] theorem smul_coe_orthogonalSubgroup {Q : QuadraticForm K V} {e : ℕ}
    {σ : Aschbacher.OrthogonalSign} (g : Aschbacher.orthogonalSubgroup Q)
    (U : orthogonalNondegenerateSubspaces Q e σ) : ((g • U :
      orthogonalNondegenerateSubspaces Q e σ) : Submodule K V) =
      U.1.map (g : V ≃ₗ[K] V).toLinearMap := by rfl
end SubspaceActions

section Stabilizer
open Aschbacher TauCeti.QuadraticMap
open LinearMap (BilinForm)
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- The setwise stabilizer in `Aschbacher.orthogonalSubgroup Q` of a subspace `U ≤ V`. -/
def orthogonalSubspaceStabilizer (Q : QuadraticForm K V) (U : Submodule K V) :
    Subgroup (Aschbacher.orthogonalSubgroup Q) where
  carrier := {g | U.map (g : V ≃ₗ[K] V).toLinearMap = U}; one_mem' := Submodule.map_id U
  mul_mem' h₁ h₂ := (Submodule.map_comp _ _ U).trans (by rw [h₂, h₁])
  inv_mem' {g} hg := (congrArg (Submodule.map (g : V ≃ₗ[K] V).symm.toLinearMap) hg).symm.trans
    (Submodule.ext fun _ ↦ by simp)

/-- Definitional characterization of `orthogonalSubspaceStabilizer`. -/
theorem orthogonalSubspaceStabilizer_def (Q : QuadraticForm K V) (U : Submodule K V) :
    (orthogonalSubspaceStabilizer Q U : Set (Aschbacher.orthogonalSubgroup Q)) =
      {g : Aschbacher.orthogonalSubgroup Q | U.map (g : V ≃ₗ[K] V).toLinearMap = U} := by rfl

/-- Membership characterization for `orthogonalSubspaceStabilizer`. -/
@[simp, grind =] theorem mem_orthogonalSubspaceStabilizer_iff {Q : QuadraticForm K V}
    {U : Submodule K V} {g : Aschbacher.orthogonalSubgroup Q} :
    g ∈ orthogonalSubspaceStabilizer Q U ↔ U.map (g : V ≃ₗ[K] V).toLinearMap = U := by rfl

/-- Pullback identity for `orthogonalSubspaceStabilizer Q U`. -/
theorem orthogonalSubspaceStabilizer_eq_subgroupOf_linearSubspaceStabilizer
    (Q : QuadraticForm K V) (U : Submodule K V) : orthogonalSubspaceStabilizer Q U =
      (BilinForm.linearSubspaceStabilizer U).subgroupOf (Aschbacher.orthogonalSubgroup Q) := by
  ext g; simp [Subgroup.mem_subgroupOf]

private lemma polarBilin_apply_of_mem_orthogonalSubgroup {Q : QuadraticForm K V} {g : V ≃ₗ[K] V}
    (hg : g ∈ orthogonalSubgroup Q) (x y : V) : Q.polarBilin (g x) (g y) = Q.polarBilin x y := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add,
    (mem_orthogonalSubgroup_iff Q).mp hg]

/-- Any `g ∈ Aschbacher.orthogonalSubgroup Q` stabilizing `U` also stabilizes
`Q.polarBilin.orthogonal U` (in every characteristic). -/
theorem map_orthogonal_of_mem_orthogonalSubspaceStabilizer {Q : QuadraticForm K V}
    {U : Submodule K V} {g : Aschbacher.orthogonalSubgroup Q}
    (hg : g ∈ orthogonalSubspaceStabilizer Q U) :
    (BilinForm.orthogonal Q.polarBilin U).map (g : V ≃ₗ[K] V).toLinearMap =
      BilinForm.orthogonal Q.polarBilin U := by
  have hle {k : orthogonalSubgroup Q} (hk : k ∈ orthogonalSubspaceStabilizer Q U) :
      (BilinForm.orthogonal Q.polarBilin U).map (k : V ≃ₗ[K] V).toLinearMap ≤
        BilinForm.orthogonal Q.polarBilin U := fun _ ⟨w, hw, hy⟩ ↦
    BilinForm.mem_orthogonal_iff.mpr fun u hu ↦ by
      obtain ⟨u₀, hu₀, h⟩ :=
        Submodule.mem_map.mp ((mem_orthogonalSubspaceStabilizer_iff.mp hk).symm ▸ hu)
      exact hy ▸ h ▸ (polarBilin_apply_of_mem_orthogonalSubgroup k.2 u₀ w).trans
        (BilinForm.mem_orthogonal_iff.mp hw u₀ hu₀)
  exact le_antisymm (hle hg) fun w hw ↦ ⟨(g : V ≃ₗ[K] V).symm w,
    hle (inv_mem hg) (Submodule.mem_map_of_mem hw), (g : V ≃ₗ[K] V).apply_symm_apply w⟩

/-- Under `IsCompl U (Q.polarBilin.orthogonal U)`, `g` stabilizes `U` iff it maps `U` into `U`
and `U^⊥` into `U^⊥`. -/
theorem mem_orthogonalSubspaceStabilizer_iff_forall_mem_of_isCompl {Q : QuadraticForm K V}
    {U : Submodule K V} (hcompl : IsCompl U (BilinForm.orthogonal Q.polarBilin U))
    {g : Aschbacher.orthogonalSubgroup Q} : g ∈ orthogonalSubspaceStabilizer Q U ↔
      (∀ x ∈ U, (g : V ≃ₗ[K] V) x ∈ U) ∧ (∀ y ∈ BilinForm.orthogonal Q.polarBilin U,
        (g : V ≃ₗ[K] V) y ∈ BilinForm.orthogonal Q.polarBilin U) := by
  refine ⟨fun hg ↦ ⟨fun x hx ↦ mem_orthogonalSubspaceStabilizer_iff.mp hg ▸
      Submodule.mem_map_of_mem hx, fun y hy ↦ map_orthogonal_of_mem_orthogonalSubspaceStabilizer
      hg ▸ Submodule.mem_map_of_mem hy⟩,
    fun ⟨hU, hW⟩ ↦ le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hU x hx) fun u hu ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ Submodule.mem_top : (g : V ≃ₗ[K] V).symm u ∈ U ⊔ _)
  have hgu : (g : V ≃ₗ[K] V) x + (g : V ≃ₗ[K] V) y = u := by
    rw [← LinearEquiv.map_add, hxy, (g : V ≃ₗ[K] V).apply_symm_apply]
  have hy0 : (g : V ≃ₗ[K] V) y = 0 := hcompl.disjoint.le_bot
    ⟨by rw [eq_sub_of_add_eq' hgu]; exact U.sub_mem hu (hU x hx), hW y hy⟩
  exact ⟨x, hx, by simpa [hy0] using hgu⟩

private def restrictEquivOfMapEq {U : Submodule K V} (g : V ≃ₗ[K] V)
    (hmap : U.map g.toLinearMap = U) : U ≃ₗ[K] U := g.ofSubmodules U U hmap

private lemma restrictEquivOfMapEq_mem_orthogonalSubgroup {Q : QuadraticForm K V}
    {U : Submodule K V} {g : V ≃ₗ[K] V} (hg : g ∈ orthogonalSubgroup Q)
    (hmap : U.map g.toLinearMap = U) :
    restrictEquivOfMapEq g hmap ∈ orthogonalSubgroup (Q.restrict U) :=
  (mem_orthogonalSubgroup_iff _).mpr fun x ↦ (mem_orthogonalSubgroup_iff Q).mp hg x.1

/-- Restriction homomorphism from `orthogonalSubspaceStabilizer Q U` to `O(Q|_U)`. -/
def orthogonalStabilizerRestrictHom (Q : QuadraticForm K V) (U : Submodule K V) :
    orthogonalSubspaceStabilizer Q U →* Aschbacher.orthogonalSubgroup (Q.restrict U) where
  toFun g := ⟨restrictEquivOfMapEq (g.1 : V ≃ₗ[K] V) g.2,
    restrictEquivOfMapEq_mem_orthogonalSubgroup g.1.2 g.2⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)

/-- Evaluating `orthogonalStabilizerRestrictHom` recovers the ambient action of `g` on `U`. -/
@[simp] theorem coe_orthogonalStabilizerRestrictHom_apply (Q : QuadraticForm K V)
    (U : Submodule K V) (g : orthogonalSubspaceStabilizer Q U) (x : U) :
    ((orthogonalStabilizerRestrictHom Q U g : U ≃ₗ[K] U) x : V) =
      ((g : Aschbacher.orthogonalSubgroup Q) : V ≃ₗ[K] V) x.1 := by rfl

private noncomputable def orthogonalProdOrthogonalGroup {Q : QuadraticForm K V}
    {U : Submodule K V} (hcompl : IsCompl U (BilinForm.orthogonal Q.polarBilin U))
    (gh : orthogonalSubgroup (Q.restrict U) ×
      orthogonalSubgroup (Q.restrict (BilinForm.orthogonal Q.polarBilin U))) :
    orthogonalSubgroup Q := (orthogonalSubgroupEquivTauCeti Q).symm
  ((QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q U hcompl).orthogonalGroupCongr
    (QuadraticMap.orthogonalGroupProd _ _ (orthogonalSubgroupEquivTauCeti _ gh.1,
      orthogonalSubgroupEquivTauCeti _ gh.2)))

private lemma orthogonalProdOrthogonalGroup_apply_add {Q : QuadraticForm K V}
    {U : Submodule K V} (hcompl : IsCompl U (BilinForm.orthogonal Q.polarBilin U))
    (gh : orthogonalSubgroup (Q.restrict U) ×
      orthogonalSubgroup (Q.restrict (BilinForm.orthogonal Q.polarBilin U)))
    (u : U) (w : BilinForm.orthogonal Q.polarBilin U) :
    ((orthogonalProdOrthogonalGroup hcompl gh : orthogonalSubgroup Q) : V ≃ₗ[K] V)
        ((u : V) + (w : V)) = ((gh.1 : U ≃ₗ[K] U) u : V) + ((gh.2 :
      BilinForm.orthogonal Q.polarBilin U ≃ₗ[K] BilinForm.orthogonal Q.polarBilin U) w : V) := by
  rw [orthogonalProdOrthogonalGroup, coe_orthogonalSubgroupEquivTauCeti_symm,
    (QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_apply Q U hcompl (u, w)).symm,
    QuadraticMap.IsometryEquiv.coe_orthogonalGroupCongr_apply]
  simp [QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_apply,
    QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_symm_apply]

/-- Product decomposition `[KL Lem 2.1.5(v)]` assuming `IsCompl U (Q.polarBilin.orthogonal U)`:
`stab U ≃* O(Q|_U) × O(Q|_{U^⊥})`. -/
noncomputable def orthogonalStabilizerMulEquivOfIsCompl (Q : QuadraticForm K V)
    {U : Submodule K V} (hcompl : IsCompl U (BilinForm.orthogonal Q.polarBilin U)) :
    orthogonalSubspaceStabilizer Q U ≃* Aschbacher.orthogonalSubgroup (Q.restrict U) ×
      Aschbacher.orthogonalSubgroup (Q.restrict (BilinForm.orthogonal Q.polarBilin U)) where
  toFun g := let h := map_orthogonal_of_mem_orthogonalSubspaceStabilizer g.2
    (orthogonalStabilizerRestrictHom Q U g, ⟨restrictEquivOfMapEq (g.1 : V ≃ₗ[K] V) h,
      restrictEquivOfMapEq_mem_orthogonalSubgroup g.1.2 h⟩)
  invFun gh := ⟨orthogonalProdOrthogonalGroup hcompl gh,
    (mem_orthogonalSubspaceStabilizer_iff_forall_mem_of_isCompl hcompl).mpr ⟨fun x hx ↦ by
      have h := orthogonalProdOrthogonalGroup_apply_add hcompl gh ⟨x, hx⟩ 0
      simp only [ZeroMemClass.coe_zero, map_zero, add_zero] at h
      exact h ▸ (gh.1.1 ⟨x, hx⟩).2, fun y hy ↦ by
      have h := orthogonalProdOrthogonalGroup_apply_add hcompl gh 0 ⟨y, hy⟩
      simp only [ZeroMemClass.coe_zero, map_zero, zero_add] at h
      exact h ▸ (gh.2.1 ⟨y, hy⟩).2⟩⟩
  left_inv g := Subtype.ext (Subtype.ext (LinearEquiv.ext fun x ↦ by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (hcompl.sup_eq_top ▸ Submodule.mem_top : x ∈ U ⊔ _)
    rw [orthogonalProdOrthogonalGroup_apply_add hcompl _ ⟨u, hu⟩ ⟨w, hw⟩,
      LinearEquiv.map_add]; rfl))
  right_inv gh := Prod.ext
    (Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext
      (by simpa using orthogonalProdOrthogonalGroup_apply_add hcompl gh _ 0)))
    (Subtype.ext (LinearEquiv.ext fun w ↦ Subtype.ext <| by
      simpa [restrictEquivOfMapEq] using orthogonalProdOrthogonalGroup_apply_add hcompl gh 0 w))
  map_mul' _ _ := Prod.ext (Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl))
    (Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl))

/-- First projection of `orthogonalStabilizerMulEquivOfIsCompl` equals
`orthogonalStabilizerRestrictHom`. -/
@[simp] theorem orthogonalStabilizerMulEquivOfIsCompl_apply_fst (Q : QuadraticForm K V)
    {U : Submodule K V} (hcompl : IsCompl U (BilinForm.orthogonal Q.polarBilin U))
    (g : orthogonalSubspaceStabilizer Q U) :
    (orthogonalStabilizerMulEquivOfIsCompl Q hcompl g).1 =
      orthogonalStabilizerRestrictHom Q U g := by rfl

/-- Product decomposition `[KL Lem 2.1.5(v)]` for any polar-nondegenerate subspace `U ≤ V`
(valid in every characteristic): `stab U ≃* O(Q|_U) × O(Q|_{U^⊥})`. -/
noncomputable def orthogonalStabilizerMulEquiv [FiniteDimensional K V] (Q : QuadraticForm K V)
    {U : Submodule K V} (hU : (Q.restrict U).polarBilin.Nondegenerate) :
    orthogonalSubspaceStabilizer Q U ≃* Aschbacher.orthogonalSubgroup (Q.restrict U) ×
      Aschbacher.orthogonalSubgroup (Q.restrict (BilinForm.orthogonal Q.polarBilin U)) :=
  orthogonalStabilizerMulEquivOfIsCompl Q (isCompl_orthogonal_of_polarBilin_nondegenerate Q U hU)

/-- First projection of `orthogonalStabilizerMulEquiv` equals
`orthogonalStabilizerRestrictHom`. -/
@[simp] theorem orthogonalStabilizerMulEquiv_apply_fst [FiniteDimensional K V]
    (Q : QuadraticForm K V) {U : Submodule K V} (hU : (Q.restrict U).polarBilin.Nondegenerate)
    (g : orthogonalSubspaceStabilizer Q U) :
    (orthogonalStabilizerMulEquiv Q hU g).1 = orthogonalStabilizerRestrictHom Q U g := by rfl

/-- Ambient action of `(orthogonalStabilizerMulEquiv Q hU g).2` on `Q.polarBilin.orthogonal U`. -/
@[simp] theorem coe_orthogonalStabilizerMulEquiv_apply_snd [FiniteDimensional K V]
    (Q : QuadraticForm K V) {U : Submodule K V} (hU : (Q.restrict U).polarBilin.Nondegenerate)
    (g : orthogonalSubspaceStabilizer Q U) (w : BilinForm.orthogonal Q.polarBilin U) :
    (((orthogonalStabilizerMulEquiv Q hU g).2 : BilinForm.orthogonal Q.polarBilin U ≃ₗ[K]
      BilinForm.orthogonal Q.polarBilin U) w : V) =
      ((g : Aschbacher.orthogonalSubgroup Q) : V ≃ₗ[K] V) w.1 := by rfl

/-- Surjectivity of restriction `orthogonalSubspaceStabilizer Q U →* O(Q|_U)` for
polar-nondegenerate `U`. -/
theorem orthogonalStabilizerRestrictHom_surjective [FiniteDimensional K V] {Q : QuadraticForm K V}
    {U : Submodule K V} (hU : (Q.restrict U).polarBilin.Nondegenerate) :
    Function.Surjective (orthogonalStabilizerRestrictHom Q U) := fun h ↦
  ⟨(orthogonalStabilizerMulEquiv Q hU).symm (h, 1), by
    rw [← orthogonalStabilizerMulEquiv_apply_fst Q hU, MulEquiv.apply_symm_apply]⟩

private lemma reflectionOrthogonal_mem_stabilizer_of_mem {Q : QuadraticForm K V}
    {U : Submodule K V} {u : V} (hu : u ∈ U) [Invertible (Q u)] :
    (orthogonalSubgroupEquivTauCeti Q).symm (reflectionOrthogonal Q u) ∈
      orthogonalSubspaceStabilizer Q U := by
  rw [mem_orthogonalSubspaceStabilizer_iff, coe_orthogonalSubgroupEquivTauCeti_symm,
    coe_reflectionOrthogonal]
  have hr (x : V) (hx : x ∈ U) : reflection Q u x ∈ U :=
    reflection_apply Q u x ▸ U.sub_mem hx (U.smul_mem _ hu)
  exact le_antisymm (fun _ ⟨x, hx, h⟩ ↦ h ▸ hr x hx) fun x hx ↦ ⟨reflection Q u x, hr x hx,
    by change (reflection Q u * reflection Q u) x = x; rw [reflection_mul_self]; rfl⟩
end Stabilizer

/-! ### 2. Cartan--Dieudonné characterization of `Ω(Q)` and `[KL Lem 4.1.1(iv,v)]` -/

section CommonHelpers
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
private lemma two_ne_zero_of_odd_polar' [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (hodd : Odd (Module.finrank K V)) : (2 : K) ≠ 0 := fun h0 ↦
  let _ : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h0
  Nat.not_odd_iff_even.mpr (even_finrank_of_polarBilin_nondegenerate hQ) hodd

private lemma polar_self_eq_zero_of_eq_zero {Q : QuadraticForm K V} {v : V} (hv : Q v = 0) :
    Q.polarBilin v v = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hv, smul_zero]

private lemma quad_add_smul_of_eq_zero (Q : QuadraticForm K V) {v : V} (hv : Q v = 0) (u : V)
    (c : K) : Q (u + c • v) = Q u + c * Q.polarBilin u v := by
  rw [QuadraticMap.map_add Q, Q.map_smul, smul_eq_mul, hv, mul_zero, add_zero,
    QuadraticMap.polar_smul_right, smul_eq_mul, QuadraticMap.polarBilin_apply_apply]

private lemma quad_sub_smul_of_eq_zero (Q : QuadraticForm K V) {v : V} (hv : Q v = 0) (u : V)
    (c : K) : Q (u - c • v) = Q u - c * Q.polarBilin u v := by
  rw [sub_eq_add_neg, ← neg_smul, quad_add_smul_of_eq_zero Q hv, neg_mul, ← sub_eq_add_neg]

private lemma exists_hyperbolicPartner {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {v : V} (hv0 : v ≠ 0) (hQv : Q v = 0) : ∃ w : V, Q w = 0 ∧ Q.polarBilin v w = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : V, Q.polarBilin v u ≠ 0 := by
    by_contra h; exact hv0 (hQ.1 v fun u ↦ Classical.not_not.mp fun h0 ↦ h ⟨u, h0⟩)
  let u' := (Q.polarBilin v u)⁻¹ • u
  have hvu : Q.polarBilin v u' = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
  exact ⟨u' - Q u' • v,
    by rw [quad_sub_smul_of_eq_zero Q hQv, (QuadraticMap.isSymm_polarBilin Q).eq _ v, hvu]; ring,
    by rw [map_sub, hvu, map_smul, smul_eq_mul, polar_self_eq_zero_of_eq_zero hQv, mul_zero,
      sub_zero]⟩
end CommonHelpers
section OmegaCharacterization
open Aschbacher TauCeti.QuadraticMap CliffordAlgebra
open LinearMap (BilinForm)
variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
omit [Finite K] [FiniteDimensional K V] in
private lemma memOmegaMap {Q : QuadraticForm K V} (g : orthogonalSubgroup Q) :
    g ∈ omegaSubgroup Q ↔ orthogonalSubgroupEquivTauCeti Q g ∈
      (omegaSubgroup Q).map (orthogonalSubgroupEquivTauCeti Q).toMonoidHom :=
  ⟨fun h ↦ ⟨g, h, rfl⟩, fun ⟨_, h, e⟩ ↦ (orthogonalSubgroupEquivTauCeti Q).injective e ▸ h⟩

/-- **Reflection conjugation and commutator trick**: if `Q v = c ^ 2 * Q w` with `Q v` and `Q w`
invertible, then `r_v * r_w` lies in `[O(Q), O(Q)]`. -/
theorem reflectionOrthogonal_mul_mem_commutator_of_sq_mul {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {v w : V} {c : K} (hc : Q v = c ^ 2 * Q w)
    [Invertible (Q v)] [Invertible (Q w)] :
    reflectionOrthogonal Q v * reflectionOrthogonal Q w ∈ commutator (orthogonalGroup Q) := by
  have hv := Invertible.ne_zero (Q v)
  have hQcw : Q v = Q (c • w) := by rw [Q.map_smul, smul_eq_mul, ← pow_two, hc]
  let _ : Invertible (Q (c • w)) := invertibleOfNonzero (hQcw ▸ hv)
  obtain ⟨f, hf⟩ := exists_isometryEquiv_apply_eq_of_map_eq_of_finite hQ hQcw hv
  let f' := (orthogonalGroupEquivIsometryEquiv Q).symm f
  have hf' : (f' : V ≃ₗ[K] V) v = c • w :=
    (congrFun (coe_orthogonalGroupEquivIsometryEquiv_symm Q f) v).trans hf
  let _ : Invertible (Q ((f' : V ≃ₗ[K] V) v)) := invertibleOfNonzero (by rwa [hf', ← hQcw])
  have hsmul : reflectionOrthogonal Q ((f' : V ≃ₗ[K] V) v) = reflectionOrthogonal Q w :=
    Subtype.ext <| LinearEquiv.ext fun y ↦ by
      have h := congrArg (fun g : orthogonalGroup Q ↦ (g : V ≃ₗ[K] V) y)
        (reflectionOrthogonal_smul_eq Q w c)
      simp only [coe_reflectionOrthogonal, reflection_apply, invOf_eq_inv] at h ⊢; rwa [hf']
  rw [show reflectionOrthogonal Q v * reflectionOrthogonal Q w = reflectionOrthogonal Q v * f' *
      (reflectionOrthogonal Q v)⁻¹ * f'⁻¹ by
    rw [← hsmul, ← mul_reflectionOrthogonal_mul_inv Q f' v, reflectionOrthogonal_inv]; group,
    commutator_eq_closure]
  exact Subgroup.subset_closure ⟨reflectionOrthogonal Q v, f', rfl⟩

/-- Subgroup form of the reflection commutator trick inside `Aschbacher.omegaSubgroup Q`. -/
theorem reflectionOrthogonal_mul_mem_omegaSubgroup_of_sq_mul {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {v w : V} {c : K} (hc : Q v = c ^ 2 * Q w)
    [Invertible (Q v)] [Invertible (Q w)] : (orthogonalSubgroupEquivTauCeti Q).symm
      (reflectionOrthogonal Q v * reflectionOrthogonal Q w) ∈ Aschbacher.omegaSubgroup Q :=
  (memOmegaMap _).mpr <| by
    rw [map_omegaSubgroup_equiv_tauCeti, MulEquiv.apply_symm_apply]
    exact reflectionOrthogonal_mul_mem_commutator_of_sq_mul hQ hc

private lemma exNonsq [Invertible (2 : K)] : ∃ δ : Kˣ, ¬ IsSquare (δ : K) := by
  have _ : Nontrivial (Kˣ ⧸ Subgroup.square Kˣ) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [natCard_multiplicativeSquareClassGroup_of_finite]; decide)
  obtain ⟨δ, hδ⟩ := squareClassHom_surjective (K := K) (exists_ne (1 : _)).choose
  exact ⟨δ, fun hs ↦ (exists_ne (1 : Kˣ ⧸ Subgroup.square Kˣ)).choose_spec <|
    hδ ▸ (squareClassHom_eq_one_iff δ).mpr (Units.isSquare_coe_iff.mp hs)⟩

private lemma sqClassDich [Invertible (2 : K)] {δ : Kˣ} (hδ : ¬ IsSquare (δ : K)) (u : Kˣ) :
    squareClassHom u = 1 ∨ squareClassHom u = squareClassHom δ := by
  classical
  by_cases hu : IsSquare (u : K)
  · exact .inl ((squareClassHom_eq_one_iff u).mpr (Units.isSquare_coe_iff.mp hu))
  · right; by_contra hne; let _ := Fintype.ofFinite (Kˣ ⧸ Subgroup.square Kˣ)
    have hn (x : Kˣ) (hx : ¬ IsSquare (x : K)) : squareClassHom x ≠ 1 :=
      (squareClassHom_eq_one_iff x).not.mpr (mt Units.isSquare_coe_iff.mpr hx)
    have hle := Finset.card_le_univ ({1, squareClassHom δ, squareClassHom u} : Finset _)
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm (hn δ hδ), Ne.symm (hn u hu)]),
      Finset.card_insert_of_notMem (by simpa using Ne.symm hne), Finset.card_singleton,
      ← Nat.card_eq_fintype_card, natCard_multiplicativeSquareClassGroup_of_finite] at hle; omega

private lemma fourLeCardC2 [CharP K 2] (hcard : 3 ≤ Nat.card K) : 4 ≤ Nat.card K := by
  let _ := Fintype.ofFinite K; let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, _, hn⟩ := FiniteField.card (K := K) 2; rw [Nat.card_eq_fintype_card, hn] at hcard ⊢
  rcases Nat.lt_or_ge (n : ℕ) 2 with h | h
  · have := n.pos; simp [show (n : ℕ) = 1 by omega] at hcard
  · exact Nat.pow_le_pow_right zero_lt_two h

private lemma exApplyEq {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {Q' : QuadraticForm K W} (hQ' : Q'.polarBilin.Nondegenerate) (hdim : 2 ≤ Module.finrank K W)
    {c : K} (hc : c ≠ 0) : ∃ w : W, Q' w = c := by
  rcases Nat.even_or_odd (Module.finrank K W) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hq2 : (2 : ℤ) ≤ Nat.card K := by exact_mod_cast Finite.one_lt_card (α := K)
    obtain ⟨⟨w, hw⟩⟩ := (Nat.card_pos_iff.mp (by
      exact_mod_cast (by
        rw [natCard_preimage_ne_zero_even_int hQ' (by omega : 1 ≤ m) (by omega) hc]
        nlinarith [pow_lt_pow_right₀ (by omega : (1 : ℤ) < Nat.card K)
          (by omega : m - 1 < 2 * m - 1),
          (by cases Q'.orthogonalSign <;> simp : Q'.orthogonalSign.intVal ≤ 1),
          pow_nonneg (by omega : (0 : ℤ) ≤ Nat.card K) (m - 1)] :
        (0 : ℤ) < Nat.card {v : W // Q' v = c}) : 0 < Nat.card {v : W // Q' v = c})).1
    exact ⟨w, hw⟩
  · let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_odd_polar' hQ' ⟨m, hm⟩)
    let _ : Finite W := Module.finite_of_finite K
    have _ : Nontrivial {v : W // Q' v = 0} := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [natCard_preimage_zero_odd hQ' hm]; exact one_lt_pow₀ Finite.one_lt_card (by omega))
    obtain ⟨⟨e, he0⟩, hne⟩ := exists_ne (⟨0, map_zero Q'⟩ : {v : W // Q' v = 0})
    obtain ⟨w, hw0, hew⟩ := exists_hyperbolicPartner hQ' (fun h ↦ hne (Subtype.ext h)) he0
    exact ⟨w + c • e, by rw [quad_add_smul_of_eq_zero Q' he0, hw0,
      (QuadraticMap.isSymm_polarBilin Q').eq w e, hew, zero_add, mul_one]⟩

omit [Finite K] in
private lemma neg1Ne1 [Invertible (2 : K)] : (-1 : Kˣ) ≠ 1 := fun h ↦ Invertible.ne_zero (2 : K)
  (by have h' : (-1 : K) = 1 := congrArg Units.val h; linear_combination -h')

omit [Finite K] in
private lemma invPowEven {M : Type*} [Monoid M] {x : M} (hx : x * x = 1) (hx1 : x ≠ 1) (k : ℕ) :
    x ^ k = 1 ↔ Even k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp [← two_mul, pow_add, pow_mul,
    pow_two, hx, hx1]

private lemma listProdDS [Invertible (2 : K)] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) (π : orthogonalGroup Q →* orthogonalGroup Q ⧸
      commutator (orthogonalGroup Q)) {a b : orthogonalGroup Q ⧸ commutator (orthogonalGroup Q)}
    (hcomm : a * b = b * a) {d : Kˣ ⧸ Subgroup.square Kˣ} (l : List (orthogonalGroup Q))
    (hl : ∀ r ∈ l, (π r = a ∧ QuadraticMap.orthogonalDet Q r = -1 ∧
        orthogonalSpinorNorm Q (nondegenerate_of_polarBilin_nondegenerate hQ) r = 1) ∨
      (π r = b ∧ QuadraticMap.orthogonalDet Q r = -1 ∧
        orthogonalSpinorNorm Q (nondegenerate_of_polarBilin_nondegenerate hQ) r = d)) :
    ∃ k₁ k₂ : ℕ, π l.prod = a ^ k₁ * b ^ k₂ ∧
      QuadraticMap.orthogonalDet Q l.prod = (-1 : Kˣ) ^ (k₁ + k₂) ∧
      orthogonalSpinorNorm Q (nondegenerate_of_polarBilin_nondegenerate hQ) l.prod = d ^ k₂ := by
  induction l with | nil => exact ⟨0, 0, by simp⟩ | cons r t ih =>
    obtain ⟨k₁, k₂, hπ, hdet, hsp⟩ := ih fun x hx ↦ hl x (.tail r hx)
    rcases hl r List.mem_cons_self with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨k₁ + 1, k₂, by simp [map_mul, h1, hπ, pow_succ', mul_assoc],
        by simp [map_mul, h2, hdet, pow_succ', Nat.add_right_comm], by simp [map_mul, h3, hsp]⟩
    · exact ⟨k₁, k₂ + 1, by rw [List.prod_cons, map_mul, h1, hπ, ← mul_assoc,
          (Commute.pow_right hcomm.symm k₁).eq, mul_assoc, ← pow_succ'],
        by simp [map_mul, h2, hdet, pow_succ', ← Nat.add_assoc],
        by simp [map_mul, h3, hsp, pow_succ']⟩

/-- **Cartan--Dieudonné characterization of `Ω(Q)` in odd characteristic**: when
`Invertible (2 : K)` and `K` is finite, `Aschbacher.omegaSubgroup Q` transported to
`TauCeti.QuadraticMap.orthogonalGroup Q` equals `ker(det) ⊓ ker(spinorNorm)`. -/
theorem omegaSubgroup_eq_ker_det_inf_spinorNorm [Invertible (2 : K)] {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) :
    (Aschbacher.omegaSubgroup Q).map (orthogonalSubgroupEquivTauCeti Q).toMonoidHom =
      (QuadraticMap.orthogonalDet Q).ker ⊓
        (orthogonalSpinorNorm Q (nondegenerate_of_polarBilin_nondegenerate hQ)).ker := by
  classical
  rw [map_omegaSubgroup_equiv_tauCeti]; refine le_antisymm ?_ fun g hg ↦ ?_
  · rw [commutator_eq_closure, Subgroup.closure_le]; rintro _ ⟨x, y, rfl⟩
    simp [commutatorElement_def]
  have hgdet := MonoidHom.mem_ker.mp hg.1; have hgsp := MonoidHom.mem_ker.mp hg.2
  by_cases hdim : Module.finrank K V ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim with h0 | h1
    · have := Module.finrank_zero_iff.mp h0
      exact (Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _) : g = 1) ▸ one_mem _
    · have := Module.nontrivial_of_finrank_pos (h1 ▸ Nat.one_pos)
      obtain ⟨v₀, hv₀⟩ := exists_anisotropic_of_polarBilin_nondegenerate hQ
      rcases eq_one_or_eq_negOrthogonal_of_finrank_eq_one (fun h0 ↦ hv₀ (by simp [h0])) h1 g
        with rfl | rfl
      · exact one_mem _
      · have hdet : LinearEquiv.det ((Q.negOrthogonal : orthogonalGroup Q) : V ≃ₗ[K] V) =
            (-1 : Kˣ) := Units.ext <| by
          rw [_root_.QuadraticMap.coe_negOrthogonal, LinearEquiv.coe_det]
          change LinearMap.det (-LinearMap.id : V →ₗ[K] V) = -1
          rw [← neg_one_smul K (LinearMap.id : V →ₗ[K] V), LinearMap.det_smul, LinearMap.det_id,
            h1]; simp
        rw [QuadraticMap.orthogonalDet_apply, hdet] at hgdet; exact (neg1Ne1 hgdet).elim
  · have hdim2 : 2 ≤ Module.finrank K V := Nat.lt_of_not_ge hdim
    let C := commutator (orthogonalGroup Q); let _ : C.Normal := Subgroup.commutator_normal ⊤ ⊤
    let π := QuotientGroup.mk' C; have hnd := nondegenerate_of_polarBilin_nondegenerate hQ
    let _ : NeZero (2 : K) := ⟨Invertible.ne_zero 2⟩
    have hπ_comm (x y : orthogonalGroup Q) : π x * π y = π y * π x := by
      have h1 : π (x * y * x⁻¹ * y⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr <| by
        dsimp only [C]; rw [commutator_eq_closure]; exact Subgroup.subset_closure ⟨x, y, rfl⟩
      simp only [map_mul, map_inv] at h1
      exact mul_inv_eq_one.mp (by rw [mul_inv_rev, ← mul_assoc]; exact h1)
    have hπ_refl_sq (v w : V) [Invertible (Q v)] [Invertible (Q w)] (c : K)
        (hc : Q v = c ^ 2 * Q w) :
        π (reflectionOrthogonal Q v) = π (reflectionOrthogonal Q w) := by
      rw [← reflectionOrthogonal_inv (Q := Q) (v := w), map_inv]
      exact eq_inv_of_mul_eq_one_left ((map_mul π _ _).symm.trans
        ((QuotientGroup.eq_one_iff _).mpr
          (reflectionOrthogonal_mul_mem_commutator_of_sq_mul hQ hc)))
    obtain ⟨l, hlrefl, _, rfl⟩ := exists_reflectionOrthogonal_list_prod_eq Q hnd g
    obtain ⟨δ, hδ⟩ := exNonsq (K := K)
    obtain ⟨u₁, hu₁⟩ := exApplyEq hQ hdim2 (one_ne_zero : (1 : K) ≠ 0)
    obtain ⟨uδ, huδ⟩ := exApplyEq hQ hdim2 δ.ne_zero
    let _ : Invertible (Q u₁) := invertibleOfNonzero (by rw [hu₁]; exact one_ne_zero)
    let _ : Invertible (Q uδ) := invertibleOfNonzero (by rw [huδ]; exact δ.ne_zero)
    let a := π (reflectionOrthogonal Q u₁); let b := π (reflectionOrthogonal Q uδ)
    have hsq (v : V) [Invertible (Q v)] : π (reflectionOrthogonal Q v) ^ 2 = 1 := by
      rw [pow_two, ← map_mul, reflectionOrthogonal_mul_self, map_one]
    have hδ1 : squareClassHom δ ≠ 1 :=
      (squareClassHom_eq_one_iff δ).not.mpr (mt Units.isSquare_coe_iff.mpr hδ)
    have hδ2 : squareClassHom δ * squareClassHom δ = 1 := by
      rw [← map_mul, squareClassHom_eq_one_iff]; exact ⟨δ, rfl⟩
    obtain ⟨k₁, k₂, hπprod, hdetprod, hspprod⟩ := listProdDS hQ π (hπ_comm _ _) l fun r hr ↦ by
      obtain ⟨v, _, rfl⟩ := hlrefl r hr
      have hd := QuadraticMap.orthogonalDet_reflectionOrthogonal Q v
      have hs := orthogonalSpinorNorm_reflectionOrthogonal Q hnd v
      rcases sqClassDich hδ (unitOfInvertible (Q v)) with hu | hu
      · obtain ⟨t, ht⟩ := Units.isSquare_coe_iff.mpr ((squareClassHom_eq_one_iff _).mp hu)
        rw [val_unitOfInvertible] at ht
        exact .inl ⟨hπ_refl_sq v u₁ t (by rw [ht, hu₁, mul_one, pow_two]), hd, hs.trans hu⟩
      · obtain ⟨c, hc⟩ :=
          (squareClass_eq_iff_isSquare_mul _ _).mp ((squareClassHom_eq_iff _ _).mp hu)
        exact .inr ⟨hπ_refl_sq v uδ ((c : K) * (δ : K)⁻¹) <| by
          have hv := congrArg Units.val hc
          simp only [Units.val_mul, val_unitOfInvertible] at hv
          rw [huδ]; field_simp [δ.ne_zero]; simpa [pow_two] using hv, hd, hs.trans hu⟩
    obtain ⟨m₂, hm₂⟩ := (invPowEven hδ2 hδ1 k₂).mp (hspprod.symm.trans hgsp)
    obtain ⟨n, hn⟩ := (invPowEven (by simp : (-1 : Kˣ) * -1 = 1) neg1Ne1 (k₁ + k₂)).mp
      (hdetprod.symm.trans hgdet)
    exact (QuotientGroup.eq_one_iff _).mp (by change π l.prod = 1; rw [hπprod,
      show k₁ = 2 * (n - m₂) by omega, hm₂, show m₂ + m₂ = 2 * m₂ by omega, pow_mul, pow_mul,
      hsq u₁, hsq uδ, one_pow, one_pow, mul_one])

/-- Membership characterization of `Aschbacher.omegaSubgroup Q` in odd characteristic. -/
theorem mem_omegaSubgroup_iff_det_eq_one_and_spinorNorm_eq_one [Invertible (2 : K)]
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (g : Aschbacher.orthogonalSubgroup Q) : g ∈ Aschbacher.omegaSubgroup Q ↔
      LinearEquiv.det (g : V ≃ₗ[K] V) = 1 ∧
        orthogonalSpinorNorm Q (nondegenerate_of_polarBilin_nondegenerate hQ)
          (orthogonalSubgroupEquivTauCeti Q g) = 1 := by
  rw [memOmegaMap, omegaSubgroup_eq_ker_det_inf_spinorNorm hQ, Subgroup.mem_inf,
    MonoidHom.mem_ker, MonoidHom.mem_ker, QuadraticMap.orthogonalDet_apply,
    coe_orthogonalSubgroupEquivTauCeti]

private lemma listProdDK [CharP K 2] {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) :
    ∀ l : List (orthogonalGroup Q), (∀ r ∈ l, ∃ (v : V) (_ : Invertible (Q v)),
      reflectionOrthogonal Q v = r) → l.prod ∈ dicksonKer Q hQ →
      l.prod ∈ commutator (orthogonalGroup Q)
  | [], _, _ => one_mem _
  | [r], hl, hk => let ⟨v, _, h⟩ := hl r List.mem_cons_self; absurd (by
      rwa [← h, List.prod_singleton, mem_dicksonKer_iff_dicksonRank,
        dicksonRank_reflectionOrthogonal hQ v] at hk) one_ne_zero
  | r₁ :: r₂ :: t, hl, hk => by
    obtain ⟨v₁, _, rfl⟩ := hl r₁ List.mem_cons_self
    obtain ⟨v₂, _, rfl⟩ := hl r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨c, hc⟩ := FiniteField.exists_sq_eq_of_charTwo (Q v₁ / Q v₂)
    have hp := reflectionOrthogonal_mul_mem_commutator_of_sq_mul hQ
      (by rw [hc, div_mul_cancel₀ _ (Invertible.ne_zero (Q v₂))])
    simp only [List.prod_cons, ← mul_assoc] at hk ⊢
    have hk' := (dicksonKer Q hQ).mul_mem (inv_mem (commutator_le_dicksonKer hQ hp)) hk
    rw [inv_mul_cancel_left] at hk'
    exact (commutator _).mul_mem hp (listProdDK hQ t (fun x hx ↦ hl x (.tail _ (.tail _ hx))) hk')

/-- **Cartan--Dieudonné characterization of `Ω(Q)` in characteristic `2` (`|K| ≥ 4`)**. -/
theorem omegaSubgroup_eq_dicksonKer [CharP K 2] (hcard : 4 ≤ Nat.card K)
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) :
    (Aschbacher.omegaSubgroup Q).map (orthogonalSubgroupEquivTauCeti Q).toMonoidHom =
      dicksonKer Q hQ := by
  rw [map_omegaSubgroup_equiv_tauCeti]
  refine le_antisymm (commutator_le_dicksonKer hQ) fun g hg ↦ ?_
  let _ := Fintype.ofFinite K
  obtain ⟨l, hl, rfl⟩ := exists_reflectionOrthogonal_list_prod_eq_of_charTwo hQ
    ⟨Finset.univ, by simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card] using hcard⟩ g
  exact listProdDK hQ l hl hg

/-- Membership characterization of `Aschbacher.omegaSubgroup Q` in char `2` (`|K| ≥ 4`). -/
theorem mem_omegaSubgroup_iff_mem_dicksonKer [CharP K 2] (hcard : 4 ≤ Nat.card K)
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    (g : Aschbacher.orthogonalSubgroup Q) :
    g ∈ Aschbacher.omegaSubgroup Q ↔ orthogonalSubgroupEquivTauCeti Q g ∈ dicksonKer Q hQ := by
  rw [memOmegaMap, omegaSubgroup_eq_dicksonKer hcard hQ]

/-- **Witt transitivity of `O(Q)` on `orthogonalNondegenerateSubspaces Q e σ`** (even `e`). -/
theorem exists_orthogonalSubgroup_map_eq {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {e : ℕ} (he : Even e) {σ : Aschbacher.OrthogonalSign} {U₁ U₂ : Submodule K V}
    (hU₁ : U₁ ∈ orthogonalNondegenerateSubspaces Q e σ)
    (hU₂ : U₂ ∈ orthogonalNondegenerateSubspaces Q e σ) :
    ∃ g ∈ Aschbacher.orthogonalSubgroup Q, U₁.map g.toLinearMap = U₂ := by
  obtain ⟨f⟩ := (equivalent_iff_finrank_eq_and_orthogonalSign_eq_of_even_of_finite
    (hU₁.1.symm ▸ he) (hU₂.1.symm ▸ he) hU₁.2.1 hU₂.2.1).mpr
    ⟨hU₁.1.trans hU₂.1.symm, hU₁.2.2.trans hU₂.2.2.symm⟩
  obtain ⟨eQ, heQ⟩ := exists_isometryEquiv_extension_of_finite hQ hU₁.2.1 f
  let g := (orthogonalGroupEquivIsometryEquiv Q).symm eQ
  have hg := congrFun (coe_orthogonalGroupEquivIsometryEquiv_symm Q eQ)
  refine ⟨(g : V ≃ₗ[K] V), (mem_orthogonalSubgroup_iff_mem_tauCeti Q).mpr g.2, le_antisymm
    (by rintro _ ⟨u, hu, rfl⟩; change (g : V ≃ₗ[K] V) u ∈ U₂
        rw [hg u, heQ ⟨u, hu⟩]; exact (f _).2)
    fun y hy ↦ let ⟨u, hu⟩ := f.toLinearEquiv.surjective ⟨y, hy⟩; ⟨u.1, u.2, by
      change (g : V ≃ₗ[K] V) u.1 = y; rw [hg u.1, heQ u]; exact congrArg _ hu⟩⟩

/-- `Aschbacher.orthogonalSubgroup Q` acts pretransitively on
`orthogonalNondegenerateSubspaces Q e σ` for even `e`. -/
theorem isPretransitive_orthogonalSubgroup_nondegenerateSubspaces {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {e : ℕ} (he : Even e) (σ : Aschbacher.OrthogonalSign) :
    MulAction.IsPretransitive (Aschbacher.orthogonalSubgroup Q)
      (orthogonalNondegenerateSubspaces Q e σ) :=
  ⟨fun U₁ U₂ ↦ let ⟨g, hg, hmap⟩ := exists_orthogonalSubgroup_map_eq hQ he U₁.2 U₂.2
    ⟨⟨g, hg⟩, Subtype.ext hmap⟩⟩

/-- **Witt transitivity of `Ω(Q)` on nondegenerate `e`-subspaces** (`3 ≤ |K|`, even `2 ≤ e`). -/
theorem exists_omegaSubgroup_map_eq (hcard : 3 ≤ Nat.card K) {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {e : ℕ} (he : Even e) (he2 : 2 ≤ e)
    {σ : Aschbacher.OrthogonalSign} {U₁ U₂ : Submodule K V}
    (hU₁ : U₁ ∈ orthogonalNondegenerateSubspaces Q e σ)
    (hU₂ : U₂ ∈ orthogonalNondegenerateSubspaces Q e σ) :
    ∃ g ∈ Aschbacher.omegaSubgroup Q, U₁.map (g : V ≃ₗ[K] V).toLinearMap = U₂ := by
  obtain ⟨g₀, hg₀, hmap⟩ := exists_orthogonalSubgroup_map_eq hQ he hU₁ hU₂
  let φ := orthogonalSubgroupEquivTauCeti Q; let g₀' : orthogonalSubgroup Q := ⟨g₀, hg₀⟩
  have hmul (k : orthogonalSubgroup Q) (hk : k ∈ orthogonalSubspaceStabilizer Q U₁) :
      U₁.map ((g₀' * k : orthogonalSubgroup Q) : V ≃ₗ[K] V).toLinearMap = U₂ :=
    (Submodule.map_comp _ _ U₁).trans (by rw [mem_orthogonalSubspaceStabilizer_iff.mp hk, hmap])
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    have hc4 := fourLeCardC2 hcard; by_cases hm : g₀' ∈ omegaSubgroup Q
    · exact ⟨g₀', hm, hmap⟩
    · have := Module.nontrivial_of_finrank_pos (by rw [hU₁.1]; omega)
      obtain ⟨u, hu⟩ := exists_anisotropic_of_polarBilin_nondegenerate hU₁.2.1
      let _ : Invertible (Q u.1) := invertibleOfNonzero hu
      let r := φ.symm (reflectionOrthogonal Q u.1)
      rw [mem_omegaSubgroup_iff_mem_dicksonKer hc4 hQ g₀', mem_dicksonKer_iff_dicksonRank] at hm
      refine ⟨g₀' * r, (mem_omegaSubgroup_iff_mem_dicksonKer hc4 hQ (g₀' * r)).mpr ?_,
        hmul r (reflectionOrthogonal_mem_stabilizer_of_mem u.2)⟩
      rw [mem_dicksonKer_iff_dicksonRank, map_mul]; change dicksonRank Q (_ * _) = 0
      rw [show φ r = reflectionOrthogonal Q u.1 from MulEquiv.apply_symm_apply φ _,
        dicksonRank_mul_reflectionOrthogonal hQ _ u.1,
        (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _ |>.resolve_left hm]; decide
  · let _ : Invertible (2 : K) := invertibleOfNonzero h2
    obtain ⟨δ, hδ⟩ := exNonsq (K := K)
    obtain ⟨u₁, hu₁⟩ := exApplyEq hU₁.2.1 (hU₁.1.symm ▸ he2) (one_ne_zero : (1 : K) ≠ 0)
    obtain ⟨uδ, huδ⟩ := exApplyEq hU₁.2.1 (hU₁.1.symm ▸ he2) δ.ne_zero
    let _ : Invertible (Q u₁.1) := invertibleOfNonzero (by rw [show Q u₁.1 = 1 from hu₁]; simp)
    let _ : Invertible (Q uδ.1) := invertibleOfNonzero (by rw [show Q uδ.1 = δ from huδ]; simp)
    let r₁ := φ.symm (reflectionOrthogonal Q u₁.1); let rδ := φ.symm (reflectionOrthogonal Q uδ.1)
    let g' := φ g₀'; have hnd := nondegenerate_of_polarBilin_nondegenerate hQ
    have hdc : QuadraticMap.orthogonalDet Q g' = 1 ∨ QuadraticMap.orthogonalDet Q g' = -1 :=
      (sq_eq_one_iff.mp (by rw [← Units.val_pow_eq_pow_val, orthogonalDet_sq hQ.1 g',
        Units.val_one])).imp Units.ext Units.ext
    have hsp1 : orthogonalSpinorNorm Q hnd (φ r₁) = 1 := by
      rw [MulEquiv.apply_symm_apply, orthogonalSpinorNorm_reflectionOrthogonal,
        squareClassHom_eq_one_iff]
      exact Units.isSquare_coe_iff.mp (by simp [show Q u₁.1 = 1 from hu₁])
    have hspδ : orthogonalSpinorNorm Q hnd (φ rδ) = squareClassHom δ := by
      rw [MulEquiv.apply_symm_apply, orthogonalSpinorNorm_reflectionOrthogonal]
      exact congrArg squareClassHom (Units.ext (by rw [val_unitOfInvertible]; exact huδ))
    have hδ_inv : squareClassHom δ * squareClassHom δ = 1 := by
      rw [← map_mul, squareClassHom_eq_one_iff]; exact ⟨δ, rfl⟩
    obtain ⟨u, hu_inv⟩ := squareClassHom_surjective (K := K) (orthogonalSpinorNorm Q hnd g')
    have hfin (k : orthogonalSubgroup Q) (hk : k ∈ orthogonalSubspaceStabilizer Q U₁)
        (hdk : QuadraticMap.orthogonalDet Q (φ (g₀' * k)) = 1)
        (hsk : orthogonalSpinorNorm Q hnd (φ (g₀' * k)) = 1) :
        ∃ g ∈ omegaSubgroup Q, U₁.map (g : V ≃ₗ[K] V).toLinearMap = U₂ :=
      ⟨g₀' * k, (mem_omegaSubgroup_iff_det_eq_one_and_spinorNorm_eq_one hQ _).mpr
        ⟨by simpa only [φ, QuadraticMap.orthogonalDet_apply,
          coe_orthogonalSubgroupEquivTauCeti] using hdk, hsk⟩, hmul k hk⟩
    have hm₁ := reflectionOrthogonal_mem_stabilizer_of_mem (Q := Q) u₁.2
    have hmδ := reflectionOrthogonal_mem_stabilizer_of_mem (Q := Q) uδ.2
    rcases hdc with hd | hd <;> rcases hu_inv ▸ sqClassDich hδ u with hs | hs
    · exact hfin 1 (one_mem _) (by simpa [g'] using hd) (by simpa [g'] using hs)
    · exact hfin (r₁ * rδ) (Subgroup.mul_mem _ hm₁ hmδ) (by simp [map_mul, g', hd, r₁, rδ])
        (by simp [map_mul, g', hs, hsp1, hspδ, hδ_inv])
    · exact hfin r₁ hm₁ (by simp [map_mul, g', hd, r₁]) (by simp [map_mul, g', hs, hsp1])
    · exact hfin rδ hmδ (by simp [map_mul, g', hd, rδ])
        (by simp [map_mul, g', hs, hspδ, hδ_inv])

/-- Any subgroup `G ≤ GL(V)` containing `Ω(Q)` acts transitively on
`orthogonalNondegenerateSubspaces Q e σ` (`3 ≤ |K|`, even `2 ≤ e`). -/
theorem exists_mem_map_eq_of_omegaSubgroup_le (hcard : 3 ≤ Nat.card K)
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {G : Subgroup (V ≃ₗ[K] V)}
    (hG : (Aschbacher.omegaSubgroup Q).map (Aschbacher.orthogonalSubgroup Q).subtype ≤ G)
    {e : ℕ} (he : Even e) (he2 : 2 ≤ e) {σ : Aschbacher.OrthogonalSign} {U₁ U₂ : Submodule K V}
    (hU₁ : U₁ ∈ orthogonalNondegenerateSubspaces Q e σ)
    (hU₂ : U₂ ∈ orthogonalNondegenerateSubspaces Q e σ) :
    ∃ g ∈ G, U₁.map g.toLinearMap = U₂ :=
  let ⟨g, hg, hmap⟩ := exists_omegaSubgroup_map_eq hcard hQ he he2 hU₁ hU₂
  ⟨(g : V ≃ₗ[K] V), hG ⟨g, hg, rfl⟩, hmap⟩

/-- **`[KL Lem 4.1.1(iv,v)]` (`l:red`)**: for `3 ≤ |K|`, `2 ≤ dim V - dim U`, `(Q|_U).polarBilin`
nondegenerate, and `Ω(Q) ≤ G`, every isometry of `Q|_U` lifts to `G ∩ linearSubspaceStabilizer U`.
-/
theorem orthogonal_stabilizer_restrict_surjective (hcard : 3 ≤ Nat.card K)
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate)
    {U : Submodule K V} (hcodim : 2 ≤ Module.finrank K V - Module.finrank K U)
    (hU : (Q.restrict U).polarBilin.Nondegenerate) {G : Subgroup (V ≃ₗ[K] V)}
    (hG : (Aschbacher.omegaSubgroup Q).map (Aschbacher.orthogonalSubgroup Q).subtype ≤ G)
    (h : Aschbacher.orthogonalSubgroup (Q.restrict U)) :
    ∃ g ∈ G ⊓ BilinForm.linearSubspaceStabilizer U,
      ∀ x : U, (g : V ≃ₗ[K] V) x.1 = ((h : U ≃ₗ[K] U) x : V) := by
  have hW_nd := nondegenerate_polarBilin_restrict_orthogonal hQ U hU
  have hW_dim : 2 ≤ Module.finrank K (BilinForm.orthogonal Q.polarBilin U) := by
    rw [BilinForm.finrank_orthogonal hQ U]; exact hcodim
  let L : Subgroup (orthogonalGroup (Q.restrict U)) :=
    { carrier := {x | ∃ g ∈ G ⊓ BilinForm.linearSubspaceStabilizer U,
        ∀ v : U, (g : V ≃ₗ[K] V) v.1 = ((x : U ≃ₗ[K] U) v : V)}
      one_mem' := ⟨1, one_mem _, fun _ ↦ rfl⟩
      mul_mem' := fun ⟨g₁, hg₁, h1⟩ ⟨g₂, hg₂, h2⟩ ↦ ⟨g₁ * g₂, Subgroup.mul_mem _ hg₁ hg₂,
        fun v ↦ by change (g₁ : V ≃ₗ[K] V) ((g₂ : V ≃ₗ[K] V) v.1) = _; rw [h2 v, h1 _]; rfl⟩
      inv_mem' := fun {x} ⟨g, hg, hgx⟩ ↦ ⟨g⁻¹, Subgroup.inv_mem _ hg, fun v ↦
        (g : V ≃ₗ[K] V).injective (by simpa using (hgx ((x.1).symm v)).symm)⟩ }
  have hrefl : ∀ (u : U) [Invertible ((Q.restrict U) u)],
      reflectionOrthogonal (Q.restrict U) u ∈ L := fun u _ ↦ by
    have hQu : Q u.1 ≠ 0 := Invertible.ne_zero ((Q.restrict U) u)
    obtain ⟨w, hw⟩ := exApplyEq hW_nd hW_dim hQu
    let _ : Invertible (Q u.1) := invertibleOfNonzero hQu
    let _ : Invertible (Q w.1) := invertibleOfNonzero (by rwa [show Q w.1 = Q u.1 from hw])
    let φ := orthogonalSubgroupEquivTauCeti Q
    let g₀ := φ.symm (reflectionOrthogonal Q u.1 * reflectionOrthogonal Q w.1)
    have hrw (x : U) : (reflectionOrthogonal Q w.1 : V ≃ₗ[K] V) x.1 = x.1 := by
      rw [coe_reflectionOrthogonal]; refine reflection_apply_of_polar_eq_zero Q w.1 ?_
      change Q.polarBilin w.1 x.1 = 0; rw [(QuadraticMap.isSymm_polarBilin Q).eq]
      exact BilinForm.mem_orthogonal_iff.mp w.2 x.1 x.2
    have hact (x : U) : ((g₀ : V ≃ₗ[K] V) x.1) =
        ((reflectionOrthogonal (Q.restrict U) u : U ≃ₗ[K] U) x : V) := by
      change (reflectionOrthogonal Q u.1 : V ≃ₗ[K] V)
        ((reflectionOrthogonal Q w.1 : V ≃ₗ[K] V) x.1) = _
      rw [hrw, coe_reflectionOrthogonal, coe_reflectionOrthogonal, reflection_apply,
        reflection_apply]; simp [QuadraticMap.restrict_apply, QuadraticMap.polar, invOf_eq_inv]
    have hstab : (g₀ : V ≃ₗ[K] V) ∈ BilinForm.linearSubspaceStabilizer U :=
      BilinForm.mem_linearSubspaceStabilizer_iff.mpr <|
        mem_orthogonalSubspaceStabilizer_iff.mp <| by
          rw [show g₀ = φ.symm (reflectionOrthogonal Q u.1) *
            φ.symm (reflectionOrthogonal Q w.1) from map_mul φ.symm _ _]
          exact Subgroup.mul_mem _ (reflectionOrthogonal_mem_stabilizer_of_mem u.2)
            (mem_orthogonalSubspaceStabilizer_iff.mpr <| Submodule.ext fun y ↦
              ⟨fun ⟨x, hx, h⟩ ↦ h ▸ (hrw ⟨x, hx⟩).symm ▸ hx, fun hy ↦ ⟨y, hy, hrw ⟨y, hy⟩⟩⟩)
    exact ⟨(g₀ : V ≃ₗ[K] V), ⟨hG ⟨g₀, reflectionOrthogonal_mul_mem_omegaSubgroup_of_sq_mul hQ
      (c := 1) (by rw [one_pow, one_mul, show Q w.1 = Q u.1 from hw]), rfl⟩, hstab⟩, hact⟩
  have hLtop : L = ⊤ := by
    by_cases h2 : (2 : K) = 0
    · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
      let _ := Fintype.ofFinite K; rw [Subgroup.eq_top_iff']; intro x
      obtain ⟨l, hl, rfl⟩ := exists_reflectionOrthogonal_list_prod_eq_of_charTwo hU
        ⟨Finset.univ, by simpa [Nat.card_eq_fintype_card] using fourLeCardC2 hcard⟩ x
      exact L.list_prod_mem fun r hr ↦ let ⟨u, _, h⟩ := hl r hr; h ▸ hrefl u
    · let _ : NeZero (2 : K) := ⟨h2⟩
      exact subgroup_eq_top_of_reflection_mem (Q.restrict U)
        (nondegenerate_of_polarBilin_nondegenerate hU) L hrefl
  exact (hLtop ▸ Subgroup.mem_top _ : orthogonalSubgroupEquivTauCeti (Q.restrict U) h ∈ L)

/-- For `G ≤ Aschbacher.orthogonalSubgroup Q`, restriction induces `G ⊓ stab U →* O(Q|_U)`. -/
def orthogonalSubgroupStabilizerRestrictHom {Q : QuadraticForm K V} {G : Subgroup (V ≃ₗ[K] V)}
    (hG : G ≤ Aschbacher.orthogonalSubgroup Q) (U : Submodule K V) :
    ↥(G ⊓ BilinForm.linearSubspaceStabilizer U) →* Aschbacher.orthogonalSubgroup (Q.restrict U)
  where
  toFun g := let hmap := BilinForm.mem_linearSubspaceStabilizer_iff.mp g.2.2
    ⟨restrictEquivOfMapEq g.1 hmap, restrictEquivOfMapEq_mem_orthogonalSubgroup (hG g.2.1) hmap⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun _ ↦ Subtype.ext rfl)

/-- Surjectivity of `orthogonalSubgroupStabilizerRestrictHom` (`Ω(Q) ≤ G ≤ O(Q)`, `3 ≤ |K|`,
`2 ≤ dim V - dim U`). -/
theorem orthogonalSubgroupStabilizerRestrictHom_surjective (hcard : 3 ≤ Nat.card K)
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {G : Subgroup (V ≃ₗ[K] V)}
    (hG_le : G ≤ Aschbacher.orthogonalSubgroup Q)
    (hG_ge : (Aschbacher.omegaSubgroup Q).map (Aschbacher.orthogonalSubgroup Q).subtype ≤ G)
    {U : Submodule K V} (hcodim : 2 ≤ Module.finrank K V - Module.finrank K U)
    (hU : (Q.restrict U).polarBilin.Nondegenerate) :
    Function.Surjective (orthogonalSubgroupStabilizerRestrictHom hG_le U) := fun h ↦
  let ⟨g, hg, hgx⟩ := orthogonal_stabilizer_restrict_surjective hcard hQ hcodim hU hG_ge h
  ⟨⟨g, hg⟩, Subtype.ext (LinearEquiv.ext fun x ↦ Subtype.ext (hgx x))⟩
end OmegaCharacterization

end QuadraticForm
