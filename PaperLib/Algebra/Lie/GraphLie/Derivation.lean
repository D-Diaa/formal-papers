module

public import PaperLib.Algebra.Lie.GraphLie.Basic
public import Mathlib.Algebra.Lie.Derivation.Basic

/-!
# Strata-Preserving Derivations of Two-Step Nilpotent Graph Lie Algebras

This module develops strata-preserving (degree-zero) derivations $\mathrm{Der}_0$ of two-step
stratified Lie algebras and specializes the theory to `PaperLib.LieAlgebra.GraphLie R D c` for any
directed graph `D : Digraph V`, edge labeling `c : V → V → C`, and commutative ring `R`:

1. **General strata-preserving derivations (`PaperLib.LieAlgebra.strataDerivations`)**:
   the Lie subalgebra of `LieDerivation R L L` preserving submodules `V₁, V₂ ≤ L`, with block
   restrictions `firstBlock` and `secondBlock`, commutator preservation (`firstBlock_lie`,
   `secondBlock_lie`), complementary extensionality (`ext_of_isCompl`), and injectivity of
   `firstBlock` when `[V₁, V₁]` spans `V₂` (`firstBlock_injective`).
2. **Strata-preserving derivations of `GraphLie R D c` (`strataPreservingDerivations`)**:
   the Lie subalgebra preserving `stratumNegOne R D c` and `stratumNegTwo R D c`, characterized on
   vertex and label generators by `mem_strataPreservingDerivations_iff_gens`.
3. **Block decomposition and linear-system equivalences**:
   block projections `vertexBlock` and `labelBlock` (`apply_vertex`, `apply_label`, `apply_eq`,
   `ext_block`, `vertexBlock_injective`, `vertexBlock_lie`, `labelBlock_lie`), Lie homomorphisms
   `vertexBlockLieHom` and `labelBlockLieHom`, compatibility predicate `IsCompatibleBlockPair` and
   its `Finsupp.sum` linear-system reformulation `isCompatibleBlockPair_iff_sum`, linear and Lie
   isomorphisms `strataPreservingDerivationsEquiv` and `strataPreservingDerivationsLieEquiv` onto
   `compatibleBlockSubmodule R D c`, and finite function-space and matrix equivalences
   `strataPreservingDerivationsPiEquiv` and `strataPreservingDerivationsMatrixEquiv`.
4. **Heisenberg graph witness**:
   on `heisenbergDigraph` (`0 → 1` on `Fin 2`, labels in `Unit`), compatibility reduces to
   `N () () = M 0 0 + M 1 1`, giving `heisenbergStrataDerivEquivMatrix` onto
   `Matrix (Fin 2) (Fin 2) R` and rank `4` (`finrank_strataPreservingDerivations_heisenberg_rat`).

## Main definitions

* `PaperLib.LieAlgebra.strataDerivations`,
  `PaperLib.LieAlgebra.strataDerivations.firstBlock`,
  `PaperLib.LieAlgebra.strataDerivations.secondBlock`: strata-preserving derivations of general
  two-step decompositions and their block restrictions.
* `PaperLib.LieAlgebra.GraphLie.strataPreservingDerivations`,
  `PaperLib.LieAlgebra.GraphLie.vertexBlock`, `PaperLib.LieAlgebra.GraphLie.labelBlock`,
  `PaperLib.LieAlgebra.GraphLie.vertexBlockLieHom`,
  `PaperLib.LieAlgebra.GraphLie.labelBlockLieHom`: strata-preserving derivations of `GraphLie` and
  their Lie algebra block homomorphisms.
* `PaperLib.LieAlgebra.GraphLie.IsCompatibleBlockPair`,
  `PaperLib.LieAlgebra.GraphLie.mkOfCompatibleBlockPair`,
  `PaperLib.LieAlgebra.GraphLie.compatibleBlockSubmodule`,
  `PaperLib.LieAlgebra.GraphLie.strataPreservingDerivationsEquiv`,
  `PaperLib.LieAlgebra.GraphLie.strataPreservingDerivationsLieEquiv`: compatibility linear system
  and canonical linear/Lie isomorphisms.
* `PaperLib.LieAlgebra.GraphLie.compatiblePiSubmodule`,
  `PaperLib.LieAlgebra.GraphLie.strataPreservingDerivationsPiEquiv`,
  `PaperLib.LieAlgebra.GraphLie.finsuppEndEquivMatrix`,
  `PaperLib.LieAlgebra.GraphLie.vertexMatrix`, `PaperLib.LieAlgebra.GraphLie.labelMatrix`,
  `PaperLib.LieAlgebra.GraphLie.IsCompatibleMatrixPair`,
  `PaperLib.LieAlgebra.GraphLie.compatibleMatrixSubmodule`,
  `PaperLib.LieAlgebra.GraphLie.strataPreservingDerivationsMatrixEquiv`: finite function-space
  and matrix coordinate representations.
* `PaperLib.LieAlgebra.GraphLie.heisenbergDigraph`, `PaperLib.LieAlgebra.GraphLie.heisenbergLabel`,
  `PaperLib.LieAlgebra.GraphLie.heisenbergStrataDerivEquivMatrix`: explicit rank-4 Heisenberg graph
  witness.

## Main results

* `PaperLib.LieAlgebra.strataDerivations.firstBlock_lie`,
  `PaperLib.LieAlgebra.strataDerivations.secondBlock_lie`,
  `PaperLib.LieAlgebra.strataDerivations.ext_of_isCompl`,
  `PaperLib.LieAlgebra.strataDerivations.firstBlock_injective`: commutator compatibility and
  injectivity on `[V₁, V₁] = V₂`.
* `PaperLib.LieAlgebra.GraphLie.mem_strataPreservingDerivations_iff_gens`,
  `PaperLib.LieAlgebra.GraphLie.apply_eq`, `PaperLib.LieAlgebra.GraphLie.ext_block`,
  `PaperLib.LieAlgebra.GraphLie.vertexBlock_injective`: generator characterization, block-diagonal
  formula, and injectivity for oriented graphs with surjective labeling.
* `PaperLib.LieAlgebra.GraphLie.isCompatibleBlockPair_iff_sum`,
  `PaperLib.LieAlgebra.GraphLie.isCompatibleBlockPair_blocks`,
  `PaperLib.LieAlgebra.GraphLie.isCompatibleBlockPair_finsuppEndEquivMatrix_symm_iff`: explicit
  linear-system and matrix-coordinate characterizations.
* `PaperLib.LieAlgebra.GraphLie.isCompatibleMatrixPair_heisenberg_iff`,
  `PaperLib.LieAlgebra.GraphLie.finrank_strataPreservingDerivations_heisenberg`,
  `PaperLib.LieAlgebra.GraphLie.finrank_strataPreservingDerivations_heisenberg_rat`: trace
  compatibility and free rank `4` for the 3-dimensional Heisenberg graph Lie algebra.

## References

* S. G. Dani and M. G. Mainkar, *Anosov automorphisms on compact nilmanifolds associated with
  graphs*, Trans. Amer. Math. Soc. **357** (2005), 2235–2251,
  doi:10.1090/S0002-9947-04-03518-4.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York, 1972, doi:10.1007/978-1-4612-6398-2.
* C. Reutenauer, *Free Lie Algebras*, Clarendon Press, Oxford, 1993,
  doi:10.1093/oso/9780198536796.001.0001.
-/

public section

noncomputable section

namespace PaperLib.LieAlgebra

section PrivateHelpers

private lemma finsupp_finset_sum_apply {α M ι : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) : (∑ j ∈ s, g j) a = ∑ j ∈ s, g j a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ h ih => rw [Finset.sum_insert h, Finsupp.add_apply, ih, Finset.sum_insert h]

private lemma finsupp_sum_smul_apply {R V C : Type*} [CommRing R] [Fintype V]
    (p : V →₀ R) (g : V → C →₀ R) (k : C) :
    (p.sum fun r a ↦ a • g r) k = ∑ r : V, p r * g r k := by
  rw [Finsupp.sum_fintype p (fun r a ↦ a • g r) (fun r ↦ zero_smul R (g r)),
    finsupp_finset_sum_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul]

end PrivateHelpers

/-! ### 1. General strata-preserving derivations of two-step decomposed Lie algebras -/

section GeneralStrataDerivations

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [_root_.LieAlgebra R L]
  (V₁ V₂ : Submodule R L)

/-- The Lie subalgebra of derivations of `L` preserving two given `R`-submodules `V₁` and `V₂`. -/
def strataDerivations : LieSubalgebra R (LieDerivation R L L) where
  carrier := {φ | (∀ x ∈ V₁, φ x ∈ V₁) ∧ (∀ z ∈ V₂, φ z ∈ V₂)}
  add_mem' hφ hψ := ⟨fun x hx ↦ V₁.add_mem (hφ.1 x hx) (hψ.1 x hx),
    fun z hz ↦ V₂.add_mem (hφ.2 z hz) (hψ.2 z hz)⟩
  zero_mem' := ⟨fun _ _ ↦ V₁.zero_mem, fun _ _ ↦ V₂.zero_mem⟩
  smul_mem' r _ hφ := ⟨fun x hx ↦ V₁.smul_mem r (hφ.1 x hx),
    fun z hz ↦ V₂.smul_mem r (hφ.2 z hz)⟩
  lie_mem' hφ hψ := ⟨fun x hx ↦ V₁.sub_mem (hφ.1 _ (hψ.1 x hx)) (hψ.1 _ (hφ.1 x hx)),
    fun z hz ↦ V₂.sub_mem (hφ.2 _ (hψ.2 z hz)) (hψ.2 _ (hφ.2 z hz))⟩

/-- Definitional carrier expansion of `PaperLib.LieAlgebra.strataDerivations`. -/
theorem strataDerivations_def :
    (strataDerivations R V₁ V₂ : Set (LieDerivation R L L)) =
      {φ | (∀ x ∈ V₁, φ x ∈ V₁) ∧ (∀ z ∈ V₂, φ z ∈ V₂)} := by rfl

variable {R V₁ V₂}

@[grind =] theorem mem_strataDerivations_iff {φ : LieDerivation R L L} :
    φ ∈ strataDerivations R V₁ V₂ ↔ (∀ x ∈ V₁, φ x ∈ V₁) ∧ (∀ z ∈ V₂, φ z ∈ V₂) := by rfl

namespace strataDerivations

/-- Restriction of a strata-preserving derivation to the first submodule `V₁`. -/
def firstBlock : strataDerivations R V₁ V₂ →ₗ[R] (V₁ →ₗ[R] V₁) where
  toFun φ := { toFun := fun x ↦ ⟨φ.1 x.1, φ.2.1 x.1 x.2⟩
               map_add' := fun x y ↦ Subtype.ext (map_add φ.1 x.1 y.1)
               map_smul' := fun r x ↦ Subtype.ext (map_smul φ.1 r x.1) }
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

/-- Restriction of a strata-preserving derivation to the second submodule `V₂`. -/
def secondBlock : strataDerivations R V₁ V₂ →ₗ[R] (V₂ →ₗ[R] V₂) where
  toFun φ := { toFun := fun z ↦ ⟨φ.1 z.1, φ.2.2 z.1 z.2⟩
               map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add φ.1 z₁.1 z₂.1)
               map_smul' := fun r z ↦ Subtype.ext (map_smul φ.1 r z.1) }
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp, grind =] theorem coe_firstBlock_apply (φ : strataDerivations R V₁ V₂) (x : V₁) :
    (firstBlock φ x : L) = φ.1 x.1 := by rfl

@[simp, grind =] theorem coe_secondBlock_apply (φ : strataDerivations R V₁ V₂) (z : V₂) :
    (secondBlock φ z : L) = φ.1 z.1 := by rfl

/-- `firstBlock` respects the commutator Lie bracket of derivations. -/
theorem firstBlock_lie (φ ψ : strataDerivations R V₁ V₂) :
    firstBlock ⁅φ, ψ⁆ = ⁅firstBlock φ, firstBlock ψ⁆ := by ext; rfl

/-- `secondBlock` respects the commutator Lie bracket of derivations. -/
theorem secondBlock_lie (φ ψ : strataDerivations R V₁ V₂) :
    secondBlock ⁅φ, ψ⁆ = ⁅secondBlock φ, secondBlock ψ⁆ := by ext; rfl

/-- On an internal direct sum `L = V₁ ⊕ V₂`, a strata-preserving derivation is uniquely determined
by its restrictions to `V₁` and `V₂`. -/
theorem ext_of_isCompl (hCompl : IsCompl V₁ V₂) {φ ψ : strataDerivations R V₁ V₂} :
    φ = ψ ↔ firstBlock φ = firstBlock ψ ∧ secondBlock φ = secondBlock ψ := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ Subtype.ext (LieDerivation.ext fun x ↦ ?_)⟩
  have htop : x ∈ V₁ ⊔ V₂ := by rw [hCompl.sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp htop
  rw [map_add, map_add]
  have hu' : (firstBlock φ ⟨u, hu⟩ : L) = (firstBlock ψ ⟨u, hu⟩ : L) := by rw [h₁]
  have hv' : (secondBlock φ ⟨v, hv⟩ : L) = (secondBlock ψ ⟨v, hv⟩ : L) := by rw [h₂]
  exact congrArg₂ (· + ·) hu' hv'

/-- When `L = V₁ ⊕ V₂` and `[V₁, V₁]` spans `V₂`, a strata-preserving derivation is uniquely
determined by its action on the generating stratum `V₁`. -/
theorem firstBlock_injective (hCompl : IsCompl V₁ V₂)
    (hGen : Submodule.span R { ⁅x, y⁆ | (x ∈ V₁) (y ∈ V₁) } = V₂) :
    Function.Injective (firstBlock (R := R) (V₁ := V₁) (V₂ := V₂)) := by
  intro φ ψ h₁
  refine (ext_of_isCompl hCompl).mpr ⟨h₁, LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_⟩
  simp only [coe_secondBlock_apply]; rw [← hGen] at hz
  induction hz using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hw
    rw [LieDerivation.apply_lie_eq_add, LieDerivation.apply_lie_eq_add]
    have hx' : φ.1 x = ψ.1 x := by
      simpa only [coe_firstBlock_apply] using congrArg Subtype.val (LinearMap.congr_fun h₁ ⟨x, hx⟩)
    have hy' : φ.1 y = ψ.1 y := by
      simpa only [coe_firstBlock_apply] using congrArg Subtype.val (LinearMap.congr_fun h₁ ⟨y, hy⟩)
    rw [hx', hy']
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul _ _ _ ha => rw [map_smul, map_smul, ha]

end strataDerivations
end GeneralStrataDerivations

namespace GraphLie

/-! ### 2. Strata-preserving derivations of `GraphLie R D c` -/

section StrataPreservingDerivations

variable (R : Type*) {V C : Type*} [CommRing R] (D : Digraph V) (c : V → V → C)

/-- The Lie subalgebra `Der_0` of strata-preserving (degree-zero) derivations of
`GraphLie R D c`, preserving both `stratumNegOne R D c` and `stratumNegTwo R D c`. -/
def strataPreservingDerivations :
    LieSubalgebra R (LieDerivation R (GraphLie R D c) (GraphLie R D c)) where
  carrier := {φ | (∀ x ∈ stratumNegOne R D c, φ x ∈ stratumNegOne R D c) ∧
    (∀ z ∈ stratumNegTwo R D c, φ z ∈ stratumNegTwo R D c)}
  add_mem' hφ hψ := ⟨fun x hx ↦ Submodule.add_mem _ (hφ.1 x hx) (hψ.1 x hx),
    fun z hz ↦ Submodule.add_mem _ (hφ.2 z hz) (hψ.2 z hz)⟩
  zero_mem' := ⟨fun _ _ ↦ Submodule.zero_mem _, fun _ _ ↦ Submodule.zero_mem _⟩
  smul_mem' r _ hφ := ⟨fun x hx ↦ Submodule.smul_mem _ r (hφ.1 x hx),
    fun z hz ↦ Submodule.smul_mem _ r (hφ.2 z hz)⟩
  lie_mem' hφ hψ := ⟨fun x hx ↦ Submodule.sub_mem _ (hφ.1 _ (hψ.1 x hx)) (hψ.1 _ (hφ.1 x hx)),
    fun z hz ↦ Submodule.sub_mem _ (hφ.2 _ (hψ.2 z hz)) (hψ.2 _ (hφ.2 z hz))⟩

/-- Definitional carrier expansion of `PaperLib.LieAlgebra.GraphLie.strataPreservingDerivations`. -/
theorem strataPreservingDerivations_def :
    (strataPreservingDerivations R D c :
      Set (LieDerivation R (GraphLie R D c) (GraphLie R D c))) =
      {φ | (∀ x ∈ stratumNegOne R D c, φ x ∈ stratumNegOne R D c) ∧
        (∀ z ∈ stratumNegTwo R D c, φ z ∈ stratumNegTwo R D c)} := by rfl

/-- `strataPreservingDerivations` agrees with `PaperLib.LieAlgebra.strataDerivations` on the
canonical two-step stratification of `GraphLie R D c`. -/
theorem strataPreservingDerivations_eq_strataDerivations :
    strataPreservingDerivations R D c =
      strataDerivations R (stratumNegOne R D c) (stratumNegTwo R D c) := by rfl

variable {R D c}

@[grind =] theorem mem_strataPreservingDerivations_iff
    {φ : LieDerivation R (GraphLie R D c) (GraphLie R D c)} :
    φ ∈ strataPreservingDerivations R D c ↔
      (∀ x ∈ stratumNegOne R D c, φ x ∈ stratumNegOne R D c) ∧
        (∀ z ∈ stratumNegTwo R D c, φ z ∈ stratumNegTwo R D c) := by rfl

/-- Generator-level characterization of strata-preserving derivations: `φ` preserves both strata if
and only if `φ (genVertex v)` has zero label part for every `v : V` and `φ (genLabel k)` has zero
vertex part for every `k : C`. -/
theorem mem_strataPreservingDerivations_iff_gens
    {φ : LieDerivation R (GraphLie R D c) (GraphLie R D c)} :
    φ ∈ strataPreservingDerivations R D c ↔
      (∀ v : V, (φ (genVertex R D c v)).labelPart = 0) ∧
        (∀ k : C, (φ (genLabel R D c k)).vertexPart = 0) := by
  rw [mem_strataPreservingDerivations_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦
    ⟨fun v ↦ (mem_stratumNegOne_iff _).mp (h₁ _ (genVertex_mem_stratumNegOne v)),
     fun k ↦ (mem_stratumNegTwo_iff _).mp (h₂ _ (genLabel_mem_stratumNegTwo k))⟩, ?_⟩
  rintro ⟨hv, hk⟩
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [stratumNegOne_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem _ hy => obtain ⟨v, rfl⟩ := hy; exact (mem_stratumNegOne_iff _).mpr (hv v)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  · rw [stratumNegTwo_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem _ hy => obtain ⟨k, rfl⟩ := hy; exact (mem_stratumNegTwo_iff _).mpr (hk k)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end StrataPreservingDerivations

/-! ### 3. Block decomposition and commutator homomorphisms -/

section BlockDecomposition

variable {R V C : Type*} [CommRing R] {D : Digraph V} {c : V → V → C}

/-- Linear map extracting the vertex-space block `(V →₀ R) →ₗ[R] (V →₀ R)` of a strata-preserving
derivation of `GraphLie R D c`. -/
def vertexBlock : strataPreservingDerivations R D c →ₗ[R] ((V →₀ R) →ₗ[R] (V →₀ R)) where
  toFun φ := { toFun := fun x ↦ (φ.1 (vertex R D c x)).vertexPart
               map_add' := fun x y ↦ by rw [vertex_add, map_add, add_vertexPart]
               map_smul' := fun r x ↦ by rw [vertex_smul, map_smul, smul_vertexPart]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

/-- Linear map extracting the label-space block `(C →₀ R) →ₗ[R] (C →₀ R)` of a strata-preserving
derivation of `GraphLie R D c`. -/
def labelBlock : strataPreservingDerivations R D c →ₗ[R] ((C →₀ R) →ₗ[R] (C →₀ R)) where
  toFun φ := { toFun := fun z ↦ (φ.1 (label R D c z)).labelPart
               map_add' := fun z₁ z₂ ↦ by rw [label_add, map_add, add_labelPart]
               map_smul' := fun r z ↦ by rw [label_smul, map_smul, smul_labelPart]; rfl }
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

/-- Definitional evaluation of `vertexBlock`. -/
theorem vertexBlock_def (φ : strataPreservingDerivations R D c) (x : V →₀ R) :
    vertexBlock φ x = (φ.1 (vertex R D c x)).vertexPart := by rfl

/-- Definitional evaluation of `labelBlock`. -/
theorem labelBlock_def (φ : strataPreservingDerivations R D c) (z : C →₀ R) :
    labelBlock φ z = (φ.1 (label R D c z)).labelPart := by rfl

@[simp, grind =] theorem apply_vertex (φ : strataPreservingDerivations R D c) (x : V →₀ R) :
    φ.1 (vertex R D c x) = vertex R D c (vertexBlock φ x) := by
  have h0 := (mem_stratumNegOne_iff _).mp (φ.2.1 _ (vertex_mem_stratumNegOne x))
  ext : 1
  · rw [vertex_vertexPart, vertexBlock_def]
  · rw [h0, vertex_labelPart]

@[simp, grind =] theorem apply_label (φ : strataPreservingDerivations R D c) (z : C →₀ R) :
    φ.1 (label R D c z) = label R D c (labelBlock φ z) := by
  have h0 := (mem_stratumNegTwo_iff _).mp (φ.2.2 _ (label_mem_stratumNegTwo z))
  ext : 1
  · rw [h0, label_vertexPart]
  · rw [label_labelPart, labelBlock_def]

@[simp, grind =] theorem apply_genVertex (φ : strataPreservingDerivations R D c) (v : V) :
    φ.1 (genVertex R D c v) = vertex R D c (vertexBlock φ (Finsupp.single v 1)) := by
  rw [genVertex_def, apply_vertex]

@[simp, grind =] theorem apply_genLabel (φ : strataPreservingDerivations R D c) (k : C) :
    φ.1 (genLabel R D c k) = label R D c (labelBlock φ (Finsupp.single k 1)) := by
  rw [genLabel_def, apply_label]

/-- Block-diagonal action of a strata-preserving derivation on an arbitrary element of
`GraphLie R D c`. -/
theorem apply_eq (φ : strataPreservingDerivations R D c) (x : GraphLie R D c) :
    φ.1 x = vertex R D c (vertexBlock φ x.vertexPart) + label R D c (labelBlock φ x.labelPart) := by
  conv_lhs => rw [eq_vertex_add_label x]
  rw [map_add, apply_vertex, apply_label]

@[simp, grind =] theorem apply_vertexPart (φ : strataPreservingDerivations R D c)
    (x : GraphLie R D c) : (φ.1 x).vertexPart = vertexBlock φ x.vertexPart := by
  rw [apply_eq, add_vertexPart, vertex_vertexPart, label_vertexPart, add_zero]

@[simp, grind =] theorem apply_labelPart (φ : strataPreservingDerivations R D c)
    (x : GraphLie R D c) : (φ.1 x).labelPart = labelBlock φ x.labelPart := by
  rw [apply_eq, add_labelPart, vertex_labelPart, label_labelPart, zero_add]

/-- Two strata-preserving derivations are equal if and only if their vertex and label blocks
coincide. -/
theorem ext_block {φ ψ : strataPreservingDerivations R D c} :
    φ = ψ ↔ vertexBlock φ = vertexBlock ψ ∧ labelBlock φ = labelBlock ψ := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hV, hL⟩ ↦ Subtype.ext (LieDerivation.ext fun x ↦ ?_)⟩
  rw [apply_eq φ x, apply_eq ψ x, hV, hL]

/-- Block extensionality principle for `strataPreservingDerivations`. -/
@[ext] theorem ext_of_blocks {φ ψ : strataPreservingDerivations R D c}
    (hV : vertexBlock φ = vertexBlock ψ) (hL : labelBlock φ = labelBlock ψ) : φ = ψ :=
  ext_block.mpr ⟨hV, hL⟩

/-- When `D` is oriented and every label `k : C` appears on at least one directed edge of `D`,
`vertexBlock` is injective. -/
theorem vertexBlock_injective (hD : D.IsOriented)
    (hc : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) :
    Function.Injective (vertexBlock (R := R) (D := D) (c := c)) := by
  intro φ ψ hV
  have hfirst : strataDerivations.firstBlock
      (show strataDerivations R (stratumNegOne R D c) (stratumNegTwo R D c) from φ) =
      strataDerivations.firstBlock
      (show strataDerivations R (stratumNegOne R D c) (stratumNegTwo R D c) from ψ) := by
    ext ⟨x, hx⟩ : 1; apply Subtype.ext; change φ.1 x = ψ.1 x
    have hx' : x = vertex R D c x.vertexPart := by
      ext : 1
      · rw [vertex_vertexPart]
      · rw [(mem_stratumNegOne_iff x).mp hx, vertex_labelPart]
    rw [hx', apply_vertex, apply_vertex, hV]
  exact strataDerivations.firstBlock_injective (isCompl_stratum R D c)
    (bracket_stratumNegOne_eq_stratumNegTwo R D c hD hc) hfirst

/-- When `D` is oriented and every label appears on at least one directed edge, two
strata-preserving derivations are equal if and only if their vertex blocks are equal. -/
theorem ext_vertexBlock (hD : D.IsOriented) (hc : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k)
    {φ ψ : strataPreservingDerivations R D c} :
    φ = ψ ↔ vertexBlock φ = vertexBlock ψ :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ vertexBlock_injective hD hc h⟩

/-- `vertexBlock` commutes with the commutator bracket of derivations. -/
theorem vertexBlock_lie (φ ψ : strataPreservingDerivations R D c) :
    vertexBlock ⁅φ, ψ⁆ = ⁅vertexBlock φ, vertexBlock ψ⁆ := by
  apply LinearMap.ext; intro x
  change (⁅φ.1, ψ.1⁆ (vertex R D c x)).vertexPart =
    vertexBlock φ (vertexBlock ψ x) - vertexBlock ψ (vertexBlock φ x)
  rw [LieDerivation.lie_apply, sub_vertexPart, apply_vertexPart, apply_vertexPart,
    apply_vertexPart, apply_vertexPart, vertex_vertexPart]

/-- `labelBlock` commutes with the commutator bracket of derivations. -/
theorem labelBlock_lie (φ ψ : strataPreservingDerivations R D c) :
    labelBlock ⁅φ, ψ⁆ = ⁅labelBlock φ, labelBlock ψ⁆ := by
  apply LinearMap.ext; intro z
  change (⁅φ.1, ψ.1⁆ (label R D c z)).labelPart =
    labelBlock φ (labelBlock ψ z) - labelBlock ψ (labelBlock φ z)
  rw [LieDerivation.lie_apply, sub_labelPart, apply_labelPart, apply_labelPart,
    apply_labelPart, apply_labelPart, label_labelPart]

section BlockLieHoms
attribute [local instance 100] LieRing.ofAssociativeRing
variable (R D c)

/-- `vertexBlock` bundled as a morphism of `R`-Lie algebras into `Module.End R (V →₀ R)`. -/
def vertexBlockLieHom : strataPreservingDerivations R D c →ₗ⁅R⁆ Module.End R (V →₀ R) :=
  { vertexBlock with map_lie' := fun {_ _} ↦ vertexBlock_lie _ _ }

/-- `labelBlock` bundled as a morphism of `R`-Lie algebras into `Module.End R (C →₀ R)`. -/
def labelBlockLieHom : strataPreservingDerivations R D c →ₗ⁅R⁆ Module.End R (C →₀ R) :=
  { labelBlock with map_lie' := fun {_ _} ↦ labelBlock_lie _ _ }

@[simp] theorem vertexBlockLieHom_toLinearMap :
    (vertexBlockLieHom R D c).toLinearMap = vertexBlock := by rfl

@[simp] theorem labelBlockLieHom_toLinearMap :
    (labelBlockLieHom R D c).toLinearMap = labelBlock := by rfl
end BlockLieHoms

end BlockDecomposition

/-! ### 4. Compatibility linear system and block equivalences -/

section CompatibleBlocks

/-- Compatibility condition on a pair of linear endomorphisms `A : (V →₀ R) →ₗ[R] (V →₀ R)` and
`B : (C →₀ R) →ₗ[R] (C →₀ R)` to assemble into a strata-preserving derivation of
`GraphLie R D c`. -/
def IsCompatibleBlockPair (R : Type*) {V C : Type*} [CommRing R] (D : Digraph V) (c : V → V → C)
    (A : (V →₀ R) →ₗ[R] (V →₀ R)) (B : (C →₀ R) →ₗ[R] (C →₀ R)) : Prop :=
  ∀ u v : V, B (edgeBracket R D c u v) =
    (⁅vertex R D c (A (Finsupp.single u 1)), genVertex R D c v⁆ +
      ⁅genVertex R D c u, vertex R D c (A (Finsupp.single v 1))⁆).labelPart

section CompatibleBlockLemmas

variable {R V C : Type*} [CommRing R] {D : Digraph V} {c : V → V → C}

/-- Definitional expansion of `IsCompatibleBlockPair`. -/
theorem isCompatibleBlockPair_def
    (A : (V →₀ R) →ₗ[R] (V →₀ R)) (B : (C →₀ R) →ₗ[R] (C →₀ R)) :
    IsCompatibleBlockPair R D c A B ↔
      ∀ u v : V, B (edgeBracket R D c u v) =
        (⁅vertex R D c (A (Finsupp.single u 1)), genVertex R D c v⁆ +
          ⁅genVertex R D c u, vertex R D c (A (Finsupp.single v 1))⁆).labelPart := by rfl

/-- Explicit `Finsupp.sum` linear-system reformulation of `IsCompatibleBlockPair`. -/
theorem isCompatibleBlockPair_iff_sum
    {A : (V →₀ R) →ₗ[R] (V →₀ R)} {B : (C →₀ R) →ₗ[R] (C →₀ R)} :
    IsCompatibleBlockPair R D c A B ↔
      ∀ u v : V, B (edgeBracket R D c u v) =
        (A (Finsupp.single u 1)).sum (fun r a ↦ a • edgeBracket R D c r v) +
          (A (Finsupp.single v 1)).sum (fun s b ↦ b • edgeBracket R D c u s) := by
  rw [isCompatibleBlockPair_def]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  have h1 : ⁅vertex R D c (A (Finsupp.single u 1)), genVertex R D c v⁆.labelPart =
      (A (Finsupp.single u 1)).sum (fun r a ↦ a • edgeBracket R D c r v) := by
    rw [lie_labelPart, vertex_vertexPart, genVertex_vertexPart]
    exact Finsupp.sum_congr fun r _ ↦ by
      rw [Finsupp.sum_single_index (by rw [mul_zero, zero_smul]), mul_one]
  have h2 : ⁅genVertex R D c u, vertex R D c (A (Finsupp.single v 1))⁆.labelPart =
      (A (Finsupp.single v 1)).sum (fun s b ↦ b • edgeBracket R D c u s) := by
    rw [lie_labelPart, genVertex_vertexPart, vertex_vertexPart]
    have hz : ((A (Finsupp.single v 1)).sum fun s b ↦ (0 * b) • edgeBracket R D c u s) = 0 := by
      simp only [zero_mul, zero_smul, Finsupp.sum, Finset.sum_const_zero]
    rw [Finsupp.sum_single_index hz]
    exact Finsupp.sum_congr fun s _ ↦ by rw [one_mul]
  rw [add_labelPart, h1, h2]

/-- The vertex and label blocks of every strata-preserving derivation satisfy
`IsCompatibleBlockPair`. -/
theorem isCompatibleBlockPair_blocks (φ : strataPreservingDerivations R D c) :
    IsCompatibleBlockPair R D c (vertexBlock φ) (labelBlock φ) := by
  intro u v
  have hbr := bracket_genVertex_genVertex (R := R) (D := D) (c := c) u v
  have hφ : φ.1 ⁅genVertex R D c u, genVertex R D c v⁆ =
      label R D c (labelBlock φ (edgeBracket R D c u v)) := by rw [hbr, apply_label]
  have hleib := LieDerivation.apply_lie_eq_add φ.1 (genVertex R D c u) (genVertex R D c v)
  rw [hφ, apply_genVertex, apply_genVertex, add_comm] at hleib
  have hlbl := congrArg GraphLie.labelPart hleib
  rwa [label_labelPart] at hlbl

private def vertexBracketBilin (D : Digraph V) (c : V → V → C) :
    (V →₀ R) →ₗ[R] (V →₀ R) →ₗ[R] (C →₀ R) where
  toFun p := { toFun := fun q ↦ ⁅vertex R D c p, vertex R D c q⁆.labelPart
               map_add' := fun q₁ q₂ ↦ by rw [vertex_add, lie_add, add_labelPart]
               map_smul' := fun r q ↦ by rw [vertex_smul, lie_smul, smul_labelPart]; rfl }
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    change ⁅vertex R D c (p₁ + p₂), vertex R D c q⁆.labelPart =
      ⁅vertex R D c p₁, vertex R D c q⁆.labelPart + ⁅vertex R D c p₂, vertex R D c q⁆.labelPart
    rw [vertex_add, add_lie, add_labelPart]
  map_smul' r p := LinearMap.ext fun q ↦ by
    change ⁅vertex R D c (r • p), vertex R D c q⁆.labelPart =
      r • ⁅vertex R D c p, vertex R D c q⁆.labelPart
    rw [vertex_smul, smul_lie, smul_labelPart]

private theorem bracket_eq_bracket_vertex (x y : GraphLie R D c) :
    ⁅x, y⁆ = ⁅vertex R D c x.vertexPart, vertex R D c y.vertexPart⁆ := by
  conv_lhs => rw [eq_vertex_add_label x, eq_vertex_add_label y]
  rw [add_lie, lie_add, lie_add, label_bracket, bracket_label, bracket_label,
    add_zero, add_zero, add_zero]

private theorem mkOfCompatibleBlockPair_leibniz
    {A : (V →₀ R) →ₗ[R] (V →₀ R)} {B : (C →₀ R) →ₗ[R] (C →₀ R)}
    (hAB : IsCompatibleBlockPair R D c A B) (x y : GraphLie R D c) :
    ((vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
      (labelLinearMap R D c).comp (B.comp (labelProj R D c))) ⁅x, y⁆ =
    ⁅x, ((vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
      (labelLinearMap R D c).comp (B.comp (labelProj R D c))) y⁆ -
    ⁅y, ((vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
      (labelLinearMap R D c).comp (B.comp (labelProj R D c))) x⁆ := by
  let f : GraphLie R D c →ₗ[R] GraphLie R D c :=
    (vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
      (labelLinearMap R D c).comp (B.comp (labelProj R D c))
  have hf_apply : ∀ z : GraphLie R D c,
      f z = vertex R D c (A z.vertexPart) + label R D c (B z.labelPart) := fun z ↦ by
    simp only [f, LinearMap.add_apply, LinearMap.comp_apply, vertexLinearMap_apply,
      labelLinearMap_apply, vertexProj_apply, labelProj_apply]
  have hbilin : (vertexBracketBilin D c).compr₂ B =
      (vertexBracketBilin D c).comp A + (vertexBracketBilin D c).compl₂ A := by
    apply Finsupp.lhom_ext'; intro u; apply LinearMap.ext_ring
    apply Finsupp.lhom_ext'; intro v; apply LinearMap.ext_ring
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply]
    dsimp only [vertexBracketBilin, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finsupp.lsingle_apply, ← genVertex_def, bracket_genVertex_genVertex,
      label_labelPart, ← add_labelPart]
    exact hAB u v
  have hxy := LinearMap.congr_fun (LinearMap.congr_fun hbilin x.vertexPart) y.vertexPart
  simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply] at hxy
  change f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆
  have h1 : f ⁅x, y⁆ = label R D c (B ⁅x, y⁆.labelPart) := by
    rw [hf_apply, lie_vertexPart, map_zero, vertex_zero, zero_add]
  have h2 : ⁅x, f y⁆ - ⁅y, f x⁆ =
      label R D c (vertexBracketBilin D c (A x.vertexPart) y.vertexPart +
        vertexBracketBilin D c x.vertexPart (A y.vertexPart)) := by
    rw [sub_eq_add_neg, lie_skew (f x) y, add_comm, hf_apply x, hf_apply y]
    have hx_v : (vertex R D c (A x.vertexPart) + label R D c (B x.labelPart)).vertexPart =
        A x.vertexPart := by rw [add_vertexPart, vertex_vertexPart, label_vertexPart, add_zero]
    have hy_v : (vertex R D c (A y.vertexPart) + label R D c (B y.labelPart)).vertexPart =
        A y.vertexPart := by rw [add_vertexPart, vertex_vertexPart, label_vertexPart, add_zero]
    ext : 1
    · rw [add_vertexPart, lie_vertexPart, lie_vertexPart, add_zero, label_vertexPart]
    · rw [add_labelPart, label_labelPart,
        bracket_eq_bracket_vertex (vertex R D c (A x.vertexPart) + label R D c (B x.labelPart)) y,
        bracket_eq_bracket_vertex x (vertex R D c (A y.vertexPart) + label R D c (B y.labelPart)),
        hx_v, hy_v]; rfl
  rw [h1, h2, bracket_eq_bracket_vertex x y]
  exact congrArg (label R D c) hxy

/-- Assembles a compatible pair of linear endomorphisms `(A, B)` into a strata-preserving
derivation of `GraphLie R D c`. -/
def mkOfCompatibleBlockPair {A : (V →₀ R) →ₗ[R] (V →₀ R)} {B : (C →₀ R) →ₗ[R] (C →₀ R)}
    (hAB : IsCompatibleBlockPair R D c A B) : strataPreservingDerivations R D c :=
  ⟨⟨(vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
      (labelLinearMap R D c).comp (B.comp (labelProj R D c)),
    fun x y ↦ by exact mkOfCompatibleBlockPair_leibniz hAB x y⟩,
   ⟨fun x hx ↦ by
      rw [mem_stratumNegOne_iff] at hx ⊢
      change (((vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
        (labelLinearMap R D c).comp (B.comp (labelProj R D c))) x).labelPart = 0
      simp only [LinearMap.add_apply, LinearMap.comp_apply, vertexLinearMap_apply,
        labelLinearMap_apply, vertexProj_apply, labelProj_apply]
      rw [add_labelPart, hx, map_zero, label_zero, zero_labelPart, add_zero, vertex_labelPart],
    fun z hz ↦ by
      rw [mem_stratumNegTwo_iff] at hz ⊢
      change (((vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
        (labelLinearMap R D c).comp (B.comp (labelProj R D c))) z).vertexPart = 0
      simp only [LinearMap.add_apply, LinearMap.comp_apply, vertexLinearMap_apply,
        labelLinearMap_apply, vertexProj_apply, labelProj_apply]
      rw [add_vertexPart, hz, map_zero, vertex_zero, zero_vertexPart, zero_add,
        label_vertexPart]⟩⟩

/-- Action of `mkOfCompatibleBlockPair` on an element of `GraphLie R D c`. -/
theorem mkOfCompatibleBlockPair_apply {A : (V →₀ R) →ₗ[R] (V →₀ R)}
    {B : (C →₀ R) →ₗ[R] (C →₀ R)} (hAB : IsCompatibleBlockPair R D c A B) (x : GraphLie R D c) :
    (mkOfCompatibleBlockPair hAB).1 x =
      vertex R D c (A x.vertexPart) + label R D c (B x.labelPart) := by
  change ((vertexLinearMap R D c).comp (A.comp (vertexProj R D c)) +
    (labelLinearMap R D c).comp (B.comp (labelProj R D c))) x = _
  simp only [LinearMap.add_apply, LinearMap.comp_apply, vertexLinearMap_apply,
    labelLinearMap_apply, vertexProj_apply, labelProj_apply]

@[simp, grind =] theorem vertexBlock_mkOfCompatibleBlockPair {A : (V →₀ R) →ₗ[R] (V →₀ R)}
    {B : (C →₀ R) →ₗ[R] (C →₀ R)} (hAB : IsCompatibleBlockPair R D c A B) :
    vertexBlock (mkOfCompatibleBlockPair hAB) = A := by
  apply LinearMap.ext; intro x
  rw [vertexBlock_def, mkOfCompatibleBlockPair_apply, vertex_labelPart, map_zero, label_zero,
    add_zero, vertex_vertexPart, vertex_vertexPart]

@[simp, grind =] theorem labelBlock_mkOfCompatibleBlockPair {A : (V →₀ R) →ₗ[R] (V →₀ R)}
    {B : (C →₀ R) →ₗ[R] (C →₀ R)} (hAB : IsCompatibleBlockPair R D c A B) :
    labelBlock (mkOfCompatibleBlockPair hAB) = B := by
  apply LinearMap.ext; intro z
  rw [labelBlock_def, mkOfCompatibleBlockPair_apply, label_vertexPart, map_zero, vertex_zero,
    zero_add, label_labelPart, label_labelPart]

end CompatibleBlockLemmas

variable (R : Type*) {V C : Type*} [CommRing R] (D : Digraph V) (c : V → V → C)

/-- The `R`-submodule of compatible block endomorphism pairs `(A, B)` in
`((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R))`. -/
def compatibleBlockSubmodule :
    Submodule R (((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R))) where
  carrier := {p | IsCompatibleBlockPair R D c p.1 p.2}
  zero_mem' := by
    have h := isCompatibleBlockPair_blocks (0 : strataPreservingDerivations R D c)
    rwa [map_zero, map_zero] at h
  add_mem' hp hq := by
    have h := isCompatibleBlockPair_blocks (mkOfCompatibleBlockPair hp + mkOfCompatibleBlockPair hq)
    rwa [map_add, map_add, vertexBlock_mkOfCompatibleBlockPair,
      vertexBlock_mkOfCompatibleBlockPair, labelBlock_mkOfCompatibleBlockPair,
      labelBlock_mkOfCompatibleBlockPair] at h
  smul_mem' r _ hp := by
    have h := isCompatibleBlockPair_blocks (r • mkOfCompatibleBlockPair hp)
    rwa [map_smul, map_smul, vertexBlock_mkOfCompatibleBlockPair,
      labelBlock_mkOfCompatibleBlockPair] at h

/-- Definitional carrier expansion of `compatibleBlockSubmodule`. -/
theorem compatibleBlockSubmodule_def :
    (compatibleBlockSubmodule R D c :
      Set (((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R)))) =
      {p | IsCompatibleBlockPair R D c p.1 p.2} := by rfl

section CompatibleBlockEquivs
variable {R D c}

@[simp, grind =] theorem mem_compatibleBlockSubmodule_iff
    {p : ((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R))} :
    p ∈ compatibleBlockSubmodule R D c ↔ IsCompatibleBlockPair R D c p.1 p.2 := by rfl

/-- `compatibleBlockSubmodule R D c` is closed under componentwise endomorphism commutators. -/
theorem lie_mem_compatibleBlockSubmodule
    {p q : ((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R))}
    (hp : p ∈ compatibleBlockSubmodule R D c) (hq : q ∈ compatibleBlockSubmodule R D c) :
    (⁅p.1, q.1⁆, ⁅p.2, q.2⁆) ∈ compatibleBlockSubmodule R D c := by
  rw [mem_compatibleBlockSubmodule_iff] at hp hq ⊢
  have h := isCompatibleBlockPair_blocks ⁅mkOfCompatibleBlockPair hp, mkOfCompatibleBlockPair hq⁆
  rwa [vertexBlock_lie, labelBlock_lie, vertexBlock_mkOfCompatibleBlockPair,
    vertexBlock_mkOfCompatibleBlockPair, labelBlock_mkOfCompatibleBlockPair,
    labelBlock_mkOfCompatibleBlockPair] at h

/-- Componentwise commutator bracket on `compatibleBlockSubmodule R D c`. -/
instance instBracketCompatibleBlockSubmodule :
    Bracket (compatibleBlockSubmodule R D c) (compatibleBlockSubmodule R D c) where
  bracket p q := ⟨(⁅p.1.1, q.1.1⁆, ⁅p.1.2, q.1.2⁆), lie_mem_compatibleBlockSubmodule p.2 q.2⟩

@[simp, grind =] theorem coe_lie_compatibleBlockSubmodule (p q : compatibleBlockSubmodule R D c) :
    ((⁅p, q⁆ : compatibleBlockSubmodule R D c) :
      ((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R))) =
      (⁅p.1.1, q.1.1⁆, ⁅p.1.2, q.1.2⁆) := by
  rfl

private lemma compatibleBlockSubmodule_add_lie (x y z : compatibleBlockSubmodule R D c) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  apply Subtype.ext; apply Prod.ext <;>
    (simp only [coe_lie_compatibleBlockSubmodule, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
      Ring.lie_def, add_mul, mul_add]; abel)

private lemma compatibleBlockSubmodule_lie_add (x y z : compatibleBlockSubmodule R D c) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  apply Subtype.ext; apply Prod.ext <;>
    (simp only [coe_lie_compatibleBlockSubmodule, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
      Ring.lie_def, add_mul, mul_add]; abel)

private lemma compatibleBlockSubmodule_lie_self (x : compatibleBlockSubmodule R D c) :
    ⁅x, x⁆ = 0 := by
  apply Subtype.ext; apply Prod.ext <;>
    simp only [coe_lie_compatibleBlockSubmodule, Submodule.coe_zero, Prod.fst_zero,
      Prod.snd_zero, Ring.lie_def, sub_self]

private lemma compatibleBlockSubmodule_leibniz_lie (x y z : compatibleBlockSubmodule R D c) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  apply Subtype.ext; apply Prod.ext <;>
    (simp only [coe_lie_compatibleBlockSubmodule, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
      Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel)

private lemma compatibleBlockSubmodule_lie_smul (t : R) (x y : compatibleBlockSubmodule R D c) :
    ⁅x, t • y⁆ = t • ⁅x, y⁆ := by
  apply Subtype.ext; apply Prod.ext <;> simp only [coe_lie_compatibleBlockSubmodule,
    SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, Ring.lie_def, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_sub]

/-- Lie ring structure on `compatibleBlockSubmodule R D c` under componentwise commutator. -/
instance instLieRingCompatibleBlockSubmodule : LieRing (compatibleBlockSubmodule R D c) :=
  @LieRing.mk (compatibleBlockSubmodule R D c)
    (@Submodule.addCommGroup R _ _
      (@Prod.instAddCommGroup _ _ LinearMap.addCommGroup LinearMap.addCommGroup) _
      (compatibleBlockSubmodule R D c))
    instBracketCompatibleBlockSubmodule
    (fun x y z ↦ by exact compatibleBlockSubmodule_add_lie x y z)
    (fun x y z ↦ by exact compatibleBlockSubmodule_lie_add x y z)
    (fun x ↦ by exact compatibleBlockSubmodule_lie_self x)
    (fun x y z ↦ by exact compatibleBlockSubmodule_leibniz_lie x y z)

/-- `R`-Lie algebra structure on `compatibleBlockSubmodule R D c` under componentwise commutator. -/
instance instLieAlgebraCompatibleBlockSubmodule :
    _root_.LieAlgebra R (compatibleBlockSubmodule R D c) :=
  @_root_.LieAlgebra.mk R (compatibleBlockSubmodule R D c) _
    instLieRingCompatibleBlockSubmodule
    (Submodule.module (compatibleBlockSubmodule R D c))
    (fun t x y ↦ by exact compatibleBlockSubmodule_lie_smul t x y)

variable (R D c) in
/-- Canonical `R`-linear equivalence between strata-preserving derivations of `GraphLie R D c` and
compatible block pairs `(A, B) ∈ compatibleBlockSubmodule R D c`. -/
def strataPreservingDerivationsEquiv :
    strataPreservingDerivations R D c ≃ₗ[R] compatibleBlockSubmodule R D c where
  toFun φ := ⟨(vertexBlock φ, labelBlock φ), isCompatibleBlockPair_blocks φ⟩
  invFun p := mkOfCompatibleBlockPair p.2
  left_inv φ := ext_of_blocks
    (vertexBlock_mkOfCompatibleBlockPair (isCompatibleBlockPair_blocks φ))
    (labelBlock_mkOfCompatibleBlockPair (isCompatibleBlockPair_blocks φ))
  right_inv p := Subtype.ext (Prod.ext
    (vertexBlock_mkOfCompatibleBlockPair p.2) (labelBlock_mkOfCompatibleBlockPair p.2))
  map_add' φ ψ := Subtype.ext (Prod.ext (map_add vertexBlock φ ψ) (map_add labelBlock φ ψ))
  map_smul' r φ := Subtype.ext (Prod.ext (map_smul vertexBlock r φ) (map_smul labelBlock r φ))

@[simp, grind =] theorem coe_strataPreservingDerivationsEquiv_apply
    (φ : strataPreservingDerivations R D c) :
    (strataPreservingDerivationsEquiv R D c φ :
      ((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R))) =
      (vertexBlock φ, labelBlock φ) := by rfl

@[simp, grind =] theorem strataPreservingDerivationsEquiv_symm_apply
    (p : compatibleBlockSubmodule R D c) :
    (strataPreservingDerivationsEquiv R D c).symm p =
      mkOfCompatibleBlockPair (mem_compatibleBlockSubmodule_iff.mp p.2) := by rfl

variable (R D c) in
/-- Canonical `R`-Lie algebra isomorphism between `strataPreservingDerivations R D c` and
`compatibleBlockSubmodule R D c`. -/
def strataPreservingDerivationsLieEquiv :
    strataPreservingDerivations R D c ≃ₗ⁅R⁆ compatibleBlockSubmodule R D c :=
  { strataPreservingDerivationsEquiv R D c with
    map_lie' := fun {_ _} ↦ Subtype.ext (Prod.ext (vertexBlock_lie _ _) (labelBlock_lie _ _)) }

@[simp, grind =] theorem coe_strataPreservingDerivationsLieEquiv_apply
    (φ : strataPreservingDerivations R D c) :
    (strataPreservingDerivationsLieEquiv R D c φ :
      ((V →₀ R) →ₗ[R] (V →₀ R)) × ((C →₀ R) →ₗ[R] (C →₀ R))) =
      (vertexBlock φ, labelBlock φ) := by rfl

@[simp, grind =] theorem strataPreservingDerivationsLieEquiv_symm_apply
    (p : compatibleBlockSubmodule R D c) :
    (strataPreservingDerivationsLieEquiv R D c).symm p =
      mkOfCompatibleBlockPair (mem_compatibleBlockSubmodule_iff.mp p.2) := by rfl
end CompatibleBlockEquivs
end CompatibleBlocks

/-! ### 5. Finite function-space and matrix-coordinate characterizations -/

section FiniteCoordinates
section PiEquiv
variable (R : Type*) {V C : Type*} [CommRing R] [Finite V] [Finite C]
  (D : Digraph V) (c : V → V → C)

/-- The `R`-submodule of compatible function-space linear map pairs
`((V → R) →ₗ[R] (V → R)) × ((C → R) →ₗ[R] (C → R))` when `V` and `C` are finite. -/
def compatiblePiSubmodule : Submodule R (((V → R) →ₗ[R] (V → R)) × ((C → R) →ₗ[R] (C → R))) :=
  (compatibleBlockSubmodule R D c).map (LinearEquiv.prodCongr
    (LinearEquiv.arrowCongr
      (Finsupp.linearEquivFunOnFinite R R V) (Finsupp.linearEquivFunOnFinite R R V))
    (LinearEquiv.arrowCongr
      (Finsupp.linearEquivFunOnFinite R R C) (Finsupp.linearEquivFunOnFinite R R C))).toLinearMap

/-- Canonical `R`-linear equivalence between `strataPreservingDerivations R D c` and
`compatiblePiSubmodule R D c` for finite `V` and `C`. -/
def strataPreservingDerivationsPiEquiv :
    strataPreservingDerivations R D c ≃ₗ[R] compatiblePiSubmodule R D c :=
  (strataPreservingDerivationsEquiv R D c).trans ((LinearEquiv.prodCongr
    (LinearEquiv.arrowCongr
      (Finsupp.linearEquivFunOnFinite R R V) (Finsupp.linearEquivFunOnFinite R R V))
    (LinearEquiv.arrowCongr
      (Finsupp.linearEquivFunOnFinite R R C) (Finsupp.linearEquivFunOnFinite R R C))).submoduleMap
    (compatibleBlockSubmodule R D c))

variable {R D c}
@[simp] theorem coe_strataPreservingDerivationsPiEquiv_apply_fst
    (φ : strataPreservingDerivations R D c) :
    (strataPreservingDerivationsPiEquiv R D c φ :
      ((V → R) →ₗ[R] (V → R)) × ((C → R) →ₗ[R] (C → R))).1 =
      (Finsupp.linearEquivFunOnFinite R R V).arrowCongr
        (Finsupp.linearEquivFunOnFinite R R V) (vertexBlock φ) := by rfl

@[simp] theorem coe_strataPreservingDerivationsPiEquiv_apply_snd
    (φ : strataPreservingDerivations R D c) :
    (strataPreservingDerivationsPiEquiv R D c φ :
      ((V → R) →ₗ[R] (V → R)) × ((C → R) →ₗ[R] (C → R))).2 =
      (Finsupp.linearEquivFunOnFinite R R C).arrowCongr
        (Finsupp.linearEquivFunOnFinite R R C) (labelBlock φ) := by rfl

@[simp] theorem vertexBlock_strataPreservingDerivationsPiEquiv_symm
    (p : compatiblePiSubmodule R D c) :
    (Finsupp.linearEquivFunOnFinite R R V).arrowCongr (Finsupp.linearEquivFunOnFinite R R V)
      (vertexBlock ((strataPreservingDerivationsPiEquiv R D c).symm p)) = p.1.1 :=
  congrArg Prod.fst (congrArg Subtype.val
    ((strataPreservingDerivationsPiEquiv R D c).apply_symm_apply p))

@[simp] theorem labelBlock_strataPreservingDerivationsPiEquiv_symm
    (p : compatiblePiSubmodule R D c) :
    (Finsupp.linearEquivFunOnFinite R R C).arrowCongr (Finsupp.linearEquivFunOnFinite R R C)
      (labelBlock ((strataPreservingDerivationsPiEquiv R D c).symm p)) = p.1.2 :=
  congrArg Prod.snd (congrArg Subtype.val
    ((strataPreservingDerivationsPiEquiv R D c).apply_symm_apply p))
end PiEquiv

section MatrixEquiv

/-- Decidable-equality-free `R`-linear equivalence between linear endomorphisms of `V →₀ R` and
`Matrix V V R` for finite `V`. -/
def finsuppEndEquivMatrix (R V : Type*) [CommRing R] [Fintype V] :
    ((V →₀ R) →ₗ[R] (V →₀ R)) ≃ₗ[R] Matrix V V R where
  toFun f := Matrix.of fun i j ↦ f (Finsupp.single j 1) i
  invFun M := (Finsupp.linearEquivFunOnFinite R R V).symm.toLinearMap.comp
    ((Matrix.mulVecLin M).comp (Finsupp.linearEquivFunOnFinite R R V).toLinearMap)
  left_inv f := by
    apply LinearMap.ext; intro x; ext i
    change (∑ j : V, f (Finsupp.single j 1) i * x j) = f x i
    conv_rhs => rw [← Finsupp.univ_sum_single x]
    rw [map_sum, finsupp_finset_sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : Finsupp.single j (x j) = x j • Finsupp.single j (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  right_inv M := by
    classical
    ext i j; change (∑ k : V, M i k * Finsupp.single j (1 : R) k) = M i j
    simp [Finsupp.single_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem finsuppEndEquivMatrix_apply {R V : Type*} [CommRing R] [Fintype V]
    (f : (V →₀ R) →ₗ[R] (V →₀ R)) (i j : V) :
    finsuppEndEquivMatrix R V f i j = f (Finsupp.single j 1) i := by rfl

@[simp, grind =] theorem finsuppEndEquivMatrix_symm_apply {R V : Type*} [CommRing R] [Fintype V]
    (M : Matrix V V R) (x : V →₀ R) (i : V) :
    (finsuppEndEquivMatrix R V).symm M x i = ∑ j : V, M i j * x j := by rfl

/-- Vertex-block matrix representation of a strata-preserving derivation for finite `V`. -/
def vertexMatrix {R V C : Type*} [CommRing R] [Fintype V] {D : Digraph V} {c : V → V → C} :
    strataPreservingDerivations R D c →ₗ[R] Matrix V V R :=
  (finsuppEndEquivMatrix R V).toLinearMap.comp vertexBlock

/-- Label-block matrix representation of a strata-preserving derivation for finite `C`. -/
def labelMatrix {R V C : Type*} [CommRing R] [Fintype C] {D : Digraph V} {c : V → V → C} :
    strataPreservingDerivations R D c →ₗ[R] Matrix C C R :=
  (finsuppEndEquivMatrix R C).toLinearMap.comp labelBlock

@[simp, grind =] theorem vertexMatrix_apply {R V C : Type*} [CommRing R] [Fintype V]
    {D : Digraph V} {c : V → V → C} (φ : strataPreservingDerivations R D c) (i j : V) :
    vertexMatrix φ i j = vertexBlock φ (Finsupp.single j 1) i := by rfl

@[simp, grind =] theorem labelMatrix_apply {R V C : Type*} [CommRing R] [Fintype C]
    {D : Digraph V} {c : V → V → C} (φ : strataPreservingDerivations R D c) (k l : C) :
    labelMatrix φ k l = labelBlock φ (Finsupp.single l 1) k := by rfl

/-- Coordinate matrix compatibility condition on `(M, N) ∈ Matrix V V R × Matrix C C R` for finite
vertex and label types `V` and `C`. -/
def IsCompatibleMatrixPair (R : Type*) {V C : Type*} [CommRing R] [Fintype V] [Fintype C]
    (D : Digraph V) (c : V → V → C) (M : Matrix V V R) (N : Matrix C C R) : Prop :=
  ∀ u v : V, ∀ k : C, ∑ l : C, N k l * edgeBracket R D c u v l =
    (∑ r : V, M r u * edgeBracket R D c r v k) + (∑ s : V, M s v * edgeBracket R D c u s k)

section MatrixLemmas
variable {R V C : Type*} [CommRing R] [Fintype V] [Fintype C] {D : Digraph V} {c : V → V → C}

/-- Definitional expansion of `IsCompatibleMatrixPair`. -/
theorem isCompatibleMatrixPair_def (M : Matrix V V R) (N : Matrix C C R) :
    IsCompatibleMatrixPair R D c M N ↔ ∀ u v : V, ∀ k : C,
      ∑ l : C, N k l * edgeBracket R D c u v l =
        (∑ r : V, M r u * edgeBracket R D c r v k) +
          (∑ s : V, M s v * edgeBracket R D c u s k) := by rfl

/-- Compatibility of `(M, N)` in matrix coordinates is equivalent to `IsCompatibleBlockPair` of the
corresponding linear endomorphisms on `V →₀ R` and `C →₀ R`. -/
theorem isCompatibleBlockPair_finsuppEndEquivMatrix_symm_iff
    (M : Matrix V V R) (N : Matrix C C R) :
    IsCompatibleBlockPair R D c
        ((finsuppEndEquivMatrix R V).symm M) ((finsuppEndEquivMatrix R C).symm N) ↔
      IsCompatibleMatrixPair R D c M N := by
  rw [isCompatibleBlockPair_iff_sum, isCompatibleMatrixPair_def]
  refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
  have hMu : ∀ r : V, (finsuppEndEquivMatrix R V).symm M (Finsupp.single u 1) r = M r u :=
    fun r ↦ congr_fun (congr_fun ((finsuppEndEquivMatrix R V).right_inv M) r) u
  have hMv : ∀ s : V, (finsuppEndEquivMatrix R V).symm M (Finsupp.single v 1) s = M s v :=
    fun s ↦ congr_fun (congr_fun ((finsuppEndEquivMatrix R V).right_inv M) s) v
  rw [Finsupp.ext_iff]; refine forall_congr' fun k ↦ ?_
  have hrhs1 : ((((finsuppEndEquivMatrix R V).symm M) (Finsupp.single u 1)).sum fun r a ↦
      a • edgeBracket R D c r v) k = ∑ r : V, M r u * edgeBracket R D c r v k :=
    (finsupp_sum_smul_apply _ _ k).trans
      (Finset.sum_congr rfl fun r _ ↦ congrArg (· * edgeBracket R D c r v k) (hMu r))
  have hrhs2 : ((((finsuppEndEquivMatrix R V).symm M) (Finsupp.single v 1)).sum fun s b ↦
      b • edgeBracket R D c u s) k = ∑ s : V, M s v * edgeBracket R D c u s k :=
    (finsupp_sum_smul_apply _ _ k).trans
      (Finset.sum_congr rfl fun s _ ↦ congrArg (· * edgeBracket R D c u s k) (hMv s))
  rw [finsuppEndEquivMatrix_symm_apply N (edgeBracket R D c u v) k, Finsupp.add_apply, hrhs1, hrhs2]

variable (R D c) in
/-- The `R`-submodule of compatible matrix pairs `(M, N) ∈ Matrix V V R × Matrix C C R` for finite
`V` and `C`. -/
def compatibleMatrixSubmodule : Submodule R (Matrix V V R × Matrix C C R) where
  carrier := {p | IsCompatibleMatrixPair R D c p.1 p.2}
  zero_mem' _ _ _ := by simp
  add_mem' hp hq u v k := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      hp u v k, hq u v k]; ring
  smul_mem' r _ hp u v k := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, hp u v k, mul_add]

@[simp, grind =] theorem mem_compatibleMatrixSubmodule_iff {p : Matrix V V R × Matrix C C R} :
    p ∈ compatibleMatrixSubmodule R D c ↔ IsCompatibleMatrixPair R D c p.1 p.2 := by rfl

variable (R D c) in
/-- Canonical `R`-linear equivalence between `strataPreservingDerivations R D c` and
`compatibleMatrixSubmodule R D c` when `V` and `C` are finite. -/
def strataPreservingDerivationsMatrixEquiv :
    strataPreservingDerivations R D c ≃ₗ[R] compatibleMatrixSubmodule R D c where
  toFun φ := ⟨(vertexMatrix φ, labelMatrix φ), by
    rw [mem_compatibleMatrixSubmodule_iff, ← isCompatibleBlockPair_finsuppEndEquivMatrix_symm_iff]
    have hv : (finsuppEndEquivMatrix R V).symm (vertexMatrix φ) = vertexBlock φ :=
      (finsuppEndEquivMatrix R V).symm_apply_apply (vertexBlock φ)
    have hl : (finsuppEndEquivMatrix R C).symm (labelMatrix φ) = labelBlock φ :=
      (finsuppEndEquivMatrix R C).symm_apply_apply (labelBlock φ)
    rw [hv, hl]; exact isCompatibleBlockPair_blocks φ⟩
  invFun p := mkOfCompatibleBlockPair
    ((isCompatibleBlockPair_finsuppEndEquivMatrix_symm_iff p.1.1 p.1.2).mpr p.2)
  left_inv φ := ext_of_blocks
    ((vertexBlock_mkOfCompatibleBlockPair _).trans
      ((finsuppEndEquivMatrix R V).symm_apply_apply (vertexBlock φ)))
    ((labelBlock_mkOfCompatibleBlockPair _).trans
      ((finsuppEndEquivMatrix R C).symm_apply_apply (labelBlock φ)))
  right_inv p := Subtype.ext (Prod.ext
    ((congrArg (finsuppEndEquivMatrix R V) (vertexBlock_mkOfCompatibleBlockPair _)).trans
      ((finsuppEndEquivMatrix R V).apply_symm_apply p.1.1))
    ((congrArg (finsuppEndEquivMatrix R C) (labelBlock_mkOfCompatibleBlockPair _)).trans
      ((finsuppEndEquivMatrix R C).apply_symm_apply p.1.2)))
  map_add' φ ψ := Subtype.ext (Prod.ext (map_add vertexMatrix φ ψ) (map_add labelMatrix φ ψ))
  map_smul' r φ := Subtype.ext (Prod.ext (map_smul vertexMatrix r φ) (map_smul labelMatrix r φ))

@[simp, grind =] theorem coe_strataPreservingDerivationsMatrixEquiv_apply
    (φ : strataPreservingDerivations R D c) :
    (strataPreservingDerivationsMatrixEquiv R D c φ : Matrix V V R × Matrix C C R) =
      (vertexMatrix φ, labelMatrix φ) := by rfl

@[simp, grind =] theorem vertexMatrix_strataPreservingDerivationsMatrixEquiv_symm
    (p : compatibleMatrixSubmodule R D c) :
    vertexMatrix ((strataPreservingDerivationsMatrixEquiv R D c).symm p) = p.1.1 :=
  congrArg Prod.fst (congrArg Subtype.val
    ((strataPreservingDerivationsMatrixEquiv R D c).apply_symm_apply p))

@[simp, grind =] theorem labelMatrix_strataPreservingDerivationsMatrixEquiv_symm
    (p : compatibleMatrixSubmodule R D c) :
    labelMatrix ((strataPreservingDerivationsMatrixEquiv R D c).symm p) = p.1.2 :=
  congrArg Prod.snd (congrArg Subtype.val
    ((strataPreservingDerivationsMatrixEquiv R D c).apply_symm_apply p))
end MatrixLemmas
end MatrixEquiv
end FiniteCoordinates

/-! ### 6. Concrete witness: the 3-dimensional Heisenberg graph `0 → 1` -/

section HeisenbergWitness

/-- The oriented single-edge digraph `0 → 1` on `Fin 2`, whose `GraphLie` over `R` with a single
label in `Unit` is the 3-dimensional Heisenberg Lie algebra. -/
def heisenbergDigraph : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

/-- The unique constant `Unit`-valued edge labeling on `Fin 2`. -/
def heisenbergLabel : Fin 2 → Fin 2 → Unit := fun _ _ ↦ ()

@[simp, grind =] theorem heisenbergDigraph_adj (u v : Fin 2) :
    heisenbergDigraph.Adj u v ↔ u = 0 ∧ v = 1 := by rfl

@[simp, grind =] theorem heisenbergLabel_apply (u v : Fin 2) :
    heisenbergLabel u v = () := by rfl

/-- `heisenbergDigraph` is oriented. -/
theorem isOriented_heisenbergDigraph : heisenbergDigraph.IsOriented := by
  rintro u v ⟨rfl, rfl⟩ ⟨h, -⟩; exact absurd h (by decide)

section HeisenbergOverRing
variable {R : Type*} [CommRing R]

/-- For the Heisenberg graph `0 → 1`, a pair `(M, N)` in
`Matrix (Fin 2) (Fin 2) R × Matrix Unit Unit R` is compatible if and only if the scalar central
action `N () ()` equals the trace `M 0 0 + M 1 1`. -/
theorem isCompatibleMatrixPair_heisenberg_iff
    (M : Matrix (Fin 2) (Fin 2) R) (N : Matrix Unit Unit R) :
    IsCompatibleMatrixPair R heisenbergDigraph heisenbergLabel M N ↔
      N () () = M 0 0 + M 1 1 := by
  have h01 : edgeBracket R heisenbergDigraph heisenbergLabel 0 1 () = 1 := by
    rw [edgeBracket_of_adj (D := heisenbergDigraph) (c := heisenbergLabel) ⟨rfl, rfl⟩
      (fun ⟨h, _⟩ ↦ absurd h (by decide))]; simp
  have h10 : edgeBracket R heisenbergDigraph heisenbergLabel 1 0 () = -1 := by
    rw [edgeBracket_of_rev (D := heisenbergDigraph) (c := heisenbergLabel) ⟨rfl, rfl⟩
      (fun ⟨h, _⟩ ↦ absurd h (by decide))]; simp
  have h00 : edgeBracket R heisenbergDigraph heisenbergLabel 0 0 () = 0 := by
    rw [edgeBracket_self 0, Finsupp.coe_zero, Pi.zero_apply]
  have h11 : edgeBracket R heisenbergDigraph heisenbergLabel 1 1 () = 0 := by
    rw [edgeBracket_self 1, Finsupp.coe_zero, Pi.zero_apply]
  rw [isCompatibleMatrixPair_def]
  refine ⟨fun h ↦ ?_, fun hMN u v k ↦ ?_⟩
  · have h' := h 0 1 ()
    simp only [Fintype.univ_punit, Finset.sum_singleton, Fin.sum_univ_two, h01, h11, h00,
      mul_one, mul_zero, add_zero, zero_add] at h'
    exact h'
  · rcases k with ⟨⟩
    fin_cases u <;> fin_cases v <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fintype.univ_punit, Finset.sum_singleton,
        Fin.sum_univ_two, h00, h01, h10, h11, hMN] <;> ring

variable (R) in
/-- Explicit `R`-linear equivalence between strata-preserving derivations of the 3-dimensional
Heisenberg graph Lie algebra and `2 × 2` matrices `Matrix (Fin 2) (Fin 2) R`. -/
def heisenbergStrataDerivEquivMatrix :
    strataPreservingDerivations R heisenbergDigraph heisenbergLabel ≃ₗ[R]
      Matrix (Fin 2) (Fin 2) R :=
  (strataPreservingDerivationsMatrixEquiv R heisenbergDigraph heisenbergLabel).trans
    { toFun := fun p ↦ p.1.1
      invFun := fun M ↦ ⟨(M, Matrix.of fun _ _ ↦ M 0 0 + M 1 1),
        (mem_compatibleMatrixSubmodule_iff).mpr
          ((isCompatibleMatrixPair_heisenberg_iff M _).mpr rfl)⟩
      left_inv := fun p ↦ by
        apply Subtype.ext; apply Prod.ext; · rfl
        ext ⟨⟩ ⟨⟩
        exact ((isCompatibleMatrixPair_heisenberg_iff p.1.1 p.1.2).mp
          ((mem_compatibleMatrixSubmodule_iff).mp p.2)).symm
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem heisenbergStrataDerivEquivMatrix_apply
    (φ : strataPreservingDerivations R heisenbergDigraph heisenbergLabel) :
    heisenbergStrataDerivEquivMatrix R φ = vertexMatrix φ := by rfl

@[simp, grind =] theorem vertexMatrix_heisenbergStrataDerivEquivMatrix_symm
    (M : Matrix (Fin 2) (Fin 2) R) :
    vertexMatrix ((heisenbergStrataDerivEquivMatrix R).symm M) = M :=
  (heisenbergStrataDerivEquivMatrix R).apply_symm_apply M

/-- On the Heisenberg graph, the central label-block scalar of
`(heisenbergStrataDerivEquivMatrix R).symm M` is the trace `M 0 0 + M 1 1`. -/
theorem labelMatrix_heisenbergStrataDerivEquivMatrix_symm
    (M : Matrix (Fin 2) (Fin 2) R) :
    labelMatrix ((heisenbergStrataDerivEquivMatrix R).symm M) () () = M 0 0 + M 1 1 :=
  congr_fun (congr_fun
    (labelMatrix_strataPreservingDerivationsMatrixEquiv_symm
      ⟨(M, Matrix.of fun _ _ ↦ M 0 0 + M 1 1),
        (mem_compatibleMatrixSubmodule_iff).mpr
          ((isCompatibleMatrixPair_heisenberg_iff M _).mpr rfl)⟩)
    ()) ()

/-- `strataPreservingDerivations` on the Heisenberg graph is a free `R`-module of rank `4`. -/
instance instModuleFreeHeisenbergStrataDeriv :
    Module.Free R (strataPreservingDerivations R heisenbergDigraph heisenbergLabel) :=
  Module.Free.of_equiv (heisenbergStrataDerivEquivMatrix R).symm

/-- `strataPreservingDerivations` on the Heisenberg graph is finitely generated over `R`. -/
instance instModuleFiniteHeisenbergStrataDeriv :
    Module.Finite R (strataPreservingDerivations R heisenbergDigraph heisenbergLabel) :=
  Module.Finite.equiv (heisenbergStrataDerivEquivMatrix R).symm

variable (R) in
/-- Over any commutative ring satisfying the strong rank condition, the Lie algebra of
strata-preserving derivations of the 3-dimensional Heisenberg graph Lie algebra has rank `4`. -/
@[simp] theorem finrank_strataPreservingDerivations_heisenberg [StrongRankCondition R] :
    Module.finrank R (strataPreservingDerivations R heisenbergDigraph heisenbergLabel) = 4 := by
  rw [LinearEquiv.finrank_eq (heisenbergStrataDerivEquivMatrix R),
    Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
end HeisenbergOverRing

/-- Over `ℚ`, the Lie algebra of strata-preserving derivations of the 3-dimensional Heisenberg
graph Lie algebra has dimension `4`. -/
theorem finrank_strataPreservingDerivations_heisenberg_rat :
    Module.finrank ℚ (strataPreservingDerivations ℚ heisenbergDigraph heisenbergLabel) = 4 :=
  finrank_strataPreservingDerivations_heisenberg ℚ

end HeisenbergWitness
end GraphLie
end PaperLib.LieAlgebra
