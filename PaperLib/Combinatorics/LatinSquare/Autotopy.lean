module

public import PaperLib.Combinatorics.LatinSquare.Order5
public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import PaperLib.GroupTheory.Finite.CompleteMapping.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Autotopy Groups, Group-Based Latin Squares, Kotlar's Semidirect Product, and Complete Mappings

This module develops the symmetry, loop-isotopy, and group-orthogonality theory of bundled Latin
squares on arbitrary (finite or infinite) carriers:

1. **Autotopy groups and reduced-square stabilizers (`LatinSquare.Autotopy`,
   `LatinSquare.Autotopy.rowColHom`, `LatinSquare.Isotopism.autotopyMulEquiv`,
   `LatinSquare.reducedAutSubgroup`, `LatinSquare.IsReducedAt.stabilizerMulEquiv`,
   `LatinSquare.IsReducedAt.stabilizerEquiv`)**: the group `Autotopy L` of self-isotopisms under
   function composition matching `Equiv.Perm α`, homomorphic projections to row/column/symbol
   permutations, injectivity of `(rowEquiv, colEquiv)` and finiteness on finite carriers, the left
   `MulAction` on `α × α`, conjugation transport along isotopisms, and the isomorphism between the
   `(e, e)`-stabilizer of a square reduced at `e` and the subgroup of `e`-fixing automorphisms of
   `(α, L)`.
2. **Group-based Latin squares and Albert's loop-isotopy theorem (`LatinSquare.IsGroupBased`,
   `LatinSquare.IsGroupBased.of_isotopic_mul`, `LatinSquare.isGroupBased_mul`,
   `LatinSquare.isGroupBased_add`, `LatinSquare.Isotopic.isGroupBased_iff`,
   `LatinSquare.IsGroupBased.prod`, `LatinSquare.isGroupBased_iff_assoc_of_isReducedAt`,
   `LatinSquare.not_isGroupBased_of_isReducedAt`)**: Latin squares isotopic to group Cayley tables,
   universe-polymorphic pullback along symbol bijections, closure under isotopy and direct products,
   and Albert's theorem that a Latin square reduced at `e` is group-based if and only if `L` is
   associative.
3. **Kotlar's semidirect-product theorem for group Cayley tables (`LatinSquare.mulAutDiagAction`,
   `LatinSquare.autotopyMulEquivSemidirectProduct`)**: explicit group isomorphism
   `((G × G) ⋊[mulAutDiagAction G] MulAut G) ≃* Autotopy (LatinSquare.mul G)` sending `⟨(a, b), φ⟩`
   to `(x ↦ a * φ x, y ↦ φ y * b⁻¹, z ↦ a * φ z * b⁻¹)` with inverse `τ ↦ ⟨(τ.rowEquiv 1,
   (τ.colEquiv 1)⁻¹), x ↦ (τ.rowEquiv 1)⁻¹ * τ.rowEquiv x⟩`.
4. **Complete mappings and Evans' orthogonal-mate equivalence (`LatinSquare.isTransversal_mul_iff`,
   `LatinSquare.hasTransversal_mul_iff`, `LatinSquare.completeMappingMate`,
   `LatinSquare.orthogonal_mul_completeMappingMate`,
   `LatinSquare.exists_orthogonal_mul_iff_hasCompleteMapping`,
   `LatinSquare.exists_orthogonal_iff_hasCompleteMapping_of_isotopic_mul`,
   `LatinSquare.not_exists_orthogonal_mul_perm_finThree`)**: exact equivalence between orthogonal
   mates of `LatinSquare.mul G` (or any square isotopic to it) and complete mappings on `G`, plus
   absence of orthogonal mates for the non-abelian Cayley square of `Equiv.Perm (Fin 3)`.
5. **Order-`5` separation and benchmark witnesses (`LatinSquare.isGroupBased_order5Rep_zero`,
   `LatinSquare.not_isGroupBased_order5Rep_one`, `LatinSquare.exists_orthogonal_order5Rep_zero`)**:
   separation of the two canonical order-`5` isotopy classes by `IsGroupBased`, and existence of an
   orthogonal mate for `order5Rep 0`.

## Main declarations

- `LatinSquare.Autotopy`, `LatinSquare.Autotopy.ext_row_col`, `LatinSquare.Autotopy.rowEquivHom`,
  `LatinSquare.Autotopy.colEquivHom`, `LatinSquare.Autotopy.symEquivHom`,
  `LatinSquare.Autotopy.rowColHom`, `LatinSquare.Autotopy.rowColHom_injective`: autotopy group,
  permutation homomorphisms, and `(rowEquiv, colEquiv)` faithfulness.
- `LatinSquare.Isotopism.autotopyMulEquiv`, `LatinSquare.reducedAutSubgroup`,
  `LatinSquare.IsReducedAt.stabilizerMulEquiv`, `LatinSquare.IsReducedAt.stabilizerEquiv`:
  conjugation of autotopy groups along isotopisms and reduced-square `(e, e)`-stabilizer
  characterization.
- `LatinSquare.IsGroupBased`, `LatinSquare.IsGroupBased.of_isotopic_mul`,
  `LatinSquare.isGroupBased_mul`, `LatinSquare.isGroupBased_add`,
  `LatinSquare.Isotopic.isGroupBased_iff`, `LatinSquare.IsGroupBased.prod`,
  `LatinSquare.isGroupBased_iff_assoc_of_isReducedAt`,
  `LatinSquare.not_isGroupBased_of_isReducedAt`: group-based Latin squares and Albert's associative
  loop-isotopy theorem.
- `LatinSquare.mulAutDiagAction`, `LatinSquare.autotopyMulEquivSemidirectProduct`: Kotlar's
  semidirect-product description of `Autotopy (LatinSquare.mul G)`.
- `LatinSquare.isTransversal_mul_iff`, `LatinSquare.hasTransversal_mul_iff`,
  `LatinSquare.completeMappingMate`, `LatinSquare.orthogonal_mul_completeMappingMate`,
  `LatinSquare.exists_orthogonal_mul_iff_hasCompleteMapping`,
  `LatinSquare.exists_orthogonal_iff_hasCompleteMapping_of_isotopic_mul`,
  `LatinSquare.not_exists_orthogonal_mul_perm_finThree`: complete mappings and Evans' orthogonal
  mate equivalence.
- `LatinSquare.isGroupBased_order5Rep_zero`, `LatinSquare.not_isGroupBased_order5Rep_one`,
  `LatinSquare.exists_orthogonal_order5Rep_zero`: nontrivial order-`5` benchmark witnesses.
-/

@[expose] public section

namespace LatinSquare

/-! ### 1. Autotopy group, homomorphic projections, cell action, and reduced stabilizers -/

section Autotopy

/-- An autotopy (self-isotopism) of a Latin square `L : LatinSquare α`, consisting of row, column,
and symbol permutations of `α` preserving `L`, equipped with group multiplication by function
composition matching `Equiv.Perm α`. -/
structure Autotopy {α : Type*} (L : LatinSquare α) extends Isotopism L L

namespace Autotopy

variable {α : Type*} {L : LatinSquare α}

/-- Two autotopies are equal when their row, column, and symbol permutations coincide. -/
@[ext]
theorem ext {τ₁ τ₂ : Autotopy L} (hrow : τ₁.rowEquiv = τ₂.rowEquiv)
    (hcol : τ₁.colEquiv = τ₂.colEquiv) (hsym : τ₁.symEquiv = τ₂.symEquiv) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; congr; exact Isotopism.ext hrow hcol hsym

/-- An autotopy of a Latin square is uniquely determined by its row and column permutations alone,
since every row of `L` is surjective onto `α`. -/
theorem ext_row_col {τ₁ τ₂ : Autotopy L} (hrow : τ₁.rowEquiv = τ₂.rowEquiv)
    (hcol : τ₁.colEquiv = τ₂.colEquiv) : τ₁ = τ₂ := by
  refine ext hrow hcol ?_
  ext z
  obtain ⟨j, hj⟩ := L.row_surjective z z
  calc
    τ₁.symEquiv z = τ₁.symEquiv (L z j) := by rw [hj]
    _ = L (τ₁.rowEquiv z) (τ₁.colEquiv j) := τ₁.map_apply z j
    _ = L (τ₂.rowEquiv z) (τ₂.colEquiv j) := by rw [hrow, hcol]
    _ = τ₂.symEquiv (L z j) := (τ₂.map_apply z j).symm
    _ = τ₂.symEquiv z := by rw [hj]

@[simp, grind =] lemma mk_rowEquiv (φ : Isotopism L L) : (⟨φ⟩ : Autotopy L).rowEquiv = φ.rowEquiv :=
  rfl

@[simp, grind =] lemma mk_colEquiv (φ : Isotopism L L) : (⟨φ⟩ : Autotopy L).colEquiv = φ.colEquiv :=
  rfl

@[simp, grind =] lemma mk_symEquiv (φ : Isotopism L L) : (⟨φ⟩ : Autotopy L).symEquiv = φ.symEquiv :=
  rfl

/-- Compatibility of the symbol permutation of an autotopy `τ` with its row and column
permutations. -/
theorem symEquiv_apply (τ : Autotopy L) (i j : α) :
    τ.symEquiv (L i j) = L (τ.rowEquiv i) (τ.colEquiv j) :=
  τ.map_apply i j

/-- Identity autotopy of `L`, acting as `1 : Equiv.Perm α` on rows, columns, and symbols. -/
instance instOne : One (Autotopy L) := ⟨⟨Isotopism.refl L⟩⟩

/-- Definitional unfolding of `1 : Autotopy L`. -/
lemma one_def : (1 : Autotopy L) = ⟨Isotopism.refl L⟩ := rfl

@[simp, grind =] lemma one_rowEquiv : (1 : Autotopy L).rowEquiv = 1 := rfl

@[simp, grind =] lemma one_colEquiv : (1 : Autotopy L).colEquiv = 1 := rfl

@[simp, grind =] lemma one_symEquiv : (1 : Autotopy L).symEquiv = 1 := rfl

/-- Composition of autotopies matching function composition in `Equiv.Perm α`:
`(τ₁ * τ₂).rowEquiv x = τ₁.rowEquiv (τ₂.rowEquiv x)`. -/
instance instMul : Mul (Autotopy L) := ⟨fun τ₁ τ₂ ↦ ⟨τ₂.toIsotopism.trans τ₁.toIsotopism⟩⟩

/-- Definitional unfolding of multiplication on `Autotopy L`. -/
lemma mul_def (τ₁ τ₂ : Autotopy L) : τ₁ * τ₂ = ⟨τ₂.toIsotopism.trans τ₁.toIsotopism⟩ := rfl

@[simp, grind =] lemma mul_rowEquiv (τ₁ τ₂ : Autotopy L) :
    (τ₁ * τ₂).rowEquiv = τ₁.rowEquiv * τ₂.rowEquiv := rfl

@[simp, grind =] lemma mul_colEquiv (τ₁ τ₂ : Autotopy L) :
    (τ₁ * τ₂).colEquiv = τ₁.colEquiv * τ₂.colEquiv := rfl

@[simp, grind =] lemma mul_symEquiv (τ₁ τ₂ : Autotopy L) :
    (τ₁ * τ₂).symEquiv = τ₁.symEquiv * τ₂.symEquiv := rfl

/-- Inverse of an autotopy, inverting its row, column, and symbol permutations. -/
instance instInv : Inv (Autotopy L) := ⟨fun τ ↦ ⟨τ.toIsotopism.symm⟩⟩

/-- Definitional unfolding of inversion on `Autotopy L`. -/
lemma inv_def (τ : Autotopy L) : τ⁻¹ = ⟨τ.toIsotopism.symm⟩ := rfl

@[simp, grind =] lemma inv_rowEquiv (τ : Autotopy L) : (τ⁻¹).rowEquiv = τ.rowEquiv⁻¹ := rfl

@[simp, grind =] lemma inv_colEquiv (τ : Autotopy L) : (τ⁻¹).colEquiv = τ.colEquiv⁻¹ := rfl

@[simp, grind =] lemma inv_symEquiv (τ : Autotopy L) : (τ⁻¹).symEquiv = τ.symEquiv⁻¹ := rfl

/-- Group structure on `Autotopy L` under function composition of isotopisms. -/
instance instGroup : Group (Autotopy L) where
  mul_assoc _ _ _ := by ext x <;> rfl
  one_mul _ := by ext x <;> rfl
  mul_one _ := by ext x <;> rfl
  inv_mul_cancel τ := by
    ext x
    · exact τ.rowEquiv.symm_apply_apply x
    · exact τ.colEquiv.symm_apply_apply x
    · exact τ.symEquiv.symm_apply_apply x

/-- `Autotopy L` is inhabited by the identity autotopy `1`. -/
instance instInhabited : Inhabited (Autotopy L) := ⟨1⟩

variable (L) in
/-- Group homomorphism projecting an autotopy of `L` to its row permutation. -/
def rowEquivHom : Autotopy L →* Equiv.Perm α where
  toFun τ := τ.rowEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Autotopy.rowEquivHom`. -/
lemma rowEquivHom_def : rowEquivHom L = ⟨⟨fun τ ↦ τ.rowEquiv, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma rowEquivHom_apply (τ : Autotopy L) : rowEquivHom L τ = τ.rowEquiv := rfl

variable (L) in
/-- Group homomorphism projecting an autotopy of `L` to its column permutation. -/
def colEquivHom : Autotopy L →* Equiv.Perm α where
  toFun τ := τ.colEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Autotopy.colEquivHom`. -/
lemma colEquivHom_def : colEquivHom L = ⟨⟨fun τ ↦ τ.colEquiv, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma colEquivHom_apply (τ : Autotopy L) : colEquivHom L τ = τ.colEquiv := rfl

variable (L) in
/-- Group homomorphism projecting an autotopy of `L` to its symbol permutation. -/
def symEquivHom : Autotopy L →* Equiv.Perm α where
  toFun τ := τ.symEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Autotopy.symEquivHom`. -/
lemma symEquivHom_def : symEquivHom L = ⟨⟨fun τ ↦ τ.symEquiv, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma symEquivHom_apply (τ : Autotopy L) : symEquivHom L τ = τ.symEquiv := rfl

variable (L) in
/-- Group homomorphism projecting an autotopy of `L` to its `(rowEquiv, colEquiv)` pair in
`Equiv.Perm α × Equiv.Perm α`. -/
def rowColHom : Autotopy L →* Equiv.Perm α × Equiv.Perm α :=
  (rowEquivHom L).prod (colEquivHom L)

/-- Definitional unfolding of `Autotopy.rowColHom`. -/
lemma rowColHom_def : rowColHom L = (rowEquivHom L).prod (colEquivHom L) := rfl

@[simp, grind =] lemma rowColHom_apply (τ : Autotopy L) :
    rowColHom L τ = (τ.rowEquiv, τ.colEquiv) := rfl

/-- The `(rowEquiv, colEquiv)` homomorphism `Autotopy.rowColHom L` is injective. -/
theorem rowColHom_injective : Function.Injective (rowColHom L) :=
  fun _ _ h ↦ ext_row_col (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

/-- On a finite carrier `α`, the autotopy group `Autotopy L` is finite. -/
instance instFinite [Finite α] : Finite (Autotopy L) :=
  Finite.of_injective (rowColHom L) rowColHom_injective

/-- Componentwise action of `Autotopy L` on `(r, c) : α × α` via `(τ.rowEquiv r, τ.colEquiv c)`. -/
instance instSMulProd : SMul (Autotopy L) (α × α) :=
  ⟨fun τ p ↦ (τ.rowEquiv p.1, τ.colEquiv p.2)⟩

/-- Definitional unfolding of the cell action `τ • p` for `τ : Autotopy L` and `p : α × α`. -/
lemma smul_def (τ : Autotopy L) (p : α × α) : τ • p = (τ.rowEquiv p.1, τ.colEquiv p.2) := rfl

@[simp, grind =] lemma smul_fst (τ : Autotopy L) (p : α × α) : (τ • p).1 = τ.rowEquiv p.1 := rfl

@[simp, grind =] lemma smul_snd (τ : Autotopy L) (p : α × α) : (τ • p).2 = τ.colEquiv p.2 := rfl

/-- Left `MulAction` of `Autotopy L` on the cell grid `α × α`. -/
instance instMulActionProd : MulAction (Autotopy L) (α × α) where
  one_smul _ := Prod.ext rfl rfl
  mul_smul _ _ _ := Prod.ext rfl rfl

@[grind =]
lemma mem_stabilizer_iff {τ : Autotopy L} {p : α × α} :
    τ ∈ MulAction.stabilizer (Autotopy L) p ↔ τ.rowEquiv p.1 = p.1 ∧ τ.colEquiv p.2 = p.2 := by
  rw [MulAction.mem_stabilizer_iff, Prod.ext_iff]; rfl

end Autotopy

namespace Isotopism

/-- Transport of autotopy groups along an isotopism `φ : Isotopism L₁ L₂`, conjugating each
autotopy `τ : Autotopy L₁` to `(φ.symm.trans τ.toIsotopism).trans φ`. -/
def autotopyMulEquiv {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) : Autotopy L₁ ≃* Autotopy L₂ where
  toFun τ := ⟨(φ.symm.trans τ.toIsotopism).trans φ⟩
  invFun τ' := ⟨(φ.trans τ'.toIsotopism).trans φ.symm⟩
  left_inv τ := by ext x <;> simp
  right_inv τ' := by ext x <;> simp
  map_mul' τ₁ τ₂ := by ext x <;> simp

/-- Definitional unfolding of `Isotopism.autotopyMulEquiv` on elements. -/
lemma autotopyMulEquiv_apply_def {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (τ : Autotopy L₁) :
    φ.autotopyMulEquiv τ = ⟨(φ.symm.trans τ.toIsotopism).trans φ⟩ := rfl

@[simp, grind =]
lemma autotopyMulEquiv_rowEquiv_apply {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (τ : Autotopy L₁) (x : β) :
    (φ.autotopyMulEquiv τ).rowEquiv x = φ.rowEquiv (τ.rowEquiv (φ.rowEquiv.symm x)) := rfl

@[simp, grind =]
lemma autotopyMulEquiv_colEquiv_apply {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (τ : Autotopy L₁) (y : β) :
    (φ.autotopyMulEquiv τ).colEquiv y = φ.colEquiv (τ.colEquiv (φ.colEquiv.symm y)) := rfl

@[simp, grind =]
lemma autotopyMulEquiv_symEquiv_apply {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (τ : Autotopy L₁) (z : β) :
    (φ.autotopyMulEquiv τ).symEquiv z = φ.symEquiv (τ.symEquiv (φ.symEquiv.symm z)) := rfl

@[simp]
lemma autotopyMulEquiv_symm {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) :
    φ.autotopyMulEquiv.symm = φ.symm.autotopyMulEquiv := rfl

@[simp]
lemma autotopyMulEquiv_refl {α : Type*} (L : LatinSquare α) :
    (Isotopism.refl L).autotopyMulEquiv = MulEquiv.refl (Autotopy L) := by
  ext τ x <;> rfl

/-- Functoriality of `Isotopism.autotopyMulEquiv` under composition of isotopisms. -/
theorem autotopyMulEquiv_trans {α β γ : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    {L₃ : LatinSquare γ} (φ : Isotopism L₁ L₂) (ψ : Isotopism L₂ L₃) :
    (φ.trans ψ).autotopyMulEquiv = φ.autotopyMulEquiv.trans ψ.autotopyMulEquiv := by
  ext τ x <;> rfl

/-- Equivariance of `Isotopism.autotopyMulEquiv` with respect to the cell `MulAction` along
`(x, y) ↦ (φ.rowEquiv x, φ.colEquiv y)`. -/
theorem autotopyMulEquiv_smul {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (τ : Autotopy L₁) (x y : α) :
    (φ.autotopyMulEquiv τ) • (φ.rowEquiv x, φ.colEquiv y) =
      (φ.rowEquiv (τ • (x, y)).1, φ.colEquiv (τ • (x, y)).2) := by
  ext <;> simp

end Isotopism

/-- The subgroup of permutations `β : Equiv.Perm α` fixing `e` and acting as quasigroup
automorphisms of `L` (`∀ x y, β (L x y) = L (β x) (β y)`). -/
def reducedAutSubgroup {α : Type*} (L : LatinSquare α) (e : α) : Subgroup (Equiv.Perm α) where
  carrier := {β | β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y)}
  one_mem' := ⟨rfl, fun _ _ ↦ rfl⟩
  mul_mem' {β₁ β₂} h₁ h₂ :=
    ⟨by change β₁ (β₂ e) = e; rw [h₂.1, h₁.1],
      fun x y ↦ by change β₁ (β₂ (L x y)) = L (β₁ (β₂ x)) (β₁ (β₂ y)); rw [h₂.2, h₁.2]⟩
  inv_mem' {β} h :=
    ⟨β.symm_apply_eq.mpr h.1.symm, fun x y ↦ β.symm_apply_eq.mpr <| by simp [h.2]⟩

/-- Definitional unfolding of the carrier of `LatinSquare.reducedAutSubgroup`. -/
lemma reducedAutSubgroup_carrier {α : Type*} (L : LatinSquare α) (e : α) :
    (L.reducedAutSubgroup e : Set (Equiv.Perm α)) =
      {β | β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y)} := rfl

@[simp, grind =]
lemma mem_reducedAutSubgroup_iff {α : Type*} {L : LatinSquare α} {e : α} {β : Equiv.Perm α} :
    β ∈ L.reducedAutSubgroup e ↔ β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y) := Iff.rfl

/-- If `L` is reduced at `e` and `τ` stabilizes `(e, e)`, then `τ.colEquiv = τ.symEquiv`. -/
theorem IsReducedAt.colEquiv_eq_symEquiv_of_mem_stabilizer {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) {τ : Autotopy L} (hτ : τ ∈ MulAction.stabilizer (Autotopy L) (e, e)) :
    τ.colEquiv = τ.symEquiv := by
  rw [isReducedAt_iff] at hL
  rw [Autotopy.mem_stabilizer_iff] at hτ
  ext y
  calc
    τ.colEquiv y = L e (τ.colEquiv y) := (hL.1 _).symm
    _ = L (τ.rowEquiv e) (τ.colEquiv y) := by rw [hτ.1]
    _ = τ.symEquiv (L e y) := (τ.map_apply e y).symm
    _ = τ.symEquiv y := by rw [hL.1]

/-- If `L` is reduced at `e` and `τ` stabilizes `(e, e)`, then `τ.rowEquiv = τ.symEquiv`. -/
theorem IsReducedAt.rowEquiv_eq_symEquiv_of_mem_stabilizer {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) {τ : Autotopy L} (hτ : τ ∈ MulAction.stabilizer (Autotopy L) (e, e)) :
    τ.rowEquiv = τ.symEquiv := by
  rw [isReducedAt_iff] at hL
  rw [Autotopy.mem_stabilizer_iff] at hτ
  ext x
  calc
    τ.rowEquiv x = L (τ.rowEquiv x) e := (hL.2 _).symm
    _ = L (τ.rowEquiv x) (τ.colEquiv e) := by rw [hτ.2]
    _ = τ.symEquiv (L x e) := (τ.map_apply x e).symm
    _ = τ.symEquiv x := by rw [hL.2]

/-- If `L` is reduced at `e` and `τ` stabilizes `(e, e)`, then `τ.symEquiv e = e`. -/
theorem IsReducedAt.symEquiv_eq_self_of_mem_stabilizer {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) {τ : Autotopy L} (hτ : τ ∈ MulAction.stabilizer (Autotopy L) (e, e)) :
    τ.symEquiv e = e := by
  rw [← hL.rowEquiv_eq_symEquiv_of_mem_stabilizer hτ]
  exact (Autotopy.mem_stabilizer_iff.mp hτ).1

/-- If `L` is reduced at `e` and `τ` stabilizes `(e, e)`, then `τ.symEquiv` is an automorphism of
the binary operation `L`. -/
theorem IsReducedAt.symEquiv_map_apply_of_mem_stabilizer {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) {τ : Autotopy L} (hτ : τ ∈ MulAction.stabilizer (Autotopy L) (e, e))
    (x y : α) :
    τ.symEquiv (L x y) = L (τ.symEquiv x) (τ.symEquiv y) := by
  have hrow := hL.rowEquiv_eq_symEquiv_of_mem_stabilizer hτ
  have hcol := hL.colEquiv_eq_symEquiv_of_mem_stabilizer hτ
  simpa [hrow, hcol] using τ.map_apply x y

/-- Group isomorphism between the `(e, e)`-stabilizer in `Autotopy L` of a Latin square `L` reduced
at `e` and the subgroup `L.reducedAutSubgroup e` of `e`-fixing automorphisms of `L`. -/
def IsReducedAt.stabilizerMulEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) :
    MulAction.stabilizer (Autotopy L) (e, e) ≃* L.reducedAutSubgroup e where
  toFun τ := ⟨τ.1.symEquiv, hL.symEquiv_eq_self_of_mem_stabilizer τ.2,
    hL.symEquiv_map_apply_of_mem_stabilizer τ.2⟩
  invFun β := ⟨⟨⟨β.1, β.1, β.1, β.2.2⟩⟩, Autotopy.mem_stabilizer_iff.mpr ⟨β.2.1, β.2.1⟩⟩
  left_inv τ := by
    ext : 1
    exact Autotopy.ext (hL.rowEquiv_eq_symEquiv_of_mem_stabilizer τ.2).symm
      (hL.colEquiv_eq_symEquiv_of_mem_stabilizer τ.2).symm rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
lemma IsReducedAt.coe_stabilizerMulEquiv_apply {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) (τ : MulAction.stabilizer (Autotopy L) (e, e)) :
    (hL.stabilizerMulEquiv τ : Equiv.Perm α) = τ.1.symEquiv := rfl

@[simp, grind =]
lemma IsReducedAt.stabilizerMulEquiv_symm_rowEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) (β : L.reducedAutSubgroup e) :
    (hL.stabilizerMulEquiv.symm β).1.rowEquiv = (β : Equiv.Perm α) := rfl

@[simp, grind =]
lemma IsReducedAt.stabilizerMulEquiv_symm_colEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) (β : L.reducedAutSubgroup e) :
    (hL.stabilizerMulEquiv.symm β).1.colEquiv = (β : Equiv.Perm α) := rfl

@[simp, grind =]
lemma IsReducedAt.stabilizerMulEquiv_symm_symEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) (β : L.reducedAutSubgroup e) :
    (hL.stabilizerMulEquiv.symm β).1.symEquiv = (β : Equiv.Perm α) := rfl

/-- Explicit bijection between `MulAction.stabilizer (Autotopy L) (e, e)` for a Latin square `L`
reduced at `e` and `{β : Equiv.Perm α // β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y)}`. -/
def IsReducedAt.stabilizerEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) :
    MulAction.stabilizer (Autotopy L) (e, e) ≃
      {β : Equiv.Perm α // β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y)} where
  toFun τ := ⟨τ.1.symEquiv, hL.symEquiv_eq_self_of_mem_stabilizer τ.2,
    hL.symEquiv_map_apply_of_mem_stabilizer τ.2⟩
  invFun β := ⟨⟨⟨β.1, β.1, β.1, β.2.2⟩⟩, Autotopy.mem_stabilizer_iff.mpr ⟨β.2.1, β.2.1⟩⟩
  left_inv τ := by
    ext : 1
    exact Autotopy.ext (hL.rowEquiv_eq_symEquiv_of_mem_stabilizer τ.2).symm
      (hL.colEquiv_eq_symEquiv_of_mem_stabilizer τ.2).symm rfl
  right_inv _ := rfl

/-- Definitional unfolding of `IsReducedAt.stabilizerEquiv` on elements. -/
lemma IsReducedAt.stabilizerEquiv_apply_def {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) (τ : MulAction.stabilizer (Autotopy L) (e, e)) :
    hL.stabilizerEquiv τ = ⟨τ.1.symEquiv, hL.symEquiv_eq_self_of_mem_stabilizer τ.2,
      hL.symEquiv_map_apply_of_mem_stabilizer τ.2⟩ := rfl

@[simp, grind =]
lemma IsReducedAt.coe_stabilizerEquiv_apply {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) (τ : MulAction.stabilizer (Autotopy L) (e, e)) :
    (hL.stabilizerEquiv τ : Equiv.Perm α) = τ.1.symEquiv := rfl

@[simp, grind =]
lemma IsReducedAt.stabilizerEquiv_symm_rowEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e)
    (β : {β : Equiv.Perm α // β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y)}) :
    (hL.stabilizerEquiv.symm β).1.rowEquiv = β.1 := rfl

@[simp, grind =]
lemma IsReducedAt.stabilizerEquiv_symm_colEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e)
    (β : {β : Equiv.Perm α // β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y)}) :
    (hL.stabilizerEquiv.symm β).1.colEquiv = β.1 := rfl

@[simp, grind =]
lemma IsReducedAt.stabilizerEquiv_symm_symEquiv {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e)
    (β : {β : Equiv.Perm α // β e = e ∧ ∀ x y, β (L x y) = L (β x) (β y)}) :
    (hL.stabilizerEquiv.symm β).1.symEquiv = β.1 := rfl

end Autotopy

/-! ### 2. Group-based Latin squares and Albert's loop-isotopy theorem -/

section GroupBased

universe u v

/-- A Latin square `L : LatinSquare α` (with `α : Type u`) is group-based when it is isotopic to
the Cayley multiplication square `LatinSquare.mul G` of some group `G : Type u`. -/
def IsGroupBased {α : Type u} (L : LatinSquare α) : Prop :=
  ∃ (G : Type u) (_ : Group G), L.Isotopic (LatinSquare.mul G)

/-- Definitional unfolding of `LatinSquare.IsGroupBased`. -/
lemma isGroupBased_def {α : Type u} (L : LatinSquare α) :
    L.IsGroupBased = ∃ (G : Type u) (_ : Group G), L.Isotopic (LatinSquare.mul G) := rfl

@[simp, grind =]
lemma isGroupBased_iff {α : Type u} {L : LatinSquare α} :
    L.IsGroupBased ↔ ∃ (G : Type u) (_ : Group G), L.Isotopic (LatinSquare.mul G) := Iff.rfl

/-- Universe-polymorphic introduction for `IsGroupBased`: if `L : LatinSquare α` is isotopic to
`LatinSquare.mul G` for a group `G` in any universe, pulling the group structure back along the
symbol equivalence equips `α` itself with a group structure whose Cayley table is isotopic to `L`.
-/
theorem IsGroupBased.of_isotopic_mul {α : Type u} {G : Type v} [Group G] {L : LatinSquare α}
    (h : L.Isotopic (LatinSquare.mul G)) : L.IsGroupBased := by
  obtain ⟨φ⟩ := isotopic_iff.mp h
  let e : α ≃ G := φ.symEquiv
  let grp : Group α :=
    { mul := fun x y ↦ e.symm (e x * e y)
      mul_assoc := fun x y z ↦ by
        change e.symm (e (e.symm (e x * e y)) * e z) = e.symm (e x * e (e.symm (e y * e z)))
        simp [mul_assoc]
      one := e.symm 1
      one_mul := fun x ↦ by
        change e.symm (e (e.symm 1) * e x) = x
        simp
      mul_one := fun x ↦ by
        change e.symm (e x * e (e.symm 1)) = x
        simp
      inv := fun x ↦ e.symm (e x)⁻¹
      inv_mul_cancel := fun x ↦ by
        change e.symm (e (e.symm (e x)⁻¹) * e x) = e.symm 1
        simp }
  refine ⟨α, grp, isotopic_iff.mpr ⟨⟨φ.rowEquiv.trans e.symm,
    φ.colEquiv.trans e.symm, Equiv.refl α, fun i j ↦ ?_⟩⟩⟩
  change L i j = e.symm (e (e.symm (φ.rowEquiv i)) * e (e.symm (φ.colEquiv j)))
  rw [e.apply_symm_apply, e.apply_symm_apply, ← mul_apply, ← φ.map_apply, e.symm_apply_apply]

/-- The Cayley multiplication Latin square `LatinSquare.mul G` of any group `G` is group-based. -/
theorem isGroupBased_mul (G : Type*) [Group G] : (LatinSquare.mul G).IsGroupBased :=
  ⟨G, inferInstance, Isotopic.refl _⟩

/-- The addition Latin square `LatinSquare.add A` of any additive group `A` is group-based. -/
theorem isGroupBased_add (A : Type*) [AddGroup A] : (LatinSquare.add A).IsGroupBased :=
  ⟨Multiplicative A, inferInstance, isotopic_iff.mpr ⟨⟨Multiplicative.ofAdd, Multiplicative.ofAdd,
    Multiplicative.ofAdd, fun _ _ ↦ ofAdd_add _ _⟩⟩⟩

/-- Being group-based is preserved under isotopy across arbitrary carrier universes. -/
theorem Isotopic.isGroupBased_iff {α : Type u} {β : Type v} {L₁ : LatinSquare α}
    {L₂ : LatinSquare β} (h : L₁.Isotopic L₂) :
    L₁.IsGroupBased ↔ L₂.IsGroupBased :=
  ⟨fun ⟨_, _, h₁⟩ ↦ IsGroupBased.of_isotopic_mul (h.symm.trans h₁),
    fun ⟨_, _, h₂⟩ ↦ IsGroupBased.of_isotopic_mul (h.trans h₂)⟩

/-- Direct product of two isotopisms `φ : Isotopism L₁ L₂` and `ψ : Isotopism M₁ M₂`. -/
def Isotopism.prod {α₁ β₁ α₂ β₂ : Type*} {L₁ : LatinSquare α₁} {L₂ : LatinSquare β₁}
    {M₁ : LatinSquare α₂} {M₂ : LatinSquare β₂}
    (φ : Isotopism L₁ L₂) (ψ : Isotopism M₁ M₂) :
    Isotopism (L₁.prod M₁) (L₂.prod M₂) where
  rowEquiv := φ.rowEquiv.prodCongr ψ.rowEquiv
  colEquiv := φ.colEquiv.prodCongr ψ.colEquiv
  symEquiv := φ.symEquiv.prodCongr ψ.symEquiv
  map_apply p q := Prod.ext (φ.map_apply p.1 q.1) (ψ.map_apply p.2 q.2)

/-- Direct products of isotopic Latin squares are isotopic. -/
theorem Isotopic.prod {α₁ β₁ α₂ β₂ : Type*} {L₁ : LatinSquare α₁} {L₂ : LatinSquare β₁}
    {M₁ : LatinSquare α₂} {M₂ : LatinSquare β₂}
    (hL : L₁.Isotopic L₂) (hM : M₁.Isotopic M₂) :
    (L₁.prod M₁).Isotopic (L₂.prod M₂) := by
  obtain ⟨φ⟩ := isotopic_iff.mp hL
  obtain ⟨ψ⟩ := isotopic_iff.mp hM
  exact isotopic_iff.mpr ⟨φ.prod ψ⟩

/-- The direct product of two group-based Latin squares is group-based. -/
theorem IsGroupBased.prod {α : Type u} {β : Type v} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (h₁ : L₁.IsGroupBased) (h₂ : L₂.IsGroupBased) :
    (L₁.prod L₂).IsGroupBased := by
  obtain ⟨G₁, _, hG₁⟩ := h₁
  obtain ⟨G₂, _, hG₂⟩ := h₂
  have hmul : (LatinSquare.mul G₁).prod (LatinSquare.mul G₂) = LatinSquare.mul (G₁ × G₂) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ <;> rfl
  exact IsGroupBased.of_isotopic_mul (hmul ▸ hG₁.prod hG₂)

/-- Albert's loop-isotopy theorem: a Latin square `L` reduced at `e : α` is group-based if and only
if the binary operation `L` is associative on `α`. -/
theorem isGroupBased_iff_assoc_of_isReducedAt {α : Type u} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) :
    L.IsGroupBased ↔ ∀ x y z : α, L (L x y) z = L x (L y z) := by
  rw [isReducedAt_iff] at hL
  refine ⟨fun ⟨G, _, hG⟩ x y z ↦ ?_, fun hassoc ↦ ?_⟩
  · obtain ⟨φ⟩ := isotopic_iff.mp hG
    have hC : ∀ b, φ.colEquiv b = (φ.rowEquiv e)⁻¹ * φ.symEquiv b := fun b ↦ by
      have hb : φ.symEquiv b = φ.rowEquiv e * φ.colEquiv b := by
        simpa [hL.1 b] using φ.map_apply e b
      rw [hb, inv_mul_cancel_left]
    have hR : ∀ a, φ.rowEquiv a = φ.symEquiv a * (φ.colEquiv e)⁻¹ := fun a ↦ by
      have ha : φ.symEquiv a = φ.rowEquiv a * φ.colEquiv e := by
        simpa [hL.2 a] using φ.map_apply a e
      rw [ha, mul_inv_cancel_right]
    have he : (φ.symEquiv e)⁻¹ = (φ.colEquiv e)⁻¹ * (φ.rowEquiv e)⁻¹ := by
      have h0 : φ.symEquiv e = φ.rowEquiv e * φ.colEquiv e := by
        simpa [hL.1 e] using φ.map_apply e e
      rw [h0, mul_inv_rev]
    let ψ : α → G := fun a ↦ φ.symEquiv a * (φ.symEquiv e)⁻¹
    have hψ_mul : ∀ a b, ψ (L a b) = ψ a * ψ b := fun a b ↦ by
      have hab : φ.symEquiv (L a b) = φ.symEquiv a * (φ.symEquiv e)⁻¹ * φ.symEquiv b := by
        calc
          φ.symEquiv (L a b) = φ.rowEquiv a * φ.colEquiv b := φ.map_apply a b
          _ = (φ.symEquiv a * (φ.colEquiv e)⁻¹) * ((φ.rowEquiv e)⁻¹ * φ.symEquiv b) := by
            rw [hR a, hC b]
          _ = φ.symEquiv a * ((φ.colEquiv e)⁻¹ * (φ.rowEquiv e)⁻¹) * φ.symEquiv b := by
            simp only [mul_assoc]
          _ = φ.symEquiv a * (φ.symEquiv e)⁻¹ * φ.symEquiv b := by rw [he]
      dsimp only [ψ]
      rw [hab, mul_assoc]
    have hψ_eq : ψ (L (L x y) z) = ψ (L x (L y z)) := by
      rw [hψ_mul, hψ_mul, mul_assoc, ← hψ_mul, ← hψ_mul]
    exact φ.symEquiv.injective (mul_right_cancel hψ_eq)
  · let grp : Group α :=
      { mul := L
        mul_assoc := hassoc
        one := e
        one_mul := hL.1
        mul_one := hL.2
        inv := fun x ↦ L.rdiv e x
        inv_mul_cancel := fun x ↦ L.apply_rdiv e x }
    have heq : L = @LatinSquare.mul α grp := by
      ext i j
      rfl
    exact ⟨α, grp, heq ▸ Isotopic.refl L⟩

/-- Non-associativity criterion from Albert's theorem: if `L` is reduced at `e` and fails
associativity at `(x, y, z)`, then `L` is not group-based. -/
theorem not_isGroupBased_of_isReducedAt {α : Type*} {L : LatinSquare α} {e : α}
    (hL : L.IsReducedAt e) (x y z : α) (hne : L (L x y) z ≠ L x (L y z)) :
    ¬ L.IsGroupBased :=
  fun h ↦ hne ((isGroupBased_iff_assoc_of_isReducedAt hL).mp h x y z)

end GroupBased

/-! ### 3. Kotlar's theorem: autotopy group of a group Cayley table -/

section Kotlar

/-- Diagonal action of `MulAut G` on `G × G`, sending an automorphism `φ : MulAut G` to
`MulEquiv.prodCongr φ φ` (`(a, b) ↦ (φ a, φ b)`). -/
def mulAutDiagAction (G : Type*) [Group G] : MulAut G →* MulAut (G × G) where
  toFun φ := MulEquiv.prodCongr φ φ
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

/-- Definitional unfolding of `LatinSquare.mulAutDiagAction` on elements. -/
lemma mulAutDiagAction_apply_def {G : Type*} [Group G] (φ : MulAut G) :
    mulAutDiagAction G φ = MulEquiv.prodCongr φ φ := rfl

@[simp, grind =]
lemma mulAutDiagAction_apply {G : Type*} [Group G] (φ : MulAut G) (p : G × G) :
    mulAutDiagAction G φ p = (φ p.1, φ p.2) := rfl

/-- The underlying group automorphism `x ↦ (τ.rowEquiv 1)⁻¹ * τ.rowEquiv x` extracted from an
autotopy `τ` of `LatinSquare.mul G`. -/
def Autotopy.mulAut {G : Type*} [Group G] (τ : Autotopy (LatinSquare.mul G)) : MulAut G :=
  { τ.rowEquiv.trans (Equiv.mulLeft (τ.rowEquiv 1)⁻¹) with
    map_mul' := fun x y ↦ by
      change (τ.rowEquiv 1)⁻¹ * τ.rowEquiv (x * y) =
        ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv x) * ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv y)
      have hsym1 : ∀ u : G, τ.symEquiv u = τ.rowEquiv u * τ.colEquiv 1 := fun u ↦ by
        simpa using τ.map_apply u 1
      have hcol : ∀ v : G, τ.colEquiv v =
          ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv v) * τ.colEquiv 1 := fun v ↦ by
        have hv : τ.rowEquiv 1 * τ.colEquiv v = τ.rowEquiv v * τ.colEquiv 1 := by
          calc
            τ.rowEquiv 1 * τ.colEquiv v = τ.symEquiv (1 * v) := (τ.map_apply 1 v).symm
            _ = τ.symEquiv v := by rw [one_mul]
            _ = τ.rowEquiv v * τ.colEquiv 1 := hsym1 v
        calc
          τ.colEquiv v = (τ.rowEquiv 1)⁻¹ * (τ.rowEquiv 1 * τ.colEquiv v) :=
            (inv_mul_cancel_left _ _).symm
          _ = (τ.rowEquiv 1)⁻¹ * (τ.rowEquiv v * τ.colEquiv 1) := by rw [hv]
          _ = ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv v) * τ.colEquiv 1 := (mul_assoc _ _ _).symm
      have hrow_mul : τ.rowEquiv (x * y) =
          τ.rowEquiv x * ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv y) := by
        refine mul_right_cancel (b := τ.colEquiv 1) ?_
        calc
          τ.rowEquiv (x * y) * τ.colEquiv 1 = τ.symEquiv (x * y) := (hsym1 (x * y)).symm
          _ = τ.rowEquiv x * τ.colEquiv y := τ.map_apply x y
          _ = τ.rowEquiv x * (((τ.rowEquiv 1)⁻¹ * τ.rowEquiv y) * τ.colEquiv 1) := by rw [hcol y]
          _ = (τ.rowEquiv x * ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv y)) * τ.colEquiv 1 :=
            (mul_assoc _ _ _).symm
      rw [hrow_mul, mul_assoc] }

@[simp, grind =]
lemma Autotopy.mulAut_apply {G : Type*} [Group G] (τ : Autotopy (LatinSquare.mul G)) (x : G) :
    τ.mulAut x = (τ.rowEquiv 1)⁻¹ * τ.rowEquiv x := rfl

/-- Kotlar's theorem: for any group `G`, the autotopy group `Autotopy (LatinSquare.mul G)` of its
Cayley multiplication table is canonically isomorphic to the semidirect product
`(G × G) ⋊[mulAutDiagAction G] MulAut G`, sending `⟨(a, b), φ⟩` to `rowEquiv x = a * φ x`,
`colEquiv y = φ y * b⁻¹`, and `symEquiv z = a * φ z * b⁻¹`. -/
def autotopyMulEquivSemidirectProduct (G : Type*) [Group G] :
    ((G × G) ⋊[mulAutDiagAction G] MulAut G) ≃* Autotopy (LatinSquare.mul G) where
  toFun s :=
    ⟨⟨s.right.toEquiv.trans (Equiv.mulLeft s.left.1),
      s.right.toEquiv.trans (Equiv.mulRight s.left.2⁻¹),
      (s.right.toEquiv.trans (Equiv.mulLeft s.left.1)).trans (Equiv.mulRight s.left.2⁻¹),
      fun x y ↦ by
        change s.left.1 * s.right (x * y) * s.left.2⁻¹ =
          (s.left.1 * s.right x) * (s.right y * s.left.2⁻¹)
        rw [map_mul]
        simp only [mul_assoc]⟩⟩
  invFun τ := ⟨(τ.rowEquiv 1, (τ.colEquiv 1)⁻¹), τ.mulAut⟩
  left_inv s := by
    ext : 1
    · ext
      · change s.left.1 * s.right 1 = s.left.1
        rw [map_one, mul_one]
      · change (s.right 1 * s.left.2⁻¹)⁻¹ = s.left.2
        rw [map_one, one_mul, inv_inv]
    · ext x
      change (s.left.1 * s.right 1)⁻¹ * (s.left.1 * s.right x) = s.right x
      rw [map_one, mul_one, inv_mul_cancel_left]
  right_inv τ := by
    refine Autotopy.ext_row_col ?_ ?_
    · ext x
      change τ.rowEquiv 1 * ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv x) = τ.rowEquiv x
      exact mul_inv_cancel_left _ _
    · ext y
      change ((τ.rowEquiv 1)⁻¹ * τ.rowEquiv y) * ((τ.colEquiv 1)⁻¹)⁻¹ = τ.colEquiv y
      rw [inv_inv, mul_assoc]
      have hy : τ.rowEquiv y * τ.colEquiv 1 = τ.rowEquiv 1 * τ.colEquiv y := by
        calc
          τ.rowEquiv y * τ.colEquiv 1 = τ.symEquiv (y * 1) := (τ.map_apply y 1).symm
          _ = τ.symEquiv (1 * y) := by rw [mul_one, one_mul]
          _ = τ.rowEquiv 1 * τ.colEquiv y := τ.map_apply 1 y
      rw [hy, inv_mul_cancel_left]
  map_mul' s₁ s₂ := by
    refine Autotopy.ext_row_col ?_ ?_
    · ext x
      change (s₁.left.1 * s₁.right s₂.left.1) * s₁.right (s₂.right x) =
        s₁.left.1 * s₁.right (s₂.left.1 * s₂.right x)
      rw [map_mul, mul_assoc]
    · ext y
      change s₁.right (s₂.right y) * (s₁.left.2 * s₁.right s₂.left.2)⁻¹ =
        s₁.right (s₂.right y * s₂.left.2⁻¹) * s₁.left.2⁻¹
      rw [mul_inv_rev, map_mul, map_inv, mul_assoc]

@[simp, grind =]
lemma autotopyMulEquivSemidirectProduct_rowEquiv_apply {G : Type*} [Group G]
    (s : (G × G) ⋊[mulAutDiagAction G] MulAut G) (x : G) :
    (autotopyMulEquivSemidirectProduct G s).rowEquiv x = s.left.1 * s.right x := rfl

@[simp, grind =]
lemma autotopyMulEquivSemidirectProduct_colEquiv_apply {G : Type*} [Group G]
    (s : (G × G) ⋊[mulAutDiagAction G] MulAut G) (y : G) :
    (autotopyMulEquivSemidirectProduct G s).colEquiv y = s.right y * s.left.2⁻¹ := rfl

@[simp, grind =]
lemma autotopyMulEquivSemidirectProduct_symEquiv_apply {G : Type*} [Group G]
    (s : (G × G) ⋊[mulAutDiagAction G] MulAut G) (z : G) :
    (autotopyMulEquivSemidirectProduct G s).symEquiv z =
      s.left.1 * s.right z * s.left.2⁻¹ := rfl

@[simp, grind =]
lemma autotopyMulEquivSemidirectProduct_symm_left {G : Type*} [Group G]
    (τ : Autotopy (LatinSquare.mul G)) :
    ((autotopyMulEquivSemidirectProduct G).symm τ).left =
      (τ.rowEquiv 1, (τ.colEquiv 1)⁻¹) := rfl

@[simp, grind =]
lemma autotopyMulEquivSemidirectProduct_symm_right {G : Type*} [Group G]
    (τ : Autotopy (LatinSquare.mul G)) :
    ((autotopyMulEquivSemidirectProduct G).symm τ).right = τ.mulAut := rfl

lemma autotopyMulEquivSemidirectProduct_symm_right_apply {G : Type*} [Group G]
    (τ : Autotopy (LatinSquare.mul G)) (x : G) :
    ((autotopyMulEquivSemidirectProduct G).symm τ).right x =
      (τ.rowEquiv 1)⁻¹ * τ.rowEquiv x := rfl

end Kotlar

/-! ### 4. Complete mappings and Evans' orthogonal-mate equivalence -/

section CompleteMappings

/-- Transport an orthogonal mate `M` of `L₁` along an isotopism `φ : Isotopism L₁ L₂`. -/
private def pushforwardMate {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) (M : LatinSquare α) : LatinSquare β where
  toFun u v := φ.symEquiv (M (φ.rowEquiv.symm u) (φ.colEquiv.symm v))
  row_bijective u :=
    φ.symEquiv.bijective.comp ((M.row_bijective (φ.rowEquiv.symm u)).comp φ.colEquiv.symm.bijective)
  col_bijective v :=
    φ.symEquiv.bijective.comp ((M.col_bijective (φ.colEquiv.symm v)).comp φ.rowEquiv.symm.bijective)

private theorem orthogonal_pushforwardMate {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) {M : LatinSquare α} (hM : L₁.Orthogonal M) :
    L₂.Orthogonal (pushforwardMate φ M) := by
  rw [orthogonal_iff] at hM ⊢
  have hcomp :
      (fun p : β × β ↦ (L₂ p.1 p.2, pushforwardMate φ M p.1 p.2)) =
        (φ.symEquiv.prodCongr φ.symEquiv) ∘
          (fun q : α × α ↦ (L₁ q.1 q.2, M q.1 q.2)) ∘
          (φ.rowEquiv.symm.prodCongr φ.colEquiv.symm) := by
    ext ⟨u, v⟩
    · change L₂ u v = φ.symEquiv (L₁ (φ.rowEquiv.symm u) (φ.colEquiv.symm v))
      rw [φ.map_apply, φ.rowEquiv.apply_symm_apply, φ.colEquiv.apply_symm_apply]
    · rfl
  rw [hcomp]
  exact (φ.symEquiv.prodCongr φ.symEquiv).bijective.comp
    (hM.comp (φ.rowEquiv.symm.prodCongr φ.colEquiv.symm).bijective)

/-- Existence of an orthogonal mate is invariant under isotopisms across arbitrary carriers. -/
theorem Isotopism.exists_orthogonal_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (φ : Isotopism L₁ L₂) :
    (∃ M₁ : LatinSquare α, L₁.Orthogonal M₁) ↔ ∃ M₂ : LatinSquare β, L₂.Orthogonal M₂ :=
  ⟨fun ⟨M₁, h₁⟩ ↦ ⟨pushforwardMate φ M₁, orthogonal_pushforwardMate φ h₁⟩,
    fun ⟨M₂, h₂⟩ ↦ ⟨pushforwardMate φ.symm M₂, orthogonal_pushforwardMate φ.symm h₂⟩⟩

/-- Isotopic Latin squares either both admit an orthogonal mate or neither does. -/
theorem Isotopic.exists_orthogonal_iff {α β : Type*} {L₁ : LatinSquare α} {L₂ : LatinSquare β}
    (h : L₁.Isotopic L₂) :
    (∃ M₁ : LatinSquare α, L₁.Orthogonal M₁) ↔ ∃ M₂ : LatinSquare β, L₂.Orthogonal M₂ := by
  obtain ⟨φ⟩ := isotopic_iff.mp h
  exact φ.exists_orthogonal_iff

/-- A map `θ : G → G` is a transversal of the group Cayley square `LatinSquare.mul G` if and only
if `θ` is a complete mapping on `G`. -/
@[grind =]
theorem isTransversal_mul_iff {G : Type*} [Group G] {θ : G → G} :
    (LatinSquare.mul G).IsTransversal θ ↔ PaperLib.Group.IsCompleteMapping θ := by
  rw [isTransversal_iff, PaperLib.Group.isCompleteMapping_iff]
  rfl

/-- The group Cayley square `LatinSquare.mul G` admits a transversal if and only if `G` admits a
complete mapping. -/
@[grind =]
theorem hasTransversal_mul_iff {G : Type*} [Group G] :
    (LatinSquare.mul G).HasTransversal ↔ PaperLib.Group.HasCompleteMapping G := by
  simp only [hasTransversal_iff, isTransversal_mul_iff, PaperLib.Group.hasCompleteMapping_iff]

/-- Explicit orthogonal mate `(x, y) ↦ (θ x)⁻¹ * y` of `LatinSquare.mul G` constructed from a
complete mapping `θ : G → G`. -/
def completeMappingMate {G : Type*} [Group G] {θ : G → G}
    (hθ : PaperLib.Group.IsCompleteMapping θ) : LatinSquare G where
  toFun x y := (θ x)⁻¹ * y
  row_bijective x := (Equiv.mulLeft (θ x)⁻¹).bijective
  col_bijective y :=
    (Equiv.mulRight y).bijective.comp ((Equiv.inv G).bijective.comp hθ.bijective)

/-- Definitional unfolding of `LatinSquare.completeMappingMate`. -/
lemma completeMappingMate_def {G : Type*} [Group G] {θ : G → G}
    (hθ : PaperLib.Group.IsCompleteMapping θ) :
    completeMappingMate hθ =
      ⟨fun x y ↦ (θ x)⁻¹ * y,
        fun x ↦ (Equiv.mulLeft (θ x)⁻¹).bijective,
        fun y ↦ (Equiv.mulRight y).bijective.comp ((Equiv.inv G).bijective.comp hθ.bijective)⟩ :=
  rfl

@[simp, grind =]
lemma completeMappingMate_apply {G : Type*} [Group G] {θ : G → G}
    (hθ : PaperLib.Group.IsCompleteMapping θ) (x y : G) :
    completeMappingMate hθ x y = (θ x)⁻¹ * y := rfl

/-- For any complete mapping `θ` on `G`, `completeMappingMate hθ` is orthogonal to
`LatinSquare.mul G`. -/
theorem orthogonal_mul_completeMappingMate {G : Type*} [Group G] {θ : G → G}
    (hθ : PaperLib.Group.IsCompleteMapping θ) :
    (LatinSquare.mul G).Orthogonal (completeMappingMate hθ) := by
  rw [orthogonal_iff, Function.bijective_iff_existsUnique]
  rintro ⟨u, v⟩
  obtain ⟨x, hx, huniq⟩ := hθ.bijective_mul.existsUnique (u * v⁻¹)
  refine ⟨(x, θ x * v), ?_, ?_⟩
  · ext
    · change x * (θ x * v) = u
      rw [← mul_assoc, hx, inv_mul_cancel_right]
    · change (θ x)⁻¹ * (θ x * v) = v
      exact inv_mul_cancel_left _ _
  · rintro ⟨x', y'⟩ hxy'
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy'
    change x' * y' = u at h1
    change (θ x')⁻¹ * y' = v at h2
    have hy' : y' = θ x' * v := by
      rw [← h2, mul_inv_cancel_left]
    have hx' : x' = x := huniq x' <| by
      dsimp only
      calc
        x' * θ x' = (x' * θ x' * v) * v⁻¹ := (mul_inv_cancel_right _ _).symm
        _ = (x' * y') * v⁻¹ := by rw [mul_assoc x' (θ x') v, ← hy']
        _ = u * v⁻¹ := by rw [h1]
    exact Prod.ext hx' (hx' ▸ hy')

/-- Evans' equivalence: the Cayley multiplication Latin square `LatinSquare.mul G` of a group `G`
admits an orthogonal mate if and only if `G` admits a complete mapping
(`PaperLib.Group.HasCompleteMapping`). -/
theorem exists_orthogonal_mul_iff_hasCompleteMapping (G : Type*) [Group G] :
    (∃ M : LatinSquare G, (LatinSquare.mul G).Orthogonal M) ↔
      PaperLib.Group.HasCompleteMapping G :=
  ⟨fun ⟨_, hM⟩ ↦ hasTransversal_mul_iff.mp hM.hasTransversal,
    fun h ↦ let ⟨_, hθ⟩ := PaperLib.Group.hasCompleteMapping_iff.mp h
      ⟨completeMappingMate hθ, orthogonal_mul_completeMappingMate hθ⟩⟩

/-- Any Latin square `L : LatinSquare α` isotopic to `LatinSquare.mul G` admits an orthogonal mate
if and only if `G` admits a complete mapping. -/
theorem exists_orthogonal_iff_hasCompleteMapping_of_isotopic_mul {α G : Type*} [Group G]
    {L : LatinSquare α} (h : L.Isotopic (LatinSquare.mul G)) :
    (∃ M : LatinSquare α, L.Orthogonal M) ↔ PaperLib.Group.HasCompleteMapping G :=
  h.exists_orthogonal_iff.trans (exists_orthogonal_mul_iff_hasCompleteMapping G)

/-- Non-abelian obstruction witness: the Cayley multiplication square of the symmetric group
`Equiv.Perm (Fin 3)` of order `6` admits no orthogonal mate. -/
theorem not_exists_orthogonal_mul_perm_finThree :
    ¬ ∃ M : LatinSquare (Equiv.Perm (Fin 3)),
        (LatinSquare.mul (Equiv.Perm (Fin 3))).Orthogonal M := by
  rw [exists_orthogonal_mul_iff_hasCompleteMapping]
  exact PaperLib.Group.not_hasCompleteMapping_perm_fin_three

end CompleteMappings

/-! ### 5. Nontrivial order-`5` separation and benchmark witnesses -/

section Witnesses

/-- Positive witness: the canonical cyclic order-`5` representative `order5Rep 0` is group-based.
-/
theorem isGroupBased_order5Rep_zero : (order5Rep 0).IsGroupBased := by
  rw [order5Rep_zero_def]
  exact isGroupBased_add (Fin 5)

/-- Negative witness via Albert's theorem: the non-cyclic canonical order-`5` representative
`order5Rep 1` (reduced at `0`) is not group-based, since `(1 * 1) * 2 = 2 ≠ 4 = 1 * (1 * 2)`. -/
theorem not_isGroupBased_order5Rep_one : ¬ (order5Rep 1).IsGroupBased :=
  not_isGroupBased_of_isReducedAt (isReducedAt_order5Rep 1) 1 1 2 (by decide)

/-- Positive witness for Evans' equivalence on `Fin 5`: `order5Rep 0` admits an orthogonal mate
because `Multiplicative (Fin 5)` has odd cardinality `5` and hence admits a complete mapping. -/
theorem exists_orthogonal_order5Rep_zero :
    ∃ M : LatinSquare (Fin 5), (order5Rep 0).Orthogonal M := by
  have hiso : (order5Rep 0).Isotopic (LatinSquare.mul (Multiplicative (Fin 5))) := by
    rw [order5Rep_zero_def]
    exact isotopic_iff.mpr ⟨⟨Multiplicative.ofAdd, Multiplicative.ofAdd, Multiplicative.ofAdd,
      fun _ _ ↦ ofAdd_add _ _⟩⟩
  rw [exists_orthogonal_iff_hasCompleteMapping_of_isotopic_mul hiso]
  have hcard : Nat.card (Multiplicative (Fin 5)) = 5 := by simp
  exact PaperLib.Group.hasCompleteMapping_of_odd_card (by rw [hcard]; decide)

end Witnesses

end LatinSquare
