module

public import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
public import PaperLib.RepresentationTheory.Rep.MinimalFaithful.Abelian
public import PaperLib.RepresentationTheory.Rep.MinimalFaithful.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Subrepresentation

import PaperLib.GroupTheory.Perm.AlternatingEmbedding
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Minimal Faithful Representations of Split Extensions $A \rtimes_\varphi H$

This module establishes exact minimal faithful representation dimension formulas for finite
commutative groups over $\mathbb{C}$ and $\mathbb{R}$, Clifford-type conjugation actions on
normal-subgroup subrepresentations and character subspaces, and lower bounds on minimal faithful
complex and real representation dimensions for split extensions $A \rtimes_\varphi H$ with $A$
finite abelian and $\varphi : H \to \mathrm{Aut}(A)$ injective.

## Main declarations

- `PaperLib.Representation.minFaithfulDim_complex_commGroup`,
  `PaperLib.Representation.minFaithfulDim_complex_commGroup_eq_add`,
  `PaperLib.Representation.minFaithfulDim_real_commGroup`: exact minimal faithful representation
  dimensions of finite commutative groups over $\mathbb{C}$ and $\mathbb{R}$.
- `PaperLib.Subrepresentation.IsIrreducible`, `PaperLib.Subrepresentation.conjNormal`,
  `PaperLib.Subrepresentation.conjNormal_isIrreducible_iff`: conjugation action of $G$ on
  subrepresentations of a normal subgroup $N \trianglelefteq G$, preserving irreducibility.
- `PaperLib.Representation.characterSubspace`, `PaperLib.Representation.smulChar`,
  `PaperLib.Representation.characterSubspace_map_inr`,
  `PaperLib.Representation.characterSubspaceEquiv`: character subspaces for an abelian normal
  subgroup and their equivariant transport under $H$ in $A \rtimes_\varphi H$.
- `PaperLib.Representation.exists_injective_perm_of_semidirect_complex`,
  `PaperLib.Representation.perm_irreducible_pieces_of_semidirect_complex`,
  `PaperLib.Representation.minPermDeg_le_minFaithfulDim_complex_of_semidirect`,
  `PaperLib.Representation.le_minFaithfulDim_complex_of_semidirect_perm`,
  `PaperLib.Representation.le_minFaithfulDim_complex_of_semidirect_perm_of_nontrivial`:
  permutation representations of $H$ on $A$-character subspaces and lower bounds for
  $\dim_{\mathbb{C}}(A \rtimes_\varphi H)$.
-/

public section

open scoped DirectSum TensorProduct

/-! ### 1. Exact Minimal Faithful Representation Dimensions of Finite Commutative Groups -/

namespace PaperLib.Representation

open _root_.Representation

/-- Over $\mathbb{C}$, the minimal faithful representation dimension of a finite commutative group
$A$ equals the number `(CommGroup.invariantFactors A).length` of its canonical invariant factors.
-/
theorem minFaithfulDim_complex_commGroup (A : Type*) [CommGroup A] [Finite A] :
    minFaithfulDim ℂ A = (CommGroup.invariantFactors A).length := by
  refine le_antisymm ?_ ?_
  · obtain ⟨V, _, _, _, ρ, hρ, hdim⟩ := exists_faithful_complex_rep_commGroup A
    exact (minFaithfulDim_le_finrank ρ hρ).trans_eq hdim
  · obtain ⟨ρ, hρ⟩ := exists_faithful_rep_minFaithfulDim ℂ A
    exact (length_invariantFactors_le_finrank_of_faithful_complex ρ hρ).trans_eq
      (Module.finrank_fin_fun ℂ)

/-- Over $\mathbb{C}$, the minimal faithful representation dimension of a finite commutative group
$A$ equals `PaperLib.CommGroup.twoCount A + PaperLib.CommGroup.gtTwoCount A`. -/
theorem minFaithfulDim_complex_commGroup_eq_add (A : Type*) [CommGroup A] [Finite A] :
    minFaithfulDim ℂ A = CommGroup.twoCount A + CommGroup.gtTwoCount A := by
  rw [minFaithfulDim_complex_commGroup, CommGroup.twoCount_add_gtTwoCount]

/-- Over $\mathbb{R}$, the minimal faithful representation dimension of a finite commutative group
$A$ equals `PaperLib.CommGroup.twoCount A + 2 * PaperLib.CommGroup.gtTwoCount A`. -/
theorem minFaithfulDim_real_commGroup (A : Type*) [CommGroup A] [Finite A] :
    minFaithfulDim ℝ A = CommGroup.twoCount A + 2 * CommGroup.gtTwoCount A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨V, _, _, _, ρ, hρ, hdim⟩ := exists_faithful_real_rep_commGroup A
    exact (minFaithfulDim_le_finrank ρ hρ).trans_eq hdim
  · obtain ⟨ρ, hρ⟩ := exists_faithful_rep_minFaithfulDim ℝ A
    exact (twoCount_add_two_mul_gtTwoCount_le_finrank ρ hρ).trans_eq
      (Module.finrank_fin_fun ℝ)

end PaperLib.Representation

/-! ### 2. Conjugation on Normal Subrepresentations and Character Subspaces -/

namespace PaperLib.Subrepresentation

open _root_.Subrepresentation

/-- A subrepresentation is irreducible when its underlying induced representation is irreducible. -/
abbrev IsIrreducible {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (W : Subrepresentation ρ) : Prop :=
  W.toRepresentation.IsIrreducible

/-- Definitional unfolding of `PaperLib.Subrepresentation.IsIrreducible`. -/
theorem isIrreducible_def {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (W : Subrepresentation ρ) :
    IsIrreducible W = W.toRepresentation.IsIrreducible := by
  rfl

section ConjNormal

variable {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V]
  {N : Subgroup G} [hN : N.Normal] {ρ : Representation k G V}

/-- Given a normal subgroup $N \trianglelefteq G$, an $N$-subrepresentation $W$ of $\rho|_N$, and
$g \in G$, `PaperLib.Subrepresentation.conjNormal W g` is the conjugate $N$-subrepresentation
carried by `W.toSubmodule.map (ρ g)`. -/
def conjNormal (W : Subrepresentation (ρ.comp N.subtype)) (g : G) :
    Subrepresentation (ρ.comp N.subtype) where
  toSubmodule := W.toSubmodule.map (ρ g)
  apply_mem_toSubmodule n v hv := by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr
      ⟨(ρ.comp N.subtype) ⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩ w,
        W.apply_mem_toSubmodule _ hw, ?_⟩
    change ρ g (ρ (g⁻¹ * n.1 * g) w) = ρ n.1 (ρ g w)
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    simp

/-- Definitional unfolding of `PaperLib.Subrepresentation.conjNormal`. -/
theorem conjNormal_def (W : Subrepresentation (ρ.comp N.subtype)) (g : G) :
    (conjNormal W g).toSubmodule = W.toSubmodule.map (ρ g) := by
  rfl

/-- Underlying submodule of `PaperLib.Subrepresentation.conjNormal W g`. -/
@[simp]
theorem toSubmodule_conjNormal (W : Subrepresentation (ρ.comp N.subtype)) (g : G) :
    (conjNormal W g).toSubmodule = W.toSubmodule.map (ρ g) := by
  rfl

/-- Membership in `PaperLib.Subrepresentation.conjNormal W g`. -/
@[simp]
theorem mem_conjNormal (W : Subrepresentation (ρ.comp N.subtype)) (g : G) (v : V) :
    v ∈ conjNormal W g ↔ ∃ w ∈ W, ρ g w = v :=
  Submodule.mem_map

/-- Conjugating an $N$-subrepresentation by $1 \in G$ fixes it. -/
@[simp]
theorem conjNormal_one (W : Subrepresentation (ρ.comp N.subtype)) :
    conjNormal W 1 = W := by
  apply toSubmodule_injective
  rw [toSubmodule_conjNormal, map_one, Module.End.one_eq_id, Submodule.map_id]

/-- Conjugating an $N$-subrepresentation is a left action of $G$:
`conjNormal W (g₁ * g₂) = conjNormal (conjNormal W g₂) g₁`. -/
theorem conjNormal_mul (W : Subrepresentation (ρ.comp N.subtype)) (g₁ g₂ : G) :
    conjNormal W (g₁ * g₂) = conjNormal (conjNormal W g₂) g₁ := by
  apply toSubmodule_injective
  ext v
  simp only [toSubmodule_conjNormal, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨ρ g₂ w, ⟨w, hw, rfl⟩, by rw [map_mul, mul_apply_eq_comp]⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [map_mul, mul_apply_eq_comp]⟩

end ConjNormal

private def normalConjMulEquiv {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] (g : G) :
    N ≃* N where
  toFun n := ⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩
  invFun n := ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
  left_inv n := Subtype.ext (by simp [mul_assoc])
  right_inv n := Subtype.ext (by simp [mul_assoc])
  map_mul' n₁ n₂ := Subtype.ext (by simp [mul_assoc])

/-- Conjugation by $g \in G$ preserves irreducibility of $N$-subrepresentations for any normal
subgroup $N \trianglelefteq G$. -/
theorem conjNormal_isIrreducible_iff {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {N : Subgroup G} [N.Normal]
    {ρ : Representation k G V} (W : Subrepresentation (ρ.comp N.subtype)) (g : G) :
    IsIrreducible (conjNormal W g) ↔ IsIrreducible W := by
  let e : W.toSubmodule ≃ₗ[k] (conjNormal W g).toSubmodule :=
    { toFun := fun w ↦ ⟨ρ g w.1, Submodule.mem_map_of_mem w.2⟩
      invFun := fun v ↦ ⟨ρ g⁻¹ v.1, by
        obtain ⟨w, hw, hgw⟩ := Submodule.mem_map.mp v.2
        have hinv : ρ g⁻¹ (ρ g w) = w := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rwa [← hgw, hinv]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (ρ g) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (ρ g) c u.1)
      left_inv := fun w ↦ Subtype.ext <| by
        dsimp only
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun v ↦ Subtype.ext <| by
        dsimp only
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] }
  let τ : _root_.Representation k N W.toSubmodule :=
    W.toRepresentation.comp (normalConjMulEquiv N g).toMonoidHom
  have he : ∀ (n : N) (w : W.toSubmodule),
      e (τ n w) = (conjNormal W g).toRepresentation n (e w) := by
    intro n w
    ext
    change ρ g (ρ (g⁻¹ * n.1 * g) w.1) = ρ n.1 (ρ g w.1)
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    group
  have h1 : τ.IsIrreducible ↔ (conjNormal W g).toRepresentation.IsIrreducible := by
    refine ⟨_root_.Representation.isIrreducible_of_linearEquiv e he,
      _root_.Representation.isIrreducible_of_linearEquiv e.symm fun n v ↦ e.injective ?_⟩
    have h := he n (e.symm v)
    rw [e.apply_symm_apply] at h
    rw [e.apply_symm_apply, h]
  have h2 : τ.IsIrreducible ↔ W.toRepresentation.IsIrreducible :=
    MulEquiv.isIrreducible_comp_equiv_iff (normalConjMulEquiv N g) W.toRepresentation
  exact h1.symm.trans h2

end PaperLib.Subrepresentation

namespace PaperLib.Representation

open _root_.Representation

section CharacterSubspace

variable {k A V : Type*} [CommSemiring k] [Monoid A] [AddCommMonoid V] [Module k V]

/-- The **$\chi$-character subspace** (isotypic weight space) of a representation $\rho$ of $A$
on $V$ associated with a linear character $\chi : A \to k^\times$:
$\{ v \in V \mid \forall a \in A,\ \rho(a) v = \chi(a) \cdot v \}$. -/
def characterSubspace (ρ : Representation k A V) (χ : A →* kˣ) : Submodule k V where
  carrier := { v | ∀ a : A, ρ a v = (χ a : k) • v }
  add_mem' {u v} hu hv a := by rw [map_add, hu a, hv a, smul_add]
  zero_mem' a := by rw [map_zero, smul_zero]
  smul_mem' c v hv a := by rw [map_smul, hv a, smul_comm]

/-- Definitional unfolding of `PaperLib.Representation.characterSubspace`. -/
theorem characterSubspace_def (ρ : Representation k A V) (χ : A →* kˣ) :
    (characterSubspace ρ χ : Set V) = { v | ∀ a : A, ρ a v = (χ a : k) • v } := by
  rfl

/-- Membership in `PaperLib.Representation.characterSubspace ρ χ`. -/
@[simp]
theorem mem_characterSubspace {ρ : Representation k A V} {χ : A →* kˣ} {v : V} :
    v ∈ characterSubspace ρ χ ↔ ∀ a : A, ρ a v = (χ a : k) • v := by
  rfl

end CharacterSubspace

section SmulChar

variable {k A H : Type*} [CommMonoid k] [Monoid A] [Group H]

/-- Left action of $H$ on $k$-valued linear characters of $A$ induced by
$\varphi : H \to \mathrm{Aut}(A)$: `(smulChar φ h χ) a = χ ((φ h⁻¹) a)`. -/
def smulChar (φ : H →* MulAut A) (h : H) (χ : A →* kˣ) : A →* kˣ :=
  χ.comp (φ h⁻¹).toMonoidHom

/-- Definitional unfolding of `PaperLib.Representation.smulChar`. -/
theorem smulChar_def (φ : H →* MulAut A) (h : H) (χ : A →* kˣ) :
    smulChar φ h χ = χ.comp (φ h⁻¹).toMonoidHom := by
  rfl

/-- Evaluation of `PaperLib.Representation.smulChar`. -/
@[simp]
theorem smulChar_apply (φ : H →* MulAut A) (h : H) (χ : A →* kˣ) (a : A) :
    smulChar φ h χ a = χ ((φ h⁻¹) a) := by
  rfl

/-- The identity element of $H$ acts trivially via `PaperLib.Representation.smulChar`. -/
@[simp]
theorem smulChar_one (φ : H →* MulAut A) (χ : A →* kˣ) :
    smulChar φ 1 χ = χ := by
  ext a
  simp

/-- Multiplicativity of the left action `PaperLib.Representation.smulChar`:
`smulChar φ (h₁ * h₂) χ = smulChar φ h₁ (smulChar φ h₂ χ)`. -/
@[simp]
theorem smulChar_mul (φ : H →* MulAut A) (h₁ h₂ : H) (χ : A →* kˣ) :
    smulChar φ (h₁ * h₂) χ = smulChar φ h₁ (smulChar φ h₂ χ) := by
  ext a
  simp [mul_inv_rev]

/-- For each $h \in H$, `smulChar φ h` is injective on characters. -/
theorem smulChar_injective (φ : H →* MulAut A) (h : H) :
    Function.Injective (smulChar (k := k) φ h) := by
  intro χ₁ χ₂ hχ
  have h1 := congrArg (smulChar φ h⁻¹) hχ
  simpa [← smulChar_mul] using h1

end SmulChar

section SemidirectCharacterSubspace

variable {k A H V : Type*} [CommRing k] [CommGroup A] [Group H] [AddCommGroup V] [Module k V]
  {φ : H →* MulAut A} (ρ : Representation k (A ⋊[φ] H) V)

/-- In a semidirect product $A \rtimes_\varphi H$, `ρ (SemidirectProduct.inr h)` carries vectors in
the $\chi$-character subspace of $\rho|_A$ into the `(smulChar φ h χ)`-character subspace. -/
theorem inr_mem_characterSubspace_smulChar (h : H) (χ : A →* kˣ) {v : V}
    (hv : v ∈ characterSubspace (ρ.comp SemidirectProduct.inl) χ) :
    ρ (SemidirectProduct.inr h) v ∈
      characterSubspace (ρ.comp SemidirectProduct.inl) (smulChar φ h χ) := by
  rw [mem_characterSubspace] at hv ⊢
  intro a
  have hinl : (SemidirectProduct.inl a : A ⋊[φ] H) * SemidirectProduct.inr h =
      SemidirectProduct.inr h * SemidirectProduct.inl ((φ h⁻¹) a) := by
    ext <;> simp
  calc
    (ρ.comp SemidirectProduct.inl) a (ρ (SemidirectProduct.inr h) v)
        = ρ (SemidirectProduct.inl a * SemidirectProduct.inr h) v := by
          simp [map_mul]
    _ = ρ (SemidirectProduct.inr h * SemidirectProduct.inl ((φ h⁻¹) a)) v := by rw [hinl]
    _ = ρ (SemidirectProduct.inr h) ((ρ.comp SemidirectProduct.inl) ((φ h⁻¹) a) v) := by
          simp [map_mul]
    _ = ρ (SemidirectProduct.inr h) ((χ ((φ h⁻¹) a) : k) • v) := by rw [hv ((φ h⁻¹) a)]
    _ = (smulChar φ h χ a : k) • ρ (SemidirectProduct.inr h) v := by
          rw [map_smul, smulChar_apply]

/-- For $G = A \rtimes_\varphi H$, `ρ (SemidirectProduct.inr h)` maps the $\chi$-character
subspace of $\rho|_A$ linearly onto the `(smulChar φ h χ)`-character subspace. -/
@[simp]
theorem characterSubspace_map_inr (h : H) (χ : A →* kˣ) :
    (characterSubspace (ρ.comp SemidirectProduct.inl) χ).map (ρ (SemidirectProduct.inr h)) =
      characterSubspace (ρ.comp SemidirectProduct.inl) (smulChar φ h χ) := by
  refine le_antisymm ?_ ?_
  · rintro w ⟨v, hv, rfl⟩
    exact inr_mem_characterSubspace_smulChar ρ h χ hv
  · intro w hw
    refine ⟨ρ (SemidirectProduct.inr h⁻¹) w, ?_, ?_⟩
    · have hw' := inr_mem_characterSubspace_smulChar ρ h⁻¹ (smulChar φ h χ) hw
      simpa [← smulChar_mul] using hw'
    · rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        one_apply_eq_self]

/-- Linear equivalence between the $\chi$-character subspace and the `(smulChar φ h χ)`-character
subspace of $\rho|_A$ induced by `ρ (SemidirectProduct.inr h)`. -/
def characterSubspaceEquiv (h : H) (χ : A →* kˣ) :
    characterSubspace (ρ.comp SemidirectProduct.inl) χ ≃ₗ[k]
      characterSubspace (ρ.comp SemidirectProduct.inl) (smulChar φ h χ) where
  toFun v := ⟨ρ (SemidirectProduct.inr h) v.1, inr_mem_characterSubspace_smulChar ρ h χ v.2⟩
  invFun w := ⟨ρ (SemidirectProduct.inr h⁻¹) w.1, by
    have hw := inr_mem_characterSubspace_smulChar ρ h⁻¹ (smulChar φ h χ) w.2
    simpa [← smulChar_mul] using hw⟩
  map_add' u v := Subtype.ext (map_add _ u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul _ c v.1)
  left_inv v := Subtype.ext <| by
    dsimp only
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
      one_apply_eq_self]
  right_inv w := Subtype.ext <| by
    dsimp only
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      one_apply_eq_self]

/-- Evaluation of `PaperLib.Representation.characterSubspaceEquiv`. -/
@[simp]
theorem characterSubspaceEquiv_apply (h : H) (χ : A →* kˣ)
    (v : characterSubspace (ρ.comp SemidirectProduct.inl) χ) :
    (characterSubspaceEquiv ρ h χ v : V) = ρ (SemidirectProduct.inr h) v.1 := by
  rfl

/-- Evaluation of the inverse of `PaperLib.Representation.characterSubspaceEquiv`. -/
@[simp]
theorem characterSubspaceEquiv_symm_apply (h : H) (χ : A →* kˣ)
    (w : characterSubspace (ρ.comp SemidirectProduct.inl) (smulChar φ h χ)) :
    ((characterSubspaceEquiv ρ h χ).symm w : V) = ρ (SemidirectProduct.inr h⁻¹) w.1 := by
  rfl

end SemidirectCharacterSubspace

/-- Over a field $k$, the $\chi$-character subspace and `(smulChar φ h χ)`-character subspace of
$\rho|_A$ have the same dimension. -/
theorem finrank_characterSubspace_smulChar {k A H V : Type*} [Field k] [CommGroup A] [Group H]
    [AddCommGroup V] [Module k V] {φ : H →* MulAut A}
    (ρ : Representation k (A ⋊[φ] H) V) (h : H) (χ : A →* kˣ) :
    Module.finrank k (characterSubspace (ρ.comp SemidirectProduct.inl) (smulChar φ h χ)) =
      Module.finrank k (characterSubspace (ρ.comp SemidirectProduct.inl) χ) :=
  (characterSubspaceEquiv ρ h χ).symm.finrank_eq

/-! ### 3. Faithful Complex Representations of Split Extensions -/

section ComplexSemidirect

private lemma iSupIndep_characterSubspace {A U : Type*} [CommGroup A] [AddCommGroup U]
    [Module ℂ U] (σ : Representation ℂ A U) :
    iSupIndep (fun χ : A →* ℂˣ ↦ characterSubspace σ χ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hv0
  induction s using Finset.induction generalizing v with
  | empty => simp
  | insert χ₀ t hχ₀ ih =>
    rw [Finset.sum_insert hχ₀] at hv0
    have hterm : ∀ a : A, ∀ χ ∈ t, ((χ a : ℂ) - (χ₀ a : ℂ)) • v χ = 0 := by
      intro a
      refine ih (fun χ ↦ ((χ a : ℂ) - (χ₀ a : ℂ)) • v χ) ?_ ?_
      · intro χ hχ
        exact (characterSubspace σ χ).smul_mem _ (hv χ (Finset.mem_insert_of_mem hχ))
      · have hmap := congrArg (σ a) hv0
        rw [map_zero, map_add, map_sum,
          (mem_characterSubspace.mp (hv χ₀ (Finset.mem_insert_self χ₀ t))) a] at hmap
        have hsmul := congrArg (fun x : U ↦ (χ₀ a : ℂ) • x) hv0
        rw [smul_zero, smul_add, Finset.smul_sum] at hsmul
        have hsub := congrArg₂ (· - ·) hmap hsmul
        rw [sub_self, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
        refine (Finset.sum_congr rfl fun χ hχ ↦ ?_).trans hsub
        rw [(mem_characterSubspace.mp (hv χ (Finset.mem_insert_of_mem hχ))) a, sub_smul]
    have ht : ∀ χ ∈ t, v χ = 0 := by
      intro χ hχ
      have hne : χ ≠ χ₀ := fun heq ↦ hχ₀ (heq ▸ hχ)
      obtain ⟨a, ha⟩ : ∃ a : A, (χ a : ℂ) ≠ (χ₀ a : ℂ) := by
        by_contra! hall
        exact hne (MonoidHom.ext fun a ↦ Units.ext (hall a))
      exact (smul_eq_zero.mp (hterm a χ hχ)).resolve_left (sub_ne_zero.mpr ha)
    intro χ hχ
    rcases Finset.mem_insert.mp hχ with rfl | hχt
    · have hsum0 : ∑ χ' ∈ t, v χ' = 0 := Finset.sum_eq_zero ht
      rwa [hsum0, add_zero] at hv0
    · exact ht χ hχt

private lemma exists_finset_characterSubspace_eq_top.{u, v} {A : Type u} [CommGroup A]
    [Finite A] :
    ∀ (n : ℕ) (U : Type v) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
      Module.finrank ℂ U = n →
      ∀ (σ : Representation ℂ A U),
        ∃ S : Finset (A →* ℂˣ),
          (∀ χ ∈ S, characterSubspace σ χ ≠ ⊥) ∧
          ⨆ χ ∈ S, characterSubspace σ χ = ⊤ := by
  classical
  intro n
  refine @Nat.strong_induction_on
    (fun n ↦ ∀ (U : Type v) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U],
      Module.finrank ℂ U = n →
      ∀ (σ : Representation ℂ A U),
        ∃ S : Finset (A →* ℂˣ),
          (∀ χ ∈ S, characterSubspace σ χ ≠ ⊥) ∧
          ⨆ χ ∈ S, characterSubspace σ χ = ⊤)
    n fun n ih U _ _ _ hdim σ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hSub : Subsingleton U := Module.finrank_zero_iff.mp hdim
    refine ⟨∅, by simp, eq_top_iff.mpr fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  · have hNontriv : Nontrivial U := Module.finrank_pos_iff.mp (hdim ▸ hn)
    have hNeZero : NeZero (Nat.card A : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    obtain ⟨τ₁, -, hτ₁_irr⟩ := exists_isIrreducible_subrepresentation σ
    obtain ⟨τ₂, hcompl⟩ := exists_isCompl τ₁
    have hcompl_sub : IsCompl τ₁.toSubmodule τ₂.toSubmodule :=
      _root_.Subrepresentation.isCompl_toSubmodule.mpr hcompl
    have hIrr₁ : τ₁.toRepresentation.IsIrreducible := hτ₁_irr
    have hNontriv₁ : Nontrivial τ₁.toSubmodule := hIrr₁.nontrivial
    have hdim₁ : 0 < Module.finrank ℂ τ₁.toSubmodule := hIrr₁.finrank_pos
    have hsum : Module.finrank ℂ τ₁.toSubmodule + Module.finrank ℂ τ₂.toSubmodule =
        Module.finrank ℂ U :=
      Submodule.finrank_add_eq_of_isCompl hcompl_sub
    choose c hc using fun a : A ↦
      hIrr₁.exists_forall_apply_eq_smul (τ₁.toRepresentation a) fun b w ↦ by
        rw [← mul_apply_eq_comp, ← map_mul, mul_comm a b, map_mul, mul_apply_eq_comp]
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : τ₁.toSubmodule)
    have hone : c 1 = 1 := smul_left_injective ℂ hw₀ (by simpa using (hc 1 w₀).symm)
    have hmul : ∀ a b : A, c (a * b) = c a * c b := fun a b ↦
      smul_left_injective ℂ hw₀ <| by
        dsimp only
        rw [← hc, map_mul, mul_apply_eq_comp, hc b, map_smul, hc a, smul_smul, mul_comm]
    let χ₀ : A →* ℂˣ :=
      MonoidHom.toHomUnits { toFun := c, map_one' := hone, map_mul' := hmul }
    have hτ₁_le : τ₁.toSubmodule ≤ characterSubspace σ χ₀ := fun v hv a ↦ by
      have h1 := congrArg Subtype.val (hc a ⟨v, hv⟩)
      simpa [χ₀, _root_.Subrepresentation.toRepresentation_apply] using h1
    have hχ₀_ne : characterSubspace σ χ₀ ≠ ⊥ := by
      intro hbot
      have hw0 : w₀.1 ∈ (⊥ : Submodule ℂ U) := hbot ▸ hτ₁_le w₀.2
      exact hw₀ (Subtype.ext hw0)
    obtain ⟨S', hS'_ne, hS'_top⟩ :=
      ih (Module.finrank ℂ τ₂.toSubmodule) (by omega) τ₂.toSubmodule rfl τ₂.toRepresentation
    have hS'_ne_U : ∀ χ ∈ S', characterSubspace σ χ ≠ ⊥ := fun χ hχ hbot ↦
      hS'_ne χ hχ <| eq_bot_iff.mpr fun w hw ↦ by
        have hwU : w.1 ∈ characterSubspace σ χ := fun a ↦ by
          simpa [_root_.Subrepresentation.toRepresentation_apply] using
            congrArg Subtype.val (hw a)
        rw [hbot] at hwU
        exact Subtype.ext hwU
    refine ⟨insert χ₀ S', fun χ hχ ↦ ?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hχ with rfl | hχ'
      · exact hχ₀_ne
      · exact hS'_ne_U χ hχ'
    · obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp
        (hcompl_sub.sup_eq_top ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ U)))
      have hv_mem : v ∈ ⨆ χ ∈ insert χ₀ S', characterSubspace σ χ :=
        le_biSup (fun χ ↦ characterSubspace σ χ) (Finset.mem_insert_self χ₀ S') (hτ₁_le hv)
      have hw_top : (⟨w, hw⟩ : τ₂.toSubmodule) ∈
          ⨆ χ ∈ S', characterSubspace τ₂.toRepresentation χ :=
        hS'_top ▸ Submodule.mem_top
      have hsub_le : (⨆ χ ∈ S', characterSubspace τ₂.toRepresentation χ).map
          τ₂.toSubmodule.subtype ≤ ⨆ χ ∈ insert χ₀ S', characterSubspace σ χ := by
        rw [Submodule.map_iSup]
        refine iSup_le fun χ ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hχ ↦ ?_
        refine le_trans ?_ (le_biSup (fun ψ ↦ characterSubspace σ ψ)
          (Finset.mem_insert_of_mem hχ))
        rintro _ ⟨y, hy, rfl⟩ a
        simpa [_root_.Subrepresentation.toRepresentation_apply] using
          congrArg Subtype.val (hy a)
      exact add_mem hv_mem (hsub_le (Submodule.mem_map_of_mem hw_top))

private lemma characterSubspace_finset_spec {A U : Type*} [CommGroup A] [Finite A]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (σ : Representation ℂ A U) :
    ∃ S : Finset (A →* ℂˣ),
      (∀ χ, χ ∈ S ↔ characterSubspace σ χ ≠ ⊥) ∧
      (⨆ χ ∈ S, characterSubspace σ χ = ⊤) ∧
      S.card ≤ Module.finrank ℂ U ∧
      Module.finrank ℂ U = ∑ χ ∈ S, Module.finrank ℂ (characterSubspace σ χ) := by
  classical
  obtain ⟨S, hS_ne, hS_top⟩ :=
    exists_finset_characterSubspace_eq_top (Module.finrank ℂ U) U rfl σ
  have hIndepAll := iSupIndep_characterSubspace σ
  have hIndepS : iSupIndep (fun χ : S ↦ characterSubspace σ χ.1) :=
    hIndepAll.comp Subtype.coe_injective
  have hTopS : (⨆ χ : S, characterSubspace σ χ.1) = ⊤ := by
    simpa [iSup_subtype] using hS_top
  have hInt : DirectSum.IsInternal (fun χ : S ↦ characterSubspace σ χ.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndepS hTopS
  have hfin : Module.finrank ℂ U = ∑ χ ∈ S, Module.finrank ℂ (characterSubspace σ χ) := by
    have h1 := (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap (fun χ : S ↦ characterSubspace σ χ.1)) hInt).finrank_eq
    rw [Module.finrank_directSum, Finset.univ_eq_attach,
      Finset.sum_attach S (fun χ ↦ Module.finrank ℂ (characterSubspace σ χ))] at h1
    exact h1.symm
  have hcard : S.card ≤ Module.finrank ℂ U := by
    rw [hfin]
    have hpos : ∀ χ ∈ S, 1 ≤ Module.finrank ℂ (characterSubspace σ χ) := fun χ hχ ↦
      have : Nontrivial (characterSubspace σ χ) :=
        Submodule.nontrivial_iff_ne_bot.mpr (hS_ne χ hχ)
      Module.finrank_pos
    simpa using Finset.sum_le_sum hpos
  refine ⟨S, fun χ ↦ ⟨hS_ne χ, fun hne ↦ ?_⟩, hS_top, hcard, hfin⟩
  by_contra hnot
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hdisj : Disjoint (characterSubspace σ χ) (⨆ ψ ∈ S, characterSubspace σ ψ) :=
    hIndepAll.disjoint_biSup hnot
  have hv_top : v ∈ ⨆ ψ ∈ S, characterSubspace σ ψ := hS_top ▸ Submodule.mem_top
  exact hv_ne (Submodule.disjoint_def.mp hdisj v hv_mem hv_top)

private lemma eq_one_of_forall_char_apply_eq_one {A H V : Type*} [CommGroup A] [Group H]
    {φ : H →* MulAut A} (hφ : Function.Injective φ) {V_add : AddCommGroup V} {V_mod : Module ℂ V}
    (ρ : Representation ℂ (A ⋊[φ] H) V) (hρ : Function.Injective ρ) (S : Finset (A →* ℂˣ))
    (hS_top : ⨆ χ ∈ S, characterSubspace (ρ.comp SemidirectProduct.inl) χ = ⊤)
    (h : H) (hfix : ∀ χ ∈ S, smulChar φ h χ = χ) : h = 1 := by
  have htriv : ∀ a : A, ρ (SemidirectProduct.inl ((φ h⁻¹) a * a⁻¹)) = 1 := by
    intro a
    set b : A := (φ h⁻¹) a * a⁻¹
    have hker : ∀ χ ∈ S, characterSubspace (ρ.comp SemidirectProduct.inl) χ ≤
        LinearMap.ker (ρ (SemidirectProduct.inl b) - LinearMap.id) := by
      intro χ hχ v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      have hcb : χ b = 1 := by
        have h1 : smulChar φ h χ a = χ a := DFunLike.congr_fun (hfix χ hχ) a
        rw [smulChar_apply] at h1
        rw [map_mul, h1, map_inv, mul_inv_cancel]
      have hv' := (mem_characterSubspace.mp hv) b
      simpa [hcb] using hv'
    have htop_le : (⊤ : Submodule ℂ V) ≤
        LinearMap.ker (ρ (SemidirectProduct.inl b) - LinearMap.id) := by
      rw [← hS_top]
      exact iSup₂_le hker
    ext v
    have hv : v ∈ LinearMap.ker (ρ (SemidirectProduct.inl b) - LinearMap.id) :=
      htop_le Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact hv
  have hφ_eq : φ h⁻¹ = 1 := by
    ext a
    have hinl : SemidirectProduct.inl ((φ h⁻¹) a * a⁻¹) = (1 : A ⋊[φ] H) :=
      hρ ((htriv a).trans (map_one ρ).symm)
    have hb : (φ h⁻¹) a * a⁻¹ = 1 := SemidirectProduct.inl_injective (hinl.trans (map_one _).symm)
    exact mul_inv_eq_one.mp hb
  have hinv : h⁻¹ = 1 := hφ (hφ_eq.trans (map_one φ).symm)
  exact inv_eq_one.mp hinv

/-- If $A$ is a finite commutative group, $H$ is a group acting faithfully on $A$ via
$\varphi : H \to \mathrm{Aut}(A)$, and $\rho : A \rtimes_\varphi H \to \mathrm{GL}(V)$ is a
faithful finite-dimensional complex representation, then $H$ embeds into
$\mathrm{Sym}(\dim_{\mathbb{C}} V)$ by permuting the nonzero $A$-character subspaces of $V$. -/
theorem exists_injective_perm_of_semidirect_complex {A H : Type*} [CommGroup A] [Group H]
    [Finite A] {φ : H →* MulAut A} (hφ : Function.Injective φ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (A ⋊[φ] H) V) (hρ : Function.Injective ρ) :
    ∃ ψ : H →* Equiv.Perm (Fin (Module.finrank ℂ V)), Function.Injective ψ := by
  classical
  let σ : Representation ℂ A V := ρ.comp SemidirectProduct.inl
  obtain ⟨S, hS_mem, hS_top, hS_card, _⟩ := characterSubspace_finset_spec σ
  have hsmul_mem : ∀ (h : H) (χ : A →* ℂˣ), smulChar φ h χ ∈ S ↔ χ ∈ S := by
    intro h χ
    rw [hS_mem, hS_mem, ← not_iff_not]
    simp only [not_not, ← Submodule.finrank_eq_zero (R := ℂ)]
    exact (finrank_characterSubspace_smulChar ρ h χ).congr_left
  let permS : H →* Equiv.Perm S :=
    { toFun := fun h ↦
        { toFun := fun χ ↦ ⟨smulChar φ h χ.1, (hsmul_mem h χ.1).mpr χ.2⟩
          invFun := fun χ ↦ ⟨smulChar φ h⁻¹ χ.1, (hsmul_mem h⁻¹ χ.1).mpr χ.2⟩
          left_inv := fun χ ↦ Subtype.ext (by simp [← smulChar_mul])
          right_inv := fun χ ↦ Subtype.ext (by simp [← smulChar_mul]) }
      map_one' := by ext χ; simp
      map_mul' := fun h₁ h₂ ↦ by ext χ; simp }
  have hpermS_inj : Function.Injective permS := by
    rw [injective_iff_map_eq_one]
    intro h hh
    refine eq_one_of_forall_char_apply_eq_one hφ ρ hρ S hS_top h fun χ hχ ↦ ?_
    exact congrArg Subtype.val (DFunLike.congr_fun hh ⟨χ, hχ⟩)
  let emb : S ↪ Fin (Module.finrank ℂ V) :=
    (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb (by simpa using hS_card))
  refine ⟨(Equiv.Perm.extendDomainHom emb.toEquivRange).comp permS, ?_⟩
  exact (Equiv.Perm.extendDomainHom_injective _).comp hpermS_inj

/-- **Multiplicity-free complex permutation theorem**: if $V$ decomposes internally as a direct
sum of $p$ one-dimensional $A$-subrepresentations $W_0, \dots, W_{p-1}$ with pairwise distinct
characters, then $H$ permutes $\{W_0, \dots, W_{p-1}\}$ via an injective homomorphism
$H \to S_p$. -/
theorem perm_irreducible_pieces_of_semidirect_complex {A H : Type*} [CommGroup A] [Group H]
    {φ : H →* MulAut A} (hφ : Function.Injective φ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (A ⋊[φ] H) V) (hρ : Function.Injective ρ)
    {p : ℕ} (W : Fin p → Subrepresentation (ρ.comp SemidirectProduct.inl))
    (hW_int : DirectSum.IsInternal (fun i ↦ (W i).toSubmodule))
    (hW_dim : ∀ i : Fin p, Module.finrank ℂ (W i).toSubmodule = 1)
    (χ : Fin p → (A →* ℂˣ)) (hχ_inj : Function.Injective χ)
    (hW_char : ∀ i : Fin p,
      (W i).toSubmodule ≤ characterSubspace (ρ.comp SemidirectProduct.inl) (χ i)) :
    ∃ ψ : H →* Equiv.Perm (Fin p), Function.Injective ψ ∧
      ∀ (h : H) (i : Fin p),
        (W i).toSubmodule.map (ρ (SemidirectProduct.inr h)) = (W (ψ h i)).toSubmodule := by
  classical
  let σ : Representation ℂ A V := ρ.comp SemidirectProduct.inl
  have hIndepAll := iSupIndep_characterSubspace σ
  let e := LinearEquiv.ofBijective
    (DirectSum.coeLinearMap (fun i : Fin p ↦ (W i).toSubmodule)) hW_int
  have hW_eq : ∀ i : Fin p, (W i).toSubmodule = characterSubspace σ (χ i) := by
    intro i
    refine le_antisymm (hW_char i) fun v hv ↦ ?_
    let x := e.symm v
    have hx_eq : x = ∑ j : Fin p,
        DirectSum.lof ℂ (Fin p) (fun m ↦ (W m).toSubmodule) j (x j) := by
      ext j
      rw [DirectSum.sum_apply, Finset.sum_eq_single j
        (fun k _ hkj ↦ by rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k j _ hkj.symm])
        (by simp)]
      simp [DirectSum.lof_eq_of]
    have hx_sum : v = ∑ j : Fin p, (x j : V) := by
      have hv_eq : v = DirectSum.coeLinearMap (fun j : Fin p ↦ (W j).toSubmodule) x :=
        (e.apply_symm_apply v).symm
      rw [hv_eq]
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [DirectSum.coeLinearMap_lof]
    have hcomp_zero : ∀ j : Fin p, j ≠ i → (x j : V) = 0 := by
      intro j hji
      have hxj_i : (x j : V) ∈ characterSubspace σ (χ i) := by
        intro a
        have h1 : σ a v = ∑ k : Fin p, (⟨σ a (x k).1, (W k).apply_mem_toSubmodule a (x k).2⟩ :
            (W k).toSubmodule).1 := by
          rw [hx_sum, map_sum]
        have h2 : e.symm (σ a v) =
            ∑ k : Fin p, DirectSum.lof ℂ (Fin p) (fun m ↦ (W m).toSubmodule) k
              ⟨σ a (x k).1, (W k).apply_mem_toSubmodule a (x k).2⟩ := by
          apply e.injective
          rw [e.apply_symm_apply, map_sum, h1]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change _ = DirectSum.coeLinearMap (fun m ↦ (W m).toSubmodule)
            (DirectSum.lof ℂ (Fin p) (fun m ↦ (W m).toSubmodule) k _)
          rw [DirectSum.coeLinearMap_lof]
        have h3 : e.symm (σ a v) = (χ i a : ℂ) • x := by
          rw [(mem_characterSubspace.mp hv) a, map_smul]
        have h4 := congrArg (fun z : ⨁ m : Fin p, (W m).toSubmodule ↦ (z j : V)) (h2.symm.trans h3)
        simp only [DirectSum.smul_apply] at h4
        rw [DirectSum.sum_apply, Finset.sum_eq_single j
          (fun k _ hkj ↦ by rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k j _ hkj.symm])
          (by simp)] at h4
        simpa [DirectSum.lof_eq_of] using h4
      have hdisj : Disjoint (characterSubspace σ (χ j)) (characterSubspace σ (χ i)) :=
        hIndepAll.pairwiseDisjoint (fun heq ↦ hji (hχ_inj heq))
      exact Submodule.disjoint_def.mp hdisj (x j : V) (hW_char j (x j).2) hxj_i
    have hv_eq_i : v = (x i : V) := by
      rw [hx_sum, Finset.sum_eq_single i (fun j _ hji ↦ hcomp_zero j hji) (by simp)]
    rw [hv_eq_i]
    exact (x i).2
  have hS_top : ⨆ χ' ∈ Finset.univ.image χ, characterSubspace σ χ' = ⊤ := by
    have h1 : (⨆ χ' ∈ Finset.univ.image χ, characterSubspace σ χ') =
        ⨆ i : Fin p, characterSubspace σ (χ i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iSup_exists]
      rw [iSup_comm]
      exact iSup_congr fun i ↦ by simp
    rw [h1]
    simp_rw [← hW_eq]
    exact hW_int.submodule_iSup_eq_top
  have hex : ∀ (h : H) (i : Fin p), ∃! j : Fin p, smulChar φ h (χ i) = χ j := by
    intro h i
    have hdim_smul : Module.finrank ℂ (characterSubspace σ (smulChar φ h (χ i))) = 1 := by
      rw [finrank_characterSubspace_smulChar, ← hW_eq i, hW_dim i]
    have hne_bot : characterSubspace σ (smulChar φ h (χ i)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim_smul
      exact one_ne_zero hdim_smul.symm
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hex_j : ∃ j : Fin p, smulChar φ h (χ i) = χ j := by
      by_contra! hnot
      have hdisj : Disjoint (characterSubspace σ (smulChar φ h (χ i)))
          (⨆ ψ ∈ Finset.univ.image χ, characterSubspace σ ψ) :=
        hIndepAll.disjoint_biSup (by simpa [eq_comm] using hnot)
      exact hw_ne (Submodule.disjoint_def.mp hdisj w hw_mem (hS_top ▸ Submodule.mem_top))
    obtain ⟨j, hj⟩ := hex_j
    exact ⟨j, hj, fun j' hj' ↦ hχ_inj (hj'.symm.trans hj)⟩
  let act : H → Fin p → Fin p := fun h i ↦ (hex h i).choose
  have hact_spec : ∀ (h : H) (i : Fin p), smulChar φ h (χ i) = χ (act h i) :=
    fun h i ↦ (hex h i).choose_spec.1
  have hact_one : ∀ i : Fin p, act 1 i = i := fun i ↦
    hχ_inj (by simpa using (hact_spec 1 i).symm)
  have hact_mul : ∀ (h₁ h₂ : H) (i : Fin p), act (h₁ * h₂) i = act h₁ (act h₂ i) :=
    fun h₁ h₂ i ↦ hχ_inj <| by
      rw [← hact_spec (h₁ * h₂) i, smulChar_mul, hact_spec h₂ i, hact_spec h₁ (act h₂ i)]
  let ψ : H →* Equiv.Perm (Fin p) :=
    { toFun := fun h ↦
        { toFun := act h
          invFun := act h⁻¹
          left_inv := fun i ↦ by rw [← hact_mul h⁻¹ h i, inv_mul_cancel, hact_one]
          right_inv := fun i ↦ by rw [← hact_mul h h⁻¹ i, mul_inv_cancel, hact_one] }
      map_one' := by ext i; simp [hact_one]
      map_mul' := fun h₁ h₂ ↦ by ext i; simp [hact_mul] }
  refine ⟨ψ, ?_, fun h i ↦ ?_⟩
  · rw [injective_iff_map_eq_one]
    intro h hh
    refine eq_one_of_forall_char_apply_eq_one hφ ρ hρ (Finset.univ.image χ) hS_top h
      fun χ' hχ' ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hχ'
    have hi : act h i = i := DFunLike.congr_fun hh i
    rw [hact_spec h i, hi]
  · rw [hW_eq i, hW_eq (ψ h i), characterSubspace_map_inr]
    exact congrArg (characterSubspace σ) (hact_spec h i)

/-- For any finite commutative group $A$ and finite group $H$ acting faithfully on $A$ via
$\varphi : H \to \mathrm{Aut}(A)$, the minimal permutation degree of $H$ is at most the minimal
faithful complex representation dimension of $A \rtimes_\varphi H$. -/
theorem minPermDeg_le_minFaithfulDim_complex_of_semidirect {A H : Type*} [CommGroup A]
    [Group H] [Finite A] [Finite H] {φ : H →* MulAut A} (hφ : Function.Injective φ) :
    Group.minPermDeg H ≤ minFaithfulDim ℂ (A ⋊[φ] H) := by
  have hFin : Finite (A ⋊[φ] H) := Finite.of_equiv (A × H) SemidirectProduct.equivProd.symm
  obtain ⟨ρ, hρ⟩ := exists_faithful_rep_minFaithfulDim ℂ (A ⋊[φ] H)
  obtain ⟨ψ, hψ⟩ := exists_injective_perm_of_semidirect_complex hφ ρ hρ
  have hle := Group.minPermDeg_le_card ψ hψ
  simpa using hle

/-- For $m \ge 2$, if $\mathrm{Sym}(m)$ acts faithfully on a finite commutative group $A$ via
$\varphi : \mathrm{Sym}(m) \to \mathrm{Aut}(A)$, then
$m \le \dim_{\mathbb{C}}(A \rtimes_\varphi \mathrm{Sym}(m))$. -/
theorem le_minFaithfulDim_complex_of_semidirect_perm {A : Type*} [CommGroup A] [Finite A]
    {m : ℕ} (hm : 2 ≤ m) {φ : Equiv.Perm (Fin m) →* MulAut A}
    (hφ : Function.Injective φ) :
    m ≤ minFaithfulDim ℂ (A ⋊[φ] Equiv.Perm (Fin m)) := by
  have hm1 : m ≠ 1 := by omega
  calc
    m = Group.minPermDeg (Equiv.Perm (Fin m)) := (Group.minPermDeg_perm_fin hm1).symm
    _ ≤ minFaithfulDim ℂ (A ⋊[φ] Equiv.Perm (Fin m)) :=
      minPermDeg_le_minFaithfulDim_complex_of_semidirect hφ

/-- For $m \ge 1$ and a nontrivial finite commutative group $A$, if $\mathrm{Sym}(m)$ acts
faithfully on $A$ via $\varphi : \mathrm{Sym}(m) \to \mathrm{Aut}(A)$, then
$m \le \dim_{\mathbb{C}}(A \rtimes_\varphi \mathrm{Sym}(m))$. -/
theorem le_minFaithfulDim_complex_of_semidirect_perm_of_nontrivial {A : Type*} [CommGroup A]
    [Finite A] [Nontrivial A] {m : ℕ} (hm : 1 ≤ m)
    {φ : Equiv.Perm (Fin m) →* MulAut A} (hφ : Function.Injective φ) :
    m ≤ minFaithfulDim ℂ (A ⋊[φ] Equiv.Perm (Fin m)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hFin : Finite (A ⋊[φ] Equiv.Perm (Fin 1)) :=
      Finite.of_equiv (A × Equiv.Perm (Fin 1)) SemidirectProduct.equivProd.symm
    have hNontriv : Nontrivial (A ⋊[φ] Equiv.Perm (Fin 1)) :=
      SemidirectProduct.inl_injective.nontrivial
    exact minFaithfulDim_pos_of_nontrivial ℂ (A ⋊[φ] Equiv.Perm (Fin 1))
  · exact le_minFaithfulDim_complex_of_semidirect_perm hm2 hφ

end ComplexSemidirect

end PaperLib.Representation
