/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Prod

/-!
# Common Eigenspaces of Families of Linear Endomorphisms

Let `R` be a commutative semiring, `S` an index type, `M` an `R`-module, and
`ρ : S → (M →ₗ[R] M)` a family of `R`-linear endomorphisms of `M` paired with a scalar function
`ε : S → R`. This module defines the common eigenspace `PaperLib.Module.End.commonEigenspace ρ ε`
consisting of all `m : M` satisfying `ρ s m = ε s • m` for every `s : S`, and develops its
semiring theory, commutative-ring intersection and disjointness properties, product decomposition,
functoriality under intertwining linear maps and equivalences, and intertwining obstructions.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Module.End.commonEigenspace`: the `R`-submodule `{m : M | ∀ s : S, ρ s m = ε s • m}`
  for a family `ρ : S → (M →ₗ[R] M)` over a commutative semiring `R`.
* `PaperLib.Module.End.commonEigenspaceProdEquiv`: canonical `R`-linear equivalence between the
  common eigenspace of a componentwise product family and the product of the common eigenspaces.
* `PaperLib.Module.End.commonEigenspaceMap`: restriction of an intertwining `R`-linear map to a
  map between common eigenspaces.
* `PaperLib.Module.End.commonEigenspaceEquivOfIntertwine`: restriction of an intertwining
  `R`-linear equivalence to an equivalence between common eigenspaces.

## Main results

* `PaperLib.Module.End.mem_commonEigenspace_iff`,
  `PaperLib.Module.End.commonEigenspace_of_isEmpty`,
  `PaperLib.Module.End.commonEigenspace_le_of_comp`,
  `PaperLib.Module.End.commonEigenspace_eq_of_surjective`: membership, empty-index, and
  reindexing laws over any commutative semiring.
* `PaperLib.Module.End.commonEigenspace_eq_iInf_eigenspace`,
  `PaperLib.Module.End.disjoint_commonEigenspace_of_ne`: characterization as an infimum of
  individual eigenspaces over a commutative ring and disjointness for distinct eigenvalue families
  over a domain with torsion-free module.
* `PaperLib.Module.End.commonEigenspace_prod`: submodule equality for product families.
* `PaperLib.Module.End.mapsTo_commonEigenspace`,
  `PaperLib.Module.End.map_commonEigenspace_le`,
  `PaperLib.Module.End.commonEigenspaceEquivOfIntertwine_refl`,
  `PaperLib.Module.End.commonEigenspaceEquivOfIntertwine_trans`: functorial mapping and
  identity/composition laws along intertwining maps and equivalences.
* `PaperLib.Module.End.not_exists_intertwining_linearEquiv_of_ne_bot_of_eq_bot`,
  `PaperLib.Module.End.not_exists_intertwining_linearEquiv_prod_of_commonEigenspace`: obstructions
  to the existence of intertwining `R`-linear equivalences.

## References

* [S. Axler, *Linear Algebra Done Right*][axler_2024], 4th ed., Undergraduate Texts in
  Mathematics, Springer, Cham, 2024, doi:10.1007/978-3-031-41026-0.
* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][horn_johnson_2013], 2nd ed., Cambridge
  University Press, 2013, doi:10.1017/cbo9781139020411.
* [S. Lang, *Algebra*][lang_2002], 3rd ed., Graduate Texts in Mathematics **211**, Springer, New
  York, 2002, doi:10.1007/978-1-4613-0041-0.

## Tags

eigenspace, common eigenspace, joint eigenspace, intertwining map, linear equivalence
-/

public section

namespace PaperLib.Module.End

section Semiring

variable {R S M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The common eigenspace of an indexed family `ρ : S → (M →ₗ[R] M)` of `R`-linear endomorphisms
for a scalar weight function `ε : S → R` over a commutative semiring `R`. -/
@[expose] def commonEigenspace (ρ : S → (M →ₗ[R] M)) (ε : S → R) : Submodule R M where
  carrier := {m : M | ∀ s : S, ρ s m = ε s • m}
  zero_mem' s := by simp
  add_mem' hx hy s := by simp [hx s, hy s, smul_add]
  smul_mem' c _ hx s := by simp [hx s, smul_smul, mul_comm]

/-- Membership characterization for `PaperLib.Module.End.commonEigenspace`. -/
theorem mem_commonEigenspace_iff {ρ : S → (M →ₗ[R] M)} {ε : S → R} {m : M} :
    m ∈ commonEigenspace ρ ε ↔ ∀ s : S, ρ s m = ε s • m :=
  Iff.rfl

/-- Over an empty index type `S`, the common eigenspace of any endomorphism family is `⊤`. -/
@[simp]
theorem commonEigenspace_of_isEmpty [IsEmpty S] (ρ : S → (M →ₗ[R] M)) (ε : S → R) :
    commonEigenspace ρ ε = ⊤ := by
  ext m
  simp [mem_commonEigenspace_iff]

/-- Precomposing an endomorphism family and eigenvalue family along `f : S' → S` enlarges the
common eigenspace. -/
theorem commonEigenspace_le_of_comp {S' : Type*} (f : S' → S) (ρ : S → (M →ₗ[R] M)) (ε : S → R) :
    commonEigenspace ρ ε ≤ commonEigenspace (ρ ∘ f) (ε ∘ f) :=
  fun _ hm s' ↦ hm (f s')

/-- Precomposing an endomorphism family and eigenvalue family along a surjective map `f : S' → S`
preserves the common eigenspace. -/
theorem commonEigenspace_eq_of_surjective {S' : Type*} {f : S' → S} (hf : Function.Surjective f)
    (ρ : S → (M →ₗ[R] M)) (ε : S → R) :
    commonEigenspace (ρ ∘ f) (ε ∘ f) = commonEigenspace ρ ε := by
  refine le_antisymm (fun _ hm s ↦ ?_) (commonEigenspace_le_of_comp f ρ ε)
  obtain ⟨s', rfl⟩ := hf s
  exact hm s'

end Semiring

section CommRing

variable {R S M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, `commonEigenspace ρ ε` is the infimum of the individual
eigenspaces `_root_.Module.End.eigenspace (ρ s) (ε s)`. -/
theorem commonEigenspace_eq_iInf_eigenspace (ρ : S → (M →ₗ[R] M)) (ε : S → R) :
    commonEigenspace ρ ε = ⨅ s : S, _root_.Module.End.eigenspace (ρ s) (ε s) := by
  ext m
  simp only [mem_commonEigenspace_iff, Submodule.mem_iInf, _root_.Module.End.mem_eigenspace_iff]

/-- Over a commutative integral domain `R` and a torsion-free `R`-module `M`, common eigenspaces
associated to distinct eigenvalue families `ε₁ ≠ ε₂` are disjoint. -/
theorem disjoint_commonEigenspace_of_ne [IsDomain R] [Module.IsTorsionFree R M]
    (ρ : S → (M →ₗ[R] M)) {ε₁ ε₂ : S → R} (hε : ε₁ ≠ ε₂) :
    Disjoint (commonEigenspace ρ ε₁) (commonEigenspace ρ ε₂) := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hε
  have h₁ : commonEigenspace ρ ε₁ ≤ _root_.Module.End.eigenspace (ρ s) (ε₁ s) := by
    rw [commonEigenspace_eq_iInf_eigenspace]
    exact iInf_le _ s
  have h₂ : commonEigenspace ρ ε₂ ≤ _root_.Module.End.eigenspace (ρ s) (ε₂ s) := by
    rw [commonEigenspace_eq_iInf_eigenspace]
    exact iInf_le _ s
  exact ((_root_.Module.End.eigenspaces_iSupIndep (ρ s)).pairwiseDisjoint hs).mono h₁ h₂

end CommRing

section ProdAndIntertwine

variable {R S : Type*} [CommSemiring R]

section Prod

variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- The common eigenspace of the componentwise product family `s ↦ (ρ₁ s).prodMap (ρ₂ s)` equals
the product `(commonEigenspace ρ₁ ε).prod (commonEigenspace ρ₂ ε)`. -/
theorem commonEigenspace_prod (ρ₁ : S → (M₁ →ₗ[R] M₁)) (ρ₂ : S → (M₂ →ₗ[R] M₂)) (ε : S → R) :
    commonEigenspace (fun s ↦ LinearMap.prodMap (ρ₁ s) (ρ₂ s)) ε =
      (commonEigenspace ρ₁ ε).prod (commonEigenspace ρ₂ ε) := by
  ext ⟨x₁, x₂⟩
  simp only [mem_commonEigenspace_iff, Submodule.mem_prod, LinearMap.prodMap_apply, Prod.smul_mk,
    Prod.mk.injEq, forall_and]

/-- Canonical `R`-linear equivalence between the common eigenspace of `s ↦ (ρ₁ s).prodMap (ρ₂ s)`
and the product `commonEigenspace ρ₁ ε × commonEigenspace ρ₂ ε`. -/
@[expose] def commonEigenspaceProdEquiv (ρ₁ : S → (M₁ →ₗ[R] M₁)) (ρ₂ : S → (M₂ →ₗ[R] M₂))
    (ε : S → R) :
    commonEigenspace (fun s ↦ LinearMap.prodMap (ρ₁ s) (ρ₂ s)) ε ≃ₗ[R]
      commonEigenspace ρ₁ ε × commonEigenspace ρ₂ ε where
  toFun x :=
    (⟨x.val.fst, fun s ↦ congrArg Prod.fst (x.property s)⟩,
     ⟨x.val.snd, fun s ↦ congrArg Prod.snd (x.property s)⟩)
  invFun y :=
    ⟨(y.fst.val, y.snd.val), fun s ↦ Prod.ext (y.fst.property s) (y.snd.property s)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- First coordinate coercion of `PaperLib.Module.End.commonEigenspaceProdEquiv`. -/
@[simp, grind =]
theorem coe_commonEigenspaceProdEquiv_apply_fst (ρ₁ : S → (M₁ →ₗ[R] M₁)) (ρ₂ : S → (M₂ →ₗ[R] M₂))
    (ε : S → R) (x : commonEigenspace (fun s ↦ LinearMap.prodMap (ρ₁ s) (ρ₂ s)) ε) :
    ((commonEigenspaceProdEquiv ρ₁ ρ₂ ε x).fst : M₁) = (x : M₁ × M₂).fst :=
  rfl

/-- Second coordinate coercion of `PaperLib.Module.End.commonEigenspaceProdEquiv`. -/
@[simp, grind =]
theorem coe_commonEigenspaceProdEquiv_apply_snd (ρ₁ : S → (M₁ →ₗ[R] M₁)) (ρ₂ : S → (M₂ →ₗ[R] M₂))
    (ε : S → R) (x : commonEigenspace (fun s ↦ LinearMap.prodMap (ρ₁ s) (ρ₂ s)) ε) :
    ((commonEigenspaceProdEquiv ρ₁ ρ₂ ε x).snd : M₂) = (x : M₁ × M₂).snd :=
  rfl

/-- Inverse coercion of `PaperLib.Module.End.commonEigenspaceProdEquiv`. -/
@[simp, grind =]
theorem coe_commonEigenspaceProdEquiv_symm_apply (ρ₁ : S → (M₁ →ₗ[R] M₁)) (ρ₂ : S → (M₂ →ₗ[R] M₂))
    (ε : S → R) (y : commonEigenspace ρ₁ ε × commonEigenspace ρ₂ ε) :
    ((commonEigenspaceProdEquiv ρ₁ ρ₂ ε).symm y : M₁ × M₂) = ((y.fst : M₁), (y.snd : M₂)) :=
  rfl

end Prod

section Intertwine

variable {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Any `R`-linear map `φ : M →ₗ[R] N` intertwining `ρM` and `ρN` maps `commonEigenspace ρM ε`
into `commonEigenspace ρN ε`. -/
theorem mapsTo_commonEigenspace (φ : M →ₗ[R] N) {ρM : S → (M →ₗ[R] M)} {ρN : S → (N →ₗ[R] N)}
    (h : ∀ s x, φ (ρM s x) = ρN s (φ x)) (ε : S → R) :
    Set.MapsTo φ (commonEigenspace ρM ε) (commonEigenspace ρN ε) := by
  intro x hx
  rw [SetLike.mem_coe, mem_commonEigenspace_iff] at hx ⊢
  intro s
  rw [← h, hx s, map_smul]

/-- Any `R`-linear map `φ : M →ₗ[R] N` intertwining `ρM` and `ρN` satisfies
`(commonEigenspace ρM ε).map φ ≤ commonEigenspace ρN ε`. -/
theorem map_commonEigenspace_le (φ : M →ₗ[R] N) {ρM : S → (M →ₗ[R] M)} {ρN : S → (N →ₗ[R] N)}
    (h : ∀ s x, φ (ρM s x) = ρN s (φ x)) (ε : S → R) :
    (commonEigenspace ρM ε).map φ ≤ commonEigenspace ρN ε :=
  Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ mapsTo_commonEigenspace φ h ε hx

/-- Restriction of an intertwining `R`-linear map `φ : M →ₗ[R] N` to a linear map between common
eigenspaces. -/
@[expose] def commonEigenspaceMap (φ : M →ₗ[R] N) {ρM : S → (M →ₗ[R] M)} {ρN : S → (N →ₗ[R] N)}
    (h : ∀ s x, φ (ρM s x) = ρN s (φ x)) (ε : S → R) :
    commonEigenspace ρM ε →ₗ[R] commonEigenspace ρN ε :=
  φ.restrict fun _ hx ↦ mapsTo_commonEigenspace φ h ε hx

/-- Coercion evaluation of `PaperLib.Module.End.commonEigenspaceMap`. -/
@[simp, grind =]
theorem coe_commonEigenspaceMap_apply (φ : M →ₗ[R] N) {ρM : S → (M →ₗ[R] M)}
    {ρN : S → (N →ₗ[R] N)} (h : ∀ s x, φ (ρM s x) = ρN s (φ x)) (ε : S → R)
    (x : commonEigenspace ρM ε) :
    (commonEigenspaceMap φ h ε x : N) = φ x :=
  rfl

/-- Restriction of an intertwining `R`-linear equivalence `e : M ≃ₗ[R] N` to an equivalence
between common eigenspaces. -/
@[expose] def commonEigenspaceEquivOfIntertwine (e : M ≃ₗ[R] N) {ρM : S → (M →ₗ[R] M)}
    {ρN : S → (N →ₗ[R] N)} (h : ∀ s x, e (ρM s x) = ρN s (e x)) (ε : S → R) :
    commonEigenspace ρM ε ≃ₗ[R] commonEigenspace ρN ε :=
  LinearEquiv.ofLinearMap
    (commonEigenspaceMap e.toLinearMap h ε)
    (commonEigenspaceMap e.symm.toLinearMap
      (fun s y ↦ e.injective (by simp [h])) ε)
    (by ext y; simp)
    (by ext x; simp)

/-- Forward evaluation coercion of `PaperLib.Module.End.commonEigenspaceEquivOfIntertwine`. -/
@[simp, grind =]
theorem coe_commonEigenspaceEquivOfIntertwine_apply (e : M ≃ₗ[R] N) {ρM : S → (M →ₗ[R] M)}
    {ρN : S → (N →ₗ[R] N)} (h : ∀ s x, e (ρM s x) = ρN s (e x)) (ε : S → R)
    (x : commonEigenspace ρM ε) :
    (commonEigenspaceEquivOfIntertwine e h ε x : N) = e x :=
  rfl

/-- Inverse evaluation coercion of `PaperLib.Module.End.commonEigenspaceEquivOfIntertwine`. -/
@[simp, grind =]
theorem coe_commonEigenspaceEquivOfIntertwine_symm_apply (e : M ≃ₗ[R] N) {ρM : S → (M →ₗ[R] M)}
    {ρN : S → (N →ₗ[R] N)} (h : ∀ s x, e (ρM s x) = ρN s (e x)) (ε : S → R)
    (y : commonEigenspace ρN ε) :
    ((commonEigenspaceEquivOfIntertwine e h ε).symm y : M) = e.symm y :=
  rfl

/-- Restricting the identity equivalence yields the identity equivalence on
`commonEigenspace ρ ε`. -/
@[simp]
theorem commonEigenspaceEquivOfIntertwine_refl (ρ : S → (M →ₗ[R] M)) (ε : S → R) :
    commonEigenspaceEquivOfIntertwine (LinearEquiv.refl R M) (ρM := ρ) (ρN := ρ)
      (fun _ _ ↦ rfl) ε = LinearEquiv.refl R (commonEigenspace ρ ε) := by
  ext
  rfl

/-- Composition of intertwining `R`-linear equivalences commutes with restricting to common
eigenspaces. -/
theorem commonEigenspaceEquivOfIntertwine_trans {P : Type*} [AddCommMonoid P] [Module R P]
    (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) {ρM : S → (M →ₗ[R] M)} {ρN : S → (N →ₗ[R] N)}
    {ρP : S → (P →ₗ[R] P)} (h₁ : ∀ s x, e₁ (ρM s x) = ρN s (e₁ x))
    (h₂ : ∀ s y, e₂ (ρN s y) = ρP s (e₂ y)) (ε : S → R) :
    (commonEigenspaceEquivOfIntertwine e₁ h₁ ε).trans
        (commonEigenspaceEquivOfIntertwine e₂ h₂ ε) =
      commonEigenspaceEquivOfIntertwine (e₁.trans e₂) (ρM := ρM) (ρN := ρP)
        (fun s x ↦ by simp [h₁, h₂]) ε := by
  ext
  rfl

/-- If `commonEigenspace ρM ε ≠ ⊥` while `commonEigenspace ρN ε = ⊥`, then no `R`-linear
equivalence `e : M ≃ₗ[R] N` intertwines `ρM` and `ρN`. -/
theorem not_exists_intertwining_linearEquiv_of_ne_bot_of_eq_bot {ρM : S → (M →ₗ[R] M)}
    {ρN : S → (N →ₗ[R] N)} {ε : S → R} (hM : commonEigenspace ρM ε ≠ ⊥)
    (hN : commonEigenspace ρN ε = ⊥) :
    ¬ ∃ e : M ≃ₗ[R] N, ∀ s x, e (ρM s x) = ρN s (e x) := by
  rintro ⟨e, he⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hM
  have hex : e x ∈ commonEigenspace ρN ε := mapsTo_commonEigenspace e.toLinearMap he ε hx
  rw [hN, Submodule.mem_bot] at hex
  exact hx0 (e.injective (hex.trans (map_zero e).symm))

end Intertwine

/-- If `commonEigenspace ρ₁ ε ≠ ⊥` while `commonEigenspace ρN ε = ⊥`, then no `R`-linear
equivalence `e : (M₁ × M₂) ≃ₗ[R] N` intertwines `s ↦ (ρ₁ s).prodMap (ρ₂ s)` and `ρN`. -/
theorem not_exists_intertwining_linearEquiv_prod_of_commonEigenspace
    {M₁ M₂ N : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N] [Module R N] {ρ₁ : S → (M₁ →ₗ[R] M₁)} (ρ₂ : S → (M₂ →ₗ[R] M₂))
    {ρN : S → (N →ₗ[R] N)} {ε : S → R} (h₁ : commonEigenspace ρ₁ ε ≠ ⊥)
    (hN : commonEigenspace ρN ε = ⊥) :
    ¬ ∃ e : (M₁ × M₂) ≃ₗ[R] N, ∀ s x, e (LinearMap.prodMap (ρ₁ s) (ρ₂ s) x) = ρN s (e x) := by
  refine not_exists_intertwining_linearEquiv_of_ne_bot_of_eq_bot ?_ hN
  rw [commonEigenspace_prod, ne_eq, Submodule.prod_eq_bot_iff]
  exact fun h ↦ h₁ h.left

end ProdAndIntertwine

section Examples

-- Non-ring commutative semiring witness over `ℕ`: non-commuting endomorphisms sharing `(1, 0)`.
example :
    let T₀ : ℕ × ℕ →ₗ[ℕ] ℕ × ℕ :=
      LinearMap.prodMap ((2 : ℕ) • LinearMap.id) ((3 : ℕ) • LinearMap.id)
    let T₁ : ℕ × ℕ →ₗ[ℕ] ℕ × ℕ :=
      LinearMap.prod (3 • LinearMap.fst ℕ ℕ ℕ + LinearMap.snd ℕ ℕ ℕ)
        (5 • LinearMap.snd ℕ ℕ ℕ)
    let ρ : Fin 2 → (ℕ × ℕ →ₗ[ℕ] ℕ × ℕ) := fun i ↦ if i = 0 then T₀ else T₁
    let ε : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 3
    commonEigenspace ρ ε ≠ ⊥ ∧ commonEigenspace ρ ε ≠ ⊤ := by
  intro T₀ T₁ ρ ε
  refine ⟨?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    refine ⟨(1, 0), ?_, by decide⟩
    intro i
    fin_cases i <;> simp [ρ, ε, T₀, T₁]
  · intro htop
    have hmem : (0, 1) ∈ commonEigenspace ρ ε := by
      rw [htop]
      trivial
    have h0 := hmem 0
    simp [ρ, ε, T₀] at h0

-- Disjointness of distinct common eigenspaces on `ℤ × ℤ`.
example :
    let ρ : ℤ → (ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) :=
      fun s ↦ s • LinearMap.prodMap LinearMap.id (-LinearMap.id)
    let ε₁ : ℤ → ℤ := fun s ↦ s
    let ε₂ : ℤ → ℤ := fun s ↦ -s
    commonEigenspace ρ ε₁ ≠ ⊥ ∧
      commonEigenspace ρ ε₂ ≠ ⊥ ∧
      Disjoint (commonEigenspace ρ ε₁) (commonEigenspace ρ ε₂) := by
  intro ρ ε₁ ε₂
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨(1, 0), fun s ↦ by simp [ρ, ε₁], by decide⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨(0, 1), fun s ↦ by simp [ρ, ε₂], by decide⟩
  · refine disjoint_commonEigenspace_of_ne ρ (fun h ↦ ?_)
    have h1 := congrFun h 1
    simp [ε₁, ε₂] at h1

-- Product intertwining obstruction on `ℤ × ℤ` over `S = ℤ`.
example :
    let ρ₁ : ℤ → (ℤ →ₗ[ℤ] ℤ) := fun s ↦ s • LinearMap.id
    let ρ₂ : ℤ → (ℤ →ₗ[ℤ] ℤ) := fun s ↦ (2 * s) • LinearMap.id
    let ρN : ℤ → (ℤ × ℤ →ₗ[ℤ] ℤ × ℤ) :=
      fun s ↦ LinearMap.prodMap ((2 * s) • LinearMap.id) ((3 * s) • LinearMap.id)
    ¬ ∃ e : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ),
      ∀ s x, e (LinearMap.prodMap (ρ₁ s) (ρ₂ s) x) = ρN s (e x) := by
  intro ρ₁ ρ₂ ρN
  let ε : ℤ → ℤ := fun s ↦ s
  have h₁ : commonEigenspace ρ₁ ε ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨1, fun s ↦ by simp [ρ₁, ε], one_ne_zero⟩
  have hN : commonEigenspace ρN ε = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, b⟩ hab
    have h1 := hab 1
    simp only [ρN, ε, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, mul_one, one_mul, Prod.smul_mk, Prod.mk.injEq] at h1
    rw [Submodule.mem_bot, Prod.mk_eq_zero]
    omega
  exact not_exists_intertwining_linearEquiv_prod_of_commonEigenspace ρ₂ h₁ hN

end Examples

end PaperLib.Module.End
