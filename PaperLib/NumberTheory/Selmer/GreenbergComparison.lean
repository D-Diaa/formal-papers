module

public import PaperLib.NumberTheory.Selmer.Duality
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.RingTheory.Ideal.IsPrincipal

/-!
# Direct-Sum Selmer Decompositions, Rank-Zero Vanishing, and Iwasawa–Greenberg Comparisons

This module builds reusable Selmer comparison, Poitou–Tate rank-zero vanishing, and abstract
Iwasawa–Greenberg Main Conjecture equivalence infrastructure directly on top of
`PaperLib.NumberTheory.Selmer.{Defs,Lattice,Modification,Duality}` and
`TauCeti.RingTheory.Iwasawa.Char.Ideal`:

1. **Direct-sum Selmer structures and product/Shapiro decompositions**: defines
   `prodSelmerStructure F₁ F₂` on product local modules `v ↦ Hloc₁ v × Hloc₂ v`, proves the
   submodule equality `selmerModule_prod_eq_prod`, constructs the explicit `R`-linear equivalences
   `selmerModuleProdEquiv` and `selmerModuleEquivProdOfEquiv` (the latter transferring across
   global and local `R`-linear equivalences intertwining localization), defines `prodLocalPairing`
   for local bilinear pairings into a common dualizing module, and proves that dualization commutes
   with products (`dualSelmerStructure_prodSelmerStructure`).
2. **Rank-zero Selmer vanishing from one-dimensional relaxed classes**: over a field `K`, proves
   that a one-dimensional relaxed Selmer subspace cut down by a local restriction that does not
   vanish on it has trivial strict intersection (`selmer_strict_eq_bot_of_span_eq_relax`,
   `selmer_strict_eq_bot_of_finrank_relax_eq_one`,
   `selmerModule_eq_bot_of_finrank_eq_one_of_localCond_eq_bot`), and deduces Poitou–Tate dual
   Selmer vanishing when the local target is one-dimensional and paired left-separatingly against
   the dual Selmer module (`dual_selmer_eq_bot_of_surjective_obstruction`,
   `selmer_eq_bot_of_pairing_injective_and_one_dim_target`).
3. **Abstract Iwasawa–Greenberg characteristic-ideal transfers and Main Conjecture equivalences**:
   establishes `charIdeal_prod`, `charIdeal_ne_bot`, principal-ideal cancellation for equality and
   divisibility (`ideal_mul_cancel_left_of_isPrincipal_ne_bot`, `charIdeal_mul_left_cancel`,
   `charIdeal_mul_le_mul_left_iff`), pseudo-null factor stripping
   (`charIdeal_le_of_prod_le_of_isPseudoNull`), regulator quotient transfer
   (`charIdeal_quotient_span_of_isPseudoIsomorphism`), and the three-sequence Iwasawa–Greenberg
   master identity and Main Conjecture equality/divisibility equivalences
   (`iwasawa_greenberg_master_identity`, `iwasawa_greenberg_main_conjecture_equiv`,
   `iwasawa_greenberg_divisibility_equiv`, `iwasawa_greenberg_reverse_divisibility_equiv`),
   accompanied by concrete `[Nontrivial]` witnesses over `ℤ` and `ℚ`.

## Main declarations

* `NumberTheory.prodSelmerStructure`, `NumberTheory.selmerModule_prod_eq_prod`,
  `NumberTheory.selmerModuleProdEquiv`, `NumberTheory.selmerModuleEquivProdOfEquiv`: direct-sum
  Selmer structure and explicit global product/Shapiro `R`-linear equivalences.
* `NumberTheory.prodLocalPairing`, `NumberTheory.dualSelmerStructure_prodSelmerStructure`: product
  of local bilinear pairings and commutation of `dualSelmerStructure` with `prodSelmerStructure`.
* `NumberTheory.selmer_strict_eq_bot_of_span_eq_relax`,
  `NumberTheory.selmer_strict_eq_bot_of_finrank_relax_eq_one`,
  `NumberTheory.selmerModule_eq_bot_of_finrank_eq_one_of_localCond_eq_bot`: rank-zero vanishing of
  strict Selmer submodules inside one-dimensional relaxed Selmer spaces over a field.
* `NumberTheory.dual_selmer_eq_bot_of_surjective_obstruction`,
  `NumberTheory.selmer_eq_bot_of_pairing_injective_and_one_dim_target`: Poitou–Tate dual Selmer
  vanishing under a left-separating pairing with a one-dimensional local target.
* `NumberTheory.charIdeal_prod`, `NumberTheory.charIdeal_ne_bot`,
  `NumberTheory.ideal_mul_cancel_left_of_isPrincipal_ne_bot`,
  `NumberTheory.charIdeal_mul_left_cancel`, `NumberTheory.charIdeal_mul_le_mul_left_iff`,
  `NumberTheory.charIdeal_le_of_prod_le_of_isPseudoNull`,
  `NumberTheory.charIdeal_quotient_span_of_isPseudoIsomorphism`: characteristic-ideal product,
  non-vanishing, principal-ideal cancellation, unit/pseudo-null stripping, and regulator quotient
  transfer lemmas.
* `NumberTheory.iwasawa_greenberg_master_identity`,
  `NumberTheory.iwasawa_greenberg_main_conjecture_equiv`,
  `NumberTheory.iwasawa_greenberg_divisibility_equiv`,
  `NumberTheory.iwasawa_greenberg_reverse_divisibility_equiv`: abstract three-sequence
  Iwasawa–Greenberg master identity and Main Conjecture equality and divisibility equivalences.
* `NumberTheory.exists_nontrivial_iwasawa_greenberg_witness_int`,
  `NumberTheory.exists_nontrivial_iwasawa_greenberg_failure_int`,
  `NumberTheory.exists_nontrivial_rank_zero_vanishing_rat`: concrete `[Nontrivial]` positive and
  negative witnesses over `ℤ` and `ℚ`.
-/

@[expose] public section

namespace NumberTheory

section ProductSelmer

section Semiring

variable {R V : Type*} {Hloc₁ Hloc₂ : V → Type*} [Semiring R]
  [∀ v, AddCommMonoid (Hloc₁ v)] [∀ v, Module R (Hloc₁ v)]
  [∀ v, AddCommMonoid (Hloc₂ v)] [∀ v, Module R (Hloc₂ v)]

/-- Direct-sum (product) Selmer structure on the family `v ↦ Hloc₁ v × Hloc₂ v`, assigning at each
place `v` the product submodule `(F₁.localCond v).prod (F₂.localCond v)`. -/
def prodSelmerStructure (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂) :
    LinearSelmerStructure R (fun v ↦ Hloc₁ v × Hloc₂ v) where
  localCond v := (F₁.localCond v).prod (F₂.localCond v)

/-- Definitional equation for `prodSelmerStructure F₁ F₂`. -/
theorem prodSelmerStructure_def (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂) :
    prodSelmerStructure F₁ F₂ = ⟨fun v ↦ (F₁.localCond v).prod (F₂.localCond v)⟩ :=
  rfl

/-- At each place `v`, the local condition of `prodSelmerStructure F₁ F₂` is the product submodule
`(F₁.localCond v).prod (F₂.localCond v)`. -/
theorem prodSelmerStructure_localCond (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂) (v : V) :
    (prodSelmerStructure F₁ F₂).localCond v = (F₁.localCond v).prod (F₂.localCond v) :=
  rfl

/-- Membership in the product local condition at `v` holds componentwise. -/
@[simp, grind =]
theorem mem_prodSelmerStructure_localCond_iff {F₁ : LinearSelmerStructure R Hloc₁}
    {F₂ : LinearSelmerStructure R Hloc₂} {v : V} {x : Hloc₁ v × Hloc₂ v} :
    x ∈ (prodSelmerStructure F₁ F₂).localCond v ↔
      x.1 ∈ F₁.localCond v ∧ x.2 ∈ F₂.localCond v :=
  Iff.rfl

section GlobalProd

variable {Hglob₁ Hglob₂ : Type*}
  [AddCommMonoid Hglob₁] [Module R Hglob₁]
  [AddCommMonoid Hglob₂] [Module R Hglob₂]

/-- The Selmer module of a product localization family `v ↦ (loc₁ v).prodMap (loc₂ v)` with respect
to `prodSelmerStructure F₁ F₂` equals the product submodule
`(selmerModule loc₁ F₁).prod (selmerModule loc₂ F₂)`. -/
theorem selmerModule_prod_eq_prod
    (loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v)
    (loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂) :
    selmerModule (fun v ↦ (loc₁ v).prodMap (loc₂ v)) (prodSelmerStructure F₁ F₂) =
      (selmerModule loc₁ F₁).prod (selmerModule loc₂ F₂) := by
  ext ⟨x₁, x₂⟩
  simp [forall_and]

/-- Explicit `R`-linear equivalence between the global Selmer module of a product localization
family for `prodSelmerStructure F₁ F₂` and `selmerModule loc₁ F₁ × selmerModule loc₂ F₂`. -/
def selmerModuleProdEquiv
    (loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v)
    (loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂) :
    selmerModule (fun v ↦ (loc₁ v).prodMap (loc₂ v)) (prodSelmerStructure F₁ F₂) ≃ₗ[R]
      selmerModule loc₁ F₁ × selmerModule loc₂ F₂ where
  toFun x :=
    (⟨x.1.1, mem_selmerModule_iff.mpr fun v ↦ (mem_selmerModule_iff.mp x.2 v).1⟩,
      ⟨x.1.2, mem_selmerModule_iff.mpr fun v ↦ (mem_selmerModule_iff.mp x.2 v).2⟩)
  invFun y :=
    ⟨(y.1.1, y.2.1),
      mem_selmerModule_iff.mpr fun v ↦
        ⟨mem_selmerModule_iff.mp y.1.2 v, mem_selmerModule_iff.mp y.2.2 v⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional equation for `selmerModuleProdEquiv loc₁ loc₂ F₁ F₂`. -/
theorem selmerModuleProdEquiv_def
    (loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v)
    (loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂) :
    (selmerModuleProdEquiv loc₁ loc₂ F₁ F₂ :
        selmerModule (fun v ↦ (loc₁ v).prodMap (loc₂ v)) (prodSelmerStructure F₁ F₂) →
          selmerModule loc₁ F₁ × selmerModule loc₂ F₂) =
      fun x ↦
        (⟨x.1.1, mem_selmerModule_iff.mpr fun v ↦ (mem_selmerModule_iff.mp x.2 v).1⟩,
          ⟨x.1.2, mem_selmerModule_iff.mpr fun v ↦ (mem_selmerModule_iff.mp x.2 v).2⟩) :=
  rfl

@[simp, grind =]
theorem selmerModuleProdEquiv_apply_fst
    (loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v)
    (loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂)
    (x : selmerModule (fun v ↦ (loc₁ v).prodMap (loc₂ v)) (prodSelmerStructure F₁ F₂)) :
    ((selmerModuleProdEquiv loc₁ loc₂ F₁ F₂ x).1 : Hglob₁) = x.1.1 :=
  rfl

@[simp, grind =]
theorem selmerModuleProdEquiv_apply_snd
    (loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v)
    (loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂)
    (x : selmerModule (fun v ↦ (loc₁ v).prodMap (loc₂ v)) (prodSelmerStructure F₁ F₂)) :
    ((selmerModuleProdEquiv loc₁ loc₂ F₁ F₂ x).2 : Hglob₂) = x.1.2 :=
  rfl

@[simp, grind =]
theorem selmerModuleProdEquiv_symm_apply
    (loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v)
    (loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂)
    (y : selmerModule loc₁ F₁ × selmerModule loc₂ F₂) :
    ((selmerModuleProdEquiv loc₁ loc₂ F₁ F₂).symm y : Hglob₁ × Hglob₂) = (y.1.1, y.2.1) :=
  rfl

section ShapiroProd

variable {Hglob : Type*} {Hloc : V → Type*}
  [AddCommMonoid Hglob] [Module R Hglob]
  [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

/-- Shapiro/product Selmer decomposition along global and local `R`-linear equivalences: if
`eGlob : Hglob ≃ₗ[R] Hglob₁ × Hglob₂` and `eLoc v : Hloc v ≃ₗ[R] Hloc₁ v × Hloc₂ v` intertwine
`loc v` with `(loc₁ v).prodMap (loc₂ v)` and carry `F.localCond v` onto
`(F₁.localCond v).prod (F₂.localCond v)`, then `selmerModule loc F` is `R`-linearly equivalent to
`selmerModule loc₁ F₁ × selmerModule loc₂ F₂`. -/
def selmerModuleEquivProdOfEquiv
    (loc : ∀ v : V, Hglob →ₗ[R] Hloc v)
    (loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v)
    (loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v)
    (F : LinearSelmerStructure R Hloc)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂)
    (eGlob : Hglob ≃ₗ[R] Hglob₁ × Hglob₂)
    (eLoc : ∀ v : V, Hloc v ≃ₗ[R] Hloc₁ v × Hloc₂ v)
    (hcomm : ∀ (v : V) (x : Hglob),
      eLoc v (loc v x) = (loc₁ v (eGlob x).1, loc₂ v (eGlob x).2))
    (hcond : ∀ v : V, (F.localCond v).map (eLoc v).toLinearMap =
      (F₁.localCond v).prod (F₂.localCond v)) :
    selmerModule loc F ≃ₗ[R] selmerModule loc₁ F₁ × selmerModule loc₂ F₂ :=
  let hmem : ∀ (v : V) (y : Hloc v),
      y ∈ F.localCond v ↔ (eLoc v y).1 ∈ F₁.localCond v ∧ (eLoc v y).2 ∈ F₂.localCond v := by
    intro v y
    have hiff : eLoc v y ∈ (F.localCond v).map (eLoc v).toLinearMap ↔ y ∈ F.localCond v := by
      simp
    rw [← hiff, hcond v, Submodule.mem_prod]
  let hmap : (selmerModule loc F).map eGlob.toLinearMap =
      selmerModule (fun v ↦ (loc₁ v).prodMap (loc₂ v)) (prodSelmerStructure F₁ F₂) := by
    ext p
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_selmerModule_iff,
      LinearMap.prodMap_apply, mem_prodSelmerStructure_localCond_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ v
      have hv := (hmem v (loc v x)).mp (hx v)
      rwa [hcomm v x] at hv
    · intro hp
      refine ⟨eGlob.symm p, fun v ↦ ?_, eGlob.apply_symm_apply p⟩
      rw [hmem v, hcomm v, eGlob.apply_symm_apply p]
      exact hp v
  (eGlob.ofSubmodules (selmerModule loc F)
    (selmerModule (fun v ↦ (loc₁ v).prodMap (loc₂ v)) (prodSelmerStructure F₁ F₂)) hmap).trans
    (selmerModuleProdEquiv loc₁ loc₂ F₁ F₂)

variable {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
  {loc₁ : ∀ v : V, Hglob₁ →ₗ[R] Hloc₁ v}
  {loc₂ : ∀ v : V, Hglob₂ →ₗ[R] Hloc₂ v}
  {F : LinearSelmerStructure R Hloc}
  {F₁ : LinearSelmerStructure R Hloc₁}
  {F₂ : LinearSelmerStructure R Hloc₂}
  {eGlob : Hglob ≃ₗ[R] Hglob₁ × Hglob₂}
  {eLoc : ∀ v : V, Hloc v ≃ₗ[R] Hloc₁ v × Hloc₂ v}
  {hcomm : ∀ (v : V) (x : Hglob),
    eLoc v (loc v x) = (loc₁ v (eGlob x).1, loc₂ v (eGlob x).2)}
  {hcond : ∀ v : V, (F.localCond v).map (eLoc v).toLinearMap =
    (F₁.localCond v).prod (F₂.localCond v)}

@[simp, grind =]
theorem selmerModuleEquivProdOfEquiv_apply_fst (x : selmerModule loc F) :
    ((selmerModuleEquivProdOfEquiv loc loc₁ loc₂ F F₁ F₂ eGlob eLoc hcomm hcond x).1 : Hglob₁) =
      (eGlob x.1).1 :=
  rfl

@[simp, grind =]
theorem selmerModuleEquivProdOfEquiv_apply_snd (x : selmerModule loc F) :
    ((selmerModuleEquivProdOfEquiv loc loc₁ loc₂ F F₁ F₂ eGlob eLoc hcomm hcond x).2 : Hglob₂) =
      (eGlob x.1).2 :=
  rfl

@[simp, grind =]
theorem selmerModuleEquivProdOfEquiv_symm_apply
    (y : selmerModule loc₁ F₁ × selmerModule loc₂ F₂) :
    ((selmerModuleEquivProdOfEquiv loc loc₁ loc₂ F F₁ F₂ eGlob eLoc hcomm hcond).symm y : Hglob) =
      eGlob.symm (y.1.1, y.2.1) :=
  rfl

end ShapiroProd

end GlobalProd

end Semiring

section ProdDuality

variable {R V D : Type*} {Hloc₁ Hloc₂ HlocDual₁ HlocDual₂ : V → Type*}
  [CommSemiring R] [AddCommMonoid D] [Module R D]
  [∀ v, AddCommMonoid (Hloc₁ v)] [∀ v, Module R (Hloc₁ v)]
  [∀ v, AddCommMonoid (Hloc₂ v)] [∀ v, Module R (Hloc₂ v)]
  [∀ v, AddCommMonoid (HlocDual₁ v)] [∀ v, Module R (HlocDual₁ v)]
  [∀ v, AddCommMonoid (HlocDual₂ v)] [∀ v, Module R (HlocDual₂ v)]

/-- Orthogonal direct-sum family of local `R`-bilinear pairings
`(x₁, x₂) ↦ (y₁, y₂) ↦ B₁ v x₁ y₁ + B₂ v x₂ y₂` into a common dualizing `R`-module `D`. -/
def prodLocalPairing
    (B₁ : ∀ v : V, Hloc₁ v →ₗ[R] HlocDual₁ v →ₗ[R] D)
    (B₂ : ∀ v : V, Hloc₂ v →ₗ[R] HlocDual₂ v →ₗ[R] D) (v : V) :
    (Hloc₁ v × Hloc₂ v) →ₗ[R] (HlocDual₁ v × HlocDual₂ v) →ₗ[R] D :=
  ((B₁ v).comp (LinearMap.fst R (Hloc₁ v) (Hloc₂ v))).compl₂
      (LinearMap.fst R (HlocDual₁ v) (HlocDual₂ v)) +
    ((B₂ v).comp (LinearMap.snd R (Hloc₁ v) (Hloc₂ v))).compl₂
      (LinearMap.snd R (HlocDual₁ v) (HlocDual₂ v))

/-- Definitional equation for `prodLocalPairing B₁ B₂ v`. -/
theorem prodLocalPairing_def
    (B₁ : ∀ v : V, Hloc₁ v →ₗ[R] HlocDual₁ v →ₗ[R] D)
    (B₂ : ∀ v : V, Hloc₂ v →ₗ[R] HlocDual₂ v →ₗ[R] D) (v : V) :
    prodLocalPairing B₁ B₂ v =
      ((B₁ v).comp (LinearMap.fst R (Hloc₁ v) (Hloc₂ v))).compl₂
          (LinearMap.fst R (HlocDual₁ v) (HlocDual₂ v)) +
        ((B₂ v).comp (LinearMap.snd R (Hloc₁ v) (Hloc₂ v))).compl₂
          (LinearMap.snd R (HlocDual₁ v) (HlocDual₂ v)) :=
  rfl

/-- Evaluating `prodLocalPairing B₁ B₂ v` on `(x₁, x₂)` and `(y₁, y₂)` yields
`B₁ v x₁ y₁ + B₂ v x₂ y₂`. -/
@[simp, grind =]
theorem prodLocalPairing_apply
    (B₁ : ∀ v : V, Hloc₁ v →ₗ[R] HlocDual₁ v →ₗ[R] D)
    (B₂ : ∀ v : V, Hloc₂ v →ₗ[R] HlocDual₂ v →ₗ[R] D) (v : V)
    (x : Hloc₁ v × Hloc₂ v) (y : HlocDual₁ v × HlocDual₂ v) :
    prodLocalPairing B₁ B₂ v x y = B₁ v x.1 y.1 + B₂ v x.2 y.2 :=
  rfl

/-- Dualization commutes with direct-sum Selmer structures under `prodLocalPairing`. -/
theorem dualSelmerStructure_prodSelmerStructure
    (B₁ : ∀ v : V, Hloc₁ v →ₗ[R] HlocDual₁ v →ₗ[R] D)
    (B₂ : ∀ v : V, Hloc₂ v →ₗ[R] HlocDual₂ v →ₗ[R] D)
    (F₁ : LinearSelmerStructure R Hloc₁)
    (F₂ : LinearSelmerStructure R Hloc₂) :
    dualSelmerStructure (prodLocalPairing B₁ B₂) (prodSelmerStructure F₁ F₂) =
      prodSelmerStructure (dualSelmerStructure B₁ F₁) (dualSelmerStructure B₂ F₂) := by
  ext v ⟨y₁, y₂⟩
  simp only [mem_dualSelmerStructure_localCond_iff, mem_prodSelmerStructure_localCond_iff,
    prodLocalPairing_apply, Prod.forall]
  constructor
  · intro h
    refine ⟨fun x₁ hx₁ ↦ ?_, fun x₂ hx₂ ↦ ?_⟩
    · simpa using h x₁ 0 ⟨hx₁, (F₂.localCond v).zero_mem⟩
    · simpa using h 0 x₂ ⟨(F₁.localCond v).zero_mem, hx₂⟩
  · rintro ⟨h₁, h₂⟩ x₁ x₂ ⟨hx₁, hx₂⟩
    rw [h₁ x₁ hx₁, h₂ x₂ hx₂, add_zero]

end ProdDuality

end ProductSelmer

section RankZeroVanishing

variable {K Hglob Hloc : Type*} [Field K]
  [AddCommGroup Hglob] [Module K Hglob]
  [AddCommGroup Hloc] [Module K Hloc]

/-- If a relaxed Selmer subspace `S_relax ≤ Hglob` is spanned by a single class `z` whose local
restriction `loc z` is nonzero, then its strict intersection `S_relax ⊓ LinearMap.ker loc`
vanishes. -/
theorem selmer_strict_eq_bot_of_span_eq_relax
    {S_relax : Submodule K Hglob} {loc : Hglob →ₗ[K] Hloc} {z : Hglob}
    (hspan : S_relax = K ∙ z) (hz : loc z ≠ 0) :
    S_relax ⊓ LinearMap.ker loc = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rcases Submodule.mem_inf.mp hx with ⟨hxS, hxker⟩
  rw [hspan, Submodule.mem_span_singleton] at hxS
  rcases hxS with ⟨c, rfl⟩
  rw [LinearMap.mem_ker, map_smul, smul_eq_zero] at hxker
  rcases hxker with rfl | h0
  · simp
  · exact absurd h0 hz

/-- If `Module.finrank K S_relax = 1` and some class `z ∈ S_relax` has nonzero local restriction
`loc z ≠ 0`, then the strict subspace `S_relax ⊓ LinearMap.ker loc` is `⊥`. -/
theorem selmer_strict_eq_bot_of_finrank_relax_eq_one
    {S_relax : Submodule K Hglob} {loc : Hglob →ₗ[K] Hloc}
    (hrank : Module.finrank K S_relax = 1)
    (hnonvan : ∃ z ∈ S_relax, loc z ≠ 0) :
    S_relax ⊓ LinearMap.ker loc = ⊥ := by
  rcases hnonvan with ⟨z, hzS, hz⟩
  have hspan_sub : (K ∙ (⟨z, hzS⟩ : S_relax)) = ⊤ := by
    have hz_ne : (⟨z, hzS⟩ : S_relax) ≠ 0 := by
      intro h0
      have hval : z = 0 := congrArg Subtype.val h0
      exact hz (by simp [hval])
    have hfin : Module.Finite K S_relax := Module.finite_of_finrank_pos (by omega)
    have hrank_span : Module.finrank K (K ∙ (⟨z, hzS⟩ : S_relax)) = Module.finrank K S_relax := by
      rw [finrank_span_singleton hz_ne, hrank]
    exact Submodule.eq_top_of_finrank_eq hrank_span
  have hspan : S_relax = K ∙ z := by
    apply le_antisymm
    · intro x hx
      have hxtop : (⟨x, hx⟩ : S_relax) ∈ (K ∙ (⟨z, hzS⟩ : S_relax)) := by
        rw [hspan_sub]
        trivial
      rw [Submodule.mem_span_singleton] at hxtop ⊢
      rcases hxtop with ⟨c, hc⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzS)
  exact selmer_strict_eq_bot_of_span_eq_relax hspan hz

/-- Specialization of rank-zero strict Selmer vanishing to `LinearSelmerStructure`: if `F₁ ≤ F₂`
with `F₁.localCond v₀ = ⊥`, `Module.finrank K (selmerModule loc F₂) = 1`, and some class in
`selmerModule loc F₂` has nonzero localization at `v₀`, then `selmerModule loc F₁ = ⊥`. -/
theorem selmerModule_eq_bot_of_finrank_eq_one_of_localCond_eq_bot
    {V : Type*} {HlocV : V → Type*}
    [∀ v, AddCommGroup (HlocV v)] [∀ v, Module K (HlocV v)]
    {loc : ∀ v : V, Hglob →ₗ[K] HlocV v}
    {F₁ F₂ : LinearSelmerStructure K HlocV}
    (hle : F₁ ≤ F₂) {v₀ : V} (hbot : F₁.localCond v₀ = ⊥)
    (hrank : Module.finrank K (selmerModule loc F₂) = 1)
    (hnonvan : ∃ z ∈ selmerModule loc F₂, loc v₀ z ≠ 0) :
    selmerModule loc F₁ = ⊥ := by
  have hsub : selmerModule loc F₁ ≤ selmerModule loc F₂ ⊓ LinearMap.ker (loc v₀) := by
    refine le_inf (selmerModule_mono_of_le hle) ?_
    intro x hx
    rw [LinearMap.mem_ker]
    have hmem := mem_selmerModule_iff.mp hx v₀
    rwa [hbot, Submodule.mem_bot] at hmem
  rw [selmer_strict_eq_bot_of_finrank_relax_eq_one hrank hnonvan] at hsub
  exact le_bot_iff.mp hsub

/-- Poitou–Tate dual Selmer vanishing from a surjective local obstruction: if a dual Selmer module
`S_dual` pairs left-separatingly with `Hloc` into a `K`-vector space `D` and annihilates the local
image of `S_relax` under `loc`, while `loc` is surjective onto `Hloc`, then `S_dual` is trivial
(`Subsingleton S_dual`). -/
theorem dual_selmer_eq_bot_of_surjective_obstruction
    {S_dual D : Type*}
    [AddCommGroup S_dual] [Module K S_dual]
    [AddCommGroup D] [Module K D]
    {S_relax : Submodule K Hglob} {loc : Hglob →ₗ[K] Hloc}
    (P : S_dual →ₗ[K] Hloc →ₗ[K] D)
    (hsep : P.SeparatingLeft)
    (hann : ∀ y : S_dual, ∀ z ∈ S_relax, P y (loc z) = 0)
    (hsurj : ∀ w : Hloc, ∃ z ∈ S_relax, loc z = w) :
    Subsingleton S_dual := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun y ↦ hsep y fun w ↦ ?_
  rcases hsurj w with ⟨z, hz, rfl⟩
  exact hann y z hz

/-- Poitou–Tate dual Selmer vanishing for a one-dimensional local target: if `S_dual` pairs
left-separatingly with a one-dimensional `K`-vector space `Hloc` (equivalently, `S_dual` embeds
into `Hloc →ₗ[K] D` vanishing on `loc(S_relax)`), and there exists `z ∈ S_relax` with `loc z ≠ 0`,
then `S_dual = ⊥` (as a `Submodule K HglobDual`). -/
theorem selmer_eq_bot_of_pairing_injective_and_one_dim_target
    {HglobDual D : Type*}
    [AddCommGroup HglobDual] [Module K HglobDual]
    [AddCommGroup D] [Module K D]
    {S_relax : Submodule K Hglob} {S_dual : Submodule K HglobDual}
    {loc : Hglob →ₗ[K] Hloc}
    (P : S_dual →ₗ[K] Hloc →ₗ[K] D)
    (hsep : P.SeparatingLeft)
    (hann : ∀ y : S_dual, ∀ z ∈ S_relax, P y (loc z) = 0)
    (hrank : Module.finrank K Hloc = 1)
    (hnonvan : ∃ z ∈ S_relax, loc z ≠ 0) :
    S_dual = ⊥ := by
  rcases hnonvan with ⟨z, hzS, hz⟩
  have hfin : Module.Finite K Hloc := Module.finite_of_finrank_pos (by omega)
  have htop : (K ∙ loc z) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hz, hrank])
  have hsurj : ∀ w : Hloc, ∃ x ∈ S_relax, loc x = w := by
    intro w
    have hw : w ∈ (K ∙ loc z) := by
      rw [htop]
      trivial
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    exact ⟨c • z, S_relax.smul_mem c hzS, map_smul loc c z⟩
  have hsub : Subsingleton S_dual :=
    dual_selmer_eq_bot_of_surjective_obstruction P hsep hann hsurj
  exact (Submodule.subsingleton_iff_eq_bot (p := S_dual)).mp hsub

end RankZeroVanishing

section IwasawaGreenberg

open TauCeti.Iwasawa

section NoetherianRing

variable {R : Type*} [CommRing R]

/-- Multiplicativity of characteristic ideals on direct products: for finitely generated torsion
modules `M₁` and `M₂` over a Noetherian ring `R`,
`charIdeal R (M₁ × M₂) = charIdeal R M₁ * charIdeal R M₂`. -/
theorem charIdeal_prod [IsNoetherianRing R]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M₁] [Module.Finite R M₂]
    (hM₁ : Module.IsTorsion R M₁) (hM₂ : Module.IsTorsion R M₂) :
    charIdeal R (M₁ × M₂) = charIdeal R M₁ * charIdeal R M₂ :=
  charIdeal_eq_mul_of_exact (hM₁.prod hM₂) .inl_snd
    LinearMap.inl_injective LinearMap.snd_surjective

/-- In a domain `R`, the characteristic ideal of any `R`-module `M` is nonzero: every prime in the
support of `charDivisor R M` has height one and is therefore nonzero, and a finite product of
nonzero ideals in a domain is nonzero. -/
theorem charIdeal_ne_bot [IsDomain R]
    {M : Type*} [AddCommGroup M] [Module R M] :
    charIdeal R M ≠ ⊥ := by
  rw [charIdeal_def, Finsupp.prod]
  refine Finset.prod_ne_zero_iff.mpr fun 𝔭 h𝔭 ↦ pow_ne_zero _ ?_
  have hht : 𝔭.asIdeal.height = 1 := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp h𝔭 (charDivisor_apply_of_height_ne_one hne)
  intro hbot
  have hbot' : 𝔭.asIdeal = ⊥ := hbot
  rw [hbot', Ideal.height_bot] at hht
  exact zero_ne_one hht

/-- Left cancellation of multiplication by a nonzero principal ideal in a domain, simultaneously
for `≤` and `=`. -/
theorem ideal_mul_le_mul_left_iff_of_isPrincipal_ne_bot [IsDomain R]
    {I J K : Ideal R} [I.IsPrincipal] (hI : I ≠ ⊥) :
    I * J ≤ I * K ↔ J ≤ K := by
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I
  have ha0 : a ≠ 0 := by
    intro h0
    apply hI
    rw [ha, h0, Ideal.submodule_span_eq, Ideal.span_singleton_eq_bot]
  rw [ha, Ideal.submodule_span_eq]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ mul_le_mul_right h _⟩
  have hax : a * x ∈ Ideal.span {a} * K :=
    h (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hx)
  have hmul_sub : Ideal.span {a} * K ≤ Submodule.map (LinearMap.lsmul R R a) K := by
    rw [Ideal.mul_le]
    intro r hr y hy
    rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
    refine ⟨c * y, K.mul_mem_left c hy, ?_⟩
    simp [mul_assoc]
  rcases hmul_sub hax with ⟨y, hyK, hy⟩
  have hy' : a * y = a * x := by simpa [smul_eq_mul] using hy
  rwa [← mul_left_cancel₀ ha0 hy']

/-- Left cancellation of equality for multiplication by a nonzero principal ideal in a domain. -/
theorem ideal_mul_cancel_left_of_isPrincipal_ne_bot [IsDomain R]
    {I J K : Ideal R} [I.IsPrincipal] (hI : I ≠ ⊥) (h : I * J = I * K) :
    J = K :=
  le_antisymm
    ((ideal_mul_le_mul_left_iff_of_isPrincipal_ne_bot hI).mp h.le)
    ((ideal_mul_le_mul_left_iff_of_isPrincipal_ne_bot hI).mp h.ge)

/-- Stripping a unit factor and a pseudo-null summand from a characteristic-ideal divisibility: if
`(f * g) ≤ charIdeal R (M₁ × M₂)`, `M₂` is pseudo-null, and `g` is a unit, then
`(f) ≤ charIdeal R M₁`. -/
theorem charIdeal_le_of_prod_le_of_isPseudoNull [IsDomain R] [IsNoetherianRing R]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [Module.Finite R M₁]
    (hM₁ : Module.IsTorsion R M₁) (hM₂ : IsPseudoNull R M₂)
    {f g : R} (hg : IsUnit g)
    (hle : Ideal.span {f * g} ≤ charIdeal R (M₁ × M₂)) :
    Ideal.span {f} ≤ charIdeal R M₁ := by
  have hfin₂ : Module.Finite R M₂ := hM₂.finite
  rw [charIdeal_prod hM₁ hM₂.isTorsion, hM₂.charIdeal_eq_top, Ideal.mul_top] at hle
  have hspan : Ideal.span {f * g} = Ideal.span {f} := by
    rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_top.mpr hg,
      Ideal.mul_top]
  rwa [hspan] at hle

section MasterIdentity

variable [IsNoetherianRing R]
  {Q HlocQ C₁ C₂ XStr XUnb XBalTors : Type*}
  [AddCommGroup Q] [Module R Q]
  [AddCommGroup HlocQ] [Module R HlocQ]
  [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup XStr] [Module R XStr]
  [AddCommGroup XUnb] [Module R XUnb]
  [AddCommGroup XBalTors] [Module R XBalTors]
  [Module.Finite R HlocQ] [Module.Finite R XUnb] [Module.Finite R XStr]

/-- **Iwasawa–Greenberg Master Identity**: over a Noetherian ring `R`, given three short exact
sequences of finitely generated torsion `R`-modules
`0 → Q → HlocQ → C₁ → 0`, `0 → C₁ → XUnb → XStr → 0`, and `0 → C₂ → XStr → XBalTors → 0`
together with `charIdeal R C₂ = charIdeal R C₁` and `charIdeal R HlocQ = Ideal.span {L}`, we have
`charIdeal R XUnb * charIdeal R Q ^ 2 = Ideal.span {L} ^ 2 * charIdeal R XBalTors`. -/
theorem iwasawa_greenberg_master_identity
    (hHlocQ : Module.IsTorsion R HlocQ)
    (hXUnb : Module.IsTorsion R XUnb)
    (hXStr : Module.IsTorsion R XStr)
    {ι₁ : Q →ₗ[R] HlocQ} {π₁ : HlocQ →ₗ[R] C₁}
    (hex₁ : Function.Exact ι₁ π₁) (hinj₁ : Function.Injective ι₁) (hsurj₁ : Function.Surjective π₁)
    {ι₂ : C₁ →ₗ[R] XUnb} {π₂ : XUnb →ₗ[R] XStr}
    (hex₂ : Function.Exact ι₂ π₂) (hinj₂ : Function.Injective ι₂) (hsurj₂ : Function.Surjective π₂)
    {ι₃ : C₂ →ₗ[R] XStr} {π₃ : XStr →ₗ[R] XBalTors}
    (hex₃ : Function.Exact ι₃ π₃) (hinj₃ : Function.Injective ι₃) (hsurj₃ : Function.Surjective π₃)
    (hdual : charIdeal R C₂ = charIdeal R C₁)
    {L : R} (hreg : charIdeal R HlocQ = Ideal.span {L}) :
    charIdeal R XUnb * charIdeal R Q ^ 2 = Ideal.span {L} ^ 2 * charIdeal R XBalTors := by
  have h1 : Ideal.span {L} = charIdeal R Q * charIdeal R C₁ := by
    rw [← hreg, charIdeal_eq_mul_of_exact hHlocQ hex₁ hinj₁ hsurj₁]
  have h2 : charIdeal R XUnb = charIdeal R C₁ * charIdeal R XStr :=
    charIdeal_eq_mul_of_exact hXUnb hex₂ hinj₂ hsurj₂
  have h3 : charIdeal R XStr = charIdeal R C₁ * charIdeal R XBalTors := by
    rw [← hdual, charIdeal_eq_mul_of_exact hXStr hex₃ hinj₃ hsurj₃]
  rw [h2, h3, h1]
  ring

end MasterIdentity

end NoetherianRing

section NoetherianUFD

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- In a unique factorization domain `R`, multiplication by `charIdeal R M` cancels on the left
for ideal inclusion `≤`. -/
theorem charIdeal_mul_le_mul_left_iff
    {M : Type*} [AddCommGroup M] [Module R M] {J K : Ideal R} :
    charIdeal R M * J ≤ charIdeal R M * K ↔ J ≤ K :=
  ideal_mul_le_mul_left_iff_of_isPrincipal_ne_bot (charIdeal_ne_bot (R := R) (M := M))

/-- In a unique factorization domain `R`, multiplication by `charIdeal R M` cancels on the left
for ideal equality `=`. -/
theorem charIdeal_mul_left_cancel
    {M : Type*} [AddCommGroup M] [Module R M] {J K : Ideal R}
    (h : charIdeal R M * J = charIdeal R M * K) :
    J = K :=
  ideal_mul_cancel_left_of_isPrincipal_ne_bot (charIdeal_ne_bot (R := R) (M := M)) h

/-- Regulator quotient characteristic-ideal transfer: given a pseudo-isomorphism
`Log : Hloc →ₗ[R] R` sending `y : Hloc` to `L := Log y` with `L ≠ 0`, the quotient
`Hloc ⧸ (R ∙ y)` has characteristic ideal `Ideal.span {L}`. -/
theorem charIdeal_quotient_span_of_isPseudoIsomorphism [IsNoetherianRing R]
    {Hloc : Type*} [AddCommGroup Hloc] [Module R Hloc]
    (Log : Hloc →ₗ[R] R) (hLog : IsPseudoIsomorphism Log)
    (y : Hloc) (hL : Log y ≠ 0) :
    charIdeal R (Hloc ⧸ (R ∙ y)) = Ideal.span {Log y} := by
  have hmap : R ∙ y ≤ Submodule.comap Log (Ideal.span {Log y}) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton_self (Log y)
  let f : (Hloc ⧸ (R ∙ y)) →ₗ[R] (R ⧸ Ideal.span {Log y}) :=
    Submodule.mapQ (R ∙ y) (Ideal.span {Log y}) Log hmap
  have hf_pseudo : IsPseudoIsomorphism f := by
    have hfinH : Module.Finite R Hloc := hLog.finite_iff.mpr inferInstance
    refine IsPseudoIsomorphism.of_bijective_localizedModule_map fun 𝔭 h𝔭 ↦ ?_
    have hbij := hLog.bijective_localizedModule_map 𝔭 h𝔭
    constructor
    · -- Injectivity after localizing at a prime `𝔭` of height `≤ 1`
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      induction z using LocalizedModule.induction_on with
      | h q s =>
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (R ∙ y) q
        rw [LinearMap.mem_ker, LocalizedModule.map_mk] at hz
        have hmk : LocalizedModule.mk (f ((R ∙ y).mkQ x)) s =
            LocalizedModule.mk (Submodule.Quotient.mk (Log x)) s := rfl
        rw [hmk, ← LocalizedModule.zero_mk (1 : 𝔭.asIdeal.primeCompl),
          LocalizedModule.mk_eq] at hz
        rcases hz with ⟨t, ht⟩
        simp only [one_smul, smul_zero] at ht
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
          Ideal.mem_span_singleton] at ht
        rcases ht with ⟨r, hr⟩
        have heq : LocalizedModule.map 𝔭.asIdeal.primeCompl Log
            (LocalizedModule.mk ((t : R) • x - r • y) 1) = 0 := by
          rw [LocalizedModule.map_mk, map_sub, map_smul, map_smul, smul_eq_mul,
            smul_eq_mul]
          have hsub : (t : R) * Log x - r * Log y = 0 := by
            have hr' : (t : R) * Log x = Log y * r := by
              simpa [Submonoid.smul_def, smul_eq_mul] using hr
            rw [hr', mul_comm]
            exact sub_self _
          rw [hsub, LocalizedModule.zero_mk]
        have hker0 : LocalizedModule.mk ((t : R) • x - r • y) (1 : 𝔭.asIdeal.primeCompl) = 0 :=
          hbij.1 (by simpa using heq)
        rw [← LocalizedModule.zero_mk (1 : 𝔭.asIdeal.primeCompl),
          LocalizedModule.mk_eq] at hker0
        rcases hker0 with ⟨u, hu⟩
        simp only [one_smul, smul_zero] at hu
        rw [← LocalizedModule.zero_mk (1 : 𝔭.asIdeal.primeCompl), LocalizedModule.mk_eq]
        refine ⟨u * t, ?_⟩
        simp only [one_smul, smul_zero]
        rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_span_singleton]
        refine ⟨(u : R) * r, ?_⟩
        have hu' : (u : R) • ((t : R) • x) = (u : R) • (r • y) := by
          rw [Submonoid.smul_def, smul_sub] at hu
          exact sub_eq_zero.mp hu
        rw [Submonoid.smul_def, Submonoid.coe_mul, mul_smul, mul_smul, hu']
    · -- Surjectivity after localizing at a prime `𝔭` of height `≤ 1`
      intro z
      induction z using LocalizedModule.induction_on with
      | h q s =>
        obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {Log y}) q
        obtain ⟨w, hw⟩ := hbij.2 (LocalizedModule.mk a s)
        induction w using LocalizedModule.induction_on with
        | h x t =>
          refine ⟨LocalizedModule.mk (Submodule.Quotient.mk x) t, ?_⟩
          rw [LocalizedModule.map_mk]
          change LocalizedModule.mk (Submodule.Quotient.mk (Log x)) t =
            LocalizedModule.mk (Submodule.Quotient.mk a) s
          rw [LocalizedModule.map_mk] at hw
          rw [LocalizedModule.mk_eq] at hw ⊢
          rcases hw with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
            ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul]
          exact congrArg Submodule.Quotient.mk hu
  rw [hf_pseudo.charIdeal_eq, charIdeal_quotient_span_singleton hL]

private theorem iwasawa_greenberg_mul_le_iff_of_eq
    {Q : Type*} [AddCommGroup Q] [Module R Q]
    {L : R} (hL : L ≠ 0) {J K : Ideal R}
    (hmaster : J * charIdeal R Q ^ 2 = Ideal.span {L} ^ 2 * K) :
    Ideal.span {L ^ 2} ≤ J ↔ charIdeal R Q ^ 2 ≤ K := by
  have hL2_ne : Ideal.span {L ^ 2} ≠ (⊥ : Ideal R) := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 hL
  rw [Ideal.span_singleton_pow] at hmaster
  constructor
  · intro hle
    have hmul : Ideal.span {L ^ 2} * charIdeal R Q ^ 2 ≤ Ideal.span {L ^ 2} * K := by
      rw [← hmaster]
      exact mul_le_mul_left hle (charIdeal R Q ^ 2)
    exact (ideal_mul_le_mul_left_iff_of_isPrincipal_ne_bot hL2_ne).mp hmul
  · intro hle
    have h0 : Ideal.span {L ^ 2} * charIdeal R Q ^ 2 ≤ J * charIdeal R Q ^ 2 := by
      rw [hmaster]
      exact mul_le_mul_right hle (Ideal.span {L ^ 2})
    have hmul : charIdeal R Q * (charIdeal R Q * Ideal.span {L ^ 2}) ≤
        charIdeal R Q * (charIdeal R Q * J) := by
      have h0' : Ideal.span {L ^ 2} * (charIdeal R Q * charIdeal R Q) ≤
          J * (charIdeal R Q * charIdeal R Q) := by
        simpa only [sq] using h0
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h0'
    exact (charIdeal_mul_le_mul_left_iff (M := Q)).mp
      ((charIdeal_mul_le_mul_left_iff (M := Q)).mp hmul)

private theorem iwasawa_greenberg_reverse_le_iff_of_eq
    {Q : Type*} [AddCommGroup Q] [Module R Q]
    {L : R} (hL : L ≠ 0) {J K : Ideal R}
    (hmaster : J * charIdeal R Q ^ 2 = Ideal.span {L} ^ 2 * K) :
    J ≤ Ideal.span {L ^ 2} ↔ K ≤ charIdeal R Q ^ 2 := by
  have hL2_ne : Ideal.span {L ^ 2} ≠ (⊥ : Ideal R) := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 hL
  rw [Ideal.span_singleton_pow] at hmaster
  constructor
  · intro hle
    have hmul : Ideal.span {L ^ 2} * K ≤ Ideal.span {L ^ 2} * charIdeal R Q ^ 2 := by
      rw [← hmaster]
      exact mul_le_mul_left hle (charIdeal R Q ^ 2)
    exact (ideal_mul_le_mul_left_iff_of_isPrincipal_ne_bot hL2_ne).mp hmul
  · intro hle
    have h0 : J * charIdeal R Q ^ 2 ≤ Ideal.span {L ^ 2} * charIdeal R Q ^ 2 := by
      rw [hmaster]
      exact mul_le_mul_right hle (Ideal.span {L ^ 2})
    have hmul : charIdeal R Q * (charIdeal R Q * J) ≤
        charIdeal R Q * (charIdeal R Q * Ideal.span {L ^ 2}) := by
      have h0' : J * (charIdeal R Q * charIdeal R Q) ≤
          Ideal.span {L ^ 2} * (charIdeal R Q * charIdeal R Q) := by
        simpa only [sq] using h0
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h0'
    exact (charIdeal_mul_le_mul_left_iff (M := Q)).mp
      ((charIdeal_mul_le_mul_left_iff (M := Q)).mp hmul)

section MainConjectureEquivalence

variable [IsNoetherianRing R]
  {Q HlocQ C₁ C₂ XStr XUnb XBalTors : Type*}
  [AddCommGroup Q] [Module R Q]
  [AddCommGroup HlocQ] [Module R HlocQ]
  [AddCommGroup C₁] [Module R C₁]
  [AddCommGroup C₂] [Module R C₂]
  [AddCommGroup XStr] [Module R XStr]
  [AddCommGroup XUnb] [Module R XUnb]
  [AddCommGroup XBalTors] [Module R XBalTors]
  [Module.Finite R HlocQ] [Module.Finite R XUnb] [Module.Finite R XStr]
  (hHlocQ : Module.IsTorsion R HlocQ)
  (hXUnb : Module.IsTorsion R XUnb)
  (hXStr : Module.IsTorsion R XStr)
  {ι₁ : Q →ₗ[R] HlocQ} {π₁ : HlocQ →ₗ[R] C₁}
  (hex₁ : Function.Exact ι₁ π₁) (hinj₁ : Function.Injective ι₁) (hsurj₁ : Function.Surjective π₁)
  {ι₂ : C₁ →ₗ[R] XUnb} {π₂ : XUnb →ₗ[R] XStr}
  (hex₂ : Function.Exact ι₂ π₂) (hinj₂ : Function.Injective ι₂) (hsurj₂ : Function.Surjective π₂)
  {ι₃ : C₂ →ₗ[R] XStr} {π₃ : XStr →ₗ[R] XBalTors}
  (hex₃ : Function.Exact ι₃ π₃) (hinj₃ : Function.Injective ι₃) (hsurj₃ : Function.Surjective π₃)
  (hdual : charIdeal R C₂ = charIdeal R C₁)
  {L : R} (hL : L ≠ 0) (hreg : charIdeal R HlocQ = Ideal.span {L})

include hHlocQ hXUnb hXStr hex₁ hinj₁ hsurj₁ hex₂ hinj₂ hsurj₂ hex₃ hinj₃ hsurj₃ hdual hL hreg

/-- **Abstract Iwasawa–Greenberg Divisibility Equivalence**: under the three short exact sequences
of `iwasawa_greenberg_master_identity`, with `L ≠ 0`, the divisibility
`Ideal.span {L ^ 2} ≤ charIdeal R XUnb` holds if and only if
`charIdeal R Q ^ 2 ≤ charIdeal R XBalTors`. -/
theorem iwasawa_greenberg_divisibility_equiv :
    Ideal.span {L ^ 2} ≤ charIdeal R XUnb ↔ charIdeal R Q ^ 2 ≤ charIdeal R XBalTors :=
  iwasawa_greenberg_mul_le_iff_of_eq hL
    (iwasawa_greenberg_master_identity hHlocQ hXUnb hXStr
      hex₁ hinj₁ hsurj₁ hex₂ hinj₂ hsurj₂ hex₃ hinj₃ hsurj₃ hdual hreg)

/-- **Reverse Iwasawa–Greenberg Divisibility Equivalence**: under the three short exact sequences
of `iwasawa_greenberg_master_identity`, with `L ≠ 0`, the reverse divisibility
`charIdeal R XUnb ≤ Ideal.span {L ^ 2}` holds if and only if
`charIdeal R XBalTors ≤ charIdeal R Q ^ 2`. -/
theorem iwasawa_greenberg_reverse_divisibility_equiv :
    charIdeal R XUnb ≤ Ideal.span {L ^ 2} ↔ charIdeal R XBalTors ≤ charIdeal R Q ^ 2 :=
  iwasawa_greenberg_reverse_le_iff_of_eq hL
    (iwasawa_greenberg_master_identity hHlocQ hXUnb hXStr
      hex₁ hinj₁ hsurj₁ hex₂ hinj₂ hsurj₂ hex₃ hinj₃ hsurj₃ hdual hreg)

/-- **Abstract Iwasawa–Greenberg Main Conjecture Equality Equivalence**: under the three short
exact sequences of `iwasawa_greenberg_master_identity`, with `L ≠ 0`, the unbalanced Main
Conjecture `charIdeal R XUnb = Ideal.span {L ^ 2}` holds if and only if the balanced Main
Conjecture `charIdeal R XBalTors = charIdeal R Q ^ 2` holds. -/
theorem iwasawa_greenberg_main_conjecture_equiv :
    charIdeal R XUnb = Ideal.span {L ^ 2} ↔ charIdeal R XBalTors = charIdeal R Q ^ 2 := by
  have hmaster := iwasawa_greenberg_master_identity hHlocQ hXUnb hXStr
    hex₁ hinj₁ hsurj₁ hex₂ hinj₂ hsurj₂ hex₃ hinj₃ hsurj₃ hdual hreg
  have hfwd := iwasawa_greenberg_mul_le_iff_of_eq hL hmaster
  have hrev := iwasawa_greenberg_reverse_le_iff_of_eq hL hmaster
  constructor
  · intro h
    exact le_antisymm (hrev.mp h.le) (hfwd.mp h.ge)
  · intro h
    exact le_antisymm (hrev.mpr h.le) (hfwd.mpr h.ge)

end MainConjectureEquivalence

end NoetherianUFD

end IwasawaGreenberg

section Witnesses

open TauCeti.Iwasawa

/-- Non-vacuity witness over `ℚ`: on `Hglob = ℚ × ℚ` with a one-dimensional relaxed Selmer
subspace `S_relax = ℚ ∙ (1, 0)` and first-coordinate restriction `loc`, the strict intersection
vanishes while a paired dual space vanishes by Poitou–Tate rank-zero vanishing. -/
theorem exists_nontrivial_rank_zero_vanishing_rat :
    ∃ (S_relax : Submodule ℚ (ℚ × ℚ)) (loc : (ℚ × ℚ) →ₗ[ℚ] ℚ),
      Module.finrank ℚ S_relax = 1 ∧
        (∃ z ∈ S_relax, loc z ≠ 0) ∧
        S_relax ⊓ LinearMap.ker loc = ⊥ := by
  let S_relax : Submodule ℚ (ℚ × ℚ) := ℚ ∙ ((1 : ℚ), (0 : ℚ))
  let loc : (ℚ × ℚ) →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ
  have hz_ne : ((1 : ℚ), (0 : ℚ)) ≠ 0 := by simp
  have hrank : Module.finrank ℚ S_relax = 1 := finrank_span_singleton hz_ne
  have hnonvan : ∃ z ∈ S_relax, loc z ≠ 0 :=
    ⟨(1, 0), Submodule.mem_span_singleton_self _, by simp [loc]⟩
  exact ⟨S_relax, loc, hrank, hnonvan,
    selmer_strict_eq_bot_of_finrank_relax_eq_one hrank hnonvan⟩

private theorem isTorsion_int_quot (n : ℤ) (hn : n ≠ 0) :
    Module.IsTorsion ℤ (ℤ ⧸ Ideal.span {n}) :=
  Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self n)
    (mem_nonZeroDivisors_of_ne_zero hn)

/-- Concrete `[Nontrivial]` positive witness over `ℤ` for the Iwasawa–Greenberg master identity and
Main Conjecture equivalences: taking `Q = ℤ ⧸ (2)`, `C₁ = C₂ = ℤ ⧸ (3)`,
`HlocQ = Q × C₁` (characteristic ideal `(6)`), `XBalTors = ℤ ⧸ (4)` (characteristic ideal `(2)²`),
`XStr = C₂ × XBalTors`, and `XUnb = C₁ × XStr` (characteristic ideal `(36) = (6)²`), all three
short exact sequences, the self-duality hypothesis, the regulator condition `L = 6 ≠ 0`, and both
sides of `iwasawa_greenberg_main_conjecture_equiv` hold simultaneously. -/
theorem exists_nontrivial_iwasawa_greenberg_witness_int :
    let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
    let C := ℤ ⧸ Ideal.span {(3 : ℤ)}
    let HlocQ := Q × C
    let XBalTors := ℤ ⧸ Ideal.span {(4 : ℤ)}
    let XStr := C × XBalTors
    let XUnb := C × XStr
    Module.IsTorsion ℤ HlocQ ∧ Module.IsTorsion ℤ XUnb ∧ Module.IsTorsion ℤ XStr ∧
      charIdeal ℤ HlocQ = Ideal.span {(6 : ℤ)} ∧
      charIdeal ℤ XUnb * charIdeal ℤ Q ^ 2 = Ideal.span {(6 : ℤ)} ^ 2 * charIdeal ℤ XBalTors ∧
      charIdeal ℤ XUnb = Ideal.span {(6 : ℤ) ^ 2} ∧
      charIdeal ℤ XBalTors = charIdeal ℤ Q ^ 2 := by
  intro Q C HlocQ XBalTors XStr XUnb
  have hQ := isTorsion_int_quot 2 (by norm_num)
  have hC := isTorsion_int_quot 3 (by norm_num)
  have hBal := isTorsion_int_quot 4 (by norm_num)
  have hHlocQ : Module.IsTorsion ℤ HlocQ := hQ.prod hC
  have hXStr : Module.IsTorsion ℤ XStr := hC.prod hBal
  have hXUnb : Module.IsTorsion ℤ XUnb := hC.prod hXStr
  have hcharQ : charIdeal ℤ Q = Ideal.span {(2 : ℤ)} :=
    charIdeal_quotient_span_singleton (by norm_num)
  have hcharC : charIdeal ℤ C = Ideal.span {(3 : ℤ)} :=
    charIdeal_quotient_span_singleton (by norm_num)
  have hcharBal : charIdeal ℤ XBalTors = Ideal.span {(4 : ℤ)} :=
    charIdeal_quotient_span_singleton (by norm_num)
  have hreg : charIdeal ℤ HlocQ = Ideal.span {(6 : ℤ)} := by
    rw [charIdeal_prod hQ hC, hcharQ, hcharC, Ideal.span_singleton_mul_span_singleton]
    norm_num
  have hmaster := iwasawa_greenberg_master_identity (R := ℤ) hHlocQ hXUnb hXStr
    (ι₁ := LinearMap.inl ℤ Q C) (π₁ := LinearMap.snd ℤ Q C)
    .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
    (ι₂ := LinearMap.inl ℤ C XStr) (π₂ := LinearMap.snd ℤ C XStr)
    .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
    (ι₃ := LinearMap.inl ℤ C XBalTors) (π₃ := LinearMap.snd ℤ C XBalTors)
    .inl_snd LinearMap.inl_injective LinearMap.snd_surjective rfl hreg
  have hBalEq : charIdeal ℤ XBalTors = charIdeal ℤ Q ^ 2 := by
    rw [hcharBal, hcharQ, Ideal.span_singleton_pow]; norm_num
  have hUnbEq : charIdeal ℤ XUnb = Ideal.span {(6 : ℤ) ^ 2} :=
    (iwasawa_greenberg_main_conjecture_equiv (R := ℤ) hHlocQ hXUnb hXStr
      (ι₁ := LinearMap.inl ℤ Q C) (π₁ := LinearMap.snd ℤ Q C)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
      (ι₂ := LinearMap.inl ℤ C XStr) (π₂ := LinearMap.snd ℤ C XStr)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
      (ι₃ := LinearMap.inl ℤ C XBalTors) (π₃ := LinearMap.snd ℤ C XBalTors)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective rfl (by norm_num) hreg).mpr hBalEq
  exact ⟨hHlocQ, hXUnb, hXStr, hreg, hmaster, hUnbEq, hBalEq⟩

/-- Concrete `[Nontrivial]` negative (strict-divisibility) witness over `ℤ` for the
Iwasawa–Greenberg Main Conjecture equivalence: keeping `Q = ℤ ⧸ (2)`, `C = ℤ ⧸ (3)`, and
`HlocQ = Q × C` (so `L = 6`), but replacing `XBalTors` with `ℤ ⧸ (2)` (strictly larger ideal
`(2) > (4) = charIdeal ℤ Q ^ 2`), the forward divisibilities `(6²) ≤ charIdeal ℤ XUnb` and
`charIdeal ℤ Q ^ 2 ≤ charIdeal ℤ XBalTors` both hold, while both Main Conjecture equalities fail.
-/
theorem exists_nontrivial_iwasawa_greenberg_failure_int :
    let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
    let C := ℤ ⧸ Ideal.span {(3 : ℤ)}
    let HlocQ := Q × C
    let XBalTors := ℤ ⧸ Ideal.span {(2 : ℤ)}
    let XStr := C × XBalTors
    let XUnb := C × XStr
    charIdeal ℤ HlocQ = Ideal.span {(6 : ℤ)} ∧
      Ideal.span {(6 : ℤ) ^ 2} ≤ charIdeal ℤ XUnb ∧
      charIdeal ℤ Q ^ 2 ≤ charIdeal ℤ XBalTors ∧
      charIdeal ℤ XUnb ≠ Ideal.span {(6 : ℤ) ^ 2} ∧
      charIdeal ℤ XBalTors ≠ charIdeal ℤ Q ^ 2 := by
  intro Q C HlocQ XBalTors XStr XUnb
  have hQ := isTorsion_int_quot 2 (by norm_num)
  have hC := isTorsion_int_quot 3 (by norm_num)
  have hHlocQ : Module.IsTorsion ℤ HlocQ := hQ.prod hC
  have hXStr : Module.IsTorsion ℤ XStr := hC.prod hQ
  have hXUnb : Module.IsTorsion ℤ XUnb := hC.prod hXStr
  have hcharQ : charIdeal ℤ Q = Ideal.span {(2 : ℤ)} :=
    charIdeal_quotient_span_singleton (by norm_num)
  have hcharC : charIdeal ℤ C = Ideal.span {(3 : ℤ)} :=
    charIdeal_quotient_span_singleton (by norm_num)
  have hreg : charIdeal ℤ HlocQ = Ideal.span {(6 : ℤ)} := by
    rw [charIdeal_prod hQ hC, hcharQ, hcharC, Ideal.span_singleton_mul_span_singleton]
    norm_num
  have hBalLe : charIdeal ℤ Q ^ 2 ≤ charIdeal ℤ XBalTors := by
    rw [hcharQ, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact ⟨2, by norm_num⟩
  have hBalNe : charIdeal ℤ XBalTors ≠ charIdeal ℤ Q ^ 2 := by
    rw [hcharQ, Ideal.span_singleton_pow]
    intro hEq
    have h2 : (2 : ℤ) ∈ Ideal.span {(2 : ℤ) ^ 2} := hEq ▸ Ideal.mem_span_singleton_self 2
    rcases Ideal.mem_span_singleton.mp h2 with ⟨k, hk⟩
    omega
  have hUnbLe : Ideal.span {(6 : ℤ) ^ 2} ≤ charIdeal ℤ XUnb :=
    (iwasawa_greenberg_divisibility_equiv (R := ℤ) hHlocQ hXUnb hXStr
      (ι₁ := LinearMap.inl ℤ Q C) (π₁ := LinearMap.snd ℤ Q C)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
      (ι₂ := LinearMap.inl ℤ C XStr) (π₂ := LinearMap.snd ℤ C XStr)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
      (ι₃ := LinearMap.inl ℤ C XBalTors) (π₃ := LinearMap.snd ℤ C XBalTors)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective rfl (by norm_num) hreg).mpr hBalLe
  have hUnbNe : charIdeal ℤ XUnb ≠ Ideal.span {(6 : ℤ) ^ 2} := fun hUnbEq ↦
    hBalNe ((iwasawa_greenberg_main_conjecture_equiv (R := ℤ) hHlocQ hXUnb hXStr
      (ι₁ := LinearMap.inl ℤ Q C) (π₁ := LinearMap.snd ℤ Q C)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
      (ι₂ := LinearMap.inl ℤ C XStr) (π₂ := LinearMap.snd ℤ C XStr)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective
      (ι₃ := LinearMap.inl ℤ C XBalTors) (π₃ := LinearMap.snd ℤ C XBalTors)
      .inl_snd LinearMap.inl_injective LinearMap.snd_surjective rfl (by norm_num) hreg).mp hUnbEq)
  exact ⟨hreg, hUnbLe, hBalLe, hUnbNe, hBalNe⟩

end Witnesses

end NumberTheory
