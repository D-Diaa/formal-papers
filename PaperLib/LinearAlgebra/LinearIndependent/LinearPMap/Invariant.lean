/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.LinearAlgebra.LinearPMap.Restrict
public import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Lattice of Invariant Submodules and Algebraic Properties of Restrictions

For a partially defined linear endomorphism `A : E →ₗ.[R] E`, `TauCeti` defines invariance of a
submodule `U` (`A.IsInvariant U`, meaning `A (dom A ∩ U) ⊆ U`) and the restriction
`A.restrict hUV : U →ₛₗ.[σ] V`. Unlike the everywhere-defined case (`Module.End.invtSubmodule`),
invariant submodules of a partial linear map are closed under arbitrary infima (`⊥`, `⊤`, `⊓`,
`sInf`, `⨅`), negation, scalar multiplication, domain restriction, and scalar shifts, whereas
binary suprema `U ⊔ V` require a domain-splitting hypothesis
`A.domain ⊓ (U ⊔ V) ≤ (A.domain ⊓ U) ⊔ (A.domain ⊓ V)` (satisfied automatically by modularity
whenever `U ≤ A.domain` or `V ≤ A.domain`).

This module establishes these closure laws, exhibits a concrete counterexample on `Fin 3 → ℤ`
showing that `U ⊔ V` can fail to be invariant without domain splitting, identifies the iterated
domains of `A.restrict hU` as the preimages `(A.domainPow n).comap U.subtype`, and proves
compatibility of `LinearPMap.restrict` with negation, scalar multiplication, kernels, extension
order, and scalar shifts. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.LinearPMap.isInvariant_bot`, `PaperLib.LinearPMap.isInvariant_top`,
  `PaperLib.LinearPMap.isInvariant_ker`, `PaperLib.LinearPMap.isInvariant_domain_iff`:
  invariance of `⊥`, `⊤`, `A.ker`, and characterization of invariance of `A.domain`.
* `PaperLib.LinearPMap.IsInvariant.inf`, `PaperLib.LinearPMap.isInvariant_sInf`,
  `PaperLib.LinearPMap.isInvariant_iInf`: closure of `LinearPMap.IsInvariant` under binary and
  arbitrary infima.
* `PaperLib.LinearPMap.IsInvariant.sup_of_inf_le`,
  `PaperLib.LinearPMap.IsInvariant.sup_of_le_domain_left`,
  `PaperLib.LinearPMap.IsInvariant.sup_of_le_domain_right`: closure under binary suprema when the
  domain splits across `U ⊔ V`, and modularity corollaries when one summand lies in `A.domain`.
* `PaperLib.LinearPMap.isInvariant_neg_iff`, `PaperLib.LinearPMap.IsInvariant.smul`,
  `PaperLib.LinearPMap.IsInvariant.mono_op`, `PaperLib.LinearPMap.IsInvariant.domRestrict`,
  `PaperLib.LinearPMap.isInvariant_subScalar_iff`: invariance under operator operations and scalar
  shifts.
* `PaperLib.LinearPMap.exists_isInvariant_not_sup`: counterexample on `Fin 3 → ℤ` with
  `A.IsInvariant U`, `A.IsInvariant V`, and `¬ A.IsInvariant (U ⊔ V)`.
* `PaperLib.LinearPMap.restrict_domainPow`, `PaperLib.LinearPMap.mem_restrict_domainPow`: iterated
  domains of the restriction to an invariant submodule.
* `PaperLib.LinearPMap.neg_apply_mem_of_apply_mem`, `PaperLib.LinearPMap.restrict_neg`,
  `PaperLib.LinearPMap.restrict_neg_of_apply_mem`,
  `PaperLib.LinearPMap.smul_apply_mem_of_apply_mem`,
  `PaperLib.LinearPMap.restrict_smul`, `PaperLib.LinearPMap.restrict_smul_of_mem`,
  `PaperLib.LinearPMap.ker_restrict`, `PaperLib.LinearPMap.restrict_mono`,
  `PaperLib.LinearPMap.restrict_subScalar`, `PaperLib.LinearPMap.restrict_subScalar'`:
  submodule-pair closure and algebraic and order laws of `LinearPMap.restrict`.

## References

* [J. Weidmann, *Linear operators in Hilbert spaces*][weidmann_linear] (1980), Graduate Texts in
  Mathematics 68, ISBN 0-387-90427-1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space* (2012), Graduate Texts in
  Mathematics 265, Section 1.4.

## Tags

partial linear map, invariant submodule, restriction, unbounded operator
-/

public section

open LinearPMap (IsInvariant isInvariant_iff restrict restrict_domain mem_restrict_domain
  coe_restrict_apply domRestrict domRestrict_le domainPow domainPow_zero mem_domainPow_succ
  subScalar subScalar_domain subScalar_apply coe_mem_ker_iff mem_ker_iff
  neg_domain smul_domain)

namespace PaperLib.LinearPMap

section EndomorphismRing

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-! ### Lattice and operator closure of `LinearPMap.IsInvariant` -/

/-- The zero submodule `⊥` is invariant under every partial linear endomorphism. -/
theorem isInvariant_bot (A : E →ₗ.[R] E) : A.IsInvariant ⊥ := by
  rw [isInvariant_iff]
  intro x hx
  have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot R).mp hx)
  rw [hx0, A.map_zero]
  exact Submodule.zero_mem ⊥

scoped[PaperLib.LinearPMap.Invariant] attribute [simp] isInvariant_bot

/-- The whole module `⊤` is invariant under every partial linear endomorphism. -/
theorem isInvariant_top (A : E →ₗ.[R] E) : A.IsInvariant ⊤ :=
  isInvariant_iff.mpr fun _ _ ↦ Submodule.mem_top

scoped[PaperLib.LinearPMap.Invariant] attribute [simp] isInvariant_top

/-- The kernel `A.ker` is invariant under `A`. -/
theorem isInvariant_ker (A : E →ₗ.[R] E) : A.IsInvariant A.ker := by
  rw [isInvariant_iff]
  intro x hx
  rw [coe_mem_ker_iff.mp hx]
  exact A.ker.zero_mem

/-- The domain `A.domain` is invariant under `A` if and only if the range `range A` is contained in
`A.domain`. -/
theorem isInvariant_domain_iff {A : E →ₗ.[R] E} :
    A.IsInvariant A.domain ↔ range A ≤ A.domain := by
  rw [isInvariant_iff, IsConcreteLE.le_iff]
  constructor
  · intro h y hy
    rcases mem_range.mp hy with ⟨x, rfl⟩
    exact h x x.2
  · intro h x _
    exact h (mem_range.mpr ⟨x, rfl⟩)

/-- The intersection of two `A`-invariant submodules is `A`-invariant. -/
theorem IsInvariant.inf {A : E →ₗ.[R] E} {U V : Submodule R E}
    (hU : A.IsInvariant U) (hV : A.IsInvariant V) :
    A.IsInvariant (U ⊓ V) :=
  isInvariant_iff.mpr fun x hx ↦ ⟨hU.apply_mem x hx.1, hV.apply_mem x hx.2⟩

/-- The infimum of any set of `A`-invariant submodules is `A`-invariant. -/
theorem isInvariant_sInf {A : E →ₗ.[R] E} {S : Set (Submodule R E)}
    (hS : ∀ U ∈ S, A.IsInvariant U) :
    A.IsInvariant (sInf S) := by
  rw [isInvariant_iff]
  intro x hx
  rw [Submodule.mem_sInf] at hx ⊢
  exact fun U hUS ↦ (hS U hUS).apply_mem x (hx U hUS)

/-- Any indexed infimum of `A`-invariant submodules is `A`-invariant. -/
theorem isInvariant_iInf {ι : Sort*} {A : E →ₗ.[R] E} {U : ι → Submodule R E}
    (hU : ∀ i, A.IsInvariant (U i)) :
    A.IsInvariant (⨅ i, U i) := by
  rw [isInvariant_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ (hU i).apply_mem x (hx i)

/-- If `U` and `V` are `A`-invariant and `A.domain` splits across `U ⊔ V` in the sense that
`A.domain ⊓ (U ⊔ V) ≤ (A.domain ⊓ U) ⊔ (A.domain ⊓ V)`, then `U ⊔ V` is `A`-invariant. -/
theorem IsInvariant.sup_of_inf_le {A : E →ₗ.[R] E} {U V : Submodule R E}
    (hU : A.IsInvariant U) (hV : A.IsInvariant V)
    (hdom : A.domain ⊓ (U ⊔ V) ≤ (A.domain ⊓ U) ⊔ (A.domain ⊓ V)) :
    A.IsInvariant (U ⊔ V) := by
  rw [isInvariant_iff]
  intro x hx
  have hsplit : (x : E) ∈ (A.domain ⊓ U) ⊔ (A.domain ⊓ V) := hdom ⟨x.2, hx⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsplit
  have hx_eq : x = ⟨u, hu.1⟩ + ⟨v, hv.1⟩ := Subtype.ext huv.symm
  rw [hx_eq, A.map_add]
  exact Submodule.add_mem_sup (hU.apply_mem ⟨u, hu.1⟩ hu.2) (hV.apply_mem ⟨v, hv.1⟩ hv.2)

/-- If `U` and `V` are `A`-invariant and `U ≤ A.domain`, then `U ⊔ V` is `A`-invariant. -/
theorem IsInvariant.sup_of_le_domain_left {A : E →ₗ.[R] E} {U V : Submodule R E}
    (hU : A.IsInvariant U) (hV : A.IsInvariant V) (hU_dom : U ≤ A.domain) :
    A.IsInvariant (U ⊔ V) := by
  refine IsInvariant.sup_of_inf_le hU hV fun x ⟨hxdom, hxsup⟩ ↦ ?_
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxsup
  have hu_dom : u ∈ A.domain := hU_dom hu
  have hv_dom : v ∈ A.domain := by
    have hsub : u + v - u ∈ A.domain := A.domain.sub_mem hxdom hu_dom
    rwa [add_sub_cancel_left] at hsub
  exact Submodule.add_mem_sup ⟨hu_dom, hu⟩ ⟨hv_dom, hv⟩

/-- If `U` and `V` are `A`-invariant and `V ≤ A.domain`, then `U ⊔ V` is `A`-invariant. -/
theorem IsInvariant.sup_of_le_domain_right {A : E →ₗ.[R] E} {U V : Submodule R E}
    (hU : A.IsInvariant U) (hV : A.IsInvariant V) (hV_dom : V ≤ A.domain) :
    A.IsInvariant (U ⊔ V) :=
  sup_comm U V ▸ IsInvariant.sup_of_le_domain_left hV hU hV_dom

/-- A submodule is invariant under `-A` if and only if it is invariant under `A`. -/
theorem isInvariant_neg_iff {A : E →ₗ.[R] E} {U : Submodule R E} :
    (-A).IsInvariant U ↔ A.IsInvariant U := by
  simp only [isInvariant_iff]
  exact ⟨fun h x hx ↦ U.neg_mem_iff.mp (h x hx), fun h x hx ↦ U.neg_mem (h x hx)⟩

scoped[PaperLib.LinearPMap.Invariant] attribute [simp] isInvariant_neg_iff

/-- Invariance is contravariant with respect to operator extension: if `A ≤ B` and `U` is
`B`-invariant, then `U` is `A`-invariant. -/
theorem IsInvariant.mono_op {A B : E →ₗ.[R] E} {U : Submodule R E}
    (hAB : A ≤ B) (hB : B.IsInvariant U) :
    A.IsInvariant U := by
  rw [isInvariant_iff]
  intro x hx
  have hEq : A x = B ⟨x, hAB.1 x.2⟩ := hAB.2 rfl
  rw [hEq]
  exact hB.apply_mem ⟨x, hAB.1 x.2⟩ hx

/-- Restricting the domain of `A` to a submodule `S` preserves `A`-invariance of `U`. -/
theorem IsInvariant.domRestrict {A : E →ₗ.[R] E} {U S : Submodule R E}
    (hU : A.IsInvariant U) :
    (A.domRestrict S).IsInvariant U :=
  IsInvariant.mono_op domRestrict_le hU

/-! ### Iterated domains of restrictions -/

/-- The `n`-th iterated domain of `A.restrict hU` is the preimage of `A.domainPow n` under the
inclusion `U.subtype`. -/
theorem restrict_domainPow {A : E →ₗ.[R] E} {U : Submodule R E}
    (hU : ∀ x : A.domain, (x : E) ∈ U → A x ∈ U) (n : ℕ) :
    (A.restrict hU).domainPow n = (A.domainPow n).comap U.subtype := by
  induction n with
  | zero => simp only [domainPow_zero, Submodule.comap_top]
  | succ n ih =>
    ext x
    simp only [mem_domainPow_succ, ih, Submodule.mem_comap, Submodule.subtype_apply,
      mem_restrict_domain, coe_restrict_apply]

scoped[PaperLib.LinearPMap.Invariant] attribute [simp, grind =] restrict_domainPow

/-- A vector `x : U` lies in `(A.restrict hU).domainPow n` if and only if `(x : E)` lies in
`A.domainPow n`. -/
theorem mem_restrict_domainPow {A : E →ₗ.[R] E} {U : Submodule R E}
    (hU : ∀ x : A.domain, (x : E) ∈ U → A x ∈ U) {n : ℕ} {x : U} :
    x ∈ (A.restrict hU).domainPow n ↔ (x : E) ∈ A.domainPow n := by
  rw [restrict_domainPow hU, Submodule.mem_comap, Submodule.subtype_apply]

scoped[PaperLib.LinearPMap.Invariant] attribute [grind =] mem_restrict_domainPow

end EndomorphismRing

section EndomorphismCommRing

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Scalar multiples of `A` preserve `A`-invariant submodules. -/
theorem IsInvariant.smul {A : E →ₗ.[R] E} {U : Submodule R E}
    (hU : A.IsInvariant U) (c : R) :
    (c • A).IsInvariant U := by
  rw [isInvariant_iff]
  intro x hx
  rw [_root_.LinearPMap.smul_apply]
  exact U.smul_mem c (hU.apply_mem x hx)

/-- Shifting `A` by a scalar multiple of the identity does not change invariance of a submodule. -/
theorem isInvariant_subScalar_iff {A : E →ₗ.[R] E} {U : Submodule R E} {ω : R} :
    (A.subScalar ω).IsInvariant U ↔ A.IsInvariant U := by
  rw [isInvariant_iff, isInvariant_iff]
  constructor
  · intro h x hx
    have hx' : (x : E) ∈ (A.subScalar ω).domain := (subScalar_domain A ω).symm ▸ x.2
    have hmem : A.subScalar ω ⟨x, hx'⟩ ∈ U := h ⟨x, hx'⟩ hx
    rw [subScalar_apply] at hmem
    exact (U.sub_mem_iff_left (U.smul_mem ω hx)).mp hmem
  · intro h x hx
    rw [subScalar_apply]
    exact U.sub_mem (h ⟨x, (subScalar_domain A ω) ▸ x.2⟩ hx) (U.smul_mem ω hx)

scoped[PaperLib.LinearPMap.Invariant] attribute [simp] isInvariant_subScalar_iff

/-- Restricting a scalar shift `A.subScalar ω` to an `A`-invariant submodule `U` using any
invariance proof `hU'` agrees with shifting `A.restrict hU.apply_mem` by `ω`. -/
theorem restrict_subScalar' {A : E →ₗ.[R] E} {U : Submodule R E} {ω : R}
    (hU : A.IsInvariant U)
    {hU' : ∀ x : (A.subScalar ω).domain, (x : E) ∈ U → A.subScalar ω x ∈ U} :
    (A.subScalar ω).restrict hU' = (A.restrict hU.apply_mem).subScalar ω := by
  refine _root_.LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ Subtype.ext ?_
  · simp only [restrict_domain, subScalar_domain]
  · simp only [coe_restrict_apply, subScalar_apply, Submodule.coe_sub, SetLike.val_smul]

/-- Restricting a scalar shift `A.subScalar ω` to an `A`-invariant submodule `U` agrees with
shifting the restriction `A.restrict hU.apply_mem` by `ω`. -/
theorem restrict_subScalar {A : E →ₗ.[R] E} {U : Submodule R E} {ω : R}
    (hU : A.IsInvariant U) :
    (A.subScalar ω).restrict (isInvariant_subScalar_iff.mpr hU).apply_mem =
      (A.restrict hU.apply_mem).subScalar ω :=
  restrict_subScalar' hU

end EndomorphismCommRing

/-! ### Algebraic and order laws of `LinearPMap.restrict` -/

section SemilinearRestrict

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]

/-- If `A` maps `A.domain ⊓ U` into `V`, then `-A` maps `(-A).domain ⊓ U` into `V`. -/
theorem neg_apply_mem_of_apply_mem {A : E →ₛₗ.[σ] F} {U : Submodule R E} {V : Submodule S F}
    (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V) (x : (-A).domain) (hx : (x : E) ∈ U) :
    (-A) x ∈ V :=
  V.neg_mem (hUV x hx)

/-- Restricting `-A` equals the negation of the restriction of `A`. -/
theorem restrict_neg (A : E →ₛₗ.[σ] F) {U : Submodule R E} {V : Submodule S F}
    (h : ∀ x : (-A).domain, (x : E) ∈ U → (-A) x ∈ V) :
    (-A).restrict h = -A.restrict fun x hx ↦ V.neg_mem_iff.mp (h x hx) := by
  refine _root_.LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ Subtype.ext ?_
  · simp only [neg_domain, restrict_domain]
  · simp only [coe_restrict_apply, _root_.LinearPMap.neg_apply, Submodule.coe_neg]

scoped[PaperLib.LinearPMap.Invariant] attribute [simp] restrict_neg

/-- If `A` maps `A.domain ⊓ U` into `V`, restricting `-A` via `neg_apply_mem_of_apply_mem`
equals `-A.restrict hUV`. -/
theorem restrict_neg_of_apply_mem {A : E →ₛₗ.[σ] F} {U : Submodule R E} {V : Submodule S F}
    (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V) :
    (-A).restrict (neg_apply_mem_of_apply_mem hUV) = -A.restrict hUV :=
  restrict_neg A (neg_apply_mem_of_apply_mem hUV)

/-- The kernel of `A.restrict hUV` is the preimage of `A.ker` under `U.subtype`. -/
theorem ker_restrict {A : E →ₛₗ.[σ] F} {U : Submodule R E} {V : Submodule S F}
    (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V) :
    (A.restrict hUV).ker = A.ker.comap U.subtype := by
  ext x
  simp only [mem_ker_iff, Submodule.mem_comap, Submodule.subtype_apply, Subtype.ext_iff,
    ZeroMemClass.coe_zero]
  constructor
  · rintro ⟨y, hxy, hy0⟩
    exact ⟨⟨(y : E), (mem_restrict_domain hUV).mp y.2⟩, hxy,
      (coe_restrict_apply hUV y).symm.trans hy0⟩
  · rintro ⟨z, hxz, hz0⟩
    have hxdom : x ∈ (A.restrict hUV).domain := (mem_restrict_domain hUV).mpr (hxz ▸ z.2)
    refine ⟨⟨x, hxdom⟩, rfl, ?_⟩
    rw [coe_restrict_apply]
    exact (congrArg A (Subtype.ext hxz)).trans hz0

scoped[PaperLib.LinearPMap.Invariant] attribute [simp] ker_restrict

/-- Restricting partial linear maps preserves the extension order `≤`. -/
theorem restrict_mono {A B : E →ₛₗ.[σ] F} {U : Submodule R E} {V : Submodule S F}
    (hAB : A ≤ B)
    (hA : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V)
    (hB : ∀ x : B.domain, (x : E) ∈ U → B x ∈ V) :
    A.restrict hA ≤ B.restrict hB := by
  refine ⟨fun x hx ↦ (mem_restrict_domain hB).mpr (hAB.1 ((mem_restrict_domain hA).mp hx)),
    fun x y hxy ↦ Subtype.ext ?_⟩
  rw [coe_restrict_apply, coe_restrict_apply]
  exact hAB.2 (congrArg Subtype.val hxy)

end SemilinearRestrict

section SemilinearRestrictSMul

variable {R S E F : Type*} [Ring R] [CommRing S] {σ : R →+* S}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]

/-- If `A` maps `A.domain ⊓ U` into `V`, then `c • A` maps `(c • A).domain ⊓ U` into `V`. -/
theorem smul_apply_mem_of_apply_mem (c : S) {A : E →ₛₗ.[σ] F} {U : Submodule R E}
    {V : Submodule S F} (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V)
    (x : (c • A).domain) (hx : (x : E) ∈ U) :
    (c • A) x ∈ V := by
  rw [_root_.LinearPMap.smul_apply]
  exact V.smul_mem c (hUV x hx)

/-- If `A` maps `A.domain ⊓ U` into `V`, restricting `c • A` using any closure proof `h`
equals `c • A.restrict hUV`. -/
theorem restrict_smul_of_mem (c : S) {A : E →ₛₗ.[σ] F} {U : Submodule R E} {V : Submodule S F}
    (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V)
    {h : ∀ x : (c • A).domain, (x : E) ∈ U → (c • A) x ∈ V} :
    (c • A).restrict h = c • A.restrict hUV := by
  refine _root_.LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ Subtype.ext ?_
  · simp only [smul_domain, restrict_domain]
  · simp only [coe_restrict_apply, _root_.LinearPMap.smul_apply, SetLike.val_smul]

/-- Restricting `c • A` via `smul_apply_mem_of_apply_mem` equals `c` times `A.restrict hUV`. -/
theorem restrict_smul (c : S) {A : E →ₛₗ.[σ] F} {U : Submodule R E} {V : Submodule S F}
    (hUV : ∀ x : A.domain, (x : E) ∈ U → A x ∈ V) :
    (c • A).restrict (smul_apply_mem_of_apply_mem c hUV) = c • A.restrict hUV :=
  restrict_smul_of_mem c hUV

end SemilinearRestrictSMul

/-! ### Counterexample to binary suprema without domain splitting -/

/-- On the nontrivial module `Fin 3 → ℤ`, there exist a partial linear endomorphism `A` and two
`A`-invariant submodules `U` and `V` whose supremum `U ⊔ V` is not `A`-invariant. -/
theorem exists_isInvariant_not_sup :
    ∃ (A : (Fin 3 → ℤ) →ₗ.[ℤ] (Fin 3 → ℤ)) (U V : Submodule ℤ (Fin 3 → ℤ)),
      A.IsInvariant U ∧ A.IsInvariant V ∧ ¬ A.IsInvariant (U ⊔ V) := by
  -- Step 1: Define `U = ℤ e₀`, `V = ℤ e₁`, and `A` on `ℤ(e₀ + e₁)` sending `e₀ + e₁ ↦ (1, 1, 1)`.
  let p₀ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 0
  let p₁ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 1
  let p₂ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj 2
  let U : Submodule ℤ (Fin 3 → ℤ) := LinearMap.ker p₁ ⊓ LinearMap.ker p₂
  let V : Submodule ℤ (Fin 3 → ℤ) := LinearMap.ker p₀ ⊓ LinearMap.ker p₂
  let D : Submodule ℤ (Fin 3 → ℤ) := LinearMap.ker (p₀ - p₁) ⊓ LinearMap.ker p₂
  let f : Module.End ℤ (Fin 3 → ℤ) := LinearMap.pi fun _ ↦ p₀
  let A : (Fin 3 → ℤ) →ₗ.[ℤ] (Fin 3 → ℤ) := f.toPMap D
  refine ⟨A, U, V, ?_, ?_, ?_⟩
  -- Step 2: Verify `U` and `V` are `A`-invariant (each intersects `D` trivially).
  · rw [isInvariant_iff]
    rintro ⟨x, hxD⟩ hxU
    have hx0 : x 0 = 0 := (sub_eq_zero.mp hxD.1).trans hxU.1
    exact ⟨hx0, hx0⟩
  · rw [isInvariant_iff]
    rintro ⟨x, _⟩ hxV
    exact ⟨hxV.1, hxV.1⟩
  -- Step 3: Show `e₀ + e₁ ∈ D ∩ (U ⊔ V)` is mapped outside `U ⊔ V ≤ ker p₂`.
  · intro hsup
    let u : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
    let v : Fin 3 → ℤ := fun i ↦ if i = 1 then 1 else 0
    have hu : u ∈ U := ⟨rfl, rfl⟩
    have hv : v ∈ V := ⟨rfl, rfl⟩
    have huv_sup : u + v ∈ U ⊔ V := Submodule.add_mem_sup hu hv
    have huv_dom : u + v ∈ D := ⟨rfl, rfl⟩
    have hA_mem : A ⟨u + v, huv_dom⟩ ∈ U ⊔ V :=
      hsup.apply_mem ⟨u + v, huv_dom⟩ huv_sup
    have hle_ker2 : U ⊔ V ≤ LinearMap.ker p₂ := sup_le inf_le_right inf_le_right
    have hzero : (A ⟨u + v, huv_dom⟩ : Fin 3 → ℤ) 2 = 0 := hle_ker2 hA_mem
    have hone : (A ⟨u + v, huv_dom⟩ : Fin 3 → ℤ) 2 = 1 := rfl
    exact one_ne_zero (hone.symm.trans hzero)

end PaperLib.LinearPMap

end
