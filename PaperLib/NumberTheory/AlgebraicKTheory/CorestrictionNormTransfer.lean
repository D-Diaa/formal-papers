module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Finite-Index Corestriction, Coset Transversals, and Galois Norm Transfer
This module develops the self-contained algebraic theory of degree-one group cohomology $H^1(G, M)$,
finite left-coset transversals, and the finite-index corestriction (transfer) homomorphism
$\mathrm{cor}_{H \le G} \colon H^1(H, M) \to H^1(G, M)$, following C. Soulé, *K-théorie des anneaux
d'entiers de corps de nombres et cohomologie étale*, Invent. Math. **55** (1979), no. 3, 251–295,
§III.1, and W. G. Dwyer and E. M. Friedlander, *Algebraic and étale K-theory*, Trans. Amer. Math.
Soc. **292** (1985), no. 1, 247–280, §4, unconditionally under standard Lean axioms:
1. **Linear Group Actions and `CohomologyH1`**: `LinearGroupAction`, `fixedSubmodule`,
   `trivialAction`, `restrict`, `IsOneCocycle`, `oneCocycleSubmodule`, `coboundaryToCocycle`,
   `oneCoboundarySubmodule`, `CohomologyH1`, and functorial subgroup restriction `resH1`.
2. **Finite Left-Coset Transversals and Corestriction**: `FiniteCosetTransversal`, automatic coset
   bijection `cosetEquiv : ι ≃ G ⧸ H` and `card_eq_index : Fintype.card ι = H.index`,
   `corCochain`, `isOneCocycle_corCochain`, `corCochain_coboundary`, and `corH1`.
3. **Transversal Independence and Tower Transitivity**: `corCochain_sub_eq_coboundary_of_mul_unit`,
   universal independence `corH1_indep_transversal`, `compTransversal`, and `corH1_comp_tower`.
4. **Restriction–Corestriction and Prime-to-$p$ Splitting**: `corH1_resH1_apply`,
   `corH1_resH1_eq_index_smul`, `resH1_injective_of_isUnit_card`, `corH1_surjective_of_isUnit_card`,
   `splittingEquivH1`, and prime-to-$p$ `ZMod (p ^ m)` specializations.
5. **Normal Subgroup Galois Norm and Étale Descent**: `conjCochain`, `conjH1`, `galoisActionH1`,
   `resH1_corH1_eq_sum_galoisAction`, and `galoisFixedIsoH1`.
6. **Concrete Arithmetic Ground Witnesses and Sharpness**: explicit producers and non-coboundary
   $1$-cocycles over `ZMod 9`, `ZMod 25`, and `ZMod 3`, with `sharpness_prime_dvd_index_mod_three`
   and `sharpness_corCochain_transversal_dependent`.
Corresponds 1-to-1
(`\label{sec:corestriction-norm-transfer}`).
-/

@[expose] public section

open scoped BigOperators

namespace NumberTheory.AlgebraicKTheory.CorestrictionNormTransfer

private lemma sub_eq_sub_of_add_eq_add {α : Type*} [AddCommGroup α] {a b c d : α}
    (h : a + b = c + d) : b - c = d - a := by
  apply sub_eq_sub_iff_add_eq_add.mpr
  calc
    b + a = a + b := add_comm b a
    _ = c + d := h
    _ = d + c := add_comm c d
private lemma unit_inv_mul_val {R : Type*} [CommRing R] {r : R} (hu : IsUnit r) :
    (↑hu.unit⁻¹ : R) * r = 1 :=
  (congr_arg ((↑hu.unit⁻¹ : R) * ·) hu.unit_spec.symm).trans (Units.inv_mul hu.unit)
private lemma val_mul_unit_inv {R : Type*} [CommRing R] {r : R} (hu : IsUnit r) :
    r * (↑hu.unit⁻¹ : R) = 1 :=
  (congr_arg (· * (↑hu.unit⁻¹ : R)) hu.unit_spec.symm).trans (Units.mul_inv hu.unit)

/-! ### Section 1: Linear Group Actions, Crossed Homomorphisms, and `CohomologyH1` -/

section CohomologyFoundations

/-- An $R$-linear left action of a group $G$ on an $R$-module $M$. -/
structure LinearGroupAction (R G M : Type*) [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] where
  /-- The $R$-linear endomorphism attached to each group element $g \in G$. -/
  act : G → M →ₗ[R] M
  /-- The identity element of $G$ acts as the identity map on $M$. -/
  act_one' : ∀ m : M, act 1 m = m
  /-- Group multiplication acts by composition of $R$-linear endomorphisms. -/
  act_mul' : ∀ (g₁ g₂ : G) (m : M), act (g₁ * g₂) m = act g₁ (act g₂ m)
variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

@[scoped ext] theorem LinearGroupAction.ext {ρ₁ ρ₂ : LinearGroupAction R G M}
    (h : ∀ (g : G) (m : M), ρ₁.act g m = ρ₂.act g m) : ρ₁ = ρ₂ := by
  cases ρ₁
  cases ρ₂
  simp only [LinearGroupAction.mk.injEq]
  funext g
  exact LinearMap.ext (h g)
@[scoped simp] theorem LinearGroupAction.act_one (ρ : LinearGroupAction R G M) (m : M) :
    ρ.act 1 m = m := ρ.act_one' m
@[scoped simp] theorem LinearGroupAction.act_mul (ρ : LinearGroupAction R G M) (g₁ g₂ : G) (m : M) :
    ρ.act (g₁ * g₂) m = ρ.act g₁ (ρ.act g₂ m) := ρ.act_mul' g₁ g₂ m
@[scoped simp] theorem LinearGroupAction.act_inv_act (ρ : LinearGroupAction R G M) (g : G) (m : M) :
    ρ.act g⁻¹ (ρ.act g m) = m := by rw [← ρ.act_mul, inv_mul_cancel, ρ.act_one]
@[scoped simp] theorem LinearGroupAction.act_act_inv (ρ : LinearGroupAction R G M) (g : G) (m : M) :
    ρ.act g (ρ.act g⁻¹ m) = m := by rw [← ρ.act_mul, mul_inv_cancel, ρ.act_one]
/-- The $G$-invariant submodule $M^G = \{m \in M \mid \forall g \in G, g \cdot m = m\}$. -/
def LinearGroupAction.fixedSubmodule (ρ : LinearGroupAction R G M) : Submodule R M :=
  ⟨⟨⟨{m : M | ∀ g : G, ρ.act g m = m}, fun {_ _} ha hb g ↦ by rw [map_add, ha g, hb g]⟩,
    fun g ↦ map_zero (ρ.act g)⟩, fun r {_} ha g ↦ by rw [map_smul, ha g]⟩
@[scoped simp]
theorem LinearGroupAction.mem_fixedSubmodule_iff (ρ : LinearGroupAction R G M) (m : M) :
    m ∈ ρ.fixedSubmodule ↔ ∀ g : G, ρ.act g m = m := Iff.rfl
variable (R G M) in
/-- The trivial $R$-linear action of $G$ on $M$, sending every $g \in G$ to `LinearMap.id`. -/
def trivialAction : LinearGroupAction R G M where
  act _ := LinearMap.id
  act_one' _ := rfl
  act_mul' _ _ _ := rfl
@[scoped simp] theorem trivialAction_act (g : G) (m : M) : (trivialAction R G M).act g m = m := rfl
/-- Restriction of an $R$-linear action of $G$ on $M$ to a subgroup $H \le G$. -/
def LinearGroupAction.restrict (ρ : LinearGroupAction R G M) (H : Subgroup G) :
    LinearGroupAction R H M where
  act h := ρ.act (h : G)
  act_one' m := ρ.act_one m
  act_mul' h₁ h₂ m := ρ.act_mul (h₁ : G) (h₂ : G) m
@[scoped simp] theorem LinearGroupAction.restrict_act (ρ : LinearGroupAction R G M)
    (H : Subgroup G) (h : H) (m : M) : (ρ.restrict H).act h m = ρ.act (h : G) m := rfl
open scoped LinearGroupAction
/-- An inhomogeneous $1$-cocycle (crossed homomorphism) $c \colon G \to M$ for `ρ`. -/
def IsOneCocycle (ρ : LinearGroupAction R G M) (c : G → M) : Prop :=
  ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ + ρ.act g₁ (c g₂)
theorem isOneCocycle_zero (ρ : LinearGroupAction R G M) : IsOneCocycle ρ 0 := by
  intro g₁ _
  simp
/-- Every $1$-cocycle vanishes at $1 \in G$. -/
theorem IsOneCocycle.one_eq_zero {ρ : LinearGroupAction R G M} {c : G → M}
    (hc : IsOneCocycle ρ c) : c 1 = 0 := by
  have h1 : c (1 * 1) = c 1 + ρ.act 1 (c 1) := hc 1 1
  rw [mul_one, ρ.act_one] at h1
  exact left_eq_add.mp h1
/-- Value of a $1$-cocycle at an inverse element $g^{-1} \in G$. -/
theorem IsOneCocycle.map_inv {ρ : LinearGroupAction R G M} {c : G → M}
    (hc : IsOneCocycle ρ c) (g : G) : c g⁻¹ = -ρ.act g⁻¹ (c g) := by
  have hinv : c (g⁻¹ * g) = c g⁻¹ + ρ.act g⁻¹ (c g) := hc g⁻¹ g
  rw [inv_mul_cancel, hc.one_eq_zero] at hinv
  exact eq_neg_of_add_eq_zero_left hinv.symm
theorem IsOneCocycle.add {ρ : LinearGroupAction R G M} {c₁ c₂ : G → M}
    (hc₁ : IsOneCocycle ρ c₁) (hc₂ : IsOneCocycle ρ c₂) : IsOneCocycle ρ (c₁ + c₂) := by
  intro g₁ g₂
  simp only [Pi.add_apply, hc₁ g₁ g₂, hc₂ g₁ g₂, map_add]
  abel
theorem IsOneCocycle.smul {ρ : LinearGroupAction R G M} {c : G → M}
    (r : R) (hc : IsOneCocycle ρ c) : IsOneCocycle ρ (r • c) := by
  intro g₁ g₂
  simp only [Pi.smul_apply, hc g₁ g₂, map_smul, smul_add]
/-- The $R$-submodule $Z^1(G, M) \subseteq (G \to M)$ of inhomogeneous $1$-cocycles. -/
def oneCocycleSubmodule (ρ : LinearGroupAction R G M) : Submodule R (G → M) :=
  ⟨⟨⟨{c : G → M | IsOneCocycle ρ c}, fun {_ _} hc₁ hc₂ ↦ hc₁.add hc₂⟩,
    isOneCocycle_zero ρ⟩, fun r {_} hc ↦ hc.smul r⟩
@[scoped simp] theorem mem_oneCocycleSubmodule_iff (ρ : LinearGroupAction R G M) (c : G → M) :
    c ∈ oneCocycleSubmodule ρ ↔ IsOneCocycle ρ c := Iff.rfl
@[scoped simp]
theorem oneCocycle_apply_one (ρ : LinearGroupAction R G M) (c : oneCocycleSubmodule ρ) :
    (c : G → M) 1 = 0 := c.prop.one_eq_zero
/-- The $R$-linear cochain coboundary map $m \mapsto (g \mapsto g \cdot m - m)$. -/
def coboundaryLinearMap (ρ : LinearGroupAction R G M) : M →ₗ[R] (G → M) where
  toFun m g := ρ.act g m - m
  map_add' m₁ m₂ := by
    ext g
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r m := by
    ext g
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub]
@[scoped simp] theorem coboundaryLinearMap_apply (ρ : LinearGroupAction R G M) (m : M) (g : G) :
    coboundaryLinearMap ρ m g = ρ.act g m - m := rfl
theorem isOneCocycle_coboundaryLinearMap (ρ : LinearGroupAction R G M) (m : M) :
    IsOneCocycle ρ (coboundaryLinearMap ρ m) := by
  intro g₁ g₂
  simp only [coboundaryLinearMap_apply, map_sub, ρ.act_mul]
  abel
/-- The $R$-linear coboundary map $d^0_\rho \colon M \to Z^1(G, M)$. -/
def coboundaryToCocycle (ρ : LinearGroupAction R G M) : M →ₗ[R] oneCocycleSubmodule ρ :=
  LinearMap.codRestrict (oneCocycleSubmodule ρ) (coboundaryLinearMap ρ)
    (isOneCocycle_coboundaryLinearMap ρ)
@[scoped simp] theorem coe_coboundaryToCocycle_apply (ρ : LinearGroupAction R G M) (m : M) (g : G) :
    (coboundaryToCocycle ρ m : G → M) g = ρ.act g m - m := rfl
/-- The kernel of $d^0_\rho \colon M \to Z^1(G, M)$ is the invariant submodule $M^G$. -/
theorem ker_coboundaryToCocycle (ρ : LinearGroupAction R G M) :
    LinearMap.ker (coboundaryToCocycle ρ) = ρ.fixedSubmodule := by
  ext m
  simp only [LinearMap.mem_ker, Subtype.ext_iff, funext_iff, coe_coboundaryToCocycle_apply,
    Submodule.coe_zero, Pi.zero_apply, sub_eq_zero, LinearGroupAction.mem_fixedSubmodule_iff]
/-- The $R$-submodule $B^1(G, M) \subseteq Z^1(G, M)$ of principal $1$-coboundaries. -/
def oneCoboundarySubmodule (ρ : LinearGroupAction R G M) :
    Submodule R (oneCocycleSubmodule ρ) := LinearMap.range (coboundaryToCocycle ρ)
theorem mem_oneCoboundarySubmodule_iff (ρ : LinearGroupAction R G M) (c : oneCocycleSubmodule ρ) :
    c ∈ oneCoboundarySubmodule ρ ↔ ∃ m : M, ∀ g : G, (c : G → M) g = ρ.act g m - m := by
  simp only [oneCoboundarySubmodule, LinearMap.mem_range, Subtype.ext_iff, funext_iff,
    coe_coboundaryToCocycle_apply]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun g ↦ (hm g).symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, fun g ↦ (hm g).symm⟩⟩
/-- Degree-one group cohomology $H^1(G, M) := Z^1(G, M) / B^1(G, M)$ as an $R$-module. -/
abbrev CohomologyH1 (ρ : LinearGroupAction R G M) : Type _ :=
  (oneCocycleSubmodule ρ) ⧸ (oneCoboundarySubmodule ρ)
/-- The canonical $R$-linear cohomology class projection $Z^1(G, M) \to H^1(G, M)$. -/
def mkH1 (ρ : LinearGroupAction R G M) : oneCocycleSubmodule ρ →ₗ[R] CohomologyH1 ρ :=
  Submodule.mkQ (oneCoboundarySubmodule ρ)
@[scoped simp] theorem mkH1_coboundaryToCocycle (ρ : LinearGroupAction R G M) (m : M) :
    mkH1 ρ (coboundaryToCocycle ρ m) = 0 := by
  rw [mkH1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range_self (coboundaryToCocycle ρ) m
theorem mkH1_eq_zero_iff (ρ : LinearGroupAction R G M) (c : oneCocycleSubmodule ρ) :
    mkH1 ρ c = 0 ↔ ∃ m : M, ∀ g : G, (c : G → M) g = ρ.act g m - m := by
  rw [mkH1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_oneCoboundarySubmodule_iff]
theorem mkH1_eq_mkH1_iff (ρ : LinearGroupAction R G M) (c₁ c₂ : oneCocycleSubmodule ρ) :
    mkH1 ρ c₁ = mkH1 ρ c₂ ↔
      ∃ m : M, ∀ g : G, (c₁ : G → M) g - (c₂ : G → M) g = ρ.act g m - m := by
  rw [← sub_eq_zero, ← map_sub, mkH1_eq_zero_iff]
  rfl
theorem mkH1_surjective (ρ : LinearGroupAction R G M) : Function.Surjective (mkH1 ρ) :=
  Submodule.mkQ_surjective (oneCoboundarySubmodule ρ)
/-- Restriction of $1$-cocycles from $G$ to a subgroup $H \le G$. -/
def resCocycleLinearMap (ρ : LinearGroupAction R G M) (H : Subgroup G) :
    oneCocycleSubmodule ρ →ₗ[R] oneCocycleSubmodule (ρ.restrict H) where
  toFun c := ⟨fun h : H ↦ (c : G → M) (h : G), fun h₁ h₂ ↦ c.prop (h₁ : G) (h₂ : G)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[scoped simp] theorem coe_resCocycleLinearMap_apply (ρ : LinearGroupAction R G M) (H : Subgroup G)
    (c : oneCocycleSubmodule ρ) (h : H) :
    (resCocycleLinearMap ρ H c : H → M) h = (c : G → M) (h : G) := rfl
theorem oneCoboundary_le_comap_resCocycle (ρ : LinearGroupAction R G M) (H : Subgroup G) :
    oneCoboundarySubmodule ρ ≤
      Submodule.comap (resCocycleLinearMap ρ H) (oneCoboundarySubmodule (ρ.restrict H)) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m, rfl⟩
/-- The $R$-linear cohomological restriction map
$\mathrm{res}_{H \le G} \colon H^1(G, M) \to H^1(H, M)$. -/
def resH1 (ρ : LinearGroupAction R G M) (H : Subgroup G) :
    CohomologyH1 ρ →ₗ[R] CohomologyH1 (ρ.restrict H) :=
  Submodule.mapQ (oneCoboundarySubmodule ρ) (oneCoboundarySubmodule (ρ.restrict H))
    (resCocycleLinearMap ρ H) (oneCoboundary_le_comap_resCocycle ρ H)
@[scoped simp] theorem resH1_mkH1 (ρ : LinearGroupAction R G M) (H : Subgroup G)
    (c : oneCocycleSubmodule ρ) :
    resH1 ρ H (mkH1 ρ c) = mkH1 (ρ.restrict H) (resCocycleLinearMap ρ H c) := rfl
/-- Image in $G$ of a subgroup $K \le H$ along `H.subtype : H →* G`. -/
def compSubgroup (H : Subgroup G) (K : Subgroup H) : Subgroup G := K.map H.subtype
/-- Canonical group equivalence between $K \le H$ and `compSubgroup H K ≤ G`. -/
def compSubgroupEquiv (H : Subgroup G) (K : Subgroup H) : K ≃* compSubgroup H K where
  toFun k := ⟨(k.val : G), ⟨k.val, k.prop, rfl⟩⟩
  invFun x := ⟨⟨x.val, by
    rcases x.prop with ⟨h, _, hh⟩
    exact hh ▸ h.prop⟩, by
    rcases x.prop with ⟨h, hk, hh⟩
    have heq : (⟨x.val, hh ▸ h.prop⟩ : H) = h := Subtype.ext hh.symm
    exact heq ▸ hk⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
/-- Forward cocycle transport from `(ρ.restrict H).restrict K` to
`ρ.restrict (compSubgroup H K)`. -/
def restrictCompCocycleTo (ρ : LinearGroupAction R G M) (H : Subgroup G) (K : Subgroup H) :
    oneCocycleSubmodule ((ρ.restrict H).restrict K) →ₗ[R]
      oneCocycleSubmodule (ρ.restrict (compSubgroup H K)) where
  toFun c :=
    { val := fun x ↦ (c : K → M) ((compSubgroupEquiv H K).symm x)
      property := fun x₁ x₂ ↦ by
        change (c : K → M) ((compSubgroupEquiv H K).symm (x₁ * x₂)) = _
        rw [map_mul, c.prop]
        rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Inverse cocycle transport from `ρ.restrict (compSubgroup H K)` to
`(ρ.restrict H).restrict K`. -/
def restrictCompCocycleInv (ρ : LinearGroupAction R G M) (H : Subgroup G) (K : Subgroup H) :
    oneCocycleSubmodule (ρ.restrict (compSubgroup H K)) →ₗ[R]
      oneCocycleSubmodule ((ρ.restrict H).restrict K) where
  toFun c :=
    { val := fun k ↦ (c : compSubgroup H K → M) (compSubgroupEquiv H K k)
      property := fun k₁ k₂ ↦ by
        change (c : compSubgroup H K → M) (compSubgroupEquiv H K (k₁ * k₂)) = _
        rw [map_mul, c.prop]
        rfl }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Forward $H^1$ transport from `(ρ.restrict H).restrict K` to `ρ.restrict (compSubgroup H K)`. -/
def restrictCompMapTo (ρ : LinearGroupAction R G M) (H : Subgroup G) (K : Subgroup H) :
    CohomologyH1 ((ρ.restrict H).restrict K) →ₗ[R]
      CohomologyH1 (ρ.restrict (compSubgroup H K)) :=
  Submodule.mapQ (oneCoboundarySubmodule ((ρ.restrict H).restrict K))
    (oneCoboundarySubmodule (ρ.restrict (compSubgroup H K)))
    (restrictCompCocycleTo ρ H K) (fun _ ⟨m, hm⟩ ↦ hm ▸ ⟨m, rfl⟩)
/-- Inverse $H^1$ transport from `ρ.restrict (compSubgroup H K)` to `(ρ.restrict H).restrict K`. -/
def restrictCompMapInv (ρ : LinearGroupAction R G M) (H : Subgroup G) (K : Subgroup H) :
    CohomologyH1 (ρ.restrict (compSubgroup H K)) →ₗ[R]
      CohomologyH1 ((ρ.restrict H).restrict K) :=
  Submodule.mapQ (oneCoboundarySubmodule (ρ.restrict (compSubgroup H K)))
    (oneCoboundarySubmodule ((ρ.restrict H).restrict K))
    (restrictCompCocycleInv ρ H K) (fun _ ⟨m, hm⟩ ↦ hm ▸ ⟨m, rfl⟩)
/-- Canonical $R$-linear isomorphism identifying $H^1(K, M)$ with $H^1(\widetilde{K}, M)$ for a
subgroup tower $K \le H \le G$. -/
def restrictCompIsoH1 (ρ : LinearGroupAction R G M) (H : Subgroup G) (K : Subgroup H) :
    CohomologyH1 ((ρ.restrict H).restrict K) ≃ₗ[R]
      CohomologyH1 (ρ.restrict (compSubgroup H K)) where
  toLinearMap := restrictCompMapTo ρ H K
  invFun := restrictCompMapInv ρ H K
  left_inv x := by
    obtain ⟨c, rfl⟩ := mkH1_surjective ((ρ.restrict H).restrict K) x
    change restrictCompMapInv ρ H K
      (restrictCompMapTo ρ H K (mkH1 ((ρ.restrict H).restrict K) c)) =
      mkH1 ((ρ.restrict H).restrict K) c
    refine congr_arg (mkH1 ((ρ.restrict H).restrict K)) (Subtype.ext ?_)
    funext k
    exact congr_arg (c : K → M) ((compSubgroupEquiv H K).symm_apply_apply k)
  right_inv x := by
    obtain ⟨c, rfl⟩ := mkH1_surjective (ρ.restrict (compSubgroup H K)) x
    change restrictCompMapTo ρ H K
      (restrictCompMapInv ρ H K (mkH1 (ρ.restrict (compSubgroup H K)) c)) =
      mkH1 (ρ.restrict (compSubgroup H K)) c
    refine congr_arg (mkH1 (ρ.restrict (compSubgroup H K))) (Subtype.ext ?_)
    funext y
    exact congr_arg (c : compSubgroup H K → M) ((compSubgroupEquiv H K).apply_symm_apply y)
@[scoped simp] theorem restrictCompIsoH1_mkH1 (ρ : LinearGroupAction R G M) (H : Subgroup G)
    (K : Subgroup H) (c : oneCocycleSubmodule ((ρ.restrict H).restrict K)) :
    restrictCompIsoH1 ρ H K (mkH1 ((ρ.restrict H).restrict K) c) =
      mkH1 (ρ.restrict (compSubgroup H K)) (restrictCompCocycleTo ρ H K c) := rfl
/-- Contravariant tower functoriality of `resH1` across $K \le H \le G$. -/
theorem resH1_comp_subgroupMap (ρ : LinearGroupAction R G M) (H : Subgroup G) (K : Subgroup H) :
    (restrictCompIsoH1 ρ H K).toLinearMap.comp ((resH1 (ρ.restrict H) K).comp (resH1 ρ H)) =
      resH1 ρ (compSubgroup H K) := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := mkH1_surjective ρ x
  rfl

end CohomologyFoundations
open scoped LinearGroupAction

/-! ### Section 2: Finite Left-Coset Transversals and Corestriction on $H^1$ -/

section TransversalAndCorestriction

/-- A finite left-coset transversal of a subgroup $H \le G$ indexed by a finite type $\iota$. -/
structure FiniteCosetTransversal (G : Type*) [Group G] (H : Subgroup G)
    (ι : Type*) [Fintype ι] where
  /-- Choice of left-coset representatives $s_i \in G$ ($i \in \iota$). -/
  rep : ι → G
  /-- Permutation $\sigma_g \in \mathrm{Perm}(\iota)$ induced by left multiplication by $g$. -/
  perm : G → Equiv.Perm ι
  /-- Transition factor $h_{g, i} \in H$ satisfying $g s_i = s_{\sigma_g(i)} h_{g, i}$. -/
  factor : G → ι → H
  /-- Exact left-coset transversal decomposition law $g s_i = s_{\sigma_g(i)} h_{g, i}$. -/
  mul_rep : ∀ (g : G) (i : ι), g * rep i = rep (perm g i) * (factor g i : G)
  /-- Distinct indices represent disjoint left cosets of $H$. -/
  rep_disjoint : ∀ ⦃i j : ι⦄, (rep i)⁻¹ * rep j ∈ H → i = j
  /-- The coset index type $\iota$ is nonempty (since $G / H$ contains $1 H$). -/
  nonempty_index : Nonempty ι

section TransversalProperties

variable {G : Type*} [Group G] {H : Subgroup G} {ι : Type*} [Fintype ι]

theorem FiniteCosetTransversal.perm_eq_of_mul_eq (T : FiniteCosetTransversal G H ι)
    {g : G} {i j : ι} {u : H} (h : g * T.rep i = T.rep j * (u : G)) : T.perm g i = j := by
  apply T.rep_disjoint
  have hmul : T.rep (T.perm g i) * (T.factor g i : G) = T.rep j * (u : G) := by
    rw [← T.mul_rep g i, h]
  have hmem : (T.rep (T.perm g i))⁻¹ * T.rep j = (T.factor g i : G) * (u : G)⁻¹ := by
    apply mul_left_cancel (a := T.rep (T.perm g i))
    calc
      T.rep (T.perm g i) * ((T.rep (T.perm g i))⁻¹ * T.rep j)
          = (T.rep j * (u : G)) * (u : G)⁻¹ := by group
      _ = T.rep (T.perm g i) * ((T.factor g i : G) * (u : G)⁻¹) := by rw [← hmul, mul_assoc]
  rw [hmem]
  exact H.mul_mem (T.factor g i).prop (H.inv_mem u.prop)
theorem FiniteCosetTransversal.factor_eq_of_mul_eq (T : FiniteCosetTransversal G H ι)
    {g : G} {i j : ι} {u : H} (h : g * T.rep i = T.rep j * (u : G)) : T.factor g i = u := by
  have hj : T.perm g i = j := T.perm_eq_of_mul_eq h
  apply Subtype.ext
  apply mul_left_cancel (a := T.rep j)
  calc
    T.rep j * (T.factor g i : G) = T.rep (T.perm g i) * (T.factor g i : G) := by rw [hj]
    _ = g * T.rep i := (T.mul_rep g i).symm
    _ = T.rep j * (u : G) := h
theorem FiniteCosetTransversal.perm_one_apply (T : FiniteCosetTransversal G H ι) (i : ι) :
    T.perm 1 i = i := T.perm_eq_of_mul_eq (u := 1) (by simp)
/-- `T.perm 1` is the identity in `Equiv.Perm ι`. -/
@[scoped simp] theorem FiniteCosetTransversal.perm_one (T : FiniteCosetTransversal G H ι) :
    T.perm 1 = 1 := by
  ext i
  exact T.perm_one_apply i
open scoped FiniteCosetTransversal
/-- The transition factor at $1 \in G$ is $1 \in H$. -/
@[scoped simp]
theorem FiniteCosetTransversal.factor_one (T : FiniteCosetTransversal G H ι) (i : ι) :
    T.factor 1 i = 1 := T.factor_eq_of_mul_eq (j := i) (by simp)
/-- Multiplicativity of permutations: $\sigma_{g_1 g_2}(i) = \sigma_{g_1}(\sigma_{g_2}(i))$. -/
@[scoped simp] theorem FiniteCosetTransversal.perm_mul_apply (T : FiniteCosetTransversal G H ι)
    (g₁ g₂ : G) (i : ι) : T.perm (g₁ * g₂) i = T.perm g₁ (T.perm g₂ i) := by
  refine T.perm_eq_of_mul_eq (u := T.factor g₁ (T.perm g₂ i) * T.factor g₂ i) ?_
  calc
    (g₁ * g₂) * T.rep i = g₁ * (T.rep (T.perm g₂ i) * (T.factor g₂ i : G)) := by
      rw [mul_assoc, T.mul_rep g₂ i]
    _ = T.rep (T.perm g₁ (T.perm g₂ i)) *
          ((T.factor g₁ (T.perm g₂ i) * T.factor g₂ i : H) : G) := by
      rw [← mul_assoc, T.mul_rep g₁ (T.perm g₂ i), mul_assoc, Subgroup.coe_mul]
/-- Factor 1-cocycle law: $h_{g_1 g_2, i} = h_{g_1, \sigma_{g_2}(i)} h_{g_2, i}$. -/
@[scoped simp] theorem FiniteCosetTransversal.factor_mul (T : FiniteCosetTransversal G H ι)
    (g₁ g₂ : G) (i : ι) : T.factor (g₁ * g₂) i = T.factor g₁ (T.perm g₂ i) * T.factor g₂ i := by
  refine T.factor_eq_of_mul_eq (j := T.perm g₁ (T.perm g₂ i)) ?_
  calc
    (g₁ * g₂) * T.rep i = g₁ * (T.rep (T.perm g₂ i) * (T.factor g₂ i : G)) := by
      rw [mul_assoc, T.mul_rep g₂ i]
    _ = T.rep (T.perm g₁ (T.perm g₂ i)) *
          ((T.factor g₁ (T.perm g₂ i) * T.factor g₂ i : H) : G) := by
      rw [← mul_assoc, T.mul_rep g₁ (T.perm g₂ i), mul_assoc, Subgroup.coe_mul]
/-- Every element $g \in G$ lies in some represented left coset $s_i H$. -/
theorem FiniteCosetTransversal.surj_coset (T : FiniteCosetTransversal G H ι) (g : G) :
    ∃ (i : ι) (h : H), g = T.rep i * (h : G) := by
  obtain ⟨i₀⟩ := T.nonempty_index
  refine ⟨T.perm (g * (T.rep i₀)⁻¹) i₀, T.factor (g * (T.rep i₀)⁻¹) i₀, ?_⟩
  rw [← T.mul_rep (g * (T.rep i₀)⁻¹) i₀, mul_assoc, inv_mul_cancel, mul_one]
/-- Canonical bijection $\iota \simeq G / H$ induced by a `FiniteCosetTransversal`. -/
noncomputable def FiniteCosetTransversal.cosetEquiv (T : FiniteCosetTransversal G H ι) :
    ι ≃ G ⧸ H :=
  Equiv.ofBijective (fun i ↦ (T.rep i : G ⧸ H))
    ⟨fun _ _ hij ↦ T.rep_disjoint (QuotientGroup.eq.mp hij), fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨i, h, rfl⟩ := T.surj_coset g
      refine ⟨i, QuotientGroup.eq.mpr ?_⟩
      rw [← mul_assoc, inv_mul_cancel, one_mul]
      exact h.prop⟩
@[scoped simp] theorem FiniteCosetTransversal.cosetEquiv_apply (T : FiniteCosetTransversal G H ι)
    (i : ι) : T.cosetEquiv i = (T.rep i : G ⧸ H) := rfl
/-- The cardinality of $\iota$ equals the subgroup index $[G : H]$. -/
theorem FiniteCosetTransversal.card_eq_index (T : FiniteCosetTransversal G H ι) :
    Fintype.card ι = H.index := by
  rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr T.cosetEquiv
/-- Reindexing a `FiniteCosetTransversal` along an equivalence $e \colon \iota' \simeq \iota$. -/
def FiniteCosetTransversal.reindex {ι' : Type*} [Fintype ι']
    (T : FiniteCosetTransversal G H ι) (e : ι' ≃ ι) : FiniteCosetTransversal G H ι' where
  rep i' := T.rep (e i')
  perm g := e.trans ((T.perm g).trans e.symm)
  factor g i' := T.factor g (e i')
  mul_rep g i' := by simp [T.mul_rep g (e i')]
  rep_disjoint _ _ hmem := e.injective (T.rep_disjoint hmem)
  nonempty_index :=
    let ⟨i₀⟩ := T.nonempty_index
    ⟨e.symm i₀⟩
@[scoped simp] theorem FiniteCosetTransversal.reindex_rep {ι' : Type*} [Fintype ι']
    (T : FiniteCosetTransversal G H ι) (e : ι' ≃ ι) (i' : ι') :
    (T.reindex e).rep i' = T.rep (e i') := rfl
@[scoped simp] theorem FiniteCosetTransversal.reindex_perm_apply {ι' : Type*} [Fintype ι']
    (T : FiniteCosetTransversal G H ι) (e : ι' ≃ ι) (g : G) (i' : ι') :
    (T.reindex e).perm g i' = e.symm (T.perm g (e i')) := rfl
@[scoped simp] theorem FiniteCosetTransversal.reindex_factor {ι' : Type*} [Fintype ι']
    (T : FiniteCosetTransversal G H ι) (e : ι' ≃ ι) (g : G) (i' : ι') :
    (T.reindex e).factor g i' = T.factor g (e i') := rfl

end TransversalProperties
open scoped FiniteCosetTransversal

section CorestrictionMap

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
variable {H : Subgroup G} {ι : Type*} [Fintype ι]

/-- The raw corestriction cochain $\mathrm{cor}_T(c)(g) =
\sum_{i \in \iota} \rho(s_{\sigma_g(i)})(c(h_{g, i}))$. -/
def corCochain (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι)
    (c : H → M) (g : G) : M := ∑ i : ι, ρ.act (T.rep (T.perm g i)) (c (T.factor g i))
@[scoped simp]
theorem corCochain_zero (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι) :
    corCochain ρ T 0 = 0 := by
  ext g
  simp [corCochain]
theorem corCochain_add (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι)
    (c₁ c₂ : H → M) : corCochain ρ T (c₁ + c₂) = corCochain ρ T c₁ + corCochain ρ T c₂ := by
  ext g
  simp [corCochain, map_add, Finset.sum_add_distrib]
theorem corCochain_smul (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι)
    (r : R) (c : H → M) : corCochain ρ T (r • c) = r • corCochain ρ T c := by
  ext g
  simp [corCochain, map_smul, Finset.smul_sum]
/-- The transversal trace $\mathrm{Tr}_T(m) = \sum_{i \in \iota} \rho(s_i)(m)$ as an $R$-linear map
$M \to M$. -/
def transversalTrace (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι) :
    M →ₗ[R] M where
  toFun m := ∑ i : ι, ρ.act (T.rep i) m
  map_add' _ _ := by simp [map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [map_smul, Finset.smul_sum]
theorem transversalTrace_apply (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (m : M) :
    transversalTrace ρ T m = ∑ i : ι, ρ.act (T.rep i) m := rfl
/-- **Landmark Theorem (a1)**: Corestriction maps every $H$-$1$-cocycle to a $G$-$1$-cocycle. -/
theorem isOneCocycle_corCochain (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) {c : H → M}
    (hc : IsOneCocycle (ρ.restrict H) c) : IsOneCocycle ρ (corCochain ρ T c) := by
  intro g₁ g₂
  simp only [corCochain, T.perm_mul_apply, T.factor_mul]
  have hsplit : ∀ i : ι,
      ρ.act (T.rep (T.perm g₁ (T.perm g₂ i)))
          (c (T.factor g₁ (T.perm g₂ i) * T.factor g₂ i)) =
        ρ.act (T.rep (T.perm g₁ (T.perm g₂ i))) (c (T.factor g₁ (T.perm g₂ i))) +
          ρ.act g₁ (ρ.act (T.rep (T.perm g₂ i)) (c (T.factor g₂ i))) := fun i ↦ by
    rw [hc, map_add, LinearGroupAction.restrict_act, ← ρ.act_mul,
      ← T.mul_rep g₁ (T.perm g₂ i), ρ.act_mul]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← map_sum]
  congr 1
  exact Equiv.sum_comp (T.perm g₂) (fun j ↦ ρ.act (T.rep (T.perm g₁ j)) (c (T.factor g₁ j)))
/-- **Landmark Theorem (a2)**: Corestriction sends the $H$-coboundary of $m \in M$ to the
$G$-coboundary of $\mathrm{Tr}_T(m) = \sum_{i \in \iota} \rho(s_i)(m)$. -/
theorem corCochain_coboundary (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (m : M) :
    corCochain ρ T (coboundaryLinearMap (ρ.restrict H) m) =
      coboundaryLinearMap ρ (transversalTrace ρ T m) := by
  ext g
  simp only [corCochain, coboundaryLinearMap_apply, LinearGroupAction.restrict_act, map_sub,
    Finset.sum_sub_distrib, transversalTrace_apply, map_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [← ρ.act_mul, ← T.mul_rep g i, ρ.act_mul]
  · exact Equiv.sum_comp (T.perm g) (fun j ↦ ρ.act (T.rep j) m)
/-- The $R$-linear corestriction map on $1$-cocycles $Z^1(H, M) \to Z^1(G, M)$. -/
def corCocycleLinearMap (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι) :
    oneCocycleSubmodule (ρ.restrict H) →ₗ[R] oneCocycleSubmodule ρ where
  toFun c := ⟨corCochain ρ T c, isOneCocycle_corCochain ρ T c.prop⟩
  map_add' c₁ c₂ := Subtype.ext (corCochain_add ρ T c₁ c₂)
  map_smul' r c := Subtype.ext (corCochain_smul ρ T r c)
@[scoped simp] theorem coe_corCocycleLinearMap_apply (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (c : oneCocycleSubmodule (ρ.restrict H)) (g : G) :
    (corCocycleLinearMap ρ T c : G → M) g = corCochain ρ T c g := rfl
theorem oneCoboundary_le_comap_corCocycle (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) :
    oneCoboundarySubmodule (ρ.restrict H) ≤
      Submodule.comap (corCocycleLinearMap ρ T) (oneCoboundarySubmodule ρ) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨transversalTrace ρ T m, Subtype.ext (corCochain_coboundary ρ T m).symm⟩
/-- **Landmark Theorem (a3)**: The $R$-linear corestriction (transfer) homomorphism
$\mathrm{cor}_{H \le G} \colon H^1(H, M) \to H^1(G, M)$. -/
def corH1 (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι) :
    CohomologyH1 (ρ.restrict H) →ₗ[R] CohomologyH1 ρ :=
  Submodule.mapQ (oneCoboundarySubmodule (ρ.restrict H)) (oneCoboundarySubmodule ρ)
    (corCocycleLinearMap ρ T) (oneCoboundary_le_comap_corCocycle ρ T)
@[scoped simp] theorem corH1_mkH1 (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι)
    (c : oneCocycleSubmodule (ρ.restrict H)) :
    corH1 ρ T (mkH1 (ρ.restrict H) c) = mkH1 ρ (corCocycleLinearMap ρ T c) := rfl

end CorestrictionMap

end TransversalAndCorestriction
open scoped FiniteCosetTransversal

/-! ### Section 3: Transversal Independence and Subgroup-Tower Transitivity -/

section TransversalIndependenceAndTower

section TransversalIndependence

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
variable {H : Subgroup G} {ι : Type*} [Fintype ι]

theorem perm_eq_of_rep_mul_unit (T T' : FiniteCosetTransversal G H ι)
    {u : ι → H} (hu : ∀ i : ι, T'.rep i = T.rep i * (u i : G)) (g : G) (i : ι) :
    T'.perm g i = T.perm g i := by
  symm
  refine T.perm_eq_of_mul_eq (u := u (T'.perm g i) * T'.factor g i * (u i)⁻¹) ?_
  calc
    g * T.rep i = (g * T'.rep i) * (u i : G)⁻¹ := by
      rw [hu i]
      group
    _ = T.rep (T'.perm g i) * ((u (T'.perm g i) * T'.factor g i * (u i)⁻¹ : H) : G) := by
      rw [T'.mul_rep g i, hu (T'.perm g i)]
      simp [mul_assoc]
theorem factor_mul_unit_eq (T T' : FiniteCosetTransversal G H ι)
    {u : ι → H} (hu : ∀ i : ι, T'.rep i = T.rep i * (u i : G)) (g : G) (i : ι) :
    u (T.perm g i) * T'.factor g i = T.factor g i * u i := by
  have hperm : T'.perm g i = T.perm g i := perm_eq_of_rep_mul_unit T T' hu g i
  apply Subtype.ext
  apply mul_left_cancel (a := T.rep (T.perm g i))
  calc
    T.rep (T.perm g i) * ((u (T.perm g i) * T'.factor g i : H) : G)
        = T'.rep (T'.perm g i) * (T'.factor g i : G) := by
          rw [hperm, Subgroup.coe_mul, ← mul_assoc, ← hu (T.perm g i)]
    _ = (g * T.rep i) * (u i : G) := by rw [← T'.mul_rep g i, hu i, mul_assoc]
    _ = T.rep (T.perm g i) * ((T.factor g i * u i : H) : G) := by
          rw [T.mul_rep g i, Subgroup.coe_mul, mul_assoc]
/-- The explicit coboundary generator $b = \sum_{i \in \iota} \rho(s_i)(c(u_i))$ comparing two
transversals related by $s'_i = s_i u_i$. -/
def transversalShiftElem (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (c : H → M) (u : ι → H) : M :=
  ∑ i : ι, ρ.act (T.rep i) (c (u i))
/-- **Landmark Theorem (b1)**: If $s'_i = s_i u_i$ for $u \colon \iota \to H$, then for every
$H$-$1$-cocycle $c$, $\mathrm{cor}_{T'}(c) - \mathrm{cor}_T(c)$ equals the exact $G$-coboundary of
$b = \sum_{i \in \iota} \rho(s_i)(c(u_i))$. -/
theorem corCochain_sub_eq_coboundary_of_mul_unit (ρ : LinearGroupAction R G M)
    (T T' : FiniteCosetTransversal G H ι)
    {u : ι → H} (hu : ∀ i : ι, T'.rep i = T.rep i * (u i : G))
    {c : H → M} (hc : IsOneCocycle (ρ.restrict H) c) (g : G) :
    corCochain ρ T' c g - corCochain ρ T c g =
      coboundaryLinearMap ρ (transversalShiftElem ρ T c u) g := by
  rw [corCochain, corCochain, coboundaryLinearMap_apply, transversalShiftElem, map_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ i : ι,
      ρ.act (T'.rep (T'.perm g i)) (c (T'.factor g i)) -
          ρ.act (T.rep (T.perm g i)) (c (T.factor g i)) =
        ρ.act g (ρ.act (T.rep i) (c (u i))) -
          ρ.act (T.rep (T.perm g i)) (c (u (T.perm g i))) := fun i ↦ by
    have hperm : T'.perm g i = T.perm g i := perm_eq_of_rep_mul_unit T T' hu g i
    have hrep' : T'.rep (T.perm g i) = T'.rep (T'.perm g i) := congr_arg T'.rep hperm.symm
    have hfac : c (u (T.perm g i) * T'.factor g i) = c (T.factor g i * u i) :=
      congr_arg c (factor_mul_unit_eq T T' hu g i)
    rw [hc, hc, LinearGroupAction.restrict_act, LinearGroupAction.restrict_act] at hfac
    have hact := congr_arg (ρ.act (T.rep (T.perm g i))) hfac
    simp only [map_add, ← ρ.act_mul] at hact
    rw [← T.mul_rep g i, ρ.act_mul g (T.rep i), ← hu (T.perm g i), hrep'] at hact
    exact sub_eq_sub_of_add_eq_add hact
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp (T.perm g) (fun j ↦ ρ.act (T.rep j) (c (u j)))
/-- Transversals related by right $H$-multiplication $s'_i = s_i u_i$ induce equal maps on $H^1$. -/
theorem corH1_eq_of_mul_unit (ρ : LinearGroupAction R G M) (T T' : FiniteCosetTransversal G H ι)
    {u : ι → H} (hu : ∀ i : ι, T'.rep i = T.rep i * (u i : G)) :
    corH1 ρ T' = corH1 ρ T := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := mkH1_surjective (ρ.restrict H) x
  rw [corH1_mkH1, corH1_mkH1, mkH1_eq_mkH1_iff]
  exact ⟨transversalShiftElem ρ T c u, fun g ↦
    corCochain_sub_eq_coboundary_of_mul_unit ρ T T' hu c.prop g⟩
/-- Reindexing a transversal along $e \colon \iota' \simeq \iota$ leaves `corCochain` unchanged. -/
theorem corCochain_reindex {ι' : Type*} [Fintype ι']
    (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι)
    (e : ι' ≃ ι) (c : H → M) : corCochain ρ (T.reindex e) c = corCochain ρ T c := by
  ext g
  simp only [corCochain, FiniteCosetTransversal.reindex_rep,
    FiniteCosetTransversal.reindex_perm_apply, FiniteCosetTransversal.reindex_factor,
    Equiv.apply_symm_apply]
  exact Equiv.sum_comp e (fun i ↦ ρ.act (T.rep (T.perm g i)) (c (T.factor g i)))
theorem corH1_reindex {ι' : Type*} [Fintype ι']
    (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι) (e : ι' ≃ ι) :
    corH1 ρ (T.reindex e) = corH1 ρ T := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := mkH1_surjective (ρ.restrict H) x
  rw [corH1_mkH1, corH1_mkH1]
  exact congr_arg (mkH1 ρ) (Subtype.ext (corCochain_reindex ρ T e c))
/-- **Landmark Theorem (b2)**: Universal independence of `corH1` from the choice of finite
left-coset transversal across arbitrary finite index types $\iota$ and $\iota'$. -/
theorem corH1_indep_transversal {ι' : Type*} [Fintype ι'] (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (T' : FiniteCosetTransversal G H ι') :
    corH1 ρ T' = corH1 ρ T := by
  let e : ι ≃ ι' := T.cosetEquiv.trans T'.cosetEquiv.symm
  rw [← corH1_reindex ρ T' e]
  have hcoset : ∀ i : ι, (T.rep i)⁻¹ * (T'.reindex e).rep i ∈ H := fun i ↦ by
    apply QuotientGroup.eq.mp
    change T.cosetEquiv i = T'.cosetEquiv (e i)
    simp [e]
  let u : ι → H := fun i ↦ ⟨(T.rep i)⁻¹ * (T'.reindex e).rep i, hcoset i⟩
  refine corH1_eq_of_mul_unit ρ T (T'.reindex e) (u := u) (fun i ↦ ?_)
  simp [u]

end TransversalIndependence

section TowerTransitivity

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
variable {H : Subgroup G} {K : Subgroup H} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Wreath-product permutation on $\iota_1 \times \iota_2$ attached to stacked transversals. -/
def compTransversalPerm (T₁ : FiniteCosetTransversal G H ι₁)
    (T₂ : FiniteCosetTransversal H K ι₂) (g : G) : Equiv.Perm (ι₁ × ι₂) where
  toFun p := (T₁.perm g p.1, T₂.perm (T₁.factor g p.1) p.2)
  invFun q :=
    let i := (T₁.perm g).symm q.1
    (i, (T₂.perm (T₁.factor g i)).symm q.2)
  left_inv p := by
    rcases p with ⟨i, j⟩
    simp
  right_inv q := by
    rcases q with ⟨i', j'⟩
    simp
/-- Product left-coset transversal of $\widetilde{K} \le G$ formed from $T_1$ ($H \le G$) and
$T_2$ ($K \le H$) via representatives $(i, j) \mapsto s_{1, i} s_{2, j}$. -/
def compTransversal (T₁ : FiniteCosetTransversal G H ι₁) (T₂ : FiniteCosetTransversal H K ι₂) :
    FiniteCosetTransversal G (compSubgroup H K) (ι₁ × ι₂) where
  rep p := T₁.rep p.1 * (T₂.rep p.2 : G)
  perm := compTransversalPerm T₁ T₂
  factor g p := compSubgroupEquiv H K (T₂.factor (T₁.factor g p.1) p.2)
  mul_rep g p := by
    rcases p with ⟨i, j⟩
    have hsub : (T₁.factor g i : G) * (T₂.rep j : G) =
        (T₂.rep (T₂.perm (T₁.factor g i) j) : G) * ((T₂.factor (T₁.factor g i) j : H) : G) :=
      congr_arg Subtype.val (T₂.mul_rep (T₁.factor g i) j)
    calc
      g * (T₁.rep i * (T₂.rep j : G))
          = T₁.rep (T₁.perm g i) * ((T₁.factor g i : G) * (T₂.rep j : G)) := by
            rw [← mul_assoc, T₁.mul_rep g i, mul_assoc]
      _ = (T₁.rep (T₁.perm g i) * (T₂.rep (T₂.perm (T₁.factor g i) j) : G)) *
            ((compSubgroupEquiv H K (T₂.factor (T₁.factor g i) j) : compSubgroup H K) : G) := by
            rw [hsub, mul_assoc]
            rfl
  rep_disjoint := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨h₀, hk₀, hh₀⟩
    have hmemH : (T₁.rep i₁)⁻¹ * T₁.rep i₂ ∈ H := by
      have heq : (T₁.rep i₁)⁻¹ * T₁.rep i₂ =
          (T₂.rep j₁ : G) * (h₀ : G) * (T₂.rep j₂ : G)⁻¹ := by
        calc
          (T₁.rep i₁)⁻¹ * T₁.rep i₂
              = (T₂.rep j₁ : G) * (((T₁.rep i₁ * (T₂.rep j₁ : G))⁻¹ *
                  (T₁.rep i₂ * (T₂.rep j₂ : G))) * (T₂.rep j₂ : G)⁻¹) := by group
          _ = (T₂.rep j₁ : G) * (h₀ : G) * (T₂.rep j₂ : G)⁻¹ := by
                change _ = (T₂.rep j₁ : G) * H.subtype h₀ * (T₂.rep j₂ : G)⁻¹
                rw [hh₀]
                group
      rw [heq]
      exact H.mul_mem (H.mul_mem (T₂.rep j₁).prop h₀.prop) (H.inv_mem (T₂.rep j₂).prop)
    have hi : i₁ = i₂ := T₁.rep_disjoint hmemH
    subst hi
    have hK : (T₂.rep j₁)⁻¹ * T₂.rep j₂ = h₀ := by
      apply Subtype.ext
      calc
        (((T₂.rep j₁)⁻¹ * T₂.rep j₂ : H) : G)
            = (T₁.rep i₁ * (T₂.rep j₁ : G))⁻¹ * (T₁.rep i₁ * (T₂.rep j₂ : G)) := by
              rw [Subgroup.coe_mul, Subgroup.coe_inv]
              group
        _ = (h₀ : G) := hh₀.symm
    exact Prod.ext rfl (T₂.rep_disjoint (hK ▸ hk₀))
  nonempty_index :=
    let ⟨i₀⟩ := T₁.nonempty_index
    let ⟨j₀⟩ := T₂.nonempty_index
    ⟨(i₀, j₀)⟩
/-- Cochain transitivity of corestriction across $K \le H \le G$. -/
theorem corCochain_compTransversal (ρ : LinearGroupAction R G M)
    (T₁ : FiniteCosetTransversal G H ι₁) (T₂ : FiniteCosetTransversal H K ι₂)
    (c : K → M) (g : G) :
    corCochain ρ T₁ (corCochain (ρ.restrict H) T₂ c) g =
      corCochain ρ (compTransversal T₁ T₂) (fun x ↦ c ((compSubgroupEquiv H K).symm x)) g := by
  simp only [corCochain, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
  rw [LinearGroupAction.restrict_act, ← ρ.act_mul]
  simp [compTransversal, compTransversalPerm]
/-- Tower transitivity of corestriction on $H^1$:
$\mathrm{cor}_{H \le G} \circ \mathrm{cor}_{K \le H} = \mathrm{cor}_{K \le G}$. -/
theorem corH1_comp_tower (ρ : LinearGroupAction R G M)
    (T₁ : FiniteCosetTransversal G H ι₁) (T₂ : FiniteCosetTransversal H K ι₂) :
    (corH1 ρ T₁).comp (corH1 (ρ.restrict H) T₂) =
      (corH1 ρ (compTransversal T₁ T₂)).comp (restrictCompIsoH1 ρ H K).toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨c, rfl⟩ := mkH1_surjective ((ρ.restrict H).restrict K) x
  change corH1 ρ T₁ (corH1 (ρ.restrict H) T₂ (mkH1 ((ρ.restrict H).restrict K) c)) =
    corH1 ρ (compTransversal T₁ T₂) (restrictCompIsoH1 ρ H K (mkH1 ((ρ.restrict H).restrict K) c))
  rw [corH1_mkH1, corH1_mkH1, restrictCompIsoH1_mkH1, corH1_mkH1]
  refine congr_arg (mkH1 ρ) (Subtype.ext ?_)
  funext g
  exact corCochain_compTransversal ρ T₁ T₂ c g

end TowerTransitivity

end TransversalIndependenceAndTower

/-! ### Section 4: Restriction–Corestriction Identity and Prime-to-$p$ Splitting -/

section RestrictionCorestrictionAndSplitting

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
variable {H : Subgroup G} {ι : Type*} [Fintype ι]

/-- The coboundary generator $a = \sum_{i \in \iota} C(s_i)$ in the restriction–corestriction
formula for a $G$-cocycle $C$. -/
def transversalCocycleSum (T : FiniteCosetTransversal G H ι) (C : G → M) : M := ∑ i : ι, C (T.rep i)
/-- **Landmark Theorem (c1)**: For any $G$-$1$-cocycle $C$,
$\mathrm{cor}_T(C|_H)(g) - |\iota| \cdot C(g)$ equals the exact $G$-coboundary of
$a = \sum_{i \in \iota} C(s_i)$. -/
theorem corCochain_res_sub_card_smul_eq_coboundary (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) {C : G → M} (hC : IsOneCocycle ρ C) (g : G) :
    corCochain ρ T (fun h : H ↦ C (h : G)) g - (Fintype.card ι : R) • C g =
      coboundaryLinearMap ρ (transversalCocycleSum T C) g := by
  rw [corCochain, coboundaryLinearMap_apply, transversalCocycleSum, map_sum,
    Nat.cast_smul_eq_nsmul]
  have hconst : Fintype.card ι • C g = ∑ _i : ι, C g := by rw [Finset.sum_const, Finset.card_univ]
  rw [hconst, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : ι,
      ρ.act (T.rep (T.perm g i)) (C (T.factor g i : G)) - C g =
        ρ.act g (C (T.rep i)) - C (T.rep (T.perm g i)) := fun i ↦ by
    have hmul : C (T.rep (T.perm g i) * (T.factor g i : G)) = C (g * T.rep i) :=
      congr_arg C (T.mul_rep g i).symm
    rw [hC, hC] at hmul
    exact sub_eq_sub_of_add_eq_add hmul
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp (T.perm g) (fun j ↦ C (T.rep j))
/-- **Landmark Theorem (c2)**: Pointwise Restriction–Corestriction Theorem on $H^1$:
$\mathrm{cor}_T(\mathrm{res}_{H \le G}(x)) = |\iota| \cdot x$. -/
theorem corH1_resH1_apply (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (x : CohomologyH1 ρ) :
    corH1 ρ T (resH1 ρ H x) = (Fintype.card ι : R) • x := by
  obtain ⟨C, rfl⟩ := mkH1_surjective ρ x
  rw [resH1_mkH1, corH1_mkH1, ← map_smul, mkH1_eq_mkH1_iff]
  exact ⟨transversalCocycleSum T C, fun g ↦
    corCochain_res_sub_card_smul_eq_coboundary ρ T C.prop g⟩
/-- Operator form: $\mathrm{cor}_T \circ \mathrm{res}_{H \le G} = |\iota| \cdot \mathrm{id}$. -/
theorem corH1_comp_resH1 (ρ : LinearGroupAction R G M) (T : FiniteCosetTransversal G H ι) :
    (corH1 ρ T).comp (resH1 ρ H) = (Fintype.card ι : R) • LinearMap.id :=
  LinearMap.ext (corH1_resH1_apply ρ T)
/-- Restriction–Corestriction in terms of `H.index`:
$\mathrm{cor}_T(\mathrm{res}_{H \le G}(x)) = [G : H] \cdot x$. -/
theorem corH1_resH1_eq_index_smul (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (x : CohomologyH1 ρ) :
    corH1 ρ T (resH1 ρ H x) = (H.index : R) • x := by
  rw [← T.card_eq_index]
  exact corH1_resH1_apply ρ T x
/-- Every class in $\ker(\mathrm{res}_{H \le G})$ is annihilated by $[G : H]$. -/
theorem index_smul_eq_zero_of_resH1_eq_zero (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) {x : CohomologyH1 ρ} (hx : resH1 ρ H x = 0) :
    (H.index : R) • x = 0 := by
  rw [← corH1_resH1_eq_index_smul ρ T x, hx, map_zero]
/-- Normalized transfer retract $r_T = (|\iota| \cdot 1_R)^{-1} \cdot \mathrm{cor}_T$. -/
noncomputable def normalizedCorH1 (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (hu : IsUnit (Fintype.card ι : R)) :
    CohomologyH1 (ρ.restrict H) →ₗ[R] CohomologyH1 ρ := (↑hu.unit⁻¹ : R) • corH1 ρ T
/-- `normalizedCorH1` is an $R$-linear retraction of `resH1`. -/
@[scoped simp] theorem normalizedCorH1_comp_resH1 (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (hu : IsUnit (Fintype.card ι : R)) :
    (normalizedCorH1 ρ T hu).comp (resH1 ρ H) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [normalizedCorH1, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    corH1_resH1_apply, ← mul_smul, unit_inv_mul_val hu, one_smul]
/-- `normalizedCorH1` is a left inverse to `resH1`. -/
theorem leftInverse_normalizedCorH1_resH1 (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (hu : IsUnit (Fintype.card ι : R)) :
    Function.LeftInverse (normalizedCorH1 ρ T hu) (resH1 ρ H) :=
  fun x ↦ LinearMap.congr_fun (normalizedCorH1_comp_resH1 ρ T hu) x
/-- **Landmark Theorem (d1a)**: Injectivity of `resH1` when $|\iota| \in R^\times$. -/
theorem resH1_injective_of_isUnit_card (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (hu : IsUnit (Fintype.card ι : R)) :
    Function.Injective (resH1 ρ H) := (leftInverse_normalizedCorH1_resH1 ρ T hu).injective
/-- **Landmark Theorem (d1b)**: Surjectivity of `corH1` when $|\iota| \in R^\times$. -/
theorem corH1_surjective_of_isUnit_card (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (hu : IsUnit (Fintype.card ι : R)) :
    Function.Surjective (corH1 ρ T) := fun x ↦
  ⟨resH1 ρ H ((↑hu.unit⁻¹ : R) • x), by
    rw [corH1_resH1_apply, ← mul_smul, val_mul_unit_inv hu, one_smul]⟩
/-- **Landmark Theorem (d2)**: Direct-summand splitting
$H^1(H, M) \simeq_R H^1(G, M) \times \ker(\mathrm{cor}_T)$ when $|\iota| \in R^\times$. -/
noncomputable def splittingEquivH1 (ρ : LinearGroupAction R G M)
    (T : FiniteCosetTransversal G H ι) (hu : IsUnit (Fintype.card ι : R)) :
    CohomologyH1 (ρ.restrict H) ≃ₗ[R] CohomologyH1 ρ × LinearMap.ker (corH1 ρ T) where
  toFun y :=
    (normalizedCorH1 ρ T hu y,
      ⟨y - resH1 ρ H (normalizedCorH1 ρ T hu y), by
        rw [LinearMap.mem_ker, map_sub, corH1_resH1_apply, normalizedCorH1,
          LinearMap.smul_apply, ← mul_smul, val_mul_unit_inv hu, one_smul, sub_self]⟩)
  map_add' y₁ y₂ := by
    ext
    · exact map_add _ y₁ y₂
    · simp only [Prod.snd_add, Submodule.coe_add, map_add]
      abel
  map_smul' r y := by
    ext
    · exact map_smul _ r y
    · simp only [Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, map_smul, smul_sub]
  invFun p := resH1 ρ H p.1 + p.2.val
  left_inv y := by simp
  right_inv p := by
    rcases p with ⟨x, ⟨z, hz⟩⟩
    have hrz : normalizedCorH1 ρ T hu z = 0 := by
      rw [normalizedCorH1, LinearMap.smul_apply, LinearMap.mem_ker.mp hz, smul_zero]
    have hrx : normalizedCorH1 ρ T hu (resH1 ρ H x) = x :=
      leftInverse_normalizedCorH1_resH1 ρ T hu x
    ext
    · simp [map_add, hrx, hrz]
    · simp [map_add, hrx, hrz]
/-- Prime-to-$p$ invertibility in `ZMod (p ^ m)` when $\gcd(|\iota|, p) = 1$. -/
theorem isUnit_card_zmod_pow_of_coprime {p m : ℕ} (hcop : (Fintype.card ι).Coprime p) :
    IsUnit (Fintype.card ι : ZMod (p ^ m)) :=
  (ZMod.isUnit_iff_coprime (Fintype.card ι) (p ^ m)).mpr (hcop.pow_right m)
/-- Prime-to-$p$ injectivity of `resH1` over `ZMod (p ^ m)` when $\gcd(|\iota|, p) = 1$. -/
theorem resH1_injective_zmod_pow {p m : ℕ} {N : Type*} [AddCommGroup N] [Module (ZMod (p ^ m)) N]
    (ρ : LinearGroupAction (ZMod (p ^ m)) G N) (T : FiniteCosetTransversal G H ι)
    (hcop : (Fintype.card ι).Coprime p) : Function.Injective (resH1 ρ H) :=
  resH1_injective_of_isUnit_card ρ T (isUnit_card_zmod_pow_of_coprime hcop)
/-- Prime-to-$p$ surjectivity of `corH1` over `ZMod (p ^ m)` when $\gcd(|\iota|, p) = 1$. -/
theorem corH1_surjective_zmod_pow {p m : ℕ} {N : Type*} [AddCommGroup N] [Module (ZMod (p ^ m)) N]
    (ρ : LinearGroupAction (ZMod (p ^ m)) G N) (T : FiniteCosetTransversal G H ι)
    (hcop : (Fintype.card ι).Coprime p) : Function.Surjective (corH1 ρ T) :=
  corH1_surjective_of_isUnit_card ρ T (isUnit_card_zmod_pow_of_coprime hcop)
/-- Prime-to-$p$ direct-summand splitting of $H^1$ over `ZMod (p ^ m)`. -/
noncomputable def splittingEquivH1ZModPow {p m : ℕ} {N : Type*}
    [AddCommGroup N] [Module (ZMod (p ^ m)) N]
    (ρ : LinearGroupAction (ZMod (p ^ m)) G N) (T : FiniteCosetTransversal G H ι)
    (hcop : (Fintype.card ι).Coprime p) :
    CohomologyH1 (ρ.restrict H) ≃ₗ[ZMod (p ^ m)] CohomologyH1 ρ × LinearMap.ker (corH1 ρ T) :=
  splittingEquivH1 ρ T (isUnit_card_zmod_pow_of_coprime hcop)
@[scoped simp] theorem splittingEquivH1ZModPow_symm_apply {p m : ℕ} {N : Type*}
    [AddCommGroup N] [Module (ZMod (p ^ m)) N]
    (ρ : LinearGroupAction (ZMod (p ^ m)) G N) (T : FiniteCosetTransversal G H ι)
    (hcop : (Fintype.card ι).Coprime p) (q : CohomologyH1 ρ × LinearMap.ker (corH1 ρ T)) :
    (splittingEquivH1ZModPow ρ T hcop).symm q = resH1 ρ H q.1 + q.2.val := rfl

end RestrictionCorestrictionAndSplitting

/-! ### Section 5: Normal Subgroup Galois Conjugation, Norm Formula, and Étale Descent -/

section NormalGaloisNormAndDescent

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

/-- Right-conjugation automorphism $n \mapsto g^{-1} n g$ of a normal subgroup
$H \trianglelefteq G$. -/
def conjSubgroup (H : Subgroup G) [hN : H.Normal] (g : G) (n : H) : H :=
  ⟨g⁻¹ * (n : G) * g, by simpa using hN.conj_mem (n : G) n.prop g⁻¹⟩
@[scoped simp] theorem coe_conjSubgroup (H : Subgroup G) [H.Normal] (g : G) (n : H) :
    (conjSubgroup H g n : G) = g⁻¹ * (n : G) * g := rfl
@[scoped simp]
theorem conjSubgroup_one (H : Subgroup G) [H.Normal] (n : H) : conjSubgroup H 1 n = n := by
  ext
  simp
@[scoped simp] theorem conjSubgroup_mul_arg (H : Subgroup G) [H.Normal] (g : G) (n₁ n₂ : H) :
    conjSubgroup H g (n₁ * n₂) = conjSubgroup H g n₁ * conjSubgroup H g n₂ := by
  ext
  simp [mul_assoc]
@[scoped simp] theorem conjSubgroup_comp (H : Subgroup G) [H.Normal] (g₁ g₂ : G) (n : H) :
    conjSubgroup H g₂ (conjSubgroup H g₁ n) = conjSubgroup H (g₁ * g₂) n := by
  ext
  simp [mul_assoc]
@[scoped simp] theorem FiniteCosetTransversal.perm_coe_normal {H : Subgroup G} [H.Normal]
    {ι : Type*} [Fintype ι] (T : FiniteCosetTransversal G H ι) (n : H) (i : ι) :
    T.perm (n : G) i = i := by
  refine T.perm_eq_of_mul_eq (u := conjSubgroup H (T.rep i) n) ?_
  simp [← mul_assoc]
@[scoped simp] theorem FiniteCosetTransversal.factor_coe_normal {H : Subgroup G} [H.Normal]
    {ι : Type*} [Fintype ι] (T : FiniteCosetTransversal G H ι) (n : H) (i : ι) :
    T.factor (n : G) i = conjSubgroup H (T.rep i) n := by
  refine T.factor_eq_of_mul_eq (j := i) ?_
  simp [← mul_assoc]
/-- Galois-conjugated $H$-cochain $(g \star c)(n) = \rho(g)(c(g^{-1} n g))$ for
$H \trianglelefteq G$. -/
def conjCochain (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g : G) (c : H → M) (n : H) : M := ρ.act g (c (conjSubgroup H g n))
theorem conjCochain_mul (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g₁ g₂ : G) (c : H → M) :
    conjCochain ρ H (g₁ * g₂) c = conjCochain ρ H g₁ (conjCochain ρ H g₂ c) := by
  ext n
  simp [conjCochain]
/-- Galois conjugation preserves $1$-cocycles on a normal subgroup $H \trianglelefteq G$. -/
theorem isOneCocycle_conjCochain (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g : G) {c : H → M} (hc : IsOneCocycle (ρ.restrict H) c) :
    IsOneCocycle (ρ.restrict H) (conjCochain ρ H g c) := by
  intro n₁ n₂
  rw [conjCochain, conjSubgroup_mul_arg, hc, map_add, LinearGroupAction.restrict_act,
    ← ρ.act_mul, coe_conjSubgroup, conjCochain, conjCochain, LinearGroupAction.restrict_act,
    ← ρ.act_mul]
  congr 2
  group
/-- Galois conjugation maps the $H$-coboundary of $m \in M$ to the $H$-coboundary of
$\rho(g)(m)$. -/
theorem conjCochain_coboundary (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g : G) (m : M) :
    conjCochain ρ H g (coboundaryLinearMap (ρ.restrict H) m) =
      coboundaryLinearMap (ρ.restrict H) (ρ.act g m) := by
  ext n
  rw [conjCochain, coboundaryLinearMap_apply, coboundaryLinearMap_apply,
    LinearGroupAction.restrict_act, LinearGroupAction.restrict_act, map_sub,
    ← ρ.act_mul, ← ρ.act_mul, coe_conjSubgroup]
  congr 2
  group
/-- The $R$-linear Galois conjugation endomorphism on $Z^1(H, M)$ for $g \in G$. -/
def conjCocycleLinearMap (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] (g : G) :
    oneCocycleSubmodule (ρ.restrict H) →ₗ[R] oneCocycleSubmodule (ρ.restrict H) where
  toFun c := ⟨conjCochain ρ H g c, isOneCocycle_conjCochain ρ H g c.prop⟩
  map_add' _ _ := by
    ext n
    simp [conjCochain, map_add]
  map_smul' _ _ := by
    ext n
    simp [conjCochain, map_smul]
@[scoped simp] theorem coe_conjCocycleLinearMap_apply (ρ : LinearGroupAction R G M)
    (H : Subgroup G) [H.Normal] (g : G) (c : oneCocycleSubmodule (ρ.restrict H)) (n : H) :
    (conjCocycleLinearMap ρ H g c : H → M) n = conjCochain ρ H g c n := rfl
theorem oneCoboundary_le_comap_conjCocycle (ρ : LinearGroupAction R G M)
    (H : Subgroup G) [H.Normal] (g : G) :
    oneCoboundarySubmodule (ρ.restrict H) ≤
      Submodule.comap (conjCocycleLinearMap ρ H g) (oneCoboundarySubmodule (ρ.restrict H)) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨ρ.act g m, Subtype.ext (conjCochain_coboundary ρ H g m).symm⟩
/-- Galois conjugation action of $g \in G$ on $H^1(H, M)$. -/
def conjH1 (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] (g : G) :
    CohomologyH1 (ρ.restrict H) →ₗ[R] CohomologyH1 (ρ.restrict H) :=
  Submodule.mapQ (oneCoboundarySubmodule (ρ.restrict H))
    (oneCoboundarySubmodule (ρ.restrict H))
    (conjCocycleLinearMap ρ H g) (oneCoboundary_le_comap_conjCocycle ρ H g)
@[scoped simp] theorem conjH1_mkH1 (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g : G) (c : oneCocycleSubmodule (ρ.restrict H)) :
    conjH1 ρ H g (mkH1 (ρ.restrict H) c) =
      mkH1 (ρ.restrict H) (conjCocycleLinearMap ρ H g c) := rfl
@[scoped simp] theorem conjH1_one (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (x : CohomologyH1 (ρ.restrict H)) : conjH1 ρ H 1 x = x := by
  obtain ⟨c, rfl⟩ := mkH1_surjective (ρ.restrict H) x
  rw [conjH1_mkH1]
  congr 1
  ext n
  simp [conjCochain]
theorem conjH1_mul (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g₁ g₂ : G) (x : CohomologyH1 (ρ.restrict H)) :
    conjH1 ρ H (g₁ * g₂) x = conjH1 ρ H g₁ (conjH1 ρ H g₂ x) := by
  obtain ⟨c, rfl⟩ := mkH1_surjective (ρ.restrict H) x
  rw [conjH1_mkH1, conjH1_mkH1, conjH1_mkH1]
  congr 1
  ext n
  exact congr_fun (conjCochain_mul ρ H g₁ g₂ c) n
/-- Left $R$-linear action of $G$ on $H^1(H, M)$ via Galois conjugation. -/
def conjActionH1 (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] :
    LinearGroupAction R G (CohomologyH1 (ρ.restrict H)) where
  act := conjH1 ρ H
  act_one' := conjH1_one ρ H
  act_mul' := conjH1_mul ρ H
@[scoped simp] theorem conjActionH1_act (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g : G) (x : CohomologyH1 (ρ.restrict H)) : (conjActionH1 ρ H).act g x = conjH1 ρ H g x := rfl
/-- Inner conjugation by $h_0 \in H$ changes an $H$-cocycle $c$ by the $H$-coboundary of
$c(h_0)$. -/
theorem conjCochain_sub_eq_coboundary_of_mem (ρ : LinearGroupAction R G M)
    (H : Subgroup G) [H.Normal] (h₀ : H) {c : H → M}
    (hc : IsOneCocycle (ρ.restrict H) c) (n : H) :
    conjCochain ρ H (h₀ : G) c n - c n = coboundaryLinearMap (ρ.restrict H) (c h₀) n := by
  have hid : h₀ * conjSubgroup H (h₀ : G) n = n * h₀ := by
    ext
    simp [mul_assoc]
  have hcoc : c (h₀ * conjSubgroup H (h₀ : G) n) = c (n * h₀) := congr_arg c hid
  rw [hc, hc, LinearGroupAction.restrict_act, LinearGroupAction.restrict_act] at hcoc
  exact sub_eq_sub_of_add_eq_add hcoc
/-- Every element $h_0 \in H$ acts as the identity on $H^1(H, M)$. -/
@[scoped simp] theorem conjH1_coe_eq_id (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (h₀ : H) (x : CohomologyH1 (ρ.restrict H)) : conjH1 ρ H (h₀ : G) x = x := by
  obtain ⟨c, rfl⟩ := mkH1_surjective (ρ.restrict H) x
  rw [conjH1_mkH1, mkH1_eq_mkH1_iff]
  exact ⟨(c : H → M) h₀, fun n ↦ conjCochain_sub_eq_coboundary_of_mem ρ H h₀ c.prop n⟩
/-- Monoid homomorphism $G \to \mathrm{End}_R(H^1(H, M))$ packaging `conjH1`. -/
def conjEndHom (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] :
    G →* Module.End R (CohomologyH1 (ρ.restrict H)) where
  toFun := conjH1 ρ H
  map_one' := LinearMap.ext (conjH1_one ρ H)
  map_mul' g₁ g₂ := LinearMap.ext (conjH1_mul ρ H g₁ g₂)
theorem le_ker_conjEndHom (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] :
    H ≤ (conjEndHom ρ H).ker := fun g hg ↦
  MonoidHom.mem_ker.mpr (LinearMap.ext (conjH1_coe_eq_id ρ H ⟨g, hg⟩))
/-- Quotient homomorphism $G / H \to \mathrm{End}_R(H^1(H, M))$ induced by Galois conjugation. -/
noncomputable def galoisEndHom (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] :
    G ⧸ H →* Module.End R (CohomologyH1 (ρ.restrict H)) :=
  QuotientGroup.lift H (conjEndHom ρ H) (le_ker_conjEndHom ρ H)
/-- The canonical $R$-linear Galois action of the quotient group $G / H$ on $H^1(H, M)$. -/
noncomputable def galoisActionH1 (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] :
    LinearGroupAction R (G ⧸ H) (CohomologyH1 (ρ.restrict H)) where
  act q := galoisEndHom ρ H q
  act_one' x := by
    change galoisEndHom ρ H 1 x = x
    rw [map_one]
    rfl
  act_mul' q₁ q₂ x := by
    change galoisEndHom ρ H (q₁ * q₂) x = galoisEndHom ρ H q₁ (galoisEndHom ρ H q₂ x)
    rw [map_mul]
    rfl
@[scoped simp]
theorem galoisActionH1_act_mk (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g : G) (x : CohomologyH1 (ρ.restrict H)) :
    (galoisActionH1 ρ H).act (g : G ⧸ H) x = conjH1 ρ H g x := by
  simp [galoisActionH1, galoisEndHom, conjEndHom]
/-- Galois conjugation of a restricted $G$-cocycle $C|_H$ by $g \in G$ differs from $C|_H$ by the
$H$-coboundary of $C(g)$. -/
theorem conjCochain_res_sub_eq_coboundary (ρ : LinearGroupAction R G M)
    (H : Subgroup G) [H.Normal] (g : G) {C : G → M}
    (hC : IsOneCocycle ρ C) (n : H) :
    conjCochain ρ H g (fun h : H ↦ C (h : G)) n - C (n : G) =
      coboundaryLinearMap (ρ.restrict H) (C g) n := by
  have hid : g * (conjSubgroup H g n : G) = (n : G) * g := by simp [← mul_assoc]
  have hcoc : C (g * (conjSubgroup H g n : G)) = C ((n : G) * g) := congr_arg C hid
  rw [hC, hC] at hcoc
  exact sub_eq_sub_of_add_eq_add hcoc
@[scoped simp] theorem conjH1_resH1 (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (g : G) (x : CohomologyH1 ρ) : conjH1 ρ H g (resH1 ρ H x) = resH1 ρ H x := by
  obtain ⟨C, rfl⟩ := mkH1_surjective ρ x
  rw [resH1_mkH1, conjH1_mkH1, mkH1_eq_mkH1_iff]
  exact ⟨(C : G → M) g, fun n ↦ conjCochain_res_sub_eq_coboundary ρ H g C.prop n⟩
/-- The image of `resH1 ρ H` lands inside the Galois-fixed submodule $H^1(H, M)^{G / H}$. -/
theorem resH1_mem_galoisFixed (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal]
    (x : CohomologyH1 ρ) : resH1 ρ H x ∈ (galoisActionH1 ρ H).fixedSubmodule := by
  rw [LinearGroupAction.mem_fixedSubmodule_iff]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [galoisActionH1_act_mk]
  exact conjH1_resH1 ρ H g x
/-- Restriction viewed as an $R$-linear map into Galois invariants:
$\mathrm{res}_{H \le G}^{\mathrm{Gal}} \colon H^1(G, M) \to H^1(H, M)^{G / H}$. -/
noncomputable def resToGaloisFixed (ρ : LinearGroupAction R G M) (H : Subgroup G) [H.Normal] :
    CohomologyH1 ρ →ₗ[R] (galoisActionH1 ρ H).fixedSubmodule :=
  LinearMap.codRestrict (galoisActionH1 ρ H).fixedSubmodule (resH1 ρ H)
    (resH1_mem_galoisFixed ρ H)
/-- **Landmark Theorem (e1)**: Cochain-level Galois Norm Formula for $H \trianglelefteq G$. -/
theorem corCochain_coe_eq_sum_conjCochain (ρ : LinearGroupAction R G M)
    {H : Subgroup G} [H.Normal] {ι : Type*} [Fintype ι]
    (T : FiniteCosetTransversal G H ι) (c : H → M) (n : H) :
    corCochain ρ T c (n : G) = ∑ i : ι, conjCochain ρ H (T.rep i) c n := by
  simp [corCochain, conjCochain]
/-- **Landmark Theorem (e2a)**: Cohomology-level Galois Norm Formula in terms of `conjH1`. -/
theorem resH1_corH1_eq_sum_conjH1 (ρ : LinearGroupAction R G M)
    {H : Subgroup G} [H.Normal] {ι : Type*} [Fintype ι]
    (T : FiniteCosetTransversal G H ι) (x : CohomologyH1 (ρ.restrict H)) :
    resH1 ρ H (corH1 ρ T x) = ∑ i : ι, conjH1 ρ H (T.rep i) x := by
  obtain ⟨c, rfl⟩ := mkH1_surjective (ρ.restrict H) x
  rw [corH1_mkH1, resH1_mkH1]
  simp_rw [conjH1_mkH1, ← map_sum]
  congr 1
  ext n
  simp [corCochain_coe_eq_sum_conjCochain, Finset.sum_apply]
/-- **Landmark Theorem (e2b)**: Cohomology-level Galois Norm Formula via `galoisActionH1`. -/
theorem resH1_corH1_eq_sum_galoisAction (ρ : LinearGroupAction R G M)
    {H : Subgroup G} [H.Normal] {ι : Type*} [Fintype ι]
    (T : FiniteCosetTransversal G H ι) (x : CohomologyH1 (ρ.restrict H)) :
    resH1 ρ H (corH1 ρ T x) = ∑ i : ι, (galoisActionH1 ρ H).act (T.rep i : G ⧸ H) x := by
  simp_rw [galoisActionH1_act_mk]
  exact resH1_corH1_eq_sum_conjH1 ρ T x
/-- **Landmark Theorem (e3)**: On $H^1(H, M)^{G / H}$, $\mathrm{res}_{H \le G} \circ \mathrm{cor}_T$
acts as multiplication by $|\iota|$. -/
theorem resH1_corH1_eq_card_smul_of_mem_galoisFixed (ρ : LinearGroupAction R G M)
    {H : Subgroup G} [H.Normal] {ι : Type*} [Fintype ι]
    (T : FiniteCosetTransversal G H ι) {x : CohomologyH1 (ρ.restrict H)}
    (hx : x ∈ (galoisActionH1 ρ H).fixedSubmodule) :
    resH1 ρ H (corH1 ρ T x) = (Fintype.card ι : R) • x := by
  rw [resH1_corH1_eq_sum_galoisAction ρ T x, Nat.cast_smul_eq_nsmul]
  have hfix : ∀ i : ι, (galoisActionH1 ρ H).act (T.rep i : G ⧸ H) x = x :=
    fun i ↦ hx (T.rep i : G ⧸ H)
  simp_rw [hfix]
  rw [Finset.sum_const, Finset.card_univ]
/-- **Landmark Theorem (e4)**: The **Galois Fixed-Point Isomorphism**
$H^1(G, M) \xrightarrow{\sim} H^1(H, M)^{G / H}$ when $|\iota| \cdot 1_R \in R^\times$. -/
noncomputable def galoisFixedIsoH1 (ρ : LinearGroupAction R G M)
    {H : Subgroup G} [H.Normal] {ι : Type*} [Fintype ι]
    (T : FiniteCosetTransversal G H ι) (hu : IsUnit (Fintype.card ι : R)) :
    CohomologyH1 ρ ≃ₗ[R] (galoisActionH1 ρ H).fixedSubmodule where
  toLinearMap := resToGaloisFixed ρ H
  invFun y := normalizedCorH1 ρ T hu y.val
  left_inv x := leftInverse_normalizedCorH1_resH1 ρ T hu x
  right_inv y := by
    apply Subtype.ext
    change resH1 ρ H (normalizedCorH1 ρ T hu y.val) = y.val
    rw [normalizedCorH1, LinearMap.smul_apply, map_smul,
      resH1_corH1_eq_card_smul_of_mem_galoisFixed ρ T y.prop, ← mul_smul, unit_inv_mul_val hu,
      one_smul]
/-- Prime-to-$p$ Galois Fixed-Point Isomorphism over `ZMod (p ^ m)` when $\gcd(|\iota|, p) = 1$. -/
noncomputable def galoisFixedIsoH1ZModPow {p m : ℕ} {N : Type*}
    [AddCommGroup N] [Module (ZMod (p ^ m)) N]
    (ρ : LinearGroupAction (ZMod (p ^ m)) G N)
    {H : Subgroup G} [H.Normal] {ι : Type*} [Fintype ι]
    (T : FiniteCosetTransversal G H ι) (hcop : (Fintype.card ι).Coprime p) :
    CohomologyH1 ρ ≃ₗ[ZMod (p ^ m)] (galoisActionH1 ρ H).fixedSubmodule :=
  galoisFixedIsoH1 ρ T (isUnit_card_zmod_pow_of_coprime hcop)

end NormalGaloisNormAndDescent

/-! ### Section 6: Concrete Arithmetic Ground Witnesses and Hypothesis Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Concrete `LinearGroupAction` producer on `Multiplicative ℤ` scaling an $R$-module $M$ by powers
$u^n$ of a unit $u \in R^\times$. -/
def unitPowerAction {R : Type*} [CommRing R] (u : Rˣ) (M : Type*)
    [AddCommGroup M] [Module R M] : LinearGroupAction R (Multiplicative ℤ) M where
  act g := ((u ^ Multiplicative.toAdd g : Rˣ) : R) • LinearMap.id
  act_one' _ := by simp
  act_mul' g₁ g₂ m := by
    rw [toAdd_mul, zpow_add, Units.val_mul, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]
@[scoped simp] theorem unitPowerAction_act {R : Type*} [CommRing R] (u : Rˣ) {M : Type*}
    [AddCommGroup M] [Module R M] (g : Multiplicative ℤ) (m : M) :
    (unitPowerAction u M).act g m = ((u ^ Multiplicative.toAdd g : Rˣ) : R) • m := rfl
/-- Concrete non-trivial `LinearGroupAction` producer #1: parity-sign action on `ZMod 9`. -/
def paritySignActionZMod9 : LinearGroupAction (ZMod 9) (Multiplicative ℤ) (ZMod 9) :=
  unitPowerAction (-1 : (ZMod 9)ˣ) (ZMod 9)
/-- `paritySignActionZMod9` acts non-trivially at the generator $1 \in \mathbb{Z}$. -/
theorem paritySignActionZMod9_nontrivial :
    paritySignActionZMod9.act (Multiplicative.ofAdd 1) (1 : ZMod 9) ≠ (1 : ZMod 9) := by
  change (((-1 : (ZMod 9)ˣ) ^ (1 : ℤ) : (ZMod 9)ˣ) : ZMod 9) • (1 : ZMod 9) ≠ 1
  decide
/-- Concrete non-trivial `LinearGroupAction` producer #2: parity-sign action on `ZMod 25`. -/
def paritySignActionZMod25 : LinearGroupAction (ZMod 25) (Multiplicative ℤ) (ZMod 25) :=
  unitPowerAction (-1 : (ZMod 25)ˣ) (ZMod 25)
/-- `paritySignActionZMod25` acts non-trivially at the generator $1 \in \mathbb{Z}$. -/
theorem paritySignActionZMod25_nontrivial :
    paritySignActionZMod25.act (Multiplicative.ofAdd 1) (1 : ZMod 25) ≠ (1 : ZMod 25) := by
  change (((-1 : (ZMod 25)ˣ) ^ (1 : ℤ) : (ZMod 25)ˣ) : ZMod 25) • (1 : ZMod 25) ≠ 1
  decide
/-- The index-$d$ subgroup $d\mathbb{Z} \le \mathbb{Z}$ inside `Multiplicative ℤ`. -/
def multiplesSubgroup (d : ℕ) : Subgroup (Multiplicative ℤ) :=
  ⟨⟨⟨{g : Multiplicative ℤ | (d : ℤ) ∣ Multiplicative.toAdd g}, fun {a b} ha hb ↦ by
    change (d : ℤ) ∣ Multiplicative.toAdd (a * b)
    rw [toAdd_mul]
    exact dvd_add ha hb⟩, by simp⟩, fun {a} ha ↦ by
    change (d : ℤ) ∣ Multiplicative.toAdd a⁻¹
    rw [toAdd_inv]
    exact dvd_neg.mpr ha⟩
@[scoped simp] theorem mem_multiplesSubgroup_iff (d : ℕ) (g : Multiplicative ℤ) :
    g ∈ multiplesSubgroup d ↔ (d : ℤ) ∣ Multiplicative.toAdd g := Iff.rfl
scoped instance instNormalMultiplesSubgroup (d : ℕ) : (multiplesSubgroup d).Normal where
  conj_mem n hn g := by
    rw [mem_multiplesSubgroup_iff, toAdd_mul, toAdd_mul, toAdd_inv]
    simpa [add_assoc] using hn
/-- Left-translation permutation $i \mapsto a + i$ on `ZMod d`. -/
def zmodAddLeftPerm (d : ℕ) (a : ZMod d) : Equiv.Perm (ZMod d) where
  toFun i := a + i
  invFun i := -a + i
  left_inv i := neg_add_cancel_left a i
  right_inv i := add_neg_cancel_left a i
/-- Concrete `FiniteCosetTransversal` family for $d\mathbb{Z} \le \mathbb{Z}$ indexed by `ZMod d`
using canonical representatives $\{0, 1, \dots, d - 1\}$. -/
def intMultiplesTransversal (d : ℕ) [NeZero d] :
    FiniteCosetTransversal (Multiplicative ℤ) (multiplesSubgroup d) (ZMod d) where
  rep i := Multiplicative.ofAdd (i.val : ℤ)
  perm g := zmodAddLeftPerm d (Int.cast (Multiplicative.toAdd g))
  factor g i :=
    ⟨Multiplicative.ofAdd
        (Multiplicative.toAdd g + (i.val : ℤ) -
          ((((Int.cast (Multiplicative.toAdd g) : ZMod d) + i).val : ℕ) : ℤ)),
      by
        rw [mem_multiplesSubgroup_iff, toAdd_ofAdd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]⟩
  mul_rep g i := by
    apply Multiplicative.toAdd.injective
    dsimp only [zmodAddLeftPerm, Equiv.coe_fn_mk]
    simp only [toAdd_mul, toAdd_ofAdd]
    ring
  rep_disjoint i j hmem := by
    rw [mem_multiplesSubgroup_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
    push_cast at hmem
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmem
    exact neg_add_eq_zero.mp hmem
  nonempty_index := ⟨0⟩
/-- Concrete transversal producer #1: index-$2$ subgroup $2\mathbb{Z} \le \mathbb{Z}$. -/
def indexTwoIntTransversal :
    FiniteCosetTransversal (Multiplicative ℤ) (multiplesSubgroup 2) (ZMod 2) :=
  intMultiplesTransversal 2
/-- Concrete transversal producer #2: index-$4$ subgroup $4\mathbb{Z} \le \mathbb{Z}$. -/
def indexFourIntTransversal :
    FiniteCosetTransversal (Multiplicative ℤ) (multiplesSubgroup 4) (ZMod 4) :=
  intMultiplesTransversal 4
/-- Shifted representative map $0 \mapsto 0$, $1 \mapsto 3$ on `ZMod 2`. -/
def shiftedTwoRepInt (i : ZMod 2) : ℤ := 3 * (i.val : ℤ)
theorem intCast_shiftedTwoRepInt (i : ZMod 2) : (shiftedTwoRepInt i : ZMod 2) = i := by
  rw [shiftedTwoRepInt]
  push_cast
  have h3 : (3 : ZMod 2) = 1 := rfl
  rw [ZMod.natCast_zmod_val, h3, one_mul]
/-- Concrete `FiniteCosetTransversal` producer #3: index-$2$ subgroup $2\mathbb{Z} \le \mathbb{Z}$
with shifted representatives $\{0, 3\}$. -/
def shiftedIndexTwoIntTransversal :
    FiniteCosetTransversal (Multiplicative ℤ) (multiplesSubgroup 2) (ZMod 2) where
  rep i := Multiplicative.ofAdd (shiftedTwoRepInt i)
  perm g := zmodAddLeftPerm 2 (Int.cast (Multiplicative.toAdd g))
  factor g i :=
    ⟨Multiplicative.ofAdd
        (Multiplicative.toAdd g + shiftedTwoRepInt i -
          shiftedTwoRepInt ((Int.cast (Multiplicative.toAdd g) : ZMod 2) + i)),
      by
        rw [mem_multiplesSubgroup_iff, toAdd_ofAdd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [intCast_shiftedTwoRepInt, intCast_shiftedTwoRepInt, sub_self]⟩
  mul_rep g i := by
    apply Multiplicative.toAdd.injective
    dsimp only [zmodAddLeftPerm, Equiv.coe_fn_mk]
    simp only [toAdd_mul, toAdd_ofAdd]
    ring
  rep_disjoint i j hmem := by
    rw [mem_multiplesSubgroup_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
    push_cast at hmem
    rw [intCast_shiftedTwoRepInt, intCast_shiftedTwoRepInt] at hmem
    exact neg_add_eq_zero.mp hmem
  nonempty_index := ⟨0⟩
theorem indexTwoIntTransversal_ne_shifted :
    indexTwoIntTransversal ≠ shiftedIndexTwoIntTransversal := by
  intro heq
  have hrep : Multiplicative.toAdd (indexTwoIntTransversal.rep 1) =
      Multiplicative.toAdd (shiftedIndexTwoIntTransversal.rep 1) :=
    congr_arg (fun T ↦ Multiplicative.toAdd (T.rep 1)) heq
  revert hrep
  decide
/-- Canonical additive-cast $1$-cocycle $n \mapsto (n : R)$ for `trivialAction`. -/
def intCastCocycle (R : Type*) [CommRing R] :
    oneCocycleSubmodule (trivialAction R (Multiplicative ℤ) R) where
  val g := Int.cast (Multiplicative.toAdd g)
  property g₁ g₂ := by
    change Int.cast (Multiplicative.toAdd (g₁ * g₂)) = _
    rw [toAdd_mul, Int.cast_add, trivialAction_act]
@[scoped simp] theorem coe_intCastCocycle_apply {R : Type*} [CommRing R] (g : Multiplicative ℤ) :
    (intCastCocycle R : Multiplicative ℤ → R) g = Int.cast (Multiplicative.toAdd g) := rfl
theorem mkH1_intCastCocycle_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    mkH1 (trivialAction R (Multiplicative ℤ) R) (intCastCocycle R) ≠ 0 := by
  rw [ne_eq, mkH1_eq_zero_iff]
  rintro ⟨m, hm⟩
  have h1 := hm (Multiplicative.ofAdd 1)
  rw [coe_intCastCocycle_apply, toAdd_ofAdd, Int.cast_one, trivialAction_act, sub_self] at h1
  exact one_ne_zero h1
/-- Explicit non-coboundary class in $H^1(\mathbb{Z}, \mathbb{Z}/9\mathbb{Z})$ ($p = 3$). -/
theorem mkH1_intCastCocycle_zmod9_ne_zero :
    mkH1 (trivialAction (ZMod 9) (Multiplicative ℤ) (ZMod 9))
      (intCastCocycle (ZMod 9)) ≠ 0 := by
  have : Fact (1 < 9) := ⟨by decide⟩
  exact mkH1_intCastCocycle_ne_zero (ZMod 9)
/-- Explicit non-coboundary class in $H^1(\mathbb{Z}, \mathbb{Z}/25\mathbb{Z})$ ($p = 5$). -/
theorem mkH1_intCastCocycle_zmod25_ne_zero :
    mkH1 (trivialAction (ZMod 25) (Multiplicative ℤ) (ZMod 25))
      (intCastCocycle (ZMod 25)) ≠ 0 := by
  have : Fact (1 < 25) := ⟨by decide⟩
  exact mkH1_intCastCocycle_ne_zero (ZMod 25)
/-- Concrete prime-to-$3$ Galois Fixed-Point Isomorphism for $2\mathbb{Z} \le \mathbb{Z}$ over
$\mathbb{Z}/9\mathbb{Z}$. -/
noncomputable def zmod9IndexTwoGaloisFixedIso :
    CohomologyH1 (trivialAction (ZMod 9) (Multiplicative ℤ) (ZMod 9)) ≃ₗ[ZMod 9]
      (galoisActionH1 (trivialAction (ZMod 9) (Multiplicative ℤ) (ZMod 9))
        (multiplesSubgroup 2)).fixedSubmodule :=
  galoisFixedIsoH1ZModPow (p := 3) (m := 2)
    (trivialAction (ZMod 9) (Multiplicative ℤ) (ZMod 9)) indexTwoIntTransversal (by
      rw [ZMod.card 2]
      decide)
/-- Concrete prime-to-$5$ Galois Fixed-Point Isomorphism for $4\mathbb{Z} \le \mathbb{Z}$ over
$\mathbb{Z}/25\mathbb{Z}$. -/
noncomputable def zmod25IndexFourGaloisFixedIso :
    CohomologyH1 (trivialAction (ZMod 25) (Multiplicative ℤ) (ZMod 25)) ≃ₗ[ZMod 25]
      (galoisActionH1 (trivialAction (ZMod 25) (Multiplicative ℤ) (ZMod 25))
        (multiplesSubgroup 4)).fixedSubmodule :=
  galoisFixedIsoH1ZModPow (p := 5) (m := 2)
    (trivialAction (ZMod 25) (Multiplicative ℤ) (ZMod 25)) indexFourIntTransversal (by
      rw [ZMod.card 4]
      decide)
theorem zmod9IndexTwoGaloisFixedIso_intCast_ne_zero :
    zmod9IndexTwoGaloisFixedIso
      (mkH1 (trivialAction (ZMod 9) (Multiplicative ℤ) (ZMod 9)) (intCastCocycle (ZMod 9))) ≠ 0 :=
  fun h ↦ mkH1_intCastCocycle_zmod9_ne_zero
    (zmod9IndexTwoGaloisFixedIso.injective (h.trans (map_zero zmod9IndexTwoGaloisFixedIso).symm))
theorem zmod25IndexFourGaloisFixedIso_intCast_ne_zero :
    zmod25IndexFourGaloisFixedIso
      (mkH1 (trivialAction (ZMod 25) (Multiplicative ℤ) (ZMod 25))
        (intCastCocycle (ZMod 25))) ≠ 0 :=
  fun h ↦ mkH1_intCastCocycle_zmod25_ne_zero
    (zmod25IndexFourGaloisFixedIso.injective
      (h.trans (map_zero zmod25IndexFourGaloisFixedIso).symm))
theorem paritySignActionZMod9_even_act (h : multiplesSubgroup 2) (m : ZMod 9) :
    (paritySignActionZMod9.restrict (multiplesSubgroup 2)).act h m = m := by
  obtain ⟨k, hk⟩ := h.prop
  have hsq : (-1 : (ZMod 9)ˣ) ^ (2 : ℤ) = 1 := by decide
  rw [LinearGroupAction.restrict_act, paritySignActionZMod9, unitPowerAction_act, hk]
  change (((-1 : (ZMod 9)ˣ) ^ ((2 : ℤ) * k) : (ZMod 9)ˣ) : ZMod 9) • m = m
  rw [zpow_mul, hsq, one_zpow, Units.val_one, one_smul]
/-- Explicit $1$-cocycle $2k \mapsto (k : \mathbb{Z}/9\mathbb{Z})$ on $2\mathbb{Z}$ for
`paritySignActionZMod9`. -/
def halfIntCocycleZMod9 :
    oneCocycleSubmodule (paritySignActionZMod9.restrict (multiplesSubgroup 2)) where
  val h := Int.cast (Multiplicative.toAdd h.val / 2)
  property h₁ h₂ := by
    rw [paritySignActionZMod9_even_act]
    obtain ⟨k₁, hk₁⟩ := h₁.prop
    obtain ⟨k₂, hk₂⟩ := h₂.prop
    change Multiplicative.toAdd h₁.val = 2 * k₁ at hk₁
    change Multiplicative.toAdd h₂.val = 2 * k₂ at hk₂
    have hmul : Multiplicative.toAdd (h₁ * h₂).val = 2 * (k₁ + k₂) := by
      change Multiplicative.toAdd (h₁.val * h₂.val) = 2 * (k₁ + k₂)
      rw [toAdd_mul, hk₁, hk₂]
      ring
    dsimp only
    rw [hmul, hk₁, hk₂, Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide), Int.cast_add]
/-- `halfIntCocycleZMod9` defines a nonzero class in $H^1(2\mathbb{Z}, \mathbb{Z}/9\mathbb{Z})$. -/
theorem mkH1_halfIntCocycleZMod9_ne_zero :
    mkH1 (paritySignActionZMod9.restrict (multiplesSubgroup 2)) halfIntCocycleZMod9 ≠ 0 := by
  rw [ne_eq, mkH1_eq_zero_iff]
  rintro ⟨m, hm⟩
  have h2 := hm ⟨Multiplicative.ofAdd 2, ⟨1, rfl⟩⟩
  rw [paritySignActionZMod9_even_act, sub_self] at h2
  have hval : (halfIntCocycleZMod9 : multiplesSubgroup 2 → ZMod 9)
      ⟨Multiplicative.ofAdd 2, ⟨1, rfl⟩⟩ ≠ 0 := by decide
  exact hval h2
/-- **Sharpness Counterexample (a)**: Failure of splitting and injectivity when $p \mid [G : H]$
($H = 3\mathbb{Z} \le \mathbb{Z}$, $R = M = \mathbb{Z}/3\mathbb{Z}$). -/
theorem sharpness_prime_dvd_index_mod_three :
    let ρ := trivialAction (ZMod 3) (Multiplicative ℤ) (ZMod 3)
    let T₃ := intMultiplesTransversal 3
    (corH1 ρ T₃).comp (resH1 ρ (multiplesSubgroup 3)) = 0 ∧
      ¬ Function.Injective (resH1 ρ (multiplesSubgroup 3)) ∧
      mkH1 ρ (intCastCocycle (ZMod 3)) ≠ 0 := by
  have : Fact (1 < 3) := ⟨by decide⟩
  let ρ := trivialAction (ZMod 3) (Multiplicative ℤ) (ZMod 3)
  refine ⟨?_, ?_, mkH1_intCastCocycle_ne_zero (ZMod 3)⟩
  · rw [corH1_comp_resH1, ZMod.card 3]
    have hzero : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [hzero, zero_smul]
  · intro hinj
    have hres0 : resH1 ρ (multiplesSubgroup 3) (mkH1 ρ (intCastCocycle (ZMod 3))) = 0 := by
      rw [resH1_mkH1, mkH1_eq_zero_iff]
      refine ⟨0, fun h ↦ ?_⟩
      dsimp only [ρ]
      simp only [coe_resCocycleLinearMap_apply, coe_intCastCocycle_apply,
        LinearGroupAction.restrict_act, trivialAction_act, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Multiplicative.toAdd h.val) 3).mpr h.prop
    rw [← map_zero (resH1 ρ (multiplesSubgroup 3))] at hres0
    exact mkH1_intCastCocycle_ne_zero (ZMod 3) (hinj hres0)
/-- **Sharpness Counterexample (b)**: Distinct transversals $T_2 \neq T'_2$ produce distinct raw
corestriction $1$-cocycles before quotienting by $1$-coboundaries, while agreeing in $H^1$. -/
theorem sharpness_corCochain_transversal_dependent :
    let ρH := paritySignActionZMod9.restrict (multiplesSubgroup 2)
    indexTwoIntTransversal ≠ shiftedIndexTwoIntTransversal ∧
      corCochain paritySignActionZMod9 indexTwoIntTransversal halfIntCocycleZMod9 ≠
        corCochain paritySignActionZMod9 shiftedIndexTwoIntTransversal halfIntCocycleZMod9 ∧
      corH1 paritySignActionZMod9 indexTwoIntTransversal (mkH1 ρH halfIntCocycleZMod9) =
        corH1 paritySignActionZMod9 shiftedIndexTwoIntTransversal
          (mkH1 ρH halfIntCocycleZMod9) := by
  refine ⟨indexTwoIntTransversal_ne_shifted, ?_, ?_⟩
  · intro heq
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      match i with
      | ⟨0, _⟩ => left
                  rfl
      | ⟨1, _⟩ => right
                  rfl
    have hsum : ∀ f : ZMod 2 → ZMod 9, (∑ i : ZMod 2, f i) = f 0 + f 1 := fun f ↦ by
      change Finset.sum Finset.univ f = f 0 + f 1
      rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h1 := congr_fun heq (Multiplicative.ofAdd 1)
    rw [corCochain, corCochain, hsum, hsum] at h1
    revert h1
    decide
  · rw [corH1_indep_transversal paritySignActionZMod9
      shiftedIndexTwoIntTransversal indexTwoIntTransversal]

end ConcreteWitnessesAndSharpness

end NumberTheory.AlgebraicKTheory.CorestrictionNormTransfer
