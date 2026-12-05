module

public import PaperLib.Algebra.Lie.Coalgebra
public import PaperLib.Algebra.Lie.OuterAction
public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.Cohomology.LowDegree
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.Algebra.Lie.Prod
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Whitehead

/-!
# Lie Bialgebras, Exterior-Square Representations, and Coboundary Criteria

This module develops Lie bialgebras over a commutative ring `R`, building directly on
`LieCoalgebra`, `exteriorPower.lieMap`, and `TauCeti.LieModule.Cohomology.firstCohomology`:
the canonical `L`-module action on `⋀[R]^d M`, symmetric/skew-symmetric submodules of `M ⊗[R] M`
and the equivariant isomorphism `⋀[R]^2 M ≃ₗ⁅R,L⁆ skewSubmodule R L M` when `2` is invertible,
the cohomology splitting embedding `H¹(L, ⋀² M)` onto the `-1`-eigenspace of the swap involution
on `H¹(L, M ⊗ M)`, Lie bialgebras (`LieBialgebra`), coboundary Lie bialgebras
(`LieBialgebra.IsCoboundary`), cohomological vanishing criteria (including Drinfeld's theorem for
semisimple Lie algebras via Whitehead's first lemma), the co-Jacobi skew `1`-cocycle constructor,
and concrete coboundary and non-coboundary witnesses over arbitrary `[Nontrivial R]`.

## Main declarations

* `exteriorPower.instLieRingModule`, `exteriorPower.instLieModule`, `exteriorPower.lie_ιMulti_two`
* `TensorProduct.LieModule.symmSubmodule`, `TensorProduct.LieModule.skewSubmodule`,
  `TensorProduct.LieModule.altIncl`, `TensorProduct.LieModule.altToSkew`,
  `TensorProduct.LieModule.altProj`, `TensorProduct.LieModule.exteriorSquareEquivSkewSubmodule`,
  `TensorProduct.LieModule.tensorEquivSymmProdSkew`,
  `TensorProduct.LieModule.tensorEquivSymmProdExteriorSquare`
* `TensorProduct.LieModule.swapFirstCohomology`, `TensorProduct.LieModule.firstCohomologyAltIncl`,
  `TensorProduct.LieModule.firstCohomologyAltProj`,
  `TensorProduct.LieModule.range_firstCohomologyAltIncl`,
  `TensorProduct.LieModule.subsingleton_firstCohomology_exteriorSquare_of_tensor`,
  `TensorProduct.LieModule.firstCohomologyExteriorSquareEquivNegOneEigenspace`
* `LieBialgebra`, `LieBialgebra.cobracketOneCocycle`, `LieBialgebra.cobracketSkewOneCocycle`,
  `LieBialgebra.cobracketExteriorOneCocycle`, `LieBialgebra.IsCoboundary`,
  `LieBialgebra.isCoboundary_iff_exists_tensor`, `LieBialgebra.isCoboundary_iff_exists_exterior`,
  `LieBialgebra.isCoboundary_iff_firstCohomologyMk_eq_zero`,
  `LieBialgebra.isCoboundary_of_subsingleton_firstCohomology_exteriorSquare`,
  `LieBialgebra.isCoboundary_of_isKilling`, `LieBialgebra.lieCoalgebraOfSkewOneCocycle`,
  `LieBialgebra.ofSkewOneCocycle`, `LieBialgebra.isCoboundary_ofSkewOneCocycle_iff`
* `LieBialgebra.ofZero_lieBialgebra`, `LieBialgebra.isCoboundary_ofZero`,
  `LieBialgebra.abelianPairLieCoalgebra`, `LieBialgebra.abelianPair_lieBialgebra`,
  `LieBialgebra.not_isCoboundary_abelianPair`, `LieBialgebra.affineLineCoboundaryLieCoalgebra`,
  `LieBialgebra.isCoboundary_affineLineCoboundary`, `LieBialgebra.affineLineDual_lieBialgebra`,
  `LieBialgebra.not_isCoboundary_affineLineDual`.
-/

public section

universe u v w

open scoped TensorProduct

/-! ### 1. Exterior-power Lie module action -/

namespace exteriorPower

attribute [local instance 100] LieRing.ofAssociativeRing

section LieAction

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Canonical `LieRingModule` action of `L` on the `d`-th exterior power `⋀[R]^d M`, induced by
composing `exteriorPower.lieMap d` with `LieModule.toEnd R L M`. -/
noncomputable instance instLieRingModule {d : ℕ} : LieRingModule L (⋀[R]^d M) :=
  LieRingModule.compLieHom (⋀[R]^d M) ((lieMap d).comp (LieModule.toEnd R L M))

/-- Canonical `LieModule` action of `L` on the `d`-th exterior power `⋀[R]^d M`. -/
instance instLieModule {d : ℕ} : LieModule R L (⋀[R]^d M) :=
  LieModule.compLieHom (⋀[R]^d M) ((lieMap d).comp (LieModule.toEnd R L M))

/-- Definitional expansion of the Lie bracket action on `⋀[R]^d M` via `exteriorPower.lieMap`. -/
theorem lie_def {d : ℕ} (x : L) (ω : ⋀[R]^d M) :
    ⁅x, ω⁆ = lieMap d (LieModule.toEnd R L M x) ω := by rfl

@[simp] theorem lie_ιMulti {d : ℕ} (x : L) (v : Fin d → M) :
    ⁅x, ιMulti R d v⁆ = ∑ i : Fin d, ιMulti R d (Function.update v i ⁅x, v i⁆) := by
  rw [lie_def, lieMap_apply_ιMulti]; rfl

/-- On decomposable two-vectors, `L` acts by the derivation rule
`⁅x, u ∧ v⁆ = ⁅x, u⁆ ∧ v + u ∧ ⁅x, v⁆`. -/
theorem lie_ιMulti_two (x : L) (u v : M) :
    ⁅x, ιMulti R 2 ![u, v]⁆ = ιMulti R 2 ![⁅x, u⁆, v] + ιMulti R 2 ![u, ⁅x, v⁆] := by
  rw [lie_def, lieMap_two_apply_ιMulti]; rfl

/-- The Lie action on exterior powers satisfies the Leibniz rule for the wedge product. -/
theorem lie_wedge {k l : ℕ} (x : L) (a : ⋀[R]^k M) (b : ⋀[R]^l M) :
    ⁅x, wedge R M k l a b⁆ = wedge R M k l ⁅x, a⁆ b + wedge R M k l a ⁅x, b⁆ :=
  lieMap_wedge (LieModule.toEnd R L M x) a b

/-- A trivial `L`-module induces the trivial `L`-action on every exterior power `⋀[R]^d M`. -/
instance instIsTrivial [LieModule.IsTrivial L M] {d : ℕ} : LieModule.IsTrivial L (⋀[R]^d M) where
  trivial x ω := by
    have h0 : LieModule.toEnd R L M x = 0 := LinearMap.ext fun m ↦ trivial_lie_zero L M x m
    rw [lie_def, h0, map_zero, LinearMap.zero_apply]

end LieAction

end exteriorPower

/-! ### 2. Symmetric and skew-symmetric submodules of `M ⊗[R] M` and exterior square equivalence -/

namespace TensorProduct.LieModule

open TauCeti.LieModule.Cohomology

section AuxHelpers

variable {R : Type u} {M : Type w} [CommRing R] [AddCommGroup M] [Module R M]

private theorem update_pair_zero {α : Type*} (u u' v : α) :
    Function.update ![u, v] 0 u' = ![u', v] := by ext i; fin_cases i <;> rfl

private theorem update_pair_one {α : Type*} (u v v' : α) :
    Function.update ![u, v] 1 v' = ![u, v'] := by ext i; fin_cases i <;> rfl

private theorem ιMulti_two_swap (u v : M) :
    exteriorPower.ιMulti R 2 ![v, u] = -exteriorPower.ιMulti R 2 ![u, v] := by
  have hswap : ![v, u] = ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 := by ext i; fin_cases i <;> rfl
  rw [hswap, AlternatingMap.map_swap _ _ (by decide)]

private theorem invOf_two_smul_add_self [Invertible (2 : R)] {N : Type*}
    [AddCommGroup N] [Module R N] (n : N) : ⅟(2 : R) • (n + n) = n := by
  rw [← two_smul R, smul_smul, invOf_mul_self, one_smul]

variable (R M)

private def altPair : M [⋀^Fin 2]→ₗ[R] (M ⊗[R] M) where
  toFun v := v 0 ⊗ₜ[R] v 1 - v 1 ⊗ₜ[R] v 0
  map_update_add' v i x y := by
    fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel
  map_update_smul' v i r x := by
    fin_cases i <;> simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change v 0 = v 1 at h; rw [h, sub_self]
    · change v 1 = v 0 at h; rw [h, sub_self]
    · exact absurd rfl hij

private noncomputable def altProjBilin [Invertible (2 : R)] : M →ₗ[R] M →ₗ[R] (⋀[R]^2 M) :=
  LinearMap.mk₂ R (fun u v ↦ ⅟(2 : R) • exteriorPower.ιMulti R 2 ![u, v])
    (fun u₁ u₂ v ↦ by
      have h := (exteriorPower.ιMulti R 2).map_update_add ![u₁, v] 0 u₁ u₂
      simp only [update_pair_zero] at h; rw [h, smul_add])
    (fun r u v ↦ by
      have h := (exteriorPower.ιMulti R 2).map_update_smul ![u, v] 0 r u
      simp only [update_pair_zero] at h; rw [h, smul_comm])
    (fun u v₁ v₂ ↦ by
      have h := (exteriorPower.ιMulti R 2).map_update_add ![u, v₁] 1 v₁ v₂
      simp only [update_pair_one] at h; rw [h, smul_add])
    (fun r u v ↦ by
      have h := (exteriorPower.ιMulti R 2).map_update_smul ![u, v] 1 r v
      simp only [update_pair_one] at h; rw [h, smul_comm])

end AuxHelpers

section SymmSkew

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The tensor-flip equivalence `TensorProduct.comm R M N` commutes with the Lie module action. -/
theorem comm_lie {N : Type*} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (x : L) (t : M ⊗[R] N) :
    TensorProduct.comm R M N ⁅x, t⁆ = ⁅x, TensorProduct.comm R M N t⁆ := by
  induction t using TensorProduct.inductionOn with
  | tmul m n => simp only [lie_tmul_right, map_add, TensorProduct.comm_tmul, add_comm]
  | add t₁ t₂ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂]

variable (R L M)

private def swapHom : (M ⊗[R] M) →ₗ⁅R,L⁆ (M ⊗[R] M) where
  __ := (TensorProduct.comm R M M).toLinearMap
  map_lie' {x t} := comm_lie x t

/-- The symmetric Lie submodule `{ t ∈ M ⊗[R] M | τ(t) = t }` of `M ⊗[R] M`. -/
def symmSubmodule : LieSubmodule R L (M ⊗[R] M) where
  __ := LinearMap.ker ((TensorProduct.comm R M M).toLinearMap - LinearMap.id)
  lie_mem {x t} ht := by
    change TensorProduct.comm R M M t - t = 0 at ht
    change TensorProduct.comm R M M ⁅x, t⁆ - ⁅x, t⁆ = 0
    rw [comm_lie, sub_eq_zero.mp ht, sub_self]

/-- The skew-symmetric Lie submodule `{ t ∈ M ⊗[R] M | τ(t) = -t }` of `M ⊗[R] M`. -/
def skewSubmodule : LieSubmodule R L (M ⊗[R] M) where
  __ := LinearMap.ker ((TensorProduct.comm R M M).toLinearMap + LinearMap.id)
  lie_mem {x t} ht := by
    change TensorProduct.comm R M M t + t = 0 at ht
    change TensorProduct.comm R M M ⁅x, t⁆ + ⁅x, t⁆ = 0
    rw [comm_lie, eq_neg_of_add_eq_zero_left ht, lie_neg, neg_add_cancel]

variable {R L M}

theorem symmSubmodule_toSubmodule :
    (symmSubmodule R L M : Submodule R (M ⊗[R] M)) =
      LinearMap.ker ((TensorProduct.comm R M M).toLinearMap - LinearMap.id) := by rfl

theorem skewSubmodule_toSubmodule :
    (skewSubmodule R L M : Submodule R (M ⊗[R] M)) =
      LinearMap.ker ((TensorProduct.comm R M M).toLinearMap + LinearMap.id) := by rfl

@[simp, grind =] theorem mem_symmSubmodule {t : M ⊗[R] M} :
    t ∈ symmSubmodule R L M ↔ TensorProduct.comm R M M t = t := sub_eq_zero

@[simp, grind =] theorem mem_skewSubmodule {t : M ⊗[R] M} :
    t ∈ skewSubmodule R L M ↔ TensorProduct.comm R M M t = -t := add_eq_zero_iff_eq_neg

theorem comm_coe_symm (s : symmSubmodule R L M) :
    TensorProduct.comm R M M (s : M ⊗[R] M) = s := mem_symmSubmodule.mp s.2

theorem comm_coe_skew (s : skewSubmodule R L M) :
    TensorProduct.comm R M M (s : M ⊗[R] M) = -(s : M ⊗[R] M) := mem_skewSubmodule.mp s.2

theorem tmul_add_tmul_mem_symmSubmodule (u v : M) :
    u ⊗ₜ[R] v + v ⊗ₜ[R] u ∈ symmSubmodule R L M := by
  rw [mem_symmSubmodule, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul, add_comm]

theorem tmul_sub_tmul_mem_skewSubmodule (u v : M) :
    u ⊗ₜ[R] v - v ⊗ₜ[R] u ∈ skewSubmodule R L M := by
  rw [mem_skewSubmodule, map_sub, TensorProduct.comm_tmul, TensorProduct.comm_tmul]; abel

variable (R L M)

/-- The `L`-equivariant antisymmetrization map `⋀[R]^2 M →ₗ⁅R,L⁆ M ⊗[R] M`, sending
`ιMulti R 2 ![u, v]` to `u ⊗ₜ[R] v - v ⊗ₜ[R] u`. -/
noncomputable def altIncl : (⋀[R]^2 M) →ₗ⁅R,L⁆ (M ⊗[R] M) where
  __ := exteriorPower.alternatingMapLinearEquiv (altPair R M)
  map_lie' {x ω} := by
    have heq :
        exteriorPower.alternatingMapLinearEquiv (altPair R M) ∘ₗ
          _root_.LieModule.toEnd R L (⋀[R]^2 M) x =
        _root_.LieModule.toEnd R L (M ⊗[R] M) x ∘ₗ
          exteriorPower.alternatingMapLinearEquiv (altPair R M) := by
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
      have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv]
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        _root_.LieModule.toEnd_apply_apply, exteriorPower.lie_ιMulti_two, map_add,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, altPair, AlternatingMap.coe_mk,
        MultilinearMap.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, lie_sub, lie_tmul_right]
      abel
    exact LinearMap.congr_fun heq ω

variable {R L M}

@[simp, grind =] theorem altIncl_ιMulti (v : Fin 2 → M) :
    altIncl R L M (exteriorPower.ιMulti R 2 v) = v 0 ⊗ₜ[R] v 1 - v 1 ⊗ₜ[R] v 0 :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (altPair R M) v

theorem altIncl_ιMulti_two (u v : M) :
    altIncl R L M (exteriorPower.ιMulti R 2 ![u, v]) = u ⊗ₜ[R] v - v ⊗ₜ[R] u :=
  altIncl_ιMulti ![u, v]

/-- Antisymmetrization lands in the `-1`-eigenspace of `TensorProduct.comm`. -/
theorem comm_altIncl (ω : ⋀[R]^2 M) :
    TensorProduct.comm R M M (altIncl R L M ω) = -altIncl R L M ω := by
  have heq :
      (TensorProduct.comm R M M).toLinearMap ∘ₗ (altIncl R L M).toLinearMap =
        -(altIncl R L M).toLinearMap := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LieModuleHom.coe_toLinearMap, LinearEquiv.coe_toLinearMap, altIncl_ιMulti, map_sub,
      TensorProduct.comm_tmul]
    abel
  exact LinearMap.congr_fun heq ω

theorem altIncl_mem_skewSubmodule (ω : ⋀[R]^2 M) : altIncl R L M ω ∈ skewSubmodule R L M :=
  mem_skewSubmodule.mpr (comm_altIncl ω)

variable (R L M)

/-- The `L`-equivariant antisymmetrization map `⋀[R]^2 M →ₗ⁅R,L⁆ skewSubmodule R L M`,
obtained by restricting the codomain of `altIncl` to `skewSubmodule R L M`. -/
noncomputable def altToSkew : (⋀[R]^2 M) →ₗ⁅R,L⁆ skewSubmodule R L M where
  __ := (altIncl R L M).toLinearMap.codRestrict (skewSubmodule R L M).toSubmodule
    altIncl_mem_skewSubmodule
  map_lie' {x ω} := Subtype.ext (LieModuleHom.map_lie (altIncl R L M) x ω)

variable {R L M}

@[simp, grind =] theorem coe_altToSkew (ω : ⋀[R]^2 M) :
    (altToSkew R L M ω : M ⊗[R] M) = altIncl R L M ω := by rfl

theorem incl_comp_altToSkew :
    (skewSubmodule R L M).incl.comp (altToSkew R L M) = altIncl R L M := by ext ω; rfl

section InvertibleTwo

variable [Invertible (2 : R)]

variable (R L M)

/-- When `2` is invertible in `R`, the `L`-equivariant projection `M ⊗[R] M →ₗ⁅R,L⁆ ⋀[R]^2 M`
sending `u ⊗ₜ[R] v` to `⅟2 • ιMulti R 2 ![u, v]`. -/
noncomputable def altProj : (M ⊗[R] M) →ₗ⁅R,L⁆ (⋀[R]^2 M) where
  __ := TensorProduct.lift (altProjBilin R M)
  map_lie' {x t} := by
    let f : M ⊗[R] M →ₗ[R] (⋀[R]^2 M) := TensorProduct.lift (altProjBilin R M)
    change f ⁅x, t⁆ = ⁅x, f t⁆
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      rw [lie_tmul_right, map_add]
      change ⅟(2 : R) • exteriorPower.ιMulti R 2 ![⁅x, u⁆, v] +
          ⅟(2 : R) • exteriorPower.ιMulti R 2 ![u, ⁅x, v⁆] =
        ⁅x, ⅟(2 : R) • exteriorPower.ιMulti R 2 ![u, v]⁆
      rw [lie_smul, exteriorPower.lie_ιMulti_two, smul_add]
    | add t₁ t₂ h₁ h₂ => rw [lie_add, map_add, h₁, h₂, map_add, lie_add]

variable {R L M}

@[simp, grind =] theorem altProj_tmul (u v : M) :
    altProj R L M (u ⊗ₜ[R] v) = ⅟(2 : R) • exteriorPower.ιMulti R 2 ![u, v] := by rfl

theorem altProj_comm (t : M ⊗[R] M) :
    altProj R L M (TensorProduct.comm R M M t) = -altProj R L M t := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => rw [TensorProduct.comm_tmul, altProj_tmul, altProj_tmul, ιMulti_two_swap, smul_neg]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add, neg_add]

theorem altProj_eq_zero_of_mem_symm {t : M ⊗[R] M} (ht : t ∈ symmSubmodule R L M) :
    altProj R L M t = 0 := by
  have h := altProj_comm (R := R) (L := L) (M := M) t
  rw [mem_symmSubmodule.mp ht] at h
  have h2 : (2 : R) • altProj R L M t = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  rw [← one_smul R (altProj R L M t), ← invOf_mul_self (2 : R), mul_smul, h2, smul_zero]

/-- `altProj` is a left inverse to `altIncl` as `L`-module homomorphisms. -/
theorem altProj_comp_altIncl :
    (altProj R L M).comp (altIncl R L M) = LieModuleHom.id := by
  have heq : (altProj R L M).toLinearMap ∘ₗ (altIncl R L M).toLinearMap = LinearMap.id := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LieModuleHom.coe_toLinearMap, LinearMap.id_apply, altIncl_ιMulti, map_sub, altProj_tmul,
      ιMulti_two_swap, smul_neg, sub_neg_eq_add, hv, ← add_smul, ← two_mul, mul_invOf_self,
      one_smul]
  exact LieModuleHom.ext fun ω ↦ LinearMap.congr_fun heq ω

@[simp] theorem altProj_altIncl (ω : ⋀[R]^2 M) :
    altProj R L M (altIncl R L M ω) = ω :=
  DFunLike.congr_fun (altProj_comp_altIncl (R := R) (L := L) (M := M)) ω

theorem altIncl_injective : Function.Injective (altIncl R L M) :=
  Function.LeftInverse.injective (altProj_altIncl (R := R) (L := L) (M := M))

/-- The composite `altIncl ∘ altProj` is the antisymmetrization idempotent `t ↦ ⅟2 • (t - τ(t))`. -/
theorem altIncl_altProj (t : M ⊗[R] M) :
    altIncl R L M (altProj R L M t) = ⅟(2 : R) • (t - TensorProduct.comm R M M t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u v => rw [altProj_tmul, map_smul, altIncl_ιMulti_two, TensorProduct.comm_tmul]
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add, ← smul_add]; congr 1; abel

variable (R L M)

/-- The `L`-equivariant symmetric projection `t ↦ ⅟2 • (t + τ(t))` onto `symmSubmodule R L M`. -/
def symmProj : (M ⊗[R] M) →ₗ⁅R,L⁆ symmSubmodule R L M where
  __ := (⅟(2 : R) • (LinearMap.id + (TensorProduct.comm R M M).toLinearMap)).codRestrict
    (symmSubmodule R L M).toSubmodule fun t ↦ by
      rw [LieSubmodule.mem_toSubmodule, mem_symmSubmodule]
      change TensorProduct.comm R M M (⅟(2 : R) • (t + TensorProduct.comm R M M t)) =
        ⅟(2 : R) • (t + TensorProduct.comm R M M t)
      rw [map_smul, map_add, TensorProduct.comm_comm, add_comm]
  map_lie' {x t} := Subtype.ext (by
    change ⅟(2 : R) • (⁅x, t⁆ + TensorProduct.comm R M M ⁅x, t⁆) =
      ⁅x, ⅟(2 : R) • (t + TensorProduct.comm R M M t)⁆
    rw [comm_lie, lie_smul, lie_add])

/-- The `L`-equivariant skew-symmetric projection `t ↦ ⅟2 • (t - τ(t))` onto
`skewSubmodule R L M`. -/
def skewProj : (M ⊗[R] M) →ₗ⁅R,L⁆ skewSubmodule R L M where
  __ := (⅟(2 : R) • (LinearMap.id - (TensorProduct.comm R M M).toLinearMap)).codRestrict
    (skewSubmodule R L M).toSubmodule fun t ↦ by
      rw [LieSubmodule.mem_toSubmodule, mem_skewSubmodule]
      change TensorProduct.comm R M M (⅟(2 : R) • (t - TensorProduct.comm R M M t)) =
        -(⅟(2 : R) • (t - TensorProduct.comm R M M t))
      rw [map_smul, map_sub, TensorProduct.comm_comm, ← smul_neg, neg_sub]
  map_lie' {x t} := Subtype.ext (by
    change ⅟(2 : R) • (⁅x, t⁆ - TensorProduct.comm R M M ⁅x, t⁆) =
      ⁅x, ⅟(2 : R) • (t - TensorProduct.comm R M M t)⁆
    rw [comm_lie, lie_smul, lie_sub])

variable {R L M}

@[simp, grind =] theorem coe_symmProj (t : M ⊗[R] M) :
    (symmProj R L M t : M ⊗[R] M) = ⅟(2 : R) • (t + TensorProduct.comm R M M t) := by
  change (⅟(2 : R) • (LinearMap.id (R := R) (M := M ⊗[R] M) +
    (TensorProduct.comm R M M).toLinearMap)) t = _
  simp [LinearMap.smul_apply, LinearMap.add_apply]

@[simp, grind =] theorem coe_skewProj (t : M ⊗[R] M) :
    (skewProj R L M t : M ⊗[R] M) = ⅟(2 : R) • (t - TensorProduct.comm R M M t) := by
  change (⅟(2 : R) • (LinearMap.id (R := R) (M := M ⊗[R] M) -
    (TensorProduct.comm R M M).toLinearMap)) t = _
  simp [LinearMap.smul_apply, LinearMap.sub_apply]

@[simp] theorem symmProj_coe (s : symmSubmodule R L M) : symmProj R L M (s : M ⊗[R] M) = s :=
  Subtype.ext (by rw [coe_symmProj, comm_coe_symm, invOf_two_smul_add_self])

@[simp] theorem symmProj_coe_skew (a : skewSubmodule R L M) :
    symmProj R L M (a : M ⊗[R] M) = 0 :=
  Subtype.ext (by rw [coe_symmProj, comm_coe_skew, add_neg_cancel, smul_zero]; rfl)

@[simp] theorem skewProj_coe (a : skewSubmodule R L M) : skewProj R L M (a : M ⊗[R] M) = a :=
  Subtype.ext (by rw [coe_skewProj, comm_coe_skew, sub_neg_eq_add, invOf_two_smul_add_self])

@[simp] theorem skewProj_coe_symm (s : symmSubmodule R L M) :
    skewProj R L M (s : M ⊗[R] M) = 0 :=
  Subtype.ext (by rw [coe_skewProj, comm_coe_symm, sub_self, smul_zero]; rfl)

variable (R L M)

/-- When `2` is invertible in `R`, antisymmetrization gives an `L`-module equivalence
`⋀[R]^2 M ≃ₗ⁅R,L⁆ skewSubmodule R L M`. -/
noncomputable def exteriorSquareEquivSkewSubmodule :
    (⋀[R]^2 M) ≃ₗ⁅R,L⁆ skewSubmodule R L M where
  __ := altToSkew R L M
  invFun s := altProj R L M (s : M ⊗[R] M)
  left_inv ω := altProj_altIncl ω
  right_inv s := Subtype.ext (by
    change altIncl R L M (altProj R L M (s : M ⊗[R] M)) = (s : M ⊗[R] M)
    rw [altIncl_altProj, comm_coe_skew, sub_neg_eq_add, invOf_two_smul_add_self])

/-- When `2` is invertible in `R`, `M ⊗[R] M` splits `L`-equivariantly as the product of its
symmetric and skew-symmetric Lie submodules. -/
def tensorEquivSymmProdSkew :
    (M ⊗[R] M) ≃ₗ⁅R,L⁆ (symmSubmodule R L M × skewSubmodule R L M) where
  toFun t := (symmProj R L M t, skewProj R L M t)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)
  map_lie' {x t} := Prod.ext (LieModuleHom.map_lie _ x t) (LieModuleHom.map_lie _ x t)
  invFun p := (p.1 : M ⊗[R] M) + (p.2 : M ⊗[R] M)
  left_inv t := by
    dsimp only
    rw [coe_symmProj, coe_skewProj, ← smul_add, add_add_sub_cancel, invOf_two_smul_add_self]
  right_inv p := Prod.ext (by simp) (by simp)

/-- When `2` is invertible in `R`, `M ⊗[R] M` splits `L`-equivariantly as
`symmSubmodule R L M × (⋀[R]^2 M)`. -/
noncomputable def tensorEquivSymmProdExteriorSquare :
    (M ⊗[R] M) ≃ₗ⁅R,L⁆ (symmSubmodule R L M × (⋀[R]^2 M)) where
  toFun t := (symmProj R L M t, altProj R L M t)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)
  map_lie' {x t} := Prod.ext (LieModuleHom.map_lie _ x t) (LieModuleHom.map_lie _ x t)
  invFun p := (p.1 : M ⊗[R] M) + altIncl R L M p.2
  left_inv t := by
    dsimp only
    rw [coe_symmProj, altIncl_altProj, ← smul_add, add_add_sub_cancel, invOf_two_smul_add_self]
  right_inv p := Prod.ext
    (by
      change symmProj R L M ((p.1 : M ⊗[R] M) + altIncl R L M p.2) = p.1
      rw [map_add, symmProj_coe, ← coe_altToSkew, symmProj_coe_skew, add_zero])
    (by
      change altProj R L M ((p.1 : M ⊗[R] M) + altIncl R L M p.2) = p.2
      rw [map_add, altProj_eq_zero_of_mem_symm p.1.2, altProj_altIncl, zero_add])

variable {R L M}

@[simp, grind =] theorem exteriorSquareEquivSkewSubmodule_apply (ω : ⋀[R]^2 M) :
    exteriorSquareEquivSkewSubmodule R L M ω = altToSkew R L M ω := by rfl

@[simp, grind =] theorem exteriorSquareEquivSkewSubmodule_symm_apply (s : skewSubmodule R L M) :
    (exteriorSquareEquivSkewSubmodule R L M).symm s = altProj R L M (s : M ⊗[R] M) := by rfl

@[simp, grind =] theorem tensorEquivSymmProdSkew_apply (t : M ⊗[R] M) :
    tensorEquivSymmProdSkew R L M t = (symmProj R L M t, skewProj R L M t) := by rfl

@[simp, grind =] theorem tensorEquivSymmProdSkew_symm_apply
    (p : symmSubmodule R L M × skewSubmodule R L M) :
    (tensorEquivSymmProdSkew R L M).symm p = (p.1 : M ⊗[R] M) + (p.2 : M ⊗[R] M) := by rfl

@[simp, grind =] theorem tensorEquivSymmProdExteriorSquare_apply (t : M ⊗[R] M) :
    tensorEquivSymmProdExteriorSquare R L M t = (symmProj R L M t, altProj R L M t) := by rfl

@[simp, grind =] theorem tensorEquivSymmProdExteriorSquare_symm_apply
    (p : symmSubmodule R L M × (⋀[R]^2 M)) :
    (tensorEquivSymmProdExteriorSquare R L M).symm p = (p.1 : M ⊗[R] M) + altIncl R L M p.2 := by
  rfl

end InvertibleTwo

end SymmSkew

/-! ### 3. Swap involution and cohomology splitting on `H¹(L, ⋀² M)` -/

section CohomologySplitting

variable {R : Type u} {L : Type v} {M : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

private def pushOneCocycle {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁] [LieRingModule L N₁]
    [LieModule R L N₁] [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂] [LieModule R L N₂]
    (g : N₁ →ₗ⁅R,L⁆ N₂) : oneCocycle R L N₁ →ₗ[R] oneCocycle R L N₂ where
  toFun φ := ⟨(g : N₁ →ₗ[R] N₂).comp φ.1, (mem_oneCocycle_iff (R := R) (L := L) (M := N₂)).mpr
    fun x y ↦ by
      simp only [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, oneCocycle_apply_lie,
        map_sub, LieModuleHom.map_lie]⟩
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

private def pushFirstCohomology {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [LieRingModule L N₁] [LieModule R L N₁] [AddCommGroup N₂] [Module R N₂] [LieRingModule L N₂]
    [LieModule R L N₂] (g : N₁ →ₗ⁅R,L⁆ N₂) :
    firstCohomology R L N₁ →ₗ[R] firstCohomology R L N₂ :=
  firstCohomologyLift R L N₁ ((firstCohomologyMk R L N₂).comp (pushOneCocycle g)) fun m ↦ by
    have hd : pushOneCocycle g (d₀₁Cocycle R L N₁ m) = d₀₁Cocycle R L N₂ (g m) := by
      refine Subtype.ext (LinearMap.ext fun x ↦ ?_)
      change g ((d₀₁Cocycle R L N₁ m).1 x) = (d₀₁Cocycle R L N₂ (g m)).1 x
      rw [d₀₁Cocycle_coe, d₀₁_apply, d₀₁Cocycle_coe, d₀₁_apply, LieModuleHom.map_lie]
    rw [LinearMap.comp_apply, hd, firstCohomologyMk_d₀₁Cocycle]

variable (R L M)

/-- The swap involution on `oneCocycle R L (M ⊗[R] M)` induced by `TensorProduct.comm R M M`. -/
def oneCocycleSwap : oneCocycle R L (M ⊗[R] M) →ₗ[R] oneCocycle R L (M ⊗[R] M) :=
  pushOneCocycle (swapHom R L M)

/-- The swap involution on `firstCohomology R L (M ⊗[R] M)` induced by `TensorProduct.comm`. -/
def swapFirstCohomology :
    firstCohomology R L (M ⊗[R] M) →ₗ[R] firstCohomology R L (M ⊗[R] M) :=
  pushFirstCohomology (swapHom R L M)

/-- Pushforward of `1`-cocycles along the antisymmetrization map `altIncl R L M`. -/
noncomputable def oneCocycleAltIncl :
    oneCocycle R L (⋀[R]^2 M) →ₗ[R] oneCocycle R L (M ⊗[R] M) :=
  pushOneCocycle (altIncl R L M)

/-- Pushforward in first cohomology `H¹(L, ⋀² M) →ₗ[R] H¹(L, M ⊗ M)` induced by `altIncl`. -/
noncomputable def firstCohomologyAltIncl :
    firstCohomology R L (⋀[R]^2 M) →ₗ[R] firstCohomology R L (M ⊗[R] M) :=
  pushFirstCohomology (altIncl R L M)

variable {R L M}

@[simp, grind =] theorem oneCocycleSwap_apply (φ : oneCocycle R L (M ⊗[R] M)) (x : L) :
    (oneCocycleSwap R L M φ).1 x = TensorProduct.comm R M M (φ.1 x) := by rfl

@[simp, grind =] theorem swapFirstCohomology_mk (φ : oneCocycle R L (M ⊗[R] M)) :
    swapFirstCohomology R L M (firstCohomologyMk R L (M ⊗[R] M) φ) =
      firstCohomologyMk R L (M ⊗[R] M) (oneCocycleSwap R L M φ) :=
  firstCohomologyLift_mk R L (M ⊗[R] M) _ _ φ

@[simp] theorem swapFirstCohomology_swapFirstCohomology (c : firstCohomology R L (M ⊗[R] M)) :
    swapFirstCohomology R L M (swapFirstCohomology R L M c) = c := by
  obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L (M ⊗[R] M) c
  rw [swapFirstCohomology_mk, swapFirstCohomology_mk]
  exact congrArg (firstCohomologyMk R L (M ⊗[R] M)) (Subtype.ext (LinearMap.ext fun x ↦ by simp))

theorem swapFirstCohomology_comp_self :
    (swapFirstCohomology R L M).comp (swapFirstCohomology R L M) = LinearMap.id :=
  LinearMap.ext swapFirstCohomology_swapFirstCohomology

@[simp, grind =] theorem oneCocycleAltIncl_apply (φ : oneCocycle R L (⋀[R]^2 M)) (x : L) :
    (oneCocycleAltIncl R L M φ).1 x = altIncl R L M (φ.1 x) := by rfl

@[simp, grind =] theorem firstCohomologyAltIncl_mk (φ : oneCocycle R L (⋀[R]^2 M)) :
    firstCohomologyAltIncl R L M (firstCohomologyMk R L (⋀[R]^2 M) φ) =
      firstCohomologyMk R L (M ⊗[R] M) (oneCocycleAltIncl R L M φ) :=
  firstCohomologyLift_mk R L (⋀[R]^2 M) _ _ φ

@[simp] theorem swapFirstCohomology_firstCohomologyAltIncl (c : firstCohomology R L (⋀[R]^2 M)) :
    swapFirstCohomology R L M (firstCohomologyAltIncl R L M c) =
      -firstCohomologyAltIncl R L M c := by
  obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L (⋀[R]^2 M) c
  rw [firstCohomologyAltIncl_mk, swapFirstCohomology_mk, ← map_neg]
  exact congrArg (firstCohomologyMk R L (M ⊗[R] M))
    (Subtype.ext (LinearMap.ext fun x ↦ comm_altIncl (R := R) (L := L) (M := M) (φ.1 x)))

section InvertibleTwo

variable [Invertible (2 : R)]

variable (R L M)

/-- Pushforward of `1`-cocycles along the projection `altProj R L M`. -/
noncomputable def oneCocycleAltProj :
    oneCocycle R L (M ⊗[R] M) →ₗ[R] oneCocycle R L (⋀[R]^2 M) :=
  pushOneCocycle (altProj R L M)

/-- Pushforward in first cohomology `H¹(L, M ⊗ M) →ₗ[R] H¹(L, ⋀² M)` induced by `altProj`. -/
noncomputable def firstCohomologyAltProj :
    firstCohomology R L (M ⊗[R] M) →ₗ[R] firstCohomology R L (⋀[R]^2 M) :=
  pushFirstCohomology (altProj R L M)

variable {R L M}

@[simp, grind =] theorem oneCocycleAltProj_apply (φ : oneCocycle R L (M ⊗[R] M)) (x : L) :
    (oneCocycleAltProj R L M φ).1 x = altProj R L M (φ.1 x) := by rfl

@[simp, grind =] theorem firstCohomologyAltProj_mk (φ : oneCocycle R L (M ⊗[R] M)) :
    firstCohomologyAltProj R L M (firstCohomologyMk R L (M ⊗[R] M) φ) =
      firstCohomologyMk R L (⋀[R]^2 M) (oneCocycleAltProj R L M φ) :=
  firstCohomologyLift_mk R L (M ⊗[R] M) _ _ φ

@[simp] theorem firstCohomologyAltProj_firstCohomologyAltIncl
    (c : firstCohomology R L (⋀[R]^2 M)) :
    firstCohomologyAltProj R L M (firstCohomologyAltIncl R L M c) = c := by
  obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L (⋀[R]^2 M) c
  rw [firstCohomologyAltIncl_mk, firstCohomologyAltProj_mk]
  exact congrArg (firstCohomologyMk R L (⋀[R]^2 M))
    (Subtype.ext (LinearMap.ext fun x ↦ altProj_altIncl (R := R) (L := L) (M := M) (φ.1 x)))

/-- `firstCohomologyAltProj` is a left inverse to `firstCohomologyAltIncl`. -/
theorem firstCohomologyAltProj_comp_firstCohomologyAltIncl :
    (firstCohomologyAltProj R L M).comp (firstCohomologyAltIncl R L M) = LinearMap.id :=
  LinearMap.ext firstCohomologyAltProj_firstCohomologyAltIncl

/-- When `2` is invertible in `R`, `H¹(L, ⋀² M) →ₗ[R] H¹(L, M ⊗ M)` is injective. -/
theorem firstCohomologyAltIncl_injective :
    Function.Injective (firstCohomologyAltIncl R L M) :=
  Function.LeftInverse.injective
    (firstCohomologyAltProj_firstCohomologyAltIncl (R := R) (L := L) (M := M))

/-- The composite `firstCohomologyAltIncl ∘ firstCohomologyAltProj` acts on `H¹(L, M ⊗ M)` as
the antisymmetrization projector `c ↦ ⅟2 • (c - τ_*(c))`. -/
theorem firstCohomologyAltIncl_firstCohomologyAltProj (c : firstCohomology R L (M ⊗[R] M)) :
    firstCohomologyAltIncl R L M (firstCohomologyAltProj R L M c) =
      ⅟(2 : R) • (c - swapFirstCohomology R L M c) := by
  obtain ⟨φ, rfl⟩ := firstCohomologyMk_surjective R L (M ⊗[R] M) c
  rw [firstCohomologyAltProj_mk, firstCohomologyAltIncl_mk, swapFirstCohomology_mk, ← map_sub,
    ← map_smul]
  exact congrArg (firstCohomologyMk R L (M ⊗[R] M))
    (Subtype.ext (LinearMap.ext fun x ↦ altIncl_altProj (R := R) (L := L) (M := M) (φ.1 x)))

/-- The range of `firstCohomologyAltIncl` in `H¹(L, M ⊗ M)` is the `-1`-eigenspace
`ker(swapFirstCohomology + id)` of the swap involution. -/
theorem range_firstCohomologyAltIncl :
    LinearMap.range (firstCohomologyAltIncl R L M) =
      LinearMap.ker (swapFirstCohomology R L M + LinearMap.id) := by
  ext c
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]
  refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ swapFirstCohomology_firstCohomologyAltIncl a, fun hc ↦
    ⟨firstCohomologyAltProj R L M c, by
      rw [firstCohomologyAltIncl_firstCohomologyAltProj, hc, sub_neg_eq_add,
        invOf_two_smul_add_self]⟩⟩

theorem mem_range_firstCohomologyAltIncl_iff {c : firstCohomology R L (M ⊗[R] M)} :
    c ∈ LinearMap.range (firstCohomologyAltIncl R L M) ↔
      swapFirstCohomology R L M c = -c := by
  rw [range_firstCohomologyAltIncl, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- Vanishing of `H¹(L, M ⊗ M)` implies vanishing of `H¹(L, ⋀² M)` whenever `2` is invertible. -/
theorem subsingleton_firstCohomology_exteriorSquare_of_tensor
    (h : Subsingleton (firstCohomology R L (M ⊗[R] M))) :
    Subsingleton (firstCohomology R L (⋀[R]^2 M)) :=
  (firstCohomologyAltIncl_injective (R := R) (L := L) (M := M)).subsingleton

variable (R L M)

/-- When `2` is invertible in `R`, `firstCohomologyAltIncl` identifies `H¹(L, ⋀² M)` linearly with
the `-1`-eigenspace `ker(swapFirstCohomology + id)` of the swap involution on `H¹(L, M ⊗ M)`. -/
noncomputable def firstCohomologyExteriorSquareEquivNegOneEigenspace :
    firstCohomology R L (⋀[R]^2 M) ≃ₗ[R]
      LinearMap.ker (swapFirstCohomology R L M + LinearMap.id) where
  __ := (firstCohomologyAltIncl R L M).codRestrict
    (LinearMap.ker (swapFirstCohomology R L M + LinearMap.id)) fun a ↦ by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        swapFirstCohomology_firstCohomologyAltIncl, neg_add_cancel]
  invFun c := firstCohomologyAltProj R L M c.1
  left_inv a := firstCohomologyAltProj_firstCohomologyAltIncl a
  right_inv c := Subtype.ext (by
    have hc : swapFirstCohomology R L M c.1 = -c.1 := by
      have hmem := c.2
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        add_eq_zero_iff_eq_neg] at hmem
      exact hmem
    change firstCohomologyAltIncl R L M (firstCohomologyAltProj R L M c.1) = c.1
    rw [firstCohomologyAltIncl_firstCohomologyAltProj, hc, sub_neg_eq_add, invOf_two_smul_add_self])

variable {R L M}

@[simp, grind =] theorem coe_firstCohomologyExteriorSquareEquivNegOneEigenspace_apply
    (a : firstCohomology R L (⋀[R]^2 M)) :
    (firstCohomologyExteriorSquareEquivNegOneEigenspace R L M a :
        firstCohomology R L (M ⊗[R] M)) = firstCohomologyAltIncl R L M a := by rfl

@[simp, grind =] theorem firstCohomologyExteriorSquareEquivNegOneEigenspace_symm_apply
    (c : LinearMap.ker (swapFirstCohomology R L M + LinearMap.id)) :
    (firstCohomologyExteriorSquareEquivNegOneEigenspace R L M).symm c =
      firstCohomologyAltProj R L M c.1 := by rfl

end InvertibleTwo

end CohomologySplitting

end TensorProduct.LieModule

/-! ### 4. Lie bialgebras, coboundary criteria, and cocycle constructor -/

/-- A *Lie bialgebra* over a commutative ring `R` is an `R`-Lie algebra `L` equipped with a
`LieCoalgebra R L` structure whose cobracket `δ : L →ₗ[R] L ⊗[R] L` is a `1`-cocycle for the
adjoint action of `L` on `L ⊗[R] L`: `δ(⁅x, y⁆) = ⁅x, δ(y)⁆ - ⁅y, δ(x)⁆`. -/
class LieBialgebra (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieCoalgebra R L] : Prop where
  /-- The cobracket is a `1`-cocycle with respect to the adjoint action on `L ⊗[R] L`. -/
  cobracket_lie :
    ∀ x y : L, LieCoalgebra.cobracket (R := R) ⁅x, y⁆ =
      ⁅x, LieCoalgebra.cobracket (R := R) y⁆ - ⁅y, LieCoalgebra.cobracket (R := R) x⁆

namespace LieBialgebra

open TensorProduct.LieModule TauCeti.LieModule.Cohomology

/-- A `LieCoalgebra R L` on a Lie algebra `L` is *coboundary* if its cobracket is the adjoint
coboundary `x ↦ ⁅x, r⁆` of a skew-symmetric classical `r`-matrix `r ∈ skewSubmodule R L L`. -/
def IsCoboundary (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieCoalgebra R L] : Prop :=
  ∃ r : skewSubmodule R L L, ∀ x : L, LieCoalgebra.cobracket (R := R) x = ⁅x, (r : L ⊗[R] L)⁆

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem isCoboundary_def [LieCoalgebra R L] :
    IsCoboundary R L ↔
      ∃ r : skewSubmodule R L L,
        ∀ x : L, LieCoalgebra.cobracket (R := R) x = ⁅x, (r : L ⊗[R] L)⁆ := Iff.rfl

/-- Every coboundary Lie coalgebra structure on a Lie algebra `L` automatically satisfies the
Lie bialgebra `1`-cocycle condition. -/
theorem lieBialgebra_of_isCoboundary [LieCoalgebra R L] (h : IsCoboundary R L) :
    LieBialgebra R L where
  cobracket_lie x y := by obtain ⟨r, hr⟩ := h; rw [hr ⁅x, y⁆, hr x, hr y, lie_lie]

variable (R L)

/-- The cobracket of a `LieBialgebra R L`, bundled as a `1`-cocycle in `L ⊗[R] L`. -/
def cobracketOneCocycle [LieCoalgebra R L] [LieBialgebra R L] : oneCocycle R L (L ⊗[R] L) :=
  ⟨LieCoalgebra.cobracket (R := R),
    (mem_oneCocycle_iff (R := R) (L := L) (M := L ⊗[R] L)).mpr LieBialgebra.cobracket_lie⟩

/-- The cobracket of a `LieBialgebra R L`, bundled as a `1`-cocycle in `skewSubmodule R L L`. -/
def cobracketSkewOneCocycle [LieCoalgebra R L] [LieBialgebra R L] :
    oneCocycle R L (skewSubmodule R L L) :=
  ⟨(LieCoalgebra.cobracket (R := R)).codRestrict (skewSubmodule R L L).toSubmodule
      (fun x ↦ mem_skewSubmodule.mpr (LieCoalgebra.comm_cobracket x)),
    (mem_oneCocycle_iff (R := R) (L := L) (M := skewSubmodule R L L)).mpr fun x y ↦
      Subtype.ext (LieBialgebra.cobracket_lie x y)⟩

/-- When `2` is invertible in `R`, the cobracket of a `LieBialgebra R L`, bundled as a
`1`-cocycle in `⋀[R]^2 L` via `altProj`. -/
noncomputable def cobracketExteriorOneCocycle [LieCoalgebra R L] [LieBialgebra R L]
    [Invertible (2 : R)] : oneCocycle R L (⋀[R]^2 L) :=
  oneCocycleAltProj R L L (cobracketOneCocycle R L)

variable {R L}

@[simp, grind =] theorem cobracketOneCocycle_apply [LieCoalgebra R L] [LieBialgebra R L] (x : L) :
    (cobracketOneCocycle R L).1 x = LieCoalgebra.cobracket (R := R) x := by rfl

@[simp, grind =] theorem coe_cobracketSkewOneCocycle_apply [LieCoalgebra R L] [LieBialgebra R L]
    (x : L) :
    ((cobracketSkewOneCocycle R L).1 x : L ⊗[R] L) = LieCoalgebra.cobracket (R := R) x := by rfl

@[simp, grind =] theorem cobracketExteriorOneCocycle_apply [LieCoalgebra R L] [LieBialgebra R L]
    [Invertible (2 : R)] (x : L) :
    (cobracketExteriorOneCocycle R L).1 x =
      altProj R L L (LieCoalgebra.cobracket (R := R) x) := by rfl

theorem altIncl_cobracketExteriorOneCocycle_apply [LieCoalgebra R L] [LieBialgebra R L]
    [Invertible (2 : R)] (x : L) :
    altIncl R L L ((cobracketExteriorOneCocycle R L).1 x) =
      LieCoalgebra.cobracket (R := R) x := by
  rw [cobracketExteriorOneCocycle_apply, altIncl_altProj, LieCoalgebra.comm_cobracket,
    sub_neg_eq_add, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

theorem oneCocycleAltIncl_cobracketExteriorOneCocycle [LieCoalgebra R L] [LieBialgebra R L]
    [Invertible (2 : R)] :
    oneCocycleAltIncl R L L (cobracketExteriorOneCocycle R L) = cobracketOneCocycle R L := by
  ext x; exact altIncl_cobracketExteriorOneCocycle_apply x

/-- Characteristic-free cohomological characterization: a `LieBialgebra R L` is coboundary iff
its skew cobracket cocycle vanishes in `H¹(L, skewSubmodule R L L)`. -/
theorem isCoboundary_iff_firstCohomologyMk_skew_eq_zero [LieCoalgebra R L] [LieBialgebra R L] :
    IsCoboundary R L ↔
      firstCohomologyMk R L (skewSubmodule R L L) (cobracketSkewOneCocycle R L) = 0 := by
  rw [isCoboundary_def, firstCohomologyMk_eq_zero_iff]
  refine exists_congr fun r ↦ ⟨fun hr ↦ Subtype.ext (LinearMap.ext fun x ↦ Subtype.ext ?_),
    fun hr x ↦ ?_⟩
  · rw [d₀₁Cocycle_coe, d₀₁_apply, LieSubmodule.coe_bracket, coe_cobracketSkewOneCocycle_apply,
      hr x]
  · have hx := congrArg (fun φ : oneCocycle R L (skewSubmodule R L L) ↦ (φ.1 x : L ⊗[R] L)) hr
    rw [d₀₁Cocycle_coe, d₀₁_apply, LieSubmodule.coe_bracket,
      coe_cobracketSkewOneCocycle_apply] at hx
    exact hx.symm

/-- Characteristic-free vanishing criterion: if `H¹(L, skewSubmodule R L L)` is trivial, then
every Lie bialgebra structure on `L` is coboundary. -/
theorem isCoboundary_of_subsingleton_firstCohomology_skew [LieCoalgebra R L] [LieBialgebra R L]
    (h : Subsingleton (firstCohomology R L (skewSubmodule R L L))) :
    IsCoboundary R L :=
  isCoboundary_iff_firstCohomologyMk_skew_eq_zero.mpr (h.elim _ _)

section InvertibleTwo

variable [Invertible (2 : R)]

/-- When `2` is invertible in `R`, a `LieCoalgebra R L` is coboundary iff its cobracket is
`x ↦ ⁅x, r⁆` for some (not necessarily skew-symmetric) tensor `r : L ⊗[R] L`. -/
theorem isCoboundary_iff_exists_tensor [LieCoalgebra R L] :
    IsCoboundary R L ↔
      ∃ r : L ⊗[R] L, ∀ x : L, LieCoalgebra.cobracket (R := R) x = ⁅x, r⁆ := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.1, hr⟩, fun ⟨r, hr⟩ ↦ ⟨skewProj R L L r, fun x ↦ ?_⟩⟩
  rw [coe_skewProj, lie_smul, lie_sub, ← comm_lie, ← hr x, LieCoalgebra.comm_cobracket,
    sub_neg_eq_add, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- When `2` is invertible in `R`, a `LieCoalgebra R L` is coboundary iff its cobracket is
`x ↦ altIncl ⁅x, r⁆` for some bivector `r : ⋀[R]^2 L`. -/
theorem isCoboundary_iff_exists_exterior [LieCoalgebra R L] :
    IsCoboundary R L ↔
      ∃ r : ⋀[R]^2 L, ∀ x : L, LieCoalgebra.cobracket (R := R) x = altIncl R L L ⁅x, r⁆ := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨(exteriorSquareEquivSkewSubmodule R L L).symm r, fun x ↦ ?_⟩,
    fun ⟨r, hr⟩ ↦ ⟨altToSkew R L L r, fun x ↦ by rw [coe_altToSkew, ← LieModuleHom.map_lie, hr x]⟩⟩
  rw [LieModuleHom.map_lie]
  have hcoe : altIncl R L L ((exteriorSquareEquivSkewSubmodule R L L).symm r) = (r : L ⊗[R] L) :=
    congrArg Subtype.val ((exteriorSquareEquivSkewSubmodule R L L).apply_symm_apply r)
  rw [hcoe, hr x]

/-- When `2` is invertible in `R`, a `LieBialgebra R L` is coboundary iff the cohomology class
of `cobracketExteriorOneCocycle R L` vanishes in `H¹(L, ⋀² L)`. -/
theorem isCoboundary_iff_firstCohomologyMk_eq_zero [LieCoalgebra R L] [LieBialgebra R L] :
    IsCoboundary R L ↔
      firstCohomologyMk R L (⋀[R]^2 L) (cobracketExteriorOneCocycle R L) = 0 := by
  rw [isCoboundary_iff_exists_exterior, firstCohomologyMk_eq_zero_iff]
  refine exists_congr fun r ↦ ⟨fun hr ↦ Subtype.ext (LinearMap.ext fun x ↦
    altIncl_injective (R := R) (L := L) (M := L) ?_), fun hr x ↦ ?_⟩
  · rw [d₀₁Cocycle_coe, d₀₁_apply, altIncl_cobracketExteriorOneCocycle_apply, hr x]
  · have hx := congrArg (fun φ : oneCocycle R L (⋀[R]^2 L) ↦ φ.1 x) hr
    rw [d₀₁Cocycle_coe, d₀₁_apply] at hx
    rw [hx, altIncl_cobracketExteriorOneCocycle_apply]

/-- When `2` is invertible in `R`, a `LieBialgebra R L` is coboundary iff the cohomology class
of `cobracketOneCocycle R L` vanishes in `H¹(L, L ⊗ L)`. -/
theorem isCoboundary_iff_firstCohomologyMk_tensor_eq_zero [LieCoalgebra R L] [LieBialgebra R L] :
    IsCoboundary R L ↔
      firstCohomologyMk R L (L ⊗[R] L) (cobracketOneCocycle R L) = 0 := by
  rw [isCoboundary_iff_firstCohomologyMk_eq_zero,
    ← (firstCohomologyAltIncl_injective (R := R) (L := L) (M := L)).eq_iff, map_zero,
    firstCohomologyAltIncl_mk, oneCocycleAltIncl_cobracketExteriorOneCocycle]

/-- Vanishing cohomology criterion: when `2` is invertible in `R` and `H¹(L, ⋀² L) = 0`, every
Lie bialgebra structure on `L` is coboundary. -/
theorem isCoboundary_of_subsingleton_firstCohomology_exteriorSquare
    [LieCoalgebra R L] [LieBialgebra R L]
    (h : Subsingleton (firstCohomology R L (⋀[R]^2 L))) : IsCoboundary R L :=
  isCoboundary_iff_firstCohomologyMk_eq_zero.mpr (h.elim _ _)

/-- Vanishing of `H¹(L, L ⊗ L)` implies that every Lie bialgebra structure on `L` is coboundary
whenever `2` is invertible in `R`. -/
theorem isCoboundary_of_subsingleton_firstCohomology_tensor
    [LieCoalgebra R L] [LieBialgebra R L]
    (h : Subsingleton (firstCohomology R L (L ⊗[R] L))) : IsCoboundary R L :=
  isCoboundary_of_subsingleton_firstCohomology_exteriorSquare
    (subsingleton_firstCohomology_exteriorSquare_of_tensor h)

end InvertibleTwo

section FromSkewOneCocycle

variable (δ : oneCocycle R L (skewSubmodule R L L))
  (hjacobi : ∀ x : L,
    TensorProduct.cyclicSum R L
      ((((skewSubmodule R L L).incl : skewSubmodule R L L →ₗ[R] L ⊗[R] L) ∘ₗ δ.1).rTensor L
        ((δ.1 x : L ⊗[R] L))) = 0)

/-- Construct a `LieCoalgebra R L` from a skew-symmetric `1`-cocycle
`δ : oneCocycle R L (skewSubmodule R L L)` satisfying the co-Jacobi identity. -/
@[expose, instance_reducible]
def lieCoalgebraOfSkewOneCocycle : LieCoalgebra R L where
  cobracket := ((skewSubmodule R L L).incl : skewSubmodule R L L →ₗ[R] L ⊗[R] L) ∘ₗ δ.1
  coskew x := comm_coe_skew (δ.1 x)
  cojacobi := hjacobi

theorem cobracket_lieCoalgebraOfSkewOneCocycle (x : L) :
    @LieCoalgebraStruct.cobracket R L _ _ _
      (lieCoalgebraOfSkewOneCocycle δ hjacobi).toLieCoalgebraStruct x =
      (δ.1 x : L ⊗[R] L) := by rfl

/-- Any co-Jacobi skew-symmetric `1`-cocycle `δ : oneCocycle R L (skewSubmodule R L L)` defines
a `LieBialgebra R L`. -/
theorem ofSkewOneCocycle :
    @LieBialgebra R L _ _ _ (lieCoalgebraOfSkewOneCocycle δ hjacobi) :=
  let _ := lieCoalgebraOfSkewOneCocycle δ hjacobi
  ⟨fun x y ↦ congrArg Subtype.val (oneCocycle_apply_lie R L (skewSubmodule R L L) δ x y)⟩

/-- The Lie bialgebra constructed from a co-Jacobi skew-symmetric `1`-cocycle `δ` is coboundary
if and only if the cohomology class `[δ] ∈ H¹(L, skewSubmodule R L L)` vanishes. -/
theorem isCoboundary_ofSkewOneCocycle_iff :
    @IsCoboundary R L _ _ _ (lieCoalgebraOfSkewOneCocycle δ hjacobi) ↔
      firstCohomologyMk R L (skewSubmodule R L L) δ = 0 := by
  let _ := lieCoalgebraOfSkewOneCocycle δ hjacobi
  have _ := ofSkewOneCocycle δ hjacobi
  rw [isCoboundary_iff_firstCohomologyMk_skew_eq_zero]
  have hEq : cobracketSkewOneCocycle R L = δ := by ext x; rfl
  rw [hEq]

end FromSkewOneCocycle

end Basic

section Killing

variable {K : Type u} {L : Type v} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]

/-- **Drinfeld's theorem for semisimple Lie algebras**: over a field of characteristic zero,
every Lie bialgebra structure on a Lie algebra with nondegenerate Killing form is coboundary. -/
theorem isCoboundary_of_isKilling [LieCoalgebra K L] [LieBialgebra K L] : IsCoboundary K L := by
  have _ : Module.Finite K L := TauCeti.finite_of_isKilling (R := K) (L := L)
  have _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine isCoboundary_of_subsingleton_firstCohomology_tensor ?_
  rw [subsingleton_firstCohomology_iff]
  intro f
  let D : LieDerivation K L (L ⊗[K] L) :=
    { f.1 with leibniz' := fun x y ↦ oneCocycle_apply_lie K L (L ⊗[K] L) f x y }
  obtain ⟨m, hm⟩ := LieDerivation.IsKilling.exists_eq_inner D
  refine ⟨m, Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
  rw [d₀₁Cocycle_coe, d₀₁_apply]
  simpa [D] using congrArg (fun d : LieDerivation K L (L ⊗[K] L) ↦ d x) hm

end Killing

/-! ### 5. Canonical constructions and concrete witnesses -/

section Witnesses

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Any Lie algebra equipped with an abelian Lie coalgebra structure (`cobracket = 0`) is a
Lie bialgebra. -/
theorem ofIsAbelian [LieCoalgebra R L] [LieCoalgebra.IsAbelian R L] : LieBialgebra R L :=
  ⟨fun _ _ ↦ by simp⟩

/-- Any Lie algebra with an abelian Lie coalgebra structure is coboundary (with `r = 0`). -/
theorem isCoboundary_of_isAbelian [LieCoalgebra R L] [LieCoalgebra.IsAbelian R L] :
    IsCoboundary R L := ⟨0, fun _ ↦ by simp⟩

variable (R L) in
/-- Every `R`-Lie algebra `L` equipped with the zero cobracket `LieCoalgebra.ofZero R L` is a
Lie bialgebra. -/
theorem ofZero_lieBialgebra : @LieBialgebra R L _ _ _ (LieCoalgebra.ofZero R L) :=
  let _ := LieCoalgebra.ofZero R L
  have _ : LieCoalgebra.IsAbelian R L := ⟨fun _ ↦ rfl⟩
  ofIsAbelian

variable (R L) in
/-- Every `R`-Lie algebra `L` equipped with the zero cobracket `LieCoalgebra.ofZero R L` is a
coboundary Lie bialgebra. -/
theorem isCoboundary_ofZero : @IsCoboundary R L _ _ _ (LieCoalgebra.ofZero R L) :=
  let _ := LieCoalgebra.ofZero R L
  have _ : LieCoalgebra.IsAbelian R L := ⟨fun _ ↦ rfl⟩
  isCoboundary_of_isAbelian

private theorem cojacobi_rankOne_skew {C : Type*} [AddCommGroup C] [Module R C]
    (δ : C →ₗ[R] C ⊗[R] C) (φ : C → R) (e₀ e₁ : C)
    (hδ : ∀ x : C, δ x = φ x • (e₀ ⊗ₜ[R] e₁ - e₁ ⊗ₜ[R] e₀))
    (h0 : φ e₀ = 1) (h1 : φ e₁ = 0) (x : C) :
    TensorProduct.cyclicSum R C (δ.rTensor C (δ x)) = 0 := by
  have hδ0 : δ e₀ = e₀ ⊗ₜ[R] e₁ - e₁ ⊗ₜ[R] e₀ := by rw [hδ, h0, one_smul]
  have hδ1 : δ e₁ = 0 := by rw [hδ, h1, zero_smul]
  rw [hδ x, map_smul, map_smul]
  refine smul_eq_zero_of_right (φ x) ?_
  simp only [map_sub, LinearMap.rTensor_tmul, hδ0, hδ1, TensorProduct.zero_tmul, sub_zero,
    TensorProduct.sub_tmul, TensorProduct.cyclicSum_apply, TensorProduct.cyclicPerm_tmul]
  abel

section AbelianPairWitness

open LieAlgebra

variable (R)

/-- Non-abelian Lie coalgebra structure on the `2`-dimensional abelian Lie algebra
`LieAlgebra.AbelianLie (R × R)` with `δ(a, b) = a • ((1, 0) ⊗ (0, 1) - (0, 1) ⊗ (1, 0))`. -/
@[instance_reducible]
def abelianPairLieCoalgebra : LieCoalgebra R (AbelianLie (R × R)) where
  cobracket :=
    LinearMap.toSpanSingleton R _
      ((⟨(1, 0)⟩ : AbelianLie (R × R)) ⊗ₜ[R] ⟨(0, 1)⟩ - ⟨(0, 1)⟩ ⊗ₜ[R] ⟨(1, 0)⟩) ∘ₗ
      (LinearMap.fst R R R ∘ₗ (AbelianLie.linearEquiv R (R × R)).symm.toLinearMap)
  coskew x := by
    let w : AbelianLie (R × R) ⊗[R] AbelianLie (R × R) :=
      ⟨(1, 0)⟩ ⊗ₜ[R] ⟨(0, 1)⟩ - ⟨(0, 1)⟩ ⊗ₜ[R] ⟨(1, 0)⟩
    change TensorProduct.comm R _ _ (x.val.1 • w) = -(x.val.1 • w)
    simp only [w, map_smul, map_sub, TensorProduct.comm_tmul, smul_sub]; abel
  cojacobi x :=
    cojacobi_rankOne_skew _ (fun y : AbelianLie (R × R) ↦ y.val.1)
      ⟨(1, 0)⟩ ⟨(0, 1)⟩ (fun _ ↦ rfl) rfl rfl x

variable {R}

theorem cobracket_abelianPairLieCoalgebra (x : AbelianLie (R × R)) :
    @LieCoalgebraStruct.cobracket R (AbelianLie (R × R)) _ _ _
      (abelianPairLieCoalgebra R).toLieCoalgebraStruct x =
      x.val.1 • (⟨(1, 0)⟩ ⊗ₜ[R] ⟨(0, 1)⟩ - ⟨(0, 1)⟩ ⊗ₜ[R] ⟨(1, 0)⟩) := by rfl

private theorem lie_tensor_eq_zero_of_isLieAbelian {L' : Type*} [LieRing L'] [LieAlgebra R L']
    [IsLieAbelian L'] (x : L') (t : L' ⊗[R] L') : ⁅x, t⁆ = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero L' L' x u,
      trivial_lie_zero L' L' x v, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add t₁ t₂ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]

variable (R) in
/-- `AbelianLie (R × R)` with `abelianPairLieCoalgebra R` is a Lie bialgebra over every
commutative ring `R`. -/
theorem abelianPair_lieBialgebra :
    @LieBialgebra R (AbelianLie (R × R)) _ _ _ (abelianPairLieCoalgebra R) :=
  let _ := abelianPairLieCoalgebra R
  ⟨fun x y ↦ by
    rw [AbelianLie.lie_eq_zero, map_zero, lie_tensor_eq_zero_of_isLieAbelian,
      lie_tensor_eq_zero_of_isLieAbelian, sub_self]⟩

/-- Over any nontrivial commutative ring `R`, `abelianPairLieCoalgebra R` on the abelian
`2`-dimensional Lie algebra `AbelianLie (R × R)` is *not* coboundary. -/
theorem not_isCoboundary_abelianPair [Nontrivial R] :
    ¬ @IsCoboundary R (AbelianLie (R × R)) _ _ _ (abelianPairLieCoalgebra R) := by
  let _ := abelianPairLieCoalgebra R
  rintro ⟨r, hr⟩
  have h0 : LieCoalgebra.cobracket (R := R) (⟨(1, 0)⟩ : AbelianLie (R × R)) = 0 := by
    rw [hr, lie_tensor_eq_zero_of_isLieAbelian]
  let f₀ : Module.Dual R (AbelianLie (R × R)) :=
    LinearMap.fst R R R ∘ₗ (AbelianLie.linearEquiv R (R × R)).symm.toLinearMap
  let f₁ : Module.Dual R (AbelianLie (R × R)) :=
    LinearMap.snd R R R ∘ₗ (AbelianLie.linearEquiv R (R × R)).symm.toLinearMap
  have hp := congrArg (fun t ↦ LinearMap.mul' R R (TensorProduct.map f₀ f₁ t)) h0
  rw [cobracket_abelianPairLieCoalgebra] at hp
  simp [f₀, f₁] at hp

/-- Over any nontrivial commutative ring `R` with `2` invertible, the first cohomology
`H¹(AbelianLie (R × R), ⋀² AbelianLie (R × R))` is nontrivial. -/
theorem not_subsingleton_firstCohomology_exteriorSquare_abelianPair
    [Nontrivial R] [Invertible (2 : R)] :
    ¬ Subsingleton (firstCohomology R (AbelianLie (R × R)) (⋀[R]^2 (AbelianLie (R × R)))) := by
  let _ := abelianPairLieCoalgebra R
  have _ := abelianPair_lieBialgebra R
  exact fun hsub ↦ not_isCoboundary_abelianPair
    (isCoboundary_of_subsingleton_firstCohomology_exteriorSquare hsub)

end AbelianPairWitness

section AffineLineWitnesses

open TauCeti.LieAlgebra

private theorem lie_affW (x : AffineLine R) :
    ⁅x, AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
        AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R⁆ =
      x.1 • (AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
        AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R) := by
  have hdx : ⁅x, AffineLine.dilation R⁆ = (-x.2) • AffineLine.translation R := by ext <;> simp
  have htx : ⁅x, AffineLine.translation R⁆ = x.1 • AffineLine.translation R := by ext <;> simp
  simp only [lie_sub, TensorProduct.LieModule.lie_tmul_right, hdx, htx,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
  abel

variable (R)

/-- Nontrivial coboundary Lie coalgebra structure on `TauCeti.LieAlgebra.AffineLine R` with
`δ(a, b) = a • (dilation ⊗ translation - translation ⊗ dilation)`. -/
@[instance_reducible]
def affineLineCoboundaryLieCoalgebra : LieCoalgebra R (AffineLine R) where
  cobracket :=
    LinearMap.toSpanSingleton R _
      (AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
        AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R) ∘ₗ LinearMap.fst R R R
  coskew x := by
    let w : AffineLine R ⊗[R] AffineLine R :=
      AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
        AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R
    change TensorProduct.comm R _ _ (x.1 • w) = -(x.1 • w)
    simp only [w, map_smul, map_sub, TensorProduct.comm_tmul, smul_sub]; abel
  cojacobi x :=
    cojacobi_rankOne_skew _ (fun y : AffineLine R ↦ y.1)
      (AffineLine.dilation R) (AffineLine.translation R)
      (fun _ ↦ rfl) AffineLine.fst_dilation AffineLine.fst_translation x

variable {R}

theorem cobracket_affineLineCoboundaryLieCoalgebra (x : AffineLine R) :
    @LieCoalgebraStruct.cobracket R (AffineLine R) _ _ _
      (affineLineCoboundaryLieCoalgebra R).toLieCoalgebraStruct x =
      x.1 • (AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
        AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R) := by rfl

variable (R) in
/-- `AffineLine R` with `affineLineCoboundaryLieCoalgebra R` is a coboundary Lie coalgebra,
witnessed by the classical `r`-matrix `dilation ⊗ translation - translation ⊗ dilation`. -/
theorem isCoboundary_affineLineCoboundary :
    @IsCoboundary R (AffineLine R) _ _ _ (affineLineCoboundaryLieCoalgebra R) :=
  let _ := affineLineCoboundaryLieCoalgebra R
  ⟨⟨AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
      AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R,
    tmul_sub_tmul_mem_skewSubmodule _ _⟩,
    fun x ↦ (cobracket_affineLineCoboundaryLieCoalgebra x).trans (lie_affW x).symm⟩

variable (R) in
/-- `AffineLine R` with `affineLineCoboundaryLieCoalgebra R` is a non-abelian Lie bialgebra. -/
theorem affineLineCoboundary_lieBialgebra :
    @LieBialgebra R (AffineLine R) _ _ _ (affineLineCoboundaryLieCoalgebra R) :=
  let _ := affineLineCoboundaryLieCoalgebra R
  lieBialgebra_of_isCoboundary (isCoboundary_affineLineCoboundary R)

/-- Over any nontrivial commutative ring `R`, the coboundary Lie bialgebra
`affineLineCoboundaryLieCoalgebra R` has nonzero cobracket. -/
theorem cobracket_affineLineCoboundary_ne_zero [Nontrivial R] :
    @LieCoalgebraStruct.cobracket R (AffineLine R) _ _ _
      (affineLineCoboundaryLieCoalgebra R).toLieCoalgebraStruct ≠ 0 := by
  intro h0
  let f₀ : Module.Dual R (AffineLine R) := LinearMap.fst R R R
  let f₁ : Module.Dual R (AffineLine R) := LinearMap.snd R R R
  have hp := congrArg (fun φ : AffineLine R →ₗ[R] AffineLine R ⊗[R] AffineLine R ↦
    LinearMap.mul' R R (TensorProduct.map f₀ f₁ (φ (AffineLine.dilation R)))) h0
  rw [cobracket_affineLineCoboundaryLieCoalgebra] at hp
  simp [f₀, f₁] at hp

private theorem e0_eq_dilation :
    (LieCoalgebra.AffineLineDual.e₀ R : AffineLine R) = AffineLine.dilation R := by ext <;> simp

private theorem e1_eq_translation :
    (LieCoalgebra.AffineLineDual.e₁ R : AffineLine R) = AffineLine.translation R := by ext <;> simp

variable (R) in
/-- `TauCeti.LieAlgebra.AffineLine R` paired with the dual cobracket
`LieCoalgebra.AffineLineDual.instLieCoalgebra` (`δ(a, b) = b • (e₀ ⊗ e₁ - e₁ ⊗ e₀)`) is a
non-abelian Lie bialgebra over every commutative ring `R`. -/
theorem affineLineDual_lieBialgebra : LieBialgebra R (AffineLine R) where
  cobracket_lie x y := by
    have hδ : ∀ z : AffineLine R, LieCoalgebra.cobracket (R := R) z =
        z.2 • (AffineLine.dilation R ⊗ₜ[R] AffineLine.translation R -
          AffineLine.translation R ⊗ₜ[R] AffineLine.dilation R) := fun z ↦ by
      rw [LieCoalgebra.AffineLineDual.cobracket_apply, e0_eq_dilation, e1_eq_translation]
    rw [hδ ⁅x, y⁆, hδ y, hδ x, lie_smul, lie_smul, lie_affW, lie_affW, smul_smul, smul_smul,
      ← sub_smul, AffineLine.snd_lie, mul_comm y.2 x.1, mul_comm x.2 y.1]

/-- Over any nontrivial commutative ring `R` with `2` invertible, `AffineLine R` equipped with
the `AffineLineDual R` cobracket is a non-abelian, *non-coboundary* Lie bialgebra. -/
theorem not_isCoboundary_affineLineDual [Nontrivial R] [Invertible (2 : R)] :
    ¬ IsCoboundary R (AffineLine R) := by
  rintro ⟨r, hr⟩
  let f₀ : Module.Dual R (AffineLine R) := LinearMap.fst R R R
  let f₁ : Module.Dual R (AffineLine R) := LinearMap.snd R R R
  let pair : AffineLine R ⊗[R] AffineLine R →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map f₀ f₁
  have hsymm : ∀ t : AffineLine R ⊗[R] AffineLine R,
      pair ⁅AffineLine.translation R, TensorProduct.comm R _ _ t⁆ =
        pair ⁅AffineLine.translation R, t⁆ := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.comm_tmul, TensorProduct.LieModule.lie_tmul_right, pair,
        LinearMap.comp_apply, map_add, TensorProduct.map_tmul, LinearMap.mul'_apply, f₀, f₁,
        LinearMap.fst_apply, LinearMap.snd_apply, AffineLine.fst_lie, AffineLine.snd_lie,
        AffineLine.fst_translation, AffineLine.snd_translation, zero_mul, one_mul, zero_sub]
      ring
    | add t₁ t₂ h₁ h₂ => simp only [map_add, lie_add, h₁, h₂]
  have hneg := hsymm (r : AffineLine R ⊗[R] AffineLine R)
  rw [comm_coe_skew, lie_neg, map_neg] at hneg
  have h2 : (2 : R) * pair ⁅AffineLine.translation R, (r : AffineLine R ⊗[R] AffineLine R)⁆ = 0 :=
    by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hneg.symm
  have hpair0 : pair ⁅AffineLine.translation R, (r : AffineLine R ⊗[R] AffineLine R)⁆ = 0 := by
    rw [← one_mul (pair _), ← invOf_mul_self (2 : R), mul_assoc, h2, mul_zero]
  rw [← hr (AffineLine.translation R)] at hpair0
  have hpair1 : pair (LieCoalgebra.cobracket (R := R) (AffineLine.translation R)) = 1 := by
    rw [LieCoalgebra.AffineLineDual.cobracket_apply]; simp [pair, f₀, f₁]
  exact one_ne_zero (hpair1.symm.trans hpair0)

end AffineLineWitnesses

end Witnesses

end LieBialgebra

end
