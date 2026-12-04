module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.HeckeRing.Defs
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Intertwining
public import PaperLib.AlgebraicGeometry.ShimuraVarieties.AdelicQuotient
public import PaperLib.RepresentationTheory.Reductive.Satake
public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.NumberTheory.HeckeRing.Basic
public import TauCeti.NumberTheory.HeckeRing.Multiplication
public import TauCeti.NumberTheory.HeckeRing.One

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Group
import PaperLib.GroupTheory.Coset.DoubleCoset.Commensurable
import TauCeti.NumberTheory.HeckeRing.LinearExtension
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Basic
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Equiv
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support

/-!
# Hecke Correspondence Algebra Actions, Smooth Direct Limits, and Poincare Duality

This module formalizes the action of a double-coset Hecke algebra `𝕋 Δ U E` on the level-`U`
invariants of a commuting `Gf × ΓF`-representation, modeling the finite etale Hecke
correspondence `T(U g U) = (p₁)_* ∘ g^* ∘ p₂^*` on the etale cohomology
`H^i(Sh_{U, F̄}, ℒ_ξ)` of a Shimura variety with commuting Galois action, together with smooth
direct-limit reconstruction and equivariant Poincare duality.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.AdelicGaloisRep`: commuting `Gf`- and
  `ΓF`-representations on `V`, with `levelInvariants`, `galoisOnLevel`, and `GaloisEquivariantEnd`.
* `AdelicGaloisRep.levelPullback`, `AdelicGaloisRep.sheafTransition`,
  `AdelicGaloisRep.levelTrace`, `AdelicGaloisRep.heckeOp`, `AdelicGaloisRep.heckeAlgebraHom`,
  `AdelicGaloisRep.heckeAlgebraEndHom`: correspondence span maps, double-coset Hecke operator, and
  unital `E`-algebra homomorphisms from `𝕋 Δ U E`.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.IsLevelBasis`, `IsSmoothAdelicRep`,
  `IsAdmissibleAdelicRep`: level bases, smoothness, and admissibility.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.PoincareDualityPairing`,
  `PoincareDualityPairing.poincareDualityLinearEquiv`,
  `PoincareDualityPairing.poincareDualityRepEquiv`,
  `PoincareDualityPairing.poincareDualityAdelicRepEquiv`: equivariant Poincare duality pairing and
  induced contragredient dual equivalences.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.permFin3WitnessRep`,
  `permFin3WitnessPoincareDuality`: explicit `S₃ × Multiplicative (ZMod 2)` sanity witnesses.

## Main results

* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.heckeInterLevel_eq_inf_conjAct`,
  `adelicHeckeDegree_eq_degree`, `AdelicGaloisRep.levelTrace_comp_levelPullback`: intermediate
  level identification, double-coset degree equality, and trace-pullback formula.
* `AdelicGaloisRep.heckeOp_eq_sum_rep`, `AdelicGaloisRep.heckeOp_comm_galois`,
  `AdelicGaloisRep.heckeOp_one`, `AdelicGaloisRep.heckeOp_comp_eq_sum`,
  `AdelicGaloisRep.heckeAlgebraEndHom_comm_galois`: representative independence, Galois
  equivariance, unit law, and Hecke convolution law.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.iSup_levelInvariants_eq_top_of_smooth`,
  `existsUnique_galois_colimit_of_smooth`: direct-limit colimit reconstruction for smooth towers.
* `PoincareDualityPairing.degree_mul_pairing_heckeOp_left`,
  `PoincareDualityPairing.pairing_heckeOp_adjoint_of_degree_eq`,
  `PoincareDualityPairing.pairing_heckeOp_adjoint_of_finite`,
  `PoincareDualityPairing.finrank_eq_poincareDual`: degree-weighted and exact Hecke adjointness
  and dimension symmetry.
* `PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem.permFin3Witness_hecke_quadratic`,
  `permFin3Witness_heckeOp_quadratic`, `permFin3Witness_galois_nontrivial_comm`,
  `permFin3WitnessPoincareDuality_hecke_selfAdjoint_and_finrank`: explicit `S₃` witness identities.

## References

* A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
  Reductive Groups*, AMS, 2000, DOI `10.1090/surv/067`.
* E. Freitag and R. Kiehl, *Etale Cohomology and the Weil Conjecture*, Springer, 1988,
  DOI `10.1007/978-3-662-02541-3`.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des Topos et Cohomologie Etale des
  Schémas* (SGA 4), Springer, 1972, DOI `10.1007/bfb0081551`.
* R. E. Kottwitz, *Points on Some Shimura Varieties Over Finite Fields*, J. Amer. Math. Soc. 5
  (1992), 373–444, DOI `10.1090/s0894-0347-1992-1124982-1`.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  173 (2011), 1645–1741, DOI `10.4007/annals.2011.173.3.9`.
* Y. Matsushima and S. Murakami, *On Vector Bundle Valued Harmonic Forms and Automorphic Forms on
  Symmetric Riemannian Manifolds*, Ann. of Math. 78 (1963), 365–416, DOI `10.2307/1970348`.
-/

public section

open scoped Pointwise HeckeCosetModule

namespace PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem

/-! ### Section 1: Commuting `Gf × ΓF`-Representations and Level Invariants -/

/-- A pair of commuting `E`-linear representations of an adelic group `Gf` and a Galois group
`ΓF` on an `E`-module `V`, modeling the direct-limit cohomology `H^i(Sh_{F̄}, ℒ_ξ)`. -/
@[ext]
structure AdelicGaloisRep (E Gf ΓF V : Type*) [CommRing E] [Group Gf] [Group ΓF]
    [AddCommGroup V] [Module E V] where
  /-- The representation of the finite adelic group `Gf`. -/
  adelicRep : Representation E Gf V
  /-- The representation of the Galois group `ΓF`. -/
  galoisRep : Representation E ΓF V
  /-- The `Gf`-action and `ΓF`-action commute on `V`. -/
  comm : ∀ g γ, adelicRep g ∘ₗ galoisRep γ = galoisRep γ ∘ₗ adelicRep g

section AdelicGaloisRep

variable {E Gf ΓF V : Type*} [CommRing E] [Group Gf] [Group ΓF] [AddCommGroup V] [Module E V]

namespace AdelicGaloisRep

/-- Pointwise commutation of the adelic and Galois actions. -/
theorem comm_apply (M : AdelicGaloisRep E Gf ΓF V) (g : Gf) (γ : ΓF) (v : V) :
    M.adelicRep g (M.galoisRep γ v) = M.galoisRep γ (M.adelicRep g v) :=
  DFunLike.congr_fun (M.comm g γ) v

/-- The submodule of `U`-invariant vectors in `V`, modeling `H^i(Sh_{U, F̄}, ℒ_ξ)`. -/
noncomputable def levelInvariants (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) :
    Submodule E V :=
  Representation.invariants (M.adelicRep.comp U.subtype)

/-- Definitional equation for `levelInvariants`. -/
theorem levelInvariants_def (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) :
    M.levelInvariants U = Representation.invariants (M.adelicRep.comp U.subtype) := by
  rfl

/-- Membership characterization for `levelInvariants`. -/
theorem mem_levelInvariants_iff (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) {v : V} :
    v ∈ M.levelInvariants U ↔ ∀ u ∈ U, M.adelicRep u v = v := by
  simp only [levelInvariants_def, Representation.mem_invariants, MonoidHom.comp_apply,
    Subgroup.coe_subtype, Subtype.forall]

/-- Antitonicity of level invariants along subgroup inclusions `U' ≤ U`. -/
theorem levelInvariants_mono (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf} (h : U' ≤ U) :
    M.levelInvariants U ≤ M.levelInvariants U' := fun _ hv ↦
  (M.mem_levelInvariants_iff U').mpr fun u hu ↦ (M.mem_levelInvariants_iff U).mp hv u (h hu)

/-- The Galois action preserves the `U`-invariant submodule `M.levelInvariants U`. -/
theorem galoisRep_mem_levelInvariants (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    (γ : ΓF) {v : V} (hv : v ∈ M.levelInvariants U) :
    M.galoisRep γ v ∈ M.levelInvariants U := by
  rw [M.mem_levelInvariants_iff U] at hv ⊢
  intro u hu
  rw [M.comm_apply, hv u hu]

/-- The induced Galois representation on the level-`U` invariants `M.levelInvariants U`. -/
noncomputable def galoisOnLevel (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) :
    Representation E ΓF (M.levelInvariants U) :=
  M.galoisRep.subrepresentation (M.levelInvariants U) fun γ _ hv ↦
    M.galoisRep_mem_levelInvariants U γ hv

/-- Definitional equation for `galoisOnLevel`. -/
theorem galoisOnLevel_def (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) :
    M.galoisOnLevel U = M.galoisRep.subrepresentation (M.levelInvariants U)
      (fun γ _ hv ↦ M.galoisRep_mem_levelInvariants U γ hv) := by
  rfl

/-- Coercion of `M.galoisOnLevel U γ v` back to `V`. -/
@[simp]
theorem coe_galoisOnLevel_apply (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    (γ : ΓF) (v : M.levelInvariants U) :
    (M.galoisOnLevel U γ v : V) = M.galoisRep γ v.1 := by
  rfl

end AdelicGaloisRep

/-- The `E`-subalgebra of `ΓF`-equivariant endomorphisms of `M.levelInvariants U`. -/
def GaloisEquivariantEnd (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) :
    Subalgebra E (Module.End E (M.levelInvariants U)) where
  carrier := {f | ∀ γ : ΓF, f ∘ₗ M.galoisOnLevel U γ = M.galoisOnLevel U γ ∘ₗ f}
  mul_mem' {f g} hf hg γ := by
    change (f ∘ₗ g) ∘ₗ M.galoisOnLevel U γ = M.galoisOnLevel U γ ∘ₗ (f ∘ₗ g)
    rw [LinearMap.comp_assoc, hg γ, ← LinearMap.comp_assoc, hf γ, LinearMap.comp_assoc]
  one_mem' γ := by
    change LinearMap.id ∘ₗ M.galoisOnLevel U γ = M.galoisOnLevel U γ ∘ₗ LinearMap.id
    simp
  add_mem' {f g} hf hg γ := by rw [LinearMap.add_comp, LinearMap.comp_add, hf γ, hg γ]
  zero_mem' γ := by simp
  algebraMap_mem' r γ := by ext v; simp [Algebra.algebraMap_eq_smul_one]

/-- Membership characterization for `GaloisEquivariantEnd`. -/
theorem mem_galoisEquivariantEnd_iff (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    {f : Module.End E (M.levelInvariants U)} :
    f ∈ GaloisEquivariantEnd M U ↔
      ∀ γ : ΓF, f ∘ₗ M.galoisOnLevel U γ = M.galoisOnLevel U γ ∘ₗ f := by
  rfl

/-- Pointwise membership characterization for `GaloisEquivariantEnd`. -/
theorem mem_galoisEquivariantEnd_iff_apply (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    {f : Module.End E (M.levelInvariants U)} :
    f ∈ GaloisEquivariantEnd M U ↔
      ∀ (γ : ΓF) (v : M.levelInvariants U), f (M.galoisOnLevel U γ v) = M.galoisOnLevel U γ (f v) :=
  ⟨fun hf γ v ↦ DFunLike.congr_fun (hf γ) v, fun hf γ ↦ LinearMap.ext (hf γ)⟩

end AdelicGaloisRep

/-! ### Section 2: Hecke Correspondence Span `(p₁, g^*, p₂)` and Double-Coset Operators -/

section HeckeCorrespondence

variable {E Gf ΓF V : Type*} [CommRing E] [Group Gf] [Group ΓF] [AddCommGroup V] [Module E V]

private theorem mem_conjAct_smul_iff (U : Subgroup Gf) (g x : Gf) :
    x ∈ ConjAct.toConjAct g • U ↔ g⁻¹ * x * g ∈ U := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, inv_inv]

/-- `Subgroup.heckeInterLevel U g` from `AdelicQuotient` coincides with
`U ⊓ (ConjAct.toConjAct g • U)`. -/
theorem heckeInterLevel_eq_inf_conjAct (U : Subgroup Gf) (g : Gf) :
    U.heckeInterLevel g = U ⊓ (ConjAct.toConjAct g • U) := by
  ext x
  rw [Subgroup.mem_heckeInterLevel_iff, Subgroup.mem_inf, mem_conjAct_smul_iff]

/-- Inside `U`, the subgroup `(U ⊓ (ConjAct.toConjAct g • U)).subgroupOf U` equals
`(ConjAct.toConjAct g • U).subgroupOf U`. -/
theorem inf_conjAct_subgroupOf_eq (U : Subgroup Gf) (g : Gf) :
    (U ⊓ (ConjAct.toConjAct g • U)).subgroupOf U = (ConjAct.toConjAct g • U).subgroupOf U := by
  ext u
  simp [Subgroup.mem_subgroupOf]

/-- Inside `U`, the subgroup `(U.heckeInterLevel g).subgroupOf U` equals
`(ConjAct.toConjAct g • U).subgroupOf U`. -/
theorem heckeInterLevel_subgroupOf_eq (U : Subgroup Gf) (g : Gf) :
    (U.heckeInterLevel g).subgroupOf U = (ConjAct.toConjAct g • U).subgroupOf U := by
  rw [heckeInterLevel_eq_inf_conjAct, inf_conjAct_subgroupOf_eq]

/-- The adelic Hecke degree `U.adelicHeckeDegree g` coincides with the double-coset degree
`(HeckeCoset.mk U U g).degree`. -/
theorem adelicHeckeDegree_eq_degree {Δ : Submonoid Gf} (U : Subgroup Gf) (g : Δ) :
    U.adelicHeckeDegree (g : Gf) = (HeckeCoset.mk U U g).degree := by
  rw [Subgroup.adelicHeckeDegree_def, HeckeCoset.degree_mk, Subgroup.relIndex, Subgroup.relIndex,
    heckeInterLevel_subgroupOf_eq]

namespace AdelicGaloisRep

/-- The pullback map `p^* : M.levelInvariants U →ₗ[E] M.levelInvariants U'` induced by a level
inclusion `U' ≤ U`. -/
noncomputable def levelPullback (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf} (h : U' ≤ U) :
    M.levelInvariants U →ₗ[E] M.levelInvariants U' :=
  Submodule.inclusion (M.levelInvariants_mono h)

/-- Definitional equation for `levelPullback`. -/
theorem levelPullback_def (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf} (h : U' ≤ U) :
    M.levelPullback h = Submodule.inclusion (M.levelInvariants_mono h) := by
  rfl

/-- Coercion of `M.levelPullback h v` back to `V`. -/
@[simp]
theorem coe_levelPullback_apply (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (h : U' ≤ U) (v : M.levelInvariants U) :
    (M.levelPullback h v : V) = v.1 := by
  rfl

/-- `levelPullback` along the identity inclusion is `LinearMap.id`. -/
@[simp]
theorem levelPullback_id (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) :
    M.levelPullback (le_refl U) = LinearMap.id := by
  ext v; rfl

/-- Functoriality of `levelPullback` along composed inclusions `U'' ≤ U' ≤ U`. -/
@[simp]
theorem levelPullback_comp (M : AdelicGaloisRep E Gf ΓF V) {U'' U' U : Subgroup Gf}
    (h₁ : U'' ≤ U') (h₂ : U' ≤ U) :
    (M.levelPullback h₁).comp (M.levelPullback h₂) = M.levelPullback (h₁.trans h₂) := by
  ext v; rfl

/-- `levelPullback` commutes with the restricted Galois action. -/
theorem levelPullback_comm_galois (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (h : U' ≤ U) (γ : ΓF) :
    M.levelPullback h ∘ₗ M.galoisOnLevel U γ = M.galoisOnLevel U' γ ∘ₗ M.levelPullback h := by
  ext v; rfl

/-- The sheaf transition map `g^* ∘ p₂^*` sending `v ∈ M.levelInvariants U` to `g • v` in
`M.levelInvariants (U ⊓ (ConjAct.toConjAct g • U))`. -/
def sheafTransition (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) (g : Gf) :
    M.levelInvariants U →ₗ[E] M.levelInvariants (U ⊓ (ConjAct.toConjAct g • U)) where
  toFun v := ⟨M.adelicRep g v.1, by
    rw [M.mem_levelInvariants_iff]
    intro u hu
    have hconj : g⁻¹ * u * g ∈ U := (mem_conjAct_smul_iff U g u).mp hu.2
    have hmul : u * g = g * (g⁻¹ * u * g) := by group
    rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp,
      (M.mem_levelInvariants_iff U).mp v.2 _ hconj]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Coercion of `M.sheafTransition U g v` back to `V`. -/
@[simp]
theorem coe_sheafTransition_apply (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) (g : Gf)
    (v : M.levelInvariants U) :
    (M.sheafTransition U g v : V) = M.adelicRep g v.1 := by
  rfl

/-- `sheafTransition` commutes with the restricted Galois action. -/
theorem sheafTransition_comm_galois (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf) (g : Gf)
    (γ : ΓF) :
    M.sheafTransition U g ∘ₗ M.galoisOnLevel U γ =
      M.galoisOnLevel (U ⊓ (ConjAct.toConjAct g • U)) γ ∘ₗ M.sheafTransition U g := by
  ext v; exact M.comm_apply g γ v.1

private theorem adelicRep_eq_of_mk_eq (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (w : M.levelInvariants U') {a b : U}
    (hab : (a : U ⧸ U'.subgroupOf U) = (b : U ⧸ U'.subgroupOf U)) :
    M.adelicRep (a : Gf) w.1 = M.adelicRep (b : Gf) w.1 := by
  rw [QuotientGroup.eq] at hab
  have hmem : (b : Gf)⁻¹ * (a : Gf) ∈ U' := by
    simpa [Subgroup.mem_subgroupOf] using (U'.subgroupOf U).inv_mem hab
  have hmul : (a : Gf) = (b : Gf) * ((b : Gf)⁻¹ * (a : Gf)) := by group
  conv_lhs => rw [hmul]
  rw [map_mul, mul_apply_eq_comp, (M.mem_levelInvariants_iff U').mp w.2 _ hmem]

private theorem sum_coset_mem_levelInvariants (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    [Fintype (U ⧸ U'.subgroupOf U)] (w : M.levelInvariants U') :
    (∑ q : U ⧸ U'.subgroupOf U, M.adelicRep (q.out : Gf) w.1) ∈ M.levelInvariants U := by
  rw [M.mem_levelInvariants_iff U]
  intro u hu
  let uU : U := ⟨u, hu⟩
  rw [map_sum]
  have hterm : ∀ q : U ⧸ U'.subgroupOf U,
      M.adelicRep u (M.adelicRep (q.out : Gf) w.1) =
        M.adelicRep (((uU • q).out : U) : Gf) w.1 := by
    intro q
    rw [← mul_apply_eq_comp, ← map_mul]
    have hmk : ((uU * q.out : U) : U ⧸ U'.subgroupOf U) =
        (((uU • q).out : U) : U ⧸ U'.subgroupOf U) := by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    exact M.adelicRep_eq_of_mk_eq w hmk
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q]
  exact Fintype.sum_equiv (MulAction.toPerm uU) _ _ fun _ ↦ rfl

/-- The finite-index trace pushforward `(p₁)_* : M.levelInvariants U' →ₗ[E] M.levelInvariants U`
summing over left coset representatives `U ⧸ U'.subgroupOf U`. -/
noncomputable def levelTrace (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (_h : U' ≤ U) [Fintype (U ⧸ U'.subgroupOf U)] :
    M.levelInvariants U' →ₗ[E] M.levelInvariants U where
  toFun w := ⟨∑ q : U ⧸ U'.subgroupOf U, M.adelicRep (q.out : Gf) w.1,
    M.sum_coset_mem_levelInvariants w⟩
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.smul_sum]

/-- Coercion of `M.levelTrace h w` back to `V`. -/
@[simp]
theorem coe_levelTrace_apply (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (h : U' ≤ U) [Fintype (U ⧸ U'.subgroupOf U)] (w : M.levelInvariants U') :
    (M.levelTrace h w : V) = ∑ q : U ⧸ U'.subgroupOf U, M.adelicRep (q.out : Gf) w.1 := by
  rfl

/-- `levelTrace` is independent of the choice of left coset representatives. -/
theorem levelTrace_eq_sum_of_rep (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (h : U' ≤ U) [Fintype (U ⧸ U'.subgroupOf U)]
    (r : U ⧸ U'.subgroupOf U → U) (hr : ∀ q, (r q : U ⧸ U'.subgroupOf U) = q)
    (w : M.levelInvariants U') :
    (M.levelTrace h w : V) = ∑ q : U ⧸ U'.subgroupOf U, M.adelicRep (r q : Gf) w.1 := by
  rw [coe_levelTrace_apply]
  refine Finset.sum_congr rfl fun q _ ↦ M.adelicRep_eq_of_mk_eq w ?_
  rw [QuotientGroup.out_eq', hr q]

/-- `levelTrace` commutes with the restricted Galois action. -/
theorem levelTrace_comm_galois (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (h : U' ≤ U) [Fintype (U ⧸ U'.subgroupOf U)] (γ : ΓF) :
    M.levelTrace h ∘ₗ M.galoisOnLevel U' γ = M.galoisOnLevel U γ ∘ₗ M.levelTrace h := by
  ext w
  simp only [LinearMap.comp_apply, coe_levelTrace_apply, coe_galoisOnLevel_apply, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ M.comm_apply (q.out : Gf) γ w.1

/-- On `U`-invariants, `levelTrace h ∘ levelPullback h` is multiplication by the index
`Fintype.card (U ⧸ U'.subgroupOf U)`. -/
theorem levelTrace_comp_levelPullback (M : AdelicGaloisRep E Gf ΓF V) {U' U : Subgroup Gf}
    (h : U' ≤ U) [Fintype (U ⧸ U'.subgroupOf U)] :
    (M.levelTrace h).comp (M.levelPullback h) =
      (Fintype.card (U ⧸ U'.subgroupOf U) : E) • LinearMap.id := by
  ext v
  simp only [LinearMap.comp_apply, coe_levelTrace_apply, coe_levelPullback_apply,
    LinearMap.smul_apply, LinearMap.id_apply, SetLike.val_smul]
  have hterm : ∀ q : U ⧸ U'.subgroupOf U, M.adelicRep (q.out : Gf) v.1 = v.1 := fun q ↦
    (M.mem_levelInvariants_iff U).mp v.2 (q.out : Gf) q.out.2
  simp [hterm, Nat.cast_smul_eq_nsmul]

private def decompQuotientEquivInf (U : Subgroup Gf) (g : Gf) :
    DoubleCoset.DecompQuotient U U g ≃ U ⧸ (U ⊓ (ConjAct.toConjAct g • U)).subgroupOf U where
  toFun := Quotient.lift QuotientGroup.mk fun _ _ h ↦
    QuotientGroup.eq.mpr ((inf_conjAct_subgroupOf_eq U g).symm ▸ QuotientGroup.leftRel_apply.mp h)
  invFun := Quotient.lift QuotientGroup.mk fun _ _ h ↦
    QuotientGroup.eq.mpr ((inf_conjAct_subgroupOf_eq U g) ▸ QuotientGroup.leftRel_apply.mp h)
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl

/-- The geometric Hecke correspondence operator `T(U g U) = (p₁)_* ∘ g^* ∘ p₂^*` on
`M.levelInvariants U` for a double coset `D : HeckeCoset Δ U U`. -/
noncomputable def heckeOp (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D : HeckeCoset Δ U U) :
    Module.End E (M.levelInvariants U) :=
  let _ : Fintype (U ⧸ (U ⊓ (ConjAct.toConjAct (D.rep : Gf) • U)).subgroupOf U) :=
    Fintype.ofEquiv (DoubleCoset.DecompQuotient U U (D.rep : Gf))
      (decompQuotientEquivInf U (D.rep : Gf))
  (M.levelTrace inf_le_left).comp (M.sheafTransition U (D.rep : Gf))

/-- `heckeOp` equals `levelTrace inf_le_left ∘ₗ sheafTransition` for any `Fintype` instance on the
coset quotient. -/
theorem heckeOp_eq_levelTrace_comp_sheafTransition (M : AdelicGaloisRep E Gf ΓF V)
    {Δ : Submonoid Gf} (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D : HeckeCoset Δ U U)
    [Fintype (U ⧸ (U ⊓ (ConjAct.toConjAct (D.rep : Gf) • U)).subgroupOf U)] :
    M.heckeOp U D = (M.levelTrace inf_le_left).comp (M.sheafTransition U (D.rep : Gf)) := by
  ext v
  simp only [heckeOp, LinearMap.comp_apply, coe_levelTrace_apply, coe_sheafTransition_apply]
  exact Finset.sum_congr (by ext q; simp) fun _ _ ↦ rfl

/-- Explicit coset-sum formula for `M.heckeOp U D` over `DoubleCoset.DecompQuotient U U D.rep`. -/
theorem coe_heckeOp_apply (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D : HeckeCoset Δ U U) (v : M.levelInvariants U) :
    (M.heckeOp U D v : V) =
      ∑ q : DoubleCoset.DecompQuotient U U (D.rep : Gf),
        M.adelicRep ((q.out : Gf) * (D.rep : Gf)) v.1 := by
  let _ : Fintype (U ⧸ (U ⊓ (ConjAct.toConjAct (D.rep : Gf) • U)).subgroupOf U) :=
    Fintype.ofEquiv (DoubleCoset.DecompQuotient U U (D.rep : Gf))
      (decompQuotientEquivInf U (D.rep : Gf))
  rw [M.heckeOp_eq_levelTrace_comp_sheafTransition U D, LinearMap.comp_apply, coe_levelTrace_apply,
    coe_sheafTransition_apply]
  refine (Fintype.sum_equiv (decompQuotientEquivInf U (D.rep : Gf)) _ _ fun q ↦ ?_).symm
  rw [map_mul, mul_apply_eq_comp]
  refine M.adelicRep_eq_of_mk_eq (U' := U ⊓ (ConjAct.toConjAct (D.rep : Gf) • U))
    (M.sheafTransition U (D.rep : Gf) v) ?_
  rw [QuotientGroup.out_eq']
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rfl

private def decompQuotientShiftEquiv (U : Subgroup Gf) {h : Gf} (u₁ u₂ : U) :
    DoubleCoset.DecompQuotient U U ((u₁ : Gf) * h * (u₂ : Gf)) ≃
      DoubleCoset.DecompQuotient U U h where
  toFun := Quotient.lift (fun u : U ↦ QuotientGroup.mk (u * u₁)) fun a b hab ↦ by
    have hab' := (mem_conjAct_smul_iff U _ _).mp
      (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))
    rw [QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.mpr ((mem_conjAct_smul_iff U h _).mpr ?_)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hab' ⊢
    have hconj : h⁻¹ * (((u₁ : Gf)⁻¹ * (a : Gf)⁻¹) * ((b : Gf) * (u₁ : Gf))) * h =
        (u₂ : Gf) * (((u₁ : Gf) * h * (u₂ : Gf))⁻¹ * ((a : Gf)⁻¹ * (b : Gf)) *
          ((u₁ : Gf) * h * (u₂ : Gf))) * (u₂ : Gf)⁻¹ := by group
    rw [mul_inv_rev, hconj]; exact U.mul_mem (U.mul_mem u₂.2 hab') (U.inv_mem u₂.2)
  invFun := Quotient.lift (fun u : U ↦ QuotientGroup.mk (u * u₁⁻¹)) fun a b hab ↦ by
    have hab' := (mem_conjAct_smul_iff U _ _).mp
      (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))
    rw [QuotientGroup.eq]
    refine Subgroup.mem_subgroupOf.mpr ((mem_conjAct_smul_iff U _ _).mpr ?_)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hab' ⊢
    have hconj : ((u₁ : Gf) * h * (u₂ : Gf))⁻¹ *
        (((a : Gf) * (u₁ : Gf)⁻¹)⁻¹ * ((b : Gf) * (u₁ : Gf)⁻¹)) * ((u₁ : Gf) * h * (u₂ : Gf)) =
        (u₂ : Gf)⁻¹ * (h⁻¹ * ((a : Gf)⁻¹ * (b : Gf)) * h) * (u₂ : Gf) := by group
    rw [hconj]; exact U.mul_mem (U.mul_mem (U.inv_mem u₂.2) hab') u₂.2
  left_inv := Quotient.ind fun u ↦ by change QuotientGroup.mk (u * u₁ * u₁⁻¹) = _; simp
  right_inv := Quotient.ind fun u ↦ by change QuotientGroup.mk (u * u₁⁻¹ * u₁) = _; simp

private theorem decompQuotientShiftEquiv_out_rel (U : Subgroup Gf) {h : Gf} (u₁ u₂ : U)
    (q : DoubleCoset.DecompQuotient U U ((u₁ : Gf) * h * (u₂ : Gf))) :
    (((decompQuotientShiftEquiv U u₁ u₂ q).out : Gf) * h)⁻¹ *
      ((q.out : Gf) * ((u₁ : Gf) * h * (u₂ : Gf))) ∈ U := by
  have heq : (QuotientGroup.mk (q.out * u₁) : DoubleCoset.DecompQuotient U U h) =
      QuotientGroup.mk (decompQuotientShiftEquiv U u₁ u₂ q).out := by
    rw [QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hconj := (mem_conjAct_smul_iff U h _).mp
    (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp heq))
  have hrel : (((decompQuotientShiftEquiv U u₁ u₂ q).out : Gf) * h)⁻¹ *
      ((q.out : Gf) * ((u₁ : Gf) * h * (u₂ : Gf))) =
      (h⁻¹ * (((q.out * u₁ : U) : Gf)⁻¹ * ((decompQuotientShiftEquiv U u₁ u₂ q).out : Gf)) *
        h)⁻¹ * (u₂ : Gf) := by
    simp only [Subgroup.coe_mul]; group
  rw [hrel]; exact U.mul_mem (U.inv_mem hconj) u₂.2

private theorem decompQuotient_sum_eq_of_eq_mul (M : AdelicGaloisRep E Gf ΓF V) (U : Subgroup Gf)
    {d g : Gf} (u₁ u₂ : U) (hd : d = (u₁ : Gf) * g * (u₂ : Gf))
    [Fintype (DoubleCoset.DecompQuotient U U d)] [Fintype (DoubleCoset.DecompQuotient U U g)]
    (v : M.levelInvariants U) :
    (∑ q : DoubleCoset.DecompQuotient U U d, M.adelicRep ((q.out : Gf) * d) v.1) =
      ∑ q : DoubleCoset.DecompQuotient U U g, M.adelicRep ((q.out : Gf) * g) v.1 := by
  subst hd
  refine Fintype.sum_equiv (decompQuotientShiftEquiv U u₁ u₂) _ _ fun q ↦ ?_
  let w := (((decompQuotientShiftEquiv U u₁ u₂ q).out : Gf) * g)⁻¹ *
    ((q.out : Gf) * ((u₁ : Gf) * g * (u₂ : Gf)))
  have hw : w ∈ U := decompQuotientShiftEquiv_out_rel U u₁ u₂ q
  have hmul : (q.out : Gf) * ((u₁ : Gf) * g * (u₂ : Gf)) =
      ((decompQuotientShiftEquiv U u₁ u₂ q).out : Gf) * g * w := by
    dsimp only [w]; group
  rw [hmul, map_mul, mul_apply_eq_comp, (M.mem_levelInvariants_iff U).mp v.2 w hw]

/-- Representative-independent formula for `M.heckeOp U D`: for any `g : Δ` with
`HeckeCoset.mk U U g = D`, `M.heckeOp U D v` is the sum over `DecompQuotient U U g`. -/
theorem heckeOp_eq_sum_rep (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] {D : HeckeCoset Δ U U} {g : Δ}
    (hg : HeckeCoset.mk U U g = D) (v : M.levelInvariants U) :
    (M.heckeOp U D v : V) =
      ∑ q : DoubleCoset.DecompQuotient U U (g : Gf),
        M.adelicRep ((q.out : Gf) * (g : Gf)) v.1 := by
  rw [M.coe_heckeOp_apply U D v]
  have hmem : (D.rep : Gf) ∈ DoubleCoset.doubleCoset (g : Gf) (U : Set Gf) U := by
    rw [← HeckeCoset.eq_iff.mp ((HeckeCoset.mk_rep D).trans hg.symm)]
    exact DoubleCoset.mem_doubleCoset_self U U (D.rep : Gf)
  rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨u₁, hu₁, u₂, hu₂, hEq⟩
  exact M.decompQuotient_sum_eq_of_eq_mul U ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq v

/-- Every Hecke correspondence operator `M.heckeOp U D` commutes with the Galois action. -/
theorem heckeOp_comm_galois (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D : HeckeCoset Δ U U) :
    M.heckeOp U D ∈ GaloisEquivariantEnd M U := by
  let _ : Fintype (U ⧸ (U ⊓ (ConjAct.toConjAct (D.rep : Gf) • U)).subgroupOf U) :=
    Fintype.ofEquiv (DoubleCoset.DecompQuotient U U (D.rep : Gf))
      (decompQuotientEquivInf U (D.rep : Gf))
  rw [mem_galoisEquivariantEnd_iff, M.heckeOp_eq_levelTrace_comp_sheafTransition U D]
  intro γ
  rw [LinearMap.comp_assoc, M.sheafTransition_comm_galois, ← LinearMap.comp_assoc,
    M.levelTrace_comm_galois, LinearMap.comp_assoc]

private theorem heckeOp_mk_of_mem (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (g : Δ) (hg : (g : Gf) ∈ U) :
    M.heckeOp U (HeckeCoset.mk U U g) = LinearMap.id := by
  ext v
  rw [M.heckeOp_eq_sum_rep U rfl v, LinearMap.id_apply]
  have : Subsingleton (DoubleCoset.DecompQuotient U U (g : Gf)) :=
    DoubleCoset.subsingleton_decompQuotient_of_mem hg
  let q₀ : DoubleCoset.DecompQuotient U U (g : Gf) := QuotientGroup.mk 1
  rw [Finset.sum_eq_single q₀
    (fun b _ hb ↦ absurd (Subsingleton.elim b q₀) hb) (fun h ↦ absurd (Finset.mem_univ _) h)]
  exact (M.mem_levelInvariants_iff U).mp v.2 _ (U.mul_mem q₀.out.2 hg)

/-- The identity double coset `1 = U 1 U` acts as the identity operator on `M.levelInvariants U`. -/
@[simp]
theorem heckeOp_one (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] :
    M.heckeOp U (1 : HeckeCoset Δ U U) = LinearMap.id := by
  rw [HeckeCoset.one_def]
  exact M.heckeOp_mk_of_mem U ⟨1, Δ.one_mem⟩ U.one_mem

private theorem exists_decompQuotient_mk_eq_of_mem_doubleCoset (U : Subgroup Gf) (h : Gf)
    {x : Gf} (hx : x ∈ DoubleCoset.doubleCoset h (U : Set Gf) U) :
    ∃ k : DoubleCoset.DecompQuotient U U h,
      (x : Gf ⧸ U) = (((k.out : Gf) * h : Gf) : Gf ⧸ U) := by
  rcases DoubleCoset.mem_doubleCoset.mp hx with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  let k : DoubleCoset.DecompQuotient U U h := QuotientGroup.mk ⟨u₁, hu₁⟩
  refine ⟨k, ?_⟩
  have hk' : (QuotientGroup.mk k.out : DoubleCoset.DecompQuotient U U h) =
      QuotientGroup.mk ⟨u₁, hu₁⟩ := QuotientGroup.out_eq' k
  have hk := (mem_conjAct_smul_iff U h _).mp (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hk'))
  rw [QuotientGroup.eq]
  have hrel : (u₁ * h * u₂)⁻¹ * ((k.out : Gf) * h) =
      u₂⁻¹ * (h⁻¹ * ((k.out : Gf)⁻¹ * u₁) * h)⁻¹ := by group
  rw [hrel]; exact U.mul_mem (U.inv_mem hu₂) (U.inv_mem hk)

private theorem decompQuotient_mk_mul_injective (U : Subgroup Gf) (h : Gf) :
    Function.Injective fun k : DoubleCoset.DecompQuotient U U h ↦
      (((k.out : Gf) * h : Gf) : Gf ⧸ U) := by
  intro k₁ k₂ hk
  rw [QuotientGroup.eq] at hk
  have hmem : (k₁.out : Gf)⁻¹ * (k₂.out : Gf) ∈ ConjAct.toConjAct h • U := by
    refine (mem_conjAct_smul_iff U h _).mpr ?_
    have hrel : h⁻¹ * ((k₁.out : Gf)⁻¹ * (k₂.out : Gf)) * h =
        ((k₁.out : Gf) * h)⁻¹ * ((k₂.out : Gf) * h) := by group
    rw [hrel]; exact hk
  have hq : (QuotientGroup.mk k₁.out : DoubleCoset.DecompQuotient U U h) =
      QuotientGroup.mk k₂.out := QuotientGroup.eq.mpr hmem
  simpa [QuotientGroup.out_eq'] using hq

/-- Composition of two double-coset Hecke operators expands via the Hecke structure constants. -/
theorem heckeOp_comp_eq_sum (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D₁ D₂ : HeckeCoset Δ U U) :
    (M.heckeOp U D₁).comp (M.heckeOp U D₂) =
      ∑ C ∈ (HeckeCosetModule.structureConstants E U U U D₁.rep D₂.rep).support,
        HeckeCosetModule.structureConstants E U U U D₁.rep D₂.rep C • M.heckeOp U C := by
  classical
  ext v
  let g₁ : Δ := D₁.rep
  let g₂ : Δ := D₂.rep
  let S : Finset (HeckeCoset Δ U U) := Finset.univ.image (HeckeCoset.mulMap U U U g₁ g₂)
  let x : DoubleCoset.DecompQuotient U U (g₁ : Gf) × DoubleCoset.DecompQuotient U U (g₂ : Gf) →
      Gf := fun p ↦ (p.1.out : Gf) * (g₁ : Gf) * ((p.2.out : Gf) * (g₂ : Gf))
  have hlhs : (((M.heckeOp U D₁).comp (M.heckeOp U D₂)) v : V) =
      ∑ p : DoubleCoset.DecompQuotient U U (g₁ : Gf) × DoubleCoset.DecompQuotient U U (g₂ : Gf),
        M.adelicRep (x p) v.1 := by
    simp only [LinearMap.comp_apply, M.coe_heckeOp_apply U D₁, M.coe_heckeOp_apply U D₂, map_sum]
    rw [← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun p _ ↦ by rw [← mul_apply_eq_comp, ← map_mul]
  have hpart₁ : (∑ p : DoubleCoset.DecompQuotient U U (g₁ : Gf) ×
        DoubleCoset.DecompQuotient U U (g₂ : Gf), M.adelicRep (x p) v.1) =
      ∑ C ∈ S, ∑ p ∈ Finset.univ.filter (fun p ↦ HeckeCoset.mulMap U U U g₁ g₂ p = C),
        M.adelicRep (x p) v.1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
      (g := HeckeCoset.mulMap U U U g₁ g₂)
        (fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p))]
  have hfiber : ∀ C ∈ S,
      (∑ p ∈ Finset.univ.filter (fun p ↦ HeckeCoset.mulMap U U U g₁ g₂ p = C),
          M.adelicRep (x p) v.1) =
        HeckeCosetModule.structureConstants E U U U g₁ g₂ C • (M.heckeOp U C v : V) := by
    intro C _
    rw [M.coe_heckeOp_apply U C v, HeckeCosetModule.structureConstants_apply, Finset.smul_sum]
    have hx_mem : ∀ p : {p // HeckeCoset.mulMap U U U g₁ g₂ p = C},
        x p.1 ∈ DoubleCoset.doubleCoset (C.rep : Gf) (U : Set Gf) U := fun p ↦ by
      have hmk : HeckeCoset.mk U U ⟨x p.1, Δ.mul_mem
          (Δ.mul_mem (IsHeckeTriple.mem_of_mem_left U p.1.1.out.2) g₁.2)
          (Δ.mul_mem (IsHeckeTriple.mem_of_mem_left U p.1.2.out.2) g₂.2)⟩ =
          HeckeCoset.mk U U C.rep := by
        rw [← HeckeCoset.mulMap_eq_mk U U U g₁ g₂ p.1, p.2, HeckeCoset.mk_rep]
      rw [← HeckeCoset.eq_iff.mp hmk]
      exact DoubleCoset.mem_doubleCoset_self U U (x p.1)
    let fC : {p // HeckeCoset.mulMap U U U g₁ g₂ p = C} →
        DoubleCoset.DecompQuotient U U (C.rep : Gf) := fun p ↦
      (exists_decompQuotient_mk_eq_of_mem_doubleCoset U (C.rep : Gf) (hx_mem p)).choose
    have hfC_spec : ∀ p : {p // HeckeCoset.mulMap U U U g₁ g₂ p = C},
        (x p.1 : Gf ⧸ U) = (((fC p).out : Gf) * (C.rep : Gf) : Gf ⧸ U) := fun p ↦
      (exists_decompQuotient_mk_eq_of_mem_doubleCoset U (C.rep : Gf) (hx_mem p)).choose_spec
    have hsum_attach :
        (∑ p ∈ Finset.univ.filter (fun p ↦ HeckeCoset.mulMap U U U g₁ g₂ p = C),
            M.adelicRep (x p) v.1) =
          ∑ p : {p // HeckeCoset.mulMap U U U g₁ g₂ p = C}, M.adelicRep (x p.1) v.1 :=
      Finset.sum_subtype (Finset.univ.filter fun p ↦ HeckeCoset.mulMap U U U g₁ g₂ p = C)
        (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun p ↦ M.adelicRep (x p) v.1)
    rw [hsum_attach, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fC) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ p ∈ Finset.univ.filter (fun p ↦ fC p = k),
        M.adelicRep (x p.1) v.1 = M.adelicRep ((k.out : Gf) * (C.rep : Gf)) v.1 := by
      intro p hp
      have hq : (x p.1 : Gf ⧸ U) = (((k.out : Gf) * (C.rep : Gf) : Gf) : Gf ⧸ U) := by
        rw [← (Finset.mem_filter.mp hp).2]; exact hfC_spec p
      rw [QuotientGroup.eq] at hq
      let w := ((k.out : Gf) * (C.rep : Gf))⁻¹ * x p.1
      have hw : w ∈ U := by simpa [w, mul_assoc] using U.inv_mem hq
      have hmul : x p.1 = (k.out : Gf) * (C.rep : Gf) * w := by dsimp only [w]; group
      rw [hmul, map_mul, mul_apply_eq_comp, (M.mem_levelInvariants_iff U).mp v.2 w hw]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul E]
    congr 1
    rw [← DoubleCoset.multiplicity_mul_left k.out.2, DoubleCoset.multiplicity_def,
      Nat.card_eq_fintype_card, ← Fintype.card_coe]
    let eCard :
        {p : {p // HeckeCoset.mulMap U U U g₁ g₂ p = C} //
          p ∈ Finset.univ.filter (fun p ↦ fC p = k)} ≃
        {p : DoubleCoset.DecompQuotient U U (g₁ : Gf) × DoubleCoset.DecompQuotient U U (g₂ : Gf) |
          (((p.1.out : Gf) * (g₁ : Gf) * ((p.2.out : Gf) * (g₂ : Gf)) : Gf) : Gf ⧸ U) =
            (((k.out : Gf) * (C.rep : Gf) : Gf) : Gf ⧸ U)} :=
      { toFun := fun p ↦ ⟨p.1.1, (hfC_spec p.1).trans (by rw [(Finset.mem_filter.mp p.2).2])⟩
        invFun := fun p ↦ ⟨⟨p.1, by
          have hd : (k.out : Gf) * (C.rep : Gf) ∈ Δ :=
            Δ.mul_mem (IsHeckeTriple.mem_of_mem_left U k.out.2) C.rep.2
          have hmk := HeckeCoset.mulMap_eq_of_mk_eq (H₁ := U) (H₂ := U) (H₃ := U)
            (g₁ := g₁) (g₂ := g₂) (d := ⟨(k.out : Gf) * (C.rep : Gf), hd⟩) p.2
          have hC : HeckeCoset.mk U U ⟨(k.out : Gf) * (C.rep : Gf), hd⟩ =
              HeckeCoset.mk U U C.rep :=
            HeckeCoset.eq_iff.mpr (DoubleCoset.doubleCoset_eq_of_mem
              (DoubleCoset.mem_doubleCoset.mpr ⟨k.out, k.out.2, 1, U.one_mem, by simp⟩))
          exact hmk.trans (hC.trans (HeckeCoset.mk_rep C))⟩, by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          apply decompQuotient_mk_mul_injective U (C.rep : Gf)
          dsimp only
          rw [← hfC_spec]; exact p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact congrArg (Nat.cast : ℕ → E) (Fintype.card_congr eCard)
  have hsum_sub :
      (∑ C ∈ S, HeckeCosetModule.structureConstants E U U U g₁ g₂ C • (M.heckeOp U C v : V)) =
        ∑ C ∈ (HeckeCosetModule.structureConstants E U U U g₁ g₂).support,
          HeckeCosetModule.structureConstants E U U U g₁ g₂ C • (M.heckeOp U C v : V) := by
    refine (Finset.sum_subset (HeckeCosetModule.support_structureConstants_subset E g₁ g₂)
      fun C _ hC ↦ ?_).symm
    rw [HeckeCosetModule.notMem_support_iff.mp hC, zero_smul]
  rw [hlhs, hpart₁, Finset.sum_congr rfl hfiber, hsum_sub, LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

private theorem of_symm_apply {Δ : Submonoid Gf} (U : Subgroup Gf) (f : 𝕋 Δ U E)
    (D : HeckeCoset Δ U U) :
    HeckeCosetModule.of.symm f D = f D := by
  rw [← HeckeCosetModule.of_apply, Equiv.apply_symm_apply]

/-- The `E`-linear map from `𝕋 Δ U E` into `GaloisEquivariantEnd M U` sending `single E D c` to
`c • M.heckeOp U D`. -/
noncomputable def heckeLinearMap (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] :
    𝕋 Δ U E →ₗ[E] GaloisEquivariantEnd M U :=
  (Finsupp.linearCombination E fun D : HeckeCoset Δ U U ↦
    (⟨M.heckeOp U D, M.heckeOp_comm_galois U D⟩ : GaloisEquivariantEnd M U)).comp
    ({ toFun := HeckeCosetModule.of.symm
       map_add' := fun f g ↦ by ext D; simp [of_symm_apply, HeckeCosetModule.add_apply]
       map_smul' := fun r f ↦ by ext D; simp [of_symm_apply, HeckeCosetModule.smul_apply] } :
      𝕋 Δ U E →ₗ[E] (HeckeCoset Δ U U →₀ E))

/-- Evaluation of `M.heckeLinearMap U` on a basis element `HeckeCosetModule.single E D c`. -/
@[simp]
theorem heckeLinearMap_single (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D : HeckeCoset Δ U U) (c : E) :
    M.heckeLinearMap U (HeckeCosetModule.single E D c) =
      c • ⟨M.heckeOp U D, M.heckeOp_comm_galois U D⟩ := by
  classical
  have hsingle : HeckeCosetModule.of.symm (HeckeCosetModule.single E D c) = Finsupp.single D c := by
    ext A
    rw [of_symm_apply, HeckeCosetModule.single_apply, Finsupp.single_apply]
  rw [heckeLinearMap, LinearMap.comp_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsingle, Finsupp.linearCombination_single]

/-- The associative unital `E`-algebra homomorphism `𝕋 Δ U E →ₐ[E] GaloisEquivariantEnd M U`. -/
noncomputable def heckeAlgebraHom (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] :
    𝕋 Δ U E →ₐ[E] GaloisEquivariantEnd M U :=
  AlgHom.ofLinearMap (M.heckeLinearMap U)
    (by rw [HeckeCosetModule.one_def, heckeLinearMap_single, one_smul]; ext v; simp)
    (LinearMap.map_mul_of_basis (M.heckeLinearMap U) fun D₁ D₂ ↦ by
      rw [HeckeCosetModule.single_mul_single, one_smul, one_smul, heckeLinearMap_single,
        heckeLinearMap_single, one_smul, one_smul]
      set sc := HeckeCosetModule.structureConstants E U U U D₁.rep D₂.rep
      conv_lhs => rw [HeckeCosetModule.eq_sum_smul_single sc]
      rw [map_sum]
      ext v
      have hval : (GaloisEquivariantEnd M U).val
          (∑ C ∈ sc.support, M.heckeLinearMap U (sc C • HeckeCosetModule.single E C 1)) =
          ∑ C ∈ sc.support, sc C • M.heckeOp U C := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [map_smul, heckeLinearMap_single, one_smul]
        rfl
      change (((GaloisEquivariantEnd M U).val
        (∑ C ∈ sc.support, M.heckeLinearMap U (sc C • HeckeCosetModule.single E C 1))) v : V) =
        (((M.heckeOp U D₁).comp (M.heckeOp U D₂)) v : V)
      rw [hval, M.heckeOp_comp_eq_sum U D₁ D₂])

/-- Evaluation of `M.heckeAlgebraHom U` on a basis element `HeckeCosetModule.single E D c`. -/
@[simp]
theorem coe_heckeAlgebraHom_single (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D : HeckeCoset Δ U U) (c : E) :
    (M.heckeAlgebraHom U (HeckeCosetModule.single E D c) : Module.End E (M.levelInvariants U)) =
      c • M.heckeOp U D := by
  change (M.heckeLinearMap U (HeckeCosetModule.single E D c)).1 = c • M.heckeOp U D
  rw [heckeLinearMap_single]; rfl

/-- The associative unital `E`-algebra homomorphism
`𝕋 Δ U E →ₐ[E] Module.End E (M.levelInvariants U)`. -/
noncomputable def heckeAlgebraEndHom (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] :
    𝕋 Δ U E →ₐ[E] Module.End E (M.levelInvariants U) :=
  (GaloisEquivariantEnd M U).val.comp (M.heckeAlgebraHom U)

/-- Evaluation of `M.heckeAlgebraEndHom U` on a basis element `HeckeCosetModule.single E D c`. -/
@[simp]
theorem heckeAlgebraEndHom_single (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (D : HeckeCoset Δ U U) (c : E) :
    M.heckeAlgebraEndHom U (HeckeCosetModule.single E D c) = c • M.heckeOp U D :=
  M.coe_heckeAlgebraHom_single U D c

/-- Every Hecke algebra element acts by a `ΓF`-equivariant endomorphism of `M.levelInvariants U`. -/
theorem heckeAlgebraEndHom_comm_galois (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (T : 𝕋 Δ U E) (γ : ΓF) :
    M.heckeAlgebraEndHom U T ∘ₗ M.galoisOnLevel U γ =
      M.galoisOnLevel U γ ∘ₗ M.heckeAlgebraEndHom U T :=
  (M.heckeAlgebraHom U T).2 γ

/-- When `g : Δ` lies in the normalizer of `U`, `M.heckeOp U (HeckeCoset.mk U U g)` acts simply by
`M.adelicRep g`. -/
theorem heckeOp_of_mem_normalizer (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    (U : Subgroup Gf) [IsHeckeTriple Δ U U] (g : Δ)
    (hg : (g : Gf) ∈ Subgroup.normalizer (U : Set Gf)) (v : M.levelInvariants U) :
    (M.heckeOp U (HeckeCoset.mk U U g) v : V) = M.adelicRep (g : Gf) v.1 := by
  rw [M.heckeOp_eq_sum_rep U rfl v]
  have hle : U ≤ ConjAct.toConjAct (g : Gf) • U := fun u hu ↦ by
    refine (mem_conjAct_smul_iff U (g : Gf) u).mpr ?_
    have hnorm := Subgroup.mem_normalizer_iff.mp hg ((g : Gf)⁻¹ * u * (g : Gf))
    have hconj : (g : Gf) * ((g : Gf)⁻¹ * u * (g : Gf)) * (g : Gf)⁻¹ = u := by group
    exact hnorm.mpr (hconj.symm ▸ hu)
  have : Subsingleton (DoubleCoset.DecompQuotient U U (g : Gf)) :=
    DoubleCoset.subsingleton_decompQuotient hle
  let q₀ : DoubleCoset.DecompQuotient U U (g : Gf) := QuotientGroup.mk 1
  rw [Finset.sum_eq_single q₀ (fun b _ hb ↦ absurd (Subsingleton.elim b q₀) hb)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hmem : (g : Gf)⁻¹ * (q₀.out : Gf) * (g : Gf) ∈ U :=
    (mem_conjAct_smul_iff U (g : Gf) _).mp (hle q₀.out.2)
  have hmul : (q₀.out : Gf) * (g : Gf) = (g : Gf) * ((g : Gf)⁻¹ * (q₀.out : Gf) * (g : Gf)) := by
    group
  rw [hmul, map_mul, mul_apply_eq_comp, (M.mem_levelInvariants_iff U).mp v.2 _ hmem]

/-- For `g : Δ` normalizing both `U'` and `U` with `U' ≤ U`, `levelPullback` intertwines the
corresponding degree-1 Hecke operators. -/
theorem levelPullback_comp_heckeOp_of_normalizer (M : AdelicGaloisRep E Gf ΓF V) {Δ : Submonoid Gf}
    {U' U : Subgroup Gf} (h : U' ≤ U) [IsHeckeTriple Δ U' U'] [IsHeckeTriple Δ U U]
    (g : Δ) (hg' : (g : Gf) ∈ Subgroup.normalizer (U' : Set Gf))
    (hg : (g : Gf) ∈ Subgroup.normalizer (U : Set Gf)) :
    (M.levelPullback h).comp (M.heckeOp U (HeckeCoset.mk U U g)) =
      (M.heckeOp U' (HeckeCoset.mk U' U' g)).comp (M.levelPullback h) := by
  ext v
  simp only [LinearMap.comp_apply, coe_levelPullback_apply]
  rw [M.heckeOp_of_mem_normalizer U g hg v,
    M.heckeOp_of_mem_normalizer U' g hg' (M.levelPullback h v), coe_levelPullback_apply]

end AdelicGaloisRep

end HeckeCorrespondence

/-! ### Section 3: Smoothness, Admissibility, and Direct-Limit Compatibility -/

section SmoothAdmissible

variable {E Gf ΓF V : Type*} [CommRing E] [Group Gf] [Group ΓF] [AddCommGroup V] [Module E V]

/-- A downward-directed family of level subgroups `ℒ` of `Gf`. -/
def IsLevelBasis (ℒ : Set (Subgroup Gf)) : Prop :=
  ℒ.Nonempty ∧ ∀ U₁ ∈ ℒ, ∀ U₂ ∈ ℒ, ∃ U₃ ∈ ℒ, U₃ ≤ U₁ ⊓ U₂

/-- Characterization of `IsLevelBasis`. -/
theorem isLevelBasis_iff (ℒ : Set (Subgroup Gf)) :
    IsLevelBasis ℒ ↔ ℒ.Nonempty ∧ ∀ U₁ ∈ ℒ, ∀ U₂ ∈ ℒ, ∃ U₃ ∈ ℒ, U₃ ≤ U₁ ⊓ U₂ :=
  Iff.rfl

/-- An `AdelicGaloisRep` is smooth with respect to a level family `ℒ` if every vector is fixed by
some level subgroup `U ∈ ℒ`. -/
def IsSmoothAdelicRep (ℒ : Set (Subgroup Gf)) (M : AdelicGaloisRep E Gf ΓF V) : Prop :=
  ∀ v : V, ∃ U ∈ ℒ, v ∈ M.levelInvariants U

/-- Characterization of `IsSmoothAdelicRep`. -/
theorem isSmoothAdelicRep_iff (ℒ : Set (Subgroup Gf)) (M : AdelicGaloisRep E Gf ΓF V) :
    IsSmoothAdelicRep ℒ M ↔ ∀ v : V, ∃ U ∈ ℒ, v ∈ M.levelInvariants U :=
  Iff.rfl

/-- For a smooth `AdelicGaloisRep`, `V` is the supremum (direct union) of its level invariants
`M.levelInvariants U` over `U ∈ ℒ`. -/
theorem iSup_levelInvariants_eq_top_of_smooth {ℒ : Set (Subgroup Gf)}
    {M : AdelicGaloisRep E Gf ΓF V} (hM : IsSmoothAdelicRep ℒ M) :
    (⨆ U : ℒ, M.levelInvariants U.1) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rcases hM v with ⟨U, hU, hv⟩
  exact Submodule.mem_iSup_of_mem ⟨U, hU⟩ hv

/-- Universal colimit property for a smooth `AdelicGaloisRep` over a level basis `ℒ`: any
compatible family of `ΓF`-equivariant linear maps out of `M.levelInvariants U` (`U ∈ ℒ`) extends
uniquely to a `ΓF`-equivariant linear map `V →ₗ[E] W`. -/
theorem existsUnique_galois_colimit_of_smooth {ℒ : Set (Subgroup Gf)}
    (hℒ : IsLevelBasis ℒ) {M : AdelicGaloisRep E Gf ΓF V} (hM : IsSmoothAdelicRep ℒ M)
    {W : Type*} [AddCommGroup W] [Module E W] (ρW : Representation E ΓF W)
    (f : ∀ U : ℒ, M.levelInvariants U.1 →ₗ[E] W)
    (hcompat : ∀ (U' U : ℒ) (h : U'.1 ≤ U.1), (f U').comp (M.levelPullback h) = f U)
    (hgalois : ∀ (U : ℒ) (γ : ΓF), f U ∘ₗ M.galoisOnLevel U.1 γ = ρW γ ∘ₗ f U) :
    ∃! F : V →ₗ[E] W,
      (∀ U : ℒ, F.comp (M.levelInvariants U.1).subtype = f U) ∧
      (∀ γ : ΓF, F ∘ₗ M.galoisRep γ = ρW γ ∘ₗ F) := by
  have hindep : ∀ (U₁ U₂ : ℒ) (v : V) (hv₁ : v ∈ M.levelInvariants U₁.1)
      (hv₂ : v ∈ M.levelInvariants U₂.1), f U₁ ⟨v, hv₁⟩ = f U₂ ⟨v, hv₂⟩ := by
    intro U₁ U₂ v hv₁ hv₂
    rcases hℒ.2 U₁.1 U₁.2 U₂.1 U₂.2 with ⟨U₃, hU₃, hle⟩
    have hEq₁ := DFunLike.congr_fun (hcompat ⟨U₃, hU₃⟩ U₁ (hle.trans inf_le_left)) ⟨v, hv₁⟩
    have hEq₂ := DFunLike.congr_fun (hcompat ⟨U₃, hU₃⟩ U₂ (hle.trans inf_le_right)) ⟨v, hv₂⟩
    exact hEq₁.symm.trans hEq₂
  let toFun : V → W := fun v ↦
    f ⟨(hM v).choose, (hM v).choose_spec.1⟩ ⟨v, (hM v).choose_spec.2⟩
  have htoFun : ∀ (U : ℒ) (v : M.levelInvariants U.1), toFun v.1 = f U v := fun U v ↦
    hindep ⟨(hM v.1).choose, (hM v.1).choose_spec.1⟩ U v.1 (hM v.1).choose_spec.2 v.2
  let F : V →ₗ[E] W :=
    { toFun := toFun
      map_add' := fun x y ↦ by
        rcases hM x with ⟨U₁, hU₁, hx⟩; rcases hM y with ⟨U₂, hU₂, hy⟩
        rcases hℒ.2 U₁ hU₁ U₂ hU₂ with ⟨U₃, hU₃, hle⟩
        have hx₃ := M.levelInvariants_mono (hle.trans inf_le_left) hx
        have hy₃ := M.levelInvariants_mono (hle.trans inf_le_right) hy
        rw [htoFun ⟨U₃, hU₃⟩ ⟨x + y, (M.levelInvariants U₃).add_mem hx₃ hy₃⟩,
          htoFun ⟨U₃, hU₃⟩ ⟨x, hx₃⟩, htoFun ⟨U₃, hU₃⟩ ⟨y, hy₃⟩]
        exact map_add (f ⟨U₃, hU₃⟩) ⟨x, hx₃⟩ ⟨y, hy₃⟩
      map_smul' := fun r x ↦ by
        rcases hM x with ⟨U, hU, hx⟩
        rw [htoFun ⟨U, hU⟩ ⟨r • x, (M.levelInvariants U).smul_mem r hx⟩,
          htoFun ⟨U, hU⟩ ⟨x, hx⟩, RingHom.id_apply]
        exact map_smul (f ⟨U, hU⟩) r ⟨x, hx⟩ }
  refine ⟨F, ⟨fun U ↦ LinearMap.ext fun v ↦ htoFun U v, fun γ ↦ LinearMap.ext fun v ↦ ?_⟩, ?_⟩
  · rcases hM v with ⟨U, hU, hv⟩
    change toFun (M.galoisRep γ v) = ρW γ (toFun v)
    rw [htoFun ⟨U, hU⟩ ⟨M.galoisRep γ v, M.galoisRep_mem_levelInvariants U γ hv⟩,
      htoFun ⟨U, hU⟩ ⟨v, hv⟩]
    exact DFunLike.congr_fun (hgalois ⟨U, hU⟩ γ) ⟨v, hv⟩
  · rintro G ⟨hG, _⟩; ext v
    rcases hM v with ⟨U, hU, hv⟩
    exact (DFunLike.congr_fun (hG ⟨U, hU⟩) ⟨v, hv⟩).trans (htoFun ⟨U, hU⟩ ⟨v, hv⟩).symm

end SmoothAdmissible

section Admissible

/-- Over a field `E`, an `AdelicGaloisRep` is admissible with respect to `ℒ` if it is smooth and
every level-`U` invariant space is finite-dimensional over `E`. -/
def IsAdmissibleAdelicRep {E : Type*} [Field E] {Gf ΓF V : Type*} [Group Gf] [Group ΓF]
    [AddCommGroup V] [Module E V] (ℒ : Set (Subgroup Gf)) (M : AdelicGaloisRep E Gf ΓF V) :
    Prop :=
  IsSmoothAdelicRep ℒ M ∧ ∀ U ∈ ℒ, FiniteDimensional E (M.levelInvariants U)

/-- Characterization of `IsAdmissibleAdelicRep`. -/
theorem isAdmissibleAdelicRep_iff {E : Type*} [Field E] {Gf ΓF V : Type*} [Group Gf] [Group ΓF]
    [AddCommGroup V] [Module E V] (ℒ : Set (Subgroup Gf)) (M : AdelicGaloisRep E Gf ΓF V) :
    IsAdmissibleAdelicRep ℒ M ↔
      IsSmoothAdelicRep ℒ M ∧ ∀ U ∈ ℒ, FiniteDimensional E (M.levelInvariants U) :=
  Iff.rfl

end Admissible

/-! ### Section 4: Equivariant Poincare Duality Pairing and Hecke Adjointness -/

section PoincareDuality

/-- An equivariant nondegenerate Poincare duality pairing between graded `AdelicGaloisRep` towers
`H i` and `Hdual (2d - i)` (where `Hdual` already incorporates the Tate twist `(d)`). -/
structure PoincareDualityPairing (E Gf ΓF : Type*) [Field E] [Group Gf] [Group ΓF] (d : ℕ)
    (H Hdual : Fin (2 * d + 1) → Type*)
    [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]
    [∀ i, AddCommGroup (Hdual i)] [∀ i, Module E (Hdual i)]
    (M : ∀ i, AdelicGaloisRep E Gf ΓF (H i))
    (Mdual : ∀ i, AdelicGaloisRep E Gf ΓF (Hdual i)) where
  /-- The degree-`i` bilinear pairing `H i × Hdual (2d - i) → E`. -/
  pairing (i : Fin (2 * d + 1)) : H i →ₗ[E] Hdual i.rev →ₗ[E] E
  /-- Left nondegeneracy of the pairing in each degree. -/
  left_nondegenerate : ∀ i x, (∀ y, pairing i x y = 0) → x = 0
  /-- Right nondegeneracy of the pairing in each degree. -/
  right_nondegenerate : ∀ i y, (∀ x, pairing i x y = 0) → y = 0
  /-- `ΓF`-invariance of the pairing (with the Tate twist encoded in `Mdual`). -/
  galois_invariant : ∀ i γ x y,
    pairing i ((M i).galoisRep γ x) ((Mdual i.rev).galoisRep γ y) = pairing i x y
  /-- `Gf`-invariance of the pairing. -/
  adelic_invariant : ∀ i g x y,
    pairing i ((M i).adelicRep g x) ((Mdual i.rev).adelicRep g y) = pairing i x y

namespace PoincareDualityPairing

variable {E Gf ΓF : Type*} [Field E] [Group Gf] [Group ΓF] {d : ℕ}
  {H Hdual : Fin (2 * d + 1) → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module E (H i)]
  [∀ i, AddCommGroup (Hdual i)] [∀ i, Module E (Hdual i)]
  {M : ∀ i, AdelicGaloisRep E Gf ΓF (H i)}
  {Mdual : ∀ i, AdelicGaloisRep E Gf ΓF (Hdual i)}

/-- Adjointness of the adelic action under the Poincare duality pairing:
`⟨g • x, y⟩ = ⟨x, g⁻¹ • y⟩`. -/
theorem pairing_adelic_adjoint (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) (g : Gf) (x : H i) (y : Hdual i.rev) :
    P.pairing i ((M i).adelicRep g x) y = P.pairing i x ((Mdual i.rev).adelicRep g⁻¹ y) := by
  calc
    P.pairing i ((M i).adelicRep g x) y
        = P.pairing i ((M i).adelicRep g x)
            ((Mdual i.rev).adelicRep g ((Mdual i.rev).adelicRep g⁻¹ y)) := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    _ = P.pairing i x ((Mdual i.rev).adelicRep g⁻¹ y) := P.adelic_invariant i g x _

/-- Adjointness of the Galois action under the Poincare duality pairing:
`⟨γ • x, y⟩ = ⟨x, γ⁻¹ • y⟩`. -/
theorem pairing_galois_adjoint (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) (γ : ΓF) (x : H i) (y : Hdual i.rev) :
    P.pairing i ((M i).galoisRep γ x) y = P.pairing i x ((Mdual i.rev).galoisRep γ⁻¹ y) := by
  calc
    P.pairing i ((M i).galoisRep γ x) y
        = P.pairing i ((M i).galoisRep γ x)
            ((Mdual i.rev).galoisRep γ ((Mdual i.rev).galoisRep γ⁻¹ y)) := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    _ = P.pairing i x ((Mdual i.rev).galoisRep γ⁻¹ y) := P.galois_invariant i γ x _

/-- Pairing a `U`-invariant vector after `T(U g U)` with a `U`-invariant dual vector scales
`⟨g • x, y⟩` by the double-coset degree. -/
theorem pairing_heckeOp_left_eq_degree_mul (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) {Δ : Submonoid Gf} (U : Subgroup Gf) [IsHeckeTriple Δ U U]
    (g : Δ) (x : (M i).levelInvariants U) (y : (Mdual i.rev).levelInvariants U) :
    P.pairing i ((M i).heckeOp U (HeckeCoset.mk U U g) x) y =
      ((HeckeCoset.mk U U g).degree : E) * P.pairing i ((M i).adelicRep (g : Gf) x.1) y.1 := by
  rw [(M i).heckeOp_eq_sum_rep U rfl x, map_sum, LinearMap.sum_apply]
  have hterm : ∀ q : DoubleCoset.DecompQuotient U U (g : Gf),
      P.pairing i ((M i).adelicRep ((q.out : Gf) * (g : Gf)) x.1) y.1 =
        P.pairing i ((M i).adelicRep (g : Gf) x.1) y.1 := fun q ↦ by
    rw [map_mul, mul_apply_eq_comp, P.pairing_adelic_adjoint,
      ((Mdual i.rev).mem_levelInvariants_iff U).mp y.2 _ (U.inv_mem q.out.2)]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
    ← HeckeCoset.degree_mk (H₁ := U) (H₂ := U) g]

/-- Pairing a `U`-invariant vector with a `U`-invariant dual vector after `T(U g⁻¹ U)` scales
`⟨g • x, y⟩` by the degree of `U g⁻¹ U`. -/
theorem pairing_heckeOp_right_eq_degree_mul (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) {Δ : Submonoid Gf} (U : Subgroup Gf) [IsHeckeTriple Δ U U]
    (g ginv : Δ) (hinv : (ginv : Gf) = (g : Gf)⁻¹)
    (x : (M i).levelInvariants U) (y : (Mdual i.rev).levelInvariants U) :
    P.pairing i x ((Mdual i.rev).heckeOp U (HeckeCoset.mk U U ginv) y) =
      ((HeckeCoset.mk U U ginv).degree : E) * P.pairing i ((M i).adelicRep (g : Gf) x.1) y.1 := by
  rw [(Mdual i.rev).heckeOp_eq_sum_rep U rfl y, map_sum]
  have hterm : ∀ q : DoubleCoset.DecompQuotient U U (ginv : Gf),
      P.pairing i x.1 ((Mdual i.rev).adelicRep ((q.out : Gf) * (ginv : Gf)) y.1) =
        P.pairing i ((M i).adelicRep (g : Gf) x.1) y.1 := fun q ↦ by
    rw [map_mul, mul_apply_eq_comp]
    conv_lhs => rw [← inv_inv (q.out : Gf)]
    rw [← P.pairing_adelic_adjoint,
      ((M i).mem_levelInvariants_iff U).mp x.2 _ (U.inv_mem q.out.2),
      hinv, ← P.pairing_adelic_adjoint]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
    ← HeckeCoset.degree_mk (H₁ := U) (H₂ := U) ginv]

/-- Unconditional degree-weighted Hecke adjointness on `U`-invariants for any `g, ginv ∈ Δ` with
`ginv = g⁻¹`. -/
theorem degree_mul_pairing_heckeOp_left (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) {Δ : Submonoid Gf} (U : Subgroup Gf) [IsHeckeTriple Δ U U]
    (g ginv : Δ) (hinv : (ginv : Gf) = (g : Gf)⁻¹)
    (x : (M i).levelInvariants U) (y : (Mdual i.rev).levelInvariants U) :
    ((HeckeCoset.mk U U ginv).degree : E) *
        P.pairing i ((M i).heckeOp U (HeckeCoset.mk U U g) x) y =
      ((HeckeCoset.mk U U g).degree : E) *
        P.pairing i x ((Mdual i.rev).heckeOp U (HeckeCoset.mk U U ginv) y) := by
  rw [P.pairing_heckeOp_left_eq_degree_mul i U g x y,
    P.pairing_heckeOp_right_eq_degree_mul i U g ginv hinv x y, mul_left_comm]

/-- Exact Hecke adjointness on `U`-invariants whenever `U g U` and `U g⁻¹ U` have the same degree
(holding over any field `E`, without any characteristic hypothesis). -/
theorem pairing_heckeOp_adjoint_of_degree_eq (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) {Δ : Submonoid Gf} (U : Subgroup Gf) [IsHeckeTriple Δ U U]
    (g ginv : Δ) (hinv : (ginv : Gf) = (g : Gf)⁻¹)
    (hdeg : (HeckeCoset.mk U U g).degree = (HeckeCoset.mk U U ginv).degree)
    (x : (M i).levelInvariants U) (y : (Mdual i.rev).levelInvariants U) :
    P.pairing i ((M i).heckeOp U (HeckeCoset.mk U U g) x) y =
      P.pairing i x ((Mdual i.rev).heckeOp U (HeckeCoset.mk U U ginv) y) := by
  rw [P.pairing_heckeOp_left_eq_degree_mul i U g x y,
    P.pairing_heckeOp_right_eq_degree_mul i U g ginv hinv x y, hdeg]

/-- Exact Hecke adjointness on `U`-invariants for any finite level subgroup `U`. -/
theorem pairing_heckeOp_adjoint_of_finite (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) {Δ : Submonoid Gf} (U : Subgroup Gf) [Finite U] [IsHeckeTriple Δ U U]
    (g ginv : Δ) (hinv : (ginv : Gf) = (g : Gf)⁻¹)
    (x : (M i).levelInvariants U) (y : (Mdual i.rev).levelInvariants U) :
    P.pairing i ((M i).heckeOp U (HeckeCoset.mk U U g) x) y =
      P.pairing i x ((Mdual i.rev).heckeOp U (HeckeCoset.mk U U ginv) y) := by
  refine P.pairing_heckeOp_adjoint_of_degree_eq i U g ginv hinv ?_ x y
  rw [HeckeCoset.degree_mk, HeckeCoset.degree_mk, hinv]
  have hconj : ∀ a : Gf, ConjAct.toConjAct a • U = MulAut.conj a • U := fun a ↦ by
    ext z
    rw [mem_conjAct_smul_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      ← map_inv, MulAut.conj_apply, inv_inv]
  rw [hconj, hconj]
  exact PaperLib.DoubleCoset.relIndex_conj_self_eq_inv U (g : Gf)

/-- Injectivity of the left pairing map `H i →ₗ[E] Module.Dual E (Hdual i.rev)`. -/
theorem pairing_injective (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) : Function.Injective (P.pairing i) := by
  rw [injective_iff_map_eq_zero]
  exact fun x hx ↦ P.left_nondegenerate i x fun y ↦ DFunLike.congr_fun hx y

/-- Dimension symmetry `finrank E (H i) = finrank E (Hdual i.rev)` from Poincare duality. -/
theorem finrank_eq_poincareDual (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) [FiniteDimensional E (H i)] [FiniteDimensional E (Hdual i.rev)] :
    Module.finrank E (H i) = Module.finrank E (Hdual i.rev) := by
  have hle₁ : Module.finrank E (H i) ≤ Module.finrank E (Hdual i.rev) :=
    (LinearMap.finrank_le_finrank_of_injective (P.pairing_injective i)).trans_eq
      Subspace.dual_finrank_eq
  have hflip : Function.Injective (P.pairing i).flip := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy ↦ P.right_nondegenerate i y fun x ↦ DFunLike.congr_fun hy x
  have hle₂ : Module.finrank E (Hdual i.rev) ≤ Module.finrank E (H i) :=
    (LinearMap.finrank_le_finrank_of_injective hflip).trans_eq Subspace.dual_finrank_eq
  exact le_antisymm hle₁ hle₂

/-- The canonical linear equivalence `H i ≃ₗ[E] Module.Dual E (Hdual i.rev)` induced by a
finite-dimensional Poincare duality pairing. -/
noncomputable def poincareDualityLinearEquiv (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) [FiniteDimensional E (H i)] [FiniteDimensional E (Hdual i.rev)] :
    H i ≃ₗ[E] Module.Dual E (Hdual i.rev) :=
  LinearEquiv.ofBijective (P.pairing i)
    ⟨P.pairing_injective i,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Subspace.dual_finrank_eq, P.finrank_eq_poincareDual i])).mp
        (P.pairing_injective i)⟩

/-- Evaluation of `poincareDualityLinearEquiv`. -/
@[simp]
theorem poincareDualityLinearEquiv_apply (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) [FiniteDimensional E (H i)] [FiniteDimensional E (Hdual i.rev)]
    (x : H i) (y : Hdual i.rev) :
    P.poincareDualityLinearEquiv i x y = P.pairing i x y := by
  rfl

/-- The canonical `ΓF`-equivariant representation equivalence
`(M i).galoisRep ≃ (Mdual i.rev).galoisRep.dual` induced by Poincare duality. -/
noncomputable def poincareDualityRepEquiv (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) [FiniteDimensional E (H i)] [FiniteDimensional E (Hdual i.rev)] :
    Representation.Equiv (M i).galoisRep (Mdual i.rev).galoisRep.dual :=
  Representation.Equiv.mk (P.poincareDualityLinearEquiv i) fun γ ↦ by
    ext x y; exact P.pairing_galois_adjoint i γ x y

/-- Evaluation of `poincareDualityRepEquiv`. -/
@[simp]
theorem poincareDualityRepEquiv_apply (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) [FiniteDimensional E (H i)] [FiniteDimensional E (Hdual i.rev)]
    (x : H i) (y : Hdual i.rev) :
    P.poincareDualityRepEquiv i x y = P.pairing i x y := by
  rfl

/-- The canonical `Gf`-equivariant representation equivalence
`(M i).adelicRep ≃ (Mdual i.rev).adelicRep.dual` induced by Poincare duality. -/
noncomputable def poincareDualityAdelicRepEquiv
    (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) [FiniteDimensional E (H i)] [FiniteDimensional E (Hdual i.rev)] :
    Representation.Equiv (M i).adelicRep (Mdual i.rev).adelicRep.dual :=
  Representation.Equiv.mk (P.poincareDualityLinearEquiv i) fun g ↦ by
    ext x y; exact P.pairing_adelic_adjoint i g x y

/-- Evaluation of `poincareDualityAdelicRepEquiv`. -/
@[simp]
theorem poincareDualityAdelicRepEquiv_apply (P : PoincareDualityPairing E Gf ΓF d H Hdual M Mdual)
    (i : Fin (2 * d + 1)) [FiniteDimensional E (H i)] [FiniteDimensional E (Hdual i.rev)]
    (x : H i) (y : Hdual i.rev) :
    P.poincareDualityAdelicRepEquiv i x y = P.pairing i x y := by
  rfl

end PoincareDualityPairing

end PoincareDuality

/-! ### Section 5: Instantiated Finite-Group Sanity Witnesses (`S₃` and `ZMod 2`) -/

section SanityWitness

/-- Stabilizer of `0 : Fin 3` in `S₃ = Equiv.Perm (Fin 3)` (order 2, index 3, non-normal). -/
def permFin3Stab0 : Subgroup (Equiv.Perm (Fin 3)) :=
  MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)

/-- `(⊤, permFin3Stab0, permFin3Stab0)` is a Hecke triple in `S₃`. -/
theorem isHeckeTriple_permFin3Stab0 :
    IsHeckeTriple (⊤ : Submonoid (Equiv.Perm (Fin 3))) permFin3Stab0 permFin3Stab0 :=
  IsHeckeTriple.of_diagonal le_top fun g _ ↦ by
    change g ∈ Subgroup.Commensurable.commensurator permFin3Stab0
    rw [Subgroup.Commensurable.commensurator_mem_iff]
    exact ⟨⟨Subgroup.index_ne_zero_of_finite⟩, ⟨Subgroup.index_ne_zero_of_finite⟩⟩

/-- The transposition `swap 0 1` as an element of `(⊤ : Submonoid (Equiv.Perm (Fin 3)))`. -/
def permFin3Swap01 : (⊤ : Submonoid (Equiv.Perm (Fin 3))) :=
  ⟨Equiv.swap (0 : Fin 3) 1, Submonoid.mem_top _⟩

/-- The nontrivial double coset `U (swap 0 1) U` in `HeckeCoset ⊤ permFin3Stab0 permFin3Stab0`. -/
def permFin3SwapCoset :
    HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3))) permFin3Stab0 permFin3Stab0 :=
  HeckeCoset.mk permFin3Stab0 permFin3Stab0 permFin3Swap01

/-- The `S₃`-permutation representation and nontrivial sign `Multiplicative (ZMod 2)`-action on
`Fin 3 → ℚ`. -/
noncomputable def permFin3WitnessRep :
    AdelicGaloisRep ℚ (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2)) (Fin 3 → ℚ) where
  adelicRep :=
    { toFun := fun σ ↦
        { toFun := fun f i ↦ f (σ⁻¹ i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_one' := by ext f i; rfl
      map_mul' := fun _ _ ↦ by ext f i; rfl }
  galoisRep :=
    { toFun := fun γ ↦ if γ = 1 then LinearMap.id else -LinearMap.id
      map_one' := by simp; rfl
      map_mul' := fun γ₁ γ₂ ↦ by
        have hcase : ∀ γ : Multiplicative (ZMod 2), γ = 1 ∨ γ = Multiplicative.ofAdd (1 : ZMod 2) :=
          by decide
        have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
        have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
          decide
        rcases hcase γ₁ with rfl | rfl <;> rcases hcase γ₂ with rfl | rfl
        · ext f i; simp
        · ext f i; simp [hne]
        · ext f i; simp [hne]
        · ext f i; simp [hne, hsq] }
  comm := fun σ γ ↦ by ext f i; by_cases h : γ = 1 <;> simp [h]

private theorem swap12_mem_permFin3Stab0 : Equiv.swap (1 : Fin 3) 2 ∈ permFin3Stab0 := by
  change Equiv.swap (1 : Fin 3) 2 0 = 0; decide

private theorem permFin3Stab0_conj_swap_eq_bot :
    (ConjAct.toConjAct (permFin3Swap01 : Equiv.Perm (Fin 3)) • permFin3Stab0).subgroupOf
      permFin3Stab0 = ⊥ := by
  ext ⟨u, hu⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot, Subgroup.mk_eq_one, mem_conjAct_smul_iff]
  constructor
  · intro hconj
    have hdec : ∀ p : Equiv.Perm (Fin 3),
        p 0 = 0 → (((Equiv.swap (0 : Fin 3) 1)⁻¹ * p * Equiv.swap (0 : Fin 3) 1 :
          Equiv.Perm (Fin 3)) 0) = 0 → p = 1 := by decide
    exact hdec u hu hconj
  · rintro rfl; simp

/-- `permFin3SwapCoset` is distinct from the identity double coset `1`. -/
theorem permFin3SwapCoset_ne_one : permFin3SwapCoset ≠ 1 := by
  intro h
  have hmem : (permFin3Swap01 : Equiv.Perm (Fin 3)) ∈
      DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin 3)) (permFin3Stab0 : Set _) permFin3Stab0 := by
    rw [← HeckeCoset.eq_iff.mp h]; exact DoubleCoset.mem_doubleCoset_self _ _ _
  rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨u₁, hu₁, u₂, hu₂, hEq⟩
  have h0 : (permFin3Swap01 : Equiv.Perm (Fin 3)) (0 : Fin 3) = 0 := by
    rw [hEq, mul_one]; change u₁ (u₂ 0) = 0
    have h2 : u₂ 0 = 0 := hu₂; have h1 : u₁ 0 = 0 := hu₁; rw [h2, h1]
  exact absurd h0 (by decide)

/-- Every double coset in `HeckeCoset ⊤ permFin3Stab0 permFin3Stab0` is either `1` or
`permFin3SwapCoset`. -/
theorem permFin3Coset_eq_one_or_swap (D : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3)))
    permFin3Stab0 permFin3Stab0) :
    D = 1 ∨ D = permFin3SwapCoset := by
  induction D using Quotient.inductionOn' with
  | h σ =>
    have hall : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases hall ((σ : Equiv.Perm (Fin 3)) 0) with h0 | h1 | h2
    · left
      exact HeckeCoset.eq_iff.mpr (DoubleCoset.doubleCoset_eq_of_mem
        (DoubleCoset.mem_doubleCoset.mpr ⟨σ.1, h0, 1, rfl, by simp⟩))
    · right
      have hu : (Equiv.swap (0 : Fin 3) 1 * σ.1) ∈ permFin3Stab0 := by
        change (Equiv.swap (0 : Fin 3) 1) (σ.1 0) = 0; rw [h1]; decide
      exact HeckeCoset.eq_iff.mpr (DoubleCoset.doubleCoset_eq_of_mem
        (DoubleCoset.mem_doubleCoset.mpr ⟨1, rfl, Equiv.swap (0 : Fin 3) 1 * σ.1, hu, by
          simp [permFin3Swap01, ← mul_assoc]⟩))
    · right
      have hu₂ : (Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (1 : Fin 3) 2 * σ.1)) ∈
          permFin3Stab0 := by
        change (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) (σ.1 0)) = 0
        rw [h2]; decide
      exact HeckeCoset.eq_iff.mpr (DoubleCoset.doubleCoset_eq_of_mem
        (DoubleCoset.mem_doubleCoset.mpr ⟨Equiv.swap (1 : Fin 3) 2, swap12_mem_permFin3Stab0,
          Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (1 : Fin 3) 2 * σ.1), hu₂, by
          simp [permFin3Swap01, ← mul_assoc]⟩))

/-- `permFin3SwapCoset` has degree `2`. -/
theorem permFin3SwapCoset_degree : permFin3SwapCoset.degree = 2 := by
  rw [permFin3SwapCoset, HeckeCoset.degree_mk, Subgroup.relIndex, Subgroup.index_eq_card,
    permFin3Stab0_conj_swap_eq_bot]
  have hcard : Nat.card permFin3Stab0 = 2 := by
    let e : permFin3Stab0 ≃ {σ : Equiv.Perm (Fin 3) // σ 0 = 0} := Equiv.refl _
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  rw [← hcard]
  exact Nat.card_congr QuotientGroup.quotientBot.toEquiv

private theorem multiplicity_doubleCoset_congr_first {Gf : Type*} [Group Gf] (U : Subgroup Gf)
    {g g' : Gf} (h d : Gf) (hg : g' ∈ DoubleCoset.doubleCoset g (U : Set Gf) U) :
    DoubleCoset.multiplicity U U U g' h d = DoubleCoset.multiplicity U U U g h d := by
  rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rw [DoubleCoset.multiplicity_eq_card_filter, DoubleCoset.multiplicity_eq_card_filter]
  let e := AdelicGaloisRep.decompQuotientShiftEquiv U (h := g) ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  refine Nat.card_congr (Equiv.subtypeEquiv e fun q ↦ ?_)
  change (((q.out : Gf) * (u₁ * g * u₂))⁻¹ * d ∈ DoubleCoset.doubleCoset h (U : Set Gf) U) ↔
    (((e q).out : Gf) * g)⁻¹ * d ∈ DoubleCoset.doubleCoset h (U : Set Gf) U
  have hw := AdelicGaloisRep.decompQuotientShiftEquiv_out_rel U (h := g) ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ q
  set w := (((e q).out : Gf) * g)⁻¹ * ((q.out : Gf) * (u₁ * g * u₂))
  have hmul : ((q.out : Gf) * (u₁ * g * u₂))⁻¹ * d = w⁻¹ * ((((e q).out : Gf) * g)⁻¹ * d) := by
    dsimp only [w]; group
  rw [hmul]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, hEq⟩
    exact DoubleCoset.mem_doubleCoset.mpr ⟨w * a, U.mul_mem hw ha, b, hb, by
      have := congrArg (w * ·) hEq; simpa [mul_assoc] using this⟩
  · rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, hEq⟩
    exact DoubleCoset.mem_doubleCoset.mpr ⟨w⁻¹ * a, U.mul_mem (U.inv_mem hw) ha, b, hb, by
      rw [hEq]; group⟩

/-- Exact quadratic Hecke relation in `𝕋 ⊤ permFin3Stab0 ℚ`:
`[U (swap 0 1) U]² = 2 [U] + [U (swap 0 1) U]`. -/
theorem permFin3Witness_hecke_quadratic :
    have := isHeckeTriple_permFin3Stab0
    HeckeCosetModule.single ℚ permFin3SwapCoset 1 *
      HeckeCosetModule.single ℚ permFin3SwapCoset 1 =
      HeckeCosetModule.single ℚ 1 2 + HeckeCosetModule.single ℚ permFin3SwapCoset 1 := by
  classical
  have := isHeckeTriple_permFin3Stab0
  have hdeg : Fintype.card (DoubleCoset.DecompQuotient permFin3Stab0 permFin3Stab0
      (permFin3Swap01 : Equiv.Perm (Fin 3))) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← Subgroup.relIndex,
      ← HeckeCoset.degree_mk (H₁ := permFin3Stab0) (H₂ := permFin3Stab0) permFin3Swap01]
    exact permFin3SwapCoset_degree
  have hmul_one : DoubleCoset.multiplicity permFin3Stab0 permFin3Stab0 permFin3Stab0
      (permFin3Swap01 : Equiv.Perm (Fin 3)) (permFin3Swap01 : Equiv.Perm (Fin 3)) 1 = 2 := by
    rw [DoubleCoset.multiplicity_eq_card_filter]
    have hset : {i : DoubleCoset.DecompQuotient permFin3Stab0 permFin3Stab0
        (permFin3Swap01 : Equiv.Perm (Fin 3)) |
        (((i.out : Equiv.Perm (Fin 3)) * (permFin3Swap01 : Equiv.Perm (Fin 3)))⁻¹ * 1) ∈
          DoubleCoset.doubleCoset (permFin3Swap01 : Equiv.Perm (Fin 3))
            (permFin3Stab0 : Set _) permFin3Stab0} = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun i ↦ ?_
      change (((i.out : Equiv.Perm (Fin 3)) * (permFin3Swap01 : Equiv.Perm (Fin 3)))⁻¹ * 1) ∈
        DoubleCoset.doubleCoset (permFin3Swap01 : Equiv.Perm (Fin 3))
          (permFin3Stab0 : Set _) permFin3Stab0
      rw [mul_one, mul_inv_rev]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨1, rfl, (i.out : Equiv.Perm (Fin 3))⁻¹,
        permFin3Stab0.inv_mem i.out.2, by simp [permFin3Swap01]⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, hdeg]
  have hmul_swap : DoubleCoset.multiplicity permFin3Stab0 permFin3Stab0 permFin3Stab0
      (permFin3Swap01 : Equiv.Perm (Fin 3)) (permFin3Swap01 : Equiv.Perm (Fin 3))
      (permFin3Swap01 : Equiv.Perm (Fin 3)) = 1 := by
    rw [DoubleCoset.multiplicity_eq_card_filter]
    let q0 : DoubleCoset.DecompQuotient permFin3Stab0 permFin3Stab0
        (permFin3Swap01 : Equiv.Perm (Fin 3)) := QuotientGroup.mk 1
    let q1 : DoubleCoset.DecompQuotient permFin3Stab0 permFin3Stab0
        (permFin3Swap01 : Equiv.Perm (Fin 3)) :=
      QuotientGroup.mk ⟨Equiv.swap (1 : Fin 3) 2, swap12_mem_permFin3Stab0⟩
    have hq0_ne_q1 : q0 ≠ q1 := by
      intro h
      rw [QuotientGroup.eq, permFin3Stab0_conj_swap_eq_bot, Subgroup.mem_bot] at h
      have h0 : Equiv.swap (1 : Fin 3) 2 = 1 := by simpa using congrArg Subtype.val h
      exact absurd (congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 1) h0) (by decide)
    have hq_out : ∀ u : permFin3Stab0,
        ((QuotientGroup.mk u : DoubleCoset.DecompQuotient permFin3Stab0 permFin3Stab0
          (permFin3Swap01 : Equiv.Perm (Fin 3))).out : Equiv.Perm (Fin 3)) = u := by
      intro u
      let qu : DoubleCoset.DecompQuotient permFin3Stab0 permFin3Stab0
          (permFin3Swap01 : Equiv.Perm (Fin 3)) := QuotientGroup.mk u
      have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' qu)
      have hbot : qu.out⁻¹ * u ∈ (⊥ : Subgroup permFin3Stab0) :=
        permFin3Stab0_conj_swap_eq_bot ▸ h
      exact congrArg Subtype.val (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp hbot))
    have hset : {i : DoubleCoset.DecompQuotient permFin3Stab0 permFin3Stab0
        (permFin3Swap01 : Equiv.Perm (Fin 3)) |
        (((i.out : Equiv.Perm (Fin 3)) * (permFin3Swap01 : Equiv.Perm (Fin 3)))⁻¹ *
          (permFin3Swap01 : Equiv.Perm (Fin 3))) ∈
          DoubleCoset.doubleCoset (permFin3Swap01 : Equiv.Perm (Fin 3))
            (permFin3Stab0 : Set _) permFin3Stab0} = {q1} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      have hcases : i = q0 ∨ i = q1 := by
        have huniv : ({q0, q1} : Finset _) = Finset.univ :=
          Finset.eq_univ_of_card _ ((Finset.card_pair hq0_ne_q1).trans hdeg.symm)
        have hi : i ∈ ({q0, q1} : Finset _) := by rw [huniv]; exact Finset.mem_univ i
        simpa using hi
      rcases hcases with rfl | rfl
      · refine ⟨fun hmem ↦ ?_, fun h ↦ absurd h hq0_ne_q1⟩
        rw [hq_out 1, Subgroup.coe_one, one_mul, inv_mul_cancel] at hmem
        rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨u₁, hu₁, u₂, hu₂, hEq⟩
        have h0 : (permFin3Swap01 : Equiv.Perm (Fin 3)) 0 = 0 := by
          have h1 : u₁⁻¹ 0 = 0 := permFin3Stab0.inv_mem hu₁
          have h2 : u₂ 0 = 0 := hu₂
          have h3 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ u₁⁻¹ (p 0)) hEq.symm
          simpa [h1, h2] using h3
        exact absurd h0 (by decide)
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
        rw [hq_out ⟨Equiv.swap (1 : Fin 3) 2, swap12_mem_permFin3Stab0⟩]
        refine DoubleCoset.mem_doubleCoset.mpr ⟨Equiv.swap (1 : Fin 3) 2, swap12_mem_permFin3Stab0,
          Equiv.swap (1 : Fin 3) 2, swap12_mem_permFin3Stab0, ?_⟩
        ext x; fin_cases x <;> decide
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  ext D
  rw [HeckeCosetModule.single_mul_single, one_smul, one_smul,
    HeckeCosetModule.structureConstants_apply, HeckeCosetModule.add_apply,
    HeckeCosetModule.single_apply, HeckeCosetModule.single_apply]
  have hrep_swap : (permFin3SwapCoset.rep : Equiv.Perm (Fin 3)) ∈
      DoubleCoset.doubleCoset (permFin3Swap01 : Equiv.Perm (Fin 3))
        (permFin3Stab0 : Set _) permFin3Stab0 := by
    rw [← HeckeCoset.eq_iff.mp (HeckeCoset.mk_rep permFin3SwapCoset)]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  have hcongr : ∀ d : Equiv.Perm (Fin 3),
      DoubleCoset.multiplicity permFin3Stab0 permFin3Stab0 permFin3Stab0
        (permFin3SwapCoset.rep : Equiv.Perm (Fin 3))
        (permFin3SwapCoset.rep : Equiv.Perm (Fin 3)) d =
      DoubleCoset.multiplicity permFin3Stab0 permFin3Stab0 permFin3Stab0
        (permFin3Swap01 : Equiv.Perm (Fin 3)) (permFin3Swap01 : Equiv.Perm (Fin 3)) d := fun d ↦ by
    rw [multiplicity_doubleCoset_congr_first permFin3Stab0 _ d hrep_swap,
      DoubleCoset.multiplicity_doubleCoset_congr_second _ _ _ _ _ hrep_swap]
  rcases permFin3Coset_eq_one_or_swap D with rfl | rfl
  · simp only [↓reduceIte, permFin3SwapCoset_ne_one, add_zero]
    rw [hcongr]
    have h1 : (((1 : HeckeCoset (⊤ : Submonoid (Equiv.Perm (Fin 3)))
        permFin3Stab0 permFin3Stab0).rep : (⊤ : Submonoid (Equiv.Perm (Fin 3)))) :
          Equiv.Perm (Fin 3)) ∈
        DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin 3)) (permFin3Stab0 : Set _) permFin3Stab0 := by
      rw [← HeckeCoset.eq_iff.mp (HeckeCoset.mk_rep (1 : HeckeCoset
        (⊤ : Submonoid (Equiv.Perm (Fin 3))) permFin3Stab0 permFin3Stab0))]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    rw [DoubleCoset.multiplicity_doubleCoset_congr _ _ h1, hmul_one]; norm_num
  · simp only [permFin3SwapCoset_ne_one.symm, ↓reduceIte, zero_add]
    rw [hcongr, DoubleCoset.multiplicity_doubleCoset_congr _ _ hrep_swap, hmul_swap]; norm_num

/-- Exact quadratic Hecke operator identity on the 2-dimensional `U`-invariants
`(permFin3WitnessRep.levelInvariants permFin3Stab0)`. -/
theorem permFin3Witness_heckeOp_quadratic :
    have := isHeckeTriple_permFin3Stab0
    (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset).comp
      (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset) =
      (2 : ℚ) • LinearMap.id +
        permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset := by
  have := isHeckeTriple_permFin3Stab0
  have h := congrArg (permFin3WitnessRep.heckeAlgebraEndHom permFin3Stab0)
    permFin3Witness_hecke_quadratic
  simp only [map_mul, map_add, permFin3WitnessRep.heckeAlgebraEndHom_single, one_smul,
    permFin3WitnessRep.heckeOp_one] at h
  exact h

/-- The nontrivial Galois generator `Multiplicative.ofAdd 1` acts nontrivially on
`permFin3WitnessRep.levelInvariants permFin3Stab0` and commutes with `T(U (swap 0 1) U)`. -/
theorem permFin3Witness_galois_nontrivial_comm :
    have := isHeckeTriple_permFin3Stab0
    let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    permFin3WitnessRep.galoisOnLevel permFin3Stab0 γ ≠ LinearMap.id ∧
      (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset) ∘ₗ
        permFin3WitnessRep.galoisOnLevel permFin3Stab0 γ =
      permFin3WitnessRep.galoisOnLevel permFin3Stab0 γ ∘ₗ
        (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset) := by
  have := isHeckeTriple_permFin3Stab0
  refine ⟨?_, (mem_galoisEquivariantEnd_iff _ _).mp
    (permFin3WitnessRep.heckeOp_comm_galois permFin3Stab0 permFin3SwapCoset) _⟩
  intro hEq
  let v₀ : permFin3WitnessRep.levelInvariants permFin3Stab0 :=
    ⟨fun _ ↦ 1, (permFin3WitnessRep.mem_levelInvariants_iff permFin3Stab0).mpr fun _ _ ↦ rfl⟩
  have hv := congrArg (fun f : Module.End ℚ _ ↦ ((f v₀ : permFin3WitnessRep.levelInvariants
      permFin3Stab0) : Fin 3 → ℚ) 0) hEq
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  rw [AdelicGaloisRep.coe_galoisOnLevel_apply] at hv
  change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then LinearMap.id else -LinearMap.id)
    (fun _ : Fin 3 ↦ (1 : ℚ)) 0 = (1 : ℚ) at hv
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hv
  norm_num at hv

/-- Concrete nontrivial graded Poincare duality witness (`d = 1`, degrees `0, 1, 2`) on `Fin 3 → ℚ`
carrying the `S₃ × Multiplicative (ZMod 2)`-representation `permFin3WitnessRep`. -/
noncomputable def permFin3WitnessPoincareDuality :
    PoincareDualityPairing ℚ (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 2)) 1
      (fun _ ↦ Fin 3 → ℚ) (fun _ ↦ Fin 3 → ℚ)
      (fun _ ↦ permFin3WitnessRep) (fun _ ↦ permFin3WitnessRep) where
  pairing _ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ∑ k : Fin 3, x k * y k
          map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ by simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext; simp [mul_assoc, Finset.mul_sum] }
  left_nondegenerate _ x hx := by
    ext k
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg (x j))).mp (hx x) k (Finset.mem_univ k))
  right_nondegenerate _ y hy := by
    ext k
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_self_nonneg (y j))).mp (hy y) k (Finset.mem_univ k))
  galois_invariant _ γ x y := by by_cases h : γ = 1 <;> simp [permFin3WitnessRep, h]
  adelic_invariant _ σ x y :=
    Fintype.sum_equiv σ⁻¹ (fun k ↦ x (σ⁻¹ k) * y (σ⁻¹ k)) (fun k ↦ x k * y k) fun _ ↦ rfl

/-- In the `S₃` Poincare duality witness, `T(U (swap 0 1) U)` is self-adjoint on `U`-invariants
and `finrank` is symmetric (`3 = 3`). -/
theorem permFin3WitnessPoincareDuality_hecke_selfAdjoint_and_finrank (i : Fin 3)
    (x y : permFin3WitnessRep.levelInvariants permFin3Stab0) :
    have := isHeckeTriple_permFin3Stab0
    permFin3WitnessPoincareDuality.pairing i
      (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset x) y =
    permFin3WitnessPoincareDuality.pairing i
      x (permFin3WitnessRep.heckeOp permFin3Stab0 permFin3SwapCoset y) ∧
    Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
  have := isHeckeTriple_permFin3Stab0
  refine ⟨permFin3WitnessPoincareDuality.pairing_heckeOp_adjoint_of_finite i permFin3Stab0
      permFin3Swap01 permFin3Swap01 (by decide) x y, by simp⟩

end SanityWitness

end PaperLib.AlgebraicGeometry.ShimuraVariety.LocalSystem
