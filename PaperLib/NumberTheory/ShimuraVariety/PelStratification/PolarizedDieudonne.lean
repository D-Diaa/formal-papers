module

public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.KottwitzPolygon
public import PaperLib.RingTheory.FormalGroup.DieudonneModule.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
public import TauCeti.LinearAlgebra.Quotient.Prod
public import TauCeti.NumberTheory.NewtonPolygon.Basic

import PaperLib.RingTheory.FormalGroup.DieudonneModule.Honda
import PaperLib.RingTheory.FormalGroup.DieudonneModule.Isocrystal
import TauCeti.NumberTheory.NewtonPolygon.Lattice

/-!
# Ring-Element Dieudonné Pairs, PEL Polarizations, and Katz's Lattice Mazur Theorem

This module develops Frobenius–Verschiebung `(F, V)`-pairs over `(R, σ, p)` (`σ p = p`), bridges
them directly to `DieudonneModule`, analyzes modulo-`p` exactness and Oort's local-local kernel,
establishes PEL alternating polarization similitude identities, constructs the rank-`1` étale,
rank-`1` connected, and rank-`2` supersingular symplectic models, and proves Katz's Smith normal
form Newton-above-Hodge theorem valued in `PaperLib.KottwitzPolygon.kottwitzSet`.

## Main declarations

- `PaperLib.DieudonneModule.IsFrobVerschiebungPair`,
  `PaperLib.DieudonneModule.instIsFrobVerschiebungPairNat`,
  `PaperLib.DieudonneModule.IsIntertwiningMap`, `PaperLib.DieudonneHom.isIntertwiningMap`:
  ring-element `(F, V)` pairs, natural-parameter bridge from `DieudonneModule`, and intertwining
  linear maps.
- `PaperLib.DieudonneModule.pSubmodule`, `PaperLib.DieudonneModule.modPFrob`,
  `PaperLib.DieudonneModule.modPVerschiebung`, `PaperLib.DieudonneModule.localLocalKernel`: the
  submodule `p M`, induced modulo-`p` operators `F̄` and `V̄`, and Oort's local-local kernel
  `ker(F̄) ⊓ ker(V̄)`.
- `PaperLib.DieudonneModule.modPFrob_comp_modPVerschiebung`,
  `PaperLib.DieudonneModule.modPVerschiebung_comp_modPFrob`,
  `PaperLib.DieudonneModule.frob_iterate_verschiebung`,
  `PaperLib.DieudonneModule.verschiebung_iterate_frob`,
  `PaperLib.DieudonneModule.injective_frob`, `PaperLib.DieudonneModule.injective_verschiebung`,
  `PaperLib.DieudonneModule.ker_modPFrob_eq_range_modPVerschiebung`,
  `PaperLib.DieudonneModule.ker_modPVerschiebung_eq_range_modPFrob`: modulo-`p` complex relations,
  iterate powers, injectivity, and modulo-`p` exactness on `p`-torsion-free modules.
- `PaperLib.DieudonneModule.IsPelPolarizationPairing`,
  `PaperLib.DieudonneModule.verschiebung_adj`, `PaperLib.DieudonneModule.frob_similitude`,
  `PaperLib.DieudonneModule.verschiebung_similitude`: PEL alternating polarization pairings and
  their dual adjunction and `p`-similitude identities.
- `PaperLib.DieudonneModule.semilinearProdMap`, `PaperLib.DieudonneModule.semilinearProdMap_def`,
  `PaperLib.DieudonneModule.instIsFrobVerschiebungPairProd`,
  `PaperLib.DieudonneModule.localLocalKernelProdEquiv`: direct products of `(F, V)`-pairs and
  `𝒜(M₁ × M₂) ≃ₗ[R] 𝒜(M₁) × 𝒜(M₂)`.
- `PaperLib.DieudonneModule.etaleFrob`, `PaperLib.DieudonneModule.etaleVerschiebung`,
  `PaperLib.DieudonneModule.connectedFrob`, `PaperLib.DieudonneModule.connectedVerschiebung`,
  `PaperLib.DieudonneModule.supersingularFrob`,
  `PaperLib.DieudonneModule.supersingularVerschiebung`,
  `PaperLib.DieudonneModule.stdSymplecticPlaneForm`: rank-`1` étale, rank-`1` connected, and
  rank-`2` supersingular symplectic models, plus separation and negative witnesses over `ℤ`.
- `PaperLib.Matrix.invariantFactorValuation_ne_top`, `PaperLib.Matrix.hodgeSlopeVec`,
  `PaperLib.Matrix.monotone_hodgeSlopeVec`, `PaperLib.Matrix.katz_lattice_isMazurAdmissible`,
  `PaperLib.Matrix.katz_lattice_mem_kottwitzSet`, `PaperLib.Matrix.katzUpperTriMat`,
  `PaperLib.Matrix.katzUpperTriMat_five_mem_kottwitzSet`: Katz's lattice Mazur inequality and
  `2 × 2` strict Newton-above-Hodge witness at `p = 5`.
-/

public section

open Polynomial TauCeti

namespace PaperLib.DieudonneModule

/-! ### 1. Ring-element Frobenius–Verschiebung pairs and modulo-`p` exactness -/

section FrobVerschiebungPair
variable {R : Type*} [CommRing R] {σ : R ≃+* R}
/-- A ring-element Frobenius–Verschiebung pair `(F, V)` on an `R`-module `M` over `(R, σ, p)`
asserts that `σ` fixes `p` and both composites `F ∘ V` and `V ∘ F` act as `p • ·`. -/
class IsFrobVerschiebungPair (p : R) {M : Type*} [AddCommGroup M] [Module R M]
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) : Prop where
  /-- Invariance of the scalar parameter `p` under `σ`. -/
  map_param : σ p = p
  /-- Composite identity `F (V x) = p • x`. -/
  frob_verschiebung (x : M) : F (V x) = p • x
  /-- Composite identity `V (F x) = p • x`. -/
  verschiebung_frob (x : M) : V (F x) = p • x

/-- Propositional unfolding of `PaperLib.DieudonneModule.IsFrobVerschiebungPair`. -/
theorem isFrobVerschiebungPair_def (p : R) {M : Type*} [AddCommGroup M] [Module R M]
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) :
    IsFrobVerschiebungPair p F V =
      (σ p = p ∧ (∀ x : M, F (V x) = p • x) ∧ ∀ x : M, V (F x) = p • x) :=
  propext ⟨fun h ↦ ⟨h.map_param, h.frob_verschiebung, h.verschiebung_frob⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Characterization of `PaperLib.DieudonneModule.IsFrobVerschiebungPair` by `σ`-invariance of `p`
and the composite identities `F (V x) = p • x` and `V (F x) = p • x`. -/
@[grind =] theorem isFrobVerschiebungPair_iff {p : R} {M : Type*} [AddCommGroup M]
    [Module R M] {F : M →ₛₗ[σ.toRingHom] M} {V : M →ₛₗ[σ.symm.toRingHom] M} :
    IsFrobVerschiebungPair p F V ↔
      σ p = p ∧ (∀ x : M, F (V x) = p • x) ∧ ∀ x : M, V (F x) = p • x :=
  ⟨fun h ↦ ⟨h.map_param, h.frob_verschiebung, h.verschiebung_frob⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Canonical bridge from `DieudonneModule n σ.toRingHom M` at `n : ℕ` to a ring-element
Frobenius–Verschiebung pair at `(n : R)`. -/
@[expose]
instance instIsFrobVerschiebungPairNat (n : ℕ) {M : Type*} [AddCommGroup M] [Module R M]
    [_root_.DieudonneModule n σ.toRingHom M] :
    IsFrobVerschiebungPair (n : R)
      (_root_.DieudonneModule.frob n (σ := σ.toRingHom) (M := M))
      (_root_.DieudonneModule.verschiebungSemilinear σ M n) where
  map_param := map_natCast σ n
  frob_verschiebung x := by
    rw [_root_.DieudonneModule.verschiebungSemilinear_apply,
      _root_.DieudonneModule.frob_verschiebung_apply]
  verschiebung_frob x := by
    rw [_root_.DieudonneModule.verschiebungSemilinear_apply,
      _root_.DieudonneModule.verschiebung_frob_apply]

/-- In any `(F, V)`-pair at parameter `p`, the inverse automorphism `σ.symm` also fixes `p`. -/
theorem map_symm_param (p : R) {M : Type*} [AddCommGroup M] [Module R M]
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    [h : IsFrobVerschiebungPair p F V] : σ.symm p = p :=
  σ.injective (by rw [σ.apply_symm_apply, h.map_param])

/-- In any `(F, V)`-pair at parameter `p`, `F` commutes with `p • ·`. -/
theorem frob_smul_param (p : R) {M : Type*} [AddCommGroup M] [Module R M]
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    [h : IsFrobVerschiebungPair p F V] (x : M) : F (p • x) = p • F x := by
  have hp : σ.toRingHom p = p := h.map_param
  rw [map_smulₛₗ, hp]

/-- In any `(F, V)`-pair at parameter `p`, `V` commutes with `p • ·`. -/
theorem verschiebung_smul_param (p : R) {M : Type*} [AddCommGroup M] [Module R M]
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    [IsFrobVerschiebungPair p F V] (x : M) : V (p • x) = p • V x := by
  have hp : σ.symm.toRingHom p = p := map_symm_param p F V
  rw [map_smulₛₗ, hp]

/-- Predicate asserting that an `R`-linear map `f : M →ₗ[R] N` intertwines `(F_M, V_M)` and
`(F_N, V_N)`, i.e. is a morphism of Dieudonné modules. -/
@[expose]
def IsIntertwiningMap {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (F_M : M →ₛₗ[σ.toRingHom] M) (V_M : M →ₛₗ[σ.symm.toRingHom] M)
    (F_N : N →ₛₗ[σ.toRingHom] N) (V_N : N →ₛₗ[σ.symm.toRingHom] N) (f : M →ₗ[R] N) : Prop :=
  (∀ x : M, f (F_M x) = F_N (f x)) ∧ ∀ x : M, f (V_M x) = V_N (f x)

/-- Propositional unfolding of `PaperLib.DieudonneModule.IsIntertwiningMap`. -/
theorem isIntertwiningMap_def {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (F_M : M →ₛₗ[σ.toRingHom] M) (V_M : M →ₛₗ[σ.symm.toRingHom] M)
    (F_N : N →ₛₗ[σ.toRingHom] N) (V_N : N →ₛₗ[σ.symm.toRingHom] N) (f : M →ₗ[R] N) :
    IsIntertwiningMap F_M V_M F_N V_N f =
      ((∀ x : M, f (F_M x) = F_N (f x)) ∧ ∀ x : M, f (V_M x) = V_N (f x)) := rfl

/-- Characterization of `PaperLib.DieudonneModule.IsIntertwiningMap` by commutation with both
Frobenius and Verschiebung. -/
@[grind =] theorem isIntertwiningMap_iff {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {F_M : M →ₛₗ[σ.toRingHom] M} {V_M : M →ₛₗ[σ.symm.toRingHom] M}
    {F_N : N →ₛₗ[σ.toRingHom] N} {V_N : N →ₛₗ[σ.symm.toRingHom] N} {f : M →ₗ[R] N} :
    IsIntertwiningMap F_M V_M F_N V_N f ↔
      (∀ x : M, f (F_M x) = F_N (f x)) ∧ ∀ x : M, f (V_M x) = V_N (f x) := Iff.rfl

/-- The identity linear map intertwines any `(F, V)`-pair with itself. -/
theorem IsIntertwiningMap.id {M : Type*} [AddCommGroup M] [Module R M]
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) :
    IsIntertwiningMap F V F V (LinearMap.id : M →ₗ[R] M) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Intertwining linear maps are closed under composition. -/
theorem IsIntertwiningMap.comp {M N P : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {F_M : M →ₛₗ[σ.toRingHom] M} {V_M : M →ₛₗ[σ.symm.toRingHom] M}
    {F_N : N →ₛₗ[σ.toRingHom] N} {V_N : N →ₛₗ[σ.symm.toRingHom] N}
    {F_P : P →ₛₗ[σ.toRingHom] P} {V_P : P →ₛₗ[σ.symm.toRingHom] P}
    {g : N →ₗ[R] P} {f : M →ₗ[R] N} (hg : IsIntertwiningMap F_N V_N F_P V_P g)
    (hf : IsIntertwiningMap F_M V_M F_N V_N f) : IsIntertwiningMap F_M V_M F_P V_P (g.comp f) :=
  ⟨fun x ↦ by rw [LinearMap.comp_apply, hf.1 x, hg.1 (f x), LinearMap.comp_apply],
    fun x ↦ by rw [LinearMap.comp_apply, hf.2 x, hg.2 (f x), LinearMap.comp_apply]⟩

end FrobVerschiebungPair
end PaperLib.DieudonneModule

namespace PaperLib.DieudonneHom

/-- Every bundled `DieudonneHom` over `σ : R ≃+* R` has an underlying `R`-linear map satisfying
`PaperLib.DieudonneModule.IsIntertwiningMap`. -/
theorem isIntertwiningMap {n : ℕ} {R : Type*} [CommRing R] {σ : R ≃+* R}
    {M N : Type*} [AddCommGroup M] [Module R M] [_root_.DieudonneModule n σ.toRingHom M]
    [AddCommGroup N] [Module R N] [_root_.DieudonneModule n σ.toRingHom N]
    (f : _root_.DieudonneHom n σ.toRingHom M N) :
    PaperLib.DieudonneModule.IsIntertwiningMap
      (_root_.DieudonneModule.frob n (σ := σ.toRingHom) (M := M))
      (_root_.DieudonneModule.verschiebungSemilinear σ M n)
      (_root_.DieudonneModule.frob n (σ := σ.toRingHom) (M := N))
      (_root_.DieudonneModule.verschiebungSemilinear σ N n) f.toLinearMap :=
  ⟨fun x ↦ f.map_frob x, fun x ↦ by
    simp only [_root_.DieudonneModule.verschiebungSemilinear_apply,
      _root_.DieudonneHom.toLinearMap_apply, _root_.DieudonneHom.map_verschiebung]⟩

end PaperLib.DieudonneHom

namespace PaperLib.DieudonneModule
section ModPReduction
variable {R : Type*} [CommRing R] {σ : R ≃+* R} (p : R) {M : Type*} [AddCommGroup M] [Module R M]
  (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
variable (M) in
/-- The `R`-submodule `p M ⊆ M`, defined as the range of `p • LinearMap.id`. -/
@[expose]
def pSubmodule : Submodule R M := LinearMap.range (p • (LinearMap.id : M →ₗ[R] M))

/-- Definitional unfolding of `PaperLib.DieudonneModule.pSubmodule`. -/
theorem pSubmodule_def : pSubmodule p M = LinearMap.range (p • (LinearMap.id : M →ₗ[R] M)) := rfl

/-- Membership characterization for `PaperLib.DieudonneModule.pSubmodule`. -/
@[grind =] theorem mem_pSubmodule_iff {x : M} :
    x ∈ pSubmodule p M ↔ ∃ y : M, p • y = x := LinearMap.mem_range

/-- Stability of `p M` under `F`. -/
theorem map_mem_pSubmodule_frob [IsFrobVerschiebungPair p F V] {x : M}
    (hx : x ∈ pSubmodule p M) : F x ∈ pSubmodule p M := by
  rcases (mem_pSubmodule_iff p).mp hx with ⟨y, rfl⟩
  exact (mem_pSubmodule_iff p).mpr ⟨F y, (frob_smul_param p F V y).symm⟩

/-- Stability of `p M` under `V`. -/
theorem map_mem_pSubmodule_verschiebung [IsFrobVerschiebungPair p F V] {x : M}
    (hx : x ∈ pSubmodule p M) : V x ∈ pSubmodule p M := by
  rcases (mem_pSubmodule_iff p).mp hx with ⟨y, rfl⟩
  exact (mem_pSubmodule_iff p).mpr ⟨V y, (verschiebung_smul_param p F V y).symm⟩

/-- The induced `σ`-semilinear Frobenius operator `F̄` on the modulo-`p` quotient `M ⧸ p M`. -/
@[expose]
def modPFrob [IsFrobVerschiebungPair p F V] :
    (M ⧸ pSubmodule p M) →ₛₗ[(σ : R →+* R)] (M ⧸ pSubmodule p M) :=
  (pSubmodule p M).mapQ (pSubmodule p M) F fun _ hx ↦ map_mem_pSubmodule_frob p F V hx

/-- Definitional unfolding of `PaperLib.DieudonneModule.modPFrob`. -/
theorem modPFrob_def [IsFrobVerschiebungPair p F V] :
    modPFrob p F V =
      (pSubmodule p M).mapQ (pSubmodule p M) F fun _ hx ↦ map_mem_pSubmodule_frob p F V hx := rfl

/-- Action of `PaperLib.DieudonneModule.modPFrob` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =] theorem modPFrob_mk [IsFrobVerschiebungPair p F V] (x : M) :
    modPFrob p F V (Submodule.Quotient.mk x) = Submodule.Quotient.mk (F x) := rfl

/-- The induced `σ.symm`-semilinear Verschiebung operator `V̄` on `M ⧸ p M`. -/
@[expose]
def modPVerschiebung [IsFrobVerschiebungPair p F V] :
    (M ⧸ pSubmodule p M) →ₛₗ[(σ.symm : R →+* R)] (M ⧸ pSubmodule p M) :=
  (pSubmodule p M).mapQ (pSubmodule p M) V fun _ hx ↦ map_mem_pSubmodule_verschiebung p F V hx

/-- Definitional unfolding of `PaperLib.DieudonneModule.modPVerschiebung`. -/
theorem modPVerschiebung_def [IsFrobVerschiebungPair p F V] :
    modPVerschiebung p F V = (pSubmodule p M).mapQ (pSubmodule p M) V
      fun _ hx ↦ map_mem_pSubmodule_verschiebung p F V hx := rfl

/-- Action of `PaperLib.DieudonneModule.modPVerschiebung` on a quotient class
`Submodule.Quotient.mk x`. -/
@[simp, grind =] theorem modPVerschiebung_mk [IsFrobVerschiebungPair p F V] (x : M) :
    modPVerschiebung p F V (Submodule.Quotient.mk x) = Submodule.Quotient.mk (V x) := rfl

/-- Oort's local-local kernel `𝒜(M) = ker(F̄) ⊓ ker(V̄) ⊆ M ⧸ p M`. -/
@[expose]
def localLocalKernel [IsFrobVerschiebungPair p F V] : Submodule R (M ⧸ pSubmodule p M) :=
  LinearMap.ker (modPFrob p F V) ⊓ LinearMap.ker (modPVerschiebung p F V)

/-- Definitional unfolding of `PaperLib.DieudonneModule.localLocalKernel`. -/
theorem localLocalKernel_def [IsFrobVerschiebungPair p F V] :
    localLocalKernel p F V =
      LinearMap.ker (modPFrob p F V) ⊓ LinearMap.ker (modPVerschiebung p F V) := rfl

/-- Membership characterization for `PaperLib.DieudonneModule.localLocalKernel`. -/
@[simp, grind =] theorem mem_localLocalKernel_iff [IsFrobVerschiebungPair p F V]
    {q : M ⧸ pSubmodule p M} :
    q ∈ localLocalKernel p F V ↔ modPFrob p F V q = 0 ∧ modPVerschiebung p F V q = 0 :=
  Submodule.mem_inf

/-- Modulo `p`, the composite `F̄ ∘ V̄` vanishes identically. -/
@[simp, grind =] theorem modPFrob_comp_modPVerschiebung [h : IsFrobVerschiebungPair p F V]
    (q : M ⧸ pSubmodule p M) : modPFrob p F V (modPVerschiebung p F V q) = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [modPVerschiebung_mk, modPFrob_mk, h.frob_verschiebung, Submodule.Quotient.mk_eq_zero]
    exact (mem_pSubmodule_iff p).mpr ⟨x, rfl⟩

/-- Modulo `p`, the composite `V̄ ∘ F̄` vanishes identically. -/
@[simp, grind =] theorem modPVerschiebung_comp_modPFrob [h : IsFrobVerschiebungPair p F V]
    (q : M ⧸ pSubmodule p M) : modPVerschiebung p F V (modPFrob p F V q) = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [modPFrob_mk, modPVerschiebung_mk, h.verschiebung_frob, Submodule.Quotient.mk_eq_zero]
    exact (mem_pSubmodule_iff p).mpr ⟨x, rfl⟩

/-- Unconditional modulo-`p` complex inclusion `im(V̄) ≤ ker(F̄)`. -/
theorem range_modPVerschiebung_le_ker_modPFrob [IsFrobVerschiebungPair p F V] :
    LinearMap.range (modPVerschiebung p F V) ≤ LinearMap.ker (modPFrob p F V) := by
  rintro _ ⟨q, rfl⟩; exact modPFrob_comp_modPVerschiebung p F V q

/-- Unconditional modulo-`p` complex inclusion `im(F̄) ≤ ker(V̄)`. -/
theorem range_modPFrob_le_ker_modPVerschiebung [IsFrobVerschiebungPair p F V] :
    LinearMap.range (modPFrob p F V) ≤ LinearMap.ker (modPVerschiebung p F V) := by
  rintro _ ⟨q, rfl⟩; exact modPVerschiebung_comp_modPFrob p F V q

private lemma frob_iterate_smul_param [IsFrobVerschiebungPair p F V] (n : ℕ) (x : M) :
    (⇑F)^[n] (p • x) = p • (⇑F)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, frob_smul_param p F V, ih, Function.iterate_succ_apply]

private lemma verschiebung_iterate_smul_param [IsFrobVerschiebungPair p F V] (n : ℕ) (x : M) :
    (⇑V)^[n] (p • x) = p • (⇑V)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, verschiebung_smul_param p F V, ih,
      Function.iterate_succ_apply]

/-- Iterated Frobenius–Verschiebung power identity `F^[n] (V^[n] x) = (p ^ n) • x`. -/
theorem frob_iterate_verschiebung [h : IsFrobVerschiebungPair p F V] (n : ℕ) (x : M) :
    (⇑F)^[n] ((⇑V)^[n] x) = (p ^ n) • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h.frob_verschiebung,
      frob_iterate_smul_param p F V, ih, smul_smul, pow_succ']

/-- Iterated Verschiebung–Frobenius power identity `V^[n] (F^[n] x) = (p ^ n) • x`. -/
theorem verschiebung_iterate_frob [h : IsFrobVerschiebungPair p F V] (n : ℕ) (x : M) :
    (⇑V)^[n] ((⇑F)^[n] x) = (p ^ n) • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h.verschiebung_frob,
      verschiebung_iterate_smul_param p F V, ih, smul_smul, pow_succ']
variable {p F V}
/-- On a `p`-torsion-free module `M`, the Frobenius operator `F` is injective. -/
theorem injective_frob [h : IsFrobVerschiebungPair p F V] (hp_tors : ∀ x : M, p • x = 0 → x = 0) :
    Function.Injective F := fun x y hxy ↦
  sub_eq_zero.mp <| hp_tors (x - y) <| by
    rw [← h.verschiebung_frob, map_sub, hxy, sub_self, map_zero]

/-- On a `p`-torsion-free module `M`, the Verschiebung operator `V` is injective. -/
theorem injective_verschiebung [h : IsFrobVerschiebungPair p F V]
    (hp_tors : ∀ x : M, p • x = 0 → x = 0) : Function.Injective V := fun x y hxy ↦
  sub_eq_zero.mp <| hp_tors (x - y) <| by
    rw [← h.frob_verschiebung, map_sub, hxy, sub_self, map_zero]

/-- **Modulo-`p` de Rham/Hodge exactness (`ker F̄ = im V̄`).** When `M` has no `p`-torsion, the
kernel of `modPFrob` equals the range of `modPVerschiebung`. -/
theorem ker_modPFrob_eq_range_modPVerschiebung [h : IsFrobVerschiebungPair p F V]
    (hp_tors : ∀ x : M, p • x = 0 → x = 0) :
    LinearMap.ker (modPFrob p F V) = LinearMap.range (modPVerschiebung p F V) := by
  refine le_antisymm (fun q hq ↦ ?_) (range_modPVerschiebung_le_ker_modPFrob p F V)
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [LinearMap.mem_ker, modPFrob_mk, Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff] at hq
    rcases hq with ⟨y, hy⟩
    have hv := congrArg V hy.symm
    rw [h.verschiebung_frob, verschiebung_smul_param p F V] at hv
    have hx : x = V y := sub_eq_zero.mp (hp_tors _ (by rw [smul_sub, hv, sub_self]))
    exact ⟨Submodule.Quotient.mk y, by rw [modPVerschiebung_mk, hx]⟩

/-- **Modulo-`p` de Rham/Hodge exactness (`ker V̄ = im F̄`).** When `M` has no `p`-torsion, the
kernel of `modPVerschiebung` equals the range of `modPFrob`. -/
theorem ker_modPVerschiebung_eq_range_modPFrob [h : IsFrobVerschiebungPair p F V]
    (hp_tors : ∀ x : M, p • x = 0 → x = 0) :
    LinearMap.ker (modPVerschiebung p F V) = LinearMap.range (modPFrob p F V) := by
  refine le_antisymm (fun q hq ↦ ?_) (range_modPFrob_le_ker_modPVerschiebung p F V)
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [LinearMap.mem_ker, modPVerschiebung_mk, Submodule.Quotient.mk_eq_zero,
      mem_pSubmodule_iff] at hq
    rcases hq with ⟨y, hy⟩
    have hf := congrArg F hy.symm
    rw [h.frob_verschiebung, frob_smul_param p F V] at hf
    have hx : x = F y := sub_eq_zero.mp (hp_tors _ (by rw [smul_sub, hf, sub_self]))
    exact ⟨Submodule.Quotient.mk y, by rw [modPFrob_mk, hx]⟩

end ModPReduction

/-! ### 2. PEL alternating polarization pairings and `p`-similitude identities -/

section PelPolarization
variable {R : Type*} [CommRing R] {σ : R ≃+* R} {M : Type*} [AddCommGroup M] [Module R M]
/-- A PEL polarization pairing on `(M, F, V)` is an alternating `R`-bilinear form `ψ` satisfying
the Frobenius–Verschiebung adjunction `ψ (F x) y = σ (ψ x (V y))`. -/
class IsPelPolarizationPairing (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    (ψ : LinearMap.BilinForm R M) : Prop where
  /-- Alternating condition `ψ x x = 0` for all `x : M`. -/
  isAlt : ψ.IsAlt
  /-- Frobenius–Verschiebung adjunction `ψ (F x) y = σ (ψ x (V y))`. -/
  frob_adj (x y : M) : ψ (F x) y = σ (ψ x (V y))

/-- Propositional unfolding of `PaperLib.DieudonneModule.IsPelPolarizationPairing`. -/
theorem isPelPolarizationPairing_def (F : M →ₛₗ[σ.toRingHom] M)
    (V : M →ₛₗ[σ.symm.toRingHom] M) (ψ : LinearMap.BilinForm R M) :
    IsPelPolarizationPairing F V ψ = (ψ.IsAlt ∧ ∀ x y : M, ψ (F x) y = σ (ψ x (V y))) :=
  propext ⟨fun h ↦ ⟨h.isAlt, h.frob_adj⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Characterization of `PaperLib.DieudonneModule.IsPelPolarizationPairing` as alternation
together with Frobenius–Verschiebung adjunction. -/
@[grind =] theorem isPelPolarizationPairing_iff {F : M →ₛₗ[σ.toRingHom] M}
    {V : M →ₛₗ[σ.symm.toRingHom] M} {ψ : LinearMap.BilinForm R M} :
    IsPelPolarizationPairing F V ψ ↔ ψ.IsAlt ∧ ∀ x y : M, ψ (F x) y = σ (ψ x (V y)) :=
  ⟨fun h ↦ ⟨h.isAlt, h.frob_adj⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Dual Verschiebung–Frobenius adjunction `ψ (V x) y = σ.symm (ψ x (F y))`. -/
theorem verschiebung_adj (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    (ψ : LinearMap.BilinForm R M) [hψ : IsPelPolarizationPairing F V ψ] (x y : M) :
    ψ (V x) y = σ.symm (ψ x (F y)) := by
  calc
    ψ (V x) y = -ψ y (V x) := (hψ.isAlt.neg_eq y (V x)).symm
    _ = -σ.symm (ψ (F y) x) := by rw [hψ.frob_adj y x, σ.symm_apply_apply]
    _ = σ.symm (-ψ (F y) x) := (map_neg σ.symm _).symm
    _ = σ.symm (ψ x (F y)) := by rw [hψ.isAlt.neg_eq]

/-- **Frobenius `p`-similitude identity:** `ψ (F x) (F y) = p * σ (ψ x y)`. -/
theorem frob_similitude (p : R) (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    (ψ : LinearMap.BilinForm R M) [hFV : IsFrobVerschiebungPair p F V]
    [hψ : IsPelPolarizationPairing F V ψ] (x y : M) : ψ (F x) (F y) = p * σ (ψ x y) := by
  rw [hψ.frob_adj, hFV.verschiebung_frob, map_smul, smul_eq_mul, map_mul, hFV.map_param]

/-- **Verschiebung `p`-similitude identity:** `ψ (V x) (V y) = p * σ.symm (ψ x y)`. -/
theorem verschiebung_similitude (p : R) (F : M →ₛₗ[σ.toRingHom] M)
    (V : M →ₛₗ[σ.symm.toRingHom] M) (ψ : LinearMap.BilinForm R M)
    [hFV : IsFrobVerschiebungPair p F V] [IsPelPolarizationPairing F V ψ] (x y : M) :
    ψ (V x) (V y) = p * σ.symm (ψ x y) := by
  rw [verschiebung_adj F V ψ, hFV.frob_verschiebung, map_smul, smul_eq_mul, map_mul,
    map_symm_param p F V]

end PelPolarization

/-! ### 3. Direct products, rank-1 models, and the rank-2 supersingular symplectic model -/

section SemilinearProd
variable {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] {τ : R₁ →+* R₂}
  {M₁ N₁ M₂ N₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid N₁]
  [AddCommMonoid M₂] [AddCommMonoid N₂]
  [Module R₁ M₁] [Module R₁ N₁] [Module R₂ M₂] [Module R₂ N₂]
/-- Componentwise product `M₁ × N₁ →ₛₗ[τ] M₂ × N₂` of two `τ`-semilinear maps. -/
@[expose]
def semilinearProdMap (f : M₁ →ₛₗ[τ] M₂) (g : N₁ →ₛₗ[τ] N₂) : (M₁ × N₁) →ₛₗ[τ] (M₂ × N₂) where
  toFun x := (f x.1, g x.2)
  map_add' x y := Prod.ext (map_add f x.1 y.1) (map_add g x.2 y.2)
  map_smul' r x := Prod.ext (map_smulₛₗ f r x.1) (map_smulₛₗ g r x.2)

/-- Definitional unfolding of `PaperLib.DieudonneModule.semilinearProdMap`. -/
theorem semilinearProdMap_def (f : M₁ →ₛₗ[τ] M₂) (g : N₁ →ₛₗ[τ] N₂) :
    ⇑(semilinearProdMap f g) = Prod.map f g := rfl

/-- Evaluation of `PaperLib.DieudonneModule.semilinearProdMap` on a pair `x : M₁ × N₁`. -/
@[simp, grind =] theorem semilinearProdMap_apply (f : M₁ →ₛₗ[τ] M₂) (g : N₁ →ₛₗ[τ] N₂)
    (x : M₁ × N₁) : semilinearProdMap f g x = (f x.1, g x.2) := rfl

end SemilinearProd

section DirectProduct
variable {R : Type*} [CommRing R] {σ : R ≃+* R} (p : R)
  {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  (F₁ : M₁ →ₛₗ[σ.toRingHom] M₁) (V₁ : M₁ →ₛₗ[σ.symm.toRingHom] M₁)
  (F₂ : M₂ →ₛₗ[σ.toRingHom] M₂) (V₂ : M₂ →ₛₗ[σ.symm.toRingHom] M₂)
/-- Direct products of `(F, V)`-pairs inherit a componentwise `(F, V)`-pair structure. -/
@[expose]
instance instIsFrobVerschiebungPairProd
    [h₁ : IsFrobVerschiebungPair p F₁ V₁] [h₂ : IsFrobVerschiebungPair p F₂ V₂] :
    IsFrobVerschiebungPair p (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂) where
  map_param := h₁.map_param
  frob_verschiebung x := Prod.ext (h₁.frob_verschiebung x.1) (h₂.frob_verschiebung x.2)
  verschiebung_frob x := Prod.ext (h₁.verschiebung_frob x.1) (h₂.verschiebung_frob x.2)

/-- On `M₁ × M₂`, the scalar multiple submodule `p (M₁ × M₂)` splits as `(p M₁).prod (p M₂)`. -/
theorem pSubmodule_prod :
    pSubmodule p (M₁ × M₂) = (pSubmodule p M₁).prod (pSubmodule p M₂) := by
  ext ⟨x₁, x₂⟩
  simp only [mem_pSubmodule_iff, Submodule.mem_prod]
  exact ⟨fun ⟨⟨y₁, y₂⟩, h⟩ ↦ ⟨⟨y₁, congrArg Prod.fst h⟩, ⟨y₂, congrArg Prod.snd h⟩⟩,
    fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩⟩

/-- Canonical `R`-linear isomorphism `((M₁ × M₂) ⧸ p (M₁ × M₂)) ≃ₗ[R] (M₁ ⧸ p M₁) × (M₂ ⧸ p M₂)`. -/
@[expose]
def quotientPSubmoduleProdEquiv :
    ((M₁ × M₂) ⧸ pSubmodule p (M₁ × M₂)) ≃ₗ[R]
      (M₁ ⧸ pSubmodule p M₁) × (M₂ ⧸ pSubmodule p M₂) :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R (M₁ × M₂))
      (by simpa using pSubmodule_prod p)).trans
    (Submodule.quotientProdEquiv (pSubmodule p M₁) (pSubmodule p M₂))

/-- Forward action of `PaperLib.DieudonneModule.quotientPSubmoduleProdEquiv` on a quotient
class. -/
@[simp, grind =] theorem quotientPSubmoduleProdEquiv_mk (x : M₁ × M₂) :
    quotientPSubmoduleProdEquiv p (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk x.1, Submodule.Quotient.mk x.2) := by
  simp [quotientPSubmoduleProdEquiv]

/-- Inverse action of `PaperLib.DieudonneModule.quotientPSubmoduleProdEquiv` on a pair of quotient
classes. -/
@[simp, grind =] theorem quotientPSubmoduleProdEquiv_symm_mk (x₁ : M₁) (x₂ : M₂) :
    (quotientPSubmoduleProdEquiv p).symm (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) =
      Submodule.Quotient.mk (x₁, x₂) := by
  apply (quotientPSubmoduleProdEquiv p).injective; simp

/-- Membership in `localLocalKernel` on a direct product splits componentwise along
`quotientPSubmoduleProdEquiv`. -/
theorem mem_localLocalKernel_prod_iff
    [IsFrobVerschiebungPair p F₁ V₁] [IsFrobVerschiebungPair p F₂ V₂]
    (q : (M₁ × M₂) ⧸ pSubmodule p (M₁ × M₂)) :
    q ∈ localLocalKernel p (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂) ↔
      (quotientPSubmoduleProdEquiv p q).1 ∈ localLocalKernel p F₁ V₁ ∧
        (quotientPSubmoduleProdEquiv p q).2 ∈ localLocalKernel p F₂ V₂ := by
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rcases x with ⟨x₁, x₂⟩
    simp only [mem_localLocalKernel_iff, quotientPSubmoduleProdEquiv_mk, modPFrob_mk,
      modPVerschiebung_mk, semilinearProdMap_apply, Submodule.Quotient.mk_eq_zero]
    rw [pSubmodule_prod, Submodule.mem_prod, Submodule.mem_prod]
    tauto

/-- Canonical `R`-linear decomposition `𝒜(M₁ × M₂) ≃ₗ[R] 𝒜(M₁) × 𝒜(M₂)` of the local-local
kernel of a direct product. -/
@[expose]
def localLocalKernelProdEquiv
    [IsFrobVerschiebungPair p F₁ V₁] [IsFrobVerschiebungPair p F₂ V₂] :
    localLocalKernel p (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂) ≃ₗ[R]
      localLocalKernel p F₁ V₁ × localLocalKernel p F₂ V₂ where
  toFun z :=
    (⟨(quotientPSubmoduleProdEquiv p z.1).1,
        ((mem_localLocalKernel_prod_iff p F₁ V₁ F₂ V₂ z.1).mp z.2).1⟩,
     ⟨(quotientPSubmoduleProdEquiv p z.1).2,
        ((mem_localLocalKernel_prod_iff p F₁ V₁ F₂ V₂ z.1).mp z.2).2⟩)
  map_add' z w := Prod.ext
    (Subtype.ext <| congrArg Prod.fst <| (quotientPSubmoduleProdEquiv p).map_add z.1 w.1)
    (Subtype.ext <| congrArg Prod.snd <| (quotientPSubmoduleProdEquiv p).map_add z.1 w.1)
  map_smul' r z := Prod.ext
    (Subtype.ext <| congrArg Prod.fst <| (quotientPSubmoduleProdEquiv p).map_smul r z.1)
    (Subtype.ext <| congrArg Prod.snd <| (quotientPSubmoduleProdEquiv p).map_smul r z.1)
  invFun u :=
    ⟨(quotientPSubmoduleProdEquiv p).symm (u.1.1, u.2.1), by
      rw [mem_localLocalKernel_prod_iff]; simp [u.1.2, u.2.2]⟩
  left_inv z := Subtype.ext <| (quotientPSubmoduleProdEquiv p).symm_apply_apply z.1
  right_inv u := Prod.ext
    (Subtype.ext <| congrArg Prod.fst <|
      (quotientPSubmoduleProdEquiv p).apply_symm_apply (u.1.1, u.2.1))
    (Subtype.ext <| congrArg Prod.snd <|
      (quotientPSubmoduleProdEquiv p).apply_symm_apply (u.1.1, u.2.1))

/-- First projection of `PaperLib.DieudonneModule.localLocalKernelProdEquiv`. -/
@[simp, grind =] theorem localLocalKernelProdEquiv_apply_fst
    [IsFrobVerschiebungPair p F₁ V₁] [IsFrobVerschiebungPair p F₂ V₂]
    (z : localLocalKernel p (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂)) :
    ((localLocalKernelProdEquiv p F₁ V₁ F₂ V₂ z).1 : M₁ ⧸ pSubmodule p M₁) =
      (quotientPSubmoduleProdEquiv p z.1).1 := rfl

/-- Second projection of `PaperLib.DieudonneModule.localLocalKernelProdEquiv`. -/
@[simp, grind =] theorem localLocalKernelProdEquiv_apply_snd
    [IsFrobVerschiebungPair p F₁ V₁] [IsFrobVerschiebungPair p F₂ V₂]
    (z : localLocalKernel p (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂)) :
    ((localLocalKernelProdEquiv p F₁ V₁ F₂ V₂ z).2 : M₂ ⧸ pSubmodule p M₂) =
      (quotientPSubmoduleProdEquiv p z.1).2 := rfl

/-- Coercion of the inverse of `PaperLib.DieudonneModule.localLocalKernelProdEquiv` to the product
quotient. -/
@[simp, grind =] theorem localLocalKernelProdEquiv_symm_apply_coe
    [IsFrobVerschiebungPair p F₁ V₁] [IsFrobVerschiebungPair p F₂ V₂]
    (u : localLocalKernel p F₁ V₁ × localLocalKernel p F₂ V₂) :
    ((localLocalKernelProdEquiv p F₁ V₁ F₂ V₂).symm u : (M₁ × M₂) ⧸ pSubmodule p (M₁ × M₂)) =
      (quotientPSubmoduleProdEquiv p).symm (u.1.1, u.2.1) := rfl

end DirectProduct

section StandardModels
variable {R : Type*} [CommRing R] (σ : R ≃+* R) (p : R)
/-- Frobenius operator `x ↦ σ x` of the rank-`1` étale model on `R`. -/
@[expose]
def etaleFrob : R →ₛₗ[σ.toRingHom] R where
  toFun x := σ x
  map_add' := map_add σ
  map_smul' r x := by simp [smul_eq_mul]

/-- Evaluation of `PaperLib.DieudonneModule.etaleFrob` at `x : R`. -/
@[simp, grind =] theorem etaleFrob_apply (x : R) : etaleFrob σ x = σ x := rfl

/-- Verschiebung operator `x ↦ p * σ.symm x` of the rank-`1` étale model on `R`. -/
@[expose]
def etaleVerschiebung : R →ₛₗ[σ.symm.toRingHom] R where
  toFun x := p * σ.symm x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' r x := by
    simp only [smul_eq_mul, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul]; ring

/-- Evaluation of `PaperLib.DieudonneModule.etaleVerschiebung` at `x : R`. -/
@[simp, grind =]
theorem etaleVerschiebung_apply (x : R) : etaleVerschiebung σ p x = p * σ.symm x := rfl

/-- When `σ p = p`, `(etaleFrob σ, etaleVerschiebung σ p)` forms an `(F, V)`-pair on `R`. -/
theorem isFrobVerschiebungPair_etale (hp : σ p = p) :
    IsFrobVerschiebungPair p (etaleFrob σ) (etaleVerschiebung σ p) where
  map_param := hp
  frob_verschiebung x := by
    rw [etaleFrob_apply, etaleVerschiebung_apply, map_mul, hp, σ.apply_symm_apply, smul_eq_mul]
  verschiebung_frob x := by
    rw [etaleVerschiebung_apply, etaleFrob_apply, σ.symm_apply_apply, smul_eq_mul]

/-- Unconditional injectivity of `modPFrob` on the rank-`1` étale model: `ker(F̄_ét) = ⊥`. -/
theorem ker_modPFrob_etale (hp : σ p = p) :
    let _ := isFrobVerschiebungPair_etale σ p hp
    LinearMap.ker (modPFrob p (etaleFrob σ) (etaleVerschiebung σ p)) = ⊥ := by
  let _ := isFrobVerschiebungPair_etale σ p hp
  change LinearMap.ker (modPFrob p (etaleFrob σ) (etaleVerschiebung σ p)) = ⊥
  rw [Submodule.eq_bot_iff]; intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [LinearMap.mem_ker, modPFrob_mk, etaleFrob_apply, Submodule.Quotient.mk_eq_zero,
      mem_pSubmodule_iff] at hq
    rcases hq with ⟨y, hy⟩
    rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff]
    exact ⟨σ.symm y, by
      simpa [smul_eq_mul, map_symm_param p (etaleFrob σ) (etaleVerschiebung σ p)] using
        congrArg σ.symm hy⟩

/-- The local-local kernel `𝒜(R)` of the rank-`1` étale model vanishes unconditionally. -/
theorem localLocalKernel_etale (hp : σ p = p) :
    let _ := isFrobVerschiebungPair_etale σ p hp
    localLocalKernel p (etaleFrob σ) (etaleVerschiebung σ p) = ⊥ := by
  let _ := isFrobVerschiebungPair_etale σ p hp
  change localLocalKernel p (etaleFrob σ) (etaleVerschiebung σ p) = ⊥
  rw [localLocalKernel_def, ker_modPFrob_etale σ p hp, bot_inf_eq]

/-- Frobenius operator `x ↦ p * σ x` of the rank-`1` multiplicative/connected model on `R`. -/
@[expose]
def connectedFrob : R →ₛₗ[σ.toRingHom] R where
  toFun x := p * σ x
  map_add' x y := by rw [map_add, mul_add]
  map_smul' r x := by
    simp only [smul_eq_mul, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul]; ring

/-- Evaluation of `PaperLib.DieudonneModule.connectedFrob` at `x : R`. -/
@[simp, grind =] theorem connectedFrob_apply (x : R) : connectedFrob σ p x = p * σ x := rfl

/-- Verschiebung operator `x ↦ σ.symm x` of the rank-`1` multiplicative/connected model on `R`. -/
@[expose]
def connectedVerschiebung : R →ₛₗ[σ.symm.toRingHom] R where
  toFun x := σ.symm x
  map_add' := map_add σ.symm
  map_smul' r x := by simp [smul_eq_mul]

/-- Evaluation of `PaperLib.DieudonneModule.connectedVerschiebung` at `x : R`. -/
@[simp, grind =]
theorem connectedVerschiebung_apply (x : R) : connectedVerschiebung σ x = σ.symm x := rfl

/-- When `σ p = p`, `(connectedFrob σ p, connectedVerschiebung σ)` forms an `(F, V)`-pair on `R`. -/
theorem isFrobVerschiebungPair_connected (hp : σ p = p) :
    IsFrobVerschiebungPair p (connectedFrob σ p) (connectedVerschiebung σ) where
  map_param := hp
  frob_verschiebung x := by
    rw [connectedFrob_apply, connectedVerschiebung_apply, σ.apply_symm_apply, smul_eq_mul]
  verschiebung_frob x := by
    have hp' : σ.symm p = p := σ.injective (by rw [σ.apply_symm_apply, hp])
    rw [connectedVerschiebung_apply, connectedFrob_apply, map_mul, hp', σ.symm_apply_apply,
      smul_eq_mul]

/-- Unconditional injectivity of `modPVerschiebung` on the rank-`1` connected model:
`ker(V̄_mult) = ⊥`. -/
theorem ker_modPVerschiebung_connected (hp : σ p = p) :
    let _ := isFrobVerschiebungPair_connected σ p hp
    LinearMap.ker (modPVerschiebung p (connectedFrob σ p) (connectedVerschiebung σ)) = ⊥ := by
  let _ := isFrobVerschiebungPair_connected σ p hp
  change LinearMap.ker (modPVerschiebung p (connectedFrob σ p) (connectedVerschiebung σ)) = ⊥
  rw [Submodule.eq_bot_iff]; intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ x =>
    rw [LinearMap.mem_ker, modPVerschiebung_mk, connectedVerschiebung_apply,
      Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff] at hq
    rcases hq with ⟨y, hy⟩
    rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff]
    exact ⟨σ y, by simpa [smul_eq_mul, hp] using congrArg σ hy⟩

/-- The local-local kernel `𝒜(R)` of the rank-`1` connected model vanishes unconditionally. -/
theorem localLocalKernel_connected (hp : σ p = p) :
    let _ := isFrobVerschiebungPair_connected σ p hp
    localLocalKernel p (connectedFrob σ p) (connectedVerschiebung σ) = ⊥ := by
  let _ := isFrobVerschiebungPair_connected σ p hp
  change localLocalKernel p (connectedFrob σ p) (connectedVerschiebung σ) = ⊥
  rw [localLocalKernel_def, ker_modPVerschiebung_connected σ p hp, inf_bot_eq]

/-- When `p` is not a unit in `R`, the modulo-`p` quotient `R ⧸ p R` is nontrivial. -/
theorem nontrivial_quotient_pSubmodule_of_not_isUnit {p : R} (hp : ¬ IsUnit p) :
    Nontrivial (R ⧸ pSubmodule p R) := by
  refine ⟨⟨Submodule.Quotient.mk 1, 0, fun h ↦ hp ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff] at h
  rcases h with ⟨y, hy⟩
  exact .of_mul_eq_one y hy

/-- Frobenius operator `(x, y) ↦ (-p * σ y, σ x)` of the rank-`2` supersingular model on
`R × R`. -/
@[expose]
def supersingularFrob : (R × R) →ₛₗ[σ.toRingHom] (R × R) where
  toFun z := (-p * σ z.2, σ z.1)
  map_add' z w := Prod.ext (by simp only [Prod.snd_add, Prod.fst_add, map_add]; ring)
    (map_add σ z.1 w.1)
  map_smul' r z := Prod.ext
    (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul]; ring)
    (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul])

/-- Evaluation of `PaperLib.DieudonneModule.supersingularFrob` at `z : R × R`. -/
@[simp, grind =] theorem supersingularFrob_apply (z : R × R) :
    supersingularFrob σ p z = (-p * σ z.2, σ z.1) := rfl

/-- Verschiebung operator `(x, y) ↦ (p * σ.symm y, -σ.symm x)` of the rank-`2` supersingular
model on `R × R`. -/
@[expose]
def supersingularVerschiebung : (R × R) →ₛₗ[σ.symm.toRingHom] (R × R) where
  toFun z := (p * σ.symm z.2, -σ.symm z.1)
  map_add' z w := Prod.ext (by simp only [Prod.snd_add, Prod.fst_add, map_add]; ring)
    (by simp only [Prod.snd_add, Prod.fst_add, map_add]; ring)
  map_smul' r z := Prod.ext
    (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul]; ring)
    (by simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, map_mul]; ring)

/-- Evaluation of `PaperLib.DieudonneModule.supersingularVerschiebung` at `z : R × R`. -/
@[simp, grind =] theorem supersingularVerschiebung_apply (z : R × R) :
    supersingularVerschiebung σ p z = (p * σ.symm z.2, -σ.symm z.1) := rfl

/-- When `σ p = p`, `(supersingularFrob σ p, supersingularVerschiebung σ p)` forms a rank-`2`
Frobenius–Verschiebung pair on `R × R`. -/
theorem isFrobVerschiebungPair_supersingular (hp : σ p = p) :
    IsFrobVerschiebungPair p (supersingularFrob σ p) (supersingularVerschiebung σ p) where
  map_param := hp
  frob_verschiebung z := by
    rw [supersingularVerschiebung_apply, supersingularFrob_apply]; ext <;> simp [hp, smul_eq_mul]
  verschiebung_frob z := by
    have hp' : σ.symm p = p := σ.injective (by rw [σ.apply_symm_apply, hp])
    rw [supersingularFrob_apply, supersingularVerschiebung_apply]; ext <;> simp [hp', smul_eq_mul]

/-- The standard symplectic bilinear form `ψ((x₁, y₁), (x₂, y₂)) = x₁ * y₂ - y₁ * x₂` on
`R × R`. -/
@[expose]
def stdSymplecticPlaneForm : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun z w ↦ z.1 * w.2 - z.2 * w.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Evaluation of `PaperLib.DieudonneModule.stdSymplecticPlaneForm` on `z, w : R × R`. -/
@[simp, grind =] theorem stdSymplecticPlaneForm_apply (z w : R × R) :
    stdSymplecticPlaneForm z w = z.1 * w.2 - z.2 * w.1 := rfl

/-- `stdSymplecticPlaneForm` is alternating (`ψ(z, z) = 0`). -/
theorem isAlt_stdSymplecticPlaneForm : (stdSymplecticPlaneForm (R := R)).IsAlt :=
  fun z ↦ by simp [mul_comm]

/-- When `σ p = p`, `stdSymplecticPlaneForm` is a PEL polarization pairing on the rank-`2`
supersingular Dieudonné module `(R × R, supersingularFrob σ p, supersingularVerschiebung σ p)`. -/
theorem isPelPolarizationPairing_supersingular (hp : σ p = p) :
    IsPelPolarizationPairing (supersingularFrob σ p) (supersingularVerschiebung σ p)
      (stdSymplecticPlaneForm (R := R)) where
  isAlt := isAlt_stdSymplecticPlaneForm
  frob_adj z w := by
    simp only [stdSymplecticPlaneForm_apply, supersingularFrob_apply,
      supersingularVerschiebung_apply, map_sub, map_mul, map_neg, hp,
      RingEquiv.apply_symm_apply]
    ring

/-- On the rank-`2` supersingular model, the modulo-`p` class of `(0, 1)` lies in `𝒜(R × R)`. -/
theorem mk_zero_one_mem_localLocalKernel_supersingular (hp : σ p = p) :
    let _ := isFrobVerschiebungPair_supersingular σ p hp
    (Submodule.Quotient.mk (0, 1) : (R × R) ⧸ pSubmodule p (R × R)) ∈
      localLocalKernel p (supersingularFrob σ p) (supersingularVerschiebung σ p) := by
  let _ := isFrobVerschiebungPair_supersingular σ p hp
  change (Submodule.Quotient.mk (0, 1) : (R × R) ⧸ pSubmodule p (R × R)) ∈
    localLocalKernel p (supersingularFrob σ p) (supersingularVerschiebung σ p)
  rw [mem_localLocalKernel_iff, modPFrob_mk, modPVerschiebung_mk, supersingularFrob_apply,
    supersingularVerschiebung_apply, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
    mem_pSubmodule_iff, mem_pSubmodule_iff]
  refine ⟨⟨(-1, 0), ?_⟩, ⟨(1, 0), ?_⟩⟩ <;> ext <;> simp [smul_eq_mul]

/-- Whenever `p` is not a unit in `R`, `Submodule.Quotient.mk (0, 1)` in `(R × R) ⧸ p (R × R)`
is nonzero. -/
theorem mk_zero_one_ne_zero_of_not_isUnit {p : R} (hp_unit : ¬ IsUnit p) :
    (Submodule.Quotient.mk (0, 1) : (R × R) ⧸ pSubmodule p (R × R)) ≠ 0 := fun h0 ↦ by
  rw [Submodule.Quotient.mk_eq_zero, mem_pSubmodule_iff] at h0
  rcases h0 with ⟨⟨_, y₂⟩, hy⟩
  exact hp_unit (.of_mul_eq_one y₂ (congrArg Prod.snd hy))

/-- Whenever `σ p = p` and `p` is not a unit in `R`, `𝒜(R × R) ≠ ⊥` on the rank-`2`
supersingular model. -/
theorem localLocalKernel_supersingular_ne_bot (hp : σ p = p) (hp_unit : ¬ IsUnit p) :
    let _ := isFrobVerschiebungPair_supersingular σ p hp
    localLocalKernel p (supersingularFrob σ p) (supersingularVerschiebung σ p) ≠ ⊥ := by
  let _ := isFrobVerschiebungPair_supersingular σ p hp
  change localLocalKernel p (supersingularFrob σ p) (supersingularVerschiebung σ p) ≠ ⊥
  intro hbot
  have hmem : (Submodule.Quotient.mk (0, 1) : (R × R) ⧸ pSubmodule p (R × R)) ∈
      localLocalKernel p (supersingularFrob σ p) (supersingularVerschiebung σ p) :=
    mk_zero_one_mem_localLocalKernel_supersingular σ p hp
  rw [hbot, Submodule.mem_bot] at hmem
  exact mk_zero_one_ne_zero_of_not_isUnit hp_unit hmem

end StandardModels

section ConcreteIntWitnesses

/-- Concrete separation witness over `R = ℤ` at `p = 5`: the rank-`2` supersingular model has
nonzero local-local kernel, whereas the ordinary product `étale × connected` has `𝒜 = ⊥`. -/
theorem intFiveSupersingular_ne_ordinary :
    let _ := isFrobVerschiebungPair_supersingular (RingEquiv.refl ℤ) (5 : ℤ) rfl
    let _ := isFrobVerschiebungPair_etale (RingEquiv.refl ℤ) (5 : ℤ) rfl
    let _ := isFrobVerschiebungPair_connected (RingEquiv.refl ℤ) (5 : ℤ) rfl
    localLocalKernel (5 : ℤ) (supersingularFrob (RingEquiv.refl ℤ) (5 : ℤ))
        (supersingularVerschiebung (RingEquiv.refl ℤ) (5 : ℤ)) ≠ ⊥ ∧
      localLocalKernel (5 : ℤ)
        (semilinearProdMap (etaleFrob (RingEquiv.refl ℤ))
          (connectedFrob (RingEquiv.refl ℤ) (5 : ℤ)))
        (semilinearProdMap (etaleVerschiebung (RingEquiv.refl ℤ) (5 : ℤ))
          (connectedVerschiebung (RingEquiv.refl ℤ))) = ⊥ := by
  let _ := isFrobVerschiebungPair_supersingular (RingEquiv.refl ℤ) (5 : ℤ) rfl
  let _ := isFrobVerschiebungPair_etale (RingEquiv.refl ℤ) (5 : ℤ) rfl
  let _ := isFrobVerschiebungPair_connected (RingEquiv.refl ℤ) (5 : ℤ) rfl
  have hnotunit : ¬ IsUnit (5 : ℤ) := fun hu ↦ by
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega
  refine ⟨localLocalKernel_supersingular_ne_bot (RingEquiv.refl ℤ) 5 rfl hnotunit, ?_⟩
  rw [Submodule.eq_bot_iff]; intro q hq
  rw [mem_localLocalKernel_prod_iff, localLocalKernel_etale (RingEquiv.refl ℤ) 5 rfl,
    localLocalKernel_connected (RingEquiv.refl ℤ) 5 rfl, Submodule.mem_bot,
    Submodule.mem_bot] at hq
  exact (quotientPSubmoduleProdEquiv (5 : ℤ)).injective
    ((Prod.ext hq.1 hq.2).trans (map_zero _).symm)

/-- Negative witness for `IsFrobVerschiebungPair`: whenever `p ≠ 1`, pairing the étale Frobenius
`etaleFrob σ` with the connected Verschiebung `connectedVerschiebung σ` fails `F ∘ V = p • ·`. -/
theorem not_isFrobVerschiebungPair_etale_connected {R : Type*} [CommRing R] (σ : R ≃+* R)
    {p : R} (hp : p ≠ 1) :
    ¬ IsFrobVerschiebungPair p (etaleFrob σ) (connectedVerschiebung σ) := fun h ↦ by
  have h1 := h.frob_verschiebung 1
  simp only [etaleFrob_apply, connectedVerschiebung_apply, map_one, smul_eq_mul, mul_one] at h1
  exact hp h1.symm

/-- Concrete negative witness over `ℤ` at `p = 5`: `(etaleFrob refl, connectedVerschiebung refl)`
is not a Frobenius–Verschiebung pair at `5`. -/
theorem not_isFrobVerschiebungPair_intFive :
    ¬ IsFrobVerschiebungPair (5 : ℤ) (etaleFrob (RingEquiv.refl ℤ))
      (connectedVerschiebung (RingEquiv.refl ℤ)) :=
  not_isFrobVerschiebungPair_etale_connected (RingEquiv.refl ℤ) (by decide)

/-- Negative witness for `IsIntertwiningMap`: whenever `p ≠ 1`, the identity map on `R` does not
intertwine the rank-`1` étale `(F, V)`-pair with the rank-`1` connected `(F, V)`-pair. -/
theorem not_isIntertwiningMap_id_etale_connected {R : Type*} [CommRing R] (σ : R ≃+* R)
    {p : R} (hp : p ≠ 1) :
    ¬ IsIntertwiningMap (etaleFrob σ) (etaleVerschiebung σ p)
        (connectedFrob σ p) (connectedVerschiebung σ) (LinearMap.id : R →ₗ[R] R) := fun h ↦ by
  have h1 := h.1 1
  simp only [LinearMap.id_coe, id_eq, etaleFrob_apply, connectedFrob_apply, map_one,
    mul_one] at h1
  exact hp h1.symm

/-- Concrete negative witness over `ℤ` at `p = 5`: `LinearMap.id` does not intertwine the rank-`1`
étale and connected Dieudonné models at `5`. -/
theorem not_isIntertwiningMap_id_etale_connected_intFive :
    ¬ IsIntertwiningMap (etaleFrob (RingEquiv.refl ℤ)) (etaleVerschiebung (RingEquiv.refl ℤ) 5)
        (connectedFrob (RingEquiv.refl ℤ) 5) (connectedVerschiebung (RingEquiv.refl ℤ))
        (LinearMap.id : ℤ →ₗ[ℤ] ℤ) :=
  not_isIntertwiningMap_id_etale_connected (RingEquiv.refl ℤ) (by decide)

/-- Negative witness over `ℤ × ℤ`: `stdSymplecticPlaneForm` is alternating, yet is NOT an
`IsPelPolarizationPairing` for the étale product pair at `p = 5`. -/
theorem exists_isAlt_not_isPelPolarizationPairing :
    ∃ ψ : LinearMap.BilinForm ℤ (ℤ × ℤ), ψ.IsAlt ∧
      ¬ IsPelPolarizationPairing
        (semilinearProdMap (etaleFrob (RingEquiv.refl ℤ)) (etaleFrob (RingEquiv.refl ℤ)))
        (semilinearProdMap (etaleVerschiebung (RingEquiv.refl ℤ) (5 : ℤ))
          (etaleVerschiebung (RingEquiv.refl ℤ) (5 : ℤ))) ψ := by
  refine ⟨stdSymplecticPlaneForm, isAlt_stdSymplecticPlaneForm, fun h ↦ ?_⟩
  have hadj := h.frob_adj (1, 0) (0, 1)
  norm_num [stdSymplecticPlaneForm_apply] at hadj

end ConcreteIntWitnesses
end PaperLib.DieudonneModule

/-! ### 4. Katz's Lattice Mazur Inequality and `2 × 2` Integral Witness -/

namespace PaperLib.Matrix
section KatzLatticeTheorem
variable {R : Type*} [CommRing R] {d : ℕ} {A L Q : _root_.Matrix (Fin d) (Fin d) R}
  {s : Fin d → R} {v : AddValuation R (WithTop ℝ)}
/-- Under a nonnegative additive valuation `v`, if `L * A * Q = diagonal s` with `det L, det Q ∈ Rˣ`
and `v A.det ≠ ⊤`, every invariant factor `s i` has finite valuation `v (s i) ≠ ⊤`. -/
theorem invariantFactorValuation_ne_top (hv : ∀ x, 0 ≤ v x) (hL : IsUnit L.det)
    (hQ : IsUnit Q.det) (hsnf : L * A * Q = _root_.Matrix.diagonal s) (hdet : v A.det ≠ ⊤)
    (i : Fin d) :
    v (s i) ≠ ⊤ := by
  rw [_root_.Matrix.valuation_det_eq_sum_of_mul_mul_eq_diagonal hv hL hQ hsnf, Ne,
    WithTop.sum_eq_top] at hdet
  exact fun hi ↦ hdet ⟨i, Finset.mem_univ i, hi⟩

/-- The real Hodge invariant-factor slope tuple `μ_i = v(s_i)` extracted from finite invariant
factor valuations `hfin : ∀ i, v (s i) ≠ ⊤` with zero totalized fallback. -/
@[expose]
noncomputable def hodgeSlopeVec (s : Fin d → R) (v : AddValuation R (WithTop ℝ))
    (hfin : ∀ i : Fin d, v (s i) ≠ ⊤) : Fin d → ℝ := fun i ↦ (v (s i)).untop (hfin i)

/-- Definitional unfolding of `PaperLib.Matrix.hodgeSlopeVec`. -/
theorem hodgeSlopeVec_def (s : Fin d → R) (v : AddValuation R (WithTop ℝ))
    (hfin : ∀ i : Fin d, v (s i) ≠ ⊤) :
    hodgeSlopeVec s v hfin = fun i ↦ (v (s i)).untop (hfin i) := rfl

/-- Evaluation of `PaperLib.Matrix.hodgeSlopeVec` at index `i`. -/
@[simp, grind =] theorem hodgeSlopeVec_apply (s : Fin d → R) (v : AddValuation R (WithTop ℝ))
    (hfin : ∀ i : Fin d, v (s i) ≠ ⊤) (i : Fin d) :
    hodgeSlopeVec s v hfin i = (v (s i)).untop (hfin i) := rfl

/-- Coercing `hodgeSlopeVec s v hfin i` to `WithTop ℝ` recovers `v (s i)` exactly. -/
theorem coe_hodgeSlopeVec (s : Fin d → R) (v : AddValuation R (WithTop ℝ))
    (hfin : ∀ i : Fin d, v (s i) ≠ ⊤) (i : Fin d) :
    ((hodgeSlopeVec s v hfin i : ℝ) : WithTop ℝ) = v (s i) :=
  WithTop.coe_untop (v (s i)) (hfin i)

/-- When `v` is nonnegative on `R` and `s_0 ∣ s_1 ∣ ⋯ ∣ s_{d-1}`, `hodgeSlopeVec s v hfin` is
nondecreasing. -/
theorem monotone_hodgeSlopeVec (hv : ∀ x, 0 ≤ v x) (hs : ∀ ⦃i j : Fin d⦄, i ≤ j → s i ∣ s j)
    (hfin : ∀ i : Fin d, v (s i) ≠ ⊤) : Monotone (hodgeSlopeVec s v hfin) := fun _ _ hij ↦
  WithTop.coe_le_coe.mp <| by
    simpa only [coe_hodgeSlopeVec] using AddValuation.map_le_map_of_dvd hv (hs hij)

private lemma heights_anchoredPolygon_of_le {k : ℕ} {Γ : Type*} [AddCommMonoid Γ] [Preorder Γ]
    (ν : Fin d → Γ) (hν : Monotone ν) (hk : k ≤ d) :
    (PaperLib.KottwitzPolygon.anchoredPolygon ν hν).heights k =
      ((TauCeti.prefixSum k ν : Γ) : WithTop Γ) := by
  set P := PaperLib.KottwitzPolygon.anchoredPolygon ν hν
  have hkP : k ≤ P.length := by simpa [P] using hk
  have h1 := P.heights_start_add hkP
  have hps : TauCeti.prefixSum k P.slope = TauCeti.prefixSum k ν := by
    rw [TauCeti.prefixSum_eq_sum_castLE hkP, TauCeti.prefixSum_eq_sum_castLE hk]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [P]
  simpa [P, hps] using h1

/-- **Katz's Lattice Mazur Inequality (`IsMazurAdmissible` form).** If `L * A * Q = diagonal s` is
a Smith normal form of `A` with `det A` of finite valuation under a nonnegative additive valuation
`v`, and the Newton polygon of `det(I_d - X A)` agrees on `[0, d]` with the anchored polygon of a
nondecreasing tuple `ν : Fin d → ℝ`, then `ν` is Mazur-admissible relative to
`hodgeSlopeVec s v`. -/
theorem katz_lattice_isMazurAdmissible (hv : ∀ x, 0 ≤ v x) (hL : IsUnit L.det)
    (hQ : IsUnit Q.det) (hs : ∀ ⦃i j : Fin d⦄, i ≤ j → s i ∣ s j)
    (hsnf : L * A * Q = _root_.Matrix.diagonal s) (hdet : v A.det ≠ ⊤) {ν : Fin d → ℝ}
    (hν : Monotone ν)
    (hNP : ∀ k ≤ d, A.charpolyRev.newtonPolygon v k =
      (PaperLib.KottwitzPolygon.anchoredPolygon ν hν).heights k) :
    PaperLib.KottwitzPolygon.IsMazurAdmissible
      (hodgeSlopeVec s v (invariantFactorValuation_ne_top hv hL hQ hsnf hdet)) ν := by
  set hfin := invariantFactorValuation_ne_top hv hL hQ hsnf hdet
  set μ := hodgeSlopeVec s v hfin
  have hfun : (fun i ↦ v (s i)) = fun i ↦ ((μ i : ℝ) : WithTop ℝ) :=
    funext fun i ↦ (coe_hodgeSlopeVec s v hfin i).symm
  rw [PaperLib.KottwitzPolygon.isMazurAdmissible_iff,
    PaperLib.KottwitzPolygon.polygonLE_iff_forall_le]
  refine ⟨hν, fun k hk ↦ ?_, ?_⟩
  · have hkatz := _root_.Matrix.prefixSum_le_newtonPolygon_charpolyRev_of_mul_mul_eq_diagonal
      hv hL hQ hs hsnf hdet hk
    rw [hfun, TauCeti.prefixSum_def, ← WithTop.coe_sum, ← TauCeti.prefixSum_def, hNP k hk,
      heights_anchoredPolygon_of_le ν hν hk] at hkatz
    exact WithTop.coe_le_coe.mp hkatz
  · have hend :=
      _root_.Matrix.newtonPolygon_charpolyRev_apply_card_of_mul_mul_eq_diagonal hv hL hQ hsnf
    rw [hNP d le_rfl, heights_anchoredPolygon_of_le ν hν le_rfl,
      TauCeti.prefixSum_of_le le_rfl, hfun, ← WithTop.coe_sum] at hend
    exact WithTop.coe_inj.mp hend.symm

/-- **Katz's Lattice Mazur Inequality (`kottwitzSet` membership form).** If `L * A * Q = diagonal s`
is a Smith normal form of `A` with `v A.det ≠ ⊤` under a nonnegative additive valuation `v`, and
`A.charpolyRev.newtonPolygon v` agrees on `[0, d]` with
`PaperLib.KottwitzPolygon.anchoredPolygon ν hν`, then
`ν ∈ PaperLib.KottwitzPolygon.kottwitzSet (hodgeSlopeVec s v ...)`. -/
theorem katz_lattice_mem_kottwitzSet (hv : ∀ x, 0 ≤ v x) (hL : IsUnit L.det)
    (hQ : IsUnit Q.det) (hs : ∀ ⦃i j : Fin d⦄, i ≤ j → s i ∣ s j)
    (hsnf : L * A * Q = _root_.Matrix.diagonal s) (hdet : v A.det ≠ ⊤) {ν : Fin d → ℝ}
    (hν : Monotone ν)
    (hNP : ∀ k ≤ d, A.charpolyRev.newtonPolygon v k =
      (PaperLib.KottwitzPolygon.anchoredPolygon ν hν).heights k) :
    ν ∈ PaperLib.KottwitzPolygon.kottwitzSet
      (hodgeSlopeVec s v (invariantFactorValuation_ne_top hv hL hQ hsnf hdet)) :=
  PaperLib.KottwitzPolygon.mem_kottwitzSet_iff.mpr
    (katz_lattice_isMazurAdmissible hv hL hQ hs hsnf hdet hν hNP)

end KatzLatticeTheorem

section KatzLatticeWitness

private def enatToWithTopReal : ℕ∞ →+o WithTop ℝ :=
  { (Nat.castAddMonoidHom ℝ).ENatMap with
    monotone' := fun a b hab ↦ by
      cases a with
      | top => rw [top_le_iff] at hab; subst hab; exact le_rfl
      | coe m =>
        cases b with
        | top => exact le_top
        | coe n => exact WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (WithTop.coe_le_coe.mp hab)) }

private noncomputable def primeIntAddVal {p : ℤ} (hp : Prime p) : AddValuation ℤ (WithTop ℝ) :=
  (multiplicity_addValuation hp).map enatToWithTopReal rfl

private lemma primeIntAddVal_nonneg {p : ℤ} (hp : Prime p) (x : ℤ) :
    0 ≤ primeIntAddVal hp x := by
  change (0 : WithTop ℝ) ≤ enatToWithTopReal (emultiplicity p x)
  rw [← map_zero enatToWithTopReal]; exact enatToWithTopReal.monotone' bot_le

private lemma primeIntAddVal_self {p : ℤ} (hp : Prime p) :
    primeIntAddVal hp p = (1 : ℝ) := by
  have hfin : FiniteMultiplicity p p := FiniteMultiplicity.of_not_isUnit hp.not_isUnit hp.ne_zero
  change ENat.map (Nat.castAddMonoidHom ℝ) (emultiplicity p p) = (1 : ℝ)
  rw [hfin.emultiplicity_self, ENat.map_one]; simp

private lemma primeIntAddVal_of_not_dvd {p x : ℤ} (hp : Prime p) (h : ¬ p ∣ x) :
    primeIntAddVal hp x = (0 : ℝ) := by
  change ENat.map (Nat.castAddMonoidHom ℝ) (emultiplicity p x) = (0 : ℝ)
  rw [emultiplicity_eq_zero.mpr h]; exact map_zero enatToWithTopReal

private lemma primeFive : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

/-- Concrete `2 × 2` upper-triangular lattice matrix `[[p, 1], [0, p]]` whose Smith normal form has
invariant factors `(1, -p ^ 2)` (Hodge slopes `(0, 2)`) while its Fredholm determinant
`(1 - p X) ^ 2` has Newton slopes `(1, 1)`. -/
@[expose]
def katzUpperTriMat {R : Type*} [Semiring R] (p : R) : _root_.Matrix (Fin 2) (Fin 2) R :=
  _root_.Matrix.of ![![p, 1], ![0, p]]

/-- Definitional unfolding of `PaperLib.Matrix.katzUpperTriMat`. -/
theorem katzUpperTriMat_def {R : Type*} [Semiring R] (p : R) :
    katzUpperTriMat p = _root_.Matrix.of ![![p, 1], ![0, p]] := rfl

private def katzLeftUnimodular (p : ℤ) : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
  _root_.Matrix.of ![![1, 0], ![-p, 1]]

private def katzRightUnimodular (p : ℤ) : _root_.Matrix (Fin 2) (Fin 2) ℤ :=
  _root_.Matrix.of ![![0, 1], ![1, -p]]

private lemma katzUpperTriMat_snf (p : ℤ) :
    katzLeftUnimodular p * katzUpperTriMat p * katzRightUnimodular p =
      _root_.Matrix.diagonal ![1, -p ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [katzLeftUnimodular, katzUpperTriMat, katzRightUnimodular, sq]

private lemma coeff_katzUpperTriMat_one (p : ℤ) :
    (katzUpperTriMat p).charpolyRev.coeff 1 = -(2 * p) := by
  have hcp : (katzUpperTriMat p).charpolyRev = 1 - C (2 * p) * X + C (p ^ 2) * X ^ 2 := by
    simp [katzUpperTriMat, _root_.Matrix.charpolyRev, _root_.Matrix.det_fin_two,
      _root_.Matrix.one_fin_two]; ring
  rw [hcp, coeff_add, coeff_sub, ← C_1, coeff_C_of_ne_zero one_ne_zero,
    coeff_C_mul, coeff_X_one, mul_one, zero_sub, coeff_C_mul, coeff_X_pow]; simp

private lemma coeff_katzUpperTriMat_two (p : ℤ) :
    (katzUpperTriMat p).charpolyRev.coeff 2 = p ^ 2 := by
  simpa [katzUpperTriMat, _root_.Matrix.det_fin_two, sq] using
    _root_.Matrix.coeff_charpolyRev_card (katzUpperTriMat p)

private lemma val_neg_ten_five : primeIntAddVal primeFive (-10) = (1 : ℝ) := by
  have h10 : (-10 : ℤ) = (-2) * 5 := by norm_num
  rw [h10, AddValuation.map_mul, primeIntAddVal_of_not_dvd primeFive (by decide),
    primeIntAddVal_self primeFive, ← WithTop.coe_add, zero_add]

private lemma val_twenty_five_five : primeIntAddVal primeFive 25 = (2 : ℝ) := by
  have h25 : (25 : ℤ) = 5 * 5 := by norm_num
  rw [h25, AddValuation.map_mul, primeIntAddVal_self primeFive, ← WithTop.coe_add]; norm_num

/-- Non-vacuous `2 × 2` witness over `ℤ` at `p = 5`: `katzUpperTriMat 5` satisfies all hypotheses
of `katz_lattice_mem_kottwitzSet`, witnessing strict Newton-above-Hodge dominance `(1, 1) ∈
ℬ((0, 2))` with monotone Hodge vector `(0, 2) ≠ (1, 1)`. -/
theorem katzUpperTriMat_five_mem_kottwitzSet :
    ∃ (v : AddValuation ℤ (WithTop ℝ)) (L Q : _root_.Matrix (Fin 2) (Fin 2) ℤ) (s : Fin 2 → ℤ)
      (hv : ∀ x, 0 ≤ v x) (hL : IsUnit L.det) (hQ : IsUnit Q.det)
      (hsnf : L * katzUpperTriMat 5 * Q = _root_.Matrix.diagonal s)
      (hdet : v (katzUpperTriMat 5).det ≠ ⊤),
      (∀ ⦃i j : Fin 2⦄, i ≤ j → s i ∣ s j) ∧
        Monotone (hodgeSlopeVec s v (invariantFactorValuation_ne_top hv hL hQ hsnf hdet)) ∧
        PaperLib.KottwitzPolygon.isoclinicVec 2 (1 : ℝ) ∈
          PaperLib.KottwitzPolygon.kottwitzSet
            (hodgeSlopeVec s v (invariantFactorValuation_ne_top hv hL hQ hsnf hdet)) ∧
        hodgeSlopeVec s v (invariantFactorValuation_ne_top hv hL hQ hsnf hdet) = ![0, 2] := by
  let v := primeIntAddVal primeFive
  let L := katzLeftUnimodular 5
  let Q := katzRightUnimodular 5
  let s : Fin 2 → ℤ := ![1, -(5 : ℤ) ^ 2]
  have hv : ∀ x, 0 ≤ v x := primeIntAddVal_nonneg primeFive
  have hL : IsUnit L.det :=
    (by simp [L, katzLeftUnimodular, _root_.Matrix.det_fin_two] : L.det = 1) ▸ isUnit_one
  have hQ : IsUnit Q.det :=
    (by simp [Q, katzRightUnimodular, _root_.Matrix.det_fin_two] : Q.det = -1) ▸ isUnit_neg_one
  have hs : ∀ ⦃i j : Fin 2⦄, i ≤ j → s i ∣ s j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · exact one_dvd _
    · exact absurd hij (by decide)
    · exact dvd_rfl
  have hsnf : L * katzUpperTriMat 5 * Q = _root_.Matrix.diagonal s := katzUpperTriMat_snf 5
  have hdet_eq : (katzUpperTriMat (5 : ℤ)).det = 25 := by
    simp [katzUpperTriMat, _root_.Matrix.det_fin_two]
  have hdet : v (katzUpperTriMat 5).det ≠ ⊤ := by
    rw [hdet_eq, val_twenty_five_five]; exact WithTop.coe_ne_top
  set ν := PaperLib.KottwitzPolygon.isoclinicVec 2 (1 : ℝ)
  set hν := PaperLib.KottwitzPolygon.monotone_isoclinicVec 2 (1 : ℝ)
  have hc1 : (katzUpperTriMat (5 : ℤ)).charpolyRev.coeff 1 = -10 := by
    rw [coeff_katzUpperTriMat_one]; norm_num
  have hc2 : (katzUpperTriMat (5 : ℤ)).charpolyRev.coeff 2 = 25 := by
    rw [coeff_katzUpperTriMat_two]; norm_num
  have hNP : ∀ k ≤ 2, (katzUpperTriMat 5).charpolyRev.newtonPolygon v k =
      (PaperLib.KottwitzPolygon.anchoredPolygon ν hν).heights k := by
    set P := PaperLib.KottwitzPolygon.anchoredPolygon ν hν
    have hP_le : P.heights ≤ (katzUpperTriMat 5).charpolyRev.newtonPolygon v := by
      rw [_root_.Matrix.heights_le_newtonPolygon_charpolyRev_iff (by simp [P]) (by simp [P])]
      intro j hj; rw [Fintype.card_fin] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [P]
      · have hinit : ((P.initialHeight + prefixSum 1 P.slope : ℝ) : WithTop ℝ) = P.heights 1 := by
          simpa [P] using (P.heights_start_add (k := 1) (by simp [P])).symm
        rw [hinit, heights_anchoredPolygon_of_le ν hν (by decide), hc1, val_neg_ten_five]; simp [ν]
      · have hinit : ((P.initialHeight + prefixSum 2 P.slope : ℝ) : WithTop ℝ) = P.heights 2 := by
          simpa [P] using (P.heights_start_add (k := 2) (by simp [P])).symm
        rw [hinit, heights_anchoredPolygon_of_le ν hν (by decide), hc2, val_twenty_five_five]
        simp [ν]
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [_root_.Matrix.newtonPolygon_charpolyRev_apply_zero,
        heights_anchoredPolygon_of_le ν hν (by decide)]
      simp
    · refine le_antisymm ((Polynomial.newtonPolygon_le _ _ 1).trans ?_) (hP_le 1)
      rw [hc1, val_neg_ten_five, heights_anchoredPolygon_of_le ν hν (by decide)]; simp [ν]
    · have hnp2 : (katzUpperTriMat 5).charpolyRev.newtonPolygon v 2 = (2 : ℝ) := by
        simpa [v, hdet_eq, val_twenty_five_five] using
          _root_.Matrix.newtonPolygon_charpolyRev_apply_card (v := v) (katzUpperTriMat 5)
      rw [hnp2, heights_anchoredPolygon_of_le ν hν (by decide)]; simp [ν]
  refine ⟨v, L, Q, s, hv, hL, hQ, hsnf, hdet, hs, monotone_hodgeSlopeVec hv hs _,
    katz_lattice_mem_kottwitzSet hv hL hQ hs hsnf hdet hν hNP, ?_⟩
  ext i; fin_cases i
  · apply WithTop.coe_inj.mp; rw [coe_hodgeSlopeVec]; simp [s]
  · apply WithTop.coe_inj.mp; rw [coe_hodgeSlopeVec]
    change v (s 1) = ((2 : ℝ) : WithTop ℝ)
    have hs1 : s 1 = -25 := by simp [s]
    rw [hs1, AddValuation.map_neg]; exact val_twenty_five_five

end KatzLatticeWitness
end PaperLib.Matrix
