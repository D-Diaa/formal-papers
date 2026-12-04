module

public import PaperLib.AlgebraicGeometry.Frobenius.PartialFrobenius
public import PaperLib.AlgebraicGeometry.Frobenius.PartialFrobeniusHasseOda.ResidueFrobeniusTwist
public import Mathlib.RingTheory.WittVector.Complete

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.AlgebraicGeometry.Frobenius.Product
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism

/-!
# Real Multiplication Partial Frobenius Displays, Exactness, and Scheme Factorizations

This module develops rank-`2` integral real-multiplication Dieudonné / de Rham--Oda displays
`RMPartialFrobeniusDisplay p W k B σB` over `(W, k, B, σB)`, their Witt-vector constructors,
total `(F, V)`-pairs, modulo-`p` exactness (`ker F = im V = ω^{(p)}` and `ker V = im F` of rank
`1`), directional partial Frobenius decompositions, and the genus-`2` scheme-level partial
Frobenius factorization bridge.

All results are proved under standard Lean axioms.
-/

public section

open scoped NumberField

namespace AlgebraicGeometry.RMRosatiSerreTate

/-! ### 1. `RMPartialFrobeniusDisplay` Structure and Accessors -/

section Displays

/-- A `B`-decomposed rank-`2` integral Dieudonné / de Rham--Oda display over `(W, k, B, σB)` with
partial Frobenius `fInt β`, partial Verschiebung `vInt β`, and Hodge line `ω_β ⊆ mMod β`. -/
structure RMPartialFrobeniusDisplay.{uM, uW, uk, uB} (p : ℕ) [Fact p.Prime]
    (W : Type uW) [CommRing W] (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
    (B : Type uB) [Fintype B] [DecidableEq B] (σB : Equiv.Perm B) :
    Type (max uW uk uB (uM + 1)) where
  /-- Integral `W`-module summands `mInt β`. -/
  mInt : B → Type uM
  [instAddCommGroup : ∀ β, AddCommGroup (mInt β)]
  [instModule : ∀ β, Module W (mInt β)]
  [instFree : ∀ β, Module.Free W (mInt β)]
  [instFinite : ∀ β, Module.Finite W (mInt β)]
  /-- Each integral summand `mInt β` has rank `2` over `W`. -/
  rank_eq_two : ∀ β, Module.finrank W (mInt β) = 2
  /-- Each integral summand `mInt β` is `p`-torsion-free. -/
  p_torsionFree : ∀ β (x : mInt β), (p : W) • x = 0 → x = 0
  /-- Frobenius lift on `W`. -/
  σW : W ≃+* W
  /-- Invariance of `(p : W)` under `σW`. -/
  σW_p : σW.toRingHom (p : W) = (p : W)
  /-- Reduction isomorphism `W ⧸ (p) ≃+* k`. -/
  red : W ⧸ Ideal.span {(p : W)} ≃+* k
  /-- Compatibility of `σW` with `frobeniusEquiv k p` modulo `p`. -/
  red_frob : ∀ w : W, red (Ideal.Quotient.mk _ (σW.toRingHom w)) =
    (frobeniusEquiv k p).toRingHom (red (Ideal.Quotient.mk _ w))
  /-- Partial Frobenius `mInt (σB.symm β) →ₛₗ[σW] mInt β`. -/
  fInt : ∀ β, mInt (σB.symm β) →ₛₗ[σW.toRingHom] mInt β
  /-- Partial Verschiebung `mInt β →ₛₗ[σW⁻¹] mInt (σB.symm β)`. -/
  vInt : ∀ β, mInt β →ₛₗ[σW.symm.toRingHom] mInt (σB.symm β)
  /-- `fInt β ∘ vInt β = p • id`. -/
  frob_verschiebung : ∀ β (x : mInt β), fInt β (vInt β x) = (p : W) • x
  /-- `vInt β ∘ fInt β = p • id`. -/
  verschiebung_frob : ∀ β (y : mInt (σB.symm β)), vInt β (fInt β y) = (p : W) • y
  /-- Hodge filtration line `ω_β ⊆ mMod β`. -/
  hodgeLine : ∀ β, Submodule k (ModPReduction W (p : W) k red (mInt β))
  /-- Rank-`1` condition `finrank k (ω_β) = 1`. -/
  finrank_hodgeLine : ∀ β, Module.finrank k (hodgeLine β) = 1
  /-- Compatibility `ω_{σB.symm β}^{(p)} = ker (fMod β)`. -/
  twist_hodgeLine_eq_ker : ∀ β, FrobTwistMod.twistSubmodule p k (hodgeLine (σB.symm β)) =
    LinearMap.ker (FrobTwistMod.lift (ModPReduction.mapSemilinear σW_p red_frob (fInt β)))

attribute [instance] RMPartialFrobeniusDisplay.instAddCommGroup
  RMPartialFrobeniusDisplay.instModule RMPartialFrobeniusDisplay.instFree
  RMPartialFrobeniusDisplay.instFinite

namespace RMPartialFrobeniusDisplay

section Accessors
variable {p : ℕ} [Fact p.Prime] {W : Type*} [CommRing W]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}
  (D : RMPartialFrobeniusDisplay p W k B σB)

/-- Mod-`p` reduction `mMod β = mInt β ⧸ p mInt β` over `k`. -/
abbrev mMod (β : B) := ModPReduction W (p : W) k D.red (D.mInt β)

/-- Frobenius-semilinear reduction `F̄_β : mMod (σB.symm β) →ₛₗ[φ] mMod β`. -/
noncomputable def fQuot (β : B) :
    D.mMod (σB.symm β) →ₛₗ[(frobeniusEquiv k p).toRingHom] D.mMod β :=
  ModPReduction.mapSemilinear D.σW_p D.red_frob (D.fInt β)

theorem F_quot_def (β : B) :
    D.fQuot β = ModPReduction.mapSemilinear D.σW_p D.red_frob (D.fInt β) := by
  rw [fQuot]

@[simp, grind =] theorem F_quot_mkQuot (β : B) (x : D.mInt (σB.symm β)) :
    D.fQuot β (ModPReduction.mkQuot W (p : W) k D.red (D.mInt (σB.symm β)) x) =
      ModPReduction.mkQuot W (p : W) k D.red (D.mInt β) (D.fInt β x) := by
  rw [F_quot_def, ModPReduction.mapSemilinear_mkQuot]

private lemma red_frob_symm (w : W) :
    D.red (Ideal.Quotient.mk _ (D.σW.symm.toRingHom w)) =
      (frobeniusEquiv k p).symm.toRingHom (D.red (Ideal.Quotient.mk _ w)) := by
  apply (frobeniusEquiv k p).injective
  have h1 := D.red_frob (D.σW.symm w)
  have h2 : D.σW.toRingHom (D.σW.symm w) = w := D.σW.apply_symm_apply w
  rw [h2] at h1
  change (frobeniusEquiv k p) (D.red (Ideal.Quotient.mk _ (D.σW.symm w))) =
    (frobeniusEquiv k p) ((frobeniusEquiv k p).symm (D.red (Ideal.Quotient.mk _ w)))
  rw [(frobeniusEquiv k p).apply_symm_apply]; exact h1.symm

/-- Inverse-Frobenius-semilinear reduction `V̄_β : mMod β →ₛₗ[φ⁻¹] mMod (σB.symm β)`. -/
noncomputable def vQuot (β : B) :
    D.mMod β →ₛₗ[(frobeniusEquiv k p).symm.toRingHom] D.mMod (σB.symm β) :=
  ModPReduction.mapSemilinear
    (show D.σW.symm.toRingHom (p : W) = (p : W) from D.σW.symm_apply_eq.mpr D.σW_p.symm)
    D.red_frob_symm (D.vInt β)

@[simp, grind =] theorem V_quot_mkQuot (β : B) (x : D.mInt β) :
    D.vQuot β (ModPReduction.mkQuot W (p : W) k D.red (D.mInt β) x) =
      ModPReduction.mkQuot W (p : W) k D.red (D.mInt (σB.symm β)) (D.vInt β x) := by
  rw [vQuot, ModPReduction.mapSemilinear_mkQuot]

/-- Induced `k`-linear mod-`p` Frobenius `fMod β : (mMod (σB.symm β))^{(p)} →ₗ[k] mMod β`. -/
noncomputable def fMod (β : B) : FrobTwistMod p k (D.mMod (σB.symm β)) →ₗ[k] D.mMod β :=
  FrobTwistMod.lift (D.fQuot β)

theorem F_mod_def (β : B) : D.fMod β = FrobTwistMod.lift (D.fQuot β) := by rw [fMod]

/-- Induced `k`-linear mod-`p` Verschiebung `vMod β : mMod β →ₗ[k] (mMod (σB.symm β))^{(p)}`. -/
noncomputable def vMod (β : B) : D.mMod β →ₗ[k] FrobTwistMod p k (D.mMod (σB.symm β)) :=
  FrobTwistMod.desc (D.vQuot β)

theorem V_mod_def (β : B) : D.vMod β = FrobTwistMod.desc (D.vQuot β) := by rw [vMod]

@[simp, grind =] theorem F_mod_mkQuot (β : B) (x : D.mInt (σB.symm β)) :
    D.fMod β ⟨ModPReduction.mkQuot W (p : W) k D.red (D.mInt (σB.symm β)) x⟩ =
      ModPReduction.mkQuot W (p : W) k D.red (D.mInt β) (D.fInt β x) := by
  rw [fMod, fQuot, FrobTwistMod.lift_apply, ModPReduction.mapSemilinear_mkQuot]

@[simp, grind =] theorem V_mod_mkQuot_toMod (β : B) (x : D.mInt β) :
    (D.vMod β (ModPReduction.mkQuot W (p : W) k D.red (D.mInt β) x)).toMod =
      ModPReduction.mkQuot W (p : W) k D.red (D.mInt (σB.symm β)) (D.vInt β x) := by
  rw [vMod, vQuot, FrobTwistMod.desc_toMod, ModPReduction.mapSemilinear_mkQuot]

theorem twist_hodgeLine_eq_ker_F_mod (β : B) :
    FrobTwistMod.twistSubmodule p k (D.hodgeLine (σB.symm β)) = LinearMap.ker (D.fMod β) :=
  D.twist_hodgeLine_eq_ker β

theorem finrank_M_mod_eq_two (β : B) : Module.finrank k (D.mMod β) = 2 := by
  rw [ModPReduction.finrank_eq, D.rank_eq_two β]

/-- Finite-dimensionality of `D.mMod β` over `k`. -/
theorem finite_M_mod (β : B) : Module.Finite k (D.mMod β) :=
  Module.Finite.of_basis (ModPReduction.basis (Module.Free.chooseBasis W (D.mInt β)))

/-- Finite-dimensionality of `FrobTwistMod p k (D.mMod β)` over `k`. -/
theorem finite_twist_M_mod (β : B) : Module.Finite k (FrobTwistMod p k (D.mMod β)) :=
  Module.Finite.of_basis
    (FrobTwistMod.basis (ModPReduction.basis (Module.Free.chooseBasis W (D.mInt β))))

end Accessors

/-! ### 2. Constructors (`NumberField` and `WittVector p k`) -/

section Constructors

/-- Specialized display for `B = (𝓞 F →+* k)` and `σB = residueFrobPerm F p k`. -/
@[expose] def ofNumberField (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (W : Type*) [CommRing W] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Fintype (𝓞 F →+* k)] [DecidableEq (𝓞 F →+* k)]
    (D : RMPartialFrobeniusDisplay p W k (𝓞 F →+* k) (residueFrobPerm F p k)) :
    RMPartialFrobeniusDisplay p W k (𝓞 F →+* k) (residueFrobPerm F p k) := D

theorem ofNumberField_def (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    (W : Type*) [CommRing W] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Fintype (𝓞 F →+* k)] [DecidableEq (𝓞 F →+* k)]
    (D : RMPartialFrobeniusDisplay p W k (𝓞 F →+* k) (residueFrobPerm F p k)) :
    ofNumberField F p W k D = D := rfl

/-- Any free `WittVector p k`-module is `p`-torsion-free. -/
theorem wittVector_free_p_torsionFree {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] {M : Type*} [AddCommGroup M]
    [Module (WittVector p k) M] [Module.Free (WittVector p k) M]
    (x : M) (hx : (p : WittVector p k) • x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis (WittVector p k) M
  have hx' : (p : WittVector p k) • b.repr x = 0 := by rw [← map_smul, hx, map_zero]
  rw [← b.linearCombination_repr x]
  suffices h0 : b.repr x = 0 by rw [h0, map_zero]
  refine Finsupp.ext fun i ↦ WittVector.eq_zero_of_p_mul_eq_zero (b.repr x i) ?_
  rw [mul_comm]; simpa using congrArg (fun f : _ →₀ WittVector p k ↦ f i) hx'

/-- Compatibility of `WittVector.frobeniusEquiv p k` with `frobeniusEquiv k p` under
`WittVector.quotientPEquiv`. -/
theorem wittVector_red_frob {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [PerfectRing k p] (w : WittVector p k) :
    WittVector.quotientPEquiv
        (Ideal.Quotient.mk _ ((WittVector.frobeniusEquiv p k).toRingHom w)) =
      (frobeniusEquiv k p).toRingHom (WittVector.quotientPEquiv (Ideal.Quotient.mk _ w)) := by
  change WittVector.quotientPEquiv (Quot.mk _ (WittVector.frobeniusEquiv p k w)) =
    (WittVector.quotientPEquiv (Quot.mk _ w)) ^ p
  rw [WittVector.quotientPEquiv_mk, WittVector.quotientPEquiv_mk, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.frobeniusEquiv_apply,
    WittVector.coeff_frobenius_charP]

/-- Specialized Witt-vector constructor (`W = WittVector p k`). -/
@[expose] noncomputable def ofWittVector (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (B : Type*) [Fintype B] [DecidableEq B] (σB : Equiv.Perm B)
    (M_int : B → Type*) [∀ β, AddCommGroup (M_int β)] [∀ β, Module (WittVector p k) (M_int β)]
    [∀ β, Module.Free (WittVector p k) (M_int β)] [∀ β, Module.Finite (WittVector p k) (M_int β)]
    (rank_eq_two : ∀ β, Module.finrank (WittVector p k) (M_int β) = 2)
    (F_int : ∀ β, M_int (σB.symm β) →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] M_int β)
    (V_int : ∀ β, M_int β →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M_int (σB.symm β))
    (frob_verschiebung : ∀ β (x : M_int β), F_int β (V_int β x) = (p : WittVector p k) • x)
    (verschiebung_frob : ∀ β (y : M_int (σB.symm β)),
      V_int β (F_int β y) = (p : WittVector p k) • y)
    (hodgeLine : ∀ β, Submodule k (ModPReduction (WittVector p k) (p : WittVector p k) k
      WittVector.quotientPEquiv (M_int β)))
    (finrank_hodgeLine : ∀ β, Module.finrank k (hodgeLine β) = 1)
    (twist_hodgeLine_eq_ker : ∀ β, FrobTwistMod.twistSubmodule p k (hodgeLine (σB.symm β)) =
      LinearMap.ker (FrobTwistMod.lift (ModPReduction.mapSemilinear
        (map_natCast (WittVector.frobeniusEquiv p k).toRingHom p) wittVector_red_frob
        (F_int β)))) :
    RMPartialFrobeniusDisplay p (WittVector p k) k B σB where
  mInt := M_int; rank_eq_two := rank_eq_two
  p_torsionFree := fun _ x hx ↦ wittVector_free_p_torsionFree x hx
  σW := WittVector.frobeniusEquiv p k
  σW_p := map_natCast (WittVector.frobeniusEquiv p k).toRingHom p
  red := WittVector.quotientPEquiv; red_frob := wittVector_red_frob
  fInt := F_int; vInt := V_int
  frob_verschiebung := frob_verschiebung; verschiebung_frob := verschiebung_frob
  hodgeLine := hodgeLine; finrank_hodgeLine := finrank_hodgeLine
  twist_hodgeLine_eq_ker := twist_hodgeLine_eq_ker

theorem ofWittVector_M_int {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}
    {M_int : B → Type*} [∀ β, AddCommGroup (M_int β)] [∀ β, Module (WittVector p k) (M_int β)]
    [∀ β, Module.Free (WittVector p k) (M_int β)] [∀ β, Module.Finite (WittVector p k) (M_int β)]
    {rank_eq_two F_int V_int frob_verschiebung verschiebung_frob hodgeLine finrank_hodgeLine
      twist_hodgeLine_eq_ker} :
    (ofWittVector p k B σB M_int rank_eq_two F_int V_int frob_verschiebung verschiebung_frob
      hodgeLine finrank_hodgeLine twist_hodgeLine_eq_ker).mInt = M_int := rfl

theorem ofWittVector_red {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}
    {M_int : B → Type*} [∀ β, AddCommGroup (M_int β)] [∀ β, Module (WittVector p k) (M_int β)]
    [∀ β, Module.Free (WittVector p k) (M_int β)] [∀ β, Module.Finite (WittVector p k) (M_int β)]
    {rank_eq_two F_int V_int frob_verschiebung verschiebung_frob hodgeLine finrank_hodgeLine
      twist_hodgeLine_eq_ker} :
    (ofWittVector p k B σB M_int rank_eq_two F_int V_int frob_verschiebung verschiebung_frob
      hodgeLine finrank_hodgeLine twist_hodgeLine_eq_ker).red = WittVector.quotientPEquiv := rfl

theorem ofWittVector_hodgeLine {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}
    {M_int : B → Type*} [∀ β, AddCommGroup (M_int β)] [∀ β, Module (WittVector p k) (M_int β)]
    [∀ β, Module.Free (WittVector p k) (M_int β)] [∀ β, Module.Finite (WittVector p k) (M_int β)]
    {rank_eq_two F_int V_int frob_verschiebung verschiebung_frob hodgeLine finrank_hodgeLine
      twist_hodgeLine_eq_ker} :
    (ofWittVector p k B σB M_int rank_eq_two F_int V_int frob_verschiebung verschiebung_frob
      hodgeLine finrank_hodgeLine twist_hodgeLine_eq_ker).hodgeLine = hodgeLine := rfl

theorem ofWittVector_V_int {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}
    {M_int : B → Type*} [∀ β, AddCommGroup (M_int β)] [∀ β, Module (WittVector p k) (M_int β)]
    [∀ β, Module.Free (WittVector p k) (M_int β)] [∀ β, Module.Finite (WittVector p k) (M_int β)]
    {rank_eq_two F_int V_int frob_verschiebung verschiebung_frob hodgeLine finrank_hodgeLine
      twist_hodgeLine_eq_ker} :
    (ofWittVector p k B σB M_int rank_eq_two F_int V_int frob_verschiebung verschiebung_frob
      hodgeLine finrank_hodgeLine twist_hodgeLine_eq_ker).vInt = V_int := rfl

/-- Combined `NumberField` + `WittVector p k` constructor for `B = (𝓞 F →+* k)` and
`σB = residueFrobPerm F p k`. -/
@[expose] noncomputable def ofNumberFieldWittVector (F : Type*) [Field F] (p : ℕ)
    [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] [Fintype (𝓞 F →+* k)]
    [DecidableEq (𝓞 F →+* k)] (M_int : (𝓞 F →+* k) → Type*) [∀ β, AddCommGroup (M_int β)]
    [∀ β, Module (WittVector p k) (M_int β)] [∀ β, Module.Free (WittVector p k) (M_int β)]
    [∀ β, Module.Finite (WittVector p k) (M_int β)]
    (rank_eq_two : ∀ β, Module.finrank (WittVector p k) (M_int β) = 2)
    (F_int : ∀ β,
      M_int ((residueFrobPerm F p k).symm β) →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom]
        M_int β)
    (V_int : ∀ β,
      M_int β →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom]
        M_int ((residueFrobPerm F p k).symm β))
    (frob_verschiebung : ∀ β (x : M_int β), F_int β (V_int β x) = (p : WittVector p k) • x)
    (verschiebung_frob : ∀ β (y : M_int ((residueFrobPerm F p k).symm β)),
      V_int β (F_int β y) = (p : WittVector p k) • y)
    (hodgeLine : ∀ β, Submodule k (ModPReduction (WittVector p k) (p : WittVector p k) k
      WittVector.quotientPEquiv (M_int β)))
    (finrank_hodgeLine : ∀ β, Module.finrank k (hodgeLine β) = 1)
    (twist_hodgeLine_eq_ker : ∀ β,
      FrobTwistMod.twistSubmodule p k (hodgeLine ((residueFrobPerm F p k).symm β)) =
        LinearMap.ker (FrobTwistMod.lift (ModPReduction.mapSemilinear
          (map_natCast (WittVector.frobeniusEquiv p k).toRingHom p) wittVector_red_frob
          (F_int β)))) :
    RMPartialFrobeniusDisplay p (WittVector p k) k (𝓞 F →+* k) (residueFrobPerm F p k) :=
  ofWittVector p k (𝓞 F →+* k) (residueFrobPerm F p k) M_int rank_eq_two F_int V_int
    frob_verschiebung verschiebung_frob hodgeLine finrank_hodgeLine twist_hodgeLine_eq_ker

theorem ofNumberFieldWittVector_def (F : Type*) [Field F] (p : ℕ)
    [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] [Fintype (𝓞 F →+* k)]
    [DecidableEq (𝓞 F →+* k)] (M_int : (𝓞 F →+* k) → Type*) [∀ β, AddCommGroup (M_int β)]
    [∀ β, Module (WittVector p k) (M_int β)] [∀ β, Module.Free (WittVector p k) (M_int β)]
    [∀ β, Module.Finite (WittVector p k) (M_int β)]
    (rank_eq_two : ∀ β, Module.finrank (WittVector p k) (M_int β) = 2)
    (F_int : ∀ β,
      M_int ((residueFrobPerm F p k).symm β) →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom]
        M_int β)
    (V_int : ∀ β,
      M_int β →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom]
        M_int ((residueFrobPerm F p k).symm β))
    (frob_verschiebung : ∀ β (x : M_int β), F_int β (V_int β x) = (p : WittVector p k) • x)
    (verschiebung_frob : ∀ β (y : M_int ((residueFrobPerm F p k).symm β)),
      V_int β (F_int β y) = (p : WittVector p k) • y)
    (hodgeLine : ∀ β, Submodule k (ModPReduction (WittVector p k) (p : WittVector p k) k
      WittVector.quotientPEquiv (M_int β)))
    (finrank_hodgeLine : ∀ β, Module.finrank k (hodgeLine β) = 1)
    (twist_hodgeLine_eq_ker : ∀ β,
      FrobTwistMod.twistSubmodule p k (hodgeLine ((residueFrobPerm F p k).symm β)) =
        LinearMap.ker (FrobTwistMod.lift (ModPReduction.mapSemilinear
          (map_natCast (WittVector.frobeniusEquiv p k).toRingHom p) wittVector_red_frob
          (F_int β)))) :
    ofNumberFieldWittVector F p k M_int rank_eq_two F_int V_int frob_verschiebung
        verschiebung_frob hodgeLine finrank_hodgeLine twist_hodgeLine_eq_ker =
      ofWittVector p k (𝓞 F →+* k) (residueFrobPerm F p k) M_int rank_eq_two F_int V_int
        frob_verschiebung verschiebung_frob hodgeLine finrank_hodgeLine twist_hodgeLine_eq_ker :=
  rfl

end Constructors

/-! ### 3. Total Operators, Exactness, and Partial Frobenius Splittings -/

section TotalAndExactness
variable {p : ℕ} [Fact p.Prime] {W : Type*} [CommRing W]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}
  (D : RMPartialFrobeniusDisplay p W k B σB)

/-- Total integral Dieudonné module `mTot = ∀ β, D.mInt β` over `W`. -/
abbrev mTot := ∀ β : B, D.mInt β

private def mIntCast {α β : B} (h : α = β) : D.mInt α →ₗ[W] D.mInt β where
  toFun := cast (congrArg D.mInt h); map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

private lemma mIntCast_eq {α β : B} (h : α = β) (x : D.mTot) : D.mIntCast h (x α) = x β := by
  subst h; rfl

private lemma V_int_congr {α β : B} (h : α = β) (h' : σB.symm α = σB.symm β) (x : ∀ γ, D.mInt γ) :
    D.mIntCast h' (D.vInt α (x α)) = D.vInt β (x β) := by subst h; rfl

/-- Total integral Frobenius `fTot : mTot →ₛₗ[σW] mTot`. -/
noncomputable def fTot : D.mTot →ₛₗ[D.σW.toRingHom] D.mTot where
  toFun x β := D.fInt β (x (σB.symm β))
  map_add' _ _ := funext fun β ↦ map_add (D.fInt β) _ _
  map_smul' w _ := funext fun β ↦ map_smulₛₗ (D.fInt β) w _

/-- Total integral Verschiebung `vTot : mTot →ₛₗ[σW⁻¹] mTot`. -/
noncomputable def vTot : D.mTot →ₛₗ[D.σW.symm.toRingHom] D.mTot where
  toFun x γ := D.mIntCast (by simp : σB.symm (σB γ) = γ) (D.vInt (σB γ) (x (σB γ)))
  map_add' _ _ := funext fun γ ↦ by simp only [Pi.add_apply, map_add]
  map_smul' _ _ := funext fun γ ↦ by
    dsimp only [Pi.smul_apply]; rw [map_smulₛₗ, LinearMap.map_smul]

@[simp, grind =] theorem F_tot_apply (x : D.mTot) (β : B) :
    D.fTot x β = D.fInt β (x (σB.symm β)) := by rw [fTot]; rfl

private lemma V_tot_apply (x : D.mTot) (γ : B) :
    D.vTot x γ = D.mIntCast (by simp : σB.symm (σB γ) = γ) (D.vInt (σB γ) (x (σB γ))) := by
  rw [vTot]; rfl

@[simp, grind =] theorem V_tot_apply_inv (x : D.mTot) (β : B) :
    D.vTot x (σB.symm β) = D.vInt β (x β) := by
  rw [V_tot_apply]; exact D.V_int_congr (σB.apply_symm_apply β) _ x

theorem F_tot_V_tot (x : D.mTot) : D.fTot (D.vTot x) = (p : W) • x := by
  ext β; rw [F_tot_apply, V_tot_apply_inv, D.frob_verschiebung]; rfl

theorem V_tot_F_tot (x : D.mTot) : D.vTot (D.fTot x) = (p : W) • x := by
  ext γ; rw [V_tot_apply, F_tot_apply, D.verschiebung_frob, map_smul, D.mIntCast_eq]; rfl

/-- `(D.fTot, D.vTot)` forms a Dieudonné `(F, V)`-pair on `D.mTot` at `(p : W)`. -/
theorem isFrobVerschiebungPair_tot :
    PaperLib.DieudonneModule.IsFrobVerschiebungPair (p : W) D.fTot D.vTot :=
  ⟨D.σW_p, D.F_tot_V_tot, D.V_tot_F_tot⟩

theorem p_torsionFree_tot (x : D.mTot) (hx : (p : W) • x = 0) : x = 0 :=
  funext fun β ↦ D.p_torsionFree β (x β) (congrFun hx β)

theorem injective_F_int (β : B) : Function.Injective (D.fInt β) := fun y₁ y₂ h ↦
  sub_eq_zero.mp <| D.p_torsionFree (σB.symm β) (y₁ - y₂) <| by
    rw [← D.verschiebung_frob, map_sub, h, sub_self, map_zero]

theorem injective_V_int (β : B) : Function.Injective (D.vInt β) := fun x₁ x₂ h ↦
  sub_eq_zero.mp <| D.p_torsionFree β (x₁ - x₂) <| by
    rw [← D.frob_verschiebung, map_sub, h, sub_self, map_zero]

theorem injective_F_tot : Function.Injective D.fTot := by
  have := D.isFrobVerschiebungPair_tot
  exact PaperLib.DieudonneModule.injective_frob (V := D.vTot) D.p_torsionFree_tot

theorem injective_V_tot : Function.Injective D.vTot := by
  have := D.isFrobVerschiebungPair_tot
  exact PaperLib.DieudonneModule.injective_verschiebung (F := D.fTot) D.p_torsionFree_tot

@[simp] theorem F_mod_V_mod_eq_zero (β : B) : D.fMod β ∘ₗ D.vMod β = 0 := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := ModPReduction.mkQuot_surjective q
  have hv : D.vMod β (ModPReduction.mkQuot W (p : W) k D.red (D.mInt β) x) =
      ⟨ModPReduction.mkQuot W (p : W) k D.red (D.mInt (σB.symm β)) (D.vInt β x)⟩ :=
    FrobTwistMod.ext (D.V_mod_mkQuot_toMod β x)
  rw [LinearMap.comp_apply, hv, D.F_mod_mkQuot, D.frob_verschiebung, LinearMap.zero_apply]
  exact (ModPReduction.mkQuot_eq_zero_iff ((p : W) • x)).mpr ⟨x, rfl⟩

@[simp] theorem V_mod_F_mod_eq_zero (β : B) : D.vMod β ∘ₗ D.fMod β = 0 := by
  refine LinearMap.ext fun ⟨q⟩ ↦ FrobTwistMod.ext ?_
  obtain ⟨x, rfl⟩ := ModPReduction.mkQuot_surjective q
  rw [LinearMap.comp_apply, LinearMap.zero_apply, FrobTwistMod.toMod_zero,
    D.F_mod_mkQuot, D.V_mod_mkQuot_toMod, D.verschiebung_frob,
    (ModPReduction.mkQuot_eq_zero_iff ((p : W) • x)).mpr ⟨x, rfl⟩]

private lemma σW_symm_p : D.σW.symm.toRingHom (p : W) = (p : W) :=
  D.σW.symm_apply_eq.mpr D.σW_p.symm

theorem ker_F_mod_eq_range_V_mod (β : B) :
    LinearMap.ker (D.fMod β) = LinearMap.range (D.vMod β) := by
  refine le_antisymm ?_ ?_
  · rintro ⟨q⟩ hq
    obtain ⟨x, rfl⟩ := ModPReduction.mkQuot_surjective q
    rw [LinearMap.mem_ker, D.F_mod_mkQuot, ModPReduction.mkQuot_eq_zero_iff,
      PaperLib.DieudonneModule.mem_pSubmodule_iff] at hq
    rcases hq with ⟨y, hy⟩
    have hv := congrArg (D.vInt β) hy.symm
    rw [D.verschiebung_frob, map_smulₛₗ, D.σW_symm_p] at hv
    have hx : x = D.vInt β y := sub_eq_zero.mp <| D.p_torsionFree (σB.symm β) _ <| by
      rw [smul_sub, hv, sub_self]
    exact ⟨ModPReduction.mkQuot W (p : W) k D.red (D.mInt β) y,
      FrobTwistMod.ext (by rw [D.V_mod_mkQuot_toMod, hx])⟩
  · rintro _ ⟨q, hq⟩
    rw [← hq, LinearMap.mem_ker, ← LinearMap.comp_apply, D.F_mod_V_mod_eq_zero]; rfl

theorem ker_V_mod_eq_range_F_mod (β : B) :
    LinearMap.ker (D.vMod β) = LinearMap.range (D.fMod β) := by
  refine le_antisymm ?_ ?_
  · intro q hq
    obtain ⟨x, rfl⟩ := ModPReduction.mkQuot_surjective q
    have hq0 : (D.vMod β (ModPReduction.mkQuot W (p : W) k D.red (D.mInt β) x)).toMod = 0 := by
      rw [LinearMap.mem_ker.mp hq, FrobTwistMod.toMod_zero]
    rw [D.V_mod_mkQuot_toMod, ModPReduction.mkQuot_eq_zero_iff,
      PaperLib.DieudonneModule.mem_pSubmodule_iff] at hq0
    rcases hq0 with ⟨y, hy⟩
    have hf := congrArg (D.fInt β) hy.symm
    rw [D.frob_verschiebung, map_smulₛₗ, D.σW_p] at hf
    have hx : x = D.fInt β y := sub_eq_zero.mp <| D.p_torsionFree β _ <| by
      rw [smul_sub, hf, sub_self]
    exact ⟨⟨ModPReduction.mkQuot W (p : W) k D.red (D.mInt (σB.symm β)) y⟩,
      by rw [D.F_mod_mkQuot, hx]⟩
  · rintro _ ⟨z, hz⟩
    rw [← hz, LinearMap.mem_ker, ← LinearMap.comp_apply, D.V_mod_F_mod_eq_zero]; rfl

theorem finrank_ker_F_mod_eq_one (β : B) :
    Module.finrank k (LinearMap.ker (D.fMod β)) = 1 := by
  rw [← D.twist_hodgeLine_eq_ker_F_mod, FrobTwistMod.finrank_twistSubmodule, D.finrank_hodgeLine]

theorem finrank_range_F_mod_eq_one (β : B) :
    Module.finrank k (LinearMap.range (D.fMod β)) = 1 := by
  have := D.finite_twist_M_mod (σB.symm β)
  have h := LinearMap.finrank_range_add_finrank_ker (D.fMod β)
  rw [FrobTwistMod.finrank_eq, D.finrank_M_mod_eq_two, D.finrank_ker_F_mod_eq_one] at h; omega

theorem finrank_ker_V_mod_eq_one (β : B) :
    Module.finrank k (LinearMap.ker (D.vMod β)) = 1 := by
  rw [D.ker_V_mod_eq_range_F_mod, D.finrank_range_F_mod_eq_one]

private def mModCast {α β : B} (h : α = β) : D.mMod α →ₗ[k] D.mMod β where
  toFun := cast (congrArg D.mMod h); map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

private lemma mModCast_eq {α β : B} (h : α = β) (x : ∀ γ, D.mMod γ) :
    D.mModCast h (x α) = x β := by subst h; rfl

private lemma V_quot_congr {α β : B} (h : α = β) (h' : σB.symm α = σB.symm β) (x : ∀ γ, D.mMod γ) :
    D.mModCast h' (D.vQuot α (x α)) = D.vQuot β (x β) := by subst h; rfl

/-- Total mod-`p` Frobenius on `∀ β, D.mMod β`. -/
noncomputable def fModTot :
    (∀ β, D.mMod β) →ₛₗ[(frobeniusEquiv k p).toRingHom] (∀ β, D.mMod β) where
  toFun x β := D.fQuot β (x (σB.symm β))
  map_add' _ _ := funext fun β ↦ map_add (D.fQuot β) _ _
  map_smul' c _ := funext fun β ↦ map_smulₛₗ (D.fQuot β) c _

/-- Total mod-`p` Verschiebung on `∀ β, D.mMod β`. -/
noncomputable def vModTot :
    (∀ β, D.mMod β) →ₛₗ[(frobeniusEquiv k p).symm.toRingHom] (∀ β, D.mMod β) where
  toFun x γ := D.mModCast (σB.symm_apply_apply γ) (D.vQuot (σB γ) (x (σB γ)))
  map_add' _ _ := funext fun γ ↦ by simp only [Pi.add_apply, map_add]
  map_smul' _ _ := funext fun γ ↦ by
    dsimp only [Pi.smul_apply]; rw [map_smulₛₗ, LinearMap.map_smul]

@[simp, grind =] theorem F_mod_tot_apply (x : ∀ β, D.mMod β) (β : B) :
    D.fModTot x β = D.fQuot β (x (σB.symm β)) := by rw [fModTot]; rfl

private lemma V_mod_tot_apply (x : ∀ β, D.mMod β) (γ : B) :
    D.vModTot x γ = D.mModCast (σB.symm_apply_apply γ) (D.vQuot (σB γ) (x (σB γ))) := by
  rw [vModTot]; rfl

@[simp, grind =] theorem V_mod_tot_apply_inv (x : ∀ β, D.mMod β) (β : B) :
    D.vModTot x (σB.symm β) = D.vQuot β (x β) := by
  rw [V_mod_tot_apply]; exact D.V_quot_congr (σB.apply_symm_apply β) _ x

/-- The `β`-directional Frobenius projection `x ↦ Pi.single β (D.fQuot β (x (σB.symm β)))`. -/
noncomputable def partialFrobComp (β : B) :
    (∀ γ, D.mMod γ) →ₛₗ[(frobeniusEquiv k p).toRingHom] (∀ γ, D.mMod γ) where
  toFun x := Pi.single β (D.fQuot β (x (σB.symm β)))
  map_add' _ _ := by rw [Pi.add_apply, map_add, Pi.single_add]
  map_smul' _ _ := by rw [Pi.smul_apply, map_smulₛₗ, Pi.single_smul]

@[simp, grind =] theorem partialFrobComp_apply (β : B) (x : ∀ γ, D.mMod γ) :
    D.partialFrobComp β x = Pi.single β (D.fQuot β (x (σB.symm β))) := by
  rw [partialFrobComp]; rfl

theorem sum_partialFrobComp_eq_F_mod_tot : ∑ β : B, D.partialFrobComp β = D.fModTot := by
  refine LinearMap.ext fun x ↦ funext fun γ ↦ ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, F_mod_tot_apply]
  simp only [partialFrobComp_apply]
  rw [Finset.sum_eq_single γ (fun _ _ hb ↦ Pi.single_eq_of_ne (Ne.symm hb) _)
    (fun h ↦ (h (Finset.mem_univ γ)).elim), Pi.single_eq_same]

private noncomputable def fQuotSelf (hσ : σB = 1) (β : B) :
    D.mMod β →ₛₗ[(frobeniusEquiv k p).toRingHom] D.mMod β where
  toFun v := D.fQuot β (D.mModCast (by subst hσ; rfl : β = σB.symm β) v)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' _ _ := by rw [LinearMap.map_smul_of_tower, map_smulₛₗ]

private lemma fQuotSelf_apply (hσ : σB = 1) (β : B) (v : D.mMod β) :
    D.fQuotSelf hσ β v = D.fQuot β (D.mModCast (by subst hσ; rfl : β = σB.symm β) v) := by
  rw [fQuotSelf]; rfl

/-- When `σB = 1`, the `β`-directional partial Frobenius operator on `∀ γ, D.mMod γ`. -/
noncomputable def partialFrobSplit (hσ : σB = 1) (β : B) :
    (∀ γ, D.mMod γ) →+ (∀ γ, D.mMod γ) where
  toFun x := Function.update x β (D.fQuotSelf hσ β (x β))
  map_zero' := funext fun γ ↦ by
    dsimp only [Pi.zero_apply]; by_cases h : γ = β
    · subst h; rw [Function.update_self, map_zero]
    · rw [Function.update_of_ne h]; rfl
  map_add' x y := funext fun γ ↦ by
    dsimp only [Pi.add_apply]; by_cases h : γ = β
    · subst h; rw [Function.update_self, Function.update_self, Function.update_self, map_add]
    · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne h]; rfl

private lemma partialFrobSplit_apply (hσ : σB = 1) (β : B) (x : ∀ γ, D.mMod γ) :
    D.partialFrobSplit hσ β x = Function.update x β (D.fQuotSelf hσ β (x β)) := by
  rw [partialFrobSplit]; rfl

@[simp, grind =] theorem partialFrobSplit_apply_ne (hσ : σB = 1) {β γ : B} (h : γ ≠ β)
    (x : ∀ δ, D.mMod δ) : D.partialFrobSplit hσ β x γ = x γ := by
  rw [partialFrobSplit_apply, Function.update_of_ne h]

theorem partialFrobSplit_comm (hσ : σB = 1) (β₁ β₂ : B) :
    (D.partialFrobSplit hσ β₁).comp (D.partialFrobSplit hσ β₂) =
      (D.partialFrobSplit hσ β₂).comp (D.partialFrobSplit hσ β₁) := by
  refine AddMonoidHom.ext fun x ↦ funext fun γ ↦ ?_
  simp only [AddMonoidHom.comp_apply, partialFrobSplit_apply]
  by_cases h1 : γ = β₁ <;> by_cases h2 : γ = β₂
  · subst h1; subst h2; rfl
  · subst h1; rw [Function.update_self, Function.update_of_ne h2, Function.update_of_ne h2,
      Function.update_self]
  · subst h2; rw [Function.update_of_ne h1, Function.update_self, Function.update_self,
      Function.update_of_ne h1]
  · rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h2,
      Function.update_of_ne h1]

/-- Iterated composition of `partialFrobSplit` along a list `l : List B`. -/
noncomputable def foldPartialFrobSplit (hσ : σB = 1) (l : List B) :
    (∀ γ, D.mMod γ) →+ (∀ γ, D.mMod γ) :=
  l.foldr (fun β f ↦ (D.partialFrobSplit hσ β).comp f) (AddMonoidHom.id _)

@[simp, grind =] theorem foldPartialFrobSplit_nil (hσ : σB = 1) :
    D.foldPartialFrobSplit hσ [] = AddMonoidHom.id _ := by
  rw [foldPartialFrobSplit]; rfl

@[simp, grind =] theorem foldPartialFrobSplit_cons (hσ : σB = 1) (β : B) (l : List B) :
    D.foldPartialFrobSplit hσ (β :: l) =
      (D.partialFrobSplit hσ β).comp (D.foldPartialFrobSplit hσ l) := by
  rw [foldPartialFrobSplit]; rfl

private lemma foldPartialFrobSplit_apply (hσ : σB = 1) (l : List B) (hl : l.Nodup)
    (x : ∀ γ, D.mMod γ) (γ : B) :
    D.foldPartialFrobSplit hσ l x γ = if γ ∈ l then D.fQuotSelf hσ γ (x γ) else x γ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [foldPartialFrobSplit_cons, AddMonoidHom.comp_apply, partialFrobSplit_apply]
    by_cases hga : γ = a
    · subst hga; simp [Function.update_self, ih hl.2, hl.1]
    · rw [Function.update_of_ne hga, ih hl.2]
      split_ifs with h1 h2 <;> simp_all [List.mem_cons]

theorem foldPartialFrobSplit_eq_F_mod_tot (hσ : σB = 1) (l : List B) (hl : l.Nodup)
    (hmem : ∀ β, β ∈ l) : D.foldPartialFrobSplit hσ l = D.fModTot.toAddMonoidHom := by
  refine AddMonoidHom.ext fun x ↦ funext fun γ ↦ ?_
  rw [D.foldPartialFrobSplit_apply hσ l hl x γ,
    ite_eq_left_iff.mpr (fun h ↦ absurd (hmem γ) h), fQuotSelf_apply]
  change D.fQuot γ (D.mModCast _ (x γ)) = D.fModTot x γ
  rw [D.mModCast_eq, F_mod_tot_apply]

end TotalAndExactness
end RMPartialFrobeniusDisplay
end Displays

/-! ### 4. Bundled Partial Frobenius--Verschiebung and Scheme Factorization Theorems -/

section PartialFrobeniusTheorems
variable {p : ℕ} [Fact p.Prime] {W : Type*} [CommRing W]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {B : Type*} [Fintype B] [DecidableEq B] {σB : Equiv.Perm B}

/-- **Partial Frobenius--Verschiebung exactness and factorization**: bundles the total
Dieudonné pair `(fTot, vTot)`, integral `F ∘ V = p = V ∘ F` and injectivity, mod-`p` complex
vanishing and exactness (`ker F = im V = ω^{(p)}` and `ker V = im F` of rank `1`), and the
directional partial Frobenius decompositions of `fModTot`. -/
theorem partialFrobenius_verschiebung_compEqP (D : RMPartialFrobeniusDisplay p W k B σB) :
    PaperLib.DieudonneModule.IsFrobVerschiebungPair (p : W) D.fTot D.vTot ∧
      (∀ β (x : D.mInt β), D.fInt β (D.vInt β x) = (p : W) • x) ∧
      (∀ β (y : D.mInt (σB⁻¹ β)), D.vInt β (D.fInt β y) = (p : W) • y) ∧
      (∀ β, Function.Injective (D.fInt β) ∧ Function.Injective (D.vInt β)) ∧
      (∀ β, D.fMod β ∘ₗ D.vMod β = 0 ∧ D.vMod β ∘ₗ D.fMod β = 0) ∧
      (∀ β, LinearMap.ker (D.fMod β) = LinearMap.range (D.vMod β) ∧
        LinearMap.ker (D.fMod β) = FrobTwistMod.twistSubmodule p k (D.hodgeLine (σB⁻¹ β)) ∧
        Module.finrank k (LinearMap.ker (D.fMod β)) = 1) ∧
      (∀ β, LinearMap.ker (D.vMod β) = LinearMap.range (D.fMod β) ∧
        Module.finrank k (LinearMap.ker (D.vMod β)) = 1) ∧
      (∑ β : B, D.partialFrobComp β = D.fModTot ∧
        ∀ (hσ : σB = 1),
          (∀ β₁ β₂,
            (D.partialFrobSplit hσ β₁).comp (D.partialFrobSplit hσ β₂) =
              (D.partialFrobSplit hσ β₂).comp (D.partialFrobSplit hσ β₁)) ∧
          ∀ (l : List B), l.Nodup → (∀ β, β ∈ l) →
            D.foldPartialFrobSplit hσ l = D.fModTot.toAddMonoidHom) :=
  ⟨D.isFrobVerschiebungPair_tot, D.frob_verschiebung, D.verschiebung_frob,
    fun β ↦ ⟨D.injective_F_int β, D.injective_V_int β⟩,
    fun β ↦ ⟨D.F_mod_V_mod_eq_zero β, D.V_mod_F_mod_eq_zero β⟩,
    fun β ↦ ⟨D.ker_F_mod_eq_range_V_mod β, (D.twist_hodgeLine_eq_ker_F_mod β).symm,
      D.finrank_ker_F_mod_eq_one β⟩,
    fun β ↦ ⟨D.ker_V_mod_eq_range_F_mod β, D.finrank_ker_V_mod_eq_one β⟩,
    ⟨D.sum_partialFrobComp_eq_F_mod_tot, fun hσ ↦
      ⟨D.partialFrobSplit_comm hσ, D.foldPartialFrobSplit_eq_F_mod_tot hσ⟩⟩⟩

end PartialFrobeniusTheorems

section SchemeBridge
open CategoryTheory Limits TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme

/-- **Scheme-level & display-level genus-`2` split partial Frobenius factorization** over a
finite field `k` (`Nat.card k = p ^ a`). -/
theorem partialFrobenius_scheme_factorization {p : ℕ} [Fact p.Prime] {W : Type*} [CommRing W]
    {k : Type*} [Field k] [Finite k] [CharP k p] [PerfectRing k p] {X₁ X₂ : Scheme}
    (a : ℕ) (ha : Nat.card k = p ^ a) (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    {σB : Equiv.Perm (Fin 2)} (hσ : σB = 1) (D : RMPartialFrobeniusDisplay p W k (Fin 2) σB) :
    IsPartialFrobeniusFactorization
        (natCast_eq_zero_of_hom (pullback.fst f₁ f₂ ≫ f₁) (natCast_spec_eq_zero (.of k))) a
        (pullbackIterateFrobeniusLeft f₁ f₂ p (iterateFrobenius_spec_eq_id k a ha))
        (pullbackIterateFrobeniusRight f₁ f₂ p (iterateFrobenius_spec_eq_id k a ha)) ∧
      ((D.partialFrobSplit hσ 0).comp (D.partialFrobSplit hσ 1) =
          D.fModTot.toAddMonoidHom ∧
       (D.partialFrobSplit hσ 1).comp (D.partialFrobSplit hσ 0) =
          D.fModTot.toAddMonoidHom) := by
  refine ⟨IsPartialFrobeniusFactorization.prod_over_spec_finiteField k a ha f₁ f₂, ?_⟩
  have h01 := D.foldPartialFrobSplit_eq_F_mod_tot hσ [0, 1] (by decide)
    (fun i ↦ by fin_cases i <;> decide)
  have h10 := D.foldPartialFrobSplit_eq_F_mod_tot hσ [1, 0] (by decide)
    (fun i ↦ by fin_cases i <;> decide)
  simpa using And.intro h01 h10

end SchemeBridge

end AlgebraicGeometry.RMRosatiSerreTate
