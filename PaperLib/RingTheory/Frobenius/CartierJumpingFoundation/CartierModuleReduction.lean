/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.CartierOperator
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cartier Actions, Generic Cartier Frames, and Reduction to Integral Domains

This module lays the algebraic foundation for the Cartier-module descending chain condition up to
nilpotence (Blickle--Böckle 2011, Theorem 4.13) over arbitrary Noetherian $F$-finite commutative
rings of prime characteristic $p$:

* `PaperLib.Ring.CartierAction`: a finite family of $p^{-k}$-linear additive endomorphisms on an
  $R$-module $M$, with submodule image operator `Phi`, iterates `PhiIter`, stability predicate
  `IsStable`, and DCC-up-to-nilpotence predicate `HasDCCUpToNilpotence`.
* `PaperLib.Ring.CartierAction.hasDCCUpToNilpotence_of_submodule`: extension property of
  DCC-up-to-nilpotence along a stable submodule and its quotient.
* `PaperLib.Ring.CartierAction.exists_generic_cartierFrame`: existence of a generic Cartier frame
  over any Noetherian $F$-finite integral domain.
* `PaperLib.Ring.CartierAction.exists_testElem_of_generic_cartierFrame`: uniform test-element
  descent for nonzero ideals stable under a generic Cartier frame.
* `PaperLib.Ring.CartierAction.exists_eq_mulRight_of_ne_zero`: one-dimensionality of Cartier
  operators over an $F$-finite field.
* `PaperLib.Ring.CartierAction.hasDCCUpToNilpotence_of_domain_case`: Noetherian radical and prime
  reduction of DCC-up-to-nilpotence from general Noetherian $F$-finite rings to integral domains.

## References

* M. Blickle and G. Böckle, *Cartier modules: finiteness results*,
  J. Reine Angew. Math. **661** (2011), 85–123, Theorem 4.13, doi:10.1515/CRELLE.2011.087.
* M. Blickle, *Test ideals via algebras of $p^{-e}$-linear maps*,
  J. Algebraic Geom. **22** (2013), no. 1, 49–83, Proposition 2.13,
  doi:10.1090/S1056-3911-2012-00576-1.
* O. Gabber, *Notes on some $t$-structures*, in: *Geometric Aspects of Dwork Theory*, Vol. II,
  de Gruyter, Berlin (2004), 711–734, Lemma 13.1, ISBN 978-3-11-017478-6.

## Tags

Frobenius, Cartier module, descending chain condition, nilpotence, F-finite ring
-/

public section

namespace PaperLib

universe u

namespace Ring

/-! ### 1. Finitely generated Cartier actions and the extension property -/

/-- A finite family of `p⁻ᵏ`-linear additive endomorphisms on an `R`-module `M`. -/
structure CartierAction (R : Type*) [CommRing R] (p k : ℕ) (M : Type*)
    [AddCommGroup M] [Module R M] where
  /-- Number of generating `p⁻ᵏ`-linear operators. -/
  numOps : ℕ
  /-- The generating additive endomorphisms. -/
  op : Fin numOps → (M →+ M)
  /-- `p⁻ᵏ`-linearity: `op i (r ^ (p ^ k) • m) = r • op i m`. -/
  map_pow_smul' : ∀ (i : Fin numOps) (r : R) (m : M), op i (r ^ (p ^ k) • m) = r • op i m

namespace CartierAction

section Basic

variable {R : Type*} [CommRing R] {p k : ℕ} {M : Type*} [AddCommGroup M] [Module R M]

/-- `p⁻ᵏ`-linearity of the `i`-th operator of `C`. -/
theorem map_pow_smul (C : CartierAction R p k M) (i : Fin C.numOps) (r : R) (m : M) :
    C.op i (r ^ (p ^ k) • m) = r • C.op i m :=
  C.map_pow_smul' i r m

/-- The `R`-submodule image of a submodule `N` under the `i`-th operator of `C`. -/
def opImage (C : CartierAction R p k M) (i : Fin C.numOps) (N : Submodule R M) : Submodule R M where
  carrier := (C.op i) '' (N : Set M)
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, N.add_mem hx hy, map_add (C.op i) x y⟩
  zero_mem' := ⟨0, N.zero_mem, map_zero (C.op i)⟩
  smul_mem' r := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨r ^ (p ^ k) • x, N.smul_mem (r ^ (p ^ k)) hx, C.map_pow_smul i r x⟩

/-- Membership characterization for `C.opImage i N`. -/
theorem mem_opImage_iff (C : CartierAction R p k M) (i : Fin C.numOps) (N : Submodule R M)
    (y : M) : y ∈ C.opImage i N ↔ ∃ x ∈ N, C.op i x = y :=
  Iff.rfl

/-- The total Cartier image `Φ(N) = ∑ i, C.op i (N)` as an `R`-submodule of `M`. -/
def Phi (C : CartierAction R p k M) (N : Submodule R M) : Submodule R M :=
  ⨆ i : Fin C.numOps, C.opImage i N

/-- Definitional formula `C.Phi N = ⨆ i, C.opImage i N`. -/
theorem phi_def (C : CartierAction R p k M) (N : Submodule R M) :
    C.Phi N = ⨆ i : Fin C.numOps, C.opImage i N := by rfl

/-- `C.Phi` is monotone on submodules. -/
theorem phi_mono (C : CartierAction R p k M) {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    C.Phi N₁ ≤ C.Phi N₂ :=
  iSup_mono fun _ _ ⟨x, hx, hEq⟩ ↦ ⟨x, h hx, hEq⟩

/-- Membership of `C.op i x` in `C.Phi N` when `x ∈ N`. -/
theorem op_mem_phi (C : CartierAction R p k M) (i : Fin C.numOps) {N : Submodule R M} {x : M}
    (hx : x ∈ N) : C.op i x ∈ C.Phi N :=
  le_iSup (fun j ↦ C.opImage j N) i ⟨x, hx, rfl⟩

/-- `C.Phi` preserves `⊥`. -/
theorem phi_bot (C : CartierAction R p k M) : C.Phi ⊥ = ⊥ := by
  rw [Phi, iSup_eq_bot]
  intro i
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [(Submodule.mem_bot R).mp hx, map_zero]
  exact Submodule.zero_mem _

/-- `C.Phi` preserves binary suprema. -/
theorem phi_sup (C : CartierAction R p k M) (N₁ N₂ : Submodule R M) :
    C.Phi (N₁ ⊔ N₂) = C.Phi N₁ ⊔ C.Phi N₂ := by
  refine le_antisymm ?_ (sup_le (C.phi_mono le_sup_left) (C.phi_mono le_sup_right))
  rw [Phi]
  refine iSup_le fun i ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (C.op_mem_phi i hx₁) (C.op_mem_phi i hx₂)

/-- `C.Phi` preserves arbitrary suprema. -/
theorem phi_iSup {ι : Sort*} (C : CartierAction R p k M) (N : ι → Submodule R M) :
    C.Phi (⨆ a, N a) = ⨆ a, C.Phi (N a) := by
  refine le_antisymm ?_ (iSup_le fun a ↦ C.phi_mono (le_iSup N a))
  rw [Phi]
  refine iSup_le fun i _ ⟨x, hx, hEq⟩ ↦ ?_
  rw [← hEq]
  let T : AddSubmonoid M :=
    { carrier := {z : M | C.op i z ∈ ⨆ a, C.Phi (N a)}
      zero_mem' := by
        dsimp [Set.mem_ofPred_eq]
        rw [map_zero]
        exact Submodule.zero_mem _
      add_mem' := fun {y z} hy hz ↦ by
        dsimp [Set.mem_ofPred_eq] at hy hz ⊢
        rw [map_add]
        exact Submodule.add_mem _ hy hz }
  have hle : (⨆ a, N a).toAddSubmonoid ≤ T := by
    rw [iSup, Submodule.toAddSubmonoid_sSup]
    refine sSup_le ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ z hz
    exact Submodule.mem_iSup_of_mem a (C.op_mem_phi i hz)
  exact hle hx

/-- `e`-fold iterate of `C.Phi`. -/
def PhiIter (C : CartierAction R p k M) : ℕ → Submodule R M → Submodule R M
  | 0, N => N
  | e + 1, N => C.Phi (C.PhiIter e N)

/-- `C.PhiIter 0 N = N`. -/
@[simp]
theorem phiIter_zero (C : CartierAction R p k M) (N : Submodule R M) : C.PhiIter 0 N = N := by rfl

/-- `C.PhiIter (e + 1) N = C.Phi (C.PhiIter e N)`. -/
@[simp]
theorem phiIter_succ (C : CartierAction R p k M) (e : ℕ) (N : Submodule R M) :
    C.PhiIter (e + 1) N = C.Phi (C.PhiIter e N) := by rfl

/-- `C.PhiIter e` is monotone in `N`. -/
theorem phiIter_mono (C : CartierAction R p k M) (e : ℕ) {N₁ N₂ : Submodule R M} (h : N₁ ≤ N₂) :
    C.PhiIter e N₁ ≤ C.PhiIter e N₂ := by
  induction e with
  | zero => exact h
  | succ e ih => exact C.phi_mono ih

/-- Composition law `C.PhiIter (e₁ + e₂) N = C.PhiIter e₁ (C.PhiIter e₂ N)`. -/
theorem phiIter_add (C : CartierAction R p k M) (e₁ e₂ : ℕ) (N : Submodule R M) :
    C.PhiIter (e₁ + e₂) N = C.PhiIter e₁ (C.PhiIter e₂ N) := by
  induction e₁ with
  | zero => simp
  | succ e₁ ih => rw [Nat.succ_add, phiIter_succ, phiIter_succ, ih]

/-- `C.PhiIter e` distributes over binary suprema. -/
theorem phiIter_sup (C : CartierAction R p k M) (e : ℕ) (N₁ N₂ : Submodule R M) :
    C.PhiIter e (N₁ ⊔ N₂) = C.PhiIter e N₁ ⊔ C.PhiIter e N₂ := by
  induction e with
  | zero => rfl
  | succ e ih => rw [phiIter_succ, ih, C.phi_sup, phiIter_succ, phiIter_succ]

/-- `C.PhiIter e` preserves `⊥`. -/
theorem phiIter_bot (C : CartierAction R p k M) (e : ℕ) : C.PhiIter e ⊥ = ⊥ := by
  induction e with
  | zero => rfl
  | succ e ih => rw [phiIter_succ, ih, C.phi_bot]

/-- A submodule `N` is `C`-stable if `C.Phi N ≤ N`. -/
def IsStable (C : CartierAction R p k M) (N : Submodule R M) : Prop :=
  C.Phi N ≤ N

/-- Definitional equivalence `C.IsStable N ↔ C.Phi N ≤ N`. -/
theorem isStable_def (C : CartierAction R p k M) (N : Submodule R M) :
    C.IsStable N ↔ C.Phi N ≤ N := by rfl

/-- Equivalent elementwise characterization of `C.IsStable N`. -/
theorem isStable_iff (C : CartierAction R p k M) (N : Submodule R M) :
    C.IsStable N ↔ ∀ (i : Fin C.numOps) (x : M), x ∈ N → C.op i x ∈ N := by
  constructor
  · intro h i x hx
    exact h (C.op_mem_phi i hx)
  · intro h
    rw [IsStable, Phi]
    refine iSup_le fun i _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h i x hx

/-- For a `C`-stable submodule `N`, `C.PhiIter e N ≤ N` for all `e`. -/
theorem phiIter_le_of_isStable (C : CartierAction R p k M) {N : Submodule R M}
    (hN : C.IsStable N) (e : ℕ) : C.PhiIter e N ≤ N := by
  induction e with
  | zero => exact le_rfl
  | succ e ih => exact (C.phi_mono ih).trans hN

/-- For a `C`-stable submodule `N`, `e ↦ C.PhiIter e N` is antitone. -/
theorem phiIter_anti_of_isStable (C : CartierAction R p k M) {N : Submodule R M}
    (hN : C.IsStable N) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) : C.PhiIter e₂ N ≤ C.PhiIter e₁ N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [C.phiIter_add]
  exact C.phiIter_mono e₁ (C.phiIter_le_of_isStable hN d)

/-- The `C`-orbit `⨆ e, C.PhiIter e N` of any submodule `N` is `C`-stable. -/
theorem isStable_iSup_phiIter (C : CartierAction R p k M) (N : Submodule R M) :
    C.IsStable (⨆ e : ℕ, C.PhiIter e N) := by
  rw [IsStable, C.phi_iSup]
  refine iSup_le fun e ↦ le_iSup (fun n ↦ C.PhiIter n N) (e + 1)

/-- If `N ≤ J` and `J` is `C`-stable, then `⨆ e, C.PhiIter e N ≤ J`. -/
theorem iSup_phiIter_le_of_isStable (C : CartierAction R p k M) {N J : Submodule R M}
    (hNJ : N ≤ J) (hJ : C.IsStable J) : (⨆ e : ℕ, C.PhiIter e N) ≤ J :=
  iSup_le fun e ↦ (C.phiIter_mono e hNJ).trans (C.phiIter_le_of_isStable hJ e)

/-- The annihilator submodule `{x ∈ M | I • {x} = 0}` of an ideal `I` is `C`-stable whenever
`p ≠ 0`. -/
theorem isStable_annihilator_ideal (C : CartierAction R p k M) (hp : p ≠ 0) (I : Ideal R) :
    C.IsStable
      { carrier := {x : M | ∀ a ∈ I, a • x = 0}
        add_mem' := fun hx hy a ha ↦ by rw [smul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun a _ ↦ smul_zero a
        smul_mem' := fun r x hx a ha ↦ by rw [smul_comm, hx a ha, smul_zero] } := by
  rw [C.isStable_iff]
  intro i x hx a ha
  rw [← C.map_pow_smul i a x]
  have hpow : a ^ (p ^ k) ∈ I := I.pow_mem_of_mem ha (p ^ k) (pow_pos (Nat.pos_of_ne_zero hp) k)
  rw [hx _ hpow, map_zero]

/-- **DCC up to nilpotence** for a Cartier action `C` on `M`: every descending chain
`J 0 ≥ J 1 ≥ ...` of `C`-stable submodules stabilizes up to a finite iterate of `C.Phi`. -/
def HasDCCUpToNilpotence (C : CartierAction R p k M) : Prop :=
  ∀ J : ℕ → Submodule R M, Antitone J → (∀ n, C.IsStable (J n)) →
    ∃ N e : ℕ, ∀ n, N ≤ n → C.PhiIter e (J N) ≤ J n

/-- Definitional equivalence for `C.HasDCCUpToNilpotence`. -/
theorem hasDCCUpToNilpotence_def (C : CartierAction R p k M) :
    C.HasDCCUpToNilpotence ↔
      ∀ J : ℕ → Submodule R M, Antitone J → (∀ n, C.IsStable (J n)) →
        ∃ N e : ℕ, ∀ n, N ≤ n → C.PhiIter e (J N) ≤ J n := by rfl

/-- Restriction of a Cartier action `C` to a `C`-stable submodule `M'`. -/
def restrict (C : CartierAction R p k M) (M' : Submodule R M) (hM' : C.IsStable M') :
    CartierAction R p k M' where
  numOps := C.numOps
  op i :=
    { toFun := fun x ↦ ⟨C.op i x.1, (C.isStable_iff M').mp hM' i x.1 x.2⟩
      map_zero' := Subtype.ext (map_zero (C.op i))
      map_add' := fun x y ↦ Subtype.ext (map_add (C.op i) x.1 y.1) }
  map_pow_smul' i r x := Subtype.ext (C.map_pow_smul i r x.1)

/-- Induced Cartier action on the quotient `M ⧸ M'` by a `C`-stable submodule `M'`. -/
def quotient (C : CartierAction R p k M) (M' : Submodule R M) (hM' : C.IsStable M') :
    CartierAction R p k (M ⧸ M') where
  numOps := C.numOps
  op i :=
    QuotientAddGroup.lift M'.toAddSubgroup
      (M'.mkQ.toAddMonoidHom.comp (C.op i)) fun x hx ↦ by
        change Submodule.Quotient.mk (C.op i x) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact (C.isStable_iff M').mp hM' i x hx
  map_pow_smul' i r q := by
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk (C.op i (r ^ (p ^ k) • x)) =
        r • Submodule.Quotient.mk (C.op i x)
      rw [C.map_pow_smul i r x, Submodule.Quotient.mk_smul]

/-- `Phi` commutes with pushing forward along `M'.subtype`. -/
theorem map_subtype_phi_restrict (C : CartierAction R p k M) (M' : Submodule R M)
    (hM' : C.IsStable M') (N : Submodule R M') :
    ((C.restrict M' hM').Phi N).map M'.subtype = C.Phi (N.map M'.subtype) := by
  refine le_antisymm ?_ ?_
  · rw [Phi, Submodule.map_iSup]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact C.op_mem_phi i ⟨x, hx, rfl⟩
  · rw [Phi]
    refine iSup_le fun i _ ⟨_, ⟨x, hx, rfl⟩, hEq⟩ ↦ ?_
    rw [← hEq]
    refine ⟨(C.restrict M' hM').op i x, ?_, rfl⟩
    exact (C.restrict M' hM').op_mem_phi i hx

/-- `PhiIter` commutes with pushing forward along `M'.subtype`. -/
theorem map_subtype_phiIter_restrict (C : CartierAction R p k M) (M' : Submodule R M)
    (hM' : C.IsStable M') (e : ℕ) (N : Submodule R M') :
    ((C.restrict M' hM').PhiIter e N).map M'.subtype = C.PhiIter e (N.map M'.subtype) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [phiIter_succ, phiIter_succ, C.map_subtype_phi_restrict M' hM', ih]

/-- `Phi` commutes with pushing forward along `M'.mkQ`. -/
theorem map_mkQ_phi (C : CartierAction R p k M) (M' : Submodule R M) (hM' : C.IsStable M')
    (N : Submodule R M) :
    (C.Phi N).map M'.mkQ = (C.quotient M' hM').Phi (N.map M'.mkQ) := by
  refine le_antisymm ?_ ?_
  · rw [Phi, Submodule.map_iSup]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (C.quotient M' hM').op_mem_phi i (Submodule.mem_map_of_mem hx)
  · rw [Phi]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact Submodule.mem_map_of_mem (C.op_mem_phi i hx)

/-- `PhiIter` commutes with pushing forward along `M'.mkQ`. -/
theorem map_mkQ_phiIter (C : CartierAction R p k M) (M' : Submodule R M) (hM' : C.IsStable M')
    (e : ℕ) (N : Submodule R M) :
    (C.PhiIter e N).map M'.mkQ = (C.quotient M' hM').PhiIter e (N.map M'.mkQ) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [phiIter_succ, phiIter_succ, C.map_mkQ_phi M' hM', ih]

/-- **Extension property for DCC up to nilpotence**: if `M'` is a `C`-stable submodule of `M`
and both `C.restrict M' hM'` and `C.quotient M' hM'` satisfy DCC up to nilpotence, then `C`
satisfies DCC up to nilpotence. -/
theorem hasDCCUpToNilpotence_of_submodule (C : CartierAction R p k M) (M' : Submodule R M)
    (hM' : C.IsStable M') (hsub : (C.restrict M' hM').HasDCCUpToNilpotence)
    (hquot : (C.quotient M' hM').HasDCCUpToNilpotence) : C.HasDCCUpToNilpotence := by
  intro J hJ_anti hJ_stab
  let J₁ : ℕ → Submodule R M' := fun n ↦ (J n).comap M'.subtype
  have hJ₁_anti : Antitone J₁ := fun _ _ h ↦ Submodule.comap_mono (hJ_anti h)
  have hJ₁_stab : ∀ n, (C.restrict M' hM').IsStable (J₁ n) := fun n ↦ by
    rw [isStable_iff]
    intro i x hx
    exact (C.isStable_iff (J n)).mp (hJ_stab n) i x.1 hx
  obtain ⟨N₁, e₁, h₁⟩ := hsub J₁ hJ₁_anti hJ₁_stab
  let J₂ : ℕ → Submodule R (M ⧸ M') := fun n ↦ (J n).map M'.mkQ
  have hJ₂_anti : Antitone J₂ := fun _ _ h ↦ Submodule.map_mono (hJ_anti h)
  have hJ₂_stab : ∀ n, (C.quotient M' hM').IsStable (J₂ n) := fun n ↦ by
    rw [IsStable, ← C.map_mkQ_phi M' hM']
    exact Submodule.map_mono (hJ_stab n)
  obtain ⟨N₂, e₂, h₂⟩ := hquot J₂ hJ₂_anti hJ₂_stab
  refine ⟨max N₁ N₂, e₁ + e₂, fun n hn ↦ ?_⟩
  have hN₁ : N₁ ≤ max N₁ N₂ := le_max_left N₁ N₂
  have hN₂ : N₂ ≤ max N₁ N₂ := le_max_right N₁ N₂
  have hn₁ : N₁ ≤ n := hN₁.trans hn
  have hn₂ : N₂ ≤ n := hN₂.trans hn
  have hstep1 : C.PhiIter e₂ (J (max N₁ N₂)) ≤ J n ⊔ (J N₁ ⊓ M') := by
    intro x hx
    have hxJN : x ∈ J (max N₁ N₂) := C.phiIter_le_of_isStable (hJ_stab (max N₁ N₂)) e₂ hx
    have hx_mkQ : M'.mkQ x ∈ (J n).map M'.mkQ := by
      have hmem : M'.mkQ x ∈ (C.PhiIter e₂ (J N₂)).map M'.mkQ :=
        ⟨x, C.phiIter_mono e₂ (hJ_anti hN₂) hx, rfl⟩
      rw [C.map_mkQ_phiIter M' hM'] at hmem
      exact h₂ n hn₂ hmem
    obtain ⟨y, hy, hxy⟩ := hx_mkQ
    have hdiff : x - y ∈ M' := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change M'.mkQ (x - y) = 0
      rw [map_sub, sub_eq_zero, hxy]
    have hdiff_J : x - y ∈ J N₁ :=
      (J N₁).sub_mem (hJ_anti hN₁ hxJN) (hJ_anti hn₁ hy)
    have hEq : x = y + (x - y) := by abel
    rw [hEq]
    exact Submodule.add_mem_sup hy ⟨hdiff_J, hdiff⟩
  have hstep2 : C.PhiIter e₁ (J N₁ ⊓ M') ≤ J n := by
    have hmap_eq : (J₁ N₁).map M'.subtype = J N₁ ⊓ M' := by
      ext z
      simp [J₁, Submodule.mem_inf, and_comm]
    rw [← hmap_eq, ← C.map_subtype_phiIter_restrict M' hM']
    have hle := Submodule.map_mono (f := M'.subtype) (h₁ n hn₁)
    refine hle.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  rw [C.phiIter_add]
  refine (C.phiIter_mono e₁ hstep1).trans ?_
  rw [C.phiIter_sup]
  exact sup_le (C.phiIter_le_of_isStable (hJ_stab n) e₁) hstep2

/-- A subsingleton module trivially satisfies DCC up to nilpotence. -/
theorem hasDCCUpToNilpotence_of_subsingleton [Subsingleton M] (C : CartierAction R p k M) :
    C.HasDCCUpToNilpotence := fun J _ _ ↦ ⟨0, 0, fun n _ x _ ↦ by
  rw [Subsingleton.elim x 0]; exact (J n).zero_mem⟩

/-- Restrict a Cartier action along a surjective ring homomorphism `f : R →+* S` when scalar
multiplication on `M` factors through `f`. -/
def ofSurjectiveRingHom {S : Type*} [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    [Module S M] (hsmul : ∀ (r : R) (m : M), f r • m = r • m) (C : CartierAction R p k M) :
    CartierAction S p k M where
  numOps := C.numOps
  op := C.op
  map_pow_smul' i s m := by
    obtain ⟨r, rfl⟩ := hf s
    rw [← map_pow, hsmul, hsmul, C.map_pow_smul i r m]

/-- DCC up to nilpotence is preserved when changing the base ring along a surjective ring
homomorphism `f : R →+* S` through which the module structure factors. -/
theorem hasDCCUpToNilpotence_of_surjectiveRingHom {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) [Module S M]
    (hsmul : ∀ (r : R) (m : M), f r • m = r • m) (C : CartierAction R p k M)
    (hS : (C.ofSurjectiveRingHom f hf hsmul).HasDCCUpToNilpotence) :
    C.HasDCCUpToNilpotence := by
  let liftSub : Submodule R M → Submodule S M := fun N ↦
    { carrier := N.carrier
      add_mem' := N.add_mem'
      zero_mem' := N.zero_mem'
      smul_mem' := fun s x hx ↦ by
        obtain ⟨r, rfl⟩ := hf s
        rw [hsmul r x]
        exact N.smul_mem r hx }
  let dropSub : Submodule S M → Submodule R M := fun N ↦
    { carrier := N.carrier
      add_mem' := N.add_mem'
      zero_mem' := N.zero_mem'
      smul_mem' := fun r x hx ↦ by
        rw [← hsmul r x]
        exact N.smul_mem (f r) hx }
  have hPhi : ∀ N : Submodule R M,
      (C.ofSurjectiveRingHom f hf hsmul).Phi (liftSub N) = liftSub (C.Phi N) := fun N ↦ by
    refine le_antisymm ?_ ?_
    · rw [Phi]
      refine iSup_le fun i _ ⟨z, hz, hEq⟩ ↦ hEq ▸ C.op_mem_phi i hz
    · change C.Phi N ≤ dropSub ((C.ofSurjectiveRingHom f hf hsmul).Phi (liftSub N))
      rw [Phi]
      refine iSup_le fun i _ ⟨z, hz, hEq⟩ ↦
        hEq ▸ (C.ofSurjectiveRingHom f hf hsmul).op_mem_phi i hz
  have hPhiIter : ∀ (e : ℕ) (N : Submodule R M),
      (C.ofSurjectiveRingHom f hf hsmul).PhiIter e (liftSub N) = liftSub (C.PhiIter e N) := by
    intro e N
    induction e with
    | zero => rfl
    | succ e ih => rw [phiIter_succ, phiIter_succ, ih, hPhi]
  intro J hJ_anti hJ_stab
  let J_S : ℕ → Submodule S M := fun n ↦ liftSub (J n)
  have hJ_S_anti : Antitone J_S := fun _ _ h x hx ↦ hJ_anti h hx
  have hJ_S_stab : ∀ n, (C.ofSurjectiveRingHom f hf hsmul).IsStable (J_S n) := fun n ↦ by
    rw [IsStable, hPhi]
    intro x hx
    exact hJ_stab n hx
  obtain ⟨N, e, hNe⟩ := hS J_S hJ_S_anti hJ_S_stab
  refine ⟨N, e, fun n hn x hx ↦ ?_⟩
  have hx' : x ∈ (C.ofSurjectiveRingHom f hf hsmul).PhiIter e (liftSub (J N)) := by
    rw [hPhiIter]
    exact hx
  exact hNe n hn hx'

end Basic

/-! ### 2. Generic Cartier frame, test-element descent, and 1-dimensionality over domains -/

section GenericFrame

private structure FrobAlg (R : Type*) (p e : ℕ) where
  val : R

private instance instCommRingFrobAlg {R : Type*} [CommRing R] (p e : ℕ) :
    CommRing (FrobAlg R p e) where
  add x y := ⟨x.val + y.val⟩
  add_assoc _ _ _ := congrArg FrobAlg.mk (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := congrArg FrobAlg.mk (zero_add _)
  add_zero _ := congrArg FrobAlg.mk (add_zero _)
  nsmul k x := ⟨k • x.val⟩
  nsmul_zero _ := congrArg FrobAlg.mk (zero_smul ℕ _)
  nsmul_succ k _ := congrArg FrobAlg.mk (succ_nsmul _ k)
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg _ _ := congrArg FrobAlg.mk (sub_eq_add_neg _ _)
  zsmul k x := ⟨k • x.val⟩
  zsmul_zero' _ := congrArg FrobAlg.mk (zero_smul ℤ _)
  zsmul_succ' k _ := congrArg FrobAlg.mk (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k _ := congrArg FrobAlg.mk (SubNegMonoid.zsmul_neg' k _)
  neg_add_cancel _ := congrArg FrobAlg.mk (neg_add_cancel _)
  add_comm _ _ := congrArg FrobAlg.mk (add_comm _ _)
  mul x y := ⟨x.val * y.val⟩
  left_distrib _ _ _ := congrArg FrobAlg.mk (mul_add _ _ _)
  right_distrib _ _ _ := congrArg FrobAlg.mk (add_mul _ _ _)
  zero_mul _ := congrArg FrobAlg.mk (zero_mul _)
  mul_zero _ := congrArg FrobAlg.mk (mul_zero _)
  mul_assoc _ _ _ := congrArg FrobAlg.mk (mul_assoc _ _ _)
  one := ⟨1⟩
  one_mul _ := congrArg FrobAlg.mk (one_mul _)
  mul_one _ := congrArg FrobAlg.mk (mul_one _)
  natCast n := ⟨n⟩
  natCast_zero := congrArg FrobAlg.mk Nat.cast_zero
  natCast_succ n := congrArg FrobAlg.mk (Nat.cast_succ n)
  intCast n := ⟨n⟩
  intCast_ofNat n := congrArg FrobAlg.mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg FrobAlg.mk (Int.cast_negSucc n)
  npow k x := ⟨x.val ^ k⟩
  npow_zero _ := congrArg FrobAlg.mk (pow_zero _)
  npow_succ k _ := congrArg FrobAlg.mk (pow_succ _ k)
  mul_comm _ _ := congrArg FrobAlg.mk (mul_comm _ _)

private def FrobAlg.ringEquiv {R : Type*} [CommRing R] (p e : ℕ) : FrobAlg R p e ≃+* R where
  toFun := FrobAlg.val
  invFun := FrobAlg.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance instAlgebraFrobAlg {R : Type*} [CommRing R] (p e : ℕ) [ExpChar R p] :
    Algebra R (FrobAlg R p e) :=
  ((FrobAlg.ringEquiv (R := R) p e).symm.toRingHom.comp (iterateFrobenius R p e)).toAlgebra

private lemma frobAlg_smul_val {R : Type*} [CommRing R] (p e : ℕ) [ExpChar R p] (r x : R) :
    (r • (⟨x⟩ : FrobAlg R p e)).val = r ^ (p ^ e) * x := rfl

private lemma iterateFrobenius_finite_aux {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (hfin : (frobenius R p).Finite) (e : ℕ) : (iterateFrobenius R p e).Finite := by
  induction e with
  | zero =>
    have hEq : iterateFrobenius R p 0 = RingHom.id R := by
      ext x
      simp
    rw [hEq]
    exact RingHom.Finite.id R
  | succ e ih =>
    have hstep : iterateFrobenius R p (e + 1) = (frobenius R p).comp (iterateFrobenius R p e) := by
      ext x
      simp [iterateFrobenius_def, frobenius_def, pow_succ, pow_mul]
    rw [hstep]
    exact RingHom.Finite.comp hfin ih

private lemma frobAlg_finite {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (hfin : (frobenius R p).Finite) (e : ℕ) : Module.Finite R (FrobAlg R p e) := by
  have hfin_hom : (algebraMap R (FrobAlg R p e)).Finite :=
    RingHom.Finite.comp
      (RingHom.Finite.of_surjective _ (FrobAlg.ringEquiv (R := R) p e).symm.surjective)
      (iterateFrobenius_finite_aux p hfin e)
  exact RingHom.finite_algebraMap.mp hfin_hom

private lemma frobenius_finite_quotient {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (hfin : (frobenius R p).Finite) (I : Ideal R) [ExpChar (R ⧸ I) p] :
    (frobenius (R ⧸ I) p).Finite := by
  have hcomm :
      (frobenius (R ⧸ I) p).comp (Ideal.Quotient.mk I) =
        (Ideal.Quotient.mk I).comp (frobenius R p) := by
    ext x
    simp [frobenius_def]
  have hcomp : ((Ideal.Quotient.mk I).comp (frobenius R p)).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hfin
  rw [← hcomm] at hcomp
  exact RingHom.Finite.of_comp_finite hcomp

/-- The Frobenius endomorphism on the fraction field of an `F`-finite integral domain of
characteristic `p` is finite. -/
theorem frobenius_finite_fractionRing {A : Type*} [CommRing A] [IsDomain A]
    (p : ℕ) [Fact p.Prime] [CharP A p] (hfin : (frobenius A p).Finite) :
    (frobenius (FractionRing A) p).Finite := by
  classical
  have _ : ExpChar A p := .prime Fact.out
  have _ : CharP (FractionRing A) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A (FractionRing A)) p
  have _ : ExpChar (FractionRing A) p := .prime Fact.out
  let _ : Module.Finite A (FrobAlg A p 1) := frobAlg_finite p hfin 1
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := FrobAlg A p 1)
  have hfin_frob : Module.Finite (FractionRing A) (FrobAlg (FractionRing A) p 1) := by
    refine Module.Finite.of_fg_top ⟨s.image (fun a ↦ ⟨algebraMap A (FractionRing A) a.val⟩), ?_⟩
    rw [eq_top_iff]
    rintro ⟨z⟩ _
    obtain ⟨⟨x, ⟨y, hy⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hy0 : (y : A) ≠ 0 := nonZeroDivisors.ne_zero hy
    have hmem : (⟨y ^ (p - 1) * x⟩ : FrobAlg A p 1) ∈
        Submodule.span A (s : Set (FrobAlg A p 1)) := by
      rw [hs]
      trivial
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hmem
    have hval : (∑ a ∈ s, c a • a).val = y ^ (p - 1) * x := congrArg FrobAlg.val hc
    have hsum : ∑ a ∈ s, (c a) ^ p * a.val = y ^ (p - 1) * x := by
      have hfold : ∀ t : Finset (FrobAlg A p 1),
          (∑ a ∈ t, c a • a).val = ∑ a ∈ t, (c a) ^ p * a.val := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          change (c a) ^ (p ^ 1) * a.val + (∑ x ∈ t, c x • x).val = _
          rw [pow_one, ih]
      exact (hfold s).symm.trans hval
    have hK_y : algebraMap A (FractionRing A) y ≠ 0 := by
      intro h0
      exact hy0 (FaithfulSMul.algebraMap_injective A (FractionRing A) (h0.trans (map_zero _).symm))
    have hp1 : 1 ≤ p := Nat.Prime.one_le Fact.out
    have hz_eq : z = algebraMap A (FractionRing A) x * (algebraMap A (FractionRing A) y)⁻¹ := by
      rw [← hz, mul_assoc, mul_inv_cancel₀ hK_y, mul_one]
    have hEq_z : (⟨z⟩ : FrobAlg (FractionRing A) p 1) =
        ∑ a ∈ s, (algebraMap A (FractionRing A) (c a) * (algebraMap A (FractionRing A) y)⁻¹) •
          (⟨algebraMap A (FractionRing A) a.val⟩ : FrobAlg (FractionRing A) p 1) := by
      apply (FrobAlg.ringEquiv (R := FractionRing A) p 1).injective
      change z = (∑ a ∈ s,
        (algebraMap A (FractionRing A) (c a) * (algebraMap A (FractionRing A) y)⁻¹) •
          (⟨algebraMap A (FractionRing A) a.val⟩ : FrobAlg (FractionRing A) p 1)).val
      have hfoldK : ∀ t : Finset (FrobAlg A p 1),
          (∑ a ∈ t,
            (algebraMap A (FractionRing A) (c a) * (algebraMap A (FractionRing A) y)⁻¹) •
              (⟨algebraMap A (FractionRing A) a.val⟩ : FrobAlg (FractionRing A) p 1)).val =
          ∑ a ∈ t,
            (algebraMap A (FractionRing A) (c a) * (algebraMap A (FractionRing A) y)⁻¹) ^ p *
              algebraMap A (FractionRing A) a.val := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          change (algebraMap A (FractionRing A) (c a) * (algebraMap A (FractionRing A) y)⁻¹) ^
              (p ^ 1) * algebraMap A (FractionRing A) a.val + _ = _
          rw [pow_one, ih]
      rw [hfoldK s, hz_eq]
      have hsumK : ∑ a ∈ s,
          (algebraMap A (FractionRing A) (c a) * (algebraMap A (FractionRing A) y)⁻¹) ^ p *
            algebraMap A (FractionRing A) a.val =
          ((algebraMap A (FractionRing A) y)⁻¹) ^ p *
            algebraMap A (FractionRing A) (∑ a ∈ s, (c a) ^ p * a.val) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_pow, map_mul, map_pow]
        ring
      rw [hsumK, hsum, map_mul, map_pow]
      have hy_pow : ((algebraMap A (FractionRing A) y)⁻¹) ^ p *
          (algebraMap A (FractionRing A) y) ^ (p - 1) = (algebraMap A (FractionRing A) y)⁻¹ := by
        have hsplit : p = (p - 1) + 1 := (Nat.sub_add_cancel hp1).symm
        conv_lhs => rw [hsplit, pow_succ, inv_pow]
        field_simp [hK_y]
        simp
      calc
        algebraMap A (FractionRing A) x * (algebraMap A (FractionRing A) y)⁻¹
            = (algebraMap A (FractionRing A) y)⁻¹ * algebraMap A (FractionRing A) x := mul_comm _ _
        _ = ((algebraMap A (FractionRing A) y)⁻¹) ^ p *
              (algebraMap A (FractionRing A) y) ^ (p - 1) *
              algebraMap A (FractionRing A) x := by rw [hy_pow]
        _ = ((algebraMap A (FractionRing A) y)⁻¹) ^ p *
              ((algebraMap A (FractionRing A) y) ^ (p - 1) *
                algebraMap A (FractionRing A) x) := mul_assoc _ _ _
    rw [hEq_z]
    refine Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_image_of_mem _ ha)
  have halg : (algebraMap (FractionRing A) (FrobAlg (FractionRing A) p 1)).Finite :=
    RingHom.finite_algebraMap.mpr hfin_frob
  have hEq : frobenius (FractionRing A) p =
      (FrobAlg.ringEquiv (R := FractionRing A) p 1).toRingHom.comp
        (algebraMap (FractionRing A) (FrobAlg (FractionRing A) p 1)) := by
    ext x
    simp [frobenius_def, algebraMap, Algebra.algebraMap, FrobAlg.ringEquiv]
  rw [hEq]
  exact RingHom.Finite.comp
    (RingHom.Finite.of_surjective _ (FrobAlg.ringEquiv (R := FractionRing A) p 1).surjective) halg

/-- Any finite family of elements of `FractionRing A` admits a common nonzero denominator in `A`. -/
theorem exists_common_denom {A : Type*} [CommRing A] [IsDomain A]
    {ι : Type*} [Finite ι] (f : ι → FractionRing A) :
    ∃ d : A, d ≠ 0 ∧ ∀ i : ι, ∃ a : A, algebraMap A (FractionRing A) a =
      algebraMap A (FractionRing A) d * f i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : ∀ i : ι, ∃ (a : A) (b : nonZeroDivisors A),
      algebraMap A (FractionRing A) b * f i = algebraMap A (FractionRing A) a := fun i ↦ by
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors A) (f i)
    exact ⟨a, b, by rw [mul_comm, hb]⟩
  choose a b hab using h1
  refine ⟨∏ i : ι, (b i : A),
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (b i).2, fun i ↦ ?_⟩
  refine ⟨(∏ j ∈ Finset.univ.erase i, (b j : A)) * a i, ?_⟩
  rw [map_mul, ← hab i, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- Over any Noetherian `F`-finite integral domain `A` of characteristic `p`, there exists a
generic Cartier frame at level `k`: a nonzero element `d₀ : A`, finite tuples `u : Fin m → A`
and `ψ : Fin m → Ring.CartierOperator A p k` with `d₀ * x = ∑ j, (ψ j x) ^ (p ^ k) * u j`
for all `x : A`. -/
theorem exists_generic_cartierFrame {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (hfin : (frobenius A p).Finite) (k : ℕ) :
    ∃ (m : ℕ) (d₀ : A) (u : Fin m → A) (ψ : Fin m → Ring.CartierOperator A p k),
      d₀ ≠ 0 ∧ ∀ x : A, d₀ * x = ∑ j : Fin m, (ψ j x) ^ (p ^ k) * u j := by
  classical
  let K := FractionRing A
  have hinj : Function.Injective (algebraMap A K) := FaithfulSMul.algebraMap_injective A K
  have _ : CharP K p := charP_of_injective_algebraMap hinj p
  have _ : ExpChar A p := .prime Fact.out
  have _ : ExpChar K p := .prime Fact.out
  have hfin_K : (frobenius K p).Finite := frobenius_finite_fractionRing p hfin
  have hflat_K : (frobenius K p).Flat := by
    have hflat_alg : (algebraMap K (FrobAlg K p 1)).Flat :=
      RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_free (R := K) (M := FrobAlg K p 1))
    have hEq : frobenius K p =
        (FrobAlg.ringEquiv (R := K) p 1).toRingHom.comp (algebraMap K (FrobAlg K p 1)) := by
      ext x
      simp [frobenius_def, algebraMap, Algebra.algebraMap, FrobAlg.ringEquiv]
    rw [hEq]
    exact RingHom.Flat.comp hflat_alg
      (RingHom.Flat.of_bijective (FrobAlg.ringEquiv (R := K) p 1).bijective)
  obtain ⟨F⟩ := Ring.exists_cartierFrame (R := K) p hflat_K hfin_K k
  let _ : Module.Finite A (FrobAlg A p k) := frobAlg_finite p hfin k
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := FrobAlg A p k)
  obtain ⟨d₁, hd₁, hcl₁⟩ := exists_common_denom (A := A)
    (fun p' : Fin F.n × s ↦ F.ops p'.1 (algebraMap A K p'.2.1.val))
  obtain ⟨d₂, hd₂, hcl₂⟩ := exists_common_denom (A := A) F.basis
  choose u hu using hcl₂
  have hex : ∀ (j : Fin F.n) (x : A),
      ∃ y : A, algebraMap A K y = algebraMap A K d₁ * F.ops j (algebraMap A K x) := by
    intro j x
    have hmem : (⟨x⟩ : FrobAlg A p k) ∈ Submodule.span A (s : Set (FrobAlg A p k)) := by
      rw [hs]; trivial
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hmem
    have hval : (∑ a ∈ s, c a • a).val = x := congrArg FrobAlg.val hc
    have hsum : ∑ a ∈ s, (c a) ^ (p ^ k) * a.val = x := by
      have hfold : ∀ t : Finset (FrobAlg A p k),
          (∑ a ∈ t, c a • a).val = ∑ a ∈ t, (c a) ^ (p ^ k) * a.val := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => rfl
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          exact congrArg ((c a) ^ (p ^ k) * a.val + ·) ih
      exact (hfold s).symm.trans hval
    choose g hg using fun a : s ↦ hcl₁ (j, a)
    refine ⟨∑ a ∈ s.attach, c a.1 * g a, ?_⟩
    rw [← hsum, map_sum, map_sum, ← (F.ops j).coe_toAddMonoidHom, map_sum, Finset.mul_sum,
      ← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_mul, map_pow]
    change algebraMap A K (c a.1) * algebraMap A K (g a) =
      algebraMap A K d₁ * (F.ops j) ((algebraMap A K (c a.1)) ^ (p ^ k) * algebraMap A K a.1.val)
    rw [(F.ops j).map_pow_mul, hg a]
    ring
  choose ψFun hψFun using hex
  let ψ : Fin F.n → Ring.CartierOperator A p k := fun j ↦
    { toFun := ψFun j
      map_zero' := hinj (by rw [hψFun, map_zero, map_zero, mul_zero])
      map_add' := fun x y ↦ hinj (by
        rw [map_add, hψFun, hψFun, hψFun, map_add, (F.ops j).map_add, mul_add])
      map_pow_mul' := fun r x ↦ hinj (by
        rw [map_mul, hψFun, hψFun, map_mul, map_pow, (F.ops j).map_pow_mul]
        ring) }
  refine ⟨F.n, d₁ ^ (p ^ k) * d₂, u, ψ, mul_ne_zero (pow_ne_zero _ hd₁) hd₂, fun x ↦ hinj ?_⟩
  rw [map_mul, map_mul, map_pow, map_sum]
  conv_lhs => rw [← F.sum_pow_mul (algebraMap A K x)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, hu j]
  change (algebraMap A K d₁) ^ (p ^ k) * algebraMap A K d₂ *
      ((F.ops j (algebraMap A K x)) ^ (p ^ k) * F.basis j) =
    (algebraMap A K (ψFun j x)) ^ (p ^ k) * (algebraMap A K d₂ * F.basis j)
  rw [hψFun j x, mul_pow]
  ring

/-- **Uniform test-element lemma**: given a generic Cartier frame
`d₀ * x = ∑ j, (ψ j x) ^ (p^k) * u j` over a Noetherian domain `A` with `2 ≤ p ^ k`, there exists
a single nonzero element `c₀ : A` such that `c₀ ^ 3 ∈ I` for every nonzero ideal `I : Ideal A`
stable under all `ψ j`. -/
theorem exists_testElem_of_generic_cartierFrame {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {p k m : ℕ} (hq : 2 ≤ p ^ k) {d₀ : A} (hd₀ : d₀ ≠ 0)
    (u : Fin m → A) (ψ : Fin m → Ring.CartierOperator A p k)
    (hframe : ∀ x : A, d₀ * x = ∑ j : Fin m, (ψ j x) ^ (p ^ k) * u j) :
    ∃ c₀ : A, c₀ ≠ 0 ∧ ∀ I : Ideal A, I ≠ ⊥ → (∀ j, (ψ j).imageIdeal I ≤ I) → c₀ ^ 3 ∈ I := by
  classical
  have hex_j0 : ∃ j₀ : Fin m, ψ j₀ 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : d₀ * 1 = 0 := by
      rw [hframe 1]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hall j, zero_pow (by omega), zero_mul]
    exact hd₀ (by simpa using h0)
  obtain ⟨j₀, hj₀⟩ := hex_j0
  let c₀ : A := ψ j₀ 1 * d₀
  have hc₀ : c₀ ≠ 0 := mul_ne_zero hj₀ hd₀
  refine ⟨c₀, hc₀, fun I hI_ne hI_stab ↦ ?_⟩
  have hpow_d0 : ∃ r : ℕ, d₀ ^ r ∈ I := by
    let Ad := Localization.Away d₀
    let Id : Ideal Ad := I.map (algebraMap A Ad)
    have hId_le : Id ≤ Id • Id := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have hmul : d₀ * x ∈ I ^ 2 := by
        rw [hframe x]
        refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ ?_
        have hψx : ψ j x ∈ I := hI_stab j (((ψ j).mem_imageIdeal_iff I _).mpr ⟨x, hx, rfl⟩)
        have hpow : (ψ j x) ^ (p ^ k) ∈ I ^ (p ^ k) := Ideal.pow_mem_pow hψx (p ^ k)
        exact Ideal.pow_le_pow_right hq hpow
      have hmap_mul : algebraMap A Ad (d₀ * x) ∈ Id ^ 2 := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hmul
      rw [map_mul] at hmap_mul
      have hu_d0 : IsUnit (algebraMap A Ad d₀) := IsLocalization.Away.algebraMap_isUnit d₀
      obtain ⟨u_d, hu_d⟩ := hu_d0
      have hx_mem : algebraMap A Ad x ∈ Id ^ 2 := by
        have := (Id ^ 2).mul_mem_left (↑u_d⁻¹ : Ad) hmap_mul
        simpa [← hu_d, ← mul_assoc] using this
      simpa [sq, smul_eq_mul] using hx_mem
    have hfg : Id.FG := IsNoetherian.noetherian Id
    obtain ⟨r, hr1, hr2⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul Id Id hfg hId_le
    have hId_ne : Id ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
      have hxmap : algebraMap A Ad x = 0 := by
        have : algebraMap A Ad x ∈ Id := Ideal.mem_map_of_mem _ hxI
        rw [hbot] at this
        exact this
      have hinj : Function.Injective (algebraMap A Ad) :=
        IsLocalization.injective Ad (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd₀))
      exact hx0 (hinj (hxmap.trans (map_zero _).symm))
    have hr0 : r = 0 := by
      obtain ⟨z, hzId, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hId_ne
      have hmul0 : r * z = 0 := hr2 z hzId
      have _ : IsDomain Ad := IsLocalization.isDomain_of_le_nonZeroDivisors Ad
        (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd₀))
      exact (mul_eq_zero.mp hmul0).resolve_right hz0
    have h1_Id : (1 : Ad) ∈ Id := by
      rw [hr0, zero_sub] at hr1
      exact neg_neg (1 : Ad) ▸ Id.neg_mem hr1
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers d₀) Ad] at h1_Id
    obtain ⟨⟨⟨x, hxI⟩, ⟨_, ⟨n, rfl⟩⟩⟩, hEq⟩ := h1_Id
    have hinj : Function.Injective (algebraMap A Ad) :=
      IsLocalization.injective Ad (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd₀))
    have hx_eq : x = d₀ ^ n := by
      apply hinj
      simpa [map_one, one_mul] using hEq.symm
    exact ⟨n, hx_eq ▸ hxI⟩
  have hpow_c0 : ∃ n : ℕ, c₀ ^ n ∈ I := by
    obtain ⟨r, hr⟩ := hpow_d0
    refine ⟨r, ?_⟩
    rw [show c₀ ^ r = (ψ j₀ 1) ^ r * d₀ ^ r from mul_pow _ _ _]
    exact I.mul_mem_left _ hr
  let N := Nat.find hpow_c0
  have hN_mem : c₀ ^ N ∈ I := Nat.find_spec hpow_c0
  have hN_le : N ≤ 3 := by
    by_contra hgt
    have hN4 : 4 ≤ N := by omega
    let q := p ^ k
    let t := (N + q - 1) / q
    have hqt : N ≤ q * t := by
      have h1 : N + q - 1 < q * t + q := by
        simpa [t, Nat.mul_comm] using Nat.lt_div_mul_add (a := N + q - 1) (by omega : 0 < q)
      omega
    have ht_lt : t + 1 < N := by
      by_cases ht1 : t ≤ 1
      · omega
      · have h2 : q * t ≤ N + q - 1 := Nat.mul_div_le (N + q - 1) q
        have h3 : q * (t - 1) + q = q * t := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        have h4 : 2 * (t - 1) ≤ q * (t - 1) := Nat.mul_le_mul_right (t - 1) hq
        omega
    have hpow_qt : c₀ ^ (q * t) ∈ I := by
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hqt
      rw [hs, pow_add]
      exact I.mul_mem_right _ hN_mem
    have hψ_mem : ψ j₀ (c₀ ^ (q * t)) ∈ I :=
      hI_stab j₀ (((ψ j₀).mem_imageIdeal_iff I _).mpr ⟨_, hpow_qt, rfl⟩)
    have hψ_eq : ψ j₀ (c₀ ^ (q * t)) = c₀ ^ t * ψ j₀ 1 := by
      rw [mul_comm q t, pow_mul, ← mul_one ((c₀ ^ t) ^ q), (ψ j₀).map_pow_mul]
    rw [hψ_eq] at hψ_mem
    have hsucc_mem : c₀ ^ (t + 1) ∈ I := by
      have hEq : c₀ ^ (t + 1) = (c₀ ^ t * ψ j₀ 1) * d₀ := by
        simp only [c₀, pow_succ]
        ring
      rw [hEq]
      exact I.mul_mem_right d₀ hψ_mem
    exact Nat.find_min hpow_c0 ht_lt hsucc_mem
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hN_le
  rw [hs, pow_add]
  exact I.mul_mem_right _ hN_mem

/-- Over an `F`-finite field `K` of characteristic `p`, `CartierOperator K p k` is 1-dimensional
as a `K`-vector space under right multiplication: any nonzero `ψ₁ : CartierOperator K p k`
generates every `φ : CartierOperator K p k` as `φ x = ψ₁ (w * x)` for some `w : K`. -/
theorem exists_eq_mulRight_of_ne_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hfin : (frobenius K p).Finite) (k : ℕ) (ψ₁ : Ring.CartierOperator K p k)
    (hψ₁ : ∃ x : K, ψ₁ x ≠ 0) (φ : Ring.CartierOperator K p k) :
    ∃ w : K, ∀ x : K, φ x = ψ₁ (w * x) := by
  have _ : ExpChar K p := .prime Fact.out
  let _ : Module.Finite K (FrobAlg K p k) := frobAlg_finite p hfin k
  let T : FrobAlg K p k →ₗ[K] Module.Dual K (FrobAlg K p k) :=
    { toFun := fun w ↦
        { toFun := fun x ↦ ψ₁ (w.val * x.val)
          map_add' := fun x y ↦ by
            change ψ₁ (w.val * (x.val + y.val)) = ψ₁ (w.val * x.val) + ψ₁ (w.val * y.val)
            rw [mul_add, ψ₁.map_add]
          map_smul' := fun r x ↦ by
            change ψ₁ (w.val * (r ^ (p ^ k) * x.val)) = r * ψ₁ (w.val * x.val)
            rw [← mul_assoc, mul_comm w.val (r ^ (p ^ k)), mul_assoc, ψ₁.map_pow_mul] }
      map_add' := fun w₁ w₂ ↦ by
        ext x
        change ψ₁ ((w₁.val + w₂.val) * x.val) = ψ₁ (w₁.val * x.val) + ψ₁ (w₂.val * x.val)
        rw [add_mul, ψ₁.map_add]
      map_smul' := fun r w ↦ by
        ext x
        change ψ₁ ((r ^ (p ^ k) * w.val) * x.val) = r * ψ₁ (w.val * x.val)
        rw [mul_assoc, ψ₁.map_pow_mul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w⟩ hw
    apply congrArg FrobAlg.mk
    by_contra hw0
    obtain ⟨x₀, hx₀⟩ := hψ₁
    have h0 := LinearMap.congr_fun hw ⟨w⁻¹ * x₀⟩
    change ψ₁ (w * (w⁻¹ * x₀)) = 0 at h0
    rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul] at h0
    exact hx₀ h0
  have hdim : Module.finrank K (FrobAlg K p k) =
      Module.finrank K (Module.Dual K (FrobAlg K p k)) :=
    (Subspace.dual_finrank_eq (K := K) (V := FrobAlg K p k)).symm
  have hT_surj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hT_inj
  let φ_lin : Module.Dual K (FrobAlg K p k) :=
    { toFun := fun x ↦ φ x.val
      map_add' := fun x y ↦ φ.map_add x.val y.val
      map_smul' := fun r x ↦ by
        change φ (r ^ (p ^ k) * x.val) = r * φ x.val
        exact φ.map_pow_mul r x.val }
  obtain ⟨⟨w⟩, hw⟩ := hT_surj φ_lin
  exact ⟨w, fun x ↦ (LinearMap.congr_fun hw ⟨x⟩).symm⟩

end GenericFrame

/-! ### 3. Outer Noetherian induction: reduction to integral domains -/

section OuterReduction

@[instance_reducible]
private def quotientModuleOfAnnihilator {R : Type*} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M] (hI : I ≤ Module.annihilator R M) :
    Module (R ⧸ I) M where
  smul a x := Quotient.liftOn' a (fun r ↦ r • x) fun r₁ r₂ h ↦ by
    have hsub : r₁ - r₂ ∈ I := Ideal.Quotient.eq.mp (Quotient.sound h)
    have h0 : (r₁ - r₂) • x = 0 := (Module.mem_annihilator.mp (hI hsub)) x
    rw [sub_smul, sub_eq_zero] at h0
    exact h0
  one_smul x := one_smul R x
  mul_smul a b x := by
    induction a using Submodule.Quotient.induction_on with
    | _ r =>
      induction b using Submodule.Quotient.induction_on with
      | _ s => exact mul_smul r s x
  smul_zero a := by
    induction a using Submodule.Quotient.induction_on with
    | _ r => exact smul_zero r
  smul_add a x y := by
    induction a using Submodule.Quotient.induction_on with
    | _ r => exact smul_add r x y
  add_smul a b x := by
    induction a using Submodule.Quotient.induction_on with
    | _ r =>
      induction b using Submodule.Quotient.induction_on with
      | _ s => exact add_smul r s x
  zero_smul x := zero_smul R x

private lemma charP_quotient_of_ne_top {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (I : Ideal R) (hI : I ≠ ⊤) : CharP (R ⧸ I) p := by
  refine ⟨fun n ↦ ?_⟩
  constructor
  · intro hn
    have hmem : (n : R) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
      exact hn
    by_contra hndvd
    have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hndvd
    have hbez := Nat.gcd_eq_gcd_ab p n
    rw [hcop.gcd_eq_one] at hbez
    have h1 : (1 : R) ∈ I := by
      have hcast : ((1 : ℤ) : R) = ((p : ℤ) * Nat.gcdA p n + (n : ℤ) * Nat.gcdB p n : ℤ) :=
        congrArg (Int.cast : ℤ → R) (by simpa using hbez)
      push_cast at hcast
      rw [CharP.cast_eq_zero, zero_mul, zero_add] at hcast
      rw [hcast]
      exact I.mul_mem_right _ hmem
    exact hI (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, ← map_natCast (Ideal.Quotient.mk I), CharP.cast_eq_zero, map_zero, zero_mul]

/-- **Noetherian reduction to integral domains**: if every finitely generated Cartier module of
level `k` over every Noetherian `F`-finite integral domain `A : Type u` of characteristic `p`
satisfies DCC up to nilpotence (assuming all finitely generated torsion Cartier `A`-modules do),
then every finitely generated Cartier module of level `k` over every Noetherian `F`-finite ring
`R : Type u` of characteristic `p` satisfies DCC up to nilpotence. -/
theorem hasDCCUpToNilpotence_of_domain_case
    (p k : ℕ) [Fact p.Prime]
    (hdom : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
      [CharP A p], (frobenius A p).Finite →
      (∀ (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N]
        (CN : CartierAction A p k N), Module.IsTorsion A N → CN.HasDCCUpToNilpotence) →
      ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M]
        (C : CartierAction A p k M), C.HasDCCUpToNilpotence)
    {R : Type u} [CommRing R] [IsNoetherianRing R] [CharP R p]
    (hfin : (frobenius R p).Finite)
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (C : CartierAction R p k M) : C.HasDCCUpToNilpotence := by
  classical
  have hp0 : p ≠ 0 := Nat.Prime.ne_zero Fact.out
  have hwf : WellFounded (fun J I : Ideal R ↦ I < J) := wellFounded_gt
  suffices h : ∀ (I : Ideal R),
      ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
        (CN : CartierAction R p k N),
        I ≤ (Module.annihilator R N).radical → CN.HasDCCUpToNilpotence from
    h (Module.annihilator R M).radical M C le_rfl
  intro I
  induction I using hwf.induction with
  | h I ih =>
    intro N _ _ _ CN hI_le
    by_cases hlt : I < (Module.annihilator R N).radical
    · exact ih _ hlt N CN le_rfl
    have hI_eq : I = (Module.annihilator R N).radical := (lt_or_eq_of_le hI_le).resolve_left hlt
    -- Step 1: reduce from `I ≤ (ann N).radical` to `I ≤ ann N` via the filtration `Ann_N(I^j)`
    have hred : ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
        (CP : CartierAction R p k P),
        I ≤ Module.annihilator R P → CP.HasDCCUpToNilpotence := by
      intro P _ _ _ CP hIP
      by_cases htop : I = ⊤
      · have h1 : (1 : R) ∈ Module.annihilator R P := hIP (htop ▸ Submodule.mem_top)
        have _ : Subsingleton P := ⟨fun x y ↦ by
          have hx : x = 0 := by simpa using (Module.mem_annihilator.mp h1) x
          have hy : y = 0 := by simpa using (Module.mem_annihilator.mp h1) y
          rw [hx, hy]⟩
        exact CP.hasDCCUpToNilpotence_of_subsingleton
      by_cases hprime : I.IsPrime
      · -- Domain case: pass to `A = R ⧸ I`
        let A := R ⧸ I
        have _ : I.IsPrime := hprime
        have _ : IsDomain A := Ideal.Quotient.isDomain I
        have _ : CharP A p := charP_quotient_of_ne_top p I htop
        have _ : ExpChar R p := .prime Fact.out
        have _ : ExpChar A p := .prime Fact.out
        have hfinA : (frobenius A p).Finite := frobenius_finite_quotient p hfin I
        let _ : Module A P := quotientModuleOfAnnihilator I hIP
        have hsmul_P : ∀ (r : R) (x : P), Ideal.Quotient.mk I r • x = r • x := fun _ _ ↦ rfl
        have _ : Module.Finite A P := by
          obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := P)
          refine Module.Finite.of_fg_top ⟨s, ?_⟩
          rw [eq_top_iff]
          intro x _
          have hx : x ∈ Submodule.span R (s : Set P) := by rw [hs]; trivial
          refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy)
            (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
            (fun r y _ hy ↦ ?_) hx
          change Ideal.Quotient.mk I r • y ∈ _
          exact Submodule.smul_mem _ _ hy
        have htorsA : ∀ (Q : Type u) [AddCommGroup Q] [Module A Q] [Module.Finite A Q]
            (CQ : CartierAction A p k Q), Module.IsTorsion A Q → CQ.HasDCCUpToNilpotence := by
          intro Q _ _ _ CQ hQtors
          obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := Q)
          have hex_ann : ∃ a : A, a ≠ 0 ∧ ∀ x : Q, a • x = 0 := by
            have h1 : ∀ y : s, ∃ b : nonZeroDivisors A, b.1 • y.1 = 0 := fun y ↦ @hQtors y.1
            choose b hb using h1
            refine ⟨∏ y : s, (b y : A),
              Finset.prod_ne_zero_iff.mpr fun y _ ↦ nonZeroDivisors.ne_zero (b y).2, fun x ↦ ?_⟩
            have hx : x ∈ Submodule.span A (s : Set Q) := by rw [hs]; trivial
            refine Submodule.span_induction ?_ (smul_zero _)
              (fun _ _ _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂, add_zero])
              (fun r _ _ hy ↦ by rw [smul_comm, hy, smul_zero]) hx
            intro y hy
            rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨y, hy⟩ : s)), mul_smul,
              hb ⟨y, hy⟩, smul_zero]
          obtain ⟨a, ha0, ha_ann⟩ := hex_ann
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          have hrI : r ∉ I := fun hr ↦ ha0 ((Ideal.Quotient.eq_zero_iff_mem).mpr hr)
          let _ : Module R Q := Module.compHom Q (Ideal.Quotient.mk I)
          have _ : Module.Finite R Q := by
            refine Module.Finite.of_fg_top ⟨s, ?_⟩
            rw [eq_top_iff]
            intro x _
            have hx : x ∈ Submodule.span A (s : Set Q) := by rw [hs]; trivial
            refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy)
              (Submodule.zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
              (fun a' y _ hy ↦ ?_) hx
            obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective a'
            exact Submodule.smul_mem _ r' hy
          let CQ_R : CartierAction R p k Q :=
            { numOps := CQ.numOps
              op := CQ.op
              map_pow_smul' := fun i r' x ↦ by
                change CQ.op i (Ideal.Quotient.mk I (r' ^ (p ^ k)) • x) =
                  Ideal.Quotient.mk I r' • CQ.op i x
                rw [map_pow]
                exact CQ.map_pow_smul i (Ideal.Quotient.mk I r') x }
          have hI_lt : I < I ⊔ Ideal.span {r} :=
            lt_of_le_of_ne le_sup_left fun hEq ↦
              hrI (hEq ▸ (le_sup_right : Ideal.span {r} ≤ I ⊔ Ideal.span {r})
                (Ideal.subset_span rfl))
          have hle_ann : I ⊔ Ideal.span {r} ≤ (Module.annihilator R Q).radical := by
            refine le_trans ?_ Ideal.le_radical
            refine sup_le ?_ ?_
            · intro z hz
              rw [Module.mem_annihilator]
              intro x
              change Ideal.Quotient.mk I z • x = 0
              rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz, zero_smul]
            · rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
              intro x
              exact ha_ann x
          have hDCC_R : CQ_R.HasDCCUpToNilpotence := ih _ hI_lt Q CQ_R hle_ann
          let dropSub : Submodule A Q → Submodule R Q := fun L ↦
            { carrier := L.carrier
              add_mem' := L.add_mem'
              zero_mem' := L.zero_mem'
              smul_mem' := fun r' x hx ↦ L.smul_mem (Ideal.Quotient.mk I r') hx }
          intro J hJ_anti hJ_stab
          let J_R : ℕ → Submodule R Q := fun n ↦ dropSub (J n)
          have hJR_anti : Antitone J_R := fun _ _ h x hx ↦ hJ_anti h hx
          have hJR_stab : ∀ n, CQ_R.IsStable (J_R n) := fun n ↦ by
            rw [isStable_iff]
            intro i x hx
            exact (CQ.isStable_iff (J n)).mp (hJ_stab n) i x hx
          obtain ⟨N₀, e₀, hNe⟩ := hDCC_R J_R hJR_anti hJR_stab
          have hPhi_eq : ∀ (e : ℕ) (L : Submodule A Q),
              ((CQ.PhiIter e L : Submodule A Q) : Set Q) =
                ((CQ_R.PhiIter e (dropSub L) : Submodule R Q) : Set Q) := by
            intro e L
            induction e with
            | zero => rfl
            | succ e ih' =>
              ext z
              constructor
              · intro hz
                change z ∈ CQ.Phi (CQ.PhiIter e L) at hz
                have hle : CQ.Phi (CQ.PhiIter e L) ≤
                    { carrier := (CQ_R.Phi (CQ_R.PhiIter e (dropSub L))).carrier
                      add_mem' := (CQ_R.Phi _).add_mem'
                      zero_mem' := (CQ_R.Phi _).zero_mem'
                      smul_mem' := fun a' y hy ↦ by
                        obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective a'
                        exact (CQ_R.Phi _).smul_mem r' hy } := by
                  rw [Phi]
                  refine iSup_le fun i _ ⟨x, hx, hEq⟩ ↦ ?_
                  rw [← hEq]
                  have hx' : x ∈ CQ_R.PhiIter e (dropSub L) := by
                    simpa [Set.ext_iff] using (congrArg (x ∈ ·) ih').mp hx
                  exact CQ_R.op_mem_phi i hx'
                exact hle hz
              · intro hz
                change z ∈ CQ_R.Phi (CQ_R.PhiIter e (dropSub L)) at hz
                have hle : CQ_R.Phi (CQ_R.PhiIter e (dropSub L)) ≤
                    dropSub (CQ.Phi (CQ.PhiIter e L)) := by
                  rw [Phi]
                  refine iSup_le fun i _ ⟨x, hx, hEq⟩ ↦ ?_
                  rw [← hEq]
                  have hx' : x ∈ CQ.PhiIter e L := by
                    simpa [Set.ext_iff] using (congrArg (x ∈ ·) ih').mpr hx
                  exact CQ.op_mem_phi i hx'
                exact hle hz
          refine ⟨N₀, e₀, fun n hn x hx ↦ ?_⟩
          have hx' : x ∈ CQ_R.PhiIter e₀ (J_R N₀) := by
            simpa [Set.ext_iff] using (congrArg (x ∈ ·) (hPhi_eq e₀ (J N₀))).mp hx
          exact hNe n hn hx'
        exact CP.hasDCCUpToNilpotence_of_surjectiveRingHom (Ideal.Quotient.mk I)
          Ideal.Quotient.mk_surjective hsmul_P
          (hdom A hfinA htorsA P (CP.ofSurjectiveRingHom (Ideal.Quotient.mk I)
            Ideal.Quotient.mk_surjective hsmul_P))
      · -- Not prime and not `⊤`: split via `a * b ∈ I`, `a ∉ I`, `b ∉ I`
        have hex : ∃ a b : R, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
          rw [Ideal.isPrime_iff] at hprime
          push Not at hprime
          exact hprime htop
        obtain ⟨a, b, hab, ha, hb⟩ := hex
        let P' : Submodule R P :=
          { carrier := {x : P | ∀ r ∈ Ideal.span {a}, r • x = 0}
            add_mem' := fun hx hy r hr ↦ by rw [smul_add, hx r hr, hy r hr, add_zero]
            zero_mem' := fun r _ ↦ smul_zero r
            smul_mem' := fun s x hx r hr ↦ by rw [smul_comm, hx r hr, smul_zero] }
        have hP'_stab : CP.IsStable P' := CP.isStable_annihilator_ideal hp0 (Ideal.span {a})
        have hP'_sub : (CP.restrict P' hP'_stab).HasDCCUpToNilpotence := by
          have hlt_a : I < I ⊔ Ideal.span {a} :=
            lt_of_le_of_ne le_sup_left fun hEq ↦
              ha (hEq ▸ (le_sup_right : Ideal.span {a} ≤ I ⊔ Ideal.span {a})
                (Ideal.subset_span rfl))
          refine ih _ hlt_a P' (CP.restrict P' hP'_stab) (le_trans ?_ Ideal.le_radical)
          refine sup_le ?_ ?_
          · intro r hr
            rw [Module.mem_annihilator]
            intro x
            exact Subtype.ext ((Module.mem_annihilator.mp (hIP hr)) x.1)
          · rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
            intro x
            exact Subtype.ext (x.2 a (Ideal.subset_span rfl))
        have hP'_quot : (CP.quotient P' hP'_stab).HasDCCUpToNilpotence := by
          have hlt_b : I < I ⊔ Ideal.span {b} :=
            lt_of_le_of_ne le_sup_left fun hEq ↦
              hb (hEq ▸ (le_sup_right : Ideal.span {b} ≤ I ⊔ Ideal.span {b})
                (Ideal.subset_span rfl))
          refine ih _ hlt_b (P ⧸ P') (CP.quotient P' hP'_stab) (le_trans ?_ Ideal.le_radical)
          refine sup_le ?_ ?_
          · intro r hr
            rw [Module.mem_annihilator]
            intro q
            induction q using Submodule.Quotient.induction_on with
            | _ x =>
              rw [← Submodule.Quotient.mk_smul, (Module.mem_annihilator.mp (hIP hr)) x,
                Submodule.Quotient.mk_zero]
          · rw [Ideal.span_singleton_le_iff_mem, Module.mem_annihilator]
            intro q
            induction q using Submodule.Quotient.induction_on with
            | _ x =>
              rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
              intro r hr
              rw [Ideal.mem_span_singleton] at hr
              obtain ⟨c, rfl⟩ := hr
              calc
                (a * c) • b • x = c • (a * b) • x := by rw [mul_comm a c, mul_smul, mul_smul]
                _ = 0 := by rw [(Module.mem_annihilator.mp (hIP hab)) x, smul_zero]
        exact CP.hasDCCUpToNilpotence_of_submodule P' hP'_stab hP'_sub hP'_quot
    -- Apply `hred` to the filtration `M_j = {x ∈ N | I^j • x = 0}`
    have hpow : ∃ m : ℕ, I ^ m ≤ Module.annihilator R N := by
      rw [hI_eq]
      exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)
    obtain ⟨m, hm⟩ := hpow
    let F : ℕ → Submodule R N := fun j ↦
      { carrier := {x : N | ∀ a ∈ I ^ j, a • x = 0}
        add_mem' := fun hx hy a ha ↦ by rw [smul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun a _ ↦ smul_zero a
        smul_mem' := fun r x hx a ha ↦ by rw [smul_comm, hx a ha, smul_zero] }
    have hF_stab : ∀ j, CN.IsStable (F j) := fun j ↦ CN.isStable_annihilator_ideal hp0 (I ^ j)
    have hF_dcc : ∀ j : ℕ, (CN.restrict (F j) (hF_stab j)).HasDCCUpToNilpotence := by
      intro j
      induction j with
      | zero =>
        have _ : Subsingleton (F 0) := ⟨fun x y ↦ by
          apply Subtype.ext
          have hx : x.1 = 0 := by simpa using x.2 1 (by simp)
          have hy : y.1 = 0 := by simpa using y.2 1 (by simp)
          rw [hx, hy]⟩
        exact (CN.restrict (F 0) (hF_stab 0)).hasDCCUpToNilpotence_of_subsingleton
      | succ j ihj =>
        let Ksub : Submodule R (F (j + 1)) := (F j).comap (F (j + 1)).subtype
        let Csucc := CN.restrict (F (j + 1)) (hF_stab (j + 1))
        have hK_stab : Csucc.IsStable Ksub := by
          rw [isStable_iff]
          intro i x hx
          exact (CN.isStable_iff (F j)).mp (hF_stab j) i x.1 hx
        have hK_sub : (Csucc.restrict Ksub hK_stab).HasDCCUpToNilpotence := by
          intro J hJ_anti hJ_stab
          let e : Ksub ≃ₗ[R] F j :=
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun x ↦
                ⟨⟨x.1, fun a ha ↦ x.2 a (Ideal.pow_le_pow_right (Nat.le_succ j) ha)⟩, x.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          let J' : ℕ → Submodule R (F j) := fun n ↦ (J n).map e.toLinearMap
          have hJ'_anti : Antitone J' := fun _ _ h ↦ Submodule.map_mono (hJ_anti h)
          have hJ'_stab : ∀ n, (CN.restrict (F j) (hF_stab j)).IsStable (J' n) := fun n ↦ by
            rw [isStable_iff]
            rintro i _ ⟨x, hx, rfl⟩
            exact Submodule.mem_map_of_mem
              (((Csucc.restrict Ksub hK_stab).isStable_iff (J n)).mp (hJ_stab n) i x hx)
          obtain ⟨N₀, e₀, hNe⟩ := ihj J' hJ'_anti hJ'_stab
          have hmap_phi : ∀ (t : ℕ) (L : Submodule R Ksub),
              ((Csucc.restrict Ksub hK_stab).PhiIter t L).map e.toLinearMap =
                (CN.restrict (F j) (hF_stab j)).PhiIter t (L.map e.toLinearMap) := by
            intro t L
            induction t with
            | zero => rfl
            | succ t iht =>
              rw [phiIter_succ, phiIter_succ, ← iht]
              refine le_antisymm ?_ ?_
              · rw [Phi, Submodule.map_iSup]
                refine iSup_le fun i ↦ ?_
                rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                exact (CN.restrict (F j) (hF_stab j)).op_mem_phi i (Submodule.mem_map_of_mem hx)
              · rw [Phi]
                refine iSup_le fun i ↦ ?_
                rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                exact Submodule.mem_map_of_mem ((Csucc.restrict Ksub hK_stab).op_mem_phi i hx)
          refine ⟨N₀, e₀, fun n hn x hx ↦ ?_⟩
          have hmem : e x ∈ (J n).map e.toLinearMap := by
            refine hNe n hn ?_
            rw [← hmap_phi]
            exact Submodule.mem_map_of_mem hx
          obtain ⟨y, hy, hyx⟩ := hmem
          exact e.injective hyx ▸ hy
        have hK_quot : (Csucc.quotient Ksub hK_stab).HasDCCUpToNilpotence := by
          refine hred (F (j + 1) ⧸ Ksub) _ ?_
          intro a ha
          rw [Module.mem_annihilator]
          intro q
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            intro b hb
            change b • (a • x.1) = 0
            rw [← mul_smul]
            have hba : b * a ∈ I ^ (j + 1) := by
              rw [pow_succ]
              exact Ideal.mul_mem_mul hb ha
            exact x.2 (b * a) hba
        exact (CN.restrict (F (j + 1)) (hF_stab (j + 1))).hasDCCUpToNilpotence_of_submodule
          Ksub hK_stab hK_sub hK_quot
    -- Finally, `F m = ⊤`, so transfer from `F m` to `N`
    have hFm_top : F m = ⊤ := by
      rw [eq_top_iff]
      intro x _ a ha
      exact (Module.mem_annihilator.mp (hm ha)) x
    intro J hJ_anti hJ_stab
    let J' : ℕ → Submodule R (F m) := fun n ↦ (J n).comap (F m).subtype
    have hJ'_anti : Antitone J' := fun _ _ h ↦ Submodule.comap_mono (hJ_anti h)
    have hJ'_stab : ∀ n, (CN.restrict (F m) (hF_stab m)).IsStable (J' n) := fun n ↦ by
      rw [isStable_iff]
      intro i x hx
      exact (CN.isStable_iff (J n)).mp (hJ_stab n) i x.1 hx
    obtain ⟨N₀, e₀, hNe⟩ := hF_dcc m J' hJ'_anti hJ'_stab
    refine ⟨N₀, e₀, fun n hn x hx ↦ ?_⟩
    have hmap : (J' N₀).map (F m).subtype = J N₀ := by
      ext z
      simp [J', hFm_top]
    rw [← hmap, ← CN.map_subtype_phiIter_restrict (F m) (hF_stab m)] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hNe n hn hy

end OuterReduction

end CartierAction

end Ring

end PaperLib
