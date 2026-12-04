/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Group.Defs
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
public import TauCeti.Algebra.Category.ModuleCat.Tower.Milnor.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler
public import TauCeti.Algebra.Category.ModuleCat.Tower.Padic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Countable.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Span
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.Topology.Compactness.InverseSystem

/-!
# Inverse Systems, Derived Limits `lim¹`, and the Milnor Exact Sequence

This module develops foundational results on inverse systems (towers) of modules and abelian
groups, their inverse limits `lim` and first derived limits `lim¹`, vanishing criteria for `lim¹`,
an explicit uncountable non-vanishing `lim¹` example, and the Milnor exact sequence for towers of
cochain complexes, building directly on `TauCeti.ModuleTower` and `TauCeti.ComplexTower` under
standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.JannsenCohomology.AbTower`, `mkModuleTower`, `mkAbTower`,
  `mkModuleTowerHom`: constructors for towers of modules, towers of abelian groups, and tower
  morphisms.
* `PaperLib.NumberTheory.JannsenCohomology.ShortExactTower`, `ShortExactTower.connecting`:
  short exact sequences of towers and their snake-lemma connecting map `lim H → lim¹ F`.
* `PaperLib.NumberTheory.JannsenCohomology.pPowIntTower`, `zModPowTower`, `constIntTower`,
  `pPowShortExactTower`: the `p^n ℤ` inclusion tower, the `ℤ / p^n ℤ` reduction tower, the
  constant `ℤ` tower, and the short exact sequence `0 → (p^n ℤ) → ℤ → (ℤ / p^n ℤ) → 0`.

## Main results

* `PaperLib.NumberTheory.JannsenCohomology.ShortExactTower.sixTermExact`,
  `ShortExactTower.limMap_surjective_of_isMittagLeffler`,
  `ShortExactTower.limShortExact_of_isMittagLeffler`:
  the six-term `lim`/`lim¹` exact sequence and Mittag-Leffler short exactness.
* `PaperLib.NumberTheory.JannsenCohomology.subsingleton_limOne_of_eventually_surjective`,
  `isMittagLeffler_of_finite`, `subsingleton_limOne_of_finite`,
  `shift_surjective_of_compact_t2`, `subsingleton_limOne_of_compact_t2`:
  vanishing criteria for `lim¹` under eventual surjectivity, finiteness, and compact Hausdorff
  topologies.
* `PaperLib.NumberTheory.JannsenCohomology.limOnePPowIntEquiv`,
  `nontrivial_limOne_pPowIntTower`, `not_isMittagLeffler_pPowIntTower`,
  `uncountable_padicInt`, `uncountable_limOne_pPowIntTower`:
  explicit identification `lim¹ (p^n ℤ) ≃+ ℤ_[p] ⧸ ℤ` and uncountability of `lim¹ (p^n ℤ)`.
* `PaperLib.NumberTheory.JannsenCohomology.milnorZeroEquiv`, `milnor_shortExact`,
  `milnorIsoOfIsMittagLeffler`, `milnorIsoOfFinite`:
  the Milnor exact sequence for towers of `ℕ`-indexed cochain complexes.
* `PaperLib.NumberTheory.JannsenCohomology.limZModPowTowerEquiv`,
  `subsingleton_limOne_zModPowTower`, `pPowShortExactTower_connecting_surjective`:
  identification `lim (ℤ / p^n ℤ) ≃+ ℤ_[p]` and surjectivity of the connecting map.

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. **12** (1962), 337–341.
* U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988), 207–245.
* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.JannsenCohomology

open CategoryTheory Opposite TauCeti

universe u v

/-! ## Section 1: Constructors for `ModuleTower` and `AbTower` -/

/-- A tower of abelian groups, modeled as a `ℤ`-module tower `ℕᵒᵖ ⥤ ModuleCat ℤ`. -/
abbrev AbTower := TauCeti.ModuleTower.{v} ℤ

/-- Construct a tower of `R`-modules from a sequence of modules `A n` and transition maps
`f n : A (n + 1) →ₗ[R] A n`. -/
@[expose]
def mkModuleTower (R : Type u) [Ring R] (A : ℕ → Type v) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (f : ∀ n, A (n + 1) →ₗ[R] A n) : TauCeti.ModuleTower.{v} R :=
  Functor.ofOpSequence (X := fun n ↦ ModuleCat.of R (A n)) fun n ↦ ModuleCat.ofHom (f n)

@[simp]
theorem mkModuleTower_obj (R : Type u) [Ring R] (A : ℕ → Type v) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (f : ∀ n, A (n + 1) →ₗ[R] A n) (n : ℕ) :
    (mkModuleTower R A f).obj (op n) = ModuleCat.of R (A n) :=
  rfl

@[simp]
theorem mkModuleTower_transition (R : Type u) [Ring R] (A : ℕ → Type v) [∀ n, AddCommGroup (A n)]
    [∀ n, Module R (A n)] (f : ∀ n, A (n + 1) →ₗ[R] A n) (n : ℕ) :
    (mkModuleTower R A f).transition n = f n := by
  simp only [mkModuleTower, ModuleTower.transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- Construct a tower of abelian groups from a sequence of abelian groups `A n` and transition
homomorphisms `f n : A (n + 1) →+ A n`. -/
@[expose]
def mkAbTower (A : ℕ → Type v) [∀ n, AddCommGroup (A n)] (f : ∀ n, A (n + 1) →+ A n) :
    AbTower.{v} :=
  mkModuleTower ℤ A fun n ↦ (f n).toIntLinearMap

@[simp]
theorem mkAbTower_obj (A : ℕ → Type v) [∀ n, AddCommGroup (A n)] (f : ∀ n, A (n + 1) →+ A n)
    (n : ℕ) : (mkAbTower A f).obj (op n) = ModuleCat.of ℤ (A n) :=
  rfl

@[simp]
theorem mkAbTower_transition (A : ℕ → Type v) [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A (n + 1) →+ A n) (n : ℕ) :
    (mkAbTower A f).transition n = (f n).toIntLinearMap :=
  mkModuleTower_transition ℤ A (fun k ↦ (f k).toIntLinearMap) n

/-- Construct a morphism of module towers from levelwise linear maps commuting with the single-step
transitions. -/
def mkModuleTowerHom {R : Type u} [Ring R] {F G : TauCeti.ModuleTower.{v} R}
    (φ : ∀ n, F.obj (op n) →ₗ[R] G.obj (op n))
    (hφ : ∀ n, φ n ∘ₗ F.transition n = G.transition n ∘ₗ φ (n + 1)) : F ⟶ G :=
  NatTrans.ofOpSequence (fun n ↦ ModuleCat.ofHom (φ n)) fun n ↦ by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      ← ModuleTower.transition_def, ← ModuleTower.transition_def]
    exact hφ n

@[simp]
theorem mkModuleTowerHom_app_hom {R : Type u} [Ring R] {F G : TauCeti.ModuleTower.{v} R}
    (φ : ∀ n, F.obj (op n) →ₗ[R] G.obj (op n))
    (hφ : ∀ n, φ n ∘ₗ F.transition n = G.transition n ∘ₗ φ (n + 1)) (n : ℕ) :
    ((mkModuleTowerHom φ hφ).app (op n)).hom = φ n := by
  simp [mkModuleTowerHom]

/-! ## Section 2: Short Exact Sequences of Towers and the Six-Term Exact Sequence -/

/-- A levelwise short exact sequence `0 → F → G → H → 0` of towers of `R`-modules. -/
structure ShortExactTower {R : Type u} [Ring R] (F G H : TauCeti.ModuleTower.{v} R) where
  /-- The levelwise injective morphism `F ⟶ G`. -/
  f : F ⟶ G
  /-- The levelwise surjective morphism `G ⟶ H`. -/
  g : G ⟶ H
  /-- Levelwise injectivity of `f`. -/
  hf : ∀ n, Function.Injective (f.app (op n)).hom
  /-- Levelwise exactness at `G`. -/
  hfg : ∀ n, Function.Exact (f.app (op n)).hom (g.app (op n)).hom
  /-- Levelwise surjectivity of `g`. -/
  hg : ∀ n, Function.Surjective (g.app (op n)).hom

namespace ShortExactTower

variable {R : Type u} [Ring R] {F G H : TauCeti.ModuleTower.{v} R} (S : ShortExactTower F G H)

/-- The connecting `R`-linear homomorphism `lim H → lim¹ F` associated to a short exact sequence
of towers. -/
def connecting : H.lim →ₗ[R] F.limOne :=
  ModuleTower.connecting S.f S.g S.hf S.hfg S.hg

/-- Explicit snake-lemma evaluation of the connecting homomorphism `lim H → lim¹ F`. -/
theorem connecting_apply (c : H.lim) (b : G.Product) (hb : ModuleTower.productMap S.g b = c)
    (a : F.Product) (ha : ModuleTower.productMap S.f a = G.shift b) :
    S.connecting c = Submodule.Quotient.mk a :=
  ModuleTower.connecting_apply S.f S.g S.hf S.hfg S.hg c b hb a ha

/-- The six-term exact sequence
`0 → lim F → lim G → lim H → lim¹ F → lim¹ G → lim¹ H → 0`
associated to a short exact sequence of towers. -/
theorem sixTermExact :
    Function.Injective (ModuleTower.limMap S.f) ∧
      Function.Exact (ModuleTower.limMap S.f) (ModuleTower.limMap S.g) ∧
      Function.Exact (ModuleTower.limMap S.g) S.connecting ∧
      Function.Exact S.connecting (ModuleTower.limOneMap S.f) ∧
      Function.Exact (ModuleTower.limOneMap S.f) (ModuleTower.limOneMap S.g) ∧
      Function.Surjective (ModuleTower.limOneMap S.g) :=
  ⟨ModuleTower.limMap_injective S.hf,
    ModuleTower.exact_limMap S.hf S.hfg,
    ModuleTower.exact_limMap_connecting S.f S.g S.hf S.hfg S.hg,
    ModuleTower.exact_connecting_limOneMap S.f S.g S.hf S.hfg S.hg,
    ModuleTower.exact_limOneMap S.hfg S.hg,
    ModuleTower.limOneMap_surjective S.hg⟩

/-- If the kernel tower `F` is Mittag-Leffler, then `lim G → lim H` is surjective. -/
theorem limMap_surjective_of_isMittagLeffler (hF : F.IsMittagLeffler) :
    Function.Surjective (ModuleTower.limMap S.g) := by
  have : Subsingleton F.limOne := F.subsingleton_limOne_of_isMittagLeffler hF
  exact ModuleTower.limMap_surjective_of_subsingleton_limOne S.hfg S.hg

/-- If the kernel tower `F` is Mittag-Leffler, then `0 → lim F → lim G → lim H → 0` is short
exact. -/
theorem limShortExact_of_isMittagLeffler (hF : F.IsMittagLeffler) :
    Function.Injective (ModuleTower.limMap S.f) ∧
      Function.Exact (ModuleTower.limMap S.f) (ModuleTower.limMap S.g) ∧
      Function.Surjective (ModuleTower.limMap S.g) :=
  ⟨ModuleTower.limMap_injective S.hf,
    ModuleTower.exact_limMap S.hf S.hfg,
    S.limMap_surjective_of_isMittagLeffler hF⟩

end ShortExactTower

/-! ## Section 3: Vanishing Criteria for `lim¹` -/

/-- If a tower of modules has eventually surjective transition maps, then its `lim¹` vanishes. -/
theorem subsingleton_limOne_of_eventually_surjective {R : Type u} [Ring R]
    (F : TauCeti.ModuleTower.{v} R)
    (h : ∃ N, ∀ n ≥ N, Function.Surjective (F.transition n)) : Subsingleton F.limOne := by
  obtain ⟨N, hN⟩ := h
  exact F.subsingleton_limOne_of_isMittagLeffler (F.isMittagLeffler_of_surjective_of_le N hN)

/-- Every tower of finite modules satisfies the Mittag-Leffler condition. -/
theorem isMittagLeffler_of_finite {R : Type u} [Ring R] (F : TauCeti.ModuleTower.{v} R)
    [∀ n, Finite (F.obj (op n))] : F.IsMittagLeffler := by
  have : ∀ n, IsArtinian R (F.obj (op n)) := fun _ ↦ isArtinian_of_finite
  exact F.isMittagLeffler_of_isArtinian

/-- Every tower of finite modules has vanishing `lim¹`. -/
theorem subsingleton_limOne_of_finite {R : Type u} [Ring R] (F : TauCeti.ModuleTower.{v} R)
    [∀ n, Finite (F.obj (op n))] : Subsingleton F.limOne :=
  F.subsingleton_limOne_of_isMittagLeffler (isMittagLeffler_of_finite F)

/-- For a tower of compact Hausdorff topological modules with continuous transitions, the shift
map `δ : ∏ₙ Aₙ → ∏ₙ Aₙ` is surjective. -/
theorem shift_surjective_of_compact_t2 {R : Type u} [Ring R] (F : TauCeti.ModuleTower.{v} R)
    [∀ n, TopologicalSpace (F.obj (op n))] [∀ n, CompactSpace (F.obj (op n))]
    [∀ n, T2Space (F.obj (op n))] [∀ n, IsTopologicalAddGroup (F.obj (op n))]
    (hcont : ∀ n, Continuous (F.transition n)) : Function.Surjective F.shift := by
  intro c
  let β : ∀ n, (F.obj (op (n + 1)) : Type v) → (F.obj (op n) : Type v) :=
    fun n y ↦ F.transition n y + c n
  have hβ : ∀ n, Continuous (β n) := fun n ↦ (hcont n).add continuous_const
  have : ∀ n, Nonempty (F.obj (op n)) := fun _ ↦ ⟨0⟩
  obtain ⟨s, hs⟩ :=
    TauCeti.exists_forall_map_succ_eq_of_compact_t2 (S := fun n ↦ (F.obj (op n) : Type v)) β hβ
  refine ⟨s, funext fun n ↦ ?_⟩
  rw [ModuleTower.shift_apply, ← hs n]
  exact add_sub_cancel_left (F.transition n (s (n + 1))) (c n)

/-- Every tower of compact Hausdorff topological modules with continuous transition maps has
vanishing `lim¹`. -/
theorem subsingleton_limOne_of_compact_t2 {R : Type u} [Ring R] (F : TauCeti.ModuleTower.{v} R)
    [∀ n, TopologicalSpace (F.obj (op n))] [∀ n, CompactSpace (F.obj (op n))]
    [∀ n, T2Space (F.obj (op n))] [∀ n, IsTopologicalAddGroup (F.obj (op n))]
    (hcont : ∀ n, Continuous (F.transition n)) : Subsingleton F.limOne :=
  F.subsingleton_limOne_iff.2 (shift_surjective_of_compact_t2 F hcont)

/-! ## Section 4: Explicit Uncountable Non-Vanishing Witness `lim¹ (p^n ℤ) ≃+ ℤ_[p] ⧸ ℤ` -/

/-- The `ℤ`-submodule `p^n ℤ ⊆ ℤ` generated by `(p : ℤ) ^ n`. -/
def pPowIntSubmodule (p n : ℕ) : Submodule ℤ ℤ :=
  Ideal.span {((p : ℤ) ^ n)}

private theorem pPowIntSubmodule_def (p n : ℕ) :
    pPowIntSubmodule p n = Ideal.span {((p : ℤ) ^ n)} := by
  rfl

@[simp]
theorem mem_pPowIntSubmodule_iff (p n : ℕ) (x : ℤ) :
    x ∈ pPowIntSubmodule p n ↔ (p : ℤ) ^ n ∣ x := by
  rw [pPowIntSubmodule_def, Ideal.mem_span_singleton]

/-- Inclusion `p^(n+1) ℤ ↪ p^n ℤ` as a `ℤ`-linear map. -/
def pPowIntIncl (p n : ℕ) : pPowIntSubmodule p (n + 1) →ₗ[ℤ] pPowIntSubmodule p n :=
  Submodule.inclusion fun x hx ↦ by
    rw [mem_pPowIntSubmodule_iff] at hx ⊢
    exact dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ n)) hx

@[simp]
theorem coe_pPowIntIncl_apply (p n : ℕ) (x : pPowIntSubmodule p (n + 1)) :
    ((pPowIntIncl p n x : pPowIntSubmodule p n) : ℤ) = (x : ℤ) := by
  rfl

/-- The inverse system `⋯ ↪ p^(n+1) ℤ ↪ p^n ℤ ↪ ⋯ ↪ p ℤ ↪ ℤ` of powers of `p` in `ℤ`. -/
@[expose]
def pPowIntTower (p : ℕ) : AbTower.{0} :=
  mkModuleTower ℤ (fun n ↦ pPowIntSubmodule p n) (pPowIntIncl p)

@[simp]
theorem pPowIntTower_obj (p n : ℕ) :
    (pPowIntTower p).obj (op n) = ModuleCat.of ℤ (pPowIntSubmodule p n) :=
  rfl

@[simp]
theorem pPowIntTower_transition (p n : ℕ) :
    (pPowIntTower p).transition n = pPowIntIncl p n :=
  mkModuleTower_transition ℤ (fun k ↦ pPowIntSubmodule p k) (pPowIntIncl p) n

/-- Levelwise `ℤ`-linear equivalence `ℤ ≃ₗ[ℤ] p^n ℤ` given by multiplication by `p^n`. -/
private def intEquivPPowIntSubmodule (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ℤ ≃ₗ[ℤ] pPowIntSubmodule p n :=
  LinearEquiv.ofBijective
    { toFun := fun y ↦ ⟨y * (p : ℤ) ^ n, (mem_pPowIntSubmodule_iff p n _).2 (dvd_mul_left _ _)⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y ((p : ℤ) ^ n))
      map_smul' := fun r x ↦ Subtype.ext (by simp [mul_assoc]) }
    ⟨fun x y hxy ↦ by
      have hp : ((p : ℤ) ^ n) ≠ 0 :=
        pow_ne_zero n (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      exact mul_right_cancel₀ hp (congrArg Subtype.val hxy),
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨q, hq⟩ := (mem_pPowIntSubmodule_iff p n x).1 hx
      refine ⟨q, Subtype.ext ?_⟩
      change q * (p : ℤ) ^ n = x
      rw [mul_comm, ← hq]⟩

/-- Isomorphism of towers `(p^n ℤ, ↪) ≅ (ℤ, × p)` sending `x ∈ p^n ℤ` to `x / p^n`. -/
def pPowIntTowerIsoMultiplicationTower (p : ℕ) [Fact p.Prime] :
    pPowIntTower p ≅ ModuleTower.multiplicationTower (p : ℤ) where
  hom := mkModuleTowerHom
    (fun n ↦ (intEquivPPowIntSubmodule p n).symm.toLinearMap)
    fun n ↦ by
      rw [pPowIntTower_transition, ModuleTower.multiplicationTower_transition]
      refine LinearMap.ext fun (x : pPowIntSubmodule p (n + 1)) ↦ ?_
      apply (intEquivPPowIntSubmodule p n).injective
      apply Subtype.ext
      have h1 : ((intEquivPPowIntSubmodule p n
          ((intEquivPPowIntSubmodule p n).symm (pPowIntIncl p n x))) : ℤ) = (x : ℤ) := by
        rw [LinearEquiv.apply_symm_apply, coe_pPowIntIncl_apply]
      have h2 : (((intEquivPPowIntSubmodule p (n + 1)).symm x : ℤ) * (p : ℤ)) * (p : ℤ) ^ n =
          (x : ℤ) := by
        have hx := congrArg Subtype.val
          ((intEquivPPowIntSubmodule p (n + 1)).apply_symm_apply x)
        change ((intEquivPPowIntSubmodule p (n + 1)).symm x : ℤ) * (p : ℤ) ^ (n + 1) = (x : ℤ)
          at hx
        rw [pow_succ', ← mul_assoc] at hx
        exact hx
      change ((intEquivPPowIntSubmodule p n
          ((intEquivPPowIntSubmodule p n).symm (pPowIntIncl p n x))) : ℤ) =
        (((intEquivPPowIntSubmodule p (n + 1)).symm x : ℤ) * (p : ℤ)) * (p : ℤ) ^ n
      exact h1.trans h2.symm
  inv := mkModuleTowerHom
    (fun n ↦ (intEquivPPowIntSubmodule p n).toLinearMap)
    fun n ↦ by
      rw [ModuleTower.multiplicationTower_transition, pPowIntTower_transition]
      refine LinearMap.ext fun (y : ℤ) ↦ Subtype.ext ?_
      change (y * (p : ℤ)) * (p : ℤ) ^ n = y * (p : ℤ) ^ (n + 1)
      rw [pow_succ', mul_assoc]
  hom_inv_id := by
    ext ⟨n⟩ x
    change (intEquivPPowIntSubmodule p n) ((intEquivPPowIntSubmodule p n).symm x) = x
    exact (intEquivPPowIntSubmodule p n).apply_symm_apply x
  inv_hom_id := by
    refine NatTrans.ext (funext fun ⟨n⟩ ↦ ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_)
    change (intEquivPPowIntSubmodule p n).symm ((intEquivPPowIntSubmodule p n) y) = y
    exact (intEquivPPowIntSubmodule p n).symm_apply_apply y

/-- Identification `lim¹ (p^n ℤ) ≃+ ℤ_[p] ⧸ ℤ`. -/
def limOnePPowIntEquiv (p : ℕ) [Fact p.Prime] :
    (pPowIntTower p).limOne ≃+ ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range :=
  (ModuleTower.limOneEquivOfIso (pPowIntTowerIsoMultiplicationTower p)).toAddEquiv.trans
    (ModuleTower.limOneMultiplicationTowerEquiv p)

/-- `lim¹ (p^n ℤ)` is nontrivial for every prime `p`. -/
theorem nontrivial_limOne_pPowIntTower (p : ℕ) [Fact p.Prime] :
    Nontrivial (pPowIntTower p).limOne :=
  (ModuleTower.limOneEquivOfIso (pPowIntTowerIsoMultiplicationTower p)).symm.injective.nontrivial

/-- The tower `(p^n ℤ)` fails the Mittag-Leffler condition for every prime `p`. -/
theorem not_isMittagLeffler_pPowIntTower (p : ℕ) [Fact p.Prime] :
    ¬(pPowIntTower p).IsMittagLeffler := fun h ↦
  let _ := nontrivial_limOne_pPowIntTower p
  not_subsingleton _ ((pPowIntTower p).subsingleton_limOne_of_isMittagLeffler h)

/-- Helper map `(ℕ → Bool) → ℤ_[p]` sending a binary sequence `b` to `∑' n, p^n · b(n)`. -/
private def binaryPadicSum (p : ℕ) [Fact p.Prime] (b : ℕ → Bool) : ℤ_[p] :=
  ∑' n, (p : ℤ_[p]) ^ n * if b n then (1 : ℤ_[p]) else 0

private theorem binaryPadicSum_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (binaryPadicSum p) := by
  classical
  intro b₁ b₂ hEq
  by_contra hne
  have hex : ∃ n, b₁ n ≠ b₂ n := Function.ne_iff.1 hne
  let N := Nat.find hex
  have hN : b₁ N ≠ b₂ N := Nat.find_spec hex
  have hlt : ∀ k < N, b₁ k = b₂ k := fun k hk ↦ not_not.1 (Nat.find_min hex hk)
  let d₁ : ℕ → ℤ_[p] := fun n ↦ if b₁ n then 1 else 0
  let d₂ : ℕ → ℤ_[p] := fun n ↦ if b₂ n then 1 else 0
  have hsum₁ : Summable fun n ↦ (p : ℤ_[p]) ^ n * d₁ n := PadicInt.summable_pow_mul d₁
  have hsum₂ : Summable fun n ↦ (p : ℤ_[p]) ^ n * d₂ n := PadicInt.summable_pow_mul d₂
  have hdiff : ∑' n, (p : ℤ_[p]) ^ n * (d₁ n - d₂ n) = 0 := by
    have hcongr : (fun n ↦ (p : ℤ_[p]) ^ n * (d₁ n - d₂ n)) =
        fun n ↦ (p : ℤ_[p]) ^ n * d₁ n - (p : ℤ_[p]) ^ n * d₂ n := by
      funext n; ring
    rw [hcongr, hsum₁.tsum_sub hsum₂]
    exact sub_eq_zero.2 hEq
  have hsumD : Summable fun n ↦ (p : ℤ_[p]) ^ n * (d₁ n - d₂ n) :=
    PadicInt.summable_pow_mul fun n ↦ d₁ n - d₂ n
  rw [← hsumD.sum_add_tsum_nat_add (N + 1), Finset.sum_range_succ] at hdiff
  have hzero_prefix : ∑ k ∈ Finset.range N, (p : ℤ_[p]) ^ k * (d₁ k - d₂ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : b₁ k = b₂ k := hlt k (Finset.mem_range.1 hk)
    simp [d₁, d₂, hkN]
  rw [hzero_prefix, zero_add] at hdiff
  have htail_eq : ∑' n, (p : ℤ_[p]) ^ (n + (N + 1)) * (d₁ (n + (N + 1)) - d₂ (n + (N + 1))) =
      (p : ℤ_[p]) ^ (N + 1) *
        ∑' n, (p : ℤ_[p]) ^ n * (d₁ (n + (N + 1)) - d₂ (n + (N + 1))) := by
    rw [← (PadicInt.summable_pow_mul fun n ↦ d₁ (n + (N + 1)) - d₂ (n + (N + 1))).tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [pow_add]; ring
  rw [htail_eq] at hdiff
  have hdvd_pow : (p : ℤ_[p]) ^ (N + 1) ∣ (p : ℤ_[p]) ^ N * (d₁ N - d₂ N) := by
    refine ⟨-(∑' n, (p : ℤ_[p]) ^ n * (d₁ (n + (N + 1)) - d₂ (n + (N + 1)))), ?_⟩
    linear_combination hdiff
  have hp_ne : (p : ℤ_[p]) ^ N ≠ 0 :=
    pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hdvd : (p : ℤ_[p]) ∣ d₁ N - d₂ N := by
    obtain ⟨q, hq⟩ := hdvd_pow
    refine ⟨q, mul_left_cancel₀ hp_ne ?_⟩
    rw [← mul_assoc, ← pow_succ, hq]
  have hunit : IsUnit (d₁ N - d₂ N) := by
    cases hb₁ : b₁ N <;> cases hb₂ : b₂ N
    · exact absurd (hb₁.trans hb₂.symm) hN
    · simp [d₁, d₂, hb₁, hb₂]
    · simp [d₁, d₂, hb₁, hb₂]
    · exact absurd (hb₁.trans hb₂.symm) hN
  exact (PadicInt.not_isUnit_iff_dvd.2 hdvd) hunit

/-- The ring of `p`-adic integers `ℤ_[p]` is uncountable for every prime `p`. -/
theorem uncountable_padicInt (p : ℕ) [Fact p.Prime] : Uncountable ℤ_[p] := by
  have hbool : Uncountable (ℕ → Bool) := by
    rw [← not_countable_iff]
    intro h
    obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := he fun k ↦ !(e k k)
    have hnn := congrFun hn n
    cases hval : e n n <;> simp [hval] at hnn
  exact (binaryPadicSum_injective p).uncountable

/-- `lim¹ (p^n ℤ)` is uncountable for every prime `p`. -/
theorem uncountable_limOne_pPowIntTower (p : ℕ) [Fact p.Prime] :
    Uncountable (pPowIntTower p).limOne := by
  have hun : Uncountable (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) := by
    rw [← not_countable_iff]
    intro hquot
    let H := (Int.castAddHom ℤ_[p]).range
    have hH : Countable H :=
      Set.countable_coe_iff.2 (Set.countable_range (Int.castAddHom ℤ_[p]))
    let φ : ℤ_[p] → (ℤ_[p] ⧸ H) × H := fun x ↦
      (QuotientAddGroup.mk x,
        ⟨x - Quotient.out (QuotientAddGroup.mk x : ℤ_[p] ⧸ H), by
          rw [← QuotientAddGroup.eq_iff_sub_mem]
          exact (Quotient.out_eq (QuotientAddGroup.mk x : ℤ_[p] ⧸ H)).symm⟩)
    have hφ : Function.Injective φ := fun x y hxy ↦ by
      have h1 : (QuotientAddGroup.mk x : ℤ_[p] ⧸ H) = QuotientAddGroup.mk y :=
        congrArg Prod.fst hxy
      have h2 : x - Quotient.out (QuotientAddGroup.mk x : ℤ_[p] ⧸ H) =
          y - Quotient.out (QuotientAddGroup.mk y : ℤ_[p] ⧸ H) :=
        congrArg (fun q ↦ (q.2 : ℤ_[p])) hxy
      rw [h1] at h2
      exact sub_left_inj.1 h2
    exact not_countable_iff.2 (uncountable_padicInt p) hφ.countable
  exact (limOnePPowIntEquiv p).symm.injective.uncountable

/-! ## Section 5: Abstract Milnor Exact Sequence for Cochain Complex Towers -/

section Milnor

variable {R : Type u} [Ring R] (C : TauCeti.ComplexTower.{v} R (ComplexShape.up ℕ))

/-- Every termwise Mittag-Leffler cochain complex tower has surjective termwise shift maps. -/
theorem shift_surjective_of_term_isMittagLeffler
    (hML : ∀ k, (C.term k).IsMittagLeffler) (k : ℕ) :
    Function.Surjective (C.term k).shift :=
  (C.term k).shift_surjective_of_isMittagLeffler (hML k)

/-- In degree `0`, the Milnor comparison map `H⁰(lim C) → lim H⁰(C)` is an `R`-linear
equivalence whenever every term tower has surjective shift map. -/
def milnorZeroEquiv (hshift : ∀ k, Function.Surjective (C.term k).shift) :
    C.limComplex.homology 0 ≃ₗ[R] (C.homology 0).lim :=
  LinearEquiv.ofBijective (C.homologyToLim 0)
    ⟨C.homologyToLim_injective_of_forall_not_rel fun i hi ↦ Nat.succ_ne_zero i hi,
      C.homologyToLim_surjective hshift 0⟩

@[simp]
theorem milnorZeroEquiv_apply (hshift : ∀ k, Function.Surjective (C.term k).shift)
    (x : C.limComplex.homology 0) :
    milnorZeroEquiv C hshift x = C.homologyToLim 0 x := by
  exact LinearEquiv.ofBijective_apply (C.homologyToLim 0) x

/-- **Milnor exact sequence**: for a tower of `ℕ`-indexed cochain complexes whose term towers have
surjective shift maps, there is a short exact sequence
`0 → lim¹ H^k(C) → H^{k+1}(lim C) → lim H^{k+1}(C) → 0` for every `k : ℕ`. -/
theorem milnor_shortExact (hshift : ∀ k, Function.Surjective (C.term k).shift) (k : ℕ) :
    Function.Injective
        (C.limOneToHomology hshift (show (ComplexShape.up ℕ).Rel k (k + 1) from rfl)) ∧
      Function.Exact
        (C.limOneToHomology hshift (show (ComplexShape.up ℕ).Rel k (k + 1) from rfl))
        (C.homologyToLim (k + 1)) ∧
      Function.Surjective (C.homologyToLim (k + 1)) :=
  ⟨C.limOneToHomology_injective hshift (show (ComplexShape.up ℕ).Rel k (k + 1) from rfl),
    C.exact_limOneToHomology_homologyToLim hshift
      (show (ComplexShape.up ℕ).Rel k (k + 1) from rfl),
    C.homologyToLim_surjective hshift (k + 1)⟩

/-- If `H^k(C)` satisfies the Mittag-Leffler condition, then
`H^{k+1}(lim C) ≃ₗ[R] lim H^{k+1}(C)`. -/
def milnorIsoOfIsMittagLeffler
    (hshift : ∀ j, Function.Surjective (C.term j).shift) (k : ℕ)
    (hH : (C.homology k).IsMittagLeffler) :
    C.limComplex.homology (k + 1) ≃ₗ[R] (C.homology (k + 1)).lim :=
  have : Subsingleton (C.homology k).limOne :=
    (C.homology k).subsingleton_limOne_of_isMittagLeffler hH
  LinearEquiv.ofBijective (C.homologyToLim (k + 1))
    (C.homologyToLim_bijective hshift (show (ComplexShape.up ℕ).Rel k (k + 1) from rfl))

@[simp]
theorem milnorIsoOfIsMittagLeffler_apply
    (hshift : ∀ j, Function.Surjective (C.term j).shift) (k : ℕ)
    (hH : (C.homology k).IsMittagLeffler) (x : C.limComplex.homology (k + 1)) :
    milnorIsoOfIsMittagLeffler C hshift k hH x = C.homologyToLim (k + 1) x := by
  simp only [milnorIsoOfIsMittagLeffler, LinearEquiv.ofBijective_apply]

/-- If each level `H^k(Cₙ)` is finite, then `H^{k+1}(lim C) ≃ₗ[R] lim H^{k+1}(C)`. -/
def milnorIsoOfFinite
    (hshift : ∀ j, Function.Surjective (C.term j).shift) (k : ℕ)
    [∀ n, Finite ((C.homology k).obj (op n))] :
    C.limComplex.homology (k + 1) ≃ₗ[R] (C.homology (k + 1)).lim :=
  milnorIsoOfIsMittagLeffler C hshift k (isMittagLeffler_of_finite (C.homology k))

@[simp]
theorem milnorIsoOfFinite_apply
    (hshift : ∀ j, Function.Surjective (C.term j).shift) (k : ℕ)
    [∀ n, Finite ((C.homology k).obj (op n))] (x : C.limComplex.homology (k + 1)) :
    milnorIsoOfFinite C hshift k x = C.homologyToLim (k + 1) x := by
  exact milnorIsoOfIsMittagLeffler_apply C hshift k
    (isMittagLeffler_of_finite (C.homology k)) x

end Milnor

/-! ## Section 6: Concrete Examples (`ZMod (p ^ n)` Tower and Short Exact Sequence) -/

/-- The finite surjective inverse system `⋯ → ℤ / p^(n+1) ℤ → ℤ / p^n ℤ → ⋯ → ℤ / ℤ`. -/
@[expose]
def zModPowTower (p : ℕ) : AbTower.{0} :=
  mkAbTower (fun n ↦ ZMod (p ^ n)) fun n ↦
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom

@[simp]
theorem zModPowTower_obj (p : ℕ) (n : ℕ) :
    (zModPowTower p).obj (op n) = ModuleCat.of ℤ (ZMod (p ^ n)) :=
  rfl

/-- The `n`-th transition map of `zModPowTower p` is the canonical reduction
`ZMod (p ^ (n + 1)) → ZMod (p ^ n)`. -/
theorem zModPowTower_transition (p : ℕ) (n : ℕ) :
    (zModPowTower p).transition n =
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom.toIntLinearMap :=
  mkAbTower_transition (fun k ↦ ZMod (p ^ k))
    (fun k ↦ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))).toAddMonoidHom) n

/-- Pointwise evaluation of the `n`-th transition map of `zModPowTower p`. -/
theorem zModPowTower_transition_apply (p : ℕ) (n : ℕ) (x : ZMod (p ^ (n + 1))) :
    (zModPowTower p).transition n x =
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  rw [zModPowTower_transition]
  rfl

/-- `lim¹ (ℤ / p^n ℤ)` vanishes since each term is finite. -/
theorem subsingleton_limOne_zModPowTower (p : ℕ) [Fact p.Prime] :
    Subsingleton (zModPowTower p).limOne := by
  have : ∀ n, NeZero (p ^ n) := fun n ↦ ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  have : ∀ n, Finite ((zModPowTower p).obj (op n)) := fun n ↦
    show Finite (ZMod (p ^ n)) from inferInstance
  exact subsingleton_limOne_of_finite (zModPowTower p)

/-- The canonical additive map `ℤ_[p] → lim (ℤ / p^n ℤ)` induced by the reductions `toZModPow`. -/
private def padicToLimZModPow (p : ℕ) [Fact p.Prime] :
    ℤ_[p] →ₗ[ℤ] (zModPowTower p).lim :=
  (zModPowTower p).limLift
    (fun n ↦ (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toIntLinearMap)
    fun n ↦ by
      rw [zModPowTower_transition]
      ext x
      change ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          (PadicInt.toZModPow (n + 1) x) = PadicInt.toZModPow n x
      rw [PadicInt.toZModPow_eq_natCast_appr, PadicInt.toZModPow_eq_natCast_appr, map_natCast]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (PadicInt.appr_modEq x (Nat.le_succ n))

private theorem coe_padicToLimZModPow_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    ((padicToLimZModPow p x : (zModPowTower p).Product) n : ZMod (p ^ n)) =
      PadicInt.toZModPow n x :=
  ModuleTower.coe_limLift_apply (F := zModPowTower p) _ _ x n

/-- Identification `lim (ℤ / p^n ℤ) ≃+ ℤ_[p]`. -/
def limZModPowTowerEquiv (p : ℕ) [Fact p.Prime] : (zModPowTower p).lim ≃+ ℤ_[p] :=
  (LinearEquiv.ofBijective (padicToLimZModPow p)
    ⟨fun x y hxy ↦ by
      have hsub : ∀ n, (p : ℤ_[p]) ^ n ∣ y - x := fun n ↦ by
        rw [← PadicInt.toZModPow_eq_iff_dvd_sub]
        have hn := congrArg (fun z : (zModPowTower p).lim ↦ (z : (zModPowTower p).Product) n) hxy
        rw [coe_padicToLimZModPow_apply, coe_padicToLimZModPow_apply] at hn
        exact hn
      have hzero : y - x = 0 := by
        by_contra hne
        have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 hne
        have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p]))
          (PadicInt.norm_p_lt_one (p := p))
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (‖y - x‖) hnorm_pos
        have hle : ‖y - x‖ ≤ ‖(p : ℤ_[p])‖ ^ N := by
          obtain ⟨q, hq⟩ := hsub N
          calc ‖y - x‖ = ‖(p : ℤ_[p]) ^ N‖ * ‖q‖ := by rw [hq, norm_mul]
            _ ≤ ‖(p : ℤ_[p]) ^ N‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q)
                (norm_nonneg _)
            _ = ‖(p : ℤ_[p])‖ ^ N := by rw [mul_one, norm_pow]
        have hlt : ‖(p : ℤ_[p])‖ ^ N < ‖y - x‖ := by
          simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (norm_nonneg _) N)] using hN N le_rfl
        linarith
      exact (sub_eq_zero.1 hzero).symm,
    fun a ↦ by
      have (n : ℕ) : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
      let c : ℕ → ℕ := fun n ↦ ((a : (zModPowTower p).Product) n).val
      have hc_mod (n : ℕ) : c (n + 1) % p ^ n = c n := by
        let b : ZMod (p ^ (n + 1)) := (a : (zModPowTower p).Product) (n + 1)
        have htr : ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b =
            (a : (zModPowTower p).Product) n := by
          rw [← zModPowTower_transition_apply]
          exact (zModPowTower p).transition_coe_lim_succ a n
        have hcast : ((c (n + 1) : ℕ) : ZMod (p ^ n)) = (a : (zModPowTower p).Product) n := by
          rw [← htr, ← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)))]
          exact congrArg (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)))
            (ZMod.natCast_zmod_val b)
        have hval := congrArg ZMod.val hcast
        simpa [ZMod.val_natCast, c] using hval
      have hc_le (n : ℕ) : c n ≤ c (n + 1) := by
        rw [← hc_mod n]
        exact Nat.mod_le _ _
      have hc_dvd (n : ℕ) : p ^ n ∣ c (n + 1) - c n := by
        have h := Nat.mod_add_div (c (n + 1)) (p ^ n)
        rw [hc_mod n] at h
        exact ⟨c (n + 1) / p ^ n, by omega⟩
      have hc0 : c 0 = 0 := by
        have hlt : c 0 < p ^ 0 := ZMod.val_lt _
        simp only [pow_zero] at hlt
        omega
      let d : ℕ → ℤ_[p] := fun n ↦ (((c (n + 1) - c n) / p ^ n : ℕ) : ℤ_[p])
      let x : ℤ_[p] := ∑' n, (p : ℤ_[p]) ^ n * d n
      have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, (p : ℤ_[p]) ^ n * d n = (c N : ℤ_[p]) := by
        induction N with
        | zero => simp [hc0]
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [d]
          norm_cast
          rw [Nat.mul_div_cancel' (hc_dvd N), Nat.add_sub_cancel' (hc_le N)]
      refine ⟨x, Subtype.ext <| funext fun N ↦ ?_⟩
      let aN : ZMod (p ^ N) := (a : (zModPowTower p).Product) N
      change ((padicToLimZModPow p x : (zModPowTower p).Product) N : ZMod (p ^ N)) = aN
      rw [coe_padicToLimZModPow_apply]
      have hdecomp : x = (c N : ℤ_[p]) +
          (p : ℤ_[p]) ^ N * ∑' n, (p : ℤ_[p]) ^ n * d (n + N) := by
        have hsum := (PadicInt.summable_pow_mul d).sum_add_tsum_nat_add N
        rw [hpartial N] at hsum
        change ∑' n, (p : ℤ_[p]) ^ n * d n = _
        rw [← hsum]
        congr 1
        rw [← (PadicInt.summable_pow_mul fun n ↦ d (n + N)).tsum_mul_left]
        exact tsum_congr fun n ↦ by rw [pow_add]; ring
      rw [hdecomp, map_add, map_natCast,
        (PadicInt.toZModPow_eq_zero_iff_dvd N _).2 (dvd_mul_right _ _), add_zero]
      exact ZMod.natCast_zmod_val aN⟩).toAddEquiv.symm

/-- The constant tower `⋯ →id ℤ →id ℤ` of integers. -/
@[expose]
def constIntTower : AbTower.{0} :=
  mkModuleTower ℤ (fun _ ↦ ℤ) fun _ ↦ LinearMap.id

@[simp]
theorem constIntTower_obj (n : ℕ) : constIntTower.obj (op n) = ModuleCat.of ℤ ℤ :=
  rfl

@[simp]
theorem constIntTower_transition (n : ℕ) : constIntTower.transition n = LinearMap.id :=
  mkModuleTower_transition ℤ (fun _ ↦ ℤ) (fun _ ↦ LinearMap.id) n

private def pPowInclTowerHom (p : ℕ) : pPowIntTower p ⟶ constIntTower :=
  mkModuleTowerHom (fun n ↦ (pPowIntSubmodule p n).subtype) fun n ↦ by
    rw [pPowIntTower_transition, constIntTower_transition]
    ext x
    rfl

private theorem pPowInclTowerHom_app (p n : ℕ) :
    ((pPowInclTowerHom p).app (op n)).hom = (pPowIntSubmodule p n).subtype :=
  mkModuleTowerHom_app_hom (F := pPowIntTower p) (G := constIntTower) _ _ n

private def intToZModPowTowerHom (p : ℕ) : constIntTower ⟶ zModPowTower p :=
  mkModuleTowerHom (fun n ↦ (Int.castRingHom (ZMod (p ^ n))).toAddMonoidHom.toIntLinearMap)
    fun n ↦ by
      rw [constIntTower_transition, zModPowTower_transition]
      refine LinearMap.ext fun (x : ℤ) ↦ ?_
      change (Int.castRingHom (ZMod (p ^ n))) x =
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
          ((Int.castRingHom (ZMod (p ^ (n + 1)))) x)
      simp

private theorem intToZModPowTowerHom_app (p n : ℕ) :
    ((intToZModPowTowerHom p).app (op n)).hom =
      (Int.castRingHom (ZMod (p ^ n))).toAddMonoidHom.toIntLinearMap :=
  mkModuleTowerHom_app_hom (F := constIntTower) (G := zModPowTower p) _ _ n

/-- The canonical levelwise short exact sequence of towers
`0 → p^n ℤ → ℤ → ℤ / p^n ℤ → 0`. -/
def pPowShortExactTower (p : ℕ) [Fact p.Prime] :
    ShortExactTower (pPowIntTower p) constIntTower (zModPowTower p) where
  f := pPowInclTowerHom p
  g := intToZModPowTowerHom p
  hf n := by
    rw [pPowInclTowerHom_app]
    exact Submodule.injective_subtype _
  hfg n := by
    rw [pPowInclTowerHom_app, intToZModPowTowerHom_app]
    intro (x : ℤ)
    change (x : ZMod (p ^ n)) = 0 ↔ x ∈ Set.range ((pPowIntSubmodule p n).subtype)
    simp only [Set.mem_range, Submodule.coe_subtype, Subtype.exists, mem_pPowIntSubmodule_iff,
      exists_prop, exists_eq_right, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  hg n := by
    rw [intToZModPowTowerHom_app]
    intro (y : ZMod (p ^ n))
    exact ⟨(y.val : ℤ), by change ((y.val : ℤ) : ZMod (p ^ n)) = y; simp⟩

/-- In the short exact sequence `0 → (p^n ℤ) → ℤ → (ℤ / p^n ℤ) → 0`, the connecting map
`lim (ℤ / p^n ℤ) → lim¹ (p^n ℤ)` is surjective. -/
theorem pPowShortExactTower_connecting_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (pPowShortExactTower p).connecting := by
  have hsub : Subsingleton constIntTower.limOne :=
    constIntTower.subsingleton_limOne_of_surjective fun n ↦ by
      rw [constIntTower_transition]
      exact Function.surjective_id
  intro y
  exact ((pPowShortExactTower p).sixTermExact.2.2.2.1 y).1 (Subsingleton.elim _ _)

end PaperLib.NumberTheory.JannsenCohomology
