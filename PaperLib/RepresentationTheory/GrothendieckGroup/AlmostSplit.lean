/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.RingTheory.Length
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.Examples.CategoryTheory.Exact.AlmostSplit

import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.DualNumber.Basic

/-!
# Split-Grothendieck Defects and Auslander–Reiten Kernel Sequences

For an essentially small abelian category $\mathcal{C}$, the canonical comparison homomorphism
`TauCeti.AbelianK0.fromSplit C : SplitK0 C →+ AbelianK0 C` quotients the split Grothendieck group
by the alternating classes $\delta(S) = [X_1]_\oplus - [X_2]_\oplus + [X_3]_\oplus$ of all short
exact sequences $S : 0 \to X_1 \to X_2 \to X_3 \to 0$ in $\mathcal{C}$.

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module (in
namespace `PaperLib.RepresentationTheory.GrothendieckGroup`) establishes:

1. **Exact-group vanishing and kernel generation**: $\delta(S) = 0$ whenever $S$ splits,
   $\delta(S) \in \ker(q_{\mathcal{C}})$ for every short exact sequence $S$, and
   $\ker(q_{\mathcal{C}})$ is generated as an additive subgroup by all short-exact defects
   $\delta(S)$.
2. **Sharp splitness characterization over commutative Artinian rings**: when $\mathcal{C}$ is an
   $R$-linear abelian category over a commutative Artinian ring $R$ with finitely generated
   morphism modules, $\delta(S) = 0 \iff S$ splits; in particular, $\delta(S) \neq 0$ for every
   Auslander–Reiten (almost split) sequence.
3. **Explicit Auslander–Reiten witness over dual numbers**: over
   $A = k[\varepsilon]/(\varepsilon^2)$, the Auslander–Reiten sequence
   $S_0 : 0 \to k \xrightarrow{\cdot \varepsilon} A \to k \to 0$ has
   $\delta(S_0) = 2 [k]_\oplus - [A]_\oplus \neq 0$, generating the entire infinite cyclic kernel
   $\ker(q_{\mathrm{mod}\,A}) = \mathbb{Z} \cdot \delta(S_0) \simeq_+ \mathbb{Z}$.

## Main definitions

Inside `PaperLib.RepresentationTheory.GrothendieckGroup`:

* `splitK0Defect`: alternating split-Grothendieck defect `[X₁]_⊕ - [X₂]_⊕ + [X₃]_⊕` of a short
  complex in `TauCeti.SplitK0 C`.
* `homLengthSplitK0Invariant`: Hom-length additive invariant `X ↦ ℓ_R(Hom_C(Z, X))` in
  `TauCeti.SplitK0.AdditiveInvariant C ℤ`.
* `kerFromSplitDualNumberEquivInt`: canonical additive isomorphism
  `ker(AbelianK0.fromSplit (FGModuleCat (DualNumber k))) ≃+ ℤ`.

## Main results

Inside `PaperLib.RepresentationTheory.GrothendieckGroup`:

* `splitK0Defect_def`, `splitK0Defect_congr`, `splitK0Defect_eq_zero_of_splitting`,
  `fromSplit_splitK0Defect_of_shortExact`, `fromSplit_splitK0Defect_of_isAlmostSplit`,
  `ker_fromSplit_eq_closure_splitK0Defect`: invariance, split vanishing, exact-group annihilation,
  and kernel generation for `splitK0Defect`.
* `homLengthSplitK0Invariant_obj`, `splitK0Defect_eq_zero_iff_nonempty_splitting`,
  `splitK0Defect_ne_zero_of_shortExact_of_not_isSplitEpi`,
  `splitK0Defect_ne_zero_of_isAlmostSplit`: sharp splitness characterization and Auslander–Reiten
  non-vanishing over commutative Artinian rings.
* `splitK0Defect_zmod_four_residueSequence_ne_zero`,
  `splitK0Defect_dualNumber_residueSequence_eq`,
  `splitK0Defect_dualNumber_residueSequence_ne_zero`,
  `fromSplit_splitK0Defect_dualNumber_residueSequence`,
  `ker_fromSplit_dualNumber_eq_zmultiples`, `kerFromSplitDualNumberEquivInt_symm_apply`,
  `kerFromSplitDualNumberEquivInt_defect`: explicit non-vanishing witnesses over `ℤ/4ℤ` and
  `DualNumber k`, cyclic kernel generation, and canonical `ℤ`-equivalence evaluation formulas.

## References

* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras* (1995),
  Cambridge Studies in Advanced Mathematics 36, Chapters V and VI, ISBN 978-0-521-41134-9.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), Graduate
  Studies in Mathematics 145, Chapter II, Sections 5-7, ISBN 978-0-8218-9132-2.

## Tags

split Grothendieck group, abelian Grothendieck group, Auslander–Reiten sequence,
almost split sequence, Artinian ring, dual numbers
-/

public section

namespace PaperLib.RepresentationTheory.GrothendieckGroup

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ModuleCat.Algebra

universe w v u

/-! ### Split-Grothendieck Defects and Kernel Generation -/

section SplitK0Defect

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- The **split-Grothendieck defect** `[X₁]_⊕ - [X₂]_⊕ + [X₃]_⊕` of a short complex
`X₁ ⟶ X₂ ⟶ X₃` in `TauCeti.SplitK0 C`. -/
noncomputable def splitK0Defect (S : ShortComplex C) : SplitK0 C :=
  SplitK0.of S.X₁ - SplitK0.of S.X₂ + SplitK0.of S.X₃

/-- Definitional expansion of `PaperLib.RepresentationTheory.GrothendieckGroup.splitK0Defect`. -/
theorem splitK0Defect_def (S : ShortComplex C) :
    splitK0Defect S = SplitK0.of S.X₁ - SplitK0.of S.X₂ + SplitK0.of S.X₃ := (rfl)

/-- Isomorphic short complexes have equal split-Grothendieck defects. -/
theorem splitK0Defect_congr {S₁ S₂ : ShortComplex C} (e : S₁ ≅ S₂) :
    splitK0Defect S₁ = splitK0Defect S₂ := by
  have h₁ : SplitK0.of S₁.X₁ = SplitK0.of S₂.X₁ := SplitK0.of_congr (ShortComplex.π₁.mapIso e)
  have h₂ : SplitK0.of S₁.X₂ = SplitK0.of S₂.X₂ := SplitK0.of_congr (ShortComplex.π₂.mapIso e)
  have h₃ : SplitK0.of S₁.X₃ = SplitK0.of S₂.X₃ := SplitK0.of_congr (ShortComplex.π₃.mapIso e)
  rw [splitK0Defect_def, splitK0Defect_def, h₁, h₂, h₃]

end SplitK0Defect

section PreadditiveSplitting

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- Every split short complex has zero split-Grothendieck defect in `TauCeti.SplitK0 C`. -/
theorem splitK0Defect_eq_zero_of_splitting {S : ShortComplex C} (s : S.Splitting) :
    splitK0Defect S = 0 := by
  rw [splitK0Defect_def, SplitK0.of_congr s.isoBinaryBiproduct, SplitK0.of_biprod]
  abel

end PreadditiveSplitting

section AbelianKernel

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

/-- **Every short exact sequence lies in the kernel of `TauCeti.AbelianK0.fromSplit` via its
split-Grothendieck defect**: `AbelianK0.fromSplit C (splitK0Defect S) = 0`. -/
@[simp, grind =]
theorem fromSplit_splitK0Defect_of_shortExact {S : ShortComplex C} (hS : S.ShortExact) :
    AbelianK0.fromSplit C (splitK0Defect S) = 0 := by
  rw [splitK0Defect_def, map_add, map_sub, AbelianK0.fromSplit_of,
    AbelianK0.fromSplit_of, AbelianK0.fromSplit_of, AbelianK0.of_shortExact hS]
  abel

/-- **Every Auslander–Reiten (almost-split) sequence defines a kernel class of
`TauCeti.AbelianK0.fromSplit` in `TauCeti.SplitK0 C`.** -/
theorem fromSplit_splitK0Defect_of_isAlmostSplit {S : ShortComplex C} (hS : S.IsAlmostSplit) :
    AbelianK0.fromSplit C (splitK0Defect S) = 0 :=
  fromSplit_splitK0Defect_of_shortExact hS.shortExact

/-- **The kernel of `TauCeti.AbelianK0.fromSplit C` is generated as an additive subgroup by the
split-Grothendieck defects `splitK0Defect S` of all short exact sequences in `C`.** -/
theorem ker_fromSplit_eq_closure_splitK0Defect :
    (AbelianK0.fromSplit C).ker =
      AddSubgroup.closure
        {x : SplitK0 C | ∃ S : ShortComplex C, S.ShortExact ∧ x = splitK0Defect S} := by
  -- Step 1: Every short-exact defect lies in `ker(fromSplit C)`.
  let K := AddSubgroup.closure
    {x : SplitK0 C | ∃ S : ShortComplex C, S.ShortExact ∧ x = splitK0Defect S}
  have hle : K ≤ (AbelianK0.fromSplit C).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨S, hS, rfl⟩
    exact fromSplit_splitK0Defect_of_shortExact hS
  apply le_antisymm _ hle
  -- Step 2: Factor the quotient `SplitK0 C →+ SplitK0 C ⧸ K` through `AbelianK0 C`.
  let q : SplitK0 C →+ SplitK0 C ⧸ K := QuotientAddGroup.mk' K
  let a : AbelianK0.AdditiveInvariant C (SplitK0 C ⧸ K) :=
    { obj := fun X ↦ q (SplitK0.of X)
      map_shortExact := fun {S} hS ↦ by
        have hq0 : q (splitK0Defect S) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨S, hS, rfl⟩)
        rw [splitK0Defect_def, map_add, map_sub] at hq0
        calc
          q (SplitK0.of S.X₂)
              = q (SplitK0.of S.X₁) + q (SplitK0.of S.X₃) -
                  (q (SplitK0.of S.X₁) - q (SplitK0.of S.X₂) + q (SplitK0.of S.X₃)) := by abel
          _ = q (SplitK0.of S.X₁) + q (SplitK0.of S.X₃) := by rw [hq0, sub_zero] }
  have hcomp : (AbelianK0.lift a).comp (AbelianK0.fromSplit C) = q :=
    SplitK0.hom_ext fun X ↦ by simp [a]
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  have hqx : q x = 0 := by rw [← hcomp, AddMonoidHom.comp_apply, hx, map_zero]
  exact (QuotientAddGroup.eq_zero_iff x).mp hqx

end AbelianKernel

/-! ### Hom-Length Obstruction over Commutative Artinian Rings -/

section HomLengthObstruction

variable (R : Type*) [CommRing R] [IsArtinianRing R] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear R C] [∀ X Y : C, Module.Finite R (X ⟶ Y)]

private noncomputable def homBiprodLinearEquiv (Z X Y : C) :
    (Z ⟶ X ⊞ Y) ≃ₗ[R] (Z ⟶ X) × (Z ⟶ Y) where
  toLinearMap := (Linear.rightComp R Z biprod.fst).prod (Linear.rightComp R Z biprod.snd)
  invFun p := biprod.lift p.1 p.2
  left_inv f := biprod.hom_ext _ _ (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)

/-- In an `R`-linear Hom-finite abelian category `C` over a commutative Artinian ring `R`, the
finite `R`-module length `X ↦ ℓ_R(Hom_C(Z, X))` is a biproduct-additive isomorphism invariant on
`C`, descending via `TauCeti.SplitK0.lift` to `SplitK0 C →+ ℤ`. -/
noncomputable def homLengthSplitK0Invariant (Z : C) : SplitK0.AdditiveInvariant C ℤ where
  obj X := (ENat.toNat (Module.length R (Z ⟶ X)) : ℤ)
  map_iso {_ _} e := congrArg (fun n : ℕ∞ ↦ (ENat.toNat n : ℤ))
    (Linear.homCongr R (Iso.refl Z) e).length_eq
  map_biprod X Y := by
    have hlen := (homBiprodLinearEquiv R Z X Y).length_eq.trans
      (Module.length_prod R (Z ⟶ X) (Z ⟶ Y))
    have hnat : ENat.toNat (Module.length R (Z ⟶ X ⊞ Y)) =
        ENat.toNat (Module.length R (Z ⟶ X)) + ENat.toNat (Module.length R (Z ⟶ Y)) := by
      rw [hlen, ENat.toNat_add Module.length_ne_top Module.length_ne_top]
    exact_mod_cast hnat

/-- Object evaluation of
`PaperLib.RepresentationTheory.GrothendieckGroup.homLengthSplitK0Invariant R Z` at `X`. -/
@[simp, grind =]
theorem homLengthSplitK0Invariant_obj (Z X : C) :
    (homLengthSplitK0Invariant R Z).obj X = (ENat.toNat (Module.length R (Z ⟶ X)) : ℤ) := (rfl)

variable [EssentiallySmall.{w} C]

private lemma homLengthSplitK0Invariant_splitK0Defect_ne_zero_of_not_isSplitEpi
    {S : ShortComplex C} (hS : S.ShortExact) (hg : ¬ IsSplitEpi S.g) :
    SplitK0.lift (homLengthSplitK0Invariant R S.X₃) (splitK0Defect S) ≠ 0 := fun hval ↦ by
  -- Step 1: Expand the alternating Hom-length equation.
  rw [splitK0Defect_def, map_add, map_sub, SplitK0.lift_of, SplitK0.lift_of,
    SplitK0.lift_of, homLengthSplitK0Invariant_obj, homLengthSplitK0Invariant_obj,
    homLengthSplitK0Invariant_obj] at hval
  -- Step 2: Apply exactness of `Hom(S.X₃, -)` to compare `range g_*` and `Hom(S.X₃, S.X₃)`.
  let fStar : (S.X₃ ⟶ S.X₁) →ₗ[R] (S.X₃ ⟶ S.X₂) := Linear.rightComp R S.X₃ S.f
  let gStar : (S.X₃ ⟶ S.X₂) →ₗ[R] (S.X₃ ⟶ S.X₃) := Linear.rightComp R S.X₃ S.g
  have : Mono S.f := hS.mono_f
  have hf_inj : Function.Injective fStar := fun _ _ h12 ↦ (cancel_mono S.f).mp h12
  have hker : LinearMap.ker gStar = LinearMap.range fStar := by
    ext ψ
    simp only [LinearMap.mem_ker, LinearMap.mem_range, fStar, gStar, Linear.rightComp_apply]
    exact ⟨fun hψ ↦ hS.exact.lift' ψ hψ, fun ⟨φ, hφ⟩ ↦ by
      rw [← hφ, Category.assoc, S.zero, comp_zero]⟩
  have hexact := Module.length_eq_add_of_exact (LinearMap.ker gStar).subtype gStar.rangeRestrict
    (Submodule.subtype_injective _) gStar.surjective_rangeRestrict fun x ↦ by
      rw [Subtype.ext_iff, LinearMap.codRestrict_apply, ZeroMemClass.coe_zero,
        Submodule.coe_subtype, Subtype.range_coe]
      rfl
  have hker_len : Module.length R (LinearMap.ker gStar) = Module.length R (S.X₃ ⟶ S.X₁) := by
    rw [hker]
    exact (LinearEquiv.ofInjective fStar hf_inj).symm.length_eq
  rw [hker_len] at hexact
  -- Step 3: Finite length equality forces `range g_* = ⊤`, yielding a section of `S.g`.
  have h1 : Module.length R (S.X₃ ⟶ S.X₁) ≠ ⊤ := Module.length_ne_top
  have h2 : Module.length R (LinearMap.range gStar) ≠ ⊤ := Module.length_ne_top
  have h3 : Module.length R (S.X₃ ⟶ S.X₃) ≠ ⊤ := Module.length_ne_top
  have hnat := congrArg ENat.toNat hexact
  rw [ENat.toNat_add h1 h2] at hnat
  have hrg_eq : Module.length R (LinearMap.range gStar) = Module.length R (S.X₃ ⟶ S.X₃) := by
    rw [← ENat.natCast_toNat h2, ← ENat.natCast_toNat h3]
    congr 1
    omega
  have htop : LinearMap.range gStar = ⊤ := by
    by_contra hne
    exact (Submodule.length_lt hne).ne hrg_eq
  obtain ⟨σ, hσ⟩ : 𝟙 S.X₃ ∈ LinearMap.range gStar := htop ▸ Submodule.mem_top
  exact hg (IsSplitEpi.mk' ⟨σ, hσ⟩)

include R in
/-- **Sharp splitness characterization in Hom-finite `R`-linear abelian categories over commutative
Artinian rings**: for any short exact sequence `S`, `splitK0Defect S = 0` in `SplitK0 C` if and
only if `S` splits. -/
theorem splitK0Defect_eq_zero_iff_nonempty_splitting
    {S : ShortComplex C} (hS : S.ShortExact) :
    splitK0Defect S = 0 ↔ Nonempty S.Splitting := by
  refine ⟨fun hzero ↦ ?_, fun ⟨s⟩ ↦ splitK0Defect_eq_zero_of_splitting s⟩
  by_contra hns
  have hg : ¬ IsSplitEpi S.g := fun hg ↦ hns ⟨by
    have := hg
    exact ShortComplex.Splitting.ofExactOfSection S hS.exact (section_ S.g)
      (IsSplitEpi.id _) hS.mono_f⟩
  exact homLengthSplitK0Invariant_splitK0Defect_ne_zero_of_not_isSplitEpi R hS hg
    (by rw [hzero, map_zero])

include R in
/-- Non-vanishing of `splitK0Defect` for any short exact sequence whose epimorphism is non-split in
a Hom-finite `R`-linear abelian category over a commutative Artinian ring `R`. -/
theorem splitK0Defect_ne_zero_of_shortExact_of_not_isSplitEpi
    {S : ShortComplex C} (hS : S.ShortExact) (hg : ¬ IsSplitEpi S.g) :
    splitK0Defect S ≠ 0 := fun hzero ↦ by
  obtain ⟨s⟩ := (splitK0Defect_eq_zero_iff_nonempty_splitting R hS).mp hzero
  exact hg s.isSplitEpi_g

include R in
/-- **Every Auslander–Reiten sequence in a Hom-finite `R`-linear abelian category over a
commutative Artinian ring `R` has a nonzero class in `SplitK0 C`.** -/
theorem splitK0Defect_ne_zero_of_isAlmostSplit
    {S : ShortComplex C} (hS : S.IsAlmostSplit) : splitK0Defect S ≠ 0 :=
  splitK0Defect_ne_zero_of_shortExact_of_not_isSplitEpi R hS.shortExact
    hS.isRightAlmostSplit_g.not_isSplitEpi

end HomLengthObstruction

/-! ### Explicit Residue Sequences over `ℤ/4ℤ` and Dual Numbers -/

section ExplicitResidueSplitDefects

/-- Non-vanishing witness over the commutative Artinian local ring `ℤ/4ℤ`: the Auslander–Reiten
sequence `0 ⟶ ℤ/2ℤ ⟶ ℤ/4ℤ ⟶ ℤ/2ℤ ⟶ 0` in `FGModuleCat (ZMod (2 ^ 2))` has
`splitK0Defect ≠ 0`. -/
theorem splitK0Defect_zmod_four_residueSequence_ne_zero :
    splitK0Defect (residueSequence (ZMod.maximalIdeal_prime_pow_eq_span 2 2) (by decide)) ≠ 0 :=
  splitK0Defect_ne_zero_of_isAlmostSplit (ZMod (2 ^ 2)) (isAlmostSplit_zmod 2)

variable (k : Type u) [Field k]

/-- Explicit formula `δ(S₀) = 2 • [k]_⊕ - [k[ε]]_⊕` for the Auslander–Reiten sequence over
`DualNumber k`. -/
theorem splitK0Defect_dualNumber_residueSequence_eq :
    splitK0Defect (residueSequence (R := DualNumber k) DualNumber.maximalIdeal_eq_span_singleton_eps
      DualNumber.eps_mul_eps) =
      (2 : ℤ) • SplitK0.of (residueFG (DualNumber k)) -
        SplitK0.of (FGModuleCat.of (DualNumber k) (DualNumber k)) := by
  rw [splitK0Defect_def, two_zsmul]
  change SplitK0.of (residueFG (DualNumber k)) -
      SplitK0.of (FGModuleCat.of (DualNumber k) (DualNumber k)) +
      SplitK0.of (residueFG (DualNumber k)) = _
  abel

/-- **Non-vanishing witness over `DualNumber k`**: the non-split Auslander–Reiten short exact
sequence `0 ⟶ k ⟶ k[ε]/(ε²) ⟶ k ⟶ 0` in `FGModuleCat (DualNumber k)` has
`splitK0Defect ≠ 0` in `SplitK0 (FGModuleCat (DualNumber k))`. -/
theorem splitK0Defect_dualNumber_residueSequence_ne_zero :
    splitK0Defect (residueSequence (R := DualNumber k) DualNumber.maximalIdeal_eq_span_singleton_eps
      DualNumber.eps_mul_eps) ≠ 0 :=
  splitK0Defect_ne_zero_of_isAlmostSplit k (isAlmostSplit_dualNumber k)

/-- Meanwhile, `AbelianK0.fromSplit` annihilates the split-Grothendieck defect of
`0 ⟶ k ⟶ k[ε]/(ε²) ⟶ k ⟶ 0`, exhibiting a nontrivial element of
`ker(AbelianK0.fromSplit (FGModuleCat (DualNumber k)))`. -/
theorem fromSplit_splitK0Defect_dualNumber_residueSequence :
    AbelianK0.fromSplit (FGModuleCat.{u} (DualNumber k))
      (splitK0Defect (residueSequence (R := DualNumber k)
        DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps)) = 0 :=
  fromSplit_splitK0Defect_of_isAlmostSplit (isAlmostSplit_dualNumber k)

private lemma splitK0_of_eq_add_of_splitEpi {A : Type u} [Ring A] [IsNoetherianRing A]
    [IsArtinianRing A] {N Q : FGModuleCat.{u} A} [Nontrivial Q.obj]
    (ι : Q.obj →ₗ[A] N.obj) (π : N.obj →ₗ[A] Q.obj)
    (hπi : π ∘ₗ ι = LinearMap.id) :
    ∃ (K : Submodule A N.obj) (hK : Module.Finite A K),
      SplitK0.of N = SplitK0.of Q + SplitK0.of (@FGModuleCat.of A _ K _ _ hK) ∧
      ENat.toNat (Module.length A K) < ENat.toNat (Module.length A N.obj) := by
  let K : Submodule A N.obj := LinearMap.ker π
  have hK : Module.Finite A K := Module.IsNoetherian.finite A K
  let KFG : FGModuleCat.{u} A := @FGModuleCat.of A _ K _ _ hK
  have hcompl : IsCompl (LinearMap.range ι) K :=
    IsCompl.of_eq
      (by
        ext x
        simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_bot]
        refine ⟨fun ⟨⟨q, hq⟩, h0⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hq0 : π x = 0 := h0
          rw [← hq] at hq0
          have hq' : (π ∘ₗ ι) q = 0 := hq0
          rw [hπi, LinearMap.id_apply] at hq'
          rw [← hq, hq', map_zero]
        · subst h
          exact ⟨⟨0, map_zero _⟩, map_zero _⟩)
      (eq_top_iff.mpr fun x _ ↦ by
        have hx : x = ι (π x) + (x - ι (π x)) := (add_sub_cancel _ _).symm
        rw [hx]
        refine Submodule.add_mem_sup ⟨π x, rfl⟩ ?_
        change π (x - ι (π x)) = 0
        rw [map_sub, ← LinearMap.comp_apply, hπi, LinearMap.id_apply, sub_self])
  have hinj_ι : Function.Injective ι :=
    Function.HasLeftInverse.injective ⟨π, fun q ↦ LinearMap.congr_fun hπi q⟩
  let eSum : (Q.obj × K) ≃ₗ[A] N.obj :=
    ((LinearEquiv.ofInjective ι hinj_ι).prodCongr (LinearEquiv.refl A K)).trans
      (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have heq : SplitK0.of N = SplitK0.of Q + SplitK0.of KFG := by
    have eIso : (Q ⊞ KFG : FGModuleCat.{u} A) ≅ N :=
      (FGModuleCat.biprodIsoProd Q KFG).trans eSum.toFGModuleCatIso
    rw [← SplitK0.of_congr eIso, SplitK0.of_biprod]
  have hposQ : 0 < ENat.toNat (Module.length A Q.obj) := by
    have hne0 : Module.length A Q.obj ≠ 0 := by
      rw [ne_eq, Module.length_eq_zero_iff]
      exact not_subsingleton Q.obj
    exact Nat.pos_of_ne_zero fun hz ↦ hne0 <| by
      rw [← ENat.natCast_toNat Module.length_ne_top, hz, Nat.cast_zero]
  have hlenSum : ENat.toNat (Module.length A N.obj) =
      ENat.toNat (Module.length A Q.obj) + ENat.toNat (Module.length A K) := by
    have hl := eSum.symm.length_eq.trans (Module.length_prod A Q.obj K)
    rw [hl, ENat.toNat_add Module.length_ne_top Module.length_ne_top]
  exact ⟨K, hK, heq, by omega⟩

private lemma dualNumber_eq_algebraMap_add_smul_eps (a : DualNumber k) :
    a = algebraMap k (DualNumber k) a.fst + a.snd • (DualNumber.eps : DualNumber k) := by
  rw [← DualNumber.inr_eq_smul_eps]
  exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq a).symm

private lemma dualNumber_split_residue_summand {N : FGModuleCat.{u} (DualNumber k)}
    (hsub : Nontrivial N.obj) (heps : ∀ x : N.obj, (DualNumber.eps : DualNumber k) • x = 0) :
    ∃ (K : Submodule (DualNumber k) N.obj) (hK : Module.Finite (DualNumber k) K),
      SplitK0.of N = SplitK0.of (residueFG (DualNumber k)) +
        SplitK0.of (@FGModuleCat.of (DualNumber k) _ K _ _ hK) ∧
      ENat.toNat (Module.length (DualNumber k) K) <
        ENat.toNat (Module.length (DualNumber k) N.obj) := by
  let A := DualNumber k
  let _ : Module k N.obj := Module.restrictScalars k A N.obj
  have : IsScalarTower k A N.obj := IsScalarTower.restrictScalars k A N.obj
  obtain ⟨v, hv⟩ := exists_ne (0 : N.obj)
  obtain ⟨r₀, hr₀⟩ := Module.Projective.exists_dual_eq_one k hv
  let ιk : (residueFG A).obj →ₗ[A] N.obj :=
    Submodule.liftQ (IsLocalRing.maximalIdeal A)
      (LinearMap.toSpanSingleton A N.obj v)
      (by
        rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_singleton_le_iff_mem]
        exact LinearMap.mem_ker.mpr (heps v))
  let πk : N.obj →ₗ[A] (residueFG A).obj :=
    { toFun := fun x ↦ Submodule.Quotient.mk (algebraMap k A (r₀ x))
      map_add' := fun x y ↦ by rw [map_add, map_add, Submodule.Quotient.mk_add]
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply]
        have ha := dualNumber_eq_algebraMap_add_smul_eps k a
        have hax : a • x = a.fst • x := by
          conv_lhs => rw [ha]
          rw [add_smul, algebraMap_smul A a.fst, smul_assoc, heps x, smul_zero, add_zero]
        rw [hax, r₀.map_smul, smul_eq_mul, map_mul]
        change Submodule.Quotient.mk (algebraMap k A a.fst * algebraMap k A (r₀ x)) =
          a • Submodule.Quotient.mk (algebraMap k A (r₀ x))
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
        apply (Submodule.Quotient.eq _).mpr
        rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.mem_span_singleton]
        let a₁ : k := a.fst
        let a₂ : k := a.snd
        have ha' : a = algebraMap k A a₁ + a₂ • (DualNumber.eps : A) := ha
        refine ⟨-(algebraMap k A a₂ * algebraMap k A (r₀ x)), ?_⟩
        change algebraMap k A a₁ * algebraMap k A (r₀ x) - a * algebraMap k A (r₀ x) =
          (DualNumber.eps : A) * -(algebraMap k A a₂ * algebraMap k A (r₀ x))
        rw [ha', Algebra.smul_def]
        ring }
  have hπi : πk ∘ₗ ιk = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext_ring
    have hi1 : ιk (Submodule.Quotient.mk 1) = v := one_smul A v
    change πk (ιk (Submodule.Quotient.mk 1)) = Submodule.Quotient.mk 1
    rw [hi1]
    change Submodule.Quotient.mk (algebraMap k A (r₀ v)) = Submodule.Quotient.mk 1
    rw [hr₀, map_one]
  have : Nontrivial (residueFG A).obj :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  exact splitK0_of_eq_add_of_splitEpi ιk πk hπi

private lemma dualNumber_split_free_summand {N : FGModuleCat.{u} (DualNumber k)} {v : N.obj}
    (hv : (DualNumber.eps : DualNumber k) • v ≠ 0) :
    ∃ (K : Submodule (DualNumber k) N.obj) (hK : Module.Finite (DualNumber k) K),
      SplitK0.of N = SplitK0.of (FGModuleCat.of (DualNumber k) (DualNumber k)) +
        SplitK0.of (@FGModuleCat.of (DualNumber k) _ K _ _ hK) ∧
      ENat.toNat (Module.length (DualNumber k) K) <
        ENat.toNat (Module.length (DualNumber k) N.obj) := by
  let A := DualNumber k
  let _ : Module k N.obj := Module.restrictScalars k A N.obj
  have : IsScalarTower k A N.obj := IsScalarTower.restrictScalars k A N.obj
  obtain ⟨r₀, hr₀⟩ := Module.Projective.exists_dual_eq_one k hv
  let ιA : (FGModuleCat.of A A).obj →ₗ[A] N.obj := LinearMap.toSpanSingleton A N.obj v
  let πA : N.obj →ₗ[A] (FGModuleCat.of A A).obj :=
    { toFun := fun x ↦ algebraMap k A (r₀ ((DualNumber.eps : A) • x)) +
        r₀ (x - r₀ ((DualNumber.eps : A) • x) • v) • (DualNumber.eps : A)
      map_add' := fun x y ↦ by
        simp only [smul_add, map_add, add_smul]
        have hsub : x + y - (r₀ ((DualNumber.eps : A) • x) • v +
            r₀ ((DualNumber.eps : A) • y) • v) =
            (x - r₀ ((DualNumber.eps : A) • x) • v) +
            (y - r₀ ((DualNumber.eps : A) • y) • v) := by abel
        rw [hsub, map_add, add_smul]
        abel
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply]
        have ha := dualNumber_eq_algebraMap_add_smul_eps k a
        have h1 : (DualNumber.eps : A) • (a • x) = a.fst • ((DualNumber.eps : A) • x) := by
          conv_lhs => rw [ha]
          rw [add_smul, smul_add, ← mul_smul, mul_comm (DualNumber.eps : A), mul_smul,
            algebraMap_smul A a.fst, Algebra.smul_def, ← mul_smul, mul_left_comm,
            DualNumber.eps_mul_eps, mul_zero, zero_smul, add_zero]
        rw [h1, r₀.map_smul, smul_eq_mul]
        have hax : a • x = a.fst • x + a.snd • ((DualNumber.eps : A) • x) := by
          conv_lhs => rw [ha]
          rw [add_smul, algebraMap_smul A a.fst, smul_assoc]
        rw [hax]
        have hsub : a.fst • x + a.snd • ((DualNumber.eps : A) • x) -
            (a.fst * r₀ ((DualNumber.eps : A) • x)) • v =
            a.fst • (x - r₀ ((DualNumber.eps : A) • x) • v) +
              a.snd • ((DualNumber.eps : A) • x) := by
          rw [mul_smul, smul_sub]
          abel
        rw [hsub, map_add, r₀.map_smul, r₀.map_smul, smul_eq_mul, smul_eq_mul]
        conv_rhs => rw [ha]
        change algebraMap k A (a.fst * r₀ ((DualNumber.eps : A) • x)) +
            (a.fst * r₀ (x - r₀ ((DualNumber.eps : A) • x) • v) +
              a.snd * r₀ ((DualNumber.eps : A) • x)) • (DualNumber.eps : A) =
          (algebraMap k A a.fst + a.snd • (DualNumber.eps : A)) *
            (algebraMap k A (r₀ ((DualNumber.eps : A) • x)) +
              r₀ (x - r₀ ((DualNumber.eps : A) • x) • v) • (DualNumber.eps : A))
        rw [map_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
        simp only [map_add, map_mul]
        linear_combination
          -(algebraMap k A a.snd *
            algebraMap k A (r₀ (x - r₀ ((DualNumber.eps : A) • x) • v)) *
            (DualNumber.eps_mul_eps (R := k))) }
  have hπi : πA ∘ₗ ιA = LinearMap.id := by
    apply LinearMap.ext_ring
    have hi1 : ιA 1 = v := one_smul A v
    change πA (ιA 1) = 1
    rw [hi1]
    change algebraMap k A (r₀ ((DualNumber.eps : A) • v)) +
      r₀ (v - r₀ ((DualNumber.eps : A) • v) • v) • (DualNumber.eps : A) = 1
    rw [hr₀, map_one, one_smul, sub_self, map_zero, zero_smul, add_zero]
  have : Nontrivial (FGModuleCat.of A A).obj := inferInstanceAs (Nontrivial A)
  exact splitK0_of_eq_add_of_splitEpi ιA πA hπi

private lemma dualNumber_fgModule_splitK0_eq {M : FGModuleCat.{u} (DualNumber k)} :
    ∃ a b : ℤ,
      SplitK0.of M =
        a • SplitK0.of (residueFG (DualNumber k)) +
          b • SplitK0.of (FGModuleCat.of (DualNumber k) (DualNumber k)) := by
  classical
  let A := DualNumber k
  have of_subsingleton : ∀ (N : FGModuleCat.{u} A), Subsingleton N.obj →
      ∃ a b : ℤ,
        SplitK0.of N = a • SplitK0.of (residueFG A) + b • SplitK0.of (FGModuleCat.of A A) :=
    fun N _ ↦
      ⟨0, 0, by
        have hzero : IsZero N := IsZero.of_full_of_faithful_of_isZero
          (ModuleCat.isFG A).ι N (ModuleCat.isZero_of_subsingleton N.obj)
        rw [SplitK0.of_eq_zero_of_isZero hzero, zero_smul, zero_smul, add_zero]⟩
  suffices ∀ (n : ℕ) (N : FGModuleCat.{u} A),
      ENat.toNat (Module.length A N.obj) ≤ n →
      ∃ a b : ℤ,
        SplitK0.of N =
          a • SplitK0.of (residueFG A) + b • SplitK0.of (FGModuleCat.of A A) by
    exact this (ENat.toNat (Module.length A M.obj)) M le_rfl
  intro n
  induction n with
  | zero =>
    intro N hN
    have h0 : ENat.toNat (Module.length A N.obj) = 0 := Nat.eq_zero_of_le_zero hN
    have hlen0 : Module.length A N.obj = 0 := by
      rw [← ENat.natCast_toNat Module.length_ne_top, h0, Nat.cast_zero]
    exact of_subsingleton N (Module.length_eq_zero_iff.mp hlen0)
  | succ n ih =>
    intro N hN
    by_cases hsub : Subsingleton N.obj
    · exact of_subsingleton N hsub
    · rw [not_subsingleton_iff_nontrivial] at hsub
      by_cases heps : ∀ x : N.obj, (DualNumber.eps : A) • x = 0
      · obtain ⟨K, hK, hsplit, hlt⟩ := dualNumber_split_residue_summand k hsub heps
        have hltA : ENat.toNat (Module.length A K) < ENat.toNat (Module.length A N.obj) := hlt
        obtain ⟨a, b, hab⟩ := ih (@FGModuleCat.of A _ K _ _ hK) (by
          change ENat.toNat (Module.length A K) ≤ n; omega)
        refine ⟨a + 1, b, ?_⟩
        rw [hsplit, hab, add_smul, one_smul]
        abel
      · push Not at heps
        obtain ⟨v, hv⟩ := heps
        obtain ⟨K, hK, hsplit, hlt⟩ := dualNumber_split_free_summand k hv
        have hltA : ENat.toNat (Module.length A K) < ENat.toNat (Module.length A N.obj) := hlt
        obtain ⟨a, b, hab⟩ := ih (@FGModuleCat.of A _ K _ _ hK) (by
          change ENat.toNat (Module.length A K) ≤ n; omega)
        refine ⟨a, b + 1, ?_⟩
        rw [hsplit, hab, add_smul, one_smul]
        abel

/-- **Generation of `ker(AbelianK0.fromSplit)` over `DualNumber k`**: the Auslander–Reiten defect
`δ(S₀) = 2 [k]_⊕ - [k[ε]]_⊕` generates the entire kernel of
`AbelianK0.fromSplit (FGModuleCat (DualNumber k))` as an infinite cyclic subgroup. -/
theorem ker_fromSplit_dualNumber_eq_zmultiples :
    (AbelianK0.fromSplit (FGModuleCat.{u} (DualNumber k))).ker =
      AddSubgroup.zmultiples
        (splitK0Defect (residueSequence (R := DualNumber k)
          DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps)) := by
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr
    (fromSplit_splitK0Defect_dualNumber_residueSequence k))
  -- Step 1: Span `SplitK0 (FGModuleCat (DualNumber k))` over `ℤ` by `[k]_⊕` and `[A]_⊕`.
  have hspan : ∀ x : SplitK0 (FGModuleCat.{u} (DualNumber k)),
      ∃ a b : ℤ,
        x = a • SplitK0.of (residueFG (DualNumber k)) +
          b • SplitK0.of (FGModuleCat.of (DualNumber k) (DualNumber k)) := by
    intro x
    obtain ⟨X, Y, rfl⟩ := SplitK0.exists_eq_sub x
    obtain ⟨a₁, b₁, h₁⟩ := dualNumber_fgModule_splitK0_eq (k := k) (M := X)
    obtain ⟨a₂, b₂, h₂⟩ := dualNumber_fgModule_splitK0_eq (k := k) (M := Y)
    refine ⟨a₁ - a₂, b₁ - b₂, ?_⟩
    rw [h₁, h₂, sub_smul, sub_smul]
    abel
  -- Step 2: Pull the exact length homomorphism back along `AbelianK0.fromSplit`.
  let lenInv : AbelianK0.AdditiveInvariant (FGModuleCat.{u} (DualNumber k)) ℤ :=
    { obj := fun M ↦ (ENat.toNat (Module.length (DualNumber k) M.obj) : ℤ)
      map_shortExact := fun {S} hS ↦ by
        have hmod := hS.map_of_exact
          (forget₂ (FGModuleCat.{u} (DualNumber k)) (ModuleCat.{u} (DualNumber k)))
        have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hmod.exact
        have hlen := Module.length_eq_add_of_exact S.f.hom.hom S.g.hom.hom
          hmod.moduleCat_injective_f hmod.moduleCat_surjective_g hexact
        have hnat : ENat.toNat (Module.length (DualNumber k) S.X₂.obj) =
            ENat.toNat (Module.length (DualNumber k) S.X₁.obj) +
              ENat.toNat (Module.length (DualNumber k) S.X₃.obj) := by
          rw [hlen, ENat.toNat_add Module.length_ne_top Module.length_ne_top]
        exact_mod_cast hnat }
  let lenHom : SplitK0 (FGModuleCat.{u} (DualNumber k)) →+ ℤ :=
    (AbelianK0.lift lenInv).comp (AbelianK0.fromSplit (FGModuleCat.{u} (DualNumber k)))
  have hlen_res : lenHom (SplitK0.of (residueFG (DualNumber k))) = 1 := by
    have : IsSimpleModule (DualNumber k) (residueFG (DualNumber k)).obj :=
      isSimpleModule_iff_isCoatom.mpr Ideal.IsMaximal.out
    simp only [lenHom, AddMonoidHom.comp_apply, AbelianK0.fromSplit_of, AbelianK0.lift_of, lenInv,
      Module.length_eq_one_iff.mpr inferInstance, ENat.toNat_one, Nat.cast_one]
  have hlen_A : lenHom (SplitK0.of (FGModuleCat.of (DualNumber k) (DualNumber k))) = 2 := by
    have h0 : lenHom (splitK0Defect (residueSequence (R := DualNumber k)
        DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps)) = 0 := by
      simp only [lenHom, AddMonoidHom.comp_apply,
        fromSplit_splitK0Defect_dualNumber_residueSequence, map_zero]
    rw [splitK0Defect_dualNumber_residueSequence_eq, map_sub, map_zsmul, hlen_res,
      smul_eq_mul, mul_one] at h0
    omega
  -- Step 3: Conclude every kernel element has coordinates `(-2b, b) = -b • δ(S₀)`.
  intro x hx
  obtain ⟨a, b, rfl⟩ := hspan x
  have hdx : lenHom (a • SplitK0.of (residueFG (DualNumber k)) +
      b • SplitK0.of (FGModuleCat.of (DualNumber k) (DualNumber k))) = 0 := by
    simp only [lenHom, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hx, map_zero]
  rw [map_add, map_zsmul, map_zsmul, hlen_res, hlen_A, smul_eq_mul, smul_eq_mul, mul_one] at hdx
  have ha : a = (-b) * 2 := by omega
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨-b, ?_⟩
  rw [splitK0Defect_dualNumber_residueSequence_eq, ha, mul_smul, smul_sub, neg_smul, neg_smul,
    sub_neg_eq_add]

/-- **Canonical isomorphism `ker(AbelianK0.fromSplit (FGModuleCat (DualNumber k))) ≃+ ℤ`** sending
the Auslander–Reiten defect `δ(S₀)` to `1`. -/
noncomputable def kerFromSplitDualNumberEquivInt :
    (AbelianK0.fromSplit (FGModuleCat.{u} (DualNumber k))).ker ≃+ ℤ := by
  let S₀ := residueSequence (R := DualNumber k) DualNumber.maximalIdeal_eq_span_singleton_eps
    DualNumber.eps_mul_eps
  let δ := splitK0Defect S₀
  let hlen := SplitK0.lift (homLengthSplitK0Invariant k S₀.X₃)
  have hδ_ne : hlen δ ≠ 0 :=
    homLengthSplitK0Invariant_splitK0Defect_ne_zero_of_not_isSplitEpi k
      (isAlmostSplit_dualNumber k).shortExact
      (isAlmostSplit_dualNumber k).isRightAlmostSplit_g.not_isSplitEpi
  let δker : (AbelianK0.fromSplit (FGModuleCat.{u} (DualNumber k))).ker :=
    ⟨δ, fromSplit_splitK0Defect_dualNumber_residueSequence k⟩
  let φ : ℤ →+ (AbelianK0.fromSplit (FGModuleCat.{u} (DualNumber k))).ker :=
    { toFun := fun m ↦ m • δker
      map_zero' := zero_smul ℤ δker
      map_add' := fun a b ↦ add_zsmul δker a b }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    have hm' : m • δ = 0 := congrArg Subtype.val hm
    have h0 : m * hlen δ = 0 := by
      simpa only [map_zsmul, smul_eq_mul, map_zero] using congrArg hlen hm'
    exact (mul_eq_zero.mp h0).resolve_right hδ_ne
  have hφ_surj : Function.Surjective φ := by
    intro y
    have hy : y.1 ∈ AddSubgroup.zmultiples δ := by
      rw [← ker_fromSplit_dualNumber_eq_zmultiples k]
      exact y.2
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact ⟨m, Subtype.ext hm⟩
  exact (AddEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm

/-- Inverse action of
`PaperLib.RepresentationTheory.GrothendieckGroup.kerFromSplitDualNumberEquivInt` sending
`m : ℤ` to the `m`-multiple of the dual-number residue-sequence defect. -/
@[simp, grind =]
theorem kerFromSplitDualNumberEquivInt_symm_apply (m : ℤ) :
    ((kerFromSplitDualNumberEquivInt k).symm m).1 =
      m • splitK0Defect (residueSequence (R := DualNumber k)
        DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps) := (rfl)

/-- `PaperLib.RepresentationTheory.GrothendieckGroup.kerFromSplitDualNumberEquivInt` sends the
dual-number residue-sequence defect to `1`. -/
@[simp, grind =]
theorem kerFromSplitDualNumberEquivInt_defect :
    kerFromSplitDualNumberEquivInt k
      ⟨splitK0Defect (residueSequence (R := DualNumber k)
          DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps),
        fromSplit_splitK0Defect_dualNumber_residueSequence k⟩ = 1 := by
  apply (kerFromSplitDualNumberEquivInt k).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [kerFromSplitDualNumberEquivInt_symm_apply, one_smul]

end ExplicitResidueSplitDefects

end PaperLib.RepresentationTheory.GrothendieckGroup
