/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Blowup.Pullback
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform
public import TauCeti.AlgebraicGeometry.Blowup.UniversalProperty
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.RingTheory.Ideal.AffineBlowup

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict-Transform Strata Blowup Towers & Affine Fiber-Power Node Algebras $A_m(R)$

Over an arbitrary commutative ring `R` (with zero characteristic or Noetherian restrictions,
including $p = 2, 3$ and `AwayLevel L`), this module provides the algebraic and scheme-theoretic
foundations for Scholl's canonical iterated blowup resolution:

1. **Scheme-Theoretic Strict Transforms & Iterated Strata Blowup Tower**
   (`strictTransformIdeal`, `comap_strictTransformIdeal_of_flat`, `StrataTowerState`,
   `strataTower`, `iteratedStrataResolution`, `strataTowerFromFlatLift`,
   `strataTowerFlatBaseChange`, `strataTower_iso_of_inactive_eq_top`):
   Defines the canonical strict transform ideal sheaf `(I.blowupMap K.subschemeι).ker`, proves
   exact flat base change, builds the canonical iterated projective blowup tower along $d$-fold
   strata in decreasing codimension $d = m, \dots, 2$, and establishes both flat base change and
   inactive-factor restriction isomorphisms.
2. **Local Fiber-Power Node Singularity Algebra $A_m(R)$ & $B_m$-Symmetry**
   (`AffineNodeAlgebra`, `nodeCoord`, `nodeU`, `nodeV`, `nodeParam`, `affineNodeAlgebraOneEquiv`,
   `affineNodeSignPermEquiv`, `nodeStratumIdeal`, `nodeCenterIdeal`, `nodeFactorIdealSheaf`):
   Defines $A_m(R) = R[u_0, v_0, \dots, u_{m-1}, v_{m-1}] / (u_i v_i - u_j v_j)$ with its full
   hyperoctahedral $B_m = (\mathbb{Z}/2)^m \rtimes S_m$ symmetry action and base-case isomorphism
   $A_1(R) \simeq_R R[u_0, v_0]$.
3. **Exact Blowup Chart Isomorphism $\mathrm{Bl}_{Z_m}(X_m)|_{x_{r,b} \ne 0} \cong
   \mathbb{A}^1_R \times_R X_{m-1}$** (`projReesIsoIdealSheafBlowup`, `blowupBeta`,
   `affineNodeBlowupChartEquiv`, `affineNodeBlowupChartι`,
   `iSup_opensRange_affineNodeBlowupChartι`):
   Proves over EVERY commutative ring `R` (zero $u_r$-torsion!) that each of the $2m$ affine
   blowup charts of $\mathrm{Bl}_{Z_m}(\operatorname{Spec} A_m(R))$ is canonically isomorphic to
   $\mathbb{A}^1_R \times_R \operatorname{Spec} A_{m-1}(R)$ and that these $2m$ charts cover
   the blowup.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Finset Ideal Limits MvPolynomial Opposite Polynomial
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Localization

namespace PaperLib.NumberTheory.EulerSystems.Kato.SchollIteratedBlowup

universe u

/-! ### 1. Scheme-Theoretic Strict Transforms & Iterated Strata Blowup Tower -/

section StrictTransformAndTower

/-- **Canonical strict transform ideal sheaf** of `V(K)` in `I.blowup`: the kernel of the closed
immersion `I.blowupMap K.subschemeι : Bl_{I.comap K.subschemeι}(V(K)) ⟶ Bl_I X`. -/
@[expose] def strictTransformIdeal {X : Scheme.{u}} (I K : X.IdealSheafData) :
    I.blowup.IdealSheafData :=
  (I.blowupMap K.subschemeι).ker

/-- Transport of `blowupToBase` along an equality of ideal sheaves. -/
theorem blowupToBase_eqToHom {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    eqToHom (congrArg Scheme.IdealSheafData.blowup h) ≫ J.blowupToBase = I.blowupToBase := by
  subst h; simp

/-- Transport of `strictTransformIdeal` along an equality of blowup centers. -/
theorem comap_strictTransformIdeal_eqToHom {X : Scheme.{u}} {I J K : X.IdealSheafData}
    (h : I = J) :
    (strictTransformIdeal J K).comap (eqToHom (congrArg Scheme.IdealSheafData.blowup h)) =
      strictTransformIdeal I K := by
  subst h; simp

/-- Pulling back a finite join of ideal sheaves along any scheme morphism. -/
theorem comap_biSup_finset {X Y : Scheme.{u}} {ι : Type*} (S : Finset ι)
    (J : ι → Y.IdealSheafData) (f : X ⟶ Y) :
    (⨆ i ∈ S, J i).comap f = ⨆ i ∈ S, (J i).comap f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.iSup_insert, Finset.iSup_insert, Scheme.IdealSheafData.comap_sup, ih]

/-- Replacing the top-left object of an `IsPullback` square along an `eqToIso`. -/
theorem isPullback_comp_eqToIso {P P' X Y Z : Scheme.{u}} (e : P' ≅ P)
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) :
    IsPullback (e.hom ≫ fst) (e.hom ≫ snd) f g :=
  h.of_iso e.symm (.refl _) (.refl _) (.refl _) (by simp) (by simp) (by simp) (by simp)

/-- **Flat Base Change of Strict Transform Ideal Sheaves**:
for ANY flat morphism `f : X' ⟶ X` and ANY ideal sheaves `I, K` on `X`, pulling back
`strictTransformIdeal I K` along `I.blowupMap f : Bl_{I.comap f} X' ⟶ Bl_I X` recovers
`strictTransformIdeal (I.comap f) (K.comap f)`. -/
theorem comap_strictTransformIdeal_of_flat {X X' : Scheme.{u}} (I K : X.IdealSheafData)
    (f : X' ⟶ X) [Flat f] :
    (strictTransformIdeal I K).comap (I.blowupMap f) =
      strictTransformIdeal (I.comap f) (K.comap f) := by
  let gK : (K.comap f).subscheme ⟶ K.subscheme :=
    Scheme.IdealSheafData.subschemeMap (K.comap f) K f (K.le_map_comap f)
  have hKpb : IsPullback (K.comap f).subschemeι gK f K.subschemeι :=
    AlgebraicGeometry.isPullback_of_isClosedImmersion _ _ _ _ (by simp [gK]) (by simp)
  have : Flat gK := MorphismProperty.of_isPullback hKpb inferInstance
  have hIpb : IsPullback (I.comap f).blowupToBase (I.blowupMap f) f I.blowupToBase :=
    I.isPullback_blowupMap_of_flat f
  have hIKpb : IsPullback ((I.comap K.subschemeι).comap gK).blowupToBase
      ((I.comap K.subschemeι).blowupMap gK) gK (I.comap K.subschemeι).blowupToBase :=
    (I.comap K.subschemeι).isPullback_blowupMap_of_flat gK
  have heq : (I.comap f).comap (K.comap f).subschemeι = (I.comap K.subschemeι).comap gK := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hKpb.w]
  let e : ((I.comap f).comap (K.comap f).subschemeι).blowup ≅
      ((I.comap K.subschemeι).comap gK).blowup :=
    eqToIso (congrArg Scheme.IdealSheafData.blowup heq)
  let htop : ((I.comap f).comap (K.comap f).subschemeι).blowup ⟶
      (I.comap K.subschemeι).blowup :=
    e.hom ≫ (I.comap K.subschemeι).blowupMap gK
  have he_base : e.hom ≫ ((I.comap K.subschemeι).comap gK).blowupToBase =
      ((I.comap f).comap (K.comap f).subschemeι).blowupToBase :=
    blowupToBase_eqToHom heq
  have hsq_comm : (I.comap f).blowupMap (K.comap f).subschemeι ≫ I.blowupMap f =
      htop ≫ I.blowupMap K.subschemeι := by
    refine I.blowup_hom_ext ?_ ?_
    · simp only [htop, Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
        Scheme.IdealSheafData.blowupMap_blowupToBase_assoc]
      rw [hKpb.w, ← Category.assoc e.hom, he_base]
    · rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase,
        Scheme.IdealSheafData.blowupMap_blowupToBase_assoc,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      exact ((I.comap f).comap (K.comap f).subschemeι).isEffectiveCartier_comap_blowupToBase
  have houter : IsPullback (((I.comap f).comap (K.comap f).subschemeι).blowupToBase ≫
      (K.comap f).subschemeι) htop f ((I.comap K.subschemeι).blowupToBase ≫ K.subschemeι) := by
    have hp := hIKpb.paste_horiz hKpb
    have hp' := isPullback_comp_eqToIso e hp
    simpa only [← Category.assoc e.hom, he_base, htop] using hp'
  have hpb : IsPullback ((I.comap f).blowupMap (K.comap f).subschemeι) htop
      (I.blowupMap f) (I.blowupMap K.subschemeι) := by
    refine IsPullback.of_right ?_ hsq_comm hIpb
    rw [Scheme.IdealSheafData.blowupMap_blowupToBase,
      Scheme.IdealSheafData.blowupMap_blowupToBase]
    exact houter
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (I.blowupMap K.subschemeι) hpb).symm

/-- Strict transform of `⊤` is `⊤`. -/
@[simp]
theorem strictTransformIdeal_top {X : Scheme.{u}} (I : X.IdealSheafData) :
    strictTransformIdeal I ⊤ = ⊤ := by
  rw [strictTransformIdeal, ← Scheme.IdealSheafData.support_eq_bot_iff]
  apply eq_bot_iff.mpr; intro x hx
  have hcl := Scheme.Hom.support_ker (I.blowupMap (⊤ : X.IdealSheafData).subschemeι)
  have hempty : Set.range (I.blowupMap (⊤ : X.IdealSheafData).subschemeι) = ∅ := by
    ext z; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro y _
    have hy : ((I.comap (⊤ : X.IdealSheafData).subschemeι).blowupToBase ≫
        (⊤ : X.IdealSheafData).subschemeι) y ∈ ((⊤ : X.IdealSheafData).support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨_, rfl⟩
    simp at hy
  have hx' : x ∈ closure (Set.range (I.blowupMap (⊤ : X.IdealSheafData).subschemeι)) := by
    rwa [← hcl]
  rw [hempty, closure_empty] at hx'
  exact hx'

/-- Blowing up `⊤` pulls back any ideal sheaf `K` along `⊤.blowupToBase`. -/
@[simp]
theorem strictTransformIdeal_of_top {X : Scheme.{u}} (K : X.IdealSheafData) :
    strictTransformIdeal (⊤ : X.IdealSheafData) K =
      K.comap (⊤ : X.IdealSheafData).blowupToBase := by
  have : IsIso (⊤ : X.IdealSheafData).blowupToBase :=
    (Scheme.IdealSheafData.isIso_blowupToBase_iff _).mpr
      (Scheme.IdealSheafData.isEffectiveCartier_top X)
  have : IsIso ((⊤ : X.IdealSheafData).comap K.subschemeι).blowupToBase :=
    (Scheme.IdealSheafData.isIso_blowupToBase_iff _).mpr (by
      rw [Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.isEffectiveCartier_top _)
  have hpb : IsPullback ((⊤ : X.IdealSheafData).blowupMap K.subschemeι)
      ((⊤ : X.IdealSheafData).comap K.subschemeι).blowupToBase
      (⊤ : X.IdealSheafData).blowupToBase K.subschemeι :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  rw [strictTransformIdeal,
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback K.subschemeι hpb,
    Scheme.IdealSheafData.ker_subschemeι]

/-- State of the canonical iterated strata blowup tower on `Y` with `m` nodal-factor strata. -/
structure StrataTowerState (Y : Scheme.{u}) (m : ℕ) where
  /-- Current ambient blown-up scheme. -/
  scheme : Scheme.{u}
  /-- Structure morphism down to `Y`. -/
  toBase : scheme ⟶ Y
  /-- Current strict-transform ideal sheaf for each subset `S ⊆ Fin m`. -/
  stratum : Finset (Fin m) → scheme.IdealSheafData

/-- Center ideal sheaf at codimension `d`: product of `st.stratum S` over `S.card = d`. -/
@[expose] def StrataTowerState.centerOfCard {Y : Scheme.{u}} {m : ℕ}
    (st : StrataTowerState Y m) (d : ℕ) : st.scheme.IdealSheafData :=
  ∏ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = d), st.stratum S

/-- Single canonical blowup step at codimension `d`. -/
@[expose] def StrataTowerState.step {Y : Scheme.{u}} {m : ℕ}
    (st : StrataTowerState Y m) (d : ℕ) : StrataTowerState Y m where
  scheme := (st.centerOfCard d).blowup
  toBase := (st.centerOfCard d).blowupToBase ≫ st.toBase
  stratum S := strictTransformIdeal (st.centerOfCard d) (st.stratum S)

/-- Initial (`k = 0`) state on `Y` built from `m` ideal sheaves `J : Fin m → IdealSheafData`. -/
abbrev strataTowerInit {Y : Scheme.{u}} {m : ℕ} (J : Fin m → Y.IdealSheafData) :
    StrataTowerState Y m where
  scheme := Y
  toBase := 𝟙 Y
  stratum S := ⨆ i ∈ S, J i

/-- `k` iterated blowup steps starting from `st` at codimension `d₀`, blowing up
`d₀, d₀ - 1, …, d₀ - k + 1`. -/
@[expose] def strataTowerFrom {Y : Scheme.{u}} {m : ℕ} (st : StrataTowerState Y m) (d₀ : ℕ) :
    ℕ → StrataTowerState Y m
  | 0 => st
  | k + 1 => (strataTowerFrom st d₀ k).step (d₀ - k)

/-- Structure morphism from `strataTowerFrom st d₀ k` down to `st.scheme`. -/
@[expose] def strataTowerFromToStart {Y : Scheme.{u}} {m : ℕ} (st : StrataTowerState Y m)
    (d₀ : ℕ) : ∀ k : ℕ, (strataTowerFrom st d₀ k).scheme ⟶ st.scheme
  | 0 => 𝟙 st.scheme
  | k + 1 => ((strataTowerFrom st d₀ k).centerOfCard (d₀ - k)).blowupToBase ≫
      strataTowerFromToStart st d₀ k

@[reassoc (attr := simp)]
theorem strataTowerFromToStart_comp_toBase {Y : Scheme.{u}} {m : ℕ} (st : StrataTowerState Y m)
    (d₀ : ℕ) :
    ∀ k : ℕ, strataTowerFromToStart st d₀ k ≫ st.toBase = (strataTowerFrom st d₀ k).toBase
  | 0 => Category.id_comp _
  | k + 1 => by
    change (((strataTowerFrom st d₀ k).centerOfCard (d₀ - k)).blowupToBase ≫
        strataTowerFromToStart st d₀ k) ≫ st.toBase =
      ((strataTowerFrom st d₀ k).centerOfCard (d₀ - k)).blowupToBase ≫
        (strataTowerFrom st d₀ k).toBase
    rw [Category.assoc, strataTowerFromToStart_comp_toBase st d₀ k]

/-- **Canonical `k`-Step Iterated Strata Blowup Tower** on `(Y, J)`: blows up codimensions
`m, m - 1, …, m - k + 1`. -/
abbrev strataTower {Y : Scheme.{u}} {m : ℕ} (J : Fin m → Y.IdealSheafData) (k : ℕ) :
    StrataTowerState Y m :=
  strataTowerFrom (strataTowerInit J) m k

/-- **Canonical `(m - 1)`-Step Iterated Strata Resolution** of `(Y, J)`. -/
abbrev iteratedStrataResolution {Y : Scheme.{u}} {m : ℕ}
    (J : Fin m → Y.IdealSheafData) : StrataTowerState Y m :=
  strataTower J (m - 1)

theorem strataTower_succ_eq_from {Y : Scheme.{u}} {m : ℕ} (J : Fin m → Y.IdealSheafData) :
    ∀ k : ℕ, strataTower J (k + 1) = strataTowerFrom (strataTower J 1) (m - 1) k
  | 0 => rfl
  | k + 1 => by
    change (strataTower J (k + 1)).step (m - (k + 1)) =
      (strataTowerFrom (strataTower J 1) (m - 1) k).step ((m - 1) - k)
    rw [strataTower_succ_eq_from J k, Nat.sub_sub, add_comm 1 k]

/-- **Single-Step Flat Pullback Lemma**:
any flat morphism `hom : st'.scheme ⟶ st.scheme` pulling back `st.stratum S` to `st'.stratum S`
lifts to a cartesian square between `st'.step d` and `st.step d`. -/
def strataStepFlatLift {Y Y' : Scheme.{u}} {m : ℕ}
    {st' : StrataTowerState Y' m} {st : StrataTowerState Y m}
    (hom : st'.scheme ⟶ st.scheme) [Flat hom]
    (hstr : ∀ S : Finset (Fin m), (st.stratum S).comap hom = st'.stratum S) (d : ℕ) :
    { hom' : (st'.step d).scheme ⟶ (st.step d).scheme //
      IsPullback (st'.centerOfCard d).blowupToBase hom' hom (st.centerOfCard d).blowupToBase ∧
      ∀ S : Finset (Fin m), ((st.step d).stratum S).comap hom' = (st'.step d).stratum S } := by
  have hcent : (st.centerOfCard d).comap hom = st'.centerOfCard d := by
    simp only [StrataTowerState.centerOfCard, Scheme.IdealSheafData.comap_prod, hstr]
  let e : (st'.centerOfCard d).blowup ≅ ((st.centerOfCard d).comap hom).blowup :=
    eqToIso (congrArg Scheme.IdealSheafData.blowup hcent.symm)
  let hom' : (st'.step d).scheme ⟶ (st.step d).scheme :=
    e.hom ≫ (st.centerOfCard d).blowupMap hom
  have hpb : IsPullback (st'.centerOfCard d).blowupToBase hom' hom
      (st.centerOfCard d).blowupToBase := by
    have h0 := isPullback_comp_eqToIso e ((st.centerOfCard d).isPullback_blowupMap_of_flat hom)
    rw [show e.hom ≫ ((st.centerOfCard d).comap hom).blowupToBase =
      (st'.centerOfCard d).blowupToBase from blowupToBase_eqToHom hcent.symm] at h0
    exact h0
  refine ⟨hom', hpb, fun S ↦ ?_⟩
  change (strictTransformIdeal (st.centerOfCard d) (st.stratum S)).comap
      (e.hom ≫ (st.centerOfCard d).blowupMap hom) =
    strictTransformIdeal (st'.centerOfCard d) (st'.stratum S)
  rw [Scheme.IdealSheafData.comap_comp, comap_strictTransformIdeal_of_flat, hstr S]
  exact comap_strictTransformIdeal_eqToHom hcent.symm

/-- **Multi-Step Flat Pullback Lemma**: propagates a flat stratum-preserving morphism through `k`
steps of `strataTowerFrom`. -/
def strataTowerFromFlatLift {Y Y' : Scheme.{u}} {m : ℕ}
    {st' : StrataTowerState Y' m} {st : StrataTowerState Y m}
    (hom : st'.scheme ⟶ st.scheme) [Flat hom]
    (hstr : ∀ S : Finset (Fin m), (st.stratum S).comap hom = st'.stratum S) (d₀ : ℕ) :
    ∀ k : ℕ, { homK : (strataTowerFrom st' d₀ k).scheme ⟶ (strataTowerFrom st d₀ k).scheme //
      IsPullback (strataTowerFromToStart st' d₀ k) homK hom (strataTowerFromToStart st d₀ k) ∧
      ∀ S : Finset (Fin m),
        ((strataTowerFrom st d₀ k).stratum S).comap homK =
          (strataTowerFrom st' d₀ k).stratum S }
  | 0 => ⟨hom, IsPullback.id_horiz hom, hstr⟩
  | k + 1 =>
    let prev := strataTowerFromFlatLift hom hstr d₀ k
    haveI : Flat prev.1 := MorphismProperty.of_isPullback prev.2.1 inferInstance
    let nxt := strataStepFlatLift prev.1 prev.2.2 (d₀ - k)
    ⟨nxt.1, nxt.2.1.paste_horiz prev.2.1, nxt.2.2⟩

/-- **Flat Base Change of the Entire Iterated Strata Blowup Tower** along any flat `f : Y' ⟶ Y`. -/
def strataTowerFlatBaseChange {Y Y' : Scheme.{u}} {m : ℕ} (J : Fin m → Y.IdealSheafData)
    (f : Y' ⟶ Y) [hf : Flat f] (k : ℕ) :
    { hom : (strataTower (fun i ↦ (J i).comap f) k).scheme ⟶ (strataTower J k).scheme //
      IsPullback (strataTower (fun i ↦ (J i).comap f) k).toBase hom f (strataTower J k).toBase ∧
      ∀ S : Finset (Fin m),
        ((strataTower J k).stratum S).comap hom =
          (strataTower (fun i ↦ (J i).comap f) k).stratum S } := by
  obtain ⟨hom, hpb, hstr⟩ := @strataTowerFromFlatLift Y Y' m
    (strataTowerInit (fun i ↦ (J i).comap f)) (strataTowerInit J) f hf
    (fun S ↦ comap_biSup_finset S J f) m k
  refine ⟨hom, ?_, hstr⟩
  have h1 : strataTowerFromToStart (strataTowerInit (fun i ↦ (J i).comap f)) m k =
      (strataTower (fun i ↦ (J i).comap f) k).toBase := by
    rw [← Category.comp_id (strataTowerFromToStart (strataTowerInit (fun i ↦ (J i).comap f)) m k)]
    exact strataTowerFromToStart_comp_toBase (strataTowerInit (fun i ↦ (J i).comap f)) m k
  have h2 : strataTowerFromToStart (strataTowerInit J) m k = (strataTower J k).toBase := by
    rw [← Category.comp_id (strataTowerFromToStart (strataTowerInit J) m k)]
    exact strataTowerFromToStart_comp_toBase (strataTowerInit J) m k
  rw [h1, h2] at hpb
  exact hpb

/-- If `st.centerOfCard d = ⊤`, then `st.step d` is an isomorphism and pulls back every stratum. -/
theorem step_eq_top_iso_and_stratum {Y : Scheme.{u}} {m : ℕ} (st : StrataTowerState Y m) (d : ℕ)
    (h : st.centerOfCard d = ⊤) :
    IsIso (st.centerOfCard d).blowupToBase ∧
      ∀ S : Finset (Fin m),
        (st.step d).stratum S = (st.stratum S).comap (st.centerOfCard d).blowupToBase := by
  refine ⟨(Scheme.IdealSheafData.isIso_blowupToBase_iff _).mpr
    (h ▸ Scheme.IdealSheafData.isEffectiveCartier_top _), fun S ↦ ?_⟩
  change strictTransformIdeal (st.centerOfCard d) (st.stratum S) = _
  generalize hc : st.centerOfCard d = c at h ⊢
  subst h
  exact strictTransformIdeal_of_top (st.stratum S)

/-- Transport of `toBase` along an equality of step indices in `strataTower`. -/
theorem strataTower_toBase_eqToHom {Y : Scheme.{u}} {m : ℕ} (J : Fin m → Y.IdealSheafData)
    {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    eqToHom (congrArg (fun k ↦ (strataTower J k).scheme) h) ≫ (strataTower J k₂).toBase =
      (strataTower J k₁).toBase := by
  subst h; simp

/-- **Subset Restriction Isomorphism for the Iterated Strata Tower**:
if `e : Fin d ↪ Fin m` is an injection and `J j = ⊤` for all `j ∉ Set.range e`, then the full
`(m - 1)`-step tower for `J` is canonically isomorphic over `Y` to the `(d - 1)`-step tower for
`J ∘ e`! -/
theorem strataTower_iso_of_inactive_eq_top {Y : Scheme.{u}} {m d : ℕ}
    (J : Fin m → Y.IdealSheafData) (e : Fin d ↪ Fin m)
    (hinact : ∀ j : Fin m, j ∉ Set.range e → J j = ⊤) :
    ∃ iso : (iteratedStrataResolution J).scheme ≅
        (iteratedStrataResolution (fun i : Fin d ↦ J (e i))).scheme,
      iso.hom ≫ (iteratedStrataResolution (fun i : Fin d ↦ J (e i))).toBase =
        (iteratedStrataResolution J).toBase := by
  have hd_le : d ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  have hstratum_out : ∀ (k : ℕ) (S : Finset (Fin m)),
      (∃ j ∈ S, j ∉ Set.range e) → (strataTower J k).stratum S = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro S ⟨j, hjS, hje⟩
      exact top_le_iff.mp (le_iSup₂_of_le j hjS (hinact j hje).ge)
    | succ k ih =>
      intro S hS
      change strictTransformIdeal _ ((strataTower J k).stratum S) = ⊤
      rw [ih S hS, strictTransformIdeal_top]
  have hphase1 : ∀ k : ℕ, k ≤ m - d →
      ∃ iso : (strataTower J k).scheme ≅ Y,
        iso.hom = (strataTower J k).toBase ∧
        ∀ S : Finset (Fin m), (strataTower J k).stratum S = (⨆ i ∈ S, J i).comap iso.hom := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Iso.refl Y, rfl, fun S ↦ ?_⟩
      change (⨆ i ∈ S, J i) = (⨆ i ∈ S, J i).comap (𝟙 Y)
      rw [Scheme.IdealSheafData.comap_id]
    | succ k ih =>
      intro hk
      obtain ⟨iso, hiso_eq, hstr⟩ := ih (by omega)
      have hcent : (strataTower J k).centerOfCard (m - k) = ⊤ := by
        refine Finset.prod_eq_one fun S hS ↦ ?_
        have hSc : S.card = m - k := (Finset.mem_filter.mp hS).2
        have hnot : ¬ (S : Set (Fin m)) ⊆ Set.range e := fun hsub ↦ by
          have hle : S.card ≤ (Finset.univ.map e).card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, rfl⟩ := hsub hx; exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
          rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hle; omega
        obtain ⟨j, hjS, hje⟩ := Set.not_subset.mp hnot
        exact hstratum_out k S ⟨j, hjS, hje⟩
      obtain ⟨hiso_step, hstr_step⟩ := step_eq_top_iso_and_stratum (strataTower J k) (m - k) hcent
      let iso' : (strataTower J (k + 1)).scheme ≅ Y :=
        @asIso _ _ _ _ ((strataTower J k).centerOfCard (m - k)).blowupToBase hiso_step ≪≫ iso
      refine ⟨iso', ?_, fun S ↦ ?_⟩
      · change ((strataTower J k).centerOfCard (m - k)).blowupToBase ≫ iso.hom =
          ((strataTower J k).centerOfCard (m - k)).blowupToBase ≫ (strataTower J k).toBase
        rw [hiso_eq]
      · change ((strataTower J k).step (m - k)).stratum S =
          (⨆ i ∈ S, J i).comap (((strataTower J k).centerOfCard (m - k)).blowupToBase ≫ iso.hom)
        rw [hstr_step S, hstr S, Scheme.IdealSheafData.comap_comp]
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨iso, hiso_eq, _⟩ := hphase1 (m - 1) (by omega)
    refine ⟨iso, ?_⟩
    change iso.hom ≫ 𝟙 Y = (strataTower J (m - 1)).toBase
    rw [Category.comp_id, hiso_eq]
  · have hphase2 : ∀ r : ℕ, r ≤ d - 1 →
        ∃ iso : (strataTower J ((m - d) + r)).scheme ≅
            (strataTower (fun i : Fin d ↦ J (e i)) r).scheme,
          iso.hom ≫ (strataTower (fun i : Fin d ↦ J (e i)) r).toBase =
            (strataTower J ((m - d) + r)).toBase ∧
          ∀ T : Finset (Fin d),
            ((strataTower (fun i : Fin d ↦ J (e i)) r).stratum T).comap iso.hom =
              (strataTower J ((m - d) + r)).stratum (T.map e) := by
      intro r
      induction r with
      | zero =>
        intro _
        obtain ⟨iso, hiso_eq, hstr⟩ := hphase1 (m - d) le_rfl
        refine ⟨iso, ?_, fun T ↦ ?_⟩
        · change iso.hom ≫ 𝟙 Y = (strataTower J (m - d)).toBase
          rw [Category.comp_id, hiso_eq]
        · change (⨆ i ∈ T, J (e i)).comap iso.hom = (strataTower J (m - d)).stratum (T.map e)
          rw [hstr (T.map e)]
          congr 1
          refine le_antisymm ?_ ?_
          · exact iSup₂_le fun i hi ↦ le_iSup₂_of_le (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩) le_rfl
          · refine iSup₂_le fun j hj ↦ ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
            exact le_iSup₂_of_le i hi le_rfl
      | succ r ih =>
        intro hr
        obtain ⟨iso, hiso_base, hstr⟩ := ih (by omega)
        have hstep_dim : m - ((m - d) + r) = d - r := by omega
        have hcenter :
            ((strataTower (fun i : Fin d ↦ J (e i)) r).centerOfCard (d - r)).comap iso.hom =
              (strataTower J ((m - d) + r)).centerOfCard (m - ((m - d) + r)) := by
          rw [hstep_dim]
          unfold StrataTowerState.centerOfCard
          rw [Scheme.IdealSheafData.comap_prod]
          symm
          let P : Finset (Fin m) → Prop := fun S ↦ S ⊆ Finset.univ.map e
          have : DecidablePred P := fun S ↦ inferInstanceAs (Decidable (S ⊆ Finset.univ.map e))
          rw [← Finset.prod_filter_mul_prod_filter_not _ P]
          have hnot_one :
              ∏ S ∈ (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = d - r).filter
                  (fun S ↦ ¬ P S), (strataTower J ((m - d) + r)).stratum S = 1 := by
            refine Finset.prod_eq_one fun S hS ↦ ?_
            have hnotP : ¬ S ⊆ Finset.univ.map e := (Finset.mem_filter.mp hS).2
            obtain ⟨j, hjS, hje⟩ := Finset.not_subset.mp hnotP
            exact hstratum_out _ S ⟨j, hjS, fun ⟨i, hi⟩ ↦
              hje (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩
          rw [hnot_one, mul_one]
          have hpre_map (S : Finset (Fin m)) (hS : S ⊆ Finset.univ.map e) :
              (S.preimage e (fun _ _ _ _ h ↦ e.injective h)).map e = S := by
            ext x; simp only [Finset.mem_map]
            refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ Finset.mem_preimage.mp hi, fun hx ↦ ?_⟩
            obtain ⟨i, _, hix⟩ := Finset.mem_map.mp (hS hx)
            exact ⟨i, Finset.mem_preimage.mpr (hix.symm ▸ hx), hix⟩
          refine Finset.prod_bij (fun S _ ↦ S.preimage e (fun _ _ _ _ h ↦ e.injective h))
            (fun S hS ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hS ⊢
              rw [← Finset.card_map e, hpre_map S hS.2, hS.1])
            (fun S₁ hS₁ S₂ hS₂ hpre ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hS₁ hS₂
              rw [← hpre_map S₁ hS₁.2, ← hpre_map S₂ hS₂.2, hpre])
            (fun T hT ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hT ⊢
              exact ⟨T.map e, ⟨by rw [Finset.card_map, hT], fun x hx ↦ by
                obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
                exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, by ext i; simp⟩)
            (fun S hS ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hS
              rw [hstr, hpre_map S hS.2])
        have : Flat iso.hom := inferInstance
        let c1 := (strataTower (fun i : Fin d ↦ J (e i)) r).centerOfCard (d - r)
        let c2 := (strataTower J ((m - d) + r)).centerOfCard (m - ((m - d) + r))
        let eqIso : c2.blowup ≅ (c1.comap iso.hom).blowup :=
          eqToIso (congrArg Scheme.IdealSheafData.blowup hcenter.symm)
        have hpb_iso := c1.isPullback_blowupMap_of_flat iso.hom
        have hiso_map : IsIso (c1.blowupMap iso.hom) :=
          MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme)
            hpb_iso inferInstance
        let iso' : (strataTower J ((m - d) + (r + 1))).scheme ≅
            (strataTower (fun i : Fin d ↦ J (e i)) (r + 1)).scheme :=
          eqIso ≪≫ @asIso _ _ _ _ (c1.blowupMap iso.hom) hiso_map
        refine ⟨iso', ?_, fun T ↦ ?_⟩
        · change (eqIso.hom ≫ c1.blowupMap iso.hom) ≫
            (c1.blowupToBase ≫ (strataTower (fun i : Fin d ↦ J (e i)) r).toBase) =
            c2.blowupToBase ≫ (strataTower J ((m - d) + r)).toBase
          have hcb : eqIso.hom ≫ (c1.comap iso.hom).blowupToBase = c2.blowupToBase :=
            blowupToBase_eqToHom hcenter.symm
          rw [Category.assoc, Scheme.IdealSheafData.blowupMap_blowupToBase_assoc,
            hiso_base, ← Category.assoc eqIso.hom, hcb]
        · change (strictTransformIdeal c1 _).comap (eqIso.hom ≫ c1.blowupMap iso.hom) =
            strictTransformIdeal c2 _
          rw [Scheme.IdealSheafData.comap_comp, comap_strictTransformIdeal_of_flat, hstr T]
          exact comap_strictTransformIdeal_eqToHom hcenter.symm
    obtain ⟨iso, hiso_base, _⟩ := hphase2 (d - 1) le_rfl
    have hidx : m - 1 = (m - d) + (d - 1) := by omega
    refine ⟨eqToIso (congrArg (fun k ↦ (strataTower J k).scheme) hidx) ≪≫ iso, ?_⟩
    rw [Iso.trans_hom, Category.assoc, hiso_base]
    exact strataTower_toBase_eqToHom J hidx

end StrictTransformAndTower

/-! ### 2. Local Fiber-Power Node Singularity Algebra $A_m(R)$ & $B_m$-Symmetry -/

section AffineNodeAlgebra

/-- Symmetric defining ideal of $A_m(R)$: generated by $\{u_i v_i - u_j v_j \mid i, j\}$. -/
@[expose] def affineNodeRelIdeal (R : Type u) [CommRing R] (m : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin 2) R) :=
  Ideal.span (Set.range fun p : Fin m × Fin m ↦
    MvPolynomial.X (p.1, (0 : Fin 2)) * MvPolynomial.X (p.1, (1 : Fin 2)) -
      MvPolynomial.X (p.2, (0 : Fin 2)) * MvPolynomial.X (p.2, (1 : Fin 2)))

/-- **Local $m$-Fold Fiber-Power Node Singularity Algebra**
$A_m(R) = R[u_0, v_0, \dots, u_{m-1}, v_{m-1}] / (u_i v_i - u_j v_j)$ over any `CommRing R`. -/
abbrev AffineNodeAlgebra (R : Type u) [CommRing R] (m : ℕ) : Type u :=
  MvPolynomial (Fin m × Fin 2) R ⧸ affineNodeRelIdeal R m

/-- Coordinate generator $x_{i, b} \in A_m(R)$ (`b = 0` is $u_i$, `b = 1` is $v_i$). -/
@[expose] def nodeCoord (R : Type u) [CommRing R] (m : ℕ) (p : Fin m × Fin 2) :
    AffineNodeAlgebra R m :=
  Ideal.Quotient.mk (affineNodeRelIdeal R m) (MvPolynomial.X p)

/-- The $i$-th $u$-coordinate $u_i \in A_m(R)$. -/
abbrev nodeU (R : Type u) [CommRing R] (m : ℕ) (i : Fin m) : AffineNodeAlgebra R m :=
  nodeCoord R m (i, 0)

/-- The $i$-th $v$-coordinate $v_i \in A_m(R)$. -/
abbrev nodeV (R : Type u) [CommRing R] (m : ℕ) (i : Fin m) : AffineNodeAlgebra R m :=
  nodeCoord R m (i, 1)

/-- Defining nodal fiber-power relation $u_i v_i = u_j v_j$ in $A_m(R)$. -/
theorem nodeU_mul_nodeV_eq (R : Type u) [CommRing R] (m : ℕ) (i j : Fin m) :
    nodeU R m i * nodeV R m i = nodeU R m j * nodeV R m j := by
  have h0 : Ideal.Quotient.mk (affineNodeRelIdeal R m)
      (MvPolynomial.X (i, (0 : Fin 2)) * MvPolynomial.X (i, (1 : Fin 2)) -
        MvPolynomial.X (j, (0 : Fin 2)) * MvPolynomial.X (j, (1 : Fin 2))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(i, j), rfl⟩)
  rw [map_sub, map_mul, map_mul] at h0
  exact sub_eq_zero.mp h0

/-- Opposite coordinate bit on `Fin 2`: `0 ↦ 1`, `1 ↦ 0`. -/
@[expose] def flipBit (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

@[simp] theorem flipBit_zero : flipBit 0 = 1 := rfl

@[simp] theorem flipBit_one : flipBit 1 = 0 := rfl

@[simp] theorem flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by fin_cases b <;> rfl

theorem nodeCoord_mul_flipBit (R : Type u) [CommRing R] (m : ℕ) (i : Fin m) (b : Fin 2) :
    nodeCoord R m (i, b) * nodeCoord R m (i, flipBit b) = nodeU R m i * nodeV R m i := by
  fin_cases b
  · rfl
  · exact mul_comm _ _

/-- Universal lifting property of $A_m(R)$. -/
def affineNodeLift {R : Type u} [CommRing R] {S : Type*} [CommRing S] [Algebra R S] (m : ℕ)
    (f : Fin m × Fin 2 → S)
    (hf : ∀ i j : Fin m, f (i, 0) * f (i, 1) = f (j, 0) * f (j, 1)) :
    AffineNodeAlgebra R m →ₐ[R] S :=
  Ideal.Quotient.liftₐ (affineNodeRelIdeal R m) (MvPolynomial.aeval f) (fun _ ha ↦
    Submodule.span_induction (p := fun x _ ↦ MvPolynomial.aeval f x = 0)
      (by rintro _ ⟨⟨i, j⟩, rfl⟩; simp [hf i j])
      (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) ha)

@[simp]
theorem affineNodeLift_nodeCoord {R : Type u} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
    (m : ℕ) (f : Fin m × Fin 2 → S)
    (hf : ∀ i j : Fin m, f (i, 0) * f (i, 1) = f (j, 0) * f (j, 1)) (p : Fin m × Fin 2) :
    affineNodeLift m f hf (nodeCoord R m p) = f p :=
  MvPolynomial.aeval_X f p

theorem affineNode_algHom_ext {R : Type u} [CommRing R] {S : Type*} [Semiring S] [Algebra R S]
    {m : ℕ} {φ ψ : AffineNodeAlgebra R m →ₐ[R] S}
    (h : ∀ p : Fin m × Fin 2, φ (nodeCoord R m p) = ψ (nodeCoord R m p)) : φ = ψ := by
  have hc : φ.comp (Ideal.Quotient.mkₐ R (affineNodeRelIdeal R m)) =
      ψ.comp (Ideal.Quotient.mkₐ R (affineNodeRelIdeal R m)) :=
    MvPolynomial.algHom_ext h
  ext x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hc p

/-- Common base parameter $t = u_0 v_0 \in A_{n+1}(R)$. -/
@[expose] def nodeParam (R : Type u) [CommRing R] (n : ℕ) : AffineNodeAlgebra R (n + 1) :=
  nodeU R (n + 1) 0 * nodeV R (n + 1) 0

theorem nodeU_mul_nodeV_eq_nodeParam (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    nodeU R (n + 1) i * nodeV R (n + 1) i = nodeParam R n :=
  nodeU_mul_nodeV_eq R (n + 1) i 0

/-- Base-curve homomorphism $R[t] \to A_{n+1}(R)$ sending $t \mapsto u_0 v_0$. -/
@[expose] def nodeParamAlgHom (R : Type u) [CommRing R] (n : ℕ) :
    Polynomial R →ₐ[R] AffineNodeAlgebra R (n + 1) :=
  Polynomial.aeval (nodeParam R n)

/-- **Base Case $m = 1$**:
$A_1(R) \simeq_R R[u_0, v_0] = \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,R$. -/
def affineNodeAlgebraOneEquiv (R : Type u) [CommRing R] :
    AffineNodeAlgebra R 1 ≃ₐ[R] MvPolynomial (Fin 2) R :=
  AlgEquiv.ofAlgHom
    (affineNodeLift 1 (fun p ↦ MvPolynomial.X p.2) (fun i j ↦ by rw [Subsingleton.elim i j]))
    (MvPolynomial.aeval (fun b : Fin 2 ↦ nodeCoord R 1 (0, b)))
    (MvPolynomial.algHom_ext fun b ↦ by simp)
    (affineNode_algHom_ext fun ⟨i, b⟩ ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; simp)

/-- **Hyperoctahedral $B_m = (\mathbb{Z}/2)^m \rtimes S_m$ Symmetry Endomorphism on $A_m(R)$**. -/
@[expose] def affineNodeSignPermHom (R : Type u) [CommRing R] (m : ℕ) (s : Fin m → ZMod 2)
    (σ : Equiv.Perm (Fin m)) : AffineNodeAlgebra R m →ₐ[R] AffineNodeAlgebra R m :=
  affineNodeLift m
    (fun p ↦ nodeCoord R m (σ p.1, if s (σ p.1) = 0 then p.2 else flipBit p.2))
    (fun i j ↦ by
      split_ifs with h1 h2 h2
      · exact nodeU_mul_nodeV_eq R m (σ i) (σ j)
      · rw [flipBit_zero, flipBit_one, mul_comm (nodeV R m (σ j))]
        exact nodeU_mul_nodeV_eq R m (σ i) (σ j)
      · rw [flipBit_zero, flipBit_one, mul_comm (nodeV R m (σ i))]
        exact nodeU_mul_nodeV_eq R m (σ i) (σ j)
      · rw [flipBit_zero, flipBit_one, mul_comm (nodeV R m (σ i)), mul_comm (nodeV R m (σ j))]
        exact nodeU_mul_nodeV_eq R m (σ i) (σ j))

private theorem zmod2_cases_node (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem zmod2_add_self_node (b : ZMod 2) : b + b = 0 := by
  fin_cases b <;> decide

theorem affineNodeSignPermHom_comp (R : Type u) [CommRing R] (m : ℕ)
    (s₁ s₂ : Fin m → ZMod 2) (σ₁ σ₂ : Equiv.Perm (Fin m)) :
    (affineNodeSignPermHom R m s₁ σ₁).comp (affineNodeSignPermHom R m s₂ σ₂) =
      affineNodeSignPermHom R m (fun i ↦ s₁ i + s₂ (σ₁⁻¹ i)) (σ₁ * σ₂) := by
  apply affineNode_algHom_ext; intro ⟨i, b⟩
  simp only [AlgHom.comp_apply, affineNodeSignPermHom, affineNodeLift_nodeCoord,
    Equiv.Perm.mul_apply]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases_node (s₁ (σ₁ (σ₂ i))) with hs1 | hs1 <;>
    rcases zmod2_cases_node (s₂ (σ₂ i)) with hs2 | hs2 <;>
    simp [hs1, hs2, h10, h11]

@[simp]
theorem affineNodeSignPermHom_one (R : Type u) [CommRing R] (m : ℕ) :
    affineNodeSignPermHom R m 0 1 = AlgHom.id R (AffineNodeAlgebra R m) :=
  affineNode_algHom_ext fun ⟨i, b⟩ ↦ by simp [affineNodeSignPermHom]

/-- $B_m$-symmetry automorphism of $A_m(R)$ for `(s, σ)`. -/
@[expose] def affineNodeSignPermEquiv (R : Type u) [CommRing R] (m : ℕ) (s : Fin m → ZMod 2)
    (σ : Equiv.Perm (Fin m)) : AffineNodeAlgebra R m ≃ₐ[R] AffineNodeAlgebra R m :=
  AlgEquiv.ofAlgHom (affineNodeSignPermHom R m s σ)
    (affineNodeSignPermHom R m (fun i ↦ s (σ i)) σ⁻¹)
    (by
      rw [affineNodeSignPermHom_comp, mul_inv_cancel]
      have hz : (fun i ↦ s i + s (σ (σ⁻¹ i))) = 0 := by
        funext i; simp [zmod2_add_self_node]
      rw [hz, affineNodeSignPermHom_one])
    (by
      rw [affineNodeSignPermHom_comp, inv_mul_cancel]
      have hz : (fun i ↦ s (σ i) + s (σ⁻¹⁻¹ i)) = 0 := by
        funext i; simp [zmod2_add_self_node]
      rw [hz, affineNodeSignPermHom_one])

/-- Stratum ideal $I_T = (u_i, v_i : i \in T) \subset A_m(R)$. -/
@[expose] def nodeStratumIdeal (R : Type u) [CommRing R] (m : ℕ) (T : Finset (Fin m)) :
    Ideal (AffineNodeAlgebra R m) :=
  Ideal.span { x | ∃ i ∈ T, ∃ b : Fin 2, nodeCoord R m (i, b) = x }

/-- Center ideal $Z_m = (u_0, v_0, \dots, u_{m-1}, v_{m-1}) \subset A_m(R)$. -/
abbrev nodeCenterIdeal (R : Type u) [CommRing R] (m : ℕ) :
    Ideal (AffineNodeAlgebra R m) :=
  nodeStratumIdeal R m Finset.univ

/-- The $i$-th factor nodal ideal $(u_i, v_i) \subset A_m(R)$. -/
abbrev nodeFactorIdeal (R : Type u) [CommRing R] (m : ℕ) (i : Fin m) :
    Ideal (AffineNodeAlgebra R m) :=
  nodeStratumIdeal R m {i}

theorem nodeCoord_mem_nodeStratumIdeal {R : Type u} [CommRing R] {m : ℕ} {T : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ T) (b : Fin 2) : nodeCoord R m (i, b) ∈ nodeStratumIdeal R m T :=
  Ideal.subset_span ⟨i, hi, b, rfl⟩

theorem nodeCoord_mem_nodeCenterIdeal (R : Type u) [CommRing R] (m : ℕ) (p : Fin m × Fin 2) :
    nodeCoord R m p ∈ nodeCenterIdeal R m :=
  nodeCoord_mem_nodeStratumIdeal (Finset.mem_univ p.1) p.2

theorem nodeCenterIdeal_eq_span_range (R : Type u) [CommRing R] (m : ℕ) :
    Ideal.span (Set.range (nodeCoord R m)) = nodeCenterIdeal R m := by
  unfold nodeCenterIdeal nodeStratumIdeal; congr 1; ext x; simp

theorem nodeStratumIdeal_fg (R : Type u) [CommRing R] (m : ℕ) (T : Finset (Fin m)) :
    (nodeStratumIdeal R m T).FG :=
  Submodule.fg_span <| (Set.finite_range (nodeCoord R m)).subset fun _ ⟨i, _, b, h⟩ ↦ ⟨(i, b), h⟩

theorem nodeStratumIdeal_eq_biSup (R : Type u) [CommRing R] (m : ℕ) (T : Finset (Fin m)) :
    nodeStratumIdeal R m T = ⨆ i ∈ T, nodeFactorIdeal R m i := by
  apply le_antisymm
  · rw [nodeStratumIdeal, Ideal.span_le]; rintro _ ⟨i, hi, b, rfl⟩
    exact (le_iSup₂ (f := fun j (_ : j ∈ T) ↦ nodeFactorIdeal R m j) i hi)
      (nodeCoord_mem_nodeStratumIdeal (Finset.mem_singleton_self i) b)
  · refine iSup₂_le fun i hi ↦ ?_
    rw [nodeFactorIdeal, nodeStratumIdeal, Ideal.span_le]; rintro _ ⟨j, hj, b, rfl⟩
    obtain rfl := Finset.mem_singleton.mp hj; exact nodeCoord_mem_nodeStratumIdeal hi b

/-- Affine scheme $X_m(R) = \operatorname{Spec} A_m(R)$. -/
abbrev AffineNodeScheme (R : Type u) [CommRing R] (m : ℕ) : Scheme.{u} :=
  Spec (.of (AffineNodeAlgebra R m))

/-- Ideal sheaf associated to an ideal of $A_m(R)$ on $X_m(R)$. -/
abbrev affineNodeIdealSheaf (R : Type u) [CommRing R] (m : ℕ)
    (I : Ideal (AffineNodeAlgebra R m)) : (AffineNodeScheme R m).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of (AffineNodeAlgebra R m))).inv.hom)

/-- Factor ideal sheaf $\mathcal{J}_i = (u_i, v_i)\mathcal{O}_{X_m}$. -/
abbrev nodeFactorIdealSheaf (R : Type u) [CommRing R] (m : ℕ) (i : Fin m) :
    (AffineNodeScheme R m).IdealSheafData :=
  affineNodeIdealSheaf R m (nodeFactorIdeal R m i)

/-- Stratum ideal sheaf $\mathcal{I}_T = (u_i, v_i : i \in T)\mathcal{O}_{X_m}$. -/
abbrev nodeStratumIdealSheaf (R : Type u) [CommRing R] (m : ℕ) (T : Finset (Fin m)) :
    (AffineNodeScheme R m).IdealSheafData :=
  affineNodeIdealSheaf R m (nodeStratumIdeal R m T)

/-- Center ideal sheaf $\mathcal{Z}_m = (u_0, v_0, \dots, u_{m-1}, v_{m-1})\mathcal{O}_{X_m}$. -/
abbrev nodeCenterIdealSheaf (R : Type u) [CommRing R] (m : ℕ) :
    (AffineNodeScheme R m).IdealSheafData :=
  nodeStratumIdealSheaf R m Finset.univ

theorem ofIdealTop_sup_ideal {X : Scheme.{u}} (I J : Ideal Γ(X, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  ext U : 2
  simp [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_sup]

theorem biSup_nodeFactorIdealSheaf (R : Type u) [CommRing R] (m : ℕ) (T : Finset (Fin m)) :
    (⨆ i ∈ T, nodeFactorIdealSheaf R m i) = nodeStratumIdealSheaf R m T := by
  classical
  have h1 : ∀ S : Finset (Fin m),
      (⨆ i ∈ S, nodeFactorIdealSheaf R m i) =
        affineNodeIdealSheaf R m (⨆ i ∈ S, nodeFactorIdeal R m i) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      ext U : 2
      simp [affineNodeIdealSheaf, Scheme.IdealSheafData.ofIdealTop_ideal]
    | insert a s _ ih =>
      rw [Finset.iSup_insert, Finset.iSup_insert, ih]
      simp only [affineNodeIdealSheaf, Ideal.map_sup, ofIdealTop_sup_ideal]
  rw [h1 T, ← nodeStratumIdeal_eq_biSup]

end AffineNodeAlgebra

/-! ### 3. Exact Blowup Chart Isomorphism on Affine Open Charts -/

section BlowupChartIsomorphism

/-- Canonical comparison isomorphism `Proj (grade I) ≅ (ofIdealTop I).blowup` over `Spec A`. -/
def projReesIsoIdealSheafBlowup {A : Type u} [CommRing A] (I : Ideal A) :
    Proj (reesAlgebra.grade I) ≅
      (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup := by
  let Ish := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let π := Proj.toSpecZero (reesAlgebra.grade I) ≫
    Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom
  have hπ : (Ish.comap π).IsEffectiveCartier := isEffectiveCartier_comap_toSpecZero_reesAlgebra I
  have hb : (Ish.comap Ish.blowupToBase).IsEffectiveCartier :=
    Ish.isEffectiveCartier_comap_blowupToBase
  refine ⟨Ish.blowupLift π hπ, projReesAlgebraLift I Ish.blowupToBase hb, ?_, ?_⟩
  · refine projReesAlgebra_hom_ext ?_ ?_
    · rw [Category.assoc, projReesAlgebraLift_toSpecZero, Ish.blowupLift_blowupToBase,
        Category.id_comp]
    · rw [Category.assoc, projReesAlgebraLift_toSpecZero, Ish.blowupLift_blowupToBase]; exact hπ
  · refine Ish.blowup_hom_ext ?_ ?_
    · rw [Category.assoc, Ish.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero,
        Category.id_comp]
    · rw [Category.assoc, Ish.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero]; exact hb

@[reassoc (attr := simp)]
theorem projReesIsoIdealSheafBlowup_hom_blowupToBase {A : Type u} [CommRing A] (I : Ideal A) :
    (projReesIsoIdealSheafBlowup I).hom ≫
        (Scheme.IdealSheafData.ofIdealTop
          (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase =
      Proj.toSpecZero (reesAlgebra.grade I) ≫
        Spec.map (reesAlgebra.gradeZeroEquiv I).toCommRingCatIso.hom :=
  Scheme.IdealSheafData.blowupLift_blowupToBase _ _ _

/-- Coordinate index removal $\mathrm{Fin}(n+2) \setminus \{r\} \to \mathrm{Fin}(n+1)$. -/
@[expose] def removeIdx {n : ℕ} (r : Fin (n + 2)) (j : Fin (n + 2)) (_hj : j ≠ r) : Fin (n + 1) :=
  if h : j.val < r.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

theorem succAbove_removeIdx {n : ℕ} (r j : Fin (n + 2)) (hj : j ≠ r) :
    r.succAbove (removeIdx r j hj) = j := by
  ext; unfold removeIdx
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt r ⟨j.val, by omega⟩ (Fin.lt_def.mpr h)]; simp
  · rw [Fin.succAbove_of_le_castSucc r ⟨j.val - 1, by omega⟩ (Fin.le_def.mpr (by
      have hne : j.val ≠ r.val := fun hv ↦ hj (Fin.ext hv); dsimp; omega))]
    dsimp only [Fin.val_succ]; omega

theorem removeIdx_succAbove {n : ℕ} (r : Fin (n + 2)) (k : Fin (n + 1)) :
    removeIdx r (r.succAbove k) (Fin.succAbove_ne r k) = k :=
  Fin.succAbove_right_injective (p := r) (succAbove_removeIdx r (r.succAbove k) _)

/-- Generator image for $\beta_{r, b} : A_{n+2}(R) \to A_{n+1}(R)[Z]$. -/
def blowupBetaGen (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2)
    (p : Fin (n + 2) × Fin 2) : Polynomial (AffineNodeAlgebra R (n + 1)) :=
  if hp : p.1 = r then
    if p.2 = b then Polynomial.X else Polynomial.X * Polynomial.C (nodeParam R n)
  else Polynomial.X * Polynomial.C (nodeCoord R (n + 1) (removeIdx r p.1 hp, p.2))

/-- **Exact Chart Structure Map** $\beta_{r, b} : A_{n+2}(R) \to_R A_{n+1}(R)[Z]$. -/
def blowupBeta (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2) :
    AffineNodeAlgebra R (n + 2) →ₐ[R] Polynomial (AffineNodeAlgebra R (n + 1)) :=
  affineNodeLift (n + 2) (blowupBetaGen R n r b) (fun i j ↦ by
    have hprod (k : Fin (n + 2)) :
        blowupBetaGen R n r b (k, 0) * blowupBetaGen R n r b (k, 1) =
          Polynomial.X ^ 2 * Polynomial.C (nodeParam R n) := by
      unfold blowupBetaGen
      by_cases hk : k = r
      · simp only [hk, ↓reduceDIte]; fin_cases b <;> simp <;> ring
      · simp only [hk, ↓reduceDIte]
        calc (Polynomial.X * Polynomial.C (nodeU R (n + 1) (removeIdx r k hk))) *
              (Polynomial.X * Polynomial.C (nodeV R (n + 1) (removeIdx r k hk)))
            = Polynomial.X ^ 2 * Polynomial.C
                (nodeU R (n + 1) (removeIdx r k hk) * nodeV R (n + 1) (removeIdx r k hk)) := by
              rw [map_mul]; ring
          _ = Polynomial.X ^ 2 * Polynomial.C (nodeParam R n) := by
              rw [nodeU_mul_nodeV_eq_nodeParam]
    rw [hprod i, hprod j])

@[simp] theorem blowupBeta_self (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2) :
    blowupBeta R n r b (nodeCoord R (n + 2) (r, b)) = Polynomial.X := by
  simp [blowupBeta, blowupBetaGen]

@[simp] theorem blowupBeta_flip (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2) :
    blowupBeta R n r b (nodeCoord R (n + 2) (r, flipBit b)) =
      Polynomial.X * Polynomial.C (nodeParam R n) := by
  have hne : flipBit b ≠ b := by fin_cases b <;> decide
  simp [blowupBeta, blowupBetaGen, hne]

@[simp] theorem blowupBeta_succAbove (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2))
    (b : Fin 2) (k : Fin (n + 1)) (c : Fin 2) :
    blowupBeta R n r b (nodeCoord R (n + 2) (r.succAbove k, c)) =
      Polynomial.X * Polynomial.C (nodeCoord R (n + 1) (k, c)) := by
  simp [blowupBeta, blowupBetaGen, Fin.succAbove_ne, removeIdx_succAbove]

/-- `Polynomial.X` is ALWAYS a nonzerodivisor over EVERY commutative ring `B` (zero torsion!). -/
theorem isLeftRegular_polynomial_X {B : Type*} [CommRing B] :
    IsLeftRegular (Polynomial.X : Polynomial B) := by
  intro p q h
  ext k
  have hk := congrArg (fun f : Polynomial B ↦ f.coeff (k + 1)) h
  simpa [Polynomial.coeff_X_mul] using hk

/-- Under `blowupBeta`, the entire center ideal $Z_{n+2}$ maps into `(X)`. -/
theorem map_nodeCenterIdeal_blowupBeta (R : Type u) [CommRing R] (n : ℕ)
    (r : Fin (n + 2)) (b : Fin 2) :
    (nodeCenterIdeal R (n + 2)).map (blowupBeta R n r b).toRingHom ≤
      Ideal.span {blowupBeta R n r b (nodeCoord R (n + 2) (r, b))} := by
  rw [blowupBeta_self, Ideal.map_le_iff_le_comap, ← nodeCenterIdeal_eq_span_range, Ideal.span_le]
  rintro _ ⟨⟨i, c⟩, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hX : (Polynomial.X : Polynomial (AffineNodeAlgebra R (n + 1))) ∈
      Ideal.span {(Polynomial.X : Polynomial (AffineNodeAlgebra R (n + 1)))} :=
    Ideal.subset_span (Set.mem_singleton _)
  have hX_mul (p : Polynomial (AffineNodeAlgebra R (n + 1))) :
      Polynomial.X * p ∈
        Ideal.span {(Polynomial.X : Polynomial (AffineNodeAlgebra R (n + 1)))} := by
    have hcomm : Polynomial.X * p = p * Polynomial.X := by
      ext k; cases k <;> simp [Polynomial.coeff_X_mul, Polynomial.coeff_mul_X]
    rw [hcomm]; exact Ideal.mul_mem_left _ p hX
  by_cases hi : i = r
  · subst hi
    by_cases hc : c = b
    · subst hc; rw [blowupBeta_self]; exact hX
    · have hfl : c = flipBit b := by fin_cases b <;> fin_cases c <;> simp_all
      subst hfl; rw [blowupBeta_flip]; exact hX_mul _
  · rw [← succAbove_removeIdx r i hi, blowupBeta_succAbove]; exact hX_mul _

/-- **Forward Chart Map** $A_{n+1}(R)[Z] \to_R A_{n+2}(R)[Z_{n+2} / x_{r, b}]$. -/
def blowupChartForward (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra (AffineNodeAlgebra R (n + 2)) S]
    [IsScalarTower R (AffineNodeAlgebra R (n + 2)) S]
    [IsLocalization.Away (nodeCoord R (n + 2) (r, b)) S] :
    Polynomial (AffineNodeAlgebra R (n + 1)) →ₐ[R]
      (nodeCenterIdeal R (n + 2)).affineBlowup (nodeCoord R (n + 2) (r, b)) S :=
  let B := (nodeCenterIdeal R (n + 2)).affineBlowup (nodeCoord R (n + 2) (r, b)) S
  let a := nodeCoord R (n + 2) (r, b)
  let fGen : Fin (n + 1) × Fin 2 → B := fun p ↦
    ⟨divBy (nodeCoord R (n + 2) (r.succAbove p.1, p.2)) a,
      divBy_mem_affineBlowup (nodeCoord_mem_nodeCenterIdeal R (n + 2) _)⟩
  let baseHom : AffineNodeAlgebra R (n + 1) →ₐ[R] B :=
    affineNodeLift (n + 1) fGen (fun i j ↦ by
      apply Subtype.ext
      refine ((IsLocalization.Away.algebraMap_isUnit (S := S) a).pow 2).mul_left_cancel ?_
      have hcalc (k : Fin (n + 1)) :
          algebraMap (AffineNodeAlgebra R (n + 2)) S a ^ 2 *
            (divBy (nodeU R (n + 2) (r.succAbove k)) a *
              divBy (nodeV R (n + 2) (r.succAbove k)) a) =
            algebraMap (AffineNodeAlgebra R (n + 2)) S
              (nodeU R (n + 2) (r.succAbove k) * nodeV R (n + 2) (r.succAbove k)) := by
        calc _ = (algebraMap (AffineNodeAlgebra R (n + 2)) S a *
                divBy (nodeU R (n + 2) (r.succAbove k)) a) *
              (algebraMap (AffineNodeAlgebra R (n + 2)) S a *
                divBy (nodeV R (n + 2) (r.succAbove k)) a) := by ring
          _ = _ := by rw [algebraMap_mul_divBy, algebraMap_mul_divBy, map_mul]
      change algebraMap _ S a ^ 2 * (divBy (nodeU R (n + 2) (r.succAbove i)) a *
            divBy (nodeV R (n + 2) (r.succAbove i)) a) =
        algebraMap _ S a ^ 2 * (divBy (nodeU R (n + 2) (r.succAbove j)) a *
            divBy (nodeV R (n + 2) (r.succAbove j)) a)
      rw [hcalc i, hcalc j, nodeU_mul_nodeV_eq])
  Polynomial.eval₂AlgHom baseHom (algebraMap (AffineNodeAlgebra R (n + 2)) B a)
    (fun _ ↦ Commute.all _ _)

@[simp]
theorem blowupChartForward_X (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra (AffineNodeAlgebra R (n + 2)) S]
    [IsScalarTower R (AffineNodeAlgebra R (n + 2)) S]
    [IsLocalization.Away (nodeCoord R (n + 2) (r, b)) S] :
    blowupChartForward R n r b S Polynomial.X =
      algebraMap (AffineNodeAlgebra R (n + 2)) _ (nodeCoord R (n + 2) (r, b)) :=
  Polynomial.eval₂_X _ _

@[simp]
theorem blowupChartForward_C_nodeCoord (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2))
    (b : Fin 2) (S : Type u) [CommRing S] [Algebra R S] [Algebra (AffineNodeAlgebra R (n + 2)) S]
    [IsScalarTower R (AffineNodeAlgebra R (n + 2)) S]
    [IsLocalization.Away (nodeCoord R (n + 2) (r, b)) S] (p : Fin (n + 1) × Fin 2) :
    (blowupChartForward R n r b S (Polynomial.C (nodeCoord R (n + 1) p)) : S) =
      divBy (nodeCoord R (n + 2) (r.succAbove p.1, p.2)) (nodeCoord R (n + 2) (r, b)) := by
  unfold blowupChartForward
  change Subtype.val (Polynomial.eval₂ _ _ (Polynomial.C (nodeCoord R (n + 1) p))) = _
  rw [Polynomial.eval₂_C]
  simp only [RingHom.coe_coe, affineNodeLift_nodeCoord]

/-- `A_{n+2}(R)`-algebra structure on `A_{n+1}(R)[Z]` via `blowupBeta` (avoids Semiring diamond). -/
@[instance_reducible]
private def blowupBetaAlgebra (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2) :
    Algebra (AffineNodeAlgebra R (n + 2)) (Polynomial (AffineNodeAlgebra R (n + 1))) :=
  let βHom : @RingHom (AffineNodeAlgebra R (n + 2)) (Polynomial (AffineNodeAlgebra R (n + 1)))
      CommSemiring.toSemiring.toNonAssocSemiring CommSemiring.toSemiring.toNonAssocSemiring :=
    { toFun := blowupBeta R n r b
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _ }
  Algebra.compHom (Polynomial (AffineNodeAlgebra R (n + 1))) βHom

/-- **Exact Affine Blowup Chart Isomorphism (Over EVERY CommRing `R`, Zero Torsion!)**:
$$A_{n+1}(R)[Z] \;\simeq_R\; A_{n+2}(R)\big[Z_{n+2} / x_{r, b}\big].$$ -/
def affineNodeBlowupChartEquiv (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra (AffineNodeAlgebra R (n + 2)) S]
    [IsScalarTower R (AffineNodeAlgebra R (n + 2)) S]
    [IsLocalization.Away (nodeCoord R (n + 2) (r, b)) S] :
    Polynomial (AffineNodeAlgebra R (n + 1)) ≃ₐ[R]
      (nodeCenterIdeal R (n + 2)).affineBlowup (nodeCoord R (n + 2) (r, b)) S := by
  let a := nodeCoord R (n + 2) (r, b)
  let B := (nodeCenterIdeal R (n + 2)).affineBlowup a S
  let C := Polynomial (AffineNodeAlgebra R (n + 1))
  letI : Algebra (AffineNodeAlgebra R (n + 2)) C := blowupBetaAlgebra R n r b
  letI : IsScalarTower R (AffineNodeAlgebra R (n + 2)) C :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((blowupBeta R n r b).commutes x).symm
  let ψA : B →ₐ[AffineNodeAlgebra R (n + 2)] C :=
    Ideal.affineBlowupLift (nodeCenterIdeal R (n + 2)) a S
      (map_nodeCenterIdeal_blowupBeta R n r b)
      (by change IsLeftRegular (blowupBeta R n r b a); rw [blowupBeta_self]
          exact isLeftRegular_polynomial_X)
  let ψ : B →ₐ[R] C := ψA.restrictScalars R
  let φ : C →ₐ[R] B := blowupChartForward R n r b S
  have hφβ : φ.comp (blowupBeta R n r b) =
      IsScalarTower.toAlgHom R (AffineNodeAlgebra R (n + 2)) B := by
    apply affineNode_algHom_ext; intro ⟨i, c⟩
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    by_cases hi : i = r
    · rcases hi with rfl
      by_cases hc : c = b
      · rcases hc with rfl
        rw [blowupBeta_self]; exact blowupChartForward_X R n i c S
      · have hfl : c = flipBit b := by fin_cases b <;> fin_cases c <;> simp_all
        rcases hfl with rfl
        rw [blowupBeta_flip, map_mul]; apply Subtype.ext
        refine (IsLocalization.Away.algebraMap_isUnit (S := S) a).mul_left_cancel ?_
        have hX : (φ Polynomial.X : S) = algebraMap (AffineNodeAlgebra R (n + 2)) S a :=
          congrArg Subtype.val (blowupChartForward_X R n i b S)
        have hC : (φ (Polynomial.C (nodeParam R n)) : S) =
            divBy (nodeU R (n + 2) (i.succAbove 0)) a *
              divBy (nodeV R (n + 2) (i.succAbove 0)) a := by
          rw [nodeParam, map_mul, map_mul]
          exact congrArg₂ (· * ·)
            (blowupChartForward_C_nodeCoord R n i b S (0, 0))
            (blowupChartForward_C_nodeCoord R n i b S (0, 1))
        change algebraMap _ S a * ((φ Polynomial.X : S) * (φ (Polynomial.C (nodeParam R n)) : S)) =
          algebraMap _ S a * algebraMap _ S (nodeCoord R (n + 2) (i, flipBit b))
        rw [hX, hC]
        calc _ = (algebraMap _ S a * divBy (nodeU R (n + 2) (i.succAbove 0)) a) *
                (algebraMap _ S a * divBy (nodeV R (n + 2) (i.succAbove 0)) a) := by ring
          _ = algebraMap _ S (nodeU R (n + 2) (i.succAbove 0) *
                nodeV R (n + 2) (i.succAbove 0)) := by
              rw [algebraMap_mul_divBy, algebraMap_mul_divBy, map_mul]
          _ = algebraMap _ S (a * nodeCoord R (n + 2) (i, flipBit b)) := by
              rw [nodeCoord_mul_flipBit, nodeU_mul_nodeV_eq]
          _ = _ := map_mul _ _ _
    · rw [← succAbove_removeIdx r i hi, blowupBeta_succAbove, map_mul]; apply Subtype.ext
      have hX : (φ Polynomial.X : S) = algebraMap _ S a :=
        congrArg Subtype.val (blowupChartForward_X R n r b S)
      have hC : (φ (Polynomial.C (nodeCoord R (n + 1) (removeIdx r i hi, c))) : S) =
          divBy (nodeCoord R (n + 2) (r.succAbove (removeIdx r i hi), c)) a :=
        blowupChartForward_C_nodeCoord R n r b S (removeIdx r i hi, c)
      change (φ Polynomial.X : S) * _ = algebraMap _ S _
      rw [hX, hC, algebraMap_mul_divBy]
  have hleft : ψ.comp φ = AlgHom.id R C := by
    apply AlgHom.toRingHom_injective
    apply Polynomial.ringHom_ext'
    · have hC : (ψ.comp φ).comp (IsScalarTower.toAlgHom R (AffineNodeAlgebra R (n + 1)) C) =
          IsScalarTower.toAlgHom R (AffineNodeAlgebra R (n + 1)) C := by
        apply affineNode_algHom_ext; intro ⟨k, c⟩
        apply isLeftRegular_polynomial_X
        have hdiv := Ideal.algebraMap_mul_algHom_divBy ψA
          (nodeCoord_mem_nodeCenterIdeal R (n + 2) (r.succAbove k, c))
        have hphiC : φ (Polynomial.C (nodeCoord R (n + 1) (k, c))) =
            ⟨divBy (nodeCoord R (n + 2) (r.succAbove k, c)) a,
              divBy_mem_affineBlowup (nodeCoord_mem_nodeCenterIdeal R (n + 2) _)⟩ :=
          Subtype.ext (blowupChartForward_C_nodeCoord R n r b S (k, c))
        change Polynomial.X * ψ (φ (Polynomial.C (nodeCoord R (n + 1) (k, c)))) =
          Polynomial.X * Polynomial.C (nodeCoord R (n + 1) (k, c))
        rw [hphiC]
        conv_lhs => rw [← blowupBeta_self R n r b]
        rw [← blowupBeta_succAbove R n r b k c]
        exact hdiv
      exact RingHom.ext fun y ↦ AlgHom.congr_fun hC y
    · change ψ (φ Polynomial.X) = Polynomial.X
      rw [show φ Polynomial.X = algebraMap (AffineNodeAlgebra R (n + 2)) B a from
        blowupChartForward_X R n r b S]
      exact (ψA.commutes a).trans (blowupBeta_self R n r b)
  have hright : φ.comp ψ = AlgHom.id R B := by
    let φA : C →ₐ[AffineNodeAlgebra R (n + 2)] B :=
      { φ.toRingHom with commutes' := fun x ↦ AlgHom.congr_fun hφβ x }
    have hA : φA.comp ψA = AlgHom.id (AffineNodeAlgebra R (n + 2)) B :=
      Ideal.affineBlowup_algHom_ext
        (Ideal.isRegular_algebraMap_affineBlowup (I := nodeCenterIdeal R (n + 2)) (a := a)
          (S := S)).left
    exact AlgHom.ext fun x ↦ AlgHom.congr_fun hA x
  exact AlgEquiv.ofAlgHom φ ψ hright hleft

theorem affineNodeBlowupChartEquiv_comp_blowupBeta (R : Type u) [CommRing R] (n : ℕ)
    (r : Fin (n + 2)) (b : Fin 2)
    (S : Type u) [CommRing S] [Algebra R S] [Algebra (AffineNodeAlgebra R (n + 2)) S]
    [IsScalarTower R (AffineNodeAlgebra R (n + 2)) S]
    [IsLocalization.Away (nodeCoord R (n + 2) (r, b)) S] (x : AffineNodeAlgebra R (n + 2)) :
    affineNodeBlowupChartEquiv R n r b S (blowupBeta R n r b x) =
      algebraMap (AffineNodeAlgebra R (n + 2)) _ x := by
  have hsymm : (affineNodeBlowupChartEquiv R n r b S).symm (algebraMap _ _ x) =
      blowupBeta R n r b x := by
    let _ : Algebra (AffineNodeAlgebra R (n + 2)) (Polynomial (AffineNodeAlgebra R (n + 1))) :=
      blowupBetaAlgebra R n r b
    exact (Ideal.affineBlowupLift (nodeCenterIdeal R (n + 2)) (nodeCoord R (n + 2) (r, b)) S
      (map_nodeCenterIdeal_blowupBeta R n r b)
      (by change IsLeftRegular (blowupBeta R n r b (nodeCoord R (n + 2) (r, b)))
          rw [blowupBeta_self]; exact isLeftRegular_polynomial_X)).commutes x
  rw [← hsymm]; exact (affineNodeBlowupChartEquiv R n r b S).apply_symm_apply _

/-- `CommRingCat` isomorphism between the affine blowup chart ring and $A_{n+1}(R)[Z]$. -/
def affineNodeBlowupChartIso (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2)) (b : Fin 2) :
    CommRingCat.of ((nodeCenterIdeal R (n + 2)).affineBlowup (nodeCoord R (n + 2) (r, b))
        (Localization.Away (nodeCoord R (n + 2) (r, b)))) ≅
      CommRingCat.of (Polynomial (AffineNodeAlgebra R (n + 1))) :=
  (affineNodeBlowupChartEquiv R n r b
    (Localization.Away (nodeCoord R (n + 2) (r, b)))).symm.toRingEquiv.toCommRingCatIso

theorem affineNodeBlowupChartIso_hom_apply (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2))
    (b : Fin 2) (x) :
    (affineNodeBlowupChartIso R n r b).hom x =
      (affineNodeBlowupChartEquiv R n r b
        (Localization.Away (nodeCoord R (n + 2) (r, b)))).symm x := by
  rfl

theorem affineNodeBlowupChartIso_map_ker (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2))
    (b : Fin 2) {T : Type*} [CommRing T]
    (ψ : (nodeCenterIdeal R (n + 2)).affineBlowup (nodeCoord R (n + 2) (r, b))
      (Localization.Away (nodeCoord R (n + 2) (r, b))) →+* T) :
    (RingHom.ker ψ).map (affineNodeBlowupChartIso R n r b).hom.hom =
      RingHom.ker (ψ.comp (affineNodeBlowupChartEquiv R n r b
        (Localization.Away (nodeCoord R (n + 2) (r, b)))).toRingHom) := by
  let e := affineNodeBlowupChartEquiv R n r b (Localization.Away (nodeCoord R (n + 2) (r, b)))
  ext f
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro hf
    have hmap : (RingHom.ker ψ).map (affineNodeBlowupChartIso R n r b).hom.hom ≤
        (RingHom.ker ψ).comap e.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      change ψ (e ((affineNodeBlowupChartIso R n r b).hom y)) = 0
      rw [affineNodeBlowupChartIso_hom_apply, e.apply_symm_apply]
      exact hy
    exact hmap hf
  · intro hf
    have hfe : (affineNodeBlowupChartIso R n r b).hom.hom (e f) = f := by
      change (affineNodeBlowupChartIso R n r b).hom (e f) = f
      rw [affineNodeBlowupChartIso_hom_apply, e.symm_apply_apply]
    rw [← hfe]
    exact Ideal.mem_map_of_mem _ hf

/-- **Open Immersion Chart**
$\mathbb{A}^1_R \times_R X_{n+1}(R) \hookrightarrow \mathrm{Bl}_{Z_{n+2}}(X_{n+2}(R))$. -/
@[expose] def affineNodeBlowupChartι (R : Type u) [CommRing R] (n : ℕ) (r : Fin (n + 2))
    (b : Fin 2) :
    Spec (.of (Polynomial (AffineNodeAlgebra R (n + 1)))) ⟶
      (nodeCenterIdealSheaf R (n + 2)).blowup :=
  Spec.map (affineNodeBlowupChartIso R n r b).hom ≫
    affineBlowupι (Localization.Away (nodeCoord R (n + 2) (r, b)))
      (nodeCoord_mem_nodeCenterIdeal R (n + 2) (r, b)) ≫
    (projReesIsoIdealSheafBlowup (nodeCenterIdeal R (n + 2))).hom

instance isOpenImmersion_affineNodeBlowupChartι (R : Type u) [CommRing R] (n : ℕ)
    (r : Fin (n + 2)) (b : Fin 2) : IsOpenImmersion (affineNodeBlowupChartι R n r b) := by
  unfold affineNodeBlowupChartι
  infer_instance

@[reassoc (attr := simp)]
theorem affineNodeBlowupChartι_blowupToBase (R : Type u) [CommRing R] (n : ℕ)
    (r : Fin (n + 2)) (b : Fin 2) :
    affineNodeBlowupChartι R n r b ≫ (nodeCenterIdealSheaf R (n + 2)).blowupToBase =
      Spec.map (CommRingCat.ofHom (blowupBeta R n r b).toRingHom) := by
  unfold affineNodeBlowupChartι
  rw [Category.assoc, Category.assoc,
    projReesIsoIdealSheafBlowup_hom_blowupToBase (nodeCenterIdeal R (n + 2)),
    affineBlowupι_toSpecZero, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun x ↦ ?_
  change (affineNodeBlowupChartEquiv R n r b _).symm (algebraMap _ _ x) = blowupBeta R n r b x
  rw [AlgEquiv.symm_apply_eq]
  exact (affineNodeBlowupChartEquiv_comp_blowupBeta R n r b _ x).symm

/-- **The $2(n+2)$ charts $\mathbb{A}^1_R \times_R X_{n+1}(R)$ cover
$\mathrm{Bl}_{Z_{n+2}}(X_{n+2}(R))$** over EVERY commutative ring `R`. -/
theorem iSup_opensRange_affineNodeBlowupChartι (R : Type u) [CommRing R] (n : ℕ) :
    ⨆ p : Fin (n + 2) × Fin 2, (affineNodeBlowupChartι R n p.1 p.2).opensRange = ⊤ := by
  let eIso := projReesIsoIdealSheafBlowup (nodeCenterIdeal R (n + 2))
  have hcover := iSup_opensRange_affineBlowupι (I := nodeCenterIdeal R (n + 2))
    (s := nodeCoord R (n + 2)) (nodeCenterIdeal_eq_span_range R (n + 2))
  apply top_le_iff.mp; intro y _
  have hx : eIso.inv y ∈ (⊤ : (Proj (reesAlgebra.grade (nodeCenterIdeal R (n + 2)))).Opens) :=
    trivial
  rw [← hcover] at hx
  obtain ⟨p, z, hz⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨p, ?_⟩
  let isoChart := affineNodeBlowupChartIso R n p.1 p.2
  refine ⟨Spec.map isoChart.inv z, ?_⟩
  change (Spec.map isoChart.hom ≫ affineBlowupι (Localization.Away (nodeCoord R (n + 2) p))
      (nodeCoord_mem_nodeCenterIdeal R (n + 2) p) ≫ eIso.hom) (Spec.map isoChart.inv z) = y
  rw [← Scheme.Hom.comp_apply, ← Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id,
    Category.id_comp, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
  rfl

end BlowupChartIsomorphism

end PaperLib.NumberTheory.EulerSystems.Kato.SchollIteratedBlowup
end
