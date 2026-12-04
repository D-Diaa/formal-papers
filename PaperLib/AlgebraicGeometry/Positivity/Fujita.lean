/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Positivity.BaseLocus
public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.VeryAmple
public import PaperLib.AlgebraicGeometry.TangentPositivity.KleimanAmpleness
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity

import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniformTwistVanishing

/-!
# Fujita's Freeness and Ampleness Conjectures

This module formalizes **Fujita's Freeness Conjecture** and **Fujita's Ampleness Conjecture** as
`Prop` predicates (following the `Mathlib` `RiemannHypothesis` pattern), together with conditional
reductions proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), unconditional proofs on $\mathbb{P}^1_k$ ($d = 1$), and `[Nontrivial]`
boundary-sharpness witnesses on $\mathbb{P}^1_{\mathbb{Q}}$.

For a smooth $d$-dimensional scheme $X$ over a field $k$ and an ample line-bundle class
$a \in \mathrm{Pic}(X)$:
1. **Fujita's Freeness Conjecture**: for every integer $m \ge d + 1$,
   $\mathrm{Bs}(\omega_{X/k} \otimes a^m) = \emptyset$ (equivalently, every representing invertible
   sheaf is globally generated).
2. **Fujita's Ampleness Conjecture**: for every integer $m \ge d + 2$,
   $\omega_{X/k} \otimes a^m$ is very ample over $k$.

## Main definitions

* `PaperLib.AlgebraicGeometry.Scheme.FujitaFreenessConjectureAt`,
  `PaperLib.AlgebraicGeometry.Scheme.FujitaFreenessConjectureFor`,
  `PaperLib.AlgebraicGeometry.Scheme.FujitaFreenessConjecture`:
  scheme-level, fixed-dimension smooth projective variety, and global statements of Fujita's
  Freeness Conjecture.
* `PaperLib.AlgebraicGeometry.Scheme.FujitaAmplenessConjectureAt`,
  `PaperLib.AlgebraicGeometry.Scheme.FujitaAmplenessConjectureFor`,
  `PaperLib.AlgebraicGeometry.Scheme.FujitaAmplenessConjecture`:
  scheme-level, fixed-dimension smooth projective variety, and global statements of Fujita's
  Ampleness Conjecture.

## Main results

* `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureAt_def`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureAt_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureAt_iff_forall_isGloballyGenerated`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureFor_def`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureFor_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjecture_def`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjecture_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjectureAt_def`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjectureAt_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjectureAt_iff_forall_isVeryAmpleOver`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjectureFor_def`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjectureFor_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjecture_def`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjecture_iff`: definitional and sheaf-level
  characterizations of Fujita's conjectures.
* `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureAt_of_forall_nef_baseLocus_eq_empty`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureAt_of_forall_baseLocus_eq_empty`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjectureAt_of_forall_isAmple_isVeryAmpleOver`,
  `PaperLib.AlgebraicGeometry.Scheme.FujitaAmplenessConjectureAt.baseLocus_eq_empty`,
  `PaperLib.AlgebraicGeometry.Scheme.FujitaAmplenessConjectureAt.isGloballyGenerated`: conditional
  reductions (nef implies basepoint-free, ample implies very ample) and global-generation
  consequences for $m \ge d + 2$, proved unconditionally under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.Scheme.fujitaFreenessConjectureAt_projectiveLine`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmplenessConjectureAt_projectiveLine`:
  unconditional proofs of both conjectures on $\mathbb{P}^1_k$ ($d = 1$) over any field $k$.
* `PaperLib.AlgebraicGeometry.Scheme.fujitaFreeness_sharpness_projectiveLine_rat`,
  `PaperLib.AlgebraicGeometry.Scheme.fujitaAmpleness_sharpness_projectiveLine_rat`:
  `[Nontrivial]` boundary-sharpness witnesses on $\mathbb{P}^1_{\mathbb{Q}}$ at $m = d = 1$ and
  $m = d + 1 = 2$.

## References

* T. Fujita, *On polarized manifolds whose adjoint bundles are not semipositive* (1987), Algebraic
  Geometry, Sendai, 1985, Adv. Stud. Pure Math. **10**, North-Holland, Amsterdam, 167–178,
  doi:10.2969/aspm/01010167.
* R. Lazarsfeld, *Positivity in Algebraic Geometry. I & II* (2004), Ergebnisse der Mathematik und
  ihrer Grenzgebiete. 3. Folge **48–49**, Springer-Verlag, Berlin, ISBN 3-540-22533-1,
  doi:10.1007/978-3-642-18810-7.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York–Heidelberg, Ch. II, §§6–7, ISBN 0-387-90244-9, MR463157.

## Tags

algebraic geometry, Fujita conjecture, line bundle, ample, very ample, globally generated,
base locus, projective line
-/

public section

open _root_.AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Scheme

/-! ### Part 1: Fujita's Freeness and Ampleness Conjectures -/

section Definitions

/-- Object-wise **Fujita Freeness Conjecture** at a smooth $k$-scheme $X$ and dimension parameter
$d \in \mathbb{N}$: for every ample line-bundle class $a \in \mathrm{Pic}(X)$ and every integer
$m \ge d + 1$, the adjoint class $\kappa_{X/k} \cdot a^m$ has empty base locus. -/
def FujitaFreenessConjectureAt (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (d : ℕ) : Prop :=
  ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 1 ≤ m →
    (AlgebraicGeometry.canonicalClass k X * a ^ m).baseLocus = ∅

/-- Definitional unfolding of `FujitaFreenessConjectureAt`. -/
theorem fujitaFreenessConjectureAt_def (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ) :
    FujitaFreenessConjectureAt k X d =
      (∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 1 ≤ m →
        (AlgebraicGeometry.canonicalClass k X * a ^ m).baseLocus = ∅) := by rfl

/-- Characterization of `FujitaFreenessConjectureAt`. -/
@[grind =]
theorem fujitaFreenessConjectureAt_iff (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ) :
    FujitaFreenessConjectureAt k X d ↔
      ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 1 ≤ m →
        (AlgebraicGeometry.canonicalClass k X * a ^ m).baseLocus = ∅ := Iff.rfl

/-- `FujitaFreenessConjectureAt k X d` holds iff every invertible sheaf representing
$\kappa_{X/k} \cdot a^m$ ($a$ ample, $m \ge d + 1$) is globally generated. -/
theorem fujitaFreenessConjectureAt_iff_forall_isGloballyGenerated (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ) :
    FujitaFreenessConjectureAt k X d ↔
      ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 1 ≤ m →
        ∀ L : InvertibleSheaf X,
          LineBundleClass.mk L = AlgebraicGeometry.canonicalClass k X * a ^ m →
            L.IsGloballyGenerated := by
  simp only [fujitaFreenessConjectureAt_iff,
    LineBundleClass.baseLocus_eq_empty_iff_forall_isGloballyGenerated]

/-- Fixed-dimension **Fujita Freeness Conjecture** over a field $k$: every $d$-dimensional smooth
projective variety $X$ over $k$ satisfies `FujitaFreenessConjectureAt k X d`. -/
def FujitaFreenessConjectureFor (k : Type u) [Field k] (d : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsSmoothProjectiveVarietyOver k]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))],
    FujitaFreenessConjectureAt k X d

/-- Definitional unfolding of `FujitaFreenessConjectureFor`. -/
theorem fujitaFreenessConjectureFor_def (k : Type u) [Field k] (d : ℕ) :
    FujitaFreenessConjectureFor.{u} k d =
      (∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsSmoothProjectiveVarietyOver k]
        [SmoothOfRelativeDimension d (X ↘ Spec (.of k))],
        FujitaFreenessConjectureAt k X d) := by rfl

/-- Characterization of `FujitaFreenessConjectureFor`. -/
@[grind =]
theorem fujitaFreenessConjectureFor_iff (k : Type u) [Field k] (d : ℕ) :
    FujitaFreenessConjectureFor.{u} k d ↔
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsSmoothProjectiveVarietyOver k]
        [SmoothOfRelativeDimension d (X ↘ Spec (.of k))],
        FujitaFreenessConjectureAt k X d := Iff.rfl

/-- Global **Fujita Freeness Conjecture** over a field $k$: `FujitaFreenessConjectureFor k d`
holds for every dimension $d \in \mathbb{N}$. -/
def FujitaFreenessConjecture (k : Type u) [Field k] : Prop :=
  ∀ d : ℕ, FujitaFreenessConjectureFor k d

/-- Definitional unfolding of `FujitaFreenessConjecture`. -/
theorem fujitaFreenessConjecture_def (k : Type u) [Field k] :
    FujitaFreenessConjecture.{u} k = (∀ d : ℕ, FujitaFreenessConjectureFor k d) := by rfl

/-- Characterization of `FujitaFreenessConjecture`. -/
@[grind =]
theorem fujitaFreenessConjecture_iff (k : Type u) [Field k] :
    FujitaFreenessConjecture.{u} k ↔ ∀ d : ℕ, FujitaFreenessConjectureFor k d := Iff.rfl

/-- Object-wise **Fujita Ampleness Conjecture** at a smooth $k$-scheme $X$ and dimension parameter
$d \in \mathbb{N}$: for every ample line-bundle class $a \in \mathrm{Pic}(X)$ and every integer
$m \ge d + 2$, the adjoint class $\kappa_{X/k} \cdot a^m$ is very ample over $k$. -/
def FujitaAmplenessConjectureAt (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] (d : ℕ) : Prop :=
  ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 2 ≤ m →
    (AlgebraicGeometry.canonicalClass k X * a ^ m).IsVeryAmpleOver k

/-- Definitional unfolding of `FujitaAmplenessConjectureAt`. -/
theorem fujitaAmplenessConjectureAt_def (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ) :
    FujitaAmplenessConjectureAt k X d =
      (∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 2 ≤ m →
        (AlgebraicGeometry.canonicalClass k X * a ^ m).IsVeryAmpleOver k) := by rfl

/-- Characterization of `FujitaAmplenessConjectureAt`. -/
@[grind =]
theorem fujitaAmplenessConjectureAt_iff (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ) :
    FujitaAmplenessConjectureAt k X d ↔
      ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 2 ≤ m →
        (AlgebraicGeometry.canonicalClass k X * a ^ m).IsVeryAmpleOver k := Iff.rfl

/-- `FujitaAmplenessConjectureAt k X d` holds iff every invertible sheaf representing
$\kappa_{X/k} \cdot a^m$ ($a$ ample, $m \ge d + 2$) is very ample over $k$. -/
theorem fujitaAmplenessConjectureAt_iff_forall_isVeryAmpleOver (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ) :
    FujitaAmplenessConjectureAt k X d ↔
      ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 2 ≤ m →
        ∀ L : InvertibleSheaf X,
          LineBundleClass.mk L = AlgebraicGeometry.canonicalClass k X * a ^ m →
            L.IsVeryAmpleOver k := by
  refine ⟨fun h a ha m hm L hL ↦ ?_, fun h a ha m hm ↦ ?_⟩
  · rw [InvertibleSheaf.isVeryAmpleOver_iff, hL]
    exact h a ha m hm
  · obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective (AlgebraicGeometry.canonicalClass k X * a ^ m)
    rw [← hL, ← InvertibleSheaf.isVeryAmpleOver_iff]
    exact h a ha m hm L hL

/-- Fixed-dimension **Fujita Ampleness Conjecture** over a field $k$: every $d$-dimensional smooth
projective variety $X$ over $k$ satisfies `FujitaAmplenessConjectureAt k X d`. -/
def FujitaAmplenessConjectureFor (k : Type u) [Field k] (d : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsSmoothProjectiveVarietyOver k]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))],
    FujitaAmplenessConjectureAt k X d

/-- Definitional unfolding of `FujitaAmplenessConjectureFor`. -/
theorem fujitaAmplenessConjectureFor_def (k : Type u) [Field k] (d : ℕ) :
    FujitaAmplenessConjectureFor.{u} k d =
      (∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsSmoothProjectiveVarietyOver k]
        [SmoothOfRelativeDimension d (X ↘ Spec (.of k))],
        FujitaAmplenessConjectureAt k X d) := by rfl

/-- Characterization of `FujitaAmplenessConjectureFor`. -/
@[grind =]
theorem fujitaAmplenessConjectureFor_iff (k : Type u) [Field k] (d : ℕ) :
    FujitaAmplenessConjectureFor.{u} k d ↔
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsSmoothProjectiveVarietyOver k]
        [SmoothOfRelativeDimension d (X ↘ Spec (.of k))],
        FujitaAmplenessConjectureAt k X d := Iff.rfl

/-- Global **Fujita Ampleness Conjecture** over a field $k$: `FujitaAmplenessConjectureFor k d`
holds for every dimension $d \in \mathbb{N}$. -/
def FujitaAmplenessConjecture (k : Type u) [Field k] : Prop :=
  ∀ d : ℕ, FujitaAmplenessConjectureFor k d

/-- Definitional unfolding of `FujitaAmplenessConjecture`. -/
theorem fujitaAmplenessConjecture_def (k : Type u) [Field k] :
    FujitaAmplenessConjecture.{u} k = (∀ d : ℕ, FujitaAmplenessConjectureFor k d) := by rfl

/-- Characterization of `FujitaAmplenessConjecture`. -/
@[grind =]
theorem fujitaAmplenessConjecture_iff (k : Type u) [Field k] :
    FujitaAmplenessConjecture.{u} k ↔ ∀ d : ℕ, FujitaAmplenessConjectureFor k d := Iff.rfl

end Definitions

/-! ### Part 2: Conditional Reductions and Global-Generation Consequence -/

section ConditionalReductions

/-- Nef reduction for Fujita's Freeness Conjecture under standard Lean axioms: if every
`AlgebraicGeometry.IsNef k` invertible sheaf on $X$ has empty base locus and
$\kappa_{X/k} \cdot a^m$ admits an `IsNef k` representative for all ample $a$ and $m \ge d + 1$,
then `FujitaFreenessConjectureAt k X d` holds. -/
theorem fujitaFreenessConjectureAt_of_forall_nef_baseLocus_eq_empty (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ)
    (hnef : ∀ L : InvertibleSheaf X, _root_.AlgebraicGeometry.IsNef k L → L.baseLocus = ∅)
    (hkan : ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 1 ≤ m →
      ∃ L : InvertibleSheaf X,
        LineBundleClass.mk L = _root_.AlgebraicGeometry.canonicalClass k X * a ^ m ∧
        _root_.AlgebraicGeometry.IsNef k L) :
    FujitaFreenessConjectureAt k X d := by
  intro a ha m hm
  obtain ⟨L, hLmk, hLnef⟩ := hkan a ha m hm
  rw [← hLmk, LineBundleClass.baseLocus_mk]
  exact hnef L hLnef

/-- Direct base-locus sufficiency for Fujita's Freeness Conjecture: if every line-bundle class on
$X$ has empty base locus, then `FujitaFreenessConjectureAt k X d` holds. -/
theorem fujitaFreenessConjectureAt_of_forall_baseLocus_eq_empty (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ)
    (hbase : ∀ b : LineBundleClass X, b.baseLocus = ∅) :
    FujitaFreenessConjectureAt k X d :=
  fun a _ m _ ↦ hbase (_root_.AlgebraicGeometry.canonicalClass k X * a ^ m)

/-- Ampleness reduction for Fujita's Ampleness Conjecture under standard Lean axioms: if every
ample line-bundle class on $X$ is very ample over $k$ and $\kappa_{X/k} \cdot a^m$ is ample for
all ample $a$ and $m \ge d + 2$, then `FujitaAmplenessConjectureAt k X d` holds. -/
theorem fujitaAmplenessConjectureAt_of_forall_isAmple_isVeryAmpleOver (k : Type u) [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ)
    (hva : ∀ b : LineBundleClass X, b.IsAmple → b.IsVeryAmpleOver k)
    (hkan : ∀ a : LineBundleClass X, a.IsAmple → ∀ m : ℕ, d + 2 ≤ m →
      (_root_.AlgebraicGeometry.canonicalClass k X * a ^ m).IsAmple) :
    FujitaAmplenessConjectureAt k X d :=
  fun a ha m hm ↦ hva _ (hkan a ha m hm)

/-- Conditional on `FujitaAmplenessConjectureAt k X d`, for every ample $a \in \mathrm{Pic}(X)$ and
every $m \ge d + 2$, any invertible sheaf representing $\kappa_{X/k} \cdot a^m$ is globally
generated (via `InvertibleSheaf.IsVeryAmpleOver.isGloballyGenerated`). -/
theorem FujitaAmplenessConjectureAt.isGloballyGenerated {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] {d : ℕ}
    (h : FujitaAmplenessConjectureAt k X d) {a : LineBundleClass X} (ha : a.IsAmple)
    {m : ℕ} (hm : d + 2 ≤ m) {L : InvertibleSheaf X}
    (hL : LineBundleClass.mk L = _root_.AlgebraicGeometry.canonicalClass k X * a ^ m) :
    L.IsGloballyGenerated :=
  ((InvertibleSheaf.isVeryAmpleOver_iff k).mpr (hL ▸ h a ha m hm)).isGloballyGenerated

/-- Conditional on `FujitaAmplenessConjectureAt k X d`, for every ample $a \in \mathrm{Pic}(X)$ and
every $m \ge d + 2$, $\mathrm{Bs}(\kappa_{X/k} \cdot a^m) = \emptyset$. -/
theorem FujitaAmplenessConjectureAt.baseLocus_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] {d : ℕ}
    (h : FujitaAmplenessConjectureAt k X d) {a : LineBundleClass X} (ha : a.IsAmple)
    {m : ℕ} (hm : d + 2 ≤ m) :
    (_root_.AlgebraicGeometry.canonicalClass k X * a ^ m).baseLocus = ∅ :=
  LineBundleClass.baseLocus_eq_empty_iff_forall_isGloballyGenerated.mpr
    fun _ hL ↦ h.isGloballyGenerated ha hm hL

end ConditionalReductions

/-! ### Part 3: Proofs on $\mathbb{P}^1_k$ and Sharpness Witnesses over $\mathbb{Q}$ -/

section ProjectiveLine

private lemma isVeryAmpleOver_of_isVeryAmple {k : Type u} [Field k] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {a : LineBundleClass X} (ha : a.IsVeryAmple k) : a.IsVeryAmpleOver k := by
  obtain ⟨n, i, _, _, rfl⟩ := (LineBundleClass.isVeryAmple_iff_exists_isClosedImmersion k).mp ha
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin (n + 1)))
  have : IsClosedImmersion (i ≫ e.inv) := inferInstance
  have : (i ≫ e.inv).IsOver (Spec (.of k)) := inferInstance
  rw [LineBundleClass.isVeryAmpleOver_iff_exists_fin]
  refine ⟨n + 1, i ≫ e.inv, inferInstance, inferInstance, ?_⟩
  rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.pullback_comp]
  rfl

private lemma picardDegreeEquiv_twistingSheaf (k : Type u) [Field k] (n : ℤ) :
    projectiveLine.picardDegreeEquiv k (Additive.ofMul (LineBundleClass.mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n,
        inferInstance⟩ : InvertibleSheaf (projectiveLine k)))) = n := by
  rw [projectiveLine.picardDegreeEquiv_apply, toMul_ofMul,
    LineBundleClass.eulerDegree_mk, projectiveLine.eulerDegree_twistingSheaf]

private lemma canonicalClass_mul_pow_projectiveLine (k : Type u) [Field k]
    (a : LineBundleClass (projectiveLine k)) (m : ℕ) :
    let n : ℤ := projectiveLine.picardDegreeEquiv k (Additive.ofMul a)
    _root_.AlgebraicGeometry.canonicalClass k (projectiveLine k) * a ^ m =
      LineBundleClass.mk
        (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
          (-2 + n * (m : ℤ)), inferInstance⟩ : InvertibleSheaf (projectiveLine k)) := by
  intro n
  apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
  rw [Function.comp_apply, Function.comp_apply, ofMul_mul, ofMul_pow, map_add, map_nsmul,
    canonicalClass_projectiveLine k, picardDegreeEquiv_twistingSheaf,
    picardDegreeEquiv_twistingSheaf, nsmul_eq_mul]
  change -2 + (m : ℤ) * n = -2 + n * (m : ℤ)
  ring

private lemma one_le_picardDegreeEquiv_of_isAmple (k : Type u) [Field k]
    {a : LineBundleClass (projectiveLine k)} (ha : a.IsAmple) :
    1 ≤ projectiveLine.picardDegreeEquiv k (Additive.ofMul a) := by
  let n : ℤ := projectiveLine.picardDegreeEquiv k (Additive.ofMul a)
  have ha_eq : a = LineBundleClass.mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n,
        inferInstance⟩ : InvertibleSheaf (projectiveLine k)) := by
    apply Additive.ofMul.injective
    rw [← projectiveLine.picardDegreeEquiv_symm_apply k n]
    exact ((projectiveLine.picardDegreeEquiv k).symm_apply_apply (Additive.ofMul a)).symm
  rw [ha_eq, projectiveLine.isAmple_twistingSheaf_iff] at ha
  exact Int.add_one_le_iff.mpr ha

/-- **Unconditional Fujita Freeness on $\mathbb{P}^1_k$**: for any field $k$,
`FujitaFreenessConjectureAt k (projectiveLine k) 1` holds. -/
@[simp]
theorem fujitaFreenessConjectureAt_projectiveLine (k : Type u) [Field k] :
    FujitaFreenessConjectureAt k (projectiveLine k) 1 := by
  intro a ha m hm
  have hn : 1 ≤ projectiveLine.picardDegreeEquiv k (Additive.ofMul a) :=
    one_le_picardDegreeEquiv_of_isAmple k ha
  have hdeg : 0 ≤ -2 + projectiveLine.picardDegreeEquiv k (Additive.ofMul a) * (m : ℤ) := by
    have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith [hn, hmZ]
  rw [canonicalClass_mul_pow_projectiveLine k a m]
  exact LineBundleClass.baseLocus_eq_empty_iff_forall_isGloballyGenerated.mpr fun L hL ↦
    LineBundleClass.isGloballyGenerated_mk_iff.mp
      (hL ▸ (projectiveLine.isGloballyGenerated_twistingSheaf_iff k _).mpr hdeg)

/-- **Unconditional Fujita Ampleness on $\mathbb{P}^1_k$**: for any field $k$,
`FujitaAmplenessConjectureAt k (projectiveLine k) 1` holds. -/
@[simp]
theorem fujitaAmplenessConjectureAt_projectiveLine (k : Type u) [Field k] :
    FujitaAmplenessConjectureAt k (projectiveLine k) 1 := by
  intro a ha m hm
  have hn : 1 ≤ projectiveLine.picardDegreeEquiv k (Additive.ofMul a) :=
    one_le_picardDegreeEquiv_of_isAmple k ha
  have hdeg : 1 ≤ -2 + projectiveLine.picardDegreeEquiv k (Additive.ofMul a) * (m : ℤ) := by
    have hmZ : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith [hn, hmZ]
  rw [canonicalClass_mul_pow_projectiveLine k a m]
  exact isVeryAmpleOver_of_isVeryAmple
    (projectiveLine.isVeryAmple_twistingSheaf_of_one_le k hdeg)

private theorem nontrivial_projectiveLine_rat : Nontrivial (projectiveLine ℚ) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  let p₀ : Spec (.of (Polynomial ℚ)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) default
  exact projectiveLine.infinity_notMem_range_polynomialChartι ℚ
    ⟨p₀, hsub.elim _ _⟩

/-- **`[Nontrivial]` freeness boundary-sharpness witness on $\mathbb{P}^1_{\mathbb{Q}}$**:
at $m = d = 1$, for $a = [\mathcal{O}(1)]$, $\kappa_{\mathbb{P}^1_{\mathbb{Q}}/\mathbb{Q}} \cdot
a^1 = [\mathcal{O}(-1)]$, which fails global generation ($\mathrm{Bs} \ne \emptyset$). -/
theorem fujitaFreeness_sharpness_projectiveLine_rat :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
    let O1 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
    let Om1 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩
    let a : LineBundleClass (projectiveLine ℚ) := LineBundleClass.mk O1
    Nontrivial (projectiveLine ℚ) ∧ a.IsAmple ∧
      _root_.AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) * a ^ 1 =
        LineBundleClass.mk Om1 ∧
      (_root_.AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) * a ^ 1).baseLocus ≠ ∅ ∧
      ¬ Om1.IsGloballyGenerated := by
  dsimp only
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
  let O1 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  let Om1 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩
  let a : LineBundleClass (projectiveLine ℚ) := LineBundleClass.mk O1
  have ha : a.IsAmple := projectiveLine.isAmple_twistingSheaf_one ℚ
  have hprod : _root_.AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) * a ^ 1 =
      LineBundleClass.mk Om1 := by
    apply (projectiveLine.picardDegreeEquiv ℚ).injective.comp Additive.ofMul.injective
    rw [Function.comp_apply, Function.comp_apply, ofMul_mul, pow_one, map_add,
      canonicalClass_projectiveLine ℚ]
    dsimp only [a, O1, Om1]
    rw [picardDegreeEquiv_twistingSheaf, picardDegreeEquiv_twistingSheaf,
      picardDegreeEquiv_twistingSheaf]
    norm_num
  have hnot_gg : ¬ Om1.IsGloballyGenerated := by
    intro hgg
    have hm := (projectiveLine.isGloballyGenerated_twistingSheaf_iff ℚ (-1)).mp
      (LineBundleClass.isGloballyGenerated_mk_iff.mpr hgg)
    omega
  refine ⟨nontrivial_projectiveLine_rat, ha, hprod, ?_, hnot_gg⟩
  rw [hprod, LineBundleClass.baseLocus_mk, ne_eq, InvertibleSheaf.baseLocus_eq_empty_iff]
  exact hnot_gg

/-- **`[Nontrivial]` ampleness boundary-sharpness witness on $\mathbb{P}^1_{\mathbb{Q}}$**:
at $m = d + 1 = 2$, for $a = [\mathcal{O}(1)]$, $\kappa_{\mathbb{P}^1_{\mathbb{Q}}/\mathbb{Q}} \cdot
a^2 = 1 = [\mathcal{O}(0)]$, which is globally generated ($\mathrm{Bs} = \emptyset$) yet fails
very ampleness over $\mathbb{Q}$. -/
theorem fujitaAmpleness_sharpness_projectiveLine_rat :
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
    let O1 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
    let a : LineBundleClass (projectiveLine ℚ) := LineBundleClass.mk O1
    Nontrivial (projectiveLine ℚ) ∧ a.IsAmple ∧
      _root_.AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) * a ^ 2 = 1 ∧
      (_root_.AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) * a ^ 2).baseLocus = ∅ ∧
      (InvertibleSheaf.trivial (projectiveLine ℚ)).IsGloballyGenerated ∧
      ¬ (_root_.AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) * a ^ 2).IsVeryAmpleOver
        ℚ := by
  dsimp only
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
  let O1 : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
  let a : LineBundleClass (projectiveLine ℚ) := LineBundleClass.mk O1
  have ha : a.IsAmple := projectiveLine.isAmple_twistingSheaf_one ℚ
  have hprod : _root_.AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) * a ^ 2 = 1 := by
    apply (projectiveLine.picardDegreeEquiv ℚ).injective.comp Additive.ofMul.injective
    rw [Function.comp_apply, Function.comp_apply, ofMul_mul, ofMul_pow, ofMul_one, map_add,
      map_nsmul, map_zero, canonicalClass_projectiveLine ℚ]
    dsimp only [a, O1]
    rw [picardDegreeEquiv_twistingSheaf, picardDegreeEquiv_twistingSheaf, nsmul_eq_mul]
    norm_num
  have htriv_gg : (InvertibleSheaf.trivial (projectiveLine ℚ)).IsGloballyGenerated :=
    InvertibleSheaf.baseLocus_eq_empty_iff.mp <| by
      rw [← LineBundleClass.baseLocus_mk, LineBundleClass.mk_trivial, LineBundleClass.baseLocus_one]
  refine ⟨nontrivial_projectiveLine_rat, ha, hprod, ?_, htriv_gg, ?_⟩
  · rw [hprod, LineBundleClass.baseLocus_one]
  · rw [hprod]
    exact projectiveLine.not_isVeryAmpleOver_one ℚ

end ProjectiveLine

end PaperLib.AlgebraicGeometry.Scheme
