/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Topology.Instances.ZMod
public import PaperLib.RepresentationTheory.LinearGroup.FrobeniusLang
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Descent
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Continuous General Linear Representations, Frobenius Twists, and Finite-Field Rationality

This module develops the representation-theoretic side of the correspondence between
Frobenius-periodic vector bundles in positive characteristic and continuous discrete general linear
representations of topological monoids and compact topological groups:
* `PaperLib.ContinuousMonoidHom.IsGLConj`, `PaperLib.ContinuousMonoidHom.GLConjClass`,
  `PaperLib.MonoidHom.IsGLConj`, and `PaperLib.MonoidHom.GLConjClass`: $\mathrm{GL}_r(k)$-conjugacy
  relations and quotient sets of continuous and algebraic representations
  $\rho : G \to \mathrm{GL}_r(k)$, contravariant pullback `comap`, isomorphism transport
  `congrEquiv`, and discrete comparison `equivMonoidHomGLConjClass`;
* `PaperLib.Matrix.GeneralLinearGroup.blockDiagSum`, `PaperLib.ContinuousMonoidHom.blockDiagSum`,
  and `PaperLib.ContinuousMonoidHom.GLConjClass.directSum`: block-diagonal direct sums of
  invertible matrices, continuous representations, and conjugacy classes;
* compact finite-quotient descent (`PaperLib.ContinuousMonoidHom.isOpen_ker_of_discreteTopology`,
  `PaperLib.ContinuousMonoidHom.discreteTopology_quotient_ker`,
  `PaperLib.ContinuousMonoidHom.finite_quotient_ker`,
  `PaperLib.ContinuousMonoidHom.quotientOpenNormalEquiv`,
  `PaperLib.ContinuousMonoidHom.existsUnique_quotient_comp_eq`) and rank-one unit-character
  identification (`PaperLib.Matrix.GeneralLinearGroup.finOneMulEquivUnits`,
  `PaperLib.ContinuousMonoidHom.isGLConj_fin_one_iff_eq`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.rankOneEquivContinuousChar`);
* entrywise Frobenius twists and periodicity invariants (`frobeniusTwist`, `frobeniusMap`,
  `IsFrobeniusPeriodicAt`, `IsFrobeniusPeriodic`, `minimalFrobeniusPeriod`, `periodDividingSet`,
  `exactPeriodSet`, `periodDividingCount`, `exactPeriodCount`), the rank-one $p^n$-power character
  law, the Lang–Steinberg $\mathbb{F}_{p^n}$-rationality criterion
  (`frobeniusTwist_mk_eq_self_iff_exists_galoisField`), and witnesses over $\mathbb{F}_p$,
  $\overline{\mathbb{F}}_2$, and $\mathbb{F}_p(T)$.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MonoidHom.IsGLConj`, `PaperLib.MonoidHom.GLConjClass`,
  `PaperLib.ContinuousMonoidHom.IsGLConj`, `PaperLib.ContinuousMonoidHom.GLConjClass`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.comap`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.congrEquiv`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.equivMonoidHomGLConjClass`:
  $\mathrm{GL}_r(k)$-conjugacy classes, pullback, isomorphism transport, and discrete comparison.
* `PaperLib.Matrix.GeneralLinearGroup.blockDiagSum`, `PaperLib.ContinuousMonoidHom.blockDiagSum`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.directSum`: block-diagonal direct sums.
* `PaperLib.ContinuousMonoidHom.quotientOpenNormalEquiv`: open-normal quotient factorization
  equivalence.
* `PaperLib.Matrix.GeneralLinearGroup.finOneMulEquivUnits`,
  `PaperLib.ContinuousMonoidHom.finOneContinuousMulEquivUnits`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.rankOneEquivContinuousChar`: rank-one character
  identification.
* `PaperLib.ContinuousMonoidHom.GLConjClass.frobeniusTwist`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.frobeniusMap`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.IsFrobeniusPeriodicAt`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.IsFrobeniusPeriodic`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.minimalFrobeniusPeriod`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.periodDividingSet`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.exactPeriodSet`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.periodDividingCount`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.exactPeriodCount`: Frobenius twists, periodicity
  predicates, minimal period, and period-dividing / exact-period sets and counts.

## Main results

* `PaperLib.ContinuousMonoidHom.isOpen_ker_of_discreteTopology`,
  `PaperLib.ContinuousMonoidHom.discreteTopology_quotient_ker`,
  `PaperLib.ContinuousMonoidHom.finite_quotient_ker`,
  `PaperLib.ContinuousMonoidHom.existsUnique_quotient_comp_eq`: open-kernel finiteness and
  universal finite-quotient factorization on compact topological groups.
* `PaperLib.ContinuousMonoidHom.isGLConj_fin_one_iff_eq`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.rankOneEquivContinuousChar_frobeniusTwist`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.periodDividingSetRankOneEquiv`: rank-one
  character power law and fixed-locus equivalence.
* `PaperLib.ContinuousMonoidHom.GLConjClass.frobeniusTwist_mk_eq_self_iff_exists_galoisField`:
  $\mathbb{F}_{p^n}$-rationality criterion for Frobenius-twist-invariant representation classes.
* `PaperLib.ContinuousMonoidHom.GLConjClass.exists_ne_one_isFrobeniusPeriodicAt_zmod_two`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.exists_not_isFrobeniusPeriodicAt_two`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.exists_not_isFrobeniusPeriodicAt_zmod2`,
  `PaperLib.ContinuousMonoidHom.GLConjClass.exists_not_isFrobeniusPeriodic_ratFunc`: positive and
  negative Frobenius periodicity witnesses.

## References

* [H. Lange and U. Stuhler, *Vektorbündel auf Kurven und Darstellungen der algebraischen
  Fundamentalgruppe*][lange_stuhler_1977], Mathematische Zeitschrift **156** (1977), 73–83,
  doi:10.1007/bf01215129.
* [A. Grothendieck and M. Raynaud, *Revêtements Étales et Groupe Fondamental
  (SGA 1)*][grothendieck_sga1_1971], Lecture Notes in Mathematics **224**, Springer (1971),
  doi:10.1007/bfb0058656.
* [S. Lang, *Algebra*][lang_2002], Graduate Texts in Mathematics **211**, Springer (2002),
  doi:10.1007/978-1-4613-0041-0.
* [R. Hartshorne, *Algebraic Geometry*][hartshorne_1977], Graduate Texts in Mathematics **52**,
  Springer (1977), doi:10.1007/978-1-4757-3849-0.
-/

public section

open _root_.Matrix Topology

namespace PaperLib

/-! ### 1. Algebraic and continuous $\mathrm{GL}_r(k)$-conjugacy classes -/

namespace MonoidHom

section AlgebraicGLConj

variable {G : Type*} [Monoid G] {r : ℕ} {k : Type*} [CommRing k]

/-- Two homomorphisms $\rho_1, \rho_2 : G \to \mathrm{GL}_r(k)$ are $\mathrm{GL}_r(k)$-conjugate if
there exists $P \in \mathrm{GL}_r(k)$ with $\rho_1(g) = P^{-1} \rho_2(g) P$ for all $g \in G$. -/
@[expose]
def IsGLConj (ρ₁ ρ₂ : G →* GL (Fin r) k) : Prop :=
  ∃ P : GL (Fin r) k, ∀ g : G, ρ₁ g = P⁻¹ * ρ₂ g * P

/-- Characterization of `PaperLib.MonoidHom.IsGLConj ρ₁ ρ₂`. -/
@[grind =]
lemma isGLConj_iff {ρ₁ ρ₂ : G →* GL (Fin r) k} :
    IsGLConj ρ₁ ρ₂ ↔ ∃ P : GL (Fin r) k, ∀ g : G, ρ₁ g = P⁻¹ * ρ₂ g * P := Iff.rfl

/-- Reflexivity of `PaperLib.MonoidHom.IsGLConj`. -/
@[refl]
lemma IsGLConj.refl (ρ : G →* GL (Fin r) k) : IsGLConj ρ ρ := ⟨1, fun g ↦ by simp⟩

/-- Symmetry of `PaperLib.MonoidHom.IsGLConj`. -/
@[symm]
lemma IsGLConj.symm {ρ₁ ρ₂ : G →* GL (Fin r) k} (h : IsGLConj ρ₁ ρ₂) : IsGLConj ρ₂ ρ₁ := by
  rcases h with ⟨P, hP⟩; exact ⟨P⁻¹, fun g ↦ by rw [hP g]; group⟩

/-- Transitivity of `PaperLib.MonoidHom.IsGLConj`. -/
@[trans]
lemma IsGLConj.trans {ρ₁ ρ₂ ρ₃ : G →* GL (Fin r) k}
    (h₁₂ : IsGLConj ρ₁ ρ₂) (h₂₃ : IsGLConj ρ₂ ρ₃) : IsGLConj ρ₁ ρ₃ := by
  rcases h₁₂ with ⟨P₁, hP₁⟩; rcases h₂₃ with ⟨P₂, hP₂⟩
  exact ⟨P₂ * P₁, fun g ↦ by rw [hP₁ g, hP₂ g]; group⟩

variable (G r k) in
/-- Algebraic $\mathrm{GL}_r(k)$-conjugacy is an equivalence relation on
$G \to^* \mathrm{GL}_r(k)$. -/
theorem isGLConj_equivalence : Equivalence (IsGLConj (G := G) (r := r) (k := k)) :=
  ⟨IsGLConj.refl, IsGLConj.symm, IsGLConj.trans⟩

variable (G r k) in
/-- The setoid of algebraic $\mathrm{GL}_r(k)$-conjugacy on $G \to^* \mathrm{GL}_r(k)$. -/
@[expose]
def glConjSetoid : Setoid (G →* GL (Fin r) k) where
  r := IsGLConj
  iseqv := isGLConj_equivalence G r k

variable (G r k) in
/-- Quotient set of algebraic $\mathrm{GL}_r(k)$-conjugacy classes of $G \to^* \mathrm{GL}_r(k)$. -/
@[expose]
def GLConjClass : Type _ := Quotient (glConjSetoid G r k)

namespace GLConjClass

/-- The $\mathrm{GL}_r(k)$-conjugacy class of a homomorphism $\rho : G \to^* \mathrm{GL}_r(k)$. -/
@[expose]
def mk (ρ : G →* GL (Fin r) k) : GLConjClass G r k := Quotient.mk (glConjSetoid G r k) ρ

/-- Defining formula for `PaperLib.MonoidHom.GLConjClass.mk`. -/
lemma mk_def (ρ : G →* GL (Fin r) k) : mk ρ = Quotient.mk (glConjSetoid G r k) ρ := rfl

/-- Surjectivity of `PaperLib.MonoidHom.GLConjClass.mk`. -/
lemma mk_surjective : Function.Surjective (mk (G := G) (r := r) (k := k)) := Quotient.mk_surjective

/-- Induction principle for `PaperLib.MonoidHom.GLConjClass`. -/
@[elab_as_elim]
lemma induction_on {motive : GLConjClass G r k → Prop} (q : GLConjClass G r k)
    (h : ∀ ρ : G →* GL (Fin r) k, motive (mk ρ)) : motive q := Quotient.inductionOn q h

/-- Two representatives define the same class in `PaperLib.MonoidHom.GLConjClass` iff they are
conjugate. -/
@[simp]
lemma mk_eq_mk_iff {ρ₁ ρ₂ : G →* GL (Fin r) k} : mk ρ₁ = mk ρ₂ ↔ IsGLConj ρ₁ ρ₂ :=
  Quotient.eq

/-- The trivial algebraic representation class $[1]$ of rank $r$. -/
instance instOne : One (GLConjClass G r k) := ⟨mk 1⟩

/-- `PaperLib.MonoidHom.GLConjClass` is inhabited by the trivial representation class. -/
instance instInhabited : Inhabited (GLConjClass G r k) := ⟨1⟩

/-- The class of the trivial representation `1` equals `1`. -/
@[simp, grind =]
lemma mk_one : mk (1 : G →* GL (Fin r) k) = 1 := rfl

/-- A representation class `mk ρ` is trivial iff `ρ = 1`. -/
@[simp, grind =]
lemma mk_eq_one_iff {ρ : G →* GL (Fin r) k} : mk ρ = 1 ↔ ρ = 1 := by
  rw [← mk_one, mk_eq_mk_iff, isGLConj_iff]
  refine ⟨fun ⟨P, hP⟩ ↦ _root_.MonoidHom.ext fun g ↦ ?_, fun h ↦ h ▸ ⟨1, fun g ↦ by simp⟩⟩
  simpa using hP g

/-- Contravariant pullback of algebraic $\mathrm{GL}_r(k)$-conjugacy classes along
$f : G_1 \to^* G_2$. -/
@[expose]
def comap {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] (f : G₁ →* G₂) :
    GLConjClass G₂ r k → GLConjClass G₁ r k :=
  Quotient.map (sa := glConjSetoid G₂ r k) (sb := glConjSetoid G₁ r k)
    (fun ρ : G₂ →* GL (Fin r) k ↦ ρ.comp f) fun _ _ ⟨P, hP⟩ ↦ ⟨P, fun g ↦ hP (f g)⟩

/-- Defining formula for `PaperLib.MonoidHom.GLConjClass.comap`. -/
lemma comap_def {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] (f : G₁ →* G₂) (q : GLConjClass G₂ r k) :
    comap f q = Quotient.map (sa := glConjSetoid G₂ r k) (sb := glConjSetoid G₁ r k)
      (fun ρ : G₂ →* GL (Fin r) k ↦ ρ.comp f) (fun _ _ ⟨P, hP⟩ ↦ ⟨P, fun g ↦ hP (f g)⟩) q := rfl

/-- Action of `PaperLib.MonoidHom.GLConjClass.comap` on a representative `mk ρ`. -/
@[simp, grind =]
lemma comap_mk {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] (f : G₁ →* G₂)
    (ρ : G₂ →* GL (Fin r) k) : comap f (mk ρ) = mk (ρ.comp f) := rfl

/-- `PaperLib.MonoidHom.GLConjClass.comap` fixes the trivial representation class `1`. -/
@[simp, grind =]
lemma comap_one {G₁ G₂ : Type*} [Monoid G₁] [Monoid G₂] (f : G₁ →* G₂) :
    comap f (1 : GLConjClass G₂ r k) = 1 := by
  rw [← mk_one, comap_mk, _root_.MonoidHom.one_comp, mk_one]

/-- Pulling back along `MonoidHom.id G` is the identity map on
`PaperLib.MonoidHom.GLConjClass`. -/
@[simp, grind =]
lemma comap_id :
    comap (_root_.MonoidHom.id G) = (_root_.id : GLConjClass G r k → GLConjClass G r k) := by
  funext q; induction q using induction_on; simp

/-- Contravariant functoriality of `PaperLib.MonoidHom.GLConjClass.comap` under composition. -/
lemma comap_comp {G₁ G₂ G₃ : Type*} [Monoid G₁] [Monoid G₂] [Monoid G₃]
    (f₂ : G₂ →* G₃) (f₁ : G₁ →* G₂) (q : GLConjClass G₃ r k) :
    comap (f₂.comp f₁) q = comap f₁ (comap f₂ q) := by
  induction q using induction_on; simp [_root_.MonoidHom.comp_assoc]

end GLConjClass

end AlgebraicGLConj

end MonoidHom

namespace ContinuousMonoidHom

section ContinuousGLConj

variable {G : Type*} [Monoid G] [TopologicalSpace G] {r : ℕ} {k : Type*} [CommRing k]
  [TopologicalSpace k]

/-- Two continuous representations $\rho_1, \rho_2 : G \to \mathrm{GL}_r(k)$ are
$\mathrm{GL}_r(k)$-conjugate if there exists $P \in \mathrm{GL}_r(k)$ such that
$\rho_1(g) = P^{-1} \rho_2(g) P$ for every $g \in G$. -/
@[expose]
def IsGLConj (ρ₁ ρ₂ : G →ₜ* GL (Fin r) k) : Prop :=
  ∃ P : GL (Fin r) k, ∀ g : G, ρ₁ g = P⁻¹ * ρ₂ g * P

/-- Characterization of `PaperLib.ContinuousMonoidHom.IsGLConj ρ₁ ρ₂`. -/
@[grind =]
lemma isGLConj_iff {ρ₁ ρ₂ : G →ₜ* GL (Fin r) k} :
    IsGLConj ρ₁ ρ₂ ↔ ∃ P : GL (Fin r) k, ∀ g : G, ρ₁ g = P⁻¹ * ρ₂ g * P := Iff.rfl

/-- Conjugacy of continuous representations agrees with conjugacy of underlying monoid homs. -/
lemma toMonoidHom_isGLConj_iff {ρ₁ ρ₂ : G →ₜ* GL (Fin r) k} :
    MonoidHom.IsGLConj (ρ₁ : G →* GL (Fin r) k) (ρ₂ : G →* GL (Fin r) k) ↔
      IsGLConj ρ₁ ρ₂ := Iff.rfl

/-- Reflexivity of `PaperLib.ContinuousMonoidHom.IsGLConj`. -/
@[refl]
lemma IsGLConj.refl (ρ : G →ₜ* GL (Fin r) k) : IsGLConj ρ ρ := ⟨1, fun g ↦ by simp⟩

/-- Symmetry of `PaperLib.ContinuousMonoidHom.IsGLConj`. -/
@[symm]
lemma IsGLConj.symm {ρ₁ ρ₂ : G →ₜ* GL (Fin r) k} (h : IsGLConj ρ₁ ρ₂) : IsGLConj ρ₂ ρ₁ :=
  MonoidHom.IsGLConj.symm h

/-- Transitivity of `PaperLib.ContinuousMonoidHom.IsGLConj`. -/
@[trans]
lemma IsGLConj.trans {ρ₁ ρ₂ ρ₃ : G →ₜ* GL (Fin r) k}
    (h₁₂ : IsGLConj ρ₁ ρ₂) (h₂₃ : IsGLConj ρ₂ ρ₃) : IsGLConj ρ₁ ρ₃ :=
  MonoidHom.IsGLConj.trans h₁₂ h₂₃

variable (G r k) in
/-- $\mathrm{GL}_r(k)$-conjugacy is an equivalence relation on continuous representations
$G \to \mathrm{GL}_r(k)$. -/
theorem isGLConj_equivalence : Equivalence (IsGLConj (G := G) (r := r) (k := k)) :=
  ⟨IsGLConj.refl, IsGLConj.symm, IsGLConj.trans⟩

variable (G r k) in
/-- The setoid of $\mathrm{GL}_r(k)$-conjugacy on $G \to_{\mathrm{t}}^* \mathrm{GL}_r(k)$. -/
@[expose]
def glConjSetoid : Setoid (G →ₜ* GL (Fin r) k) where
  r := IsGLConj
  iseqv := isGLConj_equivalence G r k

variable (G r k) in
/-- The quotient set $\mathrm{Rep}_{\mathrm{GL}_r}(G, k)$ of $\mathrm{GL}_r(k)$-conjugacy classes
of continuous representations $G \to \mathrm{GL}_r(k)$. -/
@[expose]
def GLConjClass : Type _ := Quotient (glConjSetoid G r k)

namespace GLConjClass

/-- The $\mathrm{GL}_r(k)$-conjugacy class $[\rho]$ of a continuous representation
$\rho : G \to \mathrm{GL}_r(k)$. -/
@[expose]
def mk (ρ : G →ₜ* GL (Fin r) k) : GLConjClass G r k := Quotient.mk (glConjSetoid G r k) ρ

/-- Defining formula for `PaperLib.ContinuousMonoidHom.GLConjClass.mk`. -/
lemma mk_def (ρ : G →ₜ* GL (Fin r) k) : mk ρ = Quotient.mk (glConjSetoid G r k) ρ := rfl

/-- Surjectivity of `PaperLib.ContinuousMonoidHom.GLConjClass.mk`. -/
lemma mk_surjective : Function.Surjective (mk (G := G) (r := r) (k := k)) := Quotient.mk_surjective

/-- Induction principle for `PaperLib.ContinuousMonoidHom.GLConjClass`. -/
@[elab_as_elim]
lemma induction_on {motive : GLConjClass G r k → Prop} (q : GLConjClass G r k)
    (h : ∀ ρ : G →ₜ* GL (Fin r) k, motive (mk ρ)) : motive q := Quotient.inductionOn q h

/-- Two continuous representations have the same class in `GLConjClass` iff they are conjugate. -/
@[simp]
lemma mk_eq_mk_iff {ρ₁ ρ₂ : G →ₜ* GL (Fin r) k} : mk ρ₁ = mk ρ₂ ↔ IsGLConj ρ₁ ρ₂ :=
  Quotient.eq

/-- The trivial continuous representation class $[1]$ of rank $r$. -/
instance instOne : One (GLConjClass G r k) := ⟨mk 1⟩

/-- `PaperLib.ContinuousMonoidHom.GLConjClass` is inhabited by the trivial representation
class. -/
instance instInhabited : Inhabited (GLConjClass G r k) := ⟨1⟩

/-- The class of the trivial continuous representation `1` equals `1`. -/
@[simp, grind =]
lemma mk_one : mk (1 : G →ₜ* GL (Fin r) k) = 1 := rfl

/-- A continuous representation class `mk ρ` is trivial iff `ρ = 1`. -/
@[simp, grind =]
lemma mk_eq_one_iff {ρ : G →ₜ* GL (Fin r) k} : mk ρ = 1 ↔ ρ = 1 := by
  rw [← mk_one, mk_eq_mk_iff, isGLConj_iff]
  refine ⟨fun ⟨P, hP⟩ ↦ _root_.ContinuousMonoidHom.ext fun g ↦ ?_,
    fun h ↦ h ▸ ⟨1, fun g ↦ by simp⟩⟩
  simpa using hP g

/-- Contravariant pullback $f^* : \mathrm{Rep}_{\mathrm{GL}_r}(G_2, k) \to
\mathrm{Rep}_{\mathrm{GL}_r}(G_1, k)$ along a continuous monoid homomorphism $f : G_1 \to G_2$. -/
@[expose]
def comap {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁] [Monoid G₂] [TopologicalSpace G₂]
    (f : G₁ →ₜ* G₂) : GLConjClass G₂ r k → GLConjClass G₁ r k :=
  Quotient.map (sa := glConjSetoid G₂ r k) (sb := glConjSetoid G₁ r k)
    (fun ρ : G₂ →ₜ* GL (Fin r) k ↦ ρ.comp f) fun _ _ ⟨P, hP⟩ ↦ ⟨P, fun g ↦ hP (f g)⟩

/-- Defining formula for `PaperLib.ContinuousMonoidHom.GLConjClass.comap`. -/
lemma comap_def {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁] [Monoid G₂] [TopologicalSpace G₂]
    (f : G₁ →ₜ* G₂) (q : GLConjClass G₂ r k) :
    comap f q = Quotient.map (sa := glConjSetoid G₂ r k) (sb := glConjSetoid G₁ r k)
      (fun ρ : G₂ →ₜ* GL (Fin r) k ↦ ρ.comp f) (fun _ _ ⟨P, hP⟩ ↦ ⟨P, fun g ↦ hP (f g)⟩) q := rfl

/-- Action of `PaperLib.ContinuousMonoidHom.GLConjClass.comap` on a representative `mk ρ`. -/
@[simp, grind =]
lemma comap_mk {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] (f : G₁ →ₜ* G₂) (ρ : G₂ →ₜ* GL (Fin r) k) :
    comap f (mk ρ) = mk (ρ.comp f) := rfl

/-- `PaperLib.ContinuousMonoidHom.GLConjClass.comap` fixes the trivial representation class
`1`. -/
@[simp, grind =]
lemma comap_one {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] (f : G₁ →ₜ* G₂) :
    comap f (1 : GLConjClass G₂ r k) = 1 := by
  rw [← mk_one, comap_mk]; exact congr_arg mk (_root_.ContinuousMonoidHom.ext fun _ ↦ rfl)

/-- Pulling back along `ContinuousMonoidHom.id G` is the identity on `GLConjClass`. -/
@[simp, grind =]
lemma comap_id :
    comap (_root_.ContinuousMonoidHom.id G) =
      (_root_.id : GLConjClass G r k → GLConjClass G r k) := by
  funext q; induction q using induction_on
  exact congr_arg mk (_root_.ContinuousMonoidHom.ext fun _ ↦ rfl)

/-- Contravariant functoriality of `PaperLib.ContinuousMonoidHom.GLConjClass.comap`. -/
lemma comap_comp {G₁ G₂ G₃ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] [Monoid G₃] [TopologicalSpace G₃]
    (f₂ : G₂ →ₜ* G₃) (f₁ : G₁ →ₜ* G₂) (q : GLConjClass G₃ r k) :
    comap (f₂.comp f₁) q = comap f₁ (comap f₂ q) := by
  induction q using induction_on
  exact congr_arg mk (_root_.ContinuousMonoidHom.ext fun _ ↦ rfl)

/-- Canonical bijection $(e^{-1})^* : \mathrm{Rep}_{\mathrm{GL}_r}(G_1, k) \simeq
\mathrm{Rep}_{\mathrm{GL}_r}(G_2, k)$ induced by $e : G_1 \simeq_{\mathrm{t}}^* G_2$. -/
@[expose]
def congrEquiv {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] (e : G₁ ≃ₜ* G₂) :
    GLConjClass G₁ r k ≃ GLConjClass G₂ r k where
  toFun := comap (e.symm : G₂ →ₜ* G₁)
  invFun := comap (e : G₁ →ₜ* G₂)
  left_inv q := by
    rw [← comap_comp]
    have hid : (e.symm : G₂ →ₜ* G₁).comp (e : G₁ →ₜ* G₂) = _root_.ContinuousMonoidHom.id G₁ :=
      _root_.ContinuousMonoidHom.ext fun g ↦ e.symm_apply_apply g
    rw [hid, comap_id]; rfl
  right_inv q := by
    rw [← comap_comp]
    have hid : (e : G₁ →ₜ* G₂).comp (e.symm : G₂ →ₜ* G₁) = _root_.ContinuousMonoidHom.id G₂ :=
      _root_.ContinuousMonoidHom.ext fun g ↦ e.apply_symm_apply g
    rw [hid, comap_id]; rfl

/-- Forward evaluation of `congrEquiv e`. -/
@[simp]
lemma congrEquiv_apply {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] (e : G₁ ≃ₜ* G₂) (q : GLConjClass G₁ r k) :
    congrEquiv e q = comap (e.symm : G₂ →ₜ* G₁) q := rfl

/-- Inverse evaluation of `congrEquiv e`. -/
@[simp]
lemma congrEquiv_symm_apply {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] (e : G₁ ≃ₜ* G₂) (q : GLConjClass G₂ r k) :
    (congrEquiv e).symm q = comap (e : G₁ →ₜ* G₂) q := rfl

/-- `congrEquiv e` preserves the trivial representation class `1`. -/
lemma congrEquiv_one {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] (e : G₁ ≃ₜ* G₂) :
    congrEquiv e (1 : GLConjClass G₁ r k) = 1 := comap_one (e.symm : G₂ →ₜ* G₁)

/-- When $G$ carries the discrete topology, continuous $\mathrm{GL}_r(k)$-conjugacy classes coincide
canonically with algebraic $\mathrm{GL}_r(k)$-conjugacy classes. -/
@[expose]
def equivMonoidHomGLConjClass [DiscreteTopology G] :
    GLConjClass G r k ≃ MonoidHom.GLConjClass G r k where
  toFun := Quotient.map (sa := glConjSetoid G r k) (sb := MonoidHom.glConjSetoid G r k)
    _root_.ContinuousMonoidHom.toMonoidHom fun _ _ h ↦ h
  invFun := Quotient.map (sa := MonoidHom.glConjSetoid G r k) (sb := glConjSetoid G r k)
    (fun ρ : G →* GL (Fin r) k ↦ (⟨ρ, continuous_of_discreteTopology⟩ : G →ₜ* GL (Fin r) k))
    fun _ _ h ↦ h
  left_inv q := by induction q using induction_on; rfl
  right_inv q := by induction q using MonoidHom.GLConjClass.induction_on; rfl

/-- Forward evaluation of `equivMonoidHomGLConjClass` on `mk ρ`. -/
@[simp, grind =]
lemma equivMonoidHomGLConjClass_mk [DiscreteTopology G]
    (ρ : G →ₜ* GL (Fin r) k) :
    equivMonoidHomGLConjClass (mk ρ) = MonoidHom.GLConjClass.mk ρ.toMonoidHom := rfl

/-- Inverse evaluation of `equivMonoidHomGLConjClass` on `PaperLib.MonoidHom.GLConjClass.mk ρ`. -/
@[simp, grind =]
lemma equivMonoidHomGLConjClass_symm_mk [DiscreteTopology G]
    (ρ : G →* GL (Fin r) k) :
    equivMonoidHomGLConjClass.symm (MonoidHom.GLConjClass.mk ρ) =
      mk ⟨ρ, continuous_of_discreteTopology⟩ := rfl

/-- `equivMonoidHomGLConjClass` sends the trivial class `1` to `1`. -/
@[simp, grind =]
lemma equivMonoidHomGLConjClass_one [DiscreteTopology G] :
    equivMonoidHomGLConjClass (1 : GLConjClass G r k) = 1 := rfl

/-- Over a subsingleton monoid $G$, $\mathrm{Rep}_{\mathrm{GL}_r}(G, k)$ is a subsingleton. -/
instance instSubsingletonOfSubsingleton [Subsingleton G] : Subsingleton (GLConjClass G r k) where
  allEq q₁ q₂ := by
    induction q₁ using induction_on; induction q₂ using induction_on
    refine congr_arg mk (_root_.ContinuousMonoidHom.ext fun g ↦ ?_)
    rw [Subsingleton.elim g 1, map_one, map_one]

/-- At rank $r = 0$, $\mathrm{Rep}_{\mathrm{GL}_0}(G, k)$ is a subsingleton. -/
instance instSubsingletonZero : Subsingleton (GLConjClass G 0 k) where
  allEq q₁ q₂ := by
    induction q₁ using induction_on; induction q₂ using induction_on
    exact congr_arg mk
      (_root_.ContinuousMonoidHom.ext fun _ ↦ Units.ext (_root_.Matrix.ext fun i _ ↦ Fin.elim0 i))

end GLConjClass

end ContinuousGLConj

end ContinuousMonoidHom

/-! ### 2. Block-diagonal direct sums of matrices, representations, and conjugacy classes -/

namespace Matrix.GeneralLinearGroup

section BlockDiagSum

open _root_.Matrix.GeneralLinearGroup (frobeniusEnd frobeniusEnd_def map)

/-- Block-diagonal invertible matrix $\mathrm{diag}(A_1, A_2) \in \mathrm{GL}_{r_1 + r_2}(k)$ formed
by reindexing `TauCeti.fromBlocksGL` along `finSumFinEquiv`. -/
@[expose]
def blockDiagSum {r₁ r₂ : ℕ} {k : Type*} [Ring k]
    (A₁ : GL (Fin r₁) k) (A₂ : GL (Fin r₂) k) : GL (Fin (r₁ + r₂)) k :=
  finSumFinEquiv.reindexGL k (TauCeti.fromBlocksGL (A₁, A₂))

/-- Defining formula for `PaperLib.Matrix.GeneralLinearGroup.blockDiagSum`. -/
lemma blockDiagSum_def {r₁ r₂ : ℕ} {k : Type*} [Ring k]
    (A₁ : GL (Fin r₁) k) (A₂ : GL (Fin r₂) k) :
    blockDiagSum A₁ A₂ = finSumFinEquiv.reindexGL k (TauCeti.fromBlocksGL (A₁, A₂)) := rfl

/-- Underlying matrix of `PaperLib.Matrix.GeneralLinearGroup.blockDiagSum A₁ A₂`. -/
@[simp, grind =]
lemma val_blockDiagSum {r₁ r₂ : ℕ} {k : Type*} [Ring k]
    (A₁ : GL (Fin r₁) k) (A₂ : GL (Fin r₂) k) :
    (blockDiagSum A₁ A₂ : _root_.Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) k) =
      (_root_.Matrix.fromBlocks (A₁ : _root_.Matrix (Fin r₁) (Fin r₁) k) 0 0
        (A₂ : _root_.Matrix (Fin r₂) (Fin r₂) k)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [blockDiagSum_def, Equiv.coe_reindexGL, TauCeti.coe_fromBlocksGL]

/-- Block-diagonal embedding preserves the identity matrices. -/
@[simp, grind =]
theorem blockDiagSum_one_one (r₁ r₂ : ℕ) (k : Type*) [Ring k] :
    blockDiagSum (1 : GL (Fin r₁) k) (1 : GL (Fin r₂) k) = 1 := by
  rw [blockDiagSum_def, show ((1 : GL (Fin r₁) k), (1 : GL (Fin r₂) k)) = 1 from rfl,
    map_one, map_one]

/-- Block-diagonal embedding distributes over matrix multiplication. -/
@[simp, grind =]
theorem blockDiagSum_mul {r₁ r₂ : ℕ} {k : Type*} [Ring k]
    (A₁ B₁ : GL (Fin r₁) k) (A₂ B₂ : GL (Fin r₂) k) :
    blockDiagSum (A₁ * B₁) (A₂ * B₂) = blockDiagSum A₁ A₂ * blockDiagSum B₁ B₂ := by
  rw [blockDiagSum_def, blockDiagSum_def, blockDiagSum_def, ← map_mul, ← map_mul, Prod.mk_mul_mk]

/-- Block-diagonal embedding commutes with matrix inversion. -/
@[simp, grind =]
theorem blockDiagSum_inv {r₁ r₂ : ℕ} {k : Type*} [Ring k]
    (A₁ : GL (Fin r₁) k) (A₂ : GL (Fin r₂) k) :
    (blockDiagSum A₁ A₂)⁻¹ = blockDiagSum A₁⁻¹ A₂⁻¹ := by
  rw [blockDiagSum_def, blockDiagSum_def, ← map_inv, ← map_inv, Prod.inv_mk]

/-- Block-diagonal embedding commutes with entrywise ring homomorphisms $f : k \to k'$. -/
@[simp, grind =]
theorem map_blockDiagSum {r₁ r₂ : ℕ} {k k' : Type*} [CommRing k] [CommRing k']
    (f : k →+* k') (A₁ : GL (Fin r₁) k) (A₂ : GL (Fin r₂) k) :
    map f (blockDiagSum A₁ A₂) = blockDiagSum (map f A₁) (map f A₂) := by
  ext i j; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- Block-diagonal embedding commutes with `Matrix.GeneralLinearGroup.frobeniusEnd`. -/
@[simp, grind =]
theorem frobeniusEnd_blockDiagSum {r₁ r₂ : ℕ} {k : Type*} [CommRing k]
    (p : ℕ) [ExpChar k p] (n : ℕ) (A₁ : GL (Fin r₁) k) (A₂ : GL (Fin r₂) k) :
    frobeniusEnd (Fin (r₁ + r₂)) k p n (blockDiagSum A₁ A₂) =
      blockDiagSum (frobeniusEnd (Fin r₁) k p n A₁) (frobeniusEnd (Fin r₂) k p n A₂) := by
  rw [frobeniusEnd_def, frobeniusEnd_def, frobeniusEnd_def, map_blockDiagSum]

end BlockDiagSum

end Matrix.GeneralLinearGroup

namespace ContinuousMonoidHom

section BlockDiagSum

variable {G : Type*} [Monoid G] [TopologicalSpace G] {k : Type*} [CommRing k]
  [TopologicalSpace k] [DiscreteTopology k]

/-- Block-diagonal direct sum $\rho_1 \oplus \rho_2 : G \to \mathrm{GL}_{r_1 + r_2}(k)$ of two
continuous representations into discrete general linear groups. -/
@[expose]
def blockDiagSum {r₁ r₂ : ℕ} (ρ₁ : G →ₜ* GL (Fin r₁) k) (ρ₂ : G →ₜ* GL (Fin r₂) k) :
    G →ₜ* GL (Fin (r₁ + r₂)) k where
  toFun g := Matrix.GeneralLinearGroup.blockDiagSum (ρ₁ g) (ρ₂ g)
  map_one' := by simp
  map_mul' g h := by simp
  continuous_toFun := by
    have hcont : Continuous (fun p : GL (Fin r₁) k × GL (Fin r₂) k ↦
        Matrix.GeneralLinearGroup.blockDiagSum p.1 p.2) := continuous_of_discreteTopology
    exact hcont.comp (ρ₁.continuous.prodMk ρ₂.continuous)

/-- Defining formula for `PaperLib.ContinuousMonoidHom.blockDiagSum`. -/
lemma blockDiagSum_def {r₁ r₂ : ℕ} (ρ₁ : G →ₜ* GL (Fin r₁) k) (ρ₂ : G →ₜ* GL (Fin r₂) k) :
    (blockDiagSum ρ₁ ρ₂ : G → GL (Fin (r₁ + r₂)) k) =
      fun g ↦ Matrix.GeneralLinearGroup.blockDiagSum (ρ₁ g) (ρ₂ g) := rfl

/-- Evaluation of `PaperLib.ContinuousMonoidHom.blockDiagSum ρ₁ ρ₂` at `g : G`. -/
@[simp, grind =]
lemma blockDiagSum_apply {r₁ r₂ : ℕ} (ρ₁ : G →ₜ* GL (Fin r₁) k)
    (ρ₂ : G →ₜ* GL (Fin r₂) k) (g : G) :
    blockDiagSum ρ₁ ρ₂ g = Matrix.GeneralLinearGroup.blockDiagSum (ρ₁ g) (ρ₂ g) := rfl

/-- Block-diagonal direct sum of trivial continuous representations is trivial. -/
@[simp, grind =]
lemma blockDiagSum_one_one (r₁ r₂ : ℕ) :
    blockDiagSum (1 : G →ₜ* GL (Fin r₁) k) (1 : G →ₜ* GL (Fin r₂) k) = 1 := by ext g; simp

/-- Block-diagonal direct sum preserves `PaperLib.ContinuousMonoidHom.IsGLConj`. -/
lemma IsGLConj.blockDiagSum {r₁ r₂ : ℕ} {ρ₁ ρ₁' : G →ₜ* GL (Fin r₁) k}
    {ρ₂ ρ₂' : G →ₜ* GL (Fin r₂) k} (h₁ : IsGLConj ρ₁ ρ₁') (h₂ : IsGLConj ρ₂ ρ₂') :
    IsGLConj (blockDiagSum ρ₁ ρ₂) (blockDiagSum ρ₁' ρ₂') := by
  rcases h₁ with ⟨P₁, hP₁⟩; rcases h₂ with ⟨P₂, hP₂⟩
  refine ⟨Matrix.GeneralLinearGroup.blockDiagSum P₁ P₂, fun g ↦ ?_⟩
  simp [hP₁ g, hP₂ g, Matrix.GeneralLinearGroup.blockDiagSum_inv,
    ← Matrix.GeneralLinearGroup.blockDiagSum_mul]

namespace GLConjClass

/-- Block-diagonal direct sum $\oplus$ on $\mathrm{GL}$-conjugacy classes over a discrete ring. -/
@[expose]
def directSum {r₁ r₂ : ℕ} :
    GLConjClass G r₁ k → GLConjClass G r₂ k → GLConjClass G (r₁ + r₂) k :=
  Quotient.map₂ (sa := glConjSetoid G r₁ k) (sb := glConjSetoid G r₂ k)
    (sc := glConjSetoid G (r₁ + r₂) k)
    ContinuousMonoidHom.blockDiagSum fun _ _ h₁ _ _ h₂ ↦ IsGLConj.blockDiagSum h₁ h₂

/-- Defining formula for `PaperLib.ContinuousMonoidHom.GLConjClass.directSum`. -/
lemma directSum_def {r₁ r₂ : ℕ} (q₁ : GLConjClass G r₁ k) (q₂ : GLConjClass G r₂ k) :
    directSum q₁ q₂ = Quotient.map₂ (sa := glConjSetoid G r₁ k) (sb := glConjSetoid G r₂ k)
      (sc := glConjSetoid G (r₁ + r₂) k) ContinuousMonoidHom.blockDiagSum
      (fun _ _ h₁ _ _ h₂ ↦ IsGLConj.blockDiagSum h₁ h₂) q₁ q₂ := rfl

/-- Action of `GLConjClass.directSum` on representatives `mk ρ₁` and `mk ρ₂`. -/
@[simp, grind =]
lemma directSum_mk {r₁ r₂ : ℕ} (ρ₁ : G →ₜ* GL (Fin r₁) k)
    (ρ₂ : G →ₜ* GL (Fin r₂) k) :
    directSum (mk ρ₁) (mk ρ₂) = mk (ContinuousMonoidHom.blockDiagSum ρ₁ ρ₂) := rfl

/-- The direct sum of trivial representation classes is the trivial representation class. -/
@[simp, grind =]
theorem directSum_one_one (r₁ r₂ : ℕ) :
    directSum (1 : GLConjClass G r₁ k) (1 : GLConjClass G r₂ k) = 1 := by
  rw [← mk_one, ← mk_one, directSum_mk, blockDiagSum_one_one, mk_one]

/-- Block-diagonal direct sum on conjugacy classes commutes with contravariant pullback $f^*$. -/
@[simp, grind =]
theorem comap_directSum {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] {r₁ r₂ : ℕ} (f : G₁ →ₜ* G₂)
    (q₁ : GLConjClass G₂ r₁ k) (q₂ : GLConjClass G₂ r₂ k) :
    comap f (directSum q₁ q₂) = directSum (comap f q₁) (comap f q₂) := by
  induction q₁ using induction_on; induction q₂ using induction_on
  exact congr_arg (mk (G := G₁) (r := r₁ + r₂) (k := k))
    (_root_.ContinuousMonoidHom.ext fun _ ↦ rfl)

end GLConjClass

end BlockDiagSum

/-! ### 3. Compact-group finite-quotient factorization and rank-one characters -/

section QuotientMapDescent

variable {G : Type*} [Group G] [TopologicalSpace G] {r : ℕ} {k : Type*} [CommRing k]
  [TopologicalSpace k]

/-- The canonical projection $\pi_N : G \to G / N$ onto a normal quotient is a quotient map. -/
theorem isQuotientMap_quotientMk (N : Subgroup G) [N.Normal] :
    Topology.IsQuotientMap (QuotientGroup.mk' N) := QuotientGroup.isQuotientMap_mk N

/-- `Subgroup.quotientMkContinuousMonoidHom N` is a topological quotient map. -/
theorem isQuotientMap_quotientMkContinuousMonoidHom (N : Subgroup G) [N.Normal] :
    Topology.IsQuotientMap (Subgroup.quotientMkContinuousMonoidHom N) := by
  have hfn : (Subgroup.quotientMkContinuousMonoidHom N : G → G ⧸ N) = QuotientGroup.mk' N := by
    ext g; simp
  rw [hfn]; exact isQuotientMap_quotientMk N

/-- Precomposition with $\pi_N : G \to G / N$ identifies continuous representations
$G / N \to \mathrm{GL}_r(k)$ bijectively with continuous representations $\rho : G \to
\mathrm{GL}_r(k)$ satisfying $N \le \ker(\rho)$, bridging
`ContinuousMonoidHom.homEquivOfIsQuotientMap`. -/
noncomputable def quotientOpenNormalEquiv (N : Subgroup G) [N.Normal] :
    (G ⧸ N →ₜ* GL (Fin r) k) ≃ {ρ : G →ₜ* GL (Fin r) k // N ≤ (ρ : G →* GL (Fin r) k).ker} :=
  (_root_.ContinuousMonoidHom.homEquivOfIsQuotientMap
    (Subgroup.quotientMkContinuousMonoidHom N)
    (isQuotientMap_quotientMkContinuousMonoidHom N)).trans
    (Equiv.subtypeEquivRight fun ρ ↦ by simp [QuotientGroup.ker_mk'])

/-- Forward evaluation of `quotientOpenNormalEquiv N`. -/
@[simp]
lemma quotientOpenNormalEquiv_apply_coe (N : Subgroup G) [N.Normal]
    (ρbar : G ⧸ N →ₜ* GL (Fin r) k) :
    ((quotientOpenNormalEquiv N ρbar :
      {ρ : G →ₜ* GL (Fin r) k // N ≤ (ρ : G →* GL (Fin r) k).ker}) : G →ₜ* GL (Fin r) k) =
      ρbar.comp (Subgroup.quotientMkContinuousMonoidHom N) := by simp [quotientOpenNormalEquiv]

/-- Composing `(quotientOpenNormalEquiv N).symm ρ` with the quotient projection recovers `ρ`. -/
@[simp]
lemma quotientOpenNormalEquiv_symm_comp (N : Subgroup G) [N.Normal]
    (ρ : {ρ : G →ₜ* GL (Fin r) k // N ≤ (ρ : G →* GL (Fin r) k).ker}) :
    ((quotientOpenNormalEquiv N).symm ρ).comp (Subgroup.quotientMkContinuousMonoidHom N) = ρ.1 := by
  simp [quotientOpenNormalEquiv]

/-- Every continuous representation $\rho : G \to \mathrm{GL}_r(k)$ whose kernel contains a normal
subgroup $N \trianglelefteq G$ factors uniquely through a continuous homomorphism
$\bar{\rho} : G / N \to \mathrm{GL}_r(k)$. -/
theorem existsUnique_quotient_comp_eq (N : Subgroup G) [N.Normal]
    (ρ : G →ₜ* GL (Fin r) k) (hN : N ≤ (ρ : G →* GL (Fin r) k).ker) :
    ∃! ρbar : G ⧸ N →ₜ* GL (Fin r) k,
      ρbar.comp ⟨QuotientGroup.mk' N, continuous_quot_mk⟩ = ρ := by
  have hmk : (⟨QuotientGroup.mk' N, continuous_quot_mk⟩ : G →ₜ* G ⧸ N) =
      Subgroup.quotientMkContinuousMonoidHom N :=
    _root_.ContinuousMonoidHom.ext fun g ↦ by
      change QuotientGroup.mk' N g = Subgroup.quotientMkContinuousMonoidHom N g; simp
  rw [hmk]
  have hker : ((Subgroup.quotientMkContinuousMonoidHom N : G →* G ⧸ N)).ker ≤
      (ρ : G →* GL (Fin r) k).ker := by simpa [QuotientGroup.ker_mk'] using hN
  refine ⟨_root_.ContinuousMonoidHom.liftOfIsQuotientMap
    (Subgroup.quotientMkContinuousMonoidHom N)
    (isQuotientMap_quotientMkContinuousMonoidHom N) ρ hker,
    _root_.ContinuousMonoidHom.liftOfIsQuotientMap_comp
      (Subgroup.quotientMkContinuousMonoidHom N)
      (isQuotientMap_quotientMkContinuousMonoidHom N) ρ hker,
    fun ρbar hρbar ↦ _root_.ContinuousMonoidHom.liftOfIsQuotientMap_unique
      (Subgroup.quotientMkContinuousMonoidHom N)
      (isQuotientMap_quotientMkContinuousMonoidHom N) ρ hker ρbar hρbar⟩

end QuotientMapDescent

section CompactQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {r : ℕ} {k : Type*} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- Any continuous representation $\rho : G \to \mathrm{GL}_r(k)$ from a topological group into a
discrete general linear group has open kernel. -/
theorem isOpen_ker_of_discreteTopology (ρ : G →ₜ* GL (Fin r) k) :
    IsOpen ((ρ : G →* GL (Fin r) k).ker : Set G) :=
  (_root_.MonoidHom.continuous_iff_isOpen_ker (ρ : G →* GL (Fin r) k)).mp ρ.continuous

/-- The quotient of a topological group $G$ by an open subgroup $N$ carries the discrete
topology. -/
theorem discreteTopology_quotient_of_isOpen (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN

/-- For a continuous representation $\rho : G \to \mathrm{GL}_r(k)$ into a discrete general linear
group, the quotient $G / \ker(\rho)$ carries the discrete topology. -/
theorem discreteTopology_quotient_ker (ρ : G →ₜ* GL (Fin r) k) :
    DiscreteTopology (G ⧸ (ρ : G →* GL (Fin r) k).ker) :=
  discreteTopology_quotient_of_isOpen _ (isOpen_ker_of_discreteTopology ρ)

/-- The quotient of a compact topological group $G$ by any open subgroup $N$ is finite. -/
theorem finite_quotient_of_isOpen [CompactSpace G] (N : Subgroup G) (hN : IsOpen (N : Set G)) :
    Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN

/-- For a continuous representation $\rho : G \to \mathrm{GL}_r(k)$ of a compact topological group
into a discrete general linear group, the quotient group $G / \ker(\rho)$ is finite. -/
theorem finite_quotient_ker [CompactSpace G] (ρ : G →ₜ* GL (Fin r) k) :
    Finite (G ⧸ (ρ : G →* GL (Fin r) k).ker) :=
  finite_quotient_of_isOpen _ (isOpen_ker_of_discreteTopology ρ)

end CompactQuotient

end ContinuousMonoidHom

namespace Matrix.GeneralLinearGroup

section RankOne

/-- Canonical group isomorphism $\varepsilon_k : \mathrm{GL}_1(k) \simeq^* k^\times$ extracting the
$(0, 0)$-entry of an invertible $1 \times 1$ matrix, with inverse $u \mapsto (u)$. -/
@[expose]
def finOneMulEquivUnits (k : Type*) [CommRing k] : GL (Fin 1) k ≃* kˣ where
  toFun A :=
    { val := (A : _root_.Matrix (Fin 1) (Fin 1) k) 0 0
      inv := ((A⁻¹ : GL (Fin 1) k) : _root_.Matrix (Fin 1) (Fin 1) k) 0 0
      val_inv := by simpa [_root_.Matrix.mul_apply] using _root_.Matrix.ext_iff.mpr A.val_inv 0 0
      inv_val := by simpa [_root_.Matrix.mul_apply] using _root_.Matrix.ext_iff.mpr A.inv_val 0 0 }
  invFun u :=
    { val := _root_.Matrix.of fun _ _ ↦ (u : k)
      inv := _root_.Matrix.of fun _ _ ↦ (↑u⁻¹ : k)
      val_inv := by
        ext i j
        simp [_root_.Matrix.mul_apply, _root_.Matrix.one_apply,
          Subsingleton.elim i 0, Subsingleton.elim j 0]
      inv_val := by
        ext i j
        simp [_root_.Matrix.mul_apply, _root_.Matrix.one_apply,
          Subsingleton.elim i 0, Subsingleton.elim j 0] }
  left_inv A := by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
  right_inv u := by ext; rfl
  map_mul' A B := by ext; simp [_root_.Matrix.mul_apply]

/-- Forward evaluation of `finOneMulEquivUnits k` extracts the `(0, 0)`-entry. -/
@[simp, grind =]
lemma val_finOneMulEquivUnits_apply {k : Type*} [CommRing k] (A : GL (Fin 1) k) :
    (finOneMulEquivUnits k A : k) = (A : _root_.Matrix (Fin 1) (Fin 1) k) 0 0 := rfl

/-- Inverse evaluation of `finOneMulEquivUnits k` builds the `1 × 1` matrix `(u)`. -/
@[simp, grind =]
lemma val_finOneMulEquivUnits_symm_apply {k : Type*} [CommRing k]
    (u : kˣ) (i j : Fin 1) :
    ((finOneMulEquivUnits k).symm u : _root_.Matrix (Fin 1) (Fin 1) k) i j = (u : k) := rfl

/-- Over a commutative ring $k$, the rank-one general linear group $\mathrm{GL}_1(k)$ is abelian. -/
theorem mul_comm_fin_one {k : Type*} [CommRing k] (A B : GL (Fin 1) k) : A * B = B * A :=
  (finOneMulEquivUnits k).injective (by rw [map_mul, map_mul, mul_comm])

end RankOne

end Matrix.GeneralLinearGroup

namespace ContinuousMonoidHom

section RankOne

variable {G : Type*} [Monoid G] [TopologicalSpace G] {k : Type*} [CommRing k] [TopologicalSpace k]

/-- Two continuous rank-one representations over a commutative ring $k$ are
$\mathrm{GL}_1(k)$-conjugate if and only if they are equal. -/
theorem isGLConj_fin_one_iff_eq {ρ₁ ρ₂ : G →ₜ* GL (Fin 1) k} :
    IsGLConj ρ₁ ρ₂ ↔ ρ₁ = ρ₂ := by
  refine ⟨fun ⟨P, hP⟩ ↦ _root_.ContinuousMonoidHom.ext fun g ↦ ?_, fun h ↦ h ▸ IsGLConj.refl ρ₁⟩
  rw [hP g, Matrix.GeneralLinearGroup.mul_comm_fin_one (P⁻¹ * ρ₂ g) P, ← mul_assoc,
    mul_inv_cancel, one_mul]

variable (k) in
/-- Continuous multiplicative equivalence $\mathrm{GL}_1(k) \simeq_{\mathrm{t}}^* k^\times$ when $k$
carries the discrete topology. -/
@[expose]
def finOneContinuousMulEquivUnits [DiscreteTopology k] : GL (Fin 1) k ≃ₜ* kˣ where
  __ := Matrix.GeneralLinearGroup.finOneMulEquivUnits k
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Forward evaluation of `finOneContinuousMulEquivUnits k`. -/
@[simp]
lemma finOneContinuousMulEquivUnits_apply [DiscreteTopology k] (A : GL (Fin 1) k) :
    finOneContinuousMulEquivUnits k A = Matrix.GeneralLinearGroup.finOneMulEquivUnits k A := rfl

/-- Inverse evaluation of `finOneContinuousMulEquivUnits k`. -/
@[simp]
lemma finOneContinuousMulEquivUnits_symm_apply [DiscreteTopology k] (u : kˣ) :
    (finOneContinuousMulEquivUnits k).symm u =
      (Matrix.GeneralLinearGroup.finOneMulEquivUnits k).symm u := rfl

namespace GLConjClass

/-- Canonical bijection $\Psi_{G, k} : \mathrm{Rep}_{\mathrm{GL}_1}(G, k) \simeq
\mathrm{Hom}_{\mathrm{cont}}(G, k^\times)$ sending $[\rho]$ to $\varepsilon_k \circ \rho$ over a
discrete commutative ring $k$. -/
@[expose]
def rankOneEquivContinuousChar [DiscreteTopology k] : GLConjClass G 1 k ≃ (G →ₜ* kˣ) where
  toFun := Quotient.lift (s := glConjSetoid G 1 k)
    (fun ρ : G →ₜ* GL (Fin 1) k ↦ (finOneContinuousMulEquivUnits k : GL (Fin 1) k →ₜ* kˣ).comp ρ)
    fun _ _ h ↦ by rw [isGLConj_fin_one_iff_eq.mp h]
  invFun χ := mk (((finOneContinuousMulEquivUnits k).symm : kˣ →ₜ* GL (Fin 1) k).comp χ)
  left_inv q := by
    induction q using induction_on with | h ρ =>
    exact congr_arg mk (_root_.ContinuousMonoidHom.ext fun g ↦
      (Matrix.GeneralLinearGroup.finOneMulEquivUnits k).symm_apply_apply (ρ g))
  right_inv χ := _root_.ContinuousMonoidHom.ext fun g ↦
    (Matrix.GeneralLinearGroup.finOneMulEquivUnits k).apply_symm_apply (χ g)

/-- Evaluation of `rankOneEquivContinuousChar` on `mk ρ`. -/
@[simp, grind =]
lemma rankOneEquivContinuousChar_mk [DiscreteTopology k]
    (ρ : G →ₜ* GL (Fin 1) k) :
    rankOneEquivContinuousChar (mk ρ) =
      (finOneContinuousMulEquivUnits k : GL (Fin 1) k →ₜ* kˣ).comp ρ := rfl

/-- Pointwise evaluation of `rankOneEquivContinuousChar (mk ρ)` at `g : G`. -/
@[grind =]
lemma rankOneEquivContinuousChar_mk_apply [DiscreteTopology k]
    (ρ : G →ₜ* GL (Fin 1) k) (g : G) :
    rankOneEquivContinuousChar (mk ρ) g =
      Matrix.GeneralLinearGroup.finOneMulEquivUnits k (ρ g) := rfl

/-- Inverse evaluation of `rankOneEquivContinuousChar` on a continuous character `χ`. -/
@[simp, grind =]
lemma rankOneEquivContinuousChar_symm_apply [DiscreteTopology k]
    (χ : G →ₜ* kˣ) :
    rankOneEquivContinuousChar.symm χ =
      mk (((finOneContinuousMulEquivUnits k).symm : kˣ →ₜ* GL (Fin 1) k).comp χ) := rfl

/-- `rankOneEquivContinuousChar` maps $[1]$ to the trivial continuous character $1$. -/
@[simp, grind =]
theorem rankOneEquivContinuousChar_one [DiscreteTopology k] :
    rankOneEquivContinuousChar (1 : GLConjClass G 1 k) = 1 := by ext g; simp [← mk_one]

/-- `rankOneEquivContinuousChar` commutes with contravariant pullback $f^*$. -/
@[simp, grind =]
theorem rankOneEquivContinuousChar_comap [DiscreteTopology k]
    {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁] [Monoid G₂] [TopologicalSpace G₂]
    (f : G₁ →ₜ* G₂) (q : GLConjClass G₂ 1 k) :
    rankOneEquivContinuousChar (comap f q) = (rankOneEquivContinuousChar q).comp f := by
  induction q using induction_on; ext g; simp

end GLConjClass

end RankOne

/-! ### 4. Entrywise Frobenius twists, Frobenius periodicity, and finite-field rationality -/

section FrobeniusPeriodicity

variable {G : Type*} [Monoid G] [TopologicalSpace G] {r : ℕ}
  {k : Type*} [CommRing k] [TopologicalSpace k] [DiscreteTopology k]

/-- Entrywise Frobenius twisting preserves `PaperLib.ContinuousMonoidHom.IsGLConj`. -/
lemma IsGLConj.frobeniusTwist (p n : ℕ) [ExpChar k p]
    {ρ₁ ρ₂ : G →ₜ* GL (Fin r) k} (h : IsGLConj ρ₁ ρ₂) :
    IsGLConj (_root_.ContinuousMonoidHom.frobeniusTwist p n ρ₁)
      (_root_.ContinuousMonoidHom.frobeniusTwist p n ρ₂) := by
  rcases h with ⟨P, hP⟩
  exact ⟨_root_.Matrix.GeneralLinearGroup.frobeniusEnd (Fin r) k p n P,
    fun g ↦ by simp [hP g, map_mul, map_inv]⟩

namespace GLConjClass

/-- The $n$-fold iterated Frobenius twist $\mathrm{Frob}_p^n :
\mathrm{Rep}_{\mathrm{GL}_r}(G, k) \to \mathrm{Rep}_{\mathrm{GL}_r}(G, k)$ sending
$[\rho] \mapsto [\rho^{(p^n)}]$ in exponential characteristic $p$. -/
@[expose]
def frobeniusTwist (p n : ℕ) [ExpChar k p] : GLConjClass G r k → GLConjClass G r k :=
  Quotient.map (sa := glConjSetoid G r k) (sb := glConjSetoid G r k)
    (_root_.ContinuousMonoidHom.frobeniusTwist p n)
    fun (_ _ : G →ₜ* GL (Fin r) k) h ↦ IsGLConj.frobeniusTwist p n h

/-- Defining formula for `GLConjClass.frobeniusTwist`. -/
lemma frobeniusTwist_def (p n : ℕ) [ExpChar k p] (q : GLConjClass G r k) :
    q.frobeniusTwist p n = Quotient.map (sa := glConjSetoid G r k) (sb := glConjSetoid G r k)
      (_root_.ContinuousMonoidHom.frobeniusTwist p n)
      (fun (_ _ : G →ₜ* GL (Fin r) k) h ↦ IsGLConj.frobeniusTwist p n h) q := rfl

/-- Action of `GLConjClass.frobeniusTwist` on a representative `mk ρ`. -/
@[simp, grind =]
lemma frobeniusTwist_mk (p n : ℕ) [ExpChar k p] (ρ : G →ₜ* GL (Fin r) k) :
    (mk ρ).frobeniusTwist p n = mk (_root_.ContinuousMonoidHom.frobeniusTwist p n ρ) := rfl

/-- The single-step Frobenius twist $\mathrm{Frob}_p \coloneqq \mathrm{Frob}_p^1$ on
$\mathrm{Rep}_{\mathrm{GL}_r}(G, k)$. -/
@[expose]
def frobeniusMap (p : ℕ) [ExpChar k p] : GLConjClass G r k → GLConjClass G r k :=
  frobeniusTwist p 1

/-- At exponent $0$, the Frobenius twist on conjugacy classes is the identity map. -/
@[simp, grind =]
theorem frobeniusTwist_zero (p : ℕ) [ExpChar k p] (q : GLConjClass G r k) :
    q.frobeniusTwist p 0 = q := by induction q using induction_on; simp

/-- Addition law $\mathrm{Frob}_p^{m + n} = \mathrm{Frob}_p^m \circ \mathrm{Frob}_p^n$. -/
theorem frobeniusTwist_add (p m n : ℕ) [ExpChar k p] (q : GLConjClass G r k) :
    q.frobeniusTwist p (m + n) = (q.frobeniusTwist p n).frobeniusTwist p m := by
  induction q using induction_on; simp [_root_.ContinuousMonoidHom.frobeniusTwist_add]

/-- The $n$-th iterate of `frobeniusMap p` coincides with `frobeniusTwist p n`. -/
@[simp, grind =]
theorem iterate_frobeniusMap_eq_frobeniusTwist (p n : ℕ) [ExpChar k p] :
    (frobeniusMap p : GLConjClass G r k → GLConjClass G r k)^[n] = frobeniusTwist p n := by
  funext q; induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, show frobeniusMap p = frobeniusTwist p 1 from rfl,
      ← frobeniusTwist_add, add_comm]

/-- The Frobenius twist fixes the trivial representation class $[1]$. -/
@[simp, grind =]
theorem frobeniusTwist_one (p n : ℕ) [ExpChar k p] :
    (1 : GLConjClass G r k).frobeniusTwist p n = 1 := by
  rw [← mk_one, frobeniusTwist_mk]
  exact congr_arg mk (_root_.ContinuousMonoidHom.ext fun _ ↦ by simp)

/-- The Frobenius twist distributes over block-diagonal direct sums $\oplus$. -/
@[simp, grind =]
theorem frobeniusTwist_directSum {r₁ r₂ : ℕ} (p n : ℕ) [ExpChar k p]
    (q₁ : GLConjClass G r₁ k) (q₂ : GLConjClass G r₂ k) :
    (directSum q₁ q₂).frobeniusTwist p n =
      directSum (q₁.frobeniusTwist p n) (q₂.frobeniusTwist p n) := by
  induction q₁ using induction_on; induction q₂ using induction_on
  rw [directSum_mk, frobeniusTwist_mk, frobeniusTwist_mk, frobeniusTwist_mk, directSum_mk]
  exact congr_arg mk (_root_.ContinuousMonoidHom.ext fun _ ↦ by simp)

/-- The Frobenius twist commutes with contravariant pullback $f^*$. -/
@[simp, grind =]
theorem comap_frobeniusTwist {G₁ G₂ : Type*} [Monoid G₁] [TopologicalSpace G₁]
    [Monoid G₂] [TopologicalSpace G₂] (p n : ℕ) [ExpChar k p]
    (f : G₁ →ₜ* G₂) (q : GLConjClass G₂ r k) :
    comap f (q.frobeniusTwist p n) = (comap f q).frobeniusTwist p n := by
  induction q using induction_on
  exact congr_arg (mk (G := G₁) (r := r) (k := k))
    (_root_.ContinuousMonoidHom.ext fun _ ↦ rfl)

/-- A representation class $q \in \mathrm{Rep}_{\mathrm{GL}_r}(G, k)$ is Frobenius-periodic at $n$
if $n > 0$ and $(\mathrm{Frob}_p)^{[n]}(q) = q$. -/
@[expose]
def IsFrobeniusPeriodicAt (p n : ℕ) [ExpChar k p] (q : GLConjClass G r k) : Prop :=
  0 < n ∧ Function.IsPeriodicPt (frobeniusMap p) n q

/-- Characterization of `q.IsFrobeniusPeriodicAt p n` via `q.frobeniusTwist p n = q`. -/
@[grind =]
lemma isFrobeniusPeriodicAt_iff (p n : ℕ) [ExpChar k p] {q : GLConjClass G r k} :
    q.IsFrobeniusPeriodicAt p n ↔ 0 < n ∧ q.frobeniusTwist p n = q := by
  rw [IsFrobeniusPeriodicAt, Function.IsPeriodicPt, Function.IsFixedPt,
    iterate_frobeniusMap_eq_frobeniusTwist]

/-- A representation class $q$ is Frobenius-periodic if it is Frobenius-periodic at some $n > 0$. -/
@[expose]
def IsFrobeniusPeriodic (p : ℕ) [ExpChar k p] (q : GLConjClass G r k) : Prop :=
  ∃ n : ℕ, q.IsFrobeniusPeriodicAt p n

/-- Characterization of `q.IsFrobeniusPeriodic p` via existence of a positive period `n`. -/
@[grind =]
lemma isFrobeniusPeriodic_iff (p : ℕ) [ExpChar k p] {q : GLConjClass G r k} :
    q.IsFrobeniusPeriodic p ↔ ∃ n > 0, q.frobeniusTwist p n = q := by
  simp only [IsFrobeniusPeriodic, isFrobeniusPeriodicAt_iff]

/-- Minimal Frobenius period $\mathrm{per}_p(q) \in \mathbb{N}$ of $q$ under `frobeniusMap p`
(equal to $0$ when $q$ is not Frobenius-periodic). -/
@[expose]
noncomputable def minimalFrobeniusPeriod (p : ℕ) [ExpChar k p] (q : GLConjClass G r k) : ℕ :=
  Function.minimalPeriod (frobeniusMap p) q

/-- `minimalFrobeniusPeriod` is positive iff `q` is Frobenius-periodic. -/
@[simp, grind =]
lemma minimalFrobeniusPeriod_pos_iff (p : ℕ) [ExpChar k p]
    {q : GLConjClass G r k} : 0 < q.minimalFrobeniusPeriod p ↔ q.IsFrobeniusPeriodic p := by
  rw [minimalFrobeniusPeriod, Function.minimalPeriod_pos_iff_mem_periodicPts]
  simp [IsFrobeniusPeriodic, isFrobeniusPeriodicAt_iff, Function.mem_periodicPts,
    Function.IsPeriodicPt, Function.IsFixedPt]

/-- `minimalFrobeniusPeriod` equals `1` iff `q` is fixed by the single-step Frobenius twist. -/
@[simp, grind =]
lemma minimalFrobeniusPeriod_eq_one_iff (p : ℕ) [ExpChar k p]
    {q : GLConjClass G r k} : q.minimalFrobeniusPeriod p = 1 ↔ q.frobeniusTwist p 1 = q := by
  rw [minimalFrobeniusPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt]; rfl

/-- Under $\Psi_{G, k}$, `frobeniusTwist p n` raises continuous characters to the $p^n$-th power. -/
@[simp, grind =]
theorem rankOneEquivContinuousChar_frobeniusTwist (p n : ℕ) [ExpChar k p]
    (q : GLConjClass G 1 k) :
    rankOneEquivContinuousChar (q.frobeniusTwist p n) =
      rankOneEquivContinuousChar q ^ (p ^ n) := by induction q using induction_on; ext g; simp

end GLConjClass

end FrobeniusPeriodicity

namespace GLConjClass

section PeriodSetsAndCounts

variable (G : Type*) [Monoid G] [TopologicalSpace G] (r p : ℕ)
  (k : Type*) [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [ExpChar k p] (n : ℕ)

/-- The period-dividing representation set $\mathrm{Rep}_{\mathrm{GL}_r}^{\mid n}(G, p, k) =
\{ q \in \mathrm{Rep}_{\mathrm{GL}_r}(G, k) : (\mathrm{Frob}_p)^{[n]}(q) = q \}$. -/
@[expose]
def periodDividingSet : Set (GLConjClass G r k) := {q | (frobeniusMap p)^[n] q = q}

/-- The exact-period representation set $\mathrm{Rep}_{\mathrm{GL}_r}^{= n}(G, p, k) =
\{ q \in \mathrm{Rep}_{\mathrm{GL}_r}(G, k) : n > 0 \text{ and } \mathrm{per}_p(q) = n \}$. -/
@[expose]
def exactPeriodSet : Set (GLConjClass G r k) := {q | 0 < n ∧ q.minimalFrobeniusPeriod p = n}

/-- Cardinality $M_r^{\mid n}(G, p, k)$ of `periodDividingSet G r p k n` via `Nat.card` ($0$ when
infinite). -/
@[expose]
noncomputable def periodDividingCount : ℕ := Nat.card (periodDividingSet G r p k n)

/-- Cardinality $M_r^{= n}(G, p, k)$ of `exactPeriodSet G r p k n` via `Nat.card` ($0$ when
infinite). -/
@[expose]
noncomputable def exactPeriodCount : ℕ := Nat.card (exactPeriodSet G r p k n)

end PeriodSetsAndCounts

section PeriodSetsLemmas

variable {G : Type*} [Monoid G] [TopologicalSpace G] {r : ℕ} (p : ℕ)
  {k : Type*} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [ExpChar k p]

/-- Membership in `periodDividingSet G r p k n` is invariance under `frobeniusTwist p n`. -/
@[simp, grind =]
lemma mem_periodDividingSet_iff (n : ℕ) {q : GLConjClass G r k} :
    q ∈ periodDividingSet G r p k n ↔ q.frobeniusTwist p n = q := by simp [periodDividingSet]

/-- Membership in `exactPeriodSet G r p k n` is `0 < n ∧ q.minimalFrobeniusPeriod p = n`. -/
@[grind =]
lemma mem_exactPeriodSet_iff (n : ℕ) {q : GLConjClass G r k} :
    q ∈ exactPeriodSet G r p k n ↔ 0 < n ∧ q.minimalFrobeniusPeriod p = n := Iff.rfl

/-- The exact-period representation set at `n = 0` is empty. -/
@[simp, grind =]
lemma exactPeriodSet_zero : exactPeriodSet G r p k 0 = ∅ := by
  ext q; simp [mem_exactPeriodSet_iff]

/-- Defining formula for `GLConjClass.periodDividingCount`. -/
lemma periodDividingCount_def (n : ℕ) :
    periodDividingCount G r p k n = Nat.card (periodDividingSet G r p k n) := rfl

/-- Defining formula for `GLConjClass.exactPeriodCount`. -/
lemma exactPeriodCount_def (n : ℕ) :
    exactPeriodCount G r p k n = Nat.card (exactPeriodSet G r p k n) := rfl

/-- The exact-period representation count at `n = 0` vanishes. -/
@[simp, grind =]
lemma exactPeriodCount_zero : exactPeriodCount G r p k 0 = 0 := by
  simp [exactPeriodCount_def]

end PeriodSetsLemmas

/-- Canonical bijection identifying $\mathrm{Rep}_{\mathrm{GL}_1}^{\mid n}(G, p, k)$ with
$\{ \chi \in \mathrm{Hom}_{\mathrm{cont}}(G, k^\times) : \chi^{p^n} = \chi \}$. -/
@[expose]
def periodDividingSetRankOneEquiv (G : Type*) [Monoid G] [TopologicalSpace G] (p : ℕ)
    (k : Type*) [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [ExpChar k p] (n : ℕ) :
    periodDividingSet G 1 p k n ≃ {χ : G →ₜ* kˣ // χ ^ (p ^ n) = χ} :=
  Equiv.subtypeEquiv rankOneEquivContinuousChar fun q ↦ by
    rw [mem_periodDividingSet_iff, ← rankOneEquivContinuousChar.injective.eq_iff,
      rankOneEquivContinuousChar_frobeniusTwist]

/-- Underlying character of `periodDividingSetRankOneEquiv G p k n q`. -/
@[simp]
lemma periodDividingSetRankOneEquiv_apply_coe {G : Type*} [Monoid G] [TopologicalSpace G]
    (p : ℕ) {k : Type*} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [ExpChar k p]
    (n : ℕ) (q : periodDividingSet G 1 p k n) :
    (periodDividingSetRankOneEquiv G p k n q : G →ₜ* kˣ) = rankOneEquivContinuousChar q.1 := rfl

/-- Underlying representation class of `(periodDividingSetRankOneEquiv G p k n).symm χ`. -/
@[simp]
lemma periodDividingSetRankOneEquiv_symm_apply_coe {G : Type*} [Monoid G]
    [TopologicalSpace G] (p : ℕ) {k : Type*} [CommRing k] [TopologicalSpace k]
    [DiscreteTopology k] [ExpChar k p] (n : ℕ) (χ : {χ : G →ₜ* kˣ // χ ^ (p ^ n) = χ}) :
    ((periodDividingSetRankOneEquiv G p k n).symm χ : GLConjClass G 1 k) =
      rankOneEquivContinuousChar.symm χ.1 := rfl

section FrobeniusDefs

variable {G : Type*} [Monoid G] [TopologicalSpace G] {r : ℕ} {k : Type*} [CommRing k]
  [TopologicalSpace k]

/-- Defining formula for `GLConjClass.frobeniusMap`. -/
lemma frobeniusMap_def (p : ℕ) [ExpChar k p] [DiscreteTopology k] :
    frobeniusMap p = (frobeniusTwist p 1 : GLConjClass G r k → GLConjClass G r k) := rfl

/-- Evaluation of `GLConjClass.frobeniusMap p` on a class `q`. -/
@[simp, grind =]
lemma frobeniusMap_apply (p : ℕ) [ExpChar k p] [DiscreteTopology k]
    (q : GLConjClass G r k) : frobeniusMap p q = q.frobeniusTwist p 1 := rfl

/-- Defining formula for `GLConjClass.minimalFrobeniusPeriod`. -/
lemma minimalFrobeniusPeriod_def (p : ℕ) [ExpChar k p] [DiscreteTopology k]
    (q : GLConjClass G r k) :
    q.minimalFrobeniusPeriod p = Function.minimalPeriod (frobeniusMap p) q := rfl

end FrobeniusDefs

/-- Over an algebraically closed discrete field $k$ of prime characteristic $p$, for $n > 0$ and
any ring homomorphism $\varphi : \mathbb{F}_{p^n} \to k$, a continuous representation class
$[\rho] \in \mathrm{Rep}_{\mathrm{GL}_r}(G, k)$ is fixed by $\mathrm{Frob}_p^n$ if and only if
$[\rho] = [\varphi_* \circ \rho_0]$ for some continuous representation
$\rho_0 : G \to \mathrm{GL}_r(\mathbb{F}_{p^n})$. -/
theorem frobeniusTwist_mk_eq_self_iff_exists_galoisField
    {G : Type*} [Monoid G] [TopologicalSpace G] {r : ℕ}
    {k : Type*} [Field k] [IsAlgClosed k] [TopologicalSpace k] [DiscreteTopology k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {n : ℕ} (hn : 0 < n) (φ : GaloisField p n →+* k)
    [TopologicalSpace (GaloisField p n)] [DiscreteTopology (GaloisField p n)]
    (ρ : G →ₜ* GL (Fin r) k) :
    (mk ρ).frobeniusTwist p n = mk ρ ↔
      ∃ ρ₀ : G →ₜ* GL (Fin r) (GaloisField p n),
        mk ((_root_.Matrix.GeneralLinearGroup.continuousMap φ).comp ρ₀) = mk ρ := by
  rw [frobeniusTwist_mk, mk_eq_mk_iff, isGLConj_iff]
  simp only [_root_.ContinuousMonoidHom.frobeniusTwist_apply]
  rw [_root_.Matrix.GeneralLinearGroup.exists_frobeniusEnd_eq_conj_iff_exists_continuousMonoidHom
    p hn φ ρ]
  refine ⟨fun ⟨ρ₀, B, hB⟩ ↦ ⟨ρ₀, mk_eq_mk_iff.mpr ⟨B⁻¹, fun g ↦ ?_⟩⟩, fun ⟨ρ₀, hρ₀⟩ ↦ ?_⟩
  · simpa [inv_inv] using (hB g).symm
  · rcases mk_eq_mk_iff.mp hρ₀ with ⟨P, hP⟩
    exact ⟨ρ₀, P⁻¹, fun g ↦ by simpa [inv_inv] using (hP g).symm⟩

/-! ### 5. Positive and negative Frobenius periodicity witnesses -/

private def swapMatrixFinTwo (R : Type*) [CommRing R] : _root_.Matrix (Fin 2) (Fin 2) R :=
  _root_.Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : R) else 1

private lemma swapMatrixFinTwo_mul_self (R : Type*) [CommRing R] :
    swapMatrixFinTwo R * swapMatrixFinTwo R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapMatrixFinTwo, _root_.Matrix.mul_apply, Fin.sum_univ_two]

private def swapGLFinTwo (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨swapMatrixFinTwo R, swapMatrixFinTwo R,
    swapMatrixFinTwo_mul_self R, swapMatrixFinTwo_mul_self R⟩

private lemma swapGLFinTwo_mul_self (R : Type*) [CommRing R] :
    swapGLFinTwo R * swapGLFinTwo R = 1 :=
  Units.ext (swapMatrixFinTwo_mul_self R)

private def zmodTwoSwapMonoidHom (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* GL (Fin 2) R where
  toFun g := swapGLFinTwo R ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g₁
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective g₂
    rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    fin_cases x <;> fin_cases y
    · change swapGLFinTwo R ^ 0 = swapGLFinTwo R ^ 0 * swapGLFinTwo R ^ 0; simp
    · change swapGLFinTwo R ^ 1 = swapGLFinTwo R ^ 0 * swapGLFinTwo R ^ 1; simp
    · change swapGLFinTwo R ^ 1 = swapGLFinTwo R ^ 1 * swapGLFinTwo R ^ 0; simp
    · change swapGLFinTwo R ^ 0 = swapGLFinTwo R ^ 1 * swapGLFinTwo R ^ 1
      simp [swapGLFinTwo_mul_self R]

/-- Positive rank-$2$ witness over $\mathbb{F}_p$: on the discrete group $\mathbb{Z} / 2\mathbb{Z}$,
sending the generator to the coordinate-swap matrix defines a nontrivial continuous representation
class $q \in \mathrm{Rep}_{\mathrm{GL}_2}(\mathbb{Z} / 2\mathbb{Z}, \mathbb{F}_p)$ that is
Frobenius-periodic at $1$ (hence Frobenius-periodic with minimal Frobenius period $1$). -/
theorem exists_ne_one_isFrobeniusPeriodicAt_zmod_two (p : ℕ) [Fact p.Prime] :
    ∃ q : GLConjClass (Multiplicative (ZMod 2)) 2 (ZMod p),
      q ≠ 1 ∧ q.IsFrobeniusPeriodicAt p 1 ∧
      q.IsFrobeniusPeriodic p ∧ q.minimalFrobeniusPeriod p = 1 := by
  let ρ : Multiplicative (ZMod 2) →ₜ* GL (Fin 2) (ZMod p) :=
    ⟨zmodTwoSwapMonoidHom (ZMod p), continuous_of_discreteTopology⟩
  have hne : mk ρ ≠ 1 := fun h1 ↦ by
    have hg := DFunLike.congr_fun (mk_eq_one_iff.mp h1) (Multiplicative.ofAdd 1)
    have h00 := _root_.Matrix.ext_iff.mpr (congr_arg Units.val hg) 0 0
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    simp [ρ, zmodTwoSwapMonoidHom, swapGLFinTwo, swapMatrixFinTwo, hval1] at h00
  have hfix : (mk ρ).frobeniusTwist p 1 = mk ρ := by
    rw [frobeniusTwist_mk]
    refine congr_arg mk (_root_.ContinuousMonoidHom.ext fun _ ↦
      Units.ext (_root_.Matrix.ext fun _ _ ↦ ?_))
    simp [ZMod.pow_card]
  have hper1 : (mk ρ).IsFrobeniusPeriodicAt p 1 :=
    (isFrobeniusPeriodicAt_iff p 1).mpr ⟨Nat.one_pos, hfix⟩
  exact ⟨mk ρ, hne, hper1, ⟨1, hper1⟩, (minimalFrobeniusPeriod_eq_one_iff p).mpr hfix⟩

/-- Negative rank-$2$ witness at $n = 1$ over any algebraically closed discrete field $k$ of
characteristic $2$: on the discrete group $\mathbb{Z}$, there exists a continuous representation
class in $\mathrm{Rep}_{\mathrm{GL}_2}(\mathbb{Z}, k)$ that is not Frobenius-periodic at $n = 1$
for $p = 2$. -/
theorem exists_not_isFrobeniusPeriodicAt_two (k : Type*) [Field k] [IsAlgClosed k] [CharP k 2]
    [TopologicalSpace k] [DiscreteTopology k] :
    ∃ q : GLConjClass (Multiplicative ℤ) 2 k, ¬ q.IsFrobeniusPeriodicAt 2 1 := by
  rcases _root_.Matrix.GeneralLinearGroup.exists_pow_sub_self_eq (k := k) (q := 2) (by decide) 1
    with ⟨ω, hω⟩
  have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0] at hω; norm_num at hω
  have hω_sq_ne : ω ^ 2 ≠ ω := fun hsq ↦ by rw [hsq, sub_self] at hω; exact zero_ne_one hω
  have hD : (_root_.Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then ω else 1) *
      (_root_.Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then ω⁻¹ else 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hω0]
  let D : GL (Fin 2) k := ⟨_, _, hD, mul_eq_one_comm.1 hD⟩
  let ρ : Multiplicative ℤ →ₜ* GL (Fin 2) k :=
    ⟨zpowersHom (GL (Fin 2) k) D, continuous_of_discreteTopology⟩
  refine ⟨mk ρ, fun hper ↦ ?_⟩
  have hfix : (mk ρ).frobeniusTwist 2 1 = mk ρ := ((isFrobeniusPeriodicAt_iff 2 1).mp hper).2
  rcases mk_eq_mk_iff.mp (frobeniusTwist_mk 2 1 ρ ▸ hfix) with ⟨A, hA⟩
  have h1 := hA (Multiplicative.ofAdd 1)
  rw [_root_.ContinuousMonoidHom.frobeniusTwist_apply,
    show ρ (Multiplicative.ofAdd 1) = D by simp [ρ]] at h1
  have htr : (_root_.Matrix.GeneralLinearGroup.frobeniusEnd (Fin 2) k 2 1 D :
      _root_.Matrix (Fin 2) (Fin 2) k).trace = (D : _root_.Matrix (Fin 2) (Fin 2) k).trace := by
    rw [h1, _root_.Matrix.GeneralLinearGroup.coe_mul, _root_.Matrix.GeneralLinearGroup.coe_mul,
      _root_.Matrix.trace_mul_comm]
    have hAA : (A : _root_.Matrix (Fin 2) (Fin 2) k) *
        ((A⁻¹ : GL (Fin 2) k) : _root_.Matrix (Fin 2) (Fin 2) k) = 1 :=
      congr_arg Units.val (mul_inv_cancel A)
    rw [← _root_.Matrix.mul_assoc, hAA, _root_.Matrix.one_mul]
  exact hω_sq_ne (by simpa [_root_.Matrix.trace, Fin.sum_univ_two, D] using htr)

/-- Negative rank-$2$ witness at $n = 1$ over $\overline{\mathbb{F}}_2$ equipped with the discrete
topology: on the discrete group $\mathbb{Z}$, there exists a continuous representation class in
$\mathrm{Rep}_{\mathrm{GL}_2}(\mathbb{Z}, \overline{\mathbb{F}}_2)$ that is not Frobenius-periodic
at $n = 1$ for $p = 2$. -/
theorem exists_not_isFrobeniusPeriodicAt_zmod2 :
    let _ : TopologicalSpace (AlgebraicClosure (ZMod 2)) := ⊥
    let _ : DiscreteTopology (AlgebraicClosure (ZMod 2)) := ⟨rfl⟩
    ∃ q : GLConjClass (Multiplicative ℤ) 2 (AlgebraicClosure (ZMod 2)),
      ¬ q.IsFrobeniusPeriodicAt 2 1 :=
  let _ : TopologicalSpace (AlgebraicClosure (ZMod 2)) := ⊥
  let _ : DiscreteTopology (AlgebraicClosure (ZMod 2)) := ⟨rfl⟩
  exists_not_isFrobeniusPeriodicAt_two (AlgebraicClosure (ZMod 2))

/-- Negative rank-$1$ witness over the rational function field $\mathbb{F}_p(T)$: on the discrete
group $\mathbb{Z}$, sending $1 \in \mathbb{Z}$ to $(T) \in \mathrm{GL}_1(\mathbb{F}_p(T))$ defines
a continuous representation class that is not Frobenius-periodic at any $n > 0$. -/
theorem exists_not_isFrobeniusPeriodic_ratFunc (p : ℕ) [Fact p.Prime]
    [TopologicalSpace (RatFunc (ZMod p))] [DiscreteTopology (RatFunc (ZMod p))] :
    ∃ q : GLConjClass (Multiplicative ℤ) 1 (RatFunc (ZMod p)),
      ¬ q.IsFrobeniusPeriodic p := by
  let uT : (RatFunc (ZMod p))ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  let χ : Multiplicative ℤ →ₜ* (RatFunc (ZMod p))ˣ :=
    ⟨zpowersHom (RatFunc (ZMod p))ˣ uT, continuous_of_discreteTopology⟩
  refine ⟨rankOneEquivContinuousChar.symm χ, fun hper ↦ ?_⟩
  rcases (isFrobeniusPeriodic_iff p).mp hper with ⟨n, hn, hfix⟩
  have hχ : χ ^ (p ^ n) = χ := by
    have h1 := congr_arg rankOneEquivContinuousChar hfix
    rwa [rankOneEquivContinuousChar_frobeniusTwist, Equiv.apply_symm_apply] at h1
  have hval : (uT : RatFunc (ZMod p)) ^ (p ^ n) = (uT : RatFunc (ZMod p)) := by
    simpa [χ] using congr_arg Units.val (DFunLike.congr_fun hχ (Multiplicative.ofAdd 1))
  have hpoly : (Polynomial.X : Polynomial (ZMod p)) ^ (p ^ n) = Polynomial.X := by
    apply RatFunc.algebraMap_injective (ZMod p)
    simpa [uT, map_pow, RatFunc.algebraMap_X] using hval
  have hdeg := congr_arg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg
  have hp : 1 < p ^ n := one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'
  omega

end GLConjClass

end ContinuousMonoidHom

end PaperLib

end
