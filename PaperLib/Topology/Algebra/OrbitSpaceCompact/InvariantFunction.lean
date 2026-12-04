module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Topology.TietzeExtension
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Orbit-Invariant Functions, Orbital Envelopes, and Compact-Action Separation

This module develops $G$-orbit-invariant maps (`PaperLib.MulAction.IsOrbitInvariant`), the lower
and upper orbital envelopes (`PaperLib.MulAction.orbitInf`, `PaperLib.MulAction.orbitSup`,
`PaperLib.MulAction.orbitInfMap`, `PaperLib.MulAction.orbitSupMap`) of continuous functions valued
in a conditionally complete linear order equipped with the order topology under a continuous action
of a compact space $G$, invariant versions of Urysohn's lemma and Tietze's extension theorem on
normal spaces, transfer of complete regularity and the Tychonoff ($T_{3.5}$) property to orbit
spaces $X / G$, and domain-authentic nontrivial positive and negative witnesses on
$\mathbb{Z}^\times$ and $\mathbb{R}^\times$ acting on $\mathbb{R}$.

## Main declarations

- `PaperLib.MulAction.IsOrbitInvariant`,
  `PaperLib.MulAction.isOrbitInvariant_iff_factorsThrough_quotientMk`:
  $G$-orbit-invariance of maps $f : X \to Y$ and its equivalence with factoring through the orbit
  quotient projection $X \to X / G$.
- `PaperLib.MulAction.orbitInf`, `PaperLib.MulAction.orbitSup`,
  `PaperLib.MulAction.orbitInfMap`, `PaperLib.MulAction.orbitSupMap`:
  pointwise and bundled continuous lower and upper orbital envelopes over a compact acting space,
  guarded by `PaperLib.MulAction.bddBelow_range_smul` and `PaperLib.MulAction.bddAbove_range_smul`.
- `PaperLib.MulAction.exists_smul_eq_orbitInfMap`, `PaperLib.MulAction.exists_smul_eq_orbitSupMap`,
  `PaperLib.MulAction.orbitInfMap_le_orbitSupMap`,
  `PaperLib.MulAction.isOrbitInvariant_orbitInfMap`,
  `PaperLib.MulAction.isOrbitInvariant_orbitSupMap`, `PaperLib.MulAction.orbitInfMap_eq_self_iff`,
  `PaperLib.MulAction.orbitSupMap_eq_self_iff`, `PaperLib.MulAction.orbitInfMap_idem`,
  `PaperLib.MulAction.orbitSupMap_idem`, `PaperLib.MulAction.orbitSupMap_orbitInfMap`,
  `PaperLib.MulAction.orbitInfMap_orbitSupMap`:
  attainment, comparison, $G$-invariance, fixed-point characterizations, idempotence, mutual
  absorption, and monotonicity of orbital envelopes.
- `PaperLib.MulAction.exists_isOrbitInvariant_zero_one_of_isClosed`,
  `PaperLib.MulAction.exists_restrict_eq_isOrbitInvariant`,
  `PaperLib.MulAction.exists_restrict_eq_isOrbitInvariant_Icc`:
  $G$-invariant Urysohn separation and unbounded and bounded Tietze extension theorems on normal
  spaces under continuous actions of groups with compact topology.
- `PaperLib.MulAction.completelyRegularSpace_orbitRelQuotient`,
  `PaperLib.MulAction.t35Space_orbitRelQuotient`,
  `PaperLib.MulAction.exists_isOrbitInvariant_eq_zero_one_of_orbit_ne`:
  complete regularity and $T_{3.5}$ separation of the orbit quotient $X / G$ and continuous
  $G$-invariant separation of distinct orbits in $T_{3.5}$ spaces.
- `PaperLib.MulAction.not_isOrbitInvariant_units_int_id`,
  `PaperLib.MulAction.orbitSupMap_units_int_id_apply`,
  `PaperLib.MulAction.orbitInfMap_units_int_id_apply`,
  `PaperLib.MulAction.isOrbitInvariant_units_int_abs`,
  `PaperLib.MulAction.apply_eq_zero_of_isOrbitInvariant_units_real`,
  `PaperLib.MulAction.not_exists_isOrbitInvariant_units_real_sep`:
  nontrivial positive and negative witnesses on $\mathbb{Z}^\times$ and $\mathbb{R}^\times$ acting
  on $\mathbb{R}$.

## Source correspondence

- `\label{sec:invariant_functions_and_envelopes}`:
  `PaperLib.MulAction.IsOrbitInvariant`, `PaperLib.MulAction.orbitInfMap`,
  `PaperLib.MulAction.orbitSupMap`,
  `PaperLib.MulAction.exists_isOrbitInvariant_zero_one_of_isClosed`,
  `PaperLib.MulAction.exists_restrict_eq_isOrbitInvariant`,
  `PaperLib.MulAction.completelyRegularSpace_orbitRelQuotient`,
  `PaperLib.MulAction.t35Space_orbitRelQuotient`.
- `\label{def:orbit_invariant_and_envelopes}`:
  `PaperLib.MulAction.IsOrbitInvariant`, `PaperLib.MulAction.isOrbitInvariant_def`,
  `PaperLib.MulAction.isOrbitInvariant_iff`, `PaperLib.MulAction.isOrbitInvariant_const`,
  `PaperLib.MulAction.IsOrbitInvariant.comp`,
  `PaperLib.MulAction.isOrbitInvariant_iff_factorsThrough_quotientMk`,
  `PaperLib.MulAction.bddBelow_range_smul`, `PaperLib.MulAction.bddAbove_range_smul`,
  `PaperLib.MulAction.orbitInf`, `PaperLib.MulAction.orbitSup`,
  `PaperLib.MulAction.orbitInf_def`, `PaperLib.MulAction.orbitSup_def`,
  `PaperLib.MulAction.orbitInf_eq_iInf`, `PaperLib.MulAction.orbitSup_eq_iSup`,
  `PaperLib.MulAction.continuous_orbitInf`, `PaperLib.MulAction.continuous_orbitSup`,
  `PaperLib.MulAction.orbitInfMap`, `PaperLib.MulAction.orbitSupMap`,
  `PaperLib.MulAction.orbitInfMap_def`, `PaperLib.MulAction.orbitSupMap_def`,
  `PaperLib.MulAction.orbitInfMap_apply`, `PaperLib.MulAction.orbitSupMap_apply`.
- `\label{lem:orbital_envelopes_properties}`:
  `PaperLib.MulAction.exists_smul_eq_orbitInfMap`, `PaperLib.MulAction.exists_smul_eq_orbitSupMap`,
  `PaperLib.MulAction.orbitInfMap_le_smul`, `PaperLib.MulAction.smul_le_orbitSupMap`,
  `PaperLib.MulAction.orbitInfMap_le_apply`, `PaperLib.MulAction.apply_le_orbitSupMap`,
  `PaperLib.MulAction.orbitInfMap_le_orbitSupMap`,
  `PaperLib.MulAction.isOrbitInvariant_orbitInfMap`,
  `PaperLib.MulAction.isOrbitInvariant_orbitSupMap`, `PaperLib.MulAction.orbitInfMap_eq_self_iff`,
  `PaperLib.MulAction.orbitSupMap_eq_self_iff`, `PaperLib.MulAction.orbitInfMap_idem`,
  `PaperLib.MulAction.orbitSupMap_idem`, `PaperLib.MulAction.orbitSupMap_orbitInfMap`,
  `PaperLib.MulAction.orbitInfMap_orbitSupMap`, `PaperLib.MulAction.orbitInfMap_mono`,
  `PaperLib.MulAction.orbitSupMap_mono`, `PaperLib.MulAction.orbitSupMap_eqOn_of_invariant`,
  `PaperLib.MulAction.orbitInfMap_eqOn_of_invariant`, `PaperLib.MulAction.orbitSupMap_mem_Icc`,
  `PaperLib.MulAction.orbitInfMap_mem_Icc`.
- `\label{thm:invariant_urysohn_tietze_tychonoff}`:
  `PaperLib.MulAction.exists_isOrbitInvariant_zero_one_of_isClosed`,
  `PaperLib.MulAction.exists_restrict_eq_isOrbitInvariant`,
  `PaperLib.MulAction.exists_restrict_eq_isOrbitInvariant_Icc`,
  `PaperLib.MulAction.completelyRegularSpace_orbitRelQuotient`,
  `PaperLib.MulAction.t35Space_orbitRelQuotient`,
  `PaperLib.MulAction.exists_isOrbitInvariant_eq_zero_one_of_orbit_ne`.
- `\label{prop:invariant_function_non_tautology}`:
  `PaperLib.MulAction.not_isOrbitInvariant_units_int_id`,
  `PaperLib.MulAction.orbitSupMap_units_int_id_apply`,
  `PaperLib.MulAction.orbitInfMap_units_int_id_apply`,
  `PaperLib.MulAction.isOrbitInvariant_units_int_abs`,
  `PaperLib.MulAction.apply_eq_zero_of_isOrbitInvariant_units_real`,
  `PaperLib.MulAction.not_exists_isOrbitInvariant_units_real_sep`.
-/

public section

open Filter Function OrderDual _root_.MulAction Set Topology

namespace PaperLib.MulAction

/-! ### Orbit-invariant maps -/

section OrbitInvariant

/-- A map $f : X \to Y$ is $G$-orbit-invariant under a scalar action of $G$ on $X$ if
$f(g \cdot x) = f(x)$ for every $g \in G$ and $x \in X$. -/
@[expose]
def IsOrbitInvariant (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = f x

/-- Definitional equality unfolding `PaperLib.MulAction.IsOrbitInvariant`. -/
lemma isOrbitInvariant_def (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) :
    IsOrbitInvariant G f = ∀ (g : G) (x : X), f (g • x) = f x :=
  rfl

/-- Logical characterization of `PaperLib.MulAction.IsOrbitInvariant`: a map $f : X \to Y$ is
$G$-orbit-invariant if and only if $f(g \cdot x) = f(x)$ for all $g \in G$ and $x \in X$. -/
@[grind =]
lemma isOrbitInvariant_iff {G X Y : Type*} [SMul G X] {f : X → Y} :
    IsOrbitInvariant G f ↔ ∀ (g : G) (x : X), f (g • x) = f x :=
  Iff.rfl

/-- Every constant map $X \to Y$ is $G$-orbit-invariant under any scalar action of $G$ on $X$. -/
lemma isOrbitInvariant_const (G : Type*) {X Y : Type*} [SMul G X] (y : Y) :
    IsOrbitInvariant G (const X y) :=
  fun _ _ ↦ rfl

/-- Postcomposing a $G$-orbit-invariant map $f : X \to Y$ with an arbitrary map $h : Y \to Z$
yields a $G$-orbit-invariant map $h \circ f : X \to Z$. -/
lemma IsOrbitInvariant.comp {G X Y Z : Type*} [SMul G X] {f : X → Y}
    (hf : IsOrbitInvariant G f) (h : Y → Z) :
    IsOrbitInvariant G (h ∘ f) :=
  fun g x ↦ congrArg h (hf g x)

/-- For an action of a group $G$ on $X$, a map $f : X \to Y$ is $G$-orbit-invariant if and only if
it factors through the canonical orbit projection `Quotient.mk (orbitRel G X)`. -/
theorem isOrbitInvariant_iff_factorsThrough_quotientMk {G X Y : Type*} [Group G]
    [_root_.MulAction G X] {f : X → Y} :
    IsOrbitInvariant G f ↔ FactorsThrough f (Quotient.mk (orbitRel G X)) := by
  refine ⟨fun hf x₁ x₂ hq ↦ ?_, fun hf g x ↦ hf (Quotient.sound ⟨g, rfl⟩)⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hq
  exact hf g x₂

end OrbitInvariant

/-! ### Lower and upper orbital envelopes -/

section EnvelopesDefs

variable (G : Type*) {X β : Type*} [TopologicalSpace X] [SMul G X]
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]

/-- The pointwise lower orbital envelope $x \mapsto \inf \{f(g \cdot x) \mid g \in G\}$ of a
continuous map $f : C(X, \beta)$ under a scalar action of $G$ on $X$. -/
@[expose]
noncomputable def orbitInf (f : C(X, β)) (x : X) : β :=
  sInf (range fun g : G ↦ f (g • x))

/-- The pointwise upper orbital envelope $x \mapsto \sup \{f(g \cdot x) \mid g \in G\}$ of a
continuous map $f : C(X, \beta)$ under a scalar action of $G$ on $X$. -/
@[expose]
noncomputable def orbitSup (f : C(X, β)) (x : X) : β :=
  sSup (range fun g : G ↦ f (g • x))

/-- Definitional unfolding of `PaperLib.MulAction.orbitInf`. -/
lemma orbitInf_def (f : C(X, β)) (x : X) :
    orbitInf G f x = sInf (range fun g : G ↦ f (g • x)) :=
  rfl

/-- Definitional unfolding of `PaperLib.MulAction.orbitSup`. -/
lemma orbitSup_def (f : C(X, β)) (x : X) :
    orbitSup G f x = sSup (range fun g : G ↦ f (g • x)) :=
  rfl

/-- Expresses `PaperLib.MulAction.orbitInf` at $x$ as the indexed infimum
$\inf_{g \in G} f(g \cdot x)$. -/
lemma orbitInf_eq_iInf (f : C(X, β)) (x : X) :
    orbitInf G f x = ⨅ g : G, f (g • x) :=
  sInf_range

/-- Expresses `PaperLib.MulAction.orbitSup` at $x$ as the indexed supremum
$\sup_{g \in G} f(g \cdot x)$. -/
lemma orbitSup_eq_iSup (f : C(X, β)) (x : X) :
    orbitSup G f x = ⨆ g : G, f (g • x) :=
  sSup_range

end EnvelopesDefs

section EnvelopesCompact

variable {G X β : Type*} [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [SMul G X] [ContinuousSMul G X]
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]

/-- Under a continuous scalar action of a compact space $G$ on $X$, the orbital value set
$\{f(g \cdot x) \mid g \in G\}$ of $f : C(X, \beta)$ at $x \in X$ is bounded below in $\beta$. -/
theorem bddBelow_range_smul (f : C(X, β)) (x : X) :
    BddBelow (range fun g : G ↦ f (g • x)) :=
  (isCompact_range (f.continuous.comp (continuous_id.smul continuous_const))).bddBelow

/-- Under a continuous scalar action of a compact space $G$ on $X$, the orbital value set
$\{f(g \cdot x) \mid g \in G\}$ of $f : C(X, \beta)$ at $x \in X$ is bounded above in $\beta$. -/
theorem bddAbove_range_smul (f : C(X, β)) (x : X) :
    BddAbove (range fun g : G ↦ f (g • x)) :=
  (isCompact_range (f.continuous.comp (continuous_id.smul continuous_const))).bddAbove

variable (G) in
/-- Under a continuous scalar action of a compact space $G$ on $X$, the lower orbital envelope
`PaperLib.MulAction.orbitInf` of $f : C(X, \beta)$ is continuous. -/
theorem continuous_orbitInf (f : C(X, β)) : Continuous (orbitInf G f) := by
  simpa only [← orbitInf_eq_iInf] using
    Continuous.iInf_of_compactSpace (f := fun p : G × X ↦ f (p.1 • p.2))
      (f.continuous.comp continuous_smul)

variable (G) in
/-- Under a continuous scalar action of a compact space $G$ on $X$, the upper orbital envelope
`PaperLib.MulAction.orbitSup` of $f : C(X, \beta)$ is continuous. -/
theorem continuous_orbitSup (f : C(X, β)) : Continuous (orbitSup G f) := by
  have h : Continuous (fun x : X ↦ ⨅ g : G, toDual (f (g • x))) :=
    Continuous.iInf_of_compactSpace (f := fun p : G × X ↦ toDual (f (p.1 • p.2)))
      (continuous_toDual.comp (f.continuous.comp continuous_smul))
  simpa only [comp_def, ofDual_iInf, ofDual_toDual, ← orbitSup_eq_iSup] using
    continuous_ofDual.comp h

variable (G) in
/-- Bundled continuous lower orbital envelope $C(X, \beta)$ of $f : C(X, \beta)$ over a compact
acting space $G$. -/
@[expose]
noncomputable def orbitInfMap (f : C(X, β)) : C(X, β) :=
  ⟨orbitInf G f, continuous_orbitInf G f⟩

variable (G) in
/-- Bundled continuous upper orbital envelope $C(X, \beta)$ of $f : C(X, \beta)$ over a compact
acting space $G$. -/
@[expose]
noncomputable def orbitSupMap (f : C(X, β)) : C(X, β) :=
  ⟨orbitSup G f, continuous_orbitSup G f⟩

variable (G) in
/-- Definitional unfolding of `PaperLib.MulAction.orbitInfMap`. -/
lemma orbitInfMap_def (f : C(X, β)) :
    orbitInfMap G f = ⟨orbitInf G f, continuous_orbitInf G f⟩ :=
  rfl

variable (G) in
/-- Definitional unfolding of `PaperLib.MulAction.orbitSupMap`. -/
lemma orbitSupMap_def (f : C(X, β)) :
    orbitSupMap G f = ⟨orbitSup G f, continuous_orbitSup G f⟩ :=
  rfl

/-- Evaluating `PaperLib.MulAction.orbitInfMap` at $x \in X$ gives `PaperLib.MulAction.orbitInf`
at $x$. -/
@[simp, grind =]
lemma orbitInfMap_apply (f : C(X, β)) (x : X) :
    orbitInfMap G f x = orbitInf G f x :=
  rfl

/-- Evaluating `PaperLib.MulAction.orbitSupMap` at $x \in X$ gives `PaperLib.MulAction.orbitSup`
at $x$. -/
@[simp, grind =]
lemma orbitSupMap_apply (f : C(X, β)) (x : X) :
    orbitSupMap G f x = orbitSup G f x :=
  rfl

/-- For every $g \in G$ and $x \in X$, the lower orbital envelope at $x$ bounds $f(g \cdot x)$ from
below. -/
theorem orbitInfMap_le_smul (f : C(X, β)) (g : G) (x : X) :
    orbitInfMap G f x ≤ f (g • x) :=
  csInf_le (bddBelow_range_smul f x) ⟨g, rfl⟩

/-- For every $g \in G$ and $x \in X$, $f(g \cdot x)$ is bounded above by the upper orbital
envelope at $x$. -/
theorem smul_le_orbitSupMap (f : C(X, β)) (g : G) (x : X) :
    f (g • x) ≤ orbitSupMap G f x :=
  le_csSup (bddAbove_range_smul f x) ⟨g, rfl⟩

end EnvelopesCompact

section EnvelopesNonemptyCompact

variable {G X β : Type*} [TopologicalSpace G] [CompactSpace G] [Nonempty G]
  [TopologicalSpace X] [SMul G X] [ContinuousSMul G X]
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]

/-- On a nonempty compact acting space $G$, the lower orbital envelope of $f : C(X, \beta)$ at
$x \in X$ is attained at $f(g \cdot x)$ for some $g \in G$. -/
theorem exists_smul_eq_orbitInfMap (f : C(X, β)) (x : X) :
    ∃ g : G, f (g • x) = orbitInfMap G f x := by
  have hc : LowerSemicontinuous (fun g : G ↦ f (g • x)) :=
    (f.continuous.comp (continuous_id.smul continuous_const)).lowerSemicontinuous
  obtain ⟨g, hg⟩ := hc.exists_iInf_eq
  exact ⟨g, hg.symm.trans (orbitInf_eq_iInf G f x).symm⟩

/-- On a nonempty compact acting space $G$, the upper orbital envelope of $f : C(X, \beta)$ at
$x \in X$ is attained at $f(g \cdot x)$ for some $g \in G$. -/
theorem exists_smul_eq_orbitSupMap (f : C(X, β)) (x : X) :
    ∃ g : G, f (g • x) = orbitSupMap G f x := by
  have hc : LowerSemicontinuous (fun g : G ↦ toDual (f (g • x))) :=
    (continuous_toDual.comp (f.continuous.comp
      (continuous_id.smul continuous_const))).lowerSemicontinuous
  obtain ⟨g, hg⟩ := hc.exists_iInf_eq
  refine ⟨g, ?_⟩
  rw [orbitSupMap_apply, orbitSup_eq_iSup]
  simpa only [ofDual_iInf, ofDual_toDual] using congrArg ofDual hg.symm

/-- Under a continuous scalar action of a nonempty compact space $G$ on $X$, the lower orbital
envelope of $f : C(X, \beta)$ is pointwise bounded above by the upper orbital envelope of $f$. -/
theorem orbitInfMap_le_orbitSupMap (f : C(X, β)) (x : X) :
    orbitInfMap G f x ≤ orbitSupMap G f x :=
  let ⟨g⟩ := ‹Nonempty G›
  (orbitInfMap_le_smul f g x).trans (smul_le_orbitSupMap f g x)

/-- Under a continuous scalar action of a nonempty compact space $G$ on $X$, taking the lower
orbital envelope is monotone on $C(X, \beta)$. -/
theorem orbitInfMap_mono : Monotone (orbitInfMap G : C(X, β) → C(X, β)) := by
  intro f₁ f₂ hf x
  obtain ⟨g, hg⟩ := exists_smul_eq_orbitInfMap (G := G) f₂ x
  exact ((orbitInfMap_le_smul f₁ g x).trans (hf (g • x))).trans_eq hg

/-- Under a continuous scalar action of a nonempty compact space $G$ on $X$, taking the upper
orbital envelope is monotone on $C(X, \beta)$. -/
theorem orbitSupMap_mono : Monotone (orbitSupMap G : C(X, β) → C(X, β)) := by
  intro f₁ f₂ hf x
  obtain ⟨g, hg⟩ := exists_smul_eq_orbitSupMap (G := G) f₁ x
  exact (hg.symm.trans_le (hf (g • x))).trans (smul_le_orbitSupMap f₂ g x)

/-- If $f : C(X, \beta)$ satisfies $f(g \cdot x) = f(x)$ for all $g \in G$ and $x \in s$, then its
upper orbital envelope over a nonempty compact space $G$ agrees with $f$ on $s$. -/
theorem orbitSupMap_eqOn_of_invariant {f : C(X, β)} {s : Set X}
    (hs : ∀ g : G, ∀ x ∈ s, f (g • x) = f x) :
    EqOn (orbitSupMap G f) f s := by
  intro x hx
  obtain ⟨g, hg⟩ := exists_smul_eq_orbitSupMap (G := G) f x
  exact hg.symm.trans (hs g x hx)

/-- If $f : C(X, \beta)$ satisfies $f(g \cdot x) = f(x)$ for all $g \in G$ and $x \in s$, then its
lower orbital envelope over a nonempty compact space $G$ agrees with $f$ on $s$. -/
theorem orbitInfMap_eqOn_of_invariant {f : C(X, β)} {s : Set X}
    (hs : ∀ g : G, ∀ x ∈ s, f (g • x) = f x) :
    EqOn (orbitInfMap G f) f s := by
  intro x hx
  obtain ⟨g, hg⟩ := exists_smul_eq_orbitInfMap (G := G) f x
  exact hg.symm.trans (hs g x hx)

/-- If $f : C(X, \beta)$ takes values in a closed interval $[a, b] \subseteq \beta$, then its upper
orbital envelope over a nonempty compact space $G$ also takes values in $[a, b]$. -/
theorem orbitSupMap_mem_Icc {f : C(X, β)} {a b : β} (hf : ∀ x : X, f x ∈ Icc a b) (x : X) :
    orbitSupMap G f x ∈ Icc a b := by
  obtain ⟨g, hg⟩ := exists_smul_eq_orbitSupMap (G := G) f x
  exact hg ▸ hf (g • x)

/-- If $f : C(X, \beta)$ takes values in a closed interval $[a, b] \subseteq \beta$, then its lower
orbital envelope over a nonempty compact space $G$ also takes values in $[a, b]$. -/
theorem orbitInfMap_mem_Icc {f : C(X, β)} {a b : β} (hf : ∀ x : X, f x ∈ Icc a b) (x : X) :
    orbitInfMap G f x ∈ Icc a b := by
  obtain ⟨g, hg⟩ := exists_smul_eq_orbitInfMap (G := G) f x
  exact hg ▸ hf (g • x)

end EnvelopesNonemptyCompact

section EnvelopesMonoid

variable {M X β : Type*} [Monoid M] [TopologicalSpace M] [CompactSpace M]
  [TopologicalSpace X] [MulAction M X] [ContinuousSMul M X]
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]

/-- Under a continuous action of a compact monoid $M$ on $X$, the lower orbital envelope at $x$ is
at most $f(x)$. -/
theorem orbitInfMap_le_apply (f : C(X, β)) (x : X) :
    orbitInfMap M f x ≤ f x := by
  simpa only [one_smul] using orbitInfMap_le_smul f (1 : M) x

/-- Under a continuous action of a compact monoid $M$ on $X$, $f(x)$ is at most the upper orbital
envelope at $x$. -/
theorem apply_le_orbitSupMap (f : C(X, β)) (x : X) :
    f x ≤ orbitSupMap M f x := by
  simpa only [one_smul] using smul_le_orbitSupMap f (1 : M) x

end EnvelopesMonoid

section EnvelopesGroup

variable {G X β : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]

/-- Under a continuous action of a group $G$ with compact topology on $X$, the lower orbital
envelope `PaperLib.MulAction.orbitInfMap` of any $f : C(X, \beta)$ is $G$-orbit-invariant. -/
theorem isOrbitInvariant_orbitInfMap (f : C(X, β)) :
    IsOrbitInvariant G (orbitInfMap G f) := by
  intro g x
  simp only [orbitInfMap_apply, orbitInf_def, smul_smul]
  exact congrArg sInf (Set.ext fun y ↦ ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, hh⟩,
    fun ⟨k, hk⟩ ↦ ⟨k * g⁻¹, by simpa only [inv_mul_cancel_right] using hk⟩⟩)

/-- Under a continuous action of a group $G$ with compact topology on $X$, the upper orbital
envelope `PaperLib.MulAction.orbitSupMap` of any $f : C(X, \beta)$ is $G$-orbit-invariant. -/
theorem isOrbitInvariant_orbitSupMap (f : C(X, β)) :
    IsOrbitInvariant G (orbitSupMap G f) := by
  intro g x
  simp only [orbitSupMap_apply, orbitSup_def, smul_smul]
  exact congrArg sSup (Set.ext fun y ↦ ⟨fun ⟨h, hh⟩ ↦ ⟨h * g, hh⟩,
    fun ⟨k, hk⟩ ↦ ⟨k * g⁻¹, by simpa only [inv_mul_cancel_right] using hk⟩⟩)

/-- Under a continuous action of a group $G$ with compact topology on $X$, a continuous map
$f : C(X, \beta)$ equals its lower orbital envelope if and only if $f$ is $G$-orbit-invariant. -/
theorem orbitInfMap_eq_self_iff {f : C(X, β)} :
    orbitInfMap G f = f ↔ IsOrbitInvariant G f := by
  refine ⟨fun h ↦ h ▸ isOrbitInvariant_orbitInfMap f, fun hf ↦ ?_⟩
  ext x
  exact orbitInfMap_eqOn_of_invariant (s := univ) (fun g y _ ↦ hf g y) (mem_univ x)

/-- Under a continuous action of a group $G$ with compact topology on $X$, a continuous map
$f : C(X, \beta)$ equals its upper orbital envelope if and only if $f$ is $G$-orbit-invariant. -/
theorem orbitSupMap_eq_self_iff {f : C(X, β)} :
    orbitSupMap G f = f ↔ IsOrbitInvariant G f := by
  refine ⟨fun h ↦ h ▸ isOrbitInvariant_orbitSupMap f, fun hf ↦ ?_⟩
  ext x
  exact orbitSupMap_eqOn_of_invariant (s := univ) (fun g y _ ↦ hf g y) (mem_univ x)

/-- The lower orbital envelope operator `PaperLib.MulAction.orbitInfMap` is idempotent under a
continuous action of a group $G$ with compact topology on $X$. -/
@[simp, grind =]
theorem orbitInfMap_idem (f : C(X, β)) :
    orbitInfMap G (orbitInfMap G f) = orbitInfMap G f :=
  orbitInfMap_eq_self_iff.mpr (isOrbitInvariant_orbitInfMap f)

/-- The upper orbital envelope operator `PaperLib.MulAction.orbitSupMap` is idempotent under a
continuous action of a group $G$ with compact topology on $X$. -/
@[simp, grind =]
theorem orbitSupMap_idem (f : C(X, β)) :
    orbitSupMap G (orbitSupMap G f) = orbitSupMap G f :=
  orbitSupMap_eq_self_iff.mpr (isOrbitInvariant_orbitSupMap f)

/-- The upper orbital envelope operator `PaperLib.MulAction.orbitSupMap` absorbs the lower orbital
envelope operator `PaperLib.MulAction.orbitInfMap` under a continuous action of a group $G$ with
compact topology on $X$. -/
@[simp, grind =]
theorem orbitSupMap_orbitInfMap (f : C(X, β)) :
    orbitSupMap G (orbitInfMap G f) = orbitInfMap G f :=
  orbitSupMap_eq_self_iff.mpr (isOrbitInvariant_orbitInfMap f)

/-- The lower orbital envelope operator `PaperLib.MulAction.orbitInfMap` absorbs the upper orbital
envelope operator `PaperLib.MulAction.orbitSupMap` under a continuous action of a group $G$ with
compact topology on $X$. -/
@[simp, grind =]
theorem orbitInfMap_orbitSupMap (f : C(X, β)) :
    orbitInfMap G (orbitSupMap G f) = orbitSupMap G f :=
  orbitInfMap_eq_self_iff.mpr (isOrbitInvariant_orbitSupMap f)

end EnvelopesGroup

/-! ### Invariant Urysohn, Tietze extension, complete regularity, and Tychonoff transfer -/

section SeparationAndExtension

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- **Invariant Urysohn lemma.** Let a group $G$ with compact topology act continuously on a normal
space $X$. For any two disjoint closed $G$-invariant subsets $A, B \subseteq X$, there exists a
$G$-orbit-invariant continuous map $u : C(X, \mathbb{R})$ with $u = 0$ on $A$, $u = 1$ on $B$, and
$u(x) \in [0, 1]$ for every $x \in X$. -/
theorem exists_isOrbitInvariant_zero_one_of_isClosed [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B)
    (hA_inv : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (hB_inv : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (hAB : Disjoint A B) :
    ∃ u : C(X, ℝ), IsOrbitInvariant G u ∧ EqOn u 0 A ∧ EqOn u 1 B ∧
      ∀ x : X, u x ∈ Icc 0 1 := by
  obtain ⟨f, hfA, hfB, hfIcc⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  refine ⟨orbitSupMap G f, isOrbitInvariant_orbitSupMap f, ?_, ?_, orbitSupMap_mem_Icc hfIcc⟩
  · exact (orbitSupMap_eqOn_of_invariant fun g x hx ↦
      (hfA (hA_inv g x hx)).trans (hfA hx).symm).trans hfA
  · exact (orbitSupMap_eqOn_of_invariant fun g x hx ↦
      (hfB (hB_inv g x hx)).trans (hfB hx).symm).trans hfB

private lemma restrict_orbitSupMap_eq_of_restrict_eq {A : Set X}
    (hA_inv : ∀ g : G, ∀ x ∈ A, g • x ∈ A) {f₀ : C(A, ℝ)}
    (hf₀ : ∀ (g : G) (x : A), f₀ ⟨g • x.1, hA_inv g x.1 x.2⟩ = f₀ x)
    {g : C(X, ℝ)} (hg : g.restrict A = f₀) :
    (orbitSupMap G g).restrict A = f₀ := by
  rw [← hg]
  ext x
  refine orbitSupMap_eqOn_of_invariant (s := A) (fun k y hy ↦ ?_) x.2
  have hk : g (k • y) = f₀ ⟨k • y, hA_inv k y hy⟩ :=
    DFunLike.congr_fun hg ⟨k • y, hA_inv k y hy⟩
  have hy' : g y = f₀ ⟨y, hy⟩ := DFunLike.congr_fun hg ⟨y, hy⟩
  exact hk.trans ((hf₀ k ⟨y, hy⟩).trans hy'.symm)

/-- **Invariant Tietze extension theorem.** Let a group $G$ with compact topology act continuously
on a normal space $X$, and let $A \subseteq X$ be a closed $G$-invariant subset. Every continuous
$G$-invariant function $f_0 : C(A, \mathbb{R})$ extends to a $G$-orbit-invariant continuous
function $F : C(X, \mathbb{R})$ with $F|_A = f_0$. -/
theorem exists_restrict_eq_isOrbitInvariant [NormalSpace X] {A : Set X}
    (hA : IsClosed A) (hA_inv : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (f₀ : C(A, ℝ)) (hf₀ : ∀ (g : G) (x : A), f₀ ⟨g • x.1, hA_inv g x.1 x.2⟩ = f₀ x) :
    ∃ F : C(X, ℝ), IsOrbitInvariant G F ∧ F.restrict A = f₀ := by
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq hA
  exact ⟨orbitSupMap G g, isOrbitInvariant_orbitSupMap g,
    restrict_orbitSupMap_eq_of_restrict_eq hA_inv hf₀ hg⟩

/-- **Bounded invariant Tietze extension theorem.** Let a group $G$ with compact topology act
continuously on a normal space $X$, and let $A \subseteq X$ be a closed $G$-invariant subset. If
$a \le b$ and $f_0 : C(A, \mathbb{R})$ is continuous, $G$-invariant, and valued in $[a, b]$, then
$f_0$ extends to a $G$-orbit-invariant continuous map $F : C(X, \mathbb{R})$ valued in $[a, b]$. -/
theorem exists_restrict_eq_isOrbitInvariant_Icc [NormalSpace X] {A : Set X}
    (hA : IsClosed A) (hA_inv : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (f₀ : C(A, ℝ)) (hf₀ : ∀ (g : G) (x : A), f₀ ⟨g • x.1, hA_inv g x.1 x.2⟩ = f₀ x)
    {a b : ℝ} (hab : a ≤ b) (hf₀Icc : ∀ x : A, f₀ x ∈ Icc a b) :
    ∃ F : C(X, ℝ), IsOrbitInvariant G F ∧ F.restrict A = f₀ ∧ ∀ x : X, F x ∈ Icc a b := by
  obtain ⟨g, hg_mem, hg_res⟩ :=
    f₀.exists_restrict_eq_forall_mem_of_closed hf₀Icc (nonempty_Icc.mpr hab) hA
  exact ⟨orbitSupMap G g, isOrbitInvariant_orbitSupMap g,
    restrict_orbitSupMap_eq_of_restrict_eq hA_inv hf₀ hg_res, orbitSupMap_mem_Icc hg_mem⟩

/-- If a group $G$ with compact topology acts continuously on a completely regular topological
space $X$, then the orbit quotient space $X / G$ is completely regular. -/
theorem completelyRegularSpace_orbitRelQuotient [CompletelyRegularSpace X] :
    CompletelyRegularSpace (orbitRel.Quotient G X) := by
  rw [completelyRegularSpace_iff]
  intro q K hK hqK
  induction q using Quotient.inductionOn with | h x =>
  let π : X → orbitRel.Quotient G X := Quotient.mk (orbitRel G X)
  obtain ⟨f, hf_cont, hfx, hfK⟩ :=
    CompletelyRegularSpace.completely_regular x (π ⁻¹' K) (hK.preimage continuous_quot_mk) hqK
  let fR : C(X, ℝ) := ⟨fun z ↦ (f z : ℝ), continuous_subtype_val.comp hf_cont⟩
  let uR : C(X, ℝ) := orbitInfMap G fR
  have hu_mem : ∀ z : X, uR z ∈ Icc (0 : ℝ) 1 := orbitInfMap_mem_Icc fun z ↦ (f z).2
  let uI : X → unitInterval := fun z ↦ ⟨uR z, hu_mem z⟩
  have huI_inv : ∀ (g : G) (z : X), uI (g • z) = uI z :=
    fun g z ↦ Subtype.ext (isOrbitInvariant_orbitInfMap fR g z)
  refine ⟨TauCeti.MulAction.orbitRelQuotientLift uI huI_inv,
    TauCeti.continuous_orbitRelQuotientLift_iff.mpr (uR.continuous.subtype_mk hu_mem), ?_, ?_⟩
  · rw [TauCeti.MulAction.orbitRelQuotientLift_mk]
    exact Subtype.ext (le_antisymm
      ((orbitInfMap_le_apply fR x).trans_eq (congrArg Subtype.val hfx)) (hu_mem x).1)
  · intro q' hq'
    induction q' using Quotient.inductionOn with | h z =>
    rw [TauCeti.MulAction.orbitRelQuotientLift_mk]
    refine Subtype.ext ?_
    have hEq : EqOn uR fR (π ⁻¹' K) := orbitInfMap_eqOn_of_invariant fun g w hw ↦ by
      have hgw_eq : π (g • w) = π w := Quotient.sound (s := orbitRel G X) ⟨g, rfl⟩
      have hgw : g • w ∈ π ⁻¹' K := by simpa only [mem_preimage, hgw_eq] using hw
      exact (congrArg Subtype.val (hfK hgw)).trans (congrArg Subtype.val (hfK hw)).symm
    exact (hEq hq').trans (congrArg Subtype.val (hfK hq'))

/-- If a group $G$ with compact topology acts continuously on a $T_{3.5}$ (Tychonoff) space $X$,
any two distinct $G$-orbits `orbit G x ≠ orbit G y` are separated by a continuous
$G$-orbit-invariant function $u : C(X, \mathbb{R})$ taking values in $[0, 1]$ with $u(x) = 0$ and
$u(y) = 1$. -/
theorem exists_isOrbitInvariant_eq_zero_one_of_orbit_ne [T35Space X] {x y : X}
    (hxy : orbit G x ≠ orbit G y) :
    ∃ u : C(X, ℝ), IsOrbitInvariant G u ∧ u x = 0 ∧ u y = 1 ∧ ∀ z : X, u z ∈ Icc 0 1 := by
  have hK_closed : IsClosed (orbit G y) :=
    (isCompact_range (continuous_id.smul (continuous_const : Continuous fun _ : G ↦ y))).isClosed
  have hxK : x ∉ orbit G y := fun hx ↦ hxy (orbit_eq_iff.mpr hx)
  obtain ⟨f, hf_cont, hfx, hfK⟩ :=
    CompletelyRegularSpace.completely_regular x (orbit G y) hK_closed hxK
  let fR : C(X, ℝ) := ⟨fun z ↦ (f z : ℝ), continuous_subtype_val.comp hf_cont⟩
  have hu_mem : ∀ z : X, orbitInfMap G fR z ∈ Icc (0 : ℝ) 1 :=
    orbitInfMap_mem_Icc fun z ↦ (f z).2
  refine ⟨orbitInfMap G fR, isOrbitInvariant_orbitInfMap fR, ?_, ?_, hu_mem⟩
  · exact le_antisymm
      ((orbitInfMap_le_apply fR x).trans_eq (congrArg Subtype.val hfx)) (hu_mem x).1
  · have hEq : EqOn (orbitInfMap G fR) fR (orbit G y) :=
      orbitInfMap_eqOn_of_invariant fun g w hw ↦
        (congrArg Subtype.val (hfK (mem_orbit_of_mem_orbit g hw))).trans
          (congrArg Subtype.val (hfK hw)).symm
    exact (hEq (mem_orbit_self y)).trans (congrArg Subtype.val (hfK (mem_orbit_self y)))

/-- If a group $G$ with compact topology acts continuously on a $T_{3.5}$ (Tychonoff) space $X$,
then the orbit quotient space $X / G$ is also a $T_{3.5}$ space. -/
theorem t35Space_orbitRelQuotient [T35Space X] :
    T35Space (orbitRel.Quotient G X) := by
  have : CompletelyRegularSpace (orbitRel.Quotient G X) := completelyRegularSpace_orbitRelQuotient
  have : T0Space (orbitRel.Quotient G X) :=
    (t0Space_iff_inseparable _).mpr fun q₁ q₂ h_insep ↦ by
      induction q₁ using Quotient.inductionOn with | h x =>
      induction q₂ using Quotient.inductionOn with | h y =>
      by_contra hne
      have horb : orbit G x ≠ orbit G y := fun heq ↦
        hne (Quotient.sound (orbitRel_apply.mpr (orbit_eq_iff.mp heq)))
      obtain ⟨u, hu_inv, hux, huy, -⟩ := exists_isOrbitInvariant_eq_zero_one_of_orbit_ne horb
      have hcont : Continuous (TauCeti.MulAction.orbitRelQuotientLift u hu_inv) :=
        TauCeti.continuous_orbitRelQuotientLift_iff.mpr u.continuous
      have heq := (h_insep.map hcont).eq
      have hxy_eq : u x = u y :=
        (TauCeti.MulAction.orbitRelQuotientLift_mk x).symm.trans
          (heq.trans (TauCeti.MulAction.orbitRelQuotientLift_mk y))
      exact zero_ne_one (hux ▸ huy ▸ hxy_eq)
  exact ⟨⟩

end SeparationAndExtension

/-! ### Domain-authentic nontrivial positive and negative witnesses -/

section Witnesses

/-- Non-tautology witness: the identity map $\mathrm{id}_{\mathbb{R}} \in C(\mathbb{R}, \mathbb{R})$
is not invariant under the sign-flip action of the compact group $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem not_isOrbitInvariant_units_int_id :
    ¬ IsOrbitInvariant ℤˣ (ContinuousMap.id ℝ) := by
  intro h
  have h1 := h (-1 : ℤˣ) (1 : ℝ)
  simp only [ContinuousMap.id_apply, Units.smul_def, Units.val_neg, Units.val_one,
    neg_smul, one_smul] at h1
  norm_num at h1

/-- Positive witness on $\mathbb{Z}^\times \curvearrowright \mathbb{R}$: the upper orbital envelope
of $\mathrm{id}_{\mathbb{R}}$ equals the absolute value $x \mapsto |x|$. -/
theorem orbitSupMap_units_int_id_apply (x : ℝ) :
    orbitSupMap ℤˣ (ContinuousMap.id ℝ) x = |x| := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := exists_smul_eq_orbitSupMap (G := ℤˣ) (ContinuousMap.id ℝ) x
    rw [← hu, ContinuousMap.id_apply]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa only [one_smul] using le_abs_self x
    · simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] using
        neg_le_abs x
  · refine abs_le'.mpr ⟨apply_le_orbitSupMap (ContinuousMap.id ℝ) x, ?_⟩
    simpa only [ContinuousMap.id_apply, Units.smul_def, Units.val_neg, Units.val_one,
      neg_smul, one_smul] using smul_le_orbitSupMap (ContinuousMap.id ℝ) (-1 : ℤˣ) x

/-- Positive witness on $\mathbb{Z}^\times \curvearrowright \mathbb{R}$: the lower orbital envelope
of $\mathrm{id}_{\mathbb{R}}$ equals $x \mapsto -|x|$. -/
theorem orbitInfMap_units_int_id_apply (x : ℝ) :
    orbitInfMap ℤˣ (ContinuousMap.id ℝ) x = -|x| := by
  refine le_antisymm ?_ ?_
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      simpa only [ContinuousMap.id_apply, Units.smul_def, Units.val_neg, Units.val_one,
        neg_smul, one_smul] using orbitInfMap_le_smul (ContinuousMap.id ℝ) (-1 : ℤˣ) x
    · rw [abs_of_nonpos hx, neg_neg]
      exact orbitInfMap_le_apply (ContinuousMap.id ℝ) x
  · obtain ⟨u, hu⟩ := exists_smul_eq_orbitInfMap (G := ℤˣ) (ContinuousMap.id ℝ) x
    rw [← hu, ContinuousMap.id_apply]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa only [one_smul] using neg_abs_le x
    · simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
        neg_le_neg_iff] using le_abs_self x

/-- Positive non-vacuity witness on $\mathbb{Z}^\times \curvearrowright \mathbb{R}$: the
non-constant absolute value map $x \mapsto |x|$ is $\mathbb{Z}^\times$-orbit-invariant. -/
theorem isOrbitInvariant_units_int_abs :
    IsOrbitInvariant ℤˣ (abs : ℝ → ℝ) := fun u x ↦ by
  rw [← orbitSupMap_units_int_id_apply, ← orbitSupMap_units_int_id_apply]
  exact isOrbitInvariant_orbitSupMap (ContinuousMap.id ℝ) u x

/-- Negative witness for non-compact group actions: under the scaling action of the non-compact
multiplicative group $\mathbb{R}^\times$ on $\mathbb{R}$, every continuous
$\mathbb{R}^\times$-orbit-invariant map $f : C(\mathbb{R}, \mathbb{R})$ is constant and satisfies
$f(x) = f(0)$ for all $x \in \mathbb{R}$. -/
theorem apply_eq_zero_of_isOrbitInvariant_units_real {f : C(ℝ, ℝ)}
    (hf : IsOrbitInvariant ℝˣ f) (x : ℝ) :
    f x = f 0 := by
  have hseq : ∀ n : ℕ, f ((1 / ((n : ℝ) + 1)) * x) = f x := fun n ↦ by
    have hn : (1 / ((n : ℝ) + 1)) ≠ 0 := one_div_ne_zero (by positivity)
    simpa only [Units.smul_def, Units.val_mk0, smul_eq_mul] using hf (Units.mk0 _ hn) x
  have htend : Tendsto (fun n : ℕ ↦ f ((1 / ((n : ℝ) + 1)) * x)) atTop (𝓝 (f 0)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * x) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const x
    exact (f.continuous.tendsto 0).comp h0
  have hconst : Tendsto (fun n : ℕ ↦ f ((1 / ((n : ℝ) + 1)) * x)) atTop (𝓝 (f x)) := by
    simpa only [hseq] using tendsto_const_nhds
  exact tendsto_nhds_unique hconst htend

/-- Sharpness witness for compactness of $G$: although $0$ and $1$ lie in distinct
$\mathbb{R}^\times$-orbits of the $T_{3.5}$ space $\mathbb{R}$, no continuous
$\mathbb{R}^\times$-orbit-invariant map $f : C(\mathbb{R}, \mathbb{R})$ separates $0$ and $1$. -/
theorem not_exists_isOrbitInvariant_units_real_sep :
    ¬ ∃ f : C(ℝ, ℝ), IsOrbitInvariant ℝˣ f ∧ f 0 ≠ f 1 := by
  rintro ⟨f, hf, hne⟩
  exact hne (apply_eq_zero_of_isOrbitInvariant_units_real hf 1).symm

end Witnesses

end PaperLib.MulAction
