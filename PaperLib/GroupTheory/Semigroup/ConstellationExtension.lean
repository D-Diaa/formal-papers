/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.Constellation

/-!
# Canonical Extensions of Constellations

Paper-independent theory of canonical extensions $C(\mathcal{Q})$ of constellations
(Gould–Stokes 2017, Section 3): left-to-right diagram composition on
`CategoryTheory.PartialCategory`, composable constellations (`IsComposable`), the canonical
extension category $C(\mathcal{Q}) = \{(s, e) \mid e \in D(\mathcal{Q}),\, \exists\, s \cdot e\}$,
the projection radiant $C(\mathcal{Q}) \to \mathcal{Q}$ (Proposition 3.2 of Gould–Stokes 2017),
canonical congruences on constellations and categories (`IsCanonicalCongruence`), the
characterization $\mathcal{K} \cong C(\mathcal{K}/\delta)$ (Proposition 3.9 and Theorem 3.10 of
Gould–Stokes 2017), and functoriality $C(\rho) : C(\mathcal{P}) \to C(\mathcal{Q})$ for
radiants $\rho$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `CategoryTheory.PartialCategory.diagramComp?`, `CategoryTheory.PartialCategory.DiagramComp`,
  `CategoryTheory.PartialCategory.diagramComp`: left-to-right diagram composition on a
  single-sorted partial category.
- `Semigroup.Constellation.IsComposable`: composability predicate for constellations.
- `Semigroup.Constellation.CanonicalExtension`, `Semigroup.Constellation.canonicalExtension`:
  underlying carrier and `CategoryTheory.PartialCategory` structure of the canonical extension
  $C(\mathcal{Q})$.
- `Semigroup.Constellation.canonicalExtensionProj`: first-projection map $C(\mathcal{Q}) \to Q$.
- `Semigroup.Constellation.IsCanonicalCongruence`: congruences separating projections and
  right-cancellative across projections.
- `Semigroup.Constellation.quotientCanonicalExtensionIso`: quotient constellation on `Quotient δ`
  together with the partial category isomorphism `𝒞 ≅ C(𝒞 / δ)`.
- `Semigroup.Constellation.canonicalExtensionMap`: functorial action $C(\rho)$ of a radiant.
- `Semigroup.Constellation.nonComposableBoolConstellation`: negative sharpness witness failing
  `IsComposable`.

## Main results

- `CategoryTheory.PartialCategory.diagramComp_iff`,
  `CategoryTheory.PartialCategory.diagramComp_assoc`: composability and associativity laws for
  diagram-order composition.
- `Semigroup.Constellation.isComposable_iff_exists_comp`: equivalence between composability with
  projections and existence of any right factor.
- `Semigroup.Constellation.canonicalExtension_comp_iff`,
  `Semigroup.Constellation.canonicalExtension_isIdentity_iff`: composability and identity
  characterizations in $C(\mathcal{Q})$.
- `Semigroup.Constellation.isRadiant_canonicalExtensionProj`,
  `Semigroup.Constellation.isFullRadiant_canonicalExtensionProj`: Gould–Stokes 2017 Proposition 3.2
  showing $(s, e) \mapsto s$ is a full surjective radiant whenever $\mathcal{Q}$ is composable.
- `Semigroup.Constellation.isCanonicalCongruence_partialCategory_iff`: Gould–Stokes 2017
  Corollary 3.7 characterizing canonical congruences on partial categories.
- `Semigroup.Constellation.canonicalExtensionMap_isHom`,
  `Semigroup.Constellation.canonicalExtensionMap_id`,
  `Semigroup.Constellation.canonicalExtensionMap_comp`: Gould–Stokes 2017 Proposition 3.3
  functoriality of $C(-)$ on radiants.
- `Semigroup.Constellation.canonicalExtension_partialTransformation_bool_nontrivial`,
  `Semigroup.Constellation.nonComposableBoolConstellation_not_isComposable`: positive nontriviality
  and negative sharpness witnesses.

## References

- Victoria Gould and Tim Stokes, *Constellations and their relationship with categories*,
  Algebra Universalis 77 (2017), 271–304, `doi:10.1007/s00012-017-0432-5`.
- Victoria Gould and Christopher Hollings, *Restriction semigroups and inductive constellations*,
  Communications in Algebra 37 (2009), 2683–2703, `doi:10.1080/00927870902887096`.
- Mark V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*,
  World Scientific, 1998, `doi:10.1142/3645`.
- John M. Howie, *Fundamentals of Semigroup Theory*,
  Oxford University Press, 1995, `doi:10.1093/oso/9780198511946.001.0001`.
- Emily Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN `048680903X`.

## Tags

semigroup, constellation, canonical extension, partial category, canonical congruence, radiant
-/

public section

universe u v w

/-! ### 1. Diagram-Order Composition on `CategoryTheory.PartialCategory` -/

namespace CategoryTheory.PartialCategory
section DiagramComp
variable {C : Type u} (𝒞 : PartialCategory C)

/-- Left-to-right diagram-order partial composition `(diagramComp? 𝒞 x y := 𝒞.comp? y x)` on a
single-sorted partial category `𝒞`. -/
@[expose] def diagramComp? (x y : C) : Option C := 𝒞.comp? y x

/-- Definitional unfolding of `diagramComp?`. -/
lemma diagramComp?_def (x y : C) : 𝒞.diagramComp? x y = 𝒞.comp? y x := rfl

/-- Left-to-right composability predicate: `x ∘ y` exists iff `ran x = dom y`. -/
@[expose] def DiagramComp (x y : C) : Prop := 𝒞.Comp y x

/-- Definitional unfolding of `DiagramComp`. -/
lemma diagramComp_def (x y : C) : 𝒞.DiagramComp x y = 𝒞.Comp y x := rfl

/-- Left-to-right diagram composition exists iff `𝒞.ran x = 𝒞.dom y`. -/
@[simp, grind =]
lemma diagramComp_iff {x y : C} : 𝒞.DiagramComp x y ↔ 𝒞.ran x = 𝒞.dom y :=
  𝒞.comp_iff_dom_eq_ran.trans eq_comm

/-- Totalized left-to-right diagram composition `x ∘ y` on composable arrows `x, y`. -/
@[expose] def diagramComp (x y : C) (h : 𝒞.DiagramComp x y) : C := 𝒞.comp y x h

/-- Express `diagramComp` in terms of `PartialCategory.comp`. -/
lemma diagramComp_eq_comp {x y : C} (h : 𝒞.DiagramComp x y) :
    𝒞.diagramComp x y h = 𝒞.comp y x h := rfl

/-- Domain of a left-to-right diagram composite. -/
@[simp, grind =]
lemma dom_diagramComp {x y : C} (h : 𝒞.DiagramComp x y) :
    𝒞.dom (𝒞.diagramComp x y h) = 𝒞.dom x :=
  𝒞.dom_comp_val h

/-- Range of a left-to-right diagram composite. -/
@[simp, grind =]
lemma ran_diagramComp {x y : C} (h : 𝒞.DiagramComp x y) :
    𝒞.ran (𝒞.diagramComp x y h) = 𝒞.ran y :=
  𝒞.ran_comp_val h

/-- Left unit law for diagram composition: `dom x ∘ x = x`. -/
@[simp, grind =]
lemma diagramComp_dom_self (x : C) :
    𝒞.diagramComp (𝒞.dom x) x (by simp) = x :=
  𝒞.comp_self_dom x

/-- Right unit law for diagram composition: `x ∘ ran x = x`. -/
@[simp, grind =]
lemma diagramComp_self_ran (x : C) :
    𝒞.diagramComp x (𝒞.ran x) (by simp) = x :=
  𝒞.comp_ran_self x

/-- Associativity of totalized left-to-right diagram composition. -/
lemma diagramComp_assoc {x y z : C} (hxy : 𝒞.DiagramComp x y) (hyz : 𝒞.DiagramComp y z) :
    𝒞.diagramComp (𝒞.diagramComp x y hxy) z
        (by rw [diagramComp_iff, ran_diagramComp, ← diagramComp_iff]; exact hyz) =
      𝒞.diagramComp x (𝒞.diagramComp y z hyz)
        (by rw [diagramComp_iff, dom_diagramComp, ← diagramComp_iff]; exact hxy) :=
  𝒞.comp_assoc (x := z) (y := y) (z := x) hyz hxy

end DiagramComp
end CategoryTheory.PartialCategory

/-! ### 2. Composable Constellations and Canonical Extension `C(Q)` -/

namespace Semigroup.Constellation

section CanonicalExtensionDef
variable {Q : Type u}

/-- A constellation `𝒬` is *composable* if for every `a : Q` there exists `e ∈ D(𝒬)` such that
`a · e` is defined (equivalently, some `b : Q` satisfies `Comp a b`). -/
@[expose] def IsComposable (𝒬 : Constellation Q) : Prop :=
  ∀ a : Q, ∃ e : Q, e ∈ 𝒬.projections ∧ 𝒬.Comp a e

/-- Definitional unfolding of `IsComposable`. -/
lemma isComposable_def (𝒬 : Constellation Q) :
    𝒬.IsComposable = (∀ a : Q, ∃ e : Q, e ∈ 𝒬.projections ∧ 𝒬.Comp a e) := rfl

/-- A constellation is composable iff every element has at least one composable right factor. -/
theorem isComposable_iff_exists_comp (𝒬 : Constellation Q) :
    𝒬.IsComposable ↔ ∀ a : Q, ∃ b : Q, 𝒬.Comp a b :=
  ⟨fun h a ↦ let ⟨e, _, hae⟩ := h a; ⟨e, hae⟩,
    fun h a ↦ let ⟨b, hab⟩ := h a
      ⟨𝒬.dom b, 𝒬.dom_mem_projections b, (𝒬.comp_iff_comp_dom a b).mp hab⟩⟩

/-- Underlying type of the canonical extension
$C(\mathcal{Q}) = \{(s, e) \mid e \in D(\mathcal{Q}),\, \exists\, s \cdot e\}$
of a constellation `𝒬`. -/
@[ext]
structure CanonicalExtension (𝒬 : Constellation Q) where
  /-- First component `s ∈ Q`. -/
  fst : Q
  /-- Second component `e ∈ Q` (target projection). -/
  snd : Q
  /-- Proof that `e ∈ D(𝒬)`. -/
  snd_mem_projections : snd ∈ 𝒬.projections
  /-- Proof that `s · e` is defined in `𝒬`. -/
  comp_fst_snd : 𝒬.Comp fst snd

private lemma canonicalExtension_comp_pair_snd_aux {𝒬 : Constellation Q}
    {p q : CanonicalExtension 𝒬} (h : q.snd = 𝒬.dom p.fst) :
    𝒬.Comp q.fst p.fst :=
  (𝒬.comp_iff_comp_dom q.fst p.fst).mpr (h ▸ q.comp_fst_snd)

/-- The canonical extension category `C(𝒬)` as a `CategoryTheory.PartialCategory`, with
`dom (s, e) = (D(s), D(s))`, `ran (s, e) = (e, e)`, and left-to-right diagram composition
`(s, e) ∘ (t, f) = (s · t, f)` when `e = D(t)` (so `comp? p q` applies `q` then `p`). -/
@[expose] noncomputable def canonicalExtension (𝒬 : Constellation Q) :
    CategoryTheory.PartialCategory (CanonicalExtension 𝒬) where
  comp? p q := by
    classical
    exact if h : q.snd = 𝒬.dom p.fst then
      some ⟨𝒬.mul q.fst p.fst ((𝒬.comp_iff_comp_dom q.fst p.fst).mpr (h ▸ q.comp_fst_snd)),
        p.snd, p.snd_mem_projections,
        (𝒬.comp_mul_left_of_comp_right p.comp_fst_snd
          (𝒬.comp_mul_right_of_comp
            ((𝒬.comp_iff_comp_dom q.fst p.fst).mpr (h ▸ q.comp_fst_snd))
            p.comp_fst_snd)).2.2⟩
    else none
  dom p := ⟨𝒬.dom p.fst, 𝒬.dom p.fst, 𝒬.dom_mem_projections p.fst, 𝒬.comp_dom_dom p.fst⟩
  ran p := ⟨p.snd, p.snd, p.snd_mem_projections, by
    have h : p.snd ∈ 𝒬.projections := p.snd_mem_projections
    change 𝒬.Comp p.snd p.snd
    have hd : 𝒬.Comp (𝒬.dom p.snd) (𝒬.dom p.snd) := 𝒬.comp_dom_dom p.snd
    rwa [h] at hd⟩
  comp?_ran_self p := by
    classical
    have h : p.snd = 𝒬.dom p.snd := p.snd_mem_projections.symm
    change @dite (Option (CanonicalExtension 𝒬)) (p.snd = 𝒬.dom p.snd)
      (Classical.propDecidable _) _ _ = some p
    rw [dite_eq_left_of_eq_true (eq_true h)]
    refine congrArg some (CanonicalExtension.ext ?_ rfl)
    exact 𝒬.mul_right_of_mem_projections p.snd_mem_projections _
  comp?_self_dom p := by
    classical
    change @dite (Option (CanonicalExtension 𝒬)) (𝒬.dom p.fst = 𝒬.dom p.fst)
      (Classical.propDecidable _) _ _ = some p
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    refine congrArg some (CanonicalExtension.ext ?_ rfl)
    exact 𝒬.mul_dom_self p.fst
  dom_ran p := CanonicalExtension.ext p.snd_mem_projections p.snd_mem_projections
  ran_dom _ := rfl
  comp?_isSome_iff p q := by
    classical
    by_cases h : q.snd = 𝒬.dom p.fst
    · simp [h]
    · refine ⟨fun hc ↦ by simp [h] at hc, fun heq ↦ ?_⟩
      exact absurd (congrArg CanonicalExtension.snd heq).symm h
  ran_comp p q z hz := by
    classical
    change @dite (Option (CanonicalExtension 𝒬))
      (q.snd = 𝒬.dom p.fst) (Classical.propDecidable _) _ _ = some z at hz
    by_cases h : q.snd = 𝒬.dom p.fst
    · rw [dite_eq_left_of_eq_true (eq_true h), Option.some.injEq] at hz
      have hsnd : z.snd = p.snd := (congrArg CanonicalExtension.snd hz).symm
      exact CanonicalExtension.ext hsnd hsnd
    · simp [h] at hz
  dom_comp p q z hz := by
    classical
    change @dite (Option (CanonicalExtension 𝒬))
      (q.snd = 𝒬.dom p.fst) (Classical.propDecidable _) _ _ = some z at hz
    by_cases h : q.snd = 𝒬.dom p.fst
    · rw [dite_eq_left_of_eq_true (eq_true h), Option.some.injEq] at hz
      have hqt : 𝒬.Comp q.fst p.fst :=
        (𝒬.comp_iff_comp_dom q.fst p.fst).mpr (h ▸ q.comp_fst_snd)
      have hfst : z.fst = 𝒬.mul q.fst p.fst hqt := (congrArg CanonicalExtension.fst hz).symm
      refine CanonicalExtension.ext ?_ ?_ <;>
        exact (congrArg 𝒬.dom hfst).trans (𝒬.dom_mul _)
    · simp [h] at hz
  comp?_assoc p q r := by
    classical
    by_cases hqr : r.snd = 𝒬.dom q.fst <;> by_cases hpq : q.snd = 𝒬.dom p.fst
    · -- Only the doubly composable case requires invoking `(Q1)–(Q3)` on `fst`.
      have hqt : 𝒬.Comp q.fst p.fst :=
        (𝒬.comp_iff_comp_dom q.fst p.fst).mpr (hpq ▸ q.comp_fst_snd)
      have hrq : 𝒬.Comp r.fst q.fst :=
        (𝒬.comp_iff_comp_dom r.fst q.fst).mpr (hqr ▸ r.comp_fst_snd)
      have hr_qp : r.snd = 𝒬.dom (𝒬.mul q.fst p.fst hqt) := by
        rw [𝒬.dom_mul]; exact hqr
      change Option.bind (@dite (Option (CanonicalExtension 𝒬))
          (r.snd = 𝒬.dom q.fst) (Classical.propDecidable _) _ _) _ =
        Option.bind (@dite (Option (CanonicalExtension 𝒬))
          (q.snd = 𝒬.dom p.fst) (Classical.propDecidable _) _ _) _
      rw [dite_eq_left_of_eq_true (eq_true hqr), Option.bind_some]
      change @dite (Option (CanonicalExtension 𝒬)) (q.snd = 𝒬.dom p.fst)
          (Classical.propDecidable _) _ _ =
        Option.bind (@dite (Option (CanonicalExtension 𝒬))
          (q.snd = 𝒬.dom p.fst) (Classical.propDecidable _) _ _) _
      simp only [hpq, ↓reduceDIte, Option.bind_some]
      change some ⟨𝒬.mul (𝒬.mul r.fst q.fst hrq) p.fst _, p.snd, _, _⟩ =
        @dite (Option (CanonicalExtension 𝒬))
          (r.snd = 𝒬.dom (𝒬.mul q.fst p.fst hqt)) (Classical.propDecidable _) _ _
      rw [dite_eq_left_of_eq_true (eq_true hr_qp), Option.some.injEq]
      refine CanonicalExtension.ext ?_ rfl
      obtain ⟨_, _, heq⟩ := 𝒬.mul_assoc_of_comp hrq hqt
      exact heq.symm
    · simp [hqr, hpq]
    · simp [hqr, hpq, 𝒬.dom_mul]
    · simp [hqr, hpq]

private lemma canonicalExtension_comp?_eq_dite {𝒬 : Constellation Q}
    (p q : CanonicalExtension 𝒬) :
    (canonicalExtension 𝒬).comp? p q =
      @dite (Option (CanonicalExtension 𝒬)) (q.snd = 𝒬.dom p.fst)
        (Classical.propDecidable _)
        (fun h ↦ some ⟨𝒬.mul q.fst p.fst (canonicalExtension_comp_pair_snd_aux h),
          p.snd, p.snd_mem_projections,
          (𝒬.comp_mul_left_of_comp_right p.comp_fst_snd
            (𝒬.comp_mul_right_of_comp (canonicalExtension_comp_pair_snd_aux h)
              p.comp_fst_snd)).2.2⟩)
        (fun _ ↦ none) := rfl

/-- Domain arrow `(D(s), D(s))` of `(s, e)` in `canonicalExtension 𝒬`. -/
lemma canonicalExtension_dom {𝒬 : Constellation Q} (p : CanonicalExtension 𝒬) :
    (canonicalExtension 𝒬).dom p =
      ⟨𝒬.dom p.fst, 𝒬.dom p.fst, 𝒬.dom_mem_projections p.fst, 𝒬.comp_dom_dom p.fst⟩ := rfl

/-- First coordinate of `dom p` in `canonicalExtension 𝒬`. -/
@[simp, grind =]
lemma canonicalExtension_dom_fst {𝒬 : Constellation Q} (p : CanonicalExtension 𝒬) :
    ((canonicalExtension 𝒬).dom p).fst = 𝒬.dom p.fst := rfl

/-- Second coordinate of `dom p` in `canonicalExtension 𝒬`. -/
@[simp, grind =]
lemma canonicalExtension_dom_snd {𝒬 : Constellation Q} (p : CanonicalExtension 𝒬) :
    ((canonicalExtension 𝒬).dom p).snd = 𝒬.dom p.fst := rfl

/-- First coordinate of `ran p` in `canonicalExtension 𝒬`. -/
@[simp, grind =]
lemma canonicalExtension_ran {𝒬 : Constellation Q} (p : CanonicalExtension 𝒬) :
    ((canonicalExtension 𝒬).ran p).fst = p.snd := rfl

/-- Second coordinate of `ran p` in `canonicalExtension 𝒬`. -/
@[simp, grind =]
lemma canonicalExtension_ran_snd {𝒬 : Constellation Q} (p : CanonicalExtension 𝒬) :
    ((canonicalExtension 𝒬).ran p).snd = p.snd := rfl

/-- Composability criterion in `canonicalExtension 𝒬`: `p ∘ q` exists iff `q.snd = dom p.fst`. -/
@[simp, grind =]
lemma canonicalExtension_comp_iff {𝒬 : Constellation Q} {p q : CanonicalExtension 𝒬} :
    (canonicalExtension 𝒬).Comp p q ↔ q.snd = 𝒬.dom p.fst := by
  classical
  rw [CategoryTheory.PartialCategory.comp_iff_isSome, canonicalExtension_comp?_eq_dite]
  by_cases h : q.snd = 𝒬.dom p.fst <;> simp [h]

/-- Left-to-right diagram composability in `canonicalExtension 𝒬`. -/
lemma canonicalExtension_diagramComp_iff {𝒬 : Constellation Q} {p q : CanonicalExtension 𝒬} :
    (canonicalExtension 𝒬).DiagramComp p q ↔ p.snd = 𝒬.dom q.fst := by
  rw [(canonicalExtension 𝒬).diagramComp_iff]
  exact ⟨fun h ↦ congrArg CanonicalExtension.fst h, fun h ↦ CanonicalExtension.ext h h⟩

/-- Characterization of `comp? p q = some z` in `canonicalExtension 𝒬`. -/
lemma canonicalExtension_comp?_eq_some_iff {𝒬 : Constellation Q}
    {p q z : CanonicalExtension 𝒬} :
    (canonicalExtension 𝒬).comp? p q = some z ↔
      ∃ h : q.snd = 𝒬.dom p.fst,
        z.fst = 𝒬.mul q.fst p.fst
          ((𝒬.comp_iff_comp_dom q.fst p.fst).mpr (h ▸ q.comp_fst_snd)) ∧
        z.snd = p.snd := by
  classical
  rw [canonicalExtension_comp?_eq_dite]
  by_cases h : q.snd = 𝒬.dom p.fst
  · rw [dite_eq_left_of_eq_true (eq_true h), Option.some.injEq]
    refine ⟨fun hz ↦ ⟨h, (congrArg CanonicalExtension.fst hz).symm,
      (congrArg CanonicalExtension.snd hz).symm⟩, fun ⟨_, h1, h2⟩ ↦ ?_⟩
    exact CanonicalExtension.ext h1.symm h2.symm
  · refine ⟨fun hc ↦ by simp [h] at hc, fun ⟨h', _⟩ ↦ absurd h' h⟩

/-- First coordinate of a composite in `canonicalExtension 𝒬`. -/
@[simp, grind =]
lemma canonicalExtension_comp_fst {𝒬 : Constellation Q} {p q : CanonicalExtension 𝒬}
    (h : (canonicalExtension 𝒬).Comp p q) :
    ((canonicalExtension 𝒬).comp p q h).fst =
      𝒬.mul q.fst p.fst ((𝒬.comp_iff_comp_dom q.fst p.fst).mpr
        ((canonicalExtension_comp_iff.mp h) ▸ q.comp_fst_snd)) :=
  (canonicalExtension_comp?_eq_some_iff.mp ((canonicalExtension 𝒬).comp?_eq_some h)).2.1

variable {𝒬 : Constellation Q}

/-- Second coordinate of a composite in `canonicalExtension 𝒬`. -/
@[simp, grind =]
lemma canonicalExtension_comp_snd {p q : CanonicalExtension 𝒬}
    (h : (canonicalExtension 𝒬).Comp p q) :
    ((canonicalExtension 𝒬).comp p q h).snd = p.snd :=
  (canonicalExtension_comp?_eq_some_iff.mp ((canonicalExtension 𝒬).comp?_eq_some h)).2.2

/-- Characterization of identities in `canonicalExtension 𝒬`: pairs `(e, e)` with `e ∈ D(𝒬)`. -/
@[grind =]
lemma canonicalExtension_isIdentity_iff {p : CanonicalExtension 𝒬} :
    (canonicalExtension 𝒬).IsIdentity p ↔ p.fst ∈ 𝒬.projections ∧ p.snd = p.fst := by
  refine ⟨fun hp ↦ ?_, fun ⟨h1, h2⟩ ↦ CanonicalExtension.ext h1 (h1.trans h2.symm)⟩
  have hfst : p.fst = 𝒬.dom p.fst := congrArg CanonicalExtension.fst hp.symm
  have hsnd : p.snd = 𝒬.dom p.fst := congrArg CanonicalExtension.snd hp.symm
  exact ⟨hfst.symm, hsnd.trans hfst.symm⟩

end CanonicalExtensionDef

/-! ### 3. Canonical Projection Radiant `C(Q) → Q` (Gould–Stokes Proposition 3.2) -/

section CanonicalProjection
variable {Q : Type u} (𝒬 : Constellation Q)

/-- The canonical projection `C(𝒬) → Q`, `(s, e) ↦ s`. -/
@[expose] def canonicalExtensionProj (p : CanonicalExtension 𝒬) : Q := p.fst

/-- Definitional evaluation of `canonicalExtensionProj`. -/
@[grind =]
lemma canonicalExtensionProj_apply (p : CanonicalExtension 𝒬) :
    canonicalExtensionProj 𝒬 p = p.fst := rfl

/-- `canonicalExtensionProj 𝒬` is a radiant from `C(𝒬)` (viewed as a constellation) to `𝒬`. -/
theorem isRadiant_canonicalExtensionProj :
    IsRadiant (ofPartialCategory (canonicalExtension 𝒬)) 𝒬 (canonicalExtensionProj 𝒬) := by
  refine ⟨fun p ↦ rfl, fun p q hpq ↦ ?_⟩
  change (canonicalExtension 𝒬).Comp q p at hpq
  have heq : p.snd = 𝒬.dom q.fst := canonicalExtension_comp_iff.mp hpq
  have hmul : 𝒬.Comp p.fst q.fst := (𝒬.comp_iff_comp_dom p.fst q.fst).mpr (heq ▸ p.comp_fst_snd)
  refine ⟨hmul, ?_⟩
  change 𝒬.mul p.fst q.fst hmul = ((canonicalExtension 𝒬).comp q p hpq).fst
  rw [canonicalExtension_comp_fst hpq]

/-- Gould–Stokes 2017 Proposition 3.2: when `𝒬` is composable, `(s, e) ↦ s` is a full surjective
radiant `C(𝒬) → 𝒬`. -/
theorem isFullRadiant_canonicalExtensionProj (hcomp : 𝒬.IsComposable) :
    IsFullRadiant (ofPartialCategory (canonicalExtension 𝒬)) 𝒬 (canonicalExtensionProj 𝒬) ∧
      Function.Surjective (canonicalExtensionProj 𝒬) := by
  refine ⟨⟨isRadiant_canonicalExtensionProj 𝒬, fun p q h _ ↦ ?_⟩, fun s ↦ ?_⟩
  · have hpd : 𝒬.Comp p.fst (𝒬.dom q.fst) := (𝒬.comp_iff_comp_dom p.fst q.fst).mp h
    let p' : CanonicalExtension 𝒬 := ⟨p.fst, 𝒬.dom q.fst, 𝒬.dom_mem_projections q.fst, hpd⟩
    exact ⟨p', q, rfl, rfl, canonicalExtension_comp_iff.mpr rfl⟩
  · obtain ⟨e, he_proj, hse⟩ := hcomp s
    exact ⟨⟨s, e, he_proj, hse⟩, rfl⟩

end CanonicalProjection

/-! ### 4. Canonical Congruences and Quotient Characterization (Gould–Stokes 2017) -/

section CanonicalCongruence
variable {Q : Type u} (𝒬 : Constellation Q)

/-- A *canonical congruence* on a constellation `𝒬` is a congruence `δ` that separates
projections and is right-cancellative across `δ` with respect to projections (`a δ b`, `a · e`,
and `b · e` defined for `e ∈ D(𝒬)` implies `a = b`). -/
structure IsCanonicalCongruence (δ : Setoid Q) : Prop extends 𝒬.IsCongruence δ where
  /-- `δ` separates projections: `(e, f) ∈ δ` for `e, f ∈ D(Q)` forces `e = f`. -/
  sep_projections : ∀ ⦃e f : Q⦄, e ∈ 𝒬.projections → f ∈ 𝒬.projections → δ e f → e = f
  /-- Right cancellation across `δ` with respect to projections. -/
  eq_of_rel_of_comp_proj : ∀ ⦃a b e : Q⦄, δ a b → e ∈ 𝒬.projections →
    𝒬.Comp a e → 𝒬.Comp b e → a = b

/-- Gould–Stokes 2017 Corollary 3.7: on a single-sorted partial category `𝒞`, an equivalence
relation `δ` is a canonical congruence on `ofPartialCategory 𝒞` if and only if:
1. `(a, b) ∈ δ` implies `dom a = dom b`;
2. `(a, b) ∈ δ` and `ran a = ran b` implies `a = b`;
3. `(b, c) ∈ δ` and `a ∘ b` (equivalently `a ∘ c`) exists implies `(a ∘ b, a ∘ c) ∈ δ`. -/
theorem isCanonicalCongruence_partialCategory_iff {C : Type u}
    (𝒞 : CategoryTheory.PartialCategory C) (δ : Setoid C) :
    (ofPartialCategory 𝒞).IsCanonicalCongruence δ ↔
      (∀ ⦃a b : C⦄, δ a b → 𝒞.dom a = 𝒞.dom b) ∧
      (∀ ⦃a b : C⦄, δ a b → 𝒞.ran a = 𝒞.ran b → a = b) ∧
      (∀ ⦃a b c : C⦄, δ b c → ∀ hab : 𝒞.DiagramComp a b,
        ∃ hc : 𝒞.DiagramComp a c,
          δ (𝒞.diagramComp a b hab) (𝒞.diagramComp a c hc)) := by
  refine ⟨fun hδ ↦ ⟨fun a b hab ↦ ?_, fun a b hab hran ↦ ?_, fun a b c hbc hab ↦ ?_⟩,
    fun ⟨hdom, hran, hcomp⟩ ↦ ⟨⟨fun a b hab ↦ ?_, fun a₁ a₂ b₁ b₂ h₁ h₂ ha hb ↦ ?_⟩,
      fun e f he hf hef ↦ ?_, fun a b e hab he hae hbe ↦ ?_⟩⟩
  · exact hδ.sep_projections (𝒞.dom_mem_identities a) (𝒞.dom_mem_identities b)
      (hδ.dom_rel hab)
  · have har : (ofPartialCategory 𝒞).Comp a (𝒞.ran a) := 𝒞.comp_ran a
    have hbr : (ofPartialCategory 𝒞).Comp b (𝒞.ran a) := hran ▸ 𝒞.comp_ran b
    exact hδ.eq_of_rel_of_comp_proj hab (𝒞.ran_mem_identities a) har hbr
  · have hdb_dc : 𝒞.dom b = 𝒞.dom c :=
      hδ.sep_projections (𝒞.dom_mem_identities b) (𝒞.dom_mem_identities c) (hδ.dom_rel hbc)
    have hac : 𝒞.DiagramComp a c := by
      rw [𝒞.diagramComp_iff, ← hdb_dc]
      exact 𝒞.diagramComp_iff.mp hab
    exact ⟨hac, hδ.mul_rel hab hac (δ.refl a) hbc⟩
  · change δ (𝒞.dom a) (𝒞.dom b)
    rw [hdom hab]
  · have hda : 𝒞.dom b₁ = 𝒞.dom b₂ := hdom hb
    have ha₁b₂ : 𝒞.DiagramComp a₁ b₂ := by
      rw [𝒞.diagramComp_iff, ← hda]
      exact 𝒞.diagramComp_iff.mp h₁
    obtain ⟨_, hr1⟩ := hcomp hb h₁
    have hcomp_eq : 𝒞.DiagramComp a₂ b₂ := h₂
    have h12 : 𝒞.diagramComp a₁ b₂ ha₁b₂ = 𝒞.diagramComp a₂ b₂ hcomp_eq := by
      have hr12 : 𝒞.ran a₁ = 𝒞.ran a₂ := by
        have r1 : 𝒞.ran a₁ = 𝒞.dom b₁ := 𝒞.diagramComp_iff.mp h₁
        have r2 : 𝒞.ran a₂ = 𝒞.dom b₂ := 𝒞.diagramComp_iff.mp h₂
        rw [r1, r2, hda]
      have ha_eq : a₁ = a₂ := hran ha hr12
      subst ha_eq
      rfl
    exact δ.trans hr1 (h12 ▸ δ.refl _)
  · exact he.symm.trans ((hdom hef).trans hf)
  · have hre : 𝒞.ran a = e := (𝒞.ran_unique he hae).symm
    have hbe' : 𝒞.ran b = e := (𝒞.ran_unique he hbe).symm
    exact hran hab (hre.trans hbe'.symm)

/-- Gould–Stokes 2017 Proposition 3.9 and Theorem 3.10: if `δ` is a canonical congruence on
a single-sorted partial category `𝒞`, then `Quotient δ` carries a composable constellation
structure `𝒬q` (with quotient operations `quotientMul?` and `⟦𝒞.dom ·⟧`), and `𝒞` is isomorphic
as a `CategoryTheory.PartialCategory` to `canonicalExtension 𝒬q` via `s ↦ (⟦s⟧, ⟦𝒞.ran s⟧)`. -/
@[expose] noncomputable def quotientCanonicalExtensionIso {C : Type u}
    (𝒞 : CategoryTheory.PartialCategory C) {δ : Setoid C}
    (hδ : (ofPartialCategory 𝒞).IsCanonicalCongruence δ) :
    Σ 𝒬q : Constellation (Quotient δ),
      PProd (𝒬q.mul? = (ofPartialCategory 𝒞).quotientMul? δ ∧
        (∀ s : C, 𝒬q.dom ⟦s⟧ = ⟦𝒞.dom s⟧) ∧ 𝒬q.IsComposable)
        (𝒞.Iso (canonicalExtension 𝒬q)) := by
  classical
  have hchar := (isCanonicalCongruence_partialCategory_iff 𝒞 δ).mp hδ
  have hdom_rel : ∀ a b : C, δ a b → 𝒞.dom a = 𝒞.dom b := fun _ _ hab ↦ hchar.1 hab
  let mul? : Quotient δ → Quotient δ → Option (Quotient δ) :=
    (ofPartialCategory 𝒞).quotientMul? δ
  let dom : Quotient δ → Quotient δ := Quotient.lift (fun s ↦ ⟦𝒞.dom s⟧)
    (fun a b hab ↦ Quotient.sound ((hdom_rel a b hab) ▸ δ.refl _))
  have hmul_eq : ∀ a b c : Quotient δ,
      mul? a b = some c ↔
        ∃ s t : C, ∃ h : 𝒞.DiagramComp s t,
          ⟦s⟧ = a ∧ ⟦t⟧ = b ∧ ⟦𝒞.diagramComp s t h⟧ = c :=
    fun a b c ↦ (ofPartialCategory 𝒞).quotientMul?_eq_some_iff δ hδ.toIsCongruence a b c
  -- Step 1: Verify constellation axioms `(Q1)–(Q3)` on `Quotient δ` and build `𝒬q`.
  have hQ1 : ∀ x y z w : Quotient δ,
      (mul? y z).bind (mul? x ·) = some w → (mul? x y).bind (mul? · z) = some w := by
    intro x y z w h
    cases hyz : mul? y z with
    | none => simp [hyz] at h
    | some u =>
      rw [hyz, Option.bind_some] at h
      obtain ⟨s, t, hst, rfl, htu, rfl⟩ := (hmul_eq x u w).mp h
      obtain ⟨b, c, hbc, rfl, rfl, hmul_bc⟩ := (hmul_eq y z u).mp hyz
      have htbc : δ t (𝒞.diagramComp b c hbc) := Quotient.exact (htu.trans hmul_bc.symm)
      have hdom_t : 𝒞.dom t = 𝒞.dom b := (hdom_rel _ _ htbc).trans (𝒞.dom_diagramComp hbc)
      have hsb : 𝒞.DiagramComp s b := by
        rw [𝒞.diagramComp_iff, ← hdom_t]; exact 𝒞.diagramComp_iff.mp hst
      have hsbc : 𝒞.DiagramComp (𝒞.diagramComp s b hsb) c := by
        rw [𝒞.diagramComp_iff, 𝒞.ran_diagramComp]; exact 𝒞.diagramComp_iff.mp hbc
      have hleft : mul? ⟦s⟧ ⟦b⟧ = some ⟦𝒞.diagramComp s b hsb⟧ :=
        (hmul_eq _ _ _).mpr ⟨s, b, hsb, rfl, rfl, rfl⟩
      have hright : mul? ⟦𝒞.diagramComp s b hsb⟧ ⟦c⟧ =
          some ⟦𝒞.diagramComp (𝒞.diagramComp s b hsb) c hsbc⟧ :=
        (hmul_eq _ _ _).mpr ⟨𝒞.diagramComp s b hsb, c, hsbc, rfl, rfl, rfl⟩
      rw [hleft, Option.bind_some, hright]
      congr 1
      apply Quotient.sound
      obtain ⟨hst', hrel⟩ := hchar.2.2 htbc hst
      have heq_comp : 𝒞.diagramComp s (𝒞.diagramComp b c hbc) hst' =
          𝒞.diagramComp (𝒞.diagramComp s b hsb) c hsbc :=
        (𝒞.diagramComp_assoc hsb hbc).symm
      rw [heq_comp] at hrel
      exact δ.symm hrel
  have hQ2 : ∀ x y z : Quotient δ,
      (mul? x y).isSome → (mul? y z).isSome → ((mul? y z).bind (mul? x ·)).isSome := by
    intro x y z hxy hyz
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hxy
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hyz
    obtain ⟨s₁, t₁, hst₁, rfl, hy₁, rfl⟩ := (hmul_eq x y u).mp hu
    obtain ⟨b, c, hbc, hb, rfl, rfl⟩ := (hmul_eq y z v).mp hv
    have ht₁b : δ t₁ b := Quotient.exact (hy₁.trans hb.symm)
    have hdom_eq : 𝒞.dom t₁ = 𝒞.dom b := hdom_rel _ _ ht₁b
    have hcomp_s1_bc : 𝒞.DiagramComp s₁ (𝒞.diagramComp b c hbc) := by
      rw [𝒞.diagramComp_iff, 𝒞.dom_diagramComp, ← hdom_eq]
      exact 𝒞.diagramComp_iff.mp hst₁
    have hres : mul? ⟦s₁⟧ ⟦𝒞.diagramComp b c hbc⟧ =
        some ⟦𝒞.diagramComp s₁ (𝒞.diagramComp b c hbc) hcomp_s1_bc⟧ :=
      (hmul_eq _ _ _).mpr ⟨s₁, 𝒞.diagramComp b c hbc, hcomp_s1_bc, rfl, rfl, rfl⟩
    rw [hv, Option.bind_some, hres]
    rfl
  have hright_id : ∀ e : C, IsRightIdentity mul? ⟦𝒞.dom e⟧ := by
    intro e x hx
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨s, t, hst, hs, ht, hmul_st⟩ := (hmul_eq x ⟦𝒞.dom e⟧ u).mp hu
    have htd : δ t (𝒞.dom e) := Quotient.exact ht
    have hdt : 𝒞.dom t = 𝒞.dom e := (hdom_rel _ _ htd).trans (𝒞.dom_dom e)
    have hrt : 𝒞.ran s = 𝒞.dom e := (𝒞.diagramComp_iff.mp hst).trans hdt
    have hce : 𝒞.DiagramComp s (𝒞.dom e) := 𝒞.diagramComp_iff.mpr (hrt.trans (𝒞.dom_dom e).symm)
    have h1 : 𝒞.diagramComp s (𝒞.dom e) hce = s :=
      𝒞.comp_left_of_isIdentity (𝒞.isIdentity_dom e) hce
    obtain ⟨_, hrel⟩ := hchar.2.2 htd hst
    have hrel' : δ (𝒞.diagramComp s t hst) s := by simpa [h1] using hrel
    rw [hu, ← hmul_st, ← hs]
    exact congrArg some (Quotient.sound hrel')
  have hdom_self : ∀ x : Quotient δ, mul? (dom x) x = some x := Quotient.ind fun s ↦
    (hmul_eq _ _ _).mpr ⟨𝒞.dom s, s, 𝒞.comp_dom s, rfl, rfl,
      congrArg Quotient.mk' (𝒞.diagramComp_dom_self s)⟩
  have hdom_uniq : ∀ x e : Quotient δ,
      IsRightIdentity mul? e → mul? e x = some x → e = dom x := by
    refine Quotient.ind fun s ↦ Quotient.ind fun f hf hfs ↦ ?_
    obtain ⟨a, b, hab, ha, _, hmul_ab⟩ := (hmul_eq ⟦f⟧ ⟦s⟧ ⟦s⟧).mp hfs
    have hdom_a : 𝒞.dom a = 𝒞.dom s :=
      (𝒞.dom_diagramComp hab).symm.trans (hdom_rel _ _ (Quotient.exact hmul_ab))
    have hid : mul? ⟦𝒞.dom f⟧ ⟦f⟧ = some ⟦f⟧ := hdom_self ⟦f⟧
    have hfd : (⟦f⟧ : Quotient δ) = ⟦𝒞.dom f⟧ :=
      Option.some.inj (hid.symm.trans (hf ⟦𝒞.dom f⟧ (by rw [hid]; rfl)))
    have hdom_f_a : 𝒞.dom f = 𝒞.dom a := hdom_rel _ _ (Quotient.exact ha.symm)
    exact hfd.trans (by rw [hdom_f_a, hdom_a]; rfl)
  -- Step 2: Assemble the quotient constellation `𝒬q` and prove composability via `𝒞.ran`.
  let 𝒬q : Constellation (Quotient δ) :=
    { mul? := mul?
      dom := dom
      mul?_assoc_left := hQ1
      comp_right_of_comp := hQ2
      dom_isRightIdentity := Quotient.ind hright_id
      mul?_dom_self := hdom_self
      dom_unique := hdom_uniq }
  have hdom : ∀ s : C, 𝒬q.dom ⟦s⟧ = ⟦𝒞.dom s⟧ := fun _ ↦ rfl
  have hran_proj : ∀ s : C, (⟦𝒞.ran s⟧ : Quotient δ) ∈ 𝒬q.projections := fun s ↦ by
    change 𝒬q.dom ⟦𝒞.ran s⟧ = ⟦𝒞.ran s⟧
    rw [hdom, 𝒞.dom_ran]
  have hcomp_sr : ∀ s : C, 𝒬q.Comp ⟦s⟧ ⟦𝒞.ran s⟧ := fun s ↦ by
    have h1 : 𝒬q.mul? ⟦s⟧ ⟦𝒞.ran s⟧ = some ⟦s⟧ :=
      (hmul_eq _ _ _).mpr ⟨s, 𝒞.ran s, 𝒞.comp_ran s, rfl, rfl,
        congrArg Quotient.mk' (𝒞.diagramComp_self_ran s)⟩
    exact 𝒬q.comp_iff_isSome.mpr (by rw [h1]; rfl)
  have hcomp_q : 𝒬q.IsComposable := Quotient.ind fun s ↦ ⟨⟦𝒞.ran s⟧, hran_proj s, hcomp_sr s⟩
  -- Step 3: Construct `φ : C → C(𝒬q)` sending `s ↦ (⟦s⟧, ⟦ran s⟧)` and prove bijectivity.
  let φ : C → CanonicalExtension 𝒬q :=
    fun s ↦ ⟨⟦s⟧, ⟦𝒞.ran s⟧, hran_proj s, hcomp_sr s⟩
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have h1 : (⟦a⟧ : Quotient δ) = ⟦b⟧ := congrArg CanonicalExtension.fst hab
    have h2 : (⟦𝒞.ran a⟧ : Quotient δ) = ⟦𝒞.ran b⟧ := congrArg CanonicalExtension.snd hab
    have hr : 𝒞.ran a = 𝒞.ran b :=
      hδ.sep_projections (𝒞.ran_mem_identities a) (𝒞.ran_mem_identities b) (Quotient.exact h2)
    exact hchar.2.1 (Quotient.exact h1) hr
  have hφ_surj : Function.Surjective φ := fun ⟨p, e, he_proj, hpe⟩ ↦ by
    induction p using Quotient.ind with | _ s =>
    induction e using Quotient.ind with | _ f =>
    have hfm : 𝒬q.mul? ⟦s⟧ ⟦f⟧ = some (𝒬q.mul ⟦s⟧ ⟦f⟧ hpe) := 𝒬q.mul?_eq_some hpe
    obtain ⟨a, b, hab, hsa, hfb, _⟩ := (hmul_eq _ _ _).mp hfm
    have hdb_f : 𝒞.dom b = 𝒞.dom f := hchar.1 (Quotient.exact hfb)
    have hrf : 𝒞.ran a = 𝒞.dom f := (𝒞.diagramComp_iff.mp hab).trans hdb_f
    have hfe : (⟦𝒞.dom f⟧ : Quotient δ) = ⟦f⟧ := (hdom f).symm.trans he_proj
    have h2 : (⟦𝒞.ran a⟧ : Quotient δ) = ⟦f⟧ := by rw [hrf]; exact hfe
    exact ⟨a, CanonicalExtension.ext hsa h2⟩
  let eqv : C ≃ CanonicalExtension 𝒬q := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  -- Step 4: Verify that `φ` is a partial category homomorphism, hence an isomorphism.
  have hφ_hom : 𝒞.IsHom (canonicalExtension 𝒬q) φ := by
    refine ⟨fun s ↦ CanonicalExtension.ext ?_ ?_, fun s ↦ CanonicalExtension.ext ?_ ?_,
      fun x y hxy ↦ ?_⟩
    · rw [canonicalExtension_dom_fst]
      exact (hdom s).symm
    · rw [canonicalExtension_dom_snd]
      change ⟦𝒞.ran (𝒞.dom s)⟧ = 𝒬q.dom ⟦s⟧
      rw [𝒞.ran_dom, hdom s]
    · rw [canonicalExtension_ran]
    · rw [canonicalExtension_ran_snd]
      change ⟦𝒞.ran (𝒞.ran s)⟧ = ⟦𝒞.ran s⟧
      rw [𝒞.ran_ran]
    · have h1 : (⟦𝒞.ran y⟧ : Quotient δ) = 𝒬q.dom ⟦x⟧ := by
        rw [hdom, 𝒞.comp_iff_dom_eq_ran.mp hxy]
      have hcomp_ext : (canonicalExtension 𝒬q).Comp (φ x) (φ y) :=
        canonicalExtension_comp_iff.mpr h1
      rw [𝒞.comp?_eq_some hxy, Option.map_some,
        (canonicalExtension 𝒬q).comp?_eq_some hcomp_ext]
      refine congrArg some (CanonicalExtension.ext ?_ ?_)
      · change ((canonicalExtension 𝒬q).comp (φ x) (φ y) hcomp_ext).fst = ⟦𝒞.comp x y hxy⟧
        rw [canonicalExtension_comp_fst hcomp_ext]
        have hq : 𝒬q.mul? ⟦y⟧ ⟦x⟧ = some ⟦𝒞.comp x y hxy⟧ :=
          (hmul_eq _ _ _).mpr ⟨y, x, hxy, rfl, rfl, rfl⟩
        exact 𝒬q.mul_eq_of_mul?_eq_some hq _
      · change ((canonicalExtension 𝒬q).comp (φ x) (φ y) hcomp_ext).snd =
          ⟦𝒞.ran (𝒞.comp x y hxy)⟧
        rw [canonicalExtension_comp_snd hcomp_ext, 𝒞.ran_comp_val hxy]
  exact ⟨𝒬q, ⟨rfl, hdom, hcomp_q⟩,
    ⟨eqv, hφ_hom, CategoryTheory.PartialCategory.isHom_equiv_symm eqv hφ_hom⟩⟩

end CanonicalCongruence

/-! ### 5. Functoriality of Canonical Extension `C(ρ)` -/

section CanonicalExtensionMap
variable {Q₁ : Type u} {Q₂ : Type v}
variable {𝒬₁ : Constellation Q₁} {𝒬₂ : Constellation Q₂}

/-- Map $C(\rho) : C(\mathcal{Q}_1) \to C(\mathcal{Q}_2)$ induced by a radiant $\rho$,
sending $(s, e) \mapsto (\rho s, \rho e)$. -/
@[expose] def canonicalExtensionMap {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ)
    (p : CanonicalExtension 𝒬₁) : CanonicalExtension 𝒬₂ where
  fst := ρ p.fst
  snd := ρ p.snd
  snd_mem_projections := by
    change 𝒬₂.dom (ρ p.snd) = ρ p.snd
    rw [← hρ.map_dom p.snd, p.snd_mem_projections]
  comp_fst_snd := hρ.comp_map p.comp_fst_snd

/-- First coordinate of `canonicalExtensionMap hρ p`. -/
@[simp, grind =]
lemma canonicalExtensionMap_fst {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ)
    (p : CanonicalExtension 𝒬₁) :
    (canonicalExtensionMap hρ p).fst = ρ p.fst := rfl

/-- Second coordinate of `canonicalExtensionMap hρ p`. -/
@[simp, grind =]
lemma canonicalExtensionMap_snd {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ)
    (p : CanonicalExtension 𝒬₁) :
    (canonicalExtensionMap hρ p).snd = ρ p.snd := rfl

/-- Gould–Stokes 2017 Proposition 3.3: for every radiant `ρ : 𝒬₁ → 𝒬₂`, `canonicalExtensionMap hρ`
is a partial category homomorphism `C(𝒬₁) → C(𝒬₂)`. -/
theorem canonicalExtensionMap_isHom {ρ : Q₁ → Q₂} (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) :
    (canonicalExtension 𝒬₁).IsHom (canonicalExtension 𝒬₂) (canonicalExtensionMap hρ) := by
  refine ⟨fun p ↦ CanonicalExtension.ext ?_ ?_, fun _ ↦ CanonicalExtension.ext rfl rfl,
    fun p q hpq ↦ ?_⟩
  · exact hρ.map_dom p.fst
  · exact hρ.map_dom p.fst
  · have heq1 : q.snd = 𝒬₁.dom p.fst := canonicalExtension_comp_iff.mp hpq
    have heq2 : (canonicalExtensionMap hρ q).snd = 𝒬₂.dom (canonicalExtensionMap hρ p).fst := by
      simp only [canonicalExtensionMap_snd, canonicalExtensionMap_fst]
      rw [heq1, hρ.map_dom p.fst]
    have hpq2 : (canonicalExtension 𝒬₂).Comp (canonicalExtensionMap hρ p)
        (canonicalExtensionMap hρ q) := canonicalExtension_comp_iff.mpr heq2
    rw [(canonicalExtension 𝒬₁).comp?_eq_some hpq, Option.map_some,
      (canonicalExtension 𝒬₂).comp?_eq_some hpq2]
    refine congrArg some (CanonicalExtension.ext ?_ ?_)
    · have hmul1 : 𝒬₁.Comp q.fst p.fst :=
        (𝒬₁.comp_iff_comp_dom q.fst p.fst).mpr (heq1 ▸ q.comp_fst_snd)
      simp only [canonicalExtension_comp_fst hpq2, canonicalExtensionMap_fst,
        canonicalExtension_comp_fst hpq]
      refine 𝒬₂.mul_eq_of_mul?_eq_some ?_ _
      rw [← (hρ.map_mul hmul1)]
      exact 𝒬₂.mul?_eq_some (hρ.comp_map hmul1)
    · rw [canonicalExtension_comp_snd hpq2, canonicalExtensionMap_snd, canonicalExtensionMap_snd,
        canonicalExtension_comp_snd hpq]

/-- Functorial identity law: `canonicalExtensionMap` sends the identity radiant to `id`. -/
lemma canonicalExtensionMap_id (𝒬 : Constellation Q₁) :
    canonicalExtensionMap (isRadiant_id 𝒬) = id := by
  funext p
  exact CanonicalExtension.ext rfl rfl

/-- Functorial composition law for `canonicalExtensionMap`. -/
lemma canonicalExtensionMap_comp {Q₃ : Type w} {𝒬₃ : Constellation Q₃}
    {ρ : Q₁ → Q₂} {σ : Q₂ → Q₃} (hσ : IsRadiant 𝒬₂ 𝒬₃ σ) (hρ : IsRadiant 𝒬₁ 𝒬₂ ρ) :
    canonicalExtensionMap (hσ.comp hρ) =
      canonicalExtensionMap hσ ∘ canonicalExtensionMap hρ := by
  funext p
  exact CanonicalExtension.ext rfl rfl

end CanonicalExtensionMap

/-! ### 6. `[Nontrivial]` Witnesses -/

section Witnesses

open PaperLib (PartialTransformation)

/-- Non-triviality witness: `CanonicalExtension (partialTransformation Bool)` is nontrivial. -/
theorem canonicalExtension_partialTransformation_bool_nontrivial :
    Nontrivial (CanonicalExtension (partialTransformation Bool)) := by
  let p₀ : CanonicalExtension (partialTransformation Bool) :=
    ⟨0, PartialTransformation.partialId Set.univ,
      by rw [mem_projections_partialTransformation_iff]; exact ⟨Set.univ, rfl⟩,
      by rw [partialTransformation_comp_iff, PartialTransformation.dom_partialId]
         exact Set.subset_univ _⟩
  let p₁ : CanonicalExtension (partialTransformation Bool) :=
    ⟨1, PartialTransformation.partialId Set.univ,
      by rw [mem_projections_partialTransformation_iff]; exact ⟨Set.univ, rfl⟩,
      by rw [partialTransformation_comp_iff, PartialTransformation.dom_partialId]
         exact Set.subset_univ _⟩
  exact ⟨⟨p₀, p₁, fun h ↦ zero_ne_one (congrArg CanonicalExtension.fst h)⟩⟩

/-- Negative witness: two-element constellation on `Bool` (`false · y = some y`, `true · y = none`,
`dom _ = false`) that fails `IsComposable` because `true` composes with no projection. -/
@[expose] def nonComposableBoolConstellation : Constellation Bool where
  mul? a b := if a = false then some b else none
  dom _ := false
  mul?_assoc_left x y z w h := by
    cases x <;> cases y <;> cases z <;> simp_all
  comp_right_of_comp x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all
  dom_isRightIdentity x y hyx := by
    cases x <;> cases y <;> simp_all
  mul?_dom_self x := by
    cases x <;> simp
  dom_unique x e he hxe := by
    rw [isRightIdentity_def] at he
    cases x <;> cases e <;> simp_all

/-- The two-element boolean constellation `nonComposableBoolConstellation` is not composable. -/
theorem nonComposableBoolConstellation_not_isComposable :
    ¬ nonComposableBoolConstellation.IsComposable := by
  intro hcomp
  obtain ⟨e, _, he⟩ := hcomp true
  rw [comp_def] at he
  simp [nonComposableBoolConstellation] at he

end Witnesses

end Semigroup.Constellation
