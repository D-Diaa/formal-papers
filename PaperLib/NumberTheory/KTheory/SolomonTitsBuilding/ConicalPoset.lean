module

public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.NDRPair
public import TauCeti.AlgebraicTopology.Sphere.Zero
public import TauCeti.Topology.WedgeSum

/-!
# Conical Posets, Order-Complex Homotopies, and Poset Cone Subpolyhedra

Following D. Quillen (1973), *Finite generation of the groups K_i of rings of algebraic integers*,
LNM 341, §1 (1.3 and Proposition 1.5), and C. A. Weibel (2013), *The K-Book*, GSM 145, Ch. IV.3,
this module formalizes under standard Lean axioms the general poset-topological contractibility
and subpolyhedron-cone machinery underlying Quillen's study of spherical Tits buildings:

* `ConicalContraction` and `IsConicalPoset`: upper and lower monotone fence contractions on
  arbitrary preordered types, canonical constructors for `OrderTop` and `OrderBot`, duality on
  `Qᵒᵈ`, and transport across `OrderIso`.
* `orderComplexHomeomorphOfOrderIso`, `orderComplexHomotopyOfLe`, and `orderComplexHomotopyOfGe`:
  homeomorphism invariance under order isomorphisms and Quillen's explicit piecewise-linear prism
  homotopy between the weak-topology geometric realizations of comparable monotone maps `f ≤ g`.
* `ConicalContraction.nullhomotopy`, `ConicalContraction.contractibleSpace`, and
  `IsConicalPoset.contractibleSpace`: Quillen's conical contractibility criterion (Proposition 1.5)
  establishing `ContractibleSpace (TauCeti.AbstractSimplicialComplex.orderComplex Q).Realization`.
* `orderSubposetRealizationSet`, `orderSubposetRealizationHomeomorph`,
  `hasHomotopyExtensionProperty_orderSubposetRealizationSet`, `posetConeMap`, and
  `exists_posetConeMap_of_max_support`: cofibrant full-subposet realizations and continuous affine
  cone joins over lower subposets in weak-topology order complexes.
* Discrete antichain order complexes (`orderComplex_eq_bot_of_discrete`,
  `discreteTopology_realization_orderComplex_of_discrete`, `orderComplexHomeomorphSphereZeroWedge`,
  `not_nonempty_conicalContraction_of_discrete`), concrete witnesses on `Bool` and `Fin 2`, and
  the two-point antichain sharpness counterexample `not_nonempty_conicalContraction_discretePair`.
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

open AbstractSimplicialComplex Set Topology
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u v

/-! ### 1. Conical contractions and conical posets -/

/-- A conical contraction on a preordered type `Q`: an apex `apex : Q` and a monotone endomorphism
`hom : Q →o Q` satisfying uniformly `∀ x, x ≤ hom x ∧ apex ≤ hom x` or uniformly
`∀ x, hom x ≤ x ∧ hom x ≤ apex` (`\label{def:stb-conical-poset}`). -/
structure ConicalContraction (Q : Type u) [Preorder Q] where
  /-- Conical apex element `q₀ : Q`. -/
  apex : Q
  /-- Monotone fence endomorphism `f : Q →o Q`. -/
  hom : Q →o Q
  /-- Uniform upper or lower fence comparability with `apex`. -/
  fence : (∀ x : Q, x ≤ hom x ∧ apex ≤ hom x) ∨ (∀ x : Q, hom x ≤ x ∧ hom x ≤ apex)

/-- A preordered type `Q` is a conical poset (Quillen 1973, §1.5) if it admits a
`ConicalContraction` (`\label{def:stb-conical-poset}`). -/
def IsConicalPoset (Q : Type u) [Preorder Q] : Prop :=
  Nonempty (ConicalContraction Q)

theorem isConicalPoset_iff {Q : Type u} [Preorder Q] :
    IsConicalPoset Q ↔
      (∃ (q₀ : Q) (f : Q →o Q), ∀ x : Q, x ≤ f x ∧ q₀ ≤ f x) ∨
        (∃ (q₀ : Q) (f : Q →o Q), ∀ x : Q, f x ≤ x ∧ f x ≤ q₀) := by
  refine ⟨fun ⟨⟨q₀, f, h⟩⟩ ↦ ?_, ?_⟩
  · exact h.elim (fun hu ↦ Or.inl ⟨q₀, f, hu⟩) (fun hl ↦ Or.inr ⟨q₀, f, hl⟩)
  · rintro (⟨q₀, f, h⟩ | ⟨q₀, f, h⟩)
    · exact ⟨⟨q₀, f, Or.inl h⟩⟩
    · exact ⟨⟨q₀, f, Or.inr h⟩⟩

namespace ConicalContraction

/-- Construct an upper conical contraction (`\label{def:stb-conical-poset}`). -/
def ofUpper {Q : Type u} [Preorder Q] (q₀ : Q) (f : Q →o Q)
    (hle : ∀ x : Q, x ≤ f x) (hapex : ∀ x : Q, q₀ ≤ f x) : ConicalContraction Q :=
  ⟨q₀, f, Or.inl fun x ↦ ⟨hle x, hapex x⟩⟩

@[simp]
theorem ofUpper_apex {Q : Type u} [Preorder Q] (q₀ : Q) (f : Q →o Q)
    (hle : ∀ x : Q, x ≤ f x) (hapex : ∀ x : Q, q₀ ≤ f x) :
    (ofUpper q₀ f hle hapex).apex = q₀ :=
  rfl

@[simp]
theorem ofUpper_hom {Q : Type u} [Preorder Q] (q₀ : Q) (f : Q →o Q)
    (hle : ∀ x : Q, x ≤ f x) (hapex : ∀ x : Q, q₀ ≤ f x) :
    (ofUpper q₀ f hle hapex).hom = f :=
  rfl

/-- Construct a lower conical contraction (`\label{def:stb-conical-poset}`). -/
def ofLower {Q : Type u} [Preorder Q] (q₀ : Q) (f : Q →o Q)
    (hle : ∀ x : Q, f x ≤ x) (hapex : ∀ x : Q, f x ≤ q₀) : ConicalContraction Q :=
  ⟨q₀, f, Or.inr fun x ↦ ⟨hle x, hapex x⟩⟩

@[simp]
theorem ofLower_apex {Q : Type u} [Preorder Q] (q₀ : Q) (f : Q →o Q)
    (hle : ∀ x : Q, f x ≤ x) (hapex : ∀ x : Q, f x ≤ q₀) :
    (ofLower q₀ f hle hapex).apex = q₀ :=
  rfl

@[simp]
theorem ofLower_hom {Q : Type u} [Preorder Q] (q₀ : Q) (f : Q →o Q)
    (hle : ∀ x : Q, f x ≤ x) (hapex : ∀ x : Q, f x ≤ q₀) :
    (ofLower q₀ f hle hapex).hom = f :=
  rfl

/-- Canonical upper conical contraction from `OrderTop` (`\label{def:stb-conical-poset}`). -/
def ofOrderTop (Q : Type u) [Preorder Q] [OrderTop Q] : ConicalContraction Q :=
  ofUpper ⊤ (OrderHom.const Q ⊤) (fun _ ↦ le_top) (fun _ ↦ le_rfl)

@[simp]
theorem ofOrderTop_apex (Q : Type u) [Preorder Q] [OrderTop Q] :
    (ofOrderTop Q).apex = ⊤ :=
  rfl

/-- Canonical lower conical contraction from `OrderBot` (`\label{def:stb-conical-poset}`). -/
def ofOrderBot (Q : Type u) [Preorder Q] [OrderBot Q] : ConicalContraction Q :=
  ofLower ⊥ (OrderHom.const Q ⊥) (fun _ ↦ bot_le) (fun _ ↦ le_rfl)

@[simp]
theorem ofOrderBot_apex (Q : Type u) [Preorder Q] [OrderBot Q] :
    (ofOrderBot Q).apex = ⊥ :=
  rfl

/-- Dualizing a conical contraction on `Q` gives one on `Qᵒᵈ` (`\label{def:stb-conical-poset}`). -/
def dual {Q : Type u} [Preorder Q] (c : ConicalContraction Q) : ConicalContraction Qᵒᵈ where
  apex := OrderDual.toDual c.apex
  hom := c.hom.dual
  fence := c.fence.elim
    (fun h ↦ Or.inr fun x ↦ h (OrderDual.ofDual x))
    (fun h ↦ Or.inl fun x ↦ h (OrderDual.ofDual x))

/-- Transport a conical contraction across `e : P ≃o Q` (`\label{def:stb-conical-poset}`). -/
def ofOrderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (c : ConicalContraction P) : ConicalContraction Q where
  apex := e c.apex
  hom := OrderHom.comp ⟨e, e.monotone⟩ (c.hom.comp ⟨e.symm, e.symm.monotone⟩)
  fence := c.fence.elim
    (fun h ↦ Or.inl fun y ↦ ⟨by simpa using e.monotone (h (e.symm y)).1,
      by simpa using e.monotone (h (e.symm y)).2⟩)
    (fun h ↦ Or.inr fun y ↦ ⟨by simpa using e.monotone (h (e.symm y)).1,
      by simpa using e.monotone (h (e.symm y)).2⟩)

end ConicalContraction

theorem isConicalPoset_of_orderTop (Q : Type u) [Preorder Q] [OrderTop Q] :
    IsConicalPoset Q :=
  ⟨ConicalContraction.ofOrderTop Q⟩

theorem isConicalPoset_of_orderBot (Q : Type u) [Preorder Q] [OrderBot Q] :
    IsConicalPoset Q :=
  ⟨ConicalContraction.ofOrderBot Q⟩

theorem isConicalPoset_of_orderIso {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (hP : IsConicalPoset P) : IsConicalPoset Q :=
  let ⟨c⟩ := hP
  ⟨ConicalContraction.ofOrderIso e c⟩

/-! ### 2. Poset inequality homotopies and Quillen's contractibility criterion -/

/-- Every order isomorphism `e : P ≃o Q` induces a canonical homeomorphism of weak-topology order
complex realizations (`\label{thm:stb-order-complex-homotopy}`). -/
noncomputable def orderComplexHomeomorphOfOrderIso {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [DecidableEq P] [DecidableEq Q] (e : P ≃o Q) :
    (orderComplex P).Realization ≃ₜ (orderComplex Q).Realization :=
  let fHom : P →o Q := ⟨e, e.monotone⟩
  let gHom : Q →o P := ⟨e.symm, e.symm.monotone⟩
  PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (orderComplexMap fHom)
    (orderComplexMap gHom)
    (by
      rw [← orderComplexMap_comp]
      have heq : gHom.comp fHom = OrderHom.id := by
        ext x
        exact e.symm_apply_apply x
      rw [heq, orderComplexMap_id])
    (by
      rw [← orderComplexMap_comp]
      have heq : fHom.comp gHom = OrderHom.id := by
        ext y
        exact e.apply_symm_apply y
      rw [heq, orderComplexMap_id])

/-- Strict chain-refining order breaking symmetric ties via `WellOrderingRel`
(`\label{thm:stb-order-complex-homotopy}`). -/
def chainStrictLt {P : Type u} [Preorder P] (a b : P) : Prop :=
  a < b ∨ (a ≤ b ∧ b ≤ a ∧ WellOrderingRel a b)

private theorem chainStrictLt_irrefl {P : Type u} [Preorder P] (a : P) :
    ¬ chainStrictLt a a := by
  rintro (hlt | ⟨_, _, hwo⟩)
  · exact lt_irrefl a hlt
  · exact irrefl a hwo

private theorem chainStrictLt_trans {P : Type u} [Preorder P] {a b c : P}
    (hab : chainStrictLt a b) (hbc : chainStrictLt b c) :
    chainStrictLt a c := by
  have hale : a ≤ b := hab.elim LT.lt.le fun h ↦ h.1
  have hble : b ≤ c := hbc.elim LT.lt.le fun h ↦ h.1
  have hacle : a ≤ c := hale.trans hble
  by_cases hca : c ≤ a
  · rcases hab with hlt | ⟨_, _, hwab⟩
    · exact absurd (hble.trans hca) (not_le_of_gt hlt)
    · rcases hbc with hlt | ⟨_, _, hwbc⟩
      · exact absurd (hca.trans hale) (not_le_of_gt hlt)
      · exact Or.inr ⟨hacle, hca, _root_.trans hwab hwbc⟩
  · exact Or.inl (lt_of_le_not_ge hacle hca)

private theorem le_of_not_chainStrictLt_of_isChain {P : Type u} [Preorder P]
    {S : Finset P} (hS : IsChain (· ≤ ·) (S : Set P)) {a b : P}
    (ha : a ∈ S) (hb : b ∈ S) (hnot : ¬ chainStrictLt b a) :
    a ≤ b := by
  by_cases hab : a = b
  · rw [hab]
  · rcases hS.total ha hb with hle | hba
    · exact hle
    · by_cases hle : a ≤ b
      · exact hle
      · exact absurd (Or.inl (lt_of_le_not_ge hba hle)) hnot

/-- Cumulative lower barycentric weight strictly below `p` along `chainStrictLt`
(`\label{thm:stb-order-complex-homotopy}`). -/
noncomputable def prismLowerMass {P : Type u} [Preorder P] (w : P →₀ ℝ) (p : P) : ℝ :=
  let _ : DecidablePred fun q ↦ chainStrictLt q p := Classical.decPred _
  ∑ q ∈ w.support with chainStrictLt q p, w q

/-- Weight assigned to `f p` at time `t` in Quillen's prism homotopy
(`\label{thm:stb-order-complex-homotopy}`). -/
noncomputable def prismAlpha {P : Type u} [Preorder P] (t : ℝ) (w : P →₀ ℝ) (p : P) : ℝ :=
  min (w p) (max 0 ((1 - t) - prismLowerMass w p))

/-- Weight assigned to `g p` at time `t` in Quillen's prism homotopy
(`\label{thm:stb-order-complex-homotopy}`). -/
noncomputable def prismBeta {P : Type u} [Preorder P] (t : ℝ) (w : P →₀ ℝ) (p : P) : ℝ :=
  w p - prismAlpha t w p

/-- Barycentric coordinate vector in `Q →₀ ℝ` at time `t` for Quillen's poset-inequality homotopy
(`\label{thm:stb-order-complex-homotopy}`). -/
noncomputable def prismCoord {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (f g : P →o Q) (t : ℝ) (w : P →₀ ℝ) : Q →₀ ℝ :=
  ∑ p ∈ w.support,
    (Finsupp.single (f p) (prismAlpha t w p) + Finsupp.single (g p) (prismBeta t w p))

private theorem prismAlpha_nonneg {P : Type u} [Preorder P] (t : ℝ) {w : P →₀ ℝ}
    (hw : ∀ p : P, 0 ≤ w p) (p : P) :
    0 ≤ prismAlpha t w p :=
  le_min (hw p) (le_max_left 0 _)

private theorem prismBeta_nonneg {P : Type u} [Preorder P] (t : ℝ) (w : P →₀ ℝ) (p : P) :
    0 ≤ prismBeta t w p :=
  sub_nonneg.mpr (min_le_left _ _)

private theorem single_nonneg {Q : Type v} {c : ℝ} (hc : 0 ≤ c) (u q : Q) :
    0 ≤ (Finsupp.single u c) q := by
  classical
  by_cases h : u = q
  · subst h
    simpa using hc
  · simp [h]

private theorem prismCoord_nonneg {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (f g : P →o Q) (t : ℝ) {w : P →₀ ℝ} (hw : ∀ p : P, 0 ≤ w p) (q : Q) :
    0 ≤ prismCoord f g t w q := by
  rw [prismCoord, Finset.sum_apply']
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [Finsupp.add_apply]
  exact add_nonneg
    (single_nonneg (prismAlpha_nonneg t hw p) (f p) q)
    (single_nonneg (prismBeta_nonneg t w p) (g p) q)

private theorem prismCoord_sum_eq_one {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (f g : P →o Q) (t : ℝ) {w : P →₀ ℝ} (hsum : w.sum (fun _ r ↦ r) = 1) :
    (prismCoord f g t w).sum (fun _ r ↦ r) = 1 := by
  let sumHom : (Q →₀ ℝ) →+ ℝ := Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℝ
  have hcoe : ∀ u : Q →₀ ℝ, u.sum (fun _ r ↦ r) = sumHom u := fun u ↦
    (Finsupp.liftAddHom_apply (fun _ : Q ↦ AddMonoidHom.id ℝ) u).symm
  have hsingle : ∀ (q : Q) (c : ℝ), sumHom (Finsupp.single q c) = c := by
    intro q c
    rw [← hcoe, Finsupp.sum_single_index rfl]
  rw [hcoe, prismCoord, map_sum]
  have hterm : ∀ p : P,
      sumHom (Finsupp.single (f p) (prismAlpha t w p) +
        Finsupp.single (g p) (prismBeta t w p)) = w p := by
    intro p
    rw [map_add, hsingle, hsingle, prismBeta]
    ring
  simp only [hterm]
  simpa [Finsupp.sum] using hsum

theorem prismCoord_support_subset {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    [DecidableEq Q] (f g : P →o Q) (t : ℝ) (w : P →₀ ℝ) :
    (prismCoord f g t w).support ⊆ w.support.image f ∪ w.support.image g := by
  intro q hq
  rw [Finsupp.mem_support_iff] at hq
  by_contra hnot
  rw [Finset.mem_union, not_or, Finset.mem_image, Finset.mem_image] at hnot
  apply hq
  rw [prismCoord, Finset.sum_apply']
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hfp : f p ≠ q := fun heq ↦ hnot.1 ⟨p, hp, heq⟩
  have hgp : g p ≠ q := fun heq ↦ hnot.2 ⟨p, hp, heq⟩
  simp [hfp, hgp]

private theorem exists_witness_of_mem_prismCoord_support {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] (f g : P →o Q) (t : ℝ) {w : P →₀ ℝ}
    (hw : ∀ p : P, 0 ≤ w p) {q : Q} (hq : q ∈ (prismCoord f g t w).support) :
    ∃ p ∈ w.support,
      (f p = q ∧ 0 < prismAlpha t w p) ∨ (g p = q ∧ 0 < prismBeta t w p) := by
  classical
  have hpos : 0 < prismCoord f g t w q :=
    lt_of_le_of_ne (prismCoord_nonneg f g t hw q) (Finsupp.mem_support_iff.mp hq).symm
  rw [prismCoord, Finset.sum_apply'] at hpos
  by_contra hnone
  have hle0 : ∑ p ∈ w.support,
      (Finsupp.single (f p) (prismAlpha t w p) +
        Finsupp.single (g p) (prismBeta t w p)) q ≤ 0 := by
    refine Finset.sum_nonpos fun p hp ↦ ?_
    rw [Finsupp.add_apply]
    have h1 : (Finsupp.single (f p) (prismAlpha t w p)) q ≤ 0 := by
      by_cases hfp : f p = q
      · have hnp : ¬ 0 < prismAlpha t w p := fun ha ↦ hnone ⟨p, hp, Or.inl ⟨hfp, ha⟩⟩
        subst hfp
        simpa using le_of_not_gt hnp
      · simp [hfp]
    have h2 : (Finsupp.single (g p) (prismBeta t w p)) q ≤ 0 := by
      by_cases hgp : g p = q
      · have hnp : ¬ 0 < prismBeta t w p := fun hb ↦ hnone ⟨p, hp, Or.inr ⟨hgp, hb⟩⟩
        subst hgp
        simpa using le_of_not_gt hnp
      · simp [hgp]
    linarith
  linarith

private theorem le_of_alpha_pos_of_beta_pos {P : Type u} [Preorder P]
    {w : P →₀ ℝ} (hw : ∀ p : P, 0 ≤ w p)
    (hchain : IsChain (· ≤ ·) (w.support : Set P))
    {t : ℝ} {a b : P} (ha : a ∈ w.support) (hb : b ∈ w.support)
    (halpha : 0 < prismAlpha t w a) (hbeta : 0 < prismBeta t w b) :
    a ≤ b := by
  classical
  refine le_of_not_chainStrictLt_of_isChain hchain ha hb fun hba ↦ ?_
  let instDecB : DecidablePred fun q ↦ chainStrictLt q b := Classical.decPred _
  let instDecA : DecidablePred fun q ↦ chainStrictLt q a := Classical.decPred _
  have hbnot : b ∉ Finset.filter (fun q ↦ chainStrictLt q b) w.support := by
    rw [Finset.mem_filter]
    exact fun h ↦ chainStrictLt_irrefl b h.2
  have hmass : prismLowerMass w b + w b ≤ prismLowerMass w a := by
    have h1 : w b + prismLowerMass w b ≤ prismLowerMass w a := by
      change w b + (∑ q ∈ Finset.filter (fun q ↦ chainStrictLt q b) w.support, w q) ≤
        ∑ q ∈ Finset.filter (fun q ↦ chainStrictLt q a) w.support, w q
      rw [← Finset.sum_insert hbnot]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ hw q
      intro q hq
      rw [Finset.mem_insert, Finset.mem_filter] at hq
      rw [Finset.mem_filter]
      exact hq.elim (fun heq ↦ ⟨heq ▸ hb, heq ▸ hba⟩)
        fun h ↦ ⟨h.1, chainStrictLt_trans h.2 hba⟩
    linarith
  have hlt1 : prismLowerMass w a < 1 - t := by
    have hm : 0 < max 0 ((1 - t) - prismLowerMass w a) :=
      lt_of_lt_of_le halpha (min_le_right _ _)
    rcases max_choice 0 ((1 - t) - prismLowerMass w a) with h0 | h0
    · rw [h0] at hm
      exact absurd hm (lt_irrefl 0)
    · rw [h0] at hm
      linarith
  have hlt2 : 1 - t < prismLowerMass w b + w b := by
    rw [prismBeta, sub_pos] at hbeta
    have hmin : max 0 ((1 - t) - prismLowerMass w b) < w b := by
      by_contra hge
      have heq : prismAlpha t w b = w b := min_eq_left (le_of_not_gt hge)
      linarith
    linarith [le_max_right 0 ((1 - t) - prismLowerMass w b)]
  linarith

/-- For `f ≤ g`, `prismCoord f g t x` belongs to `(orderComplex Q).Realization`
(`\label{thm:stb-order-complex-homotopy}`). -/
theorem prismCoord_mem_realization {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] {f g : P →o Q} (hfg : ∀ p : P, f p ≤ g p)
    (t : unitInterval) (x : (orderComplex P).Realization) :
    prismCoord f g (t : ℝ) x.1 ∈ (standardGeometricComplex (orderComplex Q)).space := by
  have hw : ∀ p : P, 0 ≤ x.1 p := Realization.nonneg (orderComplex P) x
  have hsum1 : x.1.sum (fun _ r ↦ r) = 1 := Realization.sum_eq_one (orderComplex P) x
  have hchainP : IsChain (· ≤ ·) (x.1.support : Set P) :=
    (mem_orderComplex_iff.mp (support_mem (orderComplex P) x)).2
  let y := prismCoord f g (t : ℝ) x.1
  have hsumy : y.sum (fun _ r ↦ r) = 1 := prismCoord_sum_eq_one f g (t : ℝ) hsum1
  have hyne : y.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hy0
    rw [hy0] at hsumy
    simp at hsumy
  have hchainQ : IsChain (· ≤ ·) (y.support : Set Q) := by
    intro u hu v hv _
    obtain ⟨a, ha, ha_case⟩ := exists_witness_of_mem_prismCoord_support f g (t : ℝ) hw hu
    obtain ⟨b, hb, hb_case⟩ := exists_witness_of_mem_prismCoord_support f g (t : ℝ) hw hv
    rcases ha_case with ⟨rfl, halpha_a⟩ | ⟨rfl, hbeta_a⟩
    · rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, hbeta_b⟩
      · exact (hchainP.total ha hb).elim (fun h ↦ Or.inl (f.monotone h))
          (fun h ↦ Or.inr (f.monotone h))
      · exact Or.inl ((f.monotone
          (le_of_alpha_pos_of_beta_pos hw hchainP ha hb halpha_a hbeta_b)).trans (hfg b))
    · rcases hb_case with ⟨rfl, halpha_b⟩ | ⟨rfl, _⟩
      · exact Or.inr ((f.monotone
          (le_of_alpha_pos_of_beta_pos hw hchainP hb ha halpha_b hbeta_a)).trans (hfg a))
      · exact (hchainP.total ha hb).elim (fun h ↦ Or.inl (g.monotone h))
          (fun h ↦ Or.inr (g.monotone h))
  refine mem_realization_iff.mpr ⟨y.support, mem_orderComplex_iff.mpr ⟨hyne, hchainQ⟩, ?_⟩
  classical
  simpa only [Finset.coe_image] using
    (mem_standardSimplex_iff (σ := y.support) (x := y)).mpr
      ⟨prismCoord_nonneg f g (t : ℝ) hw, hsumy, Finset.Subset.rfl⟩

private theorem prismCoord_zero {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (f g : P →o Q) (x : (orderComplex P).Realization) :
    prismCoord f g 0 x.1 = Finsupp.mapDomain f x.1 := by
  classical
  have hw : ∀ p : P, 0 ≤ x.1 p := Realization.nonneg (orderComplex P) x
  have hsum1 : x.1.sum (fun _ r ↦ r) = 1 := Realization.sum_eq_one (orderComplex P) x
  have halpha_eq : ∀ p ∈ x.1.support, prismAlpha 0 x.1 p = x.1 p := by
    intro p hp
    let instDec : DecidablePred fun q ↦ chainStrictLt q p := Classical.decPred _
    have hpnot : p ∉ Finset.filter (fun q ↦ chainStrictLt q p) x.1.support := by
      rw [Finset.mem_filter]
      exact fun h ↦ chainStrictLt_irrefl p h.2
    have hsub : insert p (Finset.filter (fun q ↦ chainStrictLt q p) x.1.support) ⊆ x.1.support :=
      Finset.insert_subset hp (Finset.filter_subset _ _)
    have h1 : x.1 p + prismLowerMass x.1 p ≤ ∑ q ∈ x.1.support, x.1 q := by
      change x.1 p + (∑ q ∈ Finset.filter (fun q ↦ chainStrictLt q p) x.1.support, x.1 q) ≤
        ∑ q ∈ x.1.support, x.1 q
      rw [← Finset.sum_insert hpnot]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ hw q
    have h2 : ∑ q ∈ x.1.support, x.1 q = 1 := by simpa [Finsupp.sum] using hsum1
    exact min_eq_left (le_trans (by linarith) (le_max_right 0 _))
  rw [prismCoord]
  have hterm : ∀ p ∈ x.1.support,
      Finsupp.single (f p) (prismAlpha 0 x.1 p) +
        Finsupp.single (g p) (prismBeta 0 x.1 p) =
        Finsupp.single (f p) (x.1 p) := by
    intro p hp
    have ha := halpha_eq p hp
    have hb : prismBeta 0 x.1 p = 0 := by simp [prismBeta, ha]
    rw [ha, hb, Finsupp.single_zero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finsupp.mapDomain, Finsupp.sum]

private theorem prismCoord_one {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (f g : P →o Q) (x : (orderComplex P).Realization) :
    prismCoord f g 1 x.1 = Finsupp.mapDomain g x.1 := by
  have hw : ∀ p : P, 0 ≤ x.1 p := Realization.nonneg (orderComplex P) x
  have halpha_eq : ∀ p : P, prismAlpha 1 x.1 p = 0 := by
    intro p
    have hlm : 0 ≤ prismLowerMass x.1 p := by
      let instDec : DecidablePred fun q ↦ chainStrictLt q p := Classical.decPred _
      exact Finset.sum_nonneg fun q _ ↦ hw q
    rw [prismAlpha, max_eq_left (by linarith)]
    exact min_eq_right (hw p)
  rw [prismCoord]
  have hterm : ∀ p ∈ x.1.support,
      Finsupp.single (f p) (prismAlpha 1 x.1 p) +
        Finsupp.single (g p) (prismBeta 1 x.1 p) =
        Finsupp.single (g p) (x.1 p) := by
    intro p _
    have ha := halpha_eq p
    have hb : prismBeta 1 x.1 p = x.1 p := by simp [prismBeta, ha]
    rw [ha, hb, Finsupp.single_zero, zero_add]
  rw [Finset.sum_congr rfl hterm, Finsupp.mapDomain, Finsupp.sum]

private theorem prismLowerMass_eq_sum_of_support_subset {P : Type u} [Preorder P]
    {σ : Finset P} {w : P →₀ ℝ} (hsupp : w.support ⊆ σ) (p : P) :
    prismLowerMass w p =
      let _ : DecidablePred fun q ↦ chainStrictLt q p := Classical.decPred _
      ∑ q ∈ σ with chainStrictLt q p, w q := by
  let instDec : DecidablePred fun q ↦ chainStrictLt q p := Classical.decPred _
  change ∑ q ∈ Finset.filter (fun q ↦ chainStrictLt q p) w.support, w q =
    ∑ q ∈ Finset.filter (fun q ↦ chainStrictLt q p) σ, w q
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsupp) fun q hqσ hqnot ↦ ?_
  rw [Finset.mem_filter] at hqσ hqnot
  by_contra hne
  exact hqnot ⟨Finsupp.mem_support_iff.mpr hne, hqσ.2⟩

private theorem prismCoord_apply_eq_sum_of_support_subset {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [DecidableEq Q] (f g : P →o Q) (t : ℝ)
    {σ : Finset P} {w : P →₀ ℝ} (hw : ∀ p : P, 0 ≤ w p) (hsupp : w.support ⊆ σ) (q : Q) :
    prismCoord f g t w q =
      ∑ p ∈ σ,
        ((if f p = q then prismAlpha t w p else 0) +
          (if g p = q then prismBeta t w p else 0)) := by
  rw [prismCoord, Finset.sum_apply']
  have hrew : ∀ p : P,
      (Finsupp.single (f p) (prismAlpha t w p) +
        Finsupp.single (g p) (prismBeta t w p)) q =
      (if f p = q then prismAlpha t w p else 0) +
        (if g p = q then prismBeta t w p else 0) :=
    fun p ↦ by simp [Finsupp.single_apply]
  simp only [hrew]
  refine Finset.sum_subset hsupp fun p _ hpnot ↦ ?_
  have hwp : w p = 0 := Finsupp.notMem_support_iff.mp hpnot
  have ha0 : prismAlpha t w p = 0 :=
    le_antisymm (hwp ▸ min_le_left _ _) (prismAlpha_nonneg t hw p)
  have hb0 : prismBeta t w p = 0 := by simp [prismBeta, hwp, ha0]
  simp [ha0, hb0]

/-- **Quillen's Poset Inequality Homotopy** (Quillen 1973, §1.3): if `f, g : P →o Q` satisfy
`∀ p, f p ≤ g p`, then the induced continuous maps on weak-topology order-complex realizations are
homotopic (`\label{thm:stb-order-complex-homotopy}`). -/
noncomputable def orderComplexHomotopyOfLe {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [DecidableEq Q] {f g : P →o Q} (hfg : ∀ p : P, f p ≤ g p) :
    ((orderComplexMap f).realizationMap).Homotopy ((orderComplexMap g).realizationMap) where
  toFun p := ⟨prismCoord f g (p.1 : ℝ) p.2.1, prismCoord_mem_realization hfg p.1 p.2⟩
  continuous_toFun := by
    apply continuous_prod_iff_faceInclusion.mpr
    intro σ
    let τ : Finset Q := σ.1.image f ∪ σ.1.image g
    let Sτ : Set (orderComplex Q).Realization :=
      {y : (orderComplex Q).Realization | (y.1.support : Set Q) ⊆ (τ : Set Q)}
    have hcomp : IsCompact Sτ :=
      (orderComplex Q).isCompact_setOf_support_subset (τ : Set Q) τ.finite_toSet
    have hemb : Topology.IsEmbedding fun y : Sτ ↦ (y.1.1 : Q → ℝ) :=
      ((orderComplex Q).isClosedEmbedding_realization_coe_restrict hcomp).isEmbedding
    let liftMap : unitInterval × StandardSimplex σ.1 → Sτ := fun p ↦
      ⟨⟨prismCoord f g (p.1 : ℝ) (faceInclusion (orderComplex P) σ p.2).1,
        prismCoord_mem_realization hfg p.1 (faceInclusion (orderComplex P) σ p.2)⟩, by
        have hsub1 := prismCoord_support_subset f g (p.1 : ℝ)
          (faceInclusion (orderComplex P) σ p.2).1
        have hsub2 : (faceInclusion (orderComplex P) σ p.2).1.support ⊆ σ.1 := by
          rw [faceInclusion_val]
          exact StandardSimplex.support_subset p.2
        exact Finset.coe_subset.mpr (hsub1.trans
          (Finset.union_subset_union (Finset.image_subset_image hsub2)
            (Finset.image_subset_image hsub2)))⟩
    have hlift_cont : Continuous liftMap := by
      rw [hemb.continuous_iff]
      apply continuous_pi
      intro q
      have hcoord : Continuous fun x : StandardSimplex σ.1 ↦ (x.1 : P → ℝ) :=
        continuous_induced_dom
      have hval : ∀ p : P, Continuous fun z : unitInterval × StandardSimplex σ.1 ↦ z.2.1 p :=
        fun p ↦ ((continuous_apply p).comp hcoord).comp continuous_snd
      have hlm : ∀ p : P, Continuous fun z : unitInterval × StandardSimplex σ.1 ↦
          prismLowerMass z.2.1 p := by
        intro p
        let instDec : DecidablePred fun r ↦ chainStrictLt r p := Classical.decPred _
        refine (continuous_finsetSum (Finset.filter (fun r ↦ chainStrictLt r p) σ.1)
          fun r _ ↦ hval r).congr fun z ↦ ?_
        exact (prismLowerMass_eq_sum_of_support_subset
          (StandardSimplex.support_subset z.2) p).symm
      have halpha : ∀ p : P, Continuous fun z : unitInterval × StandardSimplex σ.1 ↦
          prismAlpha (z.1 : ℝ) z.2.1 p := fun p ↦
        (hval p).min (continuous_const.max
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).sub (hlm p)))
      have hbeta : ∀ p : P, Continuous fun z : unitInterval × StandardSimplex σ.1 ↦
          prismBeta (z.1 : ℝ) z.2.1 p := fun p ↦ (hval p).sub (halpha p)
      have hite_a : ∀ p : P, Continuous fun z : unitInterval × StandardSimplex σ.1 ↦
          if f p = q then prismAlpha (z.1 : ℝ) z.2.1 p else 0 := fun p ↦ by
        by_cases h : f p = q
        · simpa [h] using halpha p
        · simpa [h] using continuous_const
      have hite_b : ∀ p : P, Continuous fun z : unitInterval × StandardSimplex σ.1 ↦
          if g p = q then prismBeta (z.1 : ℝ) z.2.1 p else 0 := fun p ↦ by
        by_cases h : g p = q
        · simpa [h] using hbeta p
        · simpa [h] using continuous_const
      refine (continuous_finsetSum σ.1 fun p _ ↦ (hite_a p).add (hite_b p)).congr fun z ↦ ?_
      change ∑ p ∈ σ.1, _ =
        prismCoord f g (z.1 : ℝ) (faceInclusion (orderComplex P) σ z.2).1 q
      rw [faceInclusion_val]
      exact (prismCoord_apply_eq_sum_of_support_subset f g (z.1 : ℝ)
        (StandardSimplex.nonneg z.2) (StandardSimplex.support_subset z.2) q).symm
    exact continuous_subtype_val.comp hlift_cont
  map_zero_left x := by
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
    exact prismCoord_zero f g x
  map_one_left x := by
    apply Subtype.ext
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
    exact prismCoord_one f g x

/-- Dual poset-inequality homotopy when `∀ p, g p ≤ f p`
(`\label{thm:stb-order-complex-homotopy}`). -/
noncomputable def orderComplexHomotopyOfGe {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [DecidableEq Q] {f g : P →o Q} (hgf : ∀ p : P, g p ≤ f p) :
    ((orderComplexMap f).realizationMap).Homotopy ((orderComplexMap g).realizationMap) :=
  (orderComplexHomotopyOfLe hgf).symm

theorem realizationMap_orderComplex_const {Q : Type u} [Preorder Q] [DecidableEq Q] (q₀ : Q) :
    (orderComplexMap (OrderHom.const Q q₀)).realizationMap =
      ContinuousMap.const (orderComplex Q).Realization (vertex (orderComplex Q) q₀) := by
  ext x : 1
  apply Subtype.ext
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
    ContinuousMap.const_apply, vertex_val, Finsupp.mapDomain, Finsupp.sum]
  have hconst : ∀ a : Q, Finsupp.single (OrderHom.const Q q₀ a) (x.1 a) =
      x.1 a • Finsupp.single q₀ (1 : ℝ) := fun a ↦ (Finsupp.smul_single_one q₀ (x.1 a)).symm
  simp only [hconst, ← Finset.sum_smul]
  have hsum1 : ∑ a ∈ x.1.support, x.1 a = 1 := by
    simpa [Finsupp.sum] using Realization.sum_eq_one (orderComplex Q) x
  rw [hsum1, one_smul]

/-- Explicit two-step nullhomotopy `id ↝ |hom| ↝ vertex apex` on `(orderComplex Q).Realization`
induced by a `ConicalContraction Q` (`\label{thm:stb-quillen-conical-contractible}`). -/
noncomputable def ConicalContraction.nullhomotopy {Q : Type u} [Preorder Q]
    (c : ConicalContraction Q) :
    (ContinuousMap.id (orderComplex Q).Realization).Homotopy
      (ContinuousMap.const (orderComplex Q).Realization (vertex (orderComplex Q) c.apex)) := by
  classical
  have hid : ContinuousMap.id (orderComplex Q).Realization =
      (orderComplexMap OrderHom.id).realizationMap := by
    rw [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  rw [hid, ← realizationMap_orderComplex_const c.apex]
  by_cases hup : ∀ x : Q, x ≤ c.hom x ∧ c.apex ≤ c.hom x
  · exact (orderComplexHomotopyOfLe fun x ↦ (hup x).1).trans
      (orderComplexHomotopyOfGe fun x ↦ (hup x).2)
  · have hlow : ∀ x : Q, c.hom x ≤ x ∧ c.hom x ≤ c.apex := c.fence.resolve_left hup
    exact (orderComplexHomotopyOfGe fun x ↦ (hlow x).1).trans
      (orderComplexHomotopyOfLe fun x ↦ (hlow x).2)

/-- **Quillen's Conical Contractibility Criterion** (Quillen 1973, Proposition 1.5): every
`ConicalContraction Q` makes `(orderComplex Q).Realization` contractible
(`\label{thm:stb-quillen-conical-contractible}`). -/
theorem ConicalContraction.contractibleSpace {Q : Type u} [Preorder Q]
    (c : ConicalContraction Q) :
    ContractibleSpace (orderComplex Q).Realization :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨vertex (orderComplex Q) c.apex, ⟨c.nullhomotopy⟩⟩

/-- Every conical poset has a contractible order-complex geometric realization
(`\label{thm:stb-quillen-conical-contractible}`). -/
theorem IsConicalPoset.contractibleSpace {Q : Type u} [Preorder Q] (hQ : IsConicalPoset Q) :
    ContractibleSpace (orderComplex Q).Realization :=
  let ⟨c⟩ := hQ
  c.contractibleSpace

theorem contractibleSpace_orderComplex_of_orderTop (Q : Type u) [Preorder Q] [OrderTop Q] :
    ContractibleSpace (orderComplex Q).Realization :=
  (ConicalContraction.ofOrderTop Q).contractibleSpace

theorem contractibleSpace_orderComplex_of_orderBot (Q : Type u) [Preorder Q] [OrderBot Q] :
    ContractibleSpace (orderComplex Q).Realization :=
  (ConicalContraction.ofOrderBot Q).contractibleSpace

/-! ### 3. Cofibrant full-subposet realizations and affine poset cone joins -/

/-- Full subpolyhedron of `(orderComplex P).Realization` supported on `S : Set P`
(`\label{thm:stb-poset-subpolyhedron-cone}`). -/
def orderSubposetRealizationSet (P : Type u) [Preorder P] (S : Set P) :
    Set (orderComplex P).Realization :=
  {x : (orderComplex P).Realization | (x.1.support : Set P) ⊆ S}

/-- Restricting `orderComplex P` to `S : Set P` equals `orderComplex S`
(`\label{thm:stb-poset-subpolyhedron-cone}`). -/
theorem restrict_orderComplex_eq (P : Type u) [Preorder P] (S : Set P) :
    (orderComplex P).restrict S = orderComplex S := by
  classical
  apply SetLike.ext
  intro σ
  rw [mem_restrict_iff, mem_orderComplex_iff, mem_orderComplex_iff]
  refine ⟨fun ⟨hne, hch⟩ ↦ ⟨Finset.image_nonempty.mp hne, fun a ha b hb _ ↦
      hch.total (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))⟩,
    fun ⟨hne, hch⟩ ↦ ⟨hne.image _, ?_⟩⟩
  simpa only [Finset.coe_image] using
    (Monotone.isChain_image (f := (Subtype.val : S → P)) (fun _ _ h ↦ h) hch)

/-- Canonical homeomorphism `orderSubposetRealizationSet P S ≃ₜ (orderComplex S).Realization`
(`\label{thm:stb-poset-subpolyhedron-cone}`). -/
noncomputable def orderSubposetRealizationHomeomorph (P : Type u) [Preorder P] (S : Set P) :
    orderSubposetRealizationSet P S ≃ₜ (orderComplex S).Realization := by
  classical
  have hreq := restrict_orderComplex_eq P S
  let f : PreAbstractSimplicialComplex.SimplicialMap
      ((orderComplex P).restrict S).toPreAbstractSimplicialComplex
      (orderComplex S).toPreAbstractSimplicialComplex :=
    ⟨_root_.id, fun σ hσ ↦ by
      rw [Finset.image_id]
      exact hreq ▸ hσ⟩
  let g : PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex S).toPreAbstractSimplicialComplex
      ((orderComplex P).restrict S).toPreAbstractSimplicialComplex :=
    ⟨_root_.id, fun σ hσ ↦ by
      rw [Finset.image_id]
      exact hreq.symm ▸ hσ⟩
  exact ((orderComplex P).restrictRealizationHomeomorph S).symm.trans
    (PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph f g
      (DFunLike.ext _ _ fun _ ↦ by simp [f, g])
      (DFunLike.ext _ _ fun _ ↦ by simp [f, g]))

/-- Every full-subposet realization `orderSubposetRealizationSet P S` satisfies the homotopy
extension property inside `(orderComplex P).Realization`
(`\label{thm:stb-poset-subpolyhedron-cone}`). -/
theorem hasHomotopyExtensionProperty_orderSubposetRealizationSet (P : Type u) [Preorder P]
    (S : Set P) :
    TauCeti.HasHomotopyExtensionProperty (orderSubposetRealizationSet P S) :=
  (orderComplex P).hasHomotopyExtensionProperty_setOf_support_subset S

/-- Continuous affine cone-join map `I × |Δ(Q)| → |Δ(P)|` sending `(t, y)` to
`(1 - t) |ι|(y) + t e_h` whenever `∀ q : Q, ι q ≤ h`
(`\label{thm:stb-poset-subpolyhedron-cone}`). -/
noncomputable def posetConeMap {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (ι : Q →o P) (h : P) (hbelow : ∀ q : Q, ι q ≤ h) :
    C(unitInterval × (orderComplex Q).Realization, (orderComplex P).Realization) where
  toFun p :=
    ⟨(1 - (p.1 : ℝ)) • Finsupp.mapDomain ι p.2.1 + (p.1 : ℝ) • Finsupp.single h (1 : ℝ), by
      classical
      let τ := (carrier (orderComplex Q) p.2).1
      have hσface : insert h (τ.image ι) ∈ orderComplex P := by
        obtain ⟨_, hchain⟩ := mem_orderComplex_iff.mp (carrier (orderComplex Q) p.2).2
        refine mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, fun w₁ hw₁ w₂ hw₂ _ ↦ ?_⟩
        rw [Finset.mem_coe, Finset.mem_insert] at hw₁ hw₂
        rcases hw₁ with rfl | hw₁
        · rcases hw₂ with rfl | hw₂
          · exact Or.inl le_rfl
          · rcases Finset.mem_image.mp hw₂ with ⟨q₂, _, rfl⟩
            exact Or.inr (hbelow q₂)
        · rcases Finset.mem_image.mp hw₁ with ⟨q₁, hq₁, rfl⟩
          rcases hw₂ with rfl | hw₂
          · exact Or.inl (hbelow q₁)
          · rcases Finset.mem_image.mp hw₂ with ⟨q₂, hq₂, rfl⟩
            exact (hchain.total hq₁ hq₂).elim
              (fun hle ↦ Or.inl (ι.monotone hle))
              (fun hge ↦ Or.inr (ι.monotone hge))
      refine mem_realization_iff.mpr ⟨insert h (τ.image ι), hσface, ?_⟩
      simpa only [Finset.coe_image, StandardSimplex.map_val] using
        (StandardSimplex.map ⟨p.2.1, mem_convexHull_carrier (orderComplex Q) p.2⟩ ι
          ).smul_add_single_mem h p.1⟩
  continuous_toFun := by
    classical
    apply continuous_prod_iff_faceInclusion.mpr
    intro τ
    have hσface : insert h (τ.1.image ι) ∈ orderComplex P := by
      obtain ⟨_, hchain⟩ := mem_orderComplex_iff.mp τ.2
      refine mem_orderComplex_iff.mpr ⟨Finset.insert_nonempty _ _, fun w₁ hw₁ w₂ hw₂ _ ↦ ?_⟩
      rw [Finset.mem_coe, Finset.mem_insert] at hw₁ hw₂
      rcases hw₁ with rfl | hw₁
      · rcases hw₂ with rfl | hw₂
        · exact Or.inl le_rfl
        · rcases Finset.mem_image.mp hw₂ with ⟨q₂, _, rfl⟩
          exact Or.inr (hbelow q₂)
      · rcases Finset.mem_image.mp hw₁ with ⟨q₁, hq₁, rfl⟩
        rcases hw₂ with rfl | hw₂
        · exact Or.inl (hbelow q₁)
        · rcases Finset.mem_image.mp hw₂ with ⟨q₂, hq₂, rfl⟩
          exact (hchain.total hq₁ hq₂).elim
            (fun hle ↦ Or.inl (ι.monotone hle))
            (fun hge ↦ Or.inr (ι.monotone hge))
    let g : unitInterval × StandardSimplex τ.1 → StandardSimplex (insert h (τ.1.image ι)) :=
      fun p ↦ ⟨(1 - (p.1 : ℝ)) • (StandardSimplex.map p.2 ι).1 +
          (p.1 : ℝ) • Finsupp.single h (1 : ℝ),
        by simpa only [Finset.coe_image] using
          (StandardSimplex.map p.2 ι).smul_add_single_mem h p.1⟩
    have hg : Continuous g := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro w
      have hdom : Continuous fun z : StandardSimplex (τ.1.image ι) ↦ (z.1 : P → ℝ) :=
        continuous_induced_dom
      have hmap_cont : Continuous fun y : StandardSimplex τ.1 ↦ (StandardSimplex.map y ι).1 w :=
        (continuous_apply w).comp (hdom.comp (StandardSimplex.continuous_map ι))
      have ht_cont : Continuous fun p : unitInterval × StandardSimplex τ.1 ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have h1 : Continuous fun p : unitInterval × StandardSimplex τ.1 ↦
          (1 - (p.1 : ℝ)) * (StandardSimplex.map p.2 ι).1 w :=
        (continuous_const.sub ht_cont).mul (hmap_cont.comp continuous_snd)
      have h2 : Continuous fun p : unitInterval × StandardSimplex τ.1 ↦
          (p.1 : ℝ) * (Finsupp.single h (1 : ℝ)) w :=
        ht_cont.mul continuous_const
      exact (h1.add h2).congr fun p ↦ by
        simp only [g, Pi.add_apply, Function.comp_apply, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul]
    refine ((continuous_faceInclusion (orderComplex P)
      ⟨insert h (τ.1.image ι), hσface⟩).comp hg).congr fun p ↦ Subtype.ext ?_
    simp only [Function.comp_apply, faceInclusion_val, g, StandardSimplex.map_val]

@[simp]
theorem posetConeMap_val {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (ι : Q →o P) (h : P) (hbelow : ∀ q : Q, ι q ≤ h)
    (t : unitInterval) (y : (orderComplex Q).Realization) :
    (posetConeMap ι h hbelow (t, y)).1 =
      (1 - (t : ℝ)) • Finsupp.mapDomain ι y.1 + (t : ℝ) • Finsupp.single h (1 : ℝ) :=
  rfl

theorem posetConeMap_zero_mem_orderSubposet {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (ι : Q →o P) (h : P) (hbelow : ∀ q : Q, ι q ≤ h) {S : Set P} (hS : ∀ q : Q, ι q ∈ S)
    (y : (orderComplex Q).Realization) :
    posetConeMap ι h hbelow (0, y) ∈ orderSubposetRealizationSet P S := by
  classical
  intro w hw
  rw [posetConeMap_val] at hw
  simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero] at hw
  have hsup : (Finsupp.mapDomain ι y.1).support = y.1.support.image ι :=
    Finsupp.support_mapDomain_of_nonneg (fun q ↦ Realization.nonneg (orderComplex Q) y q) ι
  rw [Finset.mem_coe, hsup, Finset.mem_image] at hw
  rcases hw with ⟨q, _, rfl⟩
  exact hS q

@[simp]
theorem posetConeMap_one_eq_vertex {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (ι : Q →o P) (h : P) (hbelow : ∀ q : Q, ι q ≤ h)
    (y : (orderComplex Q).Realization) :
    posetConeMap ι h hbelow (1, y) = vertex (orderComplex P) h := by
  apply Subtype.ext
  rw [posetConeMap_val, vertex_val]
  simp

/-- Every point `x ∈ |Δ(P)|` whose support contains `h` as a strict maximum and satisfies
`x(h) ≠ 1` lies in the open cone `posetConeMap ... ((0, 1) × |Δ(Q)|)` for `e : {w // w < h} ≃o Q`
(`\label{thm:stb-poset-subpolyhedron-cone}`). -/
theorem exists_posetConeMap_of_max_support {P : Type u} {Q : Type v}
    [PartialOrder P] [Preorder Q] {h : P} (e : {w : P // w < h} ≃o Q)
    {x : (orderComplex P).Realization} (hh : h ∈ x.1.support) (ht1 : x.1 h ≠ 1)
    (hmax : ∀ w ∈ x.1.support, w ≠ h → w < h) :
    ∃ (t : unitInterval) (y : (orderComplex Q).Realization),
      0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧
        posetConeMap ⟨fun q ↦ (e.symm q).1, fun _ _ hle ↦ e.symm.monotone hle⟩ h
          (fun q ↦ (e.symm q).2.le) (t, y) = x := by
  classical
  let ι : Q →o P := ⟨fun q ↦ (e.symm q).1, fun _ _ hle ↦ e.symm.monotone hle⟩
  have ht0 : 0 < x.1 h := Realization.pos_of_mem_support (orderComplex P) x hh
  have ht_lt1 : x.1 h < 1 := lt_of_le_of_ne (Realization.le_one (orderComplex P) x h) ht1
  have h1t_pos : 0 < 1 - x.1 h := sub_pos.mpr ht_lt1
  let qOf : ∀ u : {w : P // w ∈ x.1.support.erase h}, Q := fun u ↦
    e ⟨u.1, hmax u.1 (Finset.mem_of_mem_erase u.2) (Finset.ne_of_mem_erase u.2)⟩
  let yCoord : Q →₀ ℝ :=
    ∑ u ∈ (x.1.support.erase h).attach,
      Finsupp.single (qOf u) ((1 - x.1 h)⁻¹ * x.1 u.1)
  have hy_nn : ∀ q : Q, 0 ≤ yCoord q := by
    intro q
    rw [Finset.sum_apply']
    exact Finset.sum_nonneg fun u _ ↦
      single_nonneg (mul_nonneg (inv_nonneg.mpr h1t_pos.le)
        (Realization.nonneg (orderComplex P) x u.1)) (qOf u) q
  have hsum_y : yCoord.sum (fun _ r ↦ r) = 1 := by
    let sumHom : (Q →₀ ℝ) →+ ℝ := Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℝ
    have hcoe : ∀ z : Q →₀ ℝ, z.sum (fun _ r ↦ r) = sumHom z := fun z ↦
      (Finsupp.liftAddHom_apply (fun _ : Q ↦ AddMonoidHom.id ℝ) z).symm
    have hsingle : ∀ (q : Q) (c : ℝ), sumHom (Finsupp.single q c) = c := by
      intro q c
      rw [← hcoe, Finsupp.sum_single_index rfl]
    rw [hcoe, map_sum]
    simp only [hsingle, ← Finset.mul_sum]
    have hattach : ∑ u ∈ (x.1.support.erase h).attach, x.1 u.1 =
        ∑ w ∈ x.1.support.erase h, x.1 w :=
      Finset.sum_attach (x.1.support.erase h) fun w ↦ x.1 w
    have htot : x.1 h + ∑ w ∈ x.1.support.erase h, x.1 w = 1 := by
      rw [Finset.add_sum_erase x.1.support (fun w ↦ x.1 w) hh]
      simpa [Finsupp.sum] using Realization.sum_eq_one (orderComplex P) x
    have her : ∑ w ∈ x.1.support.erase h, x.1 w = 1 - x.1 h := by linarith
    rw [hattach, her, inv_mul_cancel₀ h1t_pos.ne']
  have hy_ne : yCoord.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro hy0
    rw [hy0] at hsum_y
    simp at hsum_y
  have hy_ch : IsChain (· ≤ ·) (yCoord.support : Set Q) := by
    have hmem : ∀ {q : Q}, q ∈ yCoord.support → ι q ∈ x.1.support := by
      intro q hq
      rw [Finsupp.mem_support_iff, Finset.sum_apply'] at hq
      by_contra hnot
      apply hq
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne_q : qOf u ≠ q := by
        intro heq
        apply hnot
        have hι : ι (qOf u) = u.1 := congrArg Subtype.val (e.symm_apply_apply _)
        rw [← heq, hι]
        exact Finset.mem_of_mem_erase u.2
      simp [hne_q]
    intro q₁ hq₁ q₂ hq₂ _
    exact ((mem_orderComplex_iff.mp (support_mem (orderComplex P) x)).2.total
      (hmem hq₁) (hmem hq₂)).elim
      (fun hle ↦ Or.inl (e.symm.le_iff_le.mp hle))
      (fun hge ↦ Or.inr (e.symm.le_iff_le.mp hge))
  let y : (orderComplex Q).Realization :=
    ⟨yCoord, mem_realization_iff.mpr ⟨yCoord.support, mem_orderComplex_iff.mpr ⟨hy_ne, hy_ch⟩, by
      simpa only [Finset.coe_image] using
        (mem_standardSimplex_iff (σ := yCoord.support) (x := yCoord)).mpr
          ⟨hy_nn, hsum_y, Finset.Subset.rfl⟩⟩⟩
  let tI : unitInterval := ⟨x.1 h, ht0.le, ht_lt1.le⟩
  refine ⟨tI, y, ht0, ht_lt1, Subtype.ext ?_⟩
  rw [posetConeMap_val]
  have hmap : Finsupp.mapDomain ι yCoord =
      ∑ w ∈ x.1.support.erase h, Finsupp.single w ((1 - x.1 h)⁻¹ * x.1 w) := by
    change (Finsupp.lmapDomain ℝ ℝ ι) yCoord = _
    rw [map_sum]
    have hstep : ∀ u ∈ (x.1.support.erase h).attach,
        (Finsupp.lmapDomain ℝ ℝ ι) (Finsupp.single (qOf u) ((1 - x.1 h)⁻¹ * x.1 u.1)) =
          Finsupp.single u.1 ((1 - x.1 h)⁻¹ * x.1 u.1) := by
      intro u _
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hι : ι (qOf u) = u.1 := congrArg Subtype.val (e.symm_apply_apply _)
      rw [hι]
    rw [Finset.sum_congr rfl hstep]
    exact Finset.sum_attach (x.1.support.erase h)
      fun w ↦ Finsupp.single w ((1 - x.1 h)⁻¹ * x.1 w)
  change (1 - x.1 h) • Finsupp.mapDomain ι yCoord + x.1 h • Finsupp.single h (1 : ℝ) = x.1
  rw [hmap]
  ext w
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finset.sum_apply']
  simp only [smul_eq_mul, Finsupp.single_apply]
  by_cases hwh : w = h
  · subst hwh
    have hsum0 : ∑ a ∈ x.1.support.erase w,
        (if a = w then (1 - x.1 w)⁻¹ * x.1 a else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [Finset.ne_of_mem_erase ha]
    simp [hsum0]
  · have hhw : h ≠ w := Ne.symm hwh
    by_cases hw_mem : w ∈ x.1.support
    · have hmem_er : w ∈ x.1.support.erase h := Finset.mem_erase.mpr ⟨hwh, hw_mem⟩
      rw [Finset.sum_ite_eq' (x.1.support.erase h) w (fun a ↦ (1 - x.1 h)⁻¹ * x.1 a)]
      simp [hhw, hmem_er, ← mul_assoc, mul_inv_cancel₀ h1t_pos.ne']
    · have hnot_er : w ∉ x.1.support.erase h := fun hm ↦ hw_mem (Finset.mem_of_mem_erase hm)
      rw [Finset.sum_ite_eq' (x.1.support.erase h) w (fun a ↦ (1 - x.1 h)⁻¹ * x.1 a)]
      simp [hhw, hnot_er, Finsupp.notMem_support_iff.mp hw_mem]

/-- Any point equal to `vertex h` or to `posetConeMap ι h hbelow (t, y)` with `0 < t` contains `h`
in its support (`\label{thm:stb-poset-subpolyhedron-cone}`). -/
theorem mem_support_of_posetConeMap {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (ι : Q →o P) (h : P) (hbelow : ∀ q : Q, ι q ≤ h) {x : (orderComplex P).Realization}
    (hx : x = vertex (orderComplex P) h ∨
      ∃ (t : unitInterval) (y : (orderComplex Q).Realization),
        0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ posetConeMap ι h hbelow (t, y) = x) :
    h ∈ x.1.support := by
  rcases hx with rfl | ⟨t, y, ht0, _, rfl⟩
  · simp [support_vertex]
  · rw [Finsupp.mem_support_iff, posetConeMap_val, Finsupp.add_apply]
    have hnn : 0 ≤ ((1 - (t : ℝ)) • Finsupp.mapDomain ι y.1) h := by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (sub_nonneg.mpr t.2.2) (by
        rw [Finsupp.mapDomain, Finsupp.sum, Finset.sum_apply']
        exact Finset.sum_nonneg fun q _ ↦
          single_nonneg (Realization.nonneg (orderComplex Q) y q) (ι q) h)
    have hpos : 0 < ((t : ℝ) • Finsupp.single h (1 : ℝ)) h := by simpa using ht0
    linarith

/-! ### 4. Discrete antichain posets, `0`-sphere wedges, and concrete witnesses -/

/-- Every discrete preordered set (`∀ a b, a ≤ b → a = b`) has `0`-dimensional order complex `⊥`
(`\label{prop:stb-conical-poset-witnesses}`). -/
theorem orderComplex_eq_bot_of_discrete {Q : Type u} [Preorder Q]
    (hdisc : ∀ a b : Q, a ≤ b → a = b) :
    orderComplex Q = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  obtain ⟨⟨q₀, hq₀⟩, hchain⟩ := mem_orderComplex_iff.mp hσ
  have heq : σ = {q₀} := by
    ext q
    rw [Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, fun h ↦ h ▸ hq₀⟩
    exact (hchain.total hq hq₀).elim (hdisc q q₀) fun h ↦ (hdisc q₀ q h).symm
  rw [heq]
  exact (⊥ : AbstractSimplicialComplex Q).singleton_mem q₀

/-- Every discrete preordered set has discrete weak-topology order-complex realization
(`\label{prop:stb-conical-poset-witnesses}`). -/
theorem discreteTopology_realization_orderComplex_of_discrete {Q : Type u} [Preorder Q]
    (hdisc : ∀ a b : Q, a ≤ b → a = b) :
    DiscreteTopology (orderComplex Q).Realization := by
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  rw [isOpen_iSup_iff]
  intro σ
  rw [isOpen_coinduced]
  have hbot : σ.1 ∈ (⊥ : AbstractSimplicialComplex Q) := by
    rw [← orderComplex_eq_bot_of_discrete hdisc]
    exact σ.2
  obtain ⟨q₀, hq₀⟩ := hbot
  have _ : Subsingleton (StandardSimplex σ.1) := ⟨fun x y ↦ Subtype.ext (by
    have hx : x.1 = Finsupp.single q₀ 1 := by
      simpa only [hq₀, Finset.image_singleton, Finset.coe_singleton, convexHull_singleton,
        mem_singleton_iff] using x.2
    have hy : y.1 = Finsupp.single q₀ 1 := by
      simpa only [hq₀, Finset.image_singleton, Finset.coe_singleton, convexHull_singleton,
        mem_singleton_iff] using y.2
    exact hx.trans hy.symm)⟩
  exact isOpen_discrete _

/-- Canonical north-pole basepoint `(1, 0, …, 0)` on `TopCat.sphere.{u} d`
(`\label{prop:stb-conical-poset-witnesses}`). -/
noncomputable def quillenSphereBasepoint (d : ℕ) : TopCat.sphere.{u} d :=
  ULift.up ⟨EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ), by simp⟩

/-- Antipodal point `(-1)` on `TopCat.sphere.{u} 0` (`\label{prop:stb-conical-poset-witnesses}`). -/
noncomputable def quillenSphereZeroAntipode : TopCat.sphere.{u} 0 :=
  ULift.up (-(quillenSphereBasepoint.{u} 0).down)

theorem quillenSphereZeroAntipode_ne_basepoint :
    quillenSphereZeroAntipode.{u} ≠ quillenSphereBasepoint.{u} 0 := by
  intro h
  exact ne_neg_of_mem_unit_sphere ℝ (quillenSphereBasepoint.{u} 0).down
    (congrArg ULift.down h).symm

theorem eq_basepoint_or_antipode_sphereZero (x : TopCat.sphere.{u} 0) :
    x = quillenSphereBasepoint.{u} 0 ∨ x = quillenSphereZeroAntipode.{u} := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have hpair := TauCeti.sphere_eq_pair_of_finrank_eq_one hfin (quillenSphereBasepoint.{u} 0).down.2
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ULift.down x
  let v : EuclideanSpace ℝ (Fin 1) := u.1
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := u.2
  rw [hpair] at hv
  exact hv.elim (fun h ↦ Or.inl (ULift.ext (Subtype.ext h)))
    fun h ↦ Or.inr (ULift.ext (Subtype.ext h))

/-- Every wedge of `0`-spheres carries the discrete topology
(`\label{prop:stb-conical-poset-witnesses}`). -/
theorem discreteTopology_sphereZeroWedge (J : Type u) :
    DiscreteTopology (TauCeti.WedgeSum fun _ : J ↦ quillenSphereBasepoint.{u} 0) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  have _ : DiscreteTopology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    TauCeti.discreteTopology_sphere_of_finrank_eq_one hfin 0 1
  have _ : DiscreteTopology (TopCat.sphere.{u} 0) :=
    Homeomorph.ulift.symm.discreteTopology
  exact discreteTopology_iff_forall_isOpen.mpr fun _ ↦
    TauCeti.WedgeSum.isOpen_iff.mpr fun _ ↦ isOpen_discrete _

/-- Explicit bijection `Option J ≃ ⋁_{j : J} S^0` (`\label{prop:stb-conical-poset-witnesses}`). -/
noncomputable def optionEquivSphereZeroWedge (J : Type u) :
    Option J ≃ TauCeti.WedgeSum (fun _ : J ↦ quillenSphereBasepoint.{u} 0) :=
  Equiv.ofBijective
    (fun o ↦ match o with
      | none => TauCeti.WedgeSum.base (fun _ : J ↦ quillenSphereBasepoint.{u} 0)
      | some j => TauCeti.WedgeSum.incl (fun _ : J ↦ quillenSphereBasepoint.{u} 0) j
          quillenSphereZeroAntipode.{u})
    ⟨by
      rintro (_ | i) (_ | j) h
      · rfl
      · exact absurd (TauCeti.WedgeSum.incl_eq_base_iff.mp h.symm)
          quillenSphereZeroAntipode_ne_basepoint.{u}
      · exact absurd (TauCeti.WedgeSum.incl_eq_base_iff.mp h)
          quillenSphereZeroAntipode_ne_basepoint.{u}
      · rcases TauCeti.WedgeSum.incl_eq_incl_iff.mp h with ⟨ha, _⟩ | hsig
        · exact absurd ha quillenSphereZeroAntipode_ne_basepoint.{u}
        · exact congrArg some (Sigma.mk.inj hsig).1,
     fun w ↦ by
      induction w using TauCeti.WedgeSum.ind with
      | base => exact ⟨none, rfl⟩
      | incl j y =>
        rcases eq_basepoint_or_antipode_sphereZero.{u} y with rfl | rfl
        · exact ⟨none, (TauCeti.WedgeSum.incl_apply_self j).symm⟩
        · exact ⟨some j, rfl⟩⟩

/-- Canonical homeomorphism `|Δ(Q)| ≃ₜ ⋁_{j : J} S^0` for any discrete preordered set `Q` equipped
with a bijection `Q ≃ Option J` (`\label{prop:stb-conical-poset-witnesses}`). -/
noncomputable def orderComplexHomeomorphSphereZeroWedge {Q : Type u} {J : Type u} [Preorder Q]
    (hdisc : ∀ a b : Q, a ≤ b → a = b) (e : Q ≃ Option J) :
    (orderComplex Q).Realization ≃ₜ
      TauCeti.WedgeSum (fun _ : J ↦ quillenSphereBasepoint.{u} 0) :=
  let _ : DiscreteTopology (orderComplex Q).Realization :=
    discreteTopology_realization_orderComplex_of_discrete hdisc
  let _ : DiscreteTopology (TauCeti.WedgeSum fun _ : J ↦ quillenSphereBasepoint.{u} 0) :=
    discreteTopology_sphereZeroWedge J
  have hbij : Function.Bijective (vertex (orderComplex Q)) :=
    ⟨vertex_injective _, fun x ↦ by
      have hbot : (carrier (orderComplex Q) x).1 ∈ (⊥ : AbstractSimplicialComplex Q) :=
        orderComplex_eq_bot_of_discrete hdisc ▸ (carrier (orderComplex Q) x).2
      obtain ⟨q, hq⟩ := hbot
      have hq' : x.1.support = {q} := by simpa only [carrier_val] using hq
      exact ⟨q, (Realization.eq_vertex_of_support_eq (orderComplex Q) x hq').symm⟩⟩
  { toEquiv := (Equiv.ofBijective _ hbij).symm.trans (e.trans (optionEquivSphereZeroWedge J))
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- No discrete preordered set with two distinct elements admits a `ConicalContraction`
(`\label{prop:stb-conical-poset-witnesses}`). -/
theorem not_nonempty_conicalContraction_of_discrete {Q : Type u} [Preorder Q]
    (hdisc : ∀ a b : Q, a ≤ b → a = b) {x₁ x₂ : Q} (hne : x₁ ≠ x₂) :
    ¬ Nonempty (ConicalContraction Q) := by
  rintro ⟨c⟩
  have heq : ∀ x : Q, x = c.apex := by
    rcases c.fence with hup | hlow
    · exact fun x ↦ (hdisc _ _ (hup x).1).trans (hdisc _ _ (hup x).2).symm
    · exact fun x ↦ (hdisc _ _ (hlow x).1).symm.trans (hdisc _ _ (hlow x).2)
  exact hne ((heq x₁).trans (heq x₂).symm)

/-- First concrete conical contraction witness: upper contraction on `Bool` with apex `true`
(`\label{prop:stb-conical-poset-witnesses}`). -/
noncomputable def boolUpperConicalContraction : ConicalContraction Bool :=
  ConicalContraction.ofOrderTop Bool

/-- Second concrete conical contraction witness: lower contraction on `Fin 2` with apex `0`
(`\label{prop:stb-conical-poset-witnesses}`). -/
def finTwoLowerConicalContraction : ConicalContraction (Fin 2) :=
  ConicalContraction.ofOrderBot (Fin 2)

theorem boolIsConicalPoset : IsConicalPoset Bool :=
  ⟨boolUpperConicalContraction⟩

theorem finTwoIsConicalPoset : IsConicalPoset (Fin 2) :=
  ⟨finTwoLowerConicalContraction⟩

/-- Two-element discrete antichain poset (`a ≤ b ↔ a = b`) serving as the minimal non-conical
counterexample (`\label{prop:stb-conical-poset-witnesses}`). -/
inductive DiscretePair : Type
  | left : DiscretePair
  | right : DiscretePair
  deriving DecidableEq

namespace DiscretePair

instance instPartialOrder : PartialOrder DiscretePair where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ hab hbc := hab.trans hbc
  le_antisymm _ _ hab _ := hab

@[simp]
theorem le_iff_eq {a b : DiscretePair} : a ≤ b ↔ a = b :=
  Iff.rfl

end DiscretePair

/-- **Antichain Sharpness**: the two-point discrete poset `DiscretePair` does not admit a
`ConicalContraction` (`\label{prop:stb-conical-poset-witnesses}`). -/
theorem not_nonempty_conicalContraction_discretePair :
    ¬ Nonempty (ConicalContraction DiscretePair) :=
  not_nonempty_conicalContraction_of_discrete (fun _ _ h ↦ h)
    (by decide : DiscretePair.left ≠ DiscretePair.right)

theorem not_isConicalPoset_discretePair : ¬ IsConicalPoset DiscretePair :=
  not_nonempty_conicalContraction_discretePair

end NumberTheory.KTheory.SolomonTitsBuilding
