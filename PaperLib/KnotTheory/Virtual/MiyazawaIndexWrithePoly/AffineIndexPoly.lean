module

public import PaperLib.KnotTheory.Virtual.GaussParity.Polyak
public import PaperLib.KnotTheory.GaussCode.Planar
public import Mathlib.Algebra.Polynomial.Laurent
import PaperLib.KnotTheory.Virtual.GaussParity.Defs
import PaperLib.KnotTheory.Virtual.GaussParity.Linking
import PaperLib.KnotTheory.Virtual.GaussParity.Reidemeister
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Combinatorics.PermutationTriple.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.KnotTheory.GaussCode.Basic
import TauCeti.KnotTheory.GaussCode.PDCode.Basic
import TauCeti.KnotTheory.PDCode.Basic
import TauCeti.KnotTheory.PDCode.Planar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring

/-!
# Odd Writhe and Affine Index Polynomial on Virtual Gauss Diagrams

This module develops cyclic arc membership, signed arrow exit contributions, Kauffman's odd
writhe, and the Henrich–Cheng–Gao–Miyazawa affine index polynomial on 1-component virtual Gauss
diagrams, establishing joint virtual and classical Reidemeister invariance, mirror reversal
identities, classical vanishing via a planar cellular `H¹ = 0` face potential, and mirror
amphicheirality obstructions under standard Lean axioms.
-/

public section

namespace KnotTheory.FaryMilnorVirtualDelsarte

open PaperLib.KnotTheory.Virtual

/-!
## 1. Cyclic Arcs, Arrow Index, Odd Writhe, and the Index Polynomial
-/

/-- Cyclic open arc membership `(p, q)` on the circle ordered at `ℕ`: `true` iff `r` lies strictly
after `p` and strictly before `q` along the positive cyclic orientation. -/
@[expose] def inCyclicArc (p q r : ℕ) : Bool :=
  if p < q then decide (p < r ∧ r < q) else decide (r < q ∨ p < r)

/-- Unfolding lemma for `inCyclicArc`. -/
theorem inCyclicArc_def (p q r : ℕ) :
    inCyclicArc p q r = if p < q then decide (p < r ∧ r < q) else decide (r < q ∨ p < r) :=
  (rfl)

/-- Cyclic open arc membership when `p < q`. -/
@[simp, grind =] lemma inCyclicArc_lt {p q : ℕ} (hpq : p < q) (r : ℕ) :
    inCyclicArc p q r = decide (p < r ∧ r < q) := by simp [inCyclicArc_def, hpq]

/-- Cyclic open arc membership when `q ≤ p`. -/
@[simp, grind =] lemma inCyclicArc_ge {p q : ℕ} (hqp : q ≤ p) (r : ℕ) :
    inCyclicArc p q r = decide (r < q ∨ p < r) := by
  simp [inCyclicArc_def, Nat.not_lt.mpr hqp]

/-- Strict monotone reparametrization preserves cyclic arc membership. -/
@[simp] lemma inCyclicArc_reparam {f : ℕ → ℕ} (hf : StrictMono f) (p q r : ℕ) :
    inCyclicArc (f p) (f q) (f r) = inCyclicArc p q r := by
  by_cases hpq : p < q
  · simp [hpq, hf hpq, hf.lt_iff_lt]
  · have hqp := Nat.le_of_not_lt hpq; simp [hqp, hf.monotone hqp, hf.lt_iff_lt]

/-- Signed exit contribution of arrow `b` to the affine index of arrow `c`: `+b.signInt` when
`b` exits `c`'s cyclic arc `[c.tailPos -> c.headPos]`, `-b.signInt` when `b` enters it, and `0`
otherwise. -/
def arrowExitContrib (c b : GaussArrow 1) : ℤ :=
  ((if inCyclicArc c.tailPos c.headPos b.tailPos then (1 : ℤ) else 0) -
    (if inCyclicArc c.tailPos c.headPos b.headPos then (1 : ℤ) else 0)) * b.signInt

/-- Unfolding lemma for `arrowExitContrib`. -/
theorem arrowExitContrib_def (c b : GaussArrow 1) :
    arrowExitContrib c b =
      ((if inCyclicArc c.tailPos c.headPos b.tailPos then (1 : ℤ) else 0) -
        (if inCyclicArc c.tailPos c.headPos b.headPos then (1 : ℤ) else 0)) * b.signInt := (rfl)

/-- Self-contribution of an arrow to its own affine index vanishes. -/
@[simp, grind =] lemma arrowExitContrib_self (c : GaussArrow 1) : arrowExitContrib c c = 0 := by
  by_cases h : c.tailPos < c.headPos <;> simp [arrowExitContrib_def, h, Nat.le_of_not_lt]

/-- Strict monotone reparametrization preserves `arrowExitContrib`. -/
@[simp] lemma arrowExitContrib_reparam {f : Fin 1 → ℕ → ℕ} (hf : StrictMono (f 0))
    (c b : GaussArrow 1) : arrowExitContrib (c.reparam f) (b.reparam f) = arrowExitContrib c b := by
  simp [arrowExitContrib_def, Fin.eq_zero c.tailComp, Fin.eq_zero c.headComp,
    Fin.eq_zero b.tailComp, Fin.eq_zero b.headComp, hf]

/-- Henrich–Cheng–Gao–Miyazawa arrow index of `c` in a 1-component Gauss diagram `D`. -/
def gaussArrowIndex (D : GaussDiagram 1) (c : GaussArrow 1) : ℤ :=
  ∑ b ∈ D.erase c, arrowExitContrib c b

/-- Unfolding lemma for `gaussArrowIndex`. -/
theorem gaussArrowIndex_def (D : GaussDiagram 1) (c : GaussArrow 1) :
    gaussArrowIndex D c = ∑ b ∈ D.erase c, arrowExitContrib c b := (rfl)

/-- The arrow index on the empty diagram is `0`. -/
@[simp, grind =] lemma gaussArrowIndex_empty (c : GaussArrow 1) : gaussArrowIndex ∅ c = 0 := by
  simp [gaussArrowIndex_def]

/-- Strict monotone reparametrization preserves `gaussArrowIndex`. -/
@[simp] lemma gaussArrowIndex_reparamDiagram {f : Fin 1 → ℕ → ℕ} (hf : StrictMono (f 0))
    (D : GaussDiagram 1) (c : GaussArrow 1) :
    gaussArrowIndex (reparamDiagram f D) (c.reparam f) = gaussArrowIndex D c := by
  have hinj : Function.Injective (GaussArrow.reparam f) :=
    GaussArrow.reparam_injective fun i ↦ by rw [Fin.eq_zero i]; exact hf.injective
  rw [gaussArrowIndex_def, gaussArrowIndex_def, reparamDiagram_def, ← Finset.image_erase hinj,
    Finset.sum_image fun x _ y _ hxy ↦ hinj hxy]
  exact Finset.sum_congr rfl fun b _ ↦ arrowExitContrib_reparam hf c b

private lemma even_arrowExitContrib_sub_contrib {c b : GaussArrow 1} (hne : c.tailPos ≠ c.headPos) :
    Even (arrowExitContrib c b -
      ((if c.tailPos < c.headPos then innerContrib c b else outerContrib c b) : ℤ)) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hind (r) : (if inCyclicArc c.tailPos c.headPos r then (1 : ℤ) else 0) =
        (innerPointIndicator c 0 r : ℤ) := by
      rw [innerPointIndicator_def, inCyclicArc_lt hlt, min_eq_left hlt.le,
        max_eq_right hlt.le, Fin.eq_zero c.tailComp, Fin.eq_zero c.headComp]; simp
    simp only [hlt, ↓reduceIte, arrowExitContrib_def, innerContrib_def,
      Fin.eq_zero b.tailComp, Fin.eq_zero b.headComp, hind]
    rcases Bool.dichotomy b.isPositive with hp | hp
    · rw [show b.signInt = -1 by simp [GaussArrow.signInt_def, hp]]
      exact ⟨-(innerPointIndicator c 0 b.tailPos : ℤ), by push_cast; ring⟩
    · rw [show b.signInt = 1 by simp [GaussArrow.signInt_def, hp]]
      exact ⟨-(innerPointIndicator c 0 b.headPos : ℤ), by push_cast; ring⟩
  · have hind (r) : (if inCyclicArc c.tailPos c.headPos r then (1 : ℤ) else 0) =
        (outerPointIndicator c 0 r : ℤ) := by
      rw [outerPointIndicator_def, inCyclicArc_ge hlt.le, min_eq_right hlt.le,
        max_eq_left hlt.le, Fin.eq_zero c.tailComp, Fin.eq_zero c.headComp]; simp
    simp only [hlt.not_gt, ↓reduceIte, arrowExitContrib_def, outerContrib_def,
      Fin.eq_zero b.tailComp, Fin.eq_zero b.headComp, hind]
    rcases Bool.dichotomy b.isPositive with hp | hp
    · rw [show b.signInt = -1 by simp [GaussArrow.signInt_def, hp]]
      exact ⟨-(outerPointIndicator c 0 b.tailPos : ℤ), by push_cast; ring⟩
    · rw [show b.signInt = 1 by simp [GaussArrow.signInt_def, hp]]
      exact ⟨-(outerPointIndicator c 0 b.headPos : ℤ), by push_cast; ring⟩

private lemma odd_iff_odd_of_even_sum_sub {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ x ∈ s, Even (f x - g x)) : Odd (∑ x ∈ s, f x) ↔ Odd (∑ x ∈ s, g x) := by
  have he : Even ((∑ x ∈ s, f x) - ∑ x ∈ s, g x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_induction (fun x ↦ f x - g x) Even (fun _ _ ha hb ↦ ha.add hb) Even.zero h
  rcases he with ⟨k, hk⟩
  constructor <;> rintro ⟨m, hm⟩ <;> [exact ⟨m - k, by omega⟩; exact ⟨m + k, by omega⟩]

/-- Parity equivalence for any nondegenerate arrow disjoint from all other arrows of `D`:
the arrow index and the inner endpoint count have the same parity. -/
lemma odd_gaussArrowIndex_iff_odd_innerEndpointCount_of_disjoint {D : GaussDiagram 1}
    {c : GaussArrow 1} (hcnd : c.IsNonDegenerate)
    (hdisj : ∀ b ∈ D.erase c, c.DisjointEndpoints b) :
    Odd (gaussArrowIndex D c) ↔ Odd (innerEndpointCount c D) := by
  have hne : c.tailPos ≠ c.headPos := fun h ↦ (GaussArrow.isNonDegenerate_iff c).mp hcnd
    (Prod.ext (by simp [Fin.eq_zero]) h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [gaussArrowIndex_def, innerEndpointCount_def, ← Int.odd_natCast, Nat.cast_sum]
    exact odd_iff_odd_of_even_sum_sub (D.erase c) _ _ fun b _ ↦ by
      simpa [hlt] using even_arrowExitContrib_sub_contrib hne (b := b)
  · have hsum := innerEndpointCount_add_outerEndpointCount (D := D) (k := 0)
      (Fin.eq_zero _) (Fin.eq_zero _) hdisj
    rw [show ∑ b ∈ D.erase c, endpointIncidence 0 b = 2 * (D.erase c).card by
      simp [endpointIncidence_zero_one, mul_comm]] at hsum
    have houter : Odd (outerEndpointCount c D) ↔ Odd (innerEndpointCount c D) := by
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨(D.erase c).card - k - 1, by omega⟩
    rw [← houter, ← Int.odd_natCast, outerEndpointCount_def, Nat.cast_sum, gaussArrowIndex_def]
    exact odd_iff_odd_of_even_sum_sub (D.erase c) _ _ fun b _ ↦ by
      simpa [hlt.not_gt] using even_arrowExitContrib_sub_contrib hne (b := b)

/-- For every well-formed 1-component Gauss diagram `D` and every arrow `c ∈ D`, the arrow index
has the same parity as the inner endpoint count of `c` in `D`. -/
theorem odd_gaussArrowIndex_iff_odd_innerEndpointCount {D : GaussDiagram 1}
    (hD : D.IsWellFormed) {c : GaussArrow 1} (hc : c ∈ D) :
    Odd (gaussArrowIndex D c) ↔ Odd (innerEndpointCount c D) :=
  odd_gaussArrowIndex_iff_odd_innerEndpointCount_of_disjoint
    (hD.isNonDegenerate hc) (fun _ hb ↦ hD.disjointEndpoints_of_mem_erase hc hb)

/-- For a well-formed 1-component Gauss diagram, the arrow index parity also matches the mod-`2`
endpoint rank condition on `D`. -/
theorem odd_gaussArrowIndex_iff_endpointRank_mod_two {D : GaussDiagram 1}
    (hD : D.IsWellFormed) {c : GaussArrow 1} (hc : c ∈ D) :
    Odd (gaussArrowIndex D c) ↔
      endpointRank D 0 c.tailPos % 2 = endpointRank D 0 c.headPos % 2 :=
  (odd_gaussArrowIndex_iff_odd_innerEndpointCount hD hc).trans
    (odd_innerEndpointCount_iff_endpointRank_mod_two hD hc)

/-- Kauffman's odd writhe of a 1-component Gauss diagram `D`: the sum of the signs of crossings
whose arrow index is odd. -/
def kauffmanOddWrithe (D : GaussDiagram 1) : ℤ :=
  ∑ c ∈ D, if Odd (gaussArrowIndex D c) then c.signInt else 0

/-- Unfolding lemma for `kauffmanOddWrithe`. -/
theorem kauffmanOddWrithe_def (D : GaussDiagram 1) :
    kauffmanOddWrithe D = ∑ c ∈ D, if Odd (gaussArrowIndex D c) then c.signInt else 0 := (rfl)

/-- Kauffman's odd writhe vanishes on the empty diagram. -/
@[simp, grind =] lemma kauffmanOddWrithe_empty : kauffmanOddWrithe ∅ = 0 := by
  simp [kauffmanOddWrithe_def]

/-- Strict monotone reparametrization preserves `kauffmanOddWrithe`. -/
@[simp] lemma kauffmanOddWrithe_reparamDiagram {f : Fin 1 → ℕ → ℕ} (hf : StrictMono (f 0))
    (D : GaussDiagram 1) : kauffmanOddWrithe (reparamDiagram f D) = kauffmanOddWrithe D := by
  have hinj : Function.Injective (GaussArrow.reparam f) :=
    GaussArrow.reparam_injective fun i ↦ by rw [Fin.eq_zero i]; exact hf.injective
  rw [kauffmanOddWrithe_def, kauffmanOddWrithe_def, reparamDiagram_def,
    Finset.sum_image fun x _ y _ hxy ↦ hinj hxy]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [← reparamDiagram_def, gaussArrowIndex_reparamDiagram hf, GaussArrow.signInt_reparam]

/-- On every well-formed 1-component Gauss diagram, Kauffman's odd writhe equals
`oddParityWrithe`. -/
theorem kauffmanOddWrithe_eq_oddParityWrithe {D : GaussDiagram 1} (hD : D.IsWellFormed) :
    kauffmanOddWrithe D = oddParityWrithe D :=
  Finset.sum_congr rfl fun c hc ↦ by
    simp only [odd_gaussArrowIndex_iff_odd_innerEndpointCount hD hc]

/-- Henrich–Cheng–Gao–Miyazawa affine index polynomial of a 1-component Gauss diagram `D`. -/
noncomputable def henrichChengIndexPoly (D : GaussDiagram 1) : LaurentPolynomial ℤ :=
  ∑ c ∈ D, (c.signInt : LaurentPolynomial ℤ) * (LaurentPolynomial.T (gaussArrowIndex D c) - 1)

/-- Unfolding lemma for `henrichChengIndexPoly`. -/
theorem henrichChengIndexPoly_def (D : GaussDiagram 1) :
    henrichChengIndexPoly D = ∑ c ∈ D,
      (c.signInt : LaurentPolynomial ℤ) * (LaurentPolynomial.T (gaussArrowIndex D c) - 1) := (rfl)

/-- The affine index polynomial of the empty diagram is `0`. -/
@[simp, grind =] lemma henrichChengIndexPoly_empty : henrichChengIndexPoly ∅ = 0 := by
  simp [henrichChengIndexPoly_def]

/-- Strict monotone reparametrization preserves `henrichChengIndexPoly`. -/
@[simp] lemma henrichChengIndexPoly_reparamDiagram {f : Fin 1 → ℕ → ℕ} (hf : StrictMono (f 0))
    (D : GaussDiagram 1) :
    henrichChengIndexPoly (reparamDiagram f D) = henrichChengIndexPoly D := by
  have hinj : Function.Injective (GaussArrow.reparam f) :=
    GaussArrow.reparam_injective fun i ↦ by rw [Fin.eq_zero i]; exact hf.injective
  rw [henrichChengIndexPoly_def, henrichChengIndexPoly_def, reparamDiagram_def,
    Finset.sum_image fun x _ y _ hxy ↦ hinj hxy]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [← reparamDiagram_def, gaussArrowIndex_reparamDiagram hf, GaussArrow.signInt_reparam]

/-- Coefficient formula for the Henrich–Cheng–Gao–Miyazawa affine index polynomial. -/
theorem coeff_henrichChengIndexPoly (D : GaussDiagram 1) (d : ℤ) :
    (henrichChengIndexPoly D).coeff d = ∑ c ∈ D, c.signInt *
      ((if gaussArrowIndex D c = d then (1 : ℤ) else 0) - if d = 0 then 1 else 0) := by
  rw [henrichChengIndexPoly_def]
  have hsum (s : Finset (GaussArrow 1)) :
      (∑ c ∈ s, (c.signInt : LaurentPolynomial ℤ) * (LaurentPolynomial.T (gaussArrowIndex D c) -
        1)).coeff d = ∑ c ∈ s, c.signInt *
          ((if gaussArrowIndex D c = d then (1 : ℤ) else 0) - if d = 0 then 1 else 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
        Pi.add_apply, ih, show (a.signInt : LaurentPolynomial ℤ) = LaurentPolynomial.C a.signInt by
          simp, LaurentPolynomial.coeff_C_mul]
      congr 1; exact congrArg (a.signInt * ·) (by
        change (LaurentPolynomial.T (gaussArrowIndex D a) : LaurentPolynomial ℤ).coeff d -
          (1 : LaurentPolynomial ℤ).coeff d = _
        rw [LaurentPolynomial.T_apply, LaurentPolynomial.coeff_one])
  exact hsum D

/-- Evaluating the Henrich–Cheng–Gao–Miyazawa affine index polynomial at `t = 1` always gives
`0`. -/
@[simp, grind =] theorem eval_one_henrichChengIndexPoly (D : GaussDiagram 1) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (henrichChengIndexPoly D) = 0 := by
  rw [henrichChengIndexPoly_def, map_sum]; exact Finset.sum_eq_zero fun c _ ↦ by simp

/-- Mirror reversal of a single Gauss arrow: flips its crossing sign while keeping endpoints. -/
@[expose] def mirrorArrow {c : ℕ} (a : GaussArrow c) : GaussArrow c :=
  ⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩

/-- Unfolding lemma for `mirrorArrow`. -/
theorem mirrorArrow_def {c : ℕ} (a : GaussArrow c) :
    mirrorArrow a = ⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩ := (rfl)

@[simp, grind =] lemma tailComp_mirrorArrow {c : ℕ} (a : GaussArrow c) :
    (mirrorArrow a).tailComp = a.tailComp := (rfl)

@[simp, grind =] lemma tailPos_mirrorArrow {c : ℕ} (a : GaussArrow c) :
    (mirrorArrow a).tailPos = a.tailPos := (rfl)

@[simp, grind =] lemma headComp_mirrorArrow {c : ℕ} (a : GaussArrow c) :
    (mirrorArrow a).headComp = a.headComp := (rfl)

@[simp, grind =] lemma headPos_mirrorArrow {c : ℕ} (a : GaussArrow c) :
    (mirrorArrow a).headPos = a.headPos := (rfl)

@[simp, grind =] lemma isPositive_mirrorArrow {c : ℕ} (a : GaussArrow c) :
    (mirrorArrow a).isPositive = !a.isPositive := (rfl)

@[simp, grind =] lemma signInt_mirrorArrow {c : ℕ} (a : GaussArrow c) :
    (mirrorArrow a).signInt = -a.signInt := by
  cases ha : a.isPositive <;> simp [GaussArrow.signInt_def, ha]

@[simp, grind =] lemma mirrorArrow_mirrorArrow {c : ℕ} (a : GaussArrow c) :
    mirrorArrow (mirrorArrow a) = a := by cases a; simp [mirrorArrow_def]

lemma mirrorArrow_injective {c : ℕ} : Function.Injective (mirrorArrow (c := c)) :=
  Function.Involutive.injective mirrorArrow_mirrorArrow

/-- Mirror reversal of a Gauss diagram: negates the sign of every crossing arrow. -/
@[expose] def mirrorDiagram {c : ℕ} (D : GaussDiagram c) : GaussDiagram c := D.image mirrorArrow

/-- Unfolding lemma for `mirrorDiagram`. -/
theorem mirrorDiagram_def {c : ℕ} (D : GaussDiagram c) :
    mirrorDiagram D =
      D.image (fun a ↦ ⟨a.tailComp, a.tailPos, a.headComp, a.headPos, !a.isPositive⟩) := (rfl)

@[simp, grind =] lemma mirrorDiagram_empty {c : ℕ} : mirrorDiagram (∅ : GaussDiagram c) = ∅ := by
  simp [mirrorDiagram]

@[simp, grind =] lemma mem_mirrorDiagram {c : ℕ} {D : GaussDiagram c} {a : GaussArrow c} :
    a ∈ mirrorDiagram D ↔ mirrorArrow a ∈ D :=
  ⟨fun ha ↦ by rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩; simpa using hb,
    fun ha ↦ Finset.mem_image.mpr ⟨mirrorArrow a, ha, mirrorArrow_mirrorArrow a⟩⟩

@[simp, grind =] lemma mirrorDiagram_mirrorDiagram {c : ℕ} (D : GaussDiagram c) :
    mirrorDiagram (mirrorDiagram D) = D := by ext a; simp

theorem isWellFormed_mirrorDiagram_iff {c : ℕ} (D : GaussDiagram c) :
    (mirrorDiagram D).IsWellFormed ↔ D.IsWellFormed := by
  have hnd (a : GaussArrow c) : (mirrorArrow a).IsNonDegenerate ↔ a.IsNonDegenerate := by
    simp [GaussArrow.isNonDegenerate_iff, GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def]
  have hdisj (a b : GaussArrow c) :
      (mirrorArrow a).DisjointEndpoints (mirrorArrow b) ↔ a.DisjointEndpoints b := by
    simp [GaussArrow.disjointEndpoints_iff, GaussArrow.tailEndpoint_def,
      GaussArrow.headEndpoint_def]
  simp only [GaussDiagram.isWellFormed_iff, mirrorDiagram, Finset.mem_image]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun a ha ↦ (hnd a).mp (h1 _ ⟨a, ha, rfl⟩), fun a ha b hb hab ↦
      (hdisj a b).mp (h2 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ fun h ↦ hab (mirrorArrow_injective h))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun _ ⟨x, hx, e⟩ ↦ e ▸ (hnd x).mpr (h1 x hx),
      fun _ ⟨x, hx, ex⟩ _ ⟨y, hy, ey⟩ hab ↦ ex ▸ ey ▸
        (hdisj x y).mpr (h2 x hx y hy fun h ↦ hab (ex ▸ ey ▸ congrArg mirrorArrow h))⟩⟩

@[simp, grind =] lemma arrowExitContrib_mirrorArrow (c b : GaussArrow 1) :
    arrowExitContrib (mirrorArrow c) (mirrorArrow b) = -arrowExitContrib c b := by
  simp [arrowExitContrib_def]

@[simp, grind =] lemma gaussArrowIndex_mirrorDiagram (D : GaussDiagram 1) (c : GaussArrow 1) :
    gaussArrowIndex (mirrorDiagram D) (mirrorArrow c) = -gaussArrowIndex D c := by
  rw [gaussArrowIndex_def, gaussArrowIndex_def, mirrorDiagram,
    ← Finset.image_erase mirrorArrow_injective,
    Finset.sum_image fun x _ y _ hxy ↦ mirrorArrow_injective hxy]
  simp [Finset.sum_neg_distrib]

@[simp, grind =] lemma kauffmanOddWrithe_mirrorDiagram (D : GaussDiagram 1) :
    kauffmanOddWrithe (mirrorDiagram D) = -kauffmanOddWrithe D := by
  rw [kauffmanOddWrithe_def, kauffmanOddWrithe_def, mirrorDiagram,
    Finset.sum_image (fun x _ y _ hxy ↦ mirrorArrow_injective hxy), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mirrorDiagram, gaussArrowIndex_mirrorDiagram, signInt_mirrorArrow]
  simp only [odd_neg]; split_ifs <;> simp

@[simp, grind =] theorem henrichChengIndexPoly_mirrorDiagram (D : GaussDiagram 1) :
    henrichChengIndexPoly (mirrorDiagram D) =
      -LaurentPolynomial.invert (henrichChengIndexPoly D) := by
  rw [henrichChengIndexPoly_def, henrichChengIndexPoly_def, mirrorDiagram,
    Finset.sum_image (fun x _ y _ hxy ↦ mirrorArrow_injective hxy), map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mirrorDiagram, gaussArrowIndex_mirrorDiagram, signInt_mirrorArrow]
  simp [map_sub, map_mul, map_intCast, LaurentPolynomial.invert_T]

/-!
## 2. Virtual and Classical Reidemeister Invariance
-/

private lemma inCyclicArc_cyclicShift {pMin pMax p q r : ℕ}
    (hpMin : pMin ≤ p ∧ p < pMax) (hqMin : pMin ≤ q ∧ q < pMax)
    (hrMin : pMin ≤ r ∧ r < pMax) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    inCyclicArc (cyclicShiftCoord (0 : Fin 1) pMin pMax 0 p)
      (cyclicShiftCoord (0 : Fin 1) pMin pMax 0 q)
      (cyclicShiftCoord (0 : Fin 1) pMin pMax 0 r) = inCyclicArc p q r := by
  simp only [cyclicShiftCoord_def, true_and]
  by_cases hp : p = pMin <;> by_cases hq : q = pMin <;> by_cases hr : r = pMin
  · exact absurd (hp.trans hq.symm) hpq
  · exact absurd (hp.trans hq.symm) hpq
  · exact absurd (hr.trans hp.symm) hrp
  · subst p; simp only [hq, hr, ↓reduceIte]
    rw [inCyclicArc_ge hqMin.2.le, inCyclicArc_lt (lt_of_le_of_ne hqMin.1 (Ne.symm hq))]
    simp only [decide_eq_decide]; omega
  · exact absurd (hr.trans hq.symm) hrq
  · subst q; simp only [hp, hr, ↓reduceIte]
    rw [inCyclicArc_lt hpMin.2, inCyclicArc_ge (lt_of_le_of_ne hpMin.1 (Ne.symm hp)).le]
    simp only [decide_eq_decide]; omega
  · subst r; simp only [hp, hq, ↓reduceIte]
    by_cases hlt : p < q
    · rw [inCyclicArc_lt hlt, inCyclicArc_lt hlt]; simp only [decide_eq_decide]; omega
    · have hge := Nat.le_of_not_lt hlt
      rw [inCyclicArc_ge hge, inCyclicArc_ge hge]; simp only [decide_eq_decide]; omega
  · simp [hp, hq, hr]

private lemma cyclicShiftCoord_injOn {pMin pMax : ℕ} :
    Set.InjOn (cyclicShiftCoord (0 : Fin 1) pMin pMax 0) {p | p < pMax} := by
  intro x hx y hy hxy; change x < pMax at hx; change y < pMax at hy
  simp only [cyclicShiftCoord_def, true_and] at hxy; split_ifs at hxy <;> omega

private lemma reparam_cyclicShiftCoord_injOn {pMin pMax : ℕ} {D : GaussDiagram 1}
    (h : AdmitsCyclicShift 0 pMin pMax D) :
    Set.InjOn (GaussArrow.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax))
      (D : Set (GaussArrow 1)) := by
  rw [admitsCyclicShift_iff] at h; intro a ha b hb hab
  have ha' := h.2.2 a ha; have hb' := h.2.2 b hb
  have ht := cyclicShiftCoord_injOn (ha'.1 (Fin.eq_zero _)).2 (hb'.1 (Fin.eq_zero _)).2
    (by simpa [GaussArrow.tailPos_reparam, Fin.eq_zero] using congrArg GaussArrow.tailPos hab)
  have hh := cyclicShiftCoord_injOn (ha'.2 (Fin.eq_zero _)).2 (hb'.2 (Fin.eq_zero _)).2
    (by simpa [GaussArrow.headPos_reparam, Fin.eq_zero] using congrArg GaussArrow.headPos hab)
  have hp : a.isPositive = b.isPositive := by
    simpa [GaussArrow.isPositive_reparam] using congrArg GaussArrow.isPositive hab
  cases a; cases b; simp only [Fin.eq_zero]; simp only at ht hh hp; subst ht hh hp; rfl

private lemma arrowExitContrib_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (h : AdmitsCyclicShift 0 pMin pMax D) {c b : GaussArrow 1} (hc : c ∈ D)
    (hb : b ∈ D.erase c) :
    arrowExitContrib (c.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax))
      (b.reparam (cyclicShiftCoord (0 : Fin 1) pMin pMax)) = arrowExitContrib c b := by
  have hadm := (admitsCyclicShift_iff (0 : Fin 1) pMin pMax D).mp h
  have hcnd := (GaussArrow.isNonDegenerate_iff c).mp (hadm.1.isNonDegenerate hc)
  have hdisj := (GaussArrow.disjointEndpoints_iff c b).mp
    (hadm.1.disjointEndpoints_of_mem_erase hc hb)
  have hc' := hadm.2.2 c hc; have hb' := hadm.2.2 b (Finset.mem_of_mem_erase hb)
  simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, Fin.eq_zero,
    ne_eq, Prod.mk.injEq, true_and] at hcnd hdisj
  simp only [arrowExitContrib_def, GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam,
    GaussArrow.signInt_reparam, Fin.eq_zero]
  rw [inCyclicArc_cyclicShift (hc'.1 (Fin.eq_zero _)) (hc'.2 (Fin.eq_zero _))
      (hb'.1 (Fin.eq_zero _)) hcnd (Ne.symm hdisj.1) (Ne.symm hdisj.2.2.1),
    inCyclicArc_cyclicShift (hc'.1 (Fin.eq_zero _)) (hc'.2 (Fin.eq_zero _))
      (hb'.2 (Fin.eq_zero _)) hcnd (Ne.symm hdisj.2.1) (Ne.symm hdisj.2.2.2)]

/-- Cyclic basepoint shift preserves `gaussArrowIndex` of every arrow in `D`. -/
theorem gaussArrowIndex_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (h : AdmitsCyclicShift 0 pMin pMax D) {c : GaussArrow 1} (hc : c ∈ D) :
    gaussArrowIndex (cyclicBasepointShift 0 pMin pMax D)
      (c.reparam (cyclicShiftCoord 0 pMin pMax)) = gaussArrowIndex D c := by
  have hinj := reparam_cyclicShiftCoord_injOn h
  have herase :
      (cyclicBasepointShift 0 pMin pMax D).erase (c.reparam (cyclicShiftCoord 0 pMin pMax)) =
        (D.erase c).image (GaussArrow.reparam (cyclicShiftCoord 0 pMin pMax)) := by
    ext x; rw [cyclicBasepointShift_def, reparamDiagram_def]
    simp only [Finset.mem_erase, Finset.mem_image]
    exact ⟨fun ⟨hne, b, hb, e⟩ ↦ ⟨b, ⟨fun hbc ↦ hne (e ▸ by rw [hbc]), hb⟩, e⟩,
      fun ⟨b, ⟨hbc, hb⟩, e⟩ ↦ ⟨fun heq ↦ hbc (hinj hb hc (e.trans heq)), b, hb, e⟩⟩
  rw [gaussArrowIndex_def, gaussArrowIndex_def, herase, Finset.sum_image fun x hx y hy hxy ↦
    hinj (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy]
  exact Finset.sum_congr rfl fun b hb ↦ arrowExitContrib_cyclicBasepointShift h hc hb

/-- Cyclic basepoint shift preserves `kauffmanOddWrithe`. -/
theorem kauffmanOddWrithe_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (h : AdmitsCyclicShift 0 pMin pMax D) :
    kauffmanOddWrithe (cyclicBasepointShift 0 pMin pMax D) = kauffmanOddWrithe D := by
  have hinj := reparam_cyclicShiftCoord_injOn h
  rw [kauffmanOddWrithe_def, kauffmanOddWrithe_def, cyclicBasepointShift_def, reparamDiagram_def,
    Finset.sum_image fun x hx y hy hxy ↦ hinj hx hy hxy]
  exact Finset.sum_congr rfl fun c hc ↦ by
    rw [← reparamDiagram_def, ← cyclicBasepointShift_def,
      gaussArrowIndex_cyclicBasepointShift h hc, GaussArrow.signInt_reparam]

/-- Cyclic basepoint shift preserves `henrichChengIndexPoly`. -/
theorem henrichChengIndexPoly_cyclicBasepointShift {pMin pMax : ℕ} {D : GaussDiagram 1}
    (h : AdmitsCyclicShift 0 pMin pMax D) :
    henrichChengIndexPoly (cyclicBasepointShift 0 pMin pMax D) = henrichChengIndexPoly D := by
  have hinj := reparam_cyclicShiftCoord_injOn h
  rw [henrichChengIndexPoly_def, henrichChengIndexPoly_def, cyclicBasepointShift_def,
    reparamDiagram_def, Finset.sum_image fun x hx y hy hxy ↦ hinj hx hy hxy]
  exact Finset.sum_congr rfl fun c hc ↦ by
    rw [← reparamDiagram_def, ← cyclicBasepointShift_def,
      gaussArrowIndex_cyclicBasepointShift h hc, GaussArrow.signInt_reparam]

private lemma avoidsSegment_inCyclicArc_eq {p q r₁ r₂ : ℕ}
    (h1 : r₁ < min p q ∨ max p q < r₁) (h2 : r₂ < min p q ∨ max p q < r₂) :
    inCyclicArc r₁ r₂ p = inCyclicArc r₁ r₂ q := by
  by_cases hlt : r₁ < r₂
  · simp only [inCyclicArc_lt hlt, decide_eq_decide]; omega
  · simp only [inCyclicArc_ge (Nat.le_of_not_lt hlt), decide_eq_decide]; omega

private lemma avoidsSegment_inCyclicArc_const {p q r : ℕ} (hr : r < min p q ∨ max p q < r) :
    inCyclicArc p q r = if p < q then false else true := by
  by_cases hlt : p < q
  · simp only [inCyclicArc_lt hlt, hlt, ↓reduceIte, decide_eq_false_iff_not]; omega
  · simp only [inCyclicArc_ge (Nat.le_of_not_lt hlt), hlt, ↓reduceIte, decide_eq_true_eq]; omega

private lemma avoidsSegment_pos {b : GaussArrow 1} {p q : ℕ} (h : AvoidsSegment b 0 p q) :
    (b.tailPos < min p q ∨ max p q < b.tailPos) ∧
      (b.headPos < min p q ∨ max p q < b.headPos) := by
  rw [avoidsSegment_iff] at h; exact ⟨h.1 (Fin.eq_zero _), h.2 (Fin.eq_zero _)⟩

/-- In an `omega1` move, the isolated arrow has arrow index `0`. -/
theorem gaussArrowIndex_insert_of_isIsolatedArrow_self {a : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsIsolatedArrow a D) : gaussArrowIndex (insert a D) a = 0 := by
  rw [isIsolatedArrow_iff, Fin.eq_zero a.tailComp] at h
  rw [gaussArrowIndex_def, Finset.erase_insert h.1]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  obtain ⟨ht, hh⟩ := avoidsSegment_pos (h.2.2.2 b hb)
  simp [arrowExitContrib_def, avoidsSegment_inCyclicArc_const ht,
    avoidsSegment_inCyclicArc_const hh]

/-- In an `omega1` move, every existing arrow preserves its arrow index. -/
theorem gaussArrowIndex_insert_of_isIsolatedArrow_mem {a : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsIsolatedArrow a D) {c : GaussArrow 1} (hc : c ∈ D) :
    gaussArrowIndex (insert a D) c = gaussArrowIndex D c := by
  rw [isIsolatedArrow_iff, Fin.eq_zero a.tailComp] at h
  have hac : a ≠ c := fun heq ↦ h.1 (heq ▸ hc)
  obtain ⟨ht, hh⟩ := avoidsSegment_pos (h.2.2.2 c hc)
  rw [gaussArrowIndex_def, gaussArrowIndex_def, Finset.erase_insert_of_ne hac,
    Finset.sum_insert (fun ha ↦ h.1 (Finset.mem_of_mem_erase ha)), arrowExitContrib_def,
    avoidsSegment_inCyclicArc_eq ht hh, sub_self, zero_mul, zero_add]

/-- Reidemeister I preserves `kauffmanOddWrithe`. -/
theorem kauffmanOddWrithe_insert_of_isIsolatedArrow {a : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsIsolatedArrow a D) : kauffmanOddWrithe (insert a D) = kauffmanOddWrithe D := by
  have ha : a ∉ D := (isIsolatedArrow_iff a D).mp h |>.1
  rw [kauffmanOddWrithe_def, kauffmanOddWrithe_def, Finset.sum_insert ha,
    gaussArrowIndex_insert_of_isIsolatedArrow_self h,
    ite_eq_right_iff.mpr fun hc ↦ absurd hc (by decide), zero_add]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [gaussArrowIndex_insert_of_isIsolatedArrow_mem h hc]

/-- Reidemeister I preserves `henrichChengIndexPoly`. -/
theorem henrichChengIndexPoly_insert_of_isIsolatedArrow {a : GaussArrow 1} {D : GaussDiagram 1}
    (h : IsIsolatedArrow a D) : henrichChengIndexPoly (insert a D) = henrichChengIndexPoly D := by
  have ha : a ∉ D := (isIsolatedArrow_iff a D).mp h |>.1
  rw [henrichChengIndexPoly_def, henrichChengIndexPoly_def, Finset.sum_insert ha,
    gaussArrowIndex_insert_of_isIsolatedArrow_self h, LaurentPolynomial.T_zero, sub_self,
    mul_zero, zero_add]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [gaussArrowIndex_insert_of_isIsolatedArrow_mem h hc]

private lemma disjointSegments_avoids_inCyclicArc_eq {t₁ t₂ h₁ h₂ r : ℕ}
    (hdisj : DisjointSegments t₁ t₂ h₁ h₂)
    (ht : r < min t₁ t₂ ∨ max t₁ t₂ < r) (hh : r < min h₁ h₂ ∨ max h₁ h₂ < r) :
    inCyclicArc t₁ h₁ r = inCyclicArc t₂ h₂ r := by
  rw [disjointSegments_iff] at hdisj; rcases hdisj.2.2 with hlt | hlt
  · simp only [inCyclicArc_lt (by omega : t₁ < h₁), inCyclicArc_lt (by omega : t₂ < h₂),
      decide_eq_decide]; omega
  · simp only [inCyclicArc_ge (by omega : h₁ ≤ t₁), inCyclicArc_ge (by omega : h₂ ≤ t₂),
      decide_eq_decide]; omega

private lemma arrowExitContrib_eq_of_disjointSegments_avoids {a₁ a₂ b : GaussArrow 1}
    (hdisj : DisjointSegments a₁.tailPos a₂.tailPos a₁.headPos a₂.headPos)
    (hbT : AvoidsSegment b 0 a₁.tailPos a₂.tailPos)
    (hbH : AvoidsSegment b 0 a₁.headPos a₂.headPos) :
    arrowExitContrib a₁ b = arrowExitContrib a₂ b := by
  obtain ⟨ht1, ht2⟩ := avoidsSegment_pos hbT; obtain ⟨hh1, hh2⟩ := avoidsSegment_pos hbH
  rw [arrowExitContrib_def, arrowExitContrib_def,
    disjointSegments_avoids_inCyclicArc_eq hdisj ht1 hh1,
    disjointSegments_avoids_inCyclicArc_eq hdisj ht2 hh2]

private lemma inCyclicArc_disjointSegments_self_endpoint {p₁ q₁ p₂ q₂ : ℕ}
    (hdisj : DisjointSegments p₁ q₁ p₂ q₂) : inCyclicArc p₁ p₂ q₁ = decide (p₁ < q₁) := by
  rw [disjointSegments_iff] at hdisj; rcases hdisj.2.2 with hlt | hlt
  · simp only [inCyclicArc_lt (by omega : p₁ < p₂), decide_eq_decide]; omega
  · simp only [inCyclicArc_ge (by omega : p₂ ≤ p₁), decide_eq_decide]; omega

private lemma inCyclicArc_disjointSegments_other_endpoint {p₁ q₁ p₂ q₂ : ℕ}
    (hdisj : DisjointSegments p₁ q₁ p₂ q₂) : inCyclicArc p₁ p₂ q₂ = decide (q₂ < p₂) := by
  rw [disjointSegments_iff] at hdisj; rcases hdisj.2.2 with hlt | hlt
  · simp only [inCyclicArc_lt (by omega : p₁ < p₂), decide_eq_decide]; omega
  · simp only [inCyclicArc_ge (by omega : p₂ ≤ p₁), decide_eq_decide]; omega

private lemma ne_of_isPositive_true_false {a b : GaussArrow 1}
    (ha : a.isPositive = true) (hb : b.isPositive = false) : a ≠ b := fun heq ↦ by
  have := congrArg GaussArrow.isPositive heq; rw [ha, hb] at this; exact Bool.noConfusion this

/-- In an `omega2` move, every existing arrow preserves its arrow index. -/
theorem gaussArrowIndex_insert_of_isOmega2Pair_mem {aPos aNeg : GaussArrow 1}
    {D : GaussDiagram 1} (h : IsOmega2Pair aPos aNeg D) {c : GaussArrow 1} (hc : c ∈ D) :
    gaussArrowIndex (insert aPos (insert aNeg D)) c = gaussArrowIndex D c := by
  rw [isOmega2Pair_iff, Fin.eq_zero aPos.tailComp, Fin.eq_zero aPos.headComp] at h
  rcases h with ⟨hposN, hnegN, hposS, hnegS, _, _, _, _, _, hav⟩
  have hnePN := ne_of_isPositive_true_false hposS hnegS
  rw [gaussArrowIndex_def, gaussArrowIndex_def,
    Finset.erase_insert_of_ne (by rintro rfl; exact hposN hc),
    Finset.erase_insert_of_ne (by rintro rfl; exact hnegN hc),
    Finset.sum_insert (by simp [hnePN, hposN]),
    Finset.sum_insert (fun hm ↦ hnegN (Finset.mem_of_mem_erase hm))]
  obtain ⟨hcTt, hcTh⟩ := avoidsSegment_pos (hav c hc).1
  obtain ⟨hcHt, hcHh⟩ := avoidsSegment_pos (hav c hc).2
  have hcancel : arrowExitContrib c aPos + arrowExitContrib c aNeg = 0 := by
    rw [arrowExitContrib_def, arrowExitContrib_def,
      show aPos.signInt = 1 by simp [GaussArrow.signInt_def, hposS],
      show aNeg.signInt = -1 by simp [GaussArrow.signInt_def, hnegS],
      avoidsSegment_inCyclicArc_eq hcTt hcTh, avoidsSegment_inCyclicArc_eq hcHt hcHh]; ring
  rw [← add_assoc, hcancel, zero_add]

/-- In an `omega2` move, the two newly introduced arrows have the exact same arrow index. -/
theorem gaussArrowIndex_insert_of_isOmega2Pair_pair {aPos aNeg : GaussArrow 1}
    {D : GaussDiagram 1} (h : IsOmega2Pair aPos aNeg D) :
    gaussArrowIndex (insert aPos (insert aNeg D)) aPos =
      gaussArrowIndex (insert aPos (insert aNeg D)) aNeg := by
  rw [isOmega2Pair_iff, Fin.eq_zero aPos.tailComp, Fin.eq_zero aPos.headComp] at h
  rcases h with ⟨hposN, hnegN, hposS, hnegS, _, _, _, _, hdisj, hav⟩
  have hnePN := ne_of_isPositive_true_false hposS hnegS; have hdisj' := hdisj rfl
  have hpair : arrowExitContrib aPos aNeg = arrowExitContrib aNeg aPos := by
    have := (disjointSegments_iff _ _ _ _).mp hdisj'
    rw [arrowExitContrib_def, arrowExitContrib_def,
      show aPos.signInt = 1 by simp [GaussArrow.signInt_def, hposS],
      show aNeg.signInt = -1 by simp [GaussArrow.signInt_def, hnegS],
      inCyclicArc_disjointSegments_self_endpoint hdisj',
      inCyclicArc_disjointSegments_other_endpoint hdisj',
      inCyclicArc_disjointSegments_self_endpoint hdisj'.swap_left.swap_right,
      inCyclicArc_disjointSegments_other_endpoint hdisj'.swap_left.swap_right]
    by_cases hlt1 : aPos.tailPos < aNeg.tailPos <;> by_cases hlt2 : aPos.headPos < aNeg.headPos <;>
      simp [hlt1, hlt2, show aNeg.tailPos < aPos.tailPos ↔ ¬aPos.tailPos < aNeg.tailPos by omega,
        show aNeg.headPos < aPos.headPos ↔ ¬aPos.headPos < aNeg.headPos by omega]
  rw [gaussArrowIndex_def, gaussArrowIndex_def, Finset.erase_insert (by simp [hnePN, hposN]),
    Finset.erase_insert_of_ne hnePN, Finset.erase_insert hnegN,
    Finset.sum_insert hnegN, Finset.sum_insert hposN, hpair]
  congr 1; exact Finset.sum_congr rfl fun b hb ↦
    arrowExitContrib_eq_of_disjointSegments_avoids hdisj' (hav b hb).1 (hav b hb).2

/-- Reidemeister II preserves `kauffmanOddWrithe`. -/
theorem kauffmanOddWrithe_insert_of_isOmega2Pair {aPos aNeg : GaussArrow 1}
    {D : GaussDiagram 1} (h : IsOmega2Pair aPos aNeg D) :
    kauffmanOddWrithe (insert aPos (insert aNeg D)) = kauffmanOddWrithe D := by
  rcases (isOmega2Pair_iff aPos aNeg D).mp h with ⟨hposN, hnegN, hposS, hnegS, _, _, _, _, _, _⟩
  rw [kauffmanOddWrithe_def, kauffmanOddWrithe_def,
    Finset.sum_insert (by simp [ne_of_isPositive_true_false hposS hnegS, hposN]),
    Finset.sum_insert hnegN, gaussArrowIndex_insert_of_isOmega2Pair_pair h,
    show aPos.signInt = 1 by simp [GaussArrow.signInt_def, hposS],
    show aNeg.signInt = -1 by simp [GaussArrow.signInt_def, hnegS],
    Finset.sum_congr rfl fun c hc ↦ by rw [gaussArrowIndex_insert_of_isOmega2Pair_mem h hc]]
  split_ifs <;> ring

/-- Reidemeister II preserves `henrichChengIndexPoly`. -/
theorem henrichChengIndexPoly_insert_of_isOmega2Pair {aPos aNeg : GaussArrow 1}
    {D : GaussDiagram 1} (h : IsOmega2Pair aPos aNeg D) :
    henrichChengIndexPoly (insert aPos (insert aNeg D)) = henrichChengIndexPoly D := by
  rcases (isOmega2Pair_iff aPos aNeg D).mp h with ⟨hposN, hnegN, hposS, hnegS, _, _, _, _, _, _⟩
  rw [henrichChengIndexPoly_def, henrichChengIndexPoly_def,
    Finset.sum_insert (by simp [ne_of_isPositive_true_false hposS hnegS, hposN]),
    Finset.sum_insert hnegN, gaussArrowIndex_insert_of_isOmega2Pair_pair h,
    show aPos.signInt = 1 by simp [GaussArrow.signInt_def, hposS],
    show aNeg.signInt = -1 by simp [GaussArrow.signInt_def, hnegS],
    Finset.sum_congr rfl fun c hc ↦ by rw [gaussArrowIndex_insert_of_isOmega2Pair_mem h hc]]
  ring

private lemma inCyclicArc_disjointSegments_third {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
    (h12 : DisjointSegments p₁ q₁ p₂ q₂) (h23 : DisjointSegments p₂ q₂ p₃ q₃)
    (h13 : DisjointSegments p₁ q₁ p₃ q₃) :
    inCyclicArc p₁ p₂ q₃ = inCyclicArc p₁ p₂ p₃ ∧
      inCyclicArc q₁ q₂ p₃ = inCyclicArc p₁ p₂ p₃ ∧
        inCyclicArc q₁ q₂ q₃ = inCyclicArc p₁ p₂ p₃ := by
  have h12' := h12; rw [disjointSegments_iff] at h12 h23 h13
  have hav (u v a b : ℕ) (h : max u v < min a b ∨ max a b < min u v) :
      u < min a b ∨ max a b < u := by rcases h with h | h <;> omega
  refine ⟨(avoidsSegment_inCyclicArc_eq (hav p₁ q₁ p₃ q₃ h13.2.2)
      (hav p₂ q₂ p₃ q₃ h23.2.2)).symm,
    (disjointSegments_avoids_inCyclicArc_eq h12' (hav p₃ q₃ p₁ q₁ h13.2.2.symm)
      (hav p₃ q₃ p₂ q₂ h23.2.2.symm)).symm, ?_⟩
  rw [← disjointSegments_avoids_inCyclicArc_eq h12' (hav q₃ p₃ p₁ q₁ (by rcases h13.2.2 with
    h | h <;> omega)) (hav q₃ p₃ p₂ q₂ (by rcases h23.2.2 with h | h <;> omega))]
  exact (avoidsSegment_inCyclicArc_eq (hav p₁ q₁ p₃ q₃ h13.2.2)
    (hav p₂ q₂ p₃ q₃ h23.2.2)).symm

private lemma inCyclicArc_diff_flip {a b : ℕ} (hab : a ≠ b) :
    (if decide (a < b) then (1 : ℤ) else 0) - (if decide (b < a) then (1 : ℤ) else 0) =
      segmentSign a b := by
  rw [segmentSign_def]; by_cases hlt : a < b <;>
    [simp [hlt, show ¬b < a by omega]; simp [hlt, show b < a by omega]]

private lemma omega3SignCoherent_cross {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (hcoh : Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃) :
    segmentSign p₂ q₂ * (if s₂₃ then (1 : ℤ) else -1) =
        segmentSign p₁ q₁ * (if s₁₃ then (1 : ℤ) else -1) ∧
      segmentSign p₁ q₁ * (if s₁₂ then (1 : ℤ) else -1) =
        segmentSign p₃ q₃ * (if s₂₃ then (1 : ℤ) else -1) ∧
      segmentSign p₂ q₂ * (if s₁₂ then (1 : ℤ) else -1) =
        segmentSign p₃ q₃ * (if s₁₃ then (1 : ℤ) else -1) := by
  have cancel (e a b : ℤ) (he : e * e = 1) (h : e * a = e * b) : a = b := by
    calc a = (e * e) * a := by rw [he, one_mul]
      _ = e * (e * b) := by rw [mul_assoc, h]
      _ = b := by rw [← mul_assoc, he, one_mul]
  have hsq (u v : ℕ) : segmentSign u v * segmentSign u v = 1 := by
    rw [segmentSign_def]; split_ifs <;> norm_num
  rcases hcoh with ⟨hc1, hc2⟩; simp only at hc1 hc2; have hc3 := hc1.trans hc2
  refine ⟨cancel _ _ _ (hsq p₃ q₃) ?_, cancel _ _ _ (hsq p₂ q₂) ?_,
    cancel _ _ _ (hsq p₁ q₁) ?_⟩ <;> linarith

private lemma omega3_moved_contrib {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ} {s₁₂ s₂₃ s₁₃ : Bool}
    (hp₁ : p₁ ≠ q₁) (hp₂ : p₂ ≠ q₂) (hp₃ : p₃ ≠ q₃)
    (h12 : DisjointSegments p₁ q₁ p₂ q₂) (h23 : DisjointSegments p₂ q₂ p₃ q₃)
    (h13 : DisjointSegments p₁ q₁ p₃ q₃)
    (hcoh : Omega3SignCoherent p₁ q₁ p₂ q₂ p₃ q₃ s₁₂ s₂₃ s₁₃) :
    let a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩
    let a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
    let a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩
    let a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
    let a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩
    let a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
    (arrowExitContrib a'₁₂ a'₂₃ + arrowExitContrib a'₁₂ a'₁₃ =
      arrowExitContrib a₁₂ a₂₃ + arrowExitContrib a₁₂ a₁₃) ∧
    (arrowExitContrib a'₂₃ a'₁₂ + arrowExitContrib a'₂₃ a'₁₃ =
      arrowExitContrib a₂₃ a₁₂ + arrowExitContrib a₂₃ a₁₃) ∧
    (arrowExitContrib a'₁₃ a'₁₂ + arrowExitContrib a'₁₃ a'₂₃ =
      arrowExitContrib a₁₃ a₁₂ + arrowExitContrib a₁₃ a₂₃) := by
  intro a₁₂ a₂₃ a₁₃ a'₁₂ a'₂₃ a'₁₃
  obtain ⟨hs1, hs2, hs3⟩ := omega3SignCoherent_cross hcoh
  have hsi (b : Bool) (u v : ℕ) : (⟨0, u, 0, v, b⟩ : GaussArrow 1).signInt =
      if b then (1 : ℤ) else -1 := by simp [GaussArrow.signInt_def]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ht1, ht2, ht3⟩ := inCyclicArc_disjointSegments_third h12 h23 h13
    simp only [arrowExitContrib_def, a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, hsi,
      inCyclicArc_disjointSegments_self_endpoint h12,
      inCyclicArc_disjointSegments_other_endpoint h12,
      inCyclicArc_disjointSegments_self_endpoint h12.swap_left.swap_right,
      inCyclicArc_disjointSegments_other_endpoint h12.swap_left.swap_right, ht1, ht2, ht3]
    linear_combination hs1 + (if s₂₃ then (1 : ℤ) else -1) * inCyclicArc_diff_flip hp₂ -
      (if s₁₃ then (1 : ℤ) else -1) * inCyclicArc_diff_flip hp₁
  · obtain ⟨ht1, ht2, ht3⟩ := inCyclicArc_disjointSegments_third
      h23.swap_left.swap_right h13.symm.swap_left h12.symm.swap_left
    simp only [arrowExitContrib_def, a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, hsi,
      inCyclicArc_disjointSegments_self_endpoint h23,
      inCyclicArc_disjointSegments_other_endpoint h23,
      inCyclicArc_disjointSegments_self_endpoint h23.swap_left.swap_right,
      inCyclicArc_disjointSegments_other_endpoint h23.swap_left.swap_right, ht1, ht2, ht3]
    linear_combination -hs3 - (if s₁₂ then (1 : ℤ) else -1) * inCyclicArc_diff_flip hp₂ +
      (if s₁₃ then (1 : ℤ) else -1) * inCyclicArc_diff_flip hp₃
  · obtain ⟨ht1, ht2, ht3⟩ :=
      inCyclicArc_disjointSegments_third h13.swap_right h23.symm.swap_left h12
    simp only [arrowExitContrib_def, a₁₂, a₂₃, a₁₃, a'₁₂, a'₂₃, a'₁₃, hsi,
      inCyclicArc_disjointSegments_self_endpoint h13.swap_right,
      inCyclicArc_disjointSegments_other_endpoint h13.swap_right,
      inCyclicArc_disjointSegments_self_endpoint h13.swap_left,
      inCyclicArc_disjointSegments_other_endpoint h13.swap_left, ht1, ht2, ht3]
    linear_combination hs2 + (if s₁₂ then (1 : ℤ) else -1) * inCyclicArc_diff_flip hp₁ -
      (if s₂₃ then (1 : ℤ) else -1) * inCyclicArc_diff_flip hp₃

private lemma notMem_insert1 {α : Type*} [DecidableEq α] {x y : α} {s : Finset α}
    (hxy : x ≠ y) (hx : x ∉ s) : x ∉ insert y s :=
  fun hm ↦ (Finset.mem_insert.mp hm).elim hxy hx

private lemma notMem_insert2 {α : Type*} [DecidableEq α] {x y z : α} {s : Finset α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hx : x ∉ s) : x ∉ insert y (insert z s) :=
  notMem_insert1 hxy (notMem_insert1 hxz hx)

private lemma sum_erase_insert3 {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a₁ a₂ a₃ y : α} {D₀ : Finset α} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h1 : a₁ ∉ D₀) (h2 : a₂ ∉ D₀) (h3 : a₃ ∉ D₀) (hy : y ∈ D₀) (F : α → M) :
    ∑ x ∈ (insert a₁ (insert a₂ (insert a₃ D₀))).erase y, F x =
      F a₁ + F a₂ + F a₃ + ∑ x ∈ D₀.erase y, F x := by
  rw [Finset.erase_insert_of_ne (by rintro rfl; exact h1 hy),
    Finset.erase_insert_of_ne (by rintro rfl; exact h2 hy),
    Finset.erase_insert_of_ne (by rintro rfl; exact h3 hy),
    Finset.sum_insert (notMem_insert2 h12 h13 fun hm ↦ h1 (Finset.mem_of_mem_erase hm)),
    Finset.sum_insert (notMem_insert1 h23 fun hm ↦ h2 (Finset.mem_of_mem_erase hm)),
    Finset.sum_insert fun hm ↦ h3 (Finset.mem_of_mem_erase hm), ← add_assoc, ← add_assoc]

private lemma disjointSegments_ne {u₁ v₁ u₂ v₂ : ℕ} (hd : DisjointSegments u₁ v₁ u₂ v₂) :
    u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ := by
  rw [disjointSegments_iff] at hd; rcases hd.2.2 with _ | _ <;> exact ⟨by omega, by omega, by omega,
    by omega⟩

private lemma gaussArrowIndex_insert3 (x y z : GaussArrow 1) (D₀ : GaussDiagram 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∉ D₀) (hy : y ∉ D₀) (hz : z ∉ D₀) :
    gaussArrowIndex (insert x (insert y (insert z D₀))) x =
      (arrowExitContrib x y + arrowExitContrib x z) + ∑ b ∈ D₀, arrowExitContrib x b := by
  rw [gaussArrowIndex_def, Finset.erase_insert (notMem_insert2 hxy hxz hx),
    Finset.sum_insert (notMem_insert1 hyz hy), Finset.sum_insert hz, add_assoc]

/-- In an `omega3` move, `kauffmanOddWrithe` and `henrichChengIndexPoly` are preserved. -/
theorem gaussArrowIndex_of_isOmega3Move {D D' : GaussDiagram 1} (h : IsOmega3Move D D') :
    kauffmanOddWrithe D = kauffmanOddWrithe D' ∧
      henrichChengIndexPoly D = henrichChengIndexPoly D' := by
  rcases h with ⟨D₀, c₁, c₂, c₃, p₁, q₁, p₂, q₂, p₃, q₃, s₁₂, s₂₃, s₁₃,
    rfl, rfl, ha12, ha23, ha13, hap12, hap23, hap13,
    hp1, hp2, hp3, h12, h23, h13, hcoh, hav⟩
  obtain rfl : c₁ = 0 := Fin.eq_zero _; obtain rfl : c₂ = 0 := Fin.eq_zero _
  obtain rfl : c₃ = 0 := Fin.eq_zero _
  have h12' := h12 rfl; have h23' := h23 rfl; have h13' := h13 rfl
  set a₁₂ : GaussArrow 1 := ⟨0, p₁, 0, p₂, s₁₂⟩; set a₂₃ : GaussArrow 1 := ⟨0, q₂, 0, q₃, s₂₃⟩
  set a₁₃ : GaussArrow 1 := ⟨0, q₁, 0, p₃, s₁₃⟩; set a'₁₂ : GaussArrow 1 := ⟨0, q₁, 0, q₂, s₁₂⟩
  set a'₂₃ : GaussArrow 1 := ⟨0, p₂, 0, p₃, s₂₃⟩; set a'₁₃ : GaussArrow 1 := ⟨0, p₁, 0, q₃, s₁₃⟩
  have hne {u₁ v₁ u₂ v₂ : ℕ} {b₁ b₂ : Bool} (h : u₁ ≠ u₂) :
      (⟨0, u₁, 0, v₁, b₁⟩ : GaussArrow 1) ≠ ⟨0, u₂, 0, v₂, b₂⟩ :=
    fun e ↦ h (congrArg GaussArrow.tailPos e)
  obtain ⟨hd12_1, hd12_2, hd12_3, hd12_4⟩ := disjointSegments_ne h12'
  have hd1 : a₁₂ ≠ a₂₃ := hne hd12_2; have hd2 : a₁₂ ≠ a₁₃ := hne hp1
  have hd3 : a₂₃ ≠ a₁₃ := hne hd12_4.symm; have hdp1 : a'₁₂ ≠ a'₂₃ := hne hd12_3
  have hdp2 : a'₁₂ ≠ a'₁₃ := hne hp1.symm; have hdp3 : a'₂₃ ≠ a'₁₃ := hne hd12_1.symm
  have hmem : ∀ c ∈ D₀, gaussArrowIndex (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀))) c =
      gaussArrowIndex (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))) c := fun c hc ↦ by
    rw [gaussArrowIndex_def, gaussArrowIndex_def,
      sum_erase_insert3 hdp1 hdp2 hdp3 hap12 hap23 hap13 hc,
      sum_erase_insert3 hd1 hd2 hd3 ha12 ha23 ha13 hc]
    obtain ⟨hav1, hav2, hav3⟩ := hav c hc
    obtain ⟨ht1, hh1⟩ := avoidsSegment_pos hav1; obtain ⟨ht2, hh2⟩ := avoidsSegment_pos hav2
    obtain ⟨ht3, hh3⟩ := avoidsSegment_pos hav3
    dsimp only [a'₁₂, a₁₂, a'₂₃, a₂₃, a'₁₃, a₁₃]
    simp only [arrowExitContrib_def, GaussArrow.signInt_def]
    rw [avoidsSegment_inCyclicArc_eq ht1 hh1, avoidsSegment_inCyclicArc_eq ht2 hh2,
      avoidsSegment_inCyclicArc_eq ht3 hh3]
  obtain ⟨hp12, hp23, hp13⟩ :=
    omega3_moved_contrib (s₁₂ := s₁₂) (s₂₃ := s₂₃) (s₁₃ := s₁₃) hp1 hp2 hp3 h12' h23' h13' hcoh
  have h12eq : gaussArrowIndex (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀))) a'₁₂ =
      gaussArrowIndex (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))) a₁₂ := by
    rw [gaussArrowIndex_insert3 a'₁₂ a'₂₃ a'₁₃ D₀ hdp1 hdp2 hdp3 hap12 hap23 hap13,
      gaussArrowIndex_insert3 a₁₂ a₂₃ a₁₃ D₀ hd1 hd2 hd3 ha12 ha23 ha13, hp12]
    congr 1; exact Finset.sum_congr rfl fun b hb ↦ (arrowExitContrib_eq_of_disjointSegments_avoids
      h12' (hav b hb).1 (hav b hb).2.1).symm
  have h23eq : gaussArrowIndex (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀))) a'₂₃ =
      gaussArrowIndex (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))) a₂₃ := by
    rw [Finset.insert_comm a'₁₂ a'₂₃, Finset.insert_comm a₁₂ a₂₃,
      gaussArrowIndex_insert3 a'₂₃ a'₁₂ a'₁₃ D₀ hdp1.symm hdp3 hdp2 hap23 hap12 hap13,
      gaussArrowIndex_insert3 a₂₃ a₁₂ a₁₃ D₀ hd1.symm hd3 hd2 ha23 ha12 ha13, hp23]
    congr 1; exact Finset.sum_congr rfl fun b hb ↦ (arrowExitContrib_eq_of_disjointSegments_avoids
      h23'.swap_left.swap_right (hav b hb).2.1.swap (hav b hb).2.2.swap).symm
  have h13eq : gaussArrowIndex (insert a'₁₂ (insert a'₂₃ (insert a'₁₃ D₀))) a'₁₃ =
      gaussArrowIndex (insert a₁₂ (insert a₂₃ (insert a₁₃ D₀))) a₁₃ := by
    rw [Finset.insert_comm a'₂₃ a'₁₃, Finset.insert_comm a'₁₂ a'₁₃, Finset.insert_comm a₂₃ a₁₃,
      Finset.insert_comm a₁₂ a₁₃,
      gaussArrowIndex_insert3 a'₁₃ a'₁₂ a'₂₃ D₀ hdp2.symm hdp3.symm hdp1 hap13 hap12 hap23,
      gaussArrowIndex_insert3 a₁₃ a₁₂ a₂₃ D₀ hd2.symm hd3.symm hd1 ha13 ha12 ha23, hp13]
    congr 1; exact Finset.sum_congr rfl fun b hb ↦ (arrowExitContrib_eq_of_disjointSegments_avoids
      h13'.swap_left (hav b hb).1.swap (hav b hb).2.2).symm
  have hs12 : a'₁₂.signInt = a₁₂.signInt := by simp [a'₁₂, a₁₂, GaussArrow.signInt_def]
  have hs23 : a'₂₃.signInt = a₂₃.signInt := by simp [a'₂₃, a₂₃, GaussArrow.signInt_def]
  have hs13 : a'₁₃.signInt = a₁₃.signInt := by simp [a'₁₃, a₁₃, GaussArrow.signInt_def]
  have h01 := notMem_insert2 hd1 hd2 ha12; have h02 := notMem_insert1 hd3 ha23
  have hp01 := notMem_insert2 hdp1 hdp2 hap12; have hp02 := notMem_insert1 hdp3 hap23
  constructor
  · rw [kauffmanOddWrithe_def, kauffmanOddWrithe_def, Finset.sum_insert h01,
      Finset.sum_insert h02, Finset.sum_insert ha13, Finset.sum_insert hp01,
      Finset.sum_insert hp02, Finset.sum_insert hap13, h12eq, h23eq, h13eq, hs12, hs23, hs13]
    congr 3; exact Finset.sum_congr rfl fun c hc ↦ by rw [hmem c hc]
  · rw [henrichChengIndexPoly_def, henrichChengIndexPoly_def, Finset.sum_insert h01,
      Finset.sum_insert h02, Finset.sum_insert ha13, Finset.sum_insert hp01,
      Finset.sum_insert hp02, Finset.sum_insert hap13, h12eq, h23eq, h13eq, hs12, hs23, hs13]
    congr 3; exact Finset.sum_congr rfl fun c hc ↦ by rw [hmem c hc]

private lemma kauffmanOddWrithe_and_poly_of_gaussReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : GaussReidemeisterEquiv D D') :
    kauffmanOddWrithe D = kauffmanOddWrithe D' ∧
      henrichChengIndexPoly D = henrichChengIndexPoly D' := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  | omega1 h1 => exact ⟨(kauffmanOddWrithe_insert_of_isIsolatedArrow h1).symm,
      (henrichChengIndexPoly_insert_of_isIsolatedArrow h1).symm⟩
  | omega2 h2 => exact ⟨(kauffmanOddWrithe_insert_of_isOmega2Pair h2).symm,
      (henrichChengIndexPoly_insert_of_isOmega2Pair h2).symm⟩
  | omega3 h3 => exact gaussArrowIndex_of_isOmega3Move h3
  | @reparam _ _ hf => exact ⟨(kauffmanOddWrithe_reparamDiagram (hf 0) _).symm,
      (henrichChengIndexPoly_reparamDiagram (hf 0) _).symm⟩

/-- Joint virtual and classical Reidemeister invariance of Kauffman's odd writhe and the
Henrich–Cheng–Gao–Miyazawa affine index polynomial under `ClosedCircleReidemeisterEquiv`. -/
theorem kauffmanOddWrithe_virtualReidemeister_invar {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') :
    kauffmanOddWrithe D = kauffmanOddWrithe D' ∧
      henrichChengIndexPoly D = henrichChengIndexPoly D' := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  | ofBased hb => exact kauffmanOddWrithe_and_poly_of_gaussReidemeisterEquiv hb
  | cyclicShift hadm => exact ⟨(kauffmanOddWrithe_cyclicBasepointShift hadm).symm,
      (henrichChengIndexPoly_cyclicBasepointShift hadm).symm⟩

/-- Invariance of `kauffmanOddWrithe` under `ClosedCircleReidemeisterEquiv`. -/
theorem kauffmanOddWrithe_eq_of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') : kauffmanOddWrithe D = kauffmanOddWrithe D' :=
  (kauffmanOddWrithe_virtualReidemeister_invar h).1

/-- Invariance of `henrichChengIndexPoly` under `ClosedCircleReidemeisterEquiv`. -/
theorem henrichChengIndexPoly_eq_of_closedCircleReidemeisterEquiv {D D' : GaussDiagram 1}
    (h : ClosedCircleReidemeisterEquiv D D') :
    henrichChengIndexPoly D = henrichChengIndexPoly D' :=
  (kauffmanOddWrithe_virtualReidemeister_invar h).2

/-!
## 3. Classical Vanishing via Planar Face Potential and Mirror Obstruction
-/

private noncomputable def leftFace {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n)
    (i : Fin (2 * n)) : G.toOrientedPDCode.toPDCode.Face :=
  G.toOrientedPDCode.toPDCode.face (TauCeti.visitHalfEdgeEquiv n (i, true))

private noncomputable def rightFace {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n)
    (i : Fin (2 * n)) : G.toOrientedPDCode.toPDCode.Face :=
  G.toOrientedPDCode.toPDCode.face (TauCeti.visitHalfEdgeEquiv n (finRotate (2 * n) i, false))

private lemma visitDataEquiv_symm_spec {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n)
    (c : Fin n) (b : Bool) :
    G.visit (G.visitDataEquiv.symm (c, b)) = c ∧ G.over (G.visitDataEquiv.symm (c, b)) = b := by
  simpa [G.visitDataEquiv_apply] using G.visitDataEquiv.apply_symm_apply (c, b)

private lemma crossingVisit_eq {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n)
    (c : Fin n) (slot : Fin 4) :
    G.crossingVisit c slot = G.visitDataEquiv.symm (c, decide (slot = 0 ∨ slot = 2)) := by
  apply G.visitDataEquiv.injective
  rw [G.visitDataEquiv_apply, G.visit_crossingVisit, G.over_crossingVisit, Equiv.apply_symm_apply]

private lemma face_edgePair_true {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n)
    (k : Fin (2 * n)) :
    G.toOrientedPDCode.toPDCode.face
        (G.toOrientedPDCode.toPDCode.edgePair.val (TauCeti.visitHalfEdgeEquiv n (k, true))) =
      rightFace G k := by
  rw [G.toOrientedPDCode_edgePair_visitHalfEdge]; rfl

private lemma face_edgePair_false {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n)
    (k : Fin (2 * n)) :
    G.toOrientedPDCode.toPDCode.face
        (G.toOrientedPDCode.toPDCode.edgePair.val (TauCeti.visitHalfEdgeEquiv n (k, false))) =
      leftFace G ((finRotate (2 * n)).symm k) := by
  rw [G.toOrientedPDCode_edgePair_visitHalfEdge]; rfl

private lemma crossing_face_relations {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n) (c : Fin n) :
    let i := G.visitDataEquiv.symm (c, true); let j := G.visitDataEquiv.symm (c, false)
    let ri := (finRotate (2 * n)).symm i; let rj := (finRotate (2 * n)).symm j
    (G.sign c = 1 → rightFace G ri = leftFace G rj ∧ rightFace G rj = rightFace G i ∧
      leftFace G i = rightFace G j ∧ leftFace G j = leftFace G ri) ∧
    (G.sign c = -1 → rightFace G ri = rightFace G j ∧ leftFace G j = rightFace G i ∧
      leftFace G i = leftFace G rj ∧ rightFace G rj = leftFace G ri) := by
  let P := G.toOrientedPDCode.toPDCode
  have hslot (slot : Fin 4) :
      P.face (TauCeti.visitHalfEdgeEquiv n (G.crossingVisit c slot, G.crossingOutgoing c slot)) =
        P.face (P.edgePair.val (TauCeti.visitHalfEdgeEquiv n
          (G.crossingVisit c (slot + 1), G.crossingOutgoing c (slot + 1)))) := by
    have hc (s : Fin 4) : P.crossing c s =
        TauCeti.visitHalfEdgeEquiv n (G.crossingVisit c s, G.crossingOutgoing c s) :=
      (TauCeti.PDCode.crossing_apply P c s).trans (G.toOrientedPDCode_crossing c s)
    rw [← hc slot, ← hc (slot + 1), TauCeti.PDCode.crossing_apply P c slot,
      ← TauCeti.PDCode.crossingRotation_crossing P c slot,
      ← TauCeti.PDCode.facePerm_apply, TauCeti.PDCode.face_facePerm]
  have hrf (k : Fin (2 * n)) : P.face (TauCeti.visitHalfEdgeEquiv n (k, false)) =
      rightFace G ((finRotate (2 * n)).symm k) := by
    dsimp [rightFace, P]; rw [Equiv.apply_symm_apply]
  have h0 := hslot 0; have h1 := hslot 1; have h2 := hslot 2; have h3 := hslot 3
  simp only [crossingVisit_eq, G.crossingOutgoing_def] at h0 h1 h2 h3
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · simp only [hs, ↓reduceIte, decide_true, decide_false, or_self, or_true, true_or,
      Fin.reduceAdd, Fin.reduceEq] at h0 h1 h2 h3
    rw [face_edgePair_false] at h0 h3; rw [face_edgePair_true] at h1 h2; rw [hrf] at h0 h1
    exact ⟨h0, h1, h2, h3⟩
  · have hne : G.sign c ≠ 1 := by rw [hs]; decide
    simp only [hne, ↓reduceIte, decide_true, decide_false, or_self, or_true, true_or,
      Fin.reduceAdd, Fin.reduceEq] at h0 h1 h2 h3
    rw [face_edgePair_true] at h0 h1; rw [face_edgePair_false] at h2 h3; rw [hrf] at h0 h3
    exact ⟨h0, h1, h2, h3⟩

private lemma face_const_of_leftFace_eq_rightFace {n : ℕ} (hn : 0 < n)
    {G : TauCeti.BasedOrientedGaussCode n} {β : Type*}
    {φ : G.toOrientedPDCode.toPDCode.Face → β}
    (hφ : ∀ k : Fin (2 * n), φ (leftFace G k) = φ (rightFace G k))
    (f₁ f₂ : G.toOrientedPDCode.toPDCode.Face) : φ f₁ = φ f₂ := by
  let P := G.toOrientedPDCode.toPDCode; have : NeZero (2 * n) := ⟨by omega⟩
  have hedge (x : Fin (4 * n)) : φ (P.face (P.edgePair.val x)) = φ (P.face x) := by
    obtain ⟨⟨k, b⟩, rfl⟩ := (TauCeti.visitHalfEdgeEquiv n).surjective x
    cases b
    · rw [face_edgePair_false]; have h := hφ ((finRotate (2 * n)).symm k)
      dsimp [leftFace, rightFace] at h ⊢; rw [Equiv.apply_symm_apply] at h; exact h
    · rw [face_edgePair_true]; exact (hφ k).symm
  have hepinv (x : Fin (4 * n)) : P.edgePair.val (P.edgePair.val x) = x := by
    obtain ⟨⟨k, b⟩, rfl⟩ := (TauCeti.visitHalfEdgeEquiv n).surjective x
    change G.toOrientedPDCode.edgePair.val (G.toOrientedPDCode.edgePair.val _) = _
    cases b <;> simp [G.toOrientedPDCode_edgePair_visitHalfEdge]
  have hrot (x : Fin (4 * n)) : φ (P.face (P.crossingRotation x)) = φ (P.face x) := by
    rw [← hepinv (P.crossingRotation x), hedge, ← TauCeti.PDCode.facePerm_apply,
      TauCeti.PDCode.face_facePerm]
  obtain ⟨h₁, rfl⟩ := P.face_surjective f₁; obtain ⟨h₂, rfl⟩ := P.face_surjective f₂
  have hconn := TauCeti.PermutationTriple.isConnected_iff.mp
    (G.isConnected_toPermutationTriple_toOrientedPDCode hn)
  have : MulAction.IsPretransitive P.toPermutationTriple.monodromyGroup (Fin (4 * n)) := hconn.2
  obtain ⟨⟨g, hg⟩, hgh⟩ := MulAction.exists_smul_eq P.toPermutationTriple.monodromyGroup h₁ h₂
  rw [← show g h₁ = h₂ from hgh]
  exact (P.toPermutationTriple.apply_eq_of_mem_monodromyGroup (f := fun x ↦ φ (P.face x))
    (fun x ↦ by rw [P.toPermutationTriple_σ0]; exact hrot x)
    (fun x ↦ by rw [P.toPermutationTriple_σ1]; exact hedge x) hg h₁).symm

private lemma finRotate_apply_val {m : ℕ} (hm : 0 < m) (x : Fin m) :
    ((finRotate m) x).val = (x.val + 1) % m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · rw [show finRotate (k + 1) (Fin.last k) = 0 by
      rw [← Fin.finRotate_symm_zero (m := k), Equiv.apply_symm_apply]]; simp
  · rw [Fin.finRotate_castSucc, Fin.val_succ, Fin.val_castSucc]
    exact (Nat.mod_eq_of_lt j.succ.isLt).symm

private lemma prefixSum_sub_finRotate_symm {m : ℕ} (hm : 0 < m) (z : Fin m → ℚ)
    (hz : ∑ j : Fin m, z j = 0) (v : Fin m) :
    (∑ j : Fin m, if j.val ≤ v.val then z j else 0) -
      (∑ j : Fin m, if j.val ≤ ((finRotate m).symm v).val then z j else 0) = z v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine Fin.cases ?_ (fun u ↦ ?_) v
  · have h1 : (∑ j : Fin (k + 1), if j.val ≤ (0 : Fin (k + 1)).val then z j else 0) = z 0 := by
      rw [Finset.sum_congr rfl fun j _ ↦ show (if j.val ≤ (0 : Fin (k + 1)).val then z j else 0) =
          (if j = 0 then z j else 0) by
        simp only [show j.val ≤ (0 : Fin (k + 1)).val ↔ j = 0 from
          ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by simp [h]⟩]]; simp
    have h2 : (∑ j : Fin (k + 1),
        if j.val ≤ ((finRotate (k + 1)).symm 0).val then z j else 0) = 0 := by
      rw [Fin.finRotate_symm_zero]
      exact (Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun hn ↦
        absurd (Nat.le_of_lt_succ j.isLt) hn).trans hz
    rw [h1, h2, sub_zero]
  · have hs : (finRotate (k + 1)).symm u.succ = u.castSucc := by
      rw [← Fin.finRotate_castSucc, Equiv.symm_apply_apply]
    rw [hs, sub_eq_iff_eq_add,
      show z u.succ = ∑ j : Fin (k + 1), if j = u.succ then z j else 0 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = u.succ
    · subst hj; simp [Fin.val_succ, Fin.val_castSucc, show ¬u.val + 1 ≤ u.val by omega]
    · have hne : j.val ≠ u.val + 1 := Fin.val_ne_of_ne hj
      by_cases hle : j.val ≤ u.val <;> simp only [hj, ↓reduceIte, zero_add, Fin.val_succ,
        Fin.val_castSucc, hle, show j.val ≤ u.val + 1 ↔ j.val ≤ u.val by omega]

private lemma exists_facePotential_of_isPlanar {n : ℕ} (hn : 0 < n)
    {G : TauCeti.BasedOrientedGaussCode n} (hG : G.IsPlanar) :
    ∃ lam : G.toOrientedPDCode.toPDCode.Face → ℤ,
      ∀ k : Fin (2 * n), lam (leftFace G k) - lam (rightFace G k) = 1 := by
  let P := G.toOrientedPDCode.toPDCode
  let d0 : (P.Face → ℚ) →ₗ[ℚ] (Fin (2 * n) → ℚ) :=
    { toFun := fun φ k ↦ φ (leftFace G k) - φ (rightFace G k)
      map_add' := fun _ _ ↦ by ext k; simp; ring
      map_smul' := fun _ _ ↦ by ext k; simp; ring }
  let d1 : (Fin (2 * n) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun α c ↦ α (G.visitDataEquiv.symm (c, true)) +
        α (G.visitDataEquiv.symm (c, false)) -
        α ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (c, true))) -
        α ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (c, false)))
      map_add' := fun _ _ ↦ by ext c; simp; ring
      map_smul' := fun _ _ ↦ by ext c; simp; ring }
  let sumMap : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun y ↦ ∑ c : Fin n, y c, map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  let f₀ : P.Face := P.face ⟨0, Nat.mul_pos (by decide) hn⟩
  let e0 : LinearMap.ker d0 ≃ₗ[ℚ] ℚ :=
    { toFun := fun φ ↦ φ.1 f₀
      invFun := fun q ↦ ⟨fun _ ↦ q, LinearMap.mem_ker.mpr (by ext k; simp [d0])⟩
      left_inv := fun φ ↦ Subtype.ext (funext fun f ↦ (face_const_of_leftFace_eq_rightFace hn
        (fun k ↦ sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp φ.2) k)) f f₀).symm)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcardF : Fintype.card P.Face = n + 2 :=
    (TauCeti.PDCode.card_face_eq_faceCount P).trans ((G.isPlanar_iff_faceCount_eq hn).mp hG)
  have hrn0 := LinearMap.finrank_range_add_finrank_ker d0
  rw [Module.finrank_fintype_fun_eq_card ℚ, hcardF,
    e0.finrank_eq.trans (Module.finrank_self ℚ)] at hrn0
  have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨φ, rfl⟩; rw [LinearMap.mem_ker]; ext c
    rcases Int.units_eq_one_or (G.sign c) with hs | hs
    · obtain ⟨h0, h1, h2, h3⟩ := (crossing_face_relations G c).1 hs
      simp only [d0, d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]; rw [h0, h1, h2, h3]; ring
    · obtain ⟨h0, h1, h2, h3⟩ := (crossing_face_relations G c).2 hs
      simp only [d0, d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]; rw [h0, h1, h2, h3]; ring
  have hsum_split (g : Fin (2 * n) → ℚ) : (∑ c : Fin n, (g (G.visitDataEquiv.symm (c, true)) +
      g (G.visitDataEquiv.symm (c, false)))) = ∑ v : Fin (2 * n), g v := by
    rw [← Equiv.sum_comp G.visitDataEquiv.symm g, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [add_comm]
  have hrange1_le : LinearMap.range d1 ≤ LinearMap.ker sumMap := by
    rintro _ ⟨α, rfl⟩; rw [LinearMap.mem_ker]
    simp only [sumMap, d1, LinearMap.coe_mk, AddHom.coe_mk, sub_sub, Finset.sum_sub_distrib,
      hsum_split α, hsum_split (fun v ↦ α ((finRotate (2 * n)).symm v)),
      Equiv.sum_comp (finRotate (2 * n)).symm α, sub_self]
  have hker_sum_le : LinearMap.ker sumMap ≤ LinearMap.range d1 := by
    intro y hy; rw [LinearMap.mem_ker] at hy
    let z : Fin (2 * n) → ℚ := fun v ↦ if G.over v then y (G.visit v) else 0
    have hzsum : ∑ v : Fin (2 * n), z v = 0 := by
      rw [← hsum_split z, ← show (∑ c : Fin n, y c) = 0 from hy]
      exact Finset.sum_congr rfl fun c _ ↦ by
        have hvt := visitDataEquiv_symm_spec G c true
        have hvf := visitDataEquiv_symm_spec G c false
        simp [z, hvt.1, hvt.2, hvf.2]
    let α : Fin (2 * n) → ℚ := fun v ↦ ∑ j : Fin (2 * n), if j.val ≤ v.val then z j else 0
    refine ⟨α, by
      ext c; simp only [d1, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show α (G.visitDataEquiv.symm (c, true)) + α (G.visitDataEquiv.symm (c, false)) -
          α ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (c, true))) -
          α ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (c, false))) =
          (α (G.visitDataEquiv.symm (c, true)) -
            α ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (c, true)))) +
          (α (G.visitDataEquiv.symm (c, false)) -
            α ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (c, false)))) by ring,
        prefixSum_sub_finRotate_symm (by omega) z hzsum,
        prefixSum_sub_finRotate_symm (by omega) z hzsum]
      have hvt := visitDataEquiv_symm_spec G c true; have hvf := visitDataEquiv_symm_spec G c false
      simp [z, hvt.1, hvt.2, hvf.2]⟩
  let esum : LinearMap.range sumMap ≃ₗ[ℚ] ℚ :=
    { toFun := fun q ↦ q.1, invFun := fun q ↦ ⟨q, Pi.single ⟨0, hn⟩ q, by simp [sumMap]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrn_sum := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [esum.finrank_eq.trans (Module.finrank_self ℚ), Module.finrank_fintype_fun_eq_card ℚ,
    Fintype.card_fin] at hrn_sum
  have hrn1 := LinearMap.finrank_range_add_finrank_ker d1
  rw [le_antisymm hrange1_le hker_sum_le, Module.finrank_fintype_fun_eq_card ℚ,
    Fintype.card_fin] at hrn1
  have h1mem : (fun _ : Fin (2 * n) ↦ (1 : ℚ)) ∈ LinearMap.range d0 := by
    rw [Submodule.eq_of_le_of_finrank_le hle (by omega), LinearMap.mem_ker]; ext c; simp [d1]
  rcases h1mem with ⟨φ, hφ⟩
  refine ⟨fun f ↦ Int.floor (φ f), fun k ↦ ?_⟩
  have hfk : φ (leftFace G k) - φ (rightFace G k) = 1 := congrFun hφ k
  dsimp only; rw [show φ (leftFace G k) = φ (rightFace G k) + 1 by linarith, Int.floor_add_one]
  ring

private lemma sum_inCyclicArc_sub_finRotate_symm {m : ℕ} (hm : 0 < m) (f : Fin m → ℤ)
    (i j : Fin m) (hij : i ≠ j) :
    ∑ v : Fin m, (if inCyclicArc i.val j.val v.val then f v - f ((finRotate m).symm v) else 0) =
      f ((finRotate m).symm j) - f i := by
  let Δ : Fin m → ℤ := fun v ↦ f v - f ((finRotate m).symm v)
  have hsymm (k : ℕ) (hk : k + 1 < m) : (finRotate m).symm ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
    rw [Equiv.symm_apply_eq]; ext; rw [finRotate_apply_val hm]; simp [Nat.mod_eq_of_lt hk]
  have hlin (a b : ℕ) (ha : a < b) (hb : b < m) :
      ∑ v : Fin m, (if a < v.val ∧ v.val < b then Δ v else 0) =
        f ((finRotate m).symm ⟨b, hb⟩) - f ⟨a, by omega⟩ := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hab : a = b
      · subst hab; simp only [hsymm a hb, sub_self]
        exact Finset.sum_eq_zero fun v _ ↦ by rw [ite_eq_right_iff]; intro h; omega
      · have hsplit (v : Fin m) : (if a < v.val ∧ v.val < b + 1 then Δ v else 0) =
            (if a < v.val ∧ v.val < b then Δ v else 0) +
              (if v = ⟨b, by omega⟩ then Δ v else 0) := by
          by_cases hv : v = ⟨b, by omega⟩
          · subst hv; simp [show a < b by omega]
          · have hne : v.val ≠ b := Fin.val_ne_of_ne hv
            simp only [hv, ↓reduceIte, add_zero]; split_ifs <;> omega
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [ih (by omega) (by omega), hsymm b hb]; dsimp [Δ]; ring
  by_cases hlt : i.val < j.val
  · simpa [inCyclicArc_lt hlt, Δ] using hlin i.val j.val hlt j.isLt
  · have hgt : j.val < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij).symm
    have hzero : ∑ v : Fin m, Δ v = 0 := by
      simp only [Δ, Finset.sum_sub_distrib, Equiv.sum_comp (finRotate m).symm f, sub_self]
    have hcomp (v : Fin m) : (if inCyclicArc i.val j.val v.val then Δ v else 0) +
        (if j.val < v.val ∧ v.val < i.val then Δ v else 0) +
        (if v = i then Δ v else 0) + (if v = j then Δ v else 0) = Δ v := by
      rw [inCyclicArc_ge hgt.le]
      by_cases hvi : v = i <;> by_cases hvj : v = j
      · exact absurd (hvi.symm.trans hvj) hij
      · subst v; simp [hij, hgt.not_gt]
      · subst v; simp [hij.symm, hgt.not_gt]
      · have hi' : v.val ≠ i.val := Fin.val_ne_of_ne hvi
        have hj' : v.val ≠ j.val := Fin.val_ne_of_ne hvj
        simp only [hvi, hvj, ↓reduceIte, add_zero, decide_eq_true_eq]; split_ifs <;> omega
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ ↦ hcomp v)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hzero]
      at hsum
    rw [hlin j.val i.val hgt i.isLt] at hsum; dsimp [Δ] at hsum ⊢; linarith

private lemma crossing_potential_diff {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n)
    (lam : G.toOrientedPDCode.toPDCode.Face → ℤ)
    (hlam : ∀ k : Fin (2 * n), lam (leftFace G k) - lam (rightFace G k) = 1) (d : Fin n) :
    let pot : Fin (2 * n) → ℤ := fun v ↦ lam (leftFace G v)
    (pot (G.visitDataEquiv.symm (d, true)) -
        pot ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (d, true))) = -((G.sign d : ℤˣ) : ℤ)) ∧
    (pot (G.visitDataEquiv.symm (d, false)) -
        pot ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (d, false))) = ((G.sign d : ℤˣ) : ℤ)) ∧
    pot ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (d, false))) =
      pot (G.visitDataEquiv.symm (d, true)) := by
  dsimp only
  have := hlam (G.visitDataEquiv.symm (d, true)); have := hlam (G.visitDataEquiv.symm (d, false))
  have := hlam ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (d, true)))
  have := hlam ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (d, false)))
  rcases Int.units_eq_one_or (G.sign d) with hs | hs
  · obtain ⟨h0, h1, h2, h3⟩ := (crossing_face_relations G d).1 hs
    have := congrArg lam h0; have := congrArg lam h1
    have := congrArg lam h2; have := congrArg lam h3; rw [hs, Units.val_one]; omega
  · obtain ⟨h0, h1, h2, h3⟩ := (crossing_face_relations G d).2 hs
    have := congrArg lam h0; have := congrArg lam h1
    have := congrArg lam h2; have := congrArg lam h3; rw [hs, Units.val_neg, Units.val_one]; omega

private lemma sum_arrowExitContrib_eq_neg_sum_pot {n : ℕ}
    (G : TauCeti.BasedOrientedGaussCode n) (pot : Fin (2 * n) → ℤ)
    (hcross : ∀ d : Fin n,
      (pot (G.visitDataEquiv.symm (d, true)) -
          pot ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (d, true))) =
            -((G.sign d : ℤˣ) : ℤ)) ∧
      (pot (G.visitDataEquiv.symm (d, false)) -
          pot ((finRotate (2 * n)).symm (G.visitDataEquiv.symm (d, false))) =
            ((G.sign d : ℤˣ) : ℤ))) (k : Fin n) :
    let i := G.visitDataEquiv.symm (k, true); let j := G.visitDataEquiv.symm (k, false)
    gaussArrowIndex (ofBasedOrientedGaussCode G) ⟨0, i.val, 0, j.val, decide (G.sign k = 1)⟩ =
      -∑ v : Fin (2 * n), (if inCyclicArc i.val j.val v.val then pot v -
        pot ((finRotate (2 * n)).symm v) else 0) := by
  intro i j
  let arrowOf : Fin n → GaussArrow 1 := fun d ↦
    ⟨0, (G.visitDataEquiv.symm (d, true)).val, 0, (G.visitDataEquiv.symm (d, false)).val,
      decide (G.sign d = 1)⟩
  have harrow_inj : Function.Injective arrowOf := fun d₁ d₂ heq ↦
    (Prod.mk.inj (G.visitDataEquiv.symm.injective (Fin.ext (congrArg GaussArrow.tailPos heq)))).1
  have hsign (d : Fin n) : (arrowOf d).signInt = ((G.sign d : ℤˣ) : ℤ) := by
    rcases Int.units_eq_one_or (G.sign d) with hs | hs <;>
      simp [arrowOf, GaussArrow.signInt_def, hs]
  rw [gaussArrowIndex_def, ofBasedOrientedGaussCode_def G, ← Finset.image_erase harrow_inj,
    Finset.sum_image (fun x _ y _ hxy ↦ harrow_inj hxy),
    ← show ∑ d : Fin n, arrowExitContrib (arrowOf k) (arrowOf d) =
        ∑ d ∈ Finset.univ.erase k, arrowExitContrib (arrowOf k) (arrowOf d) from by
      rw [← Finset.add_sum_erase Finset.univ (fun d ↦ arrowExitContrib (arrowOf k) (arrowOf d))
        (Finset.mem_univ k), arrowExitContrib_self, zero_add]]
  let g : Fin (2 * n) → ℤ := fun v ↦
    if inCyclicArc i.val j.val v.val then pot v - pot ((finRotate (2 * n)).symm v) else 0
  have hterm (d : Fin n) : arrowExitContrib (arrowOf k) (arrowOf d) =
      -(g (G.visitDataEquiv.symm (d, false)) + g (G.visitDataEquiv.symm (d, true))) := by
    dsimp [arrowOf, g, i, j]; rw [arrowExitContrib_def, hsign d, (hcross d).1, (hcross d).2]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_neg_distrib,
    ← Equiv.sum_comp G.visitDataEquiv.symm g, Fintype.sum_prod_type]
  congr 1; exact Finset.sum_congr rfl fun d _ ↦ by simp [add_comm]

/-- For every planar `BasedOrientedGaussCode` `G`, the arrow index vanishes at every crossing of
`ofBasedOrientedGaussCode G`. -/
theorem gaussArrowIndex_ofBasedOrientedGaussCode_eq_zero_of_isPlanar {n : ℕ}
    {G : TauCeti.BasedOrientedGaussCode n} (hG : G.IsPlanar) {c : GaussArrow 1}
    (hc : c ∈ ofBasedOrientedGaussCode G) :
    gaussArrowIndex (ofBasedOrientedGaussCode G) c = 0 := by
  rcases mem_ofBasedOrientedGaussCode.mp hc with ⟨k, rfl⟩
  by_cases hn0 : n = 0
  · subst hn0; exact k.elim0
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨lam, hlam⟩ := exists_facePotential_of_isPlanar hn hG
  let pot : Fin (2 * n) → ℤ := fun v ↦ lam (leftFace G v)
  let i := G.visitDataEquiv.symm (k, true); let j := G.visitDataEquiv.symm (k, false)
  have hij : i ≠ j := fun h ↦ by have := congrArg G.visitDataEquiv h; simp [i, j] at this
  have htel := sum_inCyclicArc_sub_finRotate_symm (Nat.mul_pos (by decide) hn) pot i j hij
  have hpot := crossing_potential_diff G lam hlam k
  dsimp only at hpot
  rw [show pot ((finRotate (2 * n)).symm j) = pot i from hpot.2.2, sub_self] at htel
  rw [sum_arrowExitContrib_eq_neg_sum_pot G pot
    (fun d ↦ ⟨(crossing_potential_diff G lam hlam d).1,
      (crossing_potential_diff G lam hlam d).2.1⟩) k, htel, neg_zero]

/-- For every planar `BasedOrientedGaussCode` `G`, the Henrich–Cheng–Gao–Miyazawa affine index
polynomial of `ofBasedOrientedGaussCode G` vanishes identically. -/
theorem henrichChengIndexPoly_ofBasedOrientedGaussCode_eq_zero_of_isPlanar {n : ℕ}
    {G : TauCeti.BasedOrientedGaussCode n} (hG : G.IsPlanar) :
    henrichChengIndexPoly (ofBasedOrientedGaussCode G) = 0 :=
  Finset.sum_eq_zero fun c hc ↦ by
    rw [gaussArrowIndex_ofBasedOrientedGaussCode_eq_zero_of_isPlanar hG hc,
      LaurentPolynomial.T_zero, sub_self, mul_zero]

/-- For every planar `BasedOrientedGaussCode` `G`, Kauffman's odd writhe of
`ofBasedOrientedGaussCode G` vanishes. -/
theorem kauffmanOddWrithe_ofBasedOrientedGaussCode_eq_zero_of_isPlanar {n : ℕ}
    {G : TauCeti.BasedOrientedGaussCode n} (hG : G.IsPlanar) :
    kauffmanOddWrithe (ofBasedOrientedGaussCode G) = 0 :=
  Finset.sum_eq_zero fun c hc ↦ by
    rw [gaussArrowIndex_ofBasedOrientedGaussCode_eq_zero_of_isPlanar hG hc]; simp

/-- Mirror amphicheirality obstruction: if `W_D(t) ≠ -W_D(t⁻¹)`, then `D` is not equivalent to
its mirror image `mirrorDiagram D`. -/
theorem not_closedCircleReidemeisterEquiv_mirrorDiagram_of_ne {D : GaussDiagram 1}
    (hne : henrichChengIndexPoly D ≠ -LaurentPolynomial.invert (henrichChengIndexPoly D)) :
    ¬ClosedCircleReidemeisterEquiv D (mirrorDiagram D) := fun heq ↦
  hne ((henrichChengIndexPoly_eq_of_closedCircleReidemeisterEquiv heq).trans
    (henrichChengIndexPoly_mirrorDiagram D))

/-- Classical vanishing and mirror amphicheirality obstruction via the affine index
polynomial. -/
theorem henrichChengIndexPoly_classicalVanish_amphich :
    (∀ {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n), G.IsPlanar →
      henrichChengIndexPoly (ofBasedOrientedGaussCode G) = 0 ∧
        kauffmanOddWrithe (ofBasedOrientedGaussCode G) = 0) ∧
    (∀ D : GaussDiagram 1,
      henrichChengIndexPoly D ≠ -LaurentPolynomial.invert (henrichChengIndexPoly D) →
        ¬ClosedCircleReidemeisterEquiv D (mirrorDiagram D)) :=
  ⟨fun _ hG ↦ ⟨henrichChengIndexPoly_ofBasedOrientedGaussCode_eq_zero_of_isPlanar hG,
      kauffmanOddWrithe_ofBasedOrientedGaussCode_eq_zero_of_isPlanar hG⟩,
    fun _ hne ↦ not_closedCircleReidemeisterEquiv_mirrorDiagram_of_ne hne⟩


end KnotTheory.FaryMilnorVirtualDelsarte

end
