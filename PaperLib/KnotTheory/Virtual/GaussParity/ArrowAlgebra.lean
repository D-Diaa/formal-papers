module

public import PaperLib.KnotTheory.Virtual.GaussParity.Reidemeister
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Finsupp.SMul

/-!
# Rank-Compression Canonicalization and the Goussarov--Polyak--Viro Arrow Algebra

Rank-compression canonicalization (`componentPositions`, `endpointRank`, `canonicalizeDiagram`,
`unrankPositions`), the concatenation monoid `CanonicalArrowDiagram c` on canonical arrow diagrams,
the Goussarov--Polyak--Viro arrow algebra `ArrowAlgebra c = ℤ[D^can_c]`, multiplicativity of the
canonicalized subdiagram expansion `subdiagramExpansion`, and the symmetric non-degenerate
orthonormal `ℤ`-bilinear pairing `arrowPairing`.

## Main definitions

* `PaperLib.KnotTheory.Virtual.componentPositions`, `PaperLib.KnotTheory.Virtual.endpointRank`,
  `PaperLib.KnotTheory.Virtual.canonicalizeDiagram`,
  `PaperLib.KnotTheory.Virtual.unrankPositions`: rank-compression canonicalization and unranking
  maps on `c`-component Gauss diagrams.
* `PaperLib.KnotTheory.Virtual.CanonicalArrowDiagram`,
  `PaperLib.KnotTheory.Virtual.CanonicalArrowDiagram.card`,
  `PaperLib.KnotTheory.Virtual.CanonicalArrowDiagram.shiftBy`,
  `PaperLib.KnotTheory.Virtual.CanonicalArrowDiagram.instMonoid`: associative concatenation monoid
  on canonical arrow diagrams.
* `PaperLib.KnotTheory.Virtual.ArrowAlgebra`,
  `PaperLib.KnotTheory.Virtual.wellFormedSubdiagrams`, `PaperLib.KnotTheory.Virtual.toCanonical`,
  `PaperLib.KnotTheory.Virtual.subdiagramExpansion`,
  `PaperLib.KnotTheory.Virtual.subdiagramExpansionMonoidHom`: the Goussarov--Polyak--Viro arrow
  algebra and canonicalized subdiagram expansion `I`.
* `PaperLib.KnotTheory.Virtual.arrowPairingRight`, `PaperLib.KnotTheory.Virtual.arrowPairing`:
  orthonormal `ℤ`-bilinear pairing on `ArrowAlgebra c`.

## Main results

* `PaperLib.KnotTheory.Virtual.unrankPositions_def`,
  `PaperLib.KnotTheory.Virtual.strictMono_unrankPositions`,
  `PaperLib.KnotTheory.Virtual.reparamDiagram_unrankPositions_canonicalizeDiagram`,
  `PaperLib.KnotTheory.Virtual.gaussReidemeisterEquiv_canonicalizeDiagram`,
  `PaperLib.KnotTheory.Virtual.canonicalizeDiagram_reparamDiagram`,
  `PaperLib.KnotTheory.Virtual.canonicalizeDiagram_canonicalizeDiagram`,
  `PaperLib.KnotTheory.Virtual.canonicalizeDiagram_eq_self_iff`,
  `PaperLib.KnotTheory.Virtual.isWellFormed_canonicalizeDiagram_iff`: rank-compression
  canonicalization, unranking recovery, and interval characterization.
* `PaperLib.KnotTheory.Virtual.CanonicalArrowDiagram.card_mul`: additivity of arrow cardinality
  under concatenation.
* `PaperLib.KnotTheory.Virtual.subdiagramExpansion_reparamDiagram`,
  `PaperLib.KnotTheory.Virtual.subdiagramExpansion_mul`: reparametrization invariance and
  multiplicativity of `subdiagramExpansion`.
* `PaperLib.KnotTheory.Virtual.arrowPairing_symm`,
  `PaperLib.KnotTheory.Virtual.arrowPairing_eq_zero_left`,
  `PaperLib.KnotTheory.Virtual.arrowPairing_eq_zero_right`,
  `PaperLib.KnotTheory.Virtual.arrowPairing_single_subdiagramExpansion`: symmetry, non-degeneracy,
  and subdiagram counting identity for `arrowPairing`.

## References

* M. Goussarov, M. Polyak, and O. Viro, *Finite-type invariants of classical and virtual knots*,
  Topology **39** (2000), no. 5, 1045–1068, DOI `10.1016/s0040-9383(99)00054-3`.
* M. Polyak, *On the Algebra of Arrow Diagrams*, Lett. Math. Phys. **51** (2000), no. 4, 275–291,
  DOI `10.1023/a:1007689222547`.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants* (2012),
  Cambridge University Press, DOI `10.1017/cbo9781139107846`.

## Tags

virtual knot, Gauss diagram, rank compression, canonical arrow diagram, arrow algebra, Polyak
-/

public section

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 5: Rank-Compression Canonicalization and Canonical Arrow Diagrams -/

/-- Set `Pos_i(D) ⊂ ℕ` of endpoint positions of the Gauss diagram `D` lying on component `i`. -/
@[expose] def componentPositions {c : ℕ} (D : GaussDiagram c) (i : Fin c) : Finset ℕ :=
  (D.filter (fun a ↦ a.tailComp = i)).image GaussArrow.tailPos ∪
    (D.filter (fun a ↦ a.headComp = i)).image GaussArrow.headPos

@[simp, grind =]
lemma componentPositions_empty {c : ℕ} (i : Fin c) :
    componentPositions (∅ : GaussDiagram c) i = ∅ := by simp [componentPositions]

@[simp, grind =]
lemma mem_componentPositions {c : ℕ} {D : GaussDiagram c} {i : Fin c} {p : ℕ} :
    p ∈ componentPositions D i ↔
      (∃ a ∈ D, a.tailComp = i ∧ a.tailPos = p) ∨ (∃ a ∈ D, a.headComp = i ∧ a.headPos = p) := by
  simp [componentPositions, and_assoc]

/-- The tail position of any arrow in `D` belongs to `componentPositions D a.tailComp`. -/
lemma tailPos_mem_componentPositions {c : ℕ} {D : GaussDiagram c} {a : GaussArrow c}
    (ha : a ∈ D) : a.tailPos ∈ componentPositions D a.tailComp :=
  mem_componentPositions.mpr (Or.inl ⟨a, ha, rfl, rfl⟩)

/-- The head position of any arrow in `D` belongs to `componentPositions D a.headComp`. -/
lemma headPos_mem_componentPositions {c : ℕ} {D : GaussDiagram c} {a : GaussArrow c}
    (ha : a ∈ D) : a.headPos ∈ componentPositions D a.headComp :=
  mem_componentPositions.mpr (Or.inr ⟨a, ha, rfl, rfl⟩)

/-- Component positions of a reparametrized diagram are the images of the component positions. -/
lemma componentPositions_reparamDiagram {c : ℕ} (f : Fin c → ℕ → ℕ) (D : GaussDiagram c)
    (i : Fin c) :
    componentPositions (reparamDiagram f D) i = (componentPositions D i).image (f i) := by
  ext q; simp only [mem_componentPositions, mem_reparamDiagram, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro (⟨_, ⟨a, ha, rfl⟩, htc, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, hhc, rfl⟩)
    · simp only [GaussArrow.tailComp_reparam, GaussArrow.tailPos_reparam] at htc ⊢
      exact ⟨a.tailPos, Or.inl ⟨a, ha, htc, rfl⟩, by rw [htc]⟩
    · simp only [GaussArrow.headComp_reparam, GaussArrow.headPos_reparam] at hhc ⊢
      exact ⟨a.headPos, Or.inr ⟨a, ha, hhc, rfl⟩, by rw [hhc]⟩
  · rintro ⟨p, ⟨a, ha, htc, rfl⟩ | ⟨a, ha, hhc, rfl⟩, rfl⟩
    · exact Or.inl ⟨a.reparam f, ⟨a, ha, rfl⟩, htc, by simp [htc]⟩
    · exact Or.inr ⟨a.reparam f, ⟨a, ha, rfl⟩, hhc, by simp [hhc]⟩

@[simp]
lemma componentPositions_union {c : ℕ} (D₁ D₂ : GaussDiagram c) (i : Fin c) :
    componentPositions (D₁ ∪ D₂) i = componentPositions D₁ i ∪ componentPositions D₂ i := by
  ext p; simp only [mem_componentPositions, Finset.mem_union, or_and_right, exists_or]
  exact or_or_or_comm

/-- Endpoint rank `rk_{D, i}(p) = |{q ∈ Pos_i(D) : q < p}|` of position `p` on component `i`. -/
@[expose] def endpointRank {c : ℕ} (D : GaussDiagram c) (i : Fin c) (p : ℕ) : ℕ :=
  ((componentPositions D i).filter (· < p)).card

lemma endpointRank_def {c : ℕ} (D : GaussDiagram c) (i : Fin c) (p : ℕ) :
    endpointRank D i p = ((componentPositions D i).filter (· < p)).card := rfl

@[simp, grind =]
lemma endpointRank_empty {c : ℕ} (i : Fin c) (p : ℕ) :
    endpointRank (∅ : GaussDiagram c) i p = 0 := by simp [endpointRank]

/-- Rank-compressed canonicalization `D_canon = (rk_D)_*(D) ∈ D_c` of a Gauss diagram `D`. -/
@[expose] def canonicalizeDiagram {c : ℕ} (D : GaussDiagram c) : GaussDiagram c :=
  reparamDiagram (endpointRank D) D

lemma canonicalizeDiagram_def {c : ℕ} (D : GaussDiagram c) :
    canonicalizeDiagram D = reparamDiagram (endpointRank D) D := rfl

@[simp, grind =]
lemma canonicalizeDiagram_empty {c : ℕ} :
    canonicalizeDiagram (∅ : GaussDiagram c) = ∅ := reparamDiagram_empty _

/-- Strictly increasing unranking map `u_{D, i} : ℕ → ℕ` sending `k < |Pos_i(D)|` to the `k`-th
element of `Pos_i(D)` and extending linearly above `sup Pos_i(D)`. -/
def unrankPositions {c : ℕ} (D : GaussDiagram c) (i : Fin c) (k : ℕ) : ℕ :=
  if h : k < (componentPositions D i).card then
    (componentPositions D i).orderEmbOfFin rfl ⟨k, h⟩
  else (componentPositions D i).sup id + 1 + (k - (componentPositions D i).card)

lemma unrankPositions_def {c : ℕ} (D : GaussDiagram c) (i : Fin c) (k : ℕ) :
    unrankPositions D i k =
      if h : k < (componentPositions D i).card then
        (componentPositions D i).orderEmbOfFin rfl ⟨k, h⟩
      else (componentPositions D i).sup id + 1 + (k - (componentPositions D i).card) := by rfl

@[simp, grind =]
lemma unrankPositions_empty {c : ℕ} (i : Fin c) (k : ℕ) :
    unrankPositions (∅ : GaussDiagram c) i k = 1 + k := by
  simp [unrankPositions]

private lemma card_filter_lt_orderEmbOfFin (s : Finset ℕ) (j : Fin s.card) :
    (s.filter (· < s.orderEmbOfFin rfl j)).card = j.val := by
  have himg : s.filter (· < s.orderEmbOfFin rfl j) =
      (Finset.univ.filter (· < j)).image (s.orderEmbOfFin rfl) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hq, hlt⟩ ↦ ?_, fun ⟨i, hij, hiq⟩ ↦ ?_⟩
    · have hmem : q ∈ Finset.image (s.orderEmbOfFin rfl) Finset.univ := by simpa using hq
      rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
      exact ⟨i, (s.orderEmbOfFin rfl).lt_iff_lt.mp hlt, rfl⟩
    · subst hiq; exact ⟨s.orderEmbOfFin_mem rfl i, (s.orderEmbOfFin rfl).lt_iff_lt.mpr hij⟩
  have hfin : (Finset.univ.filter (· < j)).image Fin.val = Finset.range j.val := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨_, hij, hik⟩ ↦ hik ▸ hij, fun hkj ↦ ⟨⟨k, hkj.trans j.isLt⟩, hkj, rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ (s.orderEmbOfFin rfl).injective,
    ← Finset.card_image_of_injective _ Fin.val_injective, hfin, Finset.card_range]

/-- Each unranking map `u_{D, i} : ℕ → ℕ` is strictly increasing. -/
theorem strictMono_unrankPositions {c : ℕ} (D : GaussDiagram c) (i : Fin c) :
    StrictMono (unrankPositions D i) := by
  intro k₁ k₂ hk; simp only [unrankPositions]; split_ifs with h1 h2
  · exact ((componentPositions D i).orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hk)
  · have hle : (componentPositions D i).orderEmbOfFin rfl ⟨k₁, h1⟩ ≤
        (componentPositions D i).sup id :=
      Finset.le_sup (f := id) ((componentPositions D i).orderEmbOfFin_mem rfl ⟨k₁, h1⟩)
    omega
  · omega
  · omega

/-- Unranking left-inverts `endpointRank` on every position in `componentPositions D i`. -/
lemma unrankPositions_endpointRank_of_mem {c : ℕ} {D : GaussDiagram c} {i : Fin c} {p : ℕ}
    (hp : p ∈ componentPositions D i) : unrankPositions D i (endpointRank D i p) = p := by
  rcases Finset.mem_image.mp
    (by simpa using hp : p ∈ Finset.image ((componentPositions D i).orderEmbOfFin rfl) Finset.univ)
    with ⟨j, _, rfl⟩
  rw [show endpointRank D i ((componentPositions D i).orderEmbOfFin rfl j) = j.val from
    card_filter_lt_orderEmbOfFin (componentPositions D i) j, unrankPositions]
  split_ifs with hlt
  · rfl
  · exact False.elim (hlt j.isLt)

/-- Unranking recovers the original diagram from its canonicalization: `(u_D)_*(D_canon) = D`. -/
@[simp]
theorem reparamDiagram_unrankPositions_canonicalizeDiagram {c : ℕ} (D : GaussDiagram c) :
    reparamDiagram (unrankPositions D) (canonicalizeDiagram D) = D := by
  rw [canonicalizeDiagram, reparamDiagram_reparamDiagram]; ext a; simp only [mem_reparamDiagram]
  refine ⟨?_, fun ha ↦ ⟨a, ha, by
    ext <;> simp [unrankPositions_endpointRank_of_mem (tailPos_mem_componentPositions ha),
      unrankPositions_endpointRank_of_mem (headPos_mem_componentPositions ha)]⟩⟩
  rintro ⟨b, hb, rfl⟩
  have hbeq : b.reparam (fun i p ↦ unrankPositions D i (endpointRank D i p)) = b := by
    ext <;> simp [unrankPositions_endpointRank_of_mem (tailPos_mem_componentPositions hb),
      unrankPositions_endpointRank_of_mem (headPos_mem_componentPositions hb)]
  rwa [hbeq]

/-- Every Gauss diagram is based Gauss Reidemeister equivalent to its canonicalization. -/
theorem gaussReidemeisterEquiv_canonicalizeDiagram {c : ℕ} (D : GaussDiagram c) :
    GaussReidemeisterEquiv D (canonicalizeDiagram D) := by
  have hrep := GaussReidemeisterEquiv.reparam (D := canonicalizeDiagram D)
    (strictMono_unrankPositions D)
  rw [reparamDiagram_unrankPositions_canonicalizeDiagram] at hrep; exact hrep.symm

/-- Strictly increasing reparametrizations preserve endpoint ranks. -/
lemma endpointRank_reparamDiagram {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i)) (D : GaussDiagram c) (i : Fin c) (p : ℕ) :
    endpointRank (reparamDiagram f D) i (f i p) = endpointRank D i p := by
  rw [endpointRank, componentPositions_reparamDiagram, endpointRank]
  have himg : ((componentPositions D i).image (f i)).filter (· < f i p) =
      ((componentPositions D i).filter (· < p)).image (f i) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r, hr, rfl⟩, hlt⟩; exact ⟨r, ⟨hr, (hf i).lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro ⟨r, ⟨hr, hlt⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, hf i hlt⟩
  rw [himg, Finset.card_image_of_injective _ (hf i).injective]

/-- Canonicalization is invariant under strictly increasing reparametrizations. -/
theorem canonicalizeDiagram_reparamDiagram {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i)) (D : GaussDiagram c) :
    canonicalizeDiagram (reparamDiagram f D) = canonicalizeDiagram D := by
  rw [canonicalizeDiagram, reparamDiagram_reparamDiagram, canonicalizeDiagram]
  ext b; simp only [mem_reparamDiagram]
  refine ⟨fun ⟨a, ha, hab⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, hab⟩ ↦ ⟨a, ha, ?_⟩⟩ <;>
  · rw [← hab]; ext <;> simp [endpointRank_reparamDiagram hf]

/-- Canonicalization is idempotent: `(D_canon)_canon = D_canon`. -/
@[simp, grind =]
theorem canonicalizeDiagram_canonicalizeDiagram {c : ℕ} (D : GaussDiagram c) :
    canonicalizeDiagram (canonicalizeDiagram D) = canonicalizeDiagram D := by
  have h := canonicalizeDiagram_reparamDiagram
    (strictMono_unrankPositions D) (canonicalizeDiagram D)
  rw [reparamDiagram_unrankPositions_canonicalizeDiagram] at h; exact h.symm

@[simp]
lemma componentPositions_canonicalizeDiagram {c : ℕ} (D : GaussDiagram c) (i : Fin c) :
    componentPositions (canonicalizeDiagram D) i = Finset.range (componentPositions D i).card := by
  rw [canonicalizeDiagram, componentPositions_reparamDiagram]
  set s := componentPositions D i; ext k; simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨?_, fun hk ↦ ⟨s.orderEmbOfFin rfl ⟨k, hk⟩, s.orderEmbOfFin_mem rfl ⟨k, hk⟩,
    card_filter_lt_orderEmbOfFin s ⟨k, hk⟩⟩⟩
  rintro ⟨p, hp, rfl⟩
  have hmem : p ∈ Finset.image (s.orderEmbOfFin rfl) Finset.univ := by simpa using hp
  rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
  rw [show endpointRank D i (s.orderEmbOfFin rfl j) = j.val from card_filter_lt_orderEmbOfFin s j]
  exact j.isLt

/-- Interval characterization of canonical diagrams: `D_canon = D` iff each `Pos_i(D)` is a
contiguous initial interval `{0, …, |Pos_i(D)| - 1}`. -/
theorem canonicalizeDiagram_eq_self_iff {c : ℕ} (D : GaussDiagram c) :
    canonicalizeDiagram D = D ↔
      ∀ i : Fin c, componentPositions D i = Finset.range (componentPositions D i).card := by
  refine ⟨fun h i ↦ by have hpos := componentPositions_canonicalizeDiagram D i; rwa [h] at hpos,
    fun h ↦ ?_⟩
  have hrk (i : Fin c) {p : ℕ} (hp : p ∈ componentPositions D i) : endpointRank D i p = p := by
    rw [endpointRank, h i]
    have hflt : (Finset.range (componentPositions D i).card).filter (· < p) = Finset.range p := by
      ext q; simp only [Finset.mem_filter, Finset.mem_range]
      have := Finset.mem_range.mp (h i ▸ hp); omega
    rw [hflt, Finset.card_range]
  rw [canonicalizeDiagram]; ext a; simp only [mem_reparamDiagram]
  refine ⟨?_, fun ha ↦ ⟨a, ha, by ext <;> simp [hrk _ (tailPos_mem_componentPositions ha),
    hrk _ (headPos_mem_componentPositions ha)]⟩⟩
  rintro ⟨b, hb, rfl⟩
  have hbeq : b.reparam (endpointRank D) = b := by
    ext <;> simp [hrk _ (tailPos_mem_componentPositions hb),
      hrk _ (headPos_mem_componentPositions hb)]
  rwa [hbeq]

/-- Canonicalization preserves and reflects diagram well-formedness. -/
@[simp]
theorem isWellFormed_canonicalizeDiagram_iff {c : ℕ} (D : GaussDiagram c) :
    GaussDiagram.IsWellFormed (canonicalizeDiagram D) ↔ GaussDiagram.IsWellFormed D := by
  have h := isWellFormed_reparamDiagram_iff
    (fun i ↦ (strictMono_unrankPositions D i).injective) (canonicalizeDiagram D)
  rw [reparamDiagram_unrankPositions_canonicalizeDiagram] at h; exact h.symm

/-- Set `D^can_c = {D ∈ D_c : D is well-formed and D_canon = D}` of canonical arrow diagrams. -/
abbrev CanonicalArrowDiagram (c : ℕ) : Type :=
  {D : GaussDiagram c // GaussDiagram.IsWellFormed D ∧ canonicalizeDiagram D = D}

namespace CanonicalArrowDiagram

variable {c : ℕ}

/-- Every canonical arrow diagram is well-formed. -/
lemma isWellFormed (A : CanonicalArrowDiagram c) : GaussDiagram.IsWellFormed A.val := A.prop.1

/-- Every canonical arrow diagram is fixed by `canonicalizeDiagram`. -/
lemma canonicalizeDiagram_val (A : CanonicalArrowDiagram c) : canonicalizeDiagram A.val = A.val :=
  A.prop.2

/-- Component positions of a canonical arrow diagram form a contiguous `Finset.range`. -/
lemma componentPositions_val (A : CanonicalArrowDiagram c) (i : Fin c) :
    componentPositions A.val i = Finset.range (componentPositions A.val i).card :=
  (canonicalizeDiagram_eq_self_iff A.val).mp A.prop.2 i

/-- Tail positions of arrows in `A` are bounded by `(componentPositions A.val a.tailComp).card`. -/
lemma tailPos_lt_card (A : CanonicalArrowDiagram c) {a : GaussArrow c} (ha : a ∈ A.val) :
    a.tailPos < (componentPositions A.val a.tailComp).card :=
  Finset.mem_range.mp (componentPositions_val A _ ▸ tailPos_mem_componentPositions ha)

/-- Head positions of arrows in `A` are bounded by `(componentPositions A.val a.headComp).card`. -/
lemma headPos_lt_card (A : CanonicalArrowDiagram c) {a : GaussArrow c} (ha : a ∈ A.val) :
    a.headPos < (componentPositions A.val a.headComp).card :=
  Finset.mem_range.mp (componentPositions_val A _ ▸ headPos_mem_componentPositions ha)

/-- Number `|A|` of arrows in a canonical arrow diagram `A`. -/
@[expose] def card (A : CanonicalArrowDiagram c) : ℕ := A.val.card

lemma card_def (A : CanonicalArrowDiagram c) : A.card = A.val.card := rfl

/-- Coordinate shift `p ↦ |Pos_i(A)| + p` used to concatenate `B` after `A` on component `i`. -/
@[expose] def shiftBy (A : CanonicalArrowDiagram c) : Fin c → ℕ → ℕ :=
  fun i p ↦ (componentPositions A.val i).card + p

lemma shiftBy_def (A : CanonicalArrowDiagram c) (i : Fin c) (p : ℕ) :
    shiftBy A i p = (componentPositions A.val i).card + p := rfl

/-- `shiftBy A i` is strictly increasing on each component `i`. -/
lemma strictMono_shiftBy (A : CanonicalArrowDiagram c) (i : Fin c) : StrictMono (shiftBy A i) :=
  fun _ _ h ↦ Nat.add_lt_add_left h _

/-- Shifting any diagram `S` by `shiftBy A` makes it disjoint from `A.val`. -/
lemma disjoint_val_reparamDiagram_shiftBy (A : CanonicalArrowDiagram c) (S : GaussDiagram c) :
    Disjoint A.val (reparamDiagram (shiftBy A) S) := by
  rw [Finset.disjoint_left]; intro a ha hb; rcases mem_reparamDiagram.mp hb with ⟨b, _, hab⟩
  have hlt := tailPos_lt_card A ha
  have htc : b.tailComp = a.tailComp := by simpa using congrArg GaussArrow.tailComp hab
  have htp : (componentPositions A.val b.tailComp).card + b.tailPos = a.tailPos := by
    simpa [shiftBy] using congrArg GaussArrow.tailPos hab
  rw [htc] at htp; omega

/-- Union of `A.val` with a `shiftBy A`-shifted well-formed diagram is well-formed. -/
lemma isWellFormed_union_reparamDiagram_shiftBy (A : CanonicalArrowDiagram c)
    {S : GaussDiagram c} (hS : GaussDiagram.IsWellFormed S) :
    GaussDiagram.IsWellFormed (A.val ∪ reparamDiagram (shiftBy A) S) := by
  have hS' :=
    (isWellFormed_reparamDiagram_iff (fun i ↦ (strictMono_shiftBy A i).injective) S).mpr hS
  have hcross {a b : GaussArrow c} (ha : a ∈ A.val) (hb : b ∈ reparamDiagram (shiftBy A) S) :
      a.DisjointEndpoints b := by
    rcases mem_reparamDiagram.mp hb with ⟨b₀, _, rfl⟩
    have hat := tailPos_lt_card A ha; have hah := headPos_lt_card A ha
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro heq
      simp only [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def,
        GaussArrow.tailComp_reparam, GaussArrow.headComp_reparam,
        GaussArrow.tailPos_reparam, GaussArrow.headPos_reparam, shiftBy, Prod.mk.injEq] at heq
      rcases heq with ⟨hc, hp⟩
      rw [← hc] at hp; omega
  refine ⟨fun x hx ↦ (Finset.mem_union.mp hx).elim (A.isWellFormed.1 x) (hS'.1 x),
    fun x hx y hy hne ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hxA | hxS <;> rcases Finset.mem_union.mp hy with hyA | hyS
  · exact A.isWellFormed.2 x hxA y hyA hne
  · exact hcross hxA hyS
  · exact (hcross hyA hxS).symm
  · exact hS'.2 x hxS y hyS hne

/-- Component positions of `A.val ∪ reparamDiagram (shiftBy A) B.val` form a contiguous range. -/
lemma componentPositions_mul_aux (A B : CanonicalArrowDiagram c) (i : Fin c) :
    componentPositions (A.val ∪ reparamDiagram (shiftBy A) B.val) i =
      Finset.range ((componentPositions A.val i).card + (componentPositions B.val i).card) := by
  set mA := (componentPositions A.val i).card; set mB := (componentPositions B.val i).card
  have hA : componentPositions A.val i = Finset.range mA := componentPositions_val A i
  have hB : componentPositions B.val i = Finset.range mB := componentPositions_val B i
  rw [componentPositions_union, componentPositions_reparamDiagram, hA, hB]
  ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
  have hsh (p : ℕ) : shiftBy A i p = mA + p := rfl
  simp only [hsh]; refine ⟨fun h ↦ by rcases h with hk | ⟨p, hp, rfl⟩ <;> omega, fun hk ↦ ?_⟩
  by_cases hlt : k < mA
  · exact Or.inl hlt
  · exact Or.inr ⟨k - mA, by omega, by omega⟩

/-- Identity element `∅_c` of the canonical arrow diagram monoid. -/
instance instOne : One (CanonicalArrowDiagram c) where
  one := ⟨∅, GaussDiagram.isWellFormed_empty, canonicalizeDiagram_empty⟩

@[simp, grind =]
lemma val_one : (1 : CanonicalArrowDiagram c).val = ∅ := rfl

@[simp, grind =]
lemma card_one : (1 : CanonicalArrowDiagram c).card = 0 := rfl

/-- Concatenation `A · B ∈ D^can_c` of canonical arrow diagrams. -/
instance instMul : Mul (CanonicalArrowDiagram c) where
  mul A B := ⟨A.val ∪ reparamDiagram (shiftBy A) B.val,
    isWellFormed_union_reparamDiagram_shiftBy A B.isWellFormed,
    (canonicalizeDiagram_eq_self_iff _).mpr fun i ↦ by
      rw [componentPositions_mul_aux, Finset.card_range]⟩

/-- Underlying Gauss diagram of `A * B`. -/
lemma val_mul (A B : CanonicalArrowDiagram c) :
    (A * B).val = A.val ∪ reparamDiagram (shiftBy A) B.val := rfl

@[simp]
lemma card_componentPositions_mul (A B : CanonicalArrowDiagram c) (i : Fin c) :
    (componentPositions (A * B).val i).card =
      (componentPositions A.val i).card + (componentPositions B.val i).card := by
  rw [val_mul, componentPositions_mul_aux, Finset.card_range]

/-- Associative concatenation monoid `(D^can_c, ·, ∅_c)` on canonical arrow diagrams. -/
instance instMonoid : Monoid (CanonicalArrowDiagram c) where
  mul_assoc A B C := Subtype.ext <| by
    have hshift : shiftBy (A * B) = fun i p ↦ shiftBy A i (shiftBy B i p) := by
      funext i p; simp [shiftBy, card_componentPositions_mul, add_assoc]
    have hrepC : reparamDiagram (shiftBy (A * B)) C.val =
        reparamDiagram (shiftBy A) (reparamDiagram (shiftBy B) C.val) := by
      rw [hshift, ← reparamDiagram_reparamDiagram]
    have himg : reparamDiagram (shiftBy A) (B.val ∪ reparamDiagram (shiftBy B) C.val) =
        reparamDiagram (shiftBy A) B.val ∪
          reparamDiagram (shiftBy A) (reparamDiagram (shiftBy B) C.val) := by
      rw [reparamDiagram_def, Finset.image_union, ← reparamDiagram_def, ← reparamDiagram_def]
    rw [val_mul, val_mul, hrepC, Finset.union_assoc, val_mul, val_mul, himg]
  one_mul A := Subtype.ext <| by
    have h0 : shiftBy (1 : CanonicalArrowDiagram c) = fun _ p ↦ p := by funext i p; simp [shiftBy]
    simp [val_mul, h0]
  mul_one A := Subtype.ext <| by simp [val_mul]

/-- Concatenation of canonical arrow diagrams adds arrow cardinalities: `|A · B| = |A| + |B|`. -/
@[simp, grind =]
theorem card_mul (A B : CanonicalArrowDiagram c) :
    (A * B).card = A.card + B.card := by
  rw [card, val_mul, Finset.card_union_of_disjoint (disjoint_val_reparamDiagram_shiftBy A B.val),
    card_reparamDiagram_of_injective (fun i ↦ (strictMono_shiftBy A i).injective)]; rfl

/-- On at least one component, `CanonicalArrowDiagram (c + 1)` is nontrivial. -/
instance instNontrivialSucc : Nontrivial (CanonicalArrowDiagram (c + 1)) where
  exists_pair_ne := by
    refine ⟨1, ⟨{⟨0, 0, 0, 1, true⟩}, ⟨fun a ha ↦ ?_, fun a ha b hb hne ↦ ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.mem_singleton.mp ha, GaussArrow.isNonDegenerate_iff]
      simp
    · rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hne; exact False.elim (hne rfl)
    · rw [canonicalizeDiagram_eq_self_iff]; intro i; by_cases hi : i = 0
      · subst hi
        have hpos :
            componentPositions ({⟨0, 0, 0, 1, true⟩} : GaussDiagram (c + 1)) 0 = {0, 1} := by
          ext p; simp [mem_componentPositions, eq_comm]
        rw [hpos]; decide
      · have hpos : componentPositions ({⟨0, 0, 0, 1, true⟩} : GaussDiagram (c + 1)) i = ∅ := by
          ext p; simp [mem_componentPositions, Ne.symm hi]
        rw [hpos]; rfl
    · intro h; have hcard := congrArg card h; simp [card] at hcard

end CanonicalArrowDiagram

/-! ### Part 6: The Goussarov--Polyak--Viro Arrow Algebra and Subdiagram Expansion -/

/-- The Goussarov--Polyak--Viro arrow algebra `A_c = ℤ[D^can_c]`. -/
abbrev ArrowAlgebra (c : ℕ) : Type := MonoidAlgebra ℤ (CanonicalArrowDiagram c)

/-- Finite set `{S ⊆ D : S is well-formed}` of well-formed subdiagrams of `D`. -/
@[expose] def wellFormedSubdiagrams {c : ℕ} (D : GaussDiagram c) : Finset (GaussDiagram c) :=
  D.powerset.filter GaussDiagram.IsWellFormed

lemma wellFormedSubdiagrams_def {c : ℕ} (D : GaussDiagram c) :
    wellFormedSubdiagrams D = D.powerset.filter GaussDiagram.IsWellFormed := rfl

@[simp, grind =]
lemma mem_wellFormedSubdiagrams {c : ℕ} {D S : GaussDiagram c} :
    S ∈ wellFormedSubdiagrams D ↔ S ⊆ D ∧ GaussDiagram.IsWellFormed S := by
  simp [wellFormedSubdiagrams]

@[simp, grind =]
lemma wellFormedSubdiagrams_empty {c : ℕ} :
    wellFormedSubdiagrams (∅ : GaussDiagram c) = {∅} := by
  ext S; rw [mem_wellFormedSubdiagrams, Finset.subset_empty, Finset.mem_singleton]
  exact ⟨And.left, fun h ↦ ⟨h, h.symm ▸ GaussDiagram.isWellFormed_empty⟩⟩

/-- Canonical arrow diagram `S_canon ∈ D^can_c` associated to a well-formed Gauss diagram `S`. -/
@[expose] def toCanonical {c : ℕ} (S : GaussDiagram c) : CanonicalArrowDiagram c :=
  if hS : GaussDiagram.IsWellFormed S then
    ⟨canonicalizeDiagram S, (isWellFormed_canonicalizeDiagram_iff S).mpr hS,
      canonicalizeDiagram_canonicalizeDiagram S⟩
  else 1

@[simp]
lemma val_toCanonical_of_isWellFormed {c : ℕ} {S : GaussDiagram c}
    (hS : GaussDiagram.IsWellFormed S) : (toCanonical S).val = canonicalizeDiagram S := by
  rw [toCanonical]; split_ifs; rfl

@[simp, grind =]
lemma toCanonical_empty {c : ℕ} : toCanonical (∅ : GaussDiagram c) = 1 :=
  Subtype.ext <| by
    rw [val_toCanonical_of_isWellFormed GaussDiagram.isWellFormed_empty, canonicalizeDiagram_empty,
      CanonicalArrowDiagram.val_one]

/-- Strictly increasing reparametrizations preserve `toCanonical` on well-formed diagrams. -/
lemma toCanonical_reparamDiagram {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i)) {S : GaussDiagram c} (hS : GaussDiagram.IsWellFormed S) :
    toCanonical (reparamDiagram f S) = toCanonical S :=
  Subtype.ext <| by
    rw [val_toCanonical_of_isWellFormed
        ((isWellFormed_reparamDiagram_iff (fun i ↦ (hf i).injective) S).mpr hS),
      val_toCanonical_of_isWellFormed hS, canonicalizeDiagram_reparamDiagram hf]

/-- Goussarov--Polyak--Viro canonicalized subdiagram expansion `I(D) = ∑_{S ⊆ D} [S_canon]`. -/
@[expose] noncomputable def subdiagramExpansion {c : ℕ} (D : GaussDiagram c) : ArrowAlgebra c :=
  ∑ S ∈ wellFormedSubdiagrams D, MonoidAlgebra.single (toCanonical S) 1

lemma subdiagramExpansion_def {c : ℕ} (D : GaussDiagram c) :
    subdiagramExpansion D =
      ∑ S ∈ wellFormedSubdiagrams D, MonoidAlgebra.single (toCanonical S) 1 := rfl

/-- The subdiagram expansion maps the empty diagram to `1 ∈ A_c`: `I(∅_c) = 1`. -/
@[simp, grind =]
theorem subdiagramExpansion_empty {c : ℕ} :
    subdiagramExpansion (∅ : GaussDiagram c) = 1 := by
  rw [subdiagramExpansion, wellFormedSubdiagrams_empty, Finset.sum_singleton,
    toCanonical_empty, MonoidAlgebra.one_def]

/-- `I(D)` is invariant under strictly increasing componentwise reparametrizations. -/
theorem subdiagramExpansion_reparamDiagram {c : ℕ} {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i)) (D : GaussDiagram c) :
    subdiagramExpansion (reparamDiagram f D) = subdiagramExpansion D := by
  have hinj := GaussArrow.reparam_injective (fun i ↦ (hf i).injective)
  have hsub {S₁ S₂ : GaussDiagram c} (h : reparamDiagram f S₁ ⊆ reparamDiagram f S₂) :
      S₁ ⊆ S₂ := fun a ha ↦ by
    rcases mem_reparamDiagram.mp (h (mem_reparamDiagram.mpr ⟨a, ha, rfl⟩)) with ⟨b, hb, hba⟩
    exact hinj hba ▸ hb
  have hsub_inj : Function.Injective (reparamDiagram f) := fun S₁ S₂ h ↦
    Finset.Subset.antisymm (hsub h.le) (hsub h.symm.le)
  have hwfs : wellFormedSubdiagrams (reparamDiagram f D) =
      (wellFormedSubdiagrams D).image (reparamDiagram f) := by
    ext S'; simp only [mem_wellFormedSubdiagrams, Finset.mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨hsub', hw'⟩
      have himg : reparamDiagram f (D.filter (fun a ↦ a.reparam f ∈ S')) = S' := by
        ext b; simp only [mem_reparamDiagram, Finset.mem_filter]
        refine ⟨?_, fun hbS ↦ ?_⟩
        · rintro ⟨_, ⟨_, haS⟩, rfl⟩; exact haS
        · rcases mem_reparamDiagram.mp (hsub' hbS) with ⟨a, haD, rfl⟩; exact ⟨a, ⟨haD, hbS⟩, rfl⟩
      refine ⟨D.filter (fun a ↦ a.reparam f ∈ S'), ⟨Finset.filter_subset _ _, ?_⟩, himg⟩
      rwa [← isWellFormed_reparamDiagram_iff (fun i ↦ (hf i).injective), himg]
    · rintro ⟨S, ⟨hSD, hw⟩, rfl⟩
      exact ⟨Finset.image_subset_image hSD,
        (isWellFormed_reparamDiagram_iff (fun i ↦ (hf i).injective) S).mpr hw⟩
  rw [subdiagramExpansion, hwfs, Finset.sum_image (fun x _ y _ h ↦ hsub_inj h), subdiagramExpansion]
  exact Finset.sum_congr rfl fun S hS ↦ by
    rw [toCanonical_reparamDiagram hf (mem_wellFormedSubdiagrams.mp hS).2]

private lemma toCanonical_union_shiftBy {c : ℕ} (A B : CanonicalArrowDiagram c)
    {S₁ S₂ : GaussDiagram c} (hS₁ : S₁ ⊆ A.val) (hS₂ : S₂ ⊆ B.val) :
    toCanonical (S₁ ∪ reparamDiagram (CanonicalArrowDiagram.shiftBy A) S₂) =
      toCanonical S₁ * toCanonical S₂ := by
  have hw₁ := A.isWellFormed.subset hS₁; have hw₂ := B.isWellFormed.subset hS₂
  have hsub_u : S₁ ∪ reparamDiagram (CanonicalArrowDiagram.shiftBy A) S₂ ⊆ (A * B).val :=
    Finset.union_subset_union hS₁ (Finset.image_subset_image hS₂)
  have hw_u := (A * B).isWellFormed.subset hsub_u
  let g : Fin c → ℕ → ℕ := fun i k ↦
    if k < (componentPositions S₁ i).card then unrankPositions S₁ i k
    else
      (componentPositions A.val i).card + unrankPositions S₂ i (k - (componentPositions S₁ i).card)
  have hg_mono (i : Fin c) : StrictMono (g i) := by
    intro k₁ k₂ hk; dsimp only [g]; split_ifs with h1 h2
    · exact strictMono_unrankPositions S₁ i hk
    · have hun : unrankPositions S₁ i k₁ =
          (componentPositions S₁ i).orderEmbOfFin rfl ⟨k₁, h1⟩ := by
        rw [unrankPositions]; split_ifs; rfl
      have hpos_sub : componentPositions S₁ i ⊆ componentPositions A.val i := fun p hp ↦
        (mem_componentPositions.mp hp).elim
          (fun ⟨a, ha, hc, hp⟩ ↦ mem_componentPositions.mpr (Or.inl ⟨a, hS₁ ha, hc, hp⟩))
          (fun ⟨a, ha, hc, hp⟩ ↦ mem_componentPositions.mpr (Or.inr ⟨a, hS₁ ha, hc, hp⟩))
      have hmemA : unrankPositions S₁ i k₁ ∈ componentPositions A.val i :=
        hun ▸ hpos_sub ((componentPositions S₁ i).orderEmbOfFin_mem rfl _)
      rw [CanonicalArrowDiagram.componentPositions_val A i] at hmemA
      have := Finset.mem_range.mp hmemA; omega
    · omega
    · exact Nat.add_lt_add_left (strictMono_unrankPositions S₂ i (by omega)) _
  have hcard_c1 (i : Fin c) :
      (componentPositions (toCanonical S₁).val i).card = (componentPositions S₁ i).card := by
    rw [val_toCanonical_of_isWellFormed hw₁, componentPositions_canonicalizeDiagram,
      Finset.card_range]
  have hg_left : reparamDiagram g (toCanonical S₁).val = S₁ := by
    rw [val_toCanonical_of_isWellFormed hw₁]
    have himg : reparamDiagram g (canonicalizeDiagram S₁) =
        reparamDiagram (unrankPositions S₁) (canonicalizeDiagram S₁) :=
      Finset.image_congr fun x hx ↦ by
        have hxt := Finset.mem_range.mp
          (componentPositions_canonicalizeDiagram S₁ _ ▸ tailPos_mem_componentPositions hx)
        have hxh := Finset.mem_range.mp
          (componentPositions_canonicalizeDiagram S₁ _ ▸ headPos_mem_componentPositions hx)
        ext <;> simp [g, hxt, hxh]
    rw [himg, reparamDiagram_unrankPositions_canonicalizeDiagram]
  have hg_right :
      reparamDiagram g
        (reparamDiagram (CanonicalArrowDiagram.shiftBy (toCanonical S₁)) (toCanonical S₂).val) =
      reparamDiagram (CanonicalArrowDiagram.shiftBy A) S₂ := by
    rw [reparamDiagram_reparamDiagram, val_toCanonical_of_isWellFormed hw₂]
    have hfg : (fun i p ↦ g i (CanonicalArrowDiagram.shiftBy (toCanonical S₁) i p)) =
        fun i p ↦ CanonicalArrowDiagram.shiftBy A i (unrankPositions S₂ i p) := by
      funext i p; dsimp only [g, CanonicalArrowDiagram.shiftBy]
      rw [hcard_c1 i, ite_eq_right_iff.mpr (by omega)]; congr 2; omega
    rw [hfg, ← reparamDiagram_reparamDiagram, reparamDiagram_unrankPositions_canonicalizeDiagram]
  have hrep_eq : reparamDiagram g ((toCanonical S₁ * toCanonical S₂).val) =
      S₁ ∪ reparamDiagram (CanonicalArrowDiagram.shiftBy A) S₂ := by
    rw [CanonicalArrowDiagram.val_mul, reparamDiagram_def, Finset.image_union,
      ← reparamDiagram_def, ← reparamDiagram_def, hg_left, hg_right]
  apply Subtype.ext
  rw [val_toCanonical_of_isWellFormed hw_u, ← hrep_eq, canonicalizeDiagram_reparamDiagram hg_mono,
    CanonicalArrowDiagram.canonicalizeDiagram_val]

/-- Multiplicativity of the subdiagram expansion: `I(A · B) = I(A) · I(B)`. -/
theorem subdiagramExpansion_mul {c : ℕ} (A B : CanonicalArrowDiagram c) :
    subdiagramExpansion (A * B).val = subdiagramExpansion A.val * subdiagramExpansion B.val := by
  have hdisj := CanonicalArrowDiagram.disjoint_val_reparamDiagram_shiftBy A B.val
  have hinj := GaussArrow.reparam_injective
    (fun i ↦ (CanonicalArrowDiagram.strictMono_shiftBy A i).injective)
  let φ : GaussDiagram c × GaussDiagram c → GaussDiagram c :=
    fun p ↦ p.1 ∪ reparamDiagram (CanonicalArrowDiagram.shiftBy A) p.2
  have hsub_pair {S₁ S₂ T₁ T₂ : GaussDiagram c} (hS₁ : S₁ ⊆ A.val) (hS₂ : S₂ ⊆ B.val)
      (hT₁ : T₁ ⊆ A.val) (hT₂ : T₂ ⊆ B.val) (hsub : φ (S₁, S₂) ⊆ φ (T₁, T₂)) :
      S₁ ⊆ T₁ ∧ S₂ ⊆ T₂ :=
    ⟨fun x hx ↦ (Finset.mem_union.mp (hsub (Finset.mem_union_left _ hx))).elim id fun hxB ↦
      False.elim (Finset.disjoint_left.mp hdisj (hS₁ hx) (Finset.image_subset_image hT₂ hxB)),
     fun y hy ↦ (Finset.mem_union.mp
        (hsub (Finset.mem_union_right _ (mem_reparamDiagram.mpr ⟨y, hy, rfl⟩)))).elim
      (fun hyA ↦ False.elim (Finset.disjoint_left.mp hdisj (hT₁ hyA)
        (mem_reparamDiagram.mpr ⟨y, hS₂ hy, rfl⟩)))
      (fun hyT ↦ by rcases mem_reparamDiagram.mp hyT with ⟨z, hz, hzy⟩; exact hinj hzy ▸ hz)⟩
  have hbij_inj : Set.InjOn φ
      ((wellFormedSubdiagrams A.val ×ˢ wellFormedSubdiagrams B.val :
        Finset (GaussDiagram c × GaussDiagram c)) : Set _) := by
    rintro ⟨S₁, S₂⟩ h₁ ⟨T₁, T₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, mem_wellFormedSubdiagrams] at h₁ h₂
    have hST := hsub_pair h₁.1.1 h₁.2.1 h₂.1.1 h₂.2.1 heq.le
    have hTS := hsub_pair h₂.1.1 h₂.2.1 h₁.1.1 h₁.2.1 heq.symm.le
    exact Prod.ext (Finset.Subset.antisymm hST.1 hTS.1) (Finset.Subset.antisymm hST.2 hTS.2)
  have himg_wfs : wellFormedSubdiagrams (A * B).val =
      (wellFormedSubdiagrams A.val ×ˢ wellFormedSubdiagrams B.val).image φ := by
    ext S; simp only [mem_wellFormedSubdiagrams, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hSAB, _⟩
      let S₁ := S ∩ A.val
      let S₂ := B.val.filter (fun b ↦ b.reparam (CanonicalArrowDiagram.shiftBy A) ∈ S)
      have hsub₁ : S₁ ⊆ A.val := Finset.inter_subset_right
      have hsub₂ : S₂ ⊆ B.val := Finset.filter_subset _ _
      refine ⟨(S₁, S₂), ⟨⟨hsub₁, A.isWellFormed.subset hsub₁⟩,
        ⟨hsub₂, B.isWellFormed.subset hsub₂⟩⟩, ?_⟩
      ext x; simp only [φ, S₁, S₂, Finset.mem_union, Finset.mem_inter, mem_reparamDiagram,
        Finset.mem_filter]
      refine ⟨?_, fun hxS ↦ ?_⟩
      · rintro (⟨hxS, _⟩ | ⟨_, ⟨_, hxS⟩, rfl⟩) <;> exact hxS
      · rcases Finset.mem_union.mp (hSAB hxS) with hxA | hxB
        · exact Or.inl ⟨hxS, hxA⟩
        · rcases mem_reparamDiagram.mp hxB with ⟨b, hbB, rfl⟩; exact Or.inr ⟨b, ⟨hbB, hxS⟩, rfl⟩
    · rintro ⟨⟨S₁, S₂⟩, ⟨⟨hS₁, _⟩, ⟨hS₂, _⟩⟩, rfl⟩
      have hsub : φ (S₁, S₂) ⊆ (A * B).val :=
        Finset.union_subset_union hS₁ (Finset.image_subset_image hS₂)
      exact ⟨hsub, (A * B).isWellFormed.subset hsub⟩
  rw [subdiagramExpansion, himg_wfs, Finset.sum_image hbij_inj, Finset.sum_product,
    subdiagramExpansion, subdiagramExpansion, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
  dsimp only [φ]
  rw [toCanonical_union_shiftBy A B (mem_wellFormedSubdiagrams.mp hS₁).1
    (mem_wellFormedSubdiagrams.mp hS₂).1, MonoidAlgebra.single_mul_single, one_mul]

/-- Monoid homomorphism `CanonicalArrowDiagram c →* ArrowAlgebra c` induced by `I`. -/
@[expose] noncomputable def subdiagramExpansionMonoidHom (c : ℕ) :
    CanonicalArrowDiagram c →* ArrowAlgebra c where
  toFun A := subdiagramExpansion A.val
  map_one' := by rw [CanonicalArrowDiagram.val_one, subdiagramExpansion_empty]
  map_mul' := subdiagramExpansion_mul

@[simp, grind =]
lemma subdiagramExpansionMonoidHom_apply {c : ℕ} (A : CanonicalArrowDiagram c) :
    subdiagramExpansionMonoidHom c A = subdiagramExpansion A.val := rfl

/-- Right-evaluation linear functional `y ↦ ∑_{D} x(D) y(D)` associated to `x ∈ ArrowAlgebra c`. -/
@[expose] def arrowPairingRight {c : ℕ} (x : ArrowAlgebra c) : ArrowAlgebra c →ₗ[ℤ] ℤ where
  toFun y := x.coeff.sum (fun m a ↦ a * y.coeff m)
  map_add' y₁ y₂ := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]; exact Finsupp.sum_add
  map_smul' r y := by
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ mul_left_comm _ _ _

/-- Orthonormal `ℤ`-bilinear pairing `⟨x, y⟩ = ∑_{D ∈ D^can_c} x(D) y(D)` on `ArrowAlgebra c`. -/
@[expose] def arrowPairing (c : ℕ) : ArrowAlgebra c →ₗ[ℤ] ArrowAlgebra c →ₗ[ℤ] ℤ where
  toFun := arrowPairingRight
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change (x₁ + x₂).coeff.sum (fun m a ↦ a * y.coeff m) =
      x₁.coeff.sum (fun m a ↦ a * y.coeff m) + x₂.coeff.sum (fun m a ↦ a * y.coeff m)
    rw [MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  map_smul' r x := LinearMap.ext fun y ↦ by
    change (r • x).coeff.sum (fun m a ↦ a * y.coeff m) = r * x.coeff.sum (fun m a ↦ a * y.coeff m)
    rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_assoc]

@[simp, grind =]
lemma arrowPairing_single_left {c : ℕ} (A : CanonicalArrowDiagram c) (r : ℤ)
    (y : ArrowAlgebra c) : arrowPairing c (MonoidAlgebra.single A r) y = r * y.coeff A := by
  change (MonoidAlgebra.single A r).coeff.sum (fun m a ↦ a * y.coeff m) = r * y.coeff A
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- Symmetry of the orthonormal pairing on `ArrowAlgebra c`: `⟨x, y⟩ = ⟨y, x⟩`. -/
theorem arrowPairing_symm {c : ℕ} (x y : ArrowAlgebra c) :
    arrowPairing c x y = arrowPairing c y x := by
  change x.coeff.sum (fun m a ↦ a * y.coeff m) = y.coeff.sum (fun m b ↦ b * x.coeff m)
  rw [Finsupp.sum_of_support_subset x.coeff Finset.subset_union_left
      (fun m a ↦ a * y.coeff m) (fun _ _ ↦ zero_mul _),
    Finsupp.sum_of_support_subset y.coeff Finset.subset_union_right
      (fun m b ↦ b * x.coeff m) (fun _ _ ↦ zero_mul _)]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

@[simp, grind =]
lemma arrowPairing_single_right {c : ℕ} (x : ArrowAlgebra c)
    (B : CanonicalArrowDiagram c) (r : ℤ) :
    arrowPairing c x (MonoidAlgebra.single B r) = x.coeff B * r := by
  rw [arrowPairing_symm, arrowPairing_single_left, mul_comm]

lemma arrowPairing_single_single {c : ℕ} (A B : CanonicalArrowDiagram c) :
    arrowPairing c (MonoidAlgebra.single A 1) (MonoidAlgebra.single B 1) =
      if A = B then 1 else 0 := by
  rw [arrowPairing_single_left, one_mul, MonoidAlgebra.coeff_single]
  by_cases h : A = B <;> simp [h]

/-- Left non-degeneracy of the orthonormal pairing on `ArrowAlgebra c`. -/
theorem arrowPairing_eq_zero_left {c : ℕ} {x : ArrowAlgebra c}
    (h : ∀ y : ArrowAlgebra c, arrowPairing c x y = 0) : x = 0 := by
  apply MonoidAlgebra.coeff_inj.mp; ext A
  have hA := h (MonoidAlgebra.single A 1)
  rw [arrowPairing_single_right, mul_one] at hA; simpa using hA

/-- Right non-degeneracy of the orthonormal pairing on `ArrowAlgebra c`. -/
theorem arrowPairing_eq_zero_right {c : ℕ} {y : ArrowAlgebra c}
    (h : ∀ x : ArrowAlgebra c, arrowPairing c x y = 0) : y = 0 :=
  arrowPairing_eq_zero_left fun x ↦ by rw [arrowPairing_symm, h x]

/-- Subdiagram counting identity `⟨[S], I(D)⟩ = |{E ⊆ D : E well-formed and E_canon = S}|`. -/
theorem arrowPairing_single_subdiagramExpansion {c : ℕ} (S : CanonicalArrowDiagram c)
    (D : GaussDiagram c) :
    arrowPairing c (MonoidAlgebra.single S 1) (subdiagramExpansion D) =
      ((wellFormedSubdiagrams D).filter (fun E ↦ canonicalizeDiagram E = S.val)).card := by
  rw [subdiagramExpansion, map_sum]; simp only [arrowPairing_single_single]
  have hflt : ∑ E ∈ wellFormedSubdiagrams D, (if S = toCanonical E then (1 : ℤ) else 0) =
      ∑ E ∈ wellFormedSubdiagrams D, (if canonicalizeDiagram E = S.val then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun E hE ↦
      if_ctx_congr (by rw [Subtype.ext_iff,
        val_toCanonical_of_isWellFormed (mem_wellFormedSubdiagrams.mp hE).2, eq_comm])
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hflt, Finset.sum_boole]

end PaperLib.KnotTheory.Virtual
