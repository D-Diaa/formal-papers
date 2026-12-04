module

public import PaperLib.KnotTheory.Virtual.GaussParity.Linking
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Logic.Relation
public import TauCeti.KnotTheory.GaussCode.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases

/-!
# Canonical Polyak Algebra, Gauss-Code Bridge, and Finite-Type Invariants

This file connects `TauCeti.BasedOrientedGaussCode` to well-formed `1`-component Gauss diagrams,
defines the unlabeled Gauss Reidemeister step relation and the Reidemeister relation submodule
`reidemeisterSubmodule c ≤ ArrowAlgebra c` on canonical arrow diagrams, constructs the Polyak
algebra `polyakAlgebra c` as the orthogonal complement under `arrowPairing` together with its
degree truncations `truncatedPolyakAlgebra c n`, proves invariance of `gpvInvariant` under full
`GaussReidemeisterEquiv`, establishes degree-`1` vanishing for `1`-component knots (`c = 1`), and
constructs a non-constant degree-`1` Polyak invariant recovering `lk12` on `2`-component links
(`c = 2`).

## Main definitions

* `PaperLib.KnotTheory.Virtual.ofBasedOrientedGaussCode`: bridge from
  `TauCeti.BasedOrientedGaussCode n` to `1`-component Gauss diagrams.
* `PaperLib.KnotTheory.Virtual.IsGaussReidemeisterStep`,
  `PaperLib.KnotTheory.Virtual.IsGaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.reidemeisterGenerators`,
  `PaperLib.KnotTheory.Virtual.reidemeisterSubmodule`,
  `PaperLib.KnotTheory.Virtual.polyakAlgebra`,
  `PaperLib.KnotTheory.Virtual.truncateLe`,
  `PaperLib.KnotTheory.Virtual.truncateLt`,
  `PaperLib.KnotTheory.Virtual.truncatedPolyakAlgebra`: Gauss Reidemeister steps, canonical Polyak
  algebra `P_c ≤ ArrowAlgebra c`, and degree-`n` truncations `P_{c, n}`.
* `PaperLib.KnotTheory.Virtual.gpvInvariant`: Goussarov--Polyak--Viro integer invariant
  `φ_A(D) = ⟨A, I(D)⟩`.
* `PaperLib.KnotTheory.Virtual.canonicalInterArrow`,
  `PaperLib.KnotTheory.Virtual.lk12PolyakElem`: canonical inter-component arrow and degree-`1`
  Polyak element realizing the directed linking number `lk12`.

## Main results

* `PaperLib.KnotTheory.Virtual.isWellFormed_ofBasedOrientedGaussCode`,
  `PaperLib.KnotTheory.Virtual.card_ofBasedOrientedGaussCode`,
  `PaperLib.KnotTheory.Virtual.sum_signInt_ofBasedOrientedGaussCode`: well-formedness,
  cardinality, and writhe recovery for `ofBasedOrientedGaussCode`.
* `PaperLib.KnotTheory.Virtual.equivalence_isGaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.IsGaussReidemeisterEquiv.toGaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.sub_mem_reidemeisterSubmodule_of_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.mem_polyakAlgebra_iff`,
  `PaperLib.KnotTheory.Virtual.mem_polyakAlgebra_iff_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.truncatedPolyakAlgebra_le_polyakAlgebra`: equivalence, full
  Reidemeister invariance characterization of `P_c`, and truncation inclusion.
* `PaperLib.KnotTheory.Virtual.gpvInvariant_eq_of_gaussReidemeisterEquiv`,
  `PaperLib.KnotTheory.Virtual.gpvInvariant_eq_of_mem_truncatedPolyakAlgebra`: full
  `GaussReidemeisterEquiv` invariance of GPV finite-type invariants.
* `PaperLib.KnotTheory.Virtual.polyakAlgebra_coeff_eq_zero_of_card_eq_one`,
  `PaperLib.KnotTheory.Virtual.eq_zero_of_mem_polyakAlgebra_of_degree_eq_one`: degree-`1`
  vanishing for `1`-component knots (`c = 1`).
* `PaperLib.KnotTheory.Virtual.gpvInvariant_lk12PolyakElem`,
  `PaperLib.KnotTheory.Virtual.lk12PolyakElem_mem_truncatedPolyakAlgebra`,
  `PaperLib.KnotTheory.Virtual.exists_mem_polyakAlgebra_nonconstant_gpvInvariant`: non-constant
  degree-`1` Polyak invariant on `2`-component links (`c = 2`).

## References

* L. H. Kauffman, *Virtual knot theory*, European J. Combin. **20** (1999), 663–690,
  DOI `10.1006/eujc.1999.0314`.
* M. Goussarov, M. Polyak, and O. Viro, *Finite-type invariants of classical and virtual knots*,
  Topology **39** (2000), no. 5, 1045–1068, DOI `10.1016/s0040-9383(99)00054-3`.
* M. Polyak, *On the Algebra of Arrow Diagrams*, Lett. Math. Phys. **51** (2000), no. 4, 275–291,
  DOI `10.1023/a:1007689222547`.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants* (2012),
  Cambridge University Press, DOI `10.1017/cbo9781139107846`.

## Tags

virtual knot, Gauss diagram, Gauss code, arrow algebra, Polyak algebra, finite-type invariant
-/

public section

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 1: Bridge from `TauCeti.BasedOrientedGaussCode` to `GaussDiagram 1` -/

/-- The `1`-component Gauss diagram associated to a based oriented Gauss code. -/
noncomputable def ofBasedOrientedGaussCode {n : ℕ}
    (G : TauCeti.BasedOrientedGaussCode n) : GaussDiagram 1 :=
  Finset.univ.image fun k : Fin n ↦
    ⟨0, (G.visitDataEquiv.symm (k, true)).val, 0, (G.visitDataEquiv.symm (k, false)).val,
      decide (G.sign k = 1)⟩

lemma ofBasedOrientedGaussCode_def {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n) :
    ofBasedOrientedGaussCode G = Finset.univ.image fun k : Fin n ↦
      ⟨0, (G.visitDataEquiv.symm (k, true)).val, 0, (G.visitDataEquiv.symm (k, false)).val,
        decide (G.sign k = 1)⟩ := by rfl

@[simp, grind =]
lemma mem_ofBasedOrientedGaussCode {n : ℕ} {G : TauCeti.BasedOrientedGaussCode n}
    {a : GaussArrow 1} :
    a ∈ ofBasedOrientedGaussCode G ↔ ∃ k : Fin n,
      (⟨0, (G.visitDataEquiv.symm (k, true)).val, 0, (G.visitDataEquiv.symm (k, false)).val,
        decide (G.sign k = 1)⟩ : GaussArrow 1) = a := by
  simp [ofBasedOrientedGaussCode]

@[simp, grind =]
lemma ofBasedOrientedGaussCode_empty :
    ofBasedOrientedGaussCode TauCeti.BasedOrientedGaussCode.empty = ∅ := by
  ext a; simp

private lemma ofBasedOrientedGaussCode_arrow_injective {n : ℕ}
    (G : TauCeti.BasedOrientedGaussCode n) :
    Function.Injective fun k : Fin n ↦
      (⟨0, (G.visitDataEquiv.symm (k, true)).val, 0, (G.visitDataEquiv.symm (k, false)).val,
        decide (G.sign k = 1)⟩ : GaussArrow 1) := by
  intro k₁ k₂ h
  have hval : (G.visitDataEquiv.symm (k₁, true)).val = (G.visitDataEquiv.symm (k₂, true)).val :=
    congrArg GaussArrow.tailPos h
  have hpair : (k₁, true) = (k₂, true) := G.visitDataEquiv.symm.injective (Fin.ext hval)
  exact congrArg Prod.fst hpair

/-- Every Gauss diagram arising from a `TauCeti.BasedOrientedGaussCode` is well-formed. -/
theorem isWellFormed_ofBasedOrientedGaussCode {n : ℕ}
    (G : TauCeti.BasedOrientedGaussCode n) :
    (ofBasedOrientedGaussCode G).IsWellFormed := by
  rw [GaussDiagram.isWellFormed_iff]
  refine ⟨?_, ?_⟩
  · intro a ha
    rcases mem_ofBasedOrientedGaussCode.mp ha with ⟨k, rfl⟩
    rw [GaussArrow.isNonDegenerate_iff]
    intro h
    have hval : (G.visitDataEquiv.symm (k, true)).val = (G.visitDataEquiv.symm (k, false)).val :=
      congrArg Prod.snd h
    have hpair : (k, true) = (k, false) := G.visitDataEquiv.symm.injective (Fin.ext hval)
    cases congrArg Prod.snd hpair
  · intro a ha b hb hne
    rcases mem_ofBasedOrientedGaussCode.mp ha with ⟨k₁, rfl⟩
    rcases mem_ofBasedOrientedGaussCode.mp hb with ⟨k₂, rfl⟩
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
    have hdisj (b₁ b₂ : Bool) :
        (G.visitDataEquiv.symm (k₁, b₁)).val ≠ (G.visitDataEquiv.symm (k₂, b₂)).val := by
      intro hval
      exact hk (congrArg Prod.fst (G.visitDataEquiv.symm.injective (Fin.ext hval)))
    rw [GaussArrow.disjointEndpoints_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact hdisj _ _ (congrArg Prod.snd h)

/-- The Gauss diagram of an `n`-crossing based oriented Gauss code has `n` arrows. -/
@[simp, grind =]
theorem card_ofBasedOrientedGaussCode {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n) :
    (ofBasedOrientedGaussCode G).card = n := by
  rw [ofBasedOrientedGaussCode_def,
    Finset.card_image_of_injective _ (ofBasedOrientedGaussCode_arrow_injective G),
    Finset.card_univ, Fintype.card_fin]

/-- Summing crossing signs over `ofBasedOrientedGaussCode G` recovers `G.writhe`. -/
@[simp, grind =]
theorem sum_signInt_ofBasedOrientedGaussCode {n : ℕ} (G : TauCeti.BasedOrientedGaussCode n) :
    ∑ a ∈ ofBasedOrientedGaussCode G, a.signInt = G.writhe := by
  rw [ofBasedOrientedGaussCode_def,
    Finset.sum_image (fun _ _ _ _ h ↦ ofBasedOrientedGaussCode_arrow_injective G h),
    TauCeti.BasedOrientedGaussCode.writhe_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [GaussArrow.signInt_mk]
  rcases Int.units_eq_one_or (G.sign k) with h | h <;> simp [h]

/-! ### Part 2: Canonical Polyak Algebra and Degree Truncations -/

/-- Single unlabeled based Gauss Reidemeister step (`Ω₁`, `Ω₂`, or `Ω₃`). -/
inductive IsGaussReidemeisterStep {c : ℕ} : GaussDiagram c → GaussDiagram c → Prop
  | omega1 {a D} : IsIsolatedArrow a D → IsGaussReidemeisterStep D (insert a D)
  | omega2 {aPos aNeg D} :
      IsOmega2Pair aPos aNeg D → IsGaussReidemeisterStep D (insert aPos (insert aNeg D))
  | omega3 {D D'} : IsOmega3Move D D' → IsGaussReidemeisterStep D D'

/-- Every single Gauss Reidemeister step implies `GaussReidemeisterEquiv`. -/
lemma IsGaussReidemeisterStep.toGaussReidemeisterEquiv {c : ℕ} {D D' : GaussDiagram c}
    (h : IsGaussReidemeisterStep D D') : GaussReidemeisterEquiv D D' := by
  cases h with
  | omega1 h₁ => exact GaussReidemeisterEquiv.omega1 h₁
  | omega2 h₂ => exact GaussReidemeisterEquiv.omega2 h₂
  | omega3 h₃ => exact GaussReidemeisterEquiv.omega3 h₃

/-- Equivalence relation generated by single unlabeled Gauss Reidemeister steps. -/
def IsGaussReidemeisterEquiv {c : ℕ} : GaussDiagram c → GaussDiagram c → Prop :=
  Relation.EqvGen IsGaussReidemeisterStep

/-- `IsGaussReidemeisterEquiv` is an equivalence relation on `GaussDiagram c`. -/
theorem equivalence_isGaussReidemeisterEquiv (c : ℕ) : Equivalence (@IsGaussReidemeisterEquiv c) :=
  Relation.EqvGen.is_equivalence _

/-- Unlabeled step equivalence implies full `GaussReidemeisterEquiv`. -/
theorem IsGaussReidemeisterEquiv.toGaussReidemeisterEquiv {c : ℕ} {D D' : GaussDiagram c}
    (h : IsGaussReidemeisterEquiv D D') : GaussReidemeisterEquiv D D' := by
  induction h with
  | rel _ _ hstep => exact hstep.toGaussReidemeisterEquiv
  | refl _ => exact GaussReidemeisterEquiv.refl _
  | symm _ _ _ ih => exact GaussReidemeisterEquiv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact GaussReidemeisterEquiv.trans ih₁ ih₂

/-- Generating set `{ I(D') - I(D) | D →_Ω D' }` of the Reidemeister submodule in
`ArrowAlgebra c`. -/
def reidemeisterGenerators (c : ℕ) : Set (ArrowAlgebra c) :=
  { x | ∃ D D', IsGaussReidemeisterStep D D' ∧
      x = subdiagramExpansion D' - subdiagramExpansion D }

@[simp, grind =]
lemma mem_reidemeisterGenerators {c : ℕ} {x : ArrowAlgebra c} :
    x ∈ reidemeisterGenerators c ↔ ∃ D D', IsGaussReidemeisterStep D D' ∧
      x = subdiagramExpansion D' - subdiagramExpansion D := Iff.rfl

/-- The Reidemeister relation submodule `R_c ≤ ArrowAlgebra c` spanned by Reidemeister move
differences `I(D') - I(D)`. -/
noncomputable def reidemeisterSubmodule (c : ℕ) : Submodule ℤ (ArrowAlgebra c) :=
  Submodule.span ℤ (reidemeisterGenerators c)

/-- Every single Gauss Reidemeister step difference belongs to `reidemeisterSubmodule c`. -/
lemma sub_mem_reidemeisterSubmodule {c : ℕ} {D D' : GaussDiagram c}
    (h : IsGaussReidemeisterStep D D') :
    subdiagramExpansion D' - subdiagramExpansion D ∈ reidemeisterSubmodule c :=
  Submodule.subset_span ⟨D, D', h, rfl⟩

/-- Every full `GaussReidemeisterEquiv` difference `I(D') - I(D)` (including strictly monotone
reparametrizations) belongs to `reidemeisterSubmodule c`. -/
theorem sub_mem_reidemeisterSubmodule_of_gaussReidemeisterEquiv {c : ℕ} {D D' : GaussDiagram c}
    (h : GaussReidemeisterEquiv D D') :
    subdiagramExpansion D' - subdiagramExpansion D ∈ reidemeisterSubmodule c := by
  induction h with
  | refl _ =>
    rw [sub_self]
    exact (reidemeisterSubmodule c).zero_mem
  | symm _ ih =>
    rw [← neg_sub]
    exact (reidemeisterSubmodule c).neg_mem ih
  | trans _ _ ih₁ ih₂ =>
    rw [← sub_add_sub_cancel (subdiagramExpansion _) (subdiagramExpansion _)
      (subdiagramExpansion _)]
    exact (reidemeisterSubmodule c).add_mem ih₂ ih₁
  | omega1 h₁ => exact sub_mem_reidemeisterSubmodule (IsGaussReidemeisterStep.omega1 h₁)
  | omega2 h₂ => exact sub_mem_reidemeisterSubmodule (IsGaussReidemeisterStep.omega2 h₂)
  | omega3 h₃ => exact sub_mem_reidemeisterSubmodule (IsGaussReidemeisterStep.omega3 h₃)
  | reparam hf =>
    rw [subdiagramExpansion_reparamDiagram hf, sub_self]
    exact (reidemeisterSubmodule c).zero_mem

/-- The Polyak algebra `P_c ≤ ArrowAlgebra c`, defined as the orthogonal complement of
`reidemeisterSubmodule c` under `arrowPairing c`. -/
def polyakAlgebra (c : ℕ) : Submodule ℤ (ArrowAlgebra c) where
  carrier := { A | ∀ R ∈ reidemeisterSubmodule c, arrowPairing c A R = 0 }
  add_mem' {A B} hA hB R hR := by
    rw [map_add, LinearMap.add_apply, hA R hR, hB R hR, add_zero]
  zero_mem' R _ := by simp
  smul_mem' r {A} hA R hR := by
    rw [map_smul, LinearMap.smul_apply, hA R hR, smul_zero]

lemma mem_polyakAlgebra_iff_forall_mem_reidemeisterSubmodule {c : ℕ} {A : ArrowAlgebra c} :
    A ∈ polyakAlgebra c ↔ ∀ R ∈ reidemeisterSubmodule c, arrowPairing c A R = 0 := Iff.rfl

/-- Characterization of `polyakAlgebra c` by invariance across all single Reidemeister steps. -/
theorem mem_polyakAlgebra_iff {c : ℕ} {A : ArrowAlgebra c} :
    A ∈ polyakAlgebra c ↔ ∀ D D', IsGaussReidemeisterStep D D' →
      arrowPairing c A (subdiagramExpansion D') =
        arrowPairing c A (subdiagramExpansion D) := by
  refine ⟨fun hA D D' hstep ↦ ?_, fun hA R hR ↦ ?_⟩
  · have h0 := hA _ (sub_mem_reidemeisterSubmodule hstep)
    rwa [map_sub, sub_eq_zero] at h0
  · refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hR
    · rintro x ⟨D, D', hstep, rfl⟩
      rw [map_sub, sub_eq_zero]
      exact hA D D' hstep
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro r x _ hx
      rw [map_smul, hx, smul_zero]

/-- Characterization of `polyakAlgebra c` by invariance under full `GaussReidemeisterEquiv`. -/
theorem mem_polyakAlgebra_iff_gaussReidemeisterEquiv {c : ℕ} {A : ArrowAlgebra c} :
    A ∈ polyakAlgebra c ↔ ∀ D D', GaussReidemeisterEquiv D D' →
      arrowPairing c A (subdiagramExpansion D') =
        arrowPairing c A (subdiagramExpansion D) := by
  refine ⟨fun hA D D' h ↦ ?_, fun hA ↦ mem_polyakAlgebra_iff.mpr fun D D' hstep ↦
    hA D D' hstep.toGaussReidemeisterEquiv⟩
  have h0 := hA _ (sub_mem_reidemeisterSubmodule_of_gaussReidemeisterEquiv h)
  rwa [map_sub, sub_eq_zero] at h0

/-- Linear truncation retaining only canonical arrow diagrams with at most `n` arrows. -/
noncomputable def truncateLe {c : ℕ} (n : ℕ) : ArrowAlgebra c →ₗ[ℤ] ArrowAlgebra c where
  toFun x := MonoidAlgebra.ofCoeff (x.coeff.filter fun D : CanonicalArrowDiagram c ↦ D.card ≤ n)
  map_add' x y := by
    apply MonoidAlgebra.coeff_inj.mp
    ext D
    simp [MonoidAlgebra.coeff_add, Finsupp.filter_apply]
  map_smul' r x := by
    apply MonoidAlgebra.coeff_inj.mp
    ext D
    simp only [RingHom.id_apply, MonoidAlgebra.coeff_smul, Finsupp.filter_apply,
      Finsupp.smul_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp, grind =]
lemma truncateLe_coeff {c : ℕ} (n : ℕ) (x : ArrowAlgebra c) (D : CanonicalArrowDiagram c) :
    (truncateLe n x).coeff D = if D.card ≤ n then x.coeff D else 0 := by
  change (MonoidAlgebra.ofCoeff
    (x.coeff.filter fun D : CanonicalArrowDiagram c ↦ D.card ≤ n)).coeff D = _
  rw [MonoidAlgebra.coeff_ofCoeff,
    Finsupp.filter_apply (fun D : CanonicalArrowDiagram c ↦ D.card ≤ n) x.coeff D]

/-- Linear truncation retaining only canonical arrow diagrams with strictly fewer than `n`
arrows. -/
noncomputable def truncateLt {c : ℕ} (n : ℕ) : ArrowAlgebra c →ₗ[ℤ] ArrowAlgebra c where
  toFun x := MonoidAlgebra.ofCoeff (x.coeff.filter fun D : CanonicalArrowDiagram c ↦ D.card < n)
  map_add' x y := by
    apply MonoidAlgebra.coeff_inj.mp
    ext D
    simp [MonoidAlgebra.coeff_add, Finsupp.filter_apply]
  map_smul' r x := by
    apply MonoidAlgebra.coeff_inj.mp
    ext D
    simp only [RingHom.id_apply, MonoidAlgebra.coeff_smul, Finsupp.filter_apply,
      Finsupp.smul_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp, grind =]
lemma truncateLt_coeff {c : ℕ} (n : ℕ) (x : ArrowAlgebra c) (D : CanonicalArrowDiagram c) :
    (truncateLt n x).coeff D = if D.card < n then x.coeff D else 0 := by
  change (MonoidAlgebra.ofCoeff
    (x.coeff.filter fun D : CanonicalArrowDiagram c ↦ D.card < n)).coeff D = _
  rw [MonoidAlgebra.coeff_ofCoeff,
    Finsupp.filter_apply (fun D : CanonicalArrowDiagram c ↦ D.card < n) x.coeff D]

/-- The degree-`n` truncated Polyak algebra `P_{c, n} ≤ P_c` of elements supported on canonical
arrow diagrams of cardinality `≤ n`. -/
def truncatedPolyakAlgebra (c n : ℕ) : Submodule ℤ (ArrowAlgebra c) where
  carrier := { A | A ∈ polyakAlgebra c ∧ ∀ D : CanonicalArrowDiagram c, n < D.card → A.coeff D = 0 }
  add_mem' {A B} hA hB := ⟨(polyakAlgebra c).add_mem hA.1 hB.1, fun D hD ↦ by
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hA.2 D hD, hB.2 D hD, add_zero]⟩
  zero_mem' := ⟨(polyakAlgebra c).zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' r {A} hA := ⟨(polyakAlgebra c).smul_mem r hA.1, fun D hD ↦ by
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hA.2 D hD, smul_zero]⟩

@[grind =]
lemma mem_truncatedPolyakAlgebra_iff {c n : ℕ} {A : ArrowAlgebra c} :
    A ∈ truncatedPolyakAlgebra c n ↔
      A ∈ polyakAlgebra c ∧ ∀ D : CanonicalArrowDiagram c, n < D.card → A.coeff D = 0 :=
  Iff.rfl

/-- Every degree-`n` truncated Polyak element belongs to the full Polyak algebra `P_c`. -/
lemma truncatedPolyakAlgebra_le_polyakAlgebra (c n : ℕ) :
    truncatedPolyakAlgebra c n ≤ polyakAlgebra c := fun _ h ↦ h.1

/-- Elements of `truncatedPolyakAlgebra c n` are fixed by `truncateLe n`. -/
lemma truncateLe_eq_self_of_mem_truncatedPolyakAlgebra {c n : ℕ} {A : ArrowAlgebra c}
    (hA : A ∈ truncatedPolyakAlgebra c n) : truncateLe n A = A := by
  apply MonoidAlgebra.coeff_inj.mp
  ext D
  rw [truncateLe_coeff]
  split_ifs with hle
  · rfl
  · exact (hA.2 D (Nat.lt_of_not_ge hle)).symm

/-! ### Part 3: GPV Finite-Type Invariants and Degree-1 Vanishing for Knots -/

/-- Goussarov--Polyak--Viro integer invariant `φ_A(D) = ⟨A, I(D)⟩`. -/
noncomputable def gpvInvariant {c : ℕ} (A : ArrowAlgebra c) (D : GaussDiagram c) : ℤ :=
  arrowPairing c A (subdiagramExpansion D)

@[simp, grind =]
theorem gpvInvariant_empty {c : ℕ} (A : ArrowAlgebra c) :
    gpvInvariant A (∅ : GaussDiagram c) = A.coeff 1 := by
  rw [gpvInvariant, subdiagramExpansion_empty, MonoidAlgebra.one_def,
    arrowPairing_single_right, mul_one]

/-- Reparametrizing `D` strictly monotonically preserves `gpvInvariant A D` for every
`A : ArrowAlgebra c`. -/
theorem gpvInvariant_reparamDiagram {c : ℕ} (A : ArrowAlgebra c) {f : Fin c → ℕ → ℕ}
    (hf : ∀ i, StrictMono (f i)) (D : GaussDiagram c) :
    gpvInvariant A (reparamDiagram f D) = gpvInvariant A D := by
  rw [gpvInvariant, gpvInvariant, subdiagramExpansion_reparamDiagram hf]

/-- Any element of `polyakAlgebra c` defines an invariant of single Reidemeister steps. -/
theorem gpvInvariant_eq_of_isGaussReidemeisterStep {c : ℕ} {A : ArrowAlgebra c}
    (hA : A ∈ polyakAlgebra c) {D D' : GaussDiagram c} (h : IsGaussReidemeisterStep D D') :
    gpvInvariant A D = gpvInvariant A D' :=
  ((mem_polyakAlgebra_iff.mp hA) D D' h).symm

/-- Any element of `polyakAlgebra c` defines an invariant of `IsGaussReidemeisterEquiv`. -/
theorem gpvInvariant_eq_of_isGaussReidemeisterEquiv {c : ℕ} {A : ArrowAlgebra c}
    (hA : A ∈ polyakAlgebra c) {D D' : GaussDiagram c} (h : IsGaussReidemeisterEquiv D D') :
    gpvInvariant A D = gpvInvariant A D' :=
  ((mem_polyakAlgebra_iff_gaussReidemeisterEquiv.mp hA) D D' h.toGaussReidemeisterEquiv).symm

/-- Any element of `polyakAlgebra c` defines an invariant of full `GaussReidemeisterEquiv`. -/
theorem gpvInvariant_eq_of_gaussReidemeisterEquiv {c : ℕ} {A : ArrowAlgebra c}
    (hA : A ∈ polyakAlgebra c) {D D' : GaussDiagram c} (h : GaussReidemeisterEquiv D D') :
    gpvInvariant A D = gpvInvariant A D' :=
  ((mem_polyakAlgebra_iff_gaussReidemeisterEquiv.mp hA) D D' h).symm

/-- Any element of `truncatedPolyakAlgebra c n` defines an invariant of full
`GaussReidemeisterEquiv`. -/
theorem gpvInvariant_eq_of_mem_truncatedPolyakAlgebra {c n : ℕ} {A : ArrowAlgebra c}
    (hA : A ∈ truncatedPolyakAlgebra c n) {D D' : GaussDiagram c}
    (h : GaussReidemeisterEquiv D D') :
    gpvInvariant A D = gpvInvariant A D' :=
  gpvInvariant_eq_of_gaussReidemeisterEquiv (truncatedPolyakAlgebra_le_polyakAlgebra c n hA) h

private lemma card_canonicalizeDiagram {c : ℕ} (D : GaussDiagram c) :
    (canonicalizeDiagram D).card = D.card := by
  have h1 : (canonicalizeDiagram D).card ≤ D.card := by
    rw [canonicalizeDiagram_def, reparamDiagram_def]
    exact Finset.card_image_le
  have h2 : D.card ≤ (canonicalizeDiagram D).card := by
    conv_lhs => rw [← reparamDiagram_unrankPositions_canonicalizeDiagram D, reparamDiagram_def]
    exact Finset.card_image_le
  exact le_antisymm h1 h2

private lemma toCanonical_val {c : ℕ} (S : CanonicalArrowDiagram c) : toCanonical S.val = S :=
  Subtype.ext <| by
    rw [val_toCanonical_of_isWellFormed S.isWellFormed, S.canonicalizeDiagram_val]

private lemma singleton_isWellFormed_of_isNonDegenerate {c : ℕ} {a : GaussArrow c}
    (ha : a.IsNonDegenerate) : ({a} : GaussDiagram c).IsWellFormed := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hx]
    exact ha
  · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
    exact absurd rfl hne

/-- Degree-`1` vanishing for knots (`c = 1`): every `A ∈ polyakAlgebra 1` has vanishing
coefficient on every `1`-arrow canonical diagram `S`. -/
theorem polyakAlgebra_coeff_eq_zero_of_card_eq_one {A : ArrowAlgebra 1}
    (hA : A ∈ polyakAlgebra 1) {S : CanonicalArrowDiagram 1} (hS : S.card = 1) :
    A.coeff S = 0 := by
  rcases Finset.card_eq_one.mp hS with ⟨a, ha_eq⟩
  have hwf := S.isWellFormed
  rw [ha_eq] at hwf
  have ha : a.IsNonDegenerate := hwf.isNonDegenerate (Finset.mem_singleton_self a)
  have hcomp : a.tailComp = a.headComp := Subsingleton.elim _ _
  have hpos : a.tailPos ≠ a.headPos := fun hp ↦ by
    rw [GaussArrow.isNonDegenerate_iff, GaussArrow.tailEndpoint_def,
      GaussArrow.headEndpoint_def] at ha
    exact ha (Prod.ext hcomp hp)
  have hiso : IsIsolatedArrow a (∅ : GaussDiagram 1) := by
    rw [isIsolatedArrow_iff]
    exact ⟨Finset.notMem_empty a, hcomp, hpos, fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)⟩
  have hstep : IsGaussReidemeisterStep (∅ : GaussDiagram 1) S.val := by
    have hins : insert a (∅ : GaussDiagram 1) = S.val := by
      rw [ha_eq]
      ext
      simp
    exact hins ▸ IsGaussReidemeisterStep.omega1 hiso
  have heq := (mem_polyakAlgebra_iff.mp hA) ∅ S.val hstep
  have hwfs : wellFormedSubdiagrams S.val = {∅, S.val} := by
    ext E
    rw [mem_wellFormedSubdiagrams, ha_eq, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hE, _⟩ ↦ hE, fun hE ↦ ⟨hE, ?_⟩⟩
    rcases hE with rfl | rfl
    · exact GaussDiagram.isWellFormed_empty
    · exact hwf
  have hne : (∅ : GaussDiagram 1) ≠ S.val := fun h ↦ by
    rw [ha_eq] at h
    exact (Finset.singleton_ne_empty a).symm h
  have hsub : subdiagramExpansion S.val = 1 + MonoidAlgebra.single S 1 := by
    rw [subdiagramExpansion_def, hwfs, Finset.sum_pair hne, toCanonical_empty,
      MonoidAlgebra.one_def, toCanonical_val S]
  rw [hsub, map_add, subdiagramExpansion_empty, MonoidAlgebra.one_def,
    arrowPairing_single_right, arrowPairing_single_right, mul_one, mul_one] at heq
  omega

/-- Every element of `polyakAlgebra 1` supported solely on `1`-arrow canonical diagrams is zero. -/
theorem eq_zero_of_mem_polyakAlgebra_of_degree_eq_one {A : ArrowAlgebra 1}
    (hA : A ∈ polyakAlgebra 1)
    (hdeg : ∀ S : CanonicalArrowDiagram 1, A.coeff S ≠ 0 → S.card = 1) : A = 0 := by
  apply MonoidAlgebra.coeff_inj.mp
  ext S
  by_contra hne
  exact hne (polyakAlgebra_coeff_eq_zero_of_card_eq_one hA (hdeg S hne))

/-! ### Part 4: Nontriviality, Degree-0 Witness, and Non-Constant Linking Invariant -/

/-- The unit basis diagram `1 ∈ ArrowAlgebra c` belongs to `polyakAlgebra c`. -/
theorem one_mem_polyakAlgebra (c : ℕ) : (1 : ArrowAlgebra c) ∈ polyakAlgebra c := by
  rw [mem_polyakAlgebra_iff]
  intro D D' _
  have hval (E : GaussDiagram c) : arrowPairing c (1 : ArrowAlgebra c) (subdiagramExpansion E) =
      ((wellFormedSubdiagrams E).filter (fun F ↦ canonicalizeDiagram F = ∅)).card := by
    rw [MonoidAlgebra.one_def, arrowPairing_single_subdiagramExpansion,
      CanonicalArrowDiagram.val_one]
  have hflt (E : GaussDiagram c) :
      (wellFormedSubdiagrams E).filter (fun F ↦ canonicalizeDiagram F = ∅) = {∅} := by
    ext F
    simp only [Finset.mem_filter, mem_wellFormedSubdiagrams, Finset.mem_singleton]
    refine ⟨fun ⟨_, hcan⟩ ↦ ?_, ?_⟩
    · have hcard : F.card = 0 := by rw [← card_canonicalizeDiagram F, hcan, Finset.card_empty]
      exact Finset.card_eq_zero.mp hcard
    · rintro rfl
      exact ⟨⟨Finset.empty_subset _, GaussDiagram.isWellFormed_empty⟩, canonicalizeDiagram_empty⟩
  rw [hval D', hval D, hflt D', hflt D]

/-- The unit basis diagram `1 ∈ ArrowAlgebra c` belongs to `truncatedPolyakAlgebra c n` for every
`n`. -/
theorem one_mem_truncatedPolyakAlgebra (c n : ℕ) :
    (1 : ArrowAlgebra c) ∈ truncatedPolyakAlgebra c n := by
  rw [mem_truncatedPolyakAlgebra_iff]
  refine ⟨one_mem_polyakAlgebra c, fun D hD ↦ ?_⟩
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne fun hEq ↦ by subst hEq; simp at hD]

/-- Evaluating the GPV invariant of `1 : ArrowAlgebra c` on any Gauss diagram yields `1`. -/
@[simp, grind =]
theorem gpvInvariant_one {c : ℕ} (D : GaussDiagram c) :
    gpvInvariant (1 : ArrowAlgebra c) D = 1 := by
  rw [gpvInvariant, MonoidAlgebra.one_def, arrowPairing_single_subdiagramExpansion,
    CanonicalArrowDiagram.val_one]
  have hflt : (wellFormedSubdiagrams D).filter (fun F ↦ canonicalizeDiagram F = ∅) = {∅} := by
    ext F
    simp only [Finset.mem_filter, mem_wellFormedSubdiagrams, Finset.mem_singleton]
    refine ⟨fun ⟨_, hcan⟩ ↦ ?_, ?_⟩
    · have hcard : F.card = 0 := by rw [← card_canonicalizeDiagram F, hcan, Finset.card_empty]
      exact Finset.card_eq_zero.mp hcard
    · rintro rfl
      exact ⟨⟨Finset.empty_subset _, GaussDiagram.isWellFormed_empty⟩, canonicalizeDiagram_empty⟩
  rw [hflt, Finset.card_singleton]
  rfl

/-- Non-vacuity witness: `polyakAlgebra c` is nontrivial. -/
instance instNontrivialPolyakAlgebra (c : ℕ) : Nontrivial (polyakAlgebra c) where
  exists_pair_ne := ⟨⟨0, (polyakAlgebra c).zero_mem⟩, ⟨1, one_mem_polyakAlgebra c⟩, fun h ↦ by
    have h0 := congrArg (fun x : polyakAlgebra c ↦ x.val.coeff 1) h
    simp at h0⟩

/-- Non-tautology witness: there exists a `1`-arrow canonical diagram whose basis element lies
outside `polyakAlgebra 1`. -/
theorem exists_single_card_one_notMem_polyakAlgebra :
    ∃ S : CanonicalArrowDiagram 1, S.card = 1 ∧ MonoidAlgebra.single S 1 ∉ polyakAlgebra 1 := by
  let S : CanonicalArrowDiagram 1 := toCanonical ({⟨0, 0, 0, 1, true⟩} : GaussDiagram 1)
  have ha : (⟨0, 0, 0, 1, true⟩ : GaussArrow 1).IsNonDegenerate := by decide
  have hw := singleton_isWellFormed_of_isNonDegenerate ha
  have hcard : S.card = 1 := by
    rw [CanonicalArrowDiagram.card_def, val_toCanonical_of_isWellFormed hw,
      card_canonicalizeDiagram, Finset.card_singleton]
  refine ⟨S, hcard, fun hmem ↦ ?_⟩
  have h0 := polyakAlgebra_coeff_eq_zero_of_card_eq_one hmem hcard
  simp at h0

/-- Canonical `1`-arrow `2`-component diagram `{(0, 0, 1, 0, s)}` with over-strand on component
`0` and under-strand on component `1`. -/
noncomputable def canonicalInterArrow (s : Bool) : CanonicalArrowDiagram 2 :=
  toCanonical ({⟨0, 0, 1, 0, s⟩} : GaussDiagram 2)

lemma val_canonicalInterArrow (s : Bool) :
    (canonicalInterArrow s).val = {⟨0, 0, 1, 0, s⟩} := by
  have ha : (⟨0, 0, 1, 0, s⟩ : GaussArrow 2).IsNonDegenerate := by
    simp [GaussArrow.isNonDegenerate_iff]
  have hw := singleton_isWellFormed_of_isNonDegenerate ha
  rw [canonicalInterArrow, val_toCanonical_of_isWellFormed hw, canonicalizeDiagram_def,
    reparamDiagram_def, Finset.image_singleton]
  have hr0 : endpointRank ({⟨0, 0, 1, 0, s⟩} : GaussDiagram 2) 0 0 = 0 := by
    simp [endpointRank_def]
  have hr1 : endpointRank ({⟨0, 0, 1, 0, s⟩} : GaussDiagram 2) 1 0 = 0 := by
    simp [endpointRank_def]
  simp [GaussArrow.reparam_def, hr0, hr1]

@[simp, grind =]
lemma card_canonicalInterArrow (s : Bool) : (canonicalInterArrow s).card = 1 := by
  rw [CanonicalArrowDiagram.card_def, val_canonicalInterArrow, Finset.card_singleton]

lemma canonicalInterArrow_true_ne_false : canonicalInterArrow true ≠ canonicalInterArrow false := by
  intro h
  have hv := congrArg Subtype.val h
  rw [val_canonicalInterArrow, val_canonicalInterArrow, Finset.singleton_inj] at hv
  cases hv

/-- Signed degree-`1` Polyak element `[{(0,0,1,0,+)}] - [{(0,0,1,0,-)}] ∈ ArrowAlgebra 2`
representing the directed virtual linking number `lk12`. -/
noncomputable def lk12PolyakElem : ArrowAlgebra 2 :=
  MonoidAlgebra.single (canonicalInterArrow true) 1 -
    MonoidAlgebra.single (canonicalInterArrow false) 1

private lemma arrowPairing_canonicalInterArrow_subdiagramExpansion (D : GaussDiagram 2)
    (s : Bool) :
    arrowPairing 2 (MonoidAlgebra.single (canonicalInterArrow s) 1) (subdiagramExpansion D) =
      ((D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = s)).card : ℤ) := by
  rw [arrowPairing_single_subdiagramExpansion]
  congr 1
  have hbij : (wellFormedSubdiagrams D).filter
      (fun E ↦ canonicalizeDiagram E = (canonicalInterArrow s).val) =
      (D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = s)).image
        (fun a ↦ ({a} : GaussDiagram 2)) := by
    ext E
    simp only [Finset.mem_filter, mem_wellFormedSubdiagrams, Finset.mem_image]
    constructor
    · rintro ⟨⟨hED, _⟩, hcan⟩
      rw [val_canonicalInterArrow] at hcan
      have hcard : E.card = 1 := by
        rw [← card_canonicalizeDiagram E, hcan, Finset.card_singleton]
      rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
      refine ⟨a, ⟨hED (Finset.mem_singleton_self a), ?_⟩, rfl⟩
      rw [canonicalizeDiagram_def, reparamDiagram_def, Finset.image_singleton,
        Finset.singleton_inj] at hcan
      exact ⟨by simpa using congrArg GaussArrow.tailComp hcan,
        by simpa using congrArg GaussArrow.headComp hcan,
        by simpa using congrArg GaussArrow.isPositive hcan⟩
    · rintro ⟨a, ⟨haD, ht, hh, hp⟩, rfl⟩
      have ha_nd : a.IsNonDegenerate := by
        rw [GaussArrow.isNonDegenerate_iff]
        intro h
        have hcomp := congrArg Prod.fst h
        rw [GaussArrow.tailEndpoint_def, GaussArrow.headEndpoint_def, ht, hh] at hcomp
        cases hcomp
      refine ⟨⟨Finset.singleton_subset_iff.mpr haD,
        singleton_isWellFormed_of_isNonDegenerate ha_nd⟩, ?_⟩
      rw [val_canonicalInterArrow]
      have h1 : ({a} : GaussDiagram 2) = {⟨0, a.tailPos, 1, a.headPos, s⟩} := by
        congr 1
        cases a
        simp_all
      rw [h1, canonicalizeDiagram_def, reparamDiagram_def, Finset.image_singleton]
      have hr0 : endpointRank ({⟨0, a.tailPos, 1, a.headPos, s⟩} : GaussDiagram 2) 0
          a.tailPos = 0 := by
        rw [endpointRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r hr hlt
        rw [mem_componentPositions] at hr
        rcases hr with ⟨b, hb, _, rfl⟩ | ⟨b, hb, hc, rfl⟩
        · rw [Finset.mem_singleton.mp hb] at hlt
          dsimp at hlt
          omega
        · rw [Finset.mem_singleton.mp hb] at hc
          dsimp at hc
          cases hc
      have hr1 : endpointRank ({⟨0, a.tailPos, 1, a.headPos, s⟩} : GaussDiagram 2) 1
          a.headPos = 0 := by
        rw [endpointRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r hr hlt
        rw [mem_componentPositions] at hr
        rcases hr with ⟨b, hb, hc, rfl⟩ | ⟨b, hb, _, rfl⟩
        · rw [Finset.mem_singleton.mp hb] at hc
          dsimp at hc
          cases hc
        · rw [Finset.mem_singleton.mp hb] at hlt
          dsimp at hlt
          omega
      simp [GaussArrow.reparam_def, hr0, hr1]
  rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_inj.mp h]

/-- Evaluating the GPV invariant of `lk12PolyakElem` on any `2`-component Gauss diagram recovers
the directed virtual linking number `D.lk12`. -/
@[simp, grind =]
theorem gpvInvariant_lk12PolyakElem (D : GaussDiagram 2) :
    gpvInvariant lk12PolyakElem D = D.lk12 := by
  rw [gpvInvariant, lk12PolyakElem, map_sub, LinearMap.sub_apply,
    arrowPairing_canonicalInterArrow_subdiagramExpansion,
    arrowPairing_canonicalInterArrow_subdiagramExpansion]
  have hpart : D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1) =
      D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = true) ∪
        D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = false) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    cases a.isPositive <;> tauto
  have hdisj : Disjoint
      (D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = true))
      (D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = false)) :=
    Finset.disjoint_left.mpr fun a h₁ h₂ ↦ by
      have ht := (Finset.mem_filter.mp h₁).2.2.2
      have hf := (Finset.mem_filter.mp h₂).2.2.2
      rw [ht] at hf
      cases hf
  rw [GaussDiagram.lk12_def, GaussDiagram.directedLinkingNumber_def, hpart,
    Finset.sum_union hdisj]
  have hpos : ∑ a ∈ D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = true),
      a.signInt =
      ((D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = true)).card : ℤ) := by
    have hconst :
        ∑ a ∈ D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = true),
          a.signInt =
          ∑ _ ∈ D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = true),
            (1 : ℤ) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [GaussArrow.signInt_def, (Finset.mem_filter.mp ha).2.2.2]
        rfl
    simp [hconst]
  have hneg : ∑ a ∈ D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = false),
      a.signInt =
      -((D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = false)).card : ℤ) := by
    have hconst :
        ∑ a ∈ D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = false),
          a.signInt =
          ∑ _ ∈ D.filter (fun a ↦ a.tailComp = 0 ∧ a.headComp = 1 ∧ a.isPositive = false),
            (-1 : ℤ) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rw [GaussArrow.signInt_def, (Finset.mem_filter.mp ha).2.2.2]
        rfl
    simp [hconst]
  rw [hpos, hneg]
  ring

/-- `lk12PolyakElem` belongs to `polyakAlgebra 2`. -/
theorem lk12PolyakElem_mem_polyakAlgebra : lk12PolyakElem ∈ polyakAlgebra 2 :=
  mem_polyakAlgebra_iff_gaussReidemeisterEquiv.mpr fun D D' h ↦ by
    change gpvInvariant lk12PolyakElem D' = gpvInvariant lk12PolyakElem D
    rw [gpvInvariant_lk12PolyakElem, gpvInvariant_lk12PolyakElem,
      (GaussDiagram.lk12_eq_of_gaussReidemeisterEquiv h).symm]

/-- `lk12PolyakElem` belongs to the degree-`1` truncated Polyak algebra
`truncatedPolyakAlgebra 2 1`. -/
theorem lk12PolyakElem_mem_truncatedPolyakAlgebra :
    lk12PolyakElem ∈ truncatedPolyakAlgebra 2 1 := by
  rw [mem_truncatedPolyakAlgebra_iff]
  refine ⟨lk12PolyakElem_mem_polyakAlgebra, fun S hS ↦ ?_⟩
  rw [lk12PolyakElem, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single]
  have hne1 : canonicalInterArrow true ≠ S := fun h ↦ by
    have hc := congrArg CanonicalArrowDiagram.card h
    rw [card_canonicalInterArrow] at hc
    omega
  have hne2 : canonicalInterArrow false ≠ S := fun h ↦ by
    have hc := congrArg CanonicalArrowDiagram.card h
    rw [card_canonicalInterArrow] at hc
    omega
  simp [hne1, hne2]

/-- `lk12PolyakElem` is a nonzero element of `polyakAlgebra 2`. -/
theorem lk12PolyakElem_ne_zero : lk12PolyakElem ≠ 0 := fun h ↦ by
  have hcoeff := congrArg (fun x : ArrowAlgebra 2 ↦ x.coeff (canonicalInterArrow true)) h
  rw [lk12PolyakElem, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne canonicalInterArrow_true_ne_false] at hcoeff
  simp at hcoeff

/-- Non-constant Polyak invariant witness: `lk12PolyakElem ∈ truncatedPolyakAlgebra 2 1` separates
the `2`-component unlink from the virtual Hopf link. -/
theorem exists_mem_polyakAlgebra_nonconstant_gpvInvariant :
    ∃ A ∈ polyakAlgebra 2, ∃ D₁ D₂ : GaussDiagram 2, gpvInvariant A D₁ ≠ gpvInvariant A D₂ :=
  ⟨lk12PolyakElem, lk12PolyakElem_mem_polyakAlgebra, twoComponentUnlink, virtualHopfDiagram, by
    simp⟩

end PaperLib.KnotTheory.Virtual
