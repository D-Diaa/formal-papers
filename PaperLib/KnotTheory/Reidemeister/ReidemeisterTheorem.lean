/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.Reidemeister.DiagramCode
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
public import TauCeti.KnotTheory.PDCode.Planar

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.KnotTheory.BraidWord.Planarity
import PaperLib.KnotTheory.Reidemeister.AscendingLink
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Orientation
import TauCeti.KnotTheory.PDCode.Trefoil

/-!
# Reidemeister's Theorem for Regular Projections of Polygonal Links

This module declares the foundational pillar connecting polygonal link equivalence
(`KnotTheory.LinkEquiv`) to oriented planar diagram codes
(`KnotTheory.PolygonalLink.toOrientedPDCode`) and their Reidemeister equivalence
(`TauCeti.OrientedPDCode.ReidemeisterEquiv`):

* `KnotTheory.reidemeisterEquiv_toOrientedPDCode_iff` (`megatheorem`): two `m`-component
  polygonal links in a `3`-dimensional real affine space are combinatorially link-equivalent if and
  only if their regular projections along nonzero directions `d₁, d₂` (oriented by a shared basis
  `b`) yield Reidemeister-equivalent oriented PD-codes (Reidemeister 1927; Alexander–Briggs 1927;
  Trace 1983; Burde–Zieschang 1985, Prop. 1.14; Lickorish 1997, Thm. 1.2).

From this single pillar together with ascending-lift unknotting
(`PaperLib.KnotTheory.exists_ascending_lift_linkEquiv_crossingFree`) and Reidemeister invariance
of spherical planarity (`TauCeti.OrientedPDCode.ReidemeisterEquiv.isPlanar_iff`), the module
derives:

* `KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode` (`@[megatheorem_corollary]`): every regular
  projection along a nonzero direction `d` in a `3`-dimensional real affine space produces a planar
  oriented PD-code (Moise 1977, Ch. 4–5; Burde–Zieschang 1985, Ch. 1; Lickorish 1997, Ch. 1).
* Canonical Reidemeister-to-link invariant descent (`KnotTheory.PolygonalLink.descentInvariant` and
  its `@[megatheorem_corollary]` invariance lemmas).

The module also proves unconditional base cases and sharpness strictly under standard Lean axioms:

* `KnotTheory.PolygonalLink.isRegularProjectionLink_projAlong_zero`,
  `KnotTheory.PolygonalLink.doublePoints_projAlong_zero`,
  `KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode_of_doublePoints_eq_empty`,
  `KnotTheory.PolygonalLink.reidemeisterEquiv_unlink_of_doublePoints_eq_empty`, and
  `KnotTheory.PolygonalLink.reidemeisterEquiv_toOrientedPDCode_of_doublePoints_eq_empty`: every
  crossing-free regular projection (including projection along `0`) is planar and Reidemeister
  equivalent to the `m`-component positive unlink.
* `KnotTheory.PolygonalLink.exists_not_reidemeisterEquiv_toOrientedPDCode_projAlong_zero`:
  sharpness of `d ≠ 0` in Reidemeister's theorem, witnessed by a concrete `6`-vertex stick
  realization of the right-handed trefoil whose regular `z`-projection gives
  `TauCeti.rightHandedTrefoilPDCode` while its projection along `0` gives the unknot.

## Main declarations

* `KnotTheory.reidemeisterEquiv_toOrientedPDCode_iff` (`megatheorem`).
* `KnotTheory.reidemeisterEquiv_toOrientedPDCode_of_linkEquiv`,
  `KnotTheory.linkEquiv_of_reidemeisterEquiv_toOrientedPDCode`,
  `KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode`,
  `KnotTheory.PolygonalLink.reidemeisterEquiv_toOrientedPDCode_congr`,
  `KnotTheory.PolygonalLink.reidemeisterEquiv_toOrientedPDCode_rotateComponent`,
  `KnotTheory.PolygonalLink.reidemeisterEquiv_toOrientedPDCode_permuteComponents`,
  `KnotTheory.PolygonalLink.descentInvariant_eq_toOrientedPDCode`,
  `KnotTheory.PolygonalLink.descentInvariant_eq_of_linkEquiv` (`@[megatheorem_corollary]`).
* `KnotTheory.PolygonalLink.descentInvariant`,
  `KnotTheory.PolygonalLink.isRegularProjectionLink_projAlong_zero`,
  `KnotTheory.PolygonalLink.doublePoints_projAlong_zero`,
  `KnotTheory.PolygonalLink.isPlanar_toOrientedPDCode_of_doublePoints_eq_empty`,
  `KnotTheory.PolygonalLink.reidemeisterEquiv_unlink_of_doublePoints_eq_empty`,
  `KnotTheory.PolygonalLink.reidemeisterEquiv_toOrientedPDCode_of_doublePoints_eq_empty`,
  `KnotTheory.PolygonalLink.exists_not_reidemeisterEquiv_toOrientedPDCode_projAlong_zero`
  (standard Lean axioms).
-/

public section

open Set Function Module TauCeti

namespace KnotTheory

section ReidemeisterPillars

variable {V : Type*} {P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- **Reidemeister's theorem for polygonal links** (K. Reidemeister, *Abh. Math. Sem. Univ.
Hamburg* 5 (1927), 24–32; J. W. Alexander and G. B. Briggs, *Ann. of Math.* (2) 28 (1926/27),
562–586; B. Trace, *Proc. Amer. Math. Soc.* 89 (1983), 722–724; G. Burde and H. Zieschang,
*Knots*, De Gruyter Stud. Math. 5 (1985), Proposition 1.14; W. B. R. Lickorish, *An Introduction
to Knot Theory*, Springer GTM 175 (1997), Theorem 1.2): two `m`-component polygonal links `K` and
`J` in a `3`-dimensional real affine space are combinatorially link-equivalent (`LinkEquiv K J`) if
and only if their regular projections along nonzero directions `d₁, d₂` (oriented by a shared basis
`b`) yield Reidemeister-equivalent oriented PD-codes. -/
megatheorem reidemeisterEquiv_toOrientedPDCode_iff {m : ℕ} {K J : PolygonalLink ℝ P m}
    (p₁ : P) (d₁ : V) (hd₁ : d₁ ≠ 0)
    (hπ₁ : IsRegularProjectionLink K (Polygon.projAlong ℝ p₁ d₁))
    (p₂ : P) (d₂ : V) (hd₂ : d₂ ≠ 0)
    (hπ₂ : IsRegularProjectionLink J (Polygon.projAlong ℝ p₂ d₂))
    (b : Basis (Fin 3) ℝ V) :
    LinkEquiv K J ↔
      (K.toOrientedPDCode p₁ d₁ hπ₁ b).ReidemeisterEquiv (J.toOrientedPDCode p₂ d₂ hπ₂ b)

/-- Equivalent polygonal links yield Reidemeister-equivalent oriented PD-codes under any nonzero
regular projections with a shared ambient orientation. -/
@[megatheorem_corollary]
theorem reidemeisterEquiv_toOrientedPDCode_of_linkEquiv {m : ℕ}
    {K J : PolygonalLink ℝ P m} (h : LinkEquiv K J)
    (p₁ : P) (d₁ : V) (hd₁ : d₁ ≠ 0)
    (hπ₁ : IsRegularProjectionLink K (Polygon.projAlong ℝ p₁ d₁))
    (p₂ : P) (d₂ : V) (hd₂ : d₂ ≠ 0)
    (hπ₂ : IsRegularProjectionLink J (Polygon.projAlong ℝ p₂ d₂))
    (b : Basis (Fin 3) ℝ V) :
    (K.toOrientedPDCode p₁ d₁ hπ₁ b).ReidemeisterEquiv (J.toOrientedPDCode p₂ d₂ hπ₂ b) :=
  (reidemeisterEquiv_toOrientedPDCode_iff p₁ d₁ hd₁ hπ₁ p₂ d₂ hd₂ hπ₂ b).mp h

/-- **Planarity of regular link diagrams** (E. E. Moise, *Geometric Topology in Dimensions 2 and
3*, Springer GTM 47 (1977), Chapters 4–5; G. Burde and H. Zieschang, *Knots*, De Gruyter Stud.
Math. 5 (1985), Chapter 1; W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175
(1997), Chapter 1): the oriented PD-code associated to any regular projection along a nonzero
direction `d` of an `m`-component polygonal link in a `3`-dimensional real affine space is
planar. -/
@[megatheorem_corollary]
theorem PolygonalLink.isPlanar_toOrientedPDCode {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hd : d ≠ 0)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V) :
    (L.toOrientedPDCode p₀ d hπ b).toPDCode.IsPlanar := by
  obtain ⟨L', U, hπ', hπU, hplanar, hlink, hdpU⟩ :=
    PaperLib.KnotTheory.exists_ascending_lift_linkEquiv_crossingFree L p₀ d hd hπ b
  have hreid :=
    reidemeisterEquiv_toOrientedPDCode_of_linkEquiv hlink p₀ d hd hπ' p₀ d hd hπU b
  have hU_planar : (U.toOrientedPDCode p₀ d hπU b).toPDCode.IsPlanar := by
    have hn : (U.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 = 0 := by simp [hdpU]
    have hp : ∀ {k : ℕ} (D : OrientedPDCode k), k = 0 → D.toPDCode.IsPlanar := by
      rintro _ D rfl
      exact PDCode.isPlanar_of_zero D.toPDCode
    exact hp (U.toOrientedPDCode p₀ d hπU b) hn
  exact hplanar.mpr (hreid.isPlanar_iff.mpr hU_planar)

/-- Polygonal links whose nonzero regular projections give Reidemeister-equivalent oriented
PD-codes are link-equivalent (`LinkEquiv`). -/
@[megatheorem_corollary]
theorem linkEquiv_of_reidemeisterEquiv_toOrientedPDCode {m : ℕ}
    {K J : PolygonalLink ℝ P m}
    {p₁ : P} {d₁ : V} (hd₁ : d₁ ≠ 0)
    {hπ₁ : IsRegularProjectionLink K (Polygon.projAlong ℝ p₁ d₁)}
    {p₂ : P} {d₂ : V} (hd₂ : d₂ ≠ 0)
    {hπ₂ : IsRegularProjectionLink J (Polygon.projAlong ℝ p₂ d₂)}
    {b : Basis (Fin 3) ℝ V}
    (h : (K.toOrientedPDCode p₁ d₁ hπ₁ b).ReidemeisterEquiv (J.toOrientedPDCode p₂ d₂ hπ₂ b)) :
    LinkEquiv K J :=
  (reidemeisterEquiv_toOrientedPDCode_iff p₁ d₁ hd₁ hπ₁ p₂ d₂ hd₂ hπ₂ b).mpr h

/-- Two regular projections along nonzero directions of the same polygonal link yield
Reidemeister-equivalent oriented PD-codes. -/
@[megatheorem_corollary]
theorem PolygonalLink.reidemeisterEquiv_toOrientedPDCode_congr {m : ℕ}
    (L : PolygonalLink ℝ P m)
    (p₁ : P) (d₁ : V) (hd₁ : d₁ ≠ 0)
    (hπ₁ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₁ d₁))
    (p₂ : P) (d₂ : V) (hd₂ : d₂ ≠ 0)
    (hπ₂ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₂ d₂))
    (b : Basis (Fin 3) ℝ V) :
    (L.toOrientedPDCode p₁ d₁ hπ₁ b).ReidemeisterEquiv (L.toOrientedPDCode p₂ d₂ hπ₂ b) :=
  reidemeisterEquiv_toOrientedPDCode_of_linkEquiv (LinkEquiv.refl L) p₁ d₁ hd₁ hπ₁ p₂ d₂ hd₂
    hπ₂ b

/-- Cyclically rotating the vertices of a link component yields a Reidemeister-equivalent oriented
PD-code. -/
@[megatheorem_corollary]
theorem PolygonalLink.reidemeisterEquiv_toOrientedPDCode_rotateComponent {m : ℕ}
    (L : PolygonalLink ℝ P m) (i₀ : Fin m)
    (p₀ : P) (d : V) (hd : d ≠ 0)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V) :
    (L.toOrientedPDCode p₀ d hπ b).ReidemeisterEquiv
      ((L.rotateComponent i₀).toOrientedPDCode p₀ d
        ((IsRegularProjectionLink.rotateComponent_iff L i₀ _).mpr hπ) b) :=
  reidemeisterEquiv_toOrientedPDCode_of_linkEquiv (L.linkEquiv_rotateComponent i₀) p₀ d hd hπ
    p₀ d hd _ b

/-- Permuting the component labels of a polygonal link yields a Reidemeister-equivalent oriented
PD-code. -/
@[megatheorem_corollary]
theorem PolygonalLink.reidemeisterEquiv_toOrientedPDCode_permuteComponents {m : ℕ}
    (L : PolygonalLink ℝ P m) (e : Equiv.Perm (Fin m))
    (p₀ : P) (d : V) (hd : d ≠ 0)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V) :
    (L.toOrientedPDCode p₀ d hπ b).ReidemeisterEquiv
      ((L.permuteComponents e).toOrientedPDCode p₀ d
        ((IsRegularProjectionLink.permuteComponents_iff L e _).mpr hπ) b) :=
  reidemeisterEquiv_toOrientedPDCode_of_linkEquiv (L.linkEquiv_permuteComponents e) p₀ d hd hπ
    p₀ d hd _ b

/-- Canonical descent of a diagram function `I` on oriented PD-codes to `m`-component polygonal
links in a `3`-dimensional real affine space, choosing a nonzero regular projection via
`KnotTheory.exists_regular_projection_direction`. -/
noncomputable def PolygonalLink.descentInvariant {α : Sort*}
    (I : ∀ {n : ℕ}, TauCeti.OrientedPDCode n → α)
    (b : Basis (Fin 3) ℝ V) {m : ℕ} (L : PolygonalLink ℝ P m) : α :=
  let hfin : Module.finrank ℝ V = 3 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 3)
  let p₀ : P := Classical.arbitrary P
  let hex := exists_regular_projection_direction hfin L p₀
  I (L.toOrientedPDCode p₀ hex.choose hex.choose_spec.2 b)

/-- A Reidemeister-invariant diagram function descended via `PolygonalLink.descentInvariant` agrees
with its value on the oriented PD-code of any nonzero regular projection. -/
@[megatheorem_corollary]
theorem PolygonalLink.descentInvariant_eq_toOrientedPDCode {α : Sort*}
    (I : ∀ {n : ℕ}, TauCeti.OrientedPDCode n → α)
    (hI : ∀ {n₁ n₂ : ℕ} {D₁ : TauCeti.OrientedPDCode n₁} {D₂ : TauCeti.OrientedPDCode n₂},
      D₁.ReidemeisterEquiv D₂ → I D₁ = I D₂)
    (b : Basis (Fin 3) ℝ V) {m : ℕ} (L : PolygonalLink ℝ P m)
    (p₀ : P) (d : V) (hd : d ≠ 0)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) :
    L.descentInvariant I b = I (L.toOrientedPDCode p₀ d hπ b) := by
  let hfin : Module.finrank ℝ V = 3 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 3)
  let p₁ : P := Classical.arbitrary P
  let hex := exists_regular_projection_direction hfin L p₁
  exact hI (L.reidemeisterEquiv_toOrientedPDCode_congr p₁ hex.choose hex.choose_spec.1
    hex.choose_spec.2 p₀ d hd hπ b)

/-- Any Reidemeister-invariant diagram function descended via `PolygonalLink.descentInvariant`
assigns equal values to link-equivalent polygonal links. -/
@[megatheorem_corollary]
theorem PolygonalLink.descentInvariant_eq_of_linkEquiv {α : Sort*}
    (I : ∀ {n : ℕ}, TauCeti.OrientedPDCode n → α)
    (hI : ∀ {n₁ n₂ : ℕ} {D₁ : TauCeti.OrientedPDCode n₁} {D₂ : TauCeti.OrientedPDCode n₂},
      D₁.ReidemeisterEquiv D₂ → I D₁ = I D₂)
    (b : Basis (Fin 3) ℝ V) {m : ℕ} {K J : PolygonalLink ℝ P m} (h : LinkEquiv K J) :
    K.descentInvariant I b = J.descentInvariant I b := by
  let hfin : Module.finrank ℝ V = 3 :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 3)
  let p₀ : P := Classical.arbitrary P
  let hexK := exists_regular_projection_direction hfin K p₀
  let hexJ := exists_regular_projection_direction hfin J p₀
  exact hI (reidemeisterEquiv_toOrientedPDCode_of_linkEquiv h p₀ hexK.choose hexK.choose_spec.1
    hexK.choose_spec.2 p₀ hexJ.choose hexJ.choose_spec.1 hexJ.choose_spec.2 b)

end ReidemeisterPillars

section BaseCases

private lemma projAlong_zero_inj {R V P : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddTorsor V P] (p₀ : P) :
    Function.Injective (Polygon.projAlong R p₀ (0 : V)) := by
  intro x y h
  obtain ⟨a, ha⟩ := (Polygon.projAlong_eq_projAlong_iff).mp h
  rw [smul_zero, eq_comm, vsub_eq_zero_iff_eq] at ha
  exact ha

/-- Projection along `0 : V` is injective on `P`, and hence satisfies `IsRegularProjectionLink`
for every polygonal link `L`. -/
theorem PolygonalLink.isRegularProjectionLink_projAlong_zero {R V P : Type*}
    [Ring R] [PartialOrder R] [ZeroLEOneClass R] [AddCommGroup V] [Module R V] [AddTorsor V P]
    {m : ℕ} (L : PolygonalLink R P m) (p₀ : P) :
    IsRegularProjectionLink L (Polygon.projAlong R p₀ (0 : V)) := by
  have hinj := projAlong_zero_inj (R := R) (V := V) p₀
  refine ⟨fun i ↦ ⟨fun x y z _ _ _ hxy _ ↦ Or.inl (hinj hxy), fun v x _ hxv ↦ hinj hxv⟩,
    fun i j hij v y hy hvy ↦ ?_, fun x y z _ _ _ hxy _ ↦ Or.inl (hinj hxy)⟩
  exact (Set.disjoint_left.mp (L.pairwiseDisjoint_boundary hij))
    ((L.component i).toPolygon.apply_mem_boundary R v) ((hinj hvy) ▸ hy)

/-- The projection along `0 : V` has no double points for any polygonal link `L`. -/
theorem PolygonalLink.doublePoints_projAlong_zero {R V P : Type*}
    [Ring R] [PartialOrder R] [ZeroLEOneClass R] [AddCommGroup V] [Module R V] [AddTorsor V P]
    {m : ℕ} (L : PolygonalLink R P m) (p₀ : P) :
    L.doublePoints R (Polygon.projAlong R p₀ (0 : V)) = ∅ := by
  ext x
  simp only [PolygonalLink.mem_doublePoints, Set.mem_empty_iff_false, iff_false, not_and]
  rintro - ⟨y, -, hne, hproj⟩
  exact hne (projAlong_zero_inj (R := R) (V := V) p₀ hproj)

private lemma reidemeisterEquiv_unlink_replicate :
    ∀ k (cs : Multiset Bool), cs.count false = k →
      (OrientedPDCode.unlink cs).ReidemeisterEquiv
        (OrientedPDCode.unlink (Multiset.replicate cs.card true))
  | 0, cs, hk => by
    have hrep : cs = Multiset.replicate cs.card true := by
      refine Multiset.eq_replicate.mpr ⟨rfl, fun b hb ↦ ?_⟩
      by_contra hbf
      have hbf' : b = false := Bool.eq_false_iff.mpr hbf
      subst hbf'
      have hpos : 0 < cs.count false := Multiset.count_pos.mpr hb
      omega
    rw [hrep, Multiset.card_replicate]
  | k + 1, cs, hk => by
    have hmem : false ∈ cs := Multiset.count_pos.mp (by omega)
    have hcons : false ::ₘ cs.erase false = cs := Multiset.cons_erase hmem
    have heq1 : OrientedPDCode.unlink cs =
        (OrientedPDCode.unlink (cs.erase false)).adjoinCircle false :=
      OrientedPDCode.unlinkEquiv.symm.injective (by simp [hcons])
    have heq2 : (OrientedPDCode.unlink (cs.erase false)).adjoinCircle true =
        OrientedPDCode.unlink (true ::ₘ cs.erase false) :=
      OrientedPDCode.unlinkEquiv.symm.injective (by simp)
    have hstep : (OrientedPDCode.unlink cs).ReidemeisterEquiv
        (OrientedPDCode.unlink (true ::ₘ cs.erase false)) := by
      rw [heq1, ← heq2]
      simpa using OrientedPDCode.reidemeisterEquiv_adjoinCircle_not
        (OrientedPDCode.unlink (cs.erase false)) false
    have hcnt : (true ::ₘ cs.erase false).count false = k := by
      have hne : (false : Bool) ≠ true := by decide
      rw [Multiset.count_cons_of_ne hne, Multiset.count_erase_self, hk]
      simp
    have hcard : (true ::ₘ cs.erase false).card = cs.card := by
      rw [Multiset.card_cons, Multiset.card_erase_of_mem hmem]
      exact Nat.succ_pred_eq_of_pos (Multiset.card_pos_iff_exists_mem.mpr ⟨false, hmem⟩)
    have hih := reidemeisterEquiv_unlink_replicate k (true ::ₘ cs.erase false) hcnt
    rw [hcard] at hih
    exact hstep.trans hih

private lemma reidemeisterEquiv_unlink_of_zero {m : ℕ} (D : OrientedPDCode 0)
    (hm : D.toPDCode.componentCount = m) :
    D.ReidemeisterEquiv (OrientedPDCode.unlink (Multiset.replicate m true)) := by
  have hcard : D.crossinglessComponents.card = m := by
    rw [OrientedPDCode.card_crossinglessComponents, ← hm, PDCode.componentCount_eq,
      PDCode.crossingComponentCount_eq_zero, zero_add]
  rw [D.eq_unlink, ← hcard]
  exact reidemeisterEquiv_unlink_replicate (D.crossinglessComponents.count false)
    D.crossinglessComponents rfl

/-- **Unconditional crossing-free planarity base case**: whenever a regular projection of a
polygonal link has no double points (including along `d = 0`), its oriented PD-code is planar under
standard Lean axioms alone. -/
theorem PolygonalLink.isPlanar_toOrientedPDCode_of_doublePoints_eq_empty
    {V : Type*} {P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {m : ℕ}
    (L : PolygonalLink ℝ P m) (p₀ : P) (d : V)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V)
    (hdp : L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) = ∅) :
    (L.toOrientedPDCode p₀ d hπ b).toPDCode.IsPlanar := by
  have hn : (L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 = 0 := by
    simp [hdp]
  have hp : ∀ {k : ℕ} (D : OrientedPDCode k), k = 0 → D.toPDCode.IsPlanar := by
    rintro _ D rfl
    exact PDCode.isPlanar_of_zero D.toPDCode
  exact hp (L.toOrientedPDCode p₀ d hπ b) hn

/-- **Unconditional crossing-free diagram base case**: any regular projection with no double points
is Reidemeister equivalent under standard Lean axioms to the `m`-component positive unlink. -/
theorem PolygonalLink.reidemeisterEquiv_unlink_of_doublePoints_eq_empty
    {V : Type*} {P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {m : ℕ}
    (L : PolygonalLink ℝ P m) (p₀ : P) (d : V)
    (hπ : IsRegularProjectionLink L (Polygon.projAlong ℝ p₀ d)) (b : Basis (Fin 3) ℝ V)
    (hdp : L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d) = ∅) :
    (L.toOrientedPDCode p₀ d hπ b).ReidemeisterEquiv
      (OrientedPDCode.unlink (Multiset.replicate m true)) := by
  have hn : (L.doublePoints ℝ (Polygon.projAlong ℝ p₀ d)).ncard / 2 = 0 := by
    simp [hdp]
  have hcnt := L.toOrientedPDCode_componentCount p₀ d hπ b
  have aux : ∀ {k : ℕ} (D : OrientedPDCode k), k = 0 → D.toPDCode.componentCount = m →
      D.ReidemeisterEquiv (OrientedPDCode.unlink (Multiset.replicate m true)) := by
    rintro _ D rfl hm
    exact reidemeisterEquiv_unlink_of_zero D hm
  exact aux _ hn hcnt

/-- **Unconditional crossing-free Reidemeister base case**: any two `m`-component polygonal links
carrying regular projections with empty double points yield Reidemeister-equivalent oriented
PD-codes under standard Lean axioms. -/
theorem PolygonalLink.reidemeisterEquiv_toOrientedPDCode_of_doublePoints_eq_empty
    {V : Type*} {P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P] {m : ℕ}
    {K J : PolygonalLink ℝ P m}
    (p₁ : P) (d₁ : V) (hπ₁ : IsRegularProjectionLink K (Polygon.projAlong ℝ p₁ d₁))
    (p₂ : P) (d₂ : V) (hπ₂ : IsRegularProjectionLink J (Polygon.projAlong ℝ p₂ d₂))
    (b : Basis (Fin 3) ℝ V)
    (hdp₁ : K.doublePoints ℝ (Polygon.projAlong ℝ p₁ d₁) = ∅)
    (hdp₂ : J.doublePoints ℝ (Polygon.projAlong ℝ p₂ d₂) = ∅) :
    (K.toOrientedPDCode p₁ d₁ hπ₁ b).ReidemeisterEquiv (J.toOrientedPDCode p₂ d₂ hπ₂ b) :=
  (K.reidemeisterEquiv_unlink_of_doublePoints_eq_empty p₁ d₁ hπ₁ b hdp₁).trans
    (J.reidemeisterEquiv_unlink_of_doublePoints_eq_empty p₂ d₂ hπ₂ b hdp₂).symm

end BaseCases

section SharpnessWitness

private abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

private def pt3 (x y z : ℝ) : V3 := WithLp.toLp 2 ![x, y, z]

@[simp]
private lemma pt3_0 (x y z : ℝ) : pt3 x y z 0 = x := (rfl)

@[simp]
private lemma pt3_1 (x y z : ℝ) : pt3 x y z 1 = y := (rfl)

@[simp]
private lemma pt3_2 (x y z : ℝ) : pt3 x y z 2 = z := (rfl)

private noncomputable def e₂ : V3 := EuclideanSpace.single 2 1

private lemma e₂_apply (k : Fin 3) : e₂ k = if k = 2 then 1 else 0 := by
  simp [e₂, PiLp.single_apply]

private lemma e₂_ne_zero : e₂ ≠ 0 := by
  intro h
  have h2 := congrArg (fun v : V3 ↦ v 2) h
  have h1 : e₂ 2 = 1 := by simp [e₂_apply]
  have h0 : (0 : V3) 2 = 0 := rfl
  linarith

private noncomputable def stdB3 : Basis (Fin 3) ℝ V3 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private lemma stdB3_det (u w : V3) :
    stdB3.det ![u, w, e₂] = u 0 * w 1 - u 1 * w 0 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  have hrepr : ∀ (v : V3) (i : Fin 3), stdB3.repr v i = v i := fun v i ↦ by
    rw [stdB3, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hrepr, e₂_apply]
  norm_num
  ring

private def trefoilVertices : Fin 6 → V3 :=
  ![pt3 (-1) 0 (-1), pt3 (-1) 3 1, pt3 3 (-1) (-1),
    pt3 0 (-1) 1, pt3 0 3 (-1), pt3 3 0 1]

private def trefoilPolygon : Polygon V3 6 := ⟨trefoilVertices⟩

private lemma trefoilPolygon_0 : trefoilPolygon 0 = pt3 (-1) 0 (-1) := rfl

private lemma trefoilPolygon_1 : trefoilPolygon 1 = pt3 (-1) 3 1 := rfl

private lemma trefoilPolygon_2 : trefoilPolygon 2 = pt3 3 (-1) (-1) := rfl

private lemma trefoilPolygon_3 : trefoilPolygon 3 = pt3 0 (-1) 1 := rfl

private lemma trefoilPolygon_4 : trefoilPolygon 4 = pt3 0 3 (-1) := rfl

private lemma trefoilPolygon_5 : trefoilPolygon 5 = pt3 3 0 1 := rfl

private def edgeX : Fin 6 → ℝ → ℝ
  | 0, _ => -1
  | 1, u => -1 + 4 * u
  | 2, u => 3 - 3 * u
  | 3, _ => 0
  | 4, u => 3 * u
  | 5, u => 3 - 4 * u

private def edgeY : Fin 6 → ℝ → ℝ
  | 0, u => 3 * u
  | 1, u => 3 - 4 * u
  | 2, _ => -1
  | 3, u => -1 + 4 * u
  | 4, u => 3 - 3 * u
  | 5, _ => 0

private def edgeZ : Fin 6 → ℝ → ℝ
  | 0, u => -1 + 2 * u
  | 1, u => 1 - 2 * u
  | 2, u => -1 + 2 * u
  | 3, u => 1 - 2 * u
  | 4, u => -1 + 2 * u
  | 5, u => 1 - 2 * u

private lemma edgePath_0_eq (i : Fin 6) (u : ℝ) :
    (trefoilPolygon.edgePath ℝ i u) 0 = edgeX i u := by
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
  fin_cases i <;>
    simp [edgeX, finRotate_apply, trefoilPolygon_0, trefoilPolygon_1, trefoilPolygon_2,
      trefoilPolygon_3, trefoilPolygon_4, trefoilPolygon_5] <;>
    ring

private lemma edgePath_1_eq (i : Fin 6) (u : ℝ) :
    (trefoilPolygon.edgePath ℝ i u) 1 = edgeY i u := by
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
  fin_cases i <;>
    simp [edgeY, finRotate_apply, trefoilPolygon_0, trefoilPolygon_1, trefoilPolygon_2,
      trefoilPolygon_3, trefoilPolygon_4, trefoilPolygon_5] <;>
    ring

private lemma edgePath_2_eq (i : Fin 6) (u : ℝ) :
    (trefoilPolygon.edgePath ℝ i u) 2 = edgeZ i u := by
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module]
  fin_cases i <;>
    simp [edgeZ, finRotate_apply, trefoilPolygon_0, trefoilPolygon_1, trefoilPolygon_2,
      trefoilPolygon_3, trefoilPolygon_4, trefoilPolygon_5] <;>
    ring

private lemma projAlong_zero_e₂_eq_iff (p q : V3) :
    Polygon.projAlong ℝ 0 e₂ p = Polygon.projAlong ℝ 0 e₂ q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  rw [Polygon.projAlong_eq_projAlong_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h0 := congrArg (fun v : V3 ↦ v 0) ha
    have h1 := congrArg (fun v : V3 ↦ v 1) ha
    have he0 : e₂ 0 = 0 := Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2) 1
    have he1 : e₂ 1 = 0 := Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2) 1
    simp only [PiLp.smul_apply, he0, he1, smul_zero, vsub_eq_sub, PiLp.sub_apply] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨p 2 - q 2, ?_⟩
    ext k
    fin_cases k
    · have he0 : e₂ 0 = 0 := by simp [e₂_apply]
      simp [he0, h0]
    · have he1 : e₂ 1 = 0 := by simp [e₂_apply]
      simp [he1, h1]
    · have he2 : e₂ 2 = 1 := by simp [e₂_apply]
      simp [he2]

private lemma edgeXY_eq_cases {i j : Fin 6} {u w : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hx : edgeX i u = edgeX j w) (hy : edgeY i u = edgeY j w) :
    (i = j ∧ u = w) ∨
      (j = finRotate 6 i ∧ u = 1 ∧ w = 0) ∨
      (i = finRotate 6 j ∧ u = 0 ∧ w = 1) ∨
      (i = 1 ∧ j = 3 ∧ u = 1 / 4 ∧ w = 3 / 4) ∨
      (i = 3 ∧ j = 1 ∧ u = 3 / 4 ∧ w = 1 / 4) ∨
      (i = 1 ∧ j = 5 ∧ u = 3 / 4 ∧ w = 1 / 4) ∨
      (i = 5 ∧ j = 1 ∧ u = 1 / 4 ∧ w = 3 / 4) ∨
      (i = 3 ∧ j = 5 ∧ u = 1 / 4 ∧ w = 3 / 4) ∨
      (i = 5 ∧ j = 3 ∧ u = 3 / 4 ∧ w = 1 / 4) := by
  rcases hu with ⟨hu0, hu1⟩
  rcases hw with ⟨hw0, hw1⟩
  fin_cases i <;> fin_cases j <;> simp only [edgeX, edgeY] at hx hy
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact False.elim (by linarith)
  · exact False.elim (by linarith)
  · exact False.elim (by linarith)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith, by linarith⟩)))
  · exact False.elim (by linarith)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith, by linarith⟩)))))
  · exact False.elim (by linarith)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact False.elim (by linarith)
  · exact False.elim (by linarith)
  · exact False.elim (by linarith)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith, by linarith⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl, by linarith, by linarith⟩)))))))
  · exact False.elim (by linarith)
  · exact False.elim (by linarith)
  · exact False.elim (by linarith)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, by linarith⟩
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl, by linarith, by linarith⟩))))))
  · exact False.elim (by linarith)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨rfl, rfl, by linarith, by linarith⟩)))))))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩))
  · exact Or.inl ⟨rfl, by linarith⟩

private lemma trefoilPolygon_projAlong_eq_cases {i j : Fin 6} {u w : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (h : Polygon.projAlong ℝ 0 e₂ (trefoilPolygon.edgePath ℝ i u) =
      Polygon.projAlong ℝ 0 e₂ (trefoilPolygon.edgePath ℝ j w)) :
    (i = j ∧ u = w) ∨
      (j = finRotate 6 i ∧ u = 1 ∧ w = 0) ∨
      (i = finRotate 6 j ∧ u = 0 ∧ w = 1) ∨
      (i = 1 ∧ j = 3 ∧ u = 1 / 4 ∧ w = 3 / 4) ∨
      (i = 3 ∧ j = 1 ∧ u = 3 / 4 ∧ w = 1 / 4) ∨
      (i = 1 ∧ j = 5 ∧ u = 3 / 4 ∧ w = 1 / 4) ∨
      (i = 5 ∧ j = 1 ∧ u = 1 / 4 ∧ w = 3 / 4) ∨
      (i = 3 ∧ j = 5 ∧ u = 1 / 4 ∧ w = 3 / 4) ∨
      (i = 5 ∧ j = 3 ∧ u = 3 / 4 ∧ w = 1 / 4) := by
  obtain ⟨hx, hy⟩ := (projAlong_zero_e₂_eq_iff _ _).mp h
  rw [edgePath_0_eq, edgePath_0_eq] at hx
  rw [edgePath_1_eq, edgePath_1_eq] at hy
  exact edgeXY_eq_cases hu hw hx hy

private lemma trefoilPolygon_edgePath_eq_self_of_endpoints {i j : Fin 6} {u w : ℝ}
    (h1 : u = 1 ∧ w = 0 ∧ j = finRotate 6 i) :
    trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ j w := by
  rcases h1 with ⟨rfl, rfl, rfl⟩
  simp [Polygon.edgePath]

private lemma trefoil_fiber_02 {i : Fin 6} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hx : edgeX i u = 0) (hy : edgeY i u = 2) :
    trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ 1 (1 / 4) ∨
      trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ 3 (3 / 4) := by
  fin_cases i <;> simp only [edgeX, edgeY] at hx hy
  · norm_num at hx
  · have hu_eq : u = 1 / 4 := by linarith
    subst hu_eq
    exact Or.inl rfl
  · norm_num at hy
  · have hu_eq : u = 3 / 4 := by linarith
    subst hu_eq
    exact Or.inr rfl
  · linarith
  · norm_num at hy

private lemma trefoil_fiber_20 {i : Fin 6} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hx : edgeX i u = 2) (hy : edgeY i u = 0) :
    trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ 1 (3 / 4) ∨
      trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ 5 (1 / 4) := by
  fin_cases i <;> simp only [edgeX, edgeY] at hx hy
  · norm_num at hx
  · have hu_eq : u = 3 / 4 := by linarith
    subst hu_eq
    exact Or.inl rfl
  · norm_num at hy
  · norm_num at hx
  · linarith
  · have hu_eq : u = 1 / 4 := by linarith
    subst hu_eq
    exact Or.inr rfl

private lemma trefoil_fiber_00 {i : Fin 6} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hx : edgeX i u = 0) (hy : edgeY i u = 0) :
    trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ 3 (1 / 4) ∨
      trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ 5 (3 / 4) := by
  fin_cases i <;> simp only [edgeX, edgeY] at hx hy
  · norm_num at hx
  · linarith
  · norm_num at hy
  · have hu_eq : u = 1 / 4 := by linarith
    subst hu_eq
    exact Or.inl rfl
  · linarith
  · have hu_eq : u = 3 / 4 := by linarith
    subst hu_eq
    exact Or.inr rfl

private lemma trefoilPolygon_isSimple : trefoilPolygon.IsSimple ℝ := by
  refine ⟨fun i ↦ ?_, fun i j x hij hx hy ↦ ?_⟩
  · intro heq
    have h0 := congrArg (fun v : V3 ↦ v 0) heq
    have h1 := congrArg (fun v : V3 ↦ v 1) heq
    fin_cases i <;> simp [finRotate_apply, trefoilPolygon_0, trefoilPolygon_1, trefoilPolygon_2,
      trefoilPolygon_3, trefoilPolygon_4, trefoilPolygon_5] at h0 h1 <;> linarith
  · rw [Polygon.edgeSet_eq_image_edgePath] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, hxy⟩ := hy
    have hproj := congrArg (Polygon.projAlong ℝ 0 e₂) hxy
    have hz := congrArg (fun v : V3 ↦ v 2) hxy
    rw [edgePath_2_eq, edgePath_2_eq] at hz
    rcases trefoilPolygon_projAlong_eq_cases hu hw hproj.symm with
      ⟨rfl, -⟩ | ⟨hj, rfl, -⟩ | ⟨hi, rfl, -⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hij
    · left
      exact ⟨hj, by simp [Polygon.edgePath, ← hj]⟩
    · right
      exact ⟨hi, by simp [Polygon.edgePath]⟩
    all_goals
      simp only [edgeZ] at hz
      norm_num at hz

private lemma trefoilPolygon_isRegularProjection :
    trefoilPolygon.IsRegularProjection ℝ (Polygon.projAlong ℝ 0 e₂) := by
  refine ⟨fun x y z hx hy hz hxy hxz ↦ ?_, fun v x hx hxv ↦ ?_⟩
  · rw [Polygon.boundary, Set.mem_iUnion] at hx hy hz
    obtain ⟨i, hx⟩ := hx
    obtain ⟨j, hy⟩ := hy
    obtain ⟨k, hz⟩ := hz
    rw [Polygon.edgeSet_eq_image_edgePath] at hx hy hz
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v', hv, rfl⟩ := hy
    obtain ⟨w, hw, rfl⟩ := hz
    have hthree :
        ∀ (a b : V3),
          (trefoilPolygon.edgePath ℝ i u = a ∨ trefoilPolygon.edgePath ℝ i u = b) →
          (trefoilPolygon.edgePath ℝ j v' = a ∨ trefoilPolygon.edgePath ℝ j v' = b) →
          (trefoilPolygon.edgePath ℝ k w = a ∨ trefoilPolygon.edgePath ℝ k w = b) →
          trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ j v' ∨
            trefoilPolygon.edgePath ℝ i u = trefoilPolygon.edgePath ℝ k w ∨
            trefoilPolygon.edgePath ℝ j v' = trefoilPolygon.edgePath ℝ k w := by
      rintro a b (ha1 | ha1) (hb1 | hb1) (hc1 | hc1) <;> simp [ha1, hb1, hc1]
    have hproj_z := (projAlong_zero_e₂_eq_iff _ _).mp hxz
    rw [edgePath_0_eq, edgePath_0_eq] at hproj_z
    rw [edgePath_1_eq, edgePath_1_eq] at hproj_z
    rcases trefoilPolygon_projAlong_eq_cases hu hv hxy with
      ⟨rfl, rfl⟩ | h1 | h1 |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl (trefoilPolygon_edgePath_eq_self_of_endpoints ⟨h1.2.1, h1.2.2, h1.1⟩)
    · exact Or.inl (trefoilPolygon_edgePath_eq_self_of_endpoints ⟨h1.2.2, h1.2.1, h1.1⟩).symm
    · refine hthree _ _ (Or.inl rfl) (Or.inr rfl)
        (trefoil_fiber_02 hw (by rw [← hproj_z.1]; norm_num [edgeX])
          (by rw [← hproj_z.2]; norm_num [edgeY]))
    · refine hthree _ _ (Or.inr rfl) (Or.inl rfl)
        (trefoil_fiber_02 hw (by rw [← hproj_z.1]; norm_num [edgeX])
          (by rw [← hproj_z.2]; norm_num [edgeY]))
    · refine hthree _ _ (Or.inl rfl) (Or.inr rfl)
        (trefoil_fiber_20 hw (by rw [← hproj_z.1]; norm_num [edgeX])
          (by rw [← hproj_z.2]; norm_num [edgeY]))
    · refine hthree _ _ (Or.inr rfl) (Or.inl rfl)
        (trefoil_fiber_20 hw (by rw [← hproj_z.1]; norm_num [edgeX])
          (by rw [← hproj_z.2]; norm_num [edgeY]))
    · refine hthree _ _ (Or.inl rfl) (Or.inr rfl)
        (trefoil_fiber_00 hw (by rw [← hproj_z.1]; norm_num [edgeX])
          (by rw [← hproj_z.2]; norm_num [edgeY]))
    · refine hthree _ _ (Or.inr rfl) (Or.inl rfl)
        (trefoil_fiber_00 hw (by rw [← hproj_z.1]; norm_num [edgeX])
          (by rw [← hproj_z.2]; norm_num [edgeY]))
  · rw [Polygon.boundary, Set.mem_iUnion] at hx
    obtain ⟨i, hx⟩ := hx
    rw [Polygon.edgeSet_eq_image_edgePath] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have hv0 : trefoilPolygon v = trefoilPolygon.edgePath ℝ v 0 := by
      simp [Polygon.edgePath]
    rw [hv0] at hxv ⊢
    rcases trefoilPolygon_projAlong_eq_cases hu ⟨le_rfl, zero_le_one⟩ hxv with
      ⟨rfl, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · rfl
    · exact trefoilPolygon_edgePath_eq_self_of_endpoints ⟨h1.2.1, h1.2.2, h1.1⟩
    · exact (trefoilPolygon_edgePath_eq_self_of_endpoints ⟨h1.2.2, h1.2.1, h1.1⟩).symm
    all_goals
      rcases h1 with ⟨-, -, -, h0⟩
      norm_num at h0

private lemma boundaryParam_trefoil_eq_edgePath {i : Fin 6} {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    trefoilPolygon.boundaryParam ((i : ℝ) + u) = trefoilPolygon.edgePath ℝ i u := by
  rw [Polygon.boundaryParam_eq_edgePath_edgeIndexAt, Polygon.edgeIndexAt_natCast_add i hu,
    Int.fract_natCast_add, Int.fract_eq_self.mpr hu]

private lemma trefoilPolygon_doublePoints_exact :
    trefoilPolygon.doublePoints ℝ (Polygon.projAlong ℝ 0 e₂) =
      {trefoilPolygon.edgePath ℝ 1 (1 / 4), trefoilPolygon.edgePath ℝ 1 (3 / 4),
        trefoilPolygon.edgePath ℝ 3 (1 / 4), trefoilPolygon.edgePath ℝ 3 (3 / 4),
        trefoilPolygon.edgePath ℝ 5 (1 / 4), trefoilPolygon.edgePath ℝ 5 (3 / 4)} := by
  ext x
  rw [Polygon.mem_doublePoints]
  constructor
  · rintro ⟨hx, y, hy, hne, hproj⟩
    rw [Polygon.boundary, Set.mem_iUnion] at hx hy
    obtain ⟨i, hx⟩ := hx
    obtain ⟨j, hy⟩ := hy
    rw [Polygon.edgeSet_eq_image_edgePath] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    rcases trefoilPolygon_projAlong_eq_cases hu hw hproj.symm with
      ⟨rfl, rfl⟩ | h1 | h1 |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · exact absurd (trefoilPolygon_edgePath_eq_self_of_endpoints ⟨h1.2.1, h1.2.2, h1.1⟩).symm hne
    · exact absurd (trefoilPolygon_edgePath_eq_self_of_endpoints ⟨h1.2.2, h1.2.1, h1.1⟩) hne
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  · intro hmem
    have hpair : ∀ (i j : Fin 6) (u w : ℝ), u ∈ Icc (0 : ℝ) 1 → w ∈ Icc (0 : ℝ) 1 →
        edgeZ j w ≠ edgeZ i u → edgeX j w = edgeX i u → edgeY j w = edgeY i u →
        trefoilPolygon.edgePath ℝ i u ∈ trefoilPolygon.boundary ℝ ∧
          ∃ y ∈ trefoilPolygon.boundary ℝ, y ≠ trefoilPolygon.edgePath ℝ i u ∧
            Polygon.projAlong ℝ 0 e₂ y =
              Polygon.projAlong ℝ 0 e₂ (trefoilPolygon.edgePath ℝ i u) := by
      intro i j u w hu hw hzne hxne hyne
      refine ⟨Set.mem_iUnion.mpr ⟨i, ⟨u, hu, rfl⟩⟩, trefoilPolygon.edgePath ℝ j w,
        Set.mem_iUnion.mpr ⟨j, ⟨w, hw, rfl⟩⟩, fun h ↦ ?_, ?_⟩
      · have h2 := congrArg (fun v : V3 ↦ v 2) h
        rw [edgePath_2_eq, edgePath_2_eq] at h2
        exact hzne h2
      · rw [projAlong_zero_e₂_eq_iff, edgePath_0_eq, edgePath_0_eq, edgePath_1_eq, edgePath_1_eq]
        exact ⟨hxne, hyne⟩
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hpair 1 3 (1 / 4) (3 / 4) (by norm_num) (by norm_num)
        (by norm_num [edgeZ]) (by norm_num [edgeX]) (by norm_num [edgeY])
    · exact hpair 1 5 (3 / 4) (1 / 4) (by norm_num) (by norm_num)
        (by norm_num [edgeZ]) (by norm_num [edgeX]) (by norm_num [edgeY])
    · exact hpair 3 5 (1 / 4) (3 / 4) (by norm_num) (by norm_num)
        (by norm_num [edgeZ]) (by norm_num [edgeX]) (by norm_num [edgeY])
    · exact hpair 3 1 (3 / 4) (1 / 4) (by norm_num) (by norm_num)
        (by norm_num [edgeZ]) (by norm_num [edgeX]) (by norm_num [edgeY])
    · exact hpair 5 1 (1 / 4) (3 / 4) (by norm_num) (by norm_num)
        (by norm_num [edgeZ]) (by norm_num [edgeX]) (by norm_num [edgeY])
    · exact hpair 5 3 (3 / 4) (1 / 4) (by norm_num) (by norm_num)
        (by norm_num [edgeZ]) (by norm_num [edgeX]) (by norm_num [edgeY])

private noncomputable def trefoilVisitTimeVal : Fin 6 → ℝ
  | 0 => 5 / 4
  | 1 => 7 / 4
  | 2 => 13 / 4
  | 3 => 15 / 4
  | 4 => 21 / 4
  | 5 => 23 / 4

private lemma trefoilVisitTimeVal_eq_0 : trefoilVisitTimeVal 0 = (1 : Fin 6).val + 1 / 4 := by
  norm_num [trefoilVisitTimeVal]

private lemma trefoilVisitTimeVal_eq_1 : trefoilVisitTimeVal 1 = (1 : Fin 6).val + 3 / 4 := by
  norm_num [trefoilVisitTimeVal]

private lemma trefoilVisitTimeVal_eq_2 : trefoilVisitTimeVal 2 = (3 : Fin 6).val + 1 / 4 := by
  norm_num [trefoilVisitTimeVal]

private lemma trefoilVisitTimeVal_eq_3 : trefoilVisitTimeVal 3 = (3 : Fin 6).val + 3 / 4 := by
  norm_num [trefoilVisitTimeVal]

private lemma trefoilVisitTimeVal_eq_4 : trefoilVisitTimeVal 4 = (5 : Fin 6).val + 1 / 4 := by
  norm_num [trefoilVisitTimeVal]

private lemma trefoilVisitTimeVal_eq_5 : trefoilVisitTimeVal 5 = (5 : Fin 6).val + 3 / 4 := by
  norm_num [trefoilVisitTimeVal]

private lemma strictMono_trefoilVisitTimeVal : StrictMono trefoilVisitTimeVal := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;>
    first | exact False.elim (by omega) | norm_num [trefoilVisitTimeVal]

private lemma trefoil_visit_edgePath_0 :
    trefoilPolygon.boundaryParam (trefoilVisitTimeVal 0) = trefoilPolygon.edgePath ℝ 1 (1 / 4) := by
  rw [trefoilVisitTimeVal_eq_0, boundaryParam_trefoil_eq_edgePath (by norm_num)]

private lemma trefoil_visit_edgePath_1 :
    trefoilPolygon.boundaryParam (trefoilVisitTimeVal 1) = trefoilPolygon.edgePath ℝ 1 (3 / 4) := by
  rw [trefoilVisitTimeVal_eq_1, boundaryParam_trefoil_eq_edgePath (by norm_num)]

private lemma trefoil_visit_edgePath_2 :
    trefoilPolygon.boundaryParam (trefoilVisitTimeVal 2) = trefoilPolygon.edgePath ℝ 3 (1 / 4) := by
  rw [trefoilVisitTimeVal_eq_2, boundaryParam_trefoil_eq_edgePath (by norm_num)]

private lemma trefoil_visit_edgePath_3 :
    trefoilPolygon.boundaryParam (trefoilVisitTimeVal 3) = trefoilPolygon.edgePath ℝ 3 (3 / 4) := by
  rw [trefoilVisitTimeVal_eq_3, boundaryParam_trefoil_eq_edgePath (by norm_num)]

private lemma trefoil_visit_edgePath_4 :
    trefoilPolygon.boundaryParam (trefoilVisitTimeVal 4) = trefoilPolygon.edgePath ℝ 5 (1 / 4) := by
  rw [trefoilVisitTimeVal_eq_4, boundaryParam_trefoil_eq_edgePath (by norm_num)]

private lemma trefoil_visit_edgePath_5 :
    trefoilPolygon.boundaryParam (trefoilVisitTimeVal 5) = trefoilPolygon.edgePath ℝ 5 (3 / 4) := by
  rw [trefoilVisitTimeVal_eq_5, boundaryParam_trefoil_eq_edgePath (by norm_num)]

private lemma range_trefoilVisitTimeVal_eq_crossingTimes :
    range trefoilVisitTimeVal = trefoilPolygon.crossingTimes 0 e₂ := by
  ext t
  rw [Polygon.mem_crossingTimes, trefoilPolygon_doublePoints_exact]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨by norm_num [trefoilVisitTimeVal], ?_⟩
      change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 0) ∈ _
      rw [trefoil_visit_edgePath_0]; simp
    · refine ⟨by norm_num [trefoilVisitTimeVal], ?_⟩
      change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 1) ∈ _
      rw [trefoil_visit_edgePath_1]; simp
    · refine ⟨by norm_num [trefoilVisitTimeVal], ?_⟩
      change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 2) ∈ _
      rw [trefoil_visit_edgePath_2]; simp
    · refine ⟨by norm_num [trefoilVisitTimeVal], ?_⟩
      change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 3) ∈ _
      rw [trefoil_visit_edgePath_3]; simp
    · refine ⟨by norm_num [trefoilVisitTimeVal], ?_⟩
      change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 4) ∈ _
      rw [trefoil_visit_edgePath_4]; simp
    · refine ⟨by norm_num [trefoilVisitTimeVal], ?_⟩
      change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 5) ∈ _
      rw [trefoil_visit_edgePath_5]; simp
  · rintro ⟨htI, hmem⟩
    have hbij : ∀ p ∈ ({trefoilPolygon.edgePath ℝ 1 (1 / 4), trefoilPolygon.edgePath ℝ 1 (3 / 4),
        trefoilPolygon.edgePath ℝ 3 (1 / 4), trefoilPolygon.edgePath ℝ 3 (3 / 4),
        trefoilPolygon.edgePath ℝ 5 (1 / 4), trefoilPolygon.edgePath ℝ 5 (3 / 4)} : Set V3),
        ∃ k : Fin 6, trefoilPolygon.boundaryParam (trefoilVisitTimeVal k) = p := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, trefoil_visit_edgePath_0⟩
      · exact ⟨1, trefoil_visit_edgePath_1⟩
      · exact ⟨2, trefoil_visit_edgePath_2⟩
      · exact ⟨3, trefoil_visit_edgePath_3⟩
      · exact ⟨4, trefoil_visit_edgePath_4⟩
      · exact ⟨5, trefoil_visit_edgePath_5⟩
    obtain ⟨k, hk⟩ := hbij _ hmem
    have hkI : trefoilVisitTimeVal k ∈ Ico (0 : ℝ) 6 := by
      fin_cases k <;> norm_num [trefoilVisitTimeVal]
    have hteq : t = trefoilVisitTimeVal k :=
      trefoilPolygon_isSimple.injOn_boundaryParam htI hkI hk.symm
    exact ⟨k, hteq.symm⟩

private lemma trefoilPolygon_ncard_doublePoints :
    (trefoilPolygon.doublePoints ℝ (Polygon.projAlong ℝ 0 e₂)).ncard = 6 := by
  rw [← Polygon.ncard_crossingTimes trefoilPolygon_isSimple,
    ← range_trefoilVisitTimeVal_eq_crossingTimes,
    Set.ncard_range_of_injective strictMono_trefoilVisitTimeVal.injective, Nat.card_fin]

private lemma trefoil_visitParam_coord (k : Fin 6) :
    (trefoilPolygon.boundaryParam (trefoilVisitTimeVal k) 0,
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal k) 1) =
    match k with
    | 0 => (0, 2)
    | 1 => (2, 0)
    | 2 => (0, 0)
    | 3 => (0, 2)
    | 4 => (2, 0)
    | 5 => (0, 0) := by
  fin_cases k
  · change (trefoilPolygon.boundaryParam (trefoilVisitTimeVal 0) 0,
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal 0) 1) = (0, 2)
    rw [trefoil_visit_edgePath_0, edgePath_0_eq, edgePath_1_eq]; norm_num [edgeX, edgeY]
  · change (trefoilPolygon.boundaryParam (trefoilVisitTimeVal 1) 0,
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal 1) 1) = (2, 0)
    rw [trefoil_visit_edgePath_1, edgePath_0_eq, edgePath_1_eq]; norm_num [edgeX, edgeY]
  · change (trefoilPolygon.boundaryParam (trefoilVisitTimeVal 2) 0,
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal 2) 1) = (0, 0)
    rw [trefoil_visit_edgePath_2, edgePath_0_eq, edgePath_1_eq]; norm_num [edgeX, edgeY]
  · change (trefoilPolygon.boundaryParam (trefoilVisitTimeVal 3) 0,
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal 3) 1) = (0, 2)
    rw [trefoil_visit_edgePath_3, edgePath_0_eq, edgePath_1_eq]; norm_num [edgeX, edgeY]
  · change (trefoilPolygon.boundaryParam (trefoilVisitTimeVal 4) 0,
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal 4) 1) = (2, 0)
    rw [trefoil_visit_edgePath_4, edgePath_0_eq, edgePath_1_eq]; norm_num [edgeX, edgeY]
  · change (trefoilPolygon.boundaryParam (trefoilVisitTimeVal 5) 0,
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal 5) 1) = (0, 0)
    rw [trefoil_visit_edgePath_5, edgePath_0_eq, edgePath_1_eq]; norm_num [edgeX, edgeY]

private lemma trefoil_visitParam_z (k : Fin 6) :
    trefoilPolygon.boundaryParam (trefoilVisitTimeVal k) 2 =
      if k.val % 2 = 0 then (1 / 2 : ℝ) else -1 / 2 := by
  fin_cases k
  · change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 0) 2 = 1 / 2
    rw [trefoil_visit_edgePath_0, edgePath_2_eq]; norm_num [edgeZ]
  · change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 1) 2 = -1 / 2
    rw [trefoil_visit_edgePath_1, edgePath_2_eq]; norm_num [edgeZ]
  · change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 2) 2 = 1 / 2
    rw [trefoil_visit_edgePath_2, edgePath_2_eq]; norm_num [edgeZ]
  · change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 3) 2 = -1 / 2
    rw [trefoil_visit_edgePath_3, edgePath_2_eq]; norm_num [edgeZ]
  · change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 4) 2 = 1 / 2
    rw [trefoil_visit_edgePath_4, edgePath_2_eq]; norm_num [edgeZ]
  · change trefoilPolygon.boundaryParam (trefoilVisitTimeVal 5) 2 = -1 / 2
    rw [trefoil_visit_edgePath_5, edgePath_2_eq]; norm_num [edgeZ]

private lemma trefoil_sub_eq_e2 {a b : Fin 6}
    (ha : (trefoilPolygon.boundaryParam (trefoilVisitTimeVal a) 0,
        trefoilPolygon.boundaryParam (trefoilVisitTimeVal a) 1) =
      (trefoilPolygon.boundaryParam (trefoilVisitTimeVal b) 0,
        trefoilPolygon.boundaryParam (trefoilVisitTimeVal b) 1))
    (hz : trefoilPolygon.boundaryParam (trefoilVisitTimeVal a) 2 -
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal b) 2 = 1) :
    (1 : ℝ) • e₂ = trefoilPolygon.boundaryParam (trefoilVisitTimeVal a) -ᵥ
      trefoilPolygon.boundaryParam (trefoilVisitTimeVal b) := by
  ext c
  fin_cases c
  · have h0 := congrArg Prod.fst ha
    have he0 : e₂ 0 = 0 := by simp [e₂_apply]
    simp [he0]; linarith
  · have h1 := congrArg Prod.snd ha
    have he1 : e₂ 1 = 0 := by simp [e₂_apply]
    simp [he1]; linarith
  · have he2 : e₂ 2 = 1 := by simp [e₂_apply]
    simp [he2]; linarith

private def trefoilPartnerFun : Fin (2 * 3) → Fin (2 * 3)
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 0
  | 4 => 1
  | 5 => 2

private lemma trefoilPartnerFun_involutive : Involutive trefoilPartnerFun := by
  intro i
  fin_cases i <;> rfl

private lemma trefoilPartnerFun_ne (i : Fin (2 * 3)) : trefoilPartnerFun i ≠ i := by
  fin_cases i <;> decide

private def trefoilVisitFun : Fin (2 * 3) → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 1
  | 5 => 2

private def trefoilOverFun : Fin (2 * 3) → Bool
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false

private def trefoilPhiFun : Fin (2 * 3) × Bool → Fin (4 * 3)
  | (0, false) => 0
  | (0, true) => 2
  | (1, false) => 5
  | (1, true) => 7
  | (2, false) => 8
  | (2, true) => 10
  | (3, false) => 1
  | (3, true) => 3
  | (4, false) => 4
  | (4, true) => 6
  | (5, false) => 9
  | (5, true) => 11

private def trefoilPhiInv : Fin (4 * 3) → Fin (2 * 3) × Bool
  | 0 => (0, false)
  | 1 => (3, false)
  | 2 => (0, true)
  | 3 => (3, true)
  | 4 => (4, false)
  | 5 => (1, false)
  | 6 => (4, true)
  | 7 => (1, true)
  | 8 => (2, false)
  | 9 => (5, false)
  | 10 => (2, true)
  | 11 => (5, true)

private def trefoilPhi : Fin (2 * 3) × Bool ≃ Fin (4 * 3) where
  toFun := trefoilPhiFun
  invFun := trefoilPhiInv
  left_inv := by decide
  right_inv := by decide

private def trefoilSlotPair : Fin (2 * 3) × Bool → Fin 3 × Fin 4
  | (0, false) => (0, 0)
  | (0, true) => (0, 2)
  | (1, false) => (1, 1)
  | (1, true) => (1, 3)
  | (2, false) => (2, 0)
  | (2, true) => (2, 2)
  | (3, false) => (0, 1)
  | (3, true) => (0, 3)
  | (4, false) => (1, 0)
  | (4, true) => (1, 2)
  | (5, false) => (2, 1)
  | (5, true) => (2, 3)

private lemma trefoilPhi_eq_crossingSlotEquiv (p : Fin (2 * 3) × Bool) :
    trefoilPhi p = PDCode.crossingSlotEquiv 3 (trefoilSlotPair p) := by
  apply Fin.ext
  rw [PDCode.crossingSlotEquiv_apply_val]
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

private lemma crossingSlotEquiv_three_eq (c : Fin 3) (s : Fin 4) :
    PDCode.crossingSlotEquiv 3 (c, s) = ⟨s.val + 4 * c.val, by omega⟩ :=
  Fin.ext (PDCode.crossingSlotEquiv_apply_val c s)

private def trefoilG0 : BasedOrientedGaussCode 3 where
  visit := trefoilVisitFun
  over := trefoilOverFun
  sign := fun _ ↦ 1
  partner := TauCeti.PerfectMatching.ofInvolutive trefoilPartnerFun_involutive trefoilPartnerFun_ne
  visit_eq_iff := by
    intro i j
    rw [TauCeti.PerfectMatching.ofInvolutive_apply]
    fin_cases i <;> fin_cases j <;> decide
  over_partner := by
    intro i
    rw [TauCeti.PerfectMatching.ofInvolutive_apply]
    fin_cases i <;> decide

private lemma trefoilG0_crossingVisit (c : Fin 3) (s : Fin 4) :
    trefoilG0.crossingVisit c s = (trefoilPhiInv (PDCode.crossingSlotEquiv 3 (c, s))).1 := by
  apply trefoilG0.visitDataEquiv.injective
  rw [TauCeti.BasedOrientedGaussCode.visitDataEquiv_apply,
    TauCeti.BasedOrientedGaussCode.visitDataEquiv_apply,
    TauCeti.BasedOrientedGaussCode.visit_crossingVisit,
    TauCeti.BasedOrientedGaussCode.over_crossingVisit, crossingSlotEquiv_three_eq c s]
  fin_cases c <;> fin_cases s <;> decide

private lemma trefoilG0_relabel_eq :
    trefoilG0.toOrientedPDCode.relabel ((TauCeti.visitHalfEdgeEquiv 3).symm.trans trefoilPhi)
        (Equiv.refl _) =
      TauCeti.rightHandedTrefoilPDCode := by
  apply TauCeti.BasedOrientedGaussCode.relabel_toOrientedPDCode_eq (by decide) trefoilG0
    TauCeti.rightHandedTrefoilPDCode trefoilPhi
  · intro i
    rw [trefoilPhi_eq_crossingSlotEquiv, TauCeti.rightHandedTrefoilPDCode_edgePair_apply,
      trefoilPhi_eq_crossingSlotEquiv]
    fin_cases i <;> simp [trefoilSlotPair, finRotate_apply]
  · intro i b
    fin_cases i <;> cases b <;>
      rw [trefoilPhi_eq_crossingSlotEquiv] <;>
      dsimp [trefoilSlotPair] <;>
      rw [TauCeti.rightHandedTrefoilPDCode_orientation_crossing] <;>
      decide
  · intro c slot
    rw [TauCeti.rightHandedTrefoilPDCode_halfEdge, Equiv.Perm.one_apply,
      trefoilG0_crossingVisit c slot, TauCeti.BasedOrientedGaussCode.crossingOutgoing_def,
      crossingSlotEquiv_three_eq c slot]
    have hsign0 : trefoilG0.sign c = 1 := rfl
    simp only [hsign0, ↓reduceIte]
    fin_cases c <;> fin_cases slot <;> decide
  · intro c
    exact TauCeti.rightHandedTrefoilPDCode_overPair c
  · exact TauCeti.rightHandedTrefoilPDCode_crossinglessComponentCount

private lemma trefoilGaussCode_reidemeisterEquiv_rightHanded :
    let G := Polygon.gaussCode trefoilPolygon_isSimple trefoilPolygon_isRegularProjection stdB3
    G.toOrientedPDCode.ReidemeisterEquiv TauCeti.rightHandedTrefoilPDCode := by
  intro G
  have hnc := trefoilPolygon_ncard_doublePoints
  have h2 : 2 * ((trefoilPolygon.doublePoints ℝ (Polygon.projAlong ℝ 0 e₂)).ncard / 2) = 6 := by
    rw [hnc]
  have hm : (trefoilPolygon.doublePoints ℝ (Polygon.projAlong ℝ 0 e₂)).ncard / 2 = 3 := by
    rw [hnc]
  let visitT : Fin 6 → ℝ := fun i ↦
    Polygon.visitTime trefoilPolygon_isSimple
      trefoilPolygon_isRegularProjection (Fin.cast h2.symm i)
  have hvis_eq : visitT = trefoilVisitTimeVal := by
    have hmono : StrictMono visitT :=
      (Polygon.strictMono_visitTime trefoilPolygon_isSimple
        trefoilPolygon_isRegularProjection).comp (Fin.cast_strictMono h2.symm)
    have hcastSurj : Surjective (Fin.cast h2.symm) := fun x ↦ ⟨Fin.cast h2 x, by simp⟩
    have hr : range visitT = range trefoilVisitTimeVal := by
      rw [show visitT = _ ∘ Fin.cast h2.symm from rfl, range_comp, hcastSurj.range_eq,
        image_univ, Polygon.range_visitTime, range_trefoilVisitTimeVal_eq_crossingTimes]
    exact (hmono.range_inj_of_wellFoundedLT strictMono_trefoilVisitTimeVal).mp hr
  have hv (i : Fin 6) :
      Polygon.visitTime trefoilPolygon_isSimple trefoilPolygon_isRegularProjection
        (Fin.cast h2.symm i) = trefoilVisitTimeVal i :=
    congrFun hvis_eq i
  have hpart_val : ∀ i : Fin 6,
      (G.partner.val (Fin.cast h2.symm i)) = Fin.cast h2.symm (trefoilPartnerFun i) := by
    intro i
    let p_i := G.partner.val (Fin.cast h2.symm i)
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, p_i = Fin.cast h2.symm j := ⟨Fin.cast h2 p_i, by simp⟩
    have hneq : i ≠ j := by
      intro hij
      apply G.partner.apply_ne (Fin.cast h2.symm i)
      change p_i = Fin.cast h2.symm i
      rw [hj, hij]
    have hproj : Polygon.projAlong ℝ 0 e₂ (trefoilPolygon.boundaryParam (trefoilVisitTimeVal j)) =
        Polygon.projAlong ℝ 0 e₂ (trefoilPolygon.boundaryParam (trefoilVisitTimeVal i)) := by
      have hsame := (Polygon.gaussCode_visit_eq_visit_iff stdB3 trefoilPolygon_isSimple
        trefoilPolygon_isRegularProjection p_i (Fin.cast h2.symm i)).mp
        (G.visit_partner (Fin.cast h2.symm i))
      rwa [hj, hv, hv] at hsame
    obtain ⟨hp0, hp1⟩ := (projAlong_zero_e₂_eq_iff _ _).mp hproj
    have hpair :
        (trefoilPolygon.boundaryParam (trefoilVisitTimeVal j) 0,
          trefoilPolygon.boundaryParam (trefoilVisitTimeVal j) 1) =
        (trefoilPolygon.boundaryParam (trefoilVisitTimeVal i) 0,
          trefoilPolygon.boundaryParam (trefoilVisitTimeVal i) 1) :=
      Prod.ext hp0 hp1
    rw [trefoil_visitParam_coord j, trefoil_visitParam_coord i] at hpair
    fin_cases i <;> fin_cases j <;> dsimp [trefoilPartnerFun] at hpair ⊢
    all_goals first
    | exact absurd rfl hneq
    | exact hj
    | (simp only [Prod.mk.injEq] at hpair; norm_num at hpair)
  have hlt01 : G.visit (Fin.cast h2.symm 0) < G.visit (Fin.cast h2.symm 1) := by
    rw [Polygon.gaussCode_visit_lt_visit_iff, hpart_val 0, hpart_val 1, hv, hv, hv, hv]
    norm_num [trefoilPartnerFun, trefoilVisitTimeVal]
  have hlt12 : G.visit (Fin.cast h2.symm 1) < G.visit (Fin.cast h2.symm 2) := by
    rw [Polygon.gaussCode_visit_lt_visit_iff, hpart_val 1, hpart_val 2, hv, hv, hv, hv]
    norm_num [trefoilPartnerFun, trefoilVisitTimeVal]
  have h0_eq : (G.visit (Fin.cast h2.symm 0)).val = 0 := by
    have h01 : (G.visit (Fin.cast h2.symm 0)).val < (G.visit (Fin.cast h2.symm 1)).val := hlt01
    have h12 : (G.visit (Fin.cast h2.symm 1)).val < (G.visit (Fin.cast h2.symm 2)).val := hlt12
    have h2lt : (G.visit (Fin.cast h2.symm 2)).val < 3 := by
      have := (G.visit (Fin.cast h2.symm 2)).isLt; omega
    omega
  have h1_eq : (G.visit (Fin.cast h2.symm 1)).val = 1 := by
    have h01 : (G.visit (Fin.cast h2.symm 0)).val < (G.visit (Fin.cast h2.symm 1)).val := hlt01
    have h12 : (G.visit (Fin.cast h2.symm 1)).val < (G.visit (Fin.cast h2.symm 2)).val := hlt12
    have h2lt : (G.visit (Fin.cast h2.symm 2)).val < 3 := by
      have := (G.visit (Fin.cast h2.symm 2)).isLt; omega
    omega
  have h2_eq : (G.visit (Fin.cast h2.symm 2)).val = 2 := by
    have h01 : (G.visit (Fin.cast h2.symm 0)).val < (G.visit (Fin.cast h2.symm 1)).val := hlt01
    have h12 : (G.visit (Fin.cast h2.symm 1)).val < (G.visit (Fin.cast h2.symm 2)).val := hlt12
    have h2lt : (G.visit (Fin.cast h2.symm 2)).val < 3 := by
      have := (G.visit (Fin.cast h2.symm 2)).isLt; omega
    omega
  have hvis : ∀ i : Fin 6,
      G.visit (Fin.cast h2.symm i) = Fin.cast hm.symm (trefoilVisitFun i) := by
    intro i
    fin_cases i <;> dsimp [trefoilVisitFun]
    · ext; exact h0_eq
    · ext; exact h1_eq
    · ext; exact h2_eq
    · have hp := G.visit_partner (Fin.cast h2.symm 0)
      rw [hpart_val 0] at hp
      ext; simpa [trefoilPartnerFun, h0_eq] using congrArg Fin.val hp
    · have hp := G.visit_partner (Fin.cast h2.symm 1)
      rw [hpart_val 1] at hp
      ext; simpa [trefoilPartnerFun, h1_eq] using congrArg Fin.val hp
    · have hp := G.visit_partner (Fin.cast h2.symm 2)
      rw [hpart_val 2] at hp
      ext; simpa [trefoilPartnerFun, h2_eq] using congrArg Fin.val hp
  have hover : ∀ i : Fin 6, G.over (Fin.cast h2.symm i) = trefoilOverFun i := by
    have h0t : G.over (Fin.cast h2.symm 0) = true := by
      rw [Polygon.gaussCode_over_eq_true_iff, hpart_val 0, hv, hv]
      exact ⟨1, one_pos, trefoil_sub_eq_e2
        (by rw [trefoil_visitParam_coord 0, trefoil_visitParam_coord]; rfl)
        (by rw [trefoil_visitParam_z 0, trefoil_visitParam_z]
            norm_num [trefoilPartnerFun])⟩
    have h2t : G.over (Fin.cast h2.symm 2) = true := by
      rw [Polygon.gaussCode_over_eq_true_iff, hpart_val 2, hv, hv]
      exact ⟨1, one_pos, trefoil_sub_eq_e2
        (by rw [trefoil_visitParam_coord 2, trefoil_visitParam_coord]; rfl)
        (by rw [trefoil_visitParam_z 2, trefoil_visitParam_z]
            norm_num [trefoilPartnerFun])⟩
    have h4t : G.over (Fin.cast h2.symm 4) = true := by
      rw [Polygon.gaussCode_over_eq_true_iff, hpart_val 4, hv, hv]
      exact ⟨1, one_pos, trefoil_sub_eq_e2
        (by rw [trefoil_visitParam_coord 4, trefoil_visitParam_coord]; rfl)
        (by rw [trefoil_visitParam_z 4, trefoil_visitParam_z]
            norm_num [trefoilPartnerFun])⟩
    intro i
    fin_cases i <;> dsimp [trefoilOverFun]
    · exact h0t
    · have hp := G.over_partner (Fin.cast h2.symm 4)
      rw [hpart_val 4, h4t] at hp
      simpa [trefoilPartnerFun] using hp.symm
    · exact h2t
    · have hp := G.over_partner (Fin.cast h2.symm 0)
      rw [hpart_val 0, h0t] at hp
      simpa [trefoilPartnerFun] using hp.symm
    · exact h4t
    · have hp := G.over_partner (Fin.cast h2.symm 2)
      rw [hpart_val 2, h2t] at hp
      simpa [trefoilPartnerFun] using hp.symm
  have hsign : ∀ c : Fin 3, G.sign (Fin.cast hm.symm c) = 1 := by
    have hfrom (i : Fin 6) (hi : G.over (Fin.cast h2.symm i) = true) :
        (G.sign (G.visit (Fin.cast h2.symm i)) : ℤ) =
          SignType.sign (stdB3.det ![trefoilPolygon (finRotate 6 (Polygon.edgeIndexAt 6
              (trefoilVisitTimeVal i))) -ᵥ
              trefoilPolygon (Polygon.edgeIndexAt 6 (trefoilVisitTimeVal i)),
            trefoilPolygon (finRotate 6 (Polygon.edgeIndexAt 6
              (trefoilVisitTimeVal (trefoilPartnerFun i)))) -ᵥ
              trefoilPolygon (Polygon.edgeIndexAt 6
                (trefoilVisitTimeVal (trefoilPartnerFun i))), e₂]) := by
      have hs := Polygon.gaussCode_sign_visit stdB3 trefoilPolygon_isSimple
        trefoilPolygon_isRegularProjection hi
      rwa [hpart_val i, hv i, hv _] at hs
    have hc0 : G.sign (Fin.cast hm.symm 0) = 1 := by
      have h0 := hfrom 0 (hover 0)
      rw [hvis 0, stdB3_det] at h0
      have he1 : Polygon.edgeIndexAt 6 (trefoilVisitTimeVal 0) = 1 := by
        rw [trefoilVisitTimeVal_eq_0]; exact Polygon.edgeIndexAt_natCast_add 1 (by norm_num)
      have he3 : Polygon.edgeIndexAt 6 (trefoilVisitTimeVal 3) = 3 := by
        rw [trefoilVisitTimeVal_eq_3]; exact Polygon.edgeIndexAt_natCast_add 3 (by norm_num)
      simp only [trefoilVisitFun, trefoilPartnerFun, he1, he3, finRotate_apply,
        trefoilPolygon_1, trefoilPolygon_2, trefoilPolygon_3, trefoilPolygon_4,
        Fin.reduceAdd] at h0
      have hpos : (0 : ℝ) < ((pt3 3 (-1) (-1) -ᵥ pt3 (-1) 3 1) 0 *
          (pt3 0 3 (-1) -ᵥ pt3 0 (-1) 1) 1 -
          (pt3 3 (-1) (-1) -ᵥ pt3 (-1) 3 1) 1 *
          (pt3 0 3 (-1) -ᵥ pt3 0 (-1) 1) 0) := by
        simp [vsub_eq_sub]; norm_num
      rw [sign_pos hpos] at h0
      exact Units.ext (by simpa using h0)
    have hc1 : G.sign (Fin.cast hm.symm 1) = 1 := by
      have h4 := hfrom 4 (hover 4)
      rw [hvis 4, stdB3_det] at h4
      have he5 : Polygon.edgeIndexAt 6 (trefoilVisitTimeVal 4) = 5 := by
        rw [trefoilVisitTimeVal_eq_4]; exact Polygon.edgeIndexAt_natCast_add 5 (by norm_num)
      have he1 : Polygon.edgeIndexAt 6 (trefoilVisitTimeVal 1) = 1 := by
        rw [trefoilVisitTimeVal_eq_1]; exact Polygon.edgeIndexAt_natCast_add 1 (by norm_num)
      simp only [trefoilVisitFun, trefoilPartnerFun, he5, he1, finRotate_apply,
        trefoilPolygon_5, trefoilPolygon_0, trefoilPolygon_1, trefoilPolygon_2,
        Fin.reduceAdd] at h4
      have hpos : (0 : ℝ) < ((pt3 (-1) 0 (-1) -ᵥ pt3 3 0 1) 0 *
          (pt3 3 (-1) (-1) -ᵥ pt3 (-1) 3 1) 1 -
          (pt3 (-1) 0 (-1) -ᵥ pt3 3 0 1) 1 *
          (pt3 3 (-1) (-1) -ᵥ pt3 (-1) 3 1) 0) := by
        simp [vsub_eq_sub]; norm_num
      rw [sign_pos hpos] at h4
      exact Units.ext (by simpa using h4)
    have hc2 : G.sign (Fin.cast hm.symm 2) = 1 := by
      have h2' := hfrom 2 (hover 2)
      rw [hvis 2, stdB3_det] at h2'
      have he3 : Polygon.edgeIndexAt 6 (trefoilVisitTimeVal 2) = 3 := by
        rw [trefoilVisitTimeVal_eq_2]; exact Polygon.edgeIndexAt_natCast_add 3 (by norm_num)
      have he5 : Polygon.edgeIndexAt 6 (trefoilVisitTimeVal 5) = 5 := by
        rw [trefoilVisitTimeVal_eq_5]; exact Polygon.edgeIndexAt_natCast_add 5 (by norm_num)
      simp only [trefoilVisitFun, trefoilPartnerFun, he3, he5, finRotate_apply,
        trefoilPolygon_3, trefoilPolygon_4, trefoilPolygon_5, trefoilPolygon_0,
        Fin.reduceAdd] at h2'
      have hpos : (0 : ℝ) < ((pt3 0 3 (-1) -ᵥ pt3 0 (-1) 1) 0 *
          (pt3 (-1) 0 (-1) -ᵥ pt3 3 0 1) 1 -
          (pt3 0 3 (-1) -ᵥ pt3 0 (-1) 1) 1 *
          (pt3 (-1) 0 (-1) -ᵥ pt3 3 0 1) 0) := by
        simp [vsub_eq_sub]; norm_num
      rw [sign_pos hpos] at h2'
      exact Units.ext (by simpa using h2')
    intro c
    fin_cases c <;> first | exact hc0 | exact hc1 | exact hc2
  have hmk : ∀ (k : ℕ) (hk : k = 3) (G' : BasedOrientedGaussCode k),
      (∀ i : Fin 6, G'.visit (Fin.cast (by omega) i) = Fin.cast hk.symm (trefoilVisitFun i)) →
      (∀ i : Fin 6, G'.over (Fin.cast (by omega) i) = trefoilOverFun i) →
      (∀ c : Fin 3, G'.sign (Fin.cast hk.symm c) = 1) →
      (⟨k, G'⟩ : Σ m, BasedOrientedGaussCode m) = ⟨3, trefoilG0⟩ := by
    rintro k rfl G' hv' ho' hs'
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply BasedOrientedGaussCode.ext
    · funext i; exact hv' i
    · funext i; exact ho' i
    · funext c; exact hs' c
  have hG_eq : (⟨_, G⟩ : Σ k, BasedOrientedGaussCode k) = ⟨3, trefoilG0⟩ :=
    hmk _ hm G hvis hover hsign
  have hre : trefoilG0.toOrientedPDCode.ReidemeisterEquiv TauCeti.rightHandedTrefoilPDCode := by
    rw [← trefoilG0_relabel_eq]
    exact TauCeti.OrientedPDCode.reidemeisterEquiv_relabel _ _ _
  have hre_of_sigma : ∀ {a b : ℕ} {G₁ : BasedOrientedGaussCode a} {G₂ : BasedOrientedGaussCode b},
      (⟨a, G₁⟩ : Σ k, BasedOrientedGaussCode k) = ⟨b, G₂⟩ →
      G₁.toOrientedPDCode.ReidemeisterEquiv G₂.toOrientedPDCode := by
    rintro a b G₁ G₂ h
    cases h
    rfl
  exact (hre_of_sigma hG_eq).trans hre

private noncomputable def trefoilSimple : TauCeti.SimplePolygon ℝ V3 :=
  ⟨6, trefoilPolygon, trefoilPolygon_isSimple⟩

private noncomputable def trefoilKnot : PolygonalKnot ℝ V3 :=
  (polygonalKnotEquivSimplePolygon ℝ V3).symm trefoilSimple

private lemma gaussCode_reidemeisterEquiv_congr {p₁ p₂ : TauCeti.SimplePolygon ℝ V3}
    (hp : p₁ = p₂)
    (hπ₁ : p₁.toPolygon.IsRegularProjection ℝ (Polygon.projAlong ℝ 0 e₂))
    (hπ₂ : p₂.toPolygon.IsRegularProjection ℝ (Polygon.projAlong ℝ 0 e₂)) :
    (Polygon.gaussCode p₁.isSimple hπ₁ stdB3).toOrientedPDCode.ReidemeisterEquiv
      (Polygon.gaussCode p₂.isSimple hπ₂ stdB3).toOrientedPDCode := by
  subst hp
  rfl

/-- **Sharpness of `d ≠ 0` in Reidemeister's theorem**: there exists a polygonal knot in `ℝ³`
(the `6`-vertex stick right-handed trefoil) whose regular projection along the nonzero `z`-axis
gives an oriented PD-code not Reidemeister equivalent to the crossing-free PD-code obtained by
projecting along `0`. -/
theorem PolygonalLink.exists_not_reidemeisterEquiv_toOrientedPDCode_projAlong_zero :
    ∃ (K : PolygonalKnot ℝ (EuclideanSpace ℝ (Fin 3)))
      (d : EuclideanSpace ℝ (Fin 3))
      (hπ₁ : IsRegularProjectionLink K (Polygon.projAlong ℝ 0 d))
      (hπ₂ : IsRegularProjectionLink K (Polygon.projAlong ℝ 0 0))
      (b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
      d ≠ 0 ∧
      ¬ (K.toOrientedPDCode 0 d hπ₁ b).ReidemeisterEquiv (K.toOrientedPDCode 0 0 hπ₂ b) := by
  have hcomp0 : trefoilKnot.component 0 = trefoilSimple := by
    rw [trefoilKnot, polygonalKnotEquivSimplePolygon_symm_component]
  have hπ₁ : IsRegularProjectionLink trefoilKnot (Polygon.projAlong ℝ 0 e₂) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun x y z hx hy hz hxy hxz ↦ ?_⟩
    · rw [Subsingleton.elim i 0, hcomp0]
      exact trefoilPolygon_isRegularProjection
    · have hsupp : trefoilKnot.support = trefoilPolygon.boundary ℝ := by
        ext p
        rw [PolygonalLink.mem_support_iff]
        constructor
        · rintro ⟨i, hi⟩
          rw [Subsingleton.elim i 0, hcomp0] at hi
          exact hi
        · intro h
          refine ⟨0, ?_⟩
          rw [hcomp0]
          exact h
      rw [hsupp] at hx hy hz
      exact trefoilPolygon_isRegularProjection.eq_or_eq_or_eq_of_apply_eq hx hy hz hxy hxz
  have hπ₂ := trefoilKnot.isRegularProjectionLink_projAlong_zero 0
  refine ⟨trefoilKnot, e₂, hπ₁, hπ₂, stdB3, e₂_ne_zero, fun heq ↦ ?_⟩
  have h1 : (trefoilKnot.toOrientedPDCode 0 e₂ hπ₁ stdB3).ReidemeisterEquiv
      TauCeti.rightHandedTrefoilPDCode := by
    have hp := trefoilKnot.toOrientedPDCode_polygonalKnot_eq 0 e₂ hπ₁ stdB3
    have hre_of_sigma : ∀ {a b : ℕ} {D₁ : TauCeti.OrientedPDCode a}
        {E : TauCeti.OrientedPDCode b} {D₂ : TauCeti.OrientedPDCode 3},
        (⟨a, D₁⟩ : Σ k, TauCeti.OrientedPDCode k) = ⟨b, E⟩ →
        E.ReidemeisterEquiv D₂ → D₁.ReidemeisterEquiv D₂ := by
      rintro a b D₁ E D₂ h he
      cases h
      exact he
    exact hre_of_sigma hp
      ((gaussCode_reidemeisterEquiv_congr hcomp0 (hπ₁.component_regular 0)
        trefoilPolygon_isRegularProjection).trans
        trefoilGaussCode_reidemeisterEquiv_rightHanded)
  have h2 : (trefoilKnot.toOrientedPDCode 0 0 hπ₂ stdB3).ReidemeisterEquiv
      (TauCeti.OrientedPDCode.unknot true) := by
    have hunlink : TauCeti.OrientedPDCode.unlink (Multiset.replicate 1 true) =
        TauCeti.OrientedPDCode.unknot true :=
      TauCeti.OrientedPDCode.unlinkEquiv.symm.injective (by simp)
    rw [← hunlink]
    exact trefoilKnot.reidemeisterEquiv_unlink_of_doublePoints_eq_empty 0 0 hπ₂ stdB3
      (trefoilKnot.doublePoints_projAlong_zero 0)
  exact TauCeti.OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_unknot true
    (h1.symm.trans (heq.trans h2))

end SharpnessWitness

end KnotTheory
