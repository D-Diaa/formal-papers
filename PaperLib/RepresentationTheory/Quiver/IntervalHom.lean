/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Quiver.OrientedPath
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

import Mathlib.Data.Finset.Card

/-!
# Endpoint Rank Orders and Hom Spaces Between Type-A Interval Representations

Formalizes the left- and right-endpoint strict total orders (`leftEndpointLt`, `rightEndpointLt`)
and rank bijections (`leftRankEquiv`, `rightRankEquiv`) induced by an edge orientation
`dir : Fin N → Bool` on the path quiver `TauCeti.OrientedPathQuiver N dir`, together with the
explicit 1-dimensional / 0-dimensional characterization (`intervalFinDimHom_characterize`) of
morphism spaces between interval representations in `FinDimPathRep k dir`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `RepresentationTheory.leftEndpointLt`, `RepresentationTheory.rightEndpointLt`: orientation-induced
  strict total orders on interval endpoints in `Fin (N + 1)`.
* `RepresentationTheory.leftRankEquiv`, `RepresentationTheory.rightRankEquiv`: rank bijections
  sorting left and right interval endpoints.
* `RepresentationTheory.FinDimPathRep`, `RepresentationTheory.intervalFinDimObj`: abelian full
  subcategory of pointwise finite-dimensional representations and its interval objects $I_{[a, b]}$.
* `RepresentationTheory.ValidIntervalHom`, `RepresentationTheory.intervalStdHom`: combinatorial
  criterion and canonical basis homomorphism $I_{[a, b]} \to I_{[c, d]}$.

## Main results

* `RepresentationTheory.leftEndpointLt_trichotomy`,
  `RepresentationTheory.rightEndpointLt_trichotomy`,
  `RepresentationTheory.le_max_of_leftEndpointLe`,
  `RepresentationTheory.min_le_of_rightEndpointLe`: trichotomy and convexity bounds for endpoint
  orders.
* `RepresentationTheory.leftRankEquiv_lt_iff`, `RepresentationTheory.leftRankEquiv_le_iff`,
  `RepresentationTheory.rightRankEquiv_lt_iff`, `RepresentationTheory.rightRankEquiv_le_iff`:
  order-isomorphism characterizations of `leftRankEquiv` and `rightRankEquiv`.
* `RepresentationTheory.intervalObj_ext`, `RepresentationTheory.coord_intervalStdHom_generator`,
  `RepresentationTheory.intervalStdHom_ne_zero`,
  `RepresentationTheory.intervalFinDimHom_characterize`: proves $\mathrm{Hom}(I_{[a, b]},
  I_{[c, d]})$ is spanned by `intervalStdHom` when `ValidIntervalHom` holds and vanishes otherwise.

## References

* R. Schiffler, *Quiver Representations*, CMS Books in Mathematics, Springer, 2014,
  DOI `10.1007/978-3-319-09204-1`, ISBN `978-3-319-09203-4`.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1: Techniques of Representation Theory*, London Math. Soc. Student Texts 65,
  Cambridge Univ. Press, 2006, DOI `10.1017/cbo9780511614309`, ISBN `978-0-521-58423-4`.
* P. Gabriel, *Unzerlegbare Darstellungen I*, Manuscripta Math. 6 (1972), 71–103,
  DOI `10.1007/bf01298413`.

## Tags

quiver representation, type A, interval representation, endpoint order, homomorphism space
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace RepresentationTheory

/-! ### 1. Left and Right Endpoint Tournaments and Rank Bijections -/

section EndpointOrders

/-- Orientation-induced strict order on left interval endpoints in `Fin (N + 1)`:
for `x < y`, `x ≺_L y` when `dir (y - 1) = false` and `y ≺_L x` when `dir (y - 1) = true`. -/
@[expose] def leftEndpointLt {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) : Prop :=
  (∃ h : x.val < y.val, dir ⟨y.val - 1, by omega⟩ = false) ∨
    (∃ h : y.val < x.val, dir ⟨x.val - 1, by omega⟩ = true)

/-- Orientation-induced strict order on right interval endpoints in `Fin (N + 1)`:
for `x < y`, `x ≺_R y` when `dir x = false` and `y ≺_R x` when `dir x = true`. -/
@[expose] def rightEndpointLt {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) : Prop :=
  (∃ h : x.val < y.val, dir ⟨x.val, by omega⟩ = false) ∨
    (∃ h : y.val < x.val, dir ⟨y.val, by omega⟩ = true)

instance instDecidableRelLeftEndpointLt {N : ℕ} (dir : Fin N → Bool) :
    DecidableRel (leftEndpointLt dir) := fun x y ↦ by
  dsimp [leftEndpointLt]; infer_instance

instance instDecidableRelRightEndpointLt {N : ℕ} (dir : Fin N → Bool) :
    DecidableRel (rightEndpointLt dir) := fun x y ↦ by
  dsimp [rightEndpointLt]; infer_instance

private lemma leftEndpointLt_irrefl {N : ℕ} (dir : Fin N → Bool) (x : Fin (N + 1)) :
    ¬ leftEndpointLt dir x x := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

lemma leftEndpointLt_trichotomy {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) :
    x = y ∨ leftEndpointLt dir x y ∨ leftEndpointLt dir y x := by
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · right
    cases hd : dir ⟨y.val - 1, by omega⟩
    · exact Or.inl (Or.inl ⟨hlt, hd⟩)
    · exact Or.inr (Or.inr ⟨hlt, hd⟩)
  · exact Or.inl (Fin.ext heq)
  · right
    cases hd : dir ⟨x.val - 1, by omega⟩
    · exact Or.inr (Or.inl ⟨hgt, hd⟩)
    · exact Or.inl (Or.inr ⟨hgt, hd⟩)

private lemma leftEndpointLt_trans {N : ℕ} (dir : Fin N → Bool) {x y z : Fin (N + 1)}
    (hxy : leftEndpointLt dir x y) (hyz : leftEndpointLt dir y z) :
    leftEndpointLt dir x z := by
  rcases hxy with ⟨h1, d1⟩ | ⟨h1, d1⟩ <;> rcases hyz with ⟨h2, d2⟩ | ⟨h2, d2⟩
  · exact Or.inl ⟨by omega, d2⟩
  · exfalso; rw [d1] at d2; cases d2
  · rcases lt_trichotomy x.val z.val with hxz | hxz | hzx
    · exact Or.inl ⟨hxz, d2⟩
    · have hxz' : x = z := Fin.ext hxz; subst hxz'; rw [d1] at d2; cases d2
    · exact Or.inr ⟨hzx, d1⟩
  · exact Or.inr ⟨by omega, d1⟩

private lemma rightEndpointLt_irrefl {N : ℕ} (dir : Fin N → Bool) (x : Fin (N + 1)) :
    ¬ rightEndpointLt dir x x := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

lemma rightEndpointLt_trichotomy {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) :
    x = y ∨ rightEndpointLt dir x y ∨ rightEndpointLt dir y x := by
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · right
    cases hd : dir ⟨x.val, by omega⟩
    · exact Or.inl (Or.inl ⟨hlt, hd⟩)
    · exact Or.inr (Or.inr ⟨hlt, hd⟩)
  · exact Or.inl (Fin.ext heq)
  · right
    cases hd : dir ⟨y.val, by omega⟩
    · exact Or.inr (Or.inl ⟨hgt, hd⟩)
    · exact Or.inl (Or.inr ⟨hgt, hd⟩)

private lemma rightEndpointLt_trans {N : ℕ} (dir : Fin N → Bool) {x y z : Fin (N + 1)}
    (hxy : rightEndpointLt dir x y) (hyz : rightEndpointLt dir y z) :
    rightEndpointLt dir x z := by
  rcases hxy with ⟨h1, d1⟩ | ⟨h1, d1⟩ <;> rcases hyz with ⟨h2, d2⟩ | ⟨h2, d2⟩
  · exact Or.inl ⟨by omega, d1⟩
  · rcases lt_trichotomy x.val z.val with hxz | hxz | hzx
    · exact Or.inl ⟨hxz, d1⟩
    · have hxz' : x = z := Fin.ext hxz; subst hxz'; rw [d1] at d2; cases d2
    · exact Or.inr ⟨hzx, d2⟩
  · exfalso; rw [d1] at d2; cases d2
  · exact Or.inr ⟨by omega, d2⟩

/-- Convexity bound on left endpoints: `a ≼_L u ≼_L c` implies `u ≤ max a c`. -/
theorem le_max_of_leftEndpointLe {N : ℕ} (dir : Fin N → Bool) {a u c : Fin (N + 1)}
    (hau : a = u ∨ leftEndpointLt dir a u) (huc : u = c ∨ leftEndpointLt dir u c) :
    u.val ≤ max a.val c.val := by
  by_contra hgt
  have hau' : a.val < u.val := by omega
  have hcu' : c.val < u.val := by omega
  rcases hau with rfl | ⟨_, hd1⟩ | ⟨hbad, _⟩
  · omega
  · rcases huc with rfl | ⟨hbad, _⟩ | ⟨_, hd2⟩
    · omega
    · omega
    · rw [hd1] at hd2; cases hd2
  · omega

/-- Convexity bound on right endpoints: `b ≼_R v ≼_R d` implies `min b d ≤ v`. -/
theorem min_le_of_rightEndpointLe {N : ℕ} (dir : Fin N → Bool) {b v d : Fin (N + 1)}
    (hbv : b = v ∨ rightEndpointLt dir b v) (hvd : v = d ∨ rightEndpointLt dir v d) :
    min b.val d.val ≤ v.val := by
  by_contra hlt
  have hvb : v.val < b.val := by omega
  have hvd' : v.val < d.val := by omega
  rcases hbv with rfl | ⟨hbad, _⟩ | ⟨_, hd1⟩
  · omega
  · omega
  · rcases hvd with rfl | ⟨_, hd2⟩ | ⟨hbad, _⟩
    · omega
    · rw [hd1] at hd2; cases hd2
    · omega

private noncomputable def strictTotalRank {M : ℕ} (r : Fin M → Fin M → Prop) [DecidableRel r]
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (htri : ∀ x y, x = y ∨ r x y ∨ r y x) :
    { e : Fin M ≃ Fin M // ∀ x y, (e x < e y ↔ r x y) ∧ (e x ≤ e y ↔ x = y ∨ r x y) } := by
  let f : Fin M → Fin M := fun x ↦
    ⟨(Finset.univ.filter fun y : Fin M ↦ r y x).card, by
      have hsub : (Finset.univ.filter fun y : Fin M ↦ r y x) ⊆ Finset.univ.erase x := by
        intro y hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_erase.mpr ⟨fun h ↦ hirr x (h ▸ hy.2), Finset.mem_univ y⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle
      have hx := x.isLt
      omega⟩
  have hf_lt_of_r : ∀ {x y : Fin M}, r x y → f x < f y := fun {x y} hxy ↦ by
    change (Finset.univ.filter fun z ↦ r z x).card < (Finset.univ.filter fun z ↦ r z y).card
    refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, htrans hz.2 hxy⟩
    · have hxmem : x ∈ Finset.univ.filter fun z ↦ r z y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
      exact hirr x (Finset.mem_filter.mp (hsub hxmem)).2
  have hinj : Function.Injective f := fun x y hxy ↦ by
    rcases htri x y with h | h | h
    · exact h
    · exact absurd hxy (ne_of_lt (hf_lt_of_r h))
    · exact absurd hxy.symm (ne_of_lt (hf_lt_of_r h))
  let e : Fin M ≃ Fin M := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  refine ⟨e, fun x y ↦ ⟨⟨fun hlt ↦ ?_, fun hr ↦ hf_lt_of_r hr⟩, ⟨fun hle ↦ ?_, ?_⟩⟩⟩
  · rcases htri x y with rfl | hr | hr
    · exact absurd hlt (lt_irrefl _)
    · exact hr
    · exact absurd (hf_lt_of_r hr) (not_lt.mpr (le_of_lt hlt))
  · rcases lt_or_eq_of_le hle with hlt | heq
    · rcases htri x y with rfl | hr | hr
      · exact Or.inl rfl
      · exact Or.inr hr
      · exact absurd (hf_lt_of_r hr) (not_lt.mpr hle)
    · exact Or.inl (e.injective heq)
  · rintro (rfl | hr)
    · exact le_rfl
    · exact le_of_lt (hf_lt_of_r hr)

private noncomputable def leftEndpointRank {N : ℕ} (dir : Fin N → Bool) :
    { e : Fin (N + 1) ≃ Fin (N + 1) //
      ∀ x y, (e x < e y ↔ leftEndpointLt dir x y) ∧
        (e x ≤ e y ↔ x = y ∨ leftEndpointLt dir x y) } :=
  strictTotalRank (leftEndpointLt dir) (leftEndpointLt_irrefl dir)
    (fun h1 h2 ↦ leftEndpointLt_trans dir h1 h2) (leftEndpointLt_trichotomy dir)

private noncomputable def rightEndpointRank {N : ℕ} (dir : Fin N → Bool) :
    { e : Fin (N + 1) ≃ Fin (N + 1) //
      ∀ x y, (e x < e y ↔ rightEndpointLt dir x y) ∧
        (e x ≤ e y ↔ x = y ∨ rightEndpointLt dir x y) } :=
  strictTotalRank (rightEndpointLt dir) (rightEndpointLt_irrefl dir)
    (fun h1 h2 ↦ rightEndpointLt_trans dir h1 h2) (rightEndpointLt_trichotomy dir)

/-- Rank bijection `Fin (N + 1) ≃ Fin (N + 1)` sorting left endpoints by `leftEndpointLt dir`. -/
noncomputable def leftRankEquiv {N : ℕ} (dir : Fin N → Bool) : Fin (N + 1) ≃ Fin (N + 1) :=
  (leftEndpointRank dir).1

@[simp]
theorem leftRankEquiv_lt_iff {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) :
    leftRankEquiv dir x < leftRankEquiv dir y ↔ leftEndpointLt dir x y :=
  ((leftEndpointRank dir).2 x y).1

@[simp]
theorem leftRankEquiv_le_iff {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) :
    leftRankEquiv dir x ≤ leftRankEquiv dir y ↔ x = y ∨ leftEndpointLt dir x y :=
  ((leftEndpointRank dir).2 x y).2

/-- Rank bijection `Fin (N + 1) ≃ Fin (N + 1)` sorting right endpoints by `rightEndpointLt dir`. -/
noncomputable def rightRankEquiv {N : ℕ} (dir : Fin N → Bool) : Fin (N + 1) ≃ Fin (N + 1) :=
  (rightEndpointRank dir).1

@[simp]
theorem rightRankEquiv_lt_iff {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) :
    rightRankEquiv dir x < rightRankEquiv dir y ↔ rightEndpointLt dir x y :=
  ((rightEndpointRank dir).2 x y).1

@[simp]
theorem rightRankEquiv_le_iff {N : ℕ} (dir : Fin N → Bool) (x y : Fin (N + 1)) :
    rightRankEquiv dir x ≤ rightRankEquiv dir y ↔ x = y ∨ rightEndpointLt dir x y :=
  ((rightEndpointRank dir).2 x y).2

end EndpointOrders

/-! ### 2. Morphisms Between Interval Representations in `FinDimPathRep` -/

section IntervalHom

/-- Full subcategory of pointwise finite-dimensional `k`-representations of
`TauCeti.OrientedPathQuiver N dir`. -/
abbrev FinDimPathRep (k : Type u) [Field k] {N : ℕ} (dir : Fin N → Bool) :=
  ObjectProperty.FullSubcategory
    (TauCeti.IsFinDim.{u, 0, 0, u} k (TauCeti.OrientedPathQuiver N dir))

/-- Interval object `I_{[a, b]}` inside `FinDimPathRep k dir`. -/
noncomputable abbrev intervalFinDimObj (k : Type u) [Field k] {N : ℕ} (dir : Fin N → Bool)
    (a b : Fin (N + 1)) : FinDimPathRep k dir :=
  ⟨TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩,
    TauCeti.OrientedPathQuiver.isFinDim_intervalRep k dir ⟨a⟩ ⟨b⟩⟩

/-- Combinatorial criterion characterizing when `Hom(I_{[a, b]}, I_{[c, d]}) ≠ 0`:
`[a, b] ∩ [c, d] ≠ ∅` together with `a ≼_L c` and `b ≼_R d`. -/
@[expose] def ValidIntervalHom {N : ℕ} (dir : Fin N → Bool) (a b c d : Fin (N + 1)) : Prop :=
  a ≤ d ∧ c ≤ b ∧ (a = c ∨ leftEndpointLt dir a c) ∧ (b = d ∨ rightEndpointLt dir b d)

/-- Extensionality of elements in `(intervalRep k dir ⟨a⟩ ⟨b⟩).obj ((Paths.of _).obj v)` via
`intervalRepCoord`. -/
theorem intervalObj_ext {k : Type u} [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b : Fin (N + 1)} {v : TauCeti.OrientedPathQuiver N dir}
    {x y : (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩).obj ((Paths.of _).obj v)}
    (h : TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v x =
      TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v y) :
    x = y := by
  rw [← TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v x,
    ← TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v y, h]

private lemma validIntervalHom_arrow_compat {N : ℕ} {dir : Fin N → Bool} {a b c d : Fin (N + 1)}
    (hv : ValidIntervalHom dir a b c d) {u w : TauCeti.OrientedPathQuiver N dir}
    (e : u ⟶ w) (hu : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ u ∧ u ≤ ⟨b⟩)
    (hw : (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨d⟩) :
    ((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨b⟩) ↔
      ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ u ∧ u ≤ ⟨d⟩) := by
  obtain ⟨_, _, hL, hR⟩ := hv
  cases e with
  | forward i hdir =>
    have hu1 : a.val ≤ i.val ∧ i.val ≤ b.val := hu
    have hw1 : c.val ≤ i.val + 1 ∧ i.val + 1 ≤ d.val := hw
    change (a.val ≤ i.val + 1 ∧ i.val + 1 ≤ b.val) ↔ (c.val ≤ i.val ∧ i.val ≤ d.val)
    refine ⟨fun _ ↦ ⟨?_, by omega⟩, fun _ ↦ ⟨by omega, ?_⟩⟩
    · by_contra hci
      have hac : a.val < c.val := by omega
      have hci_eq : c.val - 1 = i.val := by omega
      rcases hL with rfl | ⟨_, hdf⟩ | ⟨hbad, _⟩
      · omega
      · have hidx : (⟨c.val - 1, by omega⟩ : Fin N) = i := Fin.ext hci_eq
        rw [hidx, hdir] at hdf; cases hdf
      · omega
    · by_contra hib
      have hbd : b.val < d.val := by omega
      have hbi_eq : b.val = i.val := by omega
      rcases hR with rfl | ⟨_, hdf⟩ | ⟨hbad, _⟩
      · omega
      · have hidx : (⟨b.val, by omega⟩ : Fin N) = i := Fin.ext hbi_eq
        rw [hidx, hdir] at hdf; cases hdf
      · omega
  | backward i hdir =>
    have hu1 : a.val ≤ i.val + 1 ∧ i.val + 1 ≤ b.val := hu
    have hw1 : c.val ≤ i.val ∧ i.val ≤ d.val := hw
    change (a.val ≤ i.val ∧ i.val ≤ b.val) ↔ (c.val ≤ i.val + 1 ∧ i.val + 1 ≤ d.val)
    refine ⟨fun _ ↦ ⟨by omega, ?_⟩, fun _ ↦ ⟨?_, by omega⟩⟩
    · by_contra hid
      have hdb : d.val < b.val := by omega
      have hdi_eq : d.val = i.val := by omega
      rcases hR with rfl | ⟨hbad, _⟩ | ⟨_, hdt⟩
      · omega
      · omega
      · have hidx : (⟨d.val, by omega⟩ : Fin N) = i := Fin.ext hdi_eq
        rw [hidx, hdir] at hdt; cases hdt
    · by_contra hai
      have hca : c.val < a.val := by omega
      have hai_eq : a.val - 1 = i.val := by omega
      rcases hL with rfl | ⟨hbad, _⟩ | ⟨_, hat⟩
      · omega
      · omega
      · have hidx : (⟨a.val - 1, by omega⟩ : Fin N) = i := Fin.ext hai_eq
        rw [hidx, hdir] at hat; cases hat

private noncomputable def intervalPointwiseHom (k : Type u) [Field k] {N : ℕ} {dir : Fin N → Bool}
    (a b c d : Fin (N + 1)) (X : Paths (TauCeti.OrientedPathQuiver N dir)) :
    (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩).obj X ⟶
      (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).obj X :=
  let v : TauCeti.OrientedPathQuiver N dir := X
  ModuleCat.ofHom
    ((TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v).smulRight
      (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v))

private lemma intervalPointwiseHom_of_obj (k : Type u) [Field k] {N : ℕ} {dir : Fin N → Bool}
    (a b c d : Fin (N + 1)) (v : TauCeti.OrientedPathQuiver N dir) :
    intervalPointwiseHom k a b c d ((Paths.of _).obj v) =
      ModuleCat.ofHom
        ((TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v).smulRight
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v)) := rfl

private lemma intervalStep_comm (k : Type u) [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)} (hv : ValidIntervalHom dir a b c d)
    {v w : TauCeti.OrientedPathQuiver N dir} (e : v ⟶ w) :
    (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩).map ((Paths.of _).map e) ≫
        intervalPointwiseHom k a b c d ((Paths.of _).obj w) =
      intervalPointwiseHom k a b c d ((Paths.of _).obj v) ≫
        (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).map ((Paths.of _).map e) := by
  rw [intervalPointwiseHom_of_obj, intervalPointwiseHom_of_obj]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply intervalObj_ext
  let cV : k := TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v x
  let cL : k := TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ w
    (((TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩).map e.toPath).hom x)
  have hcL : cL = if (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨b⟩ then cV else 0 :=
    TauCeti.OrientedPathQuiver.intervalRepCoord_map_toPath k dir ⟨a⟩ ⟨b⟩ e x
  have hLHS : TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w
      ((((TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩).map ((Paths.of _).map e) ≫
        ModuleCat.ofHom ((TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ w).smulRight
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ w))).hom) x) =
      cL * (if (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨d⟩ then 1 else 0) := by
    change TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w
      (cL • TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ w) = _
    rw [map_smul, smul_eq_mul, TauCeti.OrientedPathQuiver.intervalRepCoord_generator]
  have hRHS : TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w
      (((ModuleCat.ofHom ((TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v).smulRight
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v)) ≫
        (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).map ((Paths.of _).map e)).hom) x) =
      cV * (if (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨d⟩ then
        (if (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩ then 1 else 0) else 0) := by
    let yR : (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).obj ((Paths.of _).obj w) :=
      (((TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).map ((Paths.of _).map e)).hom)
        (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v)
    have hm1 : TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w
        ((((TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).map ((Paths.of _).map e)).hom)
          (cV • TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v)) =
        TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w (cV • yR) :=
      congrArg (TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w)
        (((TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).map
          ((Paths.of _).map e)).hom.map_smul
          cV (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v))
    have hm2 : TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w yR =
        if (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨d⟩ then
          TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
            (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v) else 0 :=
      TauCeti.OrientedPathQuiver.intervalRepCoord_map_toPath k dir ⟨c⟩ ⟨d⟩ e
        (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v)
    refine hm1.trans ?_
    rw [map_smul, smul_eq_mul, hm2, TauCeti.OrientedPathQuiver.intervalRepCoord_generator]
  rw [hLHS, hRHS, hcL]
  by_cases hv_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩
  · by_cases hw_cd : (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨d⟩
    · rw [ite_eq_left hw_cd, ite_eq_left hw_cd, mul_one]
      by_cases hw_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨b⟩
      · have hv_cd := (validIntervalHom_arrow_compat hv e hv_ab hw_cd).mp hw_ab
        rw [ite_eq_left hw_ab, ite_eq_left hv_cd, mul_one]
      · have hv_cd : ¬ ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩) :=
          fun h ↦ hw_ab ((validIntervalHom_arrow_compat hv e hv_ab hw_cd).mpr h)
        rw [ite_eq_right hw_ab, ite_eq_right hv_cd, mul_zero]
    · rw [ite_eq_right hw_cd, ite_eq_right hw_cd, mul_zero, mul_zero]
  · have hx0 : x = 0 := by
      have h := TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator
        k dir ⟨a⟩ ⟨b⟩ v x
      rw [TauCeti.OrientedPathQuiver.intervalRepGenerator_eq_zero k dir ⟨a⟩ ⟨b⟩ hv_ab,
        smul_zero] at h
      exact h.symm
    have hcV0 : cV = 0 := by dsimp [cV]; rw [hx0, map_zero]
    rw [hcV0, zero_mul, ite_self, zero_mul]

/-- Canonical basis morphism `I_{[a, b]} ⟶ I_{[c, d]}` when `ValidIntervalHom dir a b c d` holds,
acting as the identity on `[a, b] ∩ [c, d]` and `0` elsewhere. -/
noncomputable def intervalStdHom (k : Type u) [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)} (hv : ValidIntervalHom dir a b c d) :
    intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d :=
  ObjectProperty.homMk
    { app X := intervalPointwiseHom k a b c d X
      naturality {X Y} p := by
        refine Paths.induction
          (P := fun {X Y} (p : X ⟶ Y) ↦
            (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩).map p ≫
              intervalPointwiseHom k a b c d Y =
            intervalPointwiseHom k a b c d X ≫
              (TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).map p)
          (fun {v} ↦ by simp)
          (fun {u v w} q e ih ↦ by
            rw [Functor.map_comp, Functor.map_comp, Category.assoc,
              intervalStep_comm k hv e, ← Category.assoc, ih, Category.assoc]) p }

/-- Evaluation of `intervalStdHom` on `intervalRepGenerator` at vertex `v`. -/
theorem coord_intervalStdHom_generator (k : Type u) [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)} (hv : ValidIntervalHom dir a b c d)
    (v : TauCeti.OrientedPathQuiver N dir) :
    TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
      (((intervalStdHom k hv).hom.app ((Paths.of _).obj v)).hom
        (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) =
      if ((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩) ∧
          ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩) then 1 else 0 := by
  change TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
    ((intervalPointwiseHom k a b c d ((Paths.of _).obj v)).hom
      (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) = _
  rw [intervalPointwiseHom_of_obj]
  change TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
    ((TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v
        (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) •
      TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨c⟩ ⟨d⟩ v) = _
  rw [map_smul, smul_eq_mul,
    TauCeti.OrientedPathQuiver.intervalRepCoord_generator,
    TauCeti.OrientedPathQuiver.intervalRepCoord_generator]
  by_cases h1 : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩ <;>
    by_cases h2 : (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, mul_one]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), mul_zero]
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h ↦ h1 h.1), zero_mul]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h ↦ h1 h.1), zero_mul]

/-- `intervalStdHom` is nonzero whenever `a ≤ b`, `c ≤ d`, and `ValidIntervalHom dir a b c d`. -/
theorem intervalStdHom_ne_zero (k : Type u) [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)} (hab : a ≤ b) (hcd : c ≤ d) (hv : ValidIntervalHom dir a b c d) :
    intervalStdHom k hv ≠ 0 := by
  intro h0
  let v : TauCeti.OrientedPathQuiver N dir := ⟨max a c⟩
  have hv_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩ := by
    have : a.val ≤ b.val := hab
    have : c.val ≤ b.val := hv.2.1
    change a.val ≤ (max a c).val ∧ (max a c).val ≤ b.val
    rw [Fin.val_max]; omega
  have hv_cd : (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩ := by
    have : a.val ≤ d.val := hv.1
    have : c.val ≤ d.val := hcd
    change c.val ≤ (max a c).val ∧ (max a c).val ≤ d.val
    rw [Fin.val_max]; omega
  have hc := coord_intervalStdHom_generator k hv v
  rw [h0, ite_eq_left ⟨hv_ab, hv_cd⟩] at hc
  have hz : (((0 : intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d).hom.app
      ((Paths.of _).obj v)).hom
      (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) = 0 := rfl
  rw [hz, map_zero] at hc
  exact zero_ne_one hc

private lemma coord_app_eq_of_edge {k : Type u} [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)}
    (f : intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d)
    {u w : TauCeti.OrientedPathQuiver N dir} (e : u ⟶ w)
    (hu_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ u ∧ u ≤ ⟨b⟩)
    (hw_cd : (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨d⟩) :
    (if (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨b⟩ then
        TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w
          ((f.hom.app ((Paths.of _).obj w)).hom
            (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ w))
      else 0) =
      TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ u
        ((f.hom.app ((Paths.of _).obj u)).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ u)) := by
  have hnat := congrArg (TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w)
    (ConcreteCategory.congr_hom (f.hom.naturality ((Paths.of _).map e))
      (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ u))
  change TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w
      ((f.hom.app ((Paths.of _).obj w)).hom
        (((TauCeti.OrientedPathQuiver.intervalRep k dir ⟨a⟩ ⟨b⟩).map e.toPath).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ u))) =
    TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ w
      (((TauCeti.OrientedPathQuiver.intervalRep k dir ⟨c⟩ ⟨d⟩).map e.toPath).hom
        ((f.hom.app ((Paths.of _).obj u)).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ u))) at hnat
  rw [TauCeti.OrientedPathQuiver.intervalRep_map_toPath_generator,
    TauCeti.OrientedPathQuiver.intervalRepCoord_map_toPath, ite_eq_left hw_cd] at hnat
  by_cases hw_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ w ∧ w ≤ ⟨b⟩
  · rw [ite_eq_left ⟨hu_ab, hw_ab⟩] at hnat
    rw [ite_eq_left hw_ab]
    exact hnat
  · rw [ite_eq_right (fun h ↦ hw_ab h.2), map_zero, map_zero] at hnat
    rw [ite_eq_right hw_ab]
    exact hnat

private lemma coord_app_const_on_overlap {k : Type u} [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)}
    (f : intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d) :
    ∀ (m : ℕ) (v : TauCeti.OrientedPathQuiver N dir),
      (⟨max a c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v →
      v ≤ ⟨min b d⟩ → v.val.val = (max a c).val + m →
      TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
          ((f.hom.app ((Paths.of _).obj v)).hom
            (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) =
        TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ ⟨max a c⟩
          ((f.hom.app ((Paths.of _).obj ⟨max a c⟩)).hom
            (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ ⟨max a c⟩)) := by
  let α : Fin (N + 1) := max a c
  let β : Fin (N + 1) := min b d
  have hα_val : α.val = max a.val c.val := Fin.val_max a c
  have hβ_val : β.val = min b.val d.val := Fin.val_min b d
  intro m
  induction m with
  | zero =>
    intro v _ _ hm
    have hvα : v = ⟨α⟩ := TauCeti.OrientedPathQuiver.ext (Fin.ext (by omega))
    subst hvα; rfl
  | succ m ih =>
    intro v _ hvβ hm
    have := v.val.isLt
    have hvβ' : v.val.val ≤ β.val := hvβ
    let i : Fin N := ⟨α.val + m, by omega⟩
    let u : TauCeti.OrientedPathQuiver N dir := ⟨i.castSucc⟩
    have hw_eq : v = ⟨i.succ⟩ :=
      TauCeti.OrientedPathQuiver.ext (Fin.ext (by change v.val.val = α.val + m + 1; omega))
    have hu_αβ : (⟨α⟩ : TauCeti.OrientedPathQuiver N dir) ≤ u ∧ u ≤ ⟨β⟩ := by
      change α.val ≤ α.val + m ∧ α.val + m ≤ β.val; omega
    have hu_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ u ∧ u ≤ ⟨b⟩ := by
      change a.val ≤ α.val + m ∧ α.val + m ≤ b.val; omega
    have hu_cd : (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ u ∧ u ≤ ⟨d⟩ := by
      change c.val ≤ α.val + m ∧ α.val + m ≤ d.val; omega
    have hv_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
        (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨b⟩ := by
      change a.val ≤ α.val + m + 1 ∧ α.val + m + 1 ≤ b.val; omega
    have hv_cd : (⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
        (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨d⟩ := by
      change c.val ≤ α.val + m + 1 ∧ α.val + m + 1 ≤ d.val; omega
    have ihu := ih u hu_αβ.1 hu_αβ.2 rfl
    rw [hw_eq]
    cases hdir : dir i
    · have he := coord_app_eq_of_edge f (TauCeti.OrientedPathQuiver.backwardArrow i hdir)
        hv_ab hu_cd
      rw [ite_eq_left hu_ab] at he
      exact he.symm.trans ihu
    · have he := coord_app_eq_of_edge f (TauCeti.OrientedPathQuiver.forwardArrow i hdir)
        hu_ab hv_cd
      rw [ite_eq_left hv_ab] at he
      exact he.trans ihu

private lemma coord_app_eq_ite_overlap {k : Type u} [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)}
    (f : intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d)
    (v : TauCeti.OrientedPathQuiver N dir) :
    TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
        ((f.hom.app ((Paths.of _).obj v)).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) =
      if ((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩) ∧
          ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩) then
        TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ ⟨max a c⟩
          ((f.hom.app ((Paths.of _).obj ⟨max a c⟩)).hom
            (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ ⟨max a c⟩))
      else 0 := by
  let α : Fin (N + 1) := max a c
  let β : Fin (N + 1) := min b d
  have hα_val : α.val = max a.val c.val := Fin.val_max a c
  have hβ_val : β.val = min b.val d.val := Fin.val_min b d
  by_cases hv : ((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩) ∧
      ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩)
  · rw [ite_eq_left hv]
    have hαv : (⟨α⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v := by
      have h1 : a.val ≤ v.val.val := hv.1.1
      have h2 : c.val ≤ v.val.val := hv.2.1
      change α.val ≤ v.val.val; omega
    have hvβ : v ≤ ⟨β⟩ := by
      have h1 : v.val.val ≤ b.val := hv.1.2
      have h2 : v.val.val ≤ d.val := hv.2.2
      change v.val.val ≤ β.val; omega
    exact coord_app_const_on_overlap f (v.val.val - α.val) v hαv hvβ
      (by have : α.val ≤ v.val.val := hαv; omega)
  · rw [ite_eq_right hv]
    by_cases hab_v : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩
    · have hcd_v : ¬ ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩) :=
        fun h ↦ hv ⟨hab_v, h⟩
      have hz := (TauCeti.OrientedPathQuiver.isZero_intervalRep_obj k dir ⟨c⟩ ⟨d⟩
        hcd_v).eq_of_tgt (f.hom.app ((Paths.of _).obj v)) 0
      rw [hz]; simp
    · rw [TauCeti.OrientedPathQuiver.intervalRepGenerator_eq_zero k dir ⟨a⟩ ⟨b⟩ hab_v]
      simp

private lemma coord_overlap_eq_zero_of_not_valid {k : Type u} [Field k] {N : ℕ}
    {dir : Fin N → Bool} {a b c d : Fin (N + 1)} (hab : a ≤ b) (hcd : c ≤ d)
    (had : a ≤ d) (hcb : c ≤ b) (hnot : ¬ ValidIntervalHom dir a b c d)
    (f : intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d) :
    TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ ⟨max a c⟩
        ((f.hom.app ((Paths.of _).obj ⟨max a c⟩)).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ ⟨max a c⟩)) = 0 := by
  let α : Fin (N + 1) := max a c
  let β : Fin (N + 1) := min b d
  have hα_val : α.val = max a.val c.val := Fin.val_max a c
  have hβ_val : β.val = min b.val d.val := Fin.val_min b d
  by_cases hL : a = c ∨ leftEndpointLt dir a c
  · have hR : ¬ (b = d ∨ rightEndpointLt dir b d) := fun hr ↦ hnot ⟨had, hcb, hL, hr⟩
    have hr_opp : rightEndpointLt dir d b := by
      rcases rightEndpointLt_trichotomy dir b d with rfl | h1 | h2
      · exact absurd (Or.inl rfl) hR
      · exact absurd (Or.inr h1) hR
      · exact h2
    have hβ_ab : (⟨α⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨β⟩ := by
      have : a.val ≤ b.val := hab; have : a.val ≤ d.val := had
      have : c.val ≤ b.val := hcb; have : c.val ≤ d.val := hcd
      change α.val ≤ β.val; omega
    have hs_β := coord_app_const_on_overlap f (β.val - α.val) ⟨β⟩ hβ_ab le_rfl
      (by have : α.val ≤ β.val := hβ_ab; change β.val = α.val + (β.val - α.val); omega)
    rcases hr_opp with ⟨hdb, hd_false⟩ | ⟨hbd, hb_true⟩
    · have hβd : β = d := min_eq_right (le_of_lt hdb)
      let i : Fin N := ⟨d.val, by have := b.isLt; omega⟩
      have he := coord_app_eq_of_edge f (TauCeti.OrientedPathQuiver.backwardArrow i hd_false)
        ⟨by change a.val ≤ d.val + 1; have : a.val ≤ d.val := had; omega,
          by change d.val + 1 ≤ b.val; omega⟩
        ⟨hcd, le_rfl⟩
      have hnot_u : ¬ (((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
          (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨b⟩) ∧
          ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
            (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨d⟩)) := by
        rintro ⟨_, _, hle⟩; change d.val + 1 ≤ d.val at hle; omega
      have hzero_u := coord_app_eq_ite_overlap f ⟨i.succ⟩
      rw [ite_eq_right hnot_u] at hzero_u
      have hw_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.castSucc⟩ ∧
          (⟨i.castSucc⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨b⟩ := ⟨had, le_of_lt hdb⟩
      rw [hzero_u, ite_eq_left hw_ab] at he
      have hd_eq : (⟨i.castSucc⟩ : TauCeti.OrientedPathQuiver N dir) = ⟨β⟩ :=
        TauCeti.OrientedPathQuiver.ext (Fin.ext (congrArg Fin.val hβd.symm))
      rw [hd_eq, hs_β] at he
      exact he
    · have hβb : β = b := min_eq_left (le_of_lt hbd)
      let i : Fin N := ⟨b.val, by have := d.isLt; omega⟩
      have he := coord_app_eq_of_edge f (TauCeti.OrientedPathQuiver.forwardArrow i hb_true)
        ⟨hab, le_rfl⟩
        ⟨by change c.val ≤ b.val + 1; have : c.val ≤ b.val := hcb; omega,
          by change b.val + 1 ≤ d.val; omega⟩
      have hnot_w : ¬ ((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
          (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨b⟩) := by
        rintro ⟨_, hle⟩; change b.val + 1 ≤ b.val at hle; omega
      rw [ite_eq_right hnot_w] at he
      have hb_eq : (⟨i.castSucc⟩ : TauCeti.OrientedPathQuiver N dir) = ⟨β⟩ :=
        TauCeti.OrientedPathQuiver.ext (Fin.ext (congrArg Fin.val hβb.symm))
      rw [hb_eq, hs_β] at he
      exact he.symm
  · have hl_opp : leftEndpointLt dir c a := by
      rcases leftEndpointLt_trichotomy dir a c with rfl | h1 | h2
      · exact absurd (Or.inl rfl) hL
      · exact absurd (Or.inr h1) hL
      · exact h2
    rcases hl_opp with ⟨hca, ha_false⟩ | ⟨hac, hc_true⟩
    · have hαa : α = a := max_eq_left (le_of_lt hca)
      let i : Fin N := ⟨a.val - 1, by omega⟩
      have hi_succ : (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) = ⟨α⟩ :=
        TauCeti.OrientedPathQuiver.ext (Fin.ext (by
          change a.val - 1 + 1 = α.val; rw [hαa]; omega))
      have he := coord_app_eq_of_edge f (TauCeti.OrientedPathQuiver.backwardArrow i ha_false)
        ⟨by change a.val ≤ a.val - 1 + 1; omega,
          by change a.val - 1 + 1 ≤ b.val; have : a.val ≤ b.val := hab; omega⟩
        ⟨by change c.val ≤ a.val - 1; omega,
          by change a.val - 1 ≤ d.val; have : a.val ≤ d.val := had; omega⟩
      have hnot_w : ¬ ((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.castSucc⟩ ∧
          (⟨i.castSucc⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨b⟩) := by
        rintro ⟨hle, _⟩; change a.val ≤ a.val - 1 at hle; omega
      rw [ite_eq_right hnot_w, hi_succ] at he
      exact he.symm
    · have hαc : α = c := max_eq_right (le_of_lt hac)
      let i : Fin N := ⟨c.val - 1, by omega⟩
      have hi_succ : (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) = ⟨α⟩ :=
        TauCeti.OrientedPathQuiver.ext (Fin.ext (by
          change c.val - 1 + 1 = α.val; rw [hαc]; omega))
      have he := coord_app_eq_of_edge f (TauCeti.OrientedPathQuiver.forwardArrow i hc_true)
        ⟨by change a.val ≤ c.val - 1; omega,
          by change c.val - 1 ≤ b.val; have : c.val ≤ b.val := hcb; omega⟩
        ⟨by change c.val ≤ c.val - 1 + 1; omega,
          by change c.val - 1 + 1 ≤ d.val; have : c.val ≤ d.val := hcd; omega⟩
      have hnot_u : ¬ (((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.castSucc⟩ ∧
          (⟨i.castSucc⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨b⟩) ∧
          ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.castSucc⟩ ∧
            (⟨i.castSucc⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨d⟩)) := by
        rintro ⟨_, hle, _⟩; change c.val ≤ c.val - 1 at hle; omega
      have hzero_u := coord_app_eq_ite_overlap f ⟨i.castSucc⟩
      rw [ite_eq_right hnot_u] at hzero_u
      have hw_ab : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨i.succ⟩ ∧
          (⟨i.succ⟩ : TauCeti.OrientedPathQuiver N dir) ≤ ⟨b⟩ := by
        rw [hi_succ, hαc]; exact ⟨le_of_lt hac, hcb⟩
      rw [ite_eq_left hw_ab, hi_succ, hzero_u] at he
      exact he

/-- Complete characterization of `Hom(I_{[a, b]}, I_{[c, d]})` in `FinDimPathRep k dir`:
1-dimensional spanned by `intervalStdHom` when `ValidIntervalHom dir a b c d` holds, and `0`
otherwise. -/
theorem intervalFinDimHom_characterize (k : Type u) [Field k] {N : ℕ} {dir : Fin N → Bool}
    {a b c d : Fin (N + 1)} (hab : a ≤ b) (hcd : c ≤ d)
    (f : intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d) :
    (ValidIntervalHom dir a b c d → ∃ s : k,
      ∀ h : ValidIntervalHom dir a b c d, f = s • intervalStdHom k h) ∧
      (¬ ValidIntervalHom dir a b c d → f = 0) := by
  by_cases hov : a ≤ d ∧ c ≤ b
  · -- Step 1: When `[a, b]` and `[c, d]` overlap, extract the constant coordinate `s` at `max a c`.
    obtain ⟨had, hcb⟩ := hov
    set s : k := TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ ⟨max a c⟩
      ((f.hom.app ((Paths.of _).obj ⟨max a c⟩)).hom
        (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ ⟨max a c⟩))
    have hf_val : ∀ v : TauCeti.OrientedPathQuiver N dir,
        TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
            ((f.hom.app ((Paths.of _).obj v)).hom
              (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) =
          if ((⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩) ∧
              ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩) then s else 0 :=
      coord_app_eq_ite_overlap f
    refine ⟨fun _ ↦ ⟨s, fun h ↦ ?_⟩, fun hnot ↦ ?_⟩
    · -- Step 2: Under `ValidIntervalHom`, `f` matches `s • intervalStdHom k h` at every vertex.
      apply ObjectProperty.hom_ext; apply NatTrans.ext
      funext (v : TauCeti.OrientedPathQuiver N dir)
      change f.hom.app ((Paths.of _).obj v) =
        s • (intervalStdHom k h).hom.app ((Paths.of _).obj v)
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      rw [← TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator
        k dir ⟨a⟩ ⟨b⟩ v x]
      simp only [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
      congr 1
      apply intervalObj_ext
      rw [map_smul, hf_val v, coord_intervalStdHom_generator k h v, smul_eq_mul]
      split_ifs <;> simp
    · -- Step 3: When an endpoint order fails, naturality across the boundary arrow forces `s = 0`.
      have hs0 : s = 0 := coord_overlap_eq_zero_of_not_valid hab hcd had hcb hnot f
      apply ObjectProperty.hom_ext; apply NatTrans.ext
      funext (v : TauCeti.OrientedPathQuiver N dir)
      change f.hom.app ((Paths.of _).obj v) = 0
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      rw [← TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator
        k dir ⟨a⟩ ⟨b⟩ v x, map_smul]
      apply intervalObj_ext
      rw [map_smul, hf_val v, hs0, ite_self, smul_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
        map_zero]
  · -- Disjoint supports: at every vertex either the source or target module is zero.
    refine ⟨fun hv ↦ absurd ⟨hv.1, hv.2.1⟩ hov, fun _ ↦ ?_⟩
    apply ObjectProperty.hom_ext; apply NatTrans.ext; funext (v : TauCeti.OrientedPathQuiver N dir)
    change f.hom.app ((Paths.of _).obj v) = 0
    by_cases hab_v : (⟨a⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨b⟩
    · have hcd_v : ¬ ((⟨c⟩ : TauCeti.OrientedPathQuiver N dir) ≤ v ∧ v ≤ ⟨d⟩) := by
        rintro ⟨hcv, hvd⟩
        exact hov ⟨hab_v.1.trans hvd, hcv.trans hab_v.2⟩
      exact (TauCeti.OrientedPathQuiver.isZero_intervalRep_obj k dir ⟨c⟩ ⟨d⟩
        hcd_v).eq_of_tgt _ 0
    · exact (TauCeti.OrientedPathQuiver.isZero_intervalRep_obj k dir ⟨a⟩ ⟨b⟩
        hab_v).eq_of_src _ 0

end IntervalHom

end RepresentationTheory
