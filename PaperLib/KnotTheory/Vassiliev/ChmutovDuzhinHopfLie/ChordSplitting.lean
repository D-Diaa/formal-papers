/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.FourTermBasics

/-!
# Chord-Subset Splitting and Coproduct Laws

This module develops restriction of perfect matchings to chord-closed endpoint subsets
(`PaperLib.KnotTheory.Vassiliev.SplitSet`) and defines the generic chord-subset splitting
functional `PaperLib.KnotTheory.Vassiliev.splitEval` for bilinear pairings on unoriented chord
diagrams, proving cyclic shift and cyclic equivalence invariance, cocommutativity, low-degree
evaluations at degrees `0`, `1`, and `2`, and multiplicativity under connected sum using standard
Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Vassiliev.SplitSet`: chord-closed endpoint subsets of a perfect matching
  on `Fin (2 * k)`.
* `PaperLib.KnotTheory.Vassiliev.restrictEquiv`,
  `PaperLib.KnotTheory.Vassiliev.restrictMatching`: canonical order-preserving bijection onto a
  chord-closed subset `S` and the induced perfect matching on `Fin (2 * (S.card / 2))`.
* `PaperLib.KnotTheory.Vassiliev.splitEval`: generic splitting sum over all chord-closed endpoint
  subsets `(S, Sᶜ)` of a perfect matching.

## Main results

* `PaperLib.KnotTheory.Vassiliev.two_mul_half_card`,
  `PaperLib.KnotTheory.Vassiliev.splitCompl_inv`,
  `PaperLib.KnotTheory.Vassiliev.splitCompl_half_card_add`: even cardinality and complement
  partition laws for chord-closed subsets.
* `PaperLib.KnotTheory.Vassiliev.restrictEquiv_strictMono`,
  `PaperLib.KnotTheory.Vassiliev.restrictMatching_val_eq_iff`,
  `PaperLib.KnotTheory.Vassiliev.restrictMatching_eq_of_strictMono`,
  `PaperLib.KnotTheory.Vassiliev.restrictMatching_univ`: monotonicity, partner characterization,
  order-preserving identification, and full-set recovery for restricted matchings.
* `PaperLib.KnotTheory.Vassiliev.splitEval_cyclicShift`,
  `PaperLib.KnotTheory.Vassiliev.splitEval_cyclicEquiv`,
  `PaperLib.KnotTheory.Vassiliev.splitEval_cocomm`: cyclic invariance and cocommutativity of
  `splitEval`.
* `PaperLib.KnotTheory.Vassiliev.splitEval_empty`,
  `PaperLib.KnotTheory.Vassiliev.splitEval_singleChord`,
  `PaperLib.KnotTheory.Vassiliev.splitEval_nonIntersectingTwo`,
  `PaperLib.KnotTheory.Vassiliev.splitEval_intersectingTwo`: closed-form evaluations at degrees
  `0`, `1`, and `2`.
* `PaperLib.KnotTheory.Vassiliev.splitEval_connectedSum`: multiplicativity of `splitEval` under
  linear connected sum `PerfectMatching.connectedSum`.

## References

* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), no. 2, 423–472,
  Section 3.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*, Cambridge
  University Press, 2012, Chapter 4.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics, vol. 155, Springer-Verlag, New York,
  1995, Ch. XX, ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2, MR1321145.

## Tags

Vassiliev invariant, chord diagram, coproduct, perfect matching, connected sum
-/

public section

open scoped BigOperators
open Combinatorics KnotTheory.Vassiliev TauCeti

namespace PaperLib.KnotTheory.Vassiliev

/-! ### 1. Chord-Subset Restriction and `splitEval` -/

private theorem orderIsoOfFin_coe_eq {N m : ℕ} (S : Finset (Fin N)) (hm : S.card = m)
    (e : Fin m ≃ S) (he : StrictMono (fun i ↦ (e i : Fin N))) (i : Fin m) :
    (S.orderIsoOfFin hm i : Fin N) = (e i : Fin N) := by
  have h := congrFun (Finset.orderEmbOfFin_unique hm (fun j ↦ (e j).2) he) i
  rw [Finset.coe_orderIsoOfFin_apply]
  exact h.symm

/-- A chord-closed subset of endpoints of a perfect matching `p` on `Fin (2 * k)`. -/
abbrev SplitSet {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :=
  { S : Finset (Fin (2 * k)) // ∀ x, p.val x ∈ S ↔ x ∈ S }

/-- A chord-closed subset of `Fin (2 * k)` has even cardinality. -/
theorem two_mul_half_card {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    {S : Finset (Fin (2 * k))} (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    2 * (S.card / 2) = S.card := by
  have hev := p.2.even_card_of_mapsTo fun x hx ↦ (hS x).mpr hx
  rcases hev with ⟨r, hr⟩
  omega

/-- The complement of a chord-closed subset is also chord-closed. -/
theorem splitCompl_inv {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    {S : Finset (Fin (2 * k))} (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    ∀ x, p.val x ∈ Sᶜ ↔ x ∈ Sᶜ := fun x ↦ by
  simp only [Finset.mem_compl, hS x]

/-- The half-cardinalities of a chord-closed subset and its complement sum to `k`. -/
theorem splitCompl_half_card_add {k : ℕ} {p : PerfectMatching (Fin (2 * k))}
    {S : Finset (Fin (2 * k))} (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    S.card / 2 + Sᶜ.card / 2 = k := by
  have h1 := two_mul_half_card hS
  have h2 := two_mul_half_card (splitCompl_inv hS)
  have hc : S.card + Sᶜ.card = 2 * k := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

/-- Canonical order-preserving bijection `Fin (2 * (S.card / 2)) ≃ S` for a chord-closed set. -/
def restrictEquiv {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    Fin (2 * (S.card / 2)) ≃ S :=
  (finCastEquiv (two_mul_half_card hS)).trans (S.orderIsoOfFin rfl).toEquiv

/-- Definitional expansion of `restrictEquiv`. -/
theorem restrictEquiv_def {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    restrictEquiv p S hS =
      (finCastEquiv (two_mul_half_card hS)).trans (S.orderIsoOfFin rfl).toEquiv :=
  (rfl)

private def restrictSubPerm {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    PerfectMatching S :=
  PerfectMatching.mk (p.val.subtypePerm hS)
    (fun x ↦ Subtype.ext (p.apply_apply x.1))
    (fun x h ↦ p.apply_ne x.1 (congrArg Subtype.val h))

/-- Restriction of a perfect matching `p` to a chord-closed subset `S`. -/
def restrictMatching {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    PerfectMatching (Fin (2 * (S.card / 2))) :=
  PerfectMatching.congr (restrictEquiv p S hS).symm (restrictSubPerm p S hS)

/-- The canonical embedding `Fin (2 * (S.card / 2)) → Fin (2 * k)` via `restrictEquiv` is
strictly monotone. -/
theorem restrictEquiv_strictMono {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    StrictMono (fun i ↦ (restrictEquiv p S hS i : Fin (2 * k))) := by
  intro a b hab
  exact (S.orderIsoOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hab)

/-- Two restricted indices match under `restrictMatching p S hS` iff their images in `Fin (2 * k)`
match under `p`. -/
theorem restrictMatching_val_eq_iff {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S)
    (i j : Fin (2 * (S.card / 2))) :
    (restrictMatching p S hS).val i = j ↔
      p.val (restrictEquiv p S hS i).1 = (restrictEquiv p S hS j).1 := by
  change (PerfectMatching.congr (restrictEquiv p S hS).symm
      (restrictSubPerm p S hS)).val i = j ↔ _
  rw [PerfectMatching.congr_val_apply, Equiv.symm_symm, (restrictEquiv p S hS).symm_apply_eq,
    restrictSubPerm, PerfectMatching.val_mk, Equiv.Perm.subtypePerm_apply]
  exact Subtype.ext_iff

/-- Two chord-closed restrictions agree when an order-preserving partner bijection exists. -/
theorem restrictMatching_eq_of_strictMono {k₁ k₂ : ℕ}
    (p₁ : PerfectMatching (Fin (2 * k₁))) (p₂ : PerfectMatching (Fin (2 * k₂)))
    (S₁ : Finset (Fin (2 * k₁))) (S₂ : Finset (Fin (2 * k₂)))
    (hS₁ : ∀ x, p₁.val x ∈ S₁ ↔ x ∈ S₁) (hS₂ : ∀ x, p₂.val x ∈ S₂ ↔ x ∈ S₂)
    (hcard : S₁.card / 2 = S₂.card / 2) (e : S₁ ≃ S₂)
    (he_perm : ∀ x : S₁, p₂.val (e x).1 = (e ⟨p₁.val x.1, (hS₁ x.1).mpr x.2⟩).1)
    (he_mono : StrictMono (fun i : Fin (2 * (S₁.card / 2)) ↦
      (e (restrictEquiv p₁ S₁ hS₁ i) : Fin (2 * k₂)))) :
    castMatching hcard (restrictMatching p₁ S₁ hS₁) = restrictMatching p₂ S₂ hS₂ := by
  apply PerfectMatching.ext; intro i
  suffices hs : ∀ j, (castMatching hcard (restrictMatching p₁ S₁ hS₁)).val i = j ↔
      (restrictMatching p₂ S₂ hS₂).val i = j from (hs _).mpr rfl
  intro j
  rw [restrictMatching_val_eq_iff]
  have hci : (castMatching hcard (restrictMatching p₁ S₁ hS₁)).val i = j ↔
      (restrictMatching p₁ S₁ hS₁).val ⟨i.1, by omega⟩ = ⟨j.1, by omega⟩ := by
    simp only [Fin.ext_iff, castMatching_val]
  rw [hci, restrictMatching_val_eq_iff]
  let e2 : Fin (2 * (S₁.card / 2)) ≃ S₂ := (restrictEquiv p₁ S₁ hS₁).trans e
  have hS2m : S₂.card = 2 * (S₁.card / 2) := by
    have := two_mul_half_card hS₁; have := two_mul_half_card hS₂; omega
  have hord : ∀ r : Fin (2 * (S₁.card / 2)),
      (restrictEquiv p₂ S₂ hS₂ ⟨r.1, by omega⟩).1 = (e2 r).1 := fun r ↦
    orderIsoOfFin_coe_eq S₂ rfl ((finCastEquiv hS2m).trans e2)
      (fun _ _ hab ↦ he_mono hab) ⟨r.1, by rw [hS2m]; exact r.isLt⟩
  rw [hord ⟨i.1, by omega⟩, hord ⟨j.1, by omega⟩]
  dsimp only [e2, Equiv.trans_apply]
  rw [he_perm]
  constructor <;> intro h
  · exact congrArg (fun x ↦ (e x).1) (Subtype.ext h)
  · exact congrArg Subtype.val (e.injective (Subtype.ext h))

/-- Restricting a perfect matching to `Finset.univ` recovers the original matching. -/
theorem restrictMatching_univ {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    castMatching (by simp : (Finset.univ : Finset (Fin (2 * k))).card / 2 = k)
      (restrictMatching p Finset.univ (fun _ ↦ by simp)) = p := by
  apply PerfectMatching.ext; intro i
  suffices hs : ∀ j, (castMatching (by simp : (Finset.univ : Finset (Fin (2 * k))).card / 2 = k)
      (restrictMatching p Finset.univ (fun _ ↦ by simp))).val i = j ↔ p.val i = j from
    (hs _).mpr rfl
  intro j
  have hci : (castMatching (by simp : (Finset.univ : Finset (Fin (2 * k))).card / 2 = k)
      (restrictMatching p Finset.univ (fun _ ↦ by simp))).val i = j ↔
      (restrictMatching p Finset.univ (fun _ ↦ by simp)).val ⟨i.1, by simp [i.isLt]⟩ =
        ⟨j.1, by simp [j.isLt]⟩ := by
    simp only [Fin.ext_iff, castMatching_val]
  rw [hci, restrictMatching_val_eq_iff]
  let e : Fin (Finset.univ : Finset (Fin (2 * k))).card ≃
      (Finset.univ : Finset (Fin (2 * k))) :=
    (finCastEquiv (by simp)).trans
      { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hord : ∀ r : Fin (2 * k),
      (restrictEquiv p Finset.univ (fun _ ↦ by simp) ⟨r.1, by simp [r.isLt]⟩).1 = r := fun r ↦
    orderIsoOfFin_coe_eq (Finset.univ : Finset (Fin (2 * k)))
      rfl e (fun _ _ hab ↦ hab) ⟨r.1, by simp [r.isLt]⟩
  rw [hord i, hord j]

/-- Generic chord-subset splitting sum over all chord-closed subsets `S` of `p`. -/
def splitEval {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) {k : ℕ}
    (p : PerfectMatching (Fin (2 * k))) : M :=
  ∑ S : SplitSet p,
    f (ChordDiagram.mk (restrictMatching p S.1 S.2))
      (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2)))

/-- Definitional expansion of `splitEval`. -/
theorem splitEval_def {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) {k : ℕ}
    (p : PerfectMatching (Fin (2 * k))) :
    splitEval f p = ∑ S : SplitSet p,
      f (ChordDiagram.mk (restrictMatching p S.1 S.2))
        (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2))) :=
  (rfl)

/-! ### 2. Cyclic Invariance, Cocommutativity, and Low-Degree Formulas -/

private theorem mem_map_rot_iff {N : ℕ} (S : Finset (Fin N)) (x : Fin N) :
    x ∈ S.map (finRotate N).symm.toEmbedding ↔ finRotate N x ∈ S := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.symm_apply_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨finRotate N x, hx, rfl⟩

/-- Heterogeneous equality of restricted chord diagrams on equal invariant sets. -/
theorem restrictChord_set_heq {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    {T₁ T₂ : Finset (Fin (2 * k))} (h1 : ∀ x, p.val x ∈ T₁ ↔ x ∈ T₁)
    (h2 : ∀ x, p.val x ∈ T₂ ↔ x ∈ T₂) (h : T₁ = T₂) :
    HEq (ChordDiagram.mk (restrictMatching p T₁ h1))
      (ChordDiagram.mk (restrictMatching p T₂ h2)) := by
  subst h; rfl

private theorem finRotate_symm_zero_val (N : ℕ) [NeZero N] :
    ((finRotate N).symm 0).1 = N - 1 := by
  have hN : 0 < N := NeZero.pos N
  have hrot : finRotate N ⟨N - 1, by omega⟩ = 0 := by
    apply Fin.ext
    rw [finRotate_apply, Fin.val_add]
    have h1 : ((1 : Fin N) : ℕ) = 1 % N := Fin.val_one' N
    rw [h1]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | hN1
    · simp [← hN1]
    · rw [Nat.mod_eq_of_lt hN1, show N - 1 + 1 = N by omega, Nat.mod_self, Fin.val_zero]
  rw [(finRotate N).symm_apply_eq.mpr hrot.symm]

private theorem restrictEquiv_zero_of_zero_mem {k : ℕ} [NeZero (2 * k)]
    (p : PerfectMatching (Fin (2 * k))) (S : Finset (Fin (2 * k)))
    (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) (h0 : (0 : Fin (2 * k)) ∈ S) :
    let h2m : 0 < 2 * (S.card / 2) := by
      have := Finset.card_pos.mpr ⟨0, h0⟩
      have := two_mul_half_card hS
      omega
    (restrictEquiv p S hS ⟨0, h2m⟩).1 = 0 := by
  intro h2m
  have hsc_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have : NeZero S.card := ⟨Nat.ne_of_gt hsc_pos⟩
  have hmin := (S.orderIsoOfFin rfl).monotone (Fin.zero_le ((S.orderIsoOfFin rfl).symm ⟨0, h0⟩))
  rw [OrderIso.apply_symm_apply] at hmin
  have hmin' : ((S.orderIsoOfFin rfl (0 : Fin S.card) : S) : Fin (2 * k)).1 ≤ 0 := hmin
  have h0_fin : finCastEquiv (two_mul_half_card hS) ⟨0, h2m⟩ = (0 : Fin S.card) := Fin.ext rfl
  change ((S.orderIsoOfFin rfl (finCastEquiv (two_mul_half_card hS) ⟨0, h2m⟩) : S) :
    Fin (2 * k)) = 0
  rw [h0_fin]
  exact Fin.ext (Nat.eq_zero_of_le_zero hmin')

private theorem restrictMatching_cyclicShift_of_zero_mem {k : ℕ} [NeZero (2 * k)]
    (p : PerfectMatching (Fin (2 * k))) (S : Finset (Fin (2 * k)))
    (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) (h0 : (0 : Fin (2 * k)) ∈ S) :
    let rot := (finRotate (2 * k)).symm
    let S' := S.map rot.toEmbedding
    have hcard : S'.card / 2 = S.card / 2 := by simp [S']
    have hS' : ∀ x, p.cyclicShift.val x ∈ S' ↔ x ∈ S' := fun x ↦ by
      simp only [S']
      rw [mem_map_rot_iff, mem_map_rot_iff, PerfectMatching.cyclicShift_val_apply,
        Equiv.apply_symm_apply]
      exact hS _
    ChordDiagram.mk (castMatching hcard (restrictMatching p.cyclicShift S' hS')) =
      ChordDiagram.mk (restrictMatching p S hS) := by
  intro rot S' hcard hS'
  have h2k : 0 < 2 * k := NeZero.pos (2 * k)
  let m := S.card / 2
  have hmpos : 0 < m := by
    have := Finset.card_pos.mpr ⟨0, h0⟩; have := two_mul_half_card hS; omega
  have h2m : 0 < 2 * m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1lt2m : 1 < 2 * m := by omega
  -- Step 1: Identify `0` as the smallest element of `S` under `restrictEquiv`.
  have h0eq : (restrictEquiv p S hS ⟨0, h2m⟩).1 = 0 :=
    restrictEquiv_zero_of_zero_mem p S hS h0
  have hgt0 : ∀ i : Fin (2 * m), i.1 ≠ 0 → 0 < (restrictEquiv p S hS i).1.1 := fun i hi0 ↦ by
    have hlt := restrictEquiv_strictMono p S hS
      (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi0) : (⟨0, h2m⟩ : Fin (2 * m)) < i)
    change (restrictEquiv p S hS ⟨0, h2m⟩).1.1 < (restrictEquiv p S hS i).1.1 at hlt
    rw [h0eq, Fin.val_zero] at hlt
    exact hlt
  -- Step 2: Transport `restrictEquiv` along `finRotate (2 * m)` and `rot` to order `S'`.
  let eS : S ≃ S' :=
    { toFun := fun x ↦ ⟨rot x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨finRotate (2 * k) y.1, (mem_map_rot_iff S y.1).mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (Equiv.apply_symm_apply _ x.1)
      right_inv := fun y ↦ Subtype.ext (Equiv.symm_apply_apply _ y.1) }
  have hcard' : S'.card = 2 * m := by
    simp only [S', Finset.card_map]; exact (two_mul_half_card hS).symm
  let e2 : Fin (2 * m) ≃ S' :=
    ((finRotate (2 * m) : Fin (2 * m) ≃ Fin (2 * m)).trans (restrictEquiv p S hS)).trans eS
  have he2_mono : StrictMono (fun i ↦ (e2 i : Fin (2 * k))) := by
    intro a b hab
    have hfa : finRotate (2 * m) a = ⟨a.1 + 1, by omega⟩ := Fin.ext (by
      rw [finRotate_apply, Fin.val_add, Fin.val_one' (2 * m), Nat.mod_eq_of_lt h1lt2m,
        Nat.mod_eq_of_lt (by omega)])
    have ha_eq : (e2 a : Fin (2 * k)) = rot (restrictEquiv p S hS ⟨a.1 + 1, by omega⟩).1 := by
      change rot (restrictEquiv p S hS (finRotate (2 * m) a)).1 = _; rw [hfa]
    have hpa_pos := hgt0 ⟨a.1 + 1, by omega⟩ (by simp)
    have hpa : (restrictEquiv p S hS ⟨a.1 + 1, by omega⟩).1 ≠ 0 :=
      fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
    change (e2 a : Fin (2 * k)).1 < (e2 b : Fin (2 * k)).1
    rw [ha_eq, coe_finRotate_symm_of_ne_zero hpa]
    by_cases hnb : b.1 + 1 = 2 * m
    · have hfb : finRotate (2 * m) b = ⟨0, h2m⟩ := Fin.ext (by
        rw [finRotate_apply, Fin.val_add, Fin.val_one' (2 * m), Nat.mod_eq_of_lt h1lt2m,
          hnb, Nat.mod_self])
      have hb_eq : (e2 b : Fin (2 * k)) = rot (restrictEquiv p S hS ⟨0, h2m⟩).1 := by
        change rot (restrictEquiv p S hS (finRotate (2 * m) b)).1 = _; rw [hfb]
      rw [hb_eq, h0eq, finRotate_symm_zero_val (2 * k)]
      have := (restrictEquiv p S hS ⟨a.1 + 1, by omega⟩).1.isLt
      omega
    · have hfb : finRotate (2 * m) b = ⟨b.1 + 1, by omega⟩ := Fin.ext (by
        rw [finRotate_apply, Fin.val_add, Fin.val_one' (2 * m), Nat.mod_eq_of_lt h1lt2m,
          Nat.mod_eq_of_lt (by omega)])
      have hb_eq : (e2 b : Fin (2 * k)) = rot (restrictEquiv p S hS ⟨b.1 + 1, by omega⟩).1 := by
        change rot (restrictEquiv p S hS (finRotate (2 * m) b)).1 = _; rw [hfb]
      have hpb_pos := hgt0 ⟨b.1 + 1, by omega⟩ (by simp)
      have hpb : (restrictEquiv p S hS ⟨b.1 + 1, by omega⟩).1 ≠ 0 :=
        fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
      rw [hb_eq, coe_finRotate_symm_of_ne_zero hpb]
      have hlt := restrictEquiv_strictMono p S hS
        (Fin.mk_lt_mk.mpr (by omega : a.1 + 1 < b.1 + 1) :
          (⟨a.1 + 1, by omega⟩ : Fin (2 * m)) < ⟨b.1 + 1, by omega⟩)
      change (restrictEquiv p S hS ⟨a.1 + 1, _⟩).1.1 <
        (restrictEquiv p S hS ⟨b.1 + 1, _⟩).1.1 at hlt
      omega
  -- Step 3: Show the shifted restriction equals `(restrictMatching p S hS).cyclicShift`.
  have hlt_s : ∀ i : Fin (2 * m), i.1 < 2 * (S'.card / 2) := fun i ↦ by
    have := two_mul_half_card hS'; rw [hcard'] at *; omega
  have hord : ∀ i : Fin (2 * m),
      (restrictEquiv p.cyclicShift S' hS' ⟨i.1, hlt_s i⟩).1 = (e2 i).1 := fun i ↦
    orderIsoOfFin_coe_eq S' rfl ((finCastEquiv hcard').trans e2)
      (fun _ _ hab ↦ he2_mono hab) ⟨i.1, by rw [hcard']; exact i.isLt⟩
  have hshift : castMatching hcard (restrictMatching p.cyclicShift S' hS') =
      (restrictMatching p S hS).cyclicShift := by
    apply PerfectMatching.ext; intro i
    suffices hs : ∀ j, (castMatching hcard (restrictMatching p.cyclicShift S' hS')).val i = j ↔
        (restrictMatching p S hS).cyclicShift.val i = j from (hs _).mpr rfl
    intro j
    have hc : (castMatching hcard (restrictMatching p.cyclicShift S' hS')).val i = j ↔
        (restrictMatching p.cyclicShift S' hS').val ⟨i.1, hlt_s i⟩ = ⟨j.1, hlt_s j⟩ := by
      simp only [Fin.ext_iff, castMatching_val]
    rw [hc, restrictMatching_val_eq_iff]
    conv_rhs =>
      rw [PerfectMatching.cyclicShift_val_apply, Equiv.symm_apply_eq, restrictMatching_val_eq_iff]
    rw [hord i, hord j, PerfectMatching.cyclicShift_val_apply]
    change rot (p.val (finRotate (2 * k) (rot _))) = rot _ ↔ _
    rw [Equiv.apply_symm_apply]
    exact Equiv.apply_eq_iff_eq rot
  rw [hshift, ChordDiagram.mk_cyclicShift]

private theorem restrictMatching_cyclicShift_eq {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (S : Finset (Fin (2 * k))) (hS : ∀ x, p.val x ∈ S ↔ x ∈ S) :
    ∃ hcard : (S.map (finRotate (2 * k)).symm.toEmbedding).card / 2 = S.card / 2,
      ChordDiagram.mk (castMatching hcard
        (restrictMatching p.cyclicShift (S.map (finRotate (2 * k)).symm.toEmbedding)
          (fun x ↦ by
            rw [mem_map_rot_iff, mem_map_rot_iff, PerfectMatching.cyclicShift_val_apply,
              Equiv.apply_symm_apply]
            exact hS _))) =
        ChordDiagram.mk (restrictMatching p S hS) := by
  let rot := (finRotate (2 * k)).symm
  let S' := S.map rot.toEmbedding
  have hcard : S'.card / 2 = S.card / 2 := by simp [S']
  refine ⟨hcard, ?_⟩
  have hS' : ∀ x, p.cyclicShift.val x ∈ S' ↔ x ∈ S' := fun x ↦ by
    simp only [S']
    rw [mem_map_rot_iff, mem_map_rot_iff, PerfectMatching.cyclicShift_val_apply,
      Equiv.apply_symm_apply]
    exact hS _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hSe : S = ∅ := by ext x; exact Fin.elim0 x
    have hmeq : castMatching hcard (restrictMatching p.cyclicShift S' hS') =
        restrictMatching p S hS := by
      apply PerfectMatching.ext; intro i
      have : S.card / 2 = 0 := by simp [hSe]
      exact Fin.elim0 (Fin.cast (by omega) i)
    rw [hmeq]
  · have : NeZero (2 * k) := ⟨by omega⟩
    by_cases h0 : (0 : Fin (2 * k)) ∈ S
    · exact restrictMatching_cyclicShift_of_zero_mem p S hS h0
    · let eS : S ≃ S' :=
        { toFun := fun x ↦ ⟨rot x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨finRotate (2 * k) y.1, (mem_map_rot_iff S y.1).mp y.2⟩
          left_inv := fun x ↦ Subtype.ext (Equiv.apply_symm_apply _ x.1)
          right_inv := fun y ↦ Subtype.ext (Equiv.symm_apply_apply _ y.1) }
      have he_mono : StrictMono (fun i : Fin (2 * (S.card / 2)) ↦
            (eS (restrictEquiv p S hS i) : Fin (2 * k))) := by
        intro a b hab
        have ha0 : (restrictEquiv p S hS a).1 ≠ 0 :=
          fun h ↦ h0 (h ▸ (restrictEquiv p S hS a).2)
        have hb0 : (restrictEquiv p S hS b).1 ≠ 0 :=
          fun h ↦ h0 (h ▸ (restrictEquiv p S hS b).2)
        change (rot (restrictEquiv p S hS a).1).1 < (rot (restrictEquiv p S hS b).1).1
        rw [coe_finRotate_symm_of_ne_zero ha0, coe_finRotate_symm_of_ne_zero hb0]
        have ha1 : 0 < (restrictEquiv p S hS a).1.1 :=
          Nat.pos_of_ne_zero fun h ↦ ha0 (Fin.ext h)
        have hlt := restrictEquiv_strictMono p S hS hab
        change (restrictEquiv p S hS a).1.1 < (restrictEquiv p S hS b).1.1 at hlt
        omega
      have heq := (restrictMatching_eq_of_strictMono p p.cyclicShift S S' hS hS' hcard.symm eS
        (fun x ↦ by
          dsimp only [eS, Equiv.coe_fn_mk]
          rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply])
        he_mono).symm
      have hcd := congrArg ChordDiagram.mk heq
      rw [castMatching_chordDiagram hcard.symm] at hcd
      rw [castMatching_chordDiagram hcard]
      exact eq_of_heq
        ((eqRec_heq hcard (ChordDiagram.mk (restrictMatching p.cyclicShift S' hS'))).trans
          ((heq_of_eq hcd).trans
            (eqRec_heq hcard.symm (ChordDiagram.mk (restrictMatching p S hS)))))

/-- Heterogeneous congruence for `f` applied to restricted chord diagrams. -/
theorem f_heq {M : Type*} (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {c₁ : ChordDiagram m₁} {c₂ : ChordDiagram n₁}
    {d₁ : ChordDiagram m₂} {d₂ : ChordDiagram n₂}
    (h1 : HEq c₁ d₁) (h2 : HEq c₂ d₂) : f c₁ c₂ = f d₁ d₂ := by
  subst hm hn
  rw [eq_of_heq h1, eq_of_heq h2]

/-- `splitEval` is invariant under cyclic shifts of the matching. -/
theorem splitEval_cyclicShift {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) {k : ℕ}
    (p : PerfectMatching (Fin (2 * k))) :
    splitEval f p.cyclicShift = splitEval f p := by
  let e : SplitSet p ≃ SplitSet p.cyclicShift :=
    { toFun := fun S ↦ ⟨S.1.map (finRotate (2 * k)).symm.toEmbedding, fun x ↦ by
        rw [mem_map_rot_iff, mem_map_rot_iff, PerfectMatching.cyclicShift_val_apply,
          Equiv.apply_symm_apply]
        exact S.2 _⟩
      invFun := fun S' ↦ ⟨S'.1.map (finRotate (2 * k)).toEmbedding, fun x ↦ by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, hyx⟩
          refine ⟨p.cyclicShift.val y, (S'.2 y).mpr hy, ?_⟩
          rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply, hyx, p.apply_apply]
        · rintro ⟨y, hy, hyx⟩
          refine ⟨p.cyclicShift.val y, (S'.2 y).mpr hy, ?_⟩
          rw [PerfectMatching.cyclicShift_val_apply, Equiv.apply_symm_apply, hyx]⟩
      left_inv := fun S ↦ Subtype.ext (by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
          Equiv.apply_symm_apply, exists_eq_right])
      right_inv := fun S' ↦ Subtype.ext (by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
          Equiv.symm_apply_apply, exists_eq_right]) }
  rw [splitEval_def, splitEval_def]
  refine (Fintype.sum_equiv e _ _ fun S ↦ ?_).symm
  obtain ⟨hcL, hL⟩ := restrictMatching_cyclicShift_eq p S.1 S.2
  obtain ⟨hcR, hR⟩ := restrictMatching_cyclicShift_eq p S.1ᶜ (splitCompl_inv S.2)
  have hc : (e S).1ᶜ = S.1ᶜ.map (finRotate (2 * k)).symm.toEmbedding := by
    ext x; simp [e]
  have heS_eq : (e S).1 = S.1.map (finRotate (2 * k)).symm.toEmbedding := rfl
  rw [castMatching_chordDiagram hcL] at hL
  rw [castMatching_chordDiagram hcR] at hR
  have hcL' : (e S).1.card / 2 = S.1.card / 2 := hcL
  have hL' : HEq (ChordDiagram.mk (restrictMatching p.cyclicShift (e S).1 (e S).2))
      (ChordDiagram.mk (restrictMatching p S.1 S.2)) := by
    have h1 := restrictChord_set_heq p.cyclicShift (e S).2
      (fun x ↦ by
        rw [mem_map_rot_iff, mem_map_rot_iff, PerfectMatching.cyclicShift_val_apply,
          Equiv.apply_symm_apply]
        exact S.2 _) heS_eq
    have h2 : HEq (ChordDiagram.mk (restrictMatching p.cyclicShift
        (S.1.map (finRotate (2 * k)).symm.toEmbedding) _))
        (ChordDiagram.mk (restrictMatching p S.1 S.2)) :=
      (eqRec_heq hcL _).symm.trans (heq_of_eq hL)
    exact h1.trans h2
  have hcR' : (e S).1ᶜ.card / 2 = S.1ᶜ.card / 2 := by rw [hc, Finset.card_map]
  have hR' : HEq (ChordDiagram.mk (restrictMatching p.cyclicShift (e S).1ᶜ
      (splitCompl_inv (e S).2)))
      (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2))) := by
    have h1 := restrictChord_set_heq p.cyclicShift (splitCompl_inv (e S).2)
      (fun x ↦ by
        rw [mem_map_rot_iff, mem_map_rot_iff, PerfectMatching.cyclicShift_val_apply,
          Equiv.apply_symm_apply]
        exact splitCompl_inv S.2 _) hc
    have h2 : HEq (ChordDiagram.mk (restrictMatching p.cyclicShift
        (S.1ᶜ.map (finRotate (2 * k)).symm.toEmbedding) _))
        (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2))) :=
      (eqRec_heq hcR _).symm.trans (heq_of_eq hR)
    exact h1.trans h2
  exact (f_heq f hcL' hcR' hL' hR').symm

/-- `splitEval` commutes with swapping the two tensor/argument slots. -/
theorem splitEval_cocomm {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) {k : ℕ}
    (p : PerfectMatching (Fin (2 * k))) :
    splitEval (fun c₁ c₂ ↦ f c₂ c₁) p = splitEval f p := by
  let e : SplitSet p ≃ SplitSet p :=
    { toFun := fun S ↦ ⟨S.1ᶜ, splitCompl_inv S.2⟩
      invFun := fun S ↦ ⟨S.1ᶜ, splitCompl_inv S.2⟩
      left_inv := fun S ↦ Subtype.ext (compl_compl S.1)
      right_inv := fun S ↦ Subtype.ext (compl_compl S.1) }
  rw [splitEval_def, splitEval_def]
  refine Fintype.sum_equiv e _ _ fun S ↦ ?_
  have hc : S.1ᶜᶜ = S.1 := compl_compl S.1
  have h1 := restrictChord_set_heq p (splitCompl_inv (splitCompl_inv S.2)) S.2 hc
  have hc' : S.1ᶜᶜ.card / 2 = S.1.card / 2 := by rw [hc]
  exact (f_heq f rfl hc' HEq.rfl h1).symm

/-- Value of `splitEval` on any `Fin 0` matching. -/
@[simp]
theorem splitEval_empty {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M)
    (p : PerfectMatching (Fin 0)) :
    @splitEval M _ f 0 p = f emptyChord emptyChord := by
  let S₀ : SplitSet (k := 0) p := ⟨∅, fun x ↦ Fin.elim0 x⟩
  have huniq : ∀ S : SplitSet (k := 0) p, S = S₀ :=
    fun S ↦ Subtype.ext (by ext x; exact Fin.elim0 x)
  rw [splitEval_def, Fintype.sum_eq_single S₀ (fun S h ↦ absurd (huniq S) h)]
  have h0 : S₀.1.card / 2 = 0 := by simp [S₀]
  have h0' : S₀.1ᶜ.card / 2 = 0 := by simp [S₀]
  have hf : ∀ {a b}, a = 0 → b = 0 → ∀ (c₁ : ChordDiagram a) (c₂ : ChordDiagram b),
      f c₁ c₂ = f emptyChord emptyChord := by
    rintro a b rfl rfl c₁ c₂
    rw [chordDiagram_zero_unique c₁, chordDiagram_zero_unique c₂]
  exact hf h0 h0' _ _

/-- Value of `splitEval` on `singleChordMatching`. -/
@[simp]
theorem splitEval_singleChord {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) :
    @splitEval M _ f 1 singleChordMatching =
      f emptyChord singleChord + f singleChord emptyChord := by
  have h0 : ∀ x, singleChordMatching.val x ∈ (∅ : Finset (Fin 2)) ↔ x ∈ (∅ : Finset (Fin 2)) :=
    fun _ ↦ by simp
  have h1 : ∀ x, singleChordMatching.val x ∈ (Finset.univ : Finset (Fin 2)) ↔
      x ∈ (Finset.univ : Finset (Fin 2)) := fun _ ↦ by simp
  let S_false : SplitSet (k := 1) singleChordMatching := ⟨∅, h0⟩
  let S_true : SplitSet (k := 1) singleChordMatching := ⟨Finset.univ, h1⟩
  let e : Bool ≃ SplitSet (k := 1) singleChordMatching :=
    { toFun := fun b ↦ cond b S_true S_false
      invFun := fun S ↦ decide ((0 : Fin 2) ∈ S.1)
      left_inv := fun b ↦ by cases b <;> simp [S_true, S_false]
      right_inv := fun S ↦ Subtype.ext (by
        have h01 : (1 : Fin 2) ∈ S.1 ↔ (0 : Fin 2) ∈ S.1 := by
          have h := S.2 0
          have hval : singleChordMatching.val 0 = 1 := by
            rw [singleChordMatching_val]; decide
          rwa [hval] at h
        by_cases hmem : (0 : Fin 2) ∈ S.1
        · simp only [hmem, decide_true, Bool.cond_true, S_true]
          ext x; fin_cases x <;> simp [hmem, h01.mpr hmem]
        · simp only [hmem, decide_false, Bool.cond_false, S_false]
          ext x; fin_cases x
          · simp [hmem]
          · simp only [Finset.notMem_empty]
            exact ⟨False.elim, fun hx ↦ absurd (h01.mp hx) hmem⟩) }
  rw [splitEval_def, (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm]
  rw [Fintype.sum_bool, add_comm]
  have hce : (∅ : Finset (Fin 2))ᶜ.card / 2 = 1 := by simp
  have hcu : (Finset.univ : Finset (Fin 2))ᶜ.card / 2 = 0 := by simp
  have he : (∅ : Finset (Fin 2)).card / 2 = 0 := by simp
  have hu : (Finset.univ : Finset (Fin 2)).card / 2 = 1 := by simp
  have hf01 : ∀ {a b}, a = 0 → b = 1 → ∀ (c₁ : ChordDiagram a) (c₂ : ChordDiagram b),
      f c₁ c₂ = f emptyChord singleChord := by
    rintro a b rfl rfl c₁ c₂; rw [chordDiagram_zero_unique c₁, chordDiagram_one_unique c₂]
  have hf10 : ∀ {a b}, a = 1 → b = 0 → ∀ (c₁ : ChordDiagram a) (c₂ : ChordDiagram b),
      f c₁ c₂ = f singleChord emptyChord := by
    rintro a b rfl rfl c₁ c₂; rw [chordDiagram_one_unique c₁, chordDiagram_zero_unique c₂]
  dsimp only [e, Equiv.coe_fn_mk, Bool.cond_false, Bool.cond_true, S_false, S_true]
  rw [hf01 he hce _ _, hf10 hu hcu _ _]

private theorem twoChord_pair_inv (p : PerfectMatching (Fin 4)) {u v w z : Fin 4}
    (hx_mem : ∀ x : Fin 4, x = u ∨ x = v ∨ x = w ∨ x = z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    (hpuv : p.val u = v) (hpwz : p.val w = z) :
    ∀ x, p.val x ∈ ({u, v} : Finset (Fin 4)) ↔ x ∈ ({u, v} : Finset (Fin 4)) := by
  have hpvu : p.val v = u := p.apply_eq_of_apply_eq hpuv
  have hpzw : p.val z = w := p.apply_eq_of_apply_eq hpwz
  intro x
  rcases hx_mem x with rfl | rfl | rfl | rfl
  · simp [hpuv]
  · simp [hpvu]
  · simp [hpwz, huw.symm, huz.symm, hvw.symm, hvz.symm]
  · simp [hpzw, huw.symm, huz.symm, hvw.symm, hvz.symm]

private theorem splitEval_two_chord {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M)
    (p : PerfectMatching (Fin 4)) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hpab : p.val a = b) (hpcd : p.val c = d) :
    @splitEval M _ f 2 p =
      f emptyChord (@ChordDiagram.mk 2 p) + f singleChord singleChord +
        f singleChord singleChord + f (@ChordDiagram.mk 2 p) emptyChord := by
  -- Step 1: Enumerate all four chord-closed subsets `{∅, {a,b}, {c,d}, univ}`.
  have hx_mem : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hab, hac, had, hbc, hbd, hcd]
    intro x
    have hx : x ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have hinv_ab := twoChord_pair_inv p hx_mem hac had hbc hbd hpab hpcd
  have hinv_cd := twoChord_pair_inv p (fun x ↦ by
    rcases hx_mem x with rfl | rfl | rfl | rfl <;> tauto) hac.symm hbc.symm had.symm hbd.symm
    hpcd hpab
  let e : Fin 4 ≃ SplitSet (k := 2) p :=
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => ⟨∅, fun _ ↦ by simp⟩
        | ⟨1, _⟩ => ⟨{a, b}, hinv_ab⟩
        | ⟨2, _⟩ => ⟨{c, d}, hinv_cd⟩
        | ⟨3, _⟩ => ⟨Finset.univ, fun _ ↦ by simp⟩
      invFun := fun S ↦
        if a ∈ S.1 then if c ∈ S.1 then 3 else 1
        else if c ∈ S.1 then 2 else 0
      left_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [hac.symm, hbc.symm]
        · simp [hac, had]
        · simp
      right_inv := fun S ↦ Subtype.ext (by
        have haS : b ∈ S.1 ↔ a ∈ S.1 := by rw [← hpab]; exact S.2 a
        have hcS : d ∈ S.1 ↔ c ∈ S.1 := by rw [← hpcd]; exact S.2 c
        by_cases ha : a ∈ S.1 <;> by_cases hc : c ∈ S.1 <;> simp only [ha, hc, ↓reduceIte]
        · ext x; rcases hx_mem x with rfl | rfl | rfl | rfl <;>
            simp [ha, hc, haS.mpr ha, hcS.mpr hc]
        · ext x; rcases hx_mem x with rfl | rfl | rfl | rfl
          · simp [ha]
          · simp [haS.mpr ha]
          · simp [hc, hac.symm, hbc.symm]
          · simp [hcS.not.mpr hc, had.symm, hbd.symm]
        · ext x; rcases hx_mem x with rfl | rfl | rfl | rfl
          · simp [ha, hac, had]
          · simp [haS.not.mpr ha, hbc, hbd]
          · simp [hc]
          · simp [hcS.mpr hc]
        · ext x; rcases hx_mem x with rfl | rfl | rfl | rfl <;>
            simp [ha, hc, haS.not.mpr ha, hcS.not.mpr hc]) }
  -- Step 2: Reindex the splitting sum along `e` and evaluate each of the four terms.
  rw [splitEval_def, (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm, Fin.sum_univ_four]
  have hf11 : ∀ {m₁ m₂}, m₁ = 1 → m₂ = 1 → ∀ (c₁ : ChordDiagram m₁) (c₂ : ChordDiagram m₂),
      f c₁ c₂ = f singleChord singleChord := by
    rintro m₁ m₂ rfl rfl c₁ c₂; rw [chordDiagram_one_unique c₁, chordDiagram_one_unique c₂]
  have hcard_ab : ({a, b} : Finset (Fin 4)).card / 2 = 1 := by simp [hab]
  have hcard_abc : ({a, b} : Finset (Fin 4))ᶜ.card / 2 = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]
  have hcard_cd : ({c, d} : Finset (Fin 4)).card / 2 = 1 := by simp [hcd]
  have hcard_cdc : ({c, d} : Finset (Fin 4))ᶜ.card / 2 = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hcd]
  have h0u : (Finset.univ : Finset (Fin 4))ᶜ.card / 2 = 0 := by simp
  have hcd_univ : ∀ (T : Finset (Fin 4)) (hT : ∀ x, p.val x ∈ T ↔ x ∈ T), T = Finset.univ →
      HEq (ChordDiagram.mk (restrictMatching (k := 2) p T hT)) (@ChordDiagram.mk 2 p) := by
    rintro T hT rfl
    have hc : (Finset.univ : Finset (Fin 4)).card / 2 = 2 := by simp
    have hu' := congrArg (@ChordDiagram.mk 2) (restrictMatching_univ (k := 2) p)
    rw [castMatching_chordDiagram] at hu'
    exact (eqRec_heq hc (ChordDiagram.mk (restrictMatching (k := 2) p Finset.univ hT))).symm.trans
      (heq_of_eq hu')
  have hcd_empty : ∀ (T : Finset (Fin 4)) (hT : ∀ x, p.val x ∈ T ↔ x ∈ T), T = ∅ →
      HEq (ChordDiagram.mk (restrictMatching (k := 2) p T hT)) emptyChord := by
    rintro T hT rfl
    exact heq_of_eq (chordDiagram_zero_unique _)
  have h0term : ∀ hL hR, f (ChordDiagram.mk (restrictMatching (k := 2) p ∅ hL))
      (ChordDiagram.mk (restrictMatching (k := 2) p (∅ : Finset (Fin 4))ᶜ hR)) =
      f emptyChord (@ChordDiagram.mk 2 p) := fun hL hR ↦
    f_heq f (by simp) (by simp) (hcd_empty ∅ hL rfl)
      (hcd_univ (∅ : Finset (Fin 4))ᶜ hR Finset.compl_empty)
  have h3term : ∀ hL hR, f (ChordDiagram.mk (restrictMatching (k := 2) p Finset.univ hL))
      (ChordDiagram.mk (restrictMatching (k := 2) p (Finset.univ : Finset (Fin 4))ᶜ hR)) =
      f (@ChordDiagram.mk 2 p) emptyChord := fun hL hR ↦
    f_heq f (by simp) h0u (hcd_univ Finset.univ hL rfl)
      (hcd_empty (Finset.univ : Finset (Fin 4))ᶜ hR Finset.compl_univ)
  dsimp only [e, Equiv.coe_fn_mk]
  rw [h0term _ _, hf11 hcard_ab hcard_abc _ _, hf11 hcard_cd hcard_cdc _ _, h3term _ _]

/-- Value of `splitEval` on `nonIntersectingTwoMatching`. -/
theorem splitEval_nonIntersectingTwo {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) :
    @splitEval M _ f 2 nonIntersectingTwoMatching =
      f emptyChord nonIntersectingTwo + f singleChord singleChord +
        f singleChord singleChord + f nonIntersectingTwo emptyChord := by
  rw [nonIntersectingTwo_def]
  exact splitEval_two_chord f nonIntersectingTwoMatching
    (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [nonIntersectingTwoMatching_val]; decide)
    (by rw [nonIntersectingTwoMatching_val]; decide)

/-- Value of `splitEval` on `intersectingTwoMatching`. -/
theorem splitEval_intersectingTwo {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) :
    @splitEval M _ f 2 intersectingTwoMatching =
      f emptyChord intersectingTwo + f singleChord singleChord +
        f singleChord singleChord + f intersectingTwo emptyChord := by
  rw [intersectingTwo_def]
  exact splitEval_two_chord f intersectingTwoMatching
    (a := 0) (b := 2) (c := 1) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [intersectingTwoMatching_val]; decide)
    (by rw [intersectingTwoMatching_val]; decide)

/-! ### 3. Cyclic Equivalence and Connected-Sum Multiplicativity -/

/-- `splitEval` is invariant under cyclic equivalence of perfect matchings. -/
theorem splitEval_cyclicEquiv {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) {k : ℕ}
    {p q : PerfectMatching (Fin (2 * k))} (h : p.CyclicEquiv k q) :
    splitEval f p = splitEval f q := by
  obtain ⟨i, rfl⟩ := (PerfectMatching.cyclicEquiv_iff k p q).mp h
  have hiter : ∀ n : ℕ, splitEval f p = splitEval f (PerfectMatching.cyclicShift^[n] p) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hstep : PerfectMatching.cyclicShift^[n + 1] p =
          (PerfectMatching.cyclicShift^[n] p).cyclicShift :=
        Function.iterate_succ_apply' PerfectMatching.cyclicShift n p
      rw [hstep]
      exact ih.trans (splitEval_cyclicShift f _).symm
  exact hiter i

private def splitSetConnectedSumEquiv {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    SplitSet p × SplitSet q ≃ SplitSet (p.connectedSum q) where
  toFun := fun ⟨Sp, Sq⟩ ↦
    ⟨Finset.univ.filter fun i : Fin (2 * (m + n)) ↦
        if h : i.1 < 2 * m then (⟨i.1, h⟩ : Fin (2 * m)) ∈ Sp.1
        else (⟨i.1 - 2 * m, by omega⟩ : Fin (2 * n)) ∈ Sq.1,
      fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i.1 < 2 * m
        · have hlt : ((p.connectedSum q).val i).1 = (p.val ⟨i.1, hi⟩).1 := by
            simpa only [Fin.eta] using connectedSum_val_lt' p q i.isLt hi
          have hp_lt : ((p.connectedSum q).val i).1 < 2 * m := by
            rw [hlt]; exact (p.val ⟨i.1, hi⟩).isLt
          rw [dite_eq_left hi, dite_eq_left hp_lt]
          rw [show (⟨((p.connectedSum q).val i).1, hp_lt⟩ : Fin (2 * m)) =
              p.val ⟨i.1, hi⟩ from Fin.ext hlt]
          exact Sp.2 ⟨i.1, hi⟩
        · have hge : ((p.connectedSum q).val i).1 =
              2 * m + (q.val ⟨i.1 - 2 * m, by omega⟩).1 := by
            simpa only [Fin.eta] using connectedSum_val_ge' p q i.isLt (by omega)
          have hp_ge : ¬ ((p.connectedSum q).val i).1 < 2 * m := by omega
          rw [dite_eq_right hi, dite_eq_right hp_ge]
          rw [show (⟨((p.connectedSum q).val i).1 - 2 * m, by omega⟩ : Fin (2 * n)) =
              q.val ⟨i.1 - 2 * m, by omega⟩ from Fin.ext (by dsimp only; rw [hge]; omega)]
          exact Sq.2 ⟨i.1 - 2 * m, by omega⟩⟩
  invFun := fun S ↦
    (⟨Finset.univ.filter fun x : Fin (2 * m) ↦
          (⟨x.1, by omega⟩ : Fin (2 * (m + n))) ∈ S.1, fun x ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : ((p.connectedSum q).val ⟨x.1, by omega⟩).1 = (p.val x).1 := by
          simpa only [Fin.eta] using connectedSum_val_lt' p q (i := x.1) (by omega) x.isLt
        have hfin : (p.connectedSum q).val ⟨x.1, by omega⟩ =
            ⟨(p.val x).1, by omega⟩ := Fin.ext hlt
        have hs := S.2 ⟨x.1, by omega⟩
        rw [hfin] at hs
        exact hs⟩,
      ⟨Finset.univ.filter fun y : Fin (2 * n) ↦
          (⟨2 * m + y.1, by omega⟩ : Fin (2 * (m + n))) ∈ S.1, fun y ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hge : ((p.connectedSum q).val ⟨2 * m + y.1, by omega⟩).1 =
            2 * m + (q.val ⟨2 * m + y.1 - 2 * m, by omega⟩).1 :=
          connectedSum_val_ge' p q (i := 2 * m + y.1) (by omega) (by omega)
        have hy : (q.val ⟨2 * m + y.1 - 2 * m, by omega⟩).1 = (q.val y).1 :=
          congrArg Fin.val (congrArg q.val (Fin.ext (by simp)))
        have hfin : (p.connectedSum q).val ⟨2 * m + y.1, by omega⟩ =
            ⟨2 * m + (q.val y).1, by omega⟩ := Fin.ext (hge.trans (congrArg (2 * m + ·) hy))
        have hs := S.2 ⟨2 * m + y.1, by omega⟩
        rw [hfin] at hs
        exact hs⟩)
  left_inv := fun ⟨Sp, Sq⟩ ↦ by
    apply Prod.ext <;> apply Subtype.ext <;> ext x <;> simp
  right_inv := fun S ↦ Subtype.ext (by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i.1 < 2 * m
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      have hfin : (⟨2 * m + (i.1 - 2 * m), by omega⟩ : Fin (2 * (m + n))) = i :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
      rw [hfin])

private theorem splitSetConnectedSumEquiv_compl {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q) :
    (splitSetConnectedSumEquiv p q (Sp, Sq)).1ᶜ =
      (splitSetConnectedSumEquiv p q (⟨Sp.1ᶜ, splitCompl_inv Sp.2⟩,
        ⟨Sq.1ᶜ, splitCompl_inv Sq.2⟩)).1 := by
  ext i
  simp only [splitSetConnectedSumEquiv, Equiv.coe_fn_mk, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_univ, true_and]
  split_ifs <;> simp

private def connectedSumSplitSubEquiv {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q) :
    (splitSetConnectedSumEquiv p q (Sp, Sq)).1 ≃ Sp.1 ⊕ Sq.1 where
  toFun i :=
    if h : i.1.1 < 2 * m then
      Sum.inl ⟨⟨i.1.1, h⟩, by simpa [splitSetConnectedSumEquiv, dite_eq_left h] using i.2⟩
    else
      Sum.inr ⟨⟨i.1.1 - 2 * m, by omega⟩, by
        simpa [splitSetConnectedSumEquiv, dite_eq_right h] using i.2⟩
  invFun s := match s with
    | Sum.inl x => ⟨⟨x.1.1, by omega⟩, by
        simp only [splitSetConnectedSumEquiv, Equiv.coe_fn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and, dite_eq_left x.1.isLt]
        exact x.2⟩
    | Sum.inr y => ⟨⟨2 * m + y.1.1, by omega⟩, by
        simp only [splitSetConnectedSumEquiv, Equiv.coe_fn_mk, Finset.mem_filter,
          Finset.mem_univ, true_and, dite_eq_right (by omega : ¬ 2 * m + y.1.1 < 2 * m)]
        have hy : (⟨2 * m + y.1.1 - 2 * m, by omega⟩ : Fin (2 * n)) = y.1 :=
          Fin.ext (by simp)
        rw [hy]
        exact y.2⟩
  left_inv i := Subtype.ext (by
    dsimp only
    by_cases h : i.1.1 < 2 * m
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)))
  right_inv s := by
    rcases s with x | y
    · simp [x.1.isLt]
    · dsimp only
      rw [dite_eq_right (by omega : ¬ 2 * m + y.1.1 < 2 * m)]
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simp)))

private def connectedSumSplitFinEquiv {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q) :
    (splitSetConnectedSumEquiv p q (Sp, Sq)).1 ≃
      (Finset.univ : Finset (Fin (2 * (Sp.1.card / 2 + Sq.1.card / 2)))) :=
  (connectedSumSplitSubEquiv p q Sp Sq).trans
    ((Equiv.sumCongr (restrictEquiv p Sp.1 Sp.2).symm (restrictEquiv q Sq.1 Sq.2).symm).trans
      { toFun := fun s ↦ ⟨match s with
          | Sum.inl a => ⟨a.1, by omega⟩
          | Sum.inr b => ⟨2 * (Sp.1.card / 2) + b.1, by omega⟩, Finset.mem_univ _⟩
        invFun := fun j ↦
          if hj : j.1.1 < 2 * (Sp.1.card / 2) then Sum.inl ⟨j.1.1, hj⟩
          else Sum.inr ⟨j.1.1 - 2 * (Sp.1.card / 2), by omega⟩
        left_inv := fun s ↦ by rcases s with a | b <;> simp
        right_inv := fun j ↦ Subtype.ext (by
          dsimp only
          split_ifs with hj
          · rfl
          · exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hj))) })

private theorem connectedSumSplitFinEquiv_lt {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q)
    (u : (splitSetConnectedSumEquiv p q (Sp, Sq)).1) (hu : u.1.1 < 2 * m) :
    (connectedSumSplitFinEquiv p q Sp Sq u).1.1 =
      ((restrictEquiv p Sp.1 Sp.2).symm ⟨⟨u.1.1, hu⟩, by
        simpa [splitSetConnectedSumEquiv, dite_eq_left hu] using u.2⟩).1 := by
  dsimp only [connectedSumSplitFinEquiv, connectedSumSplitSubEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Equiv.coe_fn_mk]
  rw [dite_eq_left hu]
  rfl

private theorem connectedSumSplitFinEquiv_ge {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q)
    (u : (splitSetConnectedSumEquiv p q (Sp, Sq)).1) (hu : ¬ u.1.1 < 2 * m) :
    (connectedSumSplitFinEquiv p q Sp Sq u).1.1 = 2 * (Sp.1.card / 2) +
      ((restrictEquiv q Sq.1 Sq.2).symm ⟨⟨u.1.1 - 2 * m, by omega⟩, by
        simpa [splitSetConnectedSumEquiv, dite_eq_right hu] using u.2⟩).1 := by
  dsimp only [connectedSumSplitFinEquiv, connectedSumSplitSubEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Equiv.coe_fn_mk]
  rw [dite_eq_right hu]
  rfl

private theorem connectedSumSplitFinEquiv_perm {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q) :
    let S := splitSetConnectedSumEquiv p q (Sp, Sq)
    let pq := (restrictMatching p Sp.1 Sp.2).connectedSum (restrictMatching q Sq.1 Sq.2)
    let e := connectedSumSplitFinEquiv p q Sp Sq
    ∀ x : S.1, pq.val (e x).1 = (e ⟨(p.connectedSum q).val x.1, (S.2 x.1).mpr x.2⟩).1 := by
  intro S pq e x
  have hmemL : ∀ (u : Fin (2 * (m + n))) (hu : u.1 < 2 * m), u ∈ S.1 →
      (⟨u.1, hu⟩ : Fin (2 * m)) ∈ Sp.1 := fun u hu hS ↦ by
    simpa [S, splitSetConnectedSumEquiv, dite_eq_left hu] using hS
  have hmemR : ∀ (u : Fin (2 * (m + n))) (hu : ¬ u.1 < 2 * m), u ∈ S.1 →
      (⟨u.1 - 2 * m, by omega⟩ : Fin (2 * n)) ∈ Sq.1 := fun u hu hS ↦ by
    simpa [S, splitSetConnectedSumEquiv, dite_eq_right hu] using hS
  by_cases hx : x.1.1 < 2 * m
  · have hlt : ((p.connectedSum q).val x.1).1 = (p.val ⟨x.1.1, hx⟩).1 := by
      simpa only [Fin.eta] using connectedSum_val_lt' p q x.1.isLt hx
    have hpx : ((p.connectedSum q).val x.1).1 < 2 * m := by
      rw [hlt]; exact (p.val ⟨x.1.1, hx⟩).isLt
    have hx' : (e x).1.1 < 2 * (Sp.1.card / 2) := by
      rw [connectedSumSplitFinEquiv_lt p q Sp Sq x hx]
      exact ((restrictEquiv p Sp.1 Sp.2).symm ⟨⟨x.1.1, hx⟩, hmemL x.1 hx x.2⟩).isLt
    have hpq_lt := connectedSum_val_lt' (restrictMatching p Sp.1 Sp.2)
      (restrictMatching q Sq.1 Sq.2) (e x).1.isLt hx'
    apply Fin.ext
    rw [← Fin.eta (e x).1 (e x).1.isLt, hpq_lt]
    have hval := (restrictMatching_val_eq_iff p Sp.1 Sp.2
      ((restrictEquiv p Sp.1 Sp.2).symm ⟨⟨x.1.1, hx⟩, hmemL x.1 hx x.2⟩)
      ((restrictEquiv p Sp.1 Sp.2).symm
        ⟨⟨((p.connectedSum q).val x.1).1, hpx⟩, hmemL _ hpx ((S.2 x.1).mpr x.2)⟩)).mpr (by
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext hlt.symm)
    have hfin : (⟨(e x).1.1, hx'⟩ : Fin (2 * (Sp.1.card / 2))) =
        (restrictEquiv p Sp.1 Sp.2).symm ⟨⟨x.1.1, hx⟩, hmemL x.1 hx x.2⟩ :=
      Fin.ext (connectedSumSplitFinEquiv_lt p q Sp Sq x hx)
    rw [hfin, hval,
      connectedSumSplitFinEquiv_lt p q Sp Sq ⟨(p.connectedSum q).val x.1, (S.2 x.1).mpr x.2⟩ hpx]
  · have hge : ((p.connectedSum q).val x.1).1 = 2 * m + (q.val ⟨x.1.1 - 2 * m, by omega⟩).1 := by
      simpa only [Fin.eta] using connectedSum_val_ge' p q x.1.isLt (by omega)
    have hpx : ¬ ((p.connectedSum q).val x.1).1 < 2 * m := by omega
    have hx' : 2 * (Sp.1.card / 2) ≤ (e x).1.1 := by
      rw [connectedSumSplitFinEquiv_ge p q Sp Sq x hx]; omega
    have hpq_ge := connectedSum_val_ge' (restrictMatching p Sp.1 Sp.2)
      (restrictMatching q Sq.1 Sq.2) (e x).1.isLt hx'
    apply Fin.ext
    rw [← Fin.eta (e x).1 (e x).1.isLt, hpq_ge]
    have hval := (restrictMatching_val_eq_iff q Sq.1 Sq.2
      ((restrictEquiv q Sq.1 Sq.2).symm ⟨⟨x.1.1 - 2 * m, by omega⟩, hmemR x.1 hx x.2⟩)
      ((restrictEquiv q Sq.1 Sq.2).symm
        ⟨⟨((p.connectedSum q).val x.1).1 - 2 * m, by omega⟩,
          hmemR _ hpx ((S.2 x.1).mpr x.2)⟩)).mpr (by
      simp only [Equiv.apply_symm_apply]
      exact Fin.ext (by dsimp only; rw [hge]; omega))
    have hfin : (⟨(e x).1.1 - 2 * (Sp.1.card / 2), by omega⟩ : Fin (2 * (Sq.1.card / 2))) =
        (restrictEquiv q Sq.1 Sq.2).symm ⟨⟨x.1.1 - 2 * m, by omega⟩, hmemR x.1 hx x.2⟩ :=
      Fin.ext (by dsimp only; rw [connectedSumSplitFinEquiv_ge p q Sp Sq x hx]; omega)
    rw [hfin, hval,
      connectedSumSplitFinEquiv_ge p q Sp Sq ⟨(p.connectedSum q).val x.1, (S.2 x.1).mpr x.2⟩ hpx]

private theorem connectedSumSplitFinEquiv_strictMono {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q) :
    let S := splitSetConnectedSumEquiv p q (Sp, Sq)
    let e := connectedSumSplitFinEquiv p q Sp Sq
    StrictMono (fun i : Fin (2 * (S.1.card / 2)) ↦
      (e (restrictEquiv (p.connectedSum q) S.1 S.2 i) :
        Fin (2 * (Sp.1.card / 2 + Sq.1.card / 2)))) := by
  intro S e a b hab
  have hmemL : ∀ (u : Fin (2 * (m + n))) (hu : u.1 < 2 * m), u ∈ S.1 →
      (⟨u.1, hu⟩ : Fin (2 * m)) ∈ Sp.1 := fun u hu hS ↦ by
    simpa [S, splitSetConnectedSumEquiv, dite_eq_left hu] using hS
  have hmemR : ∀ (u : Fin (2 * (m + n))) (hu : ¬ u.1 < 2 * m), u ∈ S.1 →
      (⟨u.1 - 2 * m, by omega⟩ : Fin (2 * n)) ∈ Sq.1 := fun u hu hS ↦ by
    simpa [S, splitSetConnectedSumEquiv, dite_eq_right hu] using hS
  let x := restrictEquiv (p.connectedSum q) S.1 S.2 a
  let y := restrictEquiv (p.connectedSum q) S.1 S.2 b
  have hlt : x.1.1 < y.1.1 := restrictEquiv_strictMono (p.connectedSum q) S.1 S.2 hab
  change (e x).1.1 < (e y).1.1
  by_cases hx : x.1.1 < 2 * m <;> by_cases hy : y.1.1 < 2 * m
  · rw [connectedSumSplitFinEquiv_lt p q Sp Sq x hx, connectedSumSplitFinEquiv_lt p q Sp Sq y hy]
    by_contra hge
    have hle : (restrictEquiv p Sp.1 Sp.2).symm ⟨⟨y.1.1, hy⟩, hmemL y.1 hy y.2⟩ ≤
        (restrictEquiv p Sp.1 Sp.2).symm ⟨⟨x.1.1, hx⟩, hmemL x.1 hx x.2⟩ := by
      change ((restrictEquiv p Sp.1 Sp.2).symm _).1 ≤ _; omega
    have hm := (restrictEquiv_strictMono p Sp.1 Sp.2).monotone hle
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hm
    change y.1.1 ≤ x.1.1 at hm
    omega
  · rw [connectedSumSplitFinEquiv_lt p q Sp Sq x hx, connectedSumSplitFinEquiv_ge p q Sp Sq y hy]
    have ha_lt := ((restrictEquiv p Sp.1 Sp.2).symm ⟨⟨x.1.1, hx⟩, hmemL x.1 hx x.2⟩).isLt
    omega
  · omega
  · rw [connectedSumSplitFinEquiv_ge p q Sp Sq x hx, connectedSumSplitFinEquiv_ge p q Sp Sq y hy]
    have hsub : ((restrictEquiv q Sq.1 Sq.2).symm ⟨⟨x.1.1 - 2 * m, by omega⟩,
          hmemR x.1 hx x.2⟩).1 <
        ((restrictEquiv q Sq.1 Sq.2).symm ⟨⟨y.1.1 - 2 * m, by omega⟩,
          hmemR y.1 hy y.2⟩).1 := by
      by_contra hge
      have hle : (restrictEquiv q Sq.1 Sq.2).symm
            ⟨⟨y.1.1 - 2 * m, by omega⟩, hmemR y.1 hy y.2⟩ ≤
          (restrictEquiv q Sq.1 Sq.2).symm
            ⟨⟨x.1.1 - 2 * m, by omega⟩, hmemR x.1 hx x.2⟩ := by
        change ((restrictEquiv q Sq.1 Sq.2).symm _).1 ≤ _; omega
      have hm := (restrictEquiv_strictMono q Sq.1 Sq.2).monotone hle
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hm
      change y.1.1 - 2 * m ≤ x.1.1 - 2 * m at hm
      omega
    omega

private theorem restrictMatching_connectedSum_eq {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (Sp : SplitSet p) (Sq : SplitSet q) :
    ∃ _ : (splitSetConnectedSumEquiv p q (Sp, Sq)).1.card / 2 =
        Sp.1.card / 2 + Sq.1.card / 2,
      HEq (ChordDiagram.mk (restrictMatching (p.connectedSum q)
          (splitSetConnectedSumEquiv p q (Sp, Sq)).1
          (splitSetConnectedSumEquiv p q (Sp, Sq)).2))
        (ChordDiagram.mk ((restrictMatching p Sp.1 Sp.2).connectedSum
          (restrictMatching q Sq.1 Sq.2))) := by
  let S := splitSetConnectedSumEquiv p q (Sp, Sq)
  have hr₁ := two_mul_half_card Sp.2
  have hr₂ := two_mul_half_card Sq.2
  have hS_card : S.1.card = 2 * (Sp.1.card / 2 + Sq.1.card / 2) := by
    rw [← Fintype.card_coe S.1, Fintype.card_congr (connectedSumSplitSubEquiv p q Sp Sq),
      Fintype.card_sum, Fintype.card_coe Sp.1, Fintype.card_coe Sq.1]
    omega
  have hcard : S.1.card / 2 = Sp.1.card / 2 + Sq.1.card / 2 := by omega
  refine ⟨hcard, ?_⟩
  let pq := (restrictMatching p Sp.1 Sp.2).connectedSum (restrictMatching q Sq.1 Sq.2)
  have heq := restrictMatching_eq_of_strictMono (p.connectedSum q) pq S.1 Finset.univ S.2
    (fun _ ↦ by simp) (by rw [hcard]; simp) (connectedSumSplitFinEquiv p q Sp Sq)
    (connectedSumSplitFinEquiv_perm p q Sp Sq) (connectedSumSplitFinEquiv_strictMono p q Sp Sq)
  have hu := restrictMatching_univ (k := Sp.1.card / 2 + Sq.1.card / 2) pq
  have hcast : (Finset.univ :
      Finset (Fin (2 * (Sp.1.card / 2 + Sq.1.card / 2)))).card / 2 =
      Sp.1.card / 2 + Sq.1.card / 2 := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have h1 := congrArg ChordDiagram.mk heq
  rw [castMatching_chordDiagram (by rw [hcard]; simp)] at h1
  have h2 := congrArg ChordDiagram.mk hu
  rw [castMatching_chordDiagram hcast] at h2
  have hheq1 : HEq (ChordDiagram.mk (restrictMatching (p.connectedSum q) S.1 S.2))
      (ChordDiagram.mk (restrictMatching pq Finset.univ (fun _ ↦ by simp))) :=
    (eqRec_heq _ _).symm.trans (heq_of_eq h1)
  have hheq2 : HEq (ChordDiagram.mk (restrictMatching pq Finset.univ (fun _ ↦ by simp)))
      (ChordDiagram.mk pq) :=
    (eqRec_heq hcast _).symm.trans (heq_of_eq h2)
  exact hheq1.trans hheq2

/-- `splitEval` distributes over connected sum whenever `f` maps connected sums to a bilinear
binary operation `g`. -/
theorem splitEval_connectedSum {M : Type*} [AddCommGroup M]
    (f : ∀ {m n : ℕ}, ChordDiagram m → ChordDiagram n → M) (g : M →+ M →+ M)
    (hcs : ∀ {m₁ m₂ n₁ n₂ : ℕ}
      (p₁ : PerfectMatching (Fin (2 * m₁))) (q₁ : PerfectMatching (Fin (2 * m₂)))
      (p₂ : PerfectMatching (Fin (2 * n₁))) (q₂ : PerfectMatching (Fin (2 * n₂))),
      f (ChordDiagram.mk (p₁.connectedSum q₁)) (ChordDiagram.mk (p₂.connectedSum q₂)) =
        g (f (ChordDiagram.mk p₁) (ChordDiagram.mk p₂))
          (f (ChordDiagram.mk q₁) (ChordDiagram.mk q₂)))
    {m n : ℕ} (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    splitEval f (p.connectedSum q) = g (splitEval f p) (splitEval f q) := by
  rw [splitEval_def, splitEval_def, splitEval_def]
  rw [(Fintype.sum_equiv (splitSetConnectedSumEquiv p q) _ _ fun _ ↦ rfl).symm]
  have hterm : ∀ x : SplitSet p × SplitSet q,
      f (ChordDiagram.mk (restrictMatching (p.connectedSum q)
          (splitSetConnectedSumEquiv p q x).1 (splitSetConnectedSumEquiv p q x).2))
        (ChordDiagram.mk (restrictMatching (p.connectedSum q)
          (splitSetConnectedSumEquiv p q x).1ᶜ
          (splitCompl_inv (splitSetConnectedSumEquiv p q x).2))) =
      g (f (ChordDiagram.mk (restrictMatching p x.1.1 x.1.2))
          (ChordDiagram.mk (restrictMatching p x.1.1ᶜ (splitCompl_inv x.1.2))))
        (f (ChordDiagram.mk (restrictMatching q x.2.1 x.2.2))
          (ChordDiagram.mk (restrictMatching q x.2.1ᶜ (splitCompl_inv x.2.2)))) := by
    rintro ⟨Sp, Sq⟩
    obtain ⟨hcL, hL⟩ := restrictMatching_connectedSum_eq p q Sp Sq
    obtain ⟨hcR, hR⟩ := restrictMatching_connectedSum_eq p q
      ⟨Sp.1ᶜ, splitCompl_inv Sp.2⟩ ⟨Sq.1ᶜ, splitCompl_inv Sq.2⟩
    have hc_set := splitSetConnectedSumEquiv_compl p q Sp Sq
    have hR' := (restrictChord_set_heq (p.connectedSum q)
      (splitCompl_inv (splitSetConnectedSumEquiv p q (Sp, Sq)).2)
      (splitSetConnectedSumEquiv p q (⟨Sp.1ᶜ, splitCompl_inv Sp.2⟩,
        ⟨Sq.1ᶜ, splitCompl_inv Sq.2⟩)).2 hc_set).trans hR
    have hcR' : (splitSetConnectedSumEquiv p q (Sp, Sq)).1ᶜ.card / 2 =
        Sp.1ᶜ.card / 2 + Sq.1ᶜ.card / 2 := by
      rw [hc_set]; exact hcR
    rw [f_heq f hcL hcR' hL hR']
    exact hcs (restrictMatching p Sp.1 Sp.2) (restrictMatching q Sq.1 Sq.2)
      (restrictMatching p Sp.1ᶜ (splitCompl_inv Sp.2))
      (restrictMatching q Sq.1ᶜ (splitCompl_inv Sq.2))
  simp_rw [hterm, Fintype.sum_prod_type]
  symm
  rw [map_sum]
  simp_rw [map_sum, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_comm

end PaperLib.KnotTheory.Vassiliev
