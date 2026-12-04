/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.LocalRing.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

import PaperLib.Data.ZMod.LocalStructure

/-!
# Ideal-Based Zero-Divisor Graphs and Comaximal Ideal Graphs

This module develops two canonical simple graphs attached to ideals of commutative rings:

1. **Ideal-based zero-divisor graphs**: for a commutative semiring `R` and an ideal `I : Ideal R`,
   `Ring.idealZeroDivisors I` consists of elements `x ∉ I` admitting `y ∉ I` with
   `x * y ∈ I`, and `SimpleGraph.idealZeroDivisorGraph R I` joins distinct vertices
   `x ≠ y` whenever `x * y ∈ I`. We establish prime-ideal emptiness, `RingEquiv` isomorphism
   invariance (`RingEquiv.idealZeroDivisorGraphIso`), universal extended distance bound
   `edist ≤ 3`, preconnectedness, connectedness when nonempty, and diameter bound `≤ 3`.
2. **Comaximal ideal graphs**: for a commutative ring `R`, `Ring.comaximalIdealVertices R`
   consists of all proper ideals `I ≠ ⊤` not contained in the Jacobson radical `Ring.jacobson R`,
   and `SimpleGraph.comaximalIdealGraph R` joins distinct vertices `I ≠ J` whenever
   `I ⊔ J = ⊤`. We prove local-ring emptiness, the exact nonemptiness equivalence
   `Nonempty (Ring.comaximalIdealVertices R) ↔ Nontrivial R ∧ ¬ IsLocalRing R`, coprime
   maximal-ideal lifting, `RingEquiv` functoriality (`RingEquiv.comaximalIdealGraphIso`),
   extended distance bound `edist ≤ 3`, connectedness for nontrivial non-local commutative rings,
   and diameter bound `≤ 3`.
3. **Sharp twin-class independence**: whenever `SimpleGraph.comaximalIdealGraph R` has at
   least three vertices (in particular when
   `3 ≤ Nat.card (Ring.comaximalIdealVertices R)`), it admits no true twins, every twin
   pair is a false-twin pair, and every closed twin equivalence class is an independent set.
4. **Sharpness and non-vacuity examples**: `SimpleGraph.comaximalIdealGraph (ZMod 6)` has
   cardinality `2`, is isomorphic to `(⊤ : SimpleGraph (Fin 2))`, and possesses true twins; by
   contrast, `SimpleGraph.comaximalIdealGraph (ZMod 12)` has cardinality `3`, has no true
   twins, has every twin class independent, and admits a false-twin pair (`(2)` and `(4)`). Also
   `SimpleGraph.idealZeroDivisorGraph (ZMod 6) ⊥` is connected.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Ring.idealZeroDivisors`: elements `x ∉ I` admitting `y ∉ I` with `x * y ∈ I`.
* `SimpleGraph.idealZeroDivisorGraph`: the ideal-based zero-divisor graph `Γ_I(R)`.
* `RingEquiv.idealZeroDivisorGraphIso`: graph isomorphism induced by a ring equivalence.
* `Ring.comaximalIdealVertices`: proper ideals not contained in `Ring.jacobson R`.
* `SimpleGraph.comaximalIdealGraph`: the comaximal ideal graph `Γ(R)`.
* `RingEquiv.comaximalIdealGraphIso`: graph isomorphism on `comaximalIdealGraph` induced
  by a ring equivalence.

## Main results

* `SimpleGraph.idealZeroDivisorGraph_edist_le_three`,
  `SimpleGraph.idealZeroDivisorGraph_preconnected`,
  `SimpleGraph.idealZeroDivisorGraph_connected`,
  `SimpleGraph.idealZeroDivisorGraph_ediam_le_three`,
  `SimpleGraph.idealZeroDivisorGraph_diam_le_three`.
* `Ring.exists_maximal_coprime_of_mem_comaximalIdealVertices`,
  `Ring.nonempty_comaximalIdealVertices_iff`,
  `SimpleGraph.comaximalIdealGraph_edist_le_three`,
  `SimpleGraph.comaximalIdealGraph_preconnected`,
  `SimpleGraph.comaximalIdealGraph_connected`,
  `SimpleGraph.comaximalIdealGraph_ediam_le_three`,
  `SimpleGraph.comaximalIdealGraph_diam_le_three`.
* `SimpleGraph.not_isTrueTwin_comaximalIdealGraph_of_exists_ne`,
  `SimpleGraph.not_isTrueTwin_comaximalIdealGraph_of_exists_three`,
  `SimpleGraph.not_adj_of_areTwins_comaximalIdealGraph_of_exists_three`,
  `SimpleGraph.areTwins_iff_isFalseTwin_comaximalIdealGraph_of_exists_three`,
  `SimpleGraph.comaximalIdealGraph_twinClass_isIndepSet_of_exists_three`,
  `SimpleGraph.not_isTrueTwin_comaximalIdealGraph_of_three_le`,
  `SimpleGraph.not_adj_of_areTwins_comaximalIdealGraph_of_three_le`,
  `SimpleGraph.areTwins_iff_isFalseTwin_comaximalIdealGraph_of_three_le`,
  `SimpleGraph.comaximalIdealGraph_twinClass_isIndepSet_of_three_le`.
* `Ring.card_comaximalIdealVertices_zmod_six`,
  `SimpleGraph.comaximalIdealGraphZModSixIsoTop`,
  `SimpleGraph.exists_isTrueTwin_comaximalIdealGraph_zmod_six`,
  `SimpleGraph.hasTwinPair_comaximalIdealGraph_zmod_six`,
  `Ring.card_comaximalIdealVertices_zmod_twelve`,
  `SimpleGraph.not_isTrueTwin_comaximalIdealGraph_zmod_twelve`,
  `SimpleGraph.comaximalIdealGraph_zmod_twelve_twinClass_isIndepSet`,
  `SimpleGraph.exists_isFalseTwin_comaximalIdealGraph_zmod_twelve`,
  `SimpleGraph.idealZeroDivisorGraph_zmod_six_connected`.

## References

* I. Beck, *Coloring of commutative rings*, J. Algebra 116 (1988), no. 1, 208–226,
  doi:10.1016/0021-8693(88)90202-5.
* P. K. Sharma and S. M. Bhatwadekar, *A note on graphical representation of rings*,
  J. Algebra 176 (1995), no. 1, 124–127, doi:10.1006/jabr.1995.1236.
* D. F. Anderson and P. S. Livingston, *The zero-divisor graph of a commutative ring*,
  J. Algebra 217 (1999), no. 2, 434–447, doi:10.1006/jabr.1998.7840.
* H.-J. Wang, *Graphs associated to co-maximal ideals of commutative rings*,
  J. Algebra 320 (2008), no. 7, 2917–2933, doi:10.1016/j.jalgebra.2008.06.020.
* K. Samei, *On the comaximal graph of a commutative ring*,
  Canad. Math. Bull. 57 (2013), no. 2, 413–423, doi:10.4153/cmb-2013-033-7.

## Tags

zero-divisor graph, comaximal ideal graph, Jacobson radical, graph diameter, graph twins
-/

public section

/-! ### 1. Ideal-Based Zero-Divisor Graph, Functoriality, and Distance ≤ 3 -/

namespace Ring

/-- The set of `I`-zero divisors outside `I`: elements `x ∉ I` for which there exists `y ∉ I`
with `x * y ∈ I`. -/
def idealZeroDivisors {R : Type*} [CommSemiring R] (I : Ideal R) : Set R :=
  {x : R | x ∉ I ∧ ∃ y : R, y ∉ I ∧ x * y ∈ I}

/-- Definitional expansion of `Ring.idealZeroDivisors`. -/
theorem idealZeroDivisors_def {R : Type*} [CommSemiring R] (I : Ideal R) :
    Ring.idealZeroDivisors I = {x : R | x ∉ I ∧ ∃ y : R, y ∉ I ∧ x * y ∈ I} := by
  rfl

/-- Membership characterization for `Ring.idealZeroDivisors`. -/
theorem mem_idealZeroDivisors_iff {R : Type*} [CommSemiring R] {I : Ideal R} {x : R} :
    x ∈ Ring.idealZeroDivisors I ↔ x ∉ I ∧ ∃ y : R, y ∉ I ∧ x * y ∈ I := by
  rfl

end Ring

namespace PaperLib.Ring

/-- Any element of `Ring.idealZeroDivisors I` lies outside `I`. -/
theorem notMem_of_mem_idealZeroDivisors {R : Type*} [CommSemiring R] {I : Ideal R} {x : R}
    (hx : x ∈ Ring.idealZeroDivisors I) : x ∉ I :=
  hx.1

/-- An element `a ∉ I` admitting `b ∉ I` with `a * b ∈ I` belongs to
`Ring.idealZeroDivisors I`. -/
theorem mem_idealZeroDivisors_of_mul_mem {R : Type*} [CommSemiring R] {I : Ideal R}
    {a b : R} (ha : a ∉ I) (hb : b ∉ I) (hab : a * b ∈ I) :
    a ∈ Ring.idealZeroDivisors I :=
  ⟨ha, b, hb, hab⟩

end PaperLib.Ring

namespace Ring

/-- The improper ideal `⊤` has no `⊤`-zero divisors. -/
@[simp]
theorem idealZeroDivisors_top {R : Type*} [CommSemiring R] :
    Ring.idealZeroDivisors (⊤ : Ideal R) = ∅ := by
  ext x
  simp [mem_idealZeroDivisors_iff]

/-- A prime ideal `I` has an empty `I`-zero-divisor set. -/
theorem idealZeroDivisors_eq_empty_of_isPrime {R : Type*} [CommSemiring R] {I : Ideal R}
    (hI : I.IsPrime) : Ring.idealZeroDivisors I = ∅ := by
  ext x
  simp only [mem_idealZeroDivisors_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro hx y hy hxy
  exact (hI.mem_or_mem hxy).elim hx hy

/-- For any prime ideal `I`, `Ring.idealZeroDivisors I` is empty as a subtype. -/
theorem isEmpty_idealZeroDivisors_of_isPrime {R : Type*} [CommSemiring R] {I : Ideal R}
    (hI : I.IsPrime) : IsEmpty (Ring.idealZeroDivisors I) :=
  Set.isEmpty_coe_sort.mpr (idealZeroDivisors_eq_empty_of_isPrime hI)

end Ring

namespace SimpleGraph

/-- The ideal-based zero-divisor graph `Γ_I(R)` on `Ring.idealZeroDivisors I`, joining
distinct vertices `x ≠ y` whenever `x * y ∈ I`. -/
def idealZeroDivisorGraph (R : Type*) [CommSemiring R] (I : Ideal R) :
    SimpleGraph (Ring.idealZeroDivisors I) where
  Adj x y := x ≠ y ∧ x.1 * y.1 ∈ I
  symm := ⟨fun x y h ↦ ⟨h.1.symm, mul_comm y.1 x.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.idealZeroDivisorGraph`. -/
theorem idealZeroDivisorGraph_def (R : Type*) [CommSemiring R] (I : Ideal R)
    (x y : Ring.idealZeroDivisors I) :
    (idealZeroDivisorGraph R I).Adj x y = (x ≠ y ∧ x.1 * y.1 ∈ I) := by
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.idealZeroDivisorGraph`. -/
@[simp, grind =]
theorem idealZeroDivisorGraph_adj {R : Type*} [CommSemiring R] {I : Ideal R}
    {x y : Ring.idealZeroDivisors I} :
    (idealZeroDivisorGraph R I).Adj x y ↔ x ≠ y ∧ x.1 * y.1 ∈ I := by
  rfl

/-- Adjacency in `SimpleGraph.idealZeroDivisorGraph` expressed via underlying ring
elements. -/
theorem idealZeroDivisorGraph_adj_iff_val_ne {R : Type*} [CommSemiring R] {I : Ideal R}
    {x y : Ring.idealZeroDivisors I} :
    (idealZeroDivisorGraph R I).Adj x y ↔ x.1 ≠ y.1 ∧ x.1 * y.1 ∈ I := by
  rw [idealZeroDivisorGraph_adj, ne_eq, Subtype.ext_iff]

end SimpleGraph

namespace RingEquiv

private lemma mem_map_ringEquiv_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (I : Ideal R) (x : R) :
    e x ∈ I.map (e : R →+* S) ↔ x ∈ I := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ Ideal.mem_map_of_mem (e : R →+* S) hx⟩
  have hx' : x ∈ Ideal.comap (e : R →+* S) (I.map (e : R →+* S)) := hx
  rwa [Ideal.comap_map_of_bijective (e : R →+* S) e.bijective] at hx'

private lemma map_symm_map_ringEquiv {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).map (e.symm : S →+* R) = I := by
  ext x
  rw [← mem_map_ringEquiv_iff e I x]
  simpa only [e.symm_apply_apply] using
    mem_map_ringEquiv_iff e.symm (I.map (e : R →+* S)) (e x)

/-- A ring isomorphism `e : R ≃+* S` preserves and reflects `Ring.idealZeroDivisors`. -/
theorem mem_idealZeroDivisors_map_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (I : Ideal R) {x : R} :
    e x ∈ Ring.idealZeroDivisors (I.map (e : R →+* S)) ↔ x ∈ Ring.idealZeroDivisors I := by
  simp only [Ring.mem_idealZeroDivisors_iff, mem_map_ringEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y', hy', hxy'⟩ ↦ ?_, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · refine ⟨e.symm y', fun hmem ↦ hy' ?_, ?_⟩
    · simpa [e.apply_symm_apply] using (mem_map_ringEquiv_iff e I (e.symm y')).mpr hmem
    · rw [← mem_map_ringEquiv_iff e I (x * e.symm y'), map_mul, e.apply_symm_apply]
      exact hxy'
  · refine ⟨e y, (mem_map_ringEquiv_iff e I y).not.mpr hy, ?_⟩
    rw [← map_mul, mem_map_ringEquiv_iff]
    exact hxy

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism
`SimpleGraph.idealZeroDivisorGraph R I ≃g
SimpleGraph.idealZeroDivisorGraph S (I.map e)`. -/
def idealZeroDivisorGraphIso {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (I : Ideal R) :
    SimpleGraph.idealZeroDivisorGraph R I ≃g
      SimpleGraph.idealZeroDivisorGraph S (I.map (e : R →+* S)) where
  toFun x := ⟨e x.1, (mem_idealZeroDivisors_map_iff e I).mpr x.2⟩
  invFun y := ⟨e.symm y.1, by
    have hy := (mem_idealZeroDivisors_map_iff e.symm (I.map (e : R →+* S))).mpr y.2
    rwa [map_symm_map_ringEquiv] at hy⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' {x y} := by
    change (SimpleGraph.idealZeroDivisorGraph S (I.map (e : R →+* S))).Adj
      ⟨e x.1, _⟩ ⟨e y.1, _⟩ ↔ _
    rw [SimpleGraph.idealZeroDivisorGraph_adj_iff_val_ne,
      SimpleGraph.idealZeroDivisorGraph_adj_iff_val_ne, e.injective.ne_iff, ← map_mul,
      mem_map_ringEquiv_iff]

/-- Evaluation of `RingEquiv.idealZeroDivisorGraphIso`. -/
@[simp, grind =]
theorem idealZeroDivisorGraphIso_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (I : Ideal R) (x : Ring.idealZeroDivisors I) :
    ((idealZeroDivisorGraphIso e I x : Ring.idealZeroDivisors (I.map (e : R →+* S))) : S) =
      e x.1 := by
  rfl

/-- Inverse evaluation of `RingEquiv.idealZeroDivisorGraphIso`. -/
@[simp, grind =]
theorem idealZeroDivisorGraphIso_symm_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) (I : Ideal R) (y : Ring.idealZeroDivisors (I.map (e : R →+* S))) :
    (((idealZeroDivisorGraphIso e I).symm y : Ring.idealZeroDivisors I) : R) =
      e.symm y.1 := by
  rfl

end RingEquiv

namespace SimpleGraph

private lemma edist_le_three_of_adj_adj {V : Type*} {G : SimpleGraph V} {u x v : V}
    (h1 : G.Adj u x) (h2 : G.Adj x v) : G.edist u v ≤ 3 := by
  have hw :
      (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)).length = 2 := rfl
  exact ((SimpleGraph.Walk.cons h1
    (SimpleGraph.Walk.cons h2 .nil)).edist_le.trans_eq (by rw [hw])).trans (by norm_num)

/-- **Ideal zero-divisor distance bound**: any two vertices of
`SimpleGraph.idealZeroDivisorGraph R I` lie at extended distance at most `3`. -/
theorem idealZeroDivisorGraph_edist_le_three (R : Type*) [CommSemiring R] (I : Ideal R)
    (u v : Ring.idealZeroDivisors I) :
    (idealZeroDivisorGraph R I).edist u v ≤ 3 := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases hmul : u.1 * v.1 ∈ I
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
      (idealZeroDivisorGraph_adj.mpr ⟨huv, hmul⟩)).le.trans (by norm_num)
  -- Step 1: pick witnesses `a, b ∉ I` with `u * a ∈ I` and `v * b ∈ I`.
  obtain ⟨a, haI, hua⟩ := u.2.2
  obtain ⟨b, hbI, hvb⟩ := v.2.2
  let a' : Ring.idealZeroDivisors I :=
    ⟨a, PaperLib.Ring.mem_idealZeroDivisors_of_mul_mem haI u.2.1 (mul_comm a u.1 ▸ hua)⟩
  let b' : Ring.idealZeroDivisors I :=
    ⟨b, PaperLib.Ring.mem_idealZeroDivisors_of_mul_mem hbI v.2.1 (mul_comm b v.1 ▸ hvb)⟩
  -- Step 2: branch on whether `a * b ∈ I` (walk through `a'`/`b'`) or `a * b ∉ I`.
  by_cases hab : a * b ∈ I
  · by_cases hua_eq : u = a'
    · have hub : u.1 * b'.1 ∈ I := by
        have h : u.1 = a := congrArg Subtype.val hua_eq
        simpa [b', h] using hab
      have hub_ne : u ≠ b' := fun h ↦ hmul (by
        have hb_eq : b = u.1 := (congrArg Subtype.val h).symm
        simpa [hb_eq, mul_comm] using hvb)
      have hbv_ne : b' ≠ v := fun h ↦ hmul (by
        have hb_eq : b = v.1 := congrArg Subtype.val h
        simpa [b', hb_eq] using hub)
      exact edist_le_three_of_adj_adj (idealZeroDivisorGraph_adj.mpr ⟨hub_ne, hub⟩)
        (idealZeroDivisorGraph_adj.mpr ⟨hbv_ne, mul_comm b v.1 ▸ hvb⟩)
    · by_cases hvb_eq : v = b'
      · have hva : a'.1 * v.1 ∈ I := by
          have h : v.1 = b := congrArg Subtype.val hvb_eq
          simpa [a', h] using hab
        have hav_ne : a' ≠ v := fun h ↦ hmul (by
          have ha_eq : a = v.1 := congrArg Subtype.val h
          simpa [ha_eq] using hua)
        exact edist_le_three_of_adj_adj (idealZeroDivisorGraph_adj.mpr ⟨hua_eq, hua⟩)
          (idealZeroDivisorGraph_adj.mpr ⟨hav_ne, hva⟩)
      · by_cases hab_eq : a' = b'
        · have hav_ne : a' ≠ v := fun h ↦ hmul (by
            have ha_eq : a = v.1 := congrArg Subtype.val h
            simpa [ha_eq] using hua)
          exact edist_le_three_of_adj_adj (idealZeroDivisorGraph_adj.mpr ⟨hua_eq, hua⟩)
            (idealZeroDivisorGraph_adj.mpr ⟨hav_ne, by rw [hab_eq]; exact mul_comm b v.1 ▸ hvb⟩)
        · let hw : (idealZeroDivisorGraph R I).Walk u v :=
            .cons (idealZeroDivisorGraph_adj.mpr ⟨hua_eq, hua⟩)
              (.cons (idealZeroDivisorGraph_adj.mpr ⟨hab_eq, hab⟩)
                (.cons (idealZeroDivisorGraph_adj.mpr ⟨Ne.symm hvb_eq,
                  mul_comm b v.1 ▸ hvb⟩) .nil))
          exact hw.edist_le.trans (by dsimp [hw]; norm_cast)
  · have huab : u.1 * (a * b) ∈ I := by
      rw [← mul_assoc]
      exact I.mul_mem_right b hua
    have hvab : v.1 * (a * b) ∈ I := by
      have h : v.1 * (a * b) = (v.1 * b) * a := by ac_rfl
      rw [h]
      exact I.mul_mem_right a hvb
    let c : Ring.idealZeroDivisors I :=
      ⟨a * b, PaperLib.Ring.mem_idealZeroDivisors_of_mul_mem hab u.2.1
        (mul_comm (a * b) u.1 ▸ huab)⟩
    have huc_ne : u ≠ c := fun h ↦ hmul (by
      have hc : a * b = u.1 := (congrArg Subtype.val h).symm
      simpa [hc, mul_comm] using hvab)
    have hcv_ne : c ≠ v := fun h ↦ hmul (by
      have hc : a * b = v.1 := congrArg Subtype.val h
      simpa [hc] using huab)
    exact edist_le_three_of_adj_adj (idealZeroDivisorGraph_adj.mpr ⟨huc_ne, huab⟩)
      (idealZeroDivisorGraph_adj.mpr ⟨hcv_ne, mul_comm (a * b) v.1 ▸ hvab⟩)

/-- The ideal-based zero-divisor graph of any commutative semiring `R` and ideal `I` is
preconnected. -/
theorem idealZeroDivisorGraph_preconnected (R : Type*) [CommSemiring R] (I : Ideal R) :
    (idealZeroDivisorGraph R I).Preconnected := fun u v ↦
  SimpleGraph.reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (by simp) (idealZeroDivisorGraph_edist_le_three R I u v)

/-- Whenever `Ring.idealZeroDivisors I` is nonempty,
`SimpleGraph.idealZeroDivisorGraph R I` is connected. -/
theorem idealZeroDivisorGraph_connected (R : Type*) [CommSemiring R] (I : Ideal R)
    [Nonempty (Ring.idealZeroDivisors I)] :
    (idealZeroDivisorGraph R I).Connected :=
  ⟨idealZeroDivisorGraph_preconnected R I⟩

/-- Extended diameter bound `(SimpleGraph.idealZeroDivisorGraph R I).ediam ≤ 3`. -/
theorem idealZeroDivisorGraph_ediam_le_three (R : Type*) [CommSemiring R] (I : Ideal R) :
    (idealZeroDivisorGraph R I).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (idealZeroDivisorGraph_edist_le_three R I)

/-- Diameter bound `(SimpleGraph.idealZeroDivisorGraph R I).diam ≤ 3`. -/
theorem idealZeroDivisorGraph_diam_le_three (R : Type*) [CommSemiring R] (I : Ideal R) :
    (idealZeroDivisorGraph R I).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (idealZeroDivisorGraph_ediam_le_three R I)

end SimpleGraph

/-! ### 2. Comaximal Ideal Graph, Functoriality, and Distance ≤ 3 -/

namespace Ring

/-- The vertex set of the comaximal ideal graph of a commutative ring `R`: proper ideals of `R`
that are not contained in the Jacobson radical `Ring.jacobson R`. -/
def comaximalIdealVertices (R : Type*) [CommRing R] : Set (Ideal R) :=
  {I : Ideal R | I ≠ ⊤ ∧ ¬ I ≤ Ring.jacobson R}

/-- Definitional expansion of `Ring.comaximalIdealVertices`. -/
theorem comaximalIdealVertices_def (R : Type*) [CommRing R] :
    Ring.comaximalIdealVertices R = {I : Ideal R | I ≠ ⊤ ∧ ¬ I ≤ Ring.jacobson R} := by
  rfl

/-- Membership characterization for `Ring.comaximalIdealVertices`. -/
@[simp, grind =]
theorem mem_comaximalIdealVertices_iff {R : Type*} [CommRing R] {I : Ideal R} :
    I ∈ Ring.comaximalIdealVertices R ↔ I ≠ ⊤ ∧ ¬ I ≤ Ring.jacobson R := by
  rfl

end Ring

namespace PaperLib.Ring

/-- Every element of `Ring.comaximalIdealVertices R` is a proper ideal. -/
theorem ne_top_of_mem_comaximalIdealVertices {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ∈ Ring.comaximalIdealVertices R) : I ≠ ⊤ :=
  hI.1

/-- No element of `Ring.comaximalIdealVertices R` is contained in the Jacobson radical. -/
theorem not_le_jacobson_of_mem_comaximalIdealVertices {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ∈ Ring.comaximalIdealVertices R) : ¬ I ≤ Ring.jacobson R :=
  hI.2

/-- A maximal ideal `M` belongs to `Ring.comaximalIdealVertices R` if and only if it is
not contained in the Jacobson radical. -/
theorem isMaximal_mem_comaximalIdealVertices_iff {R : Type*} [CommRing R] {M : Ideal R}
    (hM : M.IsMaximal) :
    M ∈ Ring.comaximalIdealVertices R ↔ ¬ M ≤ Ring.jacobson R :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hM.ne_top, h⟩⟩

end PaperLib.Ring

namespace Ring

/-- A subsingleton commutative ring has no vertices in
`Ring.comaximalIdealVertices R`. -/
theorem isEmpty_comaximalIdealVertices_of_subsingleton {R : Type*} [CommRing R] [Subsingleton R] :
    IsEmpty (Ring.comaximalIdealVertices R) := by
  rw [Set.isEmpty_coe_sort, Set.eq_empty_iff_forall_notMem]
  intro I hI
  exact hI.1 (Subsingleton.elim I ⊤)

/-- A local commutative ring has no vertices in `Ring.comaximalIdealVertices R`. -/
theorem isEmpty_comaximalIdealVertices_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R] :
    IsEmpty (Ring.comaximalIdealVertices R) := by
  rw [Set.isEmpty_coe_sort, Set.eq_empty_iff_forall_notMem]
  intro I hI
  apply hI.2
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal R]
  exact IsLocalRing.le_maximalIdeal hI.1

/-- Every vertex `I ∈ Ring.comaximalIdealVertices R` is comaximal to some maximal ideal
`M` that also lies in `Ring.comaximalIdealVertices R`. -/
theorem exists_maximal_coprime_of_mem_comaximalIdealVertices {R : Type*} [CommRing R]
    {I : Ideal R} (hI : I ∈ Ring.comaximalIdealVertices R) :
    ∃ M : Ideal R, M.IsMaximal ∧ M ∈ Ring.comaximalIdealVertices R ∧ M ≠ I ∧ I ⊔ M = ⊤ := by
  have hnot_jac : ¬ I ≤ sInf {M : Ideal R | M.IsMaximal} := by
    rw [← Ring.jacobson_eq_sInf_isMaximal]
    exact hI.2
  simp only [le_sInf_iff, Set.mem_ofPred_eq, not_forall] at hnot_jac
  obtain ⟨M, hM, hnIM⟩ := hnot_jac
  obtain ⟨N, hN, hIN⟩ := Ideal.exists_le_maximal I hI.1
  have hM_not_jac : ¬ M ≤ Ring.jacobson R := fun hle ↦ by
    have hMN : M ≤ N := hle.trans (Ring.jacobson_le_of_isMaximal N)
    rw [hM.eq_of_le hN.ne_top hMN] at hnIM
    exact hnIM hIN
  have hMI : M ≠ I := fun h ↦ hnIM (h ▸ le_rfl)
  have hIM_top : I ⊔ M = ⊤ :=
    (Ideal.isMaximal_def.mp hM).2 _
      (lt_of_le_of_ne le_sup_right fun h ↦ hnIM (le_sup_left.trans_eq h.symm))
  exact ⟨M, hM, ⟨hM.ne_top, hM_not_jac⟩, hMI, hIM_top⟩

/-- `Ring.comaximalIdealVertices R` is nonempty if and only if `R` is nontrivial and not
local. -/
theorem nonempty_comaximalIdealVertices_iff {R : Type*} [CommRing R] :
    Nonempty (Ring.comaximalIdealVertices R) ↔ Nontrivial R ∧ ¬ IsLocalRing R := by
  constructor
  · rintro ⟨⟨I, hI⟩⟩
    refine ⟨?_, fun hloc ↦ ?_⟩
    · by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact (isEmpty_comaximalIdealVertices_of_subsingleton (R := R)).false ⟨I, hI⟩
    · exact (isEmpty_comaximalIdealVertices_of_isLocalRing (R := R)).false ⟨I, hI⟩
  · rintro ⟨_, hnonloc⟩
    obtain ⟨M₁, hM₁⟩ := Ideal.exists_maximal R
    have hnot_uniq : ¬ ∃! M : Ideal R, M.IsMaximal := fun hu ↦
      hnonloc (IsLocalRing.of_unique_max_ideal hu)
    have hex_ne : ∃ M₂ : Ideal R, M₂.IsMaximal ∧ M₂ ≠ M₁ := by
      by_contra h
      push Not at h
      exact hnot_uniq ⟨M₁, hM₁, h⟩
    obtain ⟨M₂, hM₂, hM₂₁⟩ := hex_ne
    have hnot_jac : ¬ M₁ ≤ Ring.jacobson R := fun hle ↦ by
      have hM₁₂ : M₁ ≤ M₂ := hle.trans (Ring.jacobson_le_of_isMaximal M₂)
      exact hM₂₁ (hM₁.eq_of_le hM₂.ne_top hM₁₂).symm
    exact ⟨⟨M₁, hM₁.ne_top, hnot_jac⟩⟩

/-- Every nontrivial non-local commutative ring has a nonempty comaximal ideal vertex set. -/
theorem nonempty_comaximalIdealVertices_of_not_isLocalRing {R : Type*} [CommRing R] [Nontrivial R]
    (hnonlocal : ¬ IsLocalRing R) : Nonempty (Ring.comaximalIdealVertices R) :=
  nonempty_comaximalIdealVertices_iff.mpr ⟨inferInstance, hnonlocal⟩

end Ring

namespace SimpleGraph

/-- The comaximal ideal graph `Γ(R)` on `Ring.comaximalIdealVertices R`, joining distinct
vertices `I ≠ J` whenever `I ⊔ J = ⊤`. -/
def comaximalIdealGraph (R : Type*) [CommRing R] :
    SimpleGraph (Ring.comaximalIdealVertices R) where
  Adj I J := I ≠ J ∧ I.1 ⊔ J.1 = ⊤
  symm := ⟨fun I J h ↦ ⟨h.1.symm, sup_comm J.1 I.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of adjacency in `SimpleGraph.comaximalIdealGraph`. -/
theorem comaximalIdealGraph_def (R : Type*) [CommRing R] (I J : Ring.comaximalIdealVertices R) :
    (comaximalIdealGraph R).Adj I J = (I ≠ J ∧ I.1 ⊔ J.1 = ⊤) := by
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.comaximalIdealGraph`. -/
@[simp, grind =]
theorem comaximalIdealGraph_adj {R : Type*} [CommRing R] {I J : Ring.comaximalIdealVertices R} :
    (comaximalIdealGraph R).Adj I J ↔ I ≠ J ∧ I.1 ⊔ J.1 = ⊤ := by
  rfl

/-- Adjacency in `SimpleGraph.comaximalIdealGraph` expressed via underlying ideals. -/
theorem comaximalIdealGraph_adj_iff_val_ne {R : Type*} [CommRing R]
    {I J : Ring.comaximalIdealVertices R} :
    (comaximalIdealGraph R).Adj I J ↔ I.1 ≠ J.1 ∧ I.1 ⊔ J.1 = ⊤ := by
  rw [comaximalIdealGraph_adj, ne_eq, Subtype.ext_iff]

end SimpleGraph

namespace RingEquiv

private lemma map_ringJacobson {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    (Ring.jacobson R).map (e : R →+* S) = Ring.jacobson S := by
  rw [← Ideal.jacobson_bot, Ideal.map_jacobson_of_bijective e.bijective, Ideal.map_bot,
    Ideal.jacobson_bot]

private lemma map_ideal_injective {R S : Type*} [CommSemiring R] [CommSemiring S] (e : R ≃+* S) :
    Function.Injective (Ideal.map (e : R →+* S)) :=
  e.idealComapOrderIso.symm.injective

/-- A ring isomorphism `e : R ≃+* S` preserves and reflects membership in
`Ring.comaximalIdealVertices`. -/
theorem mem_comaximalIdealVertices_map_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} :
    I.map (e : R →+* S) ∈ Ring.comaximalIdealVertices S ↔ I ∈ Ring.comaximalIdealVertices R := by
  simp only [Ring.mem_comaximalIdealVertices_iff]
  have htop : I.map (e : R →+* S) ≠ ⊤ ↔ I ≠ ⊤ := by
    rw [ne_eq, ne_eq, ← Ideal.map_top (e : R →+* S), (map_ideal_injective e).eq_iff]
  have hjac : I.map (e : R →+* S) ≤ Ring.jacobson S ↔ I ≤ Ring.jacobson R := by
    rw [← map_ringJacobson e]
    exact e.idealComapOrderIso.symm.le_iff_le
  rw [htop, hjac]

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism
`SimpleGraph.comaximalIdealGraph R ≃g SimpleGraph.comaximalIdealGraph S`. -/
def comaximalIdealGraphIso {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    SimpleGraph.comaximalIdealGraph R ≃g SimpleGraph.comaximalIdealGraph S where
  toFun I := ⟨I.1.map (e : R →+* S), (mem_comaximalIdealVertices_map_iff e).mpr I.2⟩
  invFun J := ⟨J.1.map (e.symm : S →+* R), (mem_comaximalIdealVertices_map_iff e.symm).mpr J.2⟩
  left_inv I := Subtype.ext (map_symm_map_ringEquiv e I.1)
  right_inv J := Subtype.ext (map_symm_map_ringEquiv e.symm J.1)
  map_rel_iff' {I J} := by
    change (SimpleGraph.comaximalIdealGraph S).Adj
      ⟨I.1.map (e : R →+* S), _⟩ ⟨J.1.map (e : R →+* S), _⟩ ↔ _
    rw [SimpleGraph.comaximalIdealGraph_adj_iff_val_ne,
      SimpleGraph.comaximalIdealGraph_adj_iff_val_ne, (map_ideal_injective e).ne_iff,
      ← Ideal.map_sup, ← Ideal.map_top (e : R →+* S), (map_ideal_injective e).eq_iff]

/-- Evaluation of `RingEquiv.comaximalIdealGraphIso`. -/
@[simp, grind =]
theorem comaximalIdealGraphIso_apply {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ring.comaximalIdealVertices R) :
    ((comaximalIdealGraphIso e I : Ring.comaximalIdealVertices S) : Ideal S) =
      I.1.map (e : R →+* S) := by
  rfl

/-- Inverse evaluation of `RingEquiv.comaximalIdealGraphIso`. -/
@[simp, grind =]
theorem comaximalIdealGraphIso_symm_apply {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (J : Ring.comaximalIdealVertices S) :
    (((comaximalIdealGraphIso e).symm J : Ring.comaximalIdealVertices R) : Ideal R) =
      J.1.map (e.symm : S →+* R) := by
  rfl

end RingEquiv

namespace SimpleGraph

/-- **Comaximal ideal distance bound**: any two vertices of
`SimpleGraph.comaximalIdealGraph R` lie at extended distance at most `3`. -/
theorem comaximalIdealGraph_edist_le_three (R : Type*) [CommRing R]
    (I J : Ring.comaximalIdealVertices R) :
    (comaximalIdealGraph R).edist I J ≤ 3 := by
  by_cases hIJ : I = J
  · subst hIJ; simp
  by_cases hsup : I.1 ⊔ J.1 = ⊤
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
      (comaximalIdealGraph_adj.mpr ⟨hIJ, hsup⟩)).le.trans (by norm_num)
  obtain ⟨M₁, hM₁, hM₁v, hM₁I, hIM₁⟩ :=
    Ring.exists_maximal_coprime_of_mem_comaximalIdealVertices I.2
  obtain ⟨M₂, hM₂, hM₂v, hM₂J, hJM₂⟩ :=
    Ring.exists_maximal_coprime_of_mem_comaximalIdealVertices J.2
  let x₁ : Ring.comaximalIdealVertices R := ⟨M₁, hM₁v⟩
  let x₂ : Ring.comaximalIdealVertices R := ⟨M₂, hM₂v⟩
  have hx₁I : I ≠ x₁ := fun h ↦ hM₁I (congrArg Subtype.val h).symm
  have hx₂J : x₂ ≠ J := fun h ↦ hM₂J (congrArg Subtype.val h)
  have hIx₁ : (comaximalIdealGraph R).Adj I x₁ := comaximalIdealGraph_adj.mpr ⟨hx₁I, hIM₁⟩
  have hx₂J_adj : (comaximalIdealGraph R).Adj x₂ J :=
    comaximalIdealGraph_adj.mpr ⟨hx₂J, sup_comm J.1 M₂ ▸ hJM₂⟩
  by_cases hM : M₁ = M₂
  · have hx_eq : x₁ = x₂ := Subtype.ext hM
    exact edist_le_three_of_adj_adj hIx₁ (hx_eq ▸ hx₂J_adj)
  · have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hM (congrArg Subtype.val h)
    have hM_top : M₁ ⊔ M₂ = ⊤ := hM₁.coprime_of_ne hM₂ hM
    let hw : (comaximalIdealGraph R).Walk I J :=
      .cons hIx₁ (.cons (comaximalIdealGraph_adj.mpr ⟨hx₁₂, hM_top⟩) (.cons hx₂J_adj .nil))
    exact hw.edist_le.trans (by dsimp [hw]; norm_cast)

/-- The comaximal ideal graph `SimpleGraph.comaximalIdealGraph R` is preconnected for every
commutative ring `R`. -/
theorem comaximalIdealGraph_preconnected (R : Type*) [CommRing R] :
    (comaximalIdealGraph R).Preconnected := fun I J ↦
  SimpleGraph.reachable_of_edist_ne_top <|
    ne_top_of_le_ne_top (by simp) (comaximalIdealGraph_edist_le_three R I J)

/-- For every nontrivial non-local commutative ring `R`,
`SimpleGraph.comaximalIdealGraph R` is connected. -/
theorem comaximalIdealGraph_connected {R : Type*} [CommRing R] [Nontrivial R]
    (hnonlocal : ¬ IsLocalRing R) :
    (comaximalIdealGraph R).Connected :=
  let _ : Nonempty (Ring.comaximalIdealVertices R) :=
    Ring.nonempty_comaximalIdealVertices_of_not_isLocalRing hnonlocal
  ⟨comaximalIdealGraph_preconnected R⟩

/-- Extended diameter bound `(SimpleGraph.comaximalIdealGraph R).ediam ≤ 3`. -/
theorem comaximalIdealGraph_ediam_le_three (R : Type*) [CommRing R] :
    (comaximalIdealGraph R).ediam ≤ 3 :=
  SimpleGraph.ediam_le_of_edist_le (comaximalIdealGraph_edist_le_three R)

/-- Diameter bound `(SimpleGraph.comaximalIdealGraph R).diam ≤ 3`. -/
theorem comaximalIdealGraph_diam_le_three (R : Type*) [CommRing R] :
    (comaximalIdealGraph R).diam ≤ 3 :=
  ENat.toNat_le_of_le_natCast (comaximalIdealGraph_ediam_le_three R)

end SimpleGraph

/-! ### 3. Sharp Twin-Class Independence for At Least Three Vertices -/

namespace SimpleGraph

private lemma sup_inf_eq_top_of_sup_eq_top {R : Type*} [CommSemiring R] {J I K : Ideal R}
    (hJI : J ⊔ I = ⊤) (hJK : J ⊔ K = ⊤) : J ⊔ (I ⊓ K) = ⊤ :=
  top_unique <| (Ideal.isCoprime_iff_sup_eq.mp
    ((Ideal.isCoprime_iff_sup_eq.mpr hJI).mul_right
      (Ideal.isCoprime_iff_sup_eq.mpr hJK))).symm.trans_le
    (sup_le_sup_left Ideal.mul_le_inf J)

private lemma isMaximal_of_isTrueTwin_comaximalIdealGraph {R : Type*} [CommRing R]
    {x y : Ring.comaximalIdealVertices R} (htw : (comaximalIdealGraph R).IsTrueTwin x y) :
    x.1.IsMaximal := by
  by_contra hnmax
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal x.1 x.2.1
  have hM_not_jac : ¬ M ≤ Ring.jacobson R := fun hle ↦ x.2.2 (hIM.trans hle)
  let w : Ring.comaximalIdealVertices R := ⟨M, hM.ne_top, hM_not_jac⟩
  have hwx : w ≠ x := fun h ↦ hnmax ((congrArg Subtype.val h) ▸ hM)
  have hwy : w ≠ y := fun h ↦ by
    have hMy : M = y.1 := congrArg Subtype.val h
    have hxy : x.1 ≤ y.1 := hMy ▸ hIM
    exact hM.ne_top (hMy.trans (by rw [← htw.adj.2, sup_eq_right.mpr hxy]))
  have hn_adj_x : ¬ (comaximalIdealGraph R).Adj x w := fun hadj ↦
    hM.ne_top (by simpa [w, sup_eq_right.mpr hIM] using hadj.2)
  have hn_adj_y : ¬ (comaximalIdealGraph R).Adj y w :=
    (htw.adj_iff hwx hwy).not.mp hn_adj_x
  have hJM_ne_top : y.1 ⊔ M ≠ ⊤ := fun htop ↦ hn_adj_y ⟨hwy.symm, htop⟩
  have hJM : y.1 ≤ M := le_sup_left.trans_eq (hM.eq_of_le hJM_ne_top le_sup_right).symm
  exact hM.ne_top (top_unique (htw.adj.2 ▸ sup_le hIM hJM))

private lemma not_isTrueTwin_comaximalIdealGraph_aux {R : Type*} [CommRing R]
    {x y : Ring.comaximalIdealVertices R} (htw : (comaximalIdealGraph R).IsTrueTwin x y)
    (hIx : x.1.IsMaximal) (hJy : y.1.IsMaximal)
    {K : Ideal R} (hKv : K ∈ Ring.comaximalIdealVertices R)
    (hKI : K ≠ x.1) (hnKJ : ¬ K ≤ y.1) : False := by
  let L : Ideal R := x.1 ⊓ K
  have hL_ne_top : L ≠ ⊤ := fun h ↦ hIx.ne_top (top_unique (h ▸ inf_le_left))
  have hL_not_jac : ¬ L ≤ Ring.jacobson R := fun hle ↦ by
    have hmul : x.1 * K ≤ y.1 :=
      (Ideal.mul_le_inf.trans hle).trans (Ring.jacobson_le_of_isMaximal y.1)
    rcases hJy.isPrime.mul_le.mp hmul with hIJ | hKJ'
    · exact htw.adj.ne (Subtype.ext (hIx.eq_of_le hJy.ne_top hIJ))
    · exact hnKJ hKJ'
  let w : Ring.comaximalIdealVertices R := ⟨L, hL_ne_top, hL_not_jac⟩
  have hwx : w ≠ x := fun h ↦
    have hxL : x.1 ≤ x.1 ⊓ K := (congrArg Subtype.val h).symm.le
    hKI (hIx.eq_of_le hKv.1 (le_inf_iff.mp hxL).2).symm
  have hwy : w ≠ y := fun h ↦
    htw.adj.ne (Subtype.ext (hJy.eq_of_le hIx.ne_top ((congrArg Subtype.val h) ▸ inf_le_left)).symm)
  have hn_adj_x : ¬ (comaximalIdealGraph R).Adj x w := fun hadj ↦ by
    have hsup : x.1 ⊔ L = x.1 := sup_eq_left.mpr inf_le_left
    exact hIx.ne_top (hsup.symm.trans hadj.2)
  have hJI : y.1 ⊔ x.1 = ⊤ := sup_comm x.1 y.1 ▸ htw.adj.2
  have hJK : y.1 ⊔ K = ⊤ :=
    (Ideal.isMaximal_def.mp hJy).2 _
      (lt_of_le_of_ne le_sup_left fun h ↦ hnKJ (le_sup_right.trans_eq h.symm))
  have hadj_y : (comaximalIdealGraph R).Adj y w :=
    comaximalIdealGraph_adj.mpr ⟨hwy.symm, sup_inf_eq_top_of_sup_eq_top hJI hJK⟩
  exact hn_adj_x ((htw.adj_iff hwx hwy).mpr hadj_y)

/-- Whenever `SimpleGraph.comaximalIdealGraph R` contains a third vertex `z ∉ {x, y}`,
`x` and `y` cannot be true twins. -/
theorem not_isTrueTwin_comaximalIdealGraph_of_exists_ne {R : Type*} [CommRing R]
    {x y z : Ring.comaximalIdealVertices R} (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ (comaximalIdealGraph R).IsTrueTwin x y := by
  intro htw
  -- Step 1: true twins in `Γ(R)` must be maximal ideals.
  have hIx : x.1.IsMaximal := isMaximal_of_isTrueTwin_comaximalIdealGraph htw
  have hJy : y.1.IsMaximal := isMaximal_of_isTrueTwin_comaximalIdealGraph htw.symm
  have hzx' : z.1 ≠ x.1 := fun h ↦ hzx (Subtype.ext h)
  -- Step 2: reduce to an ideal outside `y` distinct from `x`, using a maximal ideal if `z ≤ x`.
  by_cases hzI : z.1 ≤ x.1
  · have hn_adj_x : ¬ (comaximalIdealGraph R).Adj x z := fun hadj ↦
      hIx.ne_top (by simpa [sup_eq_left.mpr hzI] using hadj.2)
    have hn_adj_y : ¬ (comaximalIdealGraph R).Adj y z :=
      (htw.adj_iff hzx hzy).not.mp hn_adj_x
    have hzJ : z.1 ≤ y.1 := le_sup_right.trans_eq
      (hJy.eq_of_le (fun htop ↦ hn_adj_y ⟨hzy.symm, htop⟩) le_sup_left).symm
    have hnot_jac : ¬ z.1 ≤ sInf {M : Ideal R | M.IsMaximal} := by
      rw [← Ring.jacobson_eq_sInf_isMaximal]
      exact z.2.2
    simp only [le_sInf_iff, Set.mem_ofPred_eq, not_forall] at hnot_jac
    obtain ⟨M, hM, hnKM⟩ := hnot_jac
    have hM_not_jac : ¬ M ≤ Ring.jacobson R := fun hle ↦ by
      have hMI : M ≤ x.1 := hle.trans (Ring.jacobson_le_of_isMaximal x.1)
      exact hnKM (hzI.trans (hM.eq_of_le hIx.ne_top hMI).symm.le)
    have hMI : M ≠ x.1 := fun h ↦ hnKM (h ▸ hzI)
    have hnMJ : ¬ M ≤ y.1 := fun h ↦
      hnKM (hzJ.trans (hM.eq_of_le hJy.ne_top h).symm.le)
    exact not_isTrueTwin_comaximalIdealGraph_aux htw hIx hJy ⟨hM.ne_top, hM_not_jac⟩ hMI hnMJ
  · by_cases hzJ : z.1 ≤ y.1
    · have hn_adj_y : ¬ (comaximalIdealGraph R).Adj y z := fun hadj ↦
        hJy.ne_top (by simpa [sup_eq_left.mpr hzJ] using hadj.2)
      have hn_adj_x : ¬ (comaximalIdealGraph R).Adj x z :=
        (htw.adj_iff hzx hzy).not.mpr hn_adj_y
      have hzI' : z.1 ≤ x.1 := le_sup_right.trans_eq
        (hIx.eq_of_le (fun htop ↦ hn_adj_x ⟨hzx.symm, htop⟩) le_sup_left).symm
      exact hzI hzI'
    · exact not_isTrueTwin_comaximalIdealGraph_aux htw hIx hJy z.2 hzx' hzJ

/-- **Sharp no-true-twin theorem**: whenever
`3 ≤ Nat.card (Ring.comaximalIdealVertices R)`,
`SimpleGraph.comaximalIdealGraph R` has no true twins. -/
theorem not_isTrueTwin_comaximalIdealGraph_of_three_le {R : Type*} [CommRing R]
    (h3 : 3 ≤ Nat.card (Ring.comaximalIdealVertices R))
    (x y : Ring.comaximalIdealVertices R) :
    ¬ (comaximalIdealGraph R).IsTrueTwin x y := by
  classical
  have hfin : Finite (Ring.comaximalIdealVertices R) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (Ring.comaximalIdealVertices R) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at h3
  have hlt : ({x, y} : Finset (Ring.comaximalIdealVertices R)).card <
      (Finset.univ : Finset (Ring.comaximalIdealVertices R)).card :=
    Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega)
  obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
  exact not_isTrueTwin_comaximalIdealGraph_of_exists_ne hz_not.1 hz_not.2

/-- When `3 ≤ Nat.card (Ring.comaximalIdealVertices R)`, no twin pair in
`SimpleGraph.comaximalIdealGraph R` is adjacent. -/
theorem not_adj_of_areTwins_comaximalIdealGraph_of_three_le {R : Type*} [CommRing R]
    (h3 : 3 ≤ Nat.card (Ring.comaximalIdealVertices R))
    {x y : Ring.comaximalIdealVertices R} (htw : (comaximalIdealGraph R).AreTwins x y) :
    ¬ (comaximalIdealGraph R).Adj x y :=
  fun hadj ↦ not_isTrueTwin_comaximalIdealGraph_of_three_le h3 x y ⟨hadj, htw.2⟩

/-- When `3 ≤ Nat.card (Ring.comaximalIdealVertices R)`, twins in
`SimpleGraph.comaximalIdealGraph R` coincide with false twins. -/
theorem areTwins_iff_isFalseTwin_comaximalIdealGraph_of_three_le {R : Type*} [CommRing R]
    (h3 : 3 ≤ Nat.card (Ring.comaximalIdealVertices R))
    (x y : Ring.comaximalIdealVertices R) :
    (comaximalIdealGraph R).AreTwins x y ↔ (comaximalIdealGraph R).IsFalseTwin x y :=
  ⟨fun htw ↦ ⟨htw.ne, not_adj_of_areTwins_comaximalIdealGraph_of_three_le h3 htw, htw.2⟩,
    SimpleGraph.IsFalseTwin.areTwins⟩

/-- **Twin-class independence**: when `3 ≤ Nat.card (Ring.comaximalIdealVertices R)`,
every closed twin equivalence class `{v | v = u ∨ (comaximalIdealGraph R).AreTwins u v}` is an
independent set in `SimpleGraph.comaximalIdealGraph R`. -/
theorem comaximalIdealGraph_twinClass_isIndepSet_of_three_le {R : Type*} [CommRing R]
    (h3 : 3 ≤ Nat.card (Ring.comaximalIdealVertices R)) (u : Ring.comaximalIdealVertices R) :
    (comaximalIdealGraph R).IsIndepSet
      {v : Ring.comaximalIdealVertices R | v = u ∨ (comaximalIdealGraph R).AreTwins u v} := by
  intro a ha b hb hab
  rcases ha with rfl | hua
  · rcases hb with rfl | hub
    · exact (hab rfl).elim
    · exact not_adj_of_areTwins_comaximalIdealGraph_of_three_le h3 hub
  · rcases hb with rfl | hub
    · exact fun hadj ↦ not_adj_of_areTwins_comaximalIdealGraph_of_three_le h3 hua hadj.symm
    · have hna : ¬ (comaximalIdealGraph R).Adj u a :=
        not_adj_of_areTwins_comaximalIdealGraph_of_three_le h3 hua
      have hnb : ¬ (comaximalIdealGraph R).Adj u b :=
        not_adj_of_areTwins_comaximalIdealGraph_of_three_le h3 hub
      have hab_tw : (comaximalIdealGraph R).AreTwins a b := by
        refine ⟨hab, fun w hwa hwb ↦ ?_⟩
        by_cases hwu : w = u
        · subst hwu
          exact iff_of_false (fun hadj ↦ hna hadj.symm) (fun hadj ↦ hnb hadj.symm)
        · exact (hua.adj_iff hwu hwa).symm.trans (hub.adj_iff hwu hwb)
      exact not_adj_of_areTwins_comaximalIdealGraph_of_three_le h3 hab_tw

end SimpleGraph

/-! ### 4. Concrete Sharpness and Non-Vacuity Witnesses (`ZMod 6`, `ZMod 12`) -/

section ConcreteWitnesses

private lemma natCast_mem_span_natCast_iff {n d a : ℕ} [NeZero n] (hd : d ∣ n) :
    (a : ZMod n) ∈ Ideal.span ({(d : ZMod n)} : Set (ZMod n)) ↔ d ∣ a := by
  rw [← ZMod.ker_castHom_eq_span hd, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff]

private lemma zmod_span_ne_top_of_not_dvd_one {n a : ℕ} [NeZero n] (ha : a ∣ n)
    (ha1 : ¬ a ∣ 1) :
    Ideal.span ({(a : ZMod n)} : Set (ZMod n)) ≠ ⊤ := by
  intro htop
  have h1 : ((1 : ℕ) : ZMod n) ∈ Ideal.span ({(a : ZMod n)} : Set (ZMod n)) := by
    simpa using htop.symm ▸ Submodule.mem_top
  exact ha1 ((natCast_mem_span_natCast_iff ha).mp h1)

private lemma zmod_span_not_le_jacobson {n p a : ℕ} [NeZero n] (hp : p.Prime) (hpn : p ∣ n)
    (hpa : ¬ p ∣ a) :
    ¬ Ideal.span ({(a : ZMod n)} : Set (ZMod n)) ≤ Ring.jacobson (ZMod n) := by
  intro hle
  have hmax : (Ideal.span ({(p : ZMod n)} : Set (ZMod n))).IsMaximal :=
    ZMod.isMaximal_span_of_prime hp hpn
  have hmem : (a : ZMod n) ∈ Ideal.span ({(p : ZMod n)} : Set (ZMod n)) :=
    (hle.trans (Ring.jacobson_le_of_isMaximal _)) (Ideal.subset_span rfl)
  exact hpa ((natCast_mem_span_natCast_iff hpn).mp hmem)

private lemma zmod_span_ne_span_of_not_dvd {n a b : ℕ} [NeZero n] (hb : b ∣ n) (hba : ¬ b ∣ a) :
    Ideal.span ({(a : ZMod n)} : Set (ZMod n)) ≠ Ideal.span ({(b : ZMod n)} : Set (ZMod n)) := by
  intro h
  have hmem : (a : ZMod n) ∈ Ideal.span ({(b : ZMod n)} : Set (ZMod n)) := by
    rw [← h]
    exact Ideal.subset_span rfl
  exact hba ((natCast_mem_span_natCast_iff hb).mp hmem)

private lemma zmod_ideal_eq_span_dvd {n : ℕ} (hn : n ≠ 0) (I : Ideal (ZMod n)) :
    ∃ d : ℕ, d ∣ n ∧ I = Ideal.span ({(d : ZMod n)} : Set (ZMod n)) := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ (k : ZMod n) ∈ I :=
    ⟨n, Nat.pos_of_ne_zero hn, by rw [ZMod.natCast_self]; exact I.zero_mem⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ (d : ZMod n) ∈ I := Nat.find_spec hex
  have hd_min : ∀ m < d, 0 < m → (m : ZMod n) ∉ I :=
    fun m hm hm0 hmem ↦ Nat.find_min hex hm ⟨hm0, hmem⟩
  have hdn : d ∣ n := Ideal.dvd_of_natCast_mem_of_lt_not_mem hd.1 hd.2 hd_min
    (by rw [ZMod.natCast_self]; exact I.zero_mem)
  refine ⟨d, hdn, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd.2))⟩
  intro x hx
  have : NeZero n := ⟨hn⟩
  have hxval : ((x.val : ℕ) : ZMod n) ∈ I := by rwa [ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := Ideal.dvd_of_natCast_mem_of_lt_not_mem hd.1 hd.2 hd_min hxval
  rw [Ideal.mem_span_singleton]
  refine ⟨(q : ZMod n), ?_⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

private noncomputable def zmodSixV₂ : Ring.comaximalIdealVertices (ZMod 6) :=
  ⟨Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)),
    (ZMod.isMaximal_span_of_prime Nat.prime_two (by decide)).ne_top,
    zmod_span_not_le_jacobson Nat.prime_three (by decide) (by decide)⟩

private noncomputable def zmodSixV₃ : Ring.comaximalIdealVertices (ZMod 6) :=
  ⟨Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)),
    (ZMod.isMaximal_span_of_prime Nat.prime_three (by decide)).ne_top,
    zmod_span_not_le_jacobson Nat.prime_two (by decide) (by decide)⟩

private lemma zmodSix_eq_v₂_or_v₃ (x : Ring.comaximalIdealVertices (ZMod 6)) :
    x = zmodSixV₂ ∨ x = zmodSixV₃ := by
  obtain ⟨d, hdn, hx_eq⟩ := zmod_ideal_eq_span_dvd (by decide : (6 : ℕ) ≠ 0) x.1
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have hd_mem : d ∈ ({1, 2, 3, 6} : Finset ℕ) :=
    hdiv ▸ Nat.mem_divisors.mpr ⟨hdn, by decide⟩
  rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
  · exact absurd (by simpa using hx_eq) x.2.1
  · rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
    · exact Or.inl (Subtype.ext hx_eq)
    · rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
      · exact Or.inr (Subtype.ext hx_eq)
      · rw [Finset.mem_singleton] at hd_mem
        subst hd_mem
        exact absurd (hx_eq ▸ by
          rw [show ((6 : ℕ) : ZMod 6) = 0 by decide, Ideal.span_singleton_zero]
          exact bot_le) x.2.2

private lemma zmodSix_v₂_ne_v₃ : zmodSixV₂ ≠ zmodSixV₃ :=
  mt (congrArg Subtype.val)
    (zmod_span_ne_span_of_not_dvd (n := 6) (a := 2) (b := 3) (by decide) (by decide))

private lemma zmodSix_v₂_sup_v₃ : zmodSixV₂.1 ⊔ zmodSixV₃.1 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Submodule.mem_sup.mpr ⟨-(2 : ZMod 6), zmodSixV₂.1.neg_mem (Ideal.subset_span rfl),
    (3 : ZMod 6), Ideal.subset_span rfl, by decide⟩

private noncomputable def zmodSixFinTwoEquiv :
    Ring.comaximalIdealVertices (ZMod 6) ≃ Fin 2 where
  toFun x := if x = zmodSixV₂ then 0 else 1
  invFun i := if i = 0 then zmodSixV₂ else zmodSixV₃
  left_inv x := by
    rcases zmodSix_eq_v₂_or_v₃ x with rfl | rfl
    · simp
    · simp [zmodSix_v₂_ne_v₃.symm]
  right_inv i := by
    fin_cases i
    · exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    · exact ite_eq_right_iff.mpr fun h ↦ (zmodSix_v₂_ne_v₃.symm h).elim

namespace Ring

/-- The comaximal ideal vertex set of `ZMod 6` has cardinality `2`. -/
theorem card_comaximalIdealVertices_zmod_six :
    Nat.card (Ring.comaximalIdealVertices (ZMod 6)) = 2 := by
  rw [Nat.card_congr zmodSixFinTwoEquiv, Nat.card_fin]

end Ring

namespace SimpleGraph

/-- The comaximal ideal graph `SimpleGraph.comaximalIdealGraph (ZMod 6)` is isomorphic to
the complete graph `(⊤ : SimpleGraph (Fin 2))`. -/
noncomputable def comaximalIdealGraphZModSixIsoTop :
    comaximalIdealGraph (ZMod 6) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toEquiv := zmodSixFinTwoEquiv
  map_rel_iff' {x y} := by
    rcases zmodSix_eq_v₂_or_v₃ x with rfl | rfl <;>
      rcases zmodSix_eq_v₂_or_v₃ y with rfl | rfl
    · simp [zmodSixFinTwoEquiv]
    · simp [zmodSixFinTwoEquiv, zmodSix_v₂_ne_v₃, zmodSix_v₂_ne_v₃.symm, zmodSix_v₂_sup_v₃]
    · simp [zmodSixFinTwoEquiv, zmodSix_v₂_ne_v₃.symm, sup_comm, zmodSix_v₂_sup_v₃]
    · simp [zmodSixFinTwoEquiv, zmodSix_v₂_ne_v₃.symm]

/-- Sharpness witness (`|V| = 2`): `SimpleGraph.comaximalIdealGraph (ZMod 6)` contains a
true-twin pair. -/
theorem exists_isTrueTwin_comaximalIdealGraph_zmod_six :
    ∃ x y : Ring.comaximalIdealVertices (ZMod 6),
      (comaximalIdealGraph (ZMod 6)).IsTrueTwin x y := by
  let e := comaximalIdealGraphZModSixIsoTop
  refine ⟨e.symm 0, e.symm 1, ?_⟩
  rw [← e.isTrueTwin_iff, e.apply_symm_apply, e.apply_symm_apply,
    SimpleGraph.isTrueTwin_top_iff]
  decide

/-- `SimpleGraph.comaximalIdealGraph (ZMod 6)` admits a twin pair. -/
theorem hasTwinPair_comaximalIdealGraph_zmod_six :
    (comaximalIdealGraph (ZMod 6)).HasTwinPair := by
  obtain ⟨x, y, h⟩ := exists_isTrueTwin_comaximalIdealGraph_zmod_six
  exact ⟨x, y, h.areTwins⟩

end SimpleGraph

private noncomputable def zmodTwelveV₂ : Ring.comaximalIdealVertices (ZMod 12) :=
  ⟨Ideal.span ({(2 : ZMod 12)} : Set (ZMod 12)),
    (ZMod.isMaximal_span_of_prime Nat.prime_two (by decide)).ne_top,
    zmod_span_not_le_jacobson Nat.prime_three (by decide) (by decide)⟩

private noncomputable def zmodTwelveV₃ : Ring.comaximalIdealVertices (ZMod 12) :=
  ⟨Ideal.span ({(3 : ZMod 12)} : Set (ZMod 12)),
    (ZMod.isMaximal_span_of_prime Nat.prime_three (by decide)).ne_top,
    zmod_span_not_le_jacobson Nat.prime_two (by decide) (by decide)⟩

private noncomputable def zmodTwelveV₄ : Ring.comaximalIdealVertices (ZMod 12) :=
  ⟨Ideal.span ({(4 : ZMod 12)} : Set (ZMod 12)),
    zmod_span_ne_top_of_not_dvd_one (by decide) (by decide),
    zmod_span_not_le_jacobson Nat.prime_three (by decide) (by decide)⟩

private lemma zmodTwelve_span_six_le_jacobson :
    Ideal.span ({(6 : ZMod 12)} : Set (ZMod 12)) ≤ Ring.jacobson (ZMod 12) := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.span_le, Set.singleton_subset_iff,
    SetLike.mem_coe, Ideal.mem_sInf]
  intro M hM
  obtain ⟨p, hp, rfl⟩ :=
    ZMod.exists_prime_mem_primeFactors_of_isMaximal (by decide : (12 : ℕ) ≠ 0) hM
  have hp_div : p ∈ (12 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by decide⟩
  have hdiv : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  rw [hdiv] at hp_div
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  rcases Finset.mem_insert.mp hp_div with rfl | hp_div
  · exact absurd hp_prime (by decide)
  · rcases Finset.mem_insert.mp hp_div with rfl | hp_div
    · exact Ideal.mem_span_singleton.mpr ⟨3, by decide⟩
    · rcases Finset.mem_insert.mp hp_div with rfl | hp_div
      · exact Ideal.mem_span_singleton.mpr ⟨2, by decide⟩
      · rcases Finset.mem_insert.mp hp_div with rfl | hp_div
        · exact absurd hp_prime (by decide)
        · rcases Finset.mem_insert.mp hp_div with rfl | hp_div
          · exact absurd hp_prime (by decide)
          · rw [Finset.mem_singleton] at hp_div
            subst hp_div
            exact absurd hp_prime (by decide)

private lemma zmodTwelve_eq_v₂_v₃_v₄ (x : Ring.comaximalIdealVertices (ZMod 12)) :
    x = zmodTwelveV₂ ∨ x = zmodTwelveV₃ ∨ x = zmodTwelveV₄ := by
  obtain ⟨d, hdn, hx_eq⟩ := zmod_ideal_eq_span_dvd (by decide : (12 : ℕ) ≠ 0) x.1
  have hdiv : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  have hd_mem : d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) :=
    hdiv ▸ Nat.mem_divisors.mpr ⟨hdn, by decide⟩
  rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
  · exact absurd (by simpa using hx_eq) x.2.1
  · rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
    · exact Or.inl (Subtype.ext hx_eq)
    · rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
      · exact Or.inr (Or.inl (Subtype.ext hx_eq))
      · rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
        · exact Or.inr (Or.inr (Subtype.ext hx_eq))
        · rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem
          · exact absurd (by simpa [hx_eq] using zmodTwelve_span_six_le_jacobson) x.2.2
          · rw [Finset.mem_singleton] at hd_mem
            subst hd_mem
            exact absurd (hx_eq ▸ by
              rw [show ((12 : ℕ) : ZMod 12) = 0 by decide, Ideal.span_singleton_zero]
              exact bot_le) x.2.2

private lemma zmodTwelve_v₂_ne_v₃ : zmodTwelveV₂ ≠ zmodTwelveV₃ :=
  mt (congrArg Subtype.val)
    (zmod_span_ne_span_of_not_dvd (n := 12) (a := 2) (b := 3) (by decide) (by decide))

private lemma zmodTwelve_v₂_ne_v₄ : zmodTwelveV₂ ≠ zmodTwelveV₄ :=
  mt (congrArg Subtype.val)
    (zmod_span_ne_span_of_not_dvd (n := 12) (a := 2) (b := 4) (by decide) (by decide))

private lemma zmodTwelve_v₃_ne_v₄ : zmodTwelveV₃ ≠ zmodTwelveV₄ :=
  mt (congrArg Subtype.val)
    (zmod_span_ne_span_of_not_dvd (n := 12) (a := 3) (b := 4) (by decide) (by decide))

private noncomputable def zmodTwelveFinThreeEquiv :
    Ring.comaximalIdealVertices (ZMod 12) ≃ Fin 3 where
  toFun x := if x = zmodTwelveV₂ then 0 else if x = zmodTwelveV₃ then 1 else 2
  invFun i := match i with | 0 => zmodTwelveV₂ | 1 => zmodTwelveV₃ | 2 => zmodTwelveV₄
  left_inv x := by
    rcases zmodTwelve_eq_v₂_v₃_v₄ x with rfl | rfl | rfl
    · simp
    · simp [zmodTwelve_v₂_ne_v₃.symm]
    · simp [zmodTwelve_v₂_ne_v₄.symm, zmodTwelve_v₃_ne_v₄.symm]
  right_inv i := by
    fin_cases i
    · exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    · dsimp
      rw [ite_eq_right_iff.mpr (fun h ↦ (zmodTwelve_v₂_ne_v₃.symm h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · dsimp
      rw [ite_eq_right_iff.mpr (fun h ↦ (zmodTwelve_v₂_ne_v₄.symm h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (zmodTwelve_v₃_ne_v₄.symm h).elim)]

namespace Ring

/-- The comaximal ideal vertex set of `ZMod 12` has cardinality `3`. -/
theorem card_comaximalIdealVertices_zmod_twelve :
    Nat.card (Ring.comaximalIdealVertices (ZMod 12)) = 3 := by
  rw [Nat.card_congr zmodTwelveFinThreeEquiv, Nat.card_fin]

end Ring

namespace SimpleGraph

/-- In `SimpleGraph.comaximalIdealGraph (ZMod 12)`, no two vertices are true twins. -/
theorem not_isTrueTwin_comaximalIdealGraph_zmod_twelve
    (x y : Ring.comaximalIdealVertices (ZMod 12)) :
    ¬ (comaximalIdealGraph (ZMod 12)).IsTrueTwin x y :=
  not_isTrueTwin_comaximalIdealGraph_of_three_le
    (Ring.card_comaximalIdealVertices_zmod_twelve.ge) x y

/-- Every closed twin class of `SimpleGraph.comaximalIdealGraph (ZMod 12)` is an
independent set. -/
theorem comaximalIdealGraph_zmod_twelve_twinClass_isIndepSet
    (u : Ring.comaximalIdealVertices (ZMod 12)) :
    (comaximalIdealGraph (ZMod 12)).IsIndepSet
      {v : Ring.comaximalIdealVertices (ZMod 12) |
        v = u ∨ (comaximalIdealGraph (ZMod 12)).AreTwins u v} :=
  comaximalIdealGraph_twinClass_isIndepSet_of_three_le
    (Ring.card_comaximalIdealVertices_zmod_twelve.ge) u

/-- Sharpness witness (`|V| = 3`): `SimpleGraph.comaximalIdealGraph (ZMod 12)` contains
a false-twin pair (`(2)` and `(4)`). -/
theorem exists_isFalseTwin_comaximalIdealGraph_zmod_twelve :
    ∃ x y : Ring.comaximalIdealVertices (ZMod 12),
      (comaximalIdealGraph (ZMod 12)).IsFalseTwin x y := by
  refine ⟨zmodTwelveV₂, zmodTwelveV₄, zmodTwelve_v₂_ne_v₄, ?_, ?_⟩
  · intro hadj
    have h42 : zmodTwelveV₄.1 ≤ zmodTwelveV₂.1 := Ideal.span_le.mpr (by
      rw [Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton.mpr ⟨2, by decide⟩)
    have htop : zmodTwelveV₂.1 = ⊤ := (sup_eq_left.mpr h42) ▸ hadj.2
    exact zmodTwelveV₂.2.1 htop
  · intro w hw₂ hw₄
    rcases zmodTwelve_eq_v₂_v₃_v₄ w with rfl | rfl | rfl
    · exact (hw₂ rfl).elim
    · have h23 : zmodTwelveV₂.1 ⊔ zmodTwelveV₃.1 = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact Submodule.mem_sup.mpr ⟨-(2 : ZMod 12), zmodTwelveV₂.1.neg_mem (Ideal.subset_span rfl),
          (3 : ZMod 12), Ideal.subset_span rfl, by decide⟩
      have h43 : zmodTwelveV₄.1 ⊔ zmodTwelveV₃.1 = ⊤ := by
        rw [Ideal.eq_top_iff_one]
        exact Submodule.mem_sup.mpr ⟨(4 : ZMod 12), Ideal.subset_span rfl,
          -(3 : ZMod 12), zmodTwelveV₃.1.neg_mem (Ideal.subset_span rfl), by decide⟩
      exact ⟨fun _ ↦ ⟨zmodTwelve_v₃_ne_v₄.symm, h43⟩, fun _ ↦ ⟨zmodTwelve_v₂_ne_v₃, h23⟩⟩
    · exact (hw₄ rfl).elim

/-- Non-vacuity witness: `SimpleGraph.idealZeroDivisorGraph (ZMod 6) ⊥` is nonempty and
connected. -/
theorem idealZeroDivisorGraph_zmod_six_connected :
    (idealZeroDivisorGraph (ZMod 6) ⊥).Connected := by
  have h2 : (2 : ZMod 6) ∈ Ring.idealZeroDivisors (⊥ : Ideal (ZMod 6)) :=
    ⟨Ideal.mem_bot.not.mpr (by decide), 3, Ideal.mem_bot.not.mpr (by decide),
      Ideal.mem_bot.mpr (by decide)⟩
  have : Nonempty (Ring.idealZeroDivisors (⊥ : Ideal (ZMod 6))) := ⟨⟨2, h2⟩⟩
  exact idealZeroDivisorGraph_connected (ZMod 6) ⊥

end SimpleGraph

end ConcreteWitnesses

end
