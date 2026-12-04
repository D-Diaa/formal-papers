module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.RingTheory.StanleyReisner.CohenMacaulayGraph
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.Basic

import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions

/-!
# Localization of Graph Edge Rings at Vertex Variables and Closed-Neighborhood Permanence

Over a commutative ring `R` and an arbitrary vertex type `V`, this module constructs the canonical
`R`-algebra isomorphism between the localization `Localization.Away (G.edgeRingVar R t)` of the edge
ring `G.EdgeRing R` at a vertex variable `G.edgeRingVar R t` and the Laurent polynomial ring over
the edge ring of `G.induce (G.closedNeighborSet t)ᶜ`:
`SimpleGraph.edgeRingAwayAlgEquivLaurent`.

From this isomorphism and localization permanence of Cohen–Macaulay rings together with
Laurent-polynomial permanence, we deduce that `G.IsCohenMacaulayGraph k` over any field `k` is
preserved under deleting the closed neighborhood `G.closedNeighborSet t` of a vertex `t` and, by
induction, under deleting `G.setClosedNeighborSet S` for any finite independent set `S`.

## Main declarations

- `SimpleGraph.edgeRingAwayAlgEquivLaurent`,
  `SimpleGraph.edgeRingAwayAlgEquivLaurent_algebraMap_self`,
  `SimpleGraph.edgeRingAwayAlgEquivLaurent_algebraMap_compl`,
  `SimpleGraph.edgeRingAwayAlgEquivLaurent_algebraMap_adj`: localization-to-Laurent isomorphism and
  evaluation formulas on vertex variables.
- `SimpleGraph.IsCohenMacaulayGraph.induce_compl_closedNeighborSet`,
  `SimpleGraph.IsCohenMacaulayGraph.induce_compl_setClosedNeighborSet`: preservation of
  Cohen–Macaulayness under deleting closed neighborhoods of vertices and finite independent sets.
- `SimpleGraph.isCohenMacaulayGraph_induce_compl_closedNeighborSet_top_fin_three_rat`: concrete
  non-vacuity witness on `⊤ : SimpleGraph (Fin 3)` over `ℚ`.
-/

public section

namespace SimpleGraph

section LocalizationPermanence

universe u v
variable {V : Type u}

private noncomputable def edgeRingToLaurentBaseMap (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    MvPolynomial V R →ₐ[R]
      LaurentPolynomial ((G.induce (G.closedNeighborSet t)ᶜ).EdgeRing R) := by
  classical
  exact MvPolynomial.aeval fun v ↦
    if v = t then LaurentPolynomial.T 1
    else if hv : v ∈ (G.closedNeighborSet t)ᶜ then
      LaurentPolynomial.C ((G.induce (G.closedNeighborSet t)ᶜ).edgeRingVar R ⟨v, hv⟩)
    else 0

private lemma edgeRingToLaurentBaseMap_mem_edgeIdeal (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    ∀ a : MvPolynomial V R, a ∈ G.edgeIdeal R → edgeRingToLaurentBaseMap R G t a = 0 := by
  classical
  let U : Set V := (G.closedNeighborSet t)ᶜ
  have hle : G.edgeIdeal R ≤ RingHom.ker (edgeRingToLaurentBaseMap R G t).toRingHom := by
    rw [edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, hadj, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_mul, edgeRingToLaurentBaseMap, MvPolynomial.aeval_X]
    by_cases hut : u = t
    · subst hut
      have hvt : v ≠ u := hadj.ne'
      have hvU : v ∉ U := fun hvU ↦ hvU ((G.mem_closedNeighborSet u v).mpr (Or.inr hadj))
      simp [hvt, hvU, U]
    · by_cases hvt : v = t
      · subst hvt
        have huU : u ∉ U := fun huU ↦ huU ((G.mem_closedNeighborSet v u).mpr (Or.inr hadj.symm))
        simp [hut, huU, U]
      · by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
        · simp only [hut, ↓reduceIte, huU, ↓reduceDIte, hvt, hvU, U]
          have hmem : MvPolynomial.X (⟨u, huU⟩ : ↥U) * MvPolynomial.X ⟨v, hvU⟩ ∈
              (G.induce U).edgeIdeal R :=
            (G.induce U).mul_X_mem_edgeIdeal_of_adj R hadj
          have h0 : (G.induce U).edgeRingVar R ⟨u, huU⟩ *
              (G.induce U).edgeRingVar R ⟨v, hvU⟩ = 0 := by
            rw [edgeRingVar_def, edgeRingVar_def, edgeRingMk_def, ← map_mul,
              Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact hmem
          rw [← map_mul, h0, map_zero]
        · simp [hut, huU, hvt, hvU, U]
        · simp [hut, huU, hvt, hvU, U]
        · simp [hut, huU, hvt, hvU, U]
  exact fun a ha ↦ RingHom.mem_ker.mp (hle ha)

private noncomputable def edgeRingToLaurentAlgHom (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    G.EdgeRing R →ₐ[R] LaurentPolynomial ((G.induce (G.closedNeighborSet t)ᶜ).EdgeRing R) :=
  Ideal.Quotient.liftₐ (G.edgeIdeal R) (edgeRingToLaurentBaseMap R G t)
    (edgeRingToLaurentBaseMap_mem_edgeIdeal R G t)

private lemma edgeRingToLaurentAlgHom_var (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t v : V) :
    edgeRingToLaurentAlgHom R G t (G.edgeRingVar R v) =
      edgeRingToLaurentBaseMap R G t (MvPolynomial.X v) := by
  conv_lhs => arg 2; rw [edgeRingVar_def, edgeRingMk_def]
  unfold edgeRingToLaurentAlgHom
  have h := AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (G.edgeIdeal R) (edgeRingToLaurentBaseMap R G t)
      (edgeRingToLaurentBaseMap_mem_edgeIdeal R G t))
    (MvPolynomial.X v)
  simpa only [AlgHom.comp_apply] using h

private lemma edgeRingToLaurentAlgHom_var_self (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    edgeRingToLaurentAlgHom R G t (G.edgeRingVar R t) = LaurentPolynomial.T 1 := by
  classical
  rw [edgeRingToLaurentAlgHom_var]
  simp [edgeRingToLaurentBaseMap]

private lemma edgeRingToLaurentAlgHom_var_mem (R : Type v) [CommRing R]
    (G : SimpleGraph V) {t v : V} (hv : v ∈ (G.closedNeighborSet t)ᶜ) :
    edgeRingToLaurentAlgHom R G t (G.edgeRingVar R v) =
      LaurentPolynomial.C ((G.induce (G.closedNeighborSet t)ᶜ).edgeRingVar R ⟨v, hv⟩) := by
  classical
  have hvt : v ≠ t := fun h ↦ hv ((G.mem_closedNeighborSet t v).mpr (Or.inl h))
  have hnadj : ¬ G.Adj t v := fun hadj ↦ hv ((G.mem_closedNeighborSet t v).mpr (Or.inr hadj))
  rw [edgeRingToLaurentAlgHom_var]
  simp [edgeRingToLaurentBaseMap, hvt, hnadj]

private lemma edgeRingToLaurentAlgHom_var_adj (R : Type v) [CommRing R]
    (G : SimpleGraph V) {t v : V} (hadj : G.Adj t v) :
    edgeRingToLaurentAlgHom R G t (G.edgeRingVar R v) = 0 := by
  classical
  have hvt : v ≠ t := hadj.ne'
  rw [edgeRingToLaurentAlgHom_var]
  simp [edgeRingToLaurentBaseMap, hvt, hadj]

private noncomputable def edgeRingAwayToLaurent (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    Localization.Away (G.edgeRingVar R t) →ₐ[R]
      LaurentPolynomial ((G.induce (G.closedNeighborSet t)ᶜ).EdgeRing R) :=
  IsLocalization.Away.liftAlgHom (G.edgeRingVar R t) (by
    rw [edgeRingToLaurentAlgHom_var_self]
    exact LaurentPolynomial.isUnit_T 1)

private lemma edgeRingAwayToLaurent_algebraMap (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) (x : G.EdgeRing R) :
    edgeRingAwayToLaurent R G t
      (algebraMap (G.EdgeRing R) (Localization.Away (G.edgeRingVar R t)) x) =
      edgeRingToLaurentAlgHom R G t x := by
  dsimp [edgeRingAwayToLaurent]
  erw [IsLocalization.Away.lift_eq]
  rfl

private noncomputable def laurentBaseToAwayMap (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    MvPolynomial ↥(G.closedNeighborSet t)ᶜ R →ₐ[R]
      Localization.Away (G.edgeRingVar R t) :=
  MvPolynomial.aeval fun u ↦
    algebraMap (G.EdgeRing R) (Localization.Away (G.edgeRingVar R t)) (G.edgeRingVar R u.1)

private lemma laurentBaseToAwayMap_mem_edgeIdeal (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    ∀ a : MvPolynomial ↥(G.closedNeighborSet t)ᶜ R,
      a ∈ (G.induce (G.closedNeighborSet t)ᶜ).edgeIdeal R → laurentBaseToAwayMap R G t a = 0 := by
  let U : Set V := (G.closedNeighborSet t)ᶜ
  have hle : (G.induce U).edgeIdeal R ≤ RingHom.ker (laurentBaseToAwayMap R G t).toRingHom := by
    rw [edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, hadj, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      laurentBaseToAwayMap]
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← map_mul]
    have h0 : G.edgeRingVar R u.1 * G.edgeRingVar R v.1 = 0 := by
      rw [edgeRingVar_def, edgeRingVar_def, edgeRingMk_def, ← map_mul,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact G.mul_X_mem_edgeIdeal_of_adj R hadj
    rw [h0, map_zero]
  exact fun a ha ↦ RingHom.mem_ker.mp (hle ha)

private noncomputable def laurentBaseToAway (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    (G.induce (G.closedNeighborSet t)ᶜ).EdgeRing R →ₐ[R]
      Localization.Away (G.edgeRingVar R t) :=
  Ideal.Quotient.liftₐ ((G.induce (G.closedNeighborSet t)ᶜ).edgeIdeal R)
    (laurentBaseToAwayMap R G t) (laurentBaseToAwayMap_mem_edgeIdeal R G t)

private lemma laurentBaseToAway_var (R : Type v) [CommRing R]
    (G : SimpleGraph V) {t v : V} (hv : v ∈ (G.closedNeighborSet t)ᶜ) :
    laurentBaseToAway R G t ((G.induce (G.closedNeighborSet t)ᶜ).edgeRingVar R ⟨v, hv⟩) =
      algebraMap (G.EdgeRing R) (Localization.Away (G.edgeRingVar R t)) (G.edgeRingVar R v) := by
  conv_lhs => arg 2; rw [edgeRingVar_def, edgeRingMk_def]
  unfold laurentBaseToAway
  have h := AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp ((G.induce _).edgeIdeal R) (laurentBaseToAwayMap R G t)
      (laurentBaseToAwayMap_mem_edgeIdeal R G t))
    (MvPolynomial.X ⟨v, hv⟩)
  simp only [AlgHom.comp_apply] at h
  rw [h]
  simp [laurentBaseToAwayMap]

private noncomputable def laurentToAwayRingHom (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    LaurentPolynomial ((G.induce (G.closedNeighborSet t)ᶜ).EdgeRing R) →+*
      Localization.Away (G.edgeRingVar R t) :=
  LaurentPolynomial.eval₂ (laurentBaseToAway R G t).toRingHom
    (IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (G.edgeRingVar R t)) (G.edgeRingVar R t)).unit

private lemma laurentToAwayRingHom_C (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) (a : (G.induce (G.closedNeighborSet t)ᶜ).EdgeRing R) :
    laurentToAwayRingHom R G t (LaurentPolynomial.C a) = laurentBaseToAway R G t a := by
  dsimp [laurentToAwayRingHom]
  rw [LaurentPolynomial.eval₂_C]
  rfl

private lemma laurentToAwayRingHom_T (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) (n : ℤ) :
    laurentToAwayRingHom R G t (LaurentPolynomial.T n) =
      (((IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (G.edgeRingVar R t)) (G.edgeRingVar R t)).unit ^ n :
          (Localization.Away (G.edgeRingVar R t))ˣ) :
        Localization.Away (G.edgeRingVar R t)) := by
  dsimp [laurentToAwayRingHom]
  rw [LaurentPolynomial.eval₂_T]

/-- Canonical `R`-algebra isomorphism between the localization of `G.EdgeRing R` away from the
vertex coordinate `G.edgeRingVar R t` and the Laurent polynomial ring over the edge ring of
`G.induce (G.closedNeighborSet t)ᶜ`. -/
noncomputable def edgeRingAwayAlgEquivLaurent (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    Localization.Away (G.edgeRingVar R t) ≃ₐ[R]
      LaurentPolynomial ((G.induce (G.closedNeighborSet t)ᶜ).EdgeRing R) := by
  let U : Set V := (G.closedNeighborSet t)ᶜ
  let A := (G.induce U).EdgeRing R
  let L := LaurentPolynomial A
  let S := Localization.Away (G.edgeRingVar R t)
  let toFun : S →ₐ[R] L := edgeRingAwayToLaurent R G t
  let invFun : L →+* S := laurentToAwayRingHom R G t
  have hleft : ∀ s : S, invFun (toFun s) = s := by
    have hcomp : (invFun.comp toFun.toRingHom).comp (algebraMap (G.EdgeRing R) S) =
        algebraMap (G.EdgeRing R) S := by
      apply RingHom.ext
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction p using MvPolynomial.induction_on with
      | C r =>
        have hq : Ideal.Quotient.mk (G.edgeIdeal R) (MvPolynomial.C r) =
            algebraMap R (G.EdgeRing R) r := rfl
        rw [hq, RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, ← IsScalarTower.algebraMap_apply R (G.EdgeRing R) S, toFun.commutes r]
        change invFun (LaurentPolynomial.C (algebraMap R A r)) = algebraMap R S r
        rw [laurentToAwayRingHom_C, (laurentBaseToAway R G t).commutes r]
      | add p q hp hq =>
        simp only [map_add, RingHom.comp_apply] at hp hq ⊢
        rw [hp, hq]
      | mul_X p v hp =>
        simp only [map_mul, RingHom.comp_apply] at hp ⊢
        rw [hp]
        congr 1
        rw [← Ideal.Quotient.mkₐ_eq_mk R, ← edgeRingMk_def, ← edgeRingVar_def]
        change invFun (toFun (algebraMap (G.EdgeRing R) S (G.edgeRingVar R v))) =
          algebraMap (G.EdgeRing R) S (G.edgeRingVar R v)
        dsimp [toFun]
        rw [edgeRingAwayToLaurent_algebraMap]
        by_cases hvt : v = t
        · subst hvt
          rw [edgeRingToLaurentAlgHom_var_self, laurentToAwayRingHom_T, zpow_one]
          rfl
        · by_cases hvU : v ∈ U
          · rw [edgeRingToLaurentAlgHom_var_mem R G hvU, laurentToAwayRingHom_C,
              laurentBaseToAway_var R G hvU]
          · have hadj : G.Adj t v := by
              have hcl : v ∈ G.closedNeighborSet t := by
                by_contra hnot; exact hvU hnot
              exact (G.mem_closedNeighborSet t v).mp hcl |>.resolve_left hvt
            rw [edgeRingToLaurentAlgHom_var_adj R G hadj, map_zero]
            have h0 : G.edgeRingVar R t * G.edgeRingVar R v = 0 := by
              rw [edgeRingVar_def, edgeRingVar_def, edgeRingMk_def, ← map_mul,
                Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
              exact G.mul_X_mem_edgeIdeal_of_adj R hadj
            have hmul0 : algebraMap (G.EdgeRing R) S (G.edgeRingVar R t) *
                algebraMap (G.EdgeRing R) S (G.edgeRingVar R v) = 0 := by
              rw [← map_mul, h0, map_zero]
            exact ((IsLocalization.Away.algebraMap_isUnit (S := S)
              (G.edgeRingVar R t)).mul_right_eq_zero.mp hmul0).symm
    have hcomp_id : invFun.comp toFun.toRingHom = RingHom.id S :=
      IsLocalization.ringHom_ext (Submonoid.powers (G.edgeRingVar R t))
        (by simpa [RingHom.id_comp] using hcomp)
    exact fun s ↦ RingHom.congr_fun hcomp_id s
  have hright : ∀ l : L, toFun (invFun l) = l := by
    intro l
    induction l using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T n a =>
      have hC : toFun (invFun (LaurentPolynomial.C a)) = LaurentPolynomial.C a := by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        induction p using MvPolynomial.induction_on with
        | C r =>
          have hq : Ideal.Quotient.mk ((G.induce U).edgeIdeal R) (MvPolynomial.C r) =
              algebraMap R A r := rfl
          rw [hq]
          change toFun (laurentToAwayRingHom R G t (LaurentPolynomial.C (algebraMap R A r))) =
            LaurentPolynomial.C (algebraMap R A r)
          rw [laurentToAwayRingHom_C, (laurentBaseToAway R G t).commutes r, toFun.commutes r,
            LaurentPolynomial.algebraMap_apply]
        | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
        | mul_X p u hp =>
          simp only [map_mul] at hp ⊢
          rw [hp]
          congr 1
          rw [← Ideal.Quotient.mkₐ_eq_mk R, ← edgeRingMk_def, ← edgeRingVar_def]
          change toFun (laurentToAwayRingHom R G t
            (LaurentPolynomial.C ((G.induce U).edgeRingVar R u))) =
            LaurentPolynomial.C ((G.induce U).edgeRingVar R u)
          rw [laurentToAwayRingHom_C, laurentBaseToAway_var R G u.2]
          dsimp [toFun]
          rw [edgeRingAwayToLaurent_algebraMap, edgeRingToLaurentAlgHom_var_mem R G u.2]
      have hT : toFun (invFun (LaurentPolynomial.T n)) = LaurentPolynomial.T n := by
        rw [laurentToAwayRingHom_T]
        let ut : Sˣ := (IsLocalization.Away.algebraMap_isUnit (S := S) (G.edgeRingVar R t)).unit
        let fM : S →* L := toFun.toMonoidHom
        let uL : Lˣ := Units.map fM ut
        let u1 : Lˣ := (LaurentPolynomial.isUnit_T (R := A) 1).unit
        have hu1 : (uL : L) = LaurentPolynomial.T 1 := by
          change toFun (algebraMap (G.EdgeRing R) S (G.edgeRingVar R t)) =
            LaurentPolynomial.T 1
          dsimp [toFun]
          rw [edgeRingAwayToLaurent_algebraMap, edgeRingToLaurentAlgHom_var_self]
        have hu_eq : uL = u1 := Units.ext hu1
        have hu1_coe : (u1 : L) = LaurentPolynomial.T 1 := rfl
        have hu1_inv : ((u1⁻¹ : Lˣ) : L) = LaurentPolynomial.T (-1) := by
          apply (LaurentPolynomial.isUnit_T (R := A) 1).mul_left_cancel
          change (u1 : L) * ((u1⁻¹ : Lˣ) : L) = LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ← LaurentPolynomial.T_add,
            add_neg_cancel, LaurentPolynomial.T_zero]
        have hstep : ∀ k : ℤ, ((u1 ^ k : Lˣ) : L) = LaurentPolynomial.T k := by
          intro k
          refine Int.induction_on k ?_ (fun m hm ↦ ?_) (fun m hm ↦ ?_)
          · simp
          · rw [zpow_add, Units.val_mul, hm, zpow_one, hu1_coe, ← LaurentPolynomial.T_add]
          · rw [zpow_sub, Units.val_mul, hm, zpow_one, hu1_inv,
              ← LaurentPolynomial.T_add, sub_eq_add_neg]
        change fM ((ut ^ n : Sˣ) : S) = LaurentPolynomial.T n
        rw [← Units.coe_map fM (ut ^ n), map_zpow]
        change (uL ^ n : Lˣ).1 = LaurentPolynomial.T n
        rw [hu_eq]
        exact hstep n
      rw [map_mul invFun, map_mul toFun, hC, hT]
  exact AlgEquiv.ofAlgHom toFun
    { toRingHom := invFun
      commutes' := fun r ↦ by
        have hrL : algebraMap R L r =
            LaurentPolynomial.C (algebraMap R A r) := LaurentPolynomial.algebraMap_apply r
        rw [hrL]
        change laurentToAwayRingHom R G t (LaurentPolynomial.C (algebraMap R A r)) =
          algebraMap R S r
        rw [laurentToAwayRingHom_C, (laurentBaseToAway R G t).commutes r] }
    (AlgHom.ext hright) (AlgHom.ext hleft)

/-- Evaluating `SimpleGraph.edgeRingAwayAlgEquivLaurent` on the localized vertex variable `t`
returns `LaurentPolynomial.T 1`. -/
@[simp]
theorem edgeRingAwayAlgEquivLaurent_algebraMap_self (R : Type v) [CommRing R]
    (G : SimpleGraph V) (t : V) :
    edgeRingAwayAlgEquivLaurent R G t
      (algebraMap (G.EdgeRing R) (Localization.Away (G.edgeRingVar R t)) (G.edgeRingVar R t)) =
      LaurentPolynomial.T 1 := by
  change edgeRingAwayToLaurent R G t _ = _
  rw [edgeRingAwayToLaurent_algebraMap, edgeRingToLaurentAlgHom_var_self]

/-- Evaluating `SimpleGraph.edgeRingAwayAlgEquivLaurent` on a vertex variable outside
`G.closedNeighborSet t` returns the corresponding constant Laurent polynomial. -/
@[simp]
theorem edgeRingAwayAlgEquivLaurent_algebraMap_compl (R : Type v) [CommRing R]
    (G : SimpleGraph V) {t v : V} (hv : v ∈ (G.closedNeighborSet t)ᶜ) :
    edgeRingAwayAlgEquivLaurent R G t
      (algebraMap (G.EdgeRing R) (Localization.Away (G.edgeRingVar R t)) (G.edgeRingVar R v)) =
      LaurentPolynomial.C ((G.induce (G.closedNeighborSet t)ᶜ).edgeRingVar R ⟨v, hv⟩) := by
  change edgeRingAwayToLaurent R G t _ = _
  rw [edgeRingAwayToLaurent_algebraMap, edgeRingToLaurentAlgHom_var_mem R G hv]

/-- Evaluating `SimpleGraph.edgeRingAwayAlgEquivLaurent` on a neighbor `v` of `t` yields `0`. -/
@[simp]
theorem edgeRingAwayAlgEquivLaurent_algebraMap_adj (R : Type v) [CommRing R]
    (G : SimpleGraph V) {t v : V} (hadj : G.Adj t v) :
    edgeRingAwayAlgEquivLaurent R G t
      (algebraMap (G.EdgeRing R) (Localization.Away (G.edgeRingVar R t)) (G.edgeRingVar R v)) =
      0 := by
  change edgeRingAwayToLaurent R G t _ = _
  rw [edgeRingAwayToLaurent_algebraMap, edgeRingToLaurentAlgHom_var_adj R G hadj]

/-- **Closed-neighborhood deletion permanence**: if `G` is Cohen–Macaulay over a field `k`, then
for every vertex `t : V`, `G.induce (G.closedNeighborSet t)ᶜ` is Cohen–Macaulay over `k`. -/
theorem IsCohenMacaulayGraph.induce_compl_closedNeighborSet {k : Type v} [Field k]
    {G : SimpleGraph V} (hG : G.IsCohenMacaulayGraph k) (t : V) :
    (G.induce (G.closedNeighborSet t)ᶜ).IsCohenMacaulayGraph k := by
  rw [isCohenMacaulayGraph_iff] at hG ⊢
  have : TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) := hG
  have : TauCeti.Ring.IsCohenMacaulay (Localization.Away (G.edgeRingVar k t)) :=
    TauCeti.Ring.IsCohenMacaulay.localization (Submonoid.powers (G.edgeRingVar k t))
  have hL : TauCeti.Ring.IsCohenMacaulay
      (LaurentPolynomial ((G.induce (G.closedNeighborSet t)ᶜ).EdgeRing k)) :=
    (edgeRingAwayAlgEquivLaurent k G t).toRingEquiv.isCohenMacaulay
  exact LaurentPolynomial.isCohenMacaulay_iff.mp hL

private lemma isCohenMacaulayGraph_induce_compl_finsetClosedNeighborSet {k : Type v} [Field k] :
    ∀ (S : Finset V) {G : SimpleGraph V},
      G.IsCohenMacaulayGraph k → G.IsIndepSet (S : Set V) →
      (G.induce (G.setClosedNeighborSet (S : Set V))ᶜ).IsCohenMacaulayGraph k := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro G hG _
    let e : G ≃g G.induce (G.setClosedNeighborSet ((∅ : Finset V) : Set V))ᶜ :=
      { toFun := fun v ↦ ⟨v, by simp⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.isCohenMacaulayGraph_iff k e).mp hG
  | insert v T hvT ih =>
    intro G hG hS
    have hT : G.IsIndepSet (T : Set V) :=
      hS.mono (by simp [Finset.coe_insert, Set.subset_insert])
    have hIH := ih hG hT
    let H := G.induce (G.setClosedNeighborSet (T : Set V))ᶜ
    have hv_not : v ∈ (G.setClosedNeighborSet (T : Set V))ᶜ := by
      rw [Set.mem_compl_iff, G.mem_setClosedNeighborSet]
      rintro (hv_in | ⟨w, hwT, hwv⟩)
      · exact hvT (Finset.mem_coe.mp hv_in)
      · have hv_mem : v ∈ ((insert v T : Finset V) : Set V) := by simp
        have hw_mem : w ∈ ((insert v T : Finset V) : Set V) := by
          simp [Finset.mem_coe.mp hwT]
        exact hS hw_mem hv_mem hwv.ne hwv
    let v' : ↥(G.setClosedNeighborSet (T : Set V))ᶜ := ⟨v, hv_not⟩
    have hHcm := hIH.induce_compl_closedNeighborSet v'
    have hset_eq : ∀ u : V, u ∈ (G.setClosedNeighborSet ((insert v T : Finset V) : Set V))ᶜ ↔
        ∃ hu : u ∈ (G.setClosedNeighborSet (T : Set V))ᶜ,
          ⟨u, hu⟩ ∈ (H.closedNeighborSet v')ᶜ := by
      intro u
      simp only [Set.mem_compl_iff, G.mem_setClosedNeighborSet, Finset.coe_insert,
        Set.mem_insert_iff, H.mem_closedNeighborSet, Subtype.ext_iff, induce_adj, H]
      constructor
      · intro hu
        refine ⟨fun h ↦ hu (h.imp Or.inr fun ⟨w, hw, hwu⟩ ↦ ⟨w, Or.inr hw, hwu⟩), ?_⟩
        rintro (rfl | hadj)
        · exact hu (Or.inl (Or.inl rfl))
        · exact hu (Or.inr ⟨v, Or.inl rfl, hadj⟩)
      · rintro ⟨huT, huv⟩ ((rfl | huT') | ⟨w, rfl | hwT, hwu⟩)
        · exact huv (Or.inl rfl)
        · exact huT (Or.inl huT')
        · exact huv (Or.inr hwu)
        · exact huT (Or.inr ⟨w, hwT, hwu⟩)
    let φ : H.induce (H.closedNeighborSet v')ᶜ ≃g
        G.induce (G.setClosedNeighborSet ((insert v T : Finset V) : Set V))ᶜ :=
      { toFun := fun x ↦ ⟨x.1.1, (hset_eq x.1.1).mpr ⟨x.1.2, x.2⟩⟩
        invFun := fun y ↦
          ⟨⟨y.1, ((hset_eq y.1).mp y.2).1⟩, ((hset_eq y.1).mp y.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.isCohenMacaulayGraph_iff k φ).mp hHcm

/-- **Set-closed-neighborhood deletion permanence**: if `G` is Cohen–Macaulay over a field `k` and
`S : Set V` is a finite independent set of `G`, then `G.induce (G.setClosedNeighborSet S)ᶜ` is
Cohen–Macaulay over `k`. -/
theorem IsCohenMacaulayGraph.induce_compl_setClosedNeighborSet {k : Type v} [Field k]
    {G : SimpleGraph V} (hG : G.IsCohenMacaulayGraph k) {S : Set V}
    (hSfin : S.Finite) (hS : G.IsIndepSet S) :
    (G.induce (G.setClosedNeighborSet S)ᶜ).IsCohenMacaulayGraph k := by
  let s : Finset V := hSfin.toFinset
  have hs : (s : Set V) = S := hSfin.coe_toFinset
  have hres := isCohenMacaulayGraph_induce_compl_finsetClosedNeighborSet s hG (hs.symm ▸ hS)
  rwa [hs] at hres

/-- Concrete non-vacuity witness: deleting `closedNeighborSet 0` from `⊤ : SimpleGraph (Fin 3)`
preserves Cohen–Macaulayness over `ℚ`. -/
theorem isCohenMacaulayGraph_induce_compl_closedNeighborSet_top_fin_three_rat :
    ((⊤ : SimpleGraph (Fin 3)).induce
      ((⊤ : SimpleGraph (Fin 3)).closedNeighborSet 0)ᶜ).IsCohenMacaulayGraph ℚ :=
  (isCohenMacaulayGraph_top ℚ).induce_compl_closedNeighborSet 0

end LocalizationPermanence

end SimpleGraph

end
