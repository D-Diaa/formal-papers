/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.BoundedEngel.Defs
public import PaperLib.GroupTheory.Commutator.GradedLie

import PaperLib.GroupTheory.Exponent.AssociatedLieRingKostrik.MultilinearMagnus
import Mathlib.Algebra.Field.ZMod
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Associated Graded Lie Rings and the Magnus–Sanov `(p - 1)`-Engel Theorem

This module packages Lazard–Magnus's associated graded Lie ring on the lower central series of a
group `G` (whose Jacobi identity descends from Mathlib's Hall–Witt identity
`conj_commutatorElement_left_commutatorElement_mul`), establishes exponent annihilation on
`Group.LowerCentralLieRing G` and its homogeneous pieces, and proves the Magnus–Sanov
`(p - 1)`-Engel theorem for groups of prime exponent `p`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.GroupTheory.Exponent.lowerCentralLieRing_nsmul_eq_zero_of_pow_eq_one`: if
  `∀ g : G, g ^ n = 1`, then `n • x = 0` for every `x : Group.LowerCentralLieRing G`.
* `PaperLib.GroupTheory.Exponent.lowerCentralAssociatedGraded_isLieRing`: packages the canonical
  `LieRing` structure on `Group.LowerCentralLieRing G`, alternatingness, the Jacobi identity, and
  the homogeneous commutator bracket law.
* `PaperLib.GroupTheory.Exponent.lowerCentralGradedPiece_nsmul_eq_zero`: if `∀ g : G, g ^ n = 1`,
  then `n • u = 0` on every graded piece `γ_m(G) / γ_{m + 1}(G)`.
* `PaperLib.GroupTheory.Exponent.sanovMagnus_primeExponentP_pMinusOneEngel`: if `p` is prime and
  `∀ g : G, g ^ p = 1`, then `Group.LowerCentralLieRing G` is annihilated by `p` and satisfies the
  bounded `(p - 1)`-Engel identity `LieRing.IsBoundedEngel (p - 1) (Group.LowerCentralLieRing G)`.

## References

* W. Magnus, *A connection between the Baker–Hausdorff formula and a problem of Burnside*,
  *Ann. of Math.* (2) **52** (1950), 111–126.
* I. N. Sanov, *Establishment of a connection between periodic groups with period a prime number
  and Lie rings*, *Izv. Akad. Nauk SSSR Ser. Mat.* **16** (1952), 23–58.
* M. Lazard, *Sur les groupes nilpotents et les anneaux de Lie*, *Ann. Sci. École Norm. Sup.* (3)
  **71** (1954), 101–190.
* [J. E. Humphreys, *Introduction to Lie algebras and representation theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, Ch. I, Sections 1--3, MR323842.
* [N. Bourbaki, *Lie groups and Lie algebras. Chapters 1--3*][bourbaki1975] (1998), Elements of
  Mathematics (Berlin), Ch. II, Sections 4--5, ISBN 3-540-64242-0, MR1728312.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. I, Sections 5--6,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [D. Gorenstein, *Finite Groups*][Gorenstein1968] (2007), American Mathematical Society 301, Ch. 5,
  Sections 1--3, ISBN 978-0-8218-4342-0.

## Tags

associated graded Lie ring, lower central series, Engel Lie ring, Magnus-Sanov theorem,
prime exponent
-/

public section

namespace PaperLib.GroupTheory.Exponent

open _root_.Subgroup GroupTheory.EngelNobelingPrimeGraph
open scoped commutatorElement

universe u

/-! ### Associated Graded Lie Ring and Exponent Annihilation -/

/-- Characteristic-`n` annihilation of `Group.LowerCentralLieRing G`: if every element of `G`
satisfies `g ^ n = 1`, then `n • x = 0` for every `x : Group.LowerCentralLieRing G`. -/
theorem lowerCentralLieRing_nsmul_eq_zero_of_pow_eq_one {G : Type u} [Group G] {n : ℕ}
    (hexp : ∀ g : G, g ^ n = 1) (x : Group.LowerCentralLieRing G) :
    n • x = 0 := by
  let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
  refine hF.induction_on (motive := fun z : hF.AssociatedGraded ↦ n • z = 0) x ?_ ?_ ?_
  · exact smul_zero n
  · intro m u
    obtain ⟨g, rfl⟩ := hF.gradedSymbol_surjective m u
    rw [← map_nsmul, ← hF.gradedSymbol_pow]
    have hgp : g ^ n = 1 := Subtype.ext (by simpa using hexp (g : G))
    rw [hgp, hF.gradedSymbol_one, map_zero]
  · intro a b ha hb
    rw [smul_add, ha, hb, add_zero]

/-- **Lazard–Magnus associated graded Lie ring theorem**: for every group `G`, the associated
graded abelian group `Group.LowerCentralLieRing G = ⨁_{m ≥ 0} γ_m(G) / γ_{m + 1}(G)` carries
a canonical `LieRing` structure satisfying alternatingness, the Jacobi identity, and the
homogeneous commutator bracket law `⁅σ_m(x), σ_n(y)⁆ = σ_{m + n + 1}(⁅x, y⁆)`. -/
theorem lowerCentralAssociatedGraded_isLieRing (G : Type u) [Group G] :
    Nonempty (LieRing (Group.LowerCentralLieRing G)) ∧
      (∀ x : Group.LowerCentralLieRing G, ⁅x, x⁆ = 0) ∧
      (∀ x y z : Group.LowerCentralLieRing G,
        ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) ∧
      (∀ (m n : ℕ) (x : ↥((⊤ : Subgroup G).lowerCentralSeries m))
        (y : ↥((⊤ : Subgroup G).lowerCentralSeries n)),
        ⁅Group.lowerCentralLieOf G m
            ((PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries
              (G := G)).gradedSymbol m x),
          Group.lowerCentralLieOf G n
            ((PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries
              (G := G)).gradedSymbol n y)⁆ =
        Group.lowerCentralLieOf G (m + n + 1)
          ((PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries
            (G := G)).gradedSymbol (m + n + 1) ⟨⁅(x : G), (y : G)⁆,
              Subgroup.commutator_top_lowerCentralSeries_le G m n
                (Subgroup.commutator_mem_commutator x.2 y.2)⟩)) :=
  ⟨⟨inferInstance⟩, fun x ↦ lie_self x, fun x y z ↦ leibniz_lie x y z,
    fun m n x y ↦ Group.lowerCentralLieOf_lie G m n x y⟩

/-- For any group `G` satisfying `∀ g : G, g ^ n = 1`, every graded piece of
`Group.LowerCentralLieRing G` is annihilated by `n`. -/
theorem lowerCentralGradedPiece_nsmul_eq_zero {G : Type u} [Group G] {n : ℕ}
    (hexp : ∀ g : G, g ^ n = 1) (m : ℕ)
    (u : (PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries
      (G := G)).GradedPiece m) :
    n • u = 0 := by
  have h := lowerCentralLieRing_nsmul_eq_zero_of_pow_eq_one hexp (Group.lowerCentralLieOf G m u)
  rw [← map_nsmul] at h
  exact Group.lowerCentralLieOf_injective G m (h.trans (map_zero _).symm)

/-! ### Magnus–Sanov `(p - 1)`-Engel Theorem for Prime Exponent `p` -/

section MagnusSanovHelpers

private def rootedPermEmb (p : ℕ) (k : Fin (p - 1)) : Fin p :=
  ⟨k.val + 1, by omega⟩

private lemma rootedPermEmb_injective (p : ℕ) : Function.Injective (rootedPermEmb p) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [rootedPermEmb] at hv
  omega

private lemma rootedPermEmb_ne_zero {p : ℕ} (hp : 0 < p) (k : Fin (p - 1)) :
    rootedPermEmb p k ≠ ⟨0, hp⟩ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [rootedPermEmb] at hv
  omega

private def rootedPermList (p : ℕ) (τ : Equiv.Perm (Fin (p - 1))) : List (Fin p) :=
  (List.finRange (p - 1)).map fun k ↦ rootedPermEmb p (τ k)

private lemma rootedPermList_length (p : ℕ) (τ : Equiv.Perm (Fin (p - 1))) :
    (rootedPermList p τ).length = p - 1 := by
  simp [rootedPermList]

private lemma rootedPermList_injective (p : ℕ) : Function.Injective (rootedPermList p) := by
  intro τ σ heq
  ext k
  have hget := congrArg (fun l : List (Fin p) ↦ l[k.val]?) heq
  rw [List.getElem?_eq_getElem (by simp [rootedPermList]),
    List.getElem?_eq_getElem (by simp [rootedPermList])] at hget
  simp only [rootedPermList, List.getElem_map, List.getElem_finRange, Option.some.injEq] at hget
  exact congrArg Fin.val (rootedPermEmb_injective p hget)

private lemma rootedPermList_nodup {p : ℕ} (hp : 0 < p) (τ : Equiv.Perm (Fin (p - 1))) :
    (⟨0, hp⟩ :: rootedPermList p τ).Nodup := by
  rw [List.nodup_cons]
  refine ⟨?_, (List.nodup_finRange (p - 1)).map
    ((rootedPermEmb_injective p).comp τ.injective)⟩
  intro hm
  rcases List.mem_map.mp hm with ⟨k, _, hk⟩
  exact rootedPermEmb_ne_zero hp (τ k) hk

private lemma rootedPermList_toFinset {p : ℕ} (hp : 0 < p) (τ : Equiv.Perm (Fin (p - 1))) :
    (⟨0, hp⟩ :: rootedPermList p τ).toFinset = Finset.univ := by
  classical
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup (rootedPermList_nodup hp τ), List.length_cons,
    rootedPermList_length, Fintype.card_fin]
  omega

private lemma exists_perm_eq_rootedPermList {p : ℕ} (hp : 0 < p) (ls : List (Fin p))
    (hnd : (⟨0, hp⟩ :: ls).Nodup) (hset : (⟨0, hp⟩ :: ls).toFinset = Finset.univ) :
    ∃ τ : Equiv.Perm (Fin (p - 1)), ls = rootedPermList p τ := by
  classical
  have hlen : ls.length = p - 1 := by
    have hcard := List.toFinset_card_of_nodup hnd
    rw [hset, Finset.card_univ, Fintype.card_fin, List.length_cons] at hcard
    omega
  have hpos_val : ∀ k : Fin (p - 1), 0 < (ls[k.val]'(by omega)).val := by
    intro k
    have hne : ls[k.val]'(by omega) ≠ ⟨0, hp⟩ := fun h ↦
      (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem _)
    exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
  let f : Fin (p - 1) → Fin (p - 1) :=
    fun k ↦ ⟨(ls[k.val]'(by omega)).val - 1, by
      have hlt := (ls[k.val]'(by omega)).isLt
      have hpos := hpos_val k
      omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : (ls[a.val]'(by omega)).val = (ls[b.val]'(by omega)).val := by
      have h1 : (ls[a.val]'(by omega)).val - 1 = (ls[b.val]'(by omega)).val - 1 :=
        congrArg Fin.val hab
      have ha := hpos_val a
      have hb := hpos_val b
      omega
    have hget : ls[a.val]'(by omega) = ls[b.val]'(by omega) := Fin.ext hval
    have hinj := (List.nodup_iff_injective_getElem.mp (List.nodup_cons.mp hnd).2)
      (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hget
    exact Fin.ext (congrArg (Fin.val : Fin ls.length → ℕ) hinj)
  let τ : Equiv.Perm (Fin (p - 1)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨τ, List.ext_getElem (by simp [rootedPermList, hlen]) fun n h1 h2 ↦ ?_⟩
  simp only [rootedPermList, List.getElem_map, List.getElem_finRange]
  apply Fin.ext
  change (ls[n]'(by omega)).val = (ls[n]'(by omega)).val - 1 + 1
  exact (Nat.sub_add_cancel (hpos_val ⟨n, by omega⟩)).symm

private def rootedPermComm {p : ℕ} (hp : 0 < p) (τ : Equiv.Perm (Fin (p - 1))) :
    FreeGroup (Fin p) :=
  leftNormedComm ((⟨0, hp⟩ :: rootedPermList p τ).map FreeGroup.of)

private lemma rootedPermComm_mem_multCommSub {p : ℕ} (hp : 0 < p)
    (τ : Equiv.Perm (Fin (p - 1))) :
    rootedPermComm hp τ ∈ multCommSub (Finset.univ : Finset (Fin p)) :=
  rootedPermList_toFinset hp τ ▸
    leftNormedComm_mem_multCommSub ⟨0, hp⟩ (rootedPermList p τ) (rootedPermList_nodup hp τ)

private lemma quotient_multCommSub_comm {p : ℕ} (hp : 2 ≤ p)
    [(multErrSub (Finset.univ : Finset (Fin p))).Normal]
    {x : FreeGroup (Fin p)} (hx : x ∈ multCommSub (Finset.univ : Finset (Fin p)))
    (y : FreeGroup (Fin p)) :
    QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p))) x *
        QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p))) y =
      QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p))) y *
        QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p))) x := by
  rw [← mul_inv_eq_one, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
    QuotientGroup.ker_mk']
  have htop :
      ⁅multCommSub (Finset.univ : Finset (Fin p)), ⊤⁆ ≤
        multErrSub (Finset.univ : Finset (Fin p)) := by
    rw [multErrSub_eq_sup (by rw [Finset.card_univ, Fintype.card_fin]; exact hp)]
    exact le_sup_left
  have hcomm : x * y * (y * x)⁻¹ = ⁅x, y⁆ := by
    simp only [commutatorElement_def]
    group
  rw [hcomm]
  exact htop (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y))

private lemma quotient_rootedPermComm_zpow_comm {p : ℕ} (hp : 2 ≤ p)
    [(multErrSub (Finset.univ : Finset (Fin p))).Normal]
    (τ : Equiv.Perm (Fin (p - 1))) (k : ℤ)
    (z : FreeGroup (Fin p) ⧸ multErrSub (Finset.univ : Finset (Fin p))) :
    (QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p)))
        (rootedPermComm (by omega : 0 < p) τ) ^ k) * z =
      z * (QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p)))
        (rootedPermComm (by omega : 0 < p) τ) ^ k) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z
  rw [← map_zpow]
  exact quotient_multCommSub_comm hp
    ((multCommSub _).zpow_mem (rootedPermComm_mem_multCommSub (by omega) τ) k) g

private lemma quotient_rootedPermList_prod_mul {p : ℕ} (hp : 2 ≤ p)
    [(multErrSub (Finset.univ : Finset (Fin p))).Normal]
    (ea eb : Equiv.Perm (Fin (p - 1)) → ℤ) (L : List (Equiv.Perm (Fin (p - 1)))) :
    let qE := QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p)))
    (L.map fun τ ↦ qE (rootedPermComm (by omega : 0 < p) τ) ^ ea τ).prod *
        (L.map fun τ ↦ qE (rootedPermComm (by omega : 0 < p) τ) ^ eb τ).prod =
      (L.map fun τ ↦ qE (rootedPermComm (by omega : 0 < p) τ) ^ (ea τ + eb τ)).prod := by
  induction L with
  | nil => simp
  | cons τ L ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      QuotientGroup.mk' _ (rootedPermComm (by omega : 0 < p) τ) ^ ea τ *
          (L.map fun τ ↦ QuotientGroup.mk' _ (rootedPermComm _ τ) ^ ea τ).prod *
          (QuotientGroup.mk' _ (rootedPermComm _ τ) ^ eb τ *
            (L.map fun τ ↦ QuotientGroup.mk' _ (rootedPermComm _ τ) ^ eb τ).prod)
        = QuotientGroup.mk' _ (rootedPermComm (by omega : 0 < p) τ) ^ ea τ *
            (QuotientGroup.mk' _ (rootedPermComm _ τ) ^ eb τ *
              ((L.map fun τ ↦ QuotientGroup.mk' _ (rootedPermComm _ τ) ^ ea τ).prod *
                (L.map fun τ ↦ QuotientGroup.mk' _ (rootedPermComm _ τ) ^ eb τ).prod)) := by
          rw [mul_assoc, ← mul_assoc (L.map _).prod,
            ← quotient_rootedPermComm_zpow_comm hp τ (eb τ), mul_assoc]
      _ = QuotientGroup.mk' _ (rootedPermComm (by omega : 0 < p) τ) ^ (ea τ + eb τ) *
            (L.map fun τ ↦ QuotientGroup.mk' _ (rootedPermComm _ τ) ^ (ea τ + eb τ)).prod := by
          rw [ih, ← mul_assoc, ← zpow_add]

private lemma quotient_rootedPermList_prod_inv {p : ℕ} (hp : 2 ≤ p)
    [(multErrSub (Finset.univ : Finset (Fin p))).Normal]
    (ea : Equiv.Perm (Fin (p - 1)) → ℤ) (L : List (Equiv.Perm (Fin (p - 1)))) :
    let qE := QuotientGroup.mk' (multErrSub (Finset.univ : Finset (Fin p)))
    ((L.map fun τ ↦ qE (rootedPermComm (by omega : 0 < p) τ) ^ ea τ).prod)⁻¹ =
      (L.map fun τ ↦ qE (rootedPermComm (by omega : 0 < p) τ) ^ (-ea τ)).prod := by
  induction L with
  | nil => simp
  | cons τ L ih =>
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, ih, ← zpow_neg]
    exact (quotient_rootedPermComm_zpow_comm hp τ (-ea τ) _).symm

private lemma quotient_rootedPermList_prod_single {G : Type*} [Group G] {α : Type*} [DecidableEq α]
    (f : α → G) (σ : α) :
    ∀ (L : List α), L.Nodup →
      (L.map fun τ ↦ f τ ^ (if τ = σ then (1 : ℤ) else 0)).prod =
        if σ ∈ L then f σ else 1
  | [], _ => by simp
  | τ :: L, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons,
      quotient_rootedPermList_prod_single f σ L hnd.2, List.mem_cons]
    by_cases hτσ : τ = σ
    · subst hτσ; simp [hnd.1]
    · simp [hτσ, Ne.symm hτσ]

private lemma exists_exponent_polarizedPowWord {p : ℕ} (hp : 2 ≤ p) :
    let E := multErrSub (Finset.univ : Finset (Fin p))
    ∃ e : Equiv.Perm (Fin (p - 1)) → ℤ,
      ((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList.map
          fun τ ↦ rootedPermComm (by omega : 0 < p) τ ^ e τ).prod⁻¹ *
        polarizedPowWord p ∈ E := by
  classical
  have hp0 : 0 < p := by omega
  have : Nonempty (Fin p) := ⟨⟨0, hp0⟩⟩
  let E := multErrSub (Finset.univ : Finset (Fin p))
  have hNE : E.Normal := multErrSub_normal _
  let qE : FreeGroup (Fin p) →* FreeGroup (Fin p) ⧸ E := QuotientGroup.mk' E
  have hw_mem :
      polarizedPowWord p ∈
        Subgroup.closure (Set.range (rootedPermComm hp0)) ⊔ E := by
    have hK : polarizedPowWord p ∈ multKer (Finset.univ : Finset (Fin p)) :=
      mem_multKer_iff.mpr fun k _ ↦ projFree_erase_polarizedPowWord p k
    rw [multKer_eq_multCommSub Finset.univ_nonempty] at hK
    have hsp := multCommSub_le_leftNormed_sup_err (Finset.mem_univ ⟨0, hp0⟩) hK
    have hle :
        leftNormedSub (Finset.univ : Finset (Fin p)) ⟨0, hp0⟩ ⊔ E ≤
          Subgroup.closure (Set.range (rootedPermComm hp0)) ⊔ E := by
      refine sup_le_sup_right (leftNormedSub_le_iff.mpr fun ls hnd hset ↦ ?_) _
      obtain ⟨τ, rfl⟩ := exists_perm_eq_rootedPermList hp0 ls hnd hset
      exact Subgroup.subset_closure ⟨τ, rfl⟩
    exact hle hsp
  let S_ok : Subgroup (FreeGroup (Fin p)) :=
    { carrier := { w | ∃ e : Equiv.Perm (Fin (p - 1)) → ℤ,
        qE w = ((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList.map
          fun τ ↦ qE (rootedPermComm hp0 τ) ^ e τ).prod }
      one_mem' := ⟨fun _ ↦ 0, by simp⟩
      mul_mem' := fun {a b} ⟨ea, ha⟩ ⟨eb, hb⟩ ↦
        ⟨fun τ ↦ ea τ + eb τ, by
          rw [map_mul, ha, hb]
          exact quotient_rootedPermList_prod_mul hp ea eb Finset.univ.toList⟩
      inv_mem' := fun {a} ⟨ea, ha⟩ ↦
        ⟨fun τ ↦ -ea τ, by
          rw [map_inv, ha]
          exact quotient_rootedPermList_prod_inv hp ea Finset.univ.toList⟩ }
  have hle : Subgroup.closure (Set.range (rootedPermComm hp0)) ⊔ E ≤ S_ok := by
    refine sup_le ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨σ, rfl⟩
      refine ⟨fun τ ↦ if τ = σ then 1 else 0, ?_⟩
      have hnod := Finset.nodup_toList (Finset.univ : Finset (Equiv.Perm (Fin (p - 1))))
      have hmem := Finset.mem_toList.mpr (Finset.mem_univ σ)
      rw [quotient_rootedPermList_prod_single (fun τ ↦ qE (rootedPermComm hp0 τ)) σ _ hnod]
      simp [hmem]
    · intro err herr
      refine ⟨fun _ ↦ 0, ?_⟩
      simp only [zpow_zero, List.map_const', List.prod_replicate, one_pow]
      exact (QuotientGroup.eq_one_iff err).mpr herr
  obtain ⟨e, he⟩ := hle hw_mem
  refine ⟨e, ?_⟩
  change _ ∈ E
  rw [← QuotientGroup.ker_mk' E, MonoidHom.mem_ker, map_mul, map_inv]
  change (qE (Finset.univ.toList.map fun τ ↦ rootedPermComm hp0 τ ^ e τ).prod)⁻¹ *
      qE (polarizedPowWord p) = 1
  have hqprod :
      qE (Finset.univ.toList.map fun τ ↦ rootedPermComm hp0 τ ^ e τ).prod =
        (Finset.univ.toList.map fun τ ↦ qE (rootedPermComm hp0 τ) ^ e τ).prod := by
    simp [map_list_prod, List.map_map, Function.comp_def]
  rw [he, hqprod, inv_mul_cancel]

private lemma magnusHom_rootedPermComm_zpow {p : ℕ} (hp : 0 < p)
    (τ : Equiv.Perm (Fin (p - 1))) (k : ℤ) :
    (magnusHom p (rootedPermComm hp τ ^ k) : MLAlg p) =
      1 + k • leftNormedML (⟨0, hp⟩ :: rootedPermList p τ) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨hm, hs⟩ :=
    magnusHom_leftNormedComm ⟨0, hp⟩ (rootedPermList p τ) (rootedPermList_nodup hp τ)
  rw [rootedPermList_toFinset hp τ] at hs
  have ha2 :
      leftNormedML (⟨0, hp⟩ :: rootedPermList p τ) *
        leftNormedML (⟨0, hp⟩ :: rootedPermList p τ) = 0 :=
    mlExactSupp_mul_eq_zero hs hs (by simp)
  have hnat : ∀ n : ℕ, (magnusHom p (rootedPermComm hp τ ^ n) : MLAlg p) =
      1 + n • leftNormedML (⟨0, hp⟩ :: rootedPermList p τ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, Units.val_mul, ih, show
        (magnusHom p (rootedPermComm hp τ) : MLAlg p) =
          1 + leftNormedML (⟨0, hp⟩ :: rootedPermList p τ) from hm]
      rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, ha2, smul_zero, add_zero,
        add_nsmul, one_nsmul]
      abel
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have hneg : (magnusHom p (rootedPermComm hp τ ^ (n + 1))⁻¹ : MLAlg p) =
        1 - (n + 1) • leftNormedML (⟨0, hp⟩ :: rootedPermList p τ) := by
      have hmul : (magnusHom p (rootedPermComm hp τ ^ (n + 1)) : MLAlg p) *
          (1 - (n + 1) • leftNormedML (⟨0, hp⟩ :: rootedPermList p τ)) = 1 := by
        rw [hnat (n + 1), mul_sub, mul_one, add_mul, one_mul, mul_smul_comm, smul_mul_assoc,
          ha2, smul_zero, smul_zero]
        abel
      have hstep := congrArg
        (((magnusHom p (rootedPermComm hp τ ^ (n + 1)))⁻¹ : (MLAlg p)ˣ).val * ·) hmul
      have hinv : ((magnusHom p (rootedPermComm hp τ ^ (n + 1)))⁻¹ : (MLAlg p)ˣ).val *
          (magnusHom p (rootedPermComm hp τ ^ (n + 1)) : MLAlg p) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [← mul_assoc, hinv, one_mul, mul_one] at hstep
      rw [map_inv]
      exact hstep.symm
    rw [zpow_negSucc, hneg, negSucc_zsmul, sub_eq_add_neg]

private lemma magnusHom_rootedPermList_prod {p : ℕ} (hp : 0 < p)
    (e : Equiv.Perm (Fin (p - 1)) → ℤ) (L : List (Equiv.Perm (Fin (p - 1)))) :
    (magnusHom p (L.map fun τ ↦ rootedPermComm hp τ ^ e τ).prod : MLAlg p) =
        1 + (L.map fun τ ↦ e τ • leftNormedML (⟨0, hp⟩ :: rootedPermList p τ)).sum ∧
      MLExactSupp Finset.univ
        (L.map fun τ ↦ e τ • leftNormedML (⟨0, hp⟩ :: rootedPermList p τ)).sum := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  induction L with
  | nil => exact ⟨by simp, mlExactSupp_zero _⟩
  | cons τ L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, Units.val_mul]
    rw [magnusHom_rootedPermComm_zpow hp τ (e τ), ih.1]
    have hsτ : MLExactSupp Finset.univ (e τ • leftNormedML (⟨0, hp⟩ :: rootedPermList p τ)) := by
      have hs :=
        (magnusHom_leftNormedComm ⟨0, hp⟩ (rootedPermList p τ) (rootedPermList_nodup hp τ)).2
      rw [rootedPermList_toFinset hp τ] at hs
      exact mlExactSupp_zsmul hs (e τ)
    have h0 := mlExactSupp_mul_eq_zero hsτ ih.2 (by simp)
    exact ⟨by rw [mul_add, mul_one, add_mul, one_mul, h0]; abel, mlExactSupp_add hsτ ih.2⟩

private lemma exponent_zmod_eq_one_of_polarizedPowWord {p : ℕ} (hp : p.Prime)
    (e : Equiv.Perm (Fin (p - 1)) → ℤ)
    (herr :
      ((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList.map
          fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod⁻¹ *
        polarizedPowWord p ∈ multErrSub (Finset.univ : Finset (Fin p))) :
    ∀ σ : Equiv.Perm (Fin (p - 1)), (e σ : ZMod p) = 1 := by
  classical
  let prodC : FreeGroup (Fin p) :=
    (Finset.univ.toList.map fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod
  have hmag_err : magnusHom p (prodC⁻¹ * polarizedPowWord p) = 1 :=
    magnusHom_eq_one_of_mem_multErrSub_univ hp.pos herr
  have hmag_eq :
      (magnusHom p (polarizedPowWord p) : MLAlg p) = (magnusHom p prodC : MLAlg p) := by
    have hunit : magnusHom p (polarizedPowWord p) = magnusHom p prodC := by
      have h1 : (magnusHom p prodC)⁻¹ * magnusHom p (polarizedPowWord p) = 1 := by
        rw [← map_inv, ← map_mul, hmag_err]
      exact (inv_mul_eq_one.mp h1).symm
    exact congrArg Units.val hunit
  have hmag_prodC : (magnusHom p prodC : MLAlg p) =
      1 + ∑ τ : Equiv.Perm (Fin (p - 1)),
        e τ • leftNormedML (⟨0, hp.pos⟩ :: rootedPermList p τ) := by
    rw [(magnusHom_rootedPermList_prod hp.pos e Finset.univ.toList).1, Finset.sum_map_toList]
  intro σ
  have hval := congrArg (fun a : MLAlg p ↦ a ⟨⟨0, hp.pos⟩ :: rootedPermList p σ,
    rootedPermList_nodup hp.pos σ⟩) (hmag_eq.symm.trans (magnusHom_polarizedPowWord hp))
  rw [hmag_prodC, mlAlg_add_apply, mlAlg_add_apply, mlAlg_one_apply_cons, zero_add, zero_add]
    at hval
  have hrhs : (mlXSum p ^ p) ⟨⟨0, hp.pos⟩ :: rootedPermList p σ, rootedPermList_nodup hp.pos σ⟩ =
      1 := by
    refine mlXSum_pow_apply p _ _ ?_
    rw [List.length_cons, rootedPermList_length]
    exact Nat.sub_add_cancel hp.pos
  rw [hrhs, mlAlg_sum_apply] at hval
  have hterm : ∀ τ : Equiv.Perm (Fin (p - 1)),
      (e τ • leftNormedML (⟨0, hp.pos⟩ :: rootedPermList p τ))
          ⟨⟨0, hp.pos⟩ :: rootedPermList p σ, rootedPermList_nodup hp.pos σ⟩ =
        if τ = σ then (e σ : ZMod p) else 0 := by
    intro τ
    rw [mlAlg_zsmul_apply, leftNormedML_apply_cons_head ⟨0, hp.pos⟩ (rootedPermList p τ)
      (rootedPermList p σ) (rootedPermList_nodup hp.pos σ) (rootedPermList_nodup hp.pos τ)]
    by_cases hτσ : τ = σ
    · subst hτσ; simp
    · have hne : rootedPermList p τ ≠ rootedPermList p σ :=
        fun heq ↦ hτσ (rootedPermList_injective p heq)
      simp [hτσ, hne]
  simp_rw [hterm] at hval
  simpa using hval

private lemma lowerCentralLieOf_leftNormedComm {G : Type u} [Group G] {p : ℕ} (hp : 0 < p)
    (m : Fin p → ℕ) (g : ∀ i : Fin p, ↥((⊤ : Subgroup G).lowerCentralSeries (m i))) :
    ∀ (ls : List (Fin p)), (⟨0, hp⟩ :: ls).Nodup →
      let φ : FreeGroup (Fin p) →* G := FreeGroup.lift fun i ↦ (g i : G)
      let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
      ∃ (hmem : φ (leftNormedComm ((⟨0, hp⟩ :: ls).map FreeGroup.of)) ∈
          (⊤ : Subgroup G).lowerCentralSeries ((∑ i ∈ (⟨0, hp⟩ :: ls).toFinset, (m i + 1)) - 1)),
        Group.lowerCentralLieOf G ((∑ i ∈ (⟨0, hp⟩ :: ls).toFinset, (m i + 1)) - 1)
            (hF.gradedSymbol _ ⟨φ (leftNormedComm ((⟨0, hp⟩ :: ls).map FreeGroup.of)), hmem⟩) =
          LieRing.leftNormedBracket
            ((⟨0, hp⟩ :: ls).map fun i ↦
              Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i))) := by
  classical
  let φ : FreeGroup (Fin p) →* G := FreeGroup.lift fun i ↦ (g i : G)
  let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
  let i0 : Fin p := ⟨0, hp⟩
  intro ls
  induction ls using List.reverseRecOn with
  | nil =>
    intro _
    have hdeg0 : (∑ i ∈ ([i0] : List (Fin p)).toFinset, (m i + 1)) - 1 = m i0 := by simp
    have hval0 : φ (leftNormedComm (([i0] : List (Fin p)).map FreeGroup.of)) = (g i0 : G) := by
      simp [φ]
    refine ⟨by rw [hdeg0, hval0]; exact (g i0).2, ?_⟩
    simp only [List.map_cons, List.map_nil, LieRing.leftNormedBracket_singleton]
    generalize_proofs hp0'
    revert hp0'
    rw [hdeg0]
    intro hp0'
    congr 1
    congr 1
    exact Subtype.ext hval0
  | append_singleton xs j ih =>
    intro hnd
    have hnd' := List.nodup_append.mp (show ((i0 :: xs) ++ [j]).Nodup from hnd)
    obtain ⟨hmem_xs, hsym_xs⟩ := ih hnd'.1
    have hjnot : j ∉ (i0 :: xs).toFinset := by
      rw [List.mem_toFinset]
      intro hm
      exact hnd'.2.2 j hm j (List.mem_singleton_self j) rfl
    have hset : (i0 :: (xs ++ [j])).toFinset = insert j (i0 :: xs).toFinset := by
      ext k
      simp only [List.mem_toFinset, List.mem_cons, List.mem_append, Finset.mem_insert]
      tauto
    have hpos : 1 ≤ ∑ i ∈ (i0 :: xs).toFinset, (m i + 1) :=
      le_trans (by omega) (Finset.single_le_sum (f := fun i ↦ m i + 1)
        (fun _ _ ↦ Nat.zero_le _) (List.mem_toFinset.mpr (List.mem_cons_self ..)))
    have hdeg : (∑ i ∈ (i0 :: (xs ++ [j])).toFinset, (m i + 1)) - 1 =
        ((∑ i ∈ (i0 :: xs).toFinset, (m i + 1)) - 1) + m j + 1 := by
      rw [hset, Finset.sum_insert hjnot]
      omega
    have hmap_c : φ (leftNormedComm ((i0 :: (xs ++ [j])).map FreeGroup.of)) =
        ⁅φ (leftNormedComm ((i0 :: xs).map FreeGroup.of)), (g j : G)⁆ := by
      have : (i0 :: (xs ++ [j])).map FreeGroup.of =
          FreeGroup.of i0 :: (xs.map FreeGroup.of ++ [FreeGroup.of j]) := by simp
      rw [this, leftNormedComm_cons_append_singleton, map_commutatorElement]
      simp [φ]
    have hmem_new : φ (leftNormedComm ((i0 :: (xs ++ [j])).map FreeGroup.of)) ∈
        (⊤ : Subgroup G).lowerCentralSeries
          ((∑ i ∈ (i0 :: (xs ++ [j])).toFinset, (m i + 1)) - 1) := by
      rw [hdeg, hmap_c]
      exact Subgroup.commutator_top_lowerCentralSeries_le G _ _
        (Subgroup.commutator_mem_commutator hmem_xs (g j).2)
    refine ⟨hmem_new, ?_⟩
    have hlie := Group.lowerCentralLieOf_lie G ((∑ i ∈ (i0 :: xs).toFinset, (m i + 1)) - 1)
      (m j) ⟨φ (leftNormedComm ((i0 :: xs).map FreeGroup.of)), hmem_xs⟩ (g j)
    rw [hsym_xs] at hlie
    have hmap_ln : ((i0 :: (xs ++ [j])).map fun i ↦
        Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i))) =
        Group.lowerCentralLieOf G (m i0) (hF.gradedSymbol (m i0) (g i0)) ::
          ((xs.map fun i ↦ Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i))) ++
            [Group.lowerCentralLieOf G (m j) (hF.gradedSymbol (m j) (g j))]) := by simp
    rw [hmap_ln, LieRing.leftNormedBracket_cons_concat]
    rw [List.map_cons] at hlie
    rw [hlie]
    have hcongr : ∀ {d₁ d₂ : ℕ} (_ : d₁ = d₂) {x₁ x₂ : G} (_ : x₁ = x₂)
        (hm₁ : x₁ ∈ (⊤ : Subgroup G).lowerCentralSeries d₁)
        (hm₂ : x₂ ∈ (⊤ : Subgroup G).lowerCentralSeries d₂),
        Group.lowerCentralLieOf G d₁ (hF.gradedSymbol d₁ ⟨x₁, hm₁⟩) =
        Group.lowerCentralLieOf G d₂ (hF.gradedSymbol d₂ ⟨x₂, hm₂⟩) := by
      rintro d₁ _ rfl x₁ _ rfl hm₁ hm₂
      rfl
    exact hcongr hdeg hmap_c hmem_new _

private lemma sum_leftNormedBracket_gradedSymbol_eq_zero {G : Type u} [Group G] {p : ℕ}
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1)
    (e : Equiv.Perm (Fin (p - 1)) → ℤ) (he_mod_p : ∀ σ, (e σ : ZMod p) = 1)
    (herr :
      ((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList.map
          fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod⁻¹ *
        polarizedPowWord p ∈ multErrSub (Finset.univ : Finset (Fin p)))
    (m : Fin p → ℕ) (g : ∀ i : Fin p, ↥((⊤ : Subgroup G).lowerCentralSeries (m i))) :
    let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
    ∑ τ : Equiv.Perm (Fin (p - 1)),
      LieRing.leftNormedBracket
        ((⟨0, hp.pos⟩ :: rootedPermList p τ).map fun i ↦
          Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i))) = 0 := by
  classical
  have : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
  let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
  let i0 : Fin p := ⟨0, hp.pos⟩
  let φ : FreeGroup (Fin p) →* G := FreeGroup.lift fun i ↦ (g i : G)
  have hφ : ∀ i : Fin p, φ (FreeGroup.of i) ∈ (⊤ : Subgroup G).lowerCentralSeries (m i) := by
    intro i; simp [φ]
  have hφ_w : φ (polarizedPowWord p) = 1 := by
    have hmem := polarizedPowWord_mem_powClosure p
    have hle : Subgroup.closure { x ^ p | x : FreeGroup (Fin p) } ≤ φ.ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
      exact hexp (φ x)
    exact MonoidHom.mem_ker.mp (hle hmem)
  set M : ℕ := (∑ i : Fin p, (m i + 1)) - 1
  have hM_succ : M + 1 = ∑ i : Fin p, (m i + 1) := by
    have hle1 : 1 ≤ ∑ i : Fin p, (m i + 1) :=
      le_trans (by omega) (Finset.single_le_sum (f := fun i ↦ m i + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0))
    omega
  let Lperm : List (Equiv.Perm (Fin (p - 1))) := Finset.univ.toList
  let prodC : FreeGroup (Fin p) := (Lperm.map fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod
  have herr_lcs :
      φ (prodC⁻¹ * polarizedPowWord p) ∈ (⊤ : Subgroup G).lowerCentralSeries (M + 1) := by
    rw [hM_succ]
    exact multErrSub_map_le_lcs m φ hφ Finset.univ_nonempty (Subgroup.mem_map_of_mem φ herr)
  have hprodC_lcs : φ prodC ∈ (⊤ : Subgroup G).lowerCentralSeries (M + 1) := by
    rw [map_mul, map_inv, hφ_w, mul_one] at herr_lcs
    exact (Subgroup.inv_mem_iff _).mp herr_lcs
  have hcGen_mem : ∀ τ : Equiv.Perm (Fin (p - 1)),
      φ (rootedPermComm hp.pos τ) ∈ (⊤ : Subgroup G).lowerCentralSeries M := fun τ ↦
    multCommSub_map_le_lcs m φ hφ Finset.univ_nonempty
      (Subgroup.mem_map_of_mem φ (rootedPermComm_mem_multCommSub hp.pos τ))
  have hprodC_mem : φ prodC ∈ (⊤ : Subgroup G).lowerCentralSeries M := by
    have hmem : prodC ∈ multCommSub (Finset.univ : Finset (Fin p)) := by
      refine (multCommSub _).list_prod_mem ?_
      rintro _ hmem
      rcases List.mem_map.mp hmem with ⟨τ, _, rfl⟩
      exact (multCommSub _).zpow_mem (rootedPermComm_mem_multCommSub hp.pos τ) _
    exact multCommSub_map_le_lcs m φ hφ Finset.univ_nonempty (Subgroup.mem_map_of_mem φ hmem)
  have hsym_zero : Group.lowerCentralLieOf G M (hF.gradedSymbol M ⟨φ prodC, hprodC_mem⟩) = 0 := by
    rw [(hF.gradedSymbol_eq_zero_iff M ⟨φ prodC, hprodC_mem⟩).mpr hprodC_lcs, map_zero]
  have hsym_prod : ∀ (L : List (Equiv.Perm (Fin (p - 1)))),
      ∃ hmem : φ (L.map fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod ∈
          (⊤ : Subgroup G).lowerCentralSeries M,
        Group.lowerCentralLieOf G M
            (hF.gradedSymbol M ⟨φ (L.map fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod, hmem⟩) =
          (L.map fun τ ↦ (e τ) • LieRing.leftNormedBracket
            ((i0 :: rootedPermList p τ).map fun i ↦
              Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i)))).sum := by
    intro L
    induction L with
    | nil =>
      refine ⟨by simp, ?_⟩
      have h1 : (⟨φ (List.map (fun τ ↦ rootedPermComm hp.pos τ ^ e τ) []).prod, by simp⟩ :
          ↥((⊤ : Subgroup G).lowerCentralSeries M)) = 1 := Subtype.ext (by simp)
      rw [h1, hF.gradedSymbol_one, map_zero]
      simp
    | cons τ L ih =>
      obtain ⟨hmemL, hsymL⟩ := ih
      have hmemτ : φ (rootedPermComm hp.pos τ ^ e τ) ∈ (⊤ : Subgroup G).lowerCentralSeries M := by
        rw [map_zpow]
        exact Subgroup.zpow_mem _ (hcGen_mem τ) _
      have hmem_cons : φ ((τ :: L).map fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod ∈
          (⊤ : Subgroup G).lowerCentralSeries M := by
        rw [List.map_cons, List.prod_cons, map_mul]
        exact Subgroup.mul_mem _ hmemτ hmemL
      refine ⟨hmem_cons, ?_⟩
      have hmul_sub : (⟨φ ((τ :: L).map fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod, hmem_cons⟩ :
          ↥((⊤ : Subgroup G).lowerCentralSeries M)) =
          ⟨φ (rootedPermComm hp.pos τ ^ e τ), hmemτ⟩ *
            ⟨φ (L.map fun τ ↦ rootedPermComm hp.pos τ ^ e τ).prod, hmemL⟩ :=
        Subtype.ext (by simp [map_mul])
      rw [hmul_sub, hF.gradedSymbol_mul, map_add, hsymL, List.map_cons, List.sum_cons]
      congr 1
      have hzpow_sub : (⟨φ (rootedPermComm hp.pos τ ^ e τ), hmemτ⟩ :
          ↥((⊤ : Subgroup G).lowerCentralSeries M)) =
          ⟨φ (rootedPermComm hp.pos τ), hcGen_mem τ⟩ ^ e τ :=
        Subtype.ext (by simp [map_zpow])
      rw [hzpow_sub, hF.gradedSymbol_zpow, map_zsmul]
      congr 1
      obtain ⟨hmem_ln, hsym_ln⟩ :=
        lowerCentralLieOf_leftNormedComm hp.pos m g (rootedPermList p τ)
          (rootedPermList_nodup hp.pos τ)
      have hM_eq : (∑ i ∈ (i0 :: rootedPermList p τ).toFinset, (m i + 1)) - 1 = M := by
        rw [rootedPermList_toFinset hp.pos τ]
      revert hmem_ln hsym_ln
      rw [hM_eq]
      intro hmem_ln hsym_ln
      exact hsym_ln
  obtain ⟨_, hsym_all⟩ := hsym_prod Lperm
  rw [hsym_zero, Finset.sum_map_toList] at hsym_all
  have hcoeff_one : ∀ τ : Equiv.Perm (Fin (p - 1)),
      e τ • LieRing.leftNormedBracket
        ((i0 :: rootedPermList p τ).map fun i ↦
          Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i))) =
      LieRing.leftNormedBracket
        ((i0 :: rootedPermList p τ).map fun i ↦
          Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i))) := by
    intro τ
    have hdiv : (p : ℤ) ∣ e τ - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, he_mod_p τ, sub_self]
    obtain ⟨q, hq⟩ := hdiv
    have heq : e τ = 1 + (p : ℤ) * q := by omega
    rw [heq, add_zsmul, one_zsmul, mul_comm (p : ℤ) q, mul_zsmul, natCast_zsmul,
      lowerCentralLieRing_nsmul_eq_zero_of_pow_eq_one hexp, smul_zero, add_zero]
  simp_rw [hcoeff_one] at hsym_all
  exact hsym_all.symm

private lemma sum_leftNormedBracket_update_add {L : Type*} [LieRing L] {p : ℕ} (hp : 0 < p)
    (j : Fin p) (x : Fin p → L) (a b : L) :
    (∑ τ : Equiv.Perm (Fin (p - 1)),
        LieRing.leftNormedBracket
          ((⟨0, hp⟩ :: rootedPermList p τ).map (Function.update x j (a + b)))) =
      (∑ τ : Equiv.Perm (Fin (p - 1)),
        LieRing.leftNormedBracket
          ((⟨0, hp⟩ :: rootedPermList p τ).map (Function.update x j a))) +
      (∑ τ : Equiv.Perm (Fin (p - 1)),
        LieRing.leftNormedBracket
          ((⟨0, hp⟩ :: rootedPermList p τ).map (Function.update x j b))) := by
  let i0 : Fin p := ⟨0, hp⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  by_cases hj : j = i0
  · subst hj
    have hnot : i0 ∉ rootedPermList p τ := (List.nodup_cons.mp (rootedPermList_nodup hp τ)).1
    have hmap_rest : ∀ v,
        (rootedPermList p τ).map (Function.update x i0 v) = (rootedPermList p τ).map x :=
      fun v ↦ List.map_congr_left fun k hk ↦ by
        rw [Function.update_of_ne (fun h ↦ hnot (by rwa [← h]))]
    simp only [List.map_cons, hmap_rest]
    change LieRing.leftNormedBracket
          (Function.update x i0 (a + b) i0 :: (rootedPermList p τ).map x) =
        LieRing.leftNormedBracket
          (Function.update x i0 a i0 :: (rootedPermList p τ).map x) +
        LieRing.leftNormedBracket
          (Function.update x i0 b i0 :: (rootedPermList p τ).map x)
    rw [Function.update_self, Function.update_self, Function.update_self]
    exact LieRing.leftNormedBracket_add_cons a b ((rootedPermList p τ).map x)
  · have hj_in : j ∈ rootedPermList p τ := by
      have hmem := Finset.mem_univ j
      rw [← rootedPermList_toFinset hp τ, List.mem_toFinset, List.mem_cons] at hmem
      exact hmem.resolve_left hj
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hj_in
    have hnd := rootedPermList_nodup hp τ
    rw [hl] at hnd
    have hj_not_l₁ : j ∉ i0 :: l₁ := by
      have h1 : i0 :: (l₁ ++ j :: l₂) = (i0 :: l₁) ++ (j :: l₂) := rfl
      rw [h1, List.nodup_append] at hnd
      intro hm
      exact hnd.2.2 j hm j (List.mem_cons_self ..) rfl
    have hj_not_l₂ : j ∉ l₂ := by
      have h1 : i0 :: (l₁ ++ j :: l₂) = (i0 :: l₁) ++ (j :: l₂) := rfl
      rw [h1, List.nodup_append] at hnd
      exact (List.nodup_cons.mp hnd.2.1).1
    have hml₁ : ∀ v, (i0 :: l₁).map (Function.update x j v) = (i0 :: l₁).map x :=
      fun v ↦ List.map_congr_left fun k hk ↦ by
        rw [Function.update_of_ne (fun h ↦ hj_not_l₁ (by rwa [← h]))]
    have hml₂ : ∀ v, l₂.map (Function.update x j v) = l₂.map x :=
      fun v ↦ List.map_congr_left fun k hk ↦ by
        rw [Function.update_of_ne (fun h ↦ hj_not_l₂ (by rwa [← h]))]
    have hsplit : ∀ v, (i0 :: rootedPermList p τ).map (Function.update x j v) =
        (i0 :: l₁).map x ++ v :: l₂.map x := by
      intro v
      rw [hl]
      have h1 : i0 :: (l₁ ++ j :: l₂) = (i0 :: l₁) ++ j :: l₂ := rfl
      rw [h1, List.map_append, hml₁]
      simp [hml₂]
    rw [hsplit (a + b), hsplit a, hsplit b]
    exact LieRing.leftNormedBracket_append_add_cons (by simp) a b

private lemma sum_leftNormedBracket_update_zero {L : Type*} [LieRing L] {p : ℕ} (hp : 0 < p)
    (j : Fin p) (x : Fin p → L) :
    ∑ τ : Equiv.Perm (Fin (p - 1)),
      LieRing.leftNormedBracket
        ((⟨0, hp⟩ :: rootedPermList p τ).map (Function.update x j 0)) = 0 := by
  let i0 : Fin p := ⟨0, hp⟩
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  by_cases hj : j = i0
  · subst hj
    rw [List.map_cons]
    change LieRing.leftNormedBracket
      (Function.update x i0 0 i0 :: (rootedPermList p τ).map (Function.update x i0 0)) = 0
    rw [Function.update_self]
    exact LieRing.leftNormedBracket_zero_cons _
  · have hj_in : j ∈ rootedPermList p τ := by
      have hmem := Finset.mem_univ j
      rw [← rootedPermList_toFinset hp τ, List.mem_toFinset, List.mem_cons] at hmem
      exact hmem.resolve_left hj
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hj_in
    have hsp : (i0 :: rootedPermList p τ).map (Function.update x j 0) =
        (i0 :: l₁).map (Function.update x j 0) ++ 0 :: l₂.map (Function.update x j 0) := by
      rw [hl, show i0 :: (l₁ ++ j :: l₂) = (i0 :: l₁) ++ j :: l₂ from rfl, List.map_append]
      simp
    rw [hsp]
    exact LieRing.leftNormedBracket_append_zero_cons (by simp)

private lemma sum_leftNormedBracket_eq_zero {G : Type u} [Group G] {p : ℕ}
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1)
    (x : Fin p → Group.LowerCentralLieRing G) :
    ∑ τ : Equiv.Perm (Fin (p - 1)),
      LieRing.leftNormedBracket ((⟨0, hp.pos⟩ :: rootedPermList p τ).map x) = 0 := by
  classical
  obtain ⟨e, herr⟩ := exists_exponent_polarizedPowWord hp.two_le
  have he_mod_p := exponent_zmod_eq_one_of_polarizedPowWord hp e herr
  let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
  suffices hstep : ∀ k : ℕ, k ≤ p →
      ∀ (y : Fin p → Group.LowerCentralLieRing G),
        (∀ j : Fin p, k ≤ j.val →
          ∃ (mj : ℕ) (gj : ↥((⊤ : Subgroup G).lowerCentralSeries mj)),
            y j = Group.lowerCentralLieOf G mj (hF.gradedSymbol mj gj)) →
        ∑ τ : Equiv.Perm (Fin (p - 1)),
          LieRing.leftNormedBracket ((⟨0, hp.pos⟩ :: rootedPermList p τ).map y) = 0 from
    hstep p le_rfl x fun j hj ↦ absurd hj (not_le.mpr j.isLt)
  intro k
  induction k with
  | zero =>
    intro _ y hy
    choose m g hmg using fun j : Fin p ↦ hy j (Nat.zero_le j.val)
    have hy_eq : y = fun i ↦ Group.lowerCentralLieOf G (m i) (hF.gradedSymbol (m i) (g i)) :=
      funext hmg
    rw [hy_eq]
    exact sum_leftNormedBracket_gradedSymbol_eq_zero hp hexp e he_mod_p herr m g
  | succ k ih =>
    intro hk y hy
    let jk : Fin p := ⟨k, hk⟩
    rw [← Function.update_eq_self jk y]
    refine hF.induction_on
      (motive := fun z : Group.LowerCentralLieRing G ↦
        ∑ τ : Equiv.Perm (Fin (p - 1)),
          LieRing.leftNormedBracket
            ((⟨0, hp.pos⟩ :: rootedPermList p τ).map (Function.update y jk z)) = 0)
      (y jk) ?_ ?_ ?_
    · exact sum_leftNormedBracket_update_zero hp.pos jk y
    · intro mj u
      obtain ⟨gj, rfl⟩ := hF.gradedSymbol_surjective mj u
      rw [← Group.lowerCentralLieOf_def]
      refine ih (by omega)
        (Function.update y jk (Group.lowerCentralLieOf G mj (hF.gradedSymbol mj gj))) ?_
      intro j hj
      by_cases hjj : j = jk
      · subst hjj; exact ⟨mj, gj, by simp⟩
      · have hlt : k + 1 ≤ j.val := by
          have : j.val ≠ k := fun h ↦ hjj (Fin.ext h)
          omega
        rw [Function.update_of_ne hjj]
        exact hy j hlt
    · intro a b ha hb
      exact (sum_leftNormedBracket_update_add hp.pos jk y a b).trans (by rw [ha, hb, add_zero])

end MagnusSanovHelpers

/-- **Magnus–Sanov `(p - 1)`-Engel theorem**: for every prime `p` and every group `G` satisfying
`∀ g : G, g ^ p = 1`, the associated graded Lie ring `Group.LowerCentralLieRing G` is annihilated
by `p` and satisfies the `(p - 1)`-Engel identity `LieRing.IsBoundedEngel (p - 1)`. -/
theorem sanovMagnus_primeExponentP_pMinusOneEngel {G : Type u} [Group G] {p : ℕ}
    (hp : p.Prime) (hexp : ∀ g : G, g ^ p = 1) :
    (∀ x : Group.LowerCentralLieRing G, p • x = 0) ∧
      LieRing.IsBoundedEngel (p - 1) (Group.LowerCentralLieRing G) := by
  classical
  -- Step 1: Annihilation by `p` follows from `lowerCentralLieRing_nsmul_eq_zero_of_pow_eq_one`.
  refine ⟨lowerCentralLieRing_nsmul_eq_zero_of_pow_eq_one hexp, ?_⟩
  rw [LieRing.isBoundedEngel_iff]
  intro x y
  -- Step 2: Specialize the multilinear left-normed identity at `(y, x, …, x)` to get
  -- `(p - 1)! • [y, x, …, x] = 0`.
  let i0 : Fin p := ⟨0, hp.pos⟩
  let tup : Fin p → Group.LowerCentralLieRing G := fun j ↦ if j = i0 then y else x
  have hspec := sum_leftNormedBracket_eq_zero hp hexp tup
  have hterm : ∀ τ : Equiv.Perm (Fin (p - 1)),
      LieRing.leftNormedBracket ((i0 :: rootedPermList p τ).map tup) =
        LieRing.engelBracket y x (p - 1) := by
    intro τ
    have hmap : (i0 :: rootedPermList p τ).map tup = y :: List.replicate (p - 1) x := by
      rw [List.map_cons, show tup i0 = y by dsimp only [tup]; simp]
      congr 1
      refine List.ext_getElem (by simp [rootedPermList_length]) fun n h1 h2 ↦ ?_
      simp only [rootedPermList, List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      have hne :
          rootedPermEmb p (τ ⟨n, by simpa [rootedPermList_length] using h1⟩) ≠ i0 :=
        rootedPermEmb_ne_zero hp.pos _
      simp [tup, hne]
    rw [hmap, ← LieRing.engelBracket_eq_leftNormedBracket]
  change ∑ τ : Equiv.Perm (Fin (p - 1)),
      LieRing.leftNormedBracket ((i0 :: rootedPermList p τ).map tup) = 0 at hspec
  simp_rw [hterm] at hspec
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hspec
  -- Step 3: Cancel `(p - 1)!` against `p` via Bézout's identity since `p` is prime.
  have hcop : Nat.Coprime (p - 1).factorial p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have hle := hp.dvd_factorial.mp hdvd
      have hp0 := hp.pos
      omega).symm
  have hpz : p • LieRing.engelBracket y x (p - 1) = 0 :=
    lowerCentralLieRing_nsmul_eq_zero_of_pow_eq_one hexp _
  have hab := Nat.gcd_eq_gcd_ab (p - 1).factorial p
  rw [hcop.gcd_eq_one] at hab
  have h1 : (1 : ℤ) =
      ((p - 1).factorial : ℤ) * ((p - 1).factorial.gcdA p) +
        (p : ℤ) * ((p - 1).factorial.gcdB p) := by
    simpa using hab
  have hz := congrArg (· • LieRing.engelBracket y x (p - 1)) h1
  rw [one_zsmul, add_zsmul, mul_comm ((p - 1).factorial : ℤ) _, mul_zsmul, natCast_zsmul, hspec,
    smul_zero, zero_add, mul_comm (p : ℤ) _, mul_zsmul, natCast_zsmul, hpz, smul_zero] at hz
  exact hz

-- Non-vacuity check on `TauCeti.HeisenbergGroup (ZMod 3)`: this non-abelian group of order 27
-- has exponent 3, so `sanovMagnus_primeExponentP_pMinusOneEngel` applies nontrivially and yields
-- the 2-Engel identity on `Group.LowerCentralLieRing (TauCeti.HeisenbergGroup (ZMod 3))`.
example :
    (∀ g : TauCeti.HeisenbergGroup (ZMod 3), g ^ 3 = 1) ∧
      (∃ a b : TauCeti.HeisenbergGroup (ZMod 3), ⁅a, b⁆ ≠ 1) ∧
      LieRing.IsBoundedEngel 2
        (Group.LowerCentralLieRing (TauCeti.HeisenbergGroup (ZMod 3))) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hexp : ∀ g : TauCeti.HeisenbergGroup (ZMod 3), g ^ 3 = 1 := by
    intro g
    rw [TauCeti.HeisenbergGroup.pow_eq]
    ext
    · rw [TauCeti.HeisenbergGroup.one_x]; simp [nsmul_eq_mul, h3]
    · rw [TauCeti.HeisenbergGroup.one_y]; simp [nsmul_eq_mul, h3]
    · rw [TauCeti.HeisenbergGroup.one_z]
      have hch : Nat.choose 3 2 = 3 := by decide
      rw [hch]; simp [nsmul_eq_mul, h3]
  have hnonab : ∃ a b : TauCeti.HeisenbergGroup (ZMod 3), ⁅a, b⁆ ≠ 1 := by
    refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
    intro h
    have hz := congrArg TauCeti.HeisenbergGroup.z h
    rw [TauCeti.HeisenbergGroup.commutatorElement_eq, TauCeti.HeisenbergGroup.one_z] at hz
    simp at hz
  exact ⟨hexp, hnonab, (sanovMagnus_primeExponentP_pMinusOneEngel Nat.prime_three hexp).2⟩

end PaperLib.GroupTheory.Exponent
