/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KazhdanLusztigPolynomial.BruhatKernel
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ReflectionPerm

/-!
# Transport of Coxeter Combinatorics, Kazhdan--Lusztig Polynomials, and Weyl Groups

This module transports Coxeter lengths, Bruhat order, Kazhdan--Lusztig polynomials `cs.klPoly`,
longest elements, and Weyl-group isomorphisms across bijections of simple indices and root systems.
-/

public section

open CoxeterSystem TauCeti PaperLib
open scoped Polynomial

namespace LieModule

section CoxeterTransport

private lemma coxeter_wordProd_map {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (l : List B₀) : eW (cs₀.wordProd l) = cs.wordProd (l.map eb) := by
  induction l with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons, CoxeterSystem.wordProd_cons, map_mul, heW, ih]

private lemma coxeter_length_le_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (w : W₀) : cs.length (eW w) ≤ cs₀.length w := by
  obtain ⟨l, hl_red, hl_prod⟩ := cs₀.exists_isReduced w
  have hmap : cs.wordProd (l.map eb) = eW w := by
    rw [← coxeter_wordProd_map cs₀ cs eb eW heW l, hl_prod]
  have hle : cs.length (cs.wordProd (l.map eb)) ≤ (l.map eb).length :=
    cs.length_wordProd_le (l.map eb)
  rw [hmap, List.length_map] at hle
  have hlen : l.length = cs₀.length w := by
    rw [hl_prod]
    exact hl_red.eq.symm
  exact hle.trans_eq hlen

/-- A multiplicative equivalence sending simple reflections to simple reflections preserves
Coxeter length. -/
theorem coxeter_length_map_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (w : W₀) : cs.length (eW w) = cs₀.length w := by
  have heW_symm : ∀ j : B, eW.symm (cs.simple j) = cs₀.simple (eb.symm j) := fun j ↦ by
    apply eW.injective
    rw [eW.apply_symm_apply, heW, eb.apply_symm_apply]
  refine le_antisymm (coxeter_length_le_of_mulEquiv cs₀ cs eb eW heW w) ?_
  simpa using coxeter_length_le_of_mulEquiv cs cs₀ eb.symm eW.symm heW_symm (eW w)

private lemma coxeter_isLeftDescent_map_iff {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (w : W₀) (i : B₀) :
    cs.IsLeftDescent (eW w) (eb i) ↔ cs₀.IsLeftDescent w i := by
  rw [cs.isLeftDescent_iff, cs₀.isLeftDescent_iff, ← heW, ← map_mul,
    coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW,
    coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW]

private lemma coxeter_bruhatLE_map_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    {x y : W₀} (hxy : cs₀.BruhatLE x y) : cs.BruhatLE (eW x) (eW y) := by
  obtain ⟨l, hl_red, hl_prod⟩ := cs₀.exists_isReduced y
  have hl_map_red : cs.IsReduced (l.map eb) := by
    rw [CoxeterSystem.IsReduced, List.length_map, ← hl_red.eq,
      ← coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW (cs₀.wordProd l),
      coxeter_wordProd_map cs₀ cs eb eW heW l]
  obtain ⟨s, hs_sub, hs_prod⟩ :=
    (cs₀.bruhatLE_iff_exists_sublist_wordProd_eq hl_red).mp (hl_prod.symm ▸ hxy)
  rw [hl_prod, coxeter_wordProd_map cs₀ cs eb eW heW l,
    cs.bruhatLE_iff_exists_sublist_wordProd_eq hl_map_red]
  refine ⟨s.map eb, hs_sub.map eb, ?_⟩
  rw [← coxeter_wordProd_map cs₀ cs eb eW heW s, hs_prod]

/-- A multiplicative equivalence sending simple reflections to simple reflections preserves
Bruhat order. -/
theorem coxeter_bruhatLE_map_iff_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (x y : W₀) : cs.BruhatLE (eW x) (eW y) ↔ cs₀.BruhatLE x y := by
  have heW_symm : ∀ j : B, eW.symm (cs.simple j) = cs₀.simple (eb.symm j) := fun j ↦ by
    apply eW.injective
    rw [eW.apply_symm_apply, heW, eb.apply_symm_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ coxeter_bruhatLE_map_of_mulEquiv cs₀ cs eb eW heW h⟩
  simpa using coxeter_bruhatLE_map_of_mulEquiv cs cs₀ eb.symm eW.symm heW_symm h

private lemma coxeter_soergelRPoly_map_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (S : Type*) [CommRing S] (x y : W₀) :
    cs.soergelRPoly S (eW x) (eW y) = cs₀.soergelRPoly S x y := by
  classical
  induction hn : cs₀.length y generalizing x y with
  | zero =>
    obtain rfl := cs₀.length_eq_zero_iff.mp hn
    rw [map_one, cs.soergelRPoly_one_right, cs₀.soergelRPoly_one_right]
    simp [eW.map_eq_one_iff]
  | succ n ih =>
    obtain ⟨i, hi⟩ :=
      cs₀.exists_leftDescent_of_ne_one (w := y) (fun h ↦ by subst h; simp at hn)
    let u := cs₀.simple i * y
    have hu_eq : y = cs₀.simple i * u := by
      simp [u, cs₀.simple_mul_simple_cancel_left]
    have hu_len : cs₀.length u = n := by
      have hlen : cs₀.length u + 1 = cs₀.length y := cs₀.isLeftDescent_iff.mp hi
      omega
    have hu_nd : ¬cs₀.IsLeftDescent u i := cs₀.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
    have hu_nd' : ¬cs.IsLeftDescent (eW u) (eb i) :=
      fun h ↦ hu_nd ((coxeter_isLeftDescent_map_iff cs₀ cs eb eW heW u i).mp h)
    rw [hu_eq, map_mul, heW, cs.soergelRPoly_simple_mul S hu_nd',
      cs₀.soergelRPoly_simple_mul S hu_nd, ← heW, ← map_mul, ih (cs₀.simple i * x) u hu_len,
      ih x u hu_len]
    simp only [coxeter_isLeftDescent_map_iff cs₀ cs eb eW heW x i]

private lemma coxeter_bruhatRPoly_map_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (x y : W₀) : cs.bruhatRPoly (eW x) (eW y) = cs₀.bruhatRPoly x y := by
  classical
  rw [cs.bruhatRPoly_def, cs₀.bruhatRPoly_def,
    coxeter_bruhatLE_map_iff_of_mulEquiv cs₀ cs eb eW heW x y,
    coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW x,
    coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW y,
    coxeter_soergelRPoly_map_of_mulEquiv cs₀ cs eb eW heW ℤ x y]

private noncomputable def bruhatPosetOrderIso {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i)) :
    cs₀.BruhatPoset ≃o cs.BruhatPoset where
  toFun a := cs.toBruhatPoset (eW a.ofBruhatPoset)
  invFun b := cs₀.toBruhatPoset (eW.symm b.ofBruhatPoset)
  left_inv a := by simp
  right_inv b := by simp
  map_rel_iff' {a b} := by
    change cs.toBruhatPoset (eW a.ofBruhatPoset) ≤ cs.toBruhatPoset (eW b.ofBruhatPoset) ↔ a ≤ b
    rw [cs.toBruhatPoset_le_iff, cs₀.bruhatPoset_le_iff]
    exact coxeter_bruhatLE_map_iff_of_mulEquiv cs₀ cs eb eW heW a.ofBruhatPoset b.ofBruhatPoset

private lemma bruhatPosetOrderIso_relRank {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (a b : cs₀.BruhatPoset) :
    IncidenceAlgebra.relRank
        (bruhatPosetOrderIso cs₀ cs eb eW heW a)
        (bruhatPosetOrderIso cs₀ cs eb eW heW b) =
      IncidenceAlgebra.relRank a b := by
  rw [relRank_bruhatPoset, relRank_bruhatPoset]
  have h1 : (bruhatPosetOrderIso cs₀ cs eb eW heW b).ofBruhatPoset = eW b.ofBruhatPoset :=
    cs.ofBruhatPoset_toBruhatPoset _
  have h2 : (bruhatPosetOrderIso cs₀ cs eb eW heW a).ofBruhatPoset = eW a.ofBruhatPoset :=
    cs.ofBruhatPoset_toBruhatPoset _
  rw [h1, h2, coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW,
    coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW]

/-- A multiplicative equivalence sending simple reflections to simple reflections preserves
Kazhdan--Lusztig polynomials `cs.klPoly`. -/
theorem coxeter_klPoly_map_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    (x w : W₀) : cs.klPoly (eW x) (eW w) = cs₀.klPoly x w := by
  classical
  let eP := bruhatPosetOrderIso cs₀ cs eb eW heW
  let P₀ : IncidenceAlgebra ℤ[X] cs₀.BruhatPoset :=
    { toFun := fun a b ↦ cs.klIncidence (eP a) (eP b)
      eq_zero_of_not_le' := fun a b hab ↦
        cs.klIncidence.apply_eq_zero_of_not_le (fun hle ↦ hab (eP.map_rel_iff.mp hle)) }
  have hP₀_kls : IncidenceAlgebra.IsLeftKLS cs₀.bruhatPKernel P₀ := by
    have hK := cs.isLeftKLS_klIncidence
    rw [IncidenceAlgebra.isLeftKLS_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine IncidenceAlgebra.isGradeBounded_iff.mpr fun a b hab ↦ ?_
      rw [← bruhatPosetOrderIso_relRank cs₀ cs eb eW heW a b]
      exact hK.isGradeBounded.natDegree_le (eP.map_rel_iff.mpr hab)
    · refine IncidenceAlgebra.isUnitriangular_iff.mpr fun a ↦ ?_
      exact hK.isUnitriangular.apply_self (eP a)
    · refine IncidenceAlgebra.hasStrictHalfRankDegree_iff.mpr fun a b hab k hk ↦ ?_
      rw [← bruhatPosetOrderIso_relRank cs₀ cs eb eW heW a b] at hk
      exact hK.hasStrictHalfRankDegree.coeff_eq_zero (eP.lt_iff_lt.mpr hab) hk
    · refine IncidenceAlgebra.ext fun a b hab ↦ ?_
      rw [IncidenceAlgebra.gradeReflect_apply, IncidenceAlgebra.mul_apply]
      have hP₀_val : P₀ a b = cs.klIncidence (eP a) (eP b) := rfl
      rw [hP₀_val, ← bruhatPosetOrderIso_relRank cs₀ cs eb eW heW a b,
        ← IncidenceAlgebra.gradeReflect_apply, hK.gradeReflect_eq, IncidenceAlgebra.mul_apply]
      have hIcc : Finset.Icc (eP a) (eP b) = (Finset.Icc a b).map eP.toEmbedding := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_map, RelIso.coe_toEmbedding]
        constructor
        · intro ⟨hz1, hz2⟩
          refine ⟨eP.symm z, ⟨?_, ?_⟩, eP.apply_symm_apply z⟩
          · exact eP.map_rel_iff.mp (by simpa using hz1)
          · exact eP.map_rel_iff.mp (by simpa using hz2)
        · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
          exact ⟨eP.map_rel_iff.mpr hw1, eP.map_rel_iff.mpr hw2⟩
      rw [hIcc, Finset.sum_map]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [RelIso.coe_toEmbedding]
      have hez : (eP z).ofBruhatPoset = eW z.ofBruhatPoset := cs.ofBruhatPoset_toBruhatPoset _
      have hea : (eP a).ofBruhatPoset = eW a.ofBruhatPoset := cs.ofBruhatPoset_toBruhatPoset _
      rw [bruhatPKernel_apply, bruhatPKernel_apply, hea, hez,
        coxeter_bruhatRPoly_map_of_mulEquiv cs₀ cs eb eW heW]
      rfl
  have huniq : P₀ = cs₀.klIncidence := hP₀_kls.unique cs₀.isLeftKLS_klIncidence
  have hval := congrArg (fun f : IncidenceAlgebra ℤ[X] cs₀.BruhatPoset ↦
    f (cs₀.toBruhatPoset x) (cs₀.toBruhatPoset w)) huniq
  have hx : eP (cs₀.toBruhatPoset x) = cs.toBruhatPoset (eW x) := by
    dsimp [eP, bruhatPosetOrderIso]
    rw [cs₀.ofBruhatPoset_toBruhatPoset]
  have hw : eP (cs₀.toBruhatPoset w) = cs.toBruhatPoset (eW w) := by
    dsimp [eP, bruhatPosetOrderIso]
    rw [cs₀.ofBruhatPoset_toBruhatPoset]
  rw [cs.klPoly_def, cs₀.klPoly_def, ← hx, ← hw]
  exact hval

/-- A multiplicative equivalence sending simple reflections to simple reflections preserves
longest elements. -/
theorem coxeter_isLongest_map_of_mulEquiv {B₀ B W₀ W : Type*} [Group W₀] [Group W]
    {M₀ : CoxeterMatrix B₀} {M : CoxeterMatrix B}
    (cs₀ : CoxeterSystem M₀ W₀) (cs : CoxeterSystem M W)
    (eb : B₀ ≃ B) (eW : W₀ ≃* W) (heW : ∀ i : B₀, eW (cs₀.simple i) = cs.simple (eb i))
    {w₀ : W₀} (hw₀ : cs₀.IsLongest w₀) : cs.IsLongest (eW w₀) := by
  rw [CoxeterSystem.isLongest_iff]
  intro u
  obtain ⟨u₀, rfl⟩ := eW.surjective u
  rw [← map_mul, coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW,
    coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW,
    coxeter_length_map_of_mulEquiv cs₀ cs eb eW heW]
  exact hw₀.length_mul_add_length u₀

end CoxeterTransport

section WeylTransport

private noncomputable def permCongrMulEquiv {ι₀ ι : Type*} (e : ι₀ ≃ ι) :
    Equiv.Perm ι₀ ≃* Equiv.Perm ι where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by
    ext k
    change Equiv.permCongr e (σ * τ) k = (Equiv.permCongr e σ * Equiv.permCongr e τ) k
    simp only [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.symm_apply_apply]

private lemma permCongrMulEquiv_apply {ι₀ ι : Type*} (e : ι₀ ≃ ι)
    (σ : Equiv.Perm ι₀) (k : ι) :
    permCongrMulEquiv e σ k = e (σ (e.symm k)) := rfl

private lemma permCongr_range_eq {ι₀ ι R₀ R M₀ N₀ M N : Type*}
    [CommRing R₀] [CommRing R]
    [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₀] [Module R₀ N₀]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι₀ R₀ M₀ N₀) (Q : RootPairing ι R M N)
    (e : ι₀ ≃ ι)
    (h : ∀ i j : ι₀, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j)) :
    Subgroup.map (permCongrMulEquiv e).toMonoidHom P.weylGroupToPerm.range =
      Q.weylGroupToPerm.range := by
  rw [RootPairing.range_weylGroupToPerm, RootPairing.range_weylGroupToPerm,
    MonoidHom.map_closure]
  congr 1
  ext σ
  simp only [Set.mem_image, Set.mem_range, MulEquiv.coe_toMonoidHom, exists_exists_eq_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨e i, ?_⟩
    ext k
    have hk := h i (e.symm k)
    rw [Equiv.apply_symm_apply] at hk
    change Q.reflectionPerm (e i) k = permCongrMulEquiv e (P.reflectionPerm i) k
    rw [permCongrMulEquiv_apply, hk]
  · rintro ⟨j, rfl⟩
    refine ⟨e.symm j, ?_⟩
    ext k
    have hk := h (e.symm j) (e.symm k)
    simp only [Equiv.apply_symm_apply] at hk
    change permCongrMulEquiv e (P.reflectionPerm (e.symm j)) k = Q.reflectionPerm j k
    rw [permCongrMulEquiv_apply, hk]

private noncomputable def weylGroupToPermRangeEquiv {ι R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (Q : RootPairing ι R M N) (hQ : Function.Injective Q.weylGroupToPerm) :
    Q.weylGroup ≃* Q.weylGroupToPerm.range where
  toEquiv := Equiv.ofBijective Q.weylGroupToPerm.rangeRestrict
    ⟨fun _ _ hab ↦ hQ (congrArg Subtype.val hab), Q.weylGroupToPerm.rangeRestrict_surjective⟩
  map_mul' := Q.weylGroupToPerm.rangeRestrict.map_mul

/-- Two root pairings with a root-index bijection intertwining their reflection permutations and
with faithful Weyl actions on root indices have canonically isomorphic Weyl groups sending
`weylGroup.ofIdx P i` to `weylGroup.ofIdx Q (e i)`. -/
noncomputable def weylGroupEquivOfIndexEquiv {ι₀ ι R₀ R M₀ N₀ M N : Type*}
    [CommRing R₀] [CommRing R]
    [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₀] [Module R₀ N₀]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι₀ R₀ M₀ N₀) (Q : RootPairing ι R M N)
    (e : ι₀ ≃ ι)
    (h : ∀ i j : ι₀, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j))
    (hP : Function.Injective P.weylGroupToPerm)
    (hQ : Function.Injective Q.weylGroupToPerm) :
    P.weylGroup ≃* Q.weylGroup :=
  let hrange := permCongr_range_eq P Q e h
  let f : P.weylGroup →* Q.weylGroupToPerm.range :=
    { toFun := fun g ↦
        ⟨permCongrMulEquiv e (P.weylGroupToPerm g), hrange ▸ Subgroup.mem_map_of_mem _ ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (by
        change permCongrMulEquiv e (P.weylGroupToPerm 1) = 1
        simp only [map_one])
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by
        change permCongrMulEquiv e (P.weylGroupToPerm (g₁ * g₂)) =
          permCongrMulEquiv e (P.weylGroupToPerm g₁) * permCongrMulEquiv e (P.weylGroupToPerm g₂)
        simp only [map_mul]) }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun g₁ g₂ h12 ↦ hP ((permCongrMulEquiv e).injective (congrArg Subtype.val h12)), ?_⟩
    rintro ⟨σ, hσ⟩
    rw [← hrange] at hσ
    obtain ⟨_, ⟨g, rfl⟩, hgs⟩ := hσ
    exact ⟨g, Subtype.ext hgs⟩
  let eP : P.weylGroup ≃* Q.weylGroupToPerm.range :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_mul' := f.map_mul }
  eP.trans (weylGroupToPermRangeEquiv Q hQ).symm

@[simp]
theorem weylGroupEquivOfIndexEquiv_ofIdx {ι₀ ι R₀ R M₀ N₀ M N : Type*}
    [CommRing R₀] [CommRing R]
    [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₀] [Module R₀ N₀]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι₀ R₀ M₀ N₀) (Q : RootPairing ι R M N)
    (e : ι₀ ≃ ι)
    (h : ∀ i j : ι₀, e (P.reflectionPerm i j) = Q.reflectionPerm (e i) (e j))
    (hP : Function.Injective P.weylGroupToPerm)
    (hQ : Function.Injective Q.weylGroupToPerm) (i : ι₀) :
    weylGroupEquivOfIndexEquiv P Q e h hP hQ (RootPairing.weylGroup.ofIdx P i) =
      RootPairing.weylGroup.ofIdx Q (e i) := by
  apply hQ
  let hrange := permCongr_range_eq P Q e h
  let y : Q.weylGroupToPerm.range :=
    ⟨permCongrMulEquiv e (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i)),
      hrange ▸ Subgroup.mem_map_of_mem _ ⟨RootPairing.weylGroup.ofIdx P i, rfl⟩⟩
  have he : Q.weylGroupToPerm ((weylGroupToPermRangeEquiv Q hQ).symm y) = y.1 :=
    congrArg Subtype.val ((weylGroupToPermRangeEquiv Q hQ).apply_symm_apply y)
  change Q.weylGroupToPerm ((weylGroupToPermRangeEquiv Q hQ).symm y) = _
  rw [he]
  ext k
  have hk := h i (e.symm k)
  rw [Equiv.apply_symm_apply] at hk
  change permCongrMulEquiv e (P.weylGroupToPerm (RootPairing.weylGroup.ofIdx P i)) k =
    Q.weylGroupToPerm (RootPairing.weylGroup.ofIdx Q (e i)) k
  rw [permCongrMulEquiv_apply, RootPairing.weylGroupToPerm_ofIdx_apply,
    RootPairing.weylGroupToPerm_ofIdx_apply, hk]

end WeylTransport

end LieModule
