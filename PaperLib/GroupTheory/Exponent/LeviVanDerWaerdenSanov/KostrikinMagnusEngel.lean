/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Commutator.GradedLie
public import PaperLib.GroupTheory.Exponent.LeviVanDerWaerdenSanov.BurnsideBoundedExponent
public import PaperLib.GroupTheory.Exponent.LeviVanDerWaerdenSanov.MagnusPowerSeries
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Kostrikin--Magnus $(p - 1)$-Engel Theorem for Groups of Prime Exponent

This module transfers the Magnus--Higman deletion congruence for `burnsideTestWord p` from
`FreeGroup (Fin p)` into the associated lower central Lie ring `Group.LowerCentralLieRing G`,
proves the Jacobi-shift word decomposition modulo $\gamma_p(F_p)$, and establishes the
Kostrikin--Magnus $(p - 1)$-Engel theorem
`PaperLib.GroupTheory.Exponent.associatedLieRing_exponentP_engelPSubOne` and its adjoint operator
form under standard Lean axioms.

## Main definitions

* `PaperLib.GroupTheory.Exponent.iterRightLie`: right-nested Lie bracket along a list.

## Main results

* `PaperLib.GroupTheory.Exponent.lowerCentralLieRing_nsmul_eq_zero`: bounded exponent $n$
  annihilates the associated Lie ring $\mathcal{L}(G)$.
* `PaperLib.GroupTheory.Exponent.iterRightLie_nil`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_cons`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_append`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_replicate`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_zero`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_add`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_neg`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_sub`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_nsmul`,
  `PaperLib.GroupTheory.Exponent.iterRightLie_zsmul`: equational and additive API for
  `iterRightLie`.
* `PaperLib.GroupTheory.Exponent.burnsideTestWord_eq_prod_mul_rem`: Jacobi-shift expansion of
  `burnsideTestWord p` modulo $\gamma_p(F_p)$.
* `PaperLib.GroupTheory.Exponent.associatedLieRing_exponentP_engelPSubOne`: $(p - 1)$-Engel
  identity $(\mathrm{ad}\, x)^{p - 1}(y) = 0$ on $\mathcal{L}(G)$ for prime exponent $p$.
* `PaperLib.GroupTheory.Exponent.toEnd_pow_sub_one_eq_zero_of_exponent_prime`: adjoint operator
  formulation `LieModule.toEnd ℤ (Group.LowerCentralLieRing G) (Group.LowerCentralLieRing G) x ^
  (p - 1) = 0`.

## References

* W. Magnus, *A connection between the Baker-Hausdorff formula and a problem of Burnside* (1950),
  Annals of Mathematics 52, 111--126.
* A. I. Kostrikin, *On Burnside's problem* (1959), Izvestiya Akademii Nauk SSSR. Seriya
  Matematicheskaya 23, 3--34.
* M. Lazard, *Sur les groupes nilpotents et les anneaux de Lie* (1954), Annales Scientifiques de
  l'École Normale Supérieure 71, 101--190.
* [J. E. Humphreys, *Introduction to Lie algebras and representation theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, Ch. I, Sections 1--3, MR323842.
* M. Vaughan-Lee, *The Restricted Burnside Problem* (1993), London Mathematical Society Monographs
  8, Chapters 2--3.
* [N. Bourbaki, *Lie groups and Lie algebras. Chapters 1--3*][bourbaki1975] (1998), Elements of
  Mathematics, Ch. II, Sections 4--6, ISBN 3-540-64242-0, MR1728312.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. I, Sections 6,
  12, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Burnside problem, Engel identity, associated Lie ring, lower central series, Kostrikin, Magnus
-/

namespace PaperLib.GroupTheory.Exponent

open _root_.GroupTheory.BrieskornSanovSpecker
open scoped commutatorElement

public section

/-! ### 1. Torsion of the Associated Lie Ring and Graded Free-Group Operators -/

/-- If $G$ has exponent dividing $n$, then $n \cdot x = 0$ for every element $x$ of
$\mathcal{L}(G)$. -/
theorem lowerCentralLieRing_nsmul_eq_zero {G : Type*} [Group G] {n : ℕ}
    (hG : HasExponentDividing G n) (x : Group.LowerCentralLieRing G) : n • x = 0 := by
  let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
  have hpiece : ∀ m (u : hF.GradedPiece m), n • u = 0 := fun m u ↦ by
    obtain ⟨a, rfl⟩ := hF.gradedSymbol_surjective m u
    have ha : a ^ n = 1 := Subtype.ext (by simp [hG.pow_eq_one (a : G)])
    rw [← hF.gradedSymbol_pow, ha, hF.gradedSymbol_one]
  have hall : ∀ y : hF.AssociatedGraded, n • y = 0 := fun y ↦ by
    refine hF.induction_on (x := y) (nsmul_zero _) (fun m u ↦ ?_) fun a b ha hb ↦ ?_
    · rw [← map_nsmul, hpiece m u, map_zero]
    · rw [nsmul_add, ha, hb, add_zero]
  exact hall x

section GradedFreeGroup

private abbrev lcsFilt (G : Type*) [Group G] :=
  PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)

private def spanEvalSym (p m : ℕ) : AddSubgroup ((lcsFilt (FreeGroup (Fin p))).GradedPiece m) :=
  AddSubgroup.closure
    {u | ∃ (l : List (Fin p)) (hl : l.length = m) (a : Fin p),
      u = (lcsFilt (FreeGroup (Fin p))).gradedSymbol m
        ⟨evalSymComm l a, hl ▸ evalSymComm_mem_lowerCentralSeries l a⟩}

private lemma spanEvalSym_zero_eq_top (p : ℕ) : spanEvalSym p 0 = ⊤ := by
  let F := FreeGroup (Fin p); let hF := lcsFilt F
  rw [eq_top_iff]; rintro u -; obtain ⟨⟨g, hg⟩, rfl⟩ := hF.gradedSymbol_surjective 0 u
  induction g using FreeGroup.induction_on with
  | one =>
    rw [show (⟨1, hg⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries 0)) = 1 from rfl,
      hF.gradedSymbol_one]
    exact (spanEvalSym p 0).zero_mem
  | of a =>
    refine AddSubgroup.subset_closure ⟨[], rfl, a, ?_⟩
    congr 1; exact Subtype.ext (evalSymComm_nil a).symm
  | inv_of a ih =>
    rw [show (⟨(FreeGroup.of a)⁻¹, hg⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries 0)) =
      (⟨FreeGroup.of a, by simp⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries 0))⁻¹ from rfl,
      hF.gradedSymbol_inv]
    exact (spanEvalSym p 0).neg_mem (ih (by simp))
  | mul x y ihx ihy =>
    rw [show (⟨x * y, hg⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries 0)) =
      (⟨x, by simp⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries 0)) * ⟨y, by simp⟩ from rfl,
      hF.gradedSymbol_mul]
    exact (spanEvalSym p 0).add_mem (ihx (by simp)) (ihy (by simp))

private lemma spanEvalSym_eq_top (p m : ℕ) : spanEvalSym p m = ⊤ := by
  let F := FreeGroup (Fin p); let hF := lcsFilt F
  induction m with
  | zero => exact spanEvalSym_zero_eq_top p
  | succ m ih =>
    let B (u : hF.GradedPiece 0) (v : hF.GradedPiece m) : hF.GradedPiece (m + 1) :=
      hF.gradedPieceCongr (by omega) (hF.gradedBracketBilin 0 m u v)
    have hB_mem : ∀ u ∈ spanEvalSym p 0, ∀ v ∈ spanEvalSym p m,
        B u v ∈ spanEvalSym p (m + 1) := by
      intro u hu v hv
      induction hu using AddSubgroup.closure_induction with
      | zero => simp [B, (spanEvalSym p (m + 1)).zero_mem]
      | add _ _ _ _ ih1 ih2 =>
        simpa [B, map_add] using (spanEvalSym p (m + 1)).add_mem ih1 ih2
      | neg _ _ ih1 => simpa [B, map_neg] using (spanEvalSym p (m + 1)).neg_mem ih1
      | mem _ hu0 =>
        rcases hu0 with ⟨l₀, hl₀, b, rfl⟩
        have hl0_nil : l₀ = [] := List.length_eq_zero_iff.mp hl₀
        subst hl0_nil
        induction hv using AddSubgroup.closure_induction with
        | zero => simp [B, (spanEvalSym p (m + 1)).zero_mem]
        | add _ _ _ _ ih1 ih2 =>
          simpa [B, map_add] using (spanEvalSym p (m + 1)).add_mem ih1 ih2
        | neg _ _ ih1 => simpa [B, map_neg] using (spanEvalSym p (m + 1)).neg_mem ih1
        | mem _ hvm =>
          rcases hvm with ⟨l, hl, a, rfl⟩
          refine AddSubgroup.subset_closure ⟨b :: l, by simp [hl], a, ?_⟩
          dsimp only [B]
          rw [hF.gradedBracketBilin_gradedSymbol, hF.gradedPieceCongr_gradedSymbol]
          congr 1; exact Subtype.ext (by simp [evalSymComm_nil, evalSymComm_cons])
    have hcomm_sub : Subgroup.closure {x : F | ∃ a ∈ (⊤ : Subgroup F),
        ∃ b ∈ (⊤ : Subgroup F).lowerCentralSeries m, ⁅a, b⁆ = x} =
        (⊤ : Subgroup F).lowerCentralSeries (m + 1) := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm, Subgroup.commutator_def]
    rw [eq_top_iff]; rintro u -; obtain ⟨⟨g, hg⟩, rfl⟩ := hF.gradedSymbol_surjective (m + 1) u
    have hg' := hcomm_sub.symm ▸ hg
    induction hg' using Subgroup.closure_induction with
    | one =>
      rw [show (⟨1, hg⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries (m + 1))) = 1 from rfl,
        hF.gradedSymbol_one]
      exact (spanEvalSym p (m + 1)).zero_mem
    | mul x y hx hy ihx ihy =>
      have hx' := hcomm_sub ▸ hx
      have hy' := hcomm_sub ▸ hy
      rw [show (⟨x * y, hg⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries (m + 1))) =
        ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl, hF.gradedSymbol_mul]
      exact (spanEvalSym p (m + 1)).add_mem (ihx hx') (ihy hy')
    | inv x hx ihx =>
      have hx' := hcomm_sub ▸ hx
      rw [show (⟨x⁻¹, hg⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries (m + 1))) = ⟨x, hx'⟩⁻¹ from rfl,
        hF.gradedSymbol_inv]
      exact (spanEvalSym p (m + 1)).neg_mem (ihx hx')
    | mem _ hmem =>
      rcases hmem with ⟨x, _, y, hy, rfl⟩
      have hmemB := hB_mem (hF.gradedSymbol 0 ⟨x, by simp⟩)
        (spanEvalSym_zero_eq_top p ▸ AddSubgroup.mem_top _)
        (hF.gradedSymbol m ⟨y, hy⟩) (ih ▸ AddSubgroup.mem_top _)
      dsimp only [B] at hmemB
      rwa [hF.gradedBracketBilin_gradedSymbol, hF.gradedPieceCongr_gradedSymbol] at hmemB

private lemma hom_map_lowerCentralSeries_le {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (m : ℕ) :
    ((⊤ : Subgroup G).lowerCentralSeries m).map φ ≤ (⊤ : Subgroup H).lowerCentralSeries m :=
  (Subgroup.map_lowerCentralSeries ⊤ φ m).trans_le (Subgroup.lowerCentralSeries_mono m le_top)

private noncomputable def opE {p : ℕ} (j : Fin p) (m : ℕ) :
    Module.End ℤ ((lcsFilt (FreeGroup (Fin p))).GradedPiece m) :=
  (lcsFilt _).gradedPieceMap (lcsFilt _) (freeGroupDel j)
    (fun k ↦ hom_map_lowerCentralSeries_le (freeGroupDel j) k) m

private noncomputable def opD {p : ℕ} (j : Fin p) (m : ℕ) :
    Module.End ℤ ((lcsFilt (FreeGroup (Fin p))).GradedPiece m) := 1 - opE j m

private noncomputable def compD {p : ℕ} (m : ℕ) :
    List (Fin p) → Module.End ℤ ((lcsFilt (FreeGroup (Fin p))).GradedPiece m)
  | [] => 1 | j :: js => compD m js * opD j m

private lemma opE_comm {p : ℕ} (i j : Fin p) (m : ℕ) :
    opE i m * opE j m = opE j m * opE i m := by
  dsimp [opE]; rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
  have h1 : (freeGroupDel i).comp (freeGroupDel j) = (freeGroupDel j).comp (freeGroupDel i) :=
    MonoidHom.ext fun w ↦ freeGroupDel_comm i j w
  rw [← (lcsFilt (FreeGroup (Fin p))).gradedPieceMap_comp,
    ← (lcsFilt (FreeGroup (Fin p))).gradedPieceMap_comp]
  congr 1

private lemma opD_comm {p : ℕ} (i j : Fin p) (m : ℕ) :
    opD i m * opD j m = opD j m * opD i m := by
  dsimp [opD]
  calc (1 - opE i m) * (1 - opE j m)
      = 1 - opE i m - opE j m + opE i m * opE j m := by
          simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
    _ = 1 - opE j m - opE i m + opE j m * opE i m := by rw [opE_comm]; abel
    _ = (1 - opE j m) * (1 - opE i m) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one]; abel

private lemma opD_compD_comm {p : ℕ} (i : Fin p) (m : ℕ) (js : List (Fin p)) :
    opD i m * compD m js = compD m js * opD i m := by
  induction js with
  | nil => simp [compD]
  | cons j js ih => rw [compD, ← mul_assoc, ih, mul_assoc, opD_comm i j m, ← mul_assoc]

private lemma compD_apply_eq_zero_of_mem {p m : ℕ} {js : List (Fin p)} {j : Fin p} (hj : j ∈ js)
    {u : (lcsFilt (FreeGroup (Fin p))).GradedPiece m} (hu : opD j m u = 0) : compD m js u = 0 := by
  induction js with
  | nil => simp at hj
  | cons a as ih =>
    rw [compD, mul_apply_eq_comp]
    rcases List.mem_cons.mp hj with rfl | hjas
    · rw [hu, map_zero]
    · rw [← mul_apply_eq_comp, ← opD_compD_comm, mul_apply_eq_comp, ih hjas, map_zero]

private lemma opD_gradedSymbol_eq_self_of_del {p m : ℕ} {j : Fin p} {w : FreeGroup (Fin p)}
    (hw : w ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries m)
    (hdel : freeGroupDel j w = 1) :
    opD j m ((lcsFilt (FreeGroup (Fin p))).gradedSymbol m ⟨w, hw⟩) =
      (lcsFilt (FreeGroup (Fin p))).gradedSymbol m ⟨w, hw⟩ := by
  rw [opD, LinearMap.sub_apply, one_apply_eq_self, opE,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol]
  have hmem := hom_map_lowerCentralSeries_le (freeGroupDel j) m
    (Subgroup.mem_map_of_mem (freeGroupDel j) hw)
  rw [show (⟨freeGroupDel j w, hmem⟩ : ↥((⊤ : Subgroup _).lowerCentralSeries m)) = 1 from
    Subtype.ext hdel, (lcsFilt (FreeGroup (Fin p))).gradedSymbol_one, sub_zero]

private lemma opD_gradedSymbol_eq_zero_of_del {p m : ℕ} {j : Fin p} {w : FreeGroup (Fin p)}
    (hw : w ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries m)
    (hdel : freeGroupDel j w = w) :
    opD j m ((lcsFilt (FreeGroup (Fin p))).gradedSymbol m ⟨w, hw⟩) = 0 := by
  rw [opD, LinearMap.sub_apply, one_apply_eq_self, opE,
    PaperLib.Subgroup.IsStronglyCentralFiltration.gradedPieceMap_gradedSymbol]
  have hmem := hom_map_lowerCentralSeries_le (freeGroupDel j) m
    (Subgroup.mem_map_of_mem (freeGroupDel j) hw)
  rw [show (⟨freeGroupDel j w, hmem⟩ : ↥((⊤ : Subgroup _).lowerCentralSeries m)) = ⟨w, hw⟩ from
    Subtype.ext hdel, sub_self]

private lemma compD_eq_self_of_forall_opD {p m : ℕ} (js : List (Fin p))
    {u : (lcsFilt (FreeGroup (Fin p))).GradedPiece m}
    (hD : ∀ j ∈ js, opD j m u = u) : compD m js u = u := by
  induction js with
  | nil => simp [compD]
  | cons j js ih =>
    rw [compD, mul_apply_eq_comp, hD j List.mem_cons_self,
      ih fun k hk ↦ hD k (List.mem_cons_of_mem j hk)]

private lemma compD_finRange_evalSymComm_all {p m : ℕ} {l : List (Fin p)} (hl : l.length = m)
    {a : Fin p} (hall : ∀ j : Fin p, j ∈ a :: l) :
    compD m (List.finRange p)
        ((lcsFilt (FreeGroup (Fin p))).gradedSymbol m
          ⟨evalSymComm l a, hl ▸ evalSymComm_mem_lowerCentralSeries l a⟩) =
      (lcsFilt (FreeGroup (Fin p))).gradedSymbol m
        ⟨evalSymComm l a, hl ▸ evalSymComm_mem_lowerCentralSeries l a⟩ :=
  compD_eq_self_of_forall_opD _ fun j _ ↦
    opD_gradedSymbol_eq_self_of_del _ (freeGroupDel_evalSymComm_mem (hall j))

private lemma compD_finRange_evalSymComm_not_all {p m : ℕ} {l : List (Fin p)} (hl : l.length = m)
    {a : Fin p} (hnot : ∃ j : Fin p, j ∉ a :: l) :
    compD m (List.finRange p)
        ((lcsFilt (FreeGroup (Fin p))).gradedSymbol m
          ⟨evalSymComm l a, hl ▸ evalSymComm_mem_lowerCentralSeries l a⟩) = 0 :=
  let ⟨j, hj⟩ := hnot
  compD_apply_eq_zero_of_mem (List.mem_finRange j)
    (opD_gradedSymbol_eq_zero_of_del _ (freeGroupDel_evalSymComm_not_mem hj))

private lemma compD_eq_self_of_del_eq_one {p m : ℕ} {w : FreeGroup (Fin p)}
    (hw : w ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries m)
    (hdel : ∀ j : Fin p, freeGroupDel j w = 1) :
    compD m (List.finRange p) ((lcsFilt (FreeGroup (Fin p))).gradedSymbol m ⟨w, hw⟩) =
      (lcsFilt (FreeGroup (Fin p))).gradedSymbol m ⟨w, hw⟩ :=
  compD_eq_self_of_forall_opD _ fun j _ ↦ opD_gradedSymbol_eq_self_of_del hw (hdel j)

private lemma exists_not_mem_of_length_lt {p : ℕ} {xs : List (Fin p)} (h : xs.length < p) :
    ∃ j : Fin p, j ∉ xs := by
  by_contra hall; push Not at hall
  have hsub : (Finset.univ : Finset (Fin p)) ⊆ xs.toFinset :=
    fun j _ ↦ List.mem_toFinset.mpr (hall j)
  have hcard : p ≤ xs.toFinset.card := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
  have := hcard.trans xs.toFinset_card_le; omega

private lemma burnsideTestWord_mem_lcs_sub_one {p : ℕ} :
    burnsideTestWord p ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries (p - 1) := by
  have hstep : ∀ m ≤ p - 1,
      burnsideTestWord p ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries m := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hmem := ih (by omega)
      rw [← (lcsFilt (FreeGroup (Fin p))).gradedSymbol_eq_zero_iff m ⟨burnsideTestWord p, hmem⟩,
        ← compD_eq_self_of_del_eq_one hmem freeGroupDel_burnsideTestWord_eq_one]
      have hcomp : ∀ u ∈ spanEvalSym p m, compD m (List.finRange p) u = 0 := by
        intro u hu
        induction hu using AddSubgroup.closure_induction with
        | zero => simp
        | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
        | neg x _ ihx => rw [map_neg, ihx, neg_zero]
        | mem _ hgen =>
          rcases hgen with ⟨l, hl, a, rfl⟩
          exact compD_finRange_evalSymComm_not_all hl
            (exists_not_mem_of_length_lt (by rw [List.length_cons, hl]; omega))
      exact hcomp _ (spanEvalSym_eq_top p m ▸ AddSubgroup.mem_top _)
  exact hstep (p - 1) le_rfl

private def fullSpanEvalSym (p m : ℕ) :
    AddSubgroup ((lcsFilt (FreeGroup (Fin p))).GradedPiece m) :=
  AddSubgroup.closure
    {u | ∃ (l : List (Fin p)) (hl : l.length = m) (a : Fin p), (∀ j : Fin p, j ∈ a :: l) ∧
      u = (lcsFilt (FreeGroup (Fin p))).gradedSymbol m
        ⟨evalSymComm l a, hl ▸ evalSymComm_mem_lowerCentralSeries l a⟩}

private lemma mem_fullSpanEvalSym_of_del_eq_one {p m : ℕ} {w : FreeGroup (Fin p)}
    (hw : w ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries m)
    (hdel : ∀ j : Fin p, freeGroupDel j w = 1) :
    (lcsFilt (FreeGroup (Fin p))).gradedSymbol m ⟨w, hw⟩ ∈ fullSpanEvalSym p m := by
  rw [← compD_eq_self_of_del_eq_one hw hdel]
  have hcomp : ∀ u ∈ spanEvalSym p m, compD m (List.finRange p) u ∈ fullSpanEvalSym p m := by
    intro u hu
    induction hu using AddSubgroup.closure_induction with
    | zero => simp [(fullSpanEvalSym p m).zero_mem]
    | add x y _ _ ihx ihy => rw [map_add]; exact (fullSpanEvalSym p m).add_mem ihx ihy
    | neg x _ ihx => rw [map_neg]; exact (fullSpanEvalSym p m).neg_mem ihx
    | mem _ hgen =>
      rcases hgen with ⟨l, hl, a, rfl⟩
      by_cases hall : ∀ j : Fin p, j ∈ a :: l
      · rw [compD_finRange_evalSymComm_all hl hall]
        exact AddSubgroup.subset_closure ⟨l, hl, a, hall, rfl⟩
      · have hnot : ∃ j : Fin p, j ∉ a :: l := by by_contra h; push Not at h; exact hall h
        rw [compD_finRange_evalSymComm_not_all hl hnot]; exact (fullSpanEvalSym p m).zero_mem
  exact hcomp _ (spanEvalSym_eq_top p m ▸ AddSubgroup.mem_top _)

end GradedFreeGroup

/-! ### 2. Jacobi-Shift Linearization and Word Decomposition -/

section JacobiAndTransfer

/-- Right-nested Lie bracket `[x_1, [x_2, ..., [x_k, a]...]]` in a Lie ring `L`. -/
def iterRightLie {L : Type*} [LieRing L] : List L → L → L
  | [], a => a | x :: xs, a => ⁅x, iterRightLie xs a⁆

/-- Nil simplification for `iterRightLie`. -/
@[simp, grind =] theorem iterRightLie_nil {L : Type*} [LieRing L] (a : L) :
    iterRightLie [] a = a := by rw [iterRightLie]

/-- Cons simplification for `iterRightLie`. -/
@[simp, grind =] theorem iterRightLie_cons {L : Type*} [LieRing L] (x : L) (xs : List L)
    (a : L) : iterRightLie (x :: xs) a = ⁅x, iterRightLie xs a⁆ := by rw [iterRightLie]

/-- Concatenation law for `iterRightLie`. -/
@[simp, grind =] theorem iterRightLie_append {L : Type*} [LieRing L] (xs ys : List L) (a : L) :
    iterRightLie (xs ++ ys) a = iterRightLie xs (iterRightLie ys a) := by
  induction xs with | nil => simp | cons x xs ih => simp [ih]

/-- Iterated adjoint action as `iterRightLie` on a replicated list. -/
theorem iterRightLie_replicate {L : Type*} [LieRing L] (n : ℕ) (x y : L) :
    iterRightLie (List.replicate n x) y = Nat.iterate (fun z ↦ ⁅x, z⁆) n y := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, iterRightLie_cons, ih, Function.iterate_succ_apply']

/-- Right-nested Lie bracket preserves zero in the innermost argument. -/
@[simp, grind =] theorem iterRightLie_zero {L : Type*} [LieRing L] (xs : List L) :
    iterRightLie xs (0 : L) = 0 := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

/-- Additivity of `iterRightLie` in the innermost argument. -/
theorem iterRightLie_add {L : Type*} [LieRing L] (xs : List L) (a b : L) :
    iterRightLie xs (a + b) = iterRightLie xs a + iterRightLie xs b := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih, lie_add]

/-- Negation equivariance of `iterRightLie` in the innermost argument. -/
@[simp, grind =] theorem iterRightLie_neg {L : Type*} [LieRing L] (xs : List L) (a : L) :
    iterRightLie xs (-a) = -iterRightLie xs a := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih, lie_neg]

/-- Subtraction equivariance of `iterRightLie` in the innermost argument. -/
theorem iterRightLie_sub {L : Type*} [LieRing L] (xs : List L) (a b : L) :
    iterRightLie xs (a - b) = iterRightLie xs a - iterRightLie xs b := by
  rw [sub_eq_add_neg, iterRightLie_add, iterRightLie_neg, sub_eq_add_neg]

/-- Natural scalar multiplication equivariance of `iterRightLie` in the innermost argument. -/
theorem iterRightLie_nsmul {L : Type*} [LieRing L] (xs : List L) (n : ℕ) (a : L) :
    iterRightLie xs (n • a) = n • iterRightLie xs a := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih, lie_nsmul]

/-- Integer scalar multiplication equivariance of `iterRightLie` in the innermost argument. -/
theorem iterRightLie_zsmul {L : Type*} [LieRing L] (xs : List L) (k : ℤ) (a : L) :
    iterRightLie xs (k • a) = k • iterRightLie xs a := by
  induction xs with | nil => rfl | cons _ _ ih => simp [ih]

private lemma iterRightLie_jacobi_shift {α L : Type*} [LieRing L] (f : α → L)
    (ys ws : List α) (a x₀ : α) :
    ⁅iterRightLie (ws.map f) (f x₀), iterRightLie (ys.map f) (f a)⁆ ∈
      AddSubgroup.closure
        {z : L | ∃ zs : List α, zs.Perm (ws ++ a :: ys) ∧ z = iterRightLie (zs.map f) (f x₀)} := by
  induction ys generalizing ws with
  | nil =>
    rw [List.map_nil, iterRightLie_nil, ← neg_neg ⁅iterRightLie (ws.map f) (f x₀), f a⁆,
      lie_skew]
    refine AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨a :: ws, ?_, rfl⟩)
    simpa using (List.perm_middle (l₁ := ws) (a := a) (l₂ := [])).symm
  | cons b bs ih =>
    let S := AddSubgroup.closure
      {z : L | ∃ zs : List α, zs.Perm (ws ++ a :: b :: bs) ∧ z = iterRightLie (zs.map f) (f x₀)}
    rw [List.map_cons, iterRightLie_cons]
    have hjac : ⁅iterRightLie (ws.map f) (f x₀), ⁅f b, iterRightLie (bs.map f) (f a)⁆⁆ =
        ⁅f b, ⁅iterRightLie (ws.map f) (f x₀), iterRightLie (bs.map f) (f a)⁆⁆ -
          ⁅⁅f b, iterRightLie (ws.map f) (f x₀)⁆, iterRightLie (bs.map f) (f a)⁆ := by
      rw [lie_lie, sub_sub_cancel]
    rw [hjac]
    refine S.sub_mem ?_ ?_
    · have hmem : ∀ z ∈ AddSubgroup.closure {z : L | ∃ zs : List α,
          zs.Perm (ws ++ a :: bs) ∧ z = iterRightLie (zs.map f) (f x₀)}, ⁅f b, z⁆ ∈ S := by
        intro z hz
        induction hz using AddSubgroup.closure_induction with
        | zero => simp [S.zero_mem]
        | add _ _ _ _ h1 h2 => rw [lie_add]; exact S.add_mem h1 h2
        | neg _ _ h1 => rw [lie_neg]; exact S.neg_mem h1
        | mem _ hz =>
          rcases hz with ⟨zs, hperm, rfl⟩
          refine AddSubgroup.subset_closure ⟨b :: zs, (List.Perm.cons b hperm).trans ?_, rfl⟩
          have hp1 : (b :: (ws ++ [a] ++ bs)).Perm (ws ++ [a] ++ b :: bs) := List.perm_middle.symm
          simpa [List.append_assoc] using hp1
      exact hmem _ (ih ws)
    · have hih := ih (b :: ws)
      change ⁅iterRightLie ((b :: ws).map f) (f x₀), iterRightLie (bs.map f) (f a)⁆ ∈ _ at hih
      refine AddSubgroup.closure_mono ?_ hih
      rintro z ⟨zs, hperm, rfl⟩
      refine ⟨zs, hperm.trans ?_, rfl⟩
      have hp1 : (b :: (ws ++ [a] ++ bs)).Perm (ws ++ [a] ++ b :: bs) := List.perm_middle.symm
      simpa [List.append_assoc] using hp1

private lemma lowerCentralLieOf_gradedSymbol_congr {G : Type*} [Group G] {a b : ℕ} (hab : a = b)
    (g : G) (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries a) :
    Group.lowerCentralLieOf G a ((lcsFilt G).gradedSymbol a ⟨g, hg⟩) =
      Group.lowerCentralLieOf G b ((lcsFilt G).gradedSymbol b ⟨g, hab ▸ hg⟩) := by
  subst hab; rfl

private lemma lowerCentralLieOf_evalSymComm {p : ℕ} (l : List (Fin p)) (a : Fin p) :
    Group.lowerCentralLieOf (FreeGroup (Fin p)) l.length
        ((lcsFilt (FreeGroup (Fin p))).gradedSymbol l.length
          ⟨evalSymComm l a, evalSymComm_mem_lowerCentralSeries l a⟩) =
      iterRightLie (l.map fun j ↦ Group.lowerCentralLieOf (FreeGroup (Fin p)) 0
          ((lcsFilt (FreeGroup (Fin p))).gradedSymbol 0 ⟨FreeGroup.of j, by simp⟩))
        (Group.lowerCentralLieOf (FreeGroup (Fin p)) 0
          ((lcsFilt (FreeGroup (Fin p))).gradedSymbol 0 ⟨FreeGroup.of a, by simp⟩)) := by
  induction l with
  | nil =>
    simp only [List.length_nil, List.map_nil, iterRightLie_nil]
    congr 2; exact Subtype.ext (evalSymComm_nil a)
  | cons x xs ih =>
    rw [List.map_cons, iterRightLie_cons, ← ih, Group.lowerCentralLieOf_lie]
    refine (lowerCentralLieOf_gradedSymbol_congr
      (by simp only [List.length_cons, zero_add] : (x :: xs).length = 0 + xs.length + 1)
      _ _).trans ?_
    congr 2; exact Subtype.ext (evalSymComm_cons x xs a)

private lemma fin_list_perm_finRange {p : ℕ} {xs : List (Fin p)} (hlen : xs.length = p)
    (hall : ∀ j : Fin p, j ∈ xs) : xs.Perm (List.finRange p) := by
  let f : Fin p → Fin p := fun k ↦ xs[k.1]'(k.2.trans_eq hlen.symm)
  have hsur : Function.Surjective f := fun j ↦ by
    obtain ⟨k, hk1, hk2⟩ := List.mem_iff_getElem.mp (hall j)
    exact ⟨⟨k, hk1.trans_eq hlen⟩, hk2⟩
  let σ : Equiv.Perm (Fin p) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsur, rfl⟩)
  have hofFn : xs = List.ofFn σ := List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp [σ, f]
  rw [hofFn, ← List.ofFn_id]
  exact Equiv.Perm.ofFn_comp_perm σ id

private lemma addSubgroup_closure_eq_sum_list {ι M : Type*} [AddCommGroup M]
    (xs : List ι) (hnd : xs.Nodup) (f : ι → M) {x : M}
    (hx : x ∈ AddSubgroup.closure {m : M | ∃ i ∈ xs, m = f i}) :
    ∃ c : ι → ℤ, x = (xs.map fun i ↦ c i • f i).sum := by
  classical
  have hzero_sum : ∀ l : List ι, (l.map fun i ↦ (0 : ℤ) • f i).sum = 0 := fun l ↦
    List.sum_eq_zero fun _ hm ↦ by rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact zero_zsmul _
  have hadd_sum : ∀ (l : List ι) (c1 c2 : ι → ℤ),
      (l.map fun i ↦ (c1 i + c2 i) • f i).sum =
        (l.map fun i ↦ c1 i • f i).sum + (l.map fun i ↦ c2 i • f i).sum := fun l c1 c2 ↦ by
    simp only [add_zsmul]; exact List.sum_map_add
  have hneg_sum : ∀ (l : List ι) (c : ι → ℤ),
      (l.map fun i ↦ (-c i) • f i).sum = -(l.map fun i ↦ c i • f i).sum := fun l c ↦ by
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons]; rw [ih, neg_zsmul]; abel
  have hsingle_sum : ∀ (l : List ι), l.Nodup → ∀ (i : ι), i ∈ l →
      (l.map fun j ↦ (if j = i then (1 : ℤ) else 0) • f j).sum = f i := fun l hl i hi ↦ by
    induction l with
    | nil => simp at hi
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      rcases List.mem_cons.mp hi with rfl | has
      · have hz : ∀ l' : List ι, i ∉ l' →
            (l'.map fun j ↦ (if j = i then (1 : ℤ) else 0) • f j).sum = 0 := fun l' hnot ↦
          List.sum_eq_zero fun _ hm ↦ by
            rcases List.mem_map.mp hm with ⟨j, hj, rfl⟩
            simp [show j ≠ i from fun h ↦ hnot (h ▸ hj)]
        simp only [List.map_cons, List.sum_cons, ite_true, one_zsmul, hz as hl.1, add_zero]
      · have hna : a ≠ i := fun h ↦ hl.1 (h ▸ has)
        simp only [List.map_cons, List.sum_cons,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hna h)), zero_zsmul, zero_add]
        exact ih hl.2 has
  induction hx using AddSubgroup.closure_induction with
  | zero => exact ⟨fun _ ↦ 0, (hzero_sum xs).symm⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨c1, hc1⟩ := ih1; obtain ⟨c2, hc2⟩ := ih2
    exact ⟨fun i ↦ c1 i + c2 i, by rw [hc1, hc2, hadd_sum]⟩
  | neg _ _ ih1 =>
    obtain ⟨c, hc⟩ := ih1
    exact ⟨fun i ↦ -c i, by rw [hc, hneg_sum]⟩
  | mem _ hmem =>
    rcases hmem with ⟨i, hi, rfl⟩
    exact ⟨fun j ↦ if j = i then 1 else 0, (hsingle_sum xs hnd i hi).symm⟩

private lemma gradedSymbol_list_prod {G : Type*} [Group G] (m : ℕ)
    {ι : Type*} (xs : List ι) (g : ι → ↥((⊤ : Subgroup G).lowerCentralSeries m)) (c : ι → ℤ) :
    (lcsFilt G).gradedSymbol m (xs.map fun i ↦ g i ^ c i).prod =
      (xs.map fun i ↦ c i • (lcsFilt G).gradedSymbol m (g i)).sum := by
  induction xs with
  | nil => simp [(lcsFilt G).gradedSymbol_one]
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, (lcsFilt G).gradedSymbol_mul,
      (lcsFilt G).gradedSymbol_zpow, ih]

/-- For every prime `p`, `burnsideTestWord p` decomposes modulo `lowerCentralSeries p` into a
product of powers of multilinear commutators `evalSymComm (permIndexWord τ) 0` and a remainder `R`
annihilated by all deletions. -/
theorem burnsideTestWord_eq_prod_mul_rem {p : ℕ} (hp : p.Prime) :
    ∃ c : Equiv.Perm (Fin (p - 1)) → ℤ, ∃ R : FreeGroup (Fin p),
      R ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries p ∧
      (∀ j : Fin p, freeGroupDel j R = 1) ∧
      burnsideTestWord p = ((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList.map
        fun τ ↦ evalSymComm (permIndexWord τ) ⟨0, hp.pos⟩ ^ c τ).prod * R := by
  let z0 : Fin p := ⟨0, hp.pos⟩
  let F := FreeGroup (Fin p); let hF := lcsFilt F
  let gen : Fin p → Group.LowerCentralLieRing F :=
    fun j ↦ Group.lowerCentralLieOf F 0 (hF.gradedSymbol 0 ⟨FreeGroup.of j, by simp⟩)
  let τList := (Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList
  -- Step 1: Project `burnsideTestWord p` into full-support commutators of degree `p - 1`.
  have hmem_full : hF.gradedSymbol (p - 1) ⟨burnsideTestWord p, burnsideTestWord_mem_lcs_sub_one⟩ ∈
      fullSpanEvalSym p (p - 1) :=
    mem_fullSpanEvalSym_of_del_eq_one (p := p) burnsideTestWord_mem_lcs_sub_one
      freeGroupDel_burnsideTestWord_eq_one
  -- Step 2: Shift `z0` to the innermost Lie slot via Jacobi shifts and index by permutations.
  let T := AddSubgroup.closure
    {z : Group.LowerCentralLieRing F |
      ∃ τ ∈ τList, z = iterRightLie ((permIndexWord τ).map gen) (gen z0)}
  have hlie_mem : Group.lowerCentralLieOf F (p - 1)
      (hF.gradedSymbol (p - 1) ⟨burnsideTestWord p, burnsideTestWord_mem_lcs_sub_one⟩) ∈ T := by
    have hcl : ∀ u ∈ fullSpanEvalSym p (p - 1),
        Group.lowerCentralLieOf F (p - 1) u ∈ T := by
      intro u hu
      induction hu using AddSubgroup.closure_induction with
      | zero => simp [T.zero_mem]
      | add _ _ _ _ h1 h2 => rw [map_add]; exact T.add_mem h1 h2
      | neg _ _ h1 => rw [map_neg]; exact T.neg_mem h1
      | mem _ hgen =>
        rcases hgen with ⟨l, hl, a, hall, rfl⟩
        have hcongr := lowerCentralLieOf_gradedSymbol_congr hl (evalSymComm l a)
          (evalSymComm_mem_lowerCentralSeries l a)
        rw [← hcongr, lowerCentralLieOf_evalSymComm]
        have hperm_all : (a :: l).Perm (List.finRange p) := by
          refine fin_list_perm_finRange ?_ hall
          simp [hl, Nat.sub_add_cancel hp.one_le]
        have hsub : iterRightLie (l.map gen) (gen a) ∈ AddSubgroup.closure
            {z : Group.LowerCentralLieRing F |
              ∃ zs : List (Fin p), (z0 :: zs).Perm (a :: l) ∧
                z = iterRightLie (zs.map gen) (gen z0)} := by
          by_cases ha0 : a = z0
          · subst ha0; exact AddSubgroup.subset_closure ⟨l, List.Perm.rfl, rfl⟩
          · have h0l : z0 ∈ l := List.mem_of_ne_of_mem (Ne.symm ha0) (hall z0)
            obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h0l
            rw [List.map_append, List.map_cons, iterRightLie_append, iterRightLie_cons]
            let U := AddSubgroup.closure {z : Group.LowerCentralLieRing F |
              ∃ zs : List (Fin p), zs.Perm (a :: l₂) ∧ z = iterRightLie (zs.map gen) (gen z0)}
            have hsh : ⁅gen z0, iterRightLie (l₂.map gen) (gen a)⁆ ∈ U := by
              simpa [iterRightLie_nil] using iterRightLie_jacobi_shift gen l₂ [] a z0
            have hlift : ∀ z ∈ U, iterRightLie (l₁.map gen) z ∈ AddSubgroup.closure
                {w : Group.LowerCentralLieRing F | ∃ zs : List (Fin p),
                  (z0 :: zs).Perm (a :: (l₁ ++ z0 :: l₂)) ∧
                    w = iterRightLie (zs.map gen) (gen z0)} := by
              intro z hz
              induction hz using AddSubgroup.closure_induction with
              | zero => rw [iterRightLie_zero]; exact AddSubgroup.zero_mem _
              | add _ _ _ _ h1 h2 => rw [iterRightLie_add]; exact AddSubgroup.add_mem _ h1 h2
              | neg _ _ h1 => rw [iterRightLie_neg]; exact AddSubgroup.neg_mem _ h1
              | mem _ hzs =>
                rcases hzs with ⟨zs, hzs_perm, rfl⟩
                refine AddSubgroup.subset_closure
                  ⟨l₁ ++ zs, ?_, by rw [List.map_append, iterRightLie_append]⟩
                have hp1 : (z0 :: (l₁ ++ zs)).Perm (l₁ ++ z0 :: zs) := List.perm_middle.symm
                have hp2 : (l₁ ++ z0 :: zs).Perm (l₁ ++ z0 :: a :: l₂) :=
                  List.Perm.append_left l₁ (List.Perm.cons z0 hzs_perm)
                have hp3 : (l₁ ++ z0 :: a :: l₂).Perm (z0 :: (l₁ ++ a :: l₂)) := List.perm_middle
                have hp4 : (z0 :: (l₁ ++ a :: l₂)).Perm (z0 :: a :: (l₁ ++ l₂)) :=
                  List.Perm.cons z0 List.perm_middle
                have hp5 : (z0 :: a :: (l₁ ++ l₂)).Perm (a :: z0 :: (l₁ ++ l₂)) :=
                  List.Perm.swap a z0 (l₁ ++ l₂)
                have hp6 : (a :: z0 :: (l₁ ++ l₂)).Perm (a :: (l₁ ++ z0 :: l₂)) :=
                  List.Perm.cons a List.perm_middle.symm
                exact hp1.trans (hp2.trans (hp3.trans (hp4.trans (hp5.trans hp6))))
            exact hlift _ hsh
        refine AddSubgroup.closure_mono ?_ hsub
        rintro z ⟨zs, hzs_perm, rfl⟩
        obtain ⟨τ, rfl⟩ := exists_perm_eq_permIndexWord hp.pos (hzs_perm.trans hperm_all)
        exact ⟨τ, Finset.mem_toList.mpr (Finset.mem_univ τ), rfl⟩
    exact hcl _ hmem_full
  -- Step 3: Extract integer coefficients and pull back to the graded piece.
  obtain ⟨c, hc⟩ := addSubgroup_closure_eq_sum_list τList (Finset.nodup_toList _)
    (fun τ ↦ iterRightLie ((permIndexWord τ).map gen) (gen z0)) hlie_mem
  have hsym : hF.gradedSymbol (p - 1) ⟨burnsideTestWord p, burnsideTestWord_mem_lcs_sub_one⟩ =
      (τList.map fun τ ↦ c τ • hF.gradedSymbol (p - 1)
        ⟨evalSymComm (permIndexWord τ) z0, (permIndexWord_length τ) ▸
          evalSymComm_mem_lowerCentralSeries (permIndexWord τ) z0⟩).sum := by
    apply Group.lowerCentralLieOf_injective F (p - 1)
    rw [hc, map_list_sum, List.map_map]
    symm
    refine congrArg List.sum (List.map_congr_left fun τ _ ↦ ?_)
    simp only [Function.comp_def, map_zsmul]
    congr 1
    have hcongr := lowerCentralLieOf_gradedSymbol_congr (permIndexWord_length τ)
      (evalSymComm (permIndexWord τ) z0)
      (evalSymComm_mem_lowerCentralSeries (permIndexWord τ) z0)
    rw [← hcongr, lowerCentralLieOf_evalSymComm]
  -- Step 4: Lift the linear combination to a commutator product and isolate the deletion-free rem.
  let prodP : F := (τList.map fun τ ↦ evalSymComm (permIndexWord τ) z0 ^ c τ).prod
  have hP_mem : prodP ∈ (⊤ : Subgroup F).lowerCentralSeries (p - 1) :=
    Subgroup.list_prod_mem _ fun u hu ↦ by
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hu
      exact Subgroup.zpow_mem _
        ((permIndexWord_length τ) ▸ evalSymComm_mem_lowerCentralSeries (permIndexWord τ) z0) _
  have hdelP : ∀ j : Fin p, freeGroupDel j prodP = 1 := fun j ↦ by
    dsimp [prodP]; rw [map_list_prod]
    exact List.prod_eq_one fun u hu ↦ by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hv
      rw [map_zpow,
        freeGroupDel_evalSymComm_mem
          ((permIndexWord_perm_finRange hp.pos τ).mem_iff.mpr (List.mem_finRange j)),
        one_zpow]
  have hsymP : hF.gradedSymbol (p - 1) ⟨prodP, hP_mem⟩ =
      hF.gradedSymbol (p - 1) ⟨burnsideTestWord p, burnsideTestWord_mem_lcs_sub_one⟩ := by
    have hcoe : (⟨prodP, hP_mem⟩ : ↥((⊤ : Subgroup F).lowerCentralSeries (p - 1))) =
        (τList.map fun τ ↦ (⟨evalSymComm (permIndexWord τ) z0,
          (permIndexWord_length τ) ▸ evalSymComm_mem_lowerCentralSeries (permIndexWord τ) z0⟩ :
          ↥((⊤ : Subgroup F).lowerCentralSeries (p - 1))) ^ c τ).prod := by
      apply Subtype.ext
      change prodP = ((⊤ : Subgroup F).lowerCentralSeries (p - 1)).subtype _
      rw [map_list_prod, List.map_map]
      simp [prodP, Function.comp_def]
    rw [hcoe, gradedSymbol_list_prod, ← hsym]
  have hR_mem : prodP⁻¹ * burnsideTestWord p ∈ (⊤ : Subgroup F).lowerCentralSeries p := by
    have heq := (hF.gradedSymbol_eq_gradedSymbol_iff (p - 1) ⟨prodP, hP_mem⟩
      ⟨burnsideTestWord p, burnsideTestWord_mem_lcs_sub_one⟩).mp hsymP
    simpa [Nat.sub_add_cancel hp.one_le] using heq
  refine ⟨c, prodP⁻¹ * burnsideTestWord p, hR_mem, fun j ↦ ?_, ?_⟩
  · rw [map_mul, map_inv, hdelP j, freeGroupDel_burnsideTestWord_eq_one j, inv_one, mul_one]
  · exact (mul_inv_cancel_left prodP (burnsideTestWord p)).symm

private lemma phi_evalSymComm_mem_lcs {G : Type*} [Group G] {p : ℕ} (d : Fin p → ℕ)
    (g : ∀ j : Fin p, ↥((⊤ : Subgroup G).lowerCentralSeries (d j)))
    (l : List (Fin p)) (a : Fin p) :
    FreeGroup.lift (fun j ↦ (g j : G)) (evalSymComm l a) ∈
      (⊤ : Subgroup G).lowerCentralSeries (d a + (l.map d).sum + l.length) := by
  induction l with
  | nil =>
    simp only [evalSymComm_nil, FreeGroup.lift_apply_of]; exact (g a).2
  | cons x xs ih =>
    simp only [evalSymComm_cons, map_commutatorElement, FreeGroup.lift_apply_of]
    refine ((⊤ : Subgroup G).lowerCentralSeries_antitone (le_of_eq ?_))
      ((lcsFilt G).commutatorElement_mem_add_one (g x).2 ih)
    simp [List.sum_cons]; omega

private lemma lowerCentralLieOf_phi_evalSymComm {G : Type*} [Group G] {p : ℕ} (d : Fin p → ℕ)
    (g : ∀ j : Fin p, ↥((⊤ : Subgroup G).lowerCentralSeries (d j)))
    (l : List (Fin p)) (a : Fin p) :
    Group.lowerCentralLieOf G (d a + (l.map d).sum + l.length)
        ((lcsFilt G).gradedSymbol _ ⟨FreeGroup.lift (fun j ↦ (g j : G)) (evalSymComm l a),
          phi_evalSymComm_mem_lcs d g l a⟩) =
      iterRightLie (l.map fun j ↦ Group.lowerCentralLieOf G (d j)
          ((lcsFilt G).gradedSymbol (d j) (g j)))
        (Group.lowerCentralLieOf G (d a) ((lcsFilt G).gradedSymbol (d a) (g a))) := by
  induction l with
  | nil =>
    have hval : FreeGroup.lift (fun j ↦ (g j : G)) (evalSymComm [] a) = (g a : G) := by
      simp only [evalSymComm_nil, FreeGroup.lift_apply_of]
    exact (lowerCentralLieOf_gradedSymbol_congr (by simp) _ _).trans
      (congrArg (fun z ↦ Group.lowerCentralLieOf G (d a) ((lcsFilt G).gradedSymbol (d a) z))
        (Subtype.ext hval))
  | cons x xs ih =>
    have hlie := Group.lowerCentralLieOf_lie G (d x) (d a + (xs.map d).sum + xs.length) (g x)
      ⟨FreeGroup.lift (fun j ↦ (g j : G)) (evalSymComm xs a),
        phi_evalSymComm_mem_lcs d g xs a⟩
    have hval : FreeGroup.lift (fun j ↦ (g j : G)) (evalSymComm (x :: xs) a) =
        ⁅(g x : G), FreeGroup.lift (fun j ↦ (g j : G)) (evalSymComm xs a)⁆ := by
      simp only [evalSymComm_cons, map_commutatorElement, FreeGroup.lift_apply_of]
    have hdeg : d a + ((x :: xs).map d).sum + (x :: xs).length =
        d x + (d a + (xs.map d).sum + xs.length) + 1 := by
      simp [List.map_cons, List.sum_cons]; omega
    calc Group.lowerCentralLieOf G _ ((lcsFilt G).gradedSymbol _
          ⟨FreeGroup.lift (fun j ↦ (g j : G)) (evalSymComm (x :: xs) a),
            phi_evalSymComm_mem_lcs d g (x :: xs) a⟩)
        = Group.lowerCentralLieOf G (d x + (d a + (xs.map d).sum + xs.length) + 1)
            ((lcsFilt G).gradedSymbol _ ⟨⁅(g x : G), FreeGroup.lift (fun j ↦ (g j : G))
              (evalSymComm xs a)⁆, (lcsFilt G).commutatorElement_mem_add_one (g x).2
                (phi_evalSymComm_mem_lcs d g xs a)⟩) :=
          (lowerCentralLieOf_gradedSymbol_congr hdeg _ _).trans
            (by congr 2; exact Subtype.ext hval)
      _ = _ := by rw [← hlie, ih]; rfl

private lemma finset_sum_le_list_sum {ι : Type*} (s : Finset ι) (xs : List ι)
    (f : ι → ℕ) (hs : ∀ j ∈ s, j ∈ xs) : (∑ j ∈ s, f j) ≤ (xs.map f).sum := by
  classical induction s using Finset.induction_on generalizing xs with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hs a (Finset.mem_insert_self a s))
    have hih := ih (l₁ ++ l₂) fun j hj ↦ by
      have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
      rcases List.mem_append.mp (hs j (Finset.mem_insert_of_mem hj)) with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (List.mem_of_ne_of_mem hne h))
    rw [Finset.sum_insert ha]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hih ⊢; omega

private lemma phi_rem_mem_lcs {G : Type*} [Group G] {p : ℕ} (hp : 0 < p) (d : Fin p → ℕ)
    (g : ∀ j : Fin p, ↥((⊤ : Subgroup G).lowerCentralSeries (d j))) :
    ∀ k m : ℕ, p ≤ m → m + k = (∑ j : Fin p, d j) + (p - 1) + 1 →
    ∀ w ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries m,
      (∀ j : Fin p, freeGroupDel j w = 1) →
      FreeGroup.lift (fun j ↦ (g j : G)) w ∈
        (⊤ : Subgroup G).lowerCentralSeries ((∑ j : Fin p, d j) + (p - 1) + 1) := by
  let φ := FreeGroup.lift (fun j ↦ (g j : G)); let D := (∑ j : Fin p, d j) + (p - 1)
  intro k; induction k with
  | zero =>
    intro m _ hm w hw _
    exact ((⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : D + 1 ≤ m))
      (hom_map_lowerCentralSeries_le φ m (Subgroup.mem_map_of_mem φ hw))
  | succ k ih =>
    intro m hm hmk w hw hdel
    -- Step 1: Lift elements of `fullSpanEvalSym p m` to deletion-free elements in `γ_{D + 1}`.
    have hlift : ∀ u ∈ fullSpanEvalSym p m, ∃ (P : FreeGroup (Fin p))
        (hP : P ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries m),
        (∀ j : Fin p, freeGroupDel j P = 1) ∧
        (lcsFilt (FreeGroup (Fin p))).gradedSymbol m ⟨P, hP⟩ = u ∧
        φ P ∈ (⊤ : Subgroup G).lowerCentralSeries (D + 1) := by
      intro u hu; induction hu using AddSubgroup.closure_induction with
      | zero =>
        refine ⟨1, Subgroup.one_mem _, fun _ ↦ map_one _, ?_,
          by rw [map_one]; exact Subgroup.one_mem _⟩
        rw [show (⟨1, Subgroup.one_mem _⟩ : ↥((⊤ : Subgroup _).lowerCentralSeries m)) = 1 from rfl,
          (lcsFilt _).gradedSymbol_one]
      | add _ _ _ _ ih1 ih2 =>
        obtain ⟨P1, hP1, hd1, hs1, hp1⟩ := ih1; obtain ⟨P2, hP2, hd2, hs2, hp2⟩ := ih2
        refine ⟨P1 * P2, Subgroup.mul_mem _ hP1 hP2, fun j ↦ by rw [map_mul, hd1, hd2, mul_one],
          ?_, by rw [map_mul]; exact Subgroup.mul_mem _ hp1 hp2⟩
        rw [show (⟨P1 * P2, Subgroup.mul_mem _ hP1 hP2⟩ :
          ↥((⊤ : Subgroup _).lowerCentralSeries m)) = ⟨P1, hP1⟩ * ⟨P2, hP2⟩ from rfl,
          (lcsFilt _).gradedSymbol_mul, hs1, hs2]
      | neg _ _ ih1 =>
        obtain ⟨P, hP, hd, hs, hpP⟩ := ih1
        refine ⟨P⁻¹, Subgroup.inv_mem _ hP, fun j ↦ by rw [map_inv, hd, inv_one], ?_,
          by rw [map_inv]; exact Subgroup.inv_mem _ hpP⟩
        rw [show (⟨P⁻¹, Subgroup.inv_mem _ hP⟩ : ↥((⊤ : Subgroup _).lowerCentralSeries m)) =
          ⟨P, hP⟩⁻¹ from rfl, (lcsFilt _).gradedSymbol_inv, hs]
      | mem _ hgen =>
        rcases hgen with ⟨l, hl, a, hall, rfl⟩
        have hsum := finset_sum_le_list_sum Finset.univ (a :: l) d (fun j _ ↦ hall j)
        simp only [List.map_cons, List.sum_cons] at hsum
        exact ⟨evalSymComm l a, hl ▸ evalSymComm_mem_lowerCentralSeries l a,
          fun j ↦ freeGroupDel_evalSymComm_mem (hall j), rfl,
          (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
            (phi_evalSymComm_mem_lcs d g l a)⟩
    -- Step 2: Peel off a matching representative `P` and apply the IH to `P⁻¹ * w`.
    obtain ⟨P, hP, hdP, hsP, hpP⟩ := hlift _ (mem_fullSpanEvalSym_of_del_eq_one hw hdel)
    have hrem := ih (m + 1) (by omega) (by omega) (P⁻¹ * w)
      (((lcsFilt _).gradedSymbol_eq_gradedSymbol_iff m ⟨P, hP⟩ ⟨w, hw⟩).mp hsP)
      fun j ↦ by rw [map_mul, map_inv, hdP, hdel, inv_one, mul_one]
    rw [← mul_inv_cancel_left P w, map_mul]
    exact Subgroup.mul_mem _ hpP hrem

private lemma mem_permIndexWord_of_ne {p : ℕ} (hp : 0 < p) (τ : Equiv.Perm (Fin (p - 1)))
    {j₀ : Fin p} (hj : j₀ ≠ ⟨0, hp⟩) : j₀ ∈ permIndexWord τ := by
  have hj0 : j₀.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
  simp only [permIndexWord_def, List.mem_map, List.mem_finRange, true_and]
  exact ⟨τ.symm ⟨j₀.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩

private lemma iterRightLie_permIndexWord_update_zero {p : ℕ} (hp : 0 < p) {L : Type*} [LieRing L]
    (τ : Equiv.Perm (Fin (p - 1))) (X : Fin p → L) (j₀ : Fin p) :
    iterRightLie ((permIndexWord τ).map (Function.update X j₀ 0))
      (Function.update X j₀ 0 ⟨0, hp⟩) = 0 := by
  by_cases hj : j₀ = ⟨0, hp⟩
  · rw [← hj, Function.update_self, iterRightLie_zero]
  · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_permIndexWord_of_ne hp τ hj)
    rw [hl, List.map_append, List.map_cons, iterRightLie_append, iterRightLie_cons,
      Function.update_self, zero_lie, iterRightLie_zero]

private lemma iterRightLie_permIndexWord_update_add {p : ℕ} (hp : 0 < p) {L : Type*} [LieRing L]
    (τ : Equiv.Perm (Fin (p - 1))) (X : Fin p → L) (j₀ : Fin p) (a b : L) :
    iterRightLie ((permIndexWord τ).map (Function.update X j₀ (a + b)))
        (Function.update X j₀ (a + b) ⟨0, hp⟩) =
      iterRightLie ((permIndexWord τ).map (Function.update X j₀ a))
        (Function.update X j₀ a ⟨0, hp⟩) +
      iterRightLie ((permIndexWord τ).map (Function.update X j₀ b))
        (Function.update X j₀ b ⟨0, hp⟩) := by
  by_cases hj : j₀ = ⟨0, hp⟩
  · have hm : ∀ z : L,
        (permIndexWord τ).map (Function.update X j₀ z) = (permIndexWord τ).map X :=
      fun z ↦ List.map_congr_left fun k hk ↦ Function.update_of_ne
        (fun h ↦ zero_notMem_permIndexWord hp τ (by rw [← hj, ← h]; exact hk)) _ _
    rw [hm, hm, hm, ← hj, Function.update_self, Function.update_self, Function.update_self,
      iterRightLie_add]
  · have hnd : (permIndexWord τ).Nodup :=
      (List.nodup_cons.mp ((permIndexWord_perm_finRange hp τ).symm.nodup_iff.mp
        (List.nodup_finRange p))).2
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_permIndexWord_of_ne hp τ hj)
    have hnd' : (l₁ ++ j₀ :: l₂).Nodup := hl ▸ hnd
    have hj1 : j₀ ∉ l₁ := fun h ↦
      (List.nodup_cons.mp (List.nodup_middle.mp hnd')).1 (List.mem_append_left l₂ h)
    have hj2 : j₀ ∉ l₂ := fun h ↦
      (List.nodup_cons.mp (List.nodup_middle.mp hnd')).1 (List.mem_append_right l₁ h)
    have hm1 : ∀ z, l₁.map (Function.update X j₀ z) = l₁.map X := fun z ↦
      List.map_congr_left fun k hk ↦ Function.update_of_ne (by rintro rfl; exact hj1 hk) _ _
    have hm2 : ∀ z, l₂.map (Function.update X j₀ z) = l₂.map X := fun z ↦
      List.map_congr_left fun k hk ↦ Function.update_of_ne (by rintro rfl; exact hj2 hk) _ _
    simp only [hl, List.map_append, List.map_cons, iterRightLie_append, iterRightLie_cons,
      Function.update_self, Function.update_of_ne (Ne.symm hj), hm1, hm2, add_lie, iterRightLie_add]

private lemma polarized_engel_homogeneous {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hG : HasExponentDividing G p) (c : Equiv.Perm (Fin (p - 1)) → ℤ)
    (R : FreeGroup (Fin p)) (hR : R ∈ (⊤ : Subgroup (FreeGroup (Fin p))).lowerCentralSeries p)
    (hdelR : ∀ j : Fin p, freeGroupDel j R = 1)
    (hword : burnsideTestWord p = ((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList.map
      fun τ ↦ evalSymComm (permIndexWord τ) ⟨0, hp.pos⟩ ^ c τ).prod * R)
    (d : Fin p → ℕ) (g : ∀ j : Fin p, ↥((⊤ : Subgroup G).lowerCentralSeries (d j))) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList.map fun τ ↦
      c τ • iterRightLie ((permIndexWord τ).map fun j ↦
        Group.lowerCentralLieOf G (d j) ((lcsFilt G).gradedSymbol (d j) (g j)))
        (Group.lowerCentralLieOf G (d ⟨0, hp.pos⟩)
          ((lcsFilt G).gradedSymbol (d ⟨0, hp.pos⟩) (g ⟨0, hp.pos⟩)))).sum = 0 := by
  let z0 : Fin p := ⟨0, hp.pos⟩
  let φ := FreeGroup.lift (fun j ↦ (g j : G)); let D := (∑ j : Fin p, d j) + (p - 1)
  -- Step 1: Evaluate `burnsideTestWord p` in `G` and absorb `φ R` into `γ_{D + 1}(G)`.
  have hker : powClosureSubgroup p ≤ φ.ker := by
    rw [powClosureSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨u, rfl⟩; simp [MonoidHom.mem_ker, hG.pow_eq_one]
  have hφR := phi_rem_mem_lcs hp.pos d g (D + 1 - p) p le_rfl (by omega) R hR hdelR
  -- Step 2: Place each evaluated `evalSymComm` into `γ_D(G)` and kill the product symbol.
  have hdeg : ∀ τ, d z0 + ((permIndexWord τ).map d).sum + (permIndexWord τ).length = D :=
    fun τ ↦ by
    have hsum : ((z0 :: permIndexWord τ).map d).sum = ∑ j : Fin p, d j := by
      rw [((permIndexWord_perm_finRange hp.pos τ).map d).sum_eq, ← Fin.sum_univ_def]
    simp only [List.map_cons, List.sum_cons] at hsum; rw [hsum, permIndexWord_length]
  let elems : Equiv.Perm (Fin (p - 1)) → ↥((⊤ : Subgroup G).lowerCentralSeries D) :=
    fun τ ↦ ⟨φ (evalSymComm (permIndexWord τ) z0),
      (hdeg τ) ▸ phi_evalSymComm_mem_lcs d g (permIndexWord τ) z0⟩
  let τList := (Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList
  let prodG : ↥((⊤ : Subgroup G).lowerCentralSeries D) := (τList.map fun τ ↦ elems τ ^ c τ).prod
  have hcoe : (prodG : G) = φ ((τList.map fun τ ↦ evalSymComm (permIndexWord τ) z0 ^ c τ).prod) :=
    by
    change ((⊤ : Subgroup G).lowerCentralSeries D).subtype prodG = _
    rw [show prodG = (τList.map fun τ ↦ elems τ ^ c τ).prod from rfl,
      map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1; exact List.map_congr_left fun τ _ ↦ by simp [elems]
  have hprod_eq : (prodG : G) * φ R = 1 := by
    rw [hcoe, ← map_mul, ← hword]; exact hker (burnsideTestWord_mem_powClosureSubgroup p)
  have hsym0 : (lcsFilt G).gradedSymbol D prodG = 0 := by
    rw [(lcsFilt G).gradedSymbol_eq_zero_iff, eq_inv_of_mul_eq_one_left hprod_eq]
    exact Subgroup.inv_mem _ hφR
  -- Step 3: Transfer the vanishing graded symbol into `Group.LowerCentralLieRing G`.
  rw [gradedSymbol_list_prod D τList elems c] at hsym0
  have hlie0 := congrArg (Group.lowerCentralLieOf G D) hsym0
  rw [map_zero, map_list_sum, List.map_map] at hlie0
  have hmap :
      (τList.map (Group.lowerCentralLieOf G D ∘
        fun τ ↦ c τ • (lcsFilt G).gradedSymbol D (elems τ))).sum =
      (τList.map fun τ ↦ c τ • iterRightLie ((permIndexWord τ).map fun j ↦
        Group.lowerCentralLieOf G (d j) ((lcsFilt G).gradedSymbol (d j) (g j)))
        (Group.lowerCentralLieOf G (d z0) ((lcsFilt G).gradedSymbol (d z0) (g z0)))).sum := by
    refine congrArg List.sum (List.map_congr_left fun τ _ ↦ ?_)
    simp only [Function.comp_def, map_zsmul]
    congr 1
    exact (lowerCentralLieOf_gradedSymbol_congr (hdeg τ) _
      (phi_evalSymComm_mem_lcs d g (permIndexWord τ) z0)).symm.trans
      (lowerCentralLieOf_phi_evalSymComm d g (permIndexWord τ) z0)
  rwa [hmap] at hlie0

private lemma lowerCentralLieRing_induction {G : Type*} [Group G]
    {P : Group.LowerCentralLieRing G → Prop} (h0 : P 0)
    (hof : ∀ m (u : (lcsFilt G).GradedPiece m), P (Group.lowerCentralLieOf G m u))
    (hadd : ∀ a b, P a → P b → P (a + b)) (x : Group.LowerCentralLieRing G) : P x :=
  (lcsFilt G).induction_on (x := x) h0
    (fun m u ↦ by rw [← Group.lowerCentralLieOf_def]; exact hof m u) hadd

end JacobiAndTransfer

/-! ### 3. Kostrikin--Magnus $(p - 1)$-Engel Theorem -/

/-- **Kostrikin--Magnus $(p - 1)$-Engel theorem**: for every prime $p$ and every group $G$ of
exponent dividing $p$, the associated lower central Lie ring $\mathcal{L}(G)$ satisfies the
$(p - 1)$-Engel identity $(\mathrm{ad}\, x)^{p - 1}(y) = 0$. -/
theorem associatedLieRing_exponentP_engelPSubOne {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : HasExponentDividing G p) (x y : Group.LowerCentralLieRing G) :
    Nat.iterate (fun z ↦ ⁅x, z⁆) (p - 1) y = 0 := by
  let z0 : Fin p := ⟨0, hp.pos⟩
  -- Step 1: Obtain the Jacobi-shift decomposition of `burnsideTestWord p` and Magnus congruences.
  obtain ⟨c, R, hR, hdelR, hword⟩ := burnsideTestWord_eq_prod_mul_rem hp
  have hmod := burnsideTestWord_magnus_coeff_mod_prime hp c R hR hword
  let τList := (Finset.univ : Finset (Equiv.Perm (Fin (p - 1)))).toList
  -- Step 2: Extend the homogeneous vanishing identity to all arguments by additivity.
  have hall : ∀ (s : Finset (Fin p)) (X : Fin p → Group.LowerCentralLieRing G),
      (∀ j ∉ s, ∃ (m : ℕ) (u : (lcsFilt G).GradedPiece m), X j = Group.lowerCentralLieOf G m u) →
      (τList.map fun τ ↦ c τ • iterRightLie ((permIndexWord τ).map X) (X z0)).sum = 0 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro X hX; choose d u hu using fun j ↦ hX j (Finset.notMem_empty j)
      choose g hg using fun j ↦ (lcsFilt G).gradedSymbol_surjective (d j) (u j)
      have hX' : ∀ j, X j =
          Group.lowerCentralLieOf G (d j) ((lcsFilt G).gradedSymbol (d j) (g j)) :=
        fun j ↦ by rw [hu j, hg j]
      simpa only [← hX', show (⟨0, hp.pos⟩ : Fin p) = z0 from rfl] using
        polarized_engel_homogeneous hp hG c R hR hdelR hword d g
    | insert j₀ s hj₀ ih =>
      intro X hX
      have hupd : ∀ z, (τList.map fun τ ↦ c τ • iterRightLie ((permIndexWord τ).map
          (Function.update X j₀ z)) (Function.update X j₀ z z0)).sum = 0 := by
        intro z; induction z using lowerCentralLieRing_induction with
        | h0 =>
          have hmap : (τList.map fun τ ↦ c τ • iterRightLie ((permIndexWord τ).map
              (Function.update X j₀ 0)) (Function.update X j₀ 0 z0)) =
              τList.map fun _ ↦ (0 : Group.LowerCentralLieRing G) :=
            List.map_congr_left fun τ _ ↦ by
              rw [iterRightLie_permIndexWord_update_zero hp.pos, smul_zero]
          rw [hmap]; simp
        | hof m u =>
          refine ih (Function.update X j₀ (Group.lowerCentralLieOf G m u)) fun j hj ↦ ?_
          by_cases hjj : j = j₀
          · subst hjj; exact ⟨m, u, Function.update_self _ _ _⟩
          · rw [Function.update_of_ne hjj]
            exact hX j (fun hmem ↦ hj (Finset.mem_of_mem_insert_of_ne hmem hjj))
        | hadd a b iha ihb =>
          have hmap : (τList.map fun τ ↦ c τ • iterRightLie ((permIndexWord τ).map
              (Function.update X j₀ (a + b))) (Function.update X j₀ (a + b) z0)) =
              τList.map fun τ ↦
                c τ • iterRightLie ((permIndexWord τ).map (Function.update X j₀ a))
                  (Function.update X j₀ a z0) +
                c τ • iterRightLie ((permIndexWord τ).map (Function.update X j₀ b))
                  (Function.update X j₀ b z0) :=
            List.map_congr_left fun τ _ ↦ by
              rw [iterRightLie_permIndexWord_update_add hp.pos, smul_add]
          rw [hmap, List.sum_map_add, iha, ihb, add_zero]
      simpa [Function.update_eq_self] using hupd (X j₀)
  -- Step 3: Specialize `X` to `(y, x, ..., x)` to isolate `N • (ad x)^{p - 1}(y) = 0`.
  let X0 : Fin p → Group.LowerCentralLieRing G := fun j ↦ if j = z0 then y else x
  have hsum0 := hall Finset.univ X0 (fun j hj ↦ (hj (Finset.mem_univ j)).elim)
  have hconst : ∀ τ : Equiv.Perm (Fin (p - 1)),
      iterRightLie ((permIndexWord τ).map X0) (X0 z0) = Nat.iterate (fun z ↦ ⁅x, z⁆) (p - 1) y :=
    fun τ ↦ by
    have hmap : (permIndexWord τ).map X0 = List.replicate (p - 1) x := by
      refine List.ext_getElem (by simp [permIndexWord_length]) fun i hi1 _ ↦ ?_
      have hne : (⟨((τ ⟨i, by simpa [permIndexWord_length] using hi1⟩).1 + 1), by omega⟩ : Fin p) ≠
          z0 := fun h ↦ by have := congrArg Fin.val h; dsimp [z0] at this; omega
      simp [X0, hne]
    rw [hmap, iterRightLie_replicate]; simp [X0]
  simp_rw [hconst] at hsum0
  let z := Nat.iterate (fun z ↦ ⁅x, z⁆) (p - 1) y
  have hsmul : (∑ τ : Equiv.Perm (Fin (p - 1)), c τ) • z = 0 := by
    have hlist : (τList.map fun τ ↦ c τ • z).sum = (τList.map c).sum • z := by
      let smulHom : ℤ →+ Group.LowerCentralLieRing G :=
        ⟨⟨fun k ↦ k • z, zero_zsmul z⟩, fun k₁ k₂ ↦ add_zsmul z k₁ k₂⟩
      simpa [smulHom, Function.comp_def] using (map_list_sum smulHom (τList.map c)).symm
    rw [hlist] at hsum0; simpa [τList, Finset.sum_toList] using hsum0
  -- Step 4: Combine `p • z = 0` and `N • z = 0` via Bézout since `N ≡ (p - 1)! ≢ 0 (mod p)`.
  let N : ℤ := ∑ τ : Equiv.Perm (Fin (p - 1)), c τ
  have hNZ : (N : ZMod p) = ((p - 1).factorial : ZMod p) := by
    dsimp [N]; push_cast; simp_rw [hmod]; simp [Fintype.card_perm, Fintype.card_fin]
  have hnotdvd : ¬ (p : ℤ) ∣ N := fun hdvd ↦ by
    have h0 : (N : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hdvd
    rw [hNZ, ZMod.natCast_eq_zero_iff] at h0
    have hle : p ≤ p - 1 := hp.dvd_factorial.mp h0; have := hp.pos; omega
  have hcop : IsCoprime (p : ℤ) N := Int.isCoprime_iff_gcd_eq_one.mpr <| by
    simpa [Int.gcd] using hp.coprime_iff_not_dvd.mpr fun h ↦ hnotdvd (Int.natCast_dvd.mpr h)
  obtain ⟨u, v, huv⟩ := hcop
  calc z = (1 : ℤ) • z := (one_zsmul z).symm
    _ = (u * p + v * N) • z := by rw [huv]
    _ = u • ((p : ℤ) • z) + v • (N • z) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
    _ = 0 := by
      have hpz : (p : ℤ) • z = 0 := by
        simpa [natCast_zsmul] using lowerCentralLieRing_nsmul_eq_zero hG z
      rw [hpz, hsmul, smul_zero, smul_zero, add_zero]

/-- Adjoint-operator form of `associatedLieRing_exponentP_engelPSubOne`: for any group $G$ of
prime exponent dividing $p$, the $(p - 1)$-st power of $\mathrm{ad}(x)$ on $\mathcal{L}(G)$ is $0$.
-/
theorem toEnd_pow_sub_one_eq_zero_of_exponent_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : HasExponentDividing G p) (x : Group.LowerCentralLieRing G) :
    LieModule.toEnd ℤ (Group.LowerCentralLieRing G) (Group.LowerCentralLieRing G) x ^ (p - 1) =
      0 := by
  ext y
  have hpow : ∀ n, (LieModule.toEnd ℤ (Group.LowerCentralLieRing G)
      (Group.LowerCentralLieRing G) x ^ n) y = Nat.iterate (fun z ↦ ⁅x, z⁆) n y := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LieModule.toEnd_apply_apply,
        Function.iterate_succ_apply']
  rw [LinearMap.zero_apply, hpow]; exact associatedLieRing_exponentP_engelPSubOne hp hG x y

end

/-! ### 4. Prime-Exponent Lie Ring Examples -/

section Examples

-- Prime `p = 2`: the associated Lie ring of `B(2, 2)` is abelian (`1`-Engel).
example :
    HasExponentDividing (FreeBurnsideGroup 2 2) 2 ∧
      ∀ x y : Group.LowerCentralLieRing (FreeBurnsideGroup 2 2), ⁅x, y⁆ = 0 :=
  ⟨FreeBurnsideGroup.hasExponentDividing 2 2 (by omega), fun x y ↦ by
    simpa using associatedLieRing_exponentP_engelPSubOne Nat.prime_two
      (FreeBurnsideGroup.hasExponentDividing 2 2 (by omega)) x y⟩

-- Prime `p = 3` sharpness: `L(Heis_3(Z/3Z))` is `2`-Engel and non-abelian (`not 1-Engel`).
example :
    (∀ x y : Group.LowerCentralLieRing (TauCeti.HeisenbergGroup (ZMod 3)), ⁅x, ⁅x, y⁆⁆ = 0) ∧
      ∃ x y : Group.LowerCentralLieRing (TauCeti.HeisenbergGroup (ZMod 3)), ⁅x, y⁆ ≠ 0 := by
  have hexp := heisenberg_zmod_three_witness.1
  refine ⟨fun x y ↦ by
    simpa using associatedLieRing_exponentP_engelPSubOne Nat.prime_three hexp x y, ?_⟩
  let H := TauCeti.HeisenbergGroup (ZMod 3)
  let x : H := ⟨1, 0, 0⟩; let y : H := ⟨0, 1, 0⟩
  refine ⟨Group.lowerCentralLieOf H 0 ((lcsFilt H).gradedSymbol 0 ⟨x, by simp⟩),
    Group.lowerCentralLieOf H 0 ((lcsFilt H).gradedSymbol 0 ⟨y, by simp⟩), fun h0 ↦ ?_⟩
  rw [Group.lowerCentralLieOf_lie, ← map_zero (Group.lowerCentralLieOf H 1)] at h0
  have hsym0 := (Group.lowerCentralLieOf_injective H 1) h0
  rw [(lcsFilt H).gradedSymbol_eq_zero_iff] at hsym0
  have hlcs2 : (⊤ : Subgroup H).lowerCentralSeries 2 = ⊥ := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
      TauCeti.HeisenbergGroup.commutator_eq_zAxis]
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun z hz g _ ↦
      Subgroup.mem_center_iff.mp (TauCeti.HeisenbergGroup.zAxis_le_center hz) g
  have h1 : ⁅x, y⁆ = 1 := by
    change ⁅x, y⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (0 + 0 + 1 + 1) at hsym0
    have h01 : (0 + 0 + 1 + 1 : ℕ) = 2 := rfl
    rw [h01, hlcs2, Subgroup.mem_bot] at hsym0; exact hsym0
  rw [TauCeti.HeisenbergGroup.commutatorElement_eq] at h1
  have hz := congrArg TauCeti.HeisenbergGroup.z h1
  simp [x, y, TauCeti.HeisenbergGroup.one_z] at hz

end Examples

end PaperLib.GroupTheory.Exponent
