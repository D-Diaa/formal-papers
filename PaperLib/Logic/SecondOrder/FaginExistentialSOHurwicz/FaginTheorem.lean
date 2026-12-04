/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.SecondOrder.FaginExistentialSOHurwicz.FaginTableau

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Logic.SecondOrder.FaginExistentialSOHurwicz.FaginSoundness
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Fagin's Theorem (`ESO = NP`)

Proves completeness of Fagin's existential second-order computation tableau
(`PaperLib.Logic.SecondOrder.FaginTableauCtx.mem_imp_models`) and combines it with tableau
soundness (`Logic.LindstromFaginJankov.FaginTableauCtx.models_imp_mem`), small-domain
classification (`Logic.LindstromFaginJankov.esoSmallClass_models_iff`), and polynomial-time
verification of existential second-order sentences
(`Logic.LindstromFaginJankov.existsSO_models_inNP`) to establish **Fagin's Theorem**
(`PaperLib.Logic.SecondOrder.faginEncoding_ndtmAcceptingTableau_asESO`): over any finite relational
signature `sig`, an isomorphism-closed class `K` of finite relational structures lies in
`Computability.InNP` if and only if it is definable by an existential second-order sentence
`Ψ : ExistsSO sig Empty`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Logic.SecondOrder.FaginTableauCtx.mem_imp_models`: completeness of Fagin's
  computation tableau on finite structures of size at least `2`.
* `PaperLib.Logic.SecondOrder.faginEncoding_ndtmAcceptingTableau_asESO`: Fagin's theorem
  (`ESO = NP`) characterizing `Computability.InNP` on finite relational structures by `ExistsSO`
  definability.

## References

* Ronald Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*, in
  *Complexity of Computation*, SIAM-AMS Proceedings, Vol. 7, American Mathematical Society, 1974,
  pp. 43–73.
* Neil Immerman, *Descriptive Complexity*, Springer-Verlag, New York, 1999, Chapter 7.
* Heinz-Dieter Ebbinghaus and Jörg Flum, *Finite Model Theory*, Springer-Verlag, Berlin, 1995,
  Section 7.2.

## Tags

Fagin's theorem, existential second-order logic, descriptive complexity, NP, finite model theory
-/

public section

open FirstOrder FirstOrder.Language RelModelTheory Computability Logic.LindstromFaginJankov
  PaperLib.RelModelTheory

namespace PaperLib.Logic.SecondOrder

section PrivateHelpers

private lemma fAppend_comp_castAdd {W : Type*} {n m' a : ℕ} (env : Fin n → W)
    (ext : Fin m' → W) (v : Fin a → Fin n) :
    fAppend env ext ∘ (fun i ↦ Fin.castAdd m' (v i)) = env ∘ v :=
  funext fun _ ↦ fAppend_castAdd _ _ _

private lemma fAppend_comp_natAdd {W : Type*} {n m' : ℕ} (env : Fin n → W) (ext : Fin m' → W) :
    fAppend env ext ∘ (fun i ↦ Fin.natAdd n i) = ext :=
  funext fun _ ↦ fAppend_natAdd _ _ _

private lemma snoc_comp_castSucc {W : Type*} {n a : ℕ} (env : Fin n → W) (u : W)
    (v : Fin a → Fin n) :
    Fin.snoc (α := fun _ ↦ W) env u ∘ (fun i ↦ (v i).castSucc) = env ∘ v :=
  funext fun _ ↦ Fin.snoc_castSucc _ _ _

private lemma predBlockOffset_add_tupleIdx_lt_encStructLen {sig : RelSignature.{0}} {m : ℕ}
    (eP : sig.Pred ≃ Fin m) (n : ℕ) (r : Fin m)
    (u : Fin (sig.arity (eP.symm r)) → Fin n) :
    predBlockOffset eP n r + tupleIdx u < encStructLen eP n := by
  have hsub : insert r (Finset.univ.filter fun j : Fin m ↦ j.1 < r.1) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset
    (f := fun j : Fin m ↦ n ^ sig.arity (eP.symm j)) hsub
  rw [Finset.sum_insert (by simp), add_comm] at hsum
  have hlt := tupleIdx_lt u
  simp only [predBlockOffset_def, encStructLen_def]
  omega

variable {sig : RelSignature.{0}} {m : ℕ} {eP : sig.Pred ≃ Fin m}
variable (ctx : FaginTableauCtx eP) (S : FinRelStruct sig)
variable (inp : List (ctx.Mtm.tm.Γ ctx.Mtm.tm.k₀)) (wEndIdx : ℕ)

private def compRsSym :
    ∀ s : FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C,
      Set (Fin (faginSymArity eP ctx.D ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C s) → Fin S.size)
  | .lt => {t : Fin 2 → Fin S.size | (t 0).1 < (t 1).1}
  | .unaryPos => {t : Fin (ctx.D + 1) → Fin S.size | tupleIdx (Fin.tail t) = (t 0).1}
  | .delim => {p : Fin ctx.D → Fin S.size | tupleIdx p = S.size}
  | .blockPos r =>
    {t : Fin (sig.arity (eP.symm r) + ctx.D) → Fin S.size |
      tupleIdx (fun i : Fin ctx.D ↦ t ⟨sig.arity (eP.symm r) + i.1, by omega⟩) =
      predBlockOffset eP S.size r +
        tupleIdx (fun i : Fin (sig.arity (eP.symm r)) ↦ t ⟨i.1, by omega⟩)}
  | .wEnd => {p : Fin ctx.D → Fin S.size | tupleIdx p = wEndIdx}
  | .ctrl opc v =>
    {t : Fin ctx.D → Fin S.size |
      let cfg := (microStep ctx.M.prog)^[tupleIdx t] (ctx.M.initMicro inp)
      cfg.1 = opc ∧ cfg.2.1 = v}
  | .cell k os =>
    {t : Fin (ctx.D + (ctx.D + 1)) → Fin S.size |
      let cfg := (microStep ctx.M.prog)^[tupleIdx (fun i : Fin ctx.D ↦ t ⟨i.1, by omega⟩)]
        (ctx.M.initMicro inp)
      (cfg.2.2 k)[tupleIdx (fun i : Fin (ctx.D + 1) ↦ t ⟨ctx.D + i.1, by omega⟩)]? = os}

private noncomputable def compRs : ∀ i : Fin ctx.numF, Set (Fin (ctx.ar i) → Fin S.size) :=
  fun i ↦ compRsSym ctx S inp wEndIdx (ctx.eSym.symm i)

private lemma comp_mem_aux (s : FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C) {a : ℕ}
    (ha : faginSymArity eP ctx.D ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C s = a)
    (f : Fin a → Fin S.size) :
    ∀ (s' : FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C), s' = s →
      ∀ (h' : faginSymArity eP ctx.D ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C s' = a),
        (f ∘ Fin.cast h') ∈ compRsSym ctx S inp wEndIdx s' ↔
          (f ∘ Fin.cast ha) ∈ compRsSym ctx S inp wEndIdx s := by
  rintro _ rfl _; rfl

private lemma comp_heRefl (x y : Fin S.size) :
    (![x, y] ∘ Fin.cast ctx.hLT) ∈ compRs ctx S inp wEndIdx ctx.pLT ↔
      (Equiv.refl (Fin S.size)).symm x < (Equiv.refl (Fin S.size)).symm y :=
  (comp_mem_aux ctx S inp wEndIdx .lt rfl ![x, y] (ctx.eSym.symm (ctx.eSym .lt))
    (ctx.eSym.symm_apply_apply .lt) ctx.hLT).trans Iff.rfl

private lemma comp_memRs (s : FaginSym m ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C) {a : ℕ}
    (ha : faginSymArity eP ctx.D ctx.M.nK ctx.M.nPC ctx.M.nσ ctx.M.C s = a) {n : ℕ}
    (vs : Fin a → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.rS s ha vs) Empty.elim env ↔
      ((env ∘ vs) ∘ Fin.cast ha) ∈ compRsSym ctx S inp wEndIdx s :=
  comp_mem_aux ctx S inp wEndIdx s ha (env ∘ vs)
    (ctx.eSym.symm (ctx.eSym s)) (ctx.eSym.symm_apply_apply s) _

private lemma comp_memUP {n : ℕ} (u : Fin n) (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.rUP u p) Empty.elim env ↔ tupleIdx (env ∘ p) = (env u).1 :=
  (comp_memRs ctx S inp wEndIdx .unaryPos rfl (Fin.cons u p) env).trans Iff.rfl

private lemma comp_memDel {n : ℕ} (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.rDel p) Empty.elim env ↔ tupleIdx (env ∘ p) = S.size :=
  (comp_memRs ctx S inp wEndIdx .delim rfl p env).trans Iff.rfl

private lemma comp_memBP {n : ℕ} (r : Fin m) (u : Fin (sig.arity (eP.symm r)) → Fin n)
    (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.rBP r u p) Empty.elim env ↔
      tupleIdx (env ∘ p) = predBlockOffset eP S.size r + tupleIdx (env ∘ u) := by
  refine (comp_memRs ctx S inp wEndIdx (.blockPos r) rfl (fAppend u p) env).trans ?_
  have hRight : (fun i : Fin ctx.D ↦
      ((env ∘ fAppend u p) ∘ Fin.cast rfl) ⟨sig.arity (eP.symm r) + i.1, by omega⟩) = env ∘ p :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Fin.cast_refl, id_eq, fAppend_apply,
        show ¬ sig.arity (eP.symm r) + i.1 < sig.arity (eP.symm r) by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by simp)
  have hLeft : (fun i : Fin (sig.arity (eP.symm r)) ↦
      ((env ∘ fAppend u p) ∘ Fin.cast rfl) ⟨i.1, by omega⟩) = env ∘ u :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Fin.cast_refl, id_eq, fAppend_apply, i.2, ↓reduceDIte]
  change (tupleIdx (fun i : Fin ctx.D ↦
      ((env ∘ fAppend u p) ∘ Fin.cast rfl) ⟨sig.arity (eP.symm r) + i.1, by omega⟩) =
    predBlockOffset eP S.size r + tupleIdx (fun i : Fin (sig.arity (eP.symm r)) ↦
      ((env ∘ fAppend u p) ∘ Fin.cast rfl) ⟨i.1, by omega⟩)) ↔ _
  rw [hRight, hLeft]

private lemma comp_memWE {n : ℕ} (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.rWE p) Empty.elim env ↔ tupleIdx (env ∘ p) = wEndIdx :=
  (comp_memRs ctx S inp wEndIdx .wEnd rfl p env).trans Iff.rfl

private lemma comp_memCtrl {n : ℕ} (opc : Option (Fin ctx.M.nPC)) (v : Fin ctx.M.nσ)
    (t : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.rCtrl opc v t) Empty.elim env ↔
      let cfg := (microStep ctx.M.prog)^[tupleIdx (env ∘ t)] (ctx.M.initMicro inp)
      cfg.1 = opc ∧ cfg.2.1 = v :=
  (comp_memRs ctx S inp wEndIdx (.ctrl opc v) rfl t env).trans Iff.rfl

private lemma comp_memCell {n : ℕ} (k : Fin ctx.M.nK) (os : Option (Fin ctx.M.C))
    (t : Fin ctx.D → Fin n) (j : Fin (ctx.D + 1) → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.rCell k os t j) Empty.elim env ↔
      let cfg := (microStep ctx.M.prog)^[tupleIdx (env ∘ t)] (ctx.M.initMicro inp)
      (cfg.2.2 k)[tupleIdx (env ∘ j)]? = os := by
  refine (comp_memRs ctx S inp wEndIdx (.cell k os) rfl (fAppend t j) env).trans ?_
  have hTime : (fun i : Fin ctx.D ↦
      ((env ∘ fAppend t j) ∘ Fin.cast rfl) ⟨i.1, by omega⟩) = env ∘ t :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Fin.cast_refl, id_eq, fAppend_apply, i.2, ↓reduceDIte]
  have hCell : (fun i : Fin (ctx.D + 1) ↦
      ((env ∘ fAppend t j) ∘ Fin.cast rfl) ⟨ctx.D + i.1, by omega⟩) = env ∘ j :=
    funext fun i ↦ by
      simp only [Function.comp_apply, Fin.cast_refl, id_eq, fAppend_apply,
        show ¬ ctx.D + i.1 < ctx.D by omega, ↓reduceDIte]
      congr 2; exact Fin.ext (by simp)
  change (((microStep ctx.M.prog)^[tupleIdx (fun i : Fin ctx.D ↦
      ((env ∘ fAppend t j) ∘ Fin.cast rfl) ⟨i.1, by omega⟩)]
        (ctx.M.initMicro inp)).2.2 k)[tupleIdx (fun i : Fin (ctx.D + 1) ↦
      ((env ∘ fAppend t j) ∘ Fin.cast rfl) ⟨ctx.D + i.1, by omega⟩)]? = os ↔ _
  rw [hTime, hCell]

private lemma comp_hMin (hSpos : 0 < S.size) {n : ℕ} (v : Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (fMin ctx.pLT ctx.hLT v) Empty.elim env ↔ (env v).1 = 0 :=
  (realize_fOrd_helpers hSpos (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
    ctx.pLT ctx.hLT (Equiv.refl _) (comp_heRefl ctx S inp wEndIdx)).1 v env

private lemma comp_hMax (hSpos : 0 < S.size) {n : ℕ} (v : Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (fMax ctx.pLT ctx.hLT v) Empty.elim env ↔ (env v).1 + 1 = S.size :=
  (realize_fOrd_helpers hSpos (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
    ctx.pLT ctx.hLT (Equiv.refl _) (comp_heRefl ctx S inp wEndIdx)).2.1 v env

private lemma comp_hSucc (hSpos : 0 < S.size) {n : ℕ} (u v : Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (fSucc ctx.pLT ctx.hLT u v) Empty.elim env ↔ (env v).1 = (env u).1 + 1 :=
  (realize_fOrd_helpers hSpos (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
    ctx.pLT ctx.hLT (Equiv.refl _) (comp_heRefl ctx S inp wEndIdx)).2.2 u v env

private lemma comp_hMinV (hSpos : 0 < S.size) {a n : ℕ} (u : Fin a → Fin n)
    (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (fMinVec ctx.pLT ctx.hLT a u) Empty.elim env ↔ tupleIdx (env ∘ u) = 0 :=
  (realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
    ctx.pLT ctx.hLT (Equiv.refl _) (comp_heRefl ctx S inp wEndIdx) a u u env).1

private lemma comp_hMaxV (hSpos : 0 < S.size) {a n : ℕ} (u : Fin a → Fin n)
    (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (fMaxVec ctx.pLT ctx.hLT a u) Empty.elim env ↔ tupleIdx (env ∘ u) + 1 = S.size ^ a :=
  (realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
    ctx.pLT ctx.hLT (Equiv.refl _) (comp_heRefl ctx S inp wEndIdx) a u u env).2.1

private lemma comp_hLtV (hSpos : 0 < S.size) {a n : ℕ} (u v : Fin a → Fin n)
    (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (fLtVec ctx.pLT ctx.hLT a u v) Empty.elim env ↔ tupleIdx (env ∘ u) < tupleIdx (env ∘ v) :=
  (realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
    ctx.pLT ctx.hLT (Equiv.refl _) (comp_heRefl ctx S inp wEndIdx) a u v env).2.2.1

private lemma comp_hSuccV (hSpos : 0 < S.size) {a n : ℕ} (u v : Fin a → Fin n)
    (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (fSuccVec ctx.pLT ctx.hLT a u v) Empty.elim env ↔
      tupleIdx (env ∘ v) = tupleIdx (env ∘ u) + 1 :=
  (realize_fVec_order hSpos (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
    ctx.pLT ctx.hLT (Equiv.refl _) (comp_heRefl ctx S inp wEndIdx) a u v env).2.2.2

private lemma comp_prevEnd_iff (hSpos : 0 < S.size) (r : ℕ) (hr : r ≤ m) {n : ℕ}
    (p : Fin ctx.D → Fin n) (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.prevEnd r hr p) Empty.elim env ↔
      tupleIdx (env ∘ p) =
        S.size + ∑ j : Fin m with j.1 < r, S.size ^ sig.arity (eP.symm j) := by
  let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
  cases r with
  | zero =>
    rw [FaginTableauCtx.prevEnd_zero, comp_memDel]
    simp only [Finset.filter_false_of_mem (fun _ _ ↦ Nat.not_lt_zero _), Finset.sum_empty, add_zero]
  | succ r' =>
    let rf : Fin m := ⟨r', hr⟩
    let a := sig.arity (eP.symm rf)
    rw [FaginTableauCtx.prevEnd_succ, realize_fExVec]
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < r' + 1) =
        insert rf (Finset.univ.filter fun j : Fin m ↦ j.1 < r') := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, rf]
      omega
    rw [hfilt, Finset.sum_insert (by simp [rf])]
    have hpos_a : 0 < S.size ^ a := Nat.pow_pos hSpos
    constructor
    · rintro ⟨xs, hboth⟩
      rw [BoundedFormula.realize_inf, comp_hMaxV ctx S inp wEndIdx hSpos, comp_memBP] at hboth
      rcases hboth with ⟨hmx, hbp⟩
      rw [fAppend_comp_natAdd] at hmx
      rw [fAppend_comp_castAdd, fAppend_comp_natAdd] at hbp
      simp only [predBlockOffset_def] at hbp
      dsimp only [a, rf] at hmx hpos_a ⊢
      omega
    · intro hp
      let uMax : Fin a → Fin S.size := decodeTuple S.size (S.size ^ a - 1) (by omega)
      refine ⟨uMax, ?_⟩
      rw [BoundedFormula.realize_inf, comp_hMaxV ctx S inp wEndIdx hSpos, comp_memBP]
      rw [fAppend_comp_castAdd, fAppend_comp_natAdd, tupleIdx_decodeTuple]
      simp only [predBlockOffset_def]
      dsimp only [a, rf] at hpos_a hp ⊢
      omega

private lemma comp_prevEnd_m_iff (hSpos : 0 < S.size) {n : ℕ} (p : Fin ctx.D → Fin n)
    (env : Fin n → Fin S.size) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ n
      (ctx.prevEnd m le_rfl p) Empty.elim env ↔
      tupleIdx (env ∘ p) = encStructLen eP S.size - 1 := by
  rw [comp_prevEnd_iff ctx S inp wEndIdx hSpos m le_rfl p env]
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < m) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.2
  rw [hfilt, encStructLen_def]
  omega

private lemma completeness_layout (hS2 : 2 ≤ S.size)
    (hwEnd_ge : encStructLen eP S.size - 1 ≤ wEndIdx) (hwEnd_lt : wEndIdx + 1 < S.size ^ ctx.D) :
    let instS := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
      (compRs ctx S inp wEndIdx)
    @BoundedFormula.Realize _ (Fin S.size) instS _ 0 ctx.φOrd Empty.elim Fin.elim0 ∧
    @BoundedFormula.Realize _ (Fin S.size) instS _ 0 ctx.φUP Empty.elim Fin.elim0 ∧
    @BoundedFormula.Realize _ (Fin S.size) instS _ 0 ctx.φDel Empty.elim Fin.elim0 ∧
    @BoundedFormula.Realize _ (Fin S.size) instS _ 0 ctx.φBlocks Empty.elim Fin.elim0 ∧
    @BoundedFormula.Realize _ (Fin S.size) instS _ 0 ctx.φWE Empty.elim Fin.elim0 ∧
    @BoundedFormula.Realize _ (Fin S.size) instS _ 0 ctx.φFunc Empty.elim Fin.elim0 := by
  intro instS
  have hSpos : 0 < S.size := by omega
  obtain ⟨hD_inp, _⟩ := ctx.hD_bounds S.size hS2
  have hS_ltD : S.size < S.size ^ ctx.D := by
    have : S.size < encStructLen eP S.size := by simp only [encStructLen_def]; omega
    omega
  have hMin {n} (v : Fin n) (e : Fin n → Fin S.size) := comp_hMin ctx S inp wEndIdx hSpos v e
  have hMax {n} (v : Fin n) (e : Fin n → Fin S.size) := comp_hMax ctx S inp wEndIdx hSpos v e
  have hSucc {n} (u v : Fin n) (e : Fin n → Fin S.size) :=
    comp_hSucc ctx S inp wEndIdx hSpos u v e
  have hMinV {a n} (u : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hMinV ctx S inp wEndIdx hSpos u e
  have hMaxV {a n} (u : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hMaxV ctx S inp wEndIdx hSpos u e
  have hLtV {a n} (u v : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hLtV ctx S inp wEndIdx hSpos u v e
  have hSuccV {a n} (u v : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hSuccV ctx S inp wEndIdx hSpos u v e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Step 1: Strict total order `φOrd`
    rw [FaginTableauCtx.φOrd_def, realize_fStrictOrd]
    simp only [comp_heRefl, Equiv.refl_symm, Equiv.refl_apply]
    exact ⟨fun x ↦ lt_irrefl x, fun _ _ _ ↦ lt_trans, fun x y ↦ lt_trichotomy x y⟩
  · -- Step 2: Unary domain positions `φUP`
    rw [FaginTableauCtx.φUP_def]
    simp only [BoundedFormula.realize_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [BoundedFormula.realize_all]
      intro u
      rw [realize_fExVec]
      refine ⟨decodeTuple S.size u.1 (lt_trans u.2 hS_ltD), ?_⟩
      rw [comp_memUP, fAppend_comp_natAdd, tupleIdx_decodeTuple, fAppend_castAdd]
      rfl
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, comp_memUP, realize_fEqVec]
      intro hleft hright
      exact tupleIdx_injective (hleft.trans hright.symm)
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, hMin, comp_memUP, hMinV]
      intro hmin
      rw [hmin]
      exact ⟨id, id⟩
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, hSucc, comp_memUP, hSuccV]
      intro hsc hup
      rw [hup, hsc]
      exact ⟨id, id⟩
  · -- Step 3: Delimiter position `φDel`
    rw [FaginTableauCtx.φDel_def]
    simp only [BoundedFormula.realize_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [realize_fExVec0]
      refine ⟨decodeTuple S.size S.size hS_ltD, ?_⟩
      rw [comp_memDel]
      exact tupleIdx_decodeTuple S.size S.size hS_ltD
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, comp_memDel, realize_fEqVec]
      intro hleft hright
      exact tupleIdx_injective (hleft.trans hright.symm)
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, hMax, comp_memUP,
        comp_memDel, hSuccV]
      intro hmx hup
      rw [hup, hmx]
      exact ⟨id, id⟩
  · -- Step 4: Predicate block positions `φBlocks`
    rw [FaginTableauCtx.φBlocks_def, realize_fBigAnd]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨r, _, rfl⟩
    let a := sig.arity (eP.symm r)
    have hr_bound (u : Fin a → Fin S.size) :
        predBlockOffset eP S.size r + tupleIdx u < S.size ^ ctx.D :=
      lt_trans (predBlockOffset_add_tupleIdx_lt_encStructLen eP S.size r u) (by omega)
    simp only [BoundedFormula.realize_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_fAllVec0]
      intro u
      rw [realize_fExVec]
      refine ⟨decodeTuple S.size (predBlockOffset eP S.size r + tupleIdx u) (hr_bound u), ?_⟩
      rw [comp_memBP, fAppend_comp_natAdd,
        show fAppend u (decodeTuple S.size _ (hr_bound u)) ∘ (fun j ↦ Fin.castAdd ctx.D j) = u from
          funext fun j ↦ fAppend_castAdd _ _ j,
        tupleIdx_decodeTuple]
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, comp_memBP, realize_fEqVec]
      intro hleft hright
      exact tupleIdx_injective (hleft.trans hright.symm)
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, hMinV,
        comp_prevEnd_iff ctx S inp wEndIdx hSpos, comp_memBP, hSuccV]
      intro hmin hpv
      rw [hmin, hpv]
      simp only [predBlockOffset_def, add_zero]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, hSuccV, comp_memBP]
      intro hsu hbp
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · -- Step 5: Witness end position `φWE`
    rw [FaginTableauCtx.φWE_def]
    simp only [BoundedFormula.realize_inf]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_fExVec0]
      refine ⟨decodeTuple S.size wEndIdx (by omega), ?_⟩
      rw [comp_memWE]
      exact tupleIdx_decodeTuple S.size wEndIdx (by omega)
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, comp_memWE, realize_fEqVec]
      intro hleft hright
      exact tupleIdx_injective (hleft.trans hright.symm)
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup,
        comp_prevEnd_m_iff ctx S inp wEndIdx hSpos, comp_memWE, realize_fEqVec, hLtV]
      intro hL hW
      have hle : tupleIdx (env ∘ FaginTableauCtx.shift 0 ctx.D (by omega)) ≤
          tupleIdx (env ∘ FaginTableauCtx.shift ctx.D ctx.D (by omega)) := by
        rw [hL, hW]
        omega
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact .inl (tupleIdx_injective heq)
      · exact .inr hlt
    · rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, comp_memWE, hMaxV]
      intro hW hmx
      omega
  · -- Step 6: Functional determinism of control and stack cells `φFunc`
    rw [FaginTableauCtx.φFunc_def]
    simp only [BoundedFormula.realize_inf]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [realize_fAllVec0]
      intro t
      rw [realize_fBigOr]
      let cfg := (microStep ctx.M.prog)^[tupleIdx t] (ctx.M.initMicro inp)
      exact ⟨_, List.mem_map.mpr
          ⟨(cfg.1, cfg.2.1), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
        by rw [comp_memCtrl]; exact ⟨rfl, rfl⟩⟩
    · rw [realize_fAllVec0]
      intro t
      rw [realize_fBigAnd]
      intro φ hφ
      rcases List.mem_flatMap.mp hφ with ⟨cv₁, _, hφ₂⟩
      rcases List.mem_map.mp hφ₂ with ⟨cv₂, hne, rfl⟩
      have hne' : cv₂ ≠ cv₁ := by simpa using (List.mem_filter.mp hne).2
      simp only [BoundedFormula.realize_not, BoundedFormula.realize_inf, comp_memCtrl]
      rintro ⟨hctrl₁, hctrl₂⟩
      exact hne' (Prod.ext (hctrl₂.1.symm.trans hctrl₁.1) (hctrl₂.2.symm.trans hctrl₁.2))
    · rw [realize_fBigAnd]
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨k, _, rfl⟩
      simp only [BoundedFormula.realize_inf]
      refine ⟨?_, ?_⟩
      · rw [realize_fAllVec0]
        intro env
        rw [realize_fBigOr]
        let tV := env ∘ FaginTableauCtx.shift 0 ctx.D (by omega)
        let jV := env ∘ FaginTableauCtx.shift ctx.D (ctx.D + 1) (by omega)
        let os := (((microStep ctx.M.prog)^[tupleIdx tV] (ctx.M.initMicro inp)).2.2 k)[tupleIdx jV]?
        exact ⟨_, List.mem_map.mpr ⟨os, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
          by rw [comp_memCell]⟩
      · rw [realize_fAllVec0]
        intro env
        rw [realize_fBigAnd]
        intro ψ hψ
        rcases List.mem_flatMap.mp hψ with ⟨os₁, _, hψ₂⟩
        rcases List.mem_map.mp hψ₂ with ⟨os₂, hne, rfl⟩
        have hne' : os₂ ≠ os₁ := by simpa using (List.mem_filter.mp hne).2
        simp only [BoundedFormula.realize_not, BoundedFormula.realize_inf, comp_memCell]
        rintro ⟨hcell₁, hcell₂⟩
        exact hne' (hcell₂.symm.trans hcell₁)

private lemma tupleIdx_init_decomp {N : ℕ} :
    ∀ (a : ℕ) (v : Fin (a + 1) → Fin N),
      tupleIdx v = tupleIdx (Fin.init v) + N ^ a * (v (Fin.last a)).1
  | 0, v => by simp [tupleIdx_succ, tupleIdx_zero]
  | a + 1, v => by
    have h1 : Fin.init (Fin.tail v) = Fin.tail (Fin.init v) := funext fun _ ↦ rfl
    have h2 : Fin.init v 0 = v 0 := rfl
    have h3 : Fin.tail v (Fin.last a) = v (Fin.last (a + 1)) := rfl
    conv_lhs => rw [tupleIdx_succ]
    rw [tupleIdx_init_decomp a (Fin.tail v), h1, h3]
    conv_rhs => rw [tupleIdx_succ, h2, pow_succ']
    ring

private lemma completeness_init (hS2 : 2 ≤ S.size) (w : List Bool)
    (hinp_def : inp = (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)
      (S, w)).map ctx.Mtm.inputAlphabet.symm)
    (hinp_lt : inp.length + 1 < S.size ^ ctx.D) (hwEnd_def : wEndIdx = inp.length - 1) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ 0
      ctx.φInit Empty.elim Fin.elim0 := by
  let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
  have hSpos : 0 < S.size := by omega
  have hinp_len : inp.length = encStructLen eP S.size + w.length := by
    rw [hinp_def]
    simp [length_encodeFinRelStruct]
  have hEncLen_pos : 0 < encStructLen eP S.size := by simp [encStructLen_def]
  have hMin {n} (v : Fin n) (e : Fin n → Fin S.size) := comp_hMin ctx S inp wEndIdx hSpos v e
  have hMinV {a n} (u : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hMinV ctx S inp wEndIdx hSpos u e
  have hLtV {a n} (u v : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hLtV ctx S inp wEndIdx hSpos u v e
  rw [FaginTableauCtx.φInit_def]
  simp only [BoundedFormula.realize_inf]
  refine ⟨?_, ?_⟩
  · -- Step 1: Initial control state at `t = 0`
    rw [realize_fAllVec0]
    intro t
    simp only [BoundedFormula.realize_imp, hMinV, comp_memCtrl]
    intro ht
    rw [ht]
    exact ⟨rfl, rfl⟩
  · -- Step 2: Initial stack contents at `t = 0`
    rw [realize_fBigAnd]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨k, _, rfl⟩
    by_cases hk : k = ctx.k0
    · subst hk
      simp only [↓reduceIte]
      rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        hMinV, hMin]
      intro hminT
      set jV := env ∘ FaginTableauCtx.shift ctx.D (ctx.D + 1) (by omega)
      have hj_decomp :
          tupleIdx jV = tupleIdx (Fin.init jV) + S.size ^ ctx.D * (jV (Fin.last ctx.D)).1 :=
        tupleIdx_init_decomp ctx.D jV
      refine ⟨fun hnot0 ↦ ?_, fun h0 ↦ ?_⟩
      · have hge : S.size ^ ctx.D ≤ tupleIdx jV := by
          have hpos : 1 ≤ (jV (Fin.last ctx.D)).1 := Nat.pos_of_ne_zero hnot0
          calc S.size ^ ctx.D = S.size ^ ctx.D * 1 := (Nat.mul_one _).symm
            _ ≤ S.size ^ ctx.D * (jV (Fin.last ctx.D)).1 := Nat.mul_le_mul_left _ hpos
            _ ≤ tupleIdx jV := by omega
        rw [comp_memCell]
        dsimp only
        rw [hminT]
        simp only [Function.iterate_zero_apply, MicroCompiled.initMicro_def, FaginTableauCtx.k0_def,
          ↓reduceIte]
        exact List.getElem?_eq_none (by rw [List.length_map]; dsimp only [jV] at hge; omega)
      · have hj_eq : tupleIdx jV = tupleIdx (Fin.init jV) := by
          rw [hj_decomp, show (jV (Fin.last ctx.D)).1 = 0 from h0, Nat.mul_zero, add_zero]
        have hInitJV :
            (env ∘ fun i ↦ FaginTableauCtx.shift ctx.D (ctx.D + 1) (by omega) i.castSucc) =
              Fin.init jV := rfl
        have hcell_eq {m' : ℕ} (ext : Fin m' → Fin S.size) (os : Option (Fin ctx.M.C)) :
            @BoundedFormula.Realize _ (Fin S.size)
              (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
                (compRs ctx S inp wEndIdx)) _ _
              (ctx.rCell ctx.k0 os
                (fun i ↦ Fin.castAdd m' (FaginTableauCtx.shift 0 ctx.D (by omega) i))
                (fun i ↦ Fin.castAdd m' (FaginTableauCtx.shift ctx.D (ctx.D + 1) (by omega) i)))
              Empty.elim (fAppend env ext) ↔
              (inp.map ctx.M.inSym)[tupleIdx (Fin.init jV)]? = os := by
          rw [comp_memCell]
          dsimp only
          rw [fAppend_comp_castAdd, fAppend_comp_castAdd, hminT, hj_eq]
          simp only [Function.iterate_zero_apply, MicroCompiled.initMicro_def,
            FaginTableauCtx.k0_def, ↓reduceIte]
        refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [BoundedFormula.realize_all]
          intro u
          simp only [BoundedFormula.realize_imp, comp_memUP, comp_memCell]
          rw [snoc_comp_castSucc _ _ (fun i ↦ FaginTableauCtx.shift ctx.D (ctx.D + 1) (by omega)
              i.castSucc),
            Fin.snoc_last,
            snoc_comp_castSucc _ _ (FaginTableauCtx.shift 0 ctx.D (by omega)),
            snoc_comp_castSucc _ _ (FaginTableauCtx.shift ctx.D (ctx.D + 1) (by omega))]
          intro hu
          rw [hInitJV] at hu
          rw [hminT, hj_eq, hu]
          have hlt : u.1 < (encodeFinRelStruct eP S).length := by
            rw [length_encodeFinRelStruct, encStructLen_def]
            omega
          simp only [Function.iterate_zero_apply, MicroCompiled.initMicro_def,
            FaginTableauCtx.k0_def, ↓reduceIte, hinp_def, List.getElem?_map, encodeProdList_apply]
          rw [List.getElem?_append_left (by rw [List.length_map]; exact hlt),
            List.getElem?_map, List.getElem?_eq_getElem hlt]
          have hg := (getD_encodeFinRelStruct_prefix eP S).1 u.1 u.2
          rw [List.getD_eq_getElem _ _ hlt] at hg
          simp [hg, FaginTableauCtx.symIn_def]
        · rw [comp_memDel, comp_memCell]
          intro hdel
          have hdel' : tupleIdx (Fin.init jV) = S.size := hdel
          dsimp only
          rw [hminT, hj_eq, hdel']
          have hlt : S.size < (encodeFinRelStruct eP S).length := by
            rw [length_encodeFinRelStruct, encStructLen_def]
            omega
          simp only [Function.iterate_zero_apply, MicroCompiled.initMicro_def,
            FaginTableauCtx.k0_def, ↓reduceIte, hinp_def, List.getElem?_map, encodeProdList_apply]
          rw [List.getElem?_append_left (by rw [List.length_map]; exact hlt),
            List.getElem?_map, List.getElem?_eq_getElem hlt]
          have hg := (getD_encodeFinRelStruct_prefix eP S).2
          rw [List.getD_eq_getElem _ _ hlt] at hg
          simp [hg, FaginTableauCtx.symIn_def]
        · rw [realize_fBigAnd]
          intro ψ hψ
          rcases List.mem_map.mp hψ with ⟨r, _, rfl⟩
          rw [realize_fAllVec]
          intro u
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf,
            BoundedFormula.realize_not, comp_memBP, realize_fPred]
          rw [fAppend_comp_natAdd, fAppend_comp_castAdd, hInitJV]
          intro hbp
          have hlt_b : predBlockOffset eP S.size r + tupleIdx u <
              (encodeFinRelStruct eP S).length := by
            rw [length_encodeFinRelStruct]
            exact predBlockOffset_add_tupleIdx_lt_encStructLen eP S.size r u
          have hget : (encodeFinRelStruct eP S)[predBlockOffset eP S.size r + tupleIdx u]? =
              some (S.rel (eP.symm r) u) := by
            rw [List.getElem?_eq_getElem hlt_b]
            have hg := getD_encodeFinRelStruct_pred eP S r u
            rw [List.getD_eq_getElem _ _ hlt_b] at hg
            exact congrArg some hg
          have hcell_val : (inp.map ctx.M.inSym)[tupleIdx (Fin.init jV)]? =
              some (ctx.symIn (.inl (S.rel (eP.symm r) u))) := by
            rw [hbp, hinp_def, List.getElem?_map, List.getElem?_map, encodeProdList_apply,
              List.getElem?_append_left (by simp [hlt_b]), List.getElem?_map, hget]
            simp [FaginTableauCtx.symIn_def]
          refine ⟨fun hrel ↦ ?_, fun hnrel ↦ ?_⟩
          · rw [hcell_eq u, hcell_val]
            simp [hrel]
          · rw [hcell_eq u, hcell_val]
            simp [Bool.eq_false_iff.mpr hnrel]
        · rw [realize_fAllVec]
          intro ext
          simp only [BoundedFormula.realize_imp, BoundedFormula.realize_sup,
            comp_prevEnd_m_iff ctx S inp wEndIdx hSpos, comp_memWE, realize_fEqVec, hLtV]
          rw [fAppend_comp_castAdd, hInitJV]
          intro hL hW hlt_enc hle_wEnd
          have hj_lo : encStructLen eP S.size ≤ tupleIdx (Fin.init jV) := by
            rw [hL] at hlt_enc
            omega
          have hj_hi : tupleIdx (Fin.init jV) ≤ wEndIdx := by
            rcases hle_wEnd with heq | hlt
            · rw [heq, hW]
            · rw [hW] at hlt
              omega
          have hd_lt : tupleIdx (Fin.init jV) - encStructLen eP S.size < w.length := by omega
          have hval : (inp.map ctx.M.inSym)[tupleIdx (Fin.init jV)]? =
              some (ctx.symIn (.inr (w[tupleIdx (Fin.init jV) - encStructLen eP S.size]))) := by
            rw [hinp_def, List.getElem?_map, List.getElem?_map, encodeProdList_apply,
              List.getElem?_append_right (by simp [length_encodeFinRelStruct]; omega),
              List.length_map, length_encodeFinRelStruct, List.getElem?_map, id_eq,
              List.getElem?_eq_getElem hd_lt]
            simp [FaginTableauCtx.symIn_def]
          rw [hcell_eq ext, hcell_eq ext, hval]
          cases w[tupleIdx (Fin.init jV) - encStructLen eP S.size] <;> simp
        · rw [realize_fAllVec]
          intro ext
          simp only [BoundedFormula.realize_imp, comp_memWE, hLtV]
          rw [fAppend_comp_castAdd, hInitJV]
          intro hW hltW
          rw [hW] at hltW
          rw [hcell_eq ext]
          exact List.getElem?_eq_none (by simp only [List.length_map]; omega)
    · simp only [hk, ↓reduceIte]
      rw [realize_fAllVec0]
      intro env
      simp only [BoundedFormula.realize_imp, hMinV, comp_memCell]
      intro hminT
      rw [hminT]
      simp only [Function.iterate_zero_apply, MicroCompiled.initMicro_def,
        show k ≠ ctx.M.eK ctx.Mtm.tm.k₀ from hk, ↓reduceIte, List.getElem?_nil]

private lemma fAppend_comp_natAdd_comp {W : Type*} {n m' a : ℕ} (env : Fin n → W)
    (ext : Fin m' → W) (v : Fin a → Fin m') :
    fAppend env ext ∘ (fun i ↦ Fin.natAdd n (v i)) = ext ∘ v :=
  funext fun _ ↦ fAppend_natAdd _ _ _

private lemma completeness_step (hS2 : 2 ≤ S.size)
    (hinp_lt : inp.length + 1 < S.size ^ ctx.D) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ 0
      ctx.φStep Empty.elim Fin.elim0 := by
  let instS := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
    (compRs ctx S inp wEndIdx)
  have hSpos : 0 < S.size := by omega
  have hMinV {a n} (u : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hMinV ctx S inp wEndIdx hSpos u e
  have hMaxV {a n} (u : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hMaxV ctx S inp wEndIdx hSpos u e
  have hSuccV {a n} (u v : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hSuccV ctx S inp wEndIdx hSpos u v e
  rw [FaginTableauCtx.φStep_def, realize_fAllVec0]
  intro env
  simp only [BoundedFormula.realize_imp, hSuccV, BoundedFormula.realize_inf]
  intro hsu
  set t1V := env ∘ FaginTableauCtx.shift 0 ctx.D (by omega)
  set t2V := env ∘ FaginTableauCtx.shift ctx.D ctx.D (by omega)
  set cfg := (microStep ctx.M.prog)^[tupleIdx t1V] (ctx.M.initMicro inp)
  have hcfg2 :
      (microStep ctx.M.prog)^[tupleIdx t2V] (ctx.M.initMicro inp) = microStep ctx.M.prog cfg := by
    rw [hsu, Function.iterate_succ_apply']
  refine ⟨?_, ?_⟩
  · -- Step 1: Control-state transitions
    rw [realize_fBigAnd]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨⟨opc, v⟩, _, rfl⟩
    rcases opc with _ | pc
    · dsimp only
      simp only [BoundedFormula.realize_imp, comp_memCtrl]
      intro hctrl
      rw [hcfg2, microStep_def]
      dsimp only
      rw [hctrl.1, hctrl.2]
      exact ⟨rfl, rfl⟩
    · dsimp only
      cases hop : ctx.M.prog pc with
      | peek k f next | pop k f next =>
        dsimp only
        rw [realize_fAllVec]
        intro jV
        simp only [BoundedFormula.realize_imp, hMinV]
        rw [fAppend_comp_natAdd]
        intro hj0
        rw [realize_fBigAnd]
        intro ψ hψ
        rcases List.mem_map.mp hψ with ⟨hSym, _, rfl⟩
        simp only [BoundedFormula.realize_imp, comp_memCtrl, comp_memCell]
        rw [fAppend_comp_castAdd, fAppend_comp_castAdd, fAppend_comp_natAdd, hj0]
        intro hctrl hcell
        have hhead : microReadHead ctx.M.prog (some pc) cfg.2.2 = hSym := by
          have h0 : (cfg.2.2 k).head? = (cfg.2.2 k)[0]? := by cases cfg.2.2 k <;> rfl
          simp only [microReadHead_def, hop, h0]
          exact hcell
        rw [hcfg2, microStep_def]
        dsimp only
        rw [hctrl.1, hctrl.2, hhead]
        exact ⟨rfl, rfl⟩
      | push _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
        dsimp only
        simp only [BoundedFormula.realize_imp, comp_memCtrl]
        intro hctrl
        have hhead : microReadHead ctx.M.prog (some pc) cfg.2.2 = none := by
          simp [microReadHead_def, hop]
        rw [hcfg2, microStep_def]
        dsimp only
        rw [hctrl.1, hctrl.2, hhead]
        exact ⟨rfl, rfl⟩
  · -- Step 2: Stack-cell transitions
    rw [realize_fBigAnd]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨⟨opc, v⟩, _, rfl⟩
    rw [realize_fBigAnd]
    intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨k, _, rfl⟩
    let allSym : List (Option (Fin ctx.M.C)) := Finset.univ.toList
    have hcopy_ok (hunch : cfg.1 = opc → cfg.2.1 = v →
        microStepStk ctx.M.prog k opc v (cfg.2.2 k) = cfg.2.2 k) :
        @BoundedFormula.Realize _ (Fin S.size) instS _ (ctx.D + ctx.D)
          (fAllVec (ctx.D + 1) (fBigAnd (allSym.map fun os ↦
            ctx.rCtrl opc v (fun i ↦ Fin.castAdd (ctx.D + 1)
              (FaginTableauCtx.shift 0 ctx.D (by omega) i)) ⟹
            ctx.rCell k os (fun i ↦ Fin.castAdd (ctx.D + 1)
              (FaginTableauCtx.shift 0 ctx.D (by omega) i)) (fun i ↦ Fin.natAdd _ i) ⟹
            ctx.rCell k os (fun i ↦ Fin.castAdd (ctx.D + 1)
              (FaginTableauCtx.shift ctx.D ctx.D (by omega) i)) (fun i ↦ Fin.natAdd _ i))))
          Empty.elim env := by
      rw [realize_fAllVec]
      intro jV
      rw [realize_fBigAnd]
      intro χ hχ
      rcases List.mem_map.mp hχ with ⟨os, _, rfl⟩
      simp only [BoundedFormula.realize_imp, comp_memCtrl, comp_memCell]
      rw [fAppend_comp_castAdd, fAppend_comp_castAdd, fAppend_comp_natAdd]
      intro hctrl hcell
      rw [hcfg2, microStep_def]
      dsimp only
      rw [hctrl.1, hctrl.2, hunch hctrl.1 hctrl.2]
      exact hcell
    rcases opc with _ | pc
    · dsimp only
      exact hcopy_ok fun _ _ ↦ rfl
    · dsimp only
      cases hop : ctx.M.prog pc with
      | push k' f next =>
        dsimp only
        by_cases hkk : k' = k
        · simp only [hkk, ↓reduceIte, BoundedFormula.realize_inf]
          refine ⟨?_, ?_⟩
          · rw [realize_fAllVec]
            intro jV
            simp only [BoundedFormula.realize_imp, hMinV, comp_memCtrl, comp_memCell]
            rw [fAppend_comp_castAdd, fAppend_comp_castAdd, fAppend_comp_natAdd]
            intro hj0 hctrl
            rw [hj0, hcfg2, microStep_def]
            dsimp only
            rw [hctrl.1, hctrl.2]
            simp [microStepStk_def, hop, hkk]
          · rw [realize_fAllVec]
            intro j12
            simp only [BoundedFormula.realize_imp, hSuccV, comp_memCtrl]
            let j1 : Fin (ctx.D + 1) → Fin S.size := fun i ↦ j12 (Fin.castAdd (ctx.D + 1) i)
            let j2 : Fin (ctx.D + 1) → Fin S.size := fun i ↦ j12 (Fin.natAdd (ctx.D + 1) i)
            have hJ1 : fAppend env j12 ∘
                (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.castAdd (ctx.D + 1) i)) = j1 :=
              fAppend_comp_natAdd_comp env j12 (Fin.castAdd (ctx.D + 1))
            have hJ2 : fAppend env j12 ∘
                (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.natAdd (ctx.D + 1) i)) = j2 :=
              fAppend_comp_natAdd_comp env j12 (Fin.natAdd (ctx.D + 1))
            rw [hJ1, hJ2, fAppend_comp_castAdd]
            intro hsuJ hctrl
            rw [realize_fBigAnd]
            intro χ hχ
            rcases List.mem_map.mp hχ with ⟨os, _, rfl⟩
            simp only [BoundedFormula.realize_imp, comp_memCell, fAppend_comp_castAdd, hJ1, hJ2]
            intro hcell
            rw [hsuJ, hcfg2, microStep_def]
            dsimp only
            rw [hctrl.1, hctrl.2]
            simp only [microStepStk_def, hop, hkk, ↓reduceIte, List.getElem?_cons_succ]
            exact hcell
        · simp only [hkk, ↓reduceIte]
          exact hcopy_ok fun _ _ ↦ by simp [microStepStk_def, hop, hkk]
      | pop k' f next =>
        dsimp only
        by_cases hkk : k' = k
        · simp only [hkk, ↓reduceIte, BoundedFormula.realize_inf]
          refine ⟨?_, ?_⟩
          · rw [realize_fAllVec]
            intro j12
            simp only [BoundedFormula.realize_imp, hSuccV, comp_memCtrl]
            let j1 : Fin (ctx.D + 1) → Fin S.size := fun i ↦ j12 (Fin.castAdd (ctx.D + 1) i)
            let j2 : Fin (ctx.D + 1) → Fin S.size := fun i ↦ j12 (Fin.natAdd (ctx.D + 1) i)
            have hJ1 : fAppend env j12 ∘
                (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.castAdd (ctx.D + 1) i)) = j1 :=
              fAppend_comp_natAdd_comp env j12 (Fin.castAdd (ctx.D + 1))
            have hJ2 : fAppend env j12 ∘
                (fun i ↦ Fin.natAdd (ctx.D + ctx.D) (Fin.natAdd (ctx.D + 1) i)) = j2 :=
              fAppend_comp_natAdd_comp env j12 (Fin.natAdd (ctx.D + 1))
            rw [hJ1, hJ2, fAppend_comp_castAdd]
            intro hsuJ hctrl
            rw [realize_fBigAnd]
            intro χ hχ
            rcases List.mem_map.mp hχ with ⟨os, _, rfl⟩
            simp only [BoundedFormula.realize_imp, comp_memCell, fAppend_comp_castAdd, hJ1, hJ2]
            intro hcell
            rw [hcfg2, microStep_def]
            dsimp only
            rw [hctrl.1, hctrl.2]
            simp only [microStepStk_def, hop, hkk, ↓reduceIte]
            have ht : (cfg.2.2 k).tail[tupleIdx j1]? = (cfg.2.2 k)[tupleIdx j1 + 1]? := by
              cases cfg.2.2 k <;> rfl
            rw [ht, ← hsuJ]
            exact hcell
          · rw [realize_fAllVec]
            intro jV
            simp only [BoundedFormula.realize_imp, hMaxV, comp_memCtrl, comp_memCell]
            rw [fAppend_comp_castAdd, fAppend_comp_castAdd, fAppend_comp_natAdd]
            intro hjM hctrl
            rw [hcfg2, microStep_def]
            dsimp only
            rw [hctrl.1, hctrl.2]
            simp only [microStepStk_def, hop, hkk, ↓reduceIte]
            have hlen_cfg : (cfg.2.2 k).length < S.size ^ (ctx.D + 1) := by
              have hle1 :=
                length_iterate_microStep_le ctx.M.prog (ctx.M.initMicro inp) (tupleIdx t1V) k
              have hle0 : ((ctx.M.initMicro inp).2.2 k).length ≤ S.size ^ ctx.D - 1 := by
                simp only [MicroCompiled.initMicro_def]
                split_ifs <;> simp only [List.length_map, List.length_nil] <;> omega
              have hpow : 2 * S.size ^ ctx.D ≤ S.size ^ (ctx.D + 1) := by
                rw [pow_succ']
                exact Nat.mul_le_mul_right _ hS2
              have := tupleIdx_lt t1V
              dsimp only [cfg]
              omega
            exact List.getElem?_eq_none (by simp only [List.length_tail]; omega)
        · simp only [hkk, ↓reduceIte]
          exact hcopy_ok fun _ _ ↦ by simp [microStepStk_def, hop, hkk]
      | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
        dsimp only
        exact hcopy_ok fun _ _ ↦ by simp [microStepStk_def, hop]

private lemma completeness_acc (hS2 : 2 ≤ S.size) (w : List Bool)
    (hw_bound : w.length ≤ ctx.q.eval (encStructLen eP S.size))
    (hV'true : (decide (w.length ≤ ctx.q.eval (encodeFinRelStruct eP S).length) &&
      ctx.V (S, w)) = true)
    (hinp_def : inp = (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)
      (S, w)).map ctx.Mtm.inputAlphabet.symm) :
    @BoundedFormula.Realize _ (Fin S.size)
      (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)) _ 0
      ctx.φAcc Empty.elim Fin.elim0 := by
  let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) (compRs ctx S inp wEndIdx)
  have hSpos : 0 < S.size := by omega
  obtain ⟨_, hD_time⟩ := ctx.hD_bounds S.size hS2
  have hMinV {a n} (u : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hMinV ctx S inp wEndIdx hSpos u e
  have hMaxV {a n} (u : Fin a → Fin n) (e : Fin n → Fin S.size) :=
    comp_hMaxV ctx S inp wEndIdx hSpos u e
  rw [FaginTableauCtx.φAcc_def, realize_fAllVec0]
  intro env
  simp only [BoundedFormula.realize_imp, hMaxV, hMinV, BoundedFormula.realize_inf]
  intro hmxT hminJ
  have hout := ctx.M.simulate_outputsInTime (ctx.Mtm.outputsFun (S, w))
  have hT_le : ctx.M.maxDepth * ctx.Mtm.time.eval (encodeProdList (encodeFinRelStruct eP)
      (id : List Bool → List Bool) (S, w)).length ≤
      tupleIdx (env ∘ FaginTableauCtx.shift 0 ctx.D (by omega)) := by
    have hlen_le : (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)
        (S, w)).length ≤ encStructLen eP S.size + ctx.q.eval (encStructLen eP S.size) := by
      simp only [length_encodeProdList, length_encodeFinRelStruct, id_eq]
      omega
    have hmono := Polynomial.monotone_eval_nat ctx.Mtm.time hlen_le
    dsimp only at hmono
    have hmul := Nat.mul_le_mul_left ctx.M.maxDepth hmono
    omega
  have hResEq :
      (microStep ctx.M.prog)^[tupleIdx (env ∘ FaginTableauCtx.shift 0 ctx.D (by omega))]
        (ctx.M.initMicro inp) =
      (microStep ctx.M.prog)^[ctx.M.maxDepth * ctx.Mtm.time.eval
        (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S, w)).length]
        (ctx.M.initMicro inp) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hT_le
    rw [hd, Nat.add_comm, Function.iterate_add_apply]
    rcases hr : (microStep ctx.M.prog)^[ctx.M.maxDepth * ctx.Mtm.time.eval
      (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S, w)).length]
      (ctx.M.initMicro inp) with ⟨opc, v, stks⟩
    have hpc : opc = none := by
      have hhalt : ((microStep ctx.M.prog)^[ctx.M.maxDepth * ctx.Mtm.time.eval
          (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S, w)).length]
          (ctx.M.initMicro inp)).1 = none := by
        rw [hinp_def]
        exact hout.1
      rw [hr] at hhalt
      exact hhalt
    subst hpc
    exact iterate_microStep_none ctx.M.prog v stks d
  set res :=
    (microStep ctx.M.prog)^[tupleIdx (env ∘ FaginTableauCtx.shift 0 ctx.D (by omega))]
      (ctx.M.initMicro inp)
  have hres1 : res.1 = none := by
    rw [hResEq, hinp_def]
    exact hout.1
  have hres2 : (res.2.2 ctx.k1).head?.bind (ctx.M.ev ctx.Mtm.tm.k₁) =
      some (ctx.Mtm.outputAlphabet.symm true) := by
    rw [hResEq, hinp_def]
    have hhead_out := hout.2
    change (((microStep ctx.M.prog)^[ctx.M.maxDepth * ctx.Mtm.time.eval
        (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S, w)).length]
        (ctx.M.initMicro ((encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)
          (S, w)).map ctx.Mtm.inputAlphabet.symm))).2.2 ctx.k1).head?.bind
        (ctx.M.ev ctx.Mtm.tm.k₁) = _ at hhead_out
    rw [hV'true] at hhead_out
    exact hhead_out
  refine ⟨?_, ?_⟩
  · rw [realize_fBigOr]
    exact ⟨_, List.mem_map.mpr ⟨res.2.1, List.mem_finRange _, rfl⟩,
      by rw [comp_memCtrl]; exact ⟨hres1, rfl⟩⟩
  · rw [realize_fBigOr]
    rcases hhd : (res.2.2 ctx.k1).head? with _ | cAcc
    · rw [hhd] at hres2
      cases hres2
    · rw [hhd, Option.bind_some] at hres2
      refine ⟨_, List.mem_map.mpr ⟨cAcc, List.mem_filter.mpr ⟨List.mem_finRange cAcc,
        by simp [hres2]⟩, rfl⟩, ?_⟩
      rw [comp_memCell]
      dsimp only
      rw [hminJ]
      have hhd0 : (res.2.2 ctx.k1)[0]? = (res.2.2 ctx.k1).head? := by cases res.2.2 ctx.k1 <;> rfl
      rw [hhd0]
      exact hhd

end PrivateHelpers

/-- Completeness of Fagin's tableau sentence on structures of size `≥ 2`: if `S ∈ K`, then
interpreting the existential predicates via the standard order on `Fin S.size` and the accepting
micro-machine computation trace satisfies `ctx.esoSentence`. -/
theorem FaginTableauCtx.mem_imp_models {sig : RelSignature.{0}} {m : ℕ} {eP : sig.Pred ≃ Fin m}
    (ctx : FaginTableauCtx eP) (K : Set (FinRelStruct sig))
    (hK : ∀ S : FinRelStruct sig, S ∈ K ↔
      ∃ w : List Bool, w.length ≤ ctx.q.eval (encodeFinRelStruct eP S).length ∧
        ctx.V (S, w) = true)
    (S : FinRelStruct sig) (hS2 : 2 ≤ S.size) (hSK : S ∈ K) :
    ctx.esoSentence.Models S.toRelInstance := by
  obtain ⟨hD_inp, _⟩ := ctx.hD_bounds S.size hS2
  rw [FaginTableauCtx.esoSentence_def, S.models_existsSO_iff]
  obtain ⟨w, hw_len, hw_acc⟩ := (hK S).mp hSK
  have hV'true :
      (decide (w.length ≤ ctx.q.eval (encodeFinRelStruct eP S).length) && ctx.V (S, w)) = true := by
    simp [hw_len, hw_acc]
  let inp : List (ctx.Mtm.tm.Γ ctx.Mtm.tm.k₀) :=
    (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool) (S, w)).map
      ctx.Mtm.inputAlphabet.symm
  have hinp_len : inp.length = encStructLen eP S.size + w.length := by
    simp [inp, length_encodeFinRelStruct]
  have hw_bound : w.length ≤ ctx.q.eval (encStructLen eP S.size) := by
    rwa [length_encodeFinRelStruct] at hw_len
  have hinp_lt : inp.length + 1 < S.size ^ ctx.D := by omega
  let wEndIdx : ℕ := inp.length - 1
  have hEncLen_pos : 0 < encStructLen eP S.size := by simp [encStructLen_def]
  refine ⟨compRs ctx S inp wEndIdx, ?_⟩
  -- Step 1: Verify layout, initialization, transition steps, and acceptance conjuncts.
  obtain ⟨hOrd, hUP, hDel, hBlocks, hWE, hFunc⟩ :=
    completeness_layout ctx S inp wEndIdx hS2 (by omega) (by omega)
  have hInit := completeness_init ctx S inp wEndIdx hS2 w rfl hinp_lt rfl
  have hStep := completeness_step ctx S inp wEndIdx hS2 hinp_lt
  have hAcc := completeness_acc ctx S inp wEndIdx hS2 w hw_bound hV'true rfl
  simp only [BoundedFormula.realize_inf]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hOrd, hUP⟩, hDel⟩, hBlocks⟩, hWE⟩, hFunc⟩, hInit⟩, hStep⟩, hAcc⟩

private lemma models_ge2_iff {sig : RelSignature.{0}} (S : FinRelStruct sig) :
    (⟨0, Fin.elim0, ∃' (∃' (∼ (fEq 0 1)))⟩ : ExistsSO sig Empty).Models S.toRelInstance ↔
      2 ≤ S.size := by
  rw [S.models_existsSO_iff]
  let Rs0 : ∀ i : Fin 0, Set (Fin (Fin.elim0 i) → Fin S.size) := fun i ↦ Fin.elim0 i
  refine ⟨fun ⟨Rs, h⟩ ↦ ?_, fun h ↦ ⟨Rs0, ?_⟩⟩
  · let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_not, realize_fEq] at h
    rcases h with ⟨x, y, hxy⟩
    have hx := x.2
    have hy := y.2
    by_contra hlt
    exact hxy (Fin.ext (by omega))
  · let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs0
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_not, realize_fEq]
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun heq ↦ ?_⟩
    have h00 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h11 : (1 : Fin 2) = Fin.last 1 := rfl
    rw [h00, h11, Fin.snoc_castSucc, Fin.snoc_last,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] at heq
    have hv := congrArg Fin.val heq
    simp at hv

private lemma np_ge2_to_eso {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (K : Set (FinRelStruct sig)) (hiso : IsIsoClosed K)
    (hNP : Computability.InNP (encodeFinRelStruct eP) K) :
    ∃ Ψ : ExistsSO sig Empty, ∀ S : FinRelStruct sig, 2 ≤ S.size →
      (Ψ.Models S.toRelInstance ↔ S ∈ K) := by
  classical
  obtain ⟨q, V, hV, hK⟩ := Computability.inNP_iff.mp hNP
  let V' : FinRelStruct sig × List Bool → Bool :=
    fun p ↦ decide (p.2.length ≤ q.eval (encodeFinRelStruct eP p.1).length) && V p
  have hV' : ComputableInPolyTime
      (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)) encodeBool V' :=
    (computableInPolyTime_iff.mpr ⟨Turing.witnessBoundComputableInPolyTime
      (encodeFinRelStruct eP) q⟩).and hV
  obtain ⟨Mtm⟩ := computableInPolyTime_iff.mp hV'
  let M : MicroCompiled Mtm.tm := compileFinTM2 Mtm.tm
  let pEnc : Polynomial ℕ := Polynomial.X + Polynomial.C 1 +
    ∑ r : Fin m, Polynomial.X ^ sig.arity (eP.symm r)
  have hpEnc (n : ℕ) : pEnc.eval n = encStructLen eP n := by
    simp only [pEnc, encStructLen_def, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [show (∑ r : Fin m, Polynomial.X ^ sig.arity (eP.symm r)).eval n =
      ∑ r : Fin m, (Polynomial.X ^ sig.arity (eP.symm r)).eval n from
      map_sum (Polynomial.evalRingHom _) _ _]
    simp [Polynomial.eval_pow]
  let pInp : Polynomial ℕ := pEnc + q.comp pEnc
  let pTot : Polynomial ℕ :=
    pInp + Polynomial.C M.maxDepth * (Mtm.time.comp pInp) + Polynomial.C 3
  obtain ⟨D, hD1, hD⟩ := exists_pow_gt_poly pTot
  have hD_bounds (n : ℕ) (hn : 2 ≤ n) :
      encStructLen eP n + q.eval (encStructLen eP n) + 2 < n ^ D ∧
      M.maxDepth * Mtm.time.eval (encStructLen eP n + q.eval (encStructLen eP n)) + 1 < n ^ D := by
    have hval := hD n hn
    simp only [pTot, pInp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hpEnc] at hval
    omega
  let ctx : FaginTableauCtx eP := ⟨q, V, Mtm, M, D, hD1, hD_bounds⟩
  exact ⟨ctx.esoSentence, fun S hS2 ↦
    ⟨ctx.models_imp_mem K hiso hK S hS2, FaginTableauCtx.mem_imp_models ctx K hK S hS2⟩⟩

/-- **Fagin's Theorem** (`ESO = NP`): for any finite relational signature `sig`
(`eP : sig.Pred ≃ Fin m`) and any isomorphism-closed class `K` of finite relational structures over
`sig`, `K` belongs to `Computability.InNP` (under the canonical binary structure encoding
`encodeFinRelStruct eP`) if and only if `K` is definable by an existential second-order sentence
`Ψ : ExistsSO sig Empty`. -/
theorem faginEncoding_ndtmAcceptingTableau_asESO {sig : RelSignature.{0}} {m : ℕ}
    (eP : sig.Pred ≃ Fin m) (K : Set (FinRelStruct sig)) (hiso : IsIsoClosed K) :
    Computability.InNP (encodeFinRelStruct eP) K ↔
      ∃ Ψ : ExistsSO sig Empty, ∀ S : FinRelStruct sig, Ψ.Models S.toRelInstance ↔ S ∈ K := by
  classical
  constructor
  · -- Step 1: Compile any NP verifier to a tableau sentence for `|S| ≥ 2` and join small domains.
    intro hNP
    obtain ⟨Ψge2, hΨge2⟩ := np_ge2_to_eso eP K hiso hNP
    let φGe2 : ExistsSO sig Empty := ⟨0, Fin.elim0, ∃' (∃' (∼ (fEq 0 1)))⟩
    refine ⟨(esoSmallClass eP K).or (φGe2.and Ψge2), fun S ↦ ?_⟩
    rw [ExistsSO.or_models_iff, ExistsSO.and_models_iff, esoSmallClass_models_iff, models_ge2_iff]
    by_cases h2 : 2 ≤ S.size
    · simp only [show ¬ S.size ≤ 1 by omega, false_and, false_or, h2, true_and]
      exact hΨge2 S h2
    · simp only [show S.size ≤ 1 by omega, true_and, h2, false_and, or_false]
  · -- Step 2: Every `ExistsSO`-definable class is verified in polynomial time.
    rintro ⟨Ψ, hΨ⟩
    have hEq : K = {S : FinRelStruct sig | Ψ.Models S.toRelInstance} :=
      Set.ext fun S ↦ (hΨ S).symm
    rw [hEq]
    exact existsSO_models_inNP eP Ψ

private noncomputable def finSizeEquivDomain {sig : RelSignature.{0}} (S : FinRelStruct sig) :
    Fin S.size ≃ S.toRelInstance.domain where
  toFun x := ⟨Sum.inr x, ⟨x, rfl⟩⟩
  invFun y := y.2.choose
  left_inv x := Sum.inr.inj (⟨Sum.inr x, ⟨x, rfl⟩⟩ : S.toRelInstance.domain).2.choose_spec
  right_inv y := Subtype.ext y.2.choose_spec

-- Concrete non-vacuity check for Fagin's theorem over `graphSig`: the isomorphism-closed class of
-- finite structures of size at least `2` belongs to `Computability.InNP`, with explicit `Fin 2`
-- and `Fin 1` domain checks.
example :
    let eG : graphSig.Pred ≃ Fin 1 :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ (), left_inv := fun () ↦ rfl,
        right_inv := fun i ↦ Fin.ext (by omega) }
    let K : Set (FinRelStruct graphSig) := {S | 2 ≤ S.size}
    IsIsoClosed K ∧ Computability.InNP (encodeFinRelStruct eG) K ∧
      (⟨2, fun _ _ ↦ false⟩ : FinRelStruct graphSig) ∈ K ∧
      (⟨1, fun _ _ ↦ false⟩ : FinRelStruct graphSig) ∉ K := by
  intro eG K
  have hiso : IsIsoClosed K := by
    intro S₁ S₂ ⟨e⟩
    have hcard : S₁.size = S₂.size := by
      simpa using Fintype.card_congr
        ((finSizeEquivDomain S₁).trans (e.toEquiv.trans (finSizeEquivDomain S₂).symm))
    simp [K, hcard]
  have hΨ : ∃ Ψ : ExistsSO graphSig Empty, ∀ S : FinRelStruct graphSig,
      Ψ.Models S.toRelInstance ↔ S ∈ K :=
    ⟨⟨0, Fin.elim0, ∃' (∃' (∼ (fEq 0 1)))⟩, fun S ↦ models_ge2_iff S⟩
  exact ⟨hiso, (faginEncoding_ndtmAcceptingTableau_asESO eG K hiso).mpr hΨ, by decide, by decide⟩

end PaperLib.Logic.SecondOrder
