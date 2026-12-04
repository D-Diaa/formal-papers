/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.TypeADiagram

import Mathlib.Data.Fin.SuccPred

/-!
# Type-A Trimming, Duplicate-Grade Contraction, and Quiver Reversal

Elementary functorial operations on pointwise finite-dimensional representations of
`TauCeti.OrientedPathQuiver N dir`, proved unconditionally under standard Lean axioms:
1. Last-vertex trimming invariance (`PaperLib.TypeAPersistence.persistenceDiagram_trimLast`)
   whenever the final edge acts as an isomorphism.
2. Duplicate-grade contraction invariance
   (`PaperLib.TypeAPersistence.persistenceDiagram_restrictSuccAbove`) on forward linear quivers
   whenever consecutive grades coincide.
3. Quiver reversal (`PaperLib.TypeAPersistence.revRep`) reversing edge orientations and reflecting
   interval barcodes (`PaperLib.TypeAPersistence.intervalBarcode_revRep`).
4. Internal `ℚ`-separation examples distinguishing interval barcodes and graded half-open
   persistence diagrams.

## Main definitions

* `PaperLib.TypeAPersistence.initDir`, `PaperLib.TypeAPersistence.trimLastPrefunctor`,
  `PaperLib.TypeAPersistence.trimLastFunctor`, `PaperLib.TypeAPersistence.trimLast`: restriction
  of a type-$A$ representation to the initial `N + 1` vertices.
* `PaperLib.TypeAPersistence.pathOfLE`, `PaperLib.TypeAPersistence.restrictSuccAbovePrefunctor`,
  `PaperLib.TypeAPersistence.restrictSuccAboveFunctor`,
  `PaperLib.TypeAPersistence.restrictSuccAbove`: restriction of a forward linear quiver
  representation along `idx.castSucc.succAbove`.
* `PaperLib.TypeAPersistence.revDir`, `PaperLib.TypeAPersistence.revPrefunctor`,
  `PaperLib.TypeAPersistence.revFunctor`, `PaperLib.TypeAPersistence.revRep`: orientation and
  vertex reversal on `OrientedPathQuiver N dir`.

## Main results

* `PaperLib.TypeAPersistence.isFinDim_trimLast`,
  `PaperLib.TypeAPersistence.persistenceDiagram_trimLast`: last-vertex trimming preserves pointwise
  finite-dimensionality and graded persistence diagrams when the final edge acts as an isomorphism.
* `PaperLib.TypeAPersistence.instSubsingletonPathForward`,
  `PaperLib.TypeAPersistence.isFinDim_restrictSuccAbove`,
  `PaperLib.TypeAPersistence.persistenceDiagram_restrictSuccAbove`: uniqueness of forward paths and
  duplicate-grade contraction invariance of graded persistence diagrams.
* `PaperLib.TypeAPersistence.isFinDim_revRep`, `PaperLib.TypeAPersistence.intervalBarcode_revRep`,
  `PaperLib.TypeAPersistence.closedPersistenceDiagram_revRep`: reflection of interval barcodes and
  coordinate swap of closed persistence diagrams under quiver reversal.

## References

* Gunnar Carlsson and Vin de Silva, *Zigzag Persistence*, Foundations of Computational Mathematics
  **10** (2010), 367--405, `doi:10.1007/s10208-010-9066-0`.
* Steve Y. Oudot, *Persistence Theory: From Quiver Representations to Data Analysis*, Mathematical
  Surveys and Monographs **209**, American Mathematical Society, 2015, `doi:10.1090/surv/209`.
-/

public noncomputable section

namespace PaperLib.TypeAPersistence

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.OrientedPathQuiver
open _root_.TypeAPersistence
open scoped BigOperators ZeroObject

universe u t'

/-! ### 1. Endomorphism Construction Helpers -/

section Helpers

private lemma conj_comp_conj {C : Type*} [Category* C] {A B : C} (g : A ⟶ B) [IsIso g]
    (a : A ⟶ A) : (inv g ≫ a ≫ g) ≫ (inv g ≫ a ≫ g) = inv g ≫ (a ≫ a) ≫ g := by
  simp [Category.assoc]

private lemma conjInv_comp_conjInv {C : Type*} [Category* C] {A B : C} (g : B ⟶ A) [IsIso g]
    (a : A ⟶ A) : (g ≫ a ≫ inv g) ≫ (g ≫ a ≫ inv g) = g ≫ (a ≫ a) ≫ inv g := by
  simp [Category.assoc]

private lemma comp_conj_eq {C : Type*} [Category* C] {A B : C} (g : A ⟶ B) [IsIso g]
    (a : A ⟶ A) : a ≫ g = g ≫ (inv g ≫ a ≫ g) := by simp

private lemma conjInv_comp_eq {C : Type*} [Category* C] {A B : C} (g : B ⟶ A) [IsIso g]
    (a : A ⟶ A) : (g ≫ a ≫ inv g) ≫ g = g ≫ a := by simp

private def natTransOfArrow {k : Type u} [Field k] {Q : Type} [Quiver Q]
    (P : QuiverRep.{u, 0, 0, t'} k Q) (appV : ∀ v : Q, P.obj v ⟶ P.obj v)
    (harrow : ∀ {x y : Q} (e : x ⟶ y),
      appV x ≫ P.map e.toPath = P.map e.toPath ≫ appV y) : P ⟶ P where
  app := appV
  naturality := by
    intro x y p
    have hrec : ∀ {a b : Q} (q : Quiver.Path a b),
        P.map q ≫ appV b = appV a ≫ P.map q := by
      intro a b q; induction q with
      | nil => rw [QuiverRep.map_nil, Category.id_comp, Category.comp_id]
      | @cons b c q e ih =>
        have hc : P.map (q.cons e) = P.map q ≫ P.map e.toPath :=
          @Functor.map_comp _ _ _ _ P a b c q e.toPath
        rw [hc, Category.assoc, ← harrow e, ← Category.assoc, ih, Category.assoc]
    exact hrec p

end Helpers

/-! ### 2. Last-Vertex Trimming Invariance -/

section TrimLast

variable {k : Type u} [Field k] {N : ℕ}

/-- Restriction of an edge orientation on `N + 1` edges to the initial `N` edges. -/
@[expose] def initDir (dir : Fin (N + 1) → Bool) : Fin N → Bool := fun i ↦ dir i.castSucc

/-- Prefunctor embedding `OrientedPathQuiver N (initDir dir)` into the first `N + 1` vertices of
`OrientedPathQuiver (N + 1) dir`. -/
@[expose] def trimLastPrefunctor (dir : Fin (N + 1) → Bool) :
    OrientedPathQuiver N (initDir dir) ⥤q OrientedPathQuiver (N + 1) dir where
  obj u := ⟨u.val.castSucc⟩
  map {_ _} e := match e with
    | .forward i h => forwardArrow i.castSucc h
    | .backward i h => backwardArrow i.castSucc h

/-- Functor on path categories induced by `trimLastPrefunctor`. -/
@[expose] def trimLastFunctor (dir : Fin (N + 1) → Bool) :
    Paths (OrientedPathQuiver N (initDir dir)) ⥤ Paths (OrientedPathQuiver (N + 1) dir) :=
  Paths.lift (trimLastPrefunctor dir ⋙q Paths.of _)

/-- Trimming the last vertex `N + 1` of a representation of `OrientedPathQuiver (N + 1) dir`. -/
@[expose] def trimLast {dir : Fin (N + 1) → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)) :
    QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N (initDir dir)) := trimLastFunctor dir ⋙ M

/-- Trimming the last vertex preserves pointwise finite-dimensionality. -/
theorem isFinDim_trimLast {dir : Fin (N + 1) → Bool}
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)} (hM : IsFinDim k _ M) :
    IsFinDim k _ (trimLast M) := by
  rw [isFinDim_iff] at hM ⊢; intro v; exact hM ((trimLastFunctor dir).obj v)

/-- Vertex evaluation of `trimLast M` at `j` equals `M` at `j.castSucc`. -/
@[simp] theorem trimLast_obj_of {dir : Fin (N + 1) → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)) (j : Fin (N + 1)) :
    (trimLast M).obj ((Paths.of _).obj ⟨j⟩) = M.obj ((Paths.of _).obj ⟨j.castSucc⟩) := rfl

private theorem dimVector_trimLast {dir : Fin (N + 1) → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)) (j : Fin (N + 1)) :
    dimVector (trimLast M) ⟨j⟩ = dimVector M ⟨j.castSucc⟩ := by
  rw [dimVector_apply, dimVector_apply]; rfl

private theorem not_isZero_trimLast_of_isIso_stepHom {dir : Fin (N + 1) → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)}
    (hP : ¬ IsZero P) (hiso : IsIso (stepHom P (Fin.last N))) : ¬ IsZero (trimLast P) := by
  intro hz; apply hP; refine (Functor.isZero_iff P).mpr fun v ↦ ?_
  by_cases hv : v.val = Fin.last (N + 1)
  · have hiso' : P.obj ⟨(Fin.last N).castSucc⟩ ≅ P.obj ⟨(Fin.last N).succ⟩ := by
      cases hdir : dir (Fin.last N)
      · have := (isIso_stepHom_iff_backward P hdir).mp hiso
        exact (asIso (P.map (backwardArrow (Fin.last N) hdir).toPath)).symm
      · have := (isIso_stepHom_iff_forward P hdir).mp hiso
        exact asIso (P.map (forwardArrow (Fin.last N) hdir).toPath)
    have h0 : IsZero (P.obj ⟨(Fin.last N).castSucc⟩) :=
      (Functor.isZero_iff (trimLast P)).mp hz ⟨Fin.last N⟩
    exact (OrientedPathQuiver.ext (hv.trans (Fin.succ_last N).symm) :
      v = ⟨(Fin.last N).succ⟩) ▸ h0.of_iso hiso'.symm
  · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hv
    exact (OrientedPathQuiver.ext hj.symm : v = ⟨j.castSucc⟩) ▸
      ((Functor.isZero_iff (trimLast P)).mp hz ⟨j⟩)

private theorem indecomposable_trimLast_of_isIso_stepHom {dir : Fin (N + 1) → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)}
    (hP : Indecomposable P) (hiso : IsIso (stepHom P (Fin.last N))) :
    Indecomposable (trimLast P) := by
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id
    (not_isZero_trimLast_of_isIso_stepHom hP.1 hiso) fun f hf ↦ ?_
  -- Step 1: Extend `f` to `u₁ = N + 1` by conjugating across `stepHom P (Fin.last N)`.
  let u₁ : OrientedPathQuiver (N + 1) dir := ⟨(Fin.last N).succ⟩
  let castApp (j : Fin (N + 1)) :
      P.obj (⟨j.castSucc⟩ : OrientedPathQuiver (N + 1) dir) ⟶
        P.obj (⟨j.castSucc⟩ : OrientedPathQuiver (N + 1) dir) :=
    f.app (⟨j⟩ : OrientedPathQuiver N (initDir dir))
  let fLast : P.obj u₁ ⟶ P.obj u₁ :=
    if hdir : dir (Fin.last N) = true then
      @inv _ _ _ _ (P.map (forwardArrow (Fin.last N) hdir).toPath)
        ((isIso_stepHom_iff_forward P hdir).mp hiso) ≫
        castApp (Fin.last N) ≫ P.map (forwardArrow (Fin.last N) hdir).toPath
    else
      P.map (backwardArrow (Fin.last N) (Bool.eq_false_iff.mpr hdir)).toPath ≫
        castApp (Fin.last N) ≫
        @inv _ _ _ _ (P.map (backwardArrow (Fin.last N) (Bool.eq_false_iff.mpr hdir)).toPath)
          ((isIso_stepHom_iff_backward P (Bool.eq_false_iff.mpr hdir)).mp hiso)
  let appV : ∀ v : OrientedPathQuiver (N + 1) dir, P.obj v ⟶ P.obj v := fun v ↦
    if hv : v.val = Fin.last (N + 1) then
      have hvu : v = u₁ := OrientedPathQuiver.ext (hv.trans (Fin.succ_last N).symm)
      eqToHom (congrArg P.obj hvu) ≫ fLast ≫ eqToHom (congrArg P.obj hvu.symm)
    else
      let j := v.val.castPred hv
      have hvj : v = ⟨j.castSucc⟩ := OrientedPathQuiver.ext (Fin.castSucc_castPred _ hv).symm
      eqToHom (congrArg P.obj hvj) ≫ castApp j ≫ eqToHom (congrArg P.obj hvj.symm)
  have appV_castSucc : ∀ j : Fin (N + 1), appV ⟨j.castSucc⟩ = castApp j := fun j ↦ by
    have hj : ¬ ((⟨j.castSucc⟩ : OrientedPathQuiver (N + 1) dir).val = Fin.last (N + 1)) :=
      Fin.castSucc_ne_last j
    have heq : j.castSucc.castPred hj = j := Fin.castPred_castSucc
    dsimp only [appV]; rw [dite_eq_right hj]
    generalize_proofs hp1 hp2
    generalize j.castSucc.castPred hj = j' at heq hp1 hp2
    subst heq; simp
  have appV_last : appV u₁ = fLast := by
    have hu1 : u₁.val = Fin.last (N + 1) := Fin.succ_last N
    dsimp only [appV]; rw [dite_eq_left hu1]
    exact (Category.id_comp _).trans (Category.comp_id _)
  -- Step 2: Verify naturality of the extended family `appV` along every quiver arrow.
  have hnat_arrow : ∀ {x y : OrientedPathQuiver (N + 1) dir} (e : x ⟶ y),
      appV x ≫ P.map e.toPath = P.map e.toPath ≫ appV y := by
    intro x y e; rcases e with ⟨i, h⟩ | ⟨i, h⟩
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · change appV ⟨j.castSucc.castSucc⟩ ≫ _ = _ ≫ appV ⟨j.succ.castSucc⟩
        rw [appV_castSucc j.castSucc, appV_castSucc j.succ]
        exact (f.naturality (forwardArrow j h).toPath).symm
      · change appV ⟨(Fin.last N).castSucc⟩ ≫ P.map (forwardArrow (Fin.last N) h).toPath =
          P.map (forwardArrow (Fin.last N) h).toPath ≫ appV u₁
        rw [appV_castSucc (Fin.last N), appV_last]; dsimp only [fLast]; rw [dite_eq_left h]
        have : IsIso (P.map (forwardArrow (Fin.last N) h).toPath) :=
          (isIso_stepHom_iff_forward P h).mp hiso
        exact comp_conj_eq (P.map (forwardArrow (Fin.last N) h).toPath) (castApp (Fin.last N))
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · change appV ⟨j.succ.castSucc⟩ ≫ _ = _ ≫ appV ⟨j.castSucc.castSucc⟩
        rw [appV_castSucc j.succ, appV_castSucc j.castSucc]
        exact (f.naturality (backwardArrow j h).toPath).symm
      · change appV u₁ ≫ P.map (backwardArrow (Fin.last N) h).toPath =
          P.map (backwardArrow (Fin.last N) h).toPath ≫ appV ⟨(Fin.last N).castSucc⟩
        rw [appV_last, appV_castSucc (Fin.last N)]
        dsimp only [fLast]; rw [dite_eq_right (by simp [h])]
        have : IsIso (P.map (backwardArrow (Fin.last N) h).toPath) :=
          (isIso_stepHom_iff_backward P h).mp hiso
        exact conjInv_comp_eq (P.map (backwardArrow (Fin.last N) h).toPath) (castApp (Fin.last N))
  -- Step 3: Show the lifted endomorphism `f'` is idempotent and project `f' = 0 ∨ f' = 𝟙 P` back.
  let f' : P ⟶ P := natTransOfArrow P appV hnat_arrow
  have hf' : f' ≫ f' = f' := by
    refine NatTrans.ext (funext fun v ↦ ?_); change appV v ≫ appV v = appV v
    by_cases hv : (v : OrientedPathQuiver (N + 1) dir).val = Fin.last (N + 1)
    · rw [(OrientedPathQuiver.ext (hv.trans (Fin.succ_last N).symm) : v = u₁), appV_last]
      have hfN : castApp (Fin.last N) ≫ castApp (Fin.last N) = castApp (Fin.last N) :=
        congrArg (fun η : trimLast P ⟶ trimLast P ↦ η.app ⟨Fin.last N⟩) hf
      dsimp only [fLast]; by_cases hdir : dir (Fin.last N) = true
      · rw [dite_eq_left hdir]
        have : IsIso (P.map (forwardArrow (Fin.last N) hdir).toPath) :=
          (isIso_stepHom_iff_forward P hdir).mp hiso
        rw [conj_comp_conj (P.map (forwardArrow (Fin.last N) hdir).toPath) (castApp (Fin.last N)),
          hfN]
      · rw [dite_eq_right hdir]
        have : IsIso (P.map (backwardArrow (Fin.last N) (Bool.eq_false_iff.mpr hdir)).toPath) :=
          (isIso_stepHom_iff_backward P (Bool.eq_false_iff.mpr hdir)).mp hiso
        rw [conjInv_comp_conjInv
          (P.map (backwardArrow (Fin.last N) (Bool.eq_false_iff.mpr hdir)).toPath)
          (castApp (Fin.last N)), hfN]
    · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hv
      rw [(OrientedPathQuiver.ext hj.symm : v = ⟨j.castSucc⟩), appV_castSucc]
      exact congrArg (fun η : trimLast P ⟶ trimLast P ↦ η.app ⟨j⟩) hf
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hP hf' with h0 | h1
  · left; refine NatTrans.ext (funext fun ⟨j⟩ ↦ ?_)
    have h0j := congrArg (fun η : P ⟶ P ↦ η.app ⟨j.castSucc⟩) h0
    change appV ⟨j.castSucc⟩ = 0 at h0j; rwa [appV_castSucc] at h0j
  · right; refine NatTrans.ext (funext fun ⟨j⟩ ↦ ?_)
    have h1j := congrArg (fun η : P ⟶ P ↦ η.app ⟨j.castSucc⟩) h1
    change appV ⟨j.castSucc⟩ = 𝟙 _ at h1j; rwa [appV_castSucc] at h1j

private theorem persistenceDiagram_trimLast_of_indecomposable {dir : Fin (N + 1) → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) (t : Fin (N + 2) → ℝ)
    (hiso : IsIso (stepHom P (Fin.last N))) :
    persistenceDiagram (fun j : Fin (N + 1) ↦ t j.castSucc) (isFinDim_trimLast hPfin) =
      persistenceDiagram t hPfin := by
  classical
  let a := (indecEndpoints hP hPfin).1; let b := (indecEndpoints hP hPfin).2
  have hle := indecEndpoints_le hP hPfin; have hdv := indecEndpoints_dimVector hP hPfin
  have hbar_orig := intervalBarcode_of_indecomposable hP hPfin hle hdv
  obtain ⟨ha_ne, hb_ne⟩ :=
    mem_intervalBarcode_step_isIso hPfin (hbar_orig ▸ Multiset.mem_singleton_self _) hiso
  have ha_ne_last : a ≠ Fin.last (N + 1) := by simpa [Fin.succ_last] using ha_ne
  let a' : Fin (N + 1) := a.castPred ha_ne_last
  let b' : Fin (N + 1) := if hb : b = Fin.last (N + 1) then Fin.last N else b.castPred hb
  have ha'b' : a' ≤ b' := by
    dsimp [a', b']; split_ifs with hb
    · exact Fin.le_last _
    · exact Fin.castPred_le_castPred hle hb
  have hdv_trim : (fun w ↦ (dimVector (trimLast P) w : ℤ)) = intervalIndicator ⟨a'⟩ ⟨b'⟩ := by
    funext ⟨w⟩
    rw [dimVector_trimLast, congrFun hdv ⟨w.castSucc⟩, intervalIndicator_apply,
      intervalIndicator_apply]
    refine if_congr ?_ rfl rfl
    change (a.val ≤ w.val ∧ w.val ≤ b.val) ↔ (a'.val ≤ w.val ∧ w.val ≤ b'.val)
    have ha_val : a'.val = a.val := Fin.coe_castPred a ha_ne_last
    dsimp [b']; split_ifs with hb
    · have hb_val : b.val = N + 1 := congrArg Fin.val hb
      have hw_le : w.val ≤ N := Nat.lt_succ_iff.mp w.isLt; simp [ha_val, hb_val, hw_le]
    · rw [ha_val, Fin.coe_castPred b hb]
  have hbar_trim := intervalBarcode_of_indecomposable
    (indecomposable_trimLast_of_isIso_stepHom hP hiso) (isFinDim_trimLast hPfin) ha'b' hdv_trim
  have hgrade : gradePair (fun j : Fin (N + 1) ↦ t j.castSucc) (a', b') = gradePair t (a, b) := by
    ext
    · simp [a']
    · dsimp [b']; split_ifs with hb
      · rw [hb, gradePair_snd_last, gradePair_snd_last]
      · have hb_lt : b.val < N := by
          have := b.isLt; have h1 : b.val ≠ N + 1 := fun h ↦ hb (Fin.ext h)
          have h2 : b.val ≠ N := fun h ↦ hb_ne (Fin.ext h); omega
        rw [gradePair_snd_of_lt _ a' (by simpa [Fin.coe_castPred] using hb_lt),
          gradePair_snd_of_lt t a (by omega)]
        exact congrArg (fun j : Fin (N + 2) ↦ (t j : WithTop ℝ))
          (Fin.ext (congrArg Nat.succ (Fin.coe_castPred b hb)))
  dsimp only [a, b] at hbar_orig hgrade
  simp only [persistenceDiagram_def, hbar_trim, hbar_orig, Multiset.map_singleton, hgrade]

/-- **Last-vertex trimming invariance**: when the final edge `Fin.last N` acts as an isomorphism in
`M`, trimming the last vertex preserves the graded persistence diagram. -/
theorem persistenceDiagram_trimLast {dir : Fin (N + 1) → Bool}
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) dir)}
    (hM : IsFinDim k _ M) (t : Fin (N + 2) → ℝ) (hiso : IsIso (stepHom M (Fin.last N))) :
    persistenceDiagram (fun j : Fin (N + 1) ↦ t j.castSucc) (isFinDim_trimLast hM) =
      persistenceDiagram t hM := by
  let spec := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM)
  let P := Classical.choose spec; let hspec := Classical.choose_spec spec; let eM := hspec.2.2.some
  have hiso_bip := (isIso_stepHom_iff_of_iso eM (Fin.last N)).mp hiso
  have htrim_fin := fun i ↦ isFinDim_trimLast (hspec.2.1 i)
  have htrim_bip : IsFinDim k _ (⨁ fun i ↦ trimLast (P i)) := isFinDim_biproduct _ htrim_fin
  have etrim : trimLast M ≅ ⨁ fun i ↦ trimLast (P i) :=
    (whiskerLeftIso (trimLastFunctor dir) eM) ≪≫ whiskerLeftBiproductIso (trimLastFunctor dir) P
  rw [persistenceDiagram_eq_of_iso _ (isFinDim_trimLast hM) htrim_bip ⟨etrim⟩,
    persistenceDiagram_biproduct _ _ htrim_fin htrim_bip,
    persistenceDiagram_eq_of_iso t hM (isFinDim_biproduct P hspec.2.1) ⟨eM⟩,
    persistenceDiagram_biproduct t P hspec.2.1]
  exact Finset.sum_congr rfl fun i _ ↦ persistenceDiagram_trimLast_of_indecomposable
    (hspec.1 i) (hspec.2.1 i) t (isIso_stepHom_of_biproduct hiso_bip i)

end TrimLast

/-! ### 3. Duplicate-Grade Contraction Invariance -/

section ForwardContract

open scoped PaperLib.TypeAPersistence

variable {k : Type u} [Field k] {N : ℕ}

private def pathOfLEAux : ∀ (d : ℕ) (u v : OrientedPathQuiver N (fun _ ↦ true)),
    v.val.val = u.val.val + d → Quiver.Path u v
  | 0, u, v, hd => by
    have huv : u = v := OrientedPathQuiver.ext (Fin.ext (by omega))
    subst huv; exact Quiver.Path.nil
  | d + 1, u, v, hd => by
    let i : Fin N := ⟨u.val.val + d, by have := v.val.isLt; omega⟩
    let w : OrientedPathQuiver N (fun _ ↦ true) := ⟨i.castSucc⟩
    have hiv : (⟨i.succ⟩ : OrientedPathQuiver N (fun _ ↦ true)) = v :=
      OrientedPathQuiver.ext (Fin.ext (by change u.val.val + d + 1 = v.val.val; omega))
    exact hiv ▸ (pathOfLEAux d u w rfl).cons (forwardArrow i rfl)

/-- Canonical monotone path `u ⟶ v` in the forward linear quiver
`OrientedPathQuiver N (fun _ ↦ true)` whenever `u ≤ v`. -/
def pathOfLE {u v : OrientedPathQuiver N (fun _ ↦ true)} (h : u ≤ v) : Quiver.Path u v :=
  pathOfLEAux (v.val.val - u.val.val) u v (by have : u.val.val ≤ v.val.val := h; omega)

private theorem le_of_path_forward {u v : OrientedPathQuiver N (fun _ ↦ true)}
    (p : Quiver.Path u v) : u ≤ v := by
  induction p with
  | nil => exact le_rfl
  | @cons y z p e ih =>
    rcases e with ⟨i, _⟩ | ⟨i, hf⟩
    · exact ih.trans (show (⟨i.castSucc⟩ : OrientedPathQuiver N _) ≤ ⟨i.succ⟩ from Nat.le_succ _)
    · simp at hf

private theorem lt_of_arrow_forward {u v : OrientedPathQuiver N (fun _ ↦ true)} (e : u ⟶ v) :
    u < v := by
  rcases e with ⟨i, _⟩ | ⟨i, hf⟩
  · exact @Fin.castSucc_lt_succ N i
  · exact Bool.noConfusion hf

private theorem arrow_unique_target_forward {x₁ x₂ y₁ y₂ : OrientedPathQuiver N (fun _ ↦ true)}
    (h : y₁ = y₂) (e₁ : x₁ ⟶ y₁) (e₂ : x₂ ⟶ y₂) :
    (⟨x₁, y₁, e₁⟩ : Σ a b : OrientedPathQuiver N (fun _ ↦ true), a ⟶ b) = ⟨x₂, y₂, e₂⟩ := by
  cases e₁ with
  | forward i₁ _ =>
    cases e₂ with
    | forward i₂ _ =>
      have hi : i₁ = i₂ := Fin.succ_injective _ (congrArg OrientedPathQuiver.val h)
      subst hi; rfl
    | backward _ hf => simp at hf
  | backward _ hf => simp at hf

/-- Between any two vertices of the forward linear quiver `OrientedPathQuiver N (fun _ ↦ true)`,
there is at most one directed path. -/
scoped instance instSubsingletonPathForward (u v : OrientedPathQuiver N (fun _ ↦ true)) :
    Subsingleton (Quiver.Path u v) where
  allEq := by
    suffices h : ∀ {a b : OrientedPathQuiver N (fun _ ↦ true)} (p q : Quiver.Path a b),
        p = q from fun p q ↦ h p q
    intro a b p; induction p with
    | nil =>
      intro q; cases q with
      | nil => rfl
      | @cons y _ q' e =>
        exact absurd ((le_of_path_forward q').trans_lt (lt_of_arrow_forward e)) (lt_irrefl _)
    | @cons y z p' e ih =>
      intro q; cases q with
      | nil => exact absurd ((le_of_path_forward p').trans_lt (lt_of_arrow_forward e)) (lt_irrefl _)
      | @cons y' _ q' e' =>
        have h_eq := arrow_unique_target_forward rfl e e'; cases h_eq
        exact congrArg (fun r ↦ r.cons e) (ih q')

/-- Prefunctor embedding `OrientedPathQuiver N (fun _ ↦ true)` into paths of
`OrientedPathQuiver (N + 1) (fun _ ↦ true)` by skipping `idx.castSucc`. -/
@[expose] def restrictSuccAbovePrefunctor (idx : Fin (N + 1)) :
    OrientedPathQuiver N (fun _ ↦ true) ⥤q
      Paths (OrientedPathQuiver (N + 1) (fun _ ↦ true)) where
  obj u := (Paths.of _).obj ⟨idx.castSucc.succAbove u.val⟩
  map {_ _} e := match e with
    | .forward i _ =>
      pathOfLE ((Fin.strictMono_succAbove idx.castSucc).monotone (Fin.castSucc_le_succ i))
    | .backward _ hfalse => by simp at hfalse

/-- Functor on path categories skipping `idx.castSucc` on the forward linear quiver. -/
@[expose] def restrictSuccAboveFunctor (idx : Fin (N + 1)) :
    Paths (OrientedPathQuiver N (fun _ ↦ true)) ⥤
      Paths (OrientedPathQuiver (N + 1) (fun _ ↦ true)) :=
  Paths.lift (restrictSuccAbovePrefunctor idx)

/-- Restriction of a representation `M` of the forward linear quiver `A_{N+2}` along
`idx.castSucc.succAbove : Fin (N + 1) → Fin (N + 2)`. -/
@[expose] def restrictSuccAbove
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) (fun _ ↦ true)))
    (idx : Fin (N + 1)) : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N (fun _ ↦ true)) :=
  restrictSuccAboveFunctor idx ⋙ M

/-- Restriction along `succAbove` preserves pointwise finite-dimensionality. -/
theorem isFinDim_restrictSuccAbove
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) (fun _ ↦ true))}
    (hM : IsFinDim k _ M) (idx : Fin (N + 1)) : IsFinDim k _ (restrictSuccAbove M idx) := by
  rw [isFinDim_iff] at hM ⊢; intro v; exact hM ((restrictSuccAboveFunctor idx).obj v)

/-- Vertex evaluation of `restrictSuccAbove M idx` at `j` equals `M` at
`idx.castSucc.succAbove j`. -/
@[simp] theorem restrictSuccAbove_obj_of
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) (fun _ ↦ true)))
    (idx : Fin (N + 1)) (j : Fin (N + 1)) :
    (restrictSuccAbove M idx).obj ((Paths.of _).obj ⟨j⟩) =
      M.obj ((Paths.of _).obj ⟨idx.castSucc.succAbove j⟩) := rfl

private theorem dimVector_restrictSuccAbove
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) (fun _ ↦ true)))
    (idx : Fin (N + 1)) (j : Fin (N + 1)) :
    dimVector (restrictSuccAbove M idx) ⟨j⟩ = dimVector M ⟨idx.castSucc.succAbove j⟩ := by
  rw [dimVector_apply, dimVector_apply]; rfl

private theorem isIso_of_not_isIso_contradiction_aux {V W : ModuleCat.{t', u} k}
    (hV : Module.finrank k V = 1) (hW : Module.finrank k W = 1)
    (f : V ⟶ W) (hf : ¬ IsIso f) : f = 0 := by
  by_contra hnz
  have hex : ∃ v : V, f.hom v ≠ 0 := by
    by_contra hall; push Not at hall; exact hnz (ModuleCat.hom_ext (LinearMap.ext hall))
  obtain ⟨v, hfv⟩ := hex; have hv : v ≠ 0 := fun h ↦ hfv (by simp [h])
  have hinj : Function.Injective f.hom := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hV x
    rw [map_smul, smul_eq_zero] at hx; rcases hx with rfl | h0
    · simp
    · exact absurd h0 hfv
  have hsurj : Function.Surjective f.hom := fun w ↦ by
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' (f.hom v) hfv).mp hW w
    exact ⟨c • v, by simp⟩
  let e : V ≃ₗ[k] W := LinearEquiv.ofBijective f.hom ⟨hinj, hsurj⟩
  refine hf ⟨⟨ModuleCat.ofHom e.symm.toLinearMap, ?_, ?_⟩⟩
  · apply ModuleCat.hom_ext; apply LinearMap.ext; exact e.symm_apply_apply
  · apply ModuleCat.hom_ext; apply LinearMap.ext; exact e.apply_symm_apply

private theorem isIso_arrow_inside_interval_of_indecomposable {M : ℕ} {dir : Fin M → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver M dir)}
    (hP : Indecomposable P) {a b : Fin (M + 1)}
    (hdv : (fun w ↦ (dimVector P w : ℤ)) = intervalIndicator ⟨a⟩ ⟨b⟩)
    {x y : OrientedPathQuiver M dir} (e : x ⟶ y)
    (hx : a ≤ x.val ∧ x.val ≤ b) (hy : a ≤ y.val ∧ y.val ≤ b) : IsIso (P.map e.toPath) := by
  by_contra hf
  have hdim_of : ∀ v : OrientedPathQuiver M dir, a ≤ v.val ∧ v.val ≤ b →
      Module.finrank k (P.obj v) = 1 := fun v hv ↦ by
    have h1 := congrFun hdv v
    have hv' : (⟨a⟩ : OrientedPathQuiver M dir) ≤ v ∧ v ≤ ⟨b⟩ := hv
    rw [dimVector_apply, intervalIndicator_apply, ite_eq_left hv'] at h1
    exact Int.ofNat.inj h1
  have hzero : P.map e.toPath = 0 :=
    isIso_of_not_isIso_contradiction_aux (hdim_of x hx) (hdim_of y hy) _ hf
  let m : Fin M := arrowEdge e
  let appV : ∀ v : OrientedPathQuiver M dir, P.obj v ⟶ P.obj v := fun v ↦
    if v.val ≤ m.castSucc then 𝟙 (P.obj v) else 0
  have hnat_arrow : ∀ {u w : OrientedPathQuiver M dir} (e' : u ⟶ w),
      appV u ≫ P.map e'.toPath = P.map e'.toPath ≫ appV w := by
    intro u w e'; rcases lt_trichotomy (arrowEdge e') m with hlt | heq | hgt
    · have hb : u.val ≤ m.castSucc ∧ w.val ≤ m.castSucc := by
        rcases e' with ⟨j, _⟩ | ⟨j, _⟩ <;> [exact ⟨Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hlt),
          Fin.succ_le_castSucc_iff.mpr hlt⟩; exact ⟨Fin.succ_le_castSucc_iff.mpr hlt,
          Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hlt)⟩]
      dsimp only [appV]
      rw [ite_eq_left hb.1, ite_eq_left hb.2]; simp
    · rcases e with ⟨m', hm'⟩ | ⟨m', hm'⟩ <;> rcases e' with ⟨j', hj'⟩ | ⟨j', hj'⟩ <;>
        (have : j' = m' := heq; subst this)
      · rw [show P.map (Quiver.Hom.toPath (Arrow.forward j' hj')) = 0 from hzero,
          comp_zero, zero_comp]
      · exact absurd (hm'.symm.trans hj') (by decide)
      · exact absurd (hm'.symm.trans hj') (by decide)
      · rw [show P.map (Quiver.Hom.toPath (Arrow.backward j' hj')) = 0 from hzero,
          comp_zero, zero_comp]
    · have hb : ¬ u.val ≤ m.castSucc ∧ ¬ w.val ≤ m.castSucc := by
        rcases e' with ⟨j, _⟩ | ⟨j, _⟩ <;>
          [exact ⟨not_le_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt),
            not_le_of_gt (Fin.castSucc_lt_succ_iff.mpr (le_of_lt hgt))⟩;
          exact ⟨not_le_of_gt (Fin.castSucc_lt_succ_iff.mpr (le_of_lt hgt)),
            not_le_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hgt)⟩]
      dsimp only [appV]
      rw [ite_eq_right hb.1, ite_eq_right hb.2]; simp
  let idem : P ⟶ P := natTransOfArrow P appV hnat_arrow
  have hidem : idem ≫ idem = idem := by
    refine NatTrans.ext (funext fun v ↦ ?_)
    change appV v ≫ appV v = appV v; dsimp [appV]; split_ifs <;> simp
  have hm_bd : a ≤ m.castSucc ∧ m.succ ≤ b := by
    rcases e with ⟨m', _⟩ | ⟨m', _⟩
    · exact ⟨hx.1, hy.2⟩
    · exact ⟨hy.1, hx.2⟩
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hP hidem with h0 | h1
  · have hdim_a := hdim_of ⟨a⟩ ⟨le_rfl, hm_bd.1.trans ((Fin.castSucc_le_succ m).trans hm_bd.2)⟩
    have ha0 : idem.app ⟨a⟩ = 0 := congrArg (fun η : P ⟶ P ↦ η.app ⟨a⟩) h0
    have hz_a : IsZero (P.obj ⟨a⟩) := (IsZero.iff_id_eq_zero _).mpr <| by
      simpa [idem, natTransOfArrow, appV, hm_bd.1] using ha0
    let : Subsingleton (P.obj ⟨a⟩) := ModuleCat.subsingleton_of_isZero hz_a
    rw [Module.finrank_zero_of_subsingleton] at hdim_a; exact zero_ne_one hdim_a
  · have hdim_b := hdim_of ⟨b⟩ ⟨(hm_bd.1.trans (Fin.castSucc_le_succ m)).trans hm_bd.2, le_rfl⟩
    have hb1 : idem.app ⟨b⟩ = 𝟙 (P.obj ⟨b⟩) := congrArg (fun η : P ⟶ P ↦ η.app ⟨b⟩) h1
    have hnb : ¬ b ≤ m.castSucc := by
      change ¬ (b.val ≤ m.val); have : m.val + 1 ≤ b.val := hm_bd.2; omega
    have hz_b : IsZero (P.obj ⟨b⟩) := (IsZero.iff_id_eq_zero _).mpr <| by
      simpa [idem, natTransOfArrow, appV, hnb] using hb1.symm
    let : Subsingleton (P.obj ⟨b⟩) := ModuleCat.subsingleton_of_isZero hz_b
    rw [Module.finrank_zero_of_subsingleton] at hdim_b; exact zero_ne_one hdim_b

private theorem end_idempotent_eq_zero_or_id_of_finrank_one {V : ModuleCat.{t', u} k}
    [Module.Finite k V] (hV : Module.finrank k V = 1) (g : V ⟶ V) (hg : g ≫ g = g) :
    g = 0 ∨ g = 𝟙 V := by
  have : Nontrivial V := (Module.finrank_pos_iff (R := k) (M := V)).mp (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hV (g.hom v)
  have hgg : (g ≫ g).hom v = g.hom v := by rw [hg]
  have hc2 : (c * c - c) • v = 0 := by
    have h1 : (g ≫ g).hom v = (c * c) • v := by
      change g.hom (g.hom v) = _; rw [← hc, map_smul, ← hc, smul_smul]
    rw [h1, ← hc] at hgg; rw [sub_smul, sub_eq_zero, hgg]
  rcases smul_eq_zero.mp hc2 with hcc | hv0
  · have hc01 : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by linear_combination hcc
      rcases mul_eq_zero.mp this with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hc01 with rfl | rfl
    · left; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hV x
      rw [map_smul, ← hc, zero_smul, smul_zero]; rfl
    · right; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      obtain ⟨d, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hV x
      rw [map_smul, ← hc, one_smul]; rfl
  · exact absurd hv0 hv

private theorem eq_zero_of_app_start_eq_zero
    {Q : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N (fun _ ↦ true))}
    (hQfin : IsFinDim k _ Q) {a b : Fin (N + 1)}
    (hdv : (fun w ↦ (dimVector Q w : ℤ)) = intervalIndicator ⟨a⟩ ⟨b⟩)
    (hiso : ∀ i : Fin N, a ≤ i.castSucc → i.succ ≤ b → IsIso (stepHom Q i))
    {f : Q ⟶ Q} (ha0 : f.app ⟨a⟩ = 0) : f = 0 := by
  have hout : ∀ w : OrientedPathQuiver N (fun _ ↦ true),
      ¬ ((⟨a⟩ : OrientedPathQuiver N _) ≤ w ∧ w ≤ ⟨b⟩) → IsZero (Q.obj w) := fun w hw ↦ by
    have := (isFinDim_iff.mp hQfin) w; have hdim := congrFun hdv w
    rw [dimVector_apply, intervalIndicator_apply, ite_eq_right hw] at hdim
    have : Subsingleton (Q.obj w) :=
      (Module.finrank_zero_iff (R := k) (M := Q.obj w)).mp (Int.ofNat.inj hdim)
    exact ModuleCat.isZero_of_subsingleton (Q.obj w)
  have hstep : ∀ d : ℕ, ∀ v : Fin (N + 1), a ≤ v → v ≤ b → v.val = a.val + d →
      f.app ⟨v⟩ = 0 := by
    intro d; induction d with
    | zero => intro v _ _ hd; have : v = a := Fin.ext (by omega); subst this; exact ha0
    | succ d ih =>
      intro v _ hvb hd
      let i : Fin N := ⟨a.val + d, by have := v.isLt; omega⟩
      have hau : a ≤ i.castSucc := by change a.val ≤ a.val + d; omega
      have hub : i.castSucc ≤ b := by change a.val + d ≤ b.val; omega
      have hiv : v = i.succ := Fin.ext (by change v.val = a.val + d + 1; omega)
      have := (isIso_stepHom_iff_forward Q rfl).mp (hiso i hau (hiv ▸ hvb))
      have hcomp : Q.map (forwardArrow i rfl).toPath ≫ f.app ⟨i.succ⟩ = 0 := by
        rw [f.naturality (forwardArrow i rfl).toPath, ih i.castSucc hau hub rfl, zero_comp]
      rw [hiv, ← cancel_epi (Q.map (forwardArrow i rfl).toPath), hcomp, comp_zero]
  refine NatTrans.ext (funext fun ⟨v⟩ ↦ ?_)
  by_cases hv : a ≤ v ∧ v ≤ b
  · exact hstep (v.val - a.val) v hv.1 hv.2 (by have : a.val ≤ v.val := hv.1; omega)
  · exact (hout ⟨v⟩ hv).eq_of_src _ _

private theorem indecomposable_forward_of_isIso_interval
    {Q : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N (fun _ ↦ true))}
    (hQfin : IsFinDim k _ Q) {a b : Fin (N + 1)} (hab : a ≤ b)
    (hdv : (fun w ↦ (dimVector Q w : ℤ)) = intervalIndicator ⟨a⟩ ⟨b⟩)
    (hiso : ∀ i : Fin N, a ≤ i.castSucc → i.succ ≤ b → IsIso (stepHom Q i)) :
    Indecomposable Q := by
  have hnz : ¬ IsZero Q := fun hz ↦ by
    let : Subsingleton (Q.obj ⟨a⟩) :=
      ModuleCat.subsingleton_of_isZero ((Functor.isZero_iff Q).mp hz ⟨a⟩)
    have hdim := congrFun hdv ⟨a⟩
    rw [dimVector_apply, intervalIndicator_apply, ite_eq_left ⟨le_rfl, hab⟩] at hdim
    change (Module.finrank k (Q.obj ⟨a⟩) : ℤ) = 1 at hdim
    rw [Module.finrank_zero_of_subsingleton] at hdim; norm_num at hdim
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id hnz fun f hf ↦ ?_
  have := (isFinDim_iff.mp hQfin) ⟨a⟩
  have hfa : Module.finrank k (Q.obj ⟨a⟩) = 1 := by
    have := congrFun hdv ⟨a⟩
    rw [dimVector_apply, intervalIndicator_apply, ite_eq_left ⟨le_rfl, hab⟩] at this
    exact Int.ofNat.inj this
  rcases end_idempotent_eq_zero_or_id_of_finrank_one hfa _
      (congrArg (fun η : Q ⟶ Q ↦ η.app ⟨a⟩) hf) with ha0 | ha1
  · exact Or.inl (eq_zero_of_app_start_eq_zero hQfin hdv hiso ha0)
  · right; have h0 : (𝟙 Q - f).app ⟨a⟩ = 0 := by
      change 𝟙 (Q.obj ⟨a⟩) - f.app ⟨a⟩ = 0; rw [ha1, sub_self]
    exact (sub_eq_zero.mp (eq_zero_of_app_start_eq_zero hQfin hdv hiso h0)).symm

private theorem isIso_map_pathOfLE_inside
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) (fun _ ↦ true))}
    (hP : Indecomposable P) {a b : Fin (N + 2)}
    (hdv : (fun w ↦ (dimVector P w : ℤ)) = intervalIndicator ⟨a⟩ ⟨b⟩)
    {u v : OrientedPathQuiver (N + 1) (fun _ ↦ true)} (huv : u ≤ v)
    (hu : a ≤ u.val ∧ u.val ≤ b) (hv : a ≤ v.val ∧ v.val ≤ b) : IsIso (P.map (pathOfLE huv)) := by
  have hgen : ∀ d : ℕ, ∀ u v : OrientedPathQuiver (N + 1) (fun _ ↦ true),
      u ≤ v → v.val.val = u.val.val + d → a ≤ u.val → u.val ≤ b → a ≤ v.val → v.val ≤ b →
      ∀ p : Quiver.Path u v, IsIso (P.map p) := by
    intro d; induction d with
    | zero =>
      intro u v _ hd _ _ _ _ p
      have huv' : u = v := OrientedPathQuiver.ext (Fin.ext (by omega)); subst huv'
      rw [Subsingleton.elim p Quiver.Path.nil, QuiverRep.map_nil]; infer_instance
    | succ d ih =>
      intro u v _ hd hau hub hav hvb p
      let i : Fin (N + 1) := ⟨u.val.val + d, by have := v.val.isLt; omega⟩
      let w : OrientedPathQuiver (N + 1) (fun _ ↦ true) := ⟨i.castSucc⟩
      have huw : u ≤ w := by change u.val.val ≤ u.val.val + d; omega
      have haw : a ≤ w.val := by
        change a.val ≤ u.val.val + d; have : a.val ≤ u.val.val := hau; omega
      have hwb : w.val ≤ b := by
        change u.val.val + d ≤ b.val; have : v.val.val ≤ b.val := hvb; omega
      have hwv : (⟨i.succ⟩ : OrientedPathQuiver (N + 1) (fun _ ↦ true)) = v :=
        OrientedPathQuiver.ext (Fin.ext (by change u.val.val + d + 1 = v.val.val; omega))
      let e : w ⟶ v := hwv ▸ forwardArrow i rfl
      have := ih u w huw rfl hau hub haw hwb (pathOfLE huw)
      have := isIso_arrow_inside_interval_of_indecomposable hP hdv e ⟨haw, hwb⟩ ⟨hav, hvb⟩
      have hc : P.map ((pathOfLE huw).cons e) = P.map (pathOfLE huw) ≫ P.map e.toPath :=
        @Functor.map_comp _ _ _ _ P u w v (pathOfLE huw) e.toPath
      rw [Subsingleton.elim p ((pathOfLE huw).cons e), hc]; infer_instance
  exact hgen (v.val.val - u.val.val) u v huv (by have : u.val.val ≤ v.val.val := huv; omega)
    hu.1 hu.2 hv.1 hv.2 (pathOfLE huv)

private theorem gradePair_contract (idx : Fin (N + 1)) {a b : Fin (N + 2)} {a' b' : Fin (N + 1)}
    (hle : a ≤ b) (hab_ne : a.val ≠ idx.val ∨ b.val ≠ idx.val)
    (ha' : a'.val = if a.val ≤ idx.val then a.val else a.val - 1)
    (hb' : b'.val = if b.val < idx.val then b.val else b.val - 1)
    (t : Fin (N + 2) → ℝ) (ht : t idx.castSucc = t idx.succ) :
    gradePair (t ∘ idx.castSucc.succAbove) (a', b') = gradePair t (a, b) := by
  have hfst : t (idx.castSucc.succAbove a') = t a := by
    rcases lt_trichotomy a.val idx.val with hlt | heq | hgt
    · have ha'_lt : a' < idx := by change a'.val < idx.val; rw [ha', ite_eq_left hlt.le]; exact hlt
      rw [Fin.succAbove_castSucc_of_lt idx a' ha'_lt]
      exact congrArg t (Fin.ext (by change a'.val = a.val; rw [ha', ite_eq_left hlt.le]))
    · have ha'_eq : a' = idx := Fin.ext (by rw [ha', ite_eq_left heq.le]; exact heq)
      rw [ha'_eq, Fin.succAbove_castSucc_self, ← ht]; exact congrArg t (Fin.ext heq.symm)
    · have ha'_ge : idx ≤ a' := by
        change idx.val ≤ a'.val; rw [ha', ite_eq_right (by omega)]; omega
      rw [Fin.succAbove_castSucc_of_le idx a' ha'_ge]
      exact congrArg t (Fin.ext (by
        change a'.val + 1 = a.val; rw [ha', ite_eq_right (by omega)]; omega))
  ext
  · exact hfst
  · rw [gradePair_def, gradePair_def]
    have hb'_cases : (b'.val + 1 < N + 1 ↔ b.val + 1 < N + 2) := by
      have := b.isLt; have : a.val ≤ b.val := hle; rw [hb']; split_ifs <;> omega
    by_cases hlt : b'.val + 1 < N + 1
    · have hlt2 : b.val + 1 < N + 2 := hb'_cases.mp hlt
      rw [dite_eq_left hlt, dite_eq_left hlt2]; dsimp only [Function.comp_def]
      rcases lt_trichotomy b.val idx.val with hb_lt | hb_eq | hb_gt
      · have hb'_val : b'.val = b.val := by rw [hb', ite_eq_left hb_lt]
        by_cases hsucc : b.val + 1 = idx.val
        · have hidx : ⟨b'.val + 1, hlt⟩ = idx := Fin.ext (by change b'.val + 1 = idx.val; omega)
          rw [hidx, Fin.succAbove_castSucc_self, ← ht]
          exact congrArg (fun j : Fin (N + 2) ↦ (t j : WithTop ℝ))
            (Fin.ext (by change idx.val = b.val + 1; omega))
        · have hlt_idx : (⟨b'.val + 1, hlt⟩ : Fin (N + 1)) < idx := by
            change b'.val + 1 < idx.val; omega
          rw [Fin.succAbove_castSucc_of_lt idx ⟨b'.val + 1, hlt⟩ hlt_idx]
          exact congrArg (fun j : Fin (N + 2) ↦ (t j : WithTop ℝ)) (Fin.ext (by simp [hb'_val]))
      · have hb'_val : b'.val + 1 = idx.val := by
          have : a.val < b.val := by
            rcases hab_ne with h | h
            · have : a.val ≤ b.val := hle; omega
            · exact absurd hb_eq h
          rw [hb', ite_eq_right (by omega)]; omega
        have hidx : ⟨b'.val + 1, hlt⟩ = idx := Fin.ext hb'_val
        rw [hidx, Fin.succAbove_castSucc_self]
        exact congrArg (fun j : Fin (N + 2) ↦ (t j : WithTop ℝ))
          (Fin.ext (by change idx.val + 1 = b.val + 1; omega))
      · have hge_idx : idx ≤ (⟨b'.val + 1, hlt⟩ : Fin (N + 1)) := by
          change idx.val ≤ b'.val + 1; rw [hb', ite_eq_right (by omega)]; omega
        rw [Fin.succAbove_castSucc_of_le idx ⟨b'.val + 1, hlt⟩ hge_idx]
        exact congrArg (fun j : Fin (N + 2) ↦ (t j : WithTop ℝ)) (Fin.ext (by
          change b'.val + 1 + 1 = b.val + 1; rw [hb', ite_eq_right (by omega)]; omega))
    · rw [dite_eq_right hlt, dite_eq_right (fun h ↦ hlt (hb'_cases.mpr h))]

private theorem persistenceDiagram_restrictSuccAbove_of_indecomposable
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) (fun _ ↦ true))}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) (t : Fin (N + 2) → ℝ)
    (idx : Fin (N + 1)) (ht : t idx.castSucc = t idx.succ) :
    persistenceDiagram (t ∘ idx.castSucc.succAbove) (isFinDim_restrictSuccAbove hPfin idx) =
      persistenceDiagram t hPfin := by
  classical
  let a := (indecEndpoints hP hPfin).1; let b := (indecEndpoints hP hPfin).2
  have hle := indecEndpoints_le hP hPfin; have hdv := indecEndpoints_dimVector hP hPfin
  have hbar_orig := intervalBarcode_of_indecomposable hP hPfin hle hdv
  by_cases heq_idx : a = idx.castSucc ∧ b = idx.castSucc
  · -- Step 1: When `[a, b] = {idx}`, restriction vanishes and `gradePair t (a, b)` is diagonal.
    have hzero : IsZero (restrictSuccAbove P idx) := by
      refine (Functor.isZero_iff _).mpr fun v ↦ ?_
      have hv_ne := Fin.succAbove_ne idx.castSucc v.val
      have hdimv := congrFun hdv ⟨idx.castSucc.succAbove v.val⟩
      rw [dimVector_apply, intervalIndicator_apply] at hdimv
      have hnot : ¬ ((⟨a⟩ : OrientedPathQuiver (N + 1) (fun _ ↦ true)) ≤
          ⟨idx.castSucc.succAbove v.val⟩ ∧
          (⟨idx.castSucc.succAbove v.val⟩ : OrientedPathQuiver (N + 1) (fun _ ↦ true)) ≤ ⟨b⟩) :=
        fun ⟨h1, h2⟩ ↦ hv_ne (le_antisymm (heq_idx.2 ▸ h2) (heq_idx.1 ▸ h1))
      rw [ite_eq_right hnot] at hdimv
      have := (isFinDim_iff.mp (isFinDim_restrictSuccAbove hPfin idx)) v
      have : Subsingleton ((restrictSuccAbove P idx).obj v) :=
        (Module.finrank_zero_iff (R := k) (M := (restrictSuccAbove P idx).obj v)).mp
          (Int.ofNat.inj hdimv)
      exact ModuleCat.isZero_of_subsingleton _
    rw [persistenceDiagram_eq_of_iso _ (isFinDim_restrictSuccAbove hPfin idx) isFinDim_zero
        ⟨hzero.iso (isZero_zero _)⟩, persistenceDiagram_zero, persistenceDiagram_def, hbar_orig,
      Multiset.map_singleton, Multiset.filter_singleton]
    have hdiag : (gradePair t (a, b)).1 = (gradePair t (a, b)).2 := by
      rw [heq_idx.1, heq_idx.2, gradePair_fst, gradePair_snd_castSucc, ht]
    rw [ite_eq_right (not_not.mpr hdiag)]; rfl
  · -- Step 2: Otherwise, compute the contracted support `[a', b']` and its dimension vector.
    have hab_ne : a.val ≠ idx.val ∨ b.val ≠ idx.val := by
      by_contra h; push Not at h; exact heq_idx ⟨Fin.ext h.1, Fin.ext h.2⟩
    let a' : Fin (N + 1) := ⟨if a.val ≤ idx.val then a.val else a.val - 1, by
      have := a.isLt; split_ifs <;> omega⟩
    let b' : Fin (N + 1) := ⟨if b.val < idx.val then b.val else b.val - 1, by
      have := b.isLt; have : a.val ≤ b.val := hle; split_ifs <;> omega⟩
    have ha'b' : a' ≤ b' := by
      change a'.val ≤ b'.val; have : a.val ≤ b.val := hle; dsimp [a', b']; split_ifs <;> omega
    have hs_iff : ∀ j : Fin (N + 1),
        (a ≤ idx.castSucc.succAbove j ∧ idx.castSucc.succAbove j ≤ b) ↔ (a' ≤ j ∧ j ≤ b') := by
      intro j
      change (a.val ≤ (idx.castSucc.succAbove j).val ∧
        (idx.castSucc.succAbove j).val ≤ b.val) ↔ (a'.val ≤ j.val ∧ j.val ≤ b'.val)
      have : a.val ≤ b.val := hle
      by_cases hj : j.val < idx.val
      · rw [Fin.succAbove_castSucc_of_lt idx j hj]; dsimp [a', b']; split_ifs <;> simp <;> omega
      · rw [Fin.succAbove_castSucc_of_le idx j (Fin.not_lt.mp hj)]
        dsimp [a', b']; split_ifs <;> simp <;> omega
    have hdv_res : (fun w ↦ (dimVector (restrictSuccAbove P idx) w : ℤ)) =
        intervalIndicator ⟨a'⟩ ⟨b'⟩ := by
      funext ⟨j⟩
      rw [dimVector_restrictSuccAbove, congrFun hdv ⟨idx.castSucc.succAbove j⟩,
        intervalIndicator_apply, intervalIndicator_apply]
      exact if_congr (hs_iff j) rfl rfl
    -- Step 3: Show every arrow inside `[a', b']` acts as an isomorphism, giving indecomposability.
    have hiso_res : ∀ j : Fin N, a' ≤ j.castSucc → j.succ ≤ b' →
        IsIso (stepHom (restrictSuccAbove P idx) j) := fun j haj hjb ↦ by
      rw [isIso_stepHom_iff_forward _ rfl]
      have hs0 := (hs_iff j.castSucc).mpr ⟨haj, (Fin.castSucc_le_succ j).trans hjb⟩
      have hs1 := (hs_iff j.succ).mpr ⟨haj.trans (Fin.castSucc_le_succ j), hjb⟩
      have hle_s := (Fin.strictMono_succAbove idx.castSucc).monotone (Fin.castSucc_le_succ j)
      have hmap : (restrictSuccAbove P idx).map (forwardArrow j rfl).toPath =
          P.map (pathOfLE hle_s) :=
        congrArg P.map (Subsingleton.elim
          (α := Quiver.Path (⟨idx.castSucc.succAbove j.castSucc⟩ :
            OrientedPathQuiver (N + 1) _) ⟨idx.castSucc.succAbove j.succ⟩) _ _)
      rw [hmap]; exact isIso_map_pathOfLE_inside hP hdv hle_s hs0 hs1
    have hbar_res := intervalBarcode_of_indecomposable
      (indecomposable_forward_of_isIso_interval (isFinDim_restrictSuccAbove hPfin idx)
        ha'b' hdv_res hiso_res) (isFinDim_restrictSuccAbove hPfin idx) ha'b' hdv_res
    have hgrade := gradePair_contract idx hle hab_ne (rfl : a'.val = _) (rfl : b'.val = _) t ht
    simp only [persistenceDiagram_def, hbar_res, hbar_orig, Multiset.map_singleton, hgrade]

/-- **Duplicate-grade contraction invariance**: on the forward linear quiver `A_{N+2}`, if
`t idx.castSucc = t idx.succ`, contracting along `idx.castSucc.succAbove` preserves the graded
persistence diagram. -/
theorem persistenceDiagram_restrictSuccAbove
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver (N + 1) (fun _ ↦ true))}
    (hM : IsFinDim k _ M) (t : Fin (N + 2) → ℝ) (idx : Fin (N + 1))
    (ht : t idx.castSucc = t idx.succ) :
    persistenceDiagram (t ∘ idx.castSucc.succAbove) (isFinDim_restrictSuccAbove hM idx) =
      persistenceDiagram t hM := by
  let spec := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM)
  let P := Classical.choose spec; let hspec := Classical.choose_spec spec; let eM := hspec.2.2.some
  have hres_fin := fun i ↦ isFinDim_restrictSuccAbove (hspec.2.1 i) idx
  have hres_bip : IsFinDim k _ (⨁ fun i ↦ restrictSuccAbove (P i) idx) :=
    isFinDim_biproduct _ hres_fin
  have eres : restrictSuccAbove M idx ≅ ⨁ fun i ↦ restrictSuccAbove (P i) idx :=
    (whiskerLeftIso (restrictSuccAboveFunctor idx) eM) ≪≫
      whiskerLeftBiproductIso (restrictSuccAboveFunctor idx) P
  rw [persistenceDiagram_eq_of_iso _ (isFinDim_restrictSuccAbove hM idx) hres_bip ⟨eres⟩,
    persistenceDiagram_biproduct _ _ hres_fin hres_bip,
    persistenceDiagram_eq_of_iso t hM (isFinDim_biproduct P hspec.2.1) ⟨eM⟩,
    persistenceDiagram_biproduct t P hspec.2.1]
  exact Finset.sum_congr rfl fun i _ ↦
    persistenceDiagram_restrictSuccAbove_of_indecomposable (hspec.1 i) (hspec.2.1 i) t idx ht

end ForwardContract

/-! ### 4. Quiver Reversal and Barcode Reflection -/

section Reversal

variable {k : Type u} [Field k] {N : ℕ}

/-- Reversed edge orientation on `Fin N`: reading the path quiver from right to left flips each
edge direction and reverses the edge order `i ↦ i.rev`. -/
@[expose] def revDir (dir : Fin N → Bool) : Fin N → Bool := fun i ↦ !(dir i.rev)

/-- Reversal prefunctor `OrientedPathQuiver N (revDir dir) ⥤q OrientedPathQuiver N dir` sending
vertex `u` to `u.val.rev` and exchanging forward/backward arrows. -/
@[expose] def revPrefunctor (dir : Fin N → Bool) :
    OrientedPathQuiver N (revDir dir) ⥤q OrientedPathQuiver N dir where
  obj u := ⟨u.val.rev⟩
  map {_ _} e := match e with
    | .forward i h =>
      have hrev : dir i.rev = false := by
        simpa [revDir] using congrArg (! ·) h
      have h1 : (⟨i.castSucc.rev⟩ : OrientedPathQuiver N dir) = ⟨i.rev.succ⟩ :=
        OrientedPathQuiver.ext (Fin.rev_castSucc i)
      have h2 : (⟨i.succ.rev⟩ : OrientedPathQuiver N dir) = ⟨i.rev.castSucc⟩ :=
        OrientedPathQuiver.ext (Fin.rev_succ i)
      h1.symm ▸ h2.symm ▸ backwardArrow i.rev hrev
    | .backward i h =>
      have hrev : dir i.rev = true := by
        simpa [revDir] using congrArg (! ·) h
      have h1 : (⟨i.succ.rev⟩ : OrientedPathQuiver N dir) = ⟨i.rev.castSucc⟩ :=
        OrientedPathQuiver.ext (Fin.rev_succ i)
      have h2 : (⟨i.castSucc.rev⟩ : OrientedPathQuiver N dir) = ⟨i.rev.succ⟩ :=
        OrientedPathQuiver.ext (Fin.rev_castSucc i)
      h1.symm ▸ h2.symm ▸ forwardArrow i.rev hrev

/-- Path-category functor induced by `revPrefunctor`. -/
@[expose] def revFunctor (dir : Fin N → Bool) :
    Paths (OrientedPathQuiver N (revDir dir)) ⥤ Paths (OrientedPathQuiver N dir) :=
  Paths.lift (revPrefunctor dir ⋙q Paths.of _)

/-- Reversal of a representation of `OrientedPathQuiver N dir`. -/
@[expose] def revRep {dir : Fin N → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) :
    QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N (revDir dir)) :=
  revFunctor dir ⋙ M

/-- Reversing a representation preserves pointwise finite-dimensionality. -/
theorem isFinDim_revRep {dir : Fin N → Bool}
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M) :
    IsFinDim k _ (revRep M) := by
  rw [isFinDim_iff] at hM ⊢; intro v; exact hM ((revFunctor dir).obj v)

/-- Reversing edge orientations twice recovers the original orientation. -/
@[simp] theorem revDir_revDir (dir : Fin N → Bool) : revDir (revDir dir) = dir := by
  funext i; simp [revDir]

private theorem dimVector_revRep {dir : Fin N → Bool}
    (M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)) (j : Fin (N + 1)) :
    dimVector (revRep M) ⟨j⟩ = dimVector M ⟨j.rev⟩ := by
  rw [dimVector_apply, dimVector_apply]; rfl

private theorem not_isZero_revRep {dir : Fin N → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hP : ¬ IsZero P) :
    ¬ IsZero (revRep P) := by
  intro hz; apply hP; refine (Functor.isZero_iff P).mpr fun v ↦ ?_
  have h0 : IsZero (P.obj ⟨v.val.rev.rev⟩) := (Functor.isZero_iff (revRep P)).mp hz ⟨v.val.rev⟩
  exact (OrientedPathQuiver.ext (Fin.rev_rev v.val) :
    (⟨v.val.rev.rev⟩ : OrientedPathQuiver N dir) = v) ▸ h0

private lemma eqToHom_conj_idempotent {C : Type*} [Category* C] {X Y : C} (h : X = Y)
    (g : Y ⟶ Y) (hg : g ≫ g = g) :
    (eqToHom h ≫ g ≫ eqToHom h.symm) ≫ (eqToHom h ≫ g ≫ eqToHom h.symm) =
      eqToHom h ≫ g ≫ eqToHom h.symm := by subst h; simpa using hg

private lemma eqToHom_conj_eq_zero_iff {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y : C} (h : X = Y) (g : Y ⟶ Y) :
    eqToHom h ≫ g ≫ eqToHom h.symm = 0 ↔ g = 0 := by subst h; simp

private lemma eqToHom_conj_eq_id_iff {C : Type*} [Category* C]
    {X Y : C} (h : X = Y) (g : Y ⟶ Y) :
    eqToHom h ≫ g ≫ eqToHom h.symm = 𝟙 X ↔ g = 𝟙 Y := by subst h; simp

private lemma sigma_arrow_cast {Q : Type} [Quiver Q] {u₁ v₁ u₂ v₂ : Q}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (e : u₁ ⟶ v₁) :
    (⟨u₂, v₂, hu ▸ hv ▸ e⟩ : Σ u v : Q, u ⟶ v) = ⟨u₁, v₁, e⟩ := by
  subst hu; subst hv; rfl

private lemma revPrefunctor_map_backwardArrow (dir : Fin N → Bool) (i : Fin N) (hi : dir i = true)
    (hrev : revDir dir i.rev = false) :
    (⟨⟨i.rev.succ.rev⟩, ⟨i.rev.castSucc.rev⟩,
      (revPrefunctor dir).map (backwardArrow i.rev hrev)⟩ :
      Σ u v : OrientedPathQuiver N dir, u ⟶ v) =
      ⟨⟨i.castSucc⟩, ⟨i.succ⟩, forwardArrow i hi⟩ := by
  have hb : backwardArrow i.rev hrev = .backward i.rev hrev := rfl
  rw [hb]
  dsimp only [revPrefunctor]
  rw [sigma_arrow_cast]
  have h : i.rev.rev = i := Fin.rev_rev i
  generalize_proofs hp
  generalize i.rev.rev = j at h hp
  subst h; rfl

private lemma revPrefunctor_map_forwardArrow (dir : Fin N → Bool) (i : Fin N) (hi : dir i = false)
    (hrev : revDir dir i.rev = true) :
    (⟨⟨i.rev.castSucc.rev⟩, ⟨i.rev.succ.rev⟩,
      (revPrefunctor dir).map (forwardArrow i.rev hrev)⟩ :
      Σ u v : OrientedPathQuiver N dir, u ⟶ v) =
      ⟨⟨i.succ⟩, ⟨i.castSucc⟩, backwardArrow i hi⟩ := by
  have hf : forwardArrow i.rev hrev = .forward i.rev hrev := rfl
  rw [hf]
  dsimp only [revPrefunctor]
  rw [sigma_arrow_cast]
  have h : i.rev.rev = i := Fin.rev_rev i
  generalize_proofs hp
  generalize i.rev.rev = j at h hp
  subst h; rfl

private lemma natTrans_revRep_arrow {dir : Fin N → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (f : revRep P ⟶ revRep P)
    {a b : OrientedPathQuiver N (revDir dir)} (e' : a ⟶ b)
    {x y : OrientedPathQuiver N dir} (e : x ⟶ y)
    (hx : (⟨a.val.rev⟩ : OrientedPathQuiver N dir) = x)
    (hy : (⟨b.val.rev⟩ : OrientedPathQuiver N dir) = y)
    (he : (⟨⟨a.val.rev⟩, ⟨b.val.rev⟩, (revPrefunctor dir).map e'⟩ :
      Σ u v : OrientedPathQuiver N dir, u ⟶ v) = ⟨x, y, e⟩) :
    (eqToHom (congrArg P.obj hx.symm) ≫ f.app a ≫ eqToHom (congrArg P.obj hx)) ≫
        P.map e.toPath =
      P.map e.toPath ≫
        (eqToHom (congrArg P.obj hy.symm) ≫ f.app b ≫ eqToHom (congrArg P.obj hy)) := by
  have hfn : P.map ((revPrefunctor dir).map e').toPath ≫ f.app b =
      f.app a ≫ P.map ((revPrefunctor dir).map e').toPath := f.naturality e'.toPath
  cases hx; cases hy
  have he' : (revPrefunctor dir).map e' = e := by
    injection he with _ h2
    injection h2
  rw [← he']
  have hconj : ∀ {X Y : ModuleCat.{t', u} k} {p : X = X} {q : Y = Y}
      {g₁ : X ⟶ X} {g₂ : Y ⟶ Y} {m : X ⟶ Y},
      g₁ ≫ m = m ≫ g₂ →
      (eqToHom p ≫ g₁ ≫ eqToHom p) ≫ m = m ≫ (eqToHom q ≫ g₂ ≫ eqToHom q) := by
    intro X Y p q g₁ g₂ m hm; simp [hm]
  exact hconj hfn.symm

private theorem indecomposable_revRep {dir : Fin N → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hP : Indecomposable P) :
    Indecomposable (revRep P) := by
  refine TauCeti.indecomposable_of_idempotent_eq_zero_or_id (not_isZero_revRep hP.1) fun f hf ↦ ?_
  -- Step 1: Transport the endomorphism `f` of `revRep P` back along the reversal involution.
  let appV : ∀ v : OrientedPathQuiver N dir, P.obj v ⟶ P.obj v := fun v ↦
    have hv : (⟨v.val.rev.rev⟩ : OrientedPathQuiver N dir) = v :=
      OrientedPathQuiver.ext (Fin.rev_rev v.val)
    eqToHom (congrArg P.obj hv.symm) ≫ f.app ⟨v.val.rev⟩ ≫ eqToHom (congrArg P.obj hv)
  have appV_eq : ∀ (v : OrientedPathQuiver N dir) (a : OrientedPathQuiver N (revDir dir))
      (_ : (⟨v.val.rev⟩ : OrientedPathQuiver N (revDir dir)) = a)
      (hav : (⟨a.val.rev⟩ : OrientedPathQuiver N dir) = v),
      appV v = eqToHom (congrArg P.obj hav.symm) ≫ f.app a ≫ eqToHom (congrArg P.obj hav) := by
    rintro v _ rfl _; rfl
  -- Step 2: Check naturality of `appV` along forward and backward arrows of `dir`.
  have hnat_arrow : ∀ {x y : OrientedPathQuiver N dir} (e : x ⟶ y),
      appV x ≫ P.map e.toPath = P.map e.toPath ≫ appV y := by
    intro x y e
    rcases e with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hrev : revDir dir i.rev = false := by simp [revDir, hi]
      have hx : (⟨i.castSucc.rev⟩ : OrientedPathQuiver N (revDir dir)) = ⟨i.rev.succ⟩ :=
        OrientedPathQuiver.ext (Fin.rev_castSucc i)
      have hy : (⟨i.succ.rev⟩ : OrientedPathQuiver N (revDir dir)) = ⟨i.rev.castSucc⟩ :=
        OrientedPathQuiver.ext (Fin.rev_succ i)
      have h1 : (⟨i.rev.succ.rev⟩ : OrientedPathQuiver N dir) = ⟨i.castSucc⟩ :=
        OrientedPathQuiver.ext (by rw [Fin.rev_succ, Fin.rev_rev])
      have h2 : (⟨i.rev.castSucc.rev⟩ : OrientedPathQuiver N dir) = ⟨i.succ⟩ :=
        OrientedPathQuiver.ext (by rw [Fin.rev_castSucc, Fin.rev_rev])
      rw [appV_eq ⟨i.castSucc⟩ ⟨i.rev.succ⟩ hx h1, appV_eq ⟨i.succ⟩ ⟨i.rev.castSucc⟩ hy h2]
      exact natTrans_revRep_arrow f (backwardArrow i.rev hrev) (forwardArrow i hi) h1 h2
        (revPrefunctor_map_backwardArrow dir i hi hrev)
    · have hrev : revDir dir i.rev = true := by simp [revDir, hi]
      have hx : (⟨i.succ.rev⟩ : OrientedPathQuiver N (revDir dir)) = ⟨i.rev.castSucc⟩ :=
        OrientedPathQuiver.ext (Fin.rev_succ i)
      have hy : (⟨i.castSucc.rev⟩ : OrientedPathQuiver N (revDir dir)) = ⟨i.rev.succ⟩ :=
        OrientedPathQuiver.ext (Fin.rev_castSucc i)
      have h1 : (⟨i.rev.castSucc.rev⟩ : OrientedPathQuiver N dir) = ⟨i.succ⟩ :=
        OrientedPathQuiver.ext (by rw [Fin.rev_castSucc, Fin.rev_rev])
      have h2 : (⟨i.rev.succ.rev⟩ : OrientedPathQuiver N dir) = ⟨i.castSucc⟩ :=
        OrientedPathQuiver.ext (by rw [Fin.rev_succ, Fin.rev_rev])
      rw [appV_eq ⟨i.succ⟩ ⟨i.rev.castSucc⟩ hx h1, appV_eq ⟨i.castSucc⟩ ⟨i.rev.succ⟩ hy h2]
      exact natTrans_revRep_arrow f (forwardArrow i.rev hrev) (backwardArrow i hi) h1 h2
        (revPrefunctor_map_forwardArrow dir i hi hrev)
  -- Step 3: Lift `f` to an idempotent `f' : P ⟶ P` and project `f' = 0 ∨ f' = 𝟙 P` back.
  let f' : P ⟶ P := natTransOfArrow P appV hnat_arrow
  have hf' : f' ≫ f' = f' := by
    refine NatTrans.ext (funext fun v ↦ ?_)
    have hfv : f.app ⟨(v : OrientedPathQuiver N dir).val.rev⟩ ≫
        f.app ⟨(v : OrientedPathQuiver N dir).val.rev⟩ =
        f.app ⟨(v : OrientedPathQuiver N dir).val.rev⟩ :=
      congrArg (fun η : revRep P ⟶ revRep P ↦ η.app ⟨(v : OrientedPathQuiver N dir).val.rev⟩) hf
    exact eqToHom_conj_idempotent (congrArg P.obj
      (OrientedPathQuiver.ext (Fin.rev_rev (v : OrientedPathQuiver N dir).val)).symm) _ hfv
  rcases TauCeti.idempotent_eq_zero_or_id_of_indecomposable hP hf' with h0 | h1
  · left; refine NatTrans.ext (funext fun ⟨j⟩ ↦ ?_)
    have h0j : appV ⟨j.rev⟩ = 0 := congrArg (fun η : P ⟶ P ↦ η.app ⟨j.rev⟩) h0
    rw [appV_eq ⟨j.rev⟩ ⟨j⟩ (OrientedPathQuiver.ext (Fin.rev_rev j)) rfl] at h0j
    exact (eqToHom_conj_eq_zero_iff (congrArg P.obj rfl) (f.app ⟨j⟩)).mp h0j
  · right; refine NatTrans.ext (funext fun ⟨j⟩ ↦ ?_)
    have h1j : appV ⟨j.rev⟩ = 𝟙 _ := congrArg (fun η : P ⟶ P ↦ η.app ⟨j.rev⟩) h1
    rw [appV_eq ⟨j.rev⟩ ⟨j⟩ (OrientedPathQuiver.ext (Fin.rev_rev j)) rfl] at h1j
    exact (eqToHom_conj_eq_id_iff (congrArg P.obj rfl) (f.app ⟨j⟩)).mp h1j

private theorem intervalBarcode_revRep_of_indecomposable {dir : Fin N → Bool}
    {P : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)}
    (hP : Indecomposable P) (hPfin : IsFinDim k _ P) :
    intervalBarcode (revRep P) (isFinDim_revRep hPfin) =
      (intervalBarcode P hPfin).map fun p ↦ (p.2.rev, p.1.rev) := by
  let a := (indecEndpoints hP hPfin).1; let b := (indecEndpoints hP hPfin).2
  have hle := indecEndpoints_le hP hPfin; have hdv := indecEndpoints_dimVector hP hPfin
  have hbar := intervalBarcode_of_indecomposable hP hPfin hle hdv
  have hrev_le : b.rev ≤ a.rev := Fin.rev_le_rev.mpr hle
  have hdv_rev : (fun w ↦ (dimVector (revRep P) w : ℤ)) = intervalIndicator ⟨b.rev⟩ ⟨a.rev⟩ := by
    funext ⟨w⟩
    rw [dimVector_revRep, congrFun hdv ⟨w.rev⟩, intervalIndicator_apply, intervalIndicator_apply]
    refine if_congr ?_ rfl rfl
    change (a ≤ w.rev ∧ w.rev ≤ b) ↔ (b.rev ≤ w ∧ w ≤ a.rev)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h2,
        by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h2,
        by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h1⟩
  have hbar_rev := intervalBarcode_of_indecomposable (indecomposable_revRep hP)
    (isFinDim_revRep hPfin) hrev_le hdv_rev
  rw [hbar_rev, hbar, Multiset.map_singleton]

/-- **Barcode reflection under quiver reversal**: reversing a pointwise finite-dimensional
representation reflects every interval `(a, b)` in its barcode to `(b.rev, a.rev)`. -/
theorem intervalBarcode_revRep {dir : Fin N → Bool}
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M) :
    intervalBarcode (revRep M) (isFinDim_revRep hM) =
      (intervalBarcode M hM).map fun p ↦ (p.2.rev, p.1.rev) := by
  let spec := Classical.choose_spec (QuiverRep.exists_indecomposable_iso_biproduct M hM)
  let P := Classical.choose spec; let hspec := Classical.choose_spec spec; let eM := hspec.2.2.some
  have hrev_fin := fun i ↦ isFinDim_revRep (hspec.2.1 i)
  have hrev_bip : IsFinDim k _ (⨁ fun i ↦ revRep (P i)) := isFinDim_biproduct _ hrev_fin
  have erev : revRep M ≅ ⨁ fun i ↦ revRep (P i) :=
    (whiskerLeftIso (revFunctor dir) eM) ≪≫ whiskerLeftBiproductIso (revFunctor dir) P
  rw [intervalBarcode_eq_of_iso (isFinDim_revRep hM) hrev_bip ⟨erev⟩,
    intervalBarcode_biproduct _ hrev_fin hrev_bip,
    intervalBarcode_eq_of_iso hM (isFinDim_biproduct P hspec.2.1) ⟨eM⟩,
    intervalBarcode_biproduct P hspec.2.1]
  have hms : (∑ i, intervalBarcode (P i) (hspec.2.1 i)).map
      (fun p : Fin (N + 1) × Fin (N + 1) ↦ (p.2.rev, p.1.rev)) =
      ∑ i, (intervalBarcode (P i) (hspec.2.1 i)).map fun p ↦ (p.2.rev, p.1.rev) :=
    map_sum (Multiset.mapAddMonoidHom fun p : Fin (N + 1) × Fin (N + 1) ↦ (p.2.rev, p.1.rev)) _ _
  rw [hms]
  exact Finset.sum_congr rfl fun i _ ↦
    intervalBarcode_revRep_of_indecomposable (hspec.1 i) (hspec.2.1 i)

/-- **Closed diagram reflection under quiver reversal**: reversing `M` along `t ∘ Fin.rev`
swaps the coordinates `(x, y) ↦ (y, x)` of every point in `closedPersistenceDiagram`. -/
theorem closedPersistenceDiagram_revRep {dir : Fin N → Bool}
    {M : QuiverRep.{u, 0, 0, t'} k (OrientedPathQuiver N dir)} (hM : IsFinDim k _ M)
    (t : Fin (N + 1) → ℝ) :
    closedPersistenceDiagram (t ∘ Fin.rev) (isFinDim_revRep hM) =
      (closedPersistenceDiagram t hM).map Prod.swap := by
  rw [closedPersistenceDiagram_def, closedPersistenceDiagram_def, intervalBarcode_revRep hM,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  simp

end Reversal

/-! ### 5. Nontrivial Rational Separation Witnesses -/

section Witnesses

private theorem zigzagBarcodeSeparationWitness :
    let dir : Fin 4 → Bool := ![true, false, true, false]
    let M₁ := intervalRep ℚ dir ⟨0⟩ ⟨4⟩
    let M₂ := intervalRep ℚ dir ⟨0⟩ ⟨1⟩ ⊞ intervalRep ℚ dir ⟨3⟩ ⟨4⟩
    intervalBarcode M₁ (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨4⟩) = {(0, 4)} ∧
      intervalBarcode M₂
        (isFinDim_biprod (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩)
          (isFinDim_intervalRep ℚ dir ⟨3⟩ ⟨4⟩)) = {(0, 1), (3, 4)} ∧
      intervalBarcode M₁ (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨4⟩) ≠
        intervalBarcode M₂
          (isFinDim_biprod (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩)
            (isFinDim_intervalRep ℚ dir ⟨3⟩ ⟨4⟩)) ∧
      ¬ Nonempty (M₁ ≅ M₂) := by
  intro dir M₁ M₂
  have h1 : intervalBarcode M₁ (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨4⟩) = {(0, 4)} := by
    rw [intervalBarcode_intervalRep]; exact ite_eq_left (by decide)
  have h2 : intervalBarcode M₂
      (isFinDim_biprod (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩)
        (isFinDim_intervalRep ℚ dir ⟨3⟩ ⟨4⟩)) = {(0, 1), (3, 4)} := by
    rw [intervalBarcode_biprod (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩)
      (isFinDim_intervalRep ℚ dir ⟨3⟩ ⟨4⟩), intervalBarcode_intervalRep,
      intervalBarcode_intervalRep, ite_eq_left (by decide), ite_eq_left (by decide)]; rfl
  have hne : ({(0, 4)} : Multiset (Fin 5 × Fin 5)) ≠ {(0, 1), (3, 4)} := fun heq ↦ by
    have hc := congrArg Multiset.card heq; simp at hc
  refine ⟨h1, h2, by rw [h1, h2]; exact hne, ?_⟩
  rw [nonempty_iso_iff_intervalBarcode_eq (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨4⟩)
    (isFinDim_biprod (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩)
      (isFinDim_intervalRep ℚ dir ⟨3⟩ ⟨4⟩)),
    h1, h2]
  exact hne

private theorem stepFiltrationDiagramSeparationWitness :
    let dir : Fin 2 → Bool := fun _ ↦ true
    let t : Fin 3 → ℝ := ![0, 1, 3]
    let M₁ := intervalRep ℚ dir ⟨0⟩ ⟨1⟩
    let M₂ := intervalRep ℚ dir ⟨0⟩ ⟨2⟩
    persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩) = {(0, (3 : WithTop ℝ))} ∧
      persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨2⟩) = {(0, ⊤)} ∧
      persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩) ≠ 0 ∧
      persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨2⟩) ≠ 0 ∧
      persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩) ≠
        persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨2⟩) ∧
      ¬ Nonempty (M₁ ≅ M₂) := by
  intro dir t M₁ M₂
  have h1 : persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩) =
      {(0, (3 : WithTop ℝ))} := by
    rw [persistenceDiagram_intervalRep]
    have hg : gradePair t (0, 1) = (0, (3 : WithTop ℝ)) := by
      ext
      · simp [t]
      · rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, gradePair_snd_castSucc]; simp [t]
    rw [hg, ite_eq_left]; refine ⟨by decide, ?_⟩; norm_num
  have h2 : persistenceDiagram t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨2⟩) = {(0, ⊤)} := by
    rw [persistenceDiagram_intervalRep]
    have hg : gradePair t (0, 2) = (0, ⊤) := by
      ext
      · simp [t]
      · rw [show (2 : Fin 3) = Fin.last 2 from rfl, gradePair_snd_last]
    rw [hg, ite_eq_left]; exact ⟨by decide, WithTop.coe_ne_top⟩
  have hne : ({(0, (3 : WithTop ℝ))} : Multiset (ℝ × WithTop ℝ)) ≠ {(0, ⊤)} := fun heq ↦ by
    have hmem : ((0, (3 : WithTop ℝ)) : ℝ × WithTop ℝ) ∈
        ({(0, ⊤)} : Multiset (ℝ × WithTop ℝ)) := by rw [← heq]; simp
    simp at hmem
  refine ⟨h1, h2, by rw [h1]; exact Multiset.singleton_ne_zero _,
    by rw [h2]; exact Multiset.singleton_ne_zero _, by rw [h1, h2]; exact hne, fun hiso ↦ ?_⟩
  have hd := persistenceDiagram_eq_of_iso t (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨1⟩)
    (isFinDim_intervalRep ℚ dir ⟨0⟩ ⟨2⟩) hiso
  rw [h1, h2] at hd; exact hne hd

end Witnesses

end PaperLib.TypeAPersistence
