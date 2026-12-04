/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.WeightSystem

import all PaperLib.Combinatorics.ChordDiagram.WeightSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Vassiliev Quotient Lifting, Low-Degree Chord Diagrams, and Matching Connected Sum

This module develops basic `VassilievModule` quotient lifting (`vassilievLift`), concrete
degree-`0`/`1`/`2` chord diagrams (`emptyChord`, `singleChord`, `nonIntersectingTwo`,
`intersectingTwo`) with non-degeneracy witnesses over any nontrivial commutative ring, degree-cast
equivalences (`finCastEquiv`, `castMatching`), and matching-level connected-sum commutativity,
associativity, and left-`(4T)` equivariance under standard Lean axioms.
-/

public section

open scoped BigOperators
open Combinatorics TauCeti

namespace KnotTheory.Vassiliev

/-! ### 0. Quotient Lifting Bridges to `Combinatorics.WeightSystem` -/

private theorem ws_fourTermSubmodule_def (k : ℕ) (R : Type*) [CommRing R] :
    fourTermSubmodule k R =
      Submodule.span R
        {x : ChordDiagram k →₀ R | ∃ c₁ c₂ c₃ c₄ : ChordDiagram k,
          IsFourTermTuple c₁ c₂ c₃ c₄ ∧
          x = Finsupp.single c₁ 1 - Finsupp.single c₂ 1 +
            Finsupp.single c₃ 1 - Finsupp.single c₄ 1} :=
  rfl

private theorem ws_vassilievOf_def (k : ℕ) (R : Type*) [CommRing R] (c : ChordDiagram k) :
    VassilievModule.of k R c = Submodule.Quotient.mk (Finsupp.single c 1) :=
  rfl

private theorem ws_dartList_def {n : ℕ} (cfg : FourTermConfig n) (idx : Fin 4) :
    cfg.dartList idx =
      let segA : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.a).map fun i ↦
          some (Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩)
      let segB : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.b).map fun i ↦
          some (Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩)
      let segC : List (FourTermConfig.ModelDart n) :=
        (List.finRange cfg.c).map fun i ↦
          some (Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩)
      let mid : List (FourTermConfig.ModelDart n) := match idx with
        | ⟨0, _⟩ => [none, some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2)]
        | ⟨1, _⟩ => [some (Sum.inl 1), none] ++ segB ++ [some (Sum.inl 2)]
        | ⟨2, _⟩ => [some (Sum.inl 1)] ++ segB ++ [none, some (Sum.inl 2)]
        | ⟨3, _⟩ => [some (Sum.inl 1)] ++ segB ++ [some (Sum.inl 2), none]
      [some (Sum.inl 0)] ++ segA ++ mid ++ segC :=
  rfl

/-- Lift a `(4T)`-invariant `R`-module-valued function on `ChordDiagram k` to a linear map out
of `VassilievModule k R`. -/
noncomputable def vassilievLift {k : ℕ} {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (f : ChordDiagram k → M) (hf : SatisfiesFourTerm f) :
    VassilievModule k R →ₗ[R] M :=
  (fourTermSubmodule k R).liftQ (Finsupp.linearCombination R f) fun x hx ↦ by
    rw [LinearMap.mem_ker]
    rw [ws_fourTermSubmodule_def] at hx
    refine Submodule.span_induction (p := fun y _ ↦ Finsupp.linearCombination R f y = 0)
      ?_ (by simp) (fun _ _ _ _ hy₁ hy₂ ↦ by simp [map_add, hy₁, hy₂])
      (fun r _ _ hy ↦ by simp [map_smul, hy]) hx
    rintro y ⟨c₁, c₂, c₃, c₄, h4T, rfl⟩
    simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul]
    exact hf h4T

/-- Evaluation of `vassilievLift` on generators `VassilievModule.of k R c`. -/
@[simp]
theorem vassilievLift_of {k : ℕ} {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (f : ChordDiagram k → M) (hf : SatisfiesFourTerm f)
    (c : ChordDiagram k) :
    vassilievLift f hf (VassilievModule.of k R c) = f c := by
  rw [vassilievLift, ws_vassilievOf_def, Submodule.liftQ_apply,
    Finsupp.linearCombination_single, one_smul]

/-- Extensionality for linear maps out of `VassilievModule k R`. -/
theorem vassilievLinearMap_ext {k : ℕ} {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {φ ψ : VassilievModule k R →ₗ[R] M}
    (h : ∀ c : ChordDiagram k, φ (VassilievModule.of k R c) = ψ (VassilievModule.of k R c)) :
    φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | _ f =>
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [Submodule.Quotient.mk_add, map_add, hf, hg]
  | single c r =>
    have hmk : (Submodule.Quotient.mk (Finsupp.single c r) :
        (ChordDiagram k →₀ R) ⧸ fourTermSubmodule k R) = r • VassilievModule.of k R c := by
      rw [ws_vassilievOf_def, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
    rw [hmk, map_smul, map_smul, h c]

/-! ### 1. Chord Diagram Matching Algebra, Connected Sum, and Low-Degree Structure -/

/-- Canonical empty perfect matching on `Fin 0`. -/
def emptyChordMatching : PerfectMatching (Fin 0) :=
  PerfectMatching.mk (Equiv.refl _) (by decide) (by decide)

/-- Unique unoriented chord diagram of order `0`. -/
def emptyChord : ChordDiagram 0 :=
  ChordDiagram.mk emptyChordMatching

/-- Canonical single-chord perfect matching on `Fin 2`. -/
def singleChordMatching : PerfectMatching (Fin 2) :=
  PerfectMatching.mk (Equiv.swap 0 1) (by decide) (by decide)

/-- Unique unoriented chord diagram of order `1`. -/
def singleChord : ChordDiagram 1 :=
  ChordDiagram.mk singleChordMatching

/-- Non-intersecting two-chord matching `(0 1)(2 3)` on `Fin 4`. -/
def nonIntersectingTwoMatching : PerfectMatching (Fin 4) :=
  PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

/-- Intersecting two-chord matching `(0 2)(1 3)` on `Fin 4`. -/
def intersectingTwoMatching : PerfectMatching (Fin 4) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

/-- Non-intersecting chord diagram of order `2`. -/
def nonIntersectingTwo : ChordDiagram 2 :=
  ChordDiagram.mk nonIntersectingTwoMatching

/-- Intersecting chord diagram of order `2`. -/
def intersectingTwo : ChordDiagram 2 :=
  ChordDiagram.mk intersectingTwoMatching

@[simp]
theorem singleChordMatching_val :
    singleChordMatching.val = Equiv.swap (0 : Fin 2) 1 :=
  PerfectMatching.val_mk _ _ _

/-- Defining equation for `emptyChord`. -/
theorem emptyChord_def : emptyChord = ChordDiagram.mk emptyChordMatching := (rfl)

/-- Defining equation for `singleChord`. -/
theorem singleChord_def : singleChord = ChordDiagram.mk singleChordMatching := (rfl)

/-- Defining equation for `nonIntersectingTwo`. -/
theorem nonIntersectingTwo_def : nonIntersectingTwo = ChordDiagram.mk nonIntersectingTwoMatching :=
  (rfl)

/-- Defining equation for `intersectingTwo`. -/
theorem intersectingTwo_def : intersectingTwo = ChordDiagram.mk intersectingTwoMatching := (rfl)

/-- Underlying involution of `nonIntersectingTwoMatching`. -/
@[simp]
theorem nonIntersectingTwoMatching_val :
    nonIntersectingTwoMatching.val = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 :=
  PerfectMatching.val_mk _ _ _

/-- Underlying involution of `intersectingTwoMatching`. -/
@[simp]
theorem intersectingTwoMatching_val :
    intersectingTwoMatching.val = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 :=
  PerfectMatching.val_mk _ _ _

private theorem adjStep_nonIntersectingTwo (x : Fin 4) :
    nonIntersectingTwoMatching.val x = finRotate 4 x ∨
      nonIntersectingTwoMatching.val x = (finRotate 4).symm x := by
  dsimp only [nonIntersectingTwoMatching]
  rw [PerfectMatching.val_mk]
  fin_cases x <;> decide

private theorem adjStep_cyclicShift {p : PerfectMatching (Fin 4)}
    (hp : ∀ x : Fin 4, p.val x = finRotate 4 x ∨ p.val x = (finRotate 4).symm x) (x : Fin 4) :
    p.cyclicShift.val x = finRotate 4 x ∨ p.cyclicShift.val x = (finRotate 4).symm x := by
  rw [PerfectMatching.cyclicShift_val_apply]
  rcases hp (finRotate 4 x) with h | h
  · left
    rw [h, (finRotate 4).symm_apply_apply]
  · right
    rw [h, (finRotate 4).symm_apply_apply]

/-- Non-intersecting and intersecting degree-`2` chord diagrams are distinct. -/
@[simp]
theorem nonIntersectingTwo_ne_intersectingTwo :
    nonIntersectingTwo ≠ intersectingTwo := by
  intro h
  obtain ⟨i, hi⟩ := (nonIntersectingTwoMatching.cyclicEquiv_iff 2 intersectingTwoMatching).mp
    (ChordDiagram.mk_eq_iff.mp h)
  have hadj : ∀ (n : ℕ) (x : Fin 4),
      ((PerfectMatching.cyclicShift^[n]) nonIntersectingTwoMatching).val x = finRotate 4 x ∨
        ((PerfectMatching.cyclicShift^[n]) nonIntersectingTwoMatching).val x =
          (finRotate 4).symm x := by
    intro n
    induction n with
    | zero => exact adjStep_nonIntersectingTwo
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact adjStep_cyclicShift ih
  have h0 := hadj i 0
  rw [hi] at h0
  dsimp only [intersectingTwoMatching] at h0
  rw [PerfectMatching.val_mk] at h0
  revert h0
  decide

/-- Every perfect matching on `Fin 0` equals `emptyChordMatching`. -/
theorem perfectMatching_finZero_unique (p : PerfectMatching (Fin 0)) :
    p = emptyChordMatching := by
  ext x
  exact Fin.elim0 x

/-- Every perfect matching on `Fin 2` equals `singleChordMatching`. -/
theorem perfectMatching_finTwo_unique (p : PerfectMatching (Fin 2)) :
    p = singleChordMatching := by
  have h0 : p.val 0 = 1 := by
    have hne := p.apply_ne 0
    ext
    have hlt := (p.val 0).isLt
    have hne0 : (p.val 0).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    omega
  have h1 : p.val 1 = 0 := by
    rw [← h0, p.apply_apply]
  ext x
  rw [singleChordMatching_val]
  fin_cases x
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1

/-- Every order-0 chord diagram equals `emptyChord`. -/
theorem chordDiagram_zero_unique (c : ChordDiagram 0) :
    c = emptyChord := by
  induction c using Quotient.inductionOn with | _ p =>
  change ChordDiagram.mk p = emptyChord
  rw [perfectMatching_finZero_unique p]
  rfl

/-- Every order-1 chord diagram equals `singleChord`. -/
theorem chordDiagram_one_unique (c : ChordDiagram 1) :
    c = singleChord := by
  induction c using Quotient.inductionOn with | _ p =>
  change ChordDiagram.mk p = singleChord
  rw [perfectMatching_finTwo_unique p]
  rfl

private theorem fourTermConfig_zero_diagram_zero_cyclicShift {cfg : FourTermConfig 0}
    (ha : cfg.a = 0) (hb : cfg.b = 0) (hc : cfg.c = 0) :
    (cfg.diagram 0).cyclicShift = cfg.diagram 3 := by
  rcases cfg with ⟨a, b, c, hsum, m⟩; subst ha hb hc
  set c0 : FourTermConfig 0 := { a := 0, b := 0, c := 0, sum_eq := hsum, matching := m }
  have hl0 : c0.dartList 0 = [some (Sum.inl 0), none, some (Sum.inl 1), some (Sum.inl 2)] := by
    rw [ws_dartList_def]; rfl
  have hl3 : c0.dartList 3 = [some (Sum.inl 0), some (Sum.inl 1), some (Sum.inl 2), none] := by
    rw [ws_dartList_def]; rfl
  have hp0 : ∀ k : Fin 4, (c0.diagram 0).val k = ![1, 0, 3, 2] k := by
    have h0 : (c0.diagram 0).val 0 = 1 := (FourTermConfig.diagram_val_eq_iff _ 0 0 1).mpr (by
      rw [FourTermConfig.dartEquiv_apply, FourTermConfig.dartEquiv_apply]; simp only [hl0]
      exact FourTermConfig.modelMatching_inl_zero m)
    have h2 : (c0.diagram 0).val 2 = 3 := (FourTermConfig.diagram_val_eq_iff _ 0 2 3).mpr (by
      rw [FourTermConfig.dartEquiv_apply, FourTermConfig.dartEquiv_apply]; simp only [hl0]
      exact FourTermConfig.modelMatching_inl_one m)
    intro k; fin_cases k <;> simp [h0, h2, (c0.diagram 0).apply_eq_of_apply_eq h0,
      (c0.diagram 0).apply_eq_of_apply_eq h2]
  have hp3 : ∀ k : Fin 4, (c0.diagram 3).val k = ![3, 2, 1, 0] k := by
    have h0 : (c0.diagram 3).val 0 = 3 := (FourTermConfig.diagram_val_eq_iff _ 3 0 3).mpr (by
      rw [FourTermConfig.dartEquiv_apply, FourTermConfig.dartEquiv_apply]; simp only [hl3]
      exact FourTermConfig.modelMatching_inl_zero m)
    have h1 : (c0.diagram 3).val 1 = 2 := (FourTermConfig.diagram_val_eq_iff _ 3 1 2).mpr (by
      rw [FourTermConfig.dartEquiv_apply, FourTermConfig.dartEquiv_apply]; simp only [hl3]
      exact FourTermConfig.modelMatching_inl_one m)
    intro k; fin_cases k <;> simp [h0, h1, (c0.diagram 3).apply_eq_of_apply_eq h0,
      (c0.diagram 3).apply_eq_of_apply_eq h1]
  ext i; rw [PerfectMatching.cyclicShift_val_apply, hp0, hp3]; fin_cases i <;> rfl

private theorem fourTermConfig_zero_diagram_one_eq_two {cfg : FourTermConfig 0}
    (ha : cfg.a = 0) (hb : cfg.b = 0) (hc : cfg.c = 0) :
    cfg.diagram 1 = cfg.diagram 2 := by
  rcases cfg with ⟨a, b, c, hsum, m⟩
  subst ha hb hc
  have hlist : ({ a := 0, b := 0, c := 0, sum_eq := hsum, matching := m } :
      FourTermConfig 0).dartList 1 =
      ({ a := 0, b := 0, c := 0, sum_eq := hsum, matching := m } :
      FourTermConfig 0).dartList 2 := by
    rw [ws_dartList_def, ws_dartList_def]
    rfl
  ext i
  suffices hsuff : ∀ j : Fin 4,
      (({ a := 0, b := 0, c := 0, sum_eq := hsum, matching := m } :
        FourTermConfig 0).diagram 1).val i = j ↔
      (({ a := 0, b := 0, c := 0, sum_eq := hsum, matching := m } :
        FourTermConfig 0).diagram 2).val i = j by
    exact congrArg Fin.val ((hsuff _).mpr rfl)
  intro j
  rw [FourTermConfig.diagram_val_eq_iff, FourTermConfig.diagram_val_eq_iff,
    FourTermConfig.dartEquiv_apply, FourTermConfig.dartEquiv_apply,
    FourTermConfig.dartEquiv_apply, FourTermConfig.dartEquiv_apply]
  simp only [hlist]

/-- Any function `ChordDiagram 2 → R` satisfies `(4T)`. -/
theorem satisfiesFourTerm_two {R : Type*} [AddCommGroup R] (w : ChordDiagram 2 → R) :
    SatisfiesFourTerm w := by
  rintro c₁ c₂ c₃ c₄ ⟨n, hn, cfg, rfl, rfl, rfl, rfl⟩
  obtain rfl : n = 0 := by omega
  have ha : cfg.a = 0 := by have := cfg.sum_eq; omega
  have hb : cfg.b = 0 := by have := cfg.sum_eq; omega
  have hc : cfg.c = 0 := by have := cfg.sum_eq; omega
  have h03 : cfg.chordDiagram 0 = cfg.chordDiagram 3 := by
    rw [FourTermConfig.chordDiagram_def, FourTermConfig.chordDiagram_def,
      ← fourTermConfig_zero_diagram_zero_cyclicShift ha hb hc, ChordDiagram.mk_cyclicShift]
  have h12 : cfg.chordDiagram 1 = cfg.chordDiagram 2 := by
    rw [FourTermConfig.chordDiagram_def, FourTermConfig.chordDiagram_def,
      fourTermConfig_zero_diagram_one_eq_two ha hb hc]
  rw [h03, h12]
  abel

private theorem satisfiesFourTerm_zero {R : Type*} [AddCommGroup R] (w : ChordDiagram 0 → R) :
    SatisfiesFourTerm w := by
  rintro c₁ c₂ c₃ c₄ ⟨n, hn, _⟩
  omega

private theorem satisfiesFourTerm_one {R : Type*} [AddCommGroup R] (w : ChordDiagram 1 → R) :
    SatisfiesFourTerm w := by
  rintro c₁ c₂ c₃ c₄ ⟨n, hn, _⟩
  omega

/-- Over any nontrivial commutative ring, `of 1 R singleChord ≠ 0`. -/
theorem vassilievOf_singleChord_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    VassilievModule.of 1 R singleChord ≠ 0 := by
  intro h
  let w : WeightSystem 1 R := ⟨fun _ ↦ 1, satisfiesFourTerm_one _⟩
  have h1 := congrArg (VassilievModule.liftEquiv 1 R w) h
  rw [VassilievModule.liftEquiv_of, map_zero] at h1
  exact one_ne_zero h1

/-- Over any nontrivial commutative ring, `nonIntersectingTwo` and `intersectingTwo` remain
distinct in `VassilievModule 2 R`. -/
theorem vassilievOf_nonIntersectingTwo_ne_intersectingTwo (R : Type*) [CommRing R]
    [Nontrivial R] :
    VassilievModule.of 2 R nonIntersectingTwo ≠ VassilievModule.of 2 R intersectingTwo := by
  intro h
  let w : WeightSystem 2 R :=
    ⟨fun c ↦ if c = nonIntersectingTwo then 1 else 0, satisfiesFourTerm_two _⟩
  have h1 := congrArg (VassilievModule.liftEquiv 2 R w) h
  rw [VassilievModule.liftEquiv_of, VassilievModule.liftEquiv_of] at h1
  simp only [w, ↓reduceIte, nonIntersectingTwo_ne_intersectingTwo.symm] at h1
  exact one_ne_zero h1

/-! #### 1a. Connected Sum Mod `(4T)`, Associativity, Commutativity, and Cyclic Invariance -/

/-- A rotated dart equivalence to `cfg.dartEquiv idx` identifies the resulting `ChordDiagram`. -/
theorem chordDiagram_eq_of_congr_dartEquiv {n : ℕ} (cfg : FourTermConfig n)
    (idx : Fin 4) (e : Fin (2 * (n + 2)) ≃ FourTermConfig.ModelDart n) (s : ℕ)
    (hs : ∀ j : Fin (2 * (n + 2)),
      e ((finRotate (2 * (n + 2)) ^ s) j) = cfg.dartEquiv idx j) :
    ChordDiagram.mk (PerfectMatching.congr e.symm (FourTermConfig.modelMatching cfg.matching)) =
      cfg.chordDiagram idx := by
  let M := PerfectMatching.congr e.symm (FourTermConfig.modelMatching cfg.matching)
  refine ChordDiagram.sound ((M.cyclicEquiv_iff (n + 2) _).mpr ⟨s, ?_⟩)
  rw [PerfectMatching.cyclicShift_iterate_eq_congr, PerfectMatching.congr_trans]
  have hsymm : ((finRotate (2 * (n + 2))).symm ^ s).symm = finRotate (2 * (n + 2)) ^ s := by
    change ((finRotate (2 * (n + 2)))⁻¹ ^ s)⁻¹ = finRotate (2 * (n + 2)) ^ s
    rw [← inv_pow, inv_inv]
  have heq : e.symm.trans ((finRotate (2 * (n + 2))).symm ^ s) = (cfg.dartEquiv idx).symm := by
    have hg : ((finRotate (2 * (n + 2))).symm ^ s).symm.trans e = cfg.dartEquiv idx :=
      Equiv.ext fun j ↦ by simp only [Equiv.trans_apply, hsymm]; exact hs j
    rw [← hg]
    exact Equiv.ext fun x ↦ by simp
  rw [heq, ← FourTermConfig.diagram_def]

/-- Order-preserving equivalence `Fin a ≃ Fin b` induced by an equality `a = b`. -/
@[expose]
def finCastEquiv {a b : ℕ} (h : a = b) : Fin a ≃ Fin b where
  toFun i := ⟨i.1, h ▸ i.2⟩
  invFun i := ⟨i.1, h.symm ▸ i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cast a perfect matching along an equality of chord counts. -/
@[expose]
def castMatching {m n : ℕ} (h : m = n) (p : PerfectMatching (Fin (2 * m))) :
    PerfectMatching (Fin (2 * n)) :=
  PerfectMatching.congr (finCastEquiv (by omega)) p

/-- Unapplied definition of `castMatching`. -/
theorem castMatching_def {m n : ℕ} (h : m = n) (p : PerfectMatching (Fin (2 * m))) :
    castMatching h p = PerfectMatching.congr (finCastEquiv (by omega)) p :=
  rfl

/-- Pointwise evaluation of `castMatching`. -/
@[simp]
theorem castMatching_val {m n : ℕ} (h : m = n) (p : PerfectMatching (Fin (2 * m)))
    (i : Fin (2 * n)) :
    ((castMatching h p).val i).1 = (p.val ⟨i.1, by omega⟩).1 := by
  rw [castMatching, PerfectMatching.congr_val_apply]
  rfl

/-- `castMatching` commutes with `ChordDiagram.mk`. -/
theorem castMatching_chordDiagram {m n : ℕ} (h : m = n)
    (p : PerfectMatching (Fin (2 * m))) :
    ChordDiagram.mk (castMatching h p) = h ▸ ChordDiagram.mk p := by
  subst h
  have h1 : castMatching rfl p = p := by
    ext i
    exact castMatching_val rfl p i
  rw [h1]

private theorem inv_finRotate_pow_val (N s : ℕ) (y : Fin N) :
    (((finRotate N).symm ^ s) y).1 = if s % N ≤ y.1 then y.1 - s % N else y.1 + (N - s % N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 y
  · have hy : ((finRotate N) ^ s) (((finRotate N).symm ^ s) y) = y := by
      rw [← Equiv.Perm.inv_def, inv_pow, ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply]
    have hval := congrArg Fin.val hy
    rw [Fin.coe_finRotate_pow] at hval
    set z := ((finRotate N).symm ^ s) y
    have hz := z.isLt
    have hmod : s % N < N := Nat.mod_lt s hN
    have hadd : (z.1 + s) % N = (z.1 + s % N) % N := by
      rw [Nat.add_mod, Nat.add_mod z.1 (s % N), Nat.mod_mod]
    rw [hadd] at hval
    by_cases hs : s % N ≤ y.1
    · rw [ite_eq_left hs]
      by_cases hlt : z.1 + s % N < N
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [show z.1 + s % N = N + (z.1 + s % N - N) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · rw [ite_eq_right hs]
      by_cases hlt : z.1 + s % N < N
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [show z.1 + s % N = N + (z.1 + s % N - N) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at hval
        omega

/-- Indexing lemma for the left summand of `PerfectMatching.connectedSum`. -/
theorem connectedSum_val_lt' {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) {i : ℕ} (hi1 : i < 2 * (m + n)) (hi2 : i < 2 * m) :
    ((p.connectedSum q).val ⟨i, hi1⟩).1 = (p.val ⟨i, hi2⟩).1 :=
  PerfectMatching.connectedSum_val_lt p q ⟨i, hi1⟩ hi2

/-- Indexing lemma for the right summand of `PerfectMatching.connectedSum`. -/
theorem connectedSum_val_ge' {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) {i : ℕ} (hi1 : i < 2 * (m + n)) (hi2 : 2 * m ≤ i) :
    ((p.connectedSum q).val ⟨i, hi1⟩).1 = 2 * m + (q.val ⟨i - 2 * m, by omega⟩).1 :=
  PerfectMatching.connectedSum_val_ge p q ⟨i, hi1⟩ hi2

/-- Cyclic commutativity of connected sum on perfect matchings. -/
theorem connectedSum_cyclic_comm_matching {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    ChordDiagram.mk (castMatching (Nat.add_comm m n) (p.connectedSum q)) =
      ChordDiagram.mk (q.connectedSum p) := by
  refine ChordDiagram.sound ((PerfectMatching.cyclicEquiv_iff (n + m) _ _).mpr ⟨2 * m, ?_⟩)
  rw [PerfectMatching.cyclicShift_iterate_eq_congr]
  ext j
  have hcs : ∀ i : Fin (2 * (n + m)),
      ((PerfectMatching.congr ((finRotate (2 * (n + m))).symm ^ (2 * m))
          (castMatching (Nat.add_comm m n) (p.connectedSum q))).val i).1 =
        (((finRotate (2 * (n + m))).symm ^ (2 * m))
          ((castMatching (Nat.add_comm m n) (p.connectedSum q)).val
            ((finRotate (2 * (n + m)) ^ (2 * m)) i))).1 := fun i ↦ by
    rw [PerfectMatching.congr_val_apply]
    have hs : ((finRotate (2 * (n + m))).symm ^ (2 * m)).symm =
        finRotate (2 * (n + m)) ^ (2 * m) := by
      change ((finRotate (2 * (n + m)))⁻¹ ^ (2 * m))⁻¹ = finRotate (2 * (n + m)) ^ (2 * m)
      rw [← inv_pow, inv_inv]
    rw [hs]
  rw [hcs, inv_finRotate_pow_val, castMatching_val]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.add_zero, Nat.zero_add, Nat.mod_self]
    have hjlt : j.1 < 2 * m := by have := j.isLt; omega
    have hrot : ((finRotate (2 * (0 + m)) ^ (2 * m)) j).1 = j.1 := by
      rw [Fin.coe_finRotate_pow, show 2 * m = 2 * (0 + m) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
    have h1 : ((p.connectedSum q).val
        ⟨((finRotate (2 * (0 + m)) ^ (2 * m)) j).1, by omega⟩).1 =
        (p.val ⟨j.1, hjlt⟩).1 := by
      rw [connectedSum_val_lt' p q _ (by omega)]
      exact congrArg (fun t ↦ (p.val t).1) (Fin.ext hrot)
    have h2 : ((q.connectedSum p).val j).1 = (p.val ⟨j.1, hjlt⟩).1 := by
      have := PerfectMatching.connectedSum_val_ge q p j (by omega)
      simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at this
      exact this
    rw [h1, ite_eq_left (by omega), h2]
    omega
  · have hm_lt : 2 * m < 2 * (n + m) := by omega
    rw [Nat.mod_eq_of_lt hm_lt]
    by_cases hj : j.1 < 2 * n
    · have hrot : ((finRotate (2 * (n + m)) ^ (2 * m)) j).1 = 2 * m + j.1 := by
        rw [Fin.coe_finRotate_pow, Nat.add_comm j.1 (2 * m), Nat.mod_eq_of_lt (by omega)]
      have h1 : ((p.connectedSum q).val
          ⟨((finRotate (2 * (n + m)) ^ (2 * m)) j).1, by omega⟩).1 =
          2 * m + (q.val ⟨j.1, hj⟩).1 := by
        rw [connectedSum_val_ge' p q _ (by omega)]
        congr 2; exact Fin.ext (by simp [hrot])
      rw [h1, ite_eq_left (by omega), PerfectMatching.connectedSum_val_lt q p j hj]
      omega
    · have hjge : 2 * n ≤ j.1 := by omega
      have hjlt2 : j.1 < 2 * (n + m) := j.isLt
      have hrot : ((finRotate (2 * (n + m)) ^ (2 * m)) j).1 = j.1 - 2 * n := by
        rw [Fin.coe_finRotate_pow,
          show j.1 + 2 * m = 2 * (n + m) + (j.1 - 2 * n) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      have h1 : ((p.connectedSum q).val
          ⟨((finRotate (2 * (n + m)) ^ (2 * m)) j).1, by omega⟩).1 =
          (p.val ⟨j.1 - 2 * n, by omega⟩).1 := by
        rw [connectedSum_val_lt' p q _ (by omega)]
        exact congrArg (fun t ↦ (p.val t).1) (Fin.ext (by simp [hrot]))
      have hpnot : ¬ 2 * m ≤ (p.val ⟨j.1 - 2 * n, by omega⟩).1 := by
        have := (p.val ⟨j.1 - 2 * n, by omega⟩).isLt; omega
      rw [h1, ite_eq_right hpnot, PerfectMatching.connectedSum_val_ge q p j hjge]
      omega

/-- Associativity of connected sum on perfect matchings. -/
theorem connectedSum_assoc_matching {m n k : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
    (r : PerfectMatching (Fin (2 * k))) :
    castMatching (Nat.add_assoc m n k) ((p.connectedSum q).connectedSum r) =
      p.connectedSum (q.connectedSum r) := by
  ext j
  rw [castMatching_val]
  have hjlt : j.1 < 2 * (m + (n + k)) := j.isLt
  by_cases hj1 : j.1 < 2 * m
  · rw [PerfectMatching.connectedSum_val_lt p (q.connectedSum r) j hj1,
      connectedSum_val_lt' (p.connectedSum q) r (by omega) (by omega),
      connectedSum_val_lt' p q (by omega) hj1]
  · by_cases hj2 : j.1 < 2 * (m + n)
    · rw [PerfectMatching.connectedSum_val_ge p (q.connectedSum r) j (by omega),
        connectedSum_val_lt' q r (by omega) (by omega),
        connectedSum_val_lt' (p.connectedSum q) r (by omega) hj2,
        connectedSum_val_ge' p q (by omega) (by omega)]
    · rw [PerfectMatching.connectedSum_val_ge p (q.connectedSum r) j (by omega),
        connectedSum_val_ge' q r (by omega) (by omega),
        connectedSum_val_ge' (p.connectedSum q) r (by omega) (by omega)]
      have hsub : j.1 - 2 * m - 2 * n = j.1 - 2 * (m + n) := by omega
      have hfin : (⟨j.1 - 2 * m - 2 * n, by omega⟩ : Fin (2 * k)) =
          ⟨j.1 - 2 * (m + n), by omega⟩ := Fin.ext hsub
      rw [hfin]; omega

private def liftModelDart {k n : ℕ} : FourTermConfig.ModelDart k → FourTermConfig.ModelDart (k + n)
  | none => none
  | some (Sum.inl a) => some (Sum.inl a)
  | some (Sum.inr u) => some (Sum.inr ⟨u.1, by omega⟩)

private theorem liftModelDart_injective {k n : ℕ} :
    Function.Injective (@liftModelDart k n) := by
  rintro (_ | a | u) (_ | b | v) h
  · rfl
  · simp [liftModelDart] at h
  · simp [liftModelDart] at h
  · simp [liftModelDart] at h
  · cases h; rfl
  · simp [liftModelDart] at h
  · simp [liftModelDart] at h
  · simp [liftModelDart] at h
  · simp only [liftModelDart, Option.some.injEq, Sum.inr.injEq, Fin.ext_iff] at h
    exact congrArg (some ∘ Sum.inr) (Fin.ext h)

private theorem dartList_connectedSum_getElem {k n : ℕ} (cfg : FourTermConfig k)
    (q : PerfectMatching (Fin (2 * n))) (idx : Fin 4)
    (i : Fin (2 * ((k + n) + 2))) :
    let cfg' : FourTermConfig (k + n) :=
      { a := cfg.a, b := cfg.b, c := cfg.c + 2 * n
        sum_eq := by have := cfg.sum_eq; omega
        matching := cfg.matching.connectedSum q }
    cfg'.dartEquiv idx i =
      if hi : i.1 < 2 * (k + 2) then
        liftModelDart (cfg.dartEquiv idx ⟨i.1, hi⟩)
      else
        some (Sum.inr ⟨2 * k + (i.1 - 2 * (k + 2)), by omega⟩) := by
  intro cfg'
  rw [FourTermConfig.dartEquiv_apply]
  have hsum := cfg.sum_eq
  have hsegC : (List.finRange (cfg.c + 2 * n)).map
      (fun t : Fin (cfg.c + 2 * n) ↦
        (some (Sum.inr ⟨cfg.a + cfg.b + t.1, by omega⟩) : FourTermConfig.ModelDart (k + n))) =
      ((List.finRange cfg.c).map fun t : Fin cfg.c ↦
        some (Sum.inr ⟨cfg.a + cfg.b + t.1, by omega⟩)).map liftModelDart ++
      (List.finRange (2 * n)).map fun t : Fin (2 * n) ↦
        some (Sum.inr ⟨2 * k + t.1, by omega⟩) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
      List.length_finRange]
    split_ifs with hlt
    · rfl
    · simp only [Option.some.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_cast]
      omega
  have hmapA : (List.finRange cfg.a).map
      (fun t : Fin cfg.a ↦
        (some (Sum.inr ⟨t.1, by omega⟩) : FourTermConfig.ModelDart (k + n))) =
      ((List.finRange cfg.a).map fun t : Fin cfg.a ↦
        some (Sum.inr ⟨t.1, by omega⟩)).map liftModelDart := by
    refine List.ext_getElem (by simp) fun j _ _ ↦ by simp [liftModelDart]
  have hmapB : (List.finRange cfg.b).map
      (fun t : Fin cfg.b ↦
        (some (Sum.inr ⟨cfg.a + t.1, by omega⟩) : FourTermConfig.ModelDart (k + n))) =
      ((List.finRange cfg.b).map fun t : Fin cfg.b ↦
        some (Sum.inr ⟨cfg.a + t.1, by omega⟩)).map liftModelDart := by
    refine List.ext_getElem (by simp) fun j _ _ ↦ by simp [liftModelDart]
  have hlist : cfg'.dartList idx =
      (cfg.dartList idx).map liftModelDart ++
        (List.finRange (2 * n)).map fun t ↦
          (some (Sum.inr ⟨2 * k + t.1, by omega⟩) : FourTermConfig.ModelDart (k + n)) := by
    fin_cases idx <;>
      · rw [ws_dartList_def cfg', ws_dartList_def cfg]
        dsimp only [cfg']
        simp only [List.map_append, List.map_cons, List.map_nil, liftModelDart, List.append_assoc]
        rw [← hmapA, ← hmapB, hsegC]
  have hlen1 : ((cfg.dartList idx).map (@liftModelDart k n)).length = 2 * (k + 2) := by
    rw [List.length_map, cfg.length_dartList idx]
  have hget : (cfg'.dartList idx)[i.1]'(by rw [cfg'.length_dartList]; exact i.isLt) =
      ((cfg.dartList idx).map (@liftModelDart k n) ++
        (List.finRange (2 * n)).map fun t ↦
          (some (Sum.inr ⟨2 * k + t.1, by omega⟩) : FourTermConfig.ModelDart (k + n)))[i.1]'
        (by rw [← hlist, cfg'.length_dartList]; exact i.isLt) := by congr 1
  by_cases hi : i.1 < 2 * (k + 2)
  · rw [dite_eq_left hi, hget, List.getElem_append_left (by rw [hlen1]; exact hi), List.getElem_map,
      FourTermConfig.dartEquiv_apply]
  · rw [dite_eq_right hi, hget, List.getElem_append_right (by rw [hlen1]; omega), List.getElem_map,
      List.getElem_finRange]
    simp only [hlen1, Fin.val_cast]

/-- Left connected sum commutes with `FourTermConfig.diagram`. -/
theorem connectedSum_fourTerm_left {k n : ℕ} (cfg : FourTermConfig k)
    (q : PerfectMatching (Fin (2 * n))) (idx : Fin 4) :
    let cfg' : FourTermConfig (k + n) :=
      { a := cfg.a, b := cfg.b, c := cfg.c + 2 * n
        sum_eq := by have := cfg.sum_eq; omega
        matching := cfg.matching.connectedSum q }
    castMatching (by omega : k + 2 + n = (k + n) + 2) ((cfg.diagram idx).connectedSum q) =
      cfg'.diagram idx := by
  intro cfg'
  ext i
  suffices hval : ∀ j : Fin (2 * ((k + n) + 2)),
      ((castMatching (by omega : k + 2 + n = (k + n) + 2)
        ((cfg.diagram idx).connectedSum q)).val i = j ↔ (cfg'.diagram idx).val i = j) by
    exact congrArg Fin.val ((hval _).mpr rfl)
  intro j
  rw [FourTermConfig.diagram_val_eq_iff, dartList_connectedSum_getElem,
    dartList_connectedSum_getElem]
  have hiff : (castMatching (by omega : k + 2 + n = (k + n) + 2)
      ((cfg.diagram idx).connectedSum q)).val i = j ↔
      ((castMatching (by omega : k + 2 + n = (k + n) + 2)
        ((cfg.diagram idx).connectedSum q)).val i).1 = j.1 := Fin.ext_iff
  rw [hiff, castMatching_val]
  by_cases hi : i.1 < 2 * (k + 2)
  · rw [connectedSum_val_lt' (cfg.diagram idx) q (by omega) hi, dite_eq_left hi]
    have hm : (FourTermConfig.modelMatching (cfg.matching.connectedSum q)).val
        (liftModelDart (cfg.dartEquiv idx ⟨i.1, hi⟩)) =
        liftModelDart ((FourTermConfig.modelMatching cfg.matching).val
          (cfg.dartEquiv idx ⟨i.1, hi⟩)) := by
      rcases h : cfg.dartEquiv idx ⟨i.1, hi⟩ with _ | a | u
      · simp [liftModelDart]
      · rcases a with ⟨a, ha⟩; rcases a with _ | _ | _ | m <;> simp [liftModelDart]; omega
      · simp only [liftModelDart, FourTermConfig.modelMatching_inr, Option.some.injEq,
          Sum.inr.injEq]
        exact Fin.ext (connectedSum_val_lt' cfg.matching q (by omega) u.isLt)
    rw [hm]
    by_cases hj : j.1 < 2 * (k + 2)
    · rw [dite_eq_left hj, liftModelDart_injective.eq_iff,
        ← FourTermConfig.diagram_val_eq_iff cfg idx ⟨i.1, hi⟩ ⟨j.1, hj⟩]
      simp [Fin.ext_iff]
    · rw [dite_eq_right hj]
      refine ⟨fun _ ↦ by have := ((cfg.diagram idx).val ⟨i.1, hi⟩).isLt; omega, fun h ↦ ?_⟩
      exfalso
      rcases h' : (FourTermConfig.modelMatching cfg.matching).val (cfg.dartEquiv idx ⟨i.1, hi⟩)
        with _ | a | u
      · rw [h'] at h; simp [liftModelDart] at h
      · rw [h'] at h; simp [liftModelDart] at h
      · rw [h'] at h; simp only [liftModelDart, Option.some.injEq, Sum.inr.injEq] at h
        have hval := congrArg Fin.val h; dsimp only at hval; have := u.isLt; omega
  · rw [connectedSum_val_ge' (cfg.diagram idx) q (i := i.1) (by omega) (by omega), dite_eq_right hi]
    by_cases hj : j.1 < 2 * (k + 2)
    · rw [dite_eq_left hj]
      refine ⟨fun h ↦ by omega, fun hm ↦ ?_⟩
      exfalso; simp only [FourTermConfig.modelMatching_inr] at hm
      have hge2 := connectedSum_val_ge' cfg.matching q
        (i := 2 * k + (i.1 - 2 * (k + 2))) (by omega) (by omega)
      rcases h : cfg.dartEquiv idx ⟨j.1, hj⟩ with _ | a | u <;> rw [h] at hm
      · simp [liftModelDart] at hm
      · simp [liftModelDart] at hm
      · simp only [liftModelDart, Option.some.injEq, Sum.inr.injEq] at hm
        have hval2 := congrArg Fin.val hm; dsimp only [cfg'] at hval2
        rw [hge2] at hval2; have := u.isLt; omega
    · rw [dite_eq_right hj]
      simp only [FourTermConfig.modelMatching_inr, Option.some.injEq, Sum.inr.injEq, Fin.ext_iff]
      have hge2 := connectedSum_val_ge' cfg.matching q
        (i := 2 * k + (i.1 - 2 * (k + 2))) (by omega) (by omega)
      dsimp only [cfg']
      rw [hge2]
      have hfin : (⟨2 * k + (i.1 - 2 * (k + 2)) - 2 * k, by omega⟩ : Fin (2 * n)) =
          ⟨i.1 - 2 * (k + 2), by omega⟩ := by ext; simp
      rw [hfin]; omega

end KnotTheory.Vassiliev
