module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Polynomial-Time Boolean Matrix Reachability and Sink-SCC Helpers

This module provides indexed Boolean mask and square Boolean matrix primitives (`idxList`, `bitGet`,
`mkMask`, `matGet`, `mkMat`) together with polynomial-time transitive closure (`transClose`),
characterization via `Relation.ReflTransGen` (`matGet_transClose_iff`), equivalence-class
coarsening cardinality bounds (`eqClasses_card_lt_of_strict_coarsen`), decreasing mask fixed points
(`decreasing_mask_fixed`), and existence of vertices in sink strongly connected components
(`exists_sink_of_nonempty`).

## Main definitions

* `PaperLib.CSP.idxList`: index list `0, 1, ..., vs.length - 1` built via `List.zipIdx`.
* `PaperLib.CSP.bitGet`, `PaperLib.CSP.mkMask`: indexed Boolean masks on `0, ..., m - 1`.
* `PaperLib.CSP.matGet`, `PaperLib.CSP.mkMat`: square `m × m` Boolean matrices (`List (List Bool)`).
* `PaperLib.CSP.tcStep`, `PaperLib.CSP.transClose`: iterative transitive closure in `m` steps.
* `PaperLib.CSP.MatReach`: reflexive-transitive reachability relation on `0, ..., m - 1`.
* `PaperLib.CSP.eqClasses`: equivalence classes of a Boolean equivalence matrix on `Fin m`.

## Main results

* `PaperLib.CSP.matGet_transClose_iff`: exact reachability characterization of `transClose`.
* `PaperLib.CSP.eqClasses_card_lt_of_strict_coarsen`: strict coarsening decreases class count.
* `PaperLib.CSP.decreasing_mask_fixed`: decreasing mask endomorphisms stabilize in `m` steps.
* `PaperLib.CSP.exists_sink_of_nonempty`: every finite nonempty directed graph has a sink-SCC node.
* `PaperLib.CSP.computableInPolyTime_transClose`, `PaperLib.CSP.computableInPolyTime_bitsAnyId`:
  polynomial-time computability of `transClose` and bit-mask existential checks.

## References

* T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*,
  4th ed., MIT Press, 2022, Chapters 20 and 23.
-/

public section

namespace PaperLib.CSP

open Turing.MultiTapeTM

section IndexedMasksAndMatrices

/-- Index list `[0, 1, ..., vs.length - 1]` extracted from `vs.zipIdx` for unary-encoded loops. -/
@[expose] def idxList (vs : List ℕ) : List ℕ :=
  vs.zipIdx.map Prod.snd

@[simp] theorem length_idxList (vs : List ℕ) : (idxList vs).length = vs.length := by
  simp [idxList]

@[simp] theorem getElem_idxList (vs : List ℕ) {i : ℕ} (hi : i < (idxList vs).length) :
    (idxList vs)[i] = i := by
  simp [idxList]

theorem mem_idxList_iff {vs : List ℕ} {i : ℕ} : i ∈ idxList vs ↔ i < vs.length := by
  simp only [idxList, List.mem_map, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨a, ha⟩
    have h := (List.mem_zipIdx_iff_getElem? (l := vs)).mp ha
    exact (List.getElem?_eq_some_iff.mp h).1
  · intro hi
    exact ⟨vs[i], (List.mem_zipIdx_iff_getElem? (l := vs)).mpr
      (by simp [List.getElem?_eq_getElem hi])⟩

/-- Entry `i` of a Boolean mask `U`, defaulting to `false`. -/
@[expose] def bitGet (U : List Bool) (i : ℕ) : Bool :=
  U.getD i false

/-- Build a Boolean mask over index list `is` from predicate `f`. -/
@[expose] def mkMask (is : List ℕ) (f : ℕ → Bool) : List Bool :=
  is.map f

@[simp] theorem bitGet_mkMask {vs : List ℕ} (f : ℕ → Bool) {i : ℕ} (hi : i < vs.length) :
    bitGet (mkMask (idxList vs) f) i = f i := by
  have hi' : i < (idxList vs).length := by simpa [length_idxList] using hi
  have hi'' : i < (mkMask (idxList vs) f).length := by simpa [mkMask] using hi'
  rw [bitGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'', Option.getD_some]
  simp only [mkMask, List.getElem_map, getElem_idxList]

@[simp] theorem length_mkMask (vs : List ℕ) (f : ℕ → Bool) :
    (mkMask (idxList vs) f).length = vs.length := by
  simp [mkMask, length_idxList]

/-- Entry `(i, j)` of a Boolean matrix `M : List (List Bool)`, defaulting to `false`. -/
@[expose] def matGet (M : List (List Bool)) (i j : ℕ) : Bool :=
  (M.getD i []).getD j false

/-- Build a square Boolean matrix over index list `is` from predicate `f`. -/
@[expose] def mkMat (is : List ℕ) (f : ℕ → ℕ → Bool) : List (List Bool) :=
  is.map fun i => is.map fun j => f i j

@[simp] theorem matGet_mkMat {vs : List ℕ} (f : ℕ → ℕ → Bool) {i j : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) :
    matGet (mkMat (idxList vs) f) i j = f i j := by
  have hi' : i < (idxList vs).length := by simpa [length_idxList] using hi
  have hj' : j < (idxList vs).length := by simpa [length_idxList] using hj
  have hi'' : i < (mkMat (idxList vs) f).length := by simpa [mkMat] using hi'
  have hj'' : j < ((idxList vs).map fun k => f i k).length := by simpa using hj'
  rw [matGet, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi'', Option.getD_some]
  simp only [mkMat, List.getElem_map, getElem_idxList]
  rw [List.getElem?_eq_getElem hj'', Option.getD_some]
  simp only [List.getElem_map, getElem_idxList]

theorem length_encList_mkMat {vs : List ℕ} (f : ℕ → ℕ → Bool) :
    (encList encBits (mkMat (idxList vs) f)).length ≤ vs.length * (2 * vs.length + 1) := by
  have hrow : ∀ r ∈ mkMat (idxList vs) f, (encBits r).length ≤ vs.length := by
    intro r hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    simp [encBits, length_idxList]
  calc (encList encBits (mkMat (idxList vs) f)).length
      ≤ (mkMat (idxList vs) f).length * (2 * vs.length + 1) :=
        length_encList_le encBits _ hrow
    _ = vs.length * (2 * vs.length + 1) := by simp [mkMat, length_idxList]

/-- One step of Boolean matrix transitive closure (`M ∨ (M ∘ M)`). -/
@[expose] def tcStep (is : List ℕ) (M : List (List Bool)) : List (List Bool) :=
  mkMat is fun i j => matGet M i j || is.any fun k => matGet M i k && matGet M k j

/-- Iterative transitive closure of a Boolean matrix in `is.length` squaring steps. -/
@[expose] def transClose (is : List ℕ) (M : List (List Bool)) : List (List Bool) :=
  (tcStep is)^[is.length] M

theorem transClose_eq_iterate (is : List ℕ) (M : List (List Bool)) :
    transClose is M = (tcStep is)^[is.length] M := rfl

/-- Reflexive-transitive reachability on `{0, ..., m - 1}` along `true` entries of `M`. -/
@[expose] def MatReach (m : ℕ) (M : List (List Bool)) (i j : ℕ) : Prop :=
  Relation.ReflTransGen (fun a b => a < m ∧ b < m ∧ matGet M a b = true) i j

theorem matGet_tcStep_iter_imp_reach {vs : List ℕ} (M : List (List Bool)) :
    ∀ t i j, i < vs.length → j < vs.length →
      matGet ((tcStep (idxList vs))^[t] M) i j = true → MatReach vs.length M i j := by
  intro t
  induction t with
  | zero =>
    intro i j hi hj h
    exact Relation.ReflTransGen.single ⟨hi, hj, h⟩
  | succ t ih =>
    intro i j hi hj h
    rw [Function.iterate_succ_apply', tcStep, matGet_mkMat _ hi hj, Bool.or_eq_true,
      List.any_eq_true] at h
    rcases h with h1 | ⟨k, hk, hkand⟩
    · exact ih i j hi hj h1
    · rw [mem_idxList_iff] at hk
      rw [Bool.and_eq_true] at hkand
      exact (ih i k hi hk hkand.1).trans (ih k j hk hj hkand.2)

private theorem matGet_tcStep_mono {vs : List ℕ} (M : List (List Bool)) :
    ∀ t i j, i < vs.length → j < vs.length →
      matGet ((tcStep (idxList vs))^[t] M) i j = true →
      matGet ((tcStep (idxList vs))^[t + 1] M) i j = true := by
  intro t i j hi hj h
  rw [Function.iterate_succ_apply', tcStep, matGet_mkMat _ hi hj, h, Bool.true_or]

private theorem matGet_tcStep_le {vs : List ℕ} (M : List (List Bool)) {s t : ℕ} (hst : s ≤ t)
    {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (h : matGet ((tcStep (idxList vs))^[s] M) i j = true) :
    matGet ((tcStep (idxList vs))^[t] M) i j = true := by
  induction hst with
  | refl => exact h
  | step _ ih => exact matGet_tcStep_mono M _ i j hi hj ih

/-- Exact reachability characterization of `transClose` on reflexive Boolean matrices. -/
theorem matGet_transClose_iff {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i j : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) :
    matGet (transClose (idxList vs) M) i j = true ↔ MatReach vs.length M i j := by
  constructor
  · intro h
    exact matGet_tcStep_iter_imp_reach M (idxList vs).length i j hi hj h
  · intro h
    let S (t : ℕ) : Finset (Fin vs.length) :=
      Finset.univ.filter fun k => matGet ((tcStep (idxList vs))^[t] M) i k.1 = true
    have hS_sub : ∀ t, S t ⊆ S (t + 1) := fun t k hk => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact matGet_tcStep_mono M t i k.1 hi k.2 hk
    have hS0 : (⟨i, hi⟩ : Fin vs.length) ∈ S 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl i hi⟩
    have hex_sat : ∃ t < vs.length, S (t + 1) = S t := by
      by_contra hno
      push Not at hno
      have hcard : ∀ t ≤ vs.length, 1 + t ≤ (S t).card := by
        intro t
        induction t with
        | zero => intro _; exact Finset.card_pos.mpr ⟨⟨i, hi⟩, hS0⟩
        | succ t ih =>
          intro ht
          have hlt := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub t, (hno t (by omega)).symm⟩)
          have ih' := ih (by omega)
          omega
      have hbot := hcard vs.length le_rfl
      have htop : (S vs.length).card ≤ vs.length := (Finset.card_le_univ _).trans (by simp)
      omega
    obtain ⟨t, ht, hsat⟩ := hex_sat
    have hreach_St : ∀ {b} (hb : b < vs.length), MatReach vs.length M i b →
        (⟨b, hb⟩ : Fin vs.length) ∈ S t := by
      intro b hb hrb
      induction hrb with
      | refl =>
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact matGet_tcStep_le M (Nat.zero_le t) hi hi (hrefl i hi)
      | @tail b c _ hbc ih =>
        have hbSt := ih hbc.1
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbSt
        have hbc_t := matGet_tcStep_le M (Nat.zero_le t) hbc.1 hbc.2.1 hbc.2.2
        have hic_t1 : matGet ((tcStep (idxList vs))^[t + 1] M) i c = true := by
          rw [Function.iterate_succ_apply', tcStep, matGet_mkMat _ hi hbc.2.1,
            Bool.or_eq_true, List.any_eq_true]
          exact Or.inr ⟨b, mem_idxList_iff.mpr hbc.1, (Bool.and_eq_true _ _).mpr ⟨hbSt, hbc_t⟩⟩
        have hcSt1 : (⟨c, hbc.2.1⟩ : Fin vs.length) ∈ S (t + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hic_t1⟩
        rwa [hsat] at hcSt1
    have hjSt := hreach_St hj h
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjSt
    exact matGet_tcStep_le M (by rw [length_idxList]; omega) hi hj hjSt

theorem matGet_transClose_refl {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i : ℕ} (hi : i < vs.length) :
    matGet (transClose (idxList vs) M) i i = true :=
  (matGet_transClose_iff M hrefl hi hi).mpr Relation.ReflTransGen.refl

theorem matGet_transClose_trans {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i j k : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) (hk : k < vs.length)
    (hij : matGet (transClose (idxList vs) M) i j = true)
    (hjk : matGet (transClose (idxList vs) M) j k = true) :
    matGet (transClose (idxList vs) M) i k = true :=
  (matGet_transClose_iff M hrefl hi hk).mpr
    (((matGet_transClose_iff M hrefl hi hj).mp hij).trans
      ((matGet_transClose_iff M hrefl hj hk).mp hjk))

theorem matGet_transClose_symm {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true)
    (hsymm : ∀ a b, a < vs.length → b < vs.length → matGet M a b = true → matGet M b a = true)
    {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length)
    (hij : matGet (transClose (idxList vs) M) i j = true) :
    matGet (transClose (idxList vs) M) j i = true := by
  have hrev : ∀ {x y : ℕ}, MatReach vs.length M x y → MatReach vs.length M y x := by
    intro x y hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact (Relation.ReflTransGen.single
        ⟨hbc.2.1, hbc.1, hsymm b c hbc.1 hbc.2.1 hbc.2.2⟩).trans ih
  exact (matGet_transClose_iff M hrefl hj hi).mpr
    (hrev ((matGet_transClose_iff M hrefl hi hj).mp hij))

theorem matGet_transClose_of_base {vs : List ℕ} (M : List (List Bool))
    (hrefl : ∀ a < vs.length, matGet M a a = true) {i j : ℕ}
    (hi : i < vs.length) (hj : j < vs.length) (h : matGet M i j = true) :
    matGet (transClose (idxList vs) M) i j = true :=
  (matGet_transClose_iff M hrefl hi hj).mpr (Relation.ReflTransGen.single ⟨hi, hj, h⟩)

/-- The finite set of equivalence classes of a Boolean equivalence matrix on `Fin m`. -/
@[expose] def eqClasses (m : ℕ) (M : List (List Bool)) : Finset (Finset (Fin m)) :=
  Finset.univ.image fun i : Fin m => Finset.univ.filter fun j : Fin m => matGet M i.1 j.1 = true

/-- Strictly coarsening an equivalence relation on `Fin m` strictly decreases its class count. -/
theorem eqClasses_card_lt_of_strict_coarsen {m : ℕ} (M₁ M₂ : List (List Bool))
    (hr1 : ∀ i < m, matGet M₁ i i = true)
    (hs1 : ∀ i j, i < m → j < m → matGet M₁ i j = true → matGet M₁ j i = true)
    (ht1 : ∀ i j k, i < m → j < m → k < m →
      matGet M₁ i j = true → matGet M₁ j k = true → matGet M₁ i k = true)
    (_hr2 : ∀ i < m, matGet M₂ i i = true)
    (hs2 : ∀ i j, i < m → j < m → matGet M₂ i j = true → matGet M₂ j i = true)
    (ht2 : ∀ i j k, i < m → j < m → k < m →
      matGet M₂ i j = true → matGet M₂ j k = true → matGet M₂ i k = true)
    (hsub : ∀ i j, i < m → j < m → matGet M₁ i j = true → matGet M₂ i j = true)
    (hstrict : ∃ i < m, ∃ j < m, matGet M₂ i j = true ∧ matGet M₁ i j = false) :
    (eqClasses m M₂).card < (eqClasses m M₁).card := by
  classical
  have _ := hs1; have _ := ht1
  obtain ⟨i₀, hi₀, j₀, hj₀, h2ij, h1ij⟩ := hstrict
  let cl (M : List (List Bool)) (a : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun b : Fin m => matGet M a.1 b.1 = true
  have hcl2_eq : ∀ a b : Fin m, matGet M₂ a.1 b.1 = true → cl M₂ a = cl M₂ b := by
    intro a b hab
    ext c
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hac => ht2 b.1 a.1 c.1 b.2 a.2 c.2 (hs2 a.1 b.1 a.2 b.2 hab) hac,
      fun hbc => ht2 a.1 b.1 c.1 a.2 b.2 c.2 hab hbc⟩
  have hcl1_ne : cl M₁ ⟨i₀, hi₀⟩ ≠ cl M₁ ⟨j₀, hj₀⟩ := by
    intro heq
    have hj_mem : (⟨j₀, hj₀⟩ : Fin m) ∈ cl M₁ ⟨j₀, hj₀⟩ := by simp [cl, hr1 j₀ hj₀]
    rw [← heq] at hj_mem
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
    exact Bool.false_ne_true (h1ij.symm.trans hj_mem)
  let φ : Finset (Fin m) → Finset (Fin m) := fun C =>
    if h : C.Nonempty then cl M₂ h.choose else ∅
  have hφ_eq : ∀ a : Fin m, φ (cl M₁ a) = cl M₂ a := by
    intro a
    have hne : (cl M₁ a).Nonempty := ⟨a, by simp [cl, hr1 a.1 a.2]⟩
    simp only [φ, hne, ↓reduceDIte]
    have hch := hne.choose_spec
    simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at hch
    exact hcl2_eq hne.choose a (hs2 a.1 _ a.2 hne.choose.2 (hsub a.1 _ a.2 hne.choose.2 hch))
  have hsub_img : eqClasses m M₂ ⊆ ((eqClasses m M₁).erase (cl M₁ ⟨j₀, hj₀⟩)).image φ := by
    intro D hD
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hD
    by_cases hcl_eq : cl M₁ a = cl M₁ ⟨j₀, hj₀⟩
    · refine Finset.mem_image.mpr ⟨cl M₁ ⟨i₀, hi₀⟩,
        Finset.mem_erase.mpr ⟨hcl1_ne, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_⟩
      rw [hφ_eq ⟨i₀, hi₀⟩]
      have ha_in : a ∈ cl M₁ ⟨j₀, hj₀⟩ := by rw [← hcl_eq]; simp [cl, hr1 a.1 a.2]
      simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and] at ha_in
      exact hcl2_eq ⟨i₀, hi₀⟩ a (ht2 i₀ j₀ a.1 hi₀ hj₀ a.2 h2ij (hsub j₀ a.1 hj₀ a.2 ha_in))
    · refine Finset.mem_image.mpr ⟨cl M₁ a,
        Finset.mem_erase.mpr ⟨hcl_eq, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, hφ_eq a⟩
  have hmem_j : cl M₁ ⟨j₀, hj₀⟩ ∈ eqClasses m M₁ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  calc (eqClasses m M₂).card
      ≤ (((eqClasses m M₁).erase (cl M₁ ⟨j₀, hj₀⟩)).image φ).card := Finset.card_le_card hsub_img
    _ ≤ ((eqClasses m M₁).erase (cl M₁ ⟨j₀, hj₀⟩)).card := Finset.card_image_le
    _ < (eqClasses m M₁).card := Finset.card_erase_lt_of_mem hmem_j

/-- Any decreasing endomorphism of indexed masks over `idxList vs` reaches a fixed point in
`vs.length` iterations. -/
theorem decreasing_mask_fixed {vs : List ℕ} (step : List Bool → List Bool) (U : List Bool)
    (hU : ∃ f, U = mkMask (idxList vs) f)
    (hmk : ∀ M, ∃ f, step M = mkMask (idxList vs) f)
    (hdec : ∀ M i, i < vs.length → bitGet (step M) i = true → bitGet M i = true) :
    step (step^[vs.length] U) = step^[vs.length] U := by
  let S (t : ℕ) := step^[t] U
  let setOf (M : List Bool) : Finset (Fin vs.length) :=
    Finset.univ.filter fun a : Fin vs.length => bitGet M a.1 = true
  have hS_mk : ∀ t, ∃ f, S t = mkMask (idxList vs) f := fun t => by
    cases t with
    | zero => exact hU
    | succ t =>
      rw [show S (t + 1) = step (S t) from Function.iterate_succ_apply' _ _ _]; exact hmk _
  have hsub_s : ∀ t, setOf (S (t + 1)) ⊆ setOf (S t) := fun t a ha => by
    simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [show S (t + 1) = step (S t) from Function.iterate_succ_apply' _ _ _] at ha
    exact hdec (S t) a.1 a.2 ha
  by_contra hne
  have hstep_ne : ∀ t ≤ vs.length, S (t + 1) ≠ S t := by
    intro t ht heq
    apply hne
    have hc : ∀ k, S (t + k) = S t := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : S (t + (k + 1)) = step (S (t + k)) := by
          change step^[t + k + 1] U = step (step^[t + k] U)
          exact Function.iterate_succ_apply' _ _ _
        rw [hstep, ih]
        exact (Function.iterate_succ_apply' step t U).symm.trans heq
    have h1 := hc (vs.length - t); have h2 := hc (vs.length - t + 1)
    rw [Nat.add_sub_of_le ht] at h1
    rw [show t + (vs.length - t + 1) = vs.length + 1 by omega] at h2
    exact (show step (S vs.length) = S (vs.length + 1) from
      (Function.iterate_succ_apply' _ _ _).symm).trans (h2.trans h1.symm)
  have hcard : ∀ t ≤ vs.length + 1, (setOf (S t)).card + t ≤ (setOf (S 0)).card := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hne_set : setOf (S (t + 1)) ≠ setOf (S t) := by
        intro heq
        apply hstep_ne t (by omega)
        obtain ⟨f1, hf1⟩ := hS_mk (t + 1)
        obtain ⟨f2, hf2⟩ := hS_mk t
        rw [hf1, hf2]
        refine List.map_congr_left fun a ha => ?_
        rw [mem_idxList_iff] at ha
        have hiff : (⟨a, ha⟩ : Fin vs.length) ∈ setOf (S (t + 1)) ↔
            (⟨a, ha⟩ : Fin vs.length) ∈ setOf (S t) := by rw [heq]
        simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, hf1, hf2,
          bitGet_mkMask _ ha] at hiff
        exact Bool.eq_iff_iff.mpr hiff
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_s t, hne_set⟩)
      have ih' := ih (by omega)
      omega
  have hbot := hcard (vs.length + 1) le_rfl
  have htop : (setOf (S 0)).card ≤ vs.length := (Finset.card_le_univ _).trans (by simp)
  omega

/-- Every finite nonempty directed graph has a vertex in a sink strongly connected component. -/
theorem exists_sink_of_nonempty {vs : List ℕ} {M : List (List Bool)} {U : List Bool}
    (hrefl : ∀ i < vs.length, matGet M i i = true)
    (htrans : ∀ i j k, i < vs.length → j < vs.length → k < vs.length →
      matGet M i j = true → matGet M j k = true → matGet M i k = true)
    (hne : ∃ i < vs.length, bitGet U i = true) :
    ∃ i < vs.length, bitGet U i = true ∧
      ∀ j < vs.length, bitGet U j = true → matGet M i j = true → matGet M j i = true := by
  classical
  let V : Finset (Fin vs.length) := Finset.univ.filter fun i => bitGet U i.1 = true
  have hVne : V.Nonempty := by
    obtain ⟨i, hi, hUi⟩ := hne
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUi⟩⟩
  let outSet (i : Fin vs.length) : Finset (Fin vs.length) :=
    V.filter fun k => matGet M i.1 k.1 = true
  obtain ⟨i, hiV, hmin⟩ := Finset.exists_min_image V (fun x => (outSet x).card) hVne
  refine ⟨i.1, i.2, (Finset.mem_filter.mp hiV).2, fun j hj hUj hij => ?_⟩
  let jF : Fin vs.length := ⟨j, hj⟩
  have hjV : jF ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUj⟩
  have hsub : outSet jF ⊆ outSet i := by
    intro k hk
    obtain ⟨hkV, hjk⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hkV, htrans i.1 j k.1 i.2 hj k.2 hij hjk⟩
  have heq : outSet jF = outSet i := Finset.eq_of_subset_of_card_le hsub (hmin jF hjV)
  have hi_mem : i ∈ outSet i := Finset.mem_filter.mpr ⟨hiV, hrefl i.1 i.2⟩
  rw [← heq] at hi_mem
  exact (Finset.mem_filter.mp hi_mem).2

end IndexedMasksAndMatrices

section PolyTimeMatrixPrimitives

theorem computableInPolyTime_allConst {γ : Type} {ι : Type*} {encIn : γ ↪ List Bool}
    (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.all (f x)) encIn encBool := by
  induction l with
  | nil => exact ComputableInPolyTime.const true
  | cons a l ih =>
    have ha := hf a List.mem_cons_self
    have hl := ih fun i hi => hf i (List.mem_cons_of_mem a hi)
    exact (ha.bool_and' hl).of_enc_eq fun _ => rfl

theorem computableInPolyTime_idxList {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} (hvs : ComputableInPolyTime vs encIn (encList encNat)) :
    ComputableInPolyTime (fun x => idxList (vs x)) encIn (encList encUnary) :=
  ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encNat).comp hvs)
    ((ComputableInPolyTime.snd encNat encUnary).comp
      (ComputableInPolyTime.snd encIn (encPair encNat encUnary)))

theorem computableInPolyTime_bitGet {γ : Type} {encIn : γ ↪ List Bool}
    {U : γ → List Bool} {i : γ → ℕ}
    (hU : ComputableInPolyTime U encIn encBits) (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => bitGet (U x) (i x)) encIn encBool :=
  ComputableInPolyTime.bitsGetDWithInput hU hi false

theorem computableInPolyTime_matGet {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List (List Bool)} {i j : γ → ℕ}
    (hM : ComputableInPolyTime M encIn (encList encBits))
    (hi : ComputableInPolyTime i encIn encUnary) (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => matGet (M x) (i x) (j x)) encIn encBool :=
  ComputableInPolyTime.bitsGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hM hi []) hj false

theorem computableInPolyTime_mkMask {γ : Type} {encIn : γ ↪ List Bool}
    {is : γ → List ℕ} {f : γ → ℕ → Bool}
    (his : ComputableInPolyTime is encIn (encList encUnary))
    (hf : ComputableInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => mkMask (is x) (f x)) encIn encBits :=
  (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.mapWithInput his hf)

theorem computableInPolyTime_mkMat {γ : Type} {encIn : γ ↪ List Bool}
    {is : γ → List ℕ} {f : γ → ℕ → ℕ → Bool}
    (his : ComputableInPolyTime is encIn (encList encUnary))
    (hf : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => f p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x => mkMat (is x) (f x)) encIn (encList encBits) := by
  refine ComputableInPolyTime.mapWithInput his ?_
  exact computableInPolyTime_mkMask (his.comp (ComputableInPolyTime.fst encIn encUnary)) hf

theorem computableInPolyTime_tcStep :
    ComputableInPolyTime
      (fun p : List ℕ × List (List Bool) => tcStep p.1 p.2)
      (encPair (encList encUnary) (encList encBits)) (encList encBits) := by
  let encP := encPair (encList encUnary) (encList encBits)
  have his := ComputableInPolyTime.fst (encList encUnary) (encList encBits)
  have hM := ComputableInPolyTime.snd (encList encUnary) (encList encBits)
  refine computableInPolyTime_mkMat his ?_
  let encPI := encPair encP encUnary
  let encPIJ := encPair encPI encUnary
  have hp := (ComputableInPolyTime.fst encP encUnary).comp (ComputableInPolyTime.fst encPI encUnary)
  have hi := (ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encPI encUnary)
  have hj := ComputableInPolyTime.snd encPI encUnary
  have hbase := computableInPolyTime_matGet (hM.comp hp) hi hj
  have hany : ComputableInPolyTime
      (fun q : ((List ℕ × List (List Bool)) × ℕ) × ℕ =>
        q.1.1.1.any fun k => matGet q.1.1.2 q.1.2 k && matGet q.1.1.2 k q.2) encPIJ encBool := by
    refine ComputableInPolyTime.anyWithInput (his.comp hp) ?_
    have hq := ComputableInPolyTime.fst encPIJ encUnary
    have hk := ComputableInPolyTime.snd encPIJ encUnary
    have hMk := (hM.comp hp).comp hq
    exact (computableInPolyTime_matGet hMk (hi.comp hq) hk).bool_and'
      (computableInPolyTime_matGet hMk hk (hj.comp hq))
  exact hbase.bool_or' hany

theorem computableInPolyTime_transClose {γ : Type} {encIn : γ ↪ List Bool}
    {vs : γ → List ℕ} {M : γ → List (List Bool)}
    (hvs : ComputableInPolyTime vs encIn (encList encNat))
    (hM : ComputableInPolyTime M encIn (encList encBits))
    (hbound : PolyBounded (fun x => (encIn x).length) fun x => (vs x).length) :
    ComputableInPolyTime (fun x => transClose (idxList (vs x)) (M x)) encIn (encList encBits) := by
  have his := computableInPolyTime_idxList hvs
  have hcnt : ComputableInPolyTime (fun x => (idxList (vs x)).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp his
  have hgrowth : PolyBounded (fun x => (encIn x).length)
      fun x => (vs x).length * (2 * (vs x).length + 1) :=
    hbound.mul ((PolyBounded.const 2).mul hbound |>.add (PolyBounded.const 1))
  exact ComputableInPolyTime.iterateWith_of_bounded_growth his hcnt hM
    computableInPolyTime_tcStep hgrowth fun x S => by
      have h1 := length_encList_mkMat (vs := vs x)
        (fun i j => matGet S i j || (idxList (vs x)).any fun k => matGet S i k && matGet S k j)
      change (encList encBits (tcStep (idxList (vs x)) S)).length ≤ _
      exact h1.trans (Nat.le_add_left _ _)

theorem computableInPolyTime_bitsAnyId {γ : Type} {encIn : γ ↪ List Bool}
    {M : γ → List Bool} (hM : ComputableInPolyTime M encIn encBits) :
    ComputableInPolyTime (fun x => (M x).any id) encIn encBool :=
  ComputableInPolyTime.anyWithInput ((bits_encList_polyTime encBool).1.comp hM)
    (ComputableInPolyTime.snd encIn encBool)

end PolyTimeMatrixPrimitives

end PaperLib.CSP
