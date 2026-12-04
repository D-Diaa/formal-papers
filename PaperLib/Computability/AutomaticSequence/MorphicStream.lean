/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.Basic
public import PaperLib.Computability.AutomaticSequence.MorphicWord
public import PaperLib.Computability.Weihrauch.Reduction

import PaperLib.Computability.Weihrauch.Admissibility
import PaperLib.Computability.Weihrauch.Multifunction
import PaperLib.Computability.Weihrauch.Problem.Basic
import PaperLib.Computability.Weihrauch.Problem.Defs
import PaperLib.Computability.Weihrauch.Representation
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Range
import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Computability.Partrec.List

/-!
# Morphic Stream Transducers, Continuity, and Weihrauch Realizability

This module develops the topological, Weihrauch-theoretic, and recursion-theoretic properties of
non-erasing word morphisms acting on infinite sequences (`Computability.WordMorphism.mapSeq`),
including functoriality under composition and iteration, prefix-cylinder non-expansiveness,
continuity on discrete alphabets, continuous realizability and strong Weihrauch reducibility to
`Weihrauch.Problem.idBaire`, parallel Cantor-paired morphic stream transducers, preservation of
computability and primitive recursiveness, and the Baire-space Thue–Morse morphism under standard
Lean axioms.

## Main declarations

* **Functoriality and topological continuity**:
  `wordMorphism_mapSeq_comp`, `wordMorphism_mapSeq_pow`,
  `wordMorphism_mapSeq_eq_of_eq_on_prefix`, `wordMorphism_mapSeq_eq_on_prefix`,
  `wordMorphism_mapSeq_mapsTo_cylinder`, `wordMorphism_mapSeq_comp_mapsTo_cylinder`, and
  `continuous_wordMorphism_mapSeq`.
* **Weihrauch realizability, parallel transducers, and computability**:
  `wordMorphismBaireProblem`, `wordMorphism_baireStream_isContinuousRealizer`,
  `wordMorphism_baireStream_isContinuouslyRealizable`,
  `wordMorphismBaireProblem_isContinuouslyRealizable`,
  `wordMorphismBaireProblem_strongWeihrauchLe_idBaire`,
  `wordMorphismBaireProblem_weihrauchLe_idBaire`,
  `not_lpo_weihrauchLe_wordMorphismBaireProblem`, `pairMorphismStream`,
  `pairMorphismStream_comp`, `pairMorphismStream_pow`, `continuous_pairMorphismStream`,
  `pairMorphismStream_isContinuouslyRealizable`,
  `pairMorphismStream_problem_strongWeihrauchLe_idBaire`, `computable_wordMorphism_mapSeq`,
  `primrec_wordMorphism_mapSeq`, `thueMorseBaireMorphism`, `fixedPoint_thueMorseBaireMorphism`,
  and `exists_wordMorphism_baireStream_separation`.
-/

public section

universe u

namespace PaperLib.Computability.AutomaticSequence

open _root_.Computability
open Weihrauch

/-! ### 1. Functoriality, Prefix-Cylinder Non-Expansiveness, and Discrete Continuity -/

section MorphicFunctoriality

variable {α : Type u}

/-- Action of non-erasing word morphisms on infinite sequences is functorial under composition. -/
theorem wordMorphism_mapSeq_comp {ψ φ : WordMorphism α} (hψ : ψ.IsNonErasing)
    (hφ : φ.IsNonErasing) (b : ℕ → α) :
    (ψ.comp φ).mapSeq (hψ.comp hφ) b = ψ.mapSeq hψ (φ.mapSeq hφ b) := by
  funext n
  rw [WordMorphism.mapSeq_def]
  have hcomp :
      (ψ.comp φ).expandWord ((List.range (n + 1)).map b) =
        ψ.expandWord (φ.expandWord ((List.range (n + 1)).map b)) :=
    WordMorphism.expandWord_comp ψ φ _
  set M := (φ.expandWord ((List.range (n + 1)).map b)).length
  have hM : (List.range M).map (φ.mapSeq hφ b) = φ.expandWord ((List.range (n + 1)).map b) :=
    hφ.map_range_mapSeq_expandWord b (n + 1)
  have hlenM : n + 1 ≤ M := by
    simpa [M] using hφ.length_expandWord_ge ((List.range (n + 1)).map b)
  have hlenψ : n < (ψ.expandWord ((List.range M).map (φ.mapSeq hφ b))).length := by
    have h1 := hψ.length_expandWord_ge ((List.range M).map (φ.mapSeq hφ b))
    simp only [List.length_map, List.length_range] at h1
    omega
  have heq :
      (ψ.comp φ).expandWord ((List.range (n + 1)).map b) =
        ψ.expandWord ((List.range M).map (φ.mapSeq hφ b)) := by
    rw [hcomp, hM]
  have hget :
      ((ψ.comp φ).expandWord ((List.range (n + 1)).map b))[n]'(by rw [heq]; exact hlenψ) =
        (ψ.expandWord ((List.range M).map (φ.mapSeq hφ b)))[n]'hlenψ := by
    congr 1
  exact hget.trans (hψ.getElem_expandWord_map_range (φ.mapSeq hφ b) M hlenψ)

private lemma mapSeq_congr {α : Type u} {φ₁ φ₂ : WordMorphism α} (h : φ₁ = φ₂)
    (h₁ : φ₁.IsNonErasing) (h₂ : φ₂.IsNonErasing) (b : ℕ → α) :
    φ₁.mapSeq h₁ b = φ₂.mapSeq h₂ b := by
  subst h; rfl

/-- Iterating a non-erasing word morphism `m` times coincides with iterating `mapSeq` `m` times. -/
theorem wordMorphism_mapSeq_pow {φ : WordMorphism α} (hφ : φ.IsNonErasing) (m : ℕ) (b : ℕ → α) :
    (φ.pow m).mapSeq (hφ.pow m) b = (φ.mapSeq hφ)^[m] b := by
  induction m generalizing b with
  | zero =>
    rw [mapSeq_congr (WordMorphism.pow_zero φ) (hφ.pow 0) WordMorphism.isNonErasing_id b]
    exact WordMorphism.mapSeq_id b
  | succ m ih =>
    rw [mapSeq_congr (WordMorphism.pow_succ φ m) (hφ.pow (m + 1)) (hφ.comp (hφ.pow m)) b,
      wordMorphism_mapSeq_comp hφ (hφ.pow m), ih, Function.iterate_succ_apply']

/-- Output position `n` of `φ.mapSeq hne b` depends only on the input prefix `b 0, ..., b n`. -/
theorem wordMorphism_mapSeq_eq_of_eq_on_prefix {φ : WordMorphism α} (hne : φ.IsNonErasing)
    {b₁ b₂ : ℕ → α} {n : ℕ} (h : ∀ k ≤ n, b₁ k = b₂ k) :
    φ.mapSeq hne b₁ n = φ.mapSeq hne b₂ n := by
  rw [WordMorphism.mapSeq_def, WordMorphism.mapSeq_def]
  have hmap : (List.range (n + 1)).map b₁ = (List.range (n + 1)).map b₂ := by
    refine List.map_congr_left fun k hk ↦ ?_
    rw [List.mem_range] at hk
    exact h k (Nat.lt_succ_iff.mp hk)
  congr 1
  rw [hmap]

/-- Agreement of two input sequences on all indices `< n` is preserved by `φ.mapSeq hne`. -/
theorem wordMorphism_mapSeq_eq_on_prefix {φ : WordMorphism α} (hne : φ.IsNonErasing)
    {b₁ b₂ : ℕ → α} {n : ℕ} (h : ∀ k < n, b₁ k = b₂ k) :
    ∀ k < n, φ.mapSeq hne b₁ k = φ.mapSeq hne b₂ k :=
  fun k hk ↦ wordMorphism_mapSeq_eq_of_eq_on_prefix hne (n := k)
    fun j hj ↦ h j (lt_of_le_of_lt hj hk)

/-- Non-erasing word morphisms are non-expansive on Baire prefix cylinders `PiNat.cylinder`. -/
theorem wordMorphism_mapSeq_mapsTo_cylinder {φ : WordMorphism ℕ} (hne : φ.IsNonErasing)
    (b : ℕ → ℕ) (n : ℕ) :
    Set.MapsTo (φ.mapSeq hne) (PiNat.cylinder b n) (PiNat.cylinder (φ.mapSeq hne b) n) :=
  fun _ hv ↦ wordMorphism_mapSeq_eq_on_prefix hne hv

/-- Composition of non-erasing word morphisms maps Baire prefix cylinders into the composed
image cylinder. -/
theorem wordMorphism_mapSeq_comp_mapsTo_cylinder {ψ φ : WordMorphism ℕ} (hψ : ψ.IsNonErasing)
    (hφ : φ.IsNonErasing) (b : ℕ → ℕ) (n : ℕ) :
    Set.MapsTo ((ψ.comp φ).mapSeq (hψ.comp hφ)) (PiNat.cylinder b n)
      (PiNat.cylinder (ψ.mapSeq hψ (φ.mapSeq hφ b)) n) := by
  intro c hc
  rw [wordMorphism_mapSeq_comp hψ hφ c]
  exact wordMorphism_mapSeq_mapsTo_cylinder hψ (φ.mapSeq hφ b) n
    (wordMorphism_mapSeq_mapsTo_cylinder hφ b n hc)

/-- Every non-erasing word morphism induces a continuous stream map on `ℕ → α` for any discrete
alphabet `α`. -/
theorem continuous_wordMorphism_mapSeq [TopologicalSpace α] [DiscreteTopology α]
    {φ : WordMorphism α} (hne : φ.IsNonErasing) :
    Continuous (φ.mapSeq hne) := by
  refine continuous_pi fun n ↦ ?_
  rw [continuous_discrete_rng]
  intro y
  rw [isOpen_pi_iff]
  intro b hb
  refine ⟨Finset.range (n + 1), fun k ↦ {b k}, fun k _ ↦ ⟨isOpen_discrete _, rfl⟩, ?_⟩
  intro c hc
  change φ.mapSeq hne c n = y
  have hpref : ∀ k ≤ n, c k = b k := fun k hk ↦
    Set.mem_singleton_iff.mp (hc k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [wordMorphism_mapSeq_eq_of_eq_on_prefix hne hpref]
  exact hb

end MorphicFunctoriality

/-! ### 2. Weihrauch Continuity, Parallel Morphic Transducers, and Thue–Morse Lift -/

section WeihrauchMorphicStreams

/-- The Weihrauch computational problem on Baire space associated with a non-erasing word morphism
`φ : WordMorphism ℕ`. -/
def wordMorphismBaireProblem (φ : WordMorphism ℕ) (hne : φ.IsNonErasing) :
    Problem (ℕ → ℕ) (ℕ → ℕ) :=
  Problem.ofFun Representation.idBaire Representation.idBaire (φ.mapSeq hne)

/-- Definitional unfolding of `wordMorphismBaireProblem`. -/
theorem wordMorphismBaireProblem_def (φ : WordMorphism ℕ) (hne : φ.IsNonErasing) :
    wordMorphismBaireProblem φ hne =
      Problem.ofFun Representation.idBaire Representation.idBaire (φ.mapSeq hne) := by rfl

/-- The domain of `wordMorphismBaireProblem φ hne` is all of Baire space. -/
theorem wordMorphismBaireProblem_dom (φ : WordMorphism ℕ) (hne : φ.IsNonErasing) :
    (wordMorphismBaireProblem φ hne).dom = Set.univ :=
  Problem.ofFun_dom _ _ _

/-- The realizer domain of `wordMorphismBaireProblem φ hne` is all of Baire space. -/
@[simp]
theorem wordMorphismBaireProblem_realizerDom (φ : WordMorphism ℕ) (hne : φ.IsNonErasing) :
    (wordMorphismBaireProblem φ hne).realizerDom = Set.univ := by
  rw [wordMorphismBaireProblem_def, Problem.realizerDom_ofFun, Representation.idBaire_dom]

/-- Every non-erasing word morphism on `ℕ` is its own continuous realizer relative to
`Weihrauch.Representation.idBaire`. -/
theorem wordMorphism_baireStream_isContinuousRealizer {φ : WordMorphism ℕ} (hne : φ.IsNonErasing) :
    (Multifunction.ofFun (φ.mapSeq hne)).IsContinuousRealizer
      Representation.idBaire Representation.idBaire (φ.mapSeq hne) := by
  rw [Multifunction.isContinuousRealizer_iff]
  refine ⟨(continuous_wordMorphism_mapSeq hne).continuousOn, ?_⟩
  rw [Multifunction.isRealizer_ofFun_iff]
  intro u x hux
  rw [Representation.isName_idBaire_iff] at hux ⊢
  rw [hux]

/-- Every non-erasing word morphism on `ℕ` induces a continuously realizable Weihrauch stream
multifunction relative to `Weihrauch.Representation.idBaire`. -/
theorem wordMorphism_baireStream_isContinuouslyRealizable {φ : WordMorphism ℕ}
    (hne : φ.IsNonErasing) :
    (Multifunction.ofFun (φ.mapSeq hne)).IsContinuouslyRealizable
      Representation.idBaire Representation.idBaire :=
  ⟨φ.mapSeq hne, wordMorphism_baireStream_isContinuousRealizer hne⟩

/-- The bundled Weihrauch problem `wordMorphismBaireProblem φ hne` is continuously realizable. -/
theorem wordMorphismBaireProblem_isContinuouslyRealizable {φ : WordMorphism ℕ}
    (hne : φ.IsNonErasing) :
    (wordMorphismBaireProblem φ hne).IsContinuouslyRealizable := by
  rw [Problem.isContinuouslyRealizable_iff]
  exact wordMorphism_baireStream_isContinuouslyRealizable hne

/-- Every non-erasing word morphism stream problem is strongly Weihrauch reducible to
`Weihrauch.Problem.idBaire`. -/
theorem wordMorphismBaireProblem_strongWeihrauchLe_idBaire {φ : WordMorphism ℕ}
    (hne : φ.IsNonErasing) :
    (wordMorphismBaireProblem φ hne).StrongWeihrauchLe Problem.idBaire := by
  rw [Problem.strongWeihrauchLe_iff]
  refine ⟨φ.mapSeq hne, _root_.id, (continuous_wordMorphism_mapSeq hne).continuousOn,
    fun u _ ↦ by simp [Problem.idBaire_def], continuous_id.continuousOn, ?_⟩
  intro u x z v w hux _ hKz hvw hmem
  simp only [wordMorphismBaireProblem_def, Problem.ofFun_ρX, Problem.ofFun_ρY,
    Problem.ofFun_toMultifunction, Representation.isName_idBaire_iff,
    Multifunction.mem_ofFun_iff] at hux ⊢
  simp only [Problem.idBaire_def, Problem.id_ρX, Problem.id_ρY, Problem.id_toMultifunction,
    Representation.isName_idBaire_iff, Multifunction.mem_id_iff] at hKz hvw hmem
  subst hux; subst hKz; subst hvw; subst hmem
  exact ⟨φ.mapSeq hne u, rfl, rfl⟩

/-- Every non-erasing word morphism stream problem is Weihrauch reducible to
`Weihrauch.Problem.idBaire`. -/
theorem wordMorphismBaireProblem_weihrauchLe_idBaire {φ : WordMorphism ℕ}
    (hne : φ.IsNonErasing) :
    (wordMorphismBaireProblem φ hne).WeihrauchLe Problem.idBaire :=
  (wordMorphismBaireProblem_strongWeihrauchLe_idBaire hne).weihrauchLe

/-- Parallel Cantor-paired morphic stream transducer applying `Φ i` independently to the `i`-th
`Weihrauch.unpairSeq` slice and reassembling via `Weihrauch.pairSeq`. -/
def pairMorphismStream (Φ : ℕ → WordMorphism ℕ) (hΦ : ∀ i, (Φ i).IsNonErasing)
    (w : ℕ → ℕ) : ℕ → ℕ :=
  pairSeq fun i ↦ (Φ i).mapSeq (hΦ i) (unpairSeq w i)

/-- Definitional unfolding of `pairMorphismStream`. -/
theorem pairMorphismStream_def (Φ : ℕ → WordMorphism ℕ) (hΦ : ∀ i, (Φ i).IsNonErasing) :
    pairMorphismStream Φ hΦ =
      fun w ↦ pairSeq fun i ↦ (Φ i).mapSeq (hΦ i) (unpairSeq w i) := by
  rfl

/-- Extracting the `i`-th slice of `pairMorphismStream Φ hΦ w` yields `(Φ i).mapSeq` on the `i`-th
slice of `w`. -/
@[simp, grind =]
theorem unpairSeq_pairMorphismStream (Φ : ℕ → WordMorphism ℕ) (hΦ : ∀ i, (Φ i).IsNonErasing)
    (w : ℕ → ℕ) (i : ℕ) :
    unpairSeq (pairMorphismStream Φ hΦ w) i = (Φ i).mapSeq (hΦ i) (unpairSeq w i) := by
  simp [pairMorphismStream_def]

/-- Evaluating `pairMorphismStream` on a Cantor-paired family `pairSeq f` applies each `Φ i`
coordinatewise. -/
@[simp, grind =]
theorem pairMorphismStream_pairSeq (Φ : ℕ → WordMorphism ℕ) (hΦ : ∀ i, (Φ i).IsNonErasing)
    (f : ℕ → ℕ → ℕ) :
    pairMorphismStream Φ hΦ (pairSeq f) = pairSeq fun i ↦ (Φ i).mapSeq (hΦ i) (f i) := by
  simp [pairMorphismStream_def]

/-- The constant identity family acts as the identity on Baire space under `pairMorphismStream`. -/
@[simp]
theorem pairMorphismStream_id (w : ℕ → ℕ) :
    pairMorphismStream (fun _ ↦ WordMorphism.id) (fun _ ↦ WordMorphism.isNonErasing_id) w = w := by
  simp [pairMorphismStream_def]

/-- Parallel morphic stream transducers compose coordinatewise. -/
theorem pairMorphismStream_comp (Ψ Φ : ℕ → WordMorphism ℕ) (hΨ : ∀ i, (Ψ i).IsNonErasing)
    (hΦ : ∀ i, (Φ i).IsNonErasing) (w : ℕ → ℕ) :
    pairMorphismStream (fun i ↦ (Ψ i).comp (Φ i)) (fun i ↦ (hΨ i).comp (hΦ i)) w =
      pairMorphismStream Ψ hΨ (pairMorphismStream Φ hΦ w) := by
  rw [pairMorphismStream_def, pairMorphismStream_def, pairMorphismStream_def]
  dsimp only
  congr 1
  funext i
  rw [unpairSeq_pairSeq, wordMorphism_mapSeq_comp]

/-- Iterating each coordinate morphism `m` times equals iterating `pairMorphismStream` `m` times. -/
theorem pairMorphismStream_pow (Φ : ℕ → WordMorphism ℕ) (hΦ : ∀ i, (Φ i).IsNonErasing)
    (m : ℕ) (w : ℕ → ℕ) :
    pairMorphismStream (fun i ↦ (Φ i).pow m) (fun i ↦ (hΦ i).pow m) w =
      (pairMorphismStream Φ hΦ)^[m] w := by
  induction m generalizing w with
  | zero =>
    have h0 : pairMorphismStream (fun i ↦ (Φ i).pow 0) (fun i ↦ (hΦ i).pow 0) w =
        pairMorphismStream (fun _ ↦ WordMorphism.id)
          (fun _ ↦ WordMorphism.isNonErasing_id) w := by
      simp only [pairMorphismStream_def]
      congr 1
      funext i
      exact mapSeq_congr (WordMorphism.pow_zero (Φ i)) ((hΦ i).pow 0)
        WordMorphism.isNonErasing_id (unpairSeq w i)
    rw [h0, pairMorphismStream_id]
    rfl
  | succ m ih =>
    have hstep :
        pairMorphismStream (fun i ↦ (Φ i).pow (m + 1)) (fun i ↦ (hΦ i).pow (m + 1)) w =
          pairMorphismStream (fun i ↦ (Φ i).comp ((Φ i).pow m))
            (fun i ↦ (hΦ i).comp ((hΦ i).pow m)) w := by
      simp only [pairMorphismStream_def]
      congr 1
      funext i
      exact mapSeq_congr (WordMorphism.pow_succ (Φ i) m) ((hΦ i).pow (m + 1))
        ((hΦ i).comp ((hΦ i).pow m)) (unpairSeq w i)
    rw [hstep, pairMorphismStream_comp Φ (fun i ↦ (Φ i).pow m) hΦ (fun i ↦ (hΦ i).pow m),
      ih, Function.iterate_succ_apply']

/-- Every parallel morphic stream transducer `pairMorphismStream Φ hΦ` is continuous on Baire
space. -/
theorem continuous_pairMorphismStream (Φ : ℕ → WordMorphism ℕ) (hΦ : ∀ i, (Φ i).IsNonErasing) :
    Continuous (pairMorphismStream Φ hΦ) := by
  rw [pairMorphismStream_def]
  refine continuous_pairSeq.comp (continuous_pi fun i ↦ ?_)
  exact (continuous_wordMorphism_mapSeq (hΦ i)).comp
    ((continuous_apply i).comp continuous_unpairSeq)

/-- Every parallel morphic stream transducer is continuously realizable relative to
`Weihrauch.Representation.idBaire`. -/
theorem pairMorphismStream_isContinuouslyRealizable (Φ : ℕ → WordMorphism ℕ)
    (hΦ : ∀ i, (Φ i).IsNonErasing) :
    (Multifunction.ofFun (pairMorphismStream Φ hΦ)).IsContinuouslyRealizable
      Representation.idBaire Representation.idBaire := by
  refine ⟨pairMorphismStream Φ hΦ, ?_⟩
  rw [Multifunction.isContinuousRealizer_iff]
  refine ⟨(continuous_pairMorphismStream Φ hΦ).continuousOn, ?_⟩
  rw [Multifunction.isRealizer_ofFun_iff]
  intro u x hux
  rw [Representation.isName_idBaire_iff] at hux ⊢
  rw [hux]

/-- The bundled Weihrauch problem of `pairMorphismStream Φ hΦ` is strongly Weihrauch reducible to
`Weihrauch.Problem.idBaire`. -/
theorem pairMorphismStream_problem_strongWeihrauchLe_idBaire (Φ : ℕ → WordMorphism ℕ)
    (hΦ : ∀ i, (Φ i).IsNonErasing) :
    (Problem.ofFun Representation.idBaire Representation.idBaire
      (pairMorphismStream Φ hΦ)).StrongWeihrauchLe Problem.idBaire := by
  rw [Problem.strongWeihrauchLe_iff]
  refine ⟨pairMorphismStream Φ hΦ, _root_.id, (continuous_pairMorphismStream Φ hΦ).continuousOn,
    fun u _ ↦ by simp [Problem.idBaire_def], continuous_id.continuousOn, ?_⟩
  intro u x z v w hux _ hKz hvw hmem
  simp only [Problem.ofFun_ρX, Problem.ofFun_ρY, Problem.ofFun_toMultifunction,
    Representation.isName_idBaire_iff, Multifunction.mem_ofFun_iff] at hux ⊢
  simp only [Problem.idBaire_def, Problem.id_ρX, Problem.id_ρY, Problem.id_toMultifunction,
    Representation.isName_idBaire_iff, Multifunction.mem_id_iff] at hKz hvw hmem
  subst hux; subst hKz; subst hvw; subst hmem
  exact ⟨pairMorphismStream Φ hΦ u, rfl, rfl⟩

/-- Non-erasing computable word morphisms preserve computability of infinite sequences over any
`Primcodable` alphabet. -/
theorem computable_wordMorphism_mapSeq {α : Type*} [Primcodable α] {φ : WordMorphism α}
    (hne : φ.IsNonErasing) (hφ : Computable φ.letterImage) {b : ℕ → α} (hb : Computable b) :
    Computable (φ.mapSeq hne b) := by
  have hprefix : Computable fun n : ℕ ↦ (List.range (n + 1)).map b :=
    Computable.list_map (Primrec.list_range.comp Primrec.succ).to_comp (hb.comp Computable.snd)
  have hexp : Computable fun n : ℕ ↦ φ.expandWord ((List.range (n + 1)).map b) := by
    simpa [WordMorphism.expandWord_def] using
      Computable.list_flatMap (g := fun _ a ↦ φ.letterImage a) hprefix (hφ.comp Computable.snd)
  have hopt : Computable fun n : ℕ ↦ (φ.expandWord ((List.range (n + 1)).map b))[n]? :=
    Computable.list_getElem?.comp hexp Computable.id
  have hgetD : Computable fun n : ℕ ↦
      ((φ.expandWord ((List.range (n + 1)).map b))[n]?).getD (b 0) :=
    (Primrec.option_getD.comp Primrec.id (Primrec.const (b 0))).to_comp.comp hopt
  refine hgetD.of_eq fun n ↦ ?_
  have hlen : n < (φ.expandWord ((List.range (n + 1)).map b)).length := by
    have h1 := hne.length_expandWord_ge ((List.range (n + 1)).map b)
    simp only [List.length_map, List.length_range] at h1
    omega
  rw [List.getElem?_eq_getElem hlen, Option.getD_some, WordMorphism.mapSeq_def]

/-- Non-erasing primitive recursive word morphisms preserve primitive recursiveness of infinite
sequences over any `Primcodable` alphabet. -/
theorem primrec_wordMorphism_mapSeq {α : Type*} [Primcodable α] {φ : WordMorphism α}
    (hne : φ.IsNonErasing) (hφ : Primrec φ.letterImage) {b : ℕ → α} (hb : Primrec b) :
    Primrec (φ.mapSeq hne b) := by
  have hprefix : Primrec fun n : ℕ ↦ (List.range (n + 1)).map b :=
    Primrec.list_map (Primrec.list_range.comp Primrec.succ) (hb.comp Primrec.snd)
  have hexp : Primrec fun n : ℕ ↦ φ.expandWord ((List.range (n + 1)).map b) := by
    simpa [WordMorphism.expandWord_def] using
      Primrec.list_flatMap (g := fun _ a ↦ φ.letterImage a) hprefix (hφ.comp Primrec.snd)
  have hopt : Primrec fun n : ℕ ↦ (φ.expandWord ((List.range (n + 1)).map b))[n]? :=
    Primrec.list_getElem?.comp hexp Primrec.id
  have hgetD : Primrec fun n : ℕ ↦
      ((φ.expandWord ((List.range (n + 1)).map b))[n]?).getD (b 0) :=
    (Primrec.option_getD.comp Primrec.id (Primrec.const (b 0))).comp hopt
  refine hgetD.of_eq fun n ↦ ?_
  have hlen : n < (φ.expandWord ((List.range (n + 1)).map b)).length := by
    have h1 := hne.length_expandWord_ge ((List.range (n + 1)).map b)
    simp only [List.length_map, List.length_range] at h1
    omega
  rw [List.getElem?_eq_getElem hlen, Option.getD_some, WordMorphism.mapSeq_def]

/-- Lift of the binary Thue–Morse substitution `0 ↦ 01`, `1 ↦ 10` to Baire alphabet `ℕ`. -/
def thueMorseBaireMorphism : WordMorphism ℕ :=
  ⟨fun a ↦ if a = 0 then [0, 1] else [1, 0]⟩

/-- Definitional unfolding of `thueMorseBaireMorphism`. -/
theorem thueMorseBaireMorphism_def :
    thueMorseBaireMorphism = ⟨fun a ↦ if a = 0 then [0, 1] else [1, 0]⟩ := by rfl

/-- Evaluation of `thueMorseBaireMorphism.letterImage` at a natural number `a`. -/
@[simp, grind =]
theorem thueMorseBaireMorphism_letterImage (a : ℕ) :
    thueMorseBaireMorphism.letterImage a = if a = 0 then [0, 1] else [1, 0] := by rfl

/-- `thueMorseBaireMorphism` is `2`-uniform. -/
theorem isUniform_thueMorseBaireMorphism : thueMorseBaireMorphism.IsUniform 2 := by
  rw [WordMorphism.isUniform_iff]
  intro a
  by_cases ha : a = 0 <;> simp [ha]

/-- `thueMorseBaireMorphism` is non-erasing. -/
theorem isNonErasing_thueMorseBaireMorphism : thueMorseBaireMorphism.IsNonErasing :=
  isUniform_thueMorseBaireMorphism.isNonErasing (by decide)

/-- `thueMorseBaireMorphism` is prolongable at `0`. -/
theorem isProlongable_thueMorseBaireMorphism : thueMorseBaireMorphism.IsProlongable 0 := by
  rw [WordMorphism.isProlongable_iff]
  exact ⟨isNonErasing_thueMorseBaireMorphism, [1], by decide, by simp⟩

/-- `thueMorseBaireMorphism.letterImage` is primitive recursive. -/
theorem primrec_thueMorseBaireMorphism : Primrec thueMorseBaireMorphism.letterImage := by
  have hdec : PrimrecPred (fun a : ℕ ↦ a = 0) := Primrec.eq.comp Primrec.id (Primrec.const 0)
  simpa [thueMorseBaireMorphism_def] using
    Primrec.ite hdec (Primrec.const ([0, 1] : List ℕ)) (Primrec.const ([1, 0] : List ℕ))

/-- `thueMorseBaireMorphism.letterImage` is computable. -/
theorem computable_thueMorseBaireMorphism : Computable thueMorseBaireMorphism.letterImage :=
  primrec_thueMorseBaireMorphism.to_comp

private lemma expandWord_thueMorseBaire_range (N : ℕ) :
    thueMorseBaireMorphism.expandWord
        ((List.range N).map (fun n ↦ if TauCeti.thueMorse n then 1 else 0)) =
      (List.range (2 * N)).map (fun n ↦ if TauCeti.thueMorse n then 1 else 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hrange1 : List.range (N + 1) = List.range N ++ [N] := List.range_succ
    have hrange2 : List.range (2 * (N + 1)) = List.range (2 * N) ++ [2 * N, 2 * N + 1] := by
      rw [Nat.mul_add, Nat.mul_one, List.range_succ, List.range_succ, List.append_assoc]
      rfl
    rw [hrange1, List.map_append, WordMorphism.expandWord_append, ih, hrange2, List.map_append]
    congr 1
    simp only [List.map_cons, List.map_nil, WordMorphism.expandWord_singleton,
      thueMorseBaireMorphism_letterImage, TauCeti.thueMorse_two_mul,
      TauCeti.thueMorse_two_mul_add_one]
    cases h : TauCeti.thueMorse N <;> simp

/-- The fixed point of `thueMorseBaireMorphism` at `0` is the `{0, 1}`-valued Baire lift of
the binary Thue–Morse sequence. -/
theorem fixedPoint_thueMorseBaireMorphism :
    thueMorseBaireMorphism.fixedPoint isProlongable_thueMorseBaireMorphism =
      fun n ↦ if TauCeti.thueMorse n then 1 else 0 := by
  symm
  refine isProlongable_thueMorseBaireMorphism.eq_fixedPoint_of_mapSeq_eq ?_ ?_
  · simp [TauCeti.thueMorse_zero]
  · funext n
    rw [WordMorphism.mapSeq_def]
    have hlen : n < ((List.range (2 * (n + 1))).map
        (fun k ↦ if TauCeti.thueMorse k then 1 else 0)).length := by
      simp only [List.length_map, List.length_range]
      omega
    have hget :
        (thueMorseBaireMorphism.expandWord
          ((List.range (n + 1)).map (fun k ↦ if TauCeti.thueMorse k then 1 else 0)))[n]'(by
            rw [expandWord_thueMorseBaire_range]; exact hlen) =
          ((List.range (2 * (n + 1))).map
            (fun k ↦ if TauCeti.thueMorse k then 1 else 0))[n]'hlen := by
      congr 1
      exact expandWord_thueMorseBaire_range (n + 1)
    rw [hget, List.getElem_map, List.getElem_range]

/-- Pointwise evaluation of the fixed point of `thueMorseBaireMorphism`. -/
@[simp]
theorem fixedPoint_thueMorseBaireMorphism_apply (n : ℕ) :
    thueMorseBaireMorphism.fixedPoint isProlongable_thueMorseBaireMorphism n =
      if TauCeti.thueMorse n then 1 else 0 :=
  congrFun fixedPoint_thueMorseBaireMorphism n

/-- Separation between continuous morphic stream transducers and `Weihrauch.lpoFun`:
`thueMorseBaireMorphism` is continuously realizable and strongly Weihrauch reducible to
`Problem.idBaire` with the Baire lift of the binary Thue–Morse sequence as fixed point, whereas
`Weihrauch.lpoFun` is not continuously realizable and `Problem.lpo` does not Weihrauch-reduce to
`Problem.idBaire`. -/
theorem exists_wordMorphism_baireStream_separation :
    (∃ (φ : WordMorphism ℕ) (hφ : φ.IsProlongable 0),
        (Multifunction.ofFun (φ.mapSeq hφ.isNonErasing)).IsContinuouslyRealizable
          Representation.idBaire Representation.idBaire ∧
        (wordMorphismBaireProblem φ hφ.isNonErasing).StrongWeihrauchLe Problem.idBaire ∧
        φ.fixedPoint hφ = fun n ↦ if TauCeti.thueMorse n then 1 else 0) ∧
    (¬ (Multifunction.ofFun lpoFun).IsContinuouslyRealizable
        Representation.idBaire Representation.boolRep ∧
      ¬ Problem.lpo.WeihrauchLe Problem.idBaire) := by
  refine ⟨⟨thueMorseBaireMorphism, isProlongable_thueMorseBaireMorphism,
      wordMorphism_baireStream_isContinuouslyRealizable
        isProlongable_thueMorseBaireMorphism.isNonErasing,
      wordMorphismBaireProblem_strongWeihrauchLe_idBaire
        isProlongable_thueMorseBaireMorphism.isNonErasing,
      fixedPoint_thueMorseBaireMorphism⟩,
    Representation.not_isContinuouslyRealizable_lpoFun,
    Problem.not_lpo_weihrauchLe_idBaire⟩

end WeihrauchMorphicStreams

end PaperLib.Computability.AutomaticSequence

end
