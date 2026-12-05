module

public import PaperLib.Combinatorics.ChordDiagram.WeightSystem
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.KnotTheory.Markov.Conway

import PaperLib.Combinatorics.ChordDiagram.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Vassiliev Filtration, Unframed Chord Algebra, and Quadratic Lie Weight Systems

1. `1T`/`4T` weight systems, `UnframedChordAlgebra`, low-degree dims (`1, 0, 1`), Conway `c_2`.
2. Canonical `TauCeti.MarkovBraid` singular-braid Vassiliev filtration, `1T` via Markov II
   stabilization, `4T` via Artin braid relations, and Conway/Casson witnesses of every degree.
3. Metric Lie algebra weight systems (`lieRepWeightSystem`, `quadraticLieWeightSystem`) & `𝔰𝔩₂`.
-/

public section
open Equiv Finset TauCeti
namespace KnotTheory.ConcordanceTorusVassiliev
/-! ### 1. Chord Diagrams, 1T & 4T Relations, and Small-Degree Dimensions -/
/-- Unoriented chord diagrams of order `n`. -/
abbrev ChordDiagram (n : ℕ) : Type := Combinatorics.ChordDiagram n

theorem chordDiagram_def (n : ℕ) : ChordDiagram n = Combinatorics.ChordDiagram n := rfl

/-- `R`-valued four-term weight systems of order `n`. -/
abbrev FourTermWeightSystem (n : ℕ) (R : Type*) [AddCommGroup R] : Type _ :=
  Combinatorics.WeightSystem n R

theorem fourTermWeightSystem_def (n : ℕ) (R : Type*) [AddCommGroup R] :
    FourTermWeightSystem n R = Combinatorics.WeightSystem n R := rfl

private theorem hasIsolatedChord_perm_iterate {m : ℕ} (k : ℕ) (p : PerfectMatching (Fin m)) :
    (∃ i : Fin m, ((PerfectMatching.cyclicShift^[k]) p).val i = finRotate m i) ↔
      (∃ i : Fin m, p.val i = finRotate m i) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih p.cyclicShift]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨finRotate m i, by
        rwa [PerfectMatching.cyclicShift_val_apply, Equiv.symm_apply_eq] at hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨(finRotate m).symm i, by
        rw [PerfectMatching.cyclicShift_val_apply, Equiv.symm_apply_eq,
          (finRotate m).apply_symm_apply, hi]⟩⟩

/-- A chord diagram has an **isolated chord** when some representative pairs adjacent darts. -/
@[expose] def HasIsolatedChord {n : ℕ} (d : ChordDiagram n) : Prop :=
  ∃ p : PerfectMatching (Fin (2 * n)),
    Combinatorics.ChordDiagram.mk p = d ∧ ∃ i : Fin (2 * n), p.val i = finRotate (2 * n) i

theorem hasIsolatedChord_def {n : ℕ} (d : ChordDiagram n) :
    HasIsolatedChord d ↔ ∃ p : PerfectMatching (Fin (2 * n)),
      Combinatorics.ChordDiagram.mk p = d ∧ ∃ i : Fin (2 * n), p.val i = finRotate (2 * n) i :=
  Iff.rfl

/-- Decidability of having an isolated chord. -/
instance instDecidablePredHasIsolatedChord (n : ℕ) : DecidablePred (@HasIsolatedChord n) :=
  fun _ ↦ Fintype.decidableExistsFintype

@[simp] theorem hasIsolatedChord_mk {n : ℕ} (p : PerfectMatching (Fin (2 * n))) :
    HasIsolatedChord (Combinatorics.ChordDiagram.mk p) ↔
      ∃ i : Fin (2 * n), p.val i = finRotate (2 * n) i := by
  refine ⟨fun ⟨q, hq, hi⟩ ↦ ?_, fun hi ↦ ⟨p, rfl, hi⟩⟩
  obtain ⟨k, rfl⟩ := (PerfectMatching.cyclicEquiv_iff n q p).mp
    ((Combinatorics.ChordDiagram.mk_eq_iff).mp hq)
  exact (hasIsolatedChord_perm_iterate k q).mpr hi

/-- A function satisfies the **one-term relation** (`1T`) when it vanishes on isolated chords. -/
@[expose] def SatisfiesOneTerm {n : ℕ} {R : Type*} [AddCommGroup R]
    (w : ChordDiagram n → R) : Prop :=
  ∀ d : ChordDiagram n, HasIsolatedChord d → w d = 0

@[simp] theorem satisfiesOneTerm_iff {n : ℕ} {R : Type*} [AddCommGroup R]
    (w : ChordDiagram n → R) :
    SatisfiesOneTerm w ↔ ∀ d : ChordDiagram n, HasIsolatedChord d → w d = 0 := Iff.rfl

/-- An **unframed weight system** of order `n` over `R` (satisfying both `4T` and `1T`). -/
abbrev UnframedWeightSystem (n : ℕ) (R : Type*) [AddCommGroup R] : Type _ :=
  {w : ChordDiagram n → R // Combinatorics.SatisfiesFourTerm w ∧ SatisfiesOneTerm w}
namespace UnframedWeightSystem
@[ext] theorem ext {n : ℕ} {R : Type*} [AddCommGroup R] {w₁ w₂ : UnframedWeightSystem n R}
    (h : ∀ d, w₁.1 d = w₂.1 d) : w₁ = w₂ := Subtype.ext (funext h)

/-- Underlying four-term weight system of an unframed weight system. -/
@[expose] def toFourTermWeightSystem {n : ℕ} {R : Type*} [AddCommGroup R]
    (w : UnframedWeightSystem n R) : FourTermWeightSystem n R := ⟨w.1, w.2.1⟩

/-- Additive subgroup of unframed weight systems inside `ChordDiagram n → R`. -/
@[expose] def addSubgroup (n : ℕ) (R : Type*) [AddCommGroup R] :
    AddSubgroup (ChordDiagram n → R) where
  carrier := {w | Combinatorics.SatisfiesFourTerm w ∧ SatisfiesOneTerm w}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  add_mem' {w₁ w₂} h₁ h₂ := ⟨fun c₁ c₂ c₃ c₄ h ↦ by
      simp only [Pi.add_apply]
      rw [show (w₁ c₁ + w₂ c₁) - (w₁ c₂ + w₂ c₂) + (w₁ c₃ + w₂ c₃) - (w₁ c₄ + w₂ c₄) =
        (w₁ c₁ - w₁ c₂ + w₁ c₃ - w₁ c₄) + (w₂ c₁ - w₂ c₂ + w₂ c₃ - w₂ c₄) by abel, h₁.1 h, h₂.1 h,
        add_zero], fun d hd ↦ by simp [h₁.2 d hd, h₂.2 d hd]⟩
  neg_mem' {w} hw := ⟨fun c₁ c₂ c₃ c₄ h ↦ by
      simp only [Pi.neg_apply]
      rw [show -w c₁ - -w c₂ + -w c₃ - -w c₄ = -(w c₁ - w c₂ + w c₃ - w c₄) by abel, hw.1 h,
        neg_zero], fun d hd ↦ by simp [hw.2 d hd]⟩

/-- Additive commutative group structure on `UnframedWeightSystem n R`. -/
instance instAddCommGroup (n : ℕ) (R : Type*) [AddCommGroup R] :
    AddCommGroup (UnframedWeightSystem n R) := (addSubgroup n R).toAddCommGroup

/-- `R`-submodule of unframed weight systems inside `ChordDiagram n → R`. -/
@[expose] def submodule (n : ℕ) (R : Type*) [CommRing R] : Submodule R (ChordDiagram n → R) where
  __ := addSubgroup n R
  smul_mem' _ {_} hw := ⟨fun _ _ _ _ h ↦ by
      simp only [Pi.smul_apply, ← smul_sub, ← smul_add, hw.1 h, smul_zero],
    fun d hd ↦ by simp [hw.2 d hd]⟩

/-- `R`-module structure on `UnframedWeightSystem n R`. -/
instance instModule (n : ℕ) (R : Type*) [CommRing R] :
    Module R (UnframedWeightSystem n R) := (submodule n R).module

@[simp] theorem coe_zero {n : ℕ} {R : Type*} [AddCommGroup R] :
    ((0 : UnframedWeightSystem n R) : ChordDiagram n → R) = 0 := rfl

@[simp] theorem coe_add {n : ℕ} {R : Type*} [AddCommGroup R] (w₁ w₂ : UnframedWeightSystem n R) :
    ((w₁ + w₂ : UnframedWeightSystem n R) : ChordDiagram n → R) = w₁.1 + w₂.1 := rfl

@[simp] theorem coe_smul {n : ℕ} {R : Type*} [CommRing R] (r : R)
    (w : UnframedWeightSystem n R) :
    ((r • w : UnframedWeightSystem n R) : ChordDiagram n → R) = r • w.1 := rfl
end UnframedWeightSystem
/-- The `R`-submodule of `VassilievModule n R` spanned by isolated-chord (`1T`) classes. -/
noncomputable def oneTermSubmodule (n : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Combinatorics.VassilievModule n R) :=
  Submodule.span R {x | ∃ d : ChordDiagram n,
    HasIsolatedChord d ∧ x = Combinatorics.VassilievModule.of n R d}

/-- The **unframed chord algebra** (Vassiliev module modulo `1T`) of order `n` over `R`. -/
noncomputable abbrev UnframedChordAlgebra (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  Combinatorics.VassilievModule n R ⧸ oneTermSubmodule n R

private theorem vassilievModule_span_eq_top (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    Submodule.span 𝕜 (Set.range (Combinatorics.VassilievModule.of n 𝕜)) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro x; by_contra hx
  obtain ⟨f, hfx, hpf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let e := Combinatorics.VassilievModule.liftEquiv n 𝕜
  have hw : e.symm f = e.symm 0 := by
    ext d; change (e.symm f).1 d = (e.symm 0).1 d
    rw [← Combinatorics.VassilievModule.liftEquiv_of (e.symm f) d,
      ← Combinatorics.VassilievModule.liftEquiv_of (e.symm 0) d]
    change (e (e.symm f)) _ = (e (e.symm 0)) _
    rw [e.apply_symm_apply, e.apply_symm_apply, LinearMap.zero_apply]
    have hm : f (Combinatorics.VassilievModule.of n 𝕜 d) ∈
        (Submodule.span 𝕜 (Set.range (Combinatorics.VassilievModule.of n 𝕜))).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨d, rfl⟩)
    rwa [hpf, Submodule.mem_bot] at hm
  exact hfx (by simp [show f = 0 from by simpa using congrArg e hw])
namespace UnframedChordAlgebra
/-- Canonical generator class of a chord diagram `d` in `UnframedChordAlgebra n R`. -/
noncomputable def of (n : ℕ) (R : Type*) [CommRing R] (d : ChordDiagram n) :
    UnframedChordAlgebra n R := Submodule.Quotient.mk (Combinatorics.VassilievModule.of n R d)

theorem fourTerm {n : ℕ} {R : Type*} [CommRing R] {c₁ c₂ c₃ c₄ : ChordDiagram n}
    (h : Combinatorics.IsFourTermTuple c₁ c₂ c₃ c₄) :
    of n R c₁ - of n R c₂ + of n R c₃ - of n R c₄ = 0 := by
  simp only [of, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add,
    Combinatorics.VassilievModule.fourTerm h, Submodule.Quotient.mk_zero]

theorem oneTerm {n : ℕ} {R : Type*} [CommRing R] {d : ChordDiagram n}
    (h : HasIsolatedChord d) : of n R d = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨d, h, rfl⟩)

theorem induction_on {n : ℕ} {𝕜 : Type*} [Field 𝕜] {P : UnframedChordAlgebra n 𝕜 → Prop}
    (x : UnframedChordAlgebra n 𝕜) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : 𝕜) a, P a → P (r • a)) (hgen : ∀ d : ChordDiagram n, P (of n 𝕜 d)) : P x := by
  induction x using Submodule.Quotient.induction_on with | _ y =>
  have hy : y ∈ Submodule.span 𝕜 (Set.range (Combinatorics.VassilievModule.of n 𝕜)) := by
    rw [vassilievModule_span_eq_top]; trivial
  exact Submodule.span_induction (p := fun z _ ↦ P (Submodule.Quotient.mk z))
    (fun _ hz ↦ by rcases hz with ⟨d, rfl⟩; exact hgen d) (by simpa using h0)
    (fun _ _ _ _ a b ↦ by rw [Submodule.Quotient.mk_add]; exact hadd _ _ a b)
    (fun r _ _ a ↦ by rw [Submodule.Quotient.mk_smul]; exact hsmul r _ a) hy

/-- **Universal property of `UnframedChordAlgebra`.** -/
noncomputable def liftEquiv (n : ℕ) (R : Type*) [CommRing R] :
    UnframedWeightSystem n R ≃ (UnframedChordAlgebra n R →ₗ[R] R) where
  toFun w := (oneTermSubmodule n R).liftQ
      (Combinatorics.VassilievModule.liftEquiv n R w.toFourTermWeightSystem) fun x hx ↦ by
      rw [LinearMap.mem_ker]
      exact Submodule.span_induction (p := fun u _ ↦
          Combinatorics.VassilievModule.liftEquiv n R w.toFourTermWeightSystem u = 0)
        (by
          rintro _ ⟨d, hd, rfl⟩
          exact (Combinatorics.VassilievModule.liftEquiv_of _ d).trans (w.2.2 d hd))
        (map_zero _) (fun _ _ _ _ a b ↦ by rw [map_add, a, b, add_zero])
        (fun _ _ _ a ↦ by rw [map_smul, a, smul_zero]) hx
  invFun φ := ⟨fun d ↦ φ (of n R d),
    fun _ _ _ _ h ↦ by simp only [← map_sub, ← map_add, fourTerm h, map_zero],
    fun _ hd ↦ by simp only [oneTerm hd, map_zero]⟩
  left_inv w := by
    ext d; change (oneTermSubmodule n R).liftQ _ _ (Submodule.Quotient.mk _) = w.1 d
    rw [Submodule.liftQ_apply, Combinatorics.VassilievModule.liftEquiv_of]; rfl
  right_inv φ := LinearMap.ext fun x ↦ by
    let e := Combinatorics.VassilievModule.liftEquiv n R; let ψ := φ.comp (oneTermSubmodule n R).mkQ
    let f0 : UnframedWeightSystem n R := ⟨fun d ↦ φ (of n R d),
      fun _ _ _ _ h ↦ by simp only [← map_sub, ← map_add, fourTerm h, map_zero],
      fun _ hd ↦ by simp only [oneTerm hd, map_zero]⟩
    have hw0 : f0.toFourTermWeightSystem = e.symm ψ := by
      ext d; change φ (of n R d) = (e.symm ψ).1 d
      rw [← Combinatorics.VassilievModule.liftEquiv_of (e.symm ψ) d]
      exact (LinearMap.congr_fun (e.apply_symm_apply ψ) _).symm
    induction x using Submodule.Quotient.induction_on with | _ z =>
    change (oneTermSubmodule n R).liftQ (e _) _ (Submodule.Quotient.mk z) = _
    rw [Submodule.liftQ_apply, hw0]; exact LinearMap.congr_fun (e.apply_symm_apply ψ) z

@[simp] theorem liftEquiv_of {n : ℕ} {R : Type*} [CommRing R] (w : UnframedWeightSystem n R)
    (d : ChordDiagram n) : liftEquiv n R w (of n R d) = w.1 d := by
  change (oneTermSubmodule n R).liftQ _ _ (Submodule.Quotient.mk _) = w.1 d
  rw [Submodule.liftQ_apply, Combinatorics.VassilievModule.liftEquiv_of]; rfl
end UnframedChordAlgebra
/-- Unique perfect matching on `Fin 0`. -/
@[expose] def emptyMatching : PerfectMatching (Fin (2 * 0)) :=
  PerfectMatching.mk 1 (fun x ↦ Fin.elim0 x) (fun x ↦ Fin.elim0 x)

/-- Unique order-`0` chord diagram. -/
@[expose] def emptyChordDiagram : ChordDiagram 0 := Combinatorics.ChordDiagram.mk emptyMatching

/-- Unique perfect matching on `Fin 2`. -/
@[expose] def singleMatching : PerfectMatching (Fin (2 * 1)) :=
  PerfectMatching.mk (Equiv.swap 0 1) (by decide) (by decide)

/-- Unique order-`1` chord diagram. -/
@[expose] def singleChordDiagram : ChordDiagram 1 := Combinatorics.ChordDiagram.mk singleMatching

/-- Parallel two-chord matching `(0 1)(2 3)` on `Fin 4`. -/
@[expose] def parallelMatching2 : PerfectMatching (Fin (2 * 2)) :=
  PerfectMatching.mk (Equiv.swap 0 1 * Equiv.swap 2 3) (by decide) (by decide)

/-- Crossed two-chord matching `(0 2)(1 3)` on `Fin 4`. -/
@[expose] def crossedMatching2 : PerfectMatching (Fin (2 * 2)) :=
  PerfectMatching.mk (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) (by decide)

/-- Parallel order-`2` chord diagram (has an isolated chord). -/
@[expose] def parallelTwoChord : ChordDiagram 2 := Combinatorics.ChordDiagram.mk parallelMatching2

/-- Crossed order-`2` chord diagram (no isolated chords). -/
@[expose] def crossedTwoChord : ChordDiagram 2 := Combinatorics.ChordDiagram.mk crossedMatching2

theorem not_hasIsolatedChord_empty : ¬ HasIsolatedChord emptyChordDiagram := by
  rw [emptyChordDiagram, hasIsolatedChord_mk]; rintro ⟨i, _⟩; exact Fin.elim0 i

theorem hasIsolatedChord_single : HasIsolatedChord singleChordDiagram :=
  (hasIsolatedChord_mk _).mpr ⟨0, by simp [singleMatching, PerfectMatching.val_mk]⟩

theorem hasIsolatedChord_parallelTwoChord : HasIsolatedChord parallelTwoChord :=
  (hasIsolatedChord_mk _).mpr ⟨0, by simp only [parallelMatching2, PerfectMatching.val_mk]; decide⟩

theorem not_hasIsolatedChord_crossedTwoChord : ¬ HasIsolatedChord crossedTwoChord := by
  rw [crossedTwoChord, hasIsolatedChord_mk]; rintro ⟨i, hi⟩
  simp only [crossedMatching2, PerfectMatching.val_mk] at hi
  fin_cases i <;> exact absurd hi (by decide)

theorem parallelTwoChord_ne_crossedTwoChord : parallelTwoChord ≠ crossedTwoChord :=
  fun h ↦ not_hasIsolatedChord_crossedTwoChord (h ▸ hasIsolatedChord_parallelTwoChord)

theorem eq_emptyChordDiagram (d : ChordDiagram 0) : d = emptyChordDiagram := by
  induction d using Quotient.inductionOn with | _ p =>
  exact congrArg Combinatorics.ChordDiagram.mk (Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i))

theorem eq_singleChordDiagram (d : ChordDiagram 1) : d = singleChordDiagram := by
  induction d using Quotient.inductionOn with | _ p =>
  refine congrArg Combinatorics.ChordDiagram.mk (Subtype.ext (Equiv.ext fun x ↦ ?_))
  have h0 : p.val 0 = 1 := (Fin.exists_fin_two.mp ⟨p.val 0, rfl⟩).resolve_left (p.apply_ne 0)
  fin_cases x <;> simp [singleMatching, PerfectMatching.val_mk, h0, p.apply_eq_of_apply_eq h0]

theorem eq_parallelTwoChord_or_crossedTwoChord (d : ChordDiagram 2) :
    d = parallelTwoChord ∨ d = crossedTwoChord := by
  induction d using Quotient.inductionOn with | _ p =>
  rcases (isPerfectMatching_fin_four_iff p.val).mp p.prop with h | h | h
  · exact Or.inl (congrArg Combinatorics.ChordDiagram.mk
      (Subtype.ext (by simpa [parallelMatching2, PerfectMatching.val_mk] using h)))
  · exact Or.inr (congrArg Combinatorics.ChordDiagram.mk
      (Subtype.ext (by simpa [crossedMatching2, PerfectMatching.val_mk] using h)))
  · left; have hcs : p = parallelMatching2.cyclicShift := Subtype.ext (Equiv.ext fun x ↦ by
      rw [PerfectMatching.cyclicShift_val_apply, h]
      simp only [parallelMatching2, PerfectMatching.val_mk]; fin_cases x <;> decide)
    rw [← Combinatorics.ChordDiagram.mk_def, hcs, Combinatorics.ChordDiagram.mk_cyclicShift]; rfl

theorem card_chordDiagram_zero : Fintype.card (ChordDiagram 0) = 1 := by
  have : Unique _ := ⟨⟨emptyChordDiagram⟩, eq_emptyChordDiagram⟩; exact Fintype.card_unique

theorem card_chordDiagram_one : Fintype.card (ChordDiagram 1) = 1 := by
  have : Unique _ := ⟨⟨singleChordDiagram⟩, eq_singleChordDiagram⟩; exact Fintype.card_unique

theorem card_chordDiagram_two : Fintype.card (ChordDiagram 2) = 2 := by
  have hu : (Finset.univ : Finset (ChordDiagram 2)) = {parallelTwoChord, crossedTwoChord} := by
    ext d; simp [eq_parallelTwoChord_or_crossedTwoChord d]
  rw [← Finset.card_univ, hu, Finset.card_pair parallelTwoChord_ne_crossedTwoChord]

/-- Every function `ChordDiagram 2 → R` automatically satisfies `4T`. -/
theorem satisfiesFourTerm_two {R : Type*} [AddCommGroup R] (w : ChordDiagram 2 → R) :
    Combinatorics.SatisfiesFourTerm w := by
  intro c₁ c₂ c₃ c₄ h; rw [Combinatorics.isFourTermTuple_def] at h
  obtain ⟨m, hm, ⟨a, b, c, hs, pm⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ : m = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by omega
  have hpm : pm = emptyMatching := Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i); subst hpm
  let cfg0 : Combinatorics.FourTermConfig 0 := ⟨0, 0, 0, hs, emptyMatching⟩
  have h12 : cfg0.chordDiagram 1 = cfg0.chordDiagram 2 := by
    rw [cfg0.chordDiagram_def, cfg0.chordDiagram_def, cfg0.diagram_def, cfg0.diagram_def,
      show cfg0.dartEquiv 1 = cfg0.dartEquiv 2 from
        Equiv.ext fun i ↦ by rw [cfg0.dartEquiv_apply, cfg0.dartEquiv_apply]; rfl]
  have hiso : ∀ idx : Fin 4, (idx = 0 ∨ idx = 3) → cfg0.chordDiagram idx = parallelTwoChord := by
    rintro idx (rfl | rfl) <;>
    refine (eq_parallelTwoChord_or_crossedTwoChord _).resolve_right fun h ↦
      not_hasIsolatedChord_crossedTwoChord
        (h ▸ (cfg0.chordDiagram_def _ ▸ (hasIsolatedChord_mk _).mpr ?_))
    · exact ⟨0, (cfg0.diagram_val_eq_iff 0 0 (finRotate 4 0)).mpr (by
        rw [cfg0.dartEquiv_apply, cfg0.dartEquiv_apply]
        exact Combinatorics.FourTermConfig.modelMatching_inl_zero _)⟩
    · exact ⟨3, (cfg0.diagram_val_eq_iff 3 3 (finRotate 4 3)).mpr (by
        rw [cfg0.dartEquiv_apply, cfg0.dartEquiv_apply]
        exact Combinatorics.FourTermConfig.modelMatching_none _)⟩
  change w (cfg0.chordDiagram 0) - w (cfg0.chordDiagram 1) +
    w (cfg0.chordDiagram 2) - w (cfg0.chordDiagram 3) = 0
  rw [hiso 0 (Or.inl rfl), h12, hiso 3 (Or.inr rfl)]; abel

/-- The canonical **Conway `c_2` unframed weight system** of order `2` over a ring `R`. -/
def conwayC2WeightSystem (R : Type*) [Ring R] : UnframedWeightSystem 2 R :=
  ⟨fun d ↦ if d = crossedTwoChord then 1 else 0,
   ⟨satisfiesFourTerm_two _, fun d hd ↦ by
      rcases eq_parallelTwoChord_or_crossedTwoChord d with rfl | rfl
      · simp [parallelTwoChord_ne_crossedTwoChord]
      · exact absurd hd not_hasIsolatedChord_crossedTwoChord⟩⟩

@[simp] theorem conwayC2WeightSystem_crossedTwoChord (R : Type*) [Ring R] :
    (conwayC2WeightSystem R).1 crossedTwoChord = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp] theorem conwayC2WeightSystem_parallelTwoChord (R : Type*) [Ring R] :
    (conwayC2WeightSystem R).1 parallelTwoChord = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h parallelTwoChord_ne_crossedTwoChord

/-- **Uniqueness of the Conway `c_2` weight system.** -/
theorem unframedWeightSystem_two_eq_smul (R : Type*) [CommRing R]
    (w : UnframedWeightSystem 2 R) : w = (w.1 crossedTwoChord) • conwayC2WeightSystem R := by
  ext d; rcases eq_parallelTwoChord_or_crossedTwoChord d with rfl | rfl
  · simp [w.2.2 parallelTwoChord hasIsolatedChord_parallelTwoChord]
  · simp

private theorem finrank_unframedChordAlgebra_eq_one {n : ℕ} (𝕜 : Type*) [Field 𝕜]
    (d₀ : ChordDiagram n) (w : UnframedWeightSystem n 𝕜) (hw : w.1 d₀ = 1)
    (hgen : ∀ d : ChordDiagram n,
      w.1 d • UnframedChordAlgebra.of n 𝕜 d₀ = UnframedChordAlgebra.of n 𝕜 d) :
    Module.finrank 𝕜 (UnframedChordAlgebra n 𝕜) = 1 := by
  let e : UnframedChordAlgebra n 𝕜 ≃ₗ[𝕜] 𝕜 :=
    { toFun := UnframedChordAlgebra.liftEquiv n 𝕜 w
      invFun := fun r ↦ r • UnframedChordAlgebra.of n 𝕜 d₀
      left_inv := fun x ↦ by
        induction x using UnframedChordAlgebra.induction_on with
        | h0 => simp | hadd _ _ a b => simp only [map_add, add_smul, a, b]
        | hsmul _ _ a => simp only [map_smul, smul_assoc, a]
        | hgen d => dsimp only; rw [UnframedChordAlgebra.liftEquiv_of, hgen d]
      right_inv := fun r ↦ by
        rw [map_smul, UnframedChordAlgebra.liftEquiv_of, hw, smul_eq_mul, mul_one]
      map_add' := map_add _, map_smul' := map_smul _ }
  rw [e.finrank_eq, Module.finrank_self]

theorem finrank_unframedChordAlgebra_zero (𝕜 : Type*) [Field 𝕜] :
    Module.finrank 𝕜 (UnframedChordAlgebra 0 𝕜) = 1 :=
  finrank_unframedChordAlgebra_eq_one 𝕜 emptyChordDiagram
    ⟨fun _ ↦ 1,
     ⟨fun _ _ _ _ h ↦ by rw [Combinatorics.isFourTermTuple_def] at h; obtain ⟨_, _, _⟩ := h; omega,
      fun d hd ↦ absurd (eq_emptyChordDiagram d ▸ hd) not_hasIsolatedChord_empty⟩⟩
    rfl (fun d ↦ by rw [eq_emptyChordDiagram d, one_smul])

theorem finrank_unframedChordAlgebra_one (𝕜 : Type*) [Field 𝕜] :
    Module.finrank 𝕜 (UnframedChordAlgebra 1 𝕜) = 0 := by
  have : Subsingleton (UnframedChordAlgebra 1 𝕜) := ⟨fun x y ↦ by
    suffices h0 : ∀ z : UnframedChordAlgebra 1 𝕜, z = 0 from (h0 x).trans (h0 y).symm
    intro z; induction z using UnframedChordAlgebra.induction_on with
    | h0 => rfl | hadd _ _ a b => rw [a, b, add_zero] | hsmul _ _ a => rw [a, smul_zero]
    | hgen d => rw [eq_singleChordDiagram d, UnframedChordAlgebra.oneTerm hasIsolatedChord_single]⟩
  exact Module.finrank_zero_of_subsingleton

theorem finrank_unframedChordAlgebra_two (𝕜 : Type*) [Field 𝕜] :
    Module.finrank 𝕜 (UnframedChordAlgebra 2 𝕜) = 1 :=
  finrank_unframedChordAlgebra_eq_one 𝕜 crossedTwoChord (conwayC2WeightSystem 𝕜)
    (conwayC2WeightSystem_crossedTwoChord 𝕜) fun d ↦ by
      rcases eq_parallelTwoChord_or_crossedTwoChord d with rfl | rfl
      · rw [conwayC2WeightSystem_parallelTwoChord, zero_smul,
          UnframedChordAlgebra.oneTerm hasIsolatedChord_parallelTwoChord]
      · rw [conwayC2WeightSystem_crossedTwoChord, one_smul]

/-! ### 2. Canonical Singular-Braid Vassiliev Filtration, 1T/4T Relations, and Conway/Casson -/

/-- An `R`-valued **Markov link invariant**: a function on closed braids `TauCeti.MarkovBraid`
constant on `TauCeti.MarkovEquiv` classes. -/
abbrev MarkovLinkInvariant (R : Type*) : Type _ :=
  {v : TauCeti.MarkovBraid → R // ∀ β γ, TauCeti.MarkovEquiv β γ → v β = v γ}

namespace MarkovLinkInvariant

@[ext] theorem ext {R : Type*} {v₁ v₂ : MarkovLinkInvariant R}
    (h : ∀ β, v₁.1 β = v₂.1 β) : v₁ = v₂ :=
  Subtype.ext (funext h)

/-- Additive subgroup of Markov-invariant functions inside `TauCeti.MarkovBraid → R`. -/
@[expose] def addSubgroup (R : Type*) [AddCommGroup R] :
    AddSubgroup (TauCeti.MarkovBraid → R) where
  carrier := {v | ∀ β γ, TauCeti.MarkovEquiv β γ → v β = v γ}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ _ _ h := by simp [h₁ _ _ h, h₂ _ _ h]
  neg_mem' hv _ _ h := by simp [hv _ _ h]

/-- Additive commutative group structure on `MarkovLinkInvariant R`. -/
instance instAddCommGroup (R : Type*) [AddCommGroup R] :
    AddCommGroup (MarkovLinkInvariant R) :=
  (addSubgroup R).toAddCommGroup

/-- `R`-submodule of Markov-invariant functions inside `TauCeti.MarkovBraid → R`. -/
@[expose] def submodule (R : Type*) [CommRing R] :
    Submodule R (TauCeti.MarkovBraid → R) where
  __ := addSubgroup R
  smul_mem' _ {_} hv _ _ h := by simp [hv _ _ h]

/-- `R`-module structure on `MarkovLinkInvariant R`. -/
instance instModule (R : Type*) [CommRing R] :
    Module R (MarkovLinkInvariant R) :=
  (submodule R).module

@[simp] theorem coe_zero {R : Type*} [AddCommGroup R] :
    ((0 : MarkovLinkInvariant R).1) = 0 := rfl

@[simp] theorem coe_add {R : Type*} [AddCommGroup R] (v₁ v₂ : MarkovLinkInvariant R) :
    ((v₁ + v₂ : MarkovLinkInvariant R).1) = v₁.1 + v₂.1 := rfl

@[simp] theorem coe_smul {R : Type*} [CommRing R] (r : R) (v : MarkovLinkInvariant R) :
    ((r • v : MarkovLinkInvariant R).1) = r • v.1 := rfl

end MarkovLinkInvariant

/-- Constant Markov link invariant taking every closed braid to `r : R`. -/
def constMarkovLinkInvariant {R : Type*} (r : R) : MarkovLinkInvariant R :=
  ⟨fun _ ↦ r, fun _ _ _ ↦ rfl⟩

@[simp] theorem constMarkovLinkInvariant_apply {R : Type*} (r : R) (β : TauCeti.MarkovBraid) :
    (constMarkovLinkInvariant r).1 β = r := by rfl

/-- Elementary crossing letters in a singular braid on `n + 1` strands. -/
inductive SingularBraidLetter (n : ℕ) : Type
  /-- Positive Artin generator `σ_i`. -/
  | pos (i : Fin n)
  /-- Negative Artin generator `σ_i⁻¹`. -/
  | neg (i : Fin n)
  /-- Singular double-point crossing `τ_i` between strands `i` and `i + 1`. -/
  | sing (i : Fin n)
  deriving DecidableEq, Repr

/-- A singular braid word on `n + 1` strands. -/
abbrev SingularBraidWord (n : ℕ) : Type := List (SingularBraidLetter n)

namespace SingularBraidWord

/-- Number of singular crossings in a singular braid word. -/
def singularCount {n : ℕ} : SingularBraidWord n → ℕ
  | [] => 0
  | .pos _ :: w => singularCount w
  | .neg _ :: w => singularCount w
  | .sing _ :: w => singularCount w + 1

@[simp] theorem singularCount_nil {n : ℕ} :
    singularCount ([] : SingularBraidWord n) = 0 := by rfl

@[simp] theorem singularCount_cons_pos {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    singularCount (.pos i :: w) = singularCount w := by rfl

@[simp] theorem singularCount_cons_neg {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    singularCount (.neg i :: w) = singularCount w := by rfl

@[simp] theorem singularCount_cons_sing {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    singularCount (.sing i :: w) = singularCount w + 1 := by rfl

@[simp] theorem singularCount_append {n : ℕ} (w₁ w₂ : SingularBraidWord n) :
    singularCount (w₁ ++ w₂) = singularCount w₁ + singularCount w₂ := by
  induction w₁ with
  | nil => simp
  | cons a w₁ ih => cases a <;> simp [ih, Nat.add_right_comm]

/-- Ordinary braid word obtained by smoothing (dropping) every singular crossing. -/
def smoothWord {n : ℕ} : SingularBraidWord n → TauCeti.BraidWord (n + 1)
  | [] => []
  | .pos i :: w => (i, (1 : ℤˣ)) :: smoothWord w
  | .neg i :: w => (i, (-1 : ℤˣ)) :: smoothWord w
  | .sing _ :: w => smoothWord w

@[simp] theorem smoothWord_nil {n : ℕ} :
    smoothWord ([] : SingularBraidWord n) = [] := by rfl

@[simp] theorem smoothWord_cons_pos {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    smoothWord (.pos i :: w) = (i, (1 : ℤˣ)) :: smoothWord w := by rfl

@[simp] theorem smoothWord_cons_neg {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    smoothWord (.neg i :: w) = (i, (-1 : ℤˣ)) :: smoothWord w := by rfl

@[simp] theorem smoothWord_cons_sing {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    smoothWord (.sing i :: w) = smoothWord w := by rfl

@[simp] theorem smoothWord_append {n : ℕ} (w₁ w₂ : SingularBraidWord n) :
    smoothWord (w₁ ++ w₂) = smoothWord w₁ ++ smoothWord w₂ := by
  induction w₁ with
  | nil => rfl
  | cons a w₁ ih => cases a <;> simp [ih]

/-- Embed a singular braid word on `n + 1` strands into `n + 2` strands by adding an uncrossed
last strand. -/
def strandIncl {n : ℕ} (w : SingularBraidWord n) : SingularBraidWord (n + 1) :=
  w.map fun
    | .pos i => .pos i.castSucc
    | .neg i => .neg i.castSucc
    | .sing i => .sing i.castSucc

@[simp] theorem strandIncl_nil {n : ℕ} :
    strandIncl ([] : SingularBraidWord n) = [] := by rfl

@[simp] theorem strandIncl_cons_pos {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    strandIncl (.pos i :: w) = .pos i.castSucc :: strandIncl w := by rfl

@[simp] theorem strandIncl_cons_neg {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    strandIncl (.neg i :: w) = .neg i.castSucc :: strandIncl w := by rfl

@[simp] theorem strandIncl_cons_sing {n : ℕ} (i : Fin n) (w : SingularBraidWord n) :
    strandIncl (.sing i :: w) = .sing i.castSucc :: strandIncl w := by rfl

@[simp] theorem strandIncl_append {n : ℕ} (w₁ w₂ : SingularBraidWord n) :
    strandIncl (w₁ ++ w₂) = strandIncl w₁ ++ strandIncl w₂ := by
  exact List.map_append

@[simp] theorem singularCount_strandIncl {n : ℕ} (w : SingularBraidWord n) :
    singularCount (strandIncl w) = singularCount w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ih]

end SingularBraidWord

/-- Recursive accumulator evaluating the alternating Vassiliev skein resolution of a singular
braid word starting from prefix braid `acc`. -/
def vassilievExtendAux {R : Type*} [CommRing R] (v : MarkovLinkInvariant R) {n : ℕ}
    (acc : TauCeti.BraidGroup (n + 1)) : SingularBraidWord n → R
  | [] => v.1 ⟨n, acc⟩
  | .pos i :: w => vassilievExtendAux v (acc * TauCeti.BraidGroup.sigma (n := n + 1) i) w
  | .neg i :: w => vassilievExtendAux v (acc * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹) w
  | .sing i :: w =>
      vassilievExtendAux v (acc * TauCeti.BraidGroup.sigma (n := n + 1) i) w -
        vassilievExtendAux v (acc * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹) w

/-- Alternating Vassiliev skein extension of a Markov link invariant `v` to singular braid
words. -/
def vassilievExtend {R : Type*} [CommRing R] (v : MarkovLinkInvariant R) {n : ℕ}
    (w : SingularBraidWord n) : R :=
  vassilievExtendAux v 1 w

theorem vassilievExtend_def {R : Type*} [CommRing R] (v : MarkovLinkInvariant R) {n : ℕ}
    (w : SingularBraidWord n) : vassilievExtend v w = vassilievExtendAux v 1 w := by rfl

private theorem vassilievExtendAux_zero {R : Type*} [CommRing R] {n : ℕ}
    (acc : TauCeti.BraidGroup (n + 1)) (w : SingularBraidWord n) :
    vassilievExtendAux (0 : MarkovLinkInvariant R) acc w = 0 := by
  induction w generalizing acc with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | pos i => exact ih _
    | neg i => exact ih _
    | sing i => simp only [vassilievExtendAux, ih, sub_self]

private theorem vassilievExtendAux_add {R : Type*} [CommRing R]
    (v₁ v₂ : MarkovLinkInvariant R) {n : ℕ}
    (acc : TauCeti.BraidGroup (n + 1)) (w : SingularBraidWord n) :
    vassilievExtendAux (v₁ + v₂) acc w =
      vassilievExtendAux v₁ acc w + vassilievExtendAux v₂ acc w := by
  induction w generalizing acc with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | pos i => exact ih _
    | neg i => exact ih _
    | sing i => simp only [vassilievExtendAux, ih]; abel

private theorem vassilievExtendAux_smul {R : Type*} [CommRing R] (r : R)
    (v : MarkovLinkInvariant R) {n : ℕ}
    (acc : TauCeti.BraidGroup (n + 1)) (w : SingularBraidWord n) :
    vassilievExtendAux (r • v) acc w = r * vassilievExtendAux v acc w := by
  induction w generalizing acc with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | pos i => exact ih _
    | neg i => exact ih _
    | sing i => simp only [vassilievExtendAux, ih, mul_sub]

private theorem vassilievExtendAux_append_sing {R : Type*} [CommRing R]
    (v : MarkovLinkInvariant R) {n : ℕ} (acc : TauCeti.BraidGroup (n + 1))
    (w₁ w₂ : SingularBraidWord n) (i : Fin n) :
    vassilievExtendAux v acc (w₁ ++ .sing i :: w₂) =
      vassilievExtendAux v acc (w₁ ++ .pos i :: w₂) -
        vassilievExtendAux v acc (w₁ ++ .neg i :: w₂) := by
  induction w₁ generalizing acc with
  | nil => rfl
  | cons a w₁ ih =>
    cases a with
    | pos j => exact ih _
    | neg j => exact ih _
    | sing j => simp only [List.cons_append, vassilievExtendAux, ih]; abel

/-- **One-crossing Vassiliev skein recurrence** at any singular crossing in a braid word. -/
theorem vassilievExtend_append_sing {R : Type*} [CommRing R] (v : MarkovLinkInvariant R)
    {n : ℕ} (w₁ w₂ : SingularBraidWord n) (i : Fin n) :
    vassilievExtend v (w₁ ++ .sing i :: w₂) =
      vassilievExtend v (w₁ ++ .pos i :: w₂) - vassilievExtend v (w₁ ++ .neg i :: w₂) :=
  vassilievExtendAux_append_sing v 1 w₁ w₂ i

/-- The `k`-th piece `V_k(R)` of the **Vassiliev–Goussarov filtration** on Markov link
invariants. -/
def vassilievFiltration (k : ℕ) (R : Type*) [CommRing R] :
    Submodule R (MarkovLinkInvariant R) where
  carrier := {v | ∀ {n : ℕ} (w : SingularBraidWord n),
    w.singularCount = k + 1 → vassilievExtend v w = 0}
  zero_mem' := fun _ _ ↦ vassilievExtendAux_zero 1 _
  add_mem' h₁ h₂ := fun w hw ↦ by
    rw [vassilievExtend_def, vassilievExtendAux_add, ← vassilievExtend_def, ← vassilievExtend_def,
      h₁ w hw, h₂ w hw, add_zero]
  smul_mem' r {_} hv := fun w hw ↦ by
    rw [vassilievExtend_def, vassilievExtendAux_smul, ← vassilievExtend_def, hv w hw, mul_zero]

private theorem exists_split_sing_of_singularCount_pos {n : ℕ} {w : SingularBraidWord n}
    (h : 0 < w.singularCount) : ∃ w₁ i w₂, w = w₁ ++ .sing i :: w₂ := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases a with
    | pos j =>
      obtain ⟨w₁, i, w₂, rfl⟩ := ih h
      exact ⟨.pos j :: w₁, i, w₂, rfl⟩
    | neg j =>
      obtain ⟨w₁, i, w₂, rfl⟩ := ih h
      exact ⟨.neg j :: w₁, i, w₂, rfl⟩
    | sing j => exact ⟨[], j, w, rfl⟩

/-- **Monotonicity of the Vassiliev filtration:** `V_k(R) ≤ V_l(R)` for `k ≤ l`. -/
theorem vassilievFiltration_mono {R : Type*} [CommRing R] {k l : ℕ} (h : k ≤ l) :
    vassilievFiltration k R ≤ vassilievFiltration l R := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    intro v hv n w hw
    obtain ⟨w₁, i, w₂, rfl⟩ :=
      exists_split_sing_of_singularCount_pos (by omega : 0 < w.singularCount)
    rw [SingularBraidWord.singularCount_append, SingularBraidWord.singularCount_cons_sing] at hw
    rw [vassilievExtend_append_sing,
      ih hv (w₁ ++ .pos i :: w₂) (by simp; omega),
      ih hv (w₁ ++ .neg i :: w₂) (by simp; omega), sub_self]

/-- **Top-degree crossing-change invariance:** on `k`-singular braid words, a degree-`k`
Vassiliev invariant is unchanged by switching any ordinary crossing. -/
theorem vassilievExtend_crossingChange_eq_of_mem_vassilievFiltration {R : Type*} [CommRing R]
    {k : ℕ} {v : MarkovLinkInvariant R} (hv : v ∈ vassilievFiltration k R)
    {n : ℕ} (w₁ w₂ : SingularBraidWord n) (i : Fin n)
    (hc : SingularBraidWord.singularCount (w₁ ++ .pos i :: w₂) = k) :
    vassilievExtend v (w₁ ++ .pos i :: w₂) = vassilievExtend v (w₁ ++ .neg i :: w₂) := by
  have hs : SingularBraidWord.singularCount (w₁ ++ .sing i :: w₂) = k + 1 := by
    simp only [SingularBraidWord.singularCount_append, SingularBraidWord.singularCount_cons_pos,
      SingularBraidWord.singularCount_cons_sing] at hc ⊢
    omega
  exact sub_eq_zero.mp ((vassilievExtend_append_sing v w₁ w₂ i).symm.trans (hv _ hs))

private theorem vassilievExtendAux_stabilize_sing {R : Type*} [CommRing R]
    (v : MarkovLinkInvariant R) {n : ℕ} (acc : TauCeti.BraidGroup (n + 1))
    (w : SingularBraidWord n) :
    vassilievExtendAux v (TauCeti.BraidGroup.strandIncl acc)
      (w.strandIncl ++ [.sing (Fin.last n)]) = 0 := by
  induction w generalizing acc with
  | nil =>
    simp only [SingularBraidWord.strandIncl_nil, List.nil_append, vassilievExtendAux]
    rw [v.2 _ _ (TauCeti.IsMarkovMove.stabilize acc).markovEquiv,
      v.2 _ _ (TauCeti.IsMarkovMove.stabilizeInv acc).markovEquiv, sub_self]
  | cons a w ih =>
    cases a with
    | pos i =>
      simp only [SingularBraidWord.strandIncl_cons_pos, List.cons_append, vassilievExtendAux]
      rw [← TauCeti.BraidGroup.strandIncl_sigma i, ← map_mul]
      exact ih (acc * TauCeti.BraidGroup.sigma (n := n + 1) i)
    | neg i =>
      simp only [SingularBraidWord.strandIncl_cons_neg, List.cons_append, vassilievExtendAux]
      rw [← TauCeti.BraidGroup.strandIncl_sigma i, ← map_inv, ← map_mul]
      exact ih (acc * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹)
    | sing i =>
      simp only [SingularBraidWord.strandIncl_cons_sing, List.cons_append, vassilievExtendAux]
      rw [← TauCeti.BraidGroup.strandIncl_sigma i, ← map_inv, ← map_mul, ← map_mul,
        ih (acc * TauCeti.BraidGroup.sigma (n := n + 1) i),
        ih (acc * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹), sub_self]

/-- **One-term (`1T`) theorem from Markov II stabilization:** appending a singular stabilization
crossing annihilates the Vassiliev extension of every Markov link invariant. -/
theorem vassilievExtend_stabilize_sing {R : Type*} [CommRing R] (v : MarkovLinkInvariant R)
    {n : ℕ} (w : SingularBraidWord n) :
    vassilievExtend v (w.strandIncl ++ [.sing (Fin.last n)]) = 0 := by
  rw [vassilievExtend_def, ← map_one (TauCeti.BraidGroup.strandIncl (n := n))]
  exact vassilievExtendAux_stabilize_sing v 1 w

private theorem vassilievExtendAux_fourTerm_braid_nil {R : Type*} [CommRing R]
    (v : MarkovLinkInvariant R) {n : ℕ} {i j : Fin n}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (acc : TauCeti.BraidGroup (n + 1)) (w₂ : SingularBraidWord n) :
    vassilievExtendAux v acc ([.sing i, .pos j, .sing i] ++ w₂) -
      vassilievExtendAux v acc ([.sing j, .sing i, .pos j] ++ w₂) +
      vassilievExtendAux v acc ([.neg i, .sing j, .sing i] ++ w₂) -
      vassilievExtendAux v acc ([.sing j, .neg i, .sing j] ++ w₂) = 0 := by
  let a : TauCeti.BraidGroup (n + 1) := TauCeti.BraidGroup.sigma (n := n + 1) i
  let b : TauCeti.BraidGroup (n + 1) := TauCeti.BraidGroup.sigma (n := n + 1) j
  have h1 : a * b * a = b * a * b := TauCeti.BraidGroup.sigma_braid hadj
  have h2 : a * b * a⁻¹ = b⁻¹ * a * b := by
    have h := congrArg (fun x ↦ b⁻¹ * x * a⁻¹) h1
    simpa [mul_assoc] using h.symm
  have h3 : a⁻¹ * b⁻¹ * a = b * a⁻¹ * b⁻¹ := by
    have h := congrArg (fun x ↦ a⁻¹ * b⁻¹ * x * a⁻¹ * b⁻¹) h1
    simpa [mul_assoc] using h
  have h4 : a⁻¹ * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * b⁻¹ := by
    have h := congrArg Inv.inv h1
    simpa [mul_inv_rev, mul_assoc] using h
  simp only [List.cons_append, List.nil_append, vassilievExtendAux]
  change (vassilievExtendAux v (acc * a * b * a) w₂ -
      vassilievExtendAux v (acc * a * b * a⁻¹) w₂ -
      (vassilievExtendAux v (acc * a⁻¹ * b * a) w₂ -
        vassilievExtendAux v (acc * a⁻¹ * b * a⁻¹) w₂)) -
    (vassilievExtendAux v (acc * b * a * b) w₂ -
      vassilievExtendAux v (acc * b * a⁻¹ * b) w₂ -
      (vassilievExtendAux v (acc * b⁻¹ * a * b) w₂ -
        vassilievExtendAux v (acc * b⁻¹ * a⁻¹ * b) w₂)) +
    (vassilievExtendAux v (acc * a⁻¹ * b * a) w₂ -
      vassilievExtendAux v (acc * a⁻¹ * b * a⁻¹) w₂ -
      (vassilievExtendAux v (acc * a⁻¹ * b⁻¹ * a) w₂ -
        vassilievExtendAux v (acc * a⁻¹ * b⁻¹ * a⁻¹) w₂)) -
    (vassilievExtendAux v (acc * b * a⁻¹ * b) w₂ -
      vassilievExtendAux v (acc * b * a⁻¹ * b⁻¹) w₂ -
      (vassilievExtendAux v (acc * b⁻¹ * a⁻¹ * b) w₂ -
        vassilievExtendAux v (acc * b⁻¹ * a⁻¹ * b⁻¹) w₂)) = 0
  have ha1 : acc * a * b * a = acc * b * a * b := by simp only [mul_assoc, ← h1]
  have ha2 : acc * a * b * a⁻¹ = acc * b⁻¹ * a * b := by simp only [mul_assoc, ← h2]
  have ha3 : acc * a⁻¹ * b⁻¹ * a = acc * b * a⁻¹ * b⁻¹ := by simp only [mul_assoc, ← h3]
  have ha4 : acc * a⁻¹ * b⁻¹ * a⁻¹ = acc * b⁻¹ * a⁻¹ * b⁻¹ := by simp only [mul_assoc, ← h4]
  rw [ha1, ha2, ha3, ha4]; abel

private theorem vassilievExtendAux_fourTerm_braid {R : Type*} [CommRing R]
    (v : MarkovLinkInvariant R) {n : ℕ} {i j : Fin n}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (acc : TauCeti.BraidGroup (n + 1)) (w₁ w₂ : SingularBraidWord n) :
    vassilievExtendAux v acc (w₁ ++ [.sing i, .pos j, .sing i] ++ w₂) -
      vassilievExtendAux v acc (w₁ ++ [.sing j, .sing i, .pos j] ++ w₂) +
      vassilievExtendAux v acc (w₁ ++ [.neg i, .sing j, .sing i] ++ w₂) -
      vassilievExtendAux v acc (w₁ ++ [.sing j, .neg i, .sing j] ++ w₂) = 0 := by
  induction w₁ generalizing acc with
  | nil => exact vassilievExtendAux_fourTerm_braid_nil v hadj acc w₂
  | cons a w₁ ih =>
    cases a with
    | pos k => exact ih _
    | neg k => exact ih _
    | sing k =>
      simp only [List.cons_append, vassilievExtendAux]
      have hpos := ih (acc * TauCeti.BraidGroup.sigma (n := n + 1) k)
      have hneg := ih (acc * (TauCeti.BraidGroup.sigma (n := n + 1) k)⁻¹)
      have hsub := congrArg₂ (· - ·) hpos hneg
      simp only [sub_self] at hsub
      rw [← hsub]; abel

/-- **Four-term (`4T`) theorem from Artin braid relations:** for adjacent generators `i, j`,
the four singular braid words around a Reidemeister III triple satisfy the exact `4T` identity
for every Markov link invariant `v`. -/
theorem vassilievExtend_fourTerm_braid {R : Type*} [CommRing R]
    (v : MarkovLinkInvariant R) {n : ℕ} {i j : Fin n}
    (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    (w₁ w₂ : SingularBraidWord n) :
    vassilievExtend v (w₁ ++ [.sing i, .pos j, .sing i] ++ w₂) -
      vassilievExtend v (w₁ ++ [.sing j, .sing i, .pos j] ++ w₂) +
      vassilievExtend v (w₁ ++ [.neg i, .sing j, .sing i] ++ w₂) -
      vassilievExtend v (w₁ ++ [.sing j, .neg i, .sing j] ++ w₂) = 0 :=
  vassilievExtendAux_fourTerm_braid v hadj 1 w₁ w₂

/-- Constant invariants lie in the degree-`0` Vassiliev filtration `V_0(R)`. -/
theorem constMarkovLinkInvariant_mem_vassilievFiltration_zero {R : Type*} [CommRing R] (r : R) :
    constMarkovLinkInvariant r ∈ vassilievFiltration 0 R := by
  intro n w hw
  obtain ⟨w₁, i, w₂, rfl⟩ := exists_split_sing_of_singularCount_pos (by omega : 0 < w.singularCount)
  rw [vassilievExtend_append_sing]
  have hconst : ∀ (acc : TauCeti.BraidGroup (n + 1)) (u : SingularBraidWord n),
      u.singularCount = 0 → vassilievExtendAux (constMarkovLinkInvariant r) acc u = r := by
    intro acc u hu
    induction u generalizing acc with
    | nil => rfl
    | cons a u ih =>
      cases a with
      | pos j => exact ih _ hu
      | neg j => exact ih _ hu
      | sing j => simp at hu
  rw [SingularBraidWord.singularCount_append, SingularBraidWord.singularCount_cons_sing] at hw
  rw [vassilievExtend_def, vassilievExtend_def, hconst 1 _ (by simp; omega),
    hconst 1 _ (by simp; omega), sub_self]

/-- The `k`-th coefficient of the Seifert-matrix Conway polynomial as a `ℤ`-valued Markov link
invariant. -/
noncomputable def conwayCoeffInvariant (k : ℕ) : MarkovLinkInvariant ℤ :=
  ⟨fun β ↦ β.conwayPolynomial.coeff k, fun _ _ h ↦ congrArg (·.coeff k) h.conwayPolynomial_eq⟩

@[simp] theorem conwayCoeffInvariant_apply (k : ℕ) (β : TauCeti.MarkovBraid) :
    (conwayCoeffInvariant k).1 β = β.conwayPolynomial.coeff k := by rfl

/-- The **Casson knot invariant** `c_2` (degree-`2` Conway coefficient) as a Markov link
invariant. -/
noncomputable abbrev cassonKnotInvariant : MarkovLinkInvariant ℤ := conwayCoeffInvariant 2

private theorem vassilievExtendAux_conwayCoeffInvariant {n : ℕ}
    (w : SingularBraidWord n) (acc : TauCeti.BraidGroup (n + 1)) (k : ℕ) :
    vassilievExtendAux (conwayCoeffInvariant k) acc w =
      (Polynomial.X ^ w.singularCount *
        (⟨n, acc * w.smoothWord.toBraid⟩ : TauCeti.MarkovBraid).conwayPolynomial).coeff k := by
  induction w generalizing acc with
  | nil =>
    rw [SingularBraidWord.singularCount_nil, SingularBraidWord.smoothWord_nil,
      TauCeti.BraidWord.toBraid_nil (n := n + 1), mul_one, pow_zero, one_mul]
    rfl
  | cons a w ih =>
    cases a with
    | pos i =>
      rw [vassilievExtendAux, SingularBraidWord.singularCount_cons_pos,
        SingularBraidWord.smoothWord_cons_pos, TauCeti.BraidWord.toBraid_cons (n := n + 1)]
      simp only [Units.val_one, zpow_one, ← mul_assoc]
      exact ih (acc * TauCeti.BraidGroup.sigma (n := n + 1) i)
    | neg i =>
      rw [vassilievExtendAux, SingularBraidWord.singularCount_cons_neg,
        SingularBraidWord.smoothWord_cons_neg, TauCeti.BraidWord.toBraid_cons (n := n + 1)]
      simp only [Units.val_neg, Units.val_one, zpow_neg_one, ← mul_assoc]
      exact ih (acc * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹)
    | sing i =>
      simp only [vassilievExtendAux, SingularBraidWord.singularCount_cons_sing,
        SingularBraidWord.smoothWord_cons_sing]
      rw [ih (acc * TauCeti.BraidGroup.sigma (n := n + 1) i),
        ih (acc * (TauCeti.BraidGroup.sigma (n := n + 1) i)⁻¹), ← Polynomial.coeff_sub,
        ← mul_sub,
        TauCeti.MarkovBraid.conwayPolynomial_skein acc (SingularBraidWord.smoothWord w).toBraid i,
        ← mul_assoc, ← pow_succ]

/-- **Skein formula for the Vassiliev extension of Conway coefficients:** resolving `m` singular
crossings multiplies the Conway polynomial of the smoothed braid by `X^m`. -/
theorem vassilievExtend_conwayCoeffInvariant (k : ℕ) {n : ℕ} (w : SingularBraidWord n) :
    vassilievExtend (conwayCoeffInvariant k) w =
      (Polynomial.X ^ w.singularCount *
        (⟨n, w.smoothWord.toBraid⟩ : TauCeti.MarkovBraid).conwayPolynomial).coeff k := by
  simpa only [vassilievExtend_def, one_mul] using vassilievExtendAux_conwayCoeffInvariant w 1 k

/-- **Finite-type theorem for all Conway coefficients:** `c_k` is a Vassiliev invariant of
degree at most `k` for every `k : ℕ`. -/
theorem conwayCoeffInvariant_mem_vassilievFiltration (k : ℕ) :
    conwayCoeffInvariant k ∈ vassilievFiltration k ℤ := by
  intro n w hw
  rw [vassilievExtend_conwayCoeffInvariant, hw, Polynomial.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr (by omega)

/-- The Casson invariant `c_2` belongs to `V_2(ℤ)`. -/
theorem cassonKnotInvariant_mem_vassilievFiltration_two :
    cassonKnotInvariant ∈ vassilievFiltration 2 ℤ :=
  conwayCoeffInvariant_mem_vassilievFiltration 2

/-- On the 2-singular trefoil braid word `[τ₀, τ₀, σ₀]`, the Casson extension evaluates to `1`. -/
theorem vassilievExtend_cassonKnotInvariant_trefoilSing :
    vassilievExtend cassonKnotInvariant
      ([.sing (0 : Fin 1), .sing 0, .pos 0] : SingularBraidWord 1) = 1 := by
  rw [cassonKnotInvariant, vassilievExtend_conwayCoeffInvariant]
  have hsc : SingularBraidWord.singularCount
      ([.sing (0 : Fin 1), .sing 0, .pos 0] : SingularBraidWord 1) = 2 := by rfl
  have hsw : (SingularBraidWord.smoothWord
      ([.sing (0 : Fin 1), .sing 0, .pos 0] : SingularBraidWord 1)).toBraid =
      TauCeti.BraidGroup.sigma (n := 2) (Fin.last 0) := by
    rw [SingularBraidWord.smoothWord_cons_sing, SingularBraidWord.smoothWord_cons_sing,
      SingularBraidWord.smoothWord_cons_pos, SingularBraidWord.smoothWord_nil,
      TauCeti.BraidWord.toBraid_cons (n := 2), TauCeti.BraidWord.toBraid_nil (n := 2)]
    simp
  rw [hsc, hsw, TauCeti.markovEquiv_sigma_last_one_one.conwayPolynomial_eq,
    TauCeti.MarkovBraid.conwayPolynomial_one 0]
  simp

/-- **Strict degree-2 separation:** the Casson invariant `c_2` does not lie in `V_1(ℤ)`. -/
theorem cassonKnotInvariant_not_mem_vassilievFiltration_one :
    cassonKnotInvariant ∉ vassilievFiltration 1 ℤ := by
  intro h
  have h0 := h ([.sing (0 : Fin 1), .sing 0, .pos 0] : SingularBraidWord 1) (by rfl)
  rw [vassilievExtend_cassonKnotInvariant_trefoilSing] at h0
  exact one_ne_zero h0

/-- **Non-triviality on knots:** the Casson invariant distinguishes the right-handed trefoil
from the unknot. -/
theorem cassonKnotInvariant_trefoil_ne_unknot :
    cassonKnotInvariant.1 ⟨1, TauCeti.BraidGroup.sigma 0 ^ 3⟩ ≠
      cassonKnotInvariant.1 ⟨0, 1⟩ := by
  simp [cassonKnotInvariant, TauCeti.MarkovBraid.conwayPolynomial_sigma_pow_three,
    TauCeti.MarkovBraid.conwayPolynomial_one]

/-! ### 3. Bar-Natan's Metric (Quadratic) Lie Algebra Weight Systems -/
/-- A **metric (quadratic) Lie algebra form**: a symmetric, nondegenerate, `ad`-invariant
bilinear form `B` on a Lie algebra `𝔤` over a field `𝕜`. -/
@[expose] def IsMetricLieForm {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]
    (B : LinearMap.BilinForm 𝕜 𝔤) : Prop :=
  B.IsSymm ∧ B.Nondegenerate ∧ ∀ x y z : 𝔤, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0

@[simp] theorem isMetricLieForm_iff {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]
    (B : LinearMap.BilinForm 𝕜 𝔤) :
    IsMetricLieForm B ↔ B.IsSymm ∧ B.Nondegenerate ∧ ∀ x y z : 𝔤, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0 :=
  Iff.rfl
section MetricLieHelpers
private theorem pair_matching_closed {α : Type*} [DecidableEq α] (p : PerfectMatching α)
    (x k : α) : p.val k ∈ ({x, p.val x} : Finset α) ↔ k ∈ ({x, p.val x} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (p.apply_eq_of_apply_eq h1).symm)
      (fun h2 ↦ Or.inl (p.val.injective h2)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (congrArg p.val h1))
      (fun h2 ↦ Or.inl (p.apply_eq_of_apply_eq h2.symm))⟩
variable {𝕜 𝔤 W ι : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤] [AddCommGroup W] [Module 𝕜 W]
  [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm 𝕜 𝔤}
private theorem casimir_symm (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤)
    (f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] W) :
    ∑ i, f (b i) (B.dualBasis hB.2.1 b i) = ∑ i, f (B.dualBasis hB.2.1 b i) (b i) := by
  have hdd : ∀ i, B.dualBasis hB.2.1 (B.dualBasis hB.2.1 b) i = b i := fun i ↦
    sub_eq_zero.mp (hB.2.1.1 _ fun v ↦ by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; let b' := B.dualBasis hB.2.1 b
      rw [← b'.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
        map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [map_smul]; congr 1
        rw [LinearMap.BilinForm.apply_dualBasis_left, hB.1.eq (b i) (b' j),
          LinearMap.BilinForm.apply_dualBasis_left]; simp [eq_comm])
  exact (f.sum_apply_dualBasis_eq hB.2.1 b (B.dualBasis hB.2.1 b)).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [hdd i])

private theorem casimir_ad_invariant (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤)
    (f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] W) (x : 𝔤) :
    ∑ i, (f ⁅x, b i⁆ (B.dualBasis hB.2.1 b i) + f (b i) ⁅x, B.dualBasis hB.2.1 b i⁆) = 0 := by
  let adx : 𝔤 →ₗ[𝕜] 𝔤 := LieAlgebra.ad 𝕜 𝔤 x
  have hadj : LinearMap.IsAdjointPair B B (⇑(-adx)) (⇑adx) := fun y z ↦ by
    change B (-⁅x, y⁆) z = B y ⁅x, z⁆; rw [map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_left (hB.2.2 x y z)
  have h := f.sum_apply_dualBasis_of_isAdjointPair hB.2.1 b hadj
  change ∑ i, f ⁅x, b i⁆ (B.dualBasis hB.2.1 b i) =
    ∑ i, f (b i) (-⁅x, B.dualBasis hB.2.1 b i⁆) at h
  simp only [map_neg] at h; rw [Finset.sum_add_distrib, h, Finset.sum_neg_distrib, neg_add_cancel]

private noncomputable def traceSandwichBilin (V : Type*) [AddCommGroup V] [Module 𝕜 V]
    [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V] (A B C : Module.End 𝕜 V) : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] 𝕜 :=
  let ρ := LieModule.toEnd 𝕜 𝔤 V
  LinearMap.mk₂ 𝕜 (fun x y ↦ LinearMap.trace 𝕜 V (A * ρ x * B * ρ y * C))
    (fun _ _ _ ↦ by simp [mul_add, add_mul])
    (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add, add_mul])
    (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])

private noncomputable def chordEval (V : Type*) {α : Type*} [AddCommGroup V] [Module 𝕜 V]
    [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V] (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤)
    (pm : PerfectMatching α) (o : α → Bool) (ho : ∀ a, o (pm.val a) = !(o a))
    (c : {a : α // o a = true} → ι) (a : α) : Module.End 𝕜 V :=
  LieModule.toEnd 𝕜 𝔤 V (if h : o a = true then b (c ⟨a, h⟩)
    else B.dualBasis hB.2.1 b (c ⟨pm.val a, by rw [ho]; cases hh : o a <;> simp_all⟩))

private noncomputable def lieWeightOriented (V : Type*) {α : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V] (hB : IsMetricLieForm B)
    (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (l : List α) (o : α → Bool)
    (ho : ∀ a, o (pm.val a) = !(o a)) : 𝕜 :=
  ∑ c : {a : α // o a = true} → ι, LinearMap.trace 𝕜 V ((l.map (chordEval V hB b pm o ho c)).prod)

private theorem list_nodup_split_two {α : Type*} {l : List α} (hnd : l.Nodup) {u v : α}
    (hu : u ∈ l) (hv : v ∈ l) (huv : u ≠ v) :
    (∃ l₁ l₂ l₃, l = l₁ ++ u :: l₂ ++ v :: l₃ ∧
      u ∉ l₁ ∧ u ∉ l₂ ∧ u ∉ l₃ ∧ v ∉ l₁ ∧ v ∉ l₂ ∧ v ∉ l₃) ∨
    (∃ l₁ l₂ l₃, l = l₁ ++ v :: l₂ ++ u :: l₃ ∧
      u ∉ l₁ ∧ u ∉ l₂ ∧ u ∉ l₃ ∧ v ∉ l₁ ∧ v ∉ l₂ ∧ v ∉ l₃) := by
  have h1 : ∀ {x y : α} {a b c : List α}, (a ++ x :: (b ++ y :: c)).Nodup →
      x ∉ a ∧ x ∉ b ∧ x ∉ c ∧ y ∉ a ∧ y ∉ b ∧ y ∉ c := fun h ↦ by
    rw [List.nodup_append] at h; obtain ⟨_, h2, hd1⟩ := h
    rw [List.nodup_cons, List.mem_append, List.mem_cons, not_or, not_or] at h2
    obtain ⟨⟨hxb, _, hxc⟩, h3⟩ := h2; rw [List.nodup_append] at h3; obtain ⟨_, h4, hd2⟩ := h3
    exact ⟨fun ha ↦ hd1 _ ha _ (by simp) rfl, hxb, hxc, fun ha ↦ hd1 _ ha _ (by simp) rfl,
      fun hb ↦ hd2 _ hb _ (by simp) rfl, (List.nodup_cons.mp h4).1⟩
  obtain ⟨a, r, rfl⟩ := List.mem_iff_append.mp hu
  have hv' := hv; simp only [List.mem_append, List.mem_cons] at hv'
  rcases hv' with hva | rfl | hvr
  · obtain ⟨a₁, a₂, rfl⟩ := List.mem_iff_append.mp hva
    obtain ⟨hv1, hv2, hv3, hu1, hu2, hu3⟩ := h1 (by simpa [List.append_assoc] using hnd)
    exact Or.inr ⟨a₁, a₂, r, by simp [List.append_assoc], hu1, hu2, hu3, hv1, hv2, hv3⟩
  · exact absurd rfl huv
  · obtain ⟨r₁, r₂, rfl⟩ := List.mem_iff_append.mp hvr
    obtain ⟨hu1, hu2, hu3, hv1, hv2, hv3⟩ := h1 hnd
    exact Or.inl ⟨a, r₁, r₂, by simp [List.append_assoc], hu1, hu2, hu3, hv1, hv2, hv3⟩

private theorem trace_prod_split {V α : Type*} [AddCommGroup V] [Module 𝕜 V]
    [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V] {l₁ l₂ l₃ : List α} {u v : α}
    {g f : α → Module.End 𝕜 V} {xu xv : 𝔤}
    (h1 : ∀ a ∈ l₁, g a = f a) (h2 : ∀ a ∈ l₂, g a = f a) (h3 : ∀ a ∈ l₃, g a = f a)
    (hu : g u = LieModule.toEnd 𝕜 𝔤 V xu) (hv : g v = LieModule.toEnd 𝕜 𝔤 V xv) :
    LinearMap.trace 𝕜 V (((l₁ ++ u :: l₂ ++ v :: l₃).map g).prod) =
      traceSandwichBilin V (l₁.map f).prod (l₂.map f).prod (l₃.map f).prod xu xv := by
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    List.map_congr_left h1, List.map_congr_left h2, List.map_congr_left h3, hu, hv,
    traceSandwichBilin, LinearMap.mk₂_apply, mul_assoc]

private theorem lieWeightOriented_flip (V : Type*) {α : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V]
    (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (l : List α)
    (hnd : l.Nodup) (hcov : ∀ a, a ∈ l) (o : α → Bool) (ho : ∀ a, o (pm.val a) = !(o a))
    (x : α) (hx : o x = true) :
    let o' : α → Bool := fun a ↦ if a = x ∨ a = pm.val x then !(o a) else o a
    have ho' : ∀ a, o' (pm.val a) = !(o' a) := fun a ↦ by
      have hm := pair_matching_closed pm x a
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      by_cases ha : a = x ∨ a = pm.val x <;>
        [simp only [o', ha, hm.mpr ha, ↓reduceIte, ho, Bool.not_not];
         simp only [o', ha, mt hm.mp ha, ↓reduceIte, ho]]
    lieWeightOriented V hB b pm l o ho = lieWeightOriented V hB b pm l o' ho' := by
  intro o' ho'; let b' := B.dualBasis hB.2.1 b; let ρ := LieModule.toEnd 𝕜 𝔤 V
  have hmx : o (pm.val x) = false := (by rw [ho, hx]; rfl)
  have hx' : o' (pm.val x) = true := by simp [o', hmx]
  have hmx' : o' x = false := by simp [o', hx]
  let S := {a : α // o a = true}; let S' := {a : α // o' a = true}; let R := {a : S // a.1 ≠ x}
  let e1 : (S → ι) ≃ (R → ι) × ι :=
    { toFun := fun c ↦ (fun y ↦ c y.1, c ⟨x, hx⟩)
      invFun := fun ⟨h, i⟩ a ↦ if ha : a.1 = x then i else h ⟨a, ha⟩
      left_inv := fun c ↦ funext fun a ↦ by
        by_cases ha : a.1 = x; · obtain rfl : a = ⟨x, hx⟩ := Subtype.ext ha; simp
        simp [ha]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun y ↦ by simp [y.2]) (by simp) }
  let e2 : (S' → ι) ≃ (R → ι) × ι :=
    { toFun := fun c ↦ (fun y ↦ c ⟨y.1.1, by
          have hne : y.1.1 ≠ pm.val x := fun h ↦ by have := y.1.2; simp_all
          simp [o', y.2, hne, y.1.2]⟩, c ⟨pm.val x, hx'⟩)
      invFun := fun ⟨h, i⟩ a ↦ if ha : a.1 = pm.val x then i else h ⟨⟨a.1, by
          have hne : a.1 ≠ x := fun h1 ↦ by have := a.2; simp_all
          simpa [o', hne, ha] using a.2⟩, fun h1 ↦ by have := a.2; simp_all⟩
      left_inv := fun c ↦ funext fun a ↦ by
        by_cases ha : a.1 = pm.val x; · obtain rfl : a = ⟨pm.val x, hx'⟩ := Subtype.ext ha; simp
        simp [ha]
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun y ↦ by
        have hne : y.1.1 ≠ pm.val x := fun h1 ↦ by have := y.1.2; simp_all
        simp [hne]) (by simp) }
  rw [lieWeightOriented, lieWeightOriented, ← Equiv.sum_comp e1.symm, ← Equiv.sum_comp e2.symm,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  let frest : α → Module.End 𝕜 V := fun a ↦
    if ha : a = x ∨ a = pm.val x then 1
    else if hu : o a = true then ρ (b (h ⟨⟨a, hu⟩, fun h1 ↦ ha (Or.inl h1)⟩))
    else ρ (b' (h ⟨⟨pm.val a, by rw [ho]; cases hh : o a <;> simp_all⟩,
      fun h1 ↦ ha (Or.inr (pm.apply_eq_of_apply_eq h1).symm)⟩))
  have hag : ∀ (i : ι) (a : α), a ≠ x → a ≠ pm.val x →
      chordEval V hB b pm o ho (e1.symm (h, i)) a = frest a ∧
      chordEval V hB b pm o' ho' (e2.symm (h, i)) a = frest a := fun i a h1 h2 ↦ by
    have ha : ¬ (a = x ∨ a = pm.val x) := fun h0 ↦ h0.elim h1 h2
    have hpm1 : pm.val a ≠ x := fun h0 ↦ h2 (pm.apply_eq_of_apply_eq h0).symm
    have hpm2 : pm.val a ≠ pm.val x := fun h0 ↦ h1 (pm.val.injective h0)
    by_cases hu : o a = true <;> simp [chordEval, frest, hu, show o' a = o a by simp [o', ha],
      e1, e2, h1, h2, hpm1, hpm2, b', ρ]
  have h1x : ∀ i, chordEval V hB b pm o ho (e1.symm (h, i)) x = ρ (b i) :=
    fun _ ↦ by simp [chordEval, hx, e1, ρ]
  have h1m : ∀ i, chordEval V hB b pm o ho (e1.symm (h, i)) (pm.val x) = ρ (b' i) :=
    fun _ ↦ by simp [chordEval, hmx, pm.apply_apply, e1, b', ρ]
  have h2x : ∀ i, chordEval V hB b pm o' ho' (e2.symm (h, i)) x = ρ (b' i) :=
    fun _ ↦ by simp [chordEval, hmx', e2, b', ρ]
  have h2m : ∀ i, chordEval V hB b pm o' ho' (e2.symm (h, i)) (pm.val x) = ρ (b i) :=
    fun _ ↦ by simp [chordEval, hx', e2, ρ]
  have hm_eq : ∀ {l' : List α}, x ∉ l' → pm.val x ∉ l' → ∀ i,
      (∀ a ∈ l', chordEval V hB b pm o ho (e1.symm (h, i)) a = frest a) ∧
      (∀ a ∈ l', chordEval V hB b pm o' ho' (e2.symm (h, i)) a = frest a) := fun hx' hm' i ↦
    ⟨fun a ha ↦ (hag i a (fun h0 ↦ hx' (h0 ▸ ha)) (fun h0 ↦ hm' (h0 ▸ ha))).1,
     fun a ha ↦ (hag i a (fun h0 ↦ hx' (h0 ▸ ha)) (fun h0 ↦ hm' (h0 ▸ ha))).2⟩
  rcases list_nodup_split_two hnd (hcov x) (hcov (pm.val x)) (pm.apply_ne x).symm with
      ⟨l₁, l₂, l₃, rfl, hx1, hx2, hx3, hm1, hm2, hm3⟩ |
      ⟨l₁, l₂, l₃, rfl, hx1, hx2, hx3, hm1, hm2, hm3⟩
  · exact (Finset.sum_congr rfl fun i _ ↦ trace_prod_split (hm_eq hx1 hm1 i).1 (hm_eq hx2 hm2 i).1
      (hm_eq hx3 hm3 i).1 (h1x i) (h1m i)).trans ((casimir_symm hB b _).trans
        (Finset.sum_congr rfl fun i _ ↦ (trace_prod_split (hm_eq hx1 hm1 i).2 (hm_eq hx2 hm2 i).2
          (hm_eq hx3 hm3 i).2 (h2x i) (h2m i)).symm))
  · exact (Finset.sum_congr rfl fun i _ ↦ trace_prod_split (hm_eq hx1 hm1 i).1 (hm_eq hx2 hm2 i).1
      (hm_eq hx3 hm3 i).1 (h1m i) (h1x i)).trans ((casimir_symm hB b _).symm.trans
        (Finset.sum_congr rfl fun i _ ↦ (trace_prod_split (hm_eq hx1 hm1 i).2 (hm_eq hx2 hm2 i).2
          (hm_eq hx3 hm3 i).2 (h2m i) (h2x i)).symm))

private theorem lieWeightOriented_orient_indep (V : Type*) {α : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V]
    (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (l : List α)
    (hnd : l.Nodup) (hcov : ∀ a, a ∈ l) (o₁ o₂ : α → Bool)
    (h1 : ∀ a, o₁ (pm.val a) = !(o₁ a)) (h2 : ∀ a, o₂ (pm.val a) = !(o₂ a)) :
    lieWeightOriented V hB b pm l o₁ h1 = lieWeightOriented V hB b pm l o₂ h2 := by
  suffices h : ∀ k (o₁ : α → Bool) (h1 : ∀ a, o₁ (pm.val a) = !(o₁ a)),
      (Finset.univ.filter fun a ↦ o₁ a ≠ o₂ a).card ≤ k →
      lieWeightOriented V hB b pm l o₁ h1 = lieWeightOriented V hB b pm l o₂ h2 from
    h _ o₁ h1 le_rfl
  intro k; induction k with
  | zero =>
    intro o₁ h1 hc; obtain rfl : o₁ = o₂ := funext fun a ↦ by
      by_contra hne
      have : 0 < (Finset.univ.filter fun x ↦ o₁ x ≠ o₂ x).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    rfl
  | succ k ih =>
    intro o₁ h1 hc; by_cases h0 : (Finset.univ.filter fun a ↦ o₁ a ≠ o₂ a).card = 0
    · exact ih o₁ h1 (by omega)
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hyne : o₁ y ≠ o₂ y := (Finset.mem_filter.mp hy).2
      let x := if o₁ y = true then y else pm.val y
      have hx : o₁ x = true := by
        dsimp only [x]; split_ifs with h <;> [exact h; (rw [h1]; cases ho : o₁ y <;> simp_all)]
      have hxne : o₁ x ≠ o₂ x := by
        dsimp only [x]; split_ifs with h <;>
        [exact hyne; (rw [h1, h2]; exact fun _ ↦ hyne (by cases o₁ y <;> cases o₂ y <;> simp_all))]
      let o₁' : α → Bool := fun a ↦ if a = x ∨ a = pm.val x then !(o₁ a) else o₁ a
      have hsub : (Finset.univ.filter fun a ↦ o₁' a ≠ o₂ a) ⊂
          (Finset.univ.filter fun a ↦ o₁ a ≠ o₂ a) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            by_cases hax : a = x ∨ a = pm.val x
            · rcases hax with rfl | rfl
              · exact hxne
              · rw [h1, h2]; exact fun _ ↦ hxne (by cases o₁ x <;> cases o₂ x <;> simp_all)
            · simpa [o₁', hax] using (Finset.mem_filter.mp ha).2⟩,
          fun hEq ↦ by
            have hxmem : x ∈ Finset.univ.filter (fun a ↦ o₁ a ≠ o₂ a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne⟩
            rw [← hEq] at hxmem; have hc' := (Finset.mem_filter.mp hxmem).2
            simp only [o₁', true_or, ↓reduceIte, hx, Bool.not_true] at hc'
            cases ho2 : o₂ x <;> [exact hc' ho2.symm; exact hxne (hx.trans ho2.symm)]⟩
      exact (lieWeightOriented_flip V hB b pm l hnd hcov o₁ h1 x hx).trans
        (ih o₁' _ (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub) hc)))

private theorem lieWeightOriented_congr (V : Type*) {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [AddCommGroup V] [Module 𝕜 V]
    [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V] (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤)
    (e : α ≃ β) (pm : PerfectMatching α) (l : List α) (o : β → Bool)
    (ho : ∀ y, o ((PerfectMatching.congr e pm).val y) = !(o y)) :
    lieWeightOriented V hB b (PerfectMatching.congr e pm) (l.map e) o ho =
      lieWeightOriented V hB b pm l (fun a ↦ o (e a)) (fun a ↦ by
        simpa [PerfectMatching.congr_val_apply] using ho (e a)) := by
  let eS : {a : α // o (e a) = true} ≃ {y : β // o y = true} :=
    { toFun := fun a ↦ ⟨e a.1, a.2⟩, invFun := fun y ↦ ⟨e.symm y.1, by simpa using y.2⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [lieWeightOriented, lieWeightOriented, ← Equiv.sum_comp (Equiv.arrowCongr eS (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 2; rw [List.map_map]; refine List.map_congr_left fun a _ ↦ ?_
  by_cases ha : o (e a) = true <;> simp [chordEval, Function.comp_def, ha, eS]

private theorem lieWeightOriented_cyclic (V : Type*) {α : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V]
    (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤) (pm : PerfectMatching α) (a : α) (t : List α)
    (o : α → Bool) (ho : ∀ x, o (pm.val x) = !(o x)) :
    lieWeightOriented V hB b pm (t ++ [a]) o ho = lieWeightOriented V hB b pm (a :: t) o ho :=
  Finset.sum_congr rfl fun _ _ ↦ by
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, LinearMap.trace_mul_comm]

private def stdOrient {N : ℕ} (p : PerfectMatching (Fin N)) : Fin N → Bool :=
  fun k ↦ decide (k < p.val k)

private theorem stdOrient_matching {N : ℕ} (p : PerfectMatching (Fin N)) (k : Fin N) :
    stdOrient p (p.val k) = !(stdOrient p k) := by
  dsimp only [stdOrient]; by_cases h : k < p.val k
  · rw [decide_eq_true h, decide_eq_false (by rw [p.apply_apply]; exact lt_asymm h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by
      rw [p.apply_apply]; exact lt_of_le_of_ne (not_lt.mp h) (p.apply_ne k))]; rfl

private theorem lieWeightOriented_cyclicShift (V : Type*) {n : ℕ} [AddCommGroup V] [Module 𝕜 V]
    [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V] (hB : IsMetricLieForm B) (b : Module.Basis ι 𝕜 𝔤)
    (p : PerfectMatching (Fin (2 * n))) :
    lieWeightOriented V hB b p (List.finRange (2 * n)) (stdOrient p) (stdOrient_matching p) =
      lieWeightOriented V hB b p.cyclicShift (List.finRange (2 * n))
        (stdOrient p.cyclicShift) (stdOrient_matching p.cyclicShift) := by
  cases n with
  | zero => rw [show p.cyclicShift = p from Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)]
  | succ m =>
    let n' := 2 * m + 1; let r := finRotate (n' + 1); let L := List.finRange (n' + 1)
    have hcs : PerfectMatching.congr r.symm p = p.cyclicShift := Subtype.ext (Equiv.ext fun i ↦ by
      simp [PerfectMatching.cyclicShift_val_apply, r])
    have hfr_map : L.map r =
        ((List.finRange n').map fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin (n' + 1))) ++ [0] :=
      List.ext_getElem (by simp [L]) fun j hj _ ↦ by
        rw [List.getElem_map, List.getElem_finRange]; by_cases hl : j < n'
        · rw [List.getElem_append_left (by simp [hl]), List.getElem_map, List.getElem_finRange]
          exact Fin.ext (coe_finRotate_of_ne_last (by simp [Fin.ext_iff, Fin.last]; omega))
        · have hj' : j = n' := by simp [L] at hj; omega
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, hj', Nat.sub_self,
            List.getElem_singleton]
          exact finRotate_last (n := n')
    have hfr_cons : L =
        0 :: ((List.finRange n').map fun j ↦ (⟨j.1 + 1, by omega⟩ : Fin (n' + 1))) :=
      List.ext_getElem (by simp [L]) fun j hj _ ↦ by cases j <;> simp [L, List.getElem_finRange]
    have h1 : lieWeightOriented V hB b p L (stdOrient p) (stdOrient_matching p) =
        lieWeightOriented V hB b p (L.map r) (stdOrient p) (stdOrient_matching p) := by
      rw [hfr_map, lieWeightOriented_cyclic, ← hfr_cons]
    have h2 := lieWeightOriented_orient_indep V hB b p (L.map r)
      ((List.nodup_finRange (n' + 1)).map r.injective)
      (fun a ↦ List.mem_map.mpr ⟨r.symm a, List.mem_finRange _, r.apply_symm_apply a⟩)
      (stdOrient p) (fun a ↦ stdOrient (PerfectMatching.congr r.symm p) (r.symm a))
      (stdOrient_matching p) (fun a ↦ by
        simpa [PerfectMatching.congr_val_apply] using
          stdOrient_matching (PerfectMatching.congr r.symm p) (r.symm a))
    have h3 := (lieWeightOriented_congr V hB b r.symm p (L.map r)
      (stdOrient (PerfectMatching.congr r.symm p))
      (stdOrient_matching (PerfectMatching.congr r.symm p))).symm
    refine h1.trans (h2.trans (h3.trans ?_))
    rw [show (L.map r).map r.symm = L by rw [List.map_map]; simp [Function.comp_def]]
    generalize PerfectMatching.congr r.symm p = q at hcs ⊢; subst hcs; rfl

private def modelOrient {m : ℕ} (ρ : PerfectMatching (Fin (2 * m))) :
    Combinatorics.FourTermConfig.ModelDart m → Bool
  | none => false | some (Sum.inl ⟨0, _⟩) => true | some (Sum.inl ⟨1, _⟩) => true
  | some (Sum.inl ⟨2, _⟩) => false | some (Sum.inr u) => decide (u < ρ.val u)
end MetricLieHelpers
/-- **Bar-Natan's Lie representation weight system** for a metric Lie algebra `(𝔤, B)` and `V`. -/
noncomputable def lieRepWeightSystem {n : ℕ} {𝕜 𝔤 V : Type*} [Field 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] [FiniteDimensional 𝕜 𝔤] [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V]
    [LieModule 𝕜 𝔤 V] {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) :
    ChordDiagram n → 𝕜 :=
  Quotient.lift (fun p : PerfectMatching (Fin (2 * n)) ↦
      lieWeightOriented V hB (Module.finBasis 𝕜 𝔤) p (List.finRange (2 * n))
        (stdOrient p) (stdOrient_matching p)) fun p q hpq ↦ by
    obtain ⟨k, rfl⟩ := (PerfectMatching.cyclicEquiv_iff n p q).mp hpq; clear hpq
    induction k generalizing p with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, ← ih p.cyclicShift]
      exact lieWeightOriented_cyclicShift V hB (Module.finBasis 𝕜 𝔤) p

/-- **Bar-Natan's four-term theorem** for any Lie representation `V` of `(𝔤, B)`. -/
theorem lieRepWeightSystem_satisfies_fourTerm {n : ℕ} {𝕜 𝔤 V : Type*} [Field 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] [FiniteDimensional 𝕜 𝔤] [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V]
    [LieModule 𝕜 𝔤 V] {B : LinearMap.BilinForm 𝕜 𝔤} (hB : IsMetricLieForm B) :
    Combinatorics.SatisfiesFourTerm (lieRepWeightSystem (n := n) (V := V) hB) := by
  intro c₁ c₂ c₃ c₄ h; rw [Combinatorics.isFourTermTuple_def] at h
  obtain ⟨m, rfl, cfg, rfl, rfl, rfl, rfl⟩ := h
  let b := Module.finBasis 𝕜 𝔤; let b' := B.dualBasis hB.2.1 b
  let ι := Fin (Module.finrank 𝕜 𝔤); let ρ := LieModule.toEnd 𝕜 𝔤 V
  let pm := Combinatorics.FourTermConfig.modelMatching cfg.matching
  let mOrd := modelOrient cfg.matching
  have hmOrd : ∀ d, mOrd (pm.val d) = !(mOrd d) := fun d ↦ by
    rcases d with _ | (r | u)
    · simp [pm, mOrd, modelOrient, Combinatorics.FourTermConfig.modelMatching_none]
    · fin_cases r <;> simp [pm, mOrd, modelOrient,
        Combinatorics.FourTermConfig.modelMatching_inl_zero,
        Combinatorics.FourTermConfig.modelMatching_inl_one,
        Combinatorics.FourTermConfig.modelMatching_inl_two]
    · simpa [pm, mOrd, modelOrient, stdOrient, Combinatorics.FourTermConfig.modelMatching_inr] using
        stdOrient_matching cfg.matching u
  have hstep : ∀ idx : Fin 4, lieRepWeightSystem (V := V) hB (cfg.chordDiagram idx) =
      lieWeightOriented V hB b pm (cfg.dartList idx) mOrd hmOrd := fun idx ↦ by
    rw [cfg.chordDiagram_def]; let e := cfg.dartEquiv idx
    have hmap : (List.finRange (2 * (m + 2))).map e = cfg.dartList idx :=
      List.ext_getElem (by simp [cfg.length_dartList]) fun k hk _ ↦ by
        simp [List.getElem_finRange, e, cfg.dartEquiv_apply]
    have hpm : pm = PerfectMatching.congr e (cfg.diagram idx) := Subtype.ext (Equiv.ext fun x ↦ by
      rw [PerfectMatching.congr_val_apply, cfg.diagram_def idx, PerfectMatching.congr_val_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    calc lieRepWeightSystem (V := V) hB (Combinatorics.ChordDiagram.mk (cfg.diagram idx))
        = lieWeightOriented V hB b (cfg.diagram idx) (List.finRange (2 * (m + 2)))
            (fun k ↦ mOrd (e k)) (fun k ↦ by
              rw [((cfg.diagram_val_eq_iff idx k _).mp rfl).symm]; exact hmOrd (e k)) :=
          lieWeightOriented_orient_indep V hB b _ _ (List.nodup_finRange _) List.mem_finRange
            _ _ (stdOrient_matching (cfg.diagram idx)) _
      _ = lieWeightOriented V hB b (PerfectMatching.congr e (cfg.diagram idx))
            ((List.finRange (2 * (m + 2))).map e) mOrd (by rw [← hpm]; exact hmOrd) :=
          (lieWeightOriented_congr V hB b e (cfg.diagram idx) _ mOrd _).symm
      _ = lieWeightOriented V hB b pm (cfg.dartList idx) mOrd hmOrd := by simp only [hmap, ← hpm]
  rw [hstep 0, hstep 1, hstep 2, hstep 3]
  let S := {d : Combinatorics.FourTermConfig.ModelDart m // mOrd d = true}
  let Lbg := {u : Fin (2 * m) // u < cfg.matching.val u}
  let eS : (S → ι) ≃ ((Lbg → ι) × ι) × ι :=
    { toFun := fun c ↦ ((fun u ↦ c ⟨some (Sum.inr u.1), decide_eq_true u.2⟩,
          c ⟨some (Sum.inl 0), rfl⟩), c ⟨some (Sum.inl 1), rfl⟩)
      invFun := fun ⟨⟨cbg, i₀⟩, j⟩ d ↦ match d with
        | ⟨some (Sum.inl ⟨0, _⟩), _⟩ => i₀ | ⟨some (Sum.inl ⟨1, _⟩), _⟩ => j
        | ⟨some (Sum.inr u), hu⟩ => cbg ⟨u, of_decide_eq_true hu⟩
        | ⟨none, h⟩ => absurd h Bool.false_ne_true
        | ⟨some (Sum.inl ⟨2, _⟩), h⟩ => absurd h Bool.false_ne_true
      left_inv := fun c ↦ funext fun ⟨d, hd⟩ ↦ by
        rcases d with _ | (r | u)
        · exact absurd hd Bool.false_ne_true
        · fin_cases r <;> [rfl; rfl; exact absurd hd Bool.false_ne_true]
        · rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hre : ∀ idx : Fin 4, lieWeightOriented V hB b pm (cfg.dartList idx) mOrd hmOrd =
      ∑ cbg : Lbg → ι, ∑ i₀ : ι, ∑ j : ι, LinearMap.trace 𝕜 V
        (((cfg.dartList idx).map (chordEval V hB b pm mOrd hmOrd (eS.symm ((cbg, i₀), j)))).prod) :=
    fun idx ↦ by
      rw [lieWeightOriented, ← Equiv.sum_comp eS.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [hre 0, hre 1, hre 2, hre 3]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun cbg _ ↦ Finset.sum_eq_zero fun i₀ _ ↦ ?_
  let fbg : Fin (2 * m) → Module.End 𝕜 V := fun u ↦
    ρ (if hu : u < cfg.matching.val u then b (cbg ⟨u, hu⟩)
       else b' (cbg ⟨cfg.matching.val u, by
         rw [cfg.matching.apply_apply]
         exact lt_of_le_of_ne (not_lt.mp hu) (cfg.matching.apply_ne u)⟩))
  have hsum := cfg.sum_eq
  let A := ((List.finRange cfg.a).map fun i ↦ fbg ⟨i.1, by omega⟩).prod
  let B' := ((List.finRange cfg.b).map fun i ↦ fbg ⟨cfg.a + i.1, by omega⟩).prod
  let C := ((List.finRange cfg.c).map fun i ↦ fbg ⟨cfg.a + cfg.b + i.1, by omega⟩).prod
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (casimir_ad_invariant hB b (traceSandwichBilin V (ρ (b i₀) * A) B' C) (b' i₀))
  let g := chordEval V hB b pm mOrd hmOrd (eS.symm ((cbg, i₀), j))
  have hinr : ∀ u : Fin (2 * m), g (some (Sum.inr u)) = fbg u := fun u ↦ by
    by_cases hu : u < cfg.matching.val u <;> simp [g, chordEval, fbg, mOrd, modelOrient, pm, hu,
      Combinatorics.FourTermConfig.modelMatching_inr, eS, b', ρ]
  have ⟨hg0, hgn, hg1, hg2⟩ : g (some (Sum.inl 0)) = ρ (b i₀) ∧ g none = ρ (b' i₀) ∧
      g (some (Sum.inl 1)) = ρ (b j) ∧ g (some (Sum.inl 2)) = ρ (b' j) :=
    ⟨by simp [g, chordEval, mOrd, modelOrient, eS, ρ],
     by simp [g, chordEval, mOrd, modelOrient, pm, Combinatorics.FourTermConfig.modelMatching_none,
       eS, b', ρ],
     by simp [g, chordEval, mOrd, modelOrient, eS, ρ],
     by simp [g, chordEval, mOrd, modelOrient, pm,
       Combinatorics.FourTermConfig.modelMatching_inl_two, eS, b', ρ]⟩
  let MD := Combinatorics.FourTermConfig.ModelDart m
  let sA : List MD := (List.finRange cfg.a).map fun i ↦ some (Sum.inr ⟨i.1, by omega⟩)
  let sB : List MD := (List.finRange cfg.b).map fun i ↦ some (Sum.inr ⟨cfg.a + i.1, by omega⟩)
  let sC : List MD := (List.finRange cfg.c).map fun i ↦
    some (Sum.inr ⟨cfg.a + cfg.b + i.1, by omega⟩)
  let d0 : MD := some (Sum.inl 0); let d1 : MD := some (Sum.inl 1); let d2 : MD := some (Sum.inl 2)
  have ⟨h0, h1, h2, h3⟩ : cfg.dartList 0 = [d0] ++ sA ++ ([none, d1] ++ sB ++ [d2]) ++ sC ∧
      cfg.dartList 1 = [d0] ++ sA ++ ([d1, none] ++ sB ++ [d2]) ++ sC ∧
      cfg.dartList 2 = [d0] ++ sA ++ ([d1] ++ sB ++ [none, d2]) ++ sC ∧
      cfg.dartList 3 = [d0] ++ sA ++ ([d1] ++ sB ++ [d2, none]) ++ sC := ⟨rfl, rfl, rfl, rfl⟩
  change LinearMap.trace 𝕜 V (((cfg.dartList 0).map g).prod) -
    LinearMap.trace 𝕜 V (((cfg.dartList 1).map g).prod) +
    LinearMap.trace 𝕜 V (((cfg.dartList 2).map g).prod) -
    LinearMap.trace 𝕜 V (((cfg.dartList 3).map g).prod) = _
  rw [h0, h1, h2, h3]
  simp only [sA, sB, sC, d0, d1, d2, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, hinr, hg0, hgn, hg1, hg2, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one, traceSandwichBilin, LinearMap.mk₂_apply, LieHom.map_lie, Ring.lie_def, A, B', C, ρ,
    ← map_sub, ← map_add]
  congr 1; simp only [mul_sub, sub_mul, mul_assoc]; abel

/-- **Bar-Natan's quadratic Lie algebra weight system** (adjoint representation `V = 𝔤`). -/
noncomputable def quadraticLieWeightSystem {n : ℕ} {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) : ChordDiagram n → 𝕜 :=
  lieRepWeightSystem (V := 𝔤) hB

theorem quadraticLieWeightSystem_def {n : ℕ} {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) :
    quadraticLieWeightSystem (n := n) hB = lieRepWeightSystem (V := 𝔤) hB := by rfl

/-- **Four-term theorem for quadratic Lie algebra weight systems** (Bar-Natan). -/
theorem quadraticLieWeightSystem_satisfies_fourTerm {n : ℕ} {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) :
    Combinatorics.SatisfiesFourTerm (quadraticLieWeightSystem (n := n) hB) :=
  lieRepWeightSystem_satisfies_fourTerm (V := 𝔤) hB

/-- Bundled `FourTermWeightSystem` attached to a metric Lie algebra `(𝔤, B)`. -/
noncomputable def quadraticLieFourTermWeightSystem {n : ℕ} {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤]
    [LieAlgebra 𝕜 𝔤] [FiniteDimensional 𝕜 𝔤] {B : LinearMap.BilinForm 𝕜 𝔤}
    (hB : IsMetricLieForm B) : FourTermWeightSystem n 𝕜 :=
  ⟨quadraticLieWeightSystem hB, quadraticLieWeightSystem_satisfies_fourTerm hB⟩

/-- **Concrete non-vacuity witness (`𝔰𝔩₂`):** over any characteristic-zero field `𝕜`, the Killing
form on `𝔰𝔩₂(𝕜)` is a metric Lie form whose quadratic weight system is nonzero on
`crossedTwoChord`. -/
theorem exists_quadraticLieWeightSystem_crossedTwoChord_ne_zero.{u} (𝕜 : Type u) [Field 𝕜]
    [CharZero 𝕜] :
    ∃ (𝔤 : Type u) (_ : LieRing 𝔤) (_ : LieAlgebra 𝕜 𝔤) (_ : FiniteDimensional 𝕜 𝔤)
      (B : LinearMap.BilinForm 𝕜 𝔤) (hB : IsMetricLieForm B),
      quadraticLieWeightSystem hB crossedTwoChord ≠ 0 := by
  let _inst := LieRing.ofAssociativeRing (A := Matrix (Fin 2) (Fin 2) 𝕜)
  let 𝔤 := LieAlgebra.SpecialLinear.sl (Fin 2) 𝕜
  let B : LinearMap.BilinForm 𝕜 𝔤 := killingForm 𝕜 𝔤
  have hB : IsMetricLieForm B :=
    ⟨⟨fun x y ↦ (LieModule.traceForm_isSymm 𝕜 𝔤 𝔤).eq x y⟩,
     LieAlgebra.IsKilling.killingForm_nondegenerate 𝕜 𝔤, fun x y z ↦ by
       change LieModule.traceForm 𝕜 𝔤 𝔤 ⁅x, y⁆ z + LieModule.traceForm 𝕜 𝔤 𝔤 y ⁅x, z⁆ = 0
       rw [LieModule.traceForm_apply_lie_apply', neg_add_cancel]⟩
  refine ⟨𝔤, inferInstance, inferInstance, inferInstance, B, hB, ?_⟩
  let b0 := Module.finBasis 𝕜 𝔤; let b := TauCeti.slFinTwoBasis 𝕜
  let ad := LieAlgebra.ad 𝕜 𝔤; let bd := B.dualBasis hB.2.1 b; let bd0 := B.dualBasis hB.2.1 b0
  have hdual : ⇑bd = ![(4 : 𝕜)⁻¹ • b 1, (4 : 𝕜)⁻¹ • b 0, (8 : 𝕜)⁻¹ • b 2] :=
    TauCeti.killingDualBasis_slFinTwoBasis (K := 𝕜)
  have ⟨h0, h1, h2, h3, hm2, hm3⟩ : stdOrient crossedMatching2 0 = true ∧
      stdOrient crossedMatching2 1 = true ∧ stdOrient crossedMatching2 2 = false ∧
      stdOrient crossedMatching2 3 = false ∧ crossedMatching2.val 2 = 0 ∧
      crossedMatching2.val 3 = 1 := by
    simp only [stdOrient, crossedMatching2, PerfectMatching.val_mk]; decide
  let S := {i : Fin (2 * 2) // stdOrient crossedMatching2 i = true}
  let ι0 := Fin (Module.finrank 𝕜 𝔤)
  let eS : (S → ι0) ≃ ι0 × ι0 :=
    { toFun := fun c ↦ (c ⟨0, h0⟩, c ⟨1, h1⟩), invFun := fun ⟨i, j⟩ x ↦ if x.1 = 0 then i else j
      left_inv := fun c ↦ funext fun ⟨k, hk⟩ ↦ by
        fin_cases k <;> first | rfl | exact absurd hk (by simp [h2, h3])
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hstep1 : ∀ i j : ι0, LinearMap.trace 𝕜 𝔤 (((List.finRange (2 * 2)).map
      (chordEval 𝔤 hB b0 crossedMatching2 (stdOrient crossedMatching2)
        (stdOrient_matching crossedMatching2) (eS.symm (i, j)))).prod) =
      traceSandwichBilin 𝔤 1 (ad (b0 j)) (ad (bd0 j)) (b0 i) (bd0 i) := fun i j ↦ by
    rw [show List.finRange (2 * 2) = [0, 1, 2, 3] by decide]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, chordEval,
      h0, h1, h2, h3, ↓reduceDIte, Bool.false_eq_true, hm2, hm3, eS, Equiv.coe_fn_symm_mk,
      traceSandwichBilin, LinearMap.mk₂_apply, one_mul, mul_assoc, ad, bd0]; rfl
  have hval : quadraticLieWeightSystem hB crossedTwoChord =
      ∑ i : Fin 3, ∑ j : Fin 3,
        LinearMap.trace 𝕜 𝔤 (ad (b i) * ad (b j) * ad (bd i) * ad (bd j)) := by
    change lieWeightOriented 𝔤 hB b0 crossedMatching2 (List.finRange (2 * 2))
      (stdOrient crossedMatching2) (stdOrient_matching crossedMatching2) = _
    rw [lieWeightOriented, ← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    simp only [hstep1]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ ↦ LinearMap.sum_apply_dualBasis_eq _ hB.2.1 b0 b).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (Finset.sum_congr rfl fun j _ ↦ by
      change traceSandwichBilin 𝔤 1 (ad (b0 j)) (ad (bd0 j)) (b i) (bd i) =
        traceSandwichBilin 𝔤 (ad (b i)) (ad (bd i)) 1 (b0 j) (bd0 j)
      simp only [traceSandwichBilin, LinearMap.mk₂_apply, one_mul, mul_one, ad]; rfl).trans
        ((LinearMap.sum_apply_dualBasis_eq _ hB.2.1 b0 b).trans
          (Finset.sum_congr rfl fun _ _ ↦ by
            simp only [traceSandwichBilin, LinearMap.mk₂_apply, mul_one, ad]; rfl))
  rw [hval]
  have had_tr : ∀ x y z w : 𝔤, LinearMap.trace 𝕜 𝔤 (ad x * ad y * ad z * ad w) =
      ∑ r : Fin 3, b.repr ⁅x, ⁅y, ⁅z, ⁅w, b r⁆⁆⁆⁆ r := fun x y z w ↦ by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b, Matrix.trace]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]; rfl
  have hbr01 : ⁅b 0, b 1⁆ = b 2 := TauCeti.lie_slFinTwoBasis_zero_one 𝕜
  have hbr10 : ⁅b 1, b 0⁆ = -(b 2) := (by rw [← lie_skew, hbr01])
  have hbr20 : ⁅b 2, b 0⁆ = (2 : 𝕜) • b 0 := TauCeti.lie_slFinTwoBasis_two_zero 𝕜
  have hbr02 : ⁅b 0, b 2⁆ = -((2 : 𝕜) • b 0) := (by rw [← lie_skew, hbr20])
  have hbr21 : ⁅b 2, b 1⁆ = -((2 : 𝕜) • b 1) := TauCeti.lie_slFinTwoBasis_two_one 𝕜
  have hbr12 : ⁅b 1, b 2⁆ = (2 : 𝕜) • b 1 := (by rw [← lie_skew, hbr21, neg_neg])
  simp only [had_tr, hdual, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, lie_smul, smul_lie, lie_neg, lie_zero, lie_self, hbr01, hbr10, hbr20, hbr02,
    hbr21, hbr12, map_smul, map_neg, map_zero, Finsupp.coe_smul, Finsupp.coe_neg, Finsupp.coe_zero,
    Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul]
  norm_num

end KnotTheory.ConcordanceTorusVassiliev
