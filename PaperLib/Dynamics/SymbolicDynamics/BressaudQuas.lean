module

public import PaperLib.Dynamics.SymbolicDynamics.Entropy
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov

import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace

/-!
# Short Periodic Orbits in Topological Markov Shifts (Bressaud--Quas Lemma)

This module formalizes the combinatorial Bressaud--Quas (2007) short periodic orbit lemma for
one-sided topological Markov shifts (`1`-step subshifts of finite type), corresponding.

If a directed transition graph on a finite vertex alphabet `A` contains no closed directed walk of
length `1 ≤ p ≤ m`, then every directed walk of length `m` is vertex-injective and uniquely
determined by its set of visited vertices. Consequently, the word complexity of the associated
one-sided Markov shift at length `m` is bounded above by `(Fintype.card A).choose m`. Combining
this combinatorial bound with `(n.choose m : ℝ) ≤ (Real.exp 1 * n / m) ^ m` yields a periodic
point of `oneSidedMarkovShift M` of period `0 < p ≤ 1 + |A| * exp (1 - h)` whenever
`m * h ≤ Real.log (wordComplexity (oneSidedMarkovShift M) m)` for all `m > 0`, and in particular
for `h = (Dynamics.coverEntropy (shift 1) (oneSidedMarkovShift M)).toReal`.

## Main declarations

* `SymbolicDynamics.FullShift.injective_of_no_closedWalk`,
  `SymbolicDynamics.FullShift.eq_of_range_eq_of_no_closedWalk`,
  `SymbolicDynamics.FullShift.eq_of_image_eq_of_no_closedWalk`: injectivity and vertex-set
  rigidity of directed walks of length `m` when no closed walk of length `1 ≤ p ≤ m` exists.
* `SymbolicDynamics.FullShift.wordComplexity_oneSidedMarkovShift_le_choose` and
  `SymbolicDynamics.FullShift.wordComplexity_oneSidedMarkovShift_le_choose_of_ne_zero`: binomial
  word-complexity bound `wordComplexity (oneSidedMarkovShift M) m ≤ (Fintype.card A).choose m`
  in the absence of closed walks of length `≤ m`.
* `SymbolicDynamics.FullShift.exists_periodicPt_oneSidedMarkovShift_of_le_log_wordComplexity`:
  short periodic orbit existence from any linear-in-length logarithmic word-complexity lower
  bound.
* `SymbolicDynamics.FullShift.exists_periodicPt_oneSidedMarkovShift_le_card_mul_exp`: the
  **Bressaud--Quas short periodic orbit theorem** bounding the minimal period by
  `1 + Fintype.card A * Real.exp (1 - h)` where `h` is the Bowen--Dinaburg topological cover
  entropy of `oneSidedMarkovShift M`.
* `SymbolicDynamics.FullShift.cycleMatrix`,
  `SymbolicDynamics.FullShift.bressaudQuas_witness_finTwo_fullShift`,
  `SymbolicDynamics.FullShift.cycleMatrix_period_ge`,
  `SymbolicDynamics.FullShift.coverEntropy_cycleMatrix_eq_zero`, and
  `SymbolicDynamics.FullShift.oneSidedMarkovShift_zero_eq_empty`: positive and sharpness
  witnesses on `Fin 2`, directed `N`-cycles, and the zero matrix.
-/

@[expose] public section

noncomputable section

open Function Set UniformSpace
open scoped BigOperators

namespace SymbolicDynamics.FullShift

/-! ### 1. Combinatorial no-short-cycle walk lemmas (`\label{lem:symdyn-bressaud-quas-walks}`) -/

section WalkCombinatorics

private theorem injective_of_no_closedWalk_aux {A : Type*} {R : A → A → Prop} {m : ℕ}
    (hno : ¬ ∃ p : ℕ, ∃ hp : 1 ≤ p, p ≤ m ∧ ∃ v : Fin p → A,
      ∀ i : Fin p, R (v i) (v ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩))
    {w : Fin m → A} (hw : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, R (w i) (w ⟨i.1 + 1, hi⟩))
    {a b : Fin m} (hab : a < b) (hwab : w a = w b) : False := by
  let p : ℕ := b.1 - a.1
  have hp1 : 1 ≤ p := Nat.sub_pos_of_lt hab
  have hpm : p ≤ m := by omega
  let v : Fin p → A := fun k ↦ w ⟨a.1 + k.1, by omega⟩
  refine hno ⟨p, hp1, hpm, v, fun k ↦ ?_⟩
  by_cases hk : k.1 + 1 < p
  · have hmod : (k.1 + 1) % p = k.1 + 1 := Nat.mod_eq_of_lt hk
    have hstep := hw ⟨a.1 + k.1, by omega⟩ (by omega : a.1 + k.1 + 1 < m)
    have hfin : (⟨a.1 + (k.1 + 1) % p, by omega⟩ : Fin m) = ⟨a.1 + k.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simpa [v, hfin] using hstep
  · have hkeq : k.1 + 1 = p := by omega
    have hmod : (k.1 + 1) % p = 0 := by rw [hkeq, Nat.mod_self]
    have hstep := hw ⟨a.1 + k.1, by omega⟩ (by omega : a.1 + k.1 + 1 < m)
    have hfin0 : (⟨a.1 + (k.1 + 1) % p, by omega⟩ : Fin m) = a :=
      Fin.ext (by dsimp only; omega)
    have hfin1 : (⟨a.1 + k.1 + 1, by omega⟩ : Fin m) = b :=
      Fin.ext (by dsimp only; omega)
    simpa [v, hfin0, hfin1, ← hwab] using hstep

/-- If a directed relation `R` on `A` admits no closed walk of length `1 ≤ p ≤ m`, then every
directed `R`-walk `w : Fin m → A` of length `m` is injective. -/
theorem injective_of_no_closedWalk {A : Type*} {R : A → A → Prop} {m : ℕ}
    (hno : ¬ ∃ p : ℕ, ∃ hp : 1 ≤ p, p ≤ m ∧ ∃ v : Fin p → A,
      ∀ i : Fin p, R (v i) (v ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩))
    {w : Fin m → A} (hw : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, R (w i) (w ⟨i.1 + 1, hi⟩)) :
    Injective w := by
  intro a b hwab
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (injective_of_no_closedWalk_aux hno hw hab hwab).elim
  · rfl
  · exact (injective_of_no_closedWalk_aux hno hw hba hwab.symm).elim

private theorem fin_bijective_strictMono_eq_id {m : ℕ} {π : Fin m → Fin m}
    (hbij : Bijective π) (hmono : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, π i ≤ π ⟨i.1 + 1, hi⟩) :
    ∀ i : Fin m, π i = i := by
  have hsmono : ∀ i j : Fin m, i < j → π i < π j := by
    have hle : ∀ d : ℕ, ∀ a : Fin m, (had : a.1 + d < m) → a.1 < a.1 + d →
        π a < π ⟨a.1 + d, had⟩ := by
      intro d
      induction d with
      | zero => intro a _ hlt; omega
      | succ d ih =>
        intro a had _
        by_cases hd0 : d = 0
        · subst hd0
          have hstep := hmono a had
          have hne : π a ≠ π ⟨a.1 + 1, had⟩ := fun heq ↦ by
            have := congrArg Fin.val (hbij.injective heq)
            simp at this
          exact lt_of_le_of_ne hstep hne
        · have ih' := ih a (by omega) (by omega)
          have hstep := hmono ⟨a.1 + d, by omega⟩ (by omega)
          exact lt_of_lt_of_le ih' hstep
    intro i j hij
    have hlt := hle (j.1 - i.1) i (by omega) (by omega)
    have hfin : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin m) = j := Fin.ext (by dsimp only; omega)
    rwa [hfin] at hlt
  have hge : ∀ k : ℕ, ∀ hk : k < m, k ≤ (π ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt := hsmono ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have ihk := ih (Nat.lt_of_succ_lt hk)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ihk hlt)
  have hsum : ∑ i : Fin m, (π i).1 = ∑ i : Fin m, i.1 :=
    Fintype.sum_bijective π hbij _ _ (fun _ ↦ rfl)
  have hle_all : ∀ i ∈ (Finset.univ : Finset (Fin m)), i.1 ≤ (π i).1 := fun i _ ↦ hge i.1 i.2
  have heq_all := (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum.symm
  intro i
  exact Fin.ext (heq_all i (Finset.mem_univ i)).symm

/-- If a directed relation `R` on `A` admits no closed walk of length `1 ≤ p ≤ m`, then any two
directed `R`-walks `w₁, w₂ : Fin m → A` with the same visited vertex set
`Set.range w₁ = Set.range w₂` are equal. -/
theorem eq_of_range_eq_of_no_closedWalk {A : Type*} {R : A → A → Prop} {m : ℕ}
    (hno : ¬ ∃ p : ℕ, ∃ hp : 1 ≤ p, p ≤ m ∧ ∃ v : Fin p → A,
      ∀ i : Fin p, R (v i) (v ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩))
    {w₁ w₂ : Fin m → A}
    (hw₁ : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, R (w₁ i) (w₁ ⟨i.1 + 1, hi⟩))
    (hw₂ : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, R (w₂ i) (w₂ ⟨i.1 + 1, hi⟩))
    (hrange : range w₁ = range w₂) : w₁ = w₂ := by
  classical
  have hinj₁ : Injective w₁ := injective_of_no_closedWalk hno hw₁
  have hex : ∀ i : Fin m, ∃ j : Fin m, w₂ j = w₁ i := fun i ↦ by
    have hi : w₁ i ∈ range w₂ := hrange ▸ mem_range_self i
    exact hi
  choose π hπ using hex
  have hπinj : Injective π := fun i j hij ↦ hinj₁ ((hπ i).symm.trans (hij ▸ hπ j))
  have hπbij : Bijective π := Finite.injective_iff_bijective.mp hπinj
  by_cases hmono : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, π i ≤ π ⟨i.1 + 1, hi⟩
  · have hpid := fin_bijective_strictMono_eq_id hπbij hmono
    ext i
    rw [← hπ i, hpid i]
  · push Not at hmono
    obtain ⟨i, hi, hlt⟩ := hmono
    let a : Fin m := π ⟨i.1 + 1, hi⟩
    let b : Fin m := π i
    have hab : a.1 < b.1 := hlt
    let p : ℕ := 1 + (b.1 - a.1)
    have hp1 : 1 ≤ p := by omega
    have hpm : p ≤ m := by omega
    let v : Fin p → A := fun k ↦
      if hk : k.1 = 0 then w₁ i else w₂ ⟨a.1 + (k.1 - 1), by omega⟩
    exfalso
    refine hno ⟨p, hp1, hpm, v, fun k ↦ ?_⟩
    by_cases hk0 : k.1 = 0
    · have hp2 : 2 ≤ p := by omega
      have hmod1 : (k.1 + 1) % p = 1 := by simp [hk0, Nat.mod_eq_of_lt hp2]
      have hv0 : v k = w₁ i := by dsimp only [v]; rw [dite_eq_left hk0]
      have hv1 : v ⟨(k.1 + 1) % p, Nat.mod_lt _ hp1⟩ = w₁ ⟨i.1 + 1, hi⟩ := by
        have hne : (⟨(k.1 + 1) % p, Nat.mod_lt _ hp1⟩ : Fin p).1 ≠ 0 := by simp [hmod1]
        have hfin : (⟨a.1 + ((k.1 + 1) % p - 1), by omega⟩ : Fin m) = a :=
          Fin.ext (by simp [hmod1])
        dsimp only [v]
        rw [dite_eq_right hne, hfin]
        exact hπ ⟨i.1 + 1, hi⟩
      rw [hv0, hv1]
      exact hw₁ i hi
    · have hvk : v k = w₂ ⟨a.1 + (k.1 - 1), by omega⟩ := by dsimp only [v]; rw [dite_eq_right hk0]
      by_cases hlast : k.1 + 1 < p
      · have hmod : (k.1 + 1) % p = k.1 + 1 := Nat.mod_eq_of_lt hlast
        have hne : (⟨(k.1 + 1) % p, Nat.mod_lt _ hp1⟩ : Fin p).1 ≠ 0 := by simp [hmod]
        have hvnext : v ⟨(k.1 + 1) % p, Nat.mod_lt _ hp1⟩ = w₂ ⟨a.1 + k.1, by omega⟩ := by
          dsimp only [v]
          rw [dite_eq_right hne]
          congr 1
          exact Fin.ext (by simp [hmod])
        have hstep := hw₂ ⟨a.1 + (k.1 - 1), by omega⟩ (by omega : a.1 + (k.1 - 1) + 1 < m)
        have hfin : (⟨a.1 + (k.1 - 1) + 1, by omega⟩ : Fin m) = ⟨a.1 + k.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hvk, hvnext, ← hfin]
        exact hstep
      · have hkeq : k.1 + 1 = p := by omega
        have hmod : (k.1 + 1) % p = 0 := by rw [hkeq, Nat.mod_self]
        have hvnext : v ⟨(k.1 + 1) % p, Nat.mod_lt _ hp1⟩ = w₁ i := by
          dsimp only [v]; rw [dite_eq_left hmod]
        have hstep := hw₂ ⟨a.1 + (k.1 - 1), by omega⟩ (by omega : a.1 + (k.1 - 1) + 1 < m)
        have hfin : (⟨a.1 + (k.1 - 1) + 1, by omega⟩ : Fin m) = π i :=
          Fin.ext (by dsimp only [b]; omega)
        rw [hvk, hvnext, ← hπ i, ← hfin]
        exact hstep

/-- Finset-image specialization of `eq_of_range_eq_of_no_closedWalk`: when `R` admits no closed
walk of length `1 ≤ p ≤ m`, two directed `R`-walks of length `m` with the same `Finset.image`
are equal. -/
theorem eq_of_image_eq_of_no_closedWalk {A : Type*} [DecidableEq A] {R : A → A → Prop} {m : ℕ}
    (hno : ¬ ∃ p : ℕ, ∃ hp : 1 ≤ p, p ≤ m ∧ ∃ v : Fin p → A,
      ∀ i : Fin p, R (v i) (v ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩))
    {w₁ w₂ : Fin m → A}
    (hw₁ : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, R (w₁ i) (w₁ ⟨i.1 + 1, hi⟩))
    (hw₂ : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, R (w₂ i) (w₂ ⟨i.1 + 1, hi⟩))
    (him : Finset.univ.image w₁ = Finset.univ.image w₂) : w₁ = w₂ := by
  apply eq_of_range_eq_of_no_closedWalk hno hw₁ hw₂
  have hcoe := congrArg (fun s : Finset A ↦ (s : Set A)) him
  simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hcoe

/-- **Binomial word-complexity bound**: if `M : Matrix A A ℕ` admits no closed transition walk
`M (v i) (v (i + 1 mod p)) = 1` of length `1 ≤ p ≤ m`, then
`wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m ≤ (Fintype.card A).choose m`. -/
theorem wordComplexity_oneSidedMarkovShift_le_choose {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] (M : Matrix A A ℕ) {m : ℕ}
    (hno : ¬ ∃ p : ℕ, ∃ hp : 1 ≤ p, p ≤ m ∧ ∃ v : Fin p → A,
      ∀ i : Fin p, M (v i) (v ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩) = 1) :
    wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m ≤ (Fintype.card A).choose m := by
  classical
  let φ : prefixBlocks (oneSidedMarkovShift M : Set (ℕ → A)) m →
      (Finset.univ : Finset A).powersetCard m := fun w ↦
    ⟨Finset.univ.image w.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rcases w.2 with ⟨x, hx, hxw⟩
      have hwalk : ∀ i : Fin m, ∀ hi : i.1 + 1 < m,
          M (w.1 i) (w.1 ⟨i.1 + 1, hi⟩) = 1 := fun i hi ↦ by
        have hstep := mem_oneSidedMarkovShift_iff.mp hx i.1
        rw [← hxw]
        exact hstep
      have hinj : Injective w.1 :=
        injective_of_no_closedWalk (R := fun a b ↦ M a b = 1) hno hwalk
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩⟩
  have hφ : Injective φ := fun w₁ w₂ h12 ↦ by
    rcases w₁ with ⟨u₁, x₁, hx₁, hxw₁⟩
    rcases w₂ with ⟨u₂, x₂, hx₂, hxw₂⟩
    have hwalk₁ : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, M (u₁ i) (u₁ ⟨i.1 + 1, hi⟩) = 1 :=
      fun i _ ↦ by rw [← hxw₁]; exact mem_oneSidedMarkovShift_iff.mp hx₁ i.1
    have hwalk₂ : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, M (u₂ i) (u₂ ⟨i.1 + 1, hi⟩) = 1 :=
      fun i _ ↦ by rw [← hxw₂]; exact mem_oneSidedMarkovShift_iff.mp hx₂ i.1
    have him : Finset.univ.image u₁ = Finset.univ.image u₂ := congrArg Subtype.val h12
    exact Subtype.ext
      (eq_of_image_eq_of_no_closedWalk (R := fun a b ↦ M a b = 1) hno hwalk₁ hwalk₂ him)
  calc wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m
      = Nat.card (prefixBlocks (oneSidedMarkovShift M : Set (ℕ → A)) m) :=
        wordComplexity_def _ _
    _ ≤ Nat.card ((Finset.univ : Finset A).powersetCard m) :=
        Nat.card_le_card_of_injective φ hφ
    _ = (Fintype.card A).choose m := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Corollary of `wordComplexity_oneSidedMarkovShift_le_choose` under non-vanishing cycles:
if `M : Matrix A A ℕ` has no closed directed walk of length `1 ≤ p ≤ m` with nonzero transitions,
then `wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m ≤ (Fintype.card A).choose m`. -/
theorem wordComplexity_oneSidedMarkovShift_le_choose_of_ne_zero {A : Type*} [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A] (M : Matrix A A ℕ) {m : ℕ}
    (hno : ¬ ∃ p : ℕ, ∃ hp : 1 ≤ p, p ≤ m ∧ ∃ v : Fin p → A,
      ∀ i : Fin p, M (v i) (v ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩) ≠ 0) :
    wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m ≤ (Fintype.card A).choose m :=
  wordComplexity_oneSidedMarkovShift_le_choose M fun ⟨p, hp, hpm, v, hv⟩ ↦
    hno ⟨p, hp, hpm, v, fun i ↦ by rw [hv i]; exact one_ne_zero⟩

end WalkCombinatorics

/-! ### 2. Bressaud--Quas short periodic orbit theorems (`\label{thm:symdyn-bressaud-quas}`) -/

section BressaudQuasTheorems

/-- **Bressaud--Quas short periodic orbit lemma (word-complexity form)**: if `oneSidedMarkovShift M`
is nonempty and `h : ℝ` satisfies `m * h ≤ Real.log (wordComplexity (oneSidedMarkovShift M) m)`
for every `m ≥ 1`, then there exist `x ∈ oneSidedMarkovShift M` and `p : ℕ` with `0 < p`,
`p ≤ 1 + Fintype.card A * Real.exp (1 - h)`, and `Function.IsPeriodicPt (shift 1) p x`. -/
theorem exists_periodicPt_oneSidedMarkovShift_of_le_log_wordComplexity
    {A : Type*} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {M : Matrix A A ℕ}
    (hX : ((oneSidedMarkovShift M : Subshift A ℕ) : Set (ℕ → A)).Nonempty)
    {h : ℝ}
    (hh : ∀ m : ℕ, 0 < m →
      (m : ℝ) * h ≤ Real.log (wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m)) :
    ∃ x ∈ oneSidedMarkovShift M, ∃ p : ℕ,
      0 < p ∧ (p : ℝ) ≤ 1 + (Fintype.card A : ℝ) * Real.exp (1 - h) ∧
        Function.IsPeriodicPt (shift (1 : ℕ)) p x := by
  have hA_nonempty : Nonempty A := ⟨hX.some 0⟩
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  let B : ℝ := (Fintype.card A : ℝ) * Real.exp (1 - h)
  have hB_pos : 0 < B := mul_pos hcard_pos (Real.exp_pos (1 - h))
  let m : ℕ := ⌊B⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hB_lt_m : B < (m : ℝ) := by
    dsimp only [m]
    push_cast
    exact Nat.lt_floor_add_one B
  have hm_le_one_add_B : (m : ℝ) ≤ 1 + B := by
    dsimp only [m]
    push_cast
    linarith [Nat.floor_le hB_pos.le]
  have hcycle : ∃ p : ℕ, ∃ hp : 1 ≤ p, p ≤ m ∧ ∃ v : Fin p → A,
      ∀ i : Fin p, M (v i) (v ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩) = 1 := by
    by_contra hno
    have hcomp_le : wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m ≤
        (Fintype.card A).choose m := wordComplexity_oneSidedMarkovShift_le_choose M hno
    have hcomp_pos : (0 : ℝ) < wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_wordComplexity hX m)
    have hchoose_pos : (0 : ℝ) < (Fintype.card A).choose m :=
      lt_of_lt_of_le hcomp_pos (Nat.cast_le.mpr hcomp_le)
    have hchoose_bound : ((Fintype.card A).choose m : ℝ) ≤
        (Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ)) ^ m :=
      Real.choose_le_exp_mul_div_pow (Fintype.card A) hm_pos
    have hbase_pos : 0 < Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ) := by positivity
    have hlog_le : (m : ℝ) * h ≤
        (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ)) := by
      calc (m : ℝ) * h
          ≤ Real.log (wordComplexity (oneSidedMarkovShift M : Set (ℕ → A)) m) := hh m hm_pos
        _ ≤ Real.log ((Fintype.card A).choose m : ℝ) :=
            Real.log_le_log hcomp_pos (Nat.cast_le.mpr hcomp_le)
        _ ≤ Real.log ((Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ)) ^ m) :=
            Real.log_le_log hchoose_pos hchoose_bound
        _ = (m : ℝ) * Real.log (Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ)) :=
            Real.log_pow _ m
    have hh_le : h ≤ Real.log (Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ)) :=
      le_of_mul_le_mul_left hlog_le hm_real_pos
    have hexp_le : Real.exp h ≤ Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ) := by
      calc Real.exp h
          ≤ Real.exp (Real.log (Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ))) :=
            Real.exp_le_exp.mpr hh_le
        _ = Real.exp 1 * (Fintype.card A : ℝ) / (m : ℝ) := Real.exp_log hbase_pos
    have hm_le_B : (m : ℝ) ≤ B := by
      have hmul : (m : ℝ) * Real.exp h ≤ Real.exp 1 * (Fintype.card A : ℝ) := by
        rw [mul_comm]
        exact (le_div_iff₀ hm_real_pos).mp hexp_le
      have hm_le_div : (m : ℝ) ≤ Real.exp 1 * (Fintype.card A : ℝ) / Real.exp h :=
        (le_div_iff₀ (Real.exp_pos h)).mpr hmul
      refine hm_le_div.trans_eq ?_
      dsimp only [B]
      rw [Real.exp_sub]
      ring
    linarith
  obtain ⟨p, hp1, hpm, v, hv⟩ := hcycle
  let y := (oneSidedPeriodicPtsEquivClosedWalks M hp1).symm ⟨v, hv⟩
  refine ⟨y.1.1, y.1.2, p, hp1, ?_, ?_⟩
  · exact (Nat.cast_le (α := ℝ)).mpr hpm |>.trans hm_le_one_add_B
  · change (shift (1 : ℕ))^[p] y.1.1 = y.1.1
    rw [iterate_shift_one]
    have hiter : ((oneSidedMarkovShift M).restrictShift 1)^[p] y.1 = y.1 := y.2
    have hval := congrArg Subtype.val hiter
    simpa [Subshift.iterate_restrictShift_one] using hval

/-- **Bressaud--Quas short periodic orbit theorem (topological entropy form)**: if
`oneSidedMarkovShift M` is nonempty over a finite discrete uniform alphabet `A`, then there exist
`x ∈ oneSidedMarkovShift M` and `p : ℕ` with `0 < p`,
`p ≤ 1 + Fintype.card A * Real.exp (1 - h)`, where
`h = (Dynamics.coverEntropy (shift 1) (oneSidedMarkovShift M)).toReal`, and
`Function.IsPeriodicPt (shift 1) p x`. -/
theorem exists_periodicPt_oneSidedMarkovShift_le_card_mul_exp
    {A : Type*} [Fintype A] [UniformSpace A] [DiscreteUniformity A]
    {M : Matrix A A ℕ}
    (hX : ((oneSidedMarkovShift M : Subshift A ℕ) : Set (ℕ → A)).Nonempty) :
    ∃ x ∈ oneSidedMarkovShift M, ∃ p : ℕ,
      0 < p ∧
        (p : ℝ) ≤ 1 + (Fintype.card A : ℝ) * Real.exp
          (1 - (Dynamics.coverEntropy (shift (1 : ℕ))
            (oneSidedMarkovShift M : Set (ℕ → A))).toReal) ∧
        Function.IsPeriodicPt (shift (1 : ℕ)) p x := by
  let S : Set (ℕ → A) := (oneSidedMarkovShift M : Set (ℕ → A))
  let h : ℝ := (Dynamics.coverEntropy (shift (1 : ℕ)) S).toReal
  have hent : Dynamics.coverEntropy (shift (1 : ℕ)) S =
      ((sInf ((fun n : ℕ ↦ Real.log (wordComplexity S n) / n) '' Ici 1) : ℝ) : EReal) :=
    coverEntropy_shift_eq_sInf_log_wordComplexity hX ((oneSidedMarkovShift M).mapsTo 1)
  have hh_eq : h = sInf ((fun n : ℕ ↦ Real.log (wordComplexity S n) / n) '' Ici 1) := by
    simp [h, hent]
  have hbdd : BddBelow ((fun n : ℕ ↦ Real.log (wordComplexity S n) / n) '' Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (log_wordComplexity_nonneg hX n) (Nat.cast_nonneg n)
  have hh : ∀ m : ℕ, 0 < m → (m : ℝ) * h ≤ Real.log (wordComplexity S m) := by
    intro m hm
    have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hle : h ≤ Real.log (wordComplexity S m) / m := by
      rw [hh_eq]
      exact csInf_le hbdd ⟨m, mem_Ici.mpr hm, rfl⟩
    rw [mul_comm]
    exact (le_div_iff₀ hm_real).mp hle
  exact exists_periodicPt_oneSidedMarkovShift_of_le_log_wordComplexity hX hh

end BressaudQuasTheorems

/-! ### 3. Non-vacuity and sharpness witnesses (`\label{prop:symdyn-bressaud-quas-witnesses}`) -/

section Witnesses

/-- The `{0, 1}`-transition matrix on `Fin N` of the directed `N`-cycle `i ↦ (i + 1) mod N`. -/
def cycleMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℕ :=
  Matrix.of fun i j ↦ if (i.1 + 1) % N = j.1 then 1 else 0

/-- Definitional expansion of `cycleMatrix`. -/
theorem cycleMatrix_def (N : ℕ) :
    cycleMatrix N = Matrix.of fun i j ↦ if (i.1 + 1) % N = j.1 then 1 else 0 := rfl

/-- Entrywise evaluation of `cycleMatrix N`. -/
@[simp, grind =]
theorem cycleMatrix_apply (N : ℕ) (i j : Fin N) :
    cycleMatrix N i j = if (i.1 + 1) % N = j.1 then 1 else 0 := rfl

/-- Every `cycleMatrix N` is a `{0, 1}`-matrix. -/
theorem isZeroOne_cycleMatrix (N : ℕ) : (cycleMatrix N).IsZeroOne := fun i j ↦ by
  dsimp only [cycleMatrix_apply]
  split_ifs <;> simp

/-- **Positive witness on the `Fin 2` full shift**: for `M = fun _ _ ↦ 1` on `Fin 2`,
`oneSidedMarkovShift M = ⊤` has topological entropy `Real.log 2`, and the constant sequence `0`
witnesses a periodic point of period `p = 1 ≤ 1 + 2 * Real.exp (1 - Real.log 2)`. -/
theorem bressaudQuas_witness_finTwo_fullShift :
    let _ : UniformSpace (Fin 2) := ⊥
    let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun _ _ ↦ 1
    M.IsZeroOne ∧
      (oneSidedMarkovShift M : Set (ℕ → Fin 2)) = univ ∧
      Dynamics.coverEntropy (shift (1 : ℕ)) (oneSidedMarkovShift M : Set (ℕ → Fin 2)) =
        ((Real.log 2 : ℝ) : EReal) ∧
      ∃ x ∈ oneSidedMarkovShift M, ∃ p : ℕ, 0 < p ∧
        (p : ℝ) ≤ 1 + (Fintype.card (Fin 2) : ℝ) * Real.exp
          (1 - (Dynamics.coverEntropy (shift (1 : ℕ))
            (oneSidedMarkovShift M : Set (ℕ → Fin 2))).toReal) ∧
        Function.IsPeriodicPt (shift (1 : ℕ)) p x := by
  let _ : UniformSpace (Fin 2) := ⊥
  let M : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun _ _ ↦ 1
  have huniv : (oneSidedMarkovShift M : Set (ℕ → Fin 2)) = univ := by
    ext x
    simp [M]
  have hent : Dynamics.coverEntropy (shift (1 : ℕ)) (oneSidedMarkovShift M : Set (ℕ → Fin 2)) =
      ((Real.log 2 : ℝ) : EReal) := by
    rw [huniv, coverEntropy_shift_univ, Fintype.card_fin]
    norm_num
  refine ⟨fun _ _ ↦ Or.inr rfl, huniv, hent, fun _ ↦ 0, by simp, 1, Nat.one_pos, ?_, ?_⟩
  · simp only [Nat.cast_one, le_add_iff_nonneg_right]
    positivity
  · ext n
    simp

private theorem cycleMatrix_mem_eq {N : ℕ} {x : ℕ → Fin N}
    (hx : x ∈ oneSidedMarkovShift (cycleMatrix N)) (n : ℕ) :
    (x n).1 = ((x 0).1 + n) % N := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (x 0).2]
  | succ n ih =>
    have hstep := mem_oneSidedMarkovShift_iff.mp hx n
    rw [cycleMatrix_apply] at hstep
    have heq : ((x n).1 + 1) % N = (x (n + 1)).1 := by
      by_contra hne
      simp [hne] at hstep
    rw [← heq, ih, Nat.mod_add_mod, add_assoc]

/-- **Sharpness witness (`N`-cycle minimal period)**: on the directed `N`-cycle (`0 < N`),
`oneSidedMarkovShift (cycleMatrix N)` is nonempty and admits a period-`N` point, while every
positive period `p` of any configuration in `oneSidedMarkovShift (cycleMatrix N)` satisfies
`N ∣ p` and hence `N ≤ p`. -/
theorem cycleMatrix_period_ge {N : ℕ} (hN : 0 < N) :
    ((oneSidedMarkovShift (cycleMatrix N) : Subshift (Fin N) ℕ) : Set (ℕ → Fin N)).Nonempty ∧
      (∃ x ∈ oneSidedMarkovShift (cycleMatrix N),
        Function.IsPeriodicPt (shift (1 : ℕ)) N x) ∧
      (∀ x ∈ oneSidedMarkovShift (cycleMatrix N), ∀ p : ℕ, 0 < p →
        Function.IsPeriodicPt (shift (1 : ℕ)) p x → N ∣ p ∧ N ≤ p) := by
  let x₀ : ℕ → Fin N := fun n ↦ ⟨n % N, Nat.mod_lt n hN⟩
  have hx₀ : x₀ ∈ oneSidedMarkovShift (cycleMatrix N) := by
    intro n
    rw [cycleMatrix_apply]
    simp [x₀, Nat.add_mod]
  have hx₀_per : Function.IsPeriodicPt (shift (1 : ℕ)) N x₀ := by
    change (shift (1 : ℕ))^[N] x₀ = x₀
    rw [iterate_shift_one]
    ext n
    simp [x₀, shift_apply, add_comm N n, Nat.add_mod_right]
  refine ⟨⟨x₀, hx₀⟩, ⟨x₀, hx₀, hx₀_per⟩, fun x hx p hp hper ↦ ?_⟩
  change (shift (1 : ℕ))^[p] x = x at hper
  rw [iterate_shift_one] at hper
  have hxp0 : x p = x 0 := congrFun hper 0
  have hval := congrArg Fin.val hxp0
  rw [cycleMatrix_mem_eq hx p] at hval
  have hmod : ((x 0).1 + p) % N = ((x 0).1 + 0) % N := by
    simpa [Nat.mod_eq_of_lt (x 0).2] using hval
  have hdvd : N ∣ p := by
    have hme := Nat.ModEq.add_left_cancel' (x 0).1
      (show (x 0).1 + p ≡ (x 0).1 + 0 [MOD N] from hmod)
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hme)
  exact ⟨hdvd, Nat.le_of_dvd hp hdvd⟩

/-- The directed `N`-cycle Markov shift (`0 < N`) has word complexity `N` at every positive length
and topological cover entropy `0`. -/
theorem coverEntropy_cycleMatrix_eq_zero {N : ℕ} (hN : 0 < N) :
    let _ : UniformSpace (Fin N) := ⊥
    (∀ m : ℕ, 0 < m →
      wordComplexity (oneSidedMarkovShift (cycleMatrix N) : Set (ℕ → Fin N)) m = N) ∧
      Dynamics.coverEntropy (shift (1 : ℕ))
        (oneSidedMarkovShift (cycleMatrix N) : Set (ℕ → Fin N)) = 0 := by
  let _ : UniformSpace (Fin N) := ⊥
  have hcomp : ∀ m : ℕ, 0 < m →
      wordComplexity (oneSidedMarkovShift (cycleMatrix N) : Set (ℕ → Fin N)) m = N := by
    intro m hm
    let proj : prefixBlocks (oneSidedMarkovShift (cycleMatrix N) : Set (ℕ → Fin N)) m → Fin N :=
      fun w ↦ w.1 ⟨0, hm⟩
    have hbij : Bijective proj := by
      refine ⟨fun w₁ w₂ h12 ↦ Subtype.ext (funext fun i ↦ ?_), fun a ↦ ?_⟩
      · rcases w₁ with ⟨u₁, x₁, hx₁, rfl⟩
        rcases w₂ with ⟨u₂, x₂, hx₂, rfl⟩
        have h0 : x₁ 0 = x₂ 0 := h12
        ext
        rw [cycleMatrix_mem_eq hx₁ i.1, cycleMatrix_mem_eq hx₂ i.1, h0]
      · let x : ℕ → Fin N := fun n ↦ ⟨(a.1 + n) % N, Nat.mod_lt _ hN⟩
        have hx : x ∈ oneSidedMarkovShift (cycleMatrix N) := fun n ↦ by
          rw [cycleMatrix_apply]
          have hmod : ((a.1 + n) % N + 1) % N = (a.1 + (n + 1)) % N := by
            rw [Nat.mod_add_mod, add_assoc]
          simp [x, hmod]
        refine ⟨⟨fun i : Fin m ↦ x i.1, ⟨x, hx, rfl⟩⟩, ?_⟩
        ext
        simp [proj, x, Nat.mod_eq_of_lt a.2]
    rw [wordComplexity_def, Nat.card_congr (Equiv.ofBijective proj hbij),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨hcomp, ?_⟩
  have hne := (cycleMatrix_period_ge hN).1
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg (shift (1 : ℕ)) hne)
  rw [coverEntropy_shift_eq_sInf_log_wordComplexity hne
    ((oneSidedMarkovShift (cycleMatrix N)).mapsTo 1)]
  refine EReal.coe_nonpos.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log N / ε)
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hnonneg : 0 ≤ Real.log N / ε :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) hε.le
    linarith
  have hbdd : BddBelow ((fun n : ℕ ↦
      Real.log (wordComplexity (oneSidedMarkovShift (cycleMatrix N) : Set (ℕ → Fin N)) n) / n) ''
      Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (log_wordComplexity_nonneg hne n) (Nat.cast_nonneg n)
  refine (csInf_le hbdd ⟨m, mem_Ici.mpr hm_pos, rfl⟩).trans ?_
  dsimp only
  rw [hcomp m hm_pos]
  have hm_real : (0 : ℝ) < m := by exact_mod_cast hm_pos
  rw [div_le_iff₀ hm_real]
  linarith [(div_lt_iff₀ hε).mp hm]

/-- **Empty-shift sharpness witness**: the zero matrix `0 : Matrix (Fin 2) (Fin 2) ℕ` generates
the empty Markov shift, showing that nonemptiness is indispensable for periodic-point existence. -/
theorem oneSidedMarkovShift_zero_eq_empty :
    (oneSidedMarkovShift (0 : Matrix (Fin 2) (Fin 2) ℕ) : Set (ℕ → Fin 2)) = ∅ ∧
      ¬ ∃ x ∈ oneSidedMarkovShift (0 : Matrix (Fin 2) (Fin 2) ℕ),
        ∃ p : ℕ, 0 < p ∧ Function.IsPeriodicPt (shift (1 : ℕ)) p x := by
  have hempty : (oneSidedMarkovShift (0 : Matrix (Fin 2) (Fin 2) ℕ) : Set (ℕ → Fin 2)) = ∅ := by
    ext x
    simp
  refine ⟨hempty, ?_⟩
  rintro ⟨x, hx, _⟩
  have : x ∈ (∅ : Set (ℕ → Fin 2)) := hempty ▸ hx
  exact this

end Witnesses

end SymbolicDynamics.FullShift
