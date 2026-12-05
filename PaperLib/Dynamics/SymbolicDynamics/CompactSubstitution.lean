module

public import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
public import PaperLib.Analysis.Normed.ComplexificationSpectrum
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Topology.List

import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity

/-!
# Topological Substitutions on Compact Hausdorff Alphabets

This module develops the topological and spectral theory of continuous substitutions on compact
Hausdorff alphabets `A`:

1. **Finite word substitution, iteration, and bi-infinite substitutions**:
   `substWord`, `substIter`, `substBlockStart`, `biSubst`, shift-covariance `biSubst_shift`, and
   continuity under `Continuous ρ` / `Continuous φ`.
2. **Substitution language, subshift, primitivity, recognizability, and natural length**:
   `substLanguage`, `substSubshift`, `IsPrimitiveSubstitution`, `IsRecognizableSubstitution`, and
   `IsNaturalLengthFunction`.
3. **Nonemptiness, minimality, and boundary sharpness**:
   under `[CompactSpace A] [T2Space A] [Nontrivial A]`, non-erasing continuous primitive
   substitutions satisfy `∃ K ≥ 1, ∀ a, 2 ≤ (substIter ρ K a).length`, have nonempty subshift
   `substSubshift ρ hρ`, and are minimal under the unit shift `restrictShift 1`; the `Unit`
   witness `subst_unit_isPrimitive_and_substSubshift_eq_bot` shows necessity of `[Nontrivial A]`.
4. **Substitution operator, spectral radius bounds, and quasicompactness**:
   `substOp : C(A, ℝ) →L[ℝ] C(A, ℝ)`, exact operator-norm formulas for powers, lower and upper
   bounds on `gelfandRadius (substOp ρ hρ) ^ k` (including `sInf` and `sSup` forms), natural length
   eigenvalue spectral radius `IsNaturalLengthFunction.gelfandRadius_substOp_eq`, and
   quasicompactness of `((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify` under a
   finite-isolated-letter subexponential-tail condition.

## Main declarations

* `SymbolicDynamics.FullShift.substWord`, `SymbolicDynamics.FullShift.substIter`,
  `SymbolicDynamics.FullShift.substBlockStart`, `SymbolicDynamics.FullShift.biSubst`,
  `SymbolicDynamics.FullShift.continuous_substWord`,
  `SymbolicDynamics.FullShift.continuous_substIter`, `SymbolicDynamics.FullShift.biSubst_shift`,
  `SymbolicDynamics.FullShift.continuous_biSubst`.
* `SymbolicDynamics.FullShift.substLanguage`, `SymbolicDynamics.FullShift.substSubshift`,
  `SymbolicDynamics.FullShift.IsPrimitiveSubstitution`,
  `SymbolicDynamics.FullShift.IsRecognizableSubstitution`,
  `SymbolicDynamics.FullShift.IsNaturalLengthFunction`.
* `SymbolicDynamics.FullShift.exists_pos_two_le_length_substIter`,
  `SymbolicDynamics.FullShift.two_pow_le_length_substIter`,
  `SymbolicDynamics.FullShift.substSubshift_nonempty`,
  `SymbolicDynamics.FullShift.isMinimalSubset_substSubshift`,
  `SymbolicDynamics.FullShift.subst_unit_isPrimitive_and_substSubshift_eq_bot`.
* `SymbolicDynamics.FullShift.substOp`, `SymbolicDynamics.FullShift.substOp_pow_apply`,
  `SymbolicDynamics.FullShift.opNorm_substOp_pow_eq`,
  `SymbolicDynamics.FullShift.one_le_gelfandRadius_substOp`,
  `SymbolicDynamics.FullShift.le_gelfandRadius_pow_substOp`,
  `SymbolicDynamics.FullShift.gelfandRadius_pow_substOp_le`,
  `SymbolicDynamics.FullShift.sInf_length_le_gelfandRadius_pow_substOp`,
  `SymbolicDynamics.FullShift.gelfandRadius_pow_substOp_le_sSup_length`,
  `SymbolicDynamics.FullShift.IsNaturalLengthFunction.gelfandRadius_substOp_eq`,
  `SymbolicDynamics.FullShift.exists_compact_norm_pow_sub_lt_one_of_finite_isolated`,
  `SymbolicDynamics.FullShift.isQuasiCompactOperator_complexify_substOp`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. List Topology Helpers, Word Substitution, Iteration, and Bi-Infinite Substitutions -/

section ListTopologyHelpers

private lemma continuous_list_length {A : Type*} [TopologicalSpace A] :
    Continuous (List.length : List A → ℕ) :=
  continuous_iff_continuousAt.mpr List.continuousAt_length

private lemma nhds_cons_eq_map {A : Type*} [TopologicalSpace A] (a : A) (l : List A) :
    𝓝 (a :: l) = Filter.map (fun p : A × List A ↦ p.1 :: p.2) (𝓝 a ×ˢ 𝓝 l) := by
  simp only [nhds_cons, Filter.prod_eq, ← Filter.map_def, ← Filter.seq_eq_filter_seq]
  simp [-Filter.map_def, Function.comp_def, functor_norm]

private lemma tendsto_list_append {A : Type*} [TopologicalSpace A] :
    ∀ l₁ l₂ : List A,
      Tendsto (fun p : List A × List A ↦ p.1 ++ p.2) (𝓝 l₁ ×ˢ 𝓝 l₂) (𝓝 (l₁ ++ l₂))
  | [], l₂ => by
    rw [nhds_nil, Filter.pure_prod, List.nil_append]
    exact Filter.tendsto_map' (tendsto_id.congr fun _ ↦ rfl)
  | a :: l₁, l₂ => by
    rw [nhds_cons_eq_map, Filter.prod_map_left, Filter.tendsto_map'_iff]
    exact (tendsto_fst.comp tendsto_fst).cons
      ((tendsto_list_append l₁ l₂).comp ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd))

private lemma continuous_list_append {A : Type*} [TopologicalSpace A] :
    Continuous (fun p : List A × List A ↦ p.1 ++ p.2) :=
  continuous_iff_continuousAt.mpr fun ⟨l₁, l₂⟩ ↦ by
    rw [ContinuousAt, nhds_prod_eq]; exact tendsto_list_append l₁ l₂

private lemma tendsto_list_drop_one {A : Type*} [TopologicalSpace A] :
    ∀ l : List A, Tendsto (List.drop 1 : List A → List A) (𝓝 l) (𝓝 (l.drop 1))
  | [] => by rw [nhds_nil]; exact tendsto_pure_nhds _ _
  | _ :: _ => by rw [List.tendsto_cons_iff]; exact tendsto_snd

private lemma continuous_list_drop {A : Type*} [TopologicalSpace A] :
    ∀ k : ℕ, Continuous (List.drop k : List A → List A)
  | 0 => continuous_id
  | k + 1 => by
    have hcomp : (List.drop (k + 1) : List A → List A) = List.drop k ∘ List.drop 1 := by
      ext1 l; simp
    rw [hcomp]
    exact (continuous_list_drop k).comp (continuous_iff_continuousAt.mpr tendsto_list_drop_one)

private lemma continuous_list_take {A : Type*} [TopologicalSpace A] :
    ∀ k : ℕ, Continuous (List.take k : List A → List A)
  | 0 => continuous_const
  | k + 1 => continuous_iff_continuousAt.mpr fun l ↦ by
      cases l with
      | nil => rw [ContinuousAt, nhds_nil]; exact tendsto_pure_nhds _ _
      | cons _ _ =>
        rw [ContinuousAt, List.tendsto_cons_iff]
        exact tendsto_fst.cons ((continuous_list_take k).continuousAt.tendsto.comp tendsto_snd)

private lemma eventually_list_getElem_mem_nhds {A : Type*} [TopologicalSpace A] :
    ∀ {j : ℕ} {l : List A} (hj : j < l.length) {V : Set A}, V ∈ 𝓝 (l[j]'hj) →
      ∀ᶠ u in 𝓝 l, ∃ h : j < u.length, u[j]'h ∈ V
  | 0, [], hj, _, _ => (Nat.not_lt_zero 0 hj).elim
  | 0, a :: l', _, _, hV => by
    rw [nhds_cons_eq_map, Filter.eventually_map]
    exact Filter.mem_of_superset (Filter.prod_mem_prod hV Filter.univ_mem) fun p hp ↦
      ⟨Nat.zero_lt_succ _, hp.1⟩
  | j + 1, [], hj, _, _ => (Nat.not_lt_zero _ hj).elim
  | j + 1, a :: l', hj, V, hV => by
    rw [nhds_cons_eq_map, Filter.eventually_map]
    have ih := eventually_list_getElem_mem_nhds (j := j) (l := l') (Nat.lt_of_succ_lt_succ hj) hV
    exact Filter.mem_of_superset (Filter.prod_mem_prod Filter.univ_mem ih) fun p hp ↦
      ⟨Nat.succ_lt_succ hp.2.1, hp.2.2⟩

end ListTopologyHelpers

section SubstWord

variable {A : Type*}

/-- Apply a substitution `ρ : A → List A` to a finite word `w : List A` via `w.flatMap ρ`. -/
def substWord (ρ : A → List A) (w : List A) : List A := w.flatMap ρ

/-- Definitional expansion of `substWord`. -/
theorem substWord_def (ρ : A → List A) (w : List A) : substWord ρ w = w.flatMap ρ := rfl

@[simp, grind =] theorem substWord_nil (ρ : A → List A) : substWord ρ [] = [] := rfl

@[simp, grind =] theorem substWord_cons (ρ : A → List A) (a : A) (w : List A) :
    substWord ρ (a :: w) = ρ a ++ substWord ρ w := rfl

@[simp, grind =] theorem substWord_append (ρ : A → List A) (u v : List A) :
    substWord ρ (u ++ v) = substWord ρ u ++ substWord ρ v := List.flatMap_append

@[grind =] theorem substWord_singleton (ρ : A → List A) (a : A) :
    substWord ρ [a] = ρ a := by simp [substWord_def]

/-- If `ρ a ≠ []` for all `a` and `w ≠ []`, then `substWord ρ w ≠ []`. -/
theorem substWord_ne_nil {ρ : A → List A} (hρ : ∀ a, ρ a ≠ []) {w : List A} (hw : w ≠ []) :
    substWord ρ w ≠ [] := by
  cases w with | nil => exact (hw rfl).elim | cons a _ => simp [hρ a]

/-- `substWord ρ` preserves the infix relation `<:+:`. -/
theorem substWord_isInfix {ρ : A → List A} {u v : List A} (h : u <:+: v) :
    substWord ρ u <:+: substWord ρ v := by
  rcases h with ⟨p, s, rfl⟩; exact ⟨substWord ρ p, substWord ρ s, by simp⟩

/-- If `ρ : A → List A` is continuous, then `substWord ρ : List A → List A` is continuous. -/
theorem continuous_substWord [TopologicalSpace A] {ρ : A → List A} (hρ : Continuous ρ) :
    Continuous (substWord ρ) :=
  continuous_iff_continuousAt.mpr <| List.tendsto_nhds (tendsto_pure_nhds _ _) fun l a ih ↦ by
    have hprod : Tendsto (fun p : A × List A ↦ (ρ p.1, substWord ρ p.2))
        (𝓝 a ×ˢ 𝓝 l) (𝓝 (ρ a, substWord ρ l)) := by
      rw [nhds_prod_eq]
      exact ((hρ.continuousAt (x := a)).tendsto.comp tendsto_fst).prodMk (ih.comp tendsto_snd)
    have hcomp : (fun p : A × List A ↦ substWord ρ (p.1 :: p.2)) =
        (fun p : List A × List A ↦ p.1 ++ p.2) ∘ fun p ↦ (ρ p.1, substWord ρ p.2) := rfl
    rw [hcomp, substWord_cons]
    exact (continuous_list_append.tendsto (ρ a, substWord ρ l)).comp hprod

end SubstWord

section SubstIter

variable {A : Type*}

/-- `k`-fold iteration of a substitution `ρ : A → List A` on single letters. -/
def substIter (ρ : A → List A) : ℕ → A → List A
  | 0 => fun a ↦ [a]
  | k + 1 => fun a ↦ (substIter ρ k a).flatMap ρ

/-- Characterization of `substIter ρ k a` as the `k`-th iterate of `substWord ρ` on `[a]`. -/
theorem substIter_def (ρ : A → List A) (k : ℕ) (a : A) :
    substIter ρ k a = (substWord ρ)^[k] [a] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [substIter, Function.iterate_succ_apply', ← ih, substWord_def]

@[simp, grind =] theorem substIter_zero (ρ : A → List A) (a : A) : substIter ρ 0 a = [a] := rfl

@[simp, grind =] theorem substIter_succ (ρ : A → List A) (k : ℕ) (a : A) :
    substIter ρ (k + 1) a = (substIter ρ k a).flatMap ρ := rfl

/-- First iterate of `ρ` at `a` equals `ρ a`. -/
theorem substIter_one (ρ : A → List A) (a : A) : substIter ρ 1 a = ρ a := by simp

private lemma flatMap_substIter_zero (ρ : A → List A) (w : List A) :
    w.flatMap (substIter ρ 0) = w := by
  induction w <;> simp [*]

/-- Composition law `substIter ρ (m + n) a = (substIter ρ m a).flatMap (substIter ρ n)`. -/
theorem substIter_add (ρ : A → List A) (m n : ℕ) (a : A) :
    substIter ρ (m + n) a = (substIter ρ m a).flatMap (substIter ρ n) := by
  induction n with
  | zero => rw [Nat.add_zero, flatMap_substIter_zero]
  | succ n ih => rw [← add_assoc, substIter_succ, ih, List.flatMap_assoc]; rfl

/-- Multiplicative iteration law `substIter (substIter ρ k) m a = substIter ρ (m * k) a`. -/
theorem substIter_mul (ρ : A → List A) (k m : ℕ) (a : A) :
    substIter (substIter ρ k) m a = substIter ρ (m * k) a := by
  induction m with
  | zero => simp
  | succ m ih => rw [substIter_succ, ih, Nat.succ_mul, substIter_add]

/-- Every iterate `substIter ρ k a` is nonempty whenever `∀ b, ρ b ≠ []`. -/
theorem substIter_ne_nil {ρ : A → List A} (hρ : ∀ a, ρ a ≠ []) (k : ℕ) (a : A) :
    substIter ρ k a ≠ [] := by
  induction k with | zero => simp | succ k ih => exact substWord_ne_nil hρ ih

/-- Every iterate `substIter ρ k a` has positive length whenever `∀ b, ρ b ≠ []`. -/
theorem substIter_length_pos {ρ : A → List A} (hρ : ∀ a, ρ a ≠ []) (k : ℕ) (a : A) :
    0 < (substIter ρ k a).length :=
  List.length_pos_of_ne_nil (substIter_ne_nil hρ k a)

/-- If `ρ : A → List A` is continuous, then `substIter ρ k : A → List A` is continuous. -/
theorem continuous_substIter [TopologicalSpace A] {ρ : A → List A} (hρ : Continuous ρ) :
    ∀ k : ℕ, Continuous (substIter ρ k)
  | 0 => List.continuous_cons.comp (continuous_id.prodMk continuous_const)
  | k + 1 => (continuous_substWord hρ).comp (continuous_substIter hρ k)

end SubstIter

section BiSubst

variable {A : Type*}

/-- Starting coordinate in `ℤ` of the `k`-th substituted block `φ (y k)` inside `biSubst φ hφ y`:
`0` at `k = 0`, cumulative lengths for `k ≥ 0`, and negative cumulative lengths for `k < 0`. -/
def substBlockStart (φ : A → List A) (y : ℤ → A) : ℤ → ℤ
  | (m : ℕ) => ∑ j ∈ Finset.range m, ((φ (y (j : ℤ))).length : ℤ)
  | Int.negSucc m => -(∑ j ∈ Finset.range (m + 1), ((φ (y (Int.negSucc j))).length : ℤ))

/-- Definitional expansion of `substBlockStart` at nonnegative integers. -/
theorem substBlockStart_ofNat (φ : A → List A) (y : ℤ → A) (m : ℕ) :
    substBlockStart φ y (m : ℤ) = ∑ j ∈ Finset.range m, ((φ (y (j : ℤ))).length : ℤ) := rfl

/-- Definitional expansion of `substBlockStart` at negative integers. -/
theorem substBlockStart_negSucc (φ : A → List A) (y : ℤ → A) (m : ℕ) :
    substBlockStart φ y (Int.negSucc m) =
      -(∑ j ∈ Finset.range (m + 1), ((φ (y (Int.negSucc j))).length : ℤ)) := rfl

@[simp, grind =] theorem substBlockStart_zero (φ : A → List A) (y : ℤ → A) :
    substBlockStart φ y 0 = 0 := by
  rw [show (0 : ℤ) = Int.ofNat 0 from rfl]; simp [substBlockStart]

/-- Starting coordinate of block `1` is `(φ (y 0)).length`. -/
theorem substBlockStart_one (φ : A → List A) (y : ℤ → A) :
    substBlockStart φ y 1 = ((φ (y 0)).length : ℤ) := by
  rw [show (1 : ℤ) = Int.ofNat 1 from rfl]; simp [substBlockStart]

/-- Cocycle step relation `substBlockStart φ y (k + 1) = substBlockStart φ y k + |(φ (y k))|`. -/
theorem substBlockStart_add_one (φ : A → List A) (y : ℤ → A) (k : ℤ) :
    substBlockStart φ y (k + 1) = substBlockStart φ y k + ((φ (y k)).length : ℤ) := by
  cases k with
  | ofNat m =>
    rw [show (Int.ofNat m + 1 : ℤ) = Int.ofNat (m + 1) from rfl, substBlockStart, substBlockStart,
      Finset.sum_range_succ]; rfl
  | negSucc m =>
    cases m with
    | zero =>
      rw [show (Int.negSucc 0 + 1 : ℤ) = 0 from rfl, substBlockStart_zero, substBlockStart,
        Finset.sum_range_one]; ring
    | succ m =>
      rw [show (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m from rfl, substBlockStart,
        substBlockStart]
      conv_rhs => rw [Finset.sum_range_succ]
      ring

private lemma substBlockStart_sub_one (φ : A → List A) (y : ℤ → A) (k : ℤ) :
    substBlockStart φ y (k - 1) = substBlockStart φ y k - ((φ (y (k - 1))).length : ℤ) := by
  have h := substBlockStart_add_one φ y (k - 1); rw [sub_add_cancel] at h; omega

/-- Shift cocycle relation for `substBlockStart`. -/
theorem substBlockStart_shift (φ : A → List A) (y : ℤ → A) (s k : ℤ) :
    substBlockStart φ (shift s y) k + substBlockStart φ y s = substBlockStart φ y (s + k) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, substBlockStart_add_one, add_right_comm, ih, substBlockStart_add_one,
      shift_apply]
  | pred k ih =>
    rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg, substBlockStart_sub_one,
      ← sub_eq_add_neg, substBlockStart_sub_one, shift_apply, add_sub_assoc]; omega

/-- Strict monotonicity of `k ↦ substBlockStart φ y k` for non-erasing `φ`. -/
theorem substBlockStart_strictMono {φ : A → List A} (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) :
    StrictMono (substBlockStart φ y) :=
  strictMono_int_of_lt_succ fun k ↦ by
    rw [substBlockStart_add_one]
    have hpos : 0 < (φ (y k)).length := List.length_pos_of_ne_nil (hφ (y k)); omega

/-- Linear lower bound `(m : ℤ) ≤ substBlockStart φ y (m : ℤ)` for non-erasing `φ`. -/
theorem le_substBlockStart_ofNat {φ : A → List A} (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) :
    ∀ m : ℕ, (m : ℤ) ≤ substBlockStart φ y (m : ℤ)
  | 0 => by simp
  | m + 1 => by
    have ih := le_substBlockStart_ofNat hφ y m
    have hpos : 0 < (φ (y (m : ℤ))).length := List.length_pos_of_ne_nil (hφ _)
    rw [Nat.cast_succ, substBlockStart_add_one]; omega

/-- Linear upper bound `substBlockStart φ y (Int.negSucc m) ≤ Int.negSucc m` for non-erasing `φ`.
-/
theorem substBlockStart_neg_le {φ : A → List A} (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) :
    ∀ m : ℕ, substBlockStart φ y (Int.negSucc m) ≤ Int.negSucc m
  | 0 => by
    have hpos : 0 < (φ (y (Int.negSucc 0))).length := List.length_pos_of_ne_nil (hφ _)
    have h := substBlockStart_add_one φ y (Int.negSucc 0)
    rw [show (Int.negSucc 0 + 1 : ℤ) = 0 from rfl, substBlockStart_zero] at h
    have hneg : (Int.negSucc 0 : ℤ) = -1 := rfl; omega
  | m + 1 => by
    have ih := substBlockStart_neg_le hφ y m
    have hstep := substBlockStart_add_one φ y (Int.negSucc (m + 1))
    have hpos : 0 < (φ (y (Int.negSucc (m + 1)))).length := List.length_pos_of_ne_nil (hφ _)
    rw [show (Int.negSucc (m + 1) + 1 : ℤ) = Int.negSucc m from rfl] at hstep
    have hrel : (Int.negSucc (m + 1) : ℤ) = Int.negSucc m - 1 := by omega
    omega

private lemma exists_pos_block_aux {φ : A → List A} (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) {i : ℤ}
    (hi : 0 ≤ i) : ∃ m : ℕ, i < substBlockStart φ y ((m + 1 : ℕ) : ℤ) :=
  ⟨i.toNat, by have := le_substBlockStart_ofNat hφ y (i.toNat + 1); omega⟩

private lemma exists_neg_block_aux {φ : A → List A} (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) {i : ℤ}
    (hi : ¬ 0 ≤ i) : ∃ m : ℕ, substBlockStart φ y (Int.negSucc m) ≤ i := by
  cases i with
  | ofNat n => exact absurd (Int.natCast_nonneg n) hi
  | negSucc m => exact ⟨m, substBlockStart_neg_le hφ y m⟩

/-- Unique block index `k : ℤ` such that coordinate `i : ℤ` lies in `[substBlockStart φ y k,
substBlockStart φ y (k + 1))`. -/
def biBlockIndex (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) (i : ℤ) : ℤ :=
  if hi : 0 ≤ i then
    (Nat.find (⟨i.toNat, by
      have := le_substBlockStart_ofNat hφ y (i.toNat + 1); omega⟩ :
        ∃ m : ℕ, i < substBlockStart φ y ((m + 1 : ℕ) : ℤ)) : ℤ)
  else
    Int.negSucc (Nat.find (match h : i with
      | Int.ofNat n => absurd (Int.natCast_nonneg n) hi
      | Int.negSucc m => ⟨m, h ▸ substBlockStart_neg_le hφ y m⟩ :
        ∃ m : ℕ, substBlockStart φ y (Int.negSucc m) ≤ i))

/-- Containment `substBlockStart φ y k ≤ i < substBlockStart φ y (k + 1)` for
`k := biBlockIndex φ hφ y i`. -/
theorem biBlockIndex_spec (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) (i : ℤ) :
    substBlockStart φ y (biBlockIndex φ hφ y i) ≤ i ∧
      i < substBlockStart φ y (biBlockIndex φ hφ y i + 1) := by
  by_cases hi : 0 ≤ i
  · have hex := exists_pos_block_aux hφ y hi
    rw [show biBlockIndex φ hφ y i = (Nat.find hex : ℤ) by
      simp only [biBlockIndex, hi, ↓reduceDIte]]
    refine ⟨?_, by simpa [Nat.cast_succ] using Nat.find_spec hex⟩
    cases hm : Nat.find hex with
    | zero => simpa using hi
    | succ m' => exact Int.not_lt.mp (Nat.find_min hex (by omega))
  · have hex := exists_neg_block_aux hφ y hi
    rw [show biBlockIndex φ hφ y i = Int.negSucc (Nat.find hex) by
      simp only [biBlockIndex, hi, ↓reduceDIte]]
    refine ⟨Nat.find_spec hex, ?_⟩
    cases hm : Nat.find hex with
    | zero => rw [show Int.negSucc 0 + 1 = (0 : ℤ) from rfl, substBlockStart_zero]; omega
    | succ m' =>
      have hnot := Nat.find_min hex (show m' < _ by omega)
      rw [show (Int.negSucc (m' + 1) + 1 : ℤ) = Int.negSucc m' from rfl]
      exact Int.not_le.mp hnot

/-- Characterization of `biBlockIndex φ hφ y i = k` by containment in block `k`. -/
theorem biBlockIndex_eq_iff (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) (i k : ℤ) :
    biBlockIndex φ hφ y i = k ↔
      substBlockStart φ y k ≤ i ∧ i < substBlockStart φ y (k + 1) := by
  refine ⟨fun h ↦ h ▸ biBlockIndex_spec φ hφ y i, fun ⟨hle, hlt⟩ ↦ ?_⟩
  obtain ⟨hle₀, hlt₀⟩ := biBlockIndex_spec φ hφ y i
  have hmono := substBlockStart_strictMono hφ y
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
  · have := hmono.monotone (show biBlockIndex φ hφ y i + 1 ≤ k by omega); omega
  · have := hmono.monotone (show k + 1 ≤ biBlockIndex φ hφ y i by omega); omega

/-- Bi-infinite substitution `biSubst φ hφ y : ℤ → A`, placing `φ (y 0)` at `[0, |(φ (y 0))|)`,
`φ (y m)` sequentially at `m ≥ 0`, and `φ (y (-m))` sequentially backwards below `0` for `m > 0`. -/
def biSubst (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) (i : ℤ) : A :=
  let k := biBlockIndex φ hφ y i
  ((φ (y k))[(i - substBlockStart φ y k).toNat]?).getD (y 0)

/-- Definitional expansion of `biSubst`. -/
theorem biSubst_def (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) (i : ℤ) :
    biSubst φ hφ y i =
      ((φ (y (biBlockIndex φ hφ y i)))[
        (i - substBlockStart φ y (biBlockIndex φ hφ y i)).toNat]?).getD (y 0) := rfl

/-- Value of `biSubst φ hφ y` at offset `j` inside block `k`. -/
theorem biSubst_substBlockStart_add (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A)
    (k : ℤ) {j : ℕ} (hj : j < (φ (y k)).length) :
    biSubst φ hφ y (substBlockStart φ y k + (j : ℤ)) = (φ (y k))[j]'hj := by
  have hk : biBlockIndex φ hφ y (substBlockStart φ y k + (j : ℤ)) = k :=
    (biBlockIndex_eq_iff φ hφ y _ k).mpr ⟨by omega, by rw [substBlockStart_add_one]; omega⟩
  simp [biSubst, hk, List.getElem?_eq_getElem hj]

/-- The contiguous slice of `biSubst φ hφ y` on block `k` recovers `φ (y k)`. -/
theorem biSlice_biSubst_substBlockStart (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A)
    (k : ℤ) :
    InfiniteWord.biSlice (biSubst φ hφ y) (substBlockStart φ y k) (φ (y k)).length = φ (y k) :=
  List.ext_getElem (by simp) fun j hj _ ↦ by
    rw [InfiniteWord.getElem_biSlice]; rw [InfiniteWord.length_biSlice] at hj
    exact biSubst_substBlockStart_add φ hφ y k hj

/-- Shift-equivariance of `biSubst`: shifting `y` by `s : ℤ` shifts `biSubst φ hφ y` by
`substBlockStart φ y s`. -/
theorem biSubst_shift (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) (s : ℤ) :
    biSubst φ hφ (shift s y) = shift (substBlockStart φ y s) (biSubst φ hφ y) := by
  ext i; rw [shift_apply]; set k := biBlockIndex φ hφ (shift s y) i
  have hk_spec : substBlockStart φ (shift s y) k ≤ i ∧
      i < substBlockStart φ (shift s y) (k + 1) := biBlockIndex_spec φ hφ (shift s y) i
  have h1 := substBlockStart_shift φ y s k; have h2 := substBlockStart_shift φ y s (k + 1)
  have hk' : biBlockIndex φ hφ y (substBlockStart φ y s + i) = s + k :=
    (biBlockIndex_eq_iff φ hφ y _ (s + k)).mpr
      ⟨by omega, by rw [show s + k + 1 = s + (k + 1) by omega]; omega⟩
  have hj_lt : (i - substBlockStart φ (shift s y) k).toNat < (φ (y (s + k))).length := by
    have := substBlockStart_add_one φ y (s + k)
    rw [show s + k + 1 = s + (k + 1) by omega] at this; omega
  have h_lhs : biSubst φ hφ (shift s y) i =
      (φ (y (s + k)))[(i - substBlockStart φ (shift s y) k).toNat]'hj_lt := by
    change ((φ ((shift s y) k))[
      (i - substBlockStart φ (shift s y) k).toNat]?).getD (shift s y 0) = _
    rw [shift_apply, List.getElem?_eq_getElem hj_lt, Option.getD_some]
  have h_rhs : biSubst φ hφ y (substBlockStart φ y s + i) =
      (φ (y (s + k)))[(i - substBlockStart φ (shift s y) k).toNat]'hj_lt := by
    change ((φ (y (biBlockIndex φ hφ y (substBlockStart φ y s + i))))[
      (substBlockStart φ y s + i - substBlockStart φ y _).toNat]?).getD (y 0) = _
    simp only [hk', show (substBlockStart φ y s + i - substBlockStart φ y (s + k)).toNat =
        (i - substBlockStart φ (shift s y) k).toNat by omega,
      List.getElem?_eq_getElem hj_lt, Option.getD_some]
  exact h_lhs.trans h_rhs.symm

/-- Unit-shift covariance `biSubst φ hφ (shift 1 y) = shift |(φ (y 0))| (biSubst φ hφ y)`. -/
theorem biSubst_shift_one (φ : A → List A) (hφ : ∀ a, φ a ≠ []) (y : ℤ → A) :
    biSubst φ hφ (shift (1 : ℤ) y) = shift ((φ (y 0)).length : ℤ) (biSubst φ hφ y) := by
  rw [biSubst_shift, substBlockStart_one]

/-- Continuity of `biSubst φ hφ : (ℤ → A) → (ℤ → A)` whenever `φ : A → List A` is continuous. -/
theorem continuous_biSubst [TopologicalSpace A] {φ : A → List A} (hφ : ∀ a, φ a ≠ [])
    (hφ_cont : Continuous φ) : Continuous (biSubst φ hφ) := by
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  let box : Finset ℤ := Finset.Icc (-(i.natAbs : ℤ)) (i.natAbs : ℤ)
  have hlen_ev : ∀ᶠ y in 𝓝 y₀, ∀ j ∈ box, (φ (y j)).length = (φ (y₀ j)).length :=
    (Filter.eventually_all_finset box).mpr fun j _ ↦
      (continuous_list_length.comp (hφ_cont.comp (continuous_apply j :
        Continuous fun y : ℤ → A ↦ y j))).continuousAt.preimage_mem_nhds
        ((isOpen_discrete {(φ (y₀ j)).length}).mem_nhds rfl)
  set k₀ := biBlockIndex φ hφ y₀ i
  have hk₀_spec : substBlockStart φ y₀ k₀ ≤ i ∧ i < substBlockStart φ y₀ (k₀ + 1) :=
    biBlockIndex_spec φ hφ y₀ i
  have hk₀_mem : k₀ ∈ box := by
    rw [Finset.mem_Icc]
    by_cases hk0 : 0 ≤ k₀
    · lift k₀ to ℕ using hk0 with m; have := le_substBlockStart_ofNat hφ y₀ m; omega
    · have hlt0 : k₀ < 0 := not_le.mp hk0
      have hk1_le : substBlockStart φ y₀ (k₀ + 1) ≤ k₀ + 1 := by
        cases hkp : k₀ + 1 with
        | ofNat n =>
          rw [Int.ofNat_eq_natCast] at hkp
          have hn0 : n = 0 := by omega
          subst hn0
          change substBlockStart φ y₀ 0 ≤ 0
          rw [substBlockStart_zero]
        | negSucc m' => exact substBlockStart_neg_le hφ y₀ m'
      have hneg : -(i.natAbs : ℤ) ≤ k₀ := by
        have hlt_i : i < k₀ + 1 := hk₀_spec.2.trans_le hk1_le
        omega
      omega
  have hblock_eq : ∀ y : ℤ → A, (∀ j ∈ box, (φ (y j)).length = (φ (y₀ j)).length) →
      substBlockStart φ y k₀ = substBlockStart φ y₀ k₀ ∧
        substBlockStart φ y (k₀ + 1) = substBlockStart φ y₀ (k₀ + 1) := fun y hy ↦ by
    have hsum : substBlockStart φ y k₀ = substBlockStart φ y₀ k₀ := by
      by_cases hk0 : 0 ≤ k₀
      · lift k₀ to ℕ using hk0 with m; simp only [substBlockStart_ofNat]
        refine Finset.sum_congr rfl fun j hj ↦ congrArg Nat.cast
          (hy _ (Finset.mem_Icc.mpr ⟨by omega, by
            have := (Finset.mem_Icc.mp hk₀_mem).2; have := Finset.mem_range.mp hj; omega⟩))
      · have hneg : k₀ = Int.negSucc (k₀.natAbs - 1) := by
          have : Int.negSucc (k₀.natAbs - 1) = -((k₀.natAbs - 1 + 1 : ℕ) : ℤ) := rfl; omega
        rw [hneg]; simp only [substBlockStart]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ congrArg Nat.cast
          (hy _ (Finset.mem_Icc.mpr ⟨by
            have h1 := (Finset.mem_Icc.mp hk₀_mem).1; have := Finset.mem_range.mp hj
            have h2 : (Int.negSucc j : ℤ) = -((j + 1 : ℕ) : ℤ) := rfl; omega, by omega⟩))
    have hstep := substBlockStart_add_one φ y k₀; have hstep₀ := substBlockStart_add_one φ y₀ k₀
    have heq1 := hy k₀ hk₀_mem; exact ⟨hsum, by omega⟩
  let j₀ : ℕ := (i - substBlockStart φ y₀ k₀).toNat
  have hj₀_lt : j₀ < (φ (y₀ k₀)).length := by have := substBlockStart_add_one φ y₀ k₀; omega
  rw [ContinuousAt, tendsto_nhds]; intro V hVo hVmem
  have hval0 : biSubst φ hφ y₀ i = (φ (y₀ k₀))[j₀]'hj₀_lt := by
    simp [biSubst, k₀, j₀, List.getElem?_eq_getElem hj₀_lt]
  have hcont_k₀ : Continuous (fun y : ℤ → A ↦ φ (y k₀)) := hφ_cont.comp (continuous_apply k₀)
  have hφ_ev : ∀ᶠ y in 𝓝 y₀, ∃ h : j₀ < (φ (y k₀)).length, (φ (y k₀))[j₀] ∈ V :=
    hcont_k₀.continuousAt
      (eventually_list_getElem_mem_nhds hj₀_lt (hVo.mem_nhds (hval0 ▸ hVmem)))
  refine (hlen_ev.and hφ_ev).mono fun y ⟨hy_len, hlt_y, hyV⟩ ↦ ?_
  obtain ⟨hs0, hs1⟩ := hblock_eq y hy_len
  have hk_y : biBlockIndex φ hφ y i = k₀ :=
    (biBlockIndex_eq_iff φ hφ y i k₀).mpr ⟨hs0 ▸ hk₀_spec.1, hs1 ▸ hk₀_spec.2⟩
  have hj_eq : (i - substBlockStart φ y k₀).toNat = j₀ := by rw [hs0]
  change ((φ (y (biBlockIndex φ hφ y i)))[
    (i - substBlockStart φ y (biBlockIndex φ hφ y i)).toNat]?).getD (y 0) ∈ V
  rw [hk_y, hj_eq, List.getElem?_eq_getElem hlt_y, Option.getD_some]; exact hyV

end BiSubst

/-! ### 2. Language, Subshift, Primitivity, Recognizability, and Natural Length -/

section LanguageAndSubshift

variable {A : Type*} [TopologicalSpace A]

/-- The substitution language `L_ρ`, defined as the topological closure in `List A` of all
contiguous infixes of iterates `substIter ρ k a`. -/
def substLanguage (ρ : A → List A) : Set (List A) :=
  closure {u : List A | ∃ (k : ℕ) (a : A), u <:+: substIter ρ k a}

/-- Definitional expansion of `substLanguage`. -/
theorem substLanguage_def (ρ : A → List A) :
    substLanguage ρ = closure {u : List A | ∃ (k : ℕ) (a : A), u <:+: substIter ρ k a} := rfl

/-- The substitution language `substLanguage ρ` is closed in `List A`. -/
theorem isClosed_substLanguage (ρ : A → List A) : IsClosed (substLanguage ρ) := isClosed_closure

/-- Every infix of an iterate `substIter ρ k a` belongs to `substLanguage ρ`. -/
theorem mem_substLanguage_of_infix_substIter {ρ : A → List A} {u : List A} {k : ℕ} {a : A}
    (h : u <:+: substIter ρ k a) : u ∈ substLanguage ρ := subset_closure ⟨k, a, h⟩

/-- Every iterate word `substIter ρ k a` belongs to `substLanguage ρ`. -/
theorem substIter_mem_substLanguage (ρ : A → List A) (k : ℕ) (a : A) :
    substIter ρ k a ∈ substLanguage ρ := mem_substLanguage_of_infix_substIter List.infix_rfl

/-- `substLanguage ρ` is factorial: every infix of a word in `substLanguage ρ` lies in
`substLanguage ρ`. -/
theorem mem_substLanguage_of_infix {ρ : A → List A} {u v : List A} (hvu : v <:+: u)
    (hu : u ∈ substLanguage ρ) : v ∈ substLanguage ρ := by
  rcases hvu with ⟨p, s, rfl⟩
  let S : Set (List A) := {w : List A | ∃ (k : ℕ) (a : A), w <:+: substIter ρ k a}
  let L : ℕ := (p ++ v ++ s).length
  let f : List A → List A := fun w ↦ (w.drop p.length).take v.length
  have hf_cont : Continuous f :=
    (continuous_list_take v.length).comp (continuous_list_drop p.length)
  have hu_cl : (p ++ v ++ s) ∈ closure (S ∩ {w : List A | w.length = L}) := by
    rw [mem_closure_iff]; intro O hOo hOmem
    obtain ⟨w, hwO, hwS⟩ := mem_closure_iff.mp hu (O ∩ {w | w.length = L})
      (hOo.inter ((isOpen_discrete {L}).preimage continuous_list_length)) ⟨hOmem, rfl⟩
    exact ⟨w, hwO.1, hwS, hwO.2⟩
  have hf_img : f '' (S ∩ {w : List A | w.length = L}) ⊆ S := by
    rintro _ ⟨w, ⟨⟨k, a, hwa⟩, hwL⟩, rfl⟩
    refine ⟨k, a, List.IsInfix.trans ?_ hwa⟩
    have hlen : p.length + v.length ≤ w.length := by
      have : L = p.length + v.length + s.length := by simp [L]
      change w.length = L at hwL; omega
    refine ⟨w.take p.length, w.drop (p.length + v.length), ?_⟩
    conv_rhs => rw [← List.take_append_drop p.length w]
    rw [List.append_assoc]; congr 1
    rw [← List.take_append_drop v.length (w.drop p.length), List.drop_drop, Nat.add_comm]
  have hfu : f (p ++ v ++ s) = v := by simp [f, List.append_assoc]
  rw [← hfu]
  exact closure_mono hf_img (image_closure_subset_closure_image hf_cont ⟨_, hu_cl, rfl⟩)

/-- Over a nonempty alphabet, the empty word belongs to `substLanguage ρ`. -/
theorem nil_mem_substLanguage [Nonempty A] (ρ : A → List A) : [] ∈ substLanguage ρ :=
  let ⟨a⟩ := ‹Nonempty A›; mem_substLanguage_of_infix_substIter (k := 0) (a := a) List.nil_infix

private lemma continuous_biSlice (i : ℤ) :
    ∀ n : ℕ, Continuous (fun x : ℤ → A ↦ InfiniteWord.biSlice x i n)
  | 0 => continuous_const
  | n + 1 => by
    have heq : (fun x : ℤ → A ↦ InfiniteWord.biSlice x i (n + 1)) =
        fun x : ℤ → A ↦ x i :: InfiniteWord.biSlice x (i + 1) n := by
      ext1 x; rw [show n + 1 = 1 + n by omega, InfiniteWord.biSlice_add, InfiniteWord.biSlice_one,
        List.singleton_append, Nat.cast_one]
    rw [heq]; exact List.continuous_cons.comp ((continuous_apply i).prodMk (continuous_biSlice _ n))

/-- The substitution subshift `substSubshift ρ hρ` on `ℤ → A`, consisting of all bi-infinite
configurations whose finite contiguous slices lie in `substLanguage ρ`. -/
@[nolint unusedArguments]
def substSubshift (ρ : A → List A) (_hρ : Continuous ρ) : Subshift A ℤ where
  carrier := {x : ℤ → A | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ substLanguage ρ}
  isClosed := by
    rw [show {x : ℤ → A | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ substLanguage ρ} =
        ⋂ (i : ℤ) (n : ℕ), (fun x : ℤ → A ↦ InfiniteWord.biSlice x i n) ⁻¹' substLanguage ρ by
      ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun n ↦
      (isClosed_substLanguage ρ).preimage (continuous_biSlice i n)
  mapsTo g x hx i n := by rw [biSlice_shift_int]; exact hx (i + g) n

/-- Definitional expansion of `substSubshift`. -/
theorem substSubshift_def (ρ : A → List A) (hρ : Continuous ρ) :
    (substSubshift ρ hρ : Set (ℤ → A)) =
      {x : ℤ → A | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ substLanguage ρ} := rfl

@[simp, norm_cast] theorem coe_substSubshift (ρ : A → List A) (hρ : Continuous ρ) :
    ((substSubshift ρ hρ : Subshift A ℤ) : Set (ℤ → A)) =
      {x : ℤ → A | ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ substLanguage ρ} := rfl

@[simp, grind =] theorem mem_substSubshift_iff {ρ : A → List A} {hρ : Continuous ρ} {x : ℤ → A} :
    x ∈ substSubshift ρ hρ ↔
      ∀ (i : ℤ) (n : ℕ), InfiniteWord.biSlice x i n ∈ substLanguage ρ := Iff.rfl

/-- A substitution `ρ : A → List A` is **primitive** if for every nonempty open set `U ⊆ A`,
there exists `k : ℕ` such that `substIter ρ k a` contains a letter in `U` for all `a : A`. -/
def IsPrimitiveSubstitution (ρ : A → List A) : Prop :=
  ∀ U : Set A, IsOpen U → U.Nonempty → ∃ k : ℕ, ∀ a : A, ∃ b ∈ U, b ∈ substIter ρ k a

/-- Definitional expansion of `IsPrimitiveSubstitution`. -/
theorem isPrimitiveSubstitution_def (ρ : A → List A) : IsPrimitiveSubstitution ρ =
    (∀ U : Set A, IsOpen U → U.Nonempty → ∃ k : ℕ, ∀ a : A, ∃ b ∈ U, b ∈ substIter ρ k a) := rfl

@[simp, grind =] theorem isPrimitiveSubstitution_iff {ρ : A → List A} :
    IsPrimitiveSubstitution ρ ↔
      ∀ U : Set A, IsOpen U → U.Nonempty → ∃ k : ℕ, ∀ a : A, ∃ b ∈ U, b ∈ substIter ρ k a :=
  Iff.rfl

/-- A continuous non-erasing substitution `ρ` is **recognizable** if for every `k > 0` and every
`x ∈ substSubshift ρ hρ`, there is a unique pair `(y, i)` with `y ∈ substSubshift ρ hρ`,
`i < |(substIter ρ k (y 0))|`, and `shift i (biSubst (substIter ρ k) _ y) = x`. -/
def IsRecognizableSubstitution (ρ : A → List A) (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ []) :
    Prop :=
  ∀ k : ℕ, 0 < k → ∀ x ∈ substSubshift ρ hρ,
    ∃! p : {y : ℤ → A // y ∈ substSubshift ρ hρ} × ℕ,
      p.2 < (substIter ρ k (p.1.1 0)).length ∧
        shift (p.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1) = x

/-- Definitional expansion of `IsRecognizableSubstitution`. -/
theorem isRecognizableSubstitution_def (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) : IsRecognizableSubstitution ρ hρ hρ_ne =
    (∀ k : ℕ, 0 < k → ∀ x ∈ substSubshift ρ hρ,
      ∃! p : {y : ℤ → A // y ∈ substSubshift ρ hρ} × ℕ,
        p.2 < (substIter ρ k (p.1.1 0)).length ∧
          shift (p.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1) = x) := rfl

@[simp, grind =] theorem isRecognizableSubstitution_iff {ρ : A → List A} {hρ : Continuous ρ}
    {hρ_ne : ∀ a, ρ a ≠ []} : IsRecognizableSubstitution ρ hρ hρ_ne ↔
      ∀ k : ℕ, 0 < k → ∀ x ∈ substSubshift ρ hρ,
        ∃! p : {y : ℤ → A // y ∈ substSubshift ρ hρ} × ℕ,
          p.2 < (substIter ρ k (p.1.1 0)).length ∧
            shift (p.2 : ℤ) (biSubst (substIter ρ k) (substIter_ne_nil hρ_ne k) p.1.1) = x :=
  Iff.rfl

/-- A continuous strictly positive function `ℓ : C(A, ℝ)` is a **natural length function** with
scaling factor `lam > 0` for `ρ` if `∑_{b ∈ ρ a} ℓ b = lam * ℓ a` for every `a : A`. -/
def IsNaturalLengthFunction (ρ : A → List A) (lam : ℝ) (ℓ : C(A, ℝ)) : Prop :=
  0 < lam ∧ (∀ a, 0 < ℓ a) ∧ ∀ a, ((ρ a).map ℓ).sum = lam * ℓ a

/-- Definitional expansion of `IsNaturalLengthFunction`. -/
theorem isNaturalLengthFunction_def (ρ : A → List A) (lam : ℝ) (ℓ : C(A, ℝ)) :
    IsNaturalLengthFunction ρ lam ℓ =
      (0 < lam ∧ (∀ a, 0 < ℓ a) ∧ ∀ a, ((ρ a).map ℓ).sum = lam * ℓ a) := rfl

@[simp, grind =] theorem isNaturalLengthFunction_iff {ρ : A → List A} {lam : ℝ} {ℓ : C(A, ℝ)} :
    IsNaturalLengthFunction ρ lam ℓ ↔
      0 < lam ∧ (∀ a, 0 < ℓ a) ∧ ∀ a, ((ρ a).map ℓ).sum = lam * ℓ a := Iff.rfl

end LanguageAndSubshift

/-! ### 3. Nonemptiness, Minimality, and Sharpness Witness -/

section NonemptinessAndMinimality

private lemma pow_le_length_substIter_mul {A : Type*} {ρ : A → List A} {m k : ℕ}
    (hm : ∀ a : A, m ≤ (substIter ρ k a).length) (n : ℕ) (a : A) :
    m ^ n ≤ (substIter ρ (n * k) a).length := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, substIter_add, List.length_flatMap, pow_succ]
    have hsum : (substIter ρ (n * k) a).length * m ≤
        ((substIter ρ (n * k) a).map fun b ↦ (substIter ρ k b).length).sum := by
      rw [show (substIter ρ (n * k) a).length * m =
          ((substIter ρ (n * k) a).map fun _ ↦ m).sum from by
        rw [List.map_const', List.sum_replicate, smul_eq_mul]]
      clear ih
      induction substIter ρ (n * k) a with
      | nil => simp
      | cons b bs ihs => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hm b) ihs
    exact (Nat.mul_le_mul_right m (ih a)).trans hsum

private lemma exists_mem_substIter_of_le {A : Type*} {ρ : A → List A} (hρ_ne : ∀ a, ρ a ≠ [])
    {U : Set A} {k n : ℕ} (hkn : k ≤ n) (hk : ∀ a : A, ∃ b ∈ U, b ∈ substIter ρ k a) (a : A) :
    ∃ b ∈ U, b ∈ substIter ρ n a := by
  rw [show n = (n - k) + k by omega, substIter_add]
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (substIter_ne_nil hρ_ne (n - k) a)
  obtain ⟨b, hbU, hb⟩ := hk c; exact ⟨b, hbU, List.mem_flatMap.mpr ⟨c, hc, hb⟩⟩

/-- For a non-erasing primitive substitution on a nontrivial Hausdorff topological space `A`,
some positive iterate `substIter ρ K` produces words of length at least `2` at every letter. -/
theorem exists_pos_two_le_length_substIter {A : Type*} [TopologicalSpace A] [T2Space A]
    [Nontrivial A] {ρ : A → List A} (hρ_ne : ∀ a, ρ a ≠ []) (hprim : IsPrimitiveSubstitution ρ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ a : A, 2 ≤ (substIter ρ K a).length := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨k₁, hk₁⟩ := hprim U hUo ⟨x, hxU⟩; obtain ⟨k₂, hk₂⟩ := hprim V hVo ⟨y, hyV⟩
  let K : ℕ := max (max k₁ k₂) 1
  refine ⟨K, le_max_right _ _, fun a ↦ ?_⟩
  obtain ⟨b₁, hb₁U, hb₁⟩ := exists_mem_substIter_of_le hρ_ne (n := K)
    ((le_max_left k₁ k₂).trans (le_max_left _ _)) hk₁ a
  obtain ⟨b₂, hb₂V, hb₂⟩ := exists_mem_substIter_of_le hρ_ne (n := K)
    ((le_max_right k₁ k₂).trans (le_max_left _ _)) hk₂ a
  have hbne : b₁ ≠ b₂ := fun heq ↦ Set.disjoint_left.mp hUV hb₁U (heq ▸ hb₂V)
  match hw : substIter ρ K a with
  | [] => exact absurd hw (substIter_ne_nil hρ_ne K a)
  | [c] => rw [hw, List.mem_singleton] at hb₁ hb₂; exact (hbne (hb₁.trans hb₂.symm)).elim
  | _ :: _ :: _ => simp

/-- Exponential word-length growth along multiples of `K` when `∀ a, 2 ≤ (substIter ρ K a).length`.
-/
theorem two_pow_le_length_substIter {A : Type*} {ρ : A → List A} {K : ℕ}
    (hK : ∀ a : A, 2 ≤ (substIter ρ K a).length) (m : ℕ) (a : A) :
    2 ^ m ≤ (substIter ρ (m * K) a).length :=
  pow_le_length_substIter_mul hK m a

private lemma exists_config_biSlice_eq {A : Type*} {a : ℤ} {v : List A} (hv : v ≠ []) :
    ∃ x : ℤ → A, InfiniteWord.biSlice x a v.length = v := by
  have hpos : 0 < v.length := List.length_pos_of_ne_nil hv
  refine ⟨fun j ↦ if h : a ≤ j ∧ j < a + (v.length : ℤ) then
      v[(j - a).toNat]'(by omega) else v[0], List.ext_getElem (by simp) fun k hk _ ↦ ?_⟩
  rw [InfiniteWord.getElem_biSlice]; rw [InfiniteWord.length_biSlice] at hk
  have hcond : a ≤ a + (k : ℤ) ∧ a + (k : ℤ) < a + (v.length : ℤ) := ⟨by omega, by omega⟩
  simp only [hcond, and_self, ↓reduceDIte]; congr 1; omega

private lemma biSlice_isInfix_of_le {A : Type*} (x : ℤ → A) {a i : ℤ} {m n : ℕ} (hle : a ≤ i)
    (hge : i + (n : ℤ) ≤ a + (m : ℤ)) :
    InfiniteWord.biSlice x i n <:+: InfiniteWord.biSlice x a m := by
  let d : ℕ := (i - a).toNat; let r : ℕ := m - (d + n); have hd : a + (d : ℤ) = i := by omega
  refine ⟨InfiniteWord.biSlice x a d, InfiniteWord.biSlice x (i + (n : ℤ)) r, ?_⟩
  conv_rhs => rw [show m = d + n + r by omega]
  rw [InfiniteWord.biSlice_add, InfiniteWord.biSlice_add, hd, Nat.cast_add, ← add_assoc, hd]

/-- Nonemptiness of `substSubshift ρ hρ` for a non-erasing continuous primitive substitution on a
nontrivial compact Hausdorff alphabet. -/
theorem substSubshift_nonempty {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [Nontrivial A] {ρ : A → List A} (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hprim : IsPrimitiveSubstitution ρ) :
    (substSubshift ρ hρ : Set (ℤ → A)).Nonempty := by
  obtain ⟨K, _, hK⟩ := exists_pos_two_le_length_substIter hρ_ne hprim
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  let S : ℕ → Set (ℤ → A) := fun N ↦
    {x : ℤ → A | InfiniteWord.biSlice x (-(N : ℤ)) (2 * N + 1) ∈ substLanguage ρ}
  have hS_cl : ∀ N : ℕ, IsClosed (S N) := fun N ↦
    (isClosed_substLanguage ρ).preimage (continuous_biSlice (-(N : ℤ)) (2 * N + 1))
  have hS_ne : ∀ N : ℕ, (S N).Nonempty := fun N ↦ by
    let m : ℕ := 2 * N + 1; let w : List A := substIter ρ (m * K) a₀
    have hpow : m ≤ w.length :=
      (Nat.lt_two_pow_self (n := m)).le.trans (two_pow_le_length_substIter hK m a₀)
    have hv_len : (w.take m).length = m := List.length_take_of_le hpow
    obtain ⟨x, hx⟩ := exists_config_biSlice_eq (a := -(N : ℤ))
      (List.ne_nil_of_length_pos (by omega : 0 < (w.take m).length))
    rw [hv_len] at hx; refine ⟨x, ?_⟩
    change InfiniteWord.biSlice x (-(N : ℤ)) (2 * N + 1) ∈ substLanguage ρ
    rw [hx]; exact mem_substLanguage_of_infix_substIter (List.take_prefix m w).isInfix
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun N x hx ↦ mem_substLanguage_of_infix (biSlice_isInfix_of_le x (by omega) (by omega)) hx)
    hS_ne (hS_cl 0).isCompact hS_cl
  refine ⟨x, ?_⟩; rw [SetLike.mem_coe, mem_substSubshift_iff]; intro i n
  exact mem_substLanguage_of_infix (biSlice_isInfix_of_le x (by omega) (by omega))
    (mem_iInter.mp hx (i.natAbs + n))

private lemma exists_infix_of_infix_flatten {A : Type*} {B : ℕ} (hB : 1 ≤ B)
    {ws : List (List A)} (hws : ∀ w ∈ ws, w.length ≤ B) {v : List A}
    (hv : v <:+: ws.flatten) (hv_len : 2 * B ≤ v.length) : ∃ w ∈ ws, w <:+: v := by
  induction ws generalizing v with
  | nil =>
    rcases hv with ⟨p, s, hps⟩; have h0 := congrArg List.length hps
    simp only [List.flatten_nil, List.length_nil, List.length_append] at h0; omega
  | cons w₀ ws' ih =>
    rcases hv with ⟨p, s, hps⟩; rw [List.flatten_cons] at hps
    by_cases hp : w₀.length ≤ p.length
    · have hrest : List.drop w₀.length p ++ v ++ s = ws'.flatten := by
        have hdrop := congrArg (List.drop w₀.length) hps
        rw [List.drop_left' rfl, List.append_assoc, List.drop_append_of_le_length hp] at hdrop
        simpa [List.append_assoc] using hdrop
      obtain ⟨w, hw, hwv⟩ := ih (fun w hw' ↦ hws w (List.mem_cons_of_mem _ hw'))
        ⟨p.drop w₀.length, s, hrest⟩ hv_len
      exact ⟨w, List.mem_cons_of_mem _ hw, hwv⟩
    · have hw₀_le : w₀.length ≤ B := hws w₀ List.mem_cons_self
      by_cases hp0 : p.length = 0
      · have hpnil : p = [] := List.eq_nil_of_length_eq_zero hp0
        rw [hpnil, List.nil_append] at hps
        have htake := congrArg (List.take w₀.length) hps
        rw [List.take_left' rfl, List.take_append_of_le_length (by omega)] at htake
        refine ⟨w₀, List.mem_cons_self, ⟨[], v.drop w₀.length, ?_⟩⟩
        rw [List.nil_append]; conv_lhs => lhs; rw [← htake]
        exact List.take_append_drop w₀.length v
      · have hsplit_w : w₀.drop p.length ++ ws'.flatten = v ++ s := by
          have hdrop := congrArg (List.drop p.length) hps
          rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
            List.nil_append, List.drop_append_of_le_length (by omega)] at hdrop
          exact hdrop.symm
        let w₀' := w₀.drop p.length
        have hw₀'_len : w₀'.length < B := by simp only [w₀', List.length_drop]; omega
        cases ws' with
        | nil =>
          simp only [List.flatten_nil, List.append_nil] at hsplit_w
          have hlen_eq : w₀'.length = v.length + s.length := by
            simpa [w₀'] using congrArg List.length hsplit_w
          omega
        | cons w₁ ws'' =>
          rw [List.flatten_cons] at hsplit_w
          have hw₁_le : w₁.length ≤ B := hws w₁ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpref : w₀' ++ w₁ = v.take (w₀'.length + w₁.length) := by
            have htv : (v ++ s).take (w₀'.length + w₁.length) =
                v.take (w₀'.length + w₁.length) := List.take_append_of_le_length (by omega)
            have htw : (w₀' ++ (w₁ ++ ws''.flatten)).take (w₀'.length + w₁.length) =
                w₀' ++ w₁ := by rw [← List.append_assoc, List.take_left' (by simp)]
            rw [← htw, hsplit_w, htv]
          refine ⟨w₁, List.mem_cons_of_mem _ List.mem_cons_self,
            ⟨w₀', v.drop (w₀'.length + w₁.length), ?_⟩⟩
          rw [hpref, List.take_append_drop]

private lemma exists_length_substIter_le {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (ρ : A → List A) (hρ : Continuous ρ) (k : ℕ) :
    ∃ M : ℕ, ∀ a : A, (substIter ρ k a).length ≤ M := by
  have hfin : (Set.range fun a : A ↦ (substIter ρ k a).length).Finite :=
    (isCompact_range (continuous_list_length.comp (continuous_substIter hρ k))).finite_of_discrete
  obtain ⟨M, hM⟩ := hfin.bddAbove; exact ⟨M, fun a ↦ hM ⟨a, rfl⟩⟩

private lemma exists_window_nhds_sub {A : Type*} [TopologicalSpace A] {O : Set (ℤ → A)}
    (hO : IsOpen O) {y : ℤ → A} (hy : y ∈ O) :
    ∃ (a : ℤ) (M : ℕ) (V : Fin M → Set A), 1 ≤ M ∧ (∀ j : Fin M, IsOpen (V j) ∧ y (a + j) ∈ V j) ∧
      ∀ z : ℤ → A, (∀ j : Fin M, z (a + j) ∈ V j) → z ∈ O := by
  obtain ⟨F, V₀, hV₀, hpi⟩ := isOpen_pi_iff.mp hO y hy
  let F' : Finset ℤ := insert 0 F; have hFne : F'.Nonempty := Finset.insert_nonempty 0 F
  let a : ℤ := F'.min' hFne; let b : ℤ := F'.max' hFne; let M : ℕ := (b - a + 1).toNat
  have ha_le_b : a ≤ b := Finset.min'_le F' b (Finset.max'_mem F' hFne)
  let V : Fin M → Set A := fun j ↦ if a + (j : ℤ) ∈ F then V₀ (a + (j : ℤ)) else Set.univ
  refine ⟨a, M, V, by omega, fun j ↦ ?_, fun z hz ↦ hpi fun i hi ↦ ?_⟩
  · by_cases hmem : a + (j : ℤ) ∈ F
    · simp only [V, hmem, ↓reduceIte]; exact hV₀ _ hmem
    · simp only [V, hmem, ↓reduceIte]; exact ⟨isOpen_univ, mem_univ _⟩
  · have hai : a ≤ i := Finset.min'_le F' i (Finset.mem_insert_of_mem hi)
    have hib : i ≤ b := Finset.le_max' F' i (Finset.mem_insert_of_mem hi)
    let j : Fin M := ⟨(i - a).toNat, by omega⟩
    have hj_eq : a + (j : ℤ) = i := by simp only [j]; omega
    have hzj := hz j; rw [hj_eq] at hzj
    simpa only [V, hj_eq, Finset.mem_coe.mp hi, ↓reduceIte] using hzj

private lemma infix_getElem_eq {A : Type*} {p u s v : List A} (hps : p ++ u ++ s = v)
    {j : ℕ} (hj : j < u.length) :
    ∃ h : p.length + j < v.length, v[p.length + j]'h = u[j]'hj := by
  have hlen : v.length = p.length + u.length + s.length := by
    have := congrArg List.length hps.symm; simpa only [List.length_append] using this
  refine ⟨by omega, ?_⟩
  have h1 : v[p.length + j]'(by omega) = (p ++ (u ++ s))[p.length + j]'(by
      simp only [List.length_append]; omega) := by congr 1; rw [← hps, List.append_assoc]
  rw [h1]; simp only [List.getElem_append_right (Nat.le_add_right p.length j),
    Nat.add_sub_cancel_left, List.getElem_append_left hj]

/-- Minimality of `substSubshift ρ hρ` under the unit shift `restrictShift 1` for a non-erasing
continuous primitive substitution on a nontrivial compact Hausdorff alphabet. -/
theorem isMinimalSubset_substSubshift {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [Nontrivial A] {ρ : A → List A} (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hprim : IsPrimitiveSubstitution ρ) :
    Dynamics.IsMinimalSubset ((substSubshift ρ hρ).restrictShift (1 : ℤ)) Set.univ := by
  let X := substSubshift ρ hρ
  rw [Dynamics.isMinimalSubset_univ_iff (X.continuous_restrictShift 1)]
  obtain ⟨x₀, hx₀⟩ := substSubshift_nonempty hρ hρ_ne hprim
  refine ⟨⟨⟨x₀, hx₀⟩⟩, fun x ↦ ?_⟩
  rw [dense_iff_inter_open]; intro O hOo ⟨⟨y, hy⟩, hyO⟩
  obtain ⟨O₀, hO₀o, rfl⟩ := isOpen_induced_iff.mp hOo
  obtain ⟨a, M, V, _, hV, hVsub⟩ := exists_window_nhds_sub hO₀o hyO
  have hW_ex : ∀ j : Fin M, ∃ Wj : Set A, y (a + j) ∈ Wj ∧ IsOpen Wj ∧ closure Wj ⊆ V j :=
    fun j ↦ let ⟨Wj, ⟨h1, h2⟩, h3⟩ :=
      (hasBasis_opens_closure (y (a + j))).mem_iff.mp ((hV j).1.mem_nhds (hV j).2)
      ⟨Wj, h1, h2, h3⟩
  let W : Fin M → Set A := fun j ↦ Classical.choose (hW_ex j)
  have hW : ∀ j : Fin M, y (a + j) ∈ W j ∧ IsOpen (W j) ∧ closure (W j) ⊆ V j :=
    fun j ↦ Classical.choose_spec (hW_ex j)
  let Ω_W : Set (List A) :=
    {u : List A | u.length = M ∧ ∀ j : Fin M, ∃ h : (j : ℕ) < u.length, u[(j : ℕ)] ∈ W j}
  have hΩ_W : Ω_W ∈ 𝓝 (InfiniteWord.biSlice y a M) := by
    have hlen : {u : List A | u.length = M} ∈ 𝓝 (InfiniteWord.biSlice y a M) :=
      IsOpen.mem_nhds ((isOpen_discrete {M}).preimage continuous_list_length)
        (InfiniteWord.length_biSlice y a M)
    have hcoord : ∀ᶠ u in 𝓝 (InfiniteWord.biSlice y a M),
        ∀ j ∈ (Finset.univ : Finset (Fin M)), ∃ h : (j : ℕ) < u.length, u[(j : ℕ)] ∈ W j :=
      (Filter.eventually_all_finset Finset.univ).mpr fun j _ ↦ by
        have hlt : (j : ℕ) < (InfiniteWord.biSlice y a M).length := by
          rw [InfiniteWord.length_biSlice]; exact j.2
        refine eventually_list_getElem_mem_nhds hlt ((hW j).2.1.mem_nhds ?_)
        rw [InfiniteWord.getElem_biSlice]; exact (hW j).1
    exact (Filter.Eventually.and hlen hcoord).mono fun u ⟨hu1, hu2⟩ ↦
      ⟨hu1, fun j ↦ hu2 j (Finset.mem_univ j)⟩
  obtain ⟨u₀, hu₀W, k₀, b₀, pref₀, suff₀, hps₀⟩ :=
    mem_closure_iff_nhds.mp ((mem_substSubshift_iff.mp hy) a M) Ω_W hΩ_W
  let p₀ : ℕ := pref₀.length; let L₀ : ℕ := (substIter ρ k₀ b₀).length
  have hu₀_len : u₀.length = M := hu₀W.1
  have hU_nhds : {b : A | (substIter ρ k₀ b).length = L₀ ∧
      ∀ j : Fin M, ∃ h : p₀ + (j : ℕ) < (substIter ρ k₀ b).length,
        (substIter ρ k₀ b)[p₀ + (j : ℕ)] ∈ W j} ∈ 𝓝 b₀ := by
    have hlen : {b : A | (substIter ρ k₀ b).length = L₀} ∈ 𝓝 b₀ :=
      IsOpen.mem_nhds ((isOpen_discrete {L₀}).preimage
        (continuous_list_length.comp (continuous_substIter hρ k₀))) rfl
    have hcoord : ∀ᶠ b in 𝓝 b₀, ∀ j ∈ (Finset.univ : Finset (Fin M)),
        ∃ h : p₀ + (j : ℕ) < (substIter ρ k₀ b).length,
          (substIter ρ k₀ b)[p₀ + (j : ℕ)] ∈ W j :=
      (Filter.eventually_all_finset Finset.univ).mpr fun j _ ↦ by
        obtain ⟨hju, hget⟩ := hu₀W.2 j; obtain ⟨hlt, hidx⟩ := infix_getElem_eq hps₀ hju
        exact (continuous_substIter hρ k₀).continuousAt
          (eventually_list_getElem_mem_nhds hlt ((hW j).2.1.mem_nhds (hidx ▸ hget)))
    exact (Filter.Eventually.and hlen hcoord).mono fun b ⟨hb1, hb2⟩ ↦
      ⟨hb1, fun j ↦ hb2 j (Finset.mem_univ j)⟩
  obtain ⟨U₀, hU₀_sub, hU₀_open, hb₀_U₀⟩ := mem_nhds_iff.mp hU_nhds
  obtain ⟨k₁, hk₁⟩ := hprim U₀ hU₀_open ⟨b₀, hb₀_U₀⟩; let K₀ : ℕ := k₁ + k₀
  have hK₀_block : ∀ c : A, ∃ t : ℕ, t + M ≤ (substIter ρ K₀ c).length ∧
      ∀ j : Fin M, ∃ h : t + (j : ℕ) < (substIter ρ K₀ c).length,
        (substIter ρ K₀ c)[t + (j : ℕ)] ∈ W j := fun c ↦ by
    obtain ⟨b, hbU₀, hbin⟩ := hk₁ c; obtain ⟨pre, suf, hps⟩ := List.append_of_mem hbin
    have hsub : substIter ρ k₀ b <:+: substIter ρ K₀ c := by
      rw [show K₀ = k₁ + k₀ by rfl, substIter_add, hps]
      exact ⟨pre.flatMap (substIter ρ k₀), suf.flatMap (substIter ρ k₀), by
        simp [List.flatMap_append]⟩
    rcases hsub with ⟨pre', suf', hps'⟩; have hbU := hU₀_sub hbU₀
    refine ⟨pre'.length + p₀, ?_, fun j ↦ ?_⟩
    · have := congrArg List.length hps'.symm
      have hp₀_le : p₀ + M ≤ L₀ := by
        have h := congrArg List.length hps₀.symm
        simp only [List.length_append, hu₀_len] at h; omega
      simp only [List.length_append, hbU.1] at this; omega
    · obtain ⟨hjb, hmem⟩ := hbU.2 j; obtain ⟨hlt, hidx⟩ := infix_getElem_eq hps' hjb
      refine ⟨by omega, ?_⟩; simpa only [Nat.add_assoc] using hidx ▸ hmem
  obtain ⟨B_raw, hB_raw⟩ := exists_length_substIter_le ρ hρ K₀; let B : ℕ := max B_raw 1
  have hB_le : ∀ c : A, (substIter ρ K₀ c).length ≤ B := fun c ↦ (hB_raw c).trans (le_max_left _ _)
  choose B_fn hB_fn using exists_length_substIter_le ρ hρ
  let B₀ : ℕ := (Finset.range K₀).sup B_fn
  have hB₀ : ∀ m < K₀, ∀ d : A, (substIter ρ m d).length ≤ B₀ := fun m hm d ↦
    (hB_fn m d).trans (Finset.le_sup (Finset.mem_range.mpr hm))
  let R : ℕ := max (2 * B) (B₀ + 1)
  have hR_word : ∀ (m : ℕ) (d : A) (v : List A), v <:+: substIter ρ m d → v.length = R →
      ∃ t : ℕ, t + M ≤ R ∧ ∀ j : Fin M, ∃ h : t + (j : ℕ) < v.length, v[t + (j : ℕ)] ∈ W j := by
    intro m d v hv hvR
    have hm_ge : K₀ ≤ m := by
      by_contra hlt; have h1 := hv.length_le; have h2 := hB₀ m (Nat.lt_of_not_le hlt) d; omega
    have hsplit : substIter ρ m d = ((substIter ρ (m - K₀) d).map (substIter ρ K₀)).flatten := by
      rw [← List.flatMap_def, ← substIter_add, Nat.sub_add_cancel hm_ge]
    rw [hsplit] at hv
    obtain ⟨w, hw_mem, hwv⟩ := exists_infix_of_infix_flatten (le_max_right _ _)
      (fun w hw ↦ by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw; exact hB_le c) hv (by omega)
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw_mem
    obtain ⟨t₀, ht₀_le, ht₀⟩ := hK₀_block c; rcases hwv with ⟨pre, suf, hps⟩
    refine ⟨pre.length + t₀, ?_, fun j ↦ ?_⟩
    · have := congrArg List.length hps.symm; simp only [List.length_append] at this; omega
    · obtain ⟨hjc, hmem⟩ := ht₀ j; obtain ⟨hlt, hidx⟩ := infix_getElem_eq hps hjc
      refine ⟨by omega, ?_⟩; simpa only [Nat.add_assoc] using hidx ▸ hmem
  let v_x : List A := InfiniteWord.biSlice x.1 a R
  have hv_x_len : v_x.length = R := InfiniteWord.length_biSlice x.1 a R
  have hv_x_hit : ∃ t : ℕ, t + M ≤ R ∧ ∀ j : Fin M,
      ∃ h : t + (j : ℕ) < v_x.length, v_x[t + (j : ℕ)] ∈ closure (W j) := by
    by_contra! hno; choose j_bad hj_bad using fun t (ht : t + M ≤ R) ↦ hno t ht
    let Ω_x : Set (List A) := {v : List A | v.length = R ∧
      ∀ t : ℕ, ∀ ht : t + M ≤ R, ∃ h : t + (j_bad t ht : ℕ) < v.length,
        v[t + (j_bad t ht : ℕ)] ∈ (closure (W (j_bad t ht)))ᶜ}
    have hΩ_x : Ω_x ∈ 𝓝 v_x := by
      have hlen : {v : List A | v.length = R} ∈ 𝓝 v_x :=
        IsOpen.mem_nhds ((isOpen_discrete {R}).preimage continuous_list_length) hv_x_len
      have hcoord : ∀ᶠ v in 𝓝 v_x, ∀ t ∈ Finset.range (R + 1), ∀ ht : t + M ≤ R,
          ∃ h : t + (j_bad t ht : ℕ) < v.length,
            v[t + (j_bad t ht : ℕ)] ∈ (closure (W (j_bad t ht)))ᶜ :=
        (Filter.eventually_all_finset (Finset.range (R + 1))).mpr fun t _ ↦ by
          by_cases ht : t + M ≤ R
          · have hlt : t + (j_bad t ht : ℕ) < v_x.length := by rw [hv_x_len]; omega
            exact (eventually_list_getElem_mem_nhds hlt
              (isClosed_closure.isOpen_compl.mem_nhds (hj_bad t ht hlt))).mono fun v hv ht' ↦ by
                have heq : j_bad t ht' = j_bad t ht := rfl; rwa [heq]
          · exact Eventually.of_forall fun _ ht' ↦ (ht ht').elim
      exact (Filter.Eventually.and hlen hcoord).mono fun v ⟨hv1, hv2⟩ ↦
        ⟨hv1, fun t ht ↦ hv2 t (Finset.mem_range.mpr (by omega)) ht⟩
    obtain ⟨v, hvΩ, m, d, hv_inf⟩ :=
      mem_closure_iff_nhds.mp ((mem_substSubshift_iff.mp x.2) a R) Ω_x hΩ_x
    obtain ⟨t, ht_le, ht⟩ := hR_word m d v hv_inf hvΩ.1
    obtain ⟨_, hmemW⟩ := ht (j_bad t ht_le); obtain ⟨_, hnotcl⟩ := hvΩ.2 t ht_le
    exact hnotcl (subset_closure hmemW)
  obtain ⟨t, ht_le, ht⟩ := hv_x_hit
  refine ⟨(X.restrictShift (1 : ℤ))^[t] x, ⟨hVsub _ fun j ↦ ?_, ⟨t, rfl⟩⟩⟩
  obtain ⟨hlt_vx, hcl⟩ := ht j
  have hval : (((X.restrictShift (1 : ℤ))^[t] x : X) : ℤ → A) (a + (j : ℤ)) =
      v_x[t + (j : ℕ)]'hlt_vx := by
    rw [Subshift.coe_restrictShift_iterate, shift_apply,
      InfiniteWord.getElem_biSlice x.1 a R (t + (j : ℕ)) hlt_vx]
    exact congrArg x.1 (by push_cast; omega)
  rw [hval]; exact (hW j).2.2 hcl

/-- Sharpness of `[Nontrivial A]`: on `Unit`, the substitution `ρ () = [()]` is continuous,
non-erasing, and primitive, yet its substitution subshift is empty (`⊥`). -/
theorem subst_unit_isPrimitive_and_substSubshift_eq_bot :
    ∃ (ρ : Unit → List Unit) (hρ : Continuous ρ),
      (∀ a, ρ a ≠ []) ∧ IsPrimitiveSubstitution ρ ∧ substSubshift ρ hρ = ⊥ := by
  let ρ : Unit → List Unit := fun _ ↦ [()]
  refine ⟨ρ, continuous_const, fun _ ↦ by simp [ρ], ?_, ?_⟩
  · intro U _ ⟨b, hb⟩; exact ⟨0, fun a ↦ ⟨b, hb, by simp⟩⟩
  · rw [← Subshift.coe_eq_empty, Set.eq_empty_iff_forall_notMem]; intro x hx
    have h2 : InfiniteWord.biSlice x 0 2 ∈ substLanguage ρ := (mem_substSubshift_iff.mp hx) 0 2
    have hlen_iter : ∀ k a, (substIter ρ k a).length = 1 := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro a; rw [substIter_succ, List.length_flatMap]
        have h1 : (substIter ρ k a).length = 1 := ih a
        cases hw : substIter ρ k a with
        | nil => simp [hw] at h1
        | cons b bs =>
          simp only [hw, List.length_cons] at h1
          simp [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0), ρ]
    rw [substLanguage_def, IsClosed.closure_eq (isClosed_discrete _)] at h2
    obtain ⟨k, a, hinf⟩ := h2; have hle := hinf.length_le
    rw [InfiniteWord.length_biSlice, hlen_iter k a] at hle; omega

end NonemptinessAndMinimality

/-! ### 4. Substitution Operator, Spectral Radius Bounds, and Quasicompactness -/

section SubstOperatorHelpers

private lemma sum_map_flatMap {A : Type*} (w : List A) (ρ : A → List A) (f : A → ℝ) :
    ((w.flatMap ρ).map f).sum = (w.map fun b ↦ ((ρ b).map f).sum).sum := by
  induction w <;> simp [List.map_append, List.sum_append, *]

private lemma sum_map_one {A : Type*} (w : List A) :
    (w.map (fun _ : A ↦ (1 : ℝ))).sum = (w.length : ℝ) := by
  induction w with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ih]; ring

private lemma abs_sum_map_le_mul {A : Type*} [TopologicalSpace A] [CompactSpace A] (w : List A)
    (f : C(A, ℝ)) : |(w.map f).sum| ≤ (w.length : ℝ) * ‖f‖ := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have hfb : |f b| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm b
    exact (abs_add_le _ _).trans (by linarith)

private lemma abs_sum_map_le_countP {A : Type*} (w : List A) (g : A → ℝ) (p : A → Bool)
    {C : ℝ} (hp0 : ∀ x, p x = false → g x = 0) (hpC : ∀ x, |g x| ≤ C) :
    |(w.map g).sum| ≤ (w.countP p : ℝ) * C := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [abs_add_le (g a) (w.map g).sum, hpC a]
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpaf, Bool.false_eq_true, ↓reduceIte, hp0 a hpaf, zero_add]; exact ih

private def indSingleton {A : Type*} [TopologicalSpace A] [T2Space A] (b : A)
    (hb : IsOpen ({b} : Set A)) : C(A, ℝ) where
  toFun a := by classical exact if a = b then 1 else 0
  continuous_toFun := by
    classical
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun a ↦ ?_)
    by_cases hab : a = b
    · subst hab; exact Filter.mem_of_superset (hb.mem_nhds rfl) fun x hx ↦ by
        change (if x = a then (1 : ℝ) else 0) = if a = a then 1 else 0
        rw [mem_singleton_iff.mp hx]
    · exact Filter.mem_of_superset (isClosed_singleton.isOpen_compl.mem_nhds hab) fun x hx ↦ by
        have hxb : x ≠ b := hx
        change (if x = b then (1 : ℝ) else 0) = if a = b then 1 else 0; simp [hxb, hab]

private def evalCLM {A : Type*} [TopologicalSpace A] [CompactSpace A] (b : A) :
    C(A, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by
      simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using f.norm_coe_le_norm b)

end SubstOperatorHelpers

section SubstOperator

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

/-- The bounded linear substitution operator `substOp ρ hρ : C(A, ℝ) →L[ℝ] C(A, ℝ)` mapping
`f` to `a ↦ ((ρ a).map f).sum`. -/
def substOp (ρ : A → List A) (hρ : Continuous ρ) : C(A, ℝ) →L[ℝ] C(A, ℝ) :=
  let hlen : ∃ M : ℕ, ∀ a : A, (ρ a).length ≤ M := by
    simpa only [substIter_one] using exists_length_substIter_le ρ hρ 1
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun a ↦ ((ρ a).map f).sum, by
        have hcont : Continuous (fun l : List A ↦ (l.map f).sum) :=
          continuous_iff_continuousAt.mpr <| List.tendsto_nhds (tendsto_pure_nhds _ _)
            (fun l a ih ↦ by
              simp only [List.map_cons, List.sum_cons]
              exact ((f.continuous.continuousAt (x := a)).tendsto.comp tendsto_fst).add
                (ih.comp tendsto_snd))
        exact hcont.comp hρ⟩
      map_add' := fun f g ↦ by
        ext a; change ((ρ a).map (f + g)).sum = ((ρ a).map f).sum + ((ρ a).map g).sum
        induction ρ a with
        | nil => simp
        | cons b bs ih =>
          simp only [List.map_cons, List.sum_cons, ContinuousMap.add_apply]; linarith
      map_smul' := fun c f ↦ by
        ext a; change ((ρ a).map (c • f)).sum = c * ((ρ a).map f).sum
        induction ρ a with
        | nil => simp
        | cons b bs ih =>
          simp only [List.map_cons, List.sum_cons, ContinuousMap.smul_apply, smul_eq_mul]
          linarith }
    ((Classical.choose hlen : ℕ) : ℝ)
    (fun f ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg f))]
      intro a; change |((ρ a).map f).sum| ≤ ((Classical.choose hlen : ℕ) : ℝ) * ‖f‖
      exact (abs_sum_map_le_mul (ρ a) f).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Classical.choose_spec hlen a))
          (norm_nonneg f)))

/-- Definitional expansion of `substOp`. -/
theorem substOp_def (ρ : A → List A) (hρ : Continuous ρ) (f : C(A, ℝ)) :
    ⇑(substOp ρ hρ f) = fun a ↦ ((ρ a).map f).sum := by
  ext a; dsimp [substOp]

@[simp, grind =] theorem substOp_apply (ρ : A → List A) (hρ : Continuous ρ) (f : C(A, ℝ))
    (a : A) : substOp ρ hρ f a = ((ρ a).map f).sum := by
  dsimp [substOp]

/-- Power iteration formula `((substOp ρ hρ ^ k) f) a = ((substIter ρ k a).map f).sum`. -/
theorem substOp_pow_apply (ρ : A → List A) (hρ : Continuous ρ) (k : ℕ) (f : C(A, ℝ)) (a : A) :
    ((substOp ρ hρ ^ k) f) a = ((substIter ρ k a).map f).sum := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show ((substOp ρ hρ ^ k * substOp ρ hρ) f) a =
        ((substOp ρ hρ ^ k) (substOp ρ hρ f)) a from rfl,
      ih (substOp ρ hρ f), substIter_succ, sum_map_flatMap]
    congr 1

/-- Positivity preservation: if `f ≥ 0` everywhere, then `substOp ρ hρ f ≥ 0` everywhere. -/
theorem substOp_nonneg (ρ : A → List A) (hρ : Continuous ρ) {f : C(A, ℝ)} (hf : ∀ a, 0 ≤ f a)
    (a : A) : 0 ≤ substOp ρ hρ f a := by
  rw [substOp_apply]
  exact List.sum_nonneg fun _ hx ↦ let ⟨b, _, hb⟩ := List.mem_map.mp hx; hb ▸ hf b

private lemma substOp_pow_one_apply (ρ : A → List A) (hρ : Continuous ρ) (k : ℕ) (a : A) :
    ((substOp ρ hρ ^ k) 1) a = ((substIter ρ k a).length : ℝ) := by
  rw [substOp_pow_apply, show ⇑(1 : C(A, ℝ)) = fun _ ↦ (1 : ℝ) from rfl, sum_map_one]

/-- On a nonempty compact space `A`, `‖substOp ρ hρ ^ k‖ = ‖(substOp ρ hρ ^ k) 1‖`. -/
theorem opNorm_substOp_pow_eq_apply_one [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ)
    (k : ℕ) : ‖substOp ρ hρ ^ k‖ = ‖(substOp ρ hρ ^ k) 1‖ := by
  refine le_antisymm ?_
    (by simpa only [norm_one, mul_one] using (substOp ρ hρ ^ k).le_opNorm (1 : C(A, ℝ)))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg f))]
  intro a; change |((substOp ρ hρ ^ k) f) a| ≤ ‖(substOp ρ hρ ^ k) 1‖ * ‖f‖
  rw [substOp_pow_apply]
  exact (abs_sum_map_le_mul _ f).trans (mul_le_mul_of_nonneg_right
    ((substOp_pow_one_apply ρ hρ k a) ▸ ContinuousMap.apply_le_norm _ a) (norm_nonneg f))

/-- On a nonempty compact space `A`, `‖substOp ρ hρ ^ k‖ = ⨆ a : A, ((substIter ρ k a).length : ℝ)`.
-/
theorem opNorm_substOp_pow_eq [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ) (k : ℕ) :
    ‖substOp ρ hρ ^ k‖ = ⨆ a : A, ((substIter ρ k a).length : ℝ) := by
  rw [opNorm_substOp_pow_eq_apply_one, ContinuousMap.norm_eq_iSup_norm]; congr 1; ext a
  rw [substOp_pow_one_apply, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

/-- `sSup` form of `opNorm_substOp_pow_eq`. -/
theorem opNorm_substOp_pow_eq_sSup [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ) (k : ℕ) :
    ‖substOp ρ hρ ^ k‖ = sSup (Set.range fun a : A ↦ ((substIter ρ k a).length : ℝ)) :=
  opNorm_substOp_pow_eq ρ hρ k

/-- For a non-erasing continuous substitution on a nonempty compact space `A`, the Gelfand
spectral radius satisfies `1 ≤ gelfandRadius (substOp ρ hρ)`. -/
theorem one_le_gelfandRadius_substOp [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ)
    (hρ_ne : ∀ a, ρ a ≠ []) : 1 ≤ gelfandRadius (substOp ρ hρ) := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  refine ge_of_tendsto (tendsto_gelfandRadius (substOp ρ hρ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have h1 : (1 : ℝ) ≤ ‖substOp ρ hρ ^ n‖ := by
    rw [opNorm_substOp_pow_eq]; obtain ⟨M, hM⟩ := exists_length_substIter_le ρ hρ n
    exact (Nat.one_le_cast.mpr (substIter_length_pos hρ_ne n a₀)).trans
      (le_ciSup ⟨(M : ℝ), by rintro _ ⟨a, rfl⟩; exact Nat.cast_le.mpr (hM a)⟩ a₀)
  exact Real.one_le_rpow h1 (by positivity)

/-- Lower bound on `gelfandRadius (substOp ρ hρ) ^ k`: if `m ≤ (substIter ρ k a).length` for all
`a : A`, then `(m : ℝ) ≤ gelfandRadius (substOp ρ hρ) ^ k`. -/
theorem le_gelfandRadius_pow_substOp [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ)
    {m k : ℕ} (hm : ∀ a : A, m ≤ (substIter ρ k a).length) :
    (m : ℝ) ≤ gelfandRadius (substOp ρ hρ) ^ k := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  rcases eq_or_ne k 0 with rfl | hk
  · have hle := hm a₀; simp only [substIter_zero, List.length_singleton] at hle
    simpa using (Nat.cast_le (α := ℝ).mpr hle)
  · rw [← gelfandRadius_pow_of_ne_zero (substOp ρ hρ) hk]
    refine ge_of_tendsto (tendsto_gelfandRadius (substOp ρ hρ ^ k)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpow_le : (m : ℝ) ^ n ≤ ‖(substOp ρ hρ ^ k) ^ n‖ := by
      rw [← pow_mul, mul_comm k n, opNorm_substOp_pow_eq]
      obtain ⟨M, hM⟩ := exists_length_substIter_le ρ hρ (n * k)
      exact (by exact_mod_cast pow_le_length_substIter_mul hm n a₀ :
        (m : ℝ) ^ n ≤ ((substIter ρ (n * k) a₀).length : ℝ)).trans
        (le_ciSup ⟨(M : ℝ), by rintro _ ⟨a, rfl⟩; exact Nat.cast_le.mpr (hM a)⟩ a₀)
    have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m) n) hpow_le
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hrpow

/-- Upper bound on `gelfandRadius (substOp ρ hρ) ^ k`: if `(substIter ρ k a).length ≤ M` for all
`a : A`, then `gelfandRadius (substOp ρ hρ) ^ k ≤ (M : ℝ)`. -/
theorem gelfandRadius_pow_substOp_le [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ)
    {M k : ℕ} (hM : ∀ a : A, (substIter ρ k a).length ≤ M) :
    gelfandRadius (substOp ρ hρ) ^ k ≤ (M : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    have hle := hM a₀; simp only [substIter_zero, List.length_singleton] at hle
    simpa using (Nat.cast_le (α := ℝ).mpr hle)
  · refine (gelfandRadius_pow_le_norm_pow (substOp ρ hρ) hk).trans ?_
    rw [opNorm_substOp_pow_eq]; exact ciSup_le fun a ↦ Nat.cast_le.mpr (hM a)

/-- Exact infimum lower bound: `sInf (range (a ↦ |(substIter ρ k a)|)) ≤ r(substOp ρ hρ) ^ k`. -/
theorem sInf_length_le_gelfandRadius_pow_substOp [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ)
    (k : ℕ) :
    sInf (Set.range fun a : A ↦ ((substIter ρ k a).length : ℝ)) ≤
      gelfandRadius (substOp ρ hρ) ^ k := by
  let S : Set ℕ := Set.range fun a : A ↦ (substIter ρ k a).length
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨a_min, ha_min⟩ := Nat.sInf_mem (⟨_, a₀, rfl⟩ : S.Nonempty)
  have hbdd : BddBelow (Set.range fun a : A ↦ ((substIter ρ k a).length : ℝ)) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; positivity⟩
  exact (csInf_le hbdd ⟨a_min, by
      change ((substIter ρ k a_min).length : ℝ) = ((sInf S : ℕ) : ℝ); exact_mod_cast ha_min⟩).trans
    (le_gelfandRadius_pow_substOp ρ hρ fun a ↦ Nat.sInf_le (s := S) ⟨a, rfl⟩)

/-- Exact supremum upper bound: `r(substOp ρ hρ) ^ k ≤ sSup (range (a ↦ |(substIter ρ k a)|))`. -/
theorem gelfandRadius_pow_substOp_le_sSup_length [Nonempty A] (ρ : A → List A) (hρ : Continuous ρ)
    (k : ℕ) :
    gelfandRadius (substOp ρ hρ) ^ k ≤
      sSup (Set.range fun a : A ↦ ((substIter ρ k a).length : ℝ)) := by
  have hfin : (Set.range fun a : A ↦ (substIter ρ k a).length).Finite :=
    (isCompact_range (continuous_list_length.comp (continuous_substIter hρ k))).finite_of_discrete
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hne : hfin.toFinset.Nonempty := by rw [Set.Finite.toFinset_nonempty]; exact ⟨_, a₀, rfl⟩
  let M : ℕ := hfin.toFinset.max' hne
  obtain ⟨a_max, ha_max⟩ := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
  have hle : ∀ a : A, (substIter ρ k a).length ≤ M := fun a ↦
    Finset.le_max' _ _ (hfin.mem_toFinset.mpr ⟨a, rfl⟩)
  exact (gelfandRadius_pow_substOp_le ρ hρ hle).trans
    (le_csSup ⟨(M : ℝ), by rintro _ ⟨a, rfl⟩; exact Nat.cast_le.mpr (hle a)⟩ ⟨a_max, by
      change ((substIter ρ k a_max).length : ℝ) = (M : ℝ); exact_mod_cast ha_max⟩)

/-- A natural length function `ℓ` with scaling factor `lam` is a positive eigenvector of
`substOp ρ hρ`: `substOp ρ hρ ℓ = lam • ℓ`. -/
theorem IsNaturalLengthFunction.substOp_eq {ρ : A → List A} (hρ : Continuous ρ) {lam : ℝ}
    {ℓ : C(A, ℝ)} (hℓ : IsNaturalLengthFunction ρ lam ℓ) :
    substOp ρ hρ ℓ = lam • ℓ := by
  ext a; simp [hℓ.2.2 a]

private lemma sum_map_le_mul_length {α : Type*} (w : List α) {f : α → ℝ} {c C : ℝ}
    (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) :
    (w.length : ℝ) * c ≤ (w.map f).sum ∧ (w.map f).sum ≤ (w.length : ℝ) * C := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, List.map_cons, List.sum_cons]
    exact ⟨by linarith [ih.1, hc b], by linarith [ih.2, hC b]⟩

/-- If `ρ` admits a natural length function `ℓ` with scaling factor `lam`, then the Gelfand
spectral radius of `substOp ρ hρ` equals `lam`. -/
theorem IsNaturalLengthFunction.gelfandRadius_substOp_eq [Nonempty A] {ρ : A → List A}
    (hρ : Continuous ρ) {lam : ℝ} {ℓ : C(A, ℝ)} (hℓ : IsNaturalLengthFunction ρ lam ℓ) :
    gelfandRadius (substOp ρ hρ) = lam := by
  obtain ⟨a_min, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty ℓ.continuous.continuousOn
  obtain ⟨a_max, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty ℓ.continuous.continuousOn
  have hc_pos : 0 < ℓ a_min := hℓ.2.1 a_min; have hC_pos : 0 < ℓ a_max := hℓ.2.1 a_max
  have hlam_pos : 0 < lam := hℓ.1
  have hpow_eig : ∀ n : ℕ, (substOp ρ hρ ^ n) ℓ = lam ^ n • ℓ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', show ((substOp ρ hρ * substOp ρ hρ ^ n) ℓ) =
          substOp ρ hρ ((substOp ρ hρ ^ n) ℓ) from rfl,
        ih, map_smul, hℓ.substOp_eq hρ, smul_smul, ← pow_succ]
  have hbounds : ∀ n : ℕ,
      (ℓ a_min / ℓ a_max) * lam ^ n ≤ ‖substOp ρ hρ ^ n‖ ∧
        ‖substOp ρ hρ ^ n‖ ≤ (ℓ a_max / ℓ a_min) * lam ^ n := fun n ↦ by
    rw [opNorm_substOp_pow_eq]
    obtain ⟨M, hM⟩ := exists_length_substIter_le ρ hρ n
    have hbdd : BddAbove (Set.range fun a : A ↦ ((substIter ρ n a).length : ℝ)) :=
      ⟨(M : ℝ), by rintro _ ⟨a, rfl⟩; exact Nat.cast_le.mpr (hM a)⟩
    have hsand : ∀ a : A, ((substIter ρ n a).length : ℝ) * ℓ a_min ≤ lam ^ n * ℓ a ∧
        lam ^ n * ℓ a ≤ ((substIter ρ n a).length : ℝ) * ℓ a_max := fun a ↦ by
      have heig_a : lam ^ n * ℓ a = ((substIter ρ n a).map ℓ).sum := by
        rw [← smul_eq_mul, ← ContinuousMap.smul_apply, ← hpow_eig n, substOp_pow_apply]
      rw [heig_a]
      exact sum_map_le_mul_length _ (fun b ↦ hmin (mem_univ b)) (fun b ↦ hmax (mem_univ b))
    refine ⟨?_, ciSup_le fun a ↦ ?_⟩
    · have h0 := (mul_le_mul_of_nonneg_left (hmin (mem_univ a_max))
        (pow_nonneg hlam_pos.le n)).trans (hsand a_max).2
      exact (by rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]; linarith :
        (ℓ a_min / ℓ a_max) * lam ^ n ≤ ((substIter ρ n a_max).length : ℝ)).trans
        (le_ciSup hbdd a_max)
    · have h0 := (hsand a).1.trans (mul_le_mul_of_nonneg_left (hmax (mem_univ a))
        (pow_nonneg hlam_pos.le n))
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  refine le_antisymm (gelfandRadius_le_of_bound hlam_pos.le fun n ↦ (hbounds n).2) ?_
  have hpos_c : 0 < ℓ a_min / ℓ a_max := div_pos hc_pos hC_pos
  have hlim : Tendsto (fun n : ℕ ↦ (ℓ a_min / ℓ a_max) ^ (n : ℝ)⁻¹ * lam) atTop (𝓝 lam) := by
    simpa using (((Real.continuous_const_rpow hpos_c.ne').tendsto' 0 1
      (Real.rpow_zero _)).comp tendsto_inv_atTop_nhds_zero_nat).mul_const lam
  refine le_of_tendsto_of_tendsto hlim (tendsto_gelfandRadius (substOp ρ hρ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hr := Real.rpow_le_rpow (mul_nonneg hpos_c.le (pow_nonneg hlam_pos.le n))
    (hbounds n).1 (inv_nonneg.mpr (Nat.cast_nonneg n))
  rwa [Real.mul_rpow hpos_c.le (pow_nonneg hlam_pos.le n),
    Real.pow_rpow_inv_natCast hlam_pos.le (by omega)] at hr

/-- Quasicompactness finite-rank approximation criterion: if some iterate `k` has the count of
non-isolated letters outside a finite clopen-singleton set `F` strictly below `r(substOp ρ hρ) ^ k`
everywhere, then `T := (r(substOp ρ hρ))⁻¹ • substOp ρ hρ` admits `m ≥ 1` and a compact operator
`K` with `‖T ^ m - K‖ < 1`. -/
theorem exists_compact_norm_pow_sub_lt_one_of_finite_isolated [T2Space A] [Nonempty A]
    {ρ : A → List A} (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hF : ∃ k : ℕ, ∃ F : Finset A, (∀ b ∈ F, IsOpen ({b} : Set A)) ∧
      let _ := Classical.decPred (fun b : A ↦ b ∉ F)
      ∀ a : A, ((substIter ρ k a).countP (fun b ↦ decide (b ∉ F)) : ℝ) <
        gelfandRadius (substOp ρ hρ) ^ k) :
    ∃ m ≥ 1, ∃ K : C(A, ℝ) →L[ℝ] C(A, ℝ), IsCompactOperator K ∧
      ‖((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ) ^ m - K‖ < 1 := by
  obtain ⟨k, F, hF_open, hk_lt⟩ := hF; dsimp only at hk_lt
  let lam : ℝ := gelfandRadius (substOp ρ hρ)
  have hlam : 1 ≤ lam := one_le_gelfandRadius_substOp ρ hρ hρ_ne
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := lam⁻¹ • substOp ρ hρ
  rcases eq_or_ne k 0 with rfl | hk_ne
  · have hmem_all : ∀ a : A, a ∈ F := fun a ↦ by
      have ha := hk_lt a; rw [substIter_zero, pow_zero, List.countP_singleton] at ha
      by_contra hnot
      have hdec := @decide_eq_true (a ∉ F) (Classical.decPred (fun b ↦ b ∉ F) a) hnot
      have ha' : ((if @decide (a ∉ F) (Classical.decPred (fun b ↦ b ∉ F) a) = true then
          1 else 0 : ℕ) : ℝ) < 1 := ha
      rw [hdec] at ha'; norm_num at ha'
    let Φ : C(A, ℝ) →ₗ[ℝ] (F → ℝ) :=
      { toFun := fun f b ↦ f b.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hfin_dom : FiniteDimensional ℝ C(A, ℝ) :=
      Module.Finite.of_injective Φ fun f g hfg ↦ by ext a; exact congrFun hfg ⟨a, hmem_all a⟩
    exact ⟨1, le_rfl, T, LinearMap.HasFiniteRange.of_finite_dom.isCompactOperator, by simp [T, lam]⟩
  · classical
    have hm_ge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    let P_F : C(A, ℝ) →L[ℝ] C(A, ℝ) :=
      ∑ b ∈ F.attach, (evalCLM b.1).smulRight (indSingleton b.1 (hF_open b.1 b.2))
    let K : C(A, ℝ) →L[ℝ] C(A, ℝ) := (T ^ k).comp P_F
    have hP_range : (P_F : C(A, ℝ) →ₗ[ℝ] C(A, ℝ)).HasFiniteRange := by
      have hterm : ∀ b : {x : A // x ∈ F}, (((evalCLM b.1).smulRight
          (indSingleton b.1 (hF_open b.1 b.2)) : C(A, ℝ) →L[ℝ] C(A, ℝ)) :
            C(A, ℝ) →ₗ[ℝ] C(A, ℝ)).HasFiniteRange := fun b ↦ by
        have hle : LinearMap.range (((evalCLM b.1).smulRight
            (indSingleton b.1 (hF_open b.1 b.2))).toLinearMap) ≤
            Submodule.span ℝ {indSingleton b.1 (hF_open b.1 b.2)} := by
          rintro _ ⟨f, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hfin_span : FiniteDimensional ℝ
            (Submodule.span ℝ {indSingleton b.1 (hF_open b.1 b.2)}) :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
        exact Module.Finite.iff_fg.mp (Submodule.finiteDimensional_of_le hle)
      have hsum : ∀ s : Finset {x : A // x ∈ F}, ((∑ b ∈ s, (evalCLM b.1).smulRight
          (indSingleton b.1 (hF_open b.1 b.2)) : C(A, ℝ) →L[ℝ] C(A, ℝ)) :
            C(A, ℝ) →ₗ[ℝ] C(A, ℝ)).HasFiniteRange := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, ContinuousLinearMap.toLinearMap_add]; exact (hterm b).add ih
      exact hsum F.attach
    have hK_cpt : IsCompactOperator K := (hP_range.comp_left (T ^ k).toLinearMap).isCompactOperator
    let p : A → Bool := fun b ↦ @decide (b ∉ F) (Classical.decPred (fun x ↦ x ∉ F) b)
    have hP_eval : ∀ (f : C(A, ℝ)) (a : A), (P_F f) a = if a ∈ F then f a else 0 := fun f a ↦ by
      simp only [P_F, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousMap.coe_sum, ContinuousMap.smul_apply, smul_eq_mul]
      change ∑ b ∈ F.attach, f b.1 * (if a = b.1 then (1 : ℝ) else 0) = if a ∈ F then f a else 0
      by_cases ha : a ∈ F
      · simp only [ha, ↓reduceIte]; rw [Finset.sum_eq_single ⟨a, ha⟩]
        · simp
        · intro b _ hba; have hne : a ≠ b.1 := fun h ↦ hba (Subtype.ext h.symm); simp [hne]
        · intro hnot; exact (hnot (Finset.mem_attach F ⟨a, ha⟩)).elim
      · simp only [ha, ↓reduceIte]
        exact Finset.sum_eq_zero fun b _ ↦ by
          have hne : a ≠ b.1 := fun h ↦ ha (h ▸ b.2); simp [hne]
    obtain ⟨M, hM⟩ := exists_length_substIter_le ρ hρ k
    have hcnt_fin : (Set.range fun a : A ↦ (substIter ρ k a).countP p).Finite :=
      (Set.finite_Iic M).subset fun _ ⟨a, ha⟩ ↦ ha ▸ (List.countP_le_length.trans (hM a))
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    have hne : hcnt_fin.toFinset.Nonempty := by
      rw [Set.Finite.toFinset_nonempty]; exact ⟨_, a₀, rfl⟩
    let c_max : ℕ := hcnt_fin.toFinset.max' hne
    obtain ⟨a_max, ha_max⟩ := hcnt_fin.mem_toFinset.mp (Finset.max'_mem _ hne)
    have hc_bound : ∀ a : A, (substIter ρ k a).countP p ≤ c_max := fun a ↦
      Finset.le_max' _ _ (hcnt_fin.mem_toFinset.mpr ⟨a, rfl⟩)
    have hc_lt : (c_max : ℝ) < lam ^ k := by dsimp only [c_max]; rw [← ha_max]; exact hk_lt a_max
    have hnorm_lt : ‖T ^ k - K‖ < 1 := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_).trans_lt
        ((div_lt_one (pow_pos hlam_pos k)).mpr hc_lt)
      rw [ContinuousMap.norm_le _ (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hlam_pos.le k)) (norm_nonneg f))]
      intro a
      have hdiff_apply : ((T ^ k - K) f) a =
          (lam ^ k)⁻¹ * (((substOp ρ hρ ^ k) (f - P_F f)) a) := by
        rw [show (T ^ k - K) f = (T ^ k) (f - P_F f) by simp [K, map_sub],
          show T ^ k = (lam ^ k)⁻¹ • (substOp ρ hρ ^ k) by simp [T, smul_pow, inv_pow],
          smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [hdiff_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hlam_pos.le k)), substOp_pow_apply]
      have hp0 : ∀ x, p x = false → (f - P_F f) x = 0 := fun x hpx ↦ by
        have hxF : x ∈ F := by
          by_contra hnot
          have : p x = true := @decide_eq_true (x ∉ F) (Classical.decPred (fun y ↦ y ∉ F) x) hnot
          rw [this] at hpx; cases hpx
        simp [hP_eval f x, hxF]
      have hpC : ∀ x, |(f - P_F f) x| ≤ ‖f‖ := fun x ↦ by
        by_cases hxF : x ∈ F
        · simp [hP_eval f x, hxF, norm_nonneg f]
        · simp only [ContinuousMap.sub_apply, hP_eval f x, hxF, ↓reduceIte, sub_zero]
          exact f.norm_coe_le_norm x
      have h1 : (lam ^ k)⁻¹ * |((substIter ρ k a).map (f - P_F f)).sum| ≤
          (lam ^ k)⁻¹ * ((c_max : ℝ) * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          ((abs_sum_map_le_countP (substIter ρ k a) (f - P_F f) p hp0 hpC).trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc_bound a)) (norm_nonneg f)))
          (inv_nonneg.mpr (pow_nonneg hlam_pos.le k))
      simpa only [div_eq_mul_inv, mul_comm (c_max : ℝ), mul_assoc] using h1
    exact ⟨k, hm_ge, K, hK_cpt, hnorm_lt⟩

/-- Under the same finite-isolated-letter subexponential-tail condition, the complexification
of `T := (gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ` is quasi-compact. -/
theorem isQuasiCompactOperator_complexify_substOp [T2Space A] [Nonempty A]
    {ρ : A → List A} (hρ : Continuous ρ) (hρ_ne : ∀ a, ρ a ≠ [])
    (hF : ∃ k : ℕ, ∃ F : Finset A, (∀ b ∈ F, IsOpen ({b} : Set A)) ∧
      let _ := Classical.decPred (fun b : A ↦ b ∉ F)
      ∀ a : A, ((substIter ρ k a).countP (fun b ↦ decide (b ∉ F)) : ℝ) <
        gelfandRadius (substOp ρ hρ) ^ k) :
    (((gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ).complexify).IsQuasiCompactOperator := by
  obtain ⟨m, hm, K, hK, hnorm⟩ :=
    exists_compact_norm_pow_sub_lt_one_of_finite_isolated hρ hρ_ne hF
  let T : C(A, ℝ) →L[ℝ] C(A, ℝ) := (gelfandRadius (substOp ρ hρ))⁻¹ • substOp ρ hρ
  have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hess_lt : (T.complexify ^ m).essentialNorm < 1 := by
    calc
      (T.complexify ^ m).essentialNorm
          ≤ ‖T.complexify ^ m - K.complexify‖ :=
            ContinuousLinearMap.essentialNorm_le_norm_sub _ hK.complexify
      _ = ‖(T ^ m - K).complexify‖ := by
            rw [← ContinuousLinearMap.complexify_pow, ContinuousLinearMap.complexify_sub]
      _ = ‖T ^ m - K‖ := ContinuousLinearMap.norm_complexify _
      _ < 1 := hnorm
  have hpow_lt : T.complexify.essentialSpectralRadiusReal ^ m < 1 := by
    rw [ContinuousLinearMap.essentialSpectralRadiusReal_def, ← gelfandRadius_pow_of_ne_zero _ hm_ne,
      ← map_pow]
    exact (gelfandRadius_le_norm _).trans_lt
      (by simpa only [ContinuousLinearMap.norm_calkinMk] using hess_lt)
  rw [ContinuousLinearMap.isQuasiCompactOperator_iff]
  by_contra hnot; exact hpow_lt.not_ge (one_le_pow₀ (not_lt.mp hnot))

end SubstOperator

end SymbolicDynamics.FullShift
