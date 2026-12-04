module

public import PaperLib.Computability.Automata.DeterministicMortality
public import PaperLib.Computability.Automata.GeneratingSeries
public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Computability.AutomaticSequence.Basic
import PaperLib.Computability.AutomaticSequence.UniformMorphism
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.Cobham
import TauCeti.Computability.AutomaticSequence.Kernel
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Computability.DFAO
import TauCeti.Data.Nat.Digits

/-!
# DFAO Fiber Languages, Rational Generating Series, Eilenberg Kernels, and Cobham Closure

This module bridges deterministic finite automata with output (`TauCeti.DFAO`), nondeterministic
automata (`NFA.IsDeterministic`, `DFA.sumMatrix`), formal length generating series
(`Language.wordCount`, `Language.generatingSeries`, `Language.intGeneratingSeries`,
`PowerSeries.IsSemiringRational`), Eilenberg's `k`-kernel (`TauCeti.kernel`, `TauCeti.kernelDFAO`),
and Cobham's theorems across five sections:

1. **DFAO fiber languages, deterministic NFAs, and transfer matrices**: `dfaoFiberLanguage`
   together with `@[simp]` membership, boolean operations, functoriality (`mapOutput`, `comap`,
   `reindex`, `prod`), regularity (`isRegular_dfaoFiberLanguage`), acceptance by a total
   unambiguous deterministic `NFA` (`dfao_fiberLanguage_acceptedByDetNFA`), and the exact
   transfer-matrix power count formula (`wordCount_dfaoFiberLanguage_eq_sum_pow`).
2. **Matrix power series resolvent `(I - X M)⁻¹` and rationality of fiber generating series**:
   the formal geometric series matrix `geomMatrix`, invertibility of `1 - X • M`, the resolvent
   identity `geomMatrix M = (1 - X • M)⁻¹`, the trace formula
   `intGeneratingSeries_dfaoFiberLanguage_eq_sum_inv`, and adjugate/Cramer rationality
   (`dfao_languageGeneratingSeries_rational`).
3. **Eilenberg's kernel characterization, reading-direction invariance, and Cobham's theorems**:
   `kKernel_finite_iff_realizedByDFAO`, `kKernel_finite_iff_realizedByReverseDFAO`,
   `kKernel_finite_iff_exists_uniformMorphism`, `isAutomatic_mulIndep_iff_eventuallyPeriodic`,
   and `kernelDFAO_fiberLanguage_rational`.
4. **Closure under pointwise operations, output codings, arithmetic progressions, and morphisms**:
   `dfao_closure_productCodingSubsequence`, pointwise operations, arithmetic progressions,
   shifts/upsampling, and `k`-uniform prolongable morphisms
   (`isAutomatic_of_uniformMorphism_coding`).
5. **Concrete non-vacuity and sharpness witnesses**: an explicit `2`-state DFAO `thueMorseDFAO`
   computing `TauCeti.thueMorse` with its exact generating series `(1 - 2 X) S(X) = X`, kernel and
   Cobham witnesses for `TauCeti.thueMorse` and `TauCeti.rudinShapiro`, a coded product
   arithmetic-progression witness, and negative non-automaticity witnesses for `id : ℕ → ℕ`.

## Main declarations

* `Computability.DFAOPriorityInterop.dfaoFiberLanguage`,
  `Computability.DFAOPriorityInterop.dfao_fiberLanguage_acceptedByDetNFA`,
  `Computability.DFAOPriorityInterop.dfaoTransitionMatrix`,
  `Computability.DFAOPriorityInterop.wordCount_dfaoFiberLanguage_eq_sum_pow`: DFAO fiber languages,
  deterministic NFA acceptance, and transfer-matrix word counts.
* `Computability.DFAOPriorityInterop.geomMatrix`,
  `Computability.DFAOPriorityInterop.geomMatrix_eq_inv_one_sub_X_smul`,
  `Computability.DFAOPriorityInterop.intGeneratingSeries_dfaoFiberLanguage_eq_sum_inv`,
  `Computability.DFAOPriorityInterop.dfao_languageGeneratingSeries_rational`: matrix resolvent and
  rationality of DFAO fiber generating series.
* `Computability.DFAOPriorityInterop.kKernel_finite_iff_realizedByDFAO`,
  `Computability.DFAOPriorityInterop.kKernel_finite_iff_realizedByReverseDFAO`,
  `Computability.DFAOPriorityInterop.kKernel_finite_iff_exists_uniformMorphism`,
  `Computability.DFAOPriorityInterop.isAutomatic_mulIndep_iff_eventuallyPeriodic`: Eilenberg and
  Cobham characterizations.
* `Computability.DFAOPriorityInterop.dfao_closure_productCodingSubsequence`,
  `Computability.DFAOPriorityInterop.isAutomatic_of_uniformMorphism_coding`: closure under coded
  product arithmetic progressions and uniform morphisms.
* `Computability.DFAOPriorityInterop.thueMorseDFAO`,
  `Computability.DFAOPriorityInterop.thueMorseDFAO_generatingSeries_eq`,
  `Computability.DFAOPriorityInterop.thueMorse_kernel_and_cobham_witness`,
  `Computability.DFAOPriorityInterop.rudinShapiro_kernel_and_cobham_witness`: explicit positive and
  negative witnesses.
-/

public section

namespace Computability.DFAOPriorityInterop

open TauCeti

/-! ### Section 1: DFAO Fiber Languages, Deterministic NFAs, and Transfer Matrices -/

section FiberLanguages

universe u v w u' v' w'

variable {α : Type u} {σ : Type v} {Δ : Type w}

/-- The output fiber language of a `TauCeti.DFAO` `M` associated with an accepting output subset
`S : Set Δ`, consisting of all words `w : List α` on which `M` outputs an element of `S`. -/
@[expose]
def dfaoFiberLanguage (M : TauCeti.DFAO α σ Δ) (S : Set Δ) : Language α :=
  {w : List α | M.output (M.eval w) ∈ S}

/-- Definitional unfolding of `dfaoFiberLanguage`. -/
theorem dfaoFiberLanguage_def (M : TauCeti.DFAO α σ Δ) (S : Set Δ) :
    dfaoFiberLanguage M S = {w : List α | M.output (M.eval w) ∈ S} :=
  rfl

/-- Membership characterization for `dfaoFiberLanguage`. -/
@[simp, grind =]
theorem mem_dfaoFiberLanguage_iff (M : TauCeti.DFAO α σ Δ) (S : Set Δ) (w : List α) :
    w ∈ dfaoFiberLanguage M S ↔ M.output (M.eval w) ∈ S :=
  Iff.rfl

/-- The fiber language `dfaoFiberLanguage M S` coincides with the language accepted by the
complete `DFA` `M.toDFA S`. -/
theorem dfaoFiberLanguage_eq_accepts_toDFA (M : TauCeti.DFAO α σ Δ) (S : Set Δ) :
    dfaoFiberLanguage M S = (M.toDFA S).accepts := by
  ext w
  rw [mem_dfaoFiberLanguage_iff, TauCeti.DFAO.mem_accepts_toDFA]

/-- Monotonicity of `dfaoFiberLanguage` with respect to the output subset `S`. -/
theorem dfaoFiberLanguage_mono (M : TauCeti.DFAO α σ Δ) {S T : Set Δ} (hST : S ⊆ T) :
    ∀ w : List α, w ∈ dfaoFiberLanguage M S → w ∈ dfaoFiberLanguage M T :=
  fun _ hw ↦ hST hw

/-- Empty output subset yields the empty fiber language. -/
@[simp]
theorem dfaoFiberLanguage_empty (M : TauCeti.DFAO α σ Δ) :
    dfaoFiberLanguage M ∅ = 0 := by
  ext w
  rw [mem_dfaoFiberLanguage_iff]
  exact Set.mem_empty_iff_false _

/-- Universal output subset yields the universal fiber language. -/
@[simp]
theorem dfaoFiberLanguage_univ (M : TauCeti.DFAO α σ Δ) :
    dfaoFiberLanguage M Set.univ = ⊤ := by
  ext w
  rw [mem_dfaoFiberLanguage_iff]
  exact iff_true_intro (Set.mem_univ _)

/-- Fiber language of a union is the union (join) of fiber languages. -/
@[simp]
theorem dfaoFiberLanguage_union (M : TauCeti.DFAO α σ Δ) (S T : Set Δ) :
    dfaoFiberLanguage M (S ∪ T) = dfaoFiberLanguage M S + dfaoFiberLanguage M T := by
  ext w
  rw [Language.mem_add, mem_dfaoFiberLanguage_iff, mem_dfaoFiberLanguage_iff,
    mem_dfaoFiberLanguage_iff, Set.mem_union]

/-- Fiber language of an intersection is the intersection of fiber languages. -/
@[simp]
theorem dfaoFiberLanguage_inter (M : TauCeti.DFAO α σ Δ) (S T : Set Δ) :
    dfaoFiberLanguage M (S ∩ T) = dfaoFiberLanguage M S ⊓ dfaoFiberLanguage M T := by
  ext w
  rw [Language.mem_inf, mem_dfaoFiberLanguage_iff, mem_dfaoFiberLanguage_iff,
    mem_dfaoFiberLanguage_iff, Set.mem_inter_iff]

/-- Fiber language of a complement is the complement of the fiber language. -/
@[simp]
theorem dfaoFiberLanguage_compl (M : TauCeti.DFAO α σ Δ) (S : Set Δ) :
    dfaoFiberLanguage M Sᶜ = (dfaoFiberLanguage M S)ᶜ := by
  ext w
  change M.output (M.eval w) ∈ Sᶜ ↔ ¬ w ∈ dfaoFiberLanguage M S
  rw [Set.mem_compl_iff, mem_dfaoFiberLanguage_iff]

/-- Functoriality of `dfaoFiberLanguage` under `TauCeti.DFAO.mapOutput`. -/
@[simp]
theorem dfaoFiberLanguage_mapOutput {Δ' : Type w'} (M : TauCeti.DFAO α σ Δ) (f : Δ → Δ')
    (S : Set Δ') :
    dfaoFiberLanguage (M.mapOutput f) S = dfaoFiberLanguage M (f ⁻¹' S) := by
  ext w
  rw [mem_dfaoFiberLanguage_iff, mem_dfaoFiberLanguage_iff, TauCeti.DFAO.mapOutput_output,
    TauCeti.DFAO.eval_mapOutput, Set.mem_preimage]

/-- Functoriality of `dfaoFiberLanguage` under input alphabet pullback `TauCeti.DFAO.comap`. -/
@[simp]
theorem dfaoFiberLanguage_comap {α' : Type u'} (M : TauCeti.DFAO α σ Δ) (f : α' → α)
    (S : Set Δ) :
    dfaoFiberLanguage (M.comap f) S = (List.map f ⁻¹' (dfaoFiberLanguage M S) : Language α') := by
  ext w
  rw [mem_dfaoFiberLanguage_iff, TauCeti.DFAO.comap_output, TauCeti.DFAO.eval_comap]
  rfl

/-- State-space reindexing invariance of `dfaoFiberLanguage`. -/
@[simp]
theorem dfaoFiberLanguage_reindex {σ' : Type v'} (M : TauCeti.DFAO α σ Δ) (g : σ ≃ σ')
    (S : Set Δ) :
    dfaoFiberLanguage (TauCeti.DFAO.reindex g M) S = dfaoFiberLanguage M S := by
  ext w
  rw [mem_dfaoFiberLanguage_iff, mem_dfaoFiberLanguage_iff, TauCeti.DFAO.output_eval_reindex]

/-- Product compatibility of `dfaoFiberLanguage` on `S ×ˢ T`. -/
@[simp]
theorem dfaoFiberLanguage_prod {τ : Type v'} {Δ' : Type w'} (M : TauCeti.DFAO α σ Δ)
    (N : TauCeti.DFAO α τ Δ') (S : Set Δ) (T : Set Δ') :
    dfaoFiberLanguage (M.prod N) (S ×ˢ T) =
      dfaoFiberLanguage M S ⊓ dfaoFiberLanguage N T := by
  ext w
  rw [Language.mem_inf, mem_dfaoFiberLanguage_iff, mem_dfaoFiberLanguage_iff,
    mem_dfaoFiberLanguage_iff, TauCeti.DFAO.prod_output, TauCeti.DFAO.eval_prod, Set.mem_prod]

/-- Every DFAO fiber language is accepted by a deterministic, total, and unambiguous `NFA`,
namely `(M.toDFA S).toNFA`. -/
theorem dfao_fiberLanguage_acceptedByDetNFA (M : TauCeti.DFAO α σ Δ) (S : Set Δ) :
    ∃ N : NFA α σ, N.IsDeterministic ∧ N.IsTotal ∧ N.IsUnambiguous ∧
      N.accepts = dfaoFiberLanguage M S := by
  refine ⟨(M.toDFA S).toNFA, NFA.isDeterministic_toNFA _, NFA.isTotal_toNFA _,
    (NFA.isDeterministic_toNFA _).isUnambiguous, ?_⟩
  rw [DFA.toNFA_correct, dfaoFiberLanguage_eq_accepts_toDFA]

/-- When the state space `σ` is finite, every DFAO fiber language `dfaoFiberLanguage M S` is
regular. -/
theorem isRegular_dfaoFiberLanguage [Finite σ] (M : TauCeti.DFAO α σ Δ) (S : Set Δ) :
    (dfaoFiberLanguage M S).IsRegular := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  rw [dfaoFiberLanguage_eq_accepts_toDFA]
  exact Language.isRegular_iff.mpr ⟨σ, inferInstance, M.toDFA S, rfl⟩

/-- The transition-multiplicity matrix of a DFAO `M` over a semiring `R`, counting input symbols
mapping state `p` to state `q`, defined via `(M.toDFA ∅).sumMatrix R`. -/
@[expose]
def dfaoTransitionMatrix (R : Type*) [AddCommMonoidWithOne R] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) : Matrix σ σ R :=
  (M.toDFA ∅).sumMatrix R

/-- Definitional unfolding of `dfaoTransitionMatrix`. -/
theorem dfaoTransitionMatrix_def (R : Type*) [AddCommMonoidWithOne R] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) :
    dfaoTransitionMatrix R M = (M.toDFA ∅).sumMatrix R :=
  rfl

/-- Agreement of `dfaoTransitionMatrix` with `(M.toDFA S).sumMatrix R` for any output set `S`. -/
theorem dfaoTransitionMatrix_eq_toDFA_sumMatrix (R : Type*) [AddCommMonoidWithOne R] [Fintype α]
    [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (S : Set Δ) :
    dfaoTransitionMatrix R M = (M.toDFA S).sumMatrix R := by
  rw [dfaoTransitionMatrix_def, DFA.sumMatrix_def, DFA.sumMatrix_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ext p q
  simp [DFA.letterMatrix_apply]

/-- Entrywise formula for `dfaoTransitionMatrix`: `(p, q)` counts symbols `a : α` with
`M.step p a = q`. -/
@[simp]
theorem dfaoTransitionMatrix_apply (R : Type*) [AddCommMonoidWithOne R] [Fintype α]
    [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (p q : σ) :
    dfaoTransitionMatrix R M p q =
      ((Finset.univ.filter fun a : α ↦ M.step p a = q).card : R) := by
  rw [dfaoTransitionMatrix_def, DFA.sumMatrix_def, Matrix.sum_apply]
  simp only [DFA.letterMatrix_apply, TauCeti.DFAO.toDFA_step]
  exact Finset.sum_boole (fun a : α ↦ M.step p a = q) Finset.univ

private def dfaoStateLang (M : TauCeti.DFAO α σ Δ) (p q : σ) : Language α :=
  {w : List α | M.evalFrom p w = q}

private theorem wordCount_cons_split_local {α₀ : Type u} [Fintype α₀]
    (P : α₀ → List α₀ → Prop) (n : ℕ) :
    Nat.card {u : List α₀ | (∃ a w, u = a :: w ∧ P a w) ∧ u.length = n + 1} =
      ∑ a : α₀, Nat.card {w : List α₀ | P a w ∧ w.length = n} := by
  let e : {u : List α₀ | (∃ a w, u = a :: w ∧ P a w) ∧ u.length = n + 1} ≃
      Σ a : α₀, {w : List α₀ | P a w ∧ w.length = n} :=
    { toFun := fun u ↦ match u with
        | ⟨[], hu⟩ => absurd hu.2 (Nat.succ_ne_zero n).symm
        | ⟨a :: w, hu⟩ =>
          ⟨a, ⟨w, ⟨by
            rcases hu.1 with ⟨a', w', heq, hP⟩
            injection heq with ha hw
            subst ha hw
            exact hP, Nat.succ.inj hu.2⟩⟩⟩
      invFun := fun ⟨a, w, hw⟩ ↦ ⟨a :: w, ⟨⟨a, w, rfl, hw.1⟩, congrArg Nat.succ hw.2⟩⟩
      left_inv := fun u ↦ by
        rcases u with ⟨_ | ⟨a, w⟩, hu⟩
        · exact absurd hu.2 (Nat.succ_ne_zero n).symm
        · rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have : ∀ a : α₀, Finite {w : List α₀ | P a w ∧ w.length = n} := fun a ↦
    (Language.finite_words_of_length ({w | P a w} : Language α₀) n).to_subtype
  rw [Nat.card_congr e, Nat.card_sigma]

private theorem dfaoTransitionMatrix_pow_nat [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) :
    ∀ (n : ℕ) (p q : σ),
      ((dfaoTransitionMatrix ℕ M ^ n) p q) = Language.wordCount (dfaoStateLang M p q) n
  | 0, p, q => by
    rw [pow_zero, Matrix.one_apply, Language.wordCount_zero]
    by_cases hpq : p = q
    · subst hpq
      have hyes : [] ∈ dfaoStateLang M p p := by
        change M.evalFrom p [] = p
        rw [TauCeti.DFAO.evalFrom_nil]
      simp [hyes]
    · have hnot : [] ∉ dfaoStateLang M p q := by
        change M.evalFrom p [] ≠ q
        rw [TauCeti.DFAO.evalFrom_nil]
        exact hpq
      simp [hpq, hnot]
  | n + 1, p, q => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [dfaoTransitionMatrix_pow_nat M n]
    have hsplit : Language.wordCount (dfaoStateLang M p q) (n + 1) =
        ∑ a : α, Language.wordCount (dfaoStateLang M (M.step p a) q) n := by
      simp only [Language.wordCount_def]
      have heq : {u : List α | u ∈ dfaoStateLang M p q ∧ u.length = n + 1} =
          {u : List α | (∃ a w, u = a :: w ∧ w ∈ dfaoStateLang M (M.step p a) q) ∧
            u.length = n + 1} := by
        ext u
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu, hlen⟩
          rcases u with _ | ⟨a, w⟩
          · simp at hlen
          · refine ⟨⟨a, w, rfl, ?_⟩, hlen⟩
            change M.evalFrom (M.step p a) w = q
            rw [← TauCeti.DFAO.evalFrom_cons]
            exact hu
        · rintro ⟨⟨a, w, rfl, hw⟩, hlen⟩
          refine ⟨?_, hlen⟩
          change M.evalFrom p (a :: w) = q
          rw [TauCeti.DFAO.evalFrom_cons]
          exact hw
      rw [heq]
      exact wordCount_cons_split_local (fun a w ↦ w ∈ dfaoStateLang M (M.step p a) q) n
    rw [hsplit]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset σ))
      (g := fun a ↦ M.step p a)
      (f := fun a ↦ Language.wordCount (dfaoStateLang M (M.step p a) q) n)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, smul_eq_mul, dfaoTransitionMatrix_apply, Nat.cast_id]

/-- Exact `ℕ`-valued transfer-matrix power formula for the length-`n` word count of a DFAO fiber
language. -/
theorem nat_wordCount_dfaoFiberLanguage_eq_sum_pow [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (S : Set Δ) [DecidablePred (· ∈ S)] (n : ℕ) :
    Language.wordCount (dfaoFiberLanguage M S) n =
      ∑ q ∈ Finset.univ.filter (fun q ↦ M.output q ∈ S),
        (dfaoTransitionMatrix ℕ M ^ n) M.start q := by
  simp_rw [dfaoTransitionMatrix_pow_nat M n]
  simp only [Language.wordCount_def]
  let F : Finset σ := Finset.univ.filter (fun q ↦ M.output q ∈ S)
  have : ∀ q : {q // q ∈ F},
      Finite {w : List α | w ∈ dfaoStateLang M M.start q.1 ∧ w.length = n} := fun q ↦
    (Language.finite_words_of_length (dfaoStateLang M M.start q.1) n).to_subtype
  let e : {w : List α | w ∈ dfaoFiberLanguage M S ∧ w.length = n} ≃
      Σ q : {q // q ∈ F}, {w : List α | w ∈ dfaoStateLang M M.start q.1 ∧ w.length = n} :=
    { toFun := fun x ↦
        ⟨⟨M.eval x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.1⟩⟩,
          ⟨x.1, (TauCeti.DFAO.eval_eq_evalFrom M x.1).symm, x.2.2⟩⟩
      invFun := fun y ↦
        ⟨y.2.1, by
          have hw : M.eval y.2.1 = y.1.1 :=
            (TauCeti.DFAO.eval_eq_evalFrom M y.2.1).trans y.2.2.1
          change M.output (M.eval y.2.1) ∈ S
          rw [hw]
          exact (Finset.mem_filter.mp y.1.2).2, y.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        rcases y with ⟨⟨q, hqF⟩, ⟨w, hwq, hwn⟩⟩
        have hqeq : M.eval w = q := (TauCeti.DFAO.eval_eq_evalFrom M w).trans hwq
        subst hqeq
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort F]

/-- Exact `ℤ`-valued transfer-matrix power formula for the length-`n` word count of a DFAO fiber
language: `(wordCount (dfaoFiberLanguage M S) n : ℤ)` equals the sum of `(M_trans ^ n) M.start q`
over `M.output q ∈ S`. -/
theorem wordCount_dfaoFiberLanguage_eq_sum_pow [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (S : Set Δ) [DecidablePred (· ∈ S)] (n : ℕ) :
    (Language.wordCount (dfaoFiberLanguage M S) n : ℤ) =
      ∑ q ∈ Finset.univ.filter (fun q ↦ M.output q ∈ S),
        (dfaoTransitionMatrix ℤ M ^ n) M.start q := by
  rw [nat_wordCount_dfaoFiberLanguage_eq_sum_pow M S n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let f : ℕ →+* ℤ := Nat.castRingHom ℤ
  have hmap : dfaoTransitionMatrix ℤ M = (dfaoTransitionMatrix ℕ M).map f := by
    ext r s
    rw [Matrix.map_apply, dfaoTransitionMatrix_apply, dfaoTransitionMatrix_apply]
    rfl
  rw [hmap, ← Matrix.map_pow, Matrix.map_apply]
  rfl

/-- Non-vacuity witness for Section 1: a `2`-state toggle DFAO over `Bool` has deterministic,
total, unambiguous NFA acceptance and non-empty fiber language of word count `1` in every length. -/
theorem fiberLanguage_nonVacuity_witness :
    ∃ (M : TauCeti.DFAO Bool Bool Bool),
      (∃ N : NFA Bool Bool, N.IsDeterministic ∧ N.IsTotal ∧ N.IsUnambiguous ∧
        N.accepts = dfaoFiberLanguage M {true}) ∧
      Language.wordCount (dfaoFiberLanguage M {true}) 0 = 1 ∧
      Language.wordCount (dfaoFiberLanguage M {true}) 1 = 1 := by
  classical
  let M : TauCeti.DFAO Bool Bool Bool :=
    { step := fun q a ↦ xor q a
      start := true
      output := id }
  refine ⟨M, dfao_fiberLanguage_acceptedByDetNFA M {true}, ?_, ?_⟩
  · rw [Language.wordCount_zero]
    have h0 : [] ∈ dfaoFiberLanguage M {true} := by
      change M.output (M.eval []) ∈ ({true} : Set Bool)
      simp [M]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd h0 hnot
  · rw [nat_wordCount_dfaoFiberLanguage_eq_sum_pow M {true} 1]
    have hF : Finset.univ.filter (fun q : Bool ↦ M.output q ∈ ({true} : Set Bool)) = {true} := by
      ext q
      cases q <;> simp [M]
    rw [hF, Finset.sum_singleton, pow_one, dfaoTransitionMatrix_apply]
    have hfilt : (Finset.univ.filter fun a : Bool ↦ M.step true a = true) = {false} := by
      ext a
      cases a <;> simp [M]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]

end FiberLanguages

/-! ### Section 2: Matrix Power Series Resolvent `(I - X M)⁻¹` and Rationality of Fiber Series -/

section MatrixResolvent

/-- Formal matrix geometric series `∑_{n ≥ 0} A^n X^n ∈ M_σ(ℤ⟦X⟧)` attached to an integer
matrix `A : Matrix σ σ ℤ`. -/
@[expose]
noncomputable def geomMatrix {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℤ) :
    Matrix σ σ (PowerSeries ℤ) :=
  Matrix.of fun p q ↦ PowerSeries.mk fun n ↦ (A ^ n) p q

/-- Entrywise `n`-th power series coefficient of `geomMatrix A`. -/
@[simp]
theorem coeff_geomMatrix_apply {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℤ)
    (p q : σ) (n : ℕ) :
    PowerSeries.coeff n (geomMatrix A p q) = (A ^ n) p q := by
  simp [geomMatrix]

/-- Constant coefficient of `1 - PowerSeries.X • A.map PowerSeries.C` is the identity matrix. -/
theorem constantCoeff_one_sub_X_smul {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℤ) :
    (PowerSeries.constantCoeff (R := ℤ)).mapMatrix
        ((1 : Matrix σ σ (PowerSeries ℤ)) -
          (PowerSeries.X : PowerSeries ℤ) •
            (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A) = 1 := by
  ext p q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, PowerSeries.constantCoeff_X, zero_mul,
    sub_zero]
  split_ifs <;> simp

/-- The determinant of `1 - PowerSeries.X • A.map PowerSeries.C` has constant coefficient `1`. -/
theorem constantCoeff_det_one_sub_X_smul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℤ) :
    PowerSeries.constantCoeff
        ((1 : Matrix σ σ (PowerSeries ℤ)) -
          (PowerSeries.X : PowerSeries ℤ) •
            (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A).det = 1 := by
  let M : Matrix σ σ (PowerSeries ℤ) :=
    (1 : Matrix σ σ (PowerSeries ℤ)) -
      (PowerSeries.X : PowerSeries ℤ) • (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A
  change PowerSeries.constantCoeff M.det = 1
  rw [RingHom.map_det (PowerSeries.constantCoeff (R := ℤ)) M,
    constantCoeff_one_sub_X_smul A, Matrix.det_one]

/-- The determinant of `1 - PowerSeries.X • A.map PowerSeries.C` is a unit in `ℤ⟦X⟧`. -/
theorem isUnit_det_one_sub_X_smul {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℤ) :
    IsUnit ((1 : Matrix σ σ (PowerSeries ℤ)) -
      (PowerSeries.X : PowerSeries ℤ) •
        (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_det_one_sub_X_smul]
  exact isUnit_one

/-- Left resolvent identity: `(1 - X • A.map C) * geomMatrix A = 1` over `ℤ⟦X⟧`. -/
theorem one_sub_X_smul_mul_geomMatrix {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℤ) :
    ((1 : Matrix σ σ (PowerSeries ℤ)) -
      (PowerSeries.X : PowerSeries ℤ) •
        (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A) * geomMatrix A = 1 := by
  ext p q n
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, map_sub]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, sub_zero, coeff_geomMatrix_apply, pow_zero]
    split_ifs with hpq
    · subst hpq
      simp
    · simp [Matrix.one_apply_ne hpq]
  · have h1 : (PowerSeries.coeff (n + 1)) (if p = q then (1 : PowerSeries ℤ) else 0) = 0 := by
      split_ifs
      · exact (PowerSeries.coeff_one (n + 1)).trans
          (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n))
      · exact map_zero _
    rw [PowerSeries.coeff_succ_X_mul, h1, sub_eq_zero, coeff_geomMatrix_apply, Matrix.mul_apply,
      pow_succ', Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, PowerSeries.coeff_C_mul,
      coeff_geomMatrix_apply]

/-- Exact matrix resolvent identity: `geomMatrix A = (1 - X • A.map C)⁻¹`. -/
theorem geomMatrix_eq_inv_one_sub_X_smul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℤ) :
    geomMatrix A =
      ((1 : Matrix σ σ (PowerSeries ℤ)) -
        (PowerSeries.X : PowerSeries ℤ) •
          (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A)⁻¹ := by
  let M : Matrix σ σ (PowerSeries ℤ) :=
    (1 : Matrix σ σ (PowerSeries ℤ)) -
      (PowerSeries.X : PowerSeries ℤ) • (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A
  have hunit : IsUnit M.det := isUnit_det_one_sub_X_smul A
  calc
    geomMatrix A
      = (1 : Matrix σ σ (PowerSeries ℤ)) * geomMatrix A := (one_mul _).symm
    _ = (M⁻¹ * M) * geomMatrix A := by rw [Matrix.nonsing_inv_mul M hunit]
    _ = M⁻¹ * (M * geomMatrix A) := mul_assoc _ _ _
    _ = M⁻¹ * 1 := by rw [one_sub_X_smul_mul_geomMatrix A]
    _ = M⁻¹ := mul_one _

/-- Exact matrix-resolvent formula for the integer generating series of a DFAO fiber language,
summing `(1 - PowerSeries.X • PowerSeries.C.mapMatrix (dfaoTransitionMatrix ℤ M))⁻¹ M.start q`
over states `q` with `M.output q ∈ S`. -/
theorem intGeneratingSeries_dfaoFiberLanguage_eq_sum_inv {α σ Δ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (S : Set Δ) [DecidablePred (· ∈ S)] :
    Language.intGeneratingSeries (dfaoFiberLanguage M S) =
      ∑ q ∈ Finset.univ.filter (fun q ↦ M.output q ∈ S),
        (((1 : Matrix σ σ (PowerSeries ℤ)) -
          (PowerSeries.X : PowerSeries ℤ) •
            (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix
              (dfaoTransitionMatrix ℤ M))⁻¹) M.start q := by
  rw [← geomMatrix_eq_inv_one_sub_X_smul]
  ext n
  rw [Language.coeff_intGeneratingSeries, wordCount_dfaoFiberLanguage_eq_sum_pow M S n, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [coeff_geomMatrix_apply]

/-- **Rationality of DFAO fiber generating series**: for any finite-alphabet, finite-state DFAO
`M : TauCeti.DFAO α σ Δ` and output subset `S : Set Δ`:
(a) the `ℕ`-valued generating series `Language.generatingSeries (dfaoFiberLanguage M S)` is
`ℕ`-semiring-rational (`PowerSeries.IsSemiringRational`),
(b) the `ℤ`-valued generating series equals the sum of entries of the matrix resolvent
`(1 - X • M_trans)⁻¹` from `M.start` to states with output in `S`, and
(c) there exist `P, Q : Polynomial ℤ` with `Q.coeff 0 = 1` and
`(Q : PowerSeries ℤ) * intGeneratingSeries (dfaoFiberLanguage M S) = (P : PowerSeries ℤ)`. -/
theorem dfao_languageGeneratingSeries_rational {α σ Δ : Type*}
    [Fintype α] [Fintype σ] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (S : Set Δ) [DecidablePred (· ∈ S)] :
    PowerSeries.IsSemiringRational (Language.generatingSeries (dfaoFiberLanguage M S)) ∧
      (Language.intGeneratingSeries (dfaoFiberLanguage M S) =
        ∑ q ∈ Finset.univ.filter (fun q ↦ M.output q ∈ S),
          (((1 : Matrix σ σ (PowerSeries ℤ)) -
            (PowerSeries.X : PowerSeries ℤ) •
              (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix
                (dfaoTransitionMatrix ℤ M))⁻¹) M.start q) ∧
      (∃ P Q : Polynomial ℤ,
        Q.coeff 0 = 1 ∧
          (Q : PowerSeries ℤ) * Language.intGeneratingSeries (dfaoFiberLanguage M S) =
            (P : PowerSeries ℤ)) := by
  refine ⟨(isRegular_dfaoFiberLanguage M S).isSemiringRational_generatingSeries,
    intGeneratingSeries_dfaoFiberLanguage_eq_sum_inv M S, ?_⟩
  let A : Matrix σ σ ℤ := dfaoTransitionMatrix ℤ M
  let Mpoly : Matrix σ σ (Polynomial ℤ) :=
    (1 : Matrix σ σ (Polynomial ℤ)) -
      (Polynomial.X : Polynomial ℤ) • (Polynomial.C : ℤ →+* Polynomial ℤ).mapMatrix A
  let Mps : Matrix σ σ (PowerSeries ℤ) :=
    (1 : Matrix σ σ (PowerSeries ℤ)) -
      (PowerSeries.X : PowerSeries ℤ) • (PowerSeries.C : ℤ →+* PowerSeries ℤ).mapMatrix A
  let Q : Polynomial ℤ := Mpoly.det
  let P : Polynomial ℤ :=
    ∑ q ∈ Finset.univ.filter (fun q ↦ M.output q ∈ S), Mpoly.adjugate M.start q
  let coeHom : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  have hmapM : coeHom.mapMatrix Mpoly = Mps := by
    ext p q
    simp only [coeHom, Mpoly, Mps, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
    split_ifs <;> simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hQ0 : Q.coeff 0 = 1 := by
    have hconst : PowerSeries.constantCoeff (coeHom Q) = Q.coeff 0 := by
      simp [coeHom, Polynomial.coeToPowerSeries.ringHom_apply]
    rw [← hconst]
    have hdet : coeHom Q = Mps.det := by
      change coeHom Mpoly.det = Mps.det
      rw [RingHom.map_det coeHom Mpoly, hmapM]
    rw [hdet]
    exact constantCoeff_det_one_sub_X_smul A
  refine ⟨P, Q, hQ0, ?_⟩
  rw [intGeneratingSeries_dfaoFiberLanguage_eq_sum_inv M S, Finset.mul_sum]
  have hPsum : (P : PowerSeries ℤ) =
      ∑ q ∈ Finset.univ.filter (fun q ↦ M.output q ∈ S),
        ((Mpoly.adjugate M.start q : Polynomial ℤ) : PowerSeries ℤ) := by
    change coeHom (∑ q ∈ Finset.univ.filter (fun q ↦ M.output q ∈ S),
      Mpoly.adjugate M.start q) = _
    rw [map_sum]
    rfl
  rw [hPsum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hadj : Mps * Mps.adjugate = Mps.det • (1 : Matrix σ σ (PowerSeries ℤ)) :=
    Matrix.mul_adjugate Mps
  have hunit : IsUnit Mps.det := isUnit_det_one_sub_X_smul A
  have hinv_eq : Mps.det • Mps⁻¹ = Mps.adjugate := by
    calc
      Mps.det • Mps⁻¹
        = (1 : Matrix σ σ (PowerSeries ℤ)) * (Mps.det • Mps⁻¹) := (one_mul _).symm
      _ = (Mps⁻¹ * Mps) * (Mps.det • Mps⁻¹) := by rw [Matrix.nonsing_inv_mul Mps hunit]
      _ = Mps⁻¹ * (Mps * (Mps.det • Mps⁻¹)) := mul_assoc _ _ _
      _ = Mps⁻¹ * (Mps.det • (Mps * Mps⁻¹)) := by rw [Matrix.mul_smul]
      _ = Mps⁻¹ * (Mps.det • (1 : Matrix σ σ (PowerSeries ℤ))) := by
          rw [Matrix.mul_nonsing_inv Mps hunit]
      _ = Mps⁻¹ * (Mps * Mps.adjugate) := by rw [← hadj]
      _ = (Mps⁻¹ * Mps) * Mps.adjugate := (mul_assoc _ _ _).symm
      _ = 1 * Mps.adjugate := by rw [Matrix.nonsing_inv_mul Mps hunit]
      _ = Mps.adjugate := one_mul _
  have hentry := congrFun (congrFun hinv_eq M.start) q
  rw [Matrix.smul_apply, smul_eq_mul] at hentry
  have hdetQ : (Q : PowerSeries ℤ) = Mps.det := by
    change coeHom Mpoly.det = Mps.det
    rw [RingHom.map_det coeHom Mpoly, hmapM]
  have hadj_entry : ((Mpoly.adjugate M.start q : Polynomial ℤ) : PowerSeries ℤ) =
      Mps.adjugate M.start q := by
    change coeHom (Mpoly.adjugate M.start q) = Mps.adjugate M.start q
    rw [← hmapM, ← RingHom.map_adjugate coeHom Mpoly]
    rfl
  rw [hdetQ, hadj_entry]
  exact hentry

end MatrixResolvent

/-! ### Section 3: Eilenberg's Kernel Characterization, Reading Direction, and Cobham's Theorems -/

section KernelAndCobham

variable {k l : ℕ} [NeZero k] [NeZero l] {Δ : Type*} {a : ℕ → Δ}

/-- **Eilenberg's kernel theorem**: for `2 ≤ k`, a sequence `a : ℕ → Δ` has a finite `k`-kernel
`(TauCeti.kernel k a).Finite` if and only if it is realized by a finite-state `TauCeti.DFAO`
over `Fin k` reading canonical base-`k` digits least significant digit first. -/
theorem kKernel_finite_iff_realizedByDFAO (hk : 2 ≤ k) (a : ℕ → Δ) :
    (TauCeti.kernel k a).Finite ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin k) σ Δ),
        ∀ n, a n = M.output (M.eval ((Nat.digits k n).map (Fin.ofNat k))) := by
  rw [← TauCeti.isAutomatic_iff_finite_kernel hk, TauCeti.isAutomatic_iff]

/-- **Reading-direction invariance**: for `2 ≤ k`, finiteness of `TauCeti.kernel k a` is
equivalent to realization of `a` by a finite-state `TauCeti.DFAO` reading base-`k` digits
most significant digit first (`List.reverse`). -/
theorem kKernel_finite_iff_realizedByReverseDFAO (hk : 2 ≤ k) (a : ℕ → Δ) :
    (TauCeti.kernel k a).Finite ↔
      ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO (Fin k) σ Δ),
        ∀ n, a n = M.output (M.eval (((Nat.digits k n).map (Fin.ofNat k)).reverse)) := by
  rw [← TauCeti.isAutomatic_iff_finite_kernel hk, TauCeti.isAutomatic_iff_exists_dfao_reverse]

/-- **Cobham's uniform-morphism characterization**: for `2 ≤ k`, finiteness of
`TauCeti.kernel k a` is equivalent to `a` being a letter-to-letter coding of the fixed point of a
prolongable `k`-uniform morphism over a finite alphabet. -/
theorem kKernel_finite_iff_exists_uniformMorphism (hk : 2 ≤ k) (a : ℕ → Δ) :
    (TauCeti.kernel k a).Finite ↔
      ∃ (α : Type) (_ : Fintype α) (φ : TauCeti.UniformMorphism k α) (a₀ : α) (τ : α → Δ),
        φ.IsProlongable a₀ ∧ ∀ n, a n = τ (φ.fixedPoint a₀ n) := by
  rw [← TauCeti.isAutomatic_iff_finite_kernel hk, TauCeti.isAutomatic_iff_exists_uniformMorphism hk]

/-- **Cobham's theorem for multiplicatively independent bases**: if `k, l ≥ 2` satisfy
`k ^ m ≠ l ^ n` for all `m, n ≥ 1`, then a sequence is both `k`-automatic and `l`-automatic if
and only if it is eventually periodic. -/
theorem isAutomatic_mulIndep_iff_eventuallyPeriodic (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hind : ∀ m n, 0 < m → 0 < n → k ^ m ≠ l ^ n) (a : ℕ → Δ) :
    TauCeti.IsAutomatic k a ∧ TauCeti.IsAutomatic l a ↔
      ∃ N p, 0 < p ∧ ∀ t, N ≤ t → a (t + p) = a t :=
  TauCeti.isAutomatic_and_isAutomatic_iff hk hl hind

omit [NeZero k] in
/-- Whenever `(TauCeti.kernel k a).Finite`, every fiber language of the canonical kernel automaton
`TauCeti.kernelDFAO k a` is regular and has a rational generating series. -/
theorem kernelDFAO_fiberLanguage_rational {a : ℕ → Δ} (hfin : (TauCeti.kernel k a).Finite)
    (S : Set Δ) :
    (dfaoFiberLanguage (TauCeti.kernelDFAO k a) S).IsRegular ∧
      PowerSeries.IsSemiringRational
        (Language.generatingSeries (dfaoFiberLanguage (TauCeti.kernelDFAO k a) S)) ∧
      (∃ P Q : Polynomial ℤ,
        Q.coeff 0 = 1 ∧
          (Q : PowerSeries ℤ) *
            Language.intGeneratingSeries (dfaoFiberLanguage (TauCeti.kernelDFAO k a) S) =
            (P : PowerSeries ℤ)) := by
  classical
  let : Fintype (TauCeti.kernel k a) := hfin.fintype
  have hrat := dfao_languageGeneratingSeries_rational (TauCeti.kernelDFAO k a) S
  exact ⟨isRegular_dfaoFiberLanguage (TauCeti.kernelDFAO k a) S, hrat.1, hrat.2.2⟩

end KernelAndCobham

/-! ### Section 4: Closure Under Pointwise Operations, Codings, Subsequences, and Morphisms -/

section ClosureOperations

variable {k : ℕ} [NeZero k] {Δ Δ₁ Δ₂ Δ₃ : Type*}

/-- **Closure under coded product arithmetic progressions**: for `2 ≤ k`, if `a : ℕ → Δ₁` and
`b : ℕ → Δ₂` are `k`-automatic, then for any coding `f : Δ₁ × Δ₂ → Δ₃` and any arithmetic
progression `n ↦ m * n + c`, the sequence `fun n ↦ f (a (m * n + c), b (m * n + c))` is
`k`-automatic and has a finite `k`-kernel. -/
theorem dfao_closure_productCodingSubsequence (hk : 2 ≤ k) {a : ℕ → Δ₁} {b : ℕ → Δ₂}
    (ha : TauCeti.IsAutomatic k a) (hb : TauCeti.IsAutomatic k b)
    (f : Δ₁ × Δ₂ → Δ₃) (m c : ℕ) :
    TauCeti.IsAutomatic k (fun n ↦ f (a (m * n + c), b (m * n + c))) ∧
      (TauCeti.kernel k (fun n ↦ f (a (m * n + c), b (m * n + c)))).Finite := by
  have hpair : TauCeti.IsAutomatic k (fun n ↦ (a n, b n)) := ha.prodMk hb
  have hsub : TauCeti.IsAutomatic k (fun n ↦ (a (m * n + c), b (m * n + c))) :=
    hpair.comp_mul_add m c
  have hcoded : TauCeti.IsAutomatic k (fun n ↦ f (a (m * n + c), b (m * n + c))) :=
    hsub.map f
  exact ⟨hcoded, (TauCeti.isAutomatic_iff_finite_kernel hk).mp hcoded⟩

/-- Closure of `k`-automaticity under output codings. -/
theorem isAutomatic_coding {a : ℕ → Δ₁} (ha : TauCeti.IsAutomatic k a) (f : Δ₁ → Δ₂) :
    TauCeti.IsAutomatic k (fun n ↦ f (a n)) :=
  ha.map f

/-- Closure of `k`-automaticity under arbitrary binary pointwise combinations. -/
theorem isAutomatic_binaryOp {a : ℕ → Δ₁} {b : ℕ → Δ₂} (ha : TauCeti.IsAutomatic k a)
    (hb : TauCeti.IsAutomatic k b) (g : Δ₁ → Δ₂ → Δ₃) :
    TauCeti.IsAutomatic k (fun n ↦ g (a n) (b n)) :=
  ha.map₂ hb g

/-- Closure of `k`-automaticity under arithmetic-progression decimation `n ↦ m * n + c`. -/
theorem isAutomatic_arithProg {a : ℕ → Δ} (ha : TauCeti.IsAutomatic k a) (m c : ℕ) :
    TauCeti.IsAutomatic k (fun n ↦ a (m * n + c)) :=
  ha.comp_mul_add m c

/-- Closure of `k`-automaticity under right-padded shifts `TauCeti.shiftRightPad`. -/
theorem isAutomatic_shiftRightPad {a : ℕ → Δ} (ha : TauCeti.IsAutomatic k a) (c : ℕ) (x₀ : Δ) :
    TauCeti.IsAutomatic k (TauCeti.shiftRightPad c x₀ a) :=
  ha.shiftRightPad c x₀

/-- Closure of `k`-automaticity under upsampling `TauCeti.upsample`. -/
theorem isAutomatic_upsample {a : ℕ → Δ} (ha : TauCeti.IsAutomatic k a) (r₀ : ℕ) (z : Δ) :
    TauCeti.IsAutomatic k (TauCeti.upsample k r₀ z a) :=
  ha.upsample r₀ z

/-- Every letter-to-letter coding of the morphic sequence generated by a `k`-uniform morphism over
a finite alphabet is `k`-automatic and has a finite `k`-kernel when `2 ≤ k`. -/
theorem isAutomatic_of_uniformMorphism_coding (hk : 2 ≤ k) {α : Type*} [Finite α]
    (φ : TauCeti.UniformMorphism k α) (a₀ : α) (τ : α → Δ) :
    TauCeti.IsAutomatic k (fun n ↦ τ (φ.fixedPoint a₀ n)) ∧
      (TauCeti.kernel k (fun n ↦ τ (φ.fixedPoint a₀ n))).Finite := by
  have hauto : TauCeti.IsAutomatic k (fun n ↦ τ (φ.fixedPoint a₀ n)) :=
    φ.isAutomatic_map_fixedPoint a₀ τ
  exact ⟨hauto, (TauCeti.isAutomatic_iff_finite_kernel hk).mp hauto⟩

end ClosureOperations

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Explicit `2`-state DFAO computing the Thue–Morse sequence `TauCeti.thueMorse` over `Fin 2`. -/
@[expose]
def thueMorseDFAO : TauCeti.DFAO (Fin 2) Bool Bool where
  step q d := if d = 0 then q else !q
  start := false
  output := id

/-- Definitional unfolding of `thueMorseDFAO`. -/
theorem thueMorseDFAO_def :
    thueMorseDFAO =
      { step := fun q d ↦ if d = 0 then q else !q
        start := false
        output := id } :=
  rfl

/-- Transition rule of `thueMorseDFAO`. -/
@[simp, grind =]
theorem thueMorseDFAO_step (q : Bool) (d : Fin 2) :
    thueMorseDFAO.step q d = if d = 0 then q else !q :=
  rfl

/-- Initial state of `thueMorseDFAO` is `false`. -/
@[simp, grind =]
theorem thueMorseDFAO_start : thueMorseDFAO.start = false :=
  rfl

/-- Output function of `thueMorseDFAO` is `id`. -/
@[simp, grind =]
theorem thueMorseDFAO_output (q : Bool) : thueMorseDFAO.output q = q :=
  rfl

private theorem thueMorseDFAO_evalFrom_eq (q : Bool) (w : List (Fin 2)) :
    thueMorseDFAO.evalFrom q w =
      xor q (decide ((w.map Fin.val).sum % 2 = 1)) := by
  induction w generalizing q with
  | nil => simp
  | cons d w ih =>
    rw [TauCeti.DFAO.evalFrom_cons, ih]
    fin_cases d
    · simp
    · simp only [thueMorseDFAO_step, Fin.isValue, List.map_cons, List.sum_cons, add_comm 1 _]
      rcases Nat.mod_two_eq_zero_or_one (List.map Fin.val w).sum with hs | hs
      · cases q <;> simp [Nat.add_mod, hs]
      · cases q <;> simp [Nat.add_mod, hs]

/-- `thueMorseDFAO` computes `TauCeti.thueMorse n` on canonical base-`2` digits of every `n`. -/
theorem thueMorseDFAO_eval_digits (n : ℕ) :
    thueMorseDFAO.output (thueMorseDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) =
      TauCeti.thueMorse n := by
  rw [thueMorseDFAO_output, TauCeti.DFAO.eval_eq_evalFrom, thueMorseDFAO_start,
    thueMorseDFAO_evalFrom_eq, Bool.false_xor, List.map_map]
  have hmap : List.map (Fin.val ∘ Fin.ofNat 2) (Nat.digits 2 n) = Nat.digits 2 n := by
    simpa [List.map_map] using Nat.map_val_map_ofNat_digits (by decide : 2 ≤ 2) n
  rw [hmap, TauCeti.thueMorse_def]

/-- Positive concrete witness for `dfaoTransitionMatrix`: the integer transition matrix of
`thueMorseDFAO` is the `2 × 2` all-ones matrix `J`. -/
theorem dfaoTransitionMatrix_thueMorseDFAO :
    dfaoTransitionMatrix ℤ thueMorseDFAO = Matrix.of (fun _ _ : Bool ↦ (1 : ℤ)) := by
  ext p q
  rw [dfaoTransitionMatrix_apply, Matrix.of_apply]
  cases p <;> cases q
  · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step false a = false) =
        {0} := by
      ext a; fin_cases a <;> simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step false a = true) =
        {1} := by
      ext a; fin_cases a <;> simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step true a = false) =
        {1} := by
      ext a; fin_cases a <;> simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step true a = true) =
        {0} := by
      ext a; fin_cases a <;> simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- Negative contrast witness for `dfaoTransitionMatrix`: `dfaoTransitionMatrix ℤ thueMorseDFAO`
is not the identity matrix, whereas the stationary `2`-state DFAO has off-diagonal entry `0`. -/
theorem dfaoTransitionMatrix_negative_witness :
    dfaoTransitionMatrix ℤ thueMorseDFAO ≠ 1 ∧
      dfaoTransitionMatrix ℤ (⟨fun q _ ↦ q, false, id⟩ : TauCeti.DFAO (Fin 2) Bool Bool)
        false true = 0 := by
  constructor
  · intro h
    have hft := congrFun (congrFun h false) true
    rw [dfaoTransitionMatrix_thueMorseDFAO, Matrix.of_apply, Matrix.one_apply_ne (by decide)]
      at hft
    omega
  · rw [dfaoTransitionMatrix_apply]
    have hfilt : (Finset.univ.filter fun _ : Fin 2 ↦ false = true) = ∅ := by
      ext a; simp
    rw [hfilt, Finset.card_empty, Nat.cast_zero]

/-- Positive concrete witness for `geomMatrix`: for `m ≥ 0`, every entry of the `(m + 1)`-st
coefficient of `geomMatrix (dfaoTransitionMatrix ℤ thueMorseDFAO)` equals `2 ^ m`. -/
theorem coeff_geomMatrix_thueMorseDFAO_succ (m : ℕ) (p q : Bool) :
    PowerSeries.coeff (m + 1) (geomMatrix (dfaoTransitionMatrix ℤ thueMorseDFAO) p q) =
      (2 : ℤ) ^ m := by
  rw [coeff_geomMatrix_apply, dfaoTransitionMatrix_thueMorseDFAO]
  induction m generalizing p q with
  | zero =>
    rw [pow_one, pow_zero, Matrix.of_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Matrix.of_apply, mul_one]
    simp [pow_succ']

/-- Negative contrast witness for `geomMatrix`: `geomMatrix (dfaoTransitionMatrix ℤ thueMorseDFAO)`
is not the identity matrix, and its off-diagonal `(false, true)` entry has constant term `0`. -/
theorem geomMatrix_thueMorseDFAO_negative_witness :
    geomMatrix (dfaoTransitionMatrix ℤ thueMorseDFAO) ≠ 1 ∧
      PowerSeries.coeff 0 (geomMatrix (dfaoTransitionMatrix ℤ thueMorseDFAO) false true) = 0 := by
  constructor
  · intro h
    have h1 := congrArg (PowerSeries.coeff 1) (congrFun (congrFun h false) true)
    rw [coeff_geomMatrix_thueMorseDFAO_succ 0 false true, Matrix.one_apply_ne (by decide),
      map_zero] at h1
    omega
  · rw [coeff_geomMatrix_apply, pow_zero, Matrix.one_apply_ne (by decide)]

/-- Concrete positive and negative membership witnesses for `dfaoFiberLanguage`: `[1]` lies in
`dfaoFiberLanguage thueMorseDFAO {true}`, whereas `[]` and `[1, 1]` do not. -/
theorem dfaoFiberLanguage_thueMorseDFAO_membership_witness :
    [(1 : Fin 2)] ∈ dfaoFiberLanguage thueMorseDFAO {true} ∧
      ([] : List (Fin 2)) ∉ dfaoFiberLanguage thueMorseDFAO {true} ∧
      [(1 : Fin 2), 1] ∉ dfaoFiberLanguage thueMorseDFAO {true} := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [mem_dfaoFiberLanguage_iff, TauCeti.DFAO.eval_eq_evalFrom]

/-- Sharpness negative witness for `isRegular_dfaoFiberLanguage`: an infinite-state `DFAO` over
`Unit` with state space `ℕ` can realize the non-regular dyadic-length language as a fiber
language. -/
theorem exists_infiniteState_dfaoFiberLanguage_not_isRegular :
    ∃ M : TauCeti.DFAO Unit ℕ Bool, ¬ (dfaoFiberLanguage M {true}).IsRegular := by
  classical
  let M : TauCeti.DFAO Unit ℕ Bool :=
    { step := fun q _ ↦ q + 1
      start := 0
      output := fun q ↦ decide (∃ k : ℕ, q = 2 ^ k) }
  have heval : ∀ (q : ℕ) (w : List Unit), M.evalFrom q w = q + w.length := by
    intro q w
    induction w generalizing q with
    | nil => simp [TauCeti.DFAO.evalFrom_nil]
    | cons _ w ih =>
      rw [TauCeti.DFAO.evalFrom_cons, ih]
      dsimp [M]
      omega
  have hlang : dfaoFiberLanguage M {true} = Language.dyadicLengthLanguage := by
    ext w
    rw [mem_dfaoFiberLanguage_iff, Set.mem_singleton_iff, Language.mem_dyadicLengthLanguage_iff,
      TauCeti.DFAO.eval_eq_evalFrom, heval]
    simp [M]
  exact ⟨M, hlang ▸ Language.not_isRegular_dyadicLengthLanguage⟩

/-- Exact length-`n` word count of the `true`-fiber language of `thueMorseDFAO`: `0` at `n = 0`,
and `2 ^ (n - 1)` for `n ≥ 1`. -/
theorem wordCount_thueMorseDFAO_true (n : ℕ) :
    Language.wordCount (dfaoFiberLanguage thueMorseDFAO {true}) n =
      if n = 0 then 0 else 2 ^ (n - 1) := by
  rw [nat_wordCount_dfaoFiberLanguage_eq_sum_pow thueMorseDFAO {true} n]
  have hF : Finset.univ.filter (fun q : Bool ↦ thueMorseDFAO.output q ∈ ({true} : Set Bool)) =
      {true} := by
    ext q
    cases q <;> simp
  rw [hF, Finset.sum_singleton]
  let M := dfaoTransitionMatrix ℕ thueMorseDFAO
  have hM : ∀ p q : Bool, M p q = 1 := by
    intro p q
    dsimp only [M]
    rw [dfaoTransitionMatrix_apply]
    cases p <;> cases q
    · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step false a = false) =
          {0} := by
        ext a; fin_cases a <;> simp
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step false a = true) =
          {1} := by
        ext a; fin_cases a <;> simp
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step true a = false) =
          {1} := by
        ext a; fin_cases a <;> simp
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ thueMorseDFAO.step true a = true) =
          {0} := by
        ext a; fin_cases a <;> simp
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hpow : ∀ m : ℕ, ∀ p q : Bool,
      (M ^ (m + 1)) p q = 2 ^ m := by
    intro m
    induction m with
    | zero =>
      intro p q
      simpa using hM p q
    | succ m ih =>
      intro p q
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih, hM]
      simp [pow_succ']
  rcases n with _ | m
  · simp
  · simpa using hpow m false true

/-- Exact polynomial identity for the integer generating series of the `true`-fiber language of
`thueMorseDFAO`: `((1 - 2 * X : ℤ[X]) : ℤ⟦X⟧) * intGeneratingSeries L = X`. -/
theorem thueMorseDFAO_generatingSeries_eq :
    ((1 - 2 * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
        Language.intGeneratingSeries (dfaoFiberLanguage thueMorseDFAO {true}) =
      ((Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) := by
  have hpoly : ((1 - 2 * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) =
      1 - PowerSeries.C 2 * PowerSeries.X := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_X]
    congr 2
    ext k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_C]
    rcases k with _ | k <;> simp
  rw [hpoly]
  ext n
  rcases n with _ | _ | k
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, Language.coeff_intGeneratingSeries,
      wordCount_thueMorseDFAO_true 0, Polynomial.coeff_coe, Polynomial.coeff_X]
    simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, Language.coeff_intGeneratingSeries,
      Language.coeff_intGeneratingSeries, wordCount_thueMorseDFAO_true 1,
      wordCount_thueMorseDFAO_true 0, Polynomial.coeff_coe, Polynomial.coeff_X]
    simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, Language.coeff_intGeneratingSeries,
      Language.coeff_intGeneratingSeries, wordCount_thueMorseDFAO_true (k + 2),
      wordCount_thueMorseDFAO_true (k + 1)]
    have hk2 : k + 2 ≠ 0 := Nat.add_eq_zero_iff.not.mpr (by omega)
    have hk1 : k + 1 ≠ 0 := Nat.add_eq_zero_iff.not.mpr (by omega)
    have hX : PowerSeries.coeff (k + 2) ((Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 0 := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_X]
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
    rw [hX, ite_eq_right_iff.mpr (fun h ↦ absurd h hk2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
    push_cast
    rw [pow_succ']
    ring

/-- Thue–Morse kernel finiteness, `2`-uniform morphism presentation, and Cobham base-`3`
non-automaticity witness. -/
theorem thueMorse_kernel_and_cobham_witness :
    (TauCeti.kernel 2 TauCeti.thueMorse).Finite ∧
      (∃ (α : Type) (_ : Fintype α) (φ : TauCeti.UniformMorphism 2 α) (a₀ : α) (τ : α → Bool),
        φ.IsProlongable a₀ ∧ ∀ n, TauCeti.thueMorse n = τ (φ.fixedPoint a₀ n)) ∧
      ¬ TauCeti.IsAutomatic 3 TauCeti.thueMorse := by
  refine ⟨?_, ?_, TauCeti.not_isAutomatic_thueMorse_of_odd (by decide : 3 ≤ 3) (by decide)⟩
  · exact (kKernel_finite_iff_realizedByDFAO (by decide : 2 ≤ 2) TauCeti.thueMorse).mpr
      ⟨Bool, inferInstance, thueMorseDFAO, fun n ↦ (thueMorseDFAO_eval_digits n).symm⟩
  · exact ⟨Bool, inferInstance, TauCeti.thueMorseMorphism, false, id,
      TauCeti.isProlongable_thueMorseMorphism,
      fun n ↦ (TauCeti.fixedPoint_thueMorseMorphism_apply n).symm⟩

/-- Rudin–Shapiro kernel finiteness, `2`-uniform morphism presentation, and Cobham base-`3`
non-automaticity witness. -/
theorem rudinShapiro_kernel_and_cobham_witness :
    (TauCeti.kernel 2 TauCeti.rudinShapiro).Finite ∧
      (∃ (α : Type) (_ : Fintype α) (φ : TauCeti.UniformMorphism 2 α) (a₀ : α) (τ : α → Bool),
        φ.IsProlongable a₀ ∧ ∀ n, TauCeti.rudinShapiro n = τ (φ.fixedPoint a₀ n)) ∧
      ¬ TauCeti.IsAutomatic 3 TauCeti.rudinShapiro := by
  have hfin : (TauCeti.kernel 2 TauCeti.rudinShapiro).Finite :=
    TauCeti.isAutomatic_rudinShapiro.finite_kernel
  refine ⟨hfin, (kKernel_finite_iff_exists_uniformMorphism (by decide : 2 ≤ 2)
      TauCeti.rudinShapiro).mp hfin,
    TauCeti.not_isAutomatic_rudinShapiro_of_odd (by decide : 3 ≤ 3) (by decide)⟩

/-- Coded product arithmetic-progression witness combining `TauCeti.thueMorse` and
`TauCeti.rudinShapiro` along `n ↦ 3 * n + 1` with XOR coding. -/
theorem thueMorse_rudinShapiro_productCodingSubsequence_witness :
    TauCeti.IsAutomatic 2 (fun n ↦ xor (TauCeti.thueMorse (3 * n + 1))
      (TauCeti.rudinShapiro (3 * n + 1))) ∧
      (TauCeti.kernel 2 (fun n ↦ xor (TauCeti.thueMorse (3 * n + 1))
        (TauCeti.rudinShapiro (3 * n + 1)))).Finite :=
  dfao_closure_productCodingSubsequence (by decide : 2 ≤ 2) TauCeti.isAutomatic_thueMorse
    TauCeti.isAutomatic_rudinShapiro (fun p : Bool × Bool ↦ xor p.1 p.2) 3 1

/-- Negative witness: the identity sequence `fun n : ℕ ↦ n` is not `2`-automatic. -/
theorem not_isAutomatic_two_nat_id : ¬ TauCeti.IsAutomatic 2 (fun n : ℕ ↦ n) := by
  intro ha
  exact Set.infinite_range_of_injective (fun _ _ h ↦ h) ha.finite_range

/-- Negative witness: the `2`-kernel of `fun n : ℕ ↦ n` is infinite. -/
theorem not_finite_kernel_two_nat_id : ¬ (TauCeti.kernel 2 (fun n : ℕ ↦ n)).Finite := by
  intro hfin
  exact not_isAutomatic_two_nat_id
    ((TauCeti.isAutomatic_iff_finite_kernel (by decide : 2 ≤ 2)).mpr hfin)

end ConcreteWitnesses

end Computability.DFAOPriorityInterop
