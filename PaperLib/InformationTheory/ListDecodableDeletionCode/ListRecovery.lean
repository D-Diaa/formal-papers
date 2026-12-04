module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Extension

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Reed–Solomon Errors-and-Erasures Decoding, Index Pruning, and Frobenius Parvaresh–Vardy Codes

This module develops two algebraic outer-code primitives underlying concatenated synchronization
codes against adversarial deletions:

1. Unique errors-and-erasures decoding (`TauCeti.rsDecodeErrorsErasures`) for
   `TauCeti.reedSolomonCode` whenever `erasureCount r + 2 * errorCount c r + k ≤ Fintype.card ι`
   (in particular whenever `r_0 + 2 * t < n - k`), paired with index-conflict pruning
   (`TauCeti.pruneIndexPairs`) on candidate `(index, symbol)` sets produced by inner decoders.
2. Explicit `Fr`-linear Frobenius Parvaresh–Vardy evaluation maps (`TauCeti.frobeniusPVLinearMap`)
   over finite field extensions `F / Fr` modulo monic irreducible polynomials `E ∈ F[X]`, together
   with weighted-simplex list-recovery (`TauCeti.card_agree_frobeniusPV_lt_pow` and
   `TauCeti.exists_frobeniusPV_listRecover`) via root counting in `AdjoinRoot E`.

## Main declarations

* `TauCeti.erasureCount`, `TauCeti.errorCount`, `TauCeti.agreeCount`,
  `TauCeti.rsDecodeErrorsErasures`, `TauCeti.pruneIndexPairs`: errors-and-erasures counts, unique
  Reed–Solomon errors-and-erasures decoder, and conflict-pruning map from `Set (ι × β)` to
  `ι → Option β`.
* `TauCeti.eq_of_mem_reedSolomonCode_of_erasure_add_error_le`,
  `TauCeti.rsDecodeErrorsErasures_eq_some_of_mem`,
  `TauCeti.erasureCount_add_two_mul_errorCount_pruneIndexPairs_le`: uniqueness and conflict-pruning
  error-erasure accounting bounds.
* `TauCeti.exists_monic_irreducible_natDegree`: existence of a monic irreducible polynomial of any
  prescribed degree `K ≥ 1` over any finite field.
* `TauCeti.frobeniusPVLinearMap`, `TauCeti.injective_frobeniusPVLinearMap`,
  `TauCeti.exists_frobeniusPV_listRecover`: explicit
  `Fr`-linear Frobenius Parvaresh–Vardy encoding and list-recovery theorem.
-/

public section

open Finset Polynomial

namespace TauCeti

/-! ### Reed–Solomon Errors-and-Erasures Decoding and Index-Conflict Pruning -/

section ReedSolomonErrorsErasures

/-- Number of erased coordinates (`none`) in a received partial word `r : ι → Option β`. -/
noncomputable def erasureCount {ι β : Type*} (r : ι → Option β) : ℕ :=
  Set.ncard {i : ι | r i = none}

/-- Definitional unfolding of `TauCeti.erasureCount`. -/
theorem erasureCount_def {ι β : Type*} (r : ι → Option β) :
    erasureCount r = Set.ncard {i : ι | r i = none} := by rfl

/-- Number of erroneous non-erased coordinates where `r i = some y` with `y ≠ c i`. -/
noncomputable def errorCount {ι β : Type*} (c : ι → β) (r : ι → Option β) : ℕ :=
  Set.ncard {i : ι | ∃ y : β, r i = some y ∧ y ≠ c i}

/-- Definitional unfolding of `TauCeti.errorCount`. -/
theorem errorCount_def {ι β : Type*} (c : ι → β) (r : ι → Option β) :
    errorCount c r = Set.ncard {i : ι | ∃ y : β, r i = some y ∧ y ≠ c i} := by rfl

/-- Number of coordinates where `r i = some (c i)`. -/
noncomputable def agreeCount {ι β : Type*} (c : ι → β) (r : ι → Option β) : ℕ :=
  Set.ncard {i : ι | r i = some (c i)}

/-- Definitional unfolding of `TauCeti.agreeCount`. -/
theorem agreeCount_def {ι β : Type*} (c : ι → β) (r : ι → Option β) :
    agreeCount c r = Set.ncard {i : ι | r i = some (c i)} := by rfl

/-- On a finite coordinate domain `ι`, every coordinate is uniquely classified as an erasure, an
error relative to `c`, or an agreement with `c`. -/
theorem erasureCount_add_errorCount_add_agreeCount {ι β : Type*} [Fintype ι]
    (c : ι → β) (r : ι → Option β) :
    erasureCount r + errorCount c r + agreeCount c r = Fintype.card ι := by
  let E₀ : Set ι := {i | r i = none}
  let E₁ : Set ι := {i | ∃ y, r i = some y ∧ y ≠ c i}
  let A : Set ι := {i | r i = some (c i)}
  have hd01 : Disjoint E₀ E₁ := Set.disjoint_left.mpr fun i h0 ⟨y, hy, _⟩ ↦ by
    dsimp [E₀] at h0; simp [h0] at hy
  have hd01A : Disjoint (E₀ ∪ E₁) A := Set.disjoint_left.mpr fun i h01 hA ↦ by
    simp only [E₀, E₁, A, Set.mem_union, Set.mem_ofPred_eq] at h01 hA
    rcases h01 with h0 | ⟨y, hy, hne⟩
    · rw [h0] at hA; simp at hA
    · rw [hA] at hy; exact hne (Option.some.inj hy).symm
  have huniv : E₀ ∪ E₁ ∪ A = Set.univ := by
    ext i; simp only [Set.mem_union, Set.mem_univ, iff_true]
    cases hri : r i with
    | none => exact Or.inl (Or.inl hri)
    | some y =>
      by_cases hy : y = c i
      · exact Or.inr (hri.trans (congrArg some hy))
      · exact Or.inl (Or.inr ⟨y, hri, hy⟩)
  rw [erasureCount_def, errorCount_def, agreeCount_def,
    ← Set.ncard_union_eq hd01 (Set.toFinite E₀) (Set.toFinite E₁),
    ← Set.ncard_union_eq hd01A (Set.toFinite _) (Set.toFinite A), huniv, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Any two codewords `c₁, c₂ ∈ reedSolomonCode α k` whose combined erasure and error counts
satisfy `erasureCount r + errorCount c₁ r + errorCount c₂ r + k ≤ Fintype.card ι` are equal. -/
theorem eq_of_mem_reedSolomonCode_of_erasure_add_error_le {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} {r : ι → Option F}
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ reedSolomonCode α k) (hc₂ : c₂ ∈ reedSolomonCode α k)
    (hbound : erasureCount r + errorCount c₁ r + errorCount c₂ r + k ≤ Fintype.card ι) :
    c₁ = c₂ := by
  let Good : Set ι := {i | r i = some (c₁ i) ∧ r i = some (c₂ i)}
  let Bad : Set ι := {i | r i = none} ∪ {i | ∃ y, r i = some y ∧ y ≠ c₁ i} ∪
    {i | ∃ y, r i = some y ∧ y ≠ c₂ i}
  have hcov : Set.univ ⊆ Good ∪ Bad := fun i _ ↦ by
    cases hri : r i with
    | none => exact Or.inr (Or.inl (Or.inl hri))
    | some y =>
      by_cases h1 : y = c₁ i
      · by_cases h2 : y = c₂ i
        · exact Or.inl ⟨hri.trans (congrArg some h1), hri.trans (congrArg some h2)⟩
        · exact Or.inr (Or.inr ⟨y, hri, h2⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨y, hri, h1⟩))
  have hbad_le : Bad.ncard ≤ erasureCount r + errorCount c₁ r + errorCount c₂ r := by
    refine (Set.ncard_union_le _ _).trans ?_
    exact Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have huniv_le : Fintype.card ι ≤ Good.ncard + Bad.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have hk_le : k ≤ Good.ncard := by omega
  let decG : DecidablePred (· ∈ Good) := Classical.decPred _
  let Gfin : Finset ι := @Finset.filter ι (· ∈ Good) decG Finset.univ
  have hGcard : Gfin.card = Good.ncard := by
    have hcoe : (Gfin : Set ι) = Good := by ext i; simp [Gfin]
    rw [← Set.ncard_coe_finset, hcoe]
  obtain ⟨f₁, hf₁, hfx₁⟩ := mem_reedSolomonCode.mp hc₁
  obtain ⟨f₂, hf₂, hfx₂⟩ := mem_reedSolomonCode.mp hc₂
  have hsub_mem : f₁ - f₂ ∈ Polynomial.degreeLT F k := Submodule.sub_mem _ hf₁ hf₂
  rw [Polynomial.mem_degreeLT] at hsub_mem
  have hdeg : (f₁ - f₂).degree < (Gfin.card : WithBot ℕ) :=
    hsub_mem.trans_le (Nat.cast_le.mpr (hGcard.symm ▸ hk_le))
  have hf_eq : f₁ - f₂ = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Gfin hα.injOn hdeg fun i hi ↦ by
      have hiG : i ∈ Good := (@Finset.mem_filter ι (· ∈ Good) decG Finset.univ i).mp hi |>.2
      have hc12 : c₁ i = c₂ i := Option.some.inj (hiG.1.symm.trans hiG.2)
      rw [Polynomial.eval_sub, hfx₁ i, hfx₂ i, hc12, sub_self]
  have hf12 : f₁ = f₂ := sub_eq_zero.mp hf_eq
  ext i
  rw [← hfx₁ i, ← hfx₂ i, hf12]

/-- **Reed–Solomon Unique Errors-and-Erasures Decoder**: returns the unique codeword
`c ∈ reedSolomonCode α k` satisfying `erasureCount r + 2 * errorCount c r + k ≤ Fintype.card ι`,
or `none` if no such codeword exists. -/
noncomputable def rsDecodeErrorsErasures {F ι : Type*} [Field F] [Fintype ι]
    (α : ι → F) (k : ℕ) (r : ι → Option F) : Option (ι → F) :=
  @dite _ (∃ c ∈ reedSolomonCode α k, erasureCount r + 2 * errorCount c r + k ≤ Fintype.card ι)
    (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)

/-- Definitional unfolding of `TauCeti.rsDecodeErrorsErasures`. -/
theorem rsDecodeErrorsErasures_def {F ι : Type*} [Field F] [Fintype ι]
    (α : ι → F) (k : ℕ) (r : ι → Option F) :
    rsDecodeErrorsErasures α k r =
      @dite _ (∃ c ∈ reedSolomonCode α k, erasureCount r + 2 * errorCount c r + k ≤ Fintype.card ι)
        (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none) := by rfl

/-- Whenever `α` is injective and `c ∈ reedSolomonCode α k` satisfies
`erasureCount r + 2 * errorCount c r + k ≤ Fintype.card ι` (in particular whenever `k ≤ n` and
`erasureCount r + 2 * errorCount c r < n - k`), `rsDecodeErrorsErasures α k r` uniquely recovers
`some c`. -/
theorem rsDecodeErrorsErasures_eq_some_of_mem {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} {r : ι → Option F} {c : ι → F}
    (hc : c ∈ reedSolomonCode α k)
    (hbound : erasureCount r + 2 * errorCount c r + k ≤ Fintype.card ι) :
    rsDecodeErrorsErasures α k r = some c := by
  have hex : ∃ c' ∈ reedSolomonCode α k,
      erasureCount r + 2 * errorCount c' r + k ≤ Fintype.card ι := ⟨c, hc, hbound⟩
  rw [rsDecodeErrorsErasures_def, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  rcases hex.choose_spec with ⟨hc', hbound'⟩
  have hsum : erasureCount r + errorCount hex.choose r + errorCount c r + k ≤ Fintype.card ι := by
    omega
  exact eq_of_mem_reedSolomonCode_of_erasure_add_error_le hα hc' hc hsum

/-- **Index-Conflict Pruning**: given a set `L : Set (ι × β)` of candidate `(index, value)` pairs,
outputs `some b` at coordinate `i` if `(i, b)` is the unique pair in `L` with first coordinate `i`,
and `none` (erasure) if zero or multiple distinct values appear for `i`. -/
noncomputable def pruneIndexPairs {ι β : Type*} (L : Set (ι × β)) (i : ι) : Option β :=
  @dite _ (∃! b : β, (i, b) ∈ L) (Classical.propDecidable _) (fun h ↦ some h.choose) (fun _ ↦ none)

/-- Definitional unfolding of `TauCeti.pruneIndexPairs`. -/
theorem pruneIndexPairs_def {ι β : Type*} (L : Set (ι × β)) (i : ι) :
    pruneIndexPairs L i =
      @dite _ (∃! b : β, (i, b) ∈ L) (Classical.propDecidable _)
        (fun h ↦ some h.choose) (fun _ ↦ none) := by rfl

/-- `pruneIndexPairs L i = some b` if and only if `(i, b) ∈ L` and no other `b' ≠ b` satisfies
`(i, b') ∈ L`. -/
theorem pruneIndexPairs_eq_some_iff {ι β : Type*} {L : Set (ι × β)} {i : ι} {b : β} :
    pruneIndexPairs L i = some b ↔ (i, b) ∈ L ∧ ∀ b' : β, (i, b') ∈ L → b' = b := by
  rw [pruneIndexPairs_def]
  by_cases h : ∃! b₀ : β, (i, b₀) ∈ L
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    simp only [Option.some.injEq]
    rcases h.choose_spec with ⟨hmem, huniq⟩
    exact ⟨fun heq ↦ heq ▸ ⟨hmem, huniq⟩, fun ⟨hb, _⟩ ↦ (huniq b hb).symm⟩
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨hb, huniq⟩ ↦ h ⟨b, hb, huniq⟩

/-- **Index-Conflict Pruning Accounting Bound**: for any finite coordinate domain `ι`, finite
candidate set `L : Set (ι × β)`, and target word `c : ι → β`, the pruned word `pruneIndexPairs L`
satisfies
`erasureCount (pruneIndexPairs L) + 2 * errorCount c (pruneIndexPairs L) ≤ |Missed| + |Spurious|`,
where `Missed = {i | (i, c i) ∉ L}` and `Spurious = {p ∈ L | p.2 ≠ c p.1}`. -/
theorem erasureCount_add_two_mul_errorCount_pruneIndexPairs_le {ι β : Type*} [Finite ι]
    {L : Set (ι × β)} (hL : L.Finite) (c : ι → β) :
    erasureCount (pruneIndexPairs L) + 2 * errorCount c (pruneIndexPairs L) ≤
      Set.ncard {i : ι | (i, c i) ∉ L} + Set.ncard {p ∈ L | p.2 ≠ c p.1} := by
  let Er : Set ι := {i | pruneIndexPairs L i = none}
  let Err : Set ι := {i | ∃ y, pruneIndexPairs L i = some y ∧ y ≠ c i}
  let M : Set ι := {i | (i, c i) ∉ L}
  let B : Set (ι × β) := {p ∈ L | p.2 ≠ c p.1}
  have hB_fin : B.Finite := hL.subset fun _ hp ↦ hp.1
  have hErr_sub_M : Err ⊆ M := fun i ⟨y, hy, hne⟩ hci ↦ by
    rcases (pruneIndexPairs_eq_some_iff.mp hy) with ⟨_, huniq⟩
    exact hne (huniq (c i) hci).symm
  have hdisj_Err_Er : Disjoint Err Er := Set.disjoint_left.mpr fun i ⟨y, hy, _⟩ h0 ↦ by
    dsimp [Er] at h0; simp [h0] at hy
  have h1 : Err.ncard + (Er ∩ M).ncard ≤ M.ncard := by
    have hd : Disjoint Err (Er ∩ M) := hdisj_Err_Er.mono_right Set.inter_subset_left
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hErr_sub_M Set.inter_subset_right) (Set.toFinite M)
  have h2 : Err.ncard + (Er \ M).ncard ≤ B.ncard := by
    have hd : Disjoint Err (Er \ M) := hdisj_Err_Er.mono_right Set.sdiff_subset
    have hsub_img : Err ∪ (Er \ M) ⊆ Prod.fst '' B := by
      rintro i (⟨y, hy, hne⟩ | ⟨hnone, hnotM⟩)
      · exact ⟨(i, y), ⟨(pruneIndexPairs_eq_some_iff.mp hy).1, hne⟩, rfl⟩
      · have hci : (i, c i) ∈ L := not_not.mp hnotM
        have hnot_u : ¬ ∃! b : β, (i, b) ∈ L := fun hu ↦ by
          dsimp [Er] at hnone
          rw [pruneIndexPairs_def, dite_eq_left_of_eq_true (eq_true hu)] at hnone
          simp at hnone
        have hex_ne : ∃ y : β, (i, y) ∈ L ∧ y ≠ c i := by
          by_contra hall; push Not at hall
          exact hnot_u ⟨c i, hci, hall⟩
        rcases hex_ne with ⟨y, hyL, hyne⟩
        exact ⟨(i, y), ⟨hyL, hyne⟩, rfl⟩
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
    exact (Set.ncard_le_ncard hsub_img (hB_fin.image Prod.fst)).trans (Set.ncard_image_le hB_fin)
  have hEr_part : Er.ncard = (Er ∩ M).ncard + (Er \ M).ncard := by
    have hd : Disjoint (Er ∩ M) (Er \ M) :=
      Set.disjoint_left.mpr fun _ ⟨_, hm⟩ ⟨_, hnm⟩ ↦ hnm hm
    rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.inter_union_sdiff]
  rw [erasureCount_def, errorCount_def]
  change Er.ncard + 2 * Err.ncard ≤ M.ncard + B.ncard
  omega

end ReedSolomonErrorsErasures

/-! ### Irreducible Polynomials and Frobenius Parvaresh–Vardy `Fr`-Linear Codes -/

section FrobeniusParvareshVardy

/-- Over every finite field `F` and for every integer `K ≥ 1`, there exists a monic irreducible
polynomial `E ∈ F[X]` of exact degree `E.natDegree = K`. -/
theorem exists_monic_irreducible_natDegree {F : Type*} [Field F] [Finite F]
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ E : F[X], E.Monic ∧ Irreducible E ∧ E.natDegree = K := by
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hK0 : NeZero K := ⟨by omega⟩
  let L := FiniteField.Extension F p K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have htop : IntermediateField.adjoin F {(g : L)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · subst hx; exact zero_mem _
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
      have hval : (g : L) ^ m = x := by simpa using congrArg Units.val hm
      rw [← hval]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self F (g : L)) m
  have hint : IsIntegral F (g : L) := Algebra.IsIntegral.isIntegral (g : L)
  refine ⟨minpoly F (g : L), minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, htop]
  exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans
    (FiniteField.finrank_extension F p K)

private lemma pow_card_pow_eq_self {Fr : Type*} [Field Fr] [Fintype Fr] (c : Fr) (m : ℕ) :
    c ^ ((Fintype.card Fr) ^ m) = c := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

private lemma add_pow_card_pow {Fr R : Type*} [Field Fr] [Fintype Fr] [CommRing R]
    [Nontrivial R] [Algebra Fr R] (x y : R) (m : ℕ) :
    (x + y) ^ ((Fintype.card Fr) ^ m) =
      x ^ ((Fintype.card Fr) ^ m) + y ^ ((Fintype.card Fr) ^ m) := by
  obtain ⟨p, hp⟩ := CharP.exists Fr
  obtain ⟨n, hp_prime, hcard⟩ := FiniteField.card Fr p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hcharR : CharP R p := ⟨fun k ↦ by
    rw [← map_natCast (algebraMap Fr R)]
    exact ⟨fun h0 ↦ (CharP.cast_eq_zero_iff Fr p k).mp
        ((algebraMap Fr R).injective (h0.trans (map_zero _).symm)),
      fun hk ↦ by rw [(CharP.cast_eq_zero_iff Fr p k).mpr hk, map_zero]⟩⟩
  have hexp : (Fintype.card Fr) ^ m = p ^ ((n : ℕ) * m) := by rw [hcard, pow_mul]
  rw [hexp, add_pow_char_pow]

private lemma smul_modByMonic {F : Type*} [Field F] (E : F[X]) (hE : E.Monic) (c : F) (f : F[X]) :
    (c • f) %ₘ E = c • (f %ₘ E) := by
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq]
  refine (Polynomial.div_modByMonic_unique (Polynomial.C c * (f /ₘ E)) (Polynomial.C c * (f %ₘ E))
    hE ⟨?_, ?_⟩).2
  · rw [mul_left_comm E (Polynomial.C c) (f /ₘ E), ← mul_add, Polynomial.modByMonic_add_div]
  · calc
      (Polynomial.C c * (f %ₘ E)).degree ≤ (Polynomial.C c).degree + (f %ₘ E).degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ 0 + (f %ₘ E).degree := add_le_add_left Polynomial.degree_C_le _
      _ < E.degree := by rw [zero_add]; exact Polynomial.degree_modByMonic_lt _ hE

/-- **Frobenius Parvaresh–Vardy `Fr`-Linear Encoding Map**: over a finite field `Fr` of size `r`
and an `Fr`-algebra field `F`, maps a message polynomial `f ∈ Polynomial.degreeLT F K` to its
bundled evaluations `fun i j ↦ ((f.1 ^ (r ^ (u * j.1))) %ₘ E).eval (α i)` at locus `α : Fin N → F`
modulo a monic polynomial `E ∈ F[X]`. -/
noncomputable def frobeniusPVLinearMap (Fr : Type*) [Field Fr] [Fintype Fr]
    {F : Type*} [Field F] [Algebra Fr F] {N : ℕ} (α : Fin N → F) (E : F[X]) (hE : E.Monic)
    (K s u : ℕ) :
    Polynomial.degreeLT F K →ₗ[Fr] (Fin N → (Fin s → F)) where
  toFun f i j := ((f.1 ^ ((Fintype.card Fr) ^ (u * j.1))) %ₘ E).eval (α i)
  map_add' f g := by
    ext i j
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [add_pow_card_pow (Fr := Fr) f.1 g.1 (u * j.1), Polynomial.add_modByMonic,
      Polynomial.eval_add]
  map_smul' c f := by
    ext i j
    simp only [RingHom.id_apply, Pi.smul_apply]
    have hsmul_coe : (c • f : Polynomial.degreeLT F K).1 = algebraMap Fr F c • f.1 := by
      rw [← IsScalarTower.algebraMap_smul F c f, SetLike.val_smul]
    have hpow : (algebraMap Fr F c • f.1) ^ ((Fintype.card Fr) ^ (u * j.1)) =
        algebraMap Fr F c • (f.1 ^ ((Fintype.card Fr) ^ (u * j.1))) := by
      rw [Algebra.smul_def, Polynomial.algebraMap_eq, mul_pow, ← Polynomial.C.map_pow,
        ← RingHom.map_pow, pow_card_pow_eq_self c (u * j.1), ← Polynomial.algebraMap_eq,
        ← Algebra.smul_def]
    rw [hsmul_coe, hpow, smul_modByMonic E hE, Algebra.smul_def (algebraMap Fr F c),
      Polynomial.algebraMap_eq, Polynomial.eval_mul, Polynomial.eval_C, ← Algebra.smul_def]

/-- Definitional unfolding of `TauCeti.frobeniusPVLinearMap`. -/
theorem frobeniusPVLinearMap_def (Fr : Type*) [Field Fr] [Fintype Fr]
    {F : Type*} [Field F] [Algebra Fr F] {N : ℕ} (α : Fin N → F) (E : F[X]) (hE : E.Monic)
    (K s u : ℕ) (f : Polynomial.degreeLT F K) (i : Fin N) (j : Fin s) :
    frobeniusPVLinearMap Fr α E hE K s u f i j =
      ((f.1 ^ ((Fintype.card Fr) ^ (u * j.1))) %ₘ E).eval (α i) := by rfl

/-- Pointwise evaluation of `TauCeti.frobeniusPVLinearMap`. -/
@[simp, grind =]
theorem frobeniusPVLinearMap_apply (Fr : Type*) [Field Fr] [Fintype Fr]
    {F : Type*} [Field F] [Algebra Fr F] {N : ℕ} (α : Fin N → F) (E : F[X]) (hE : E.Monic)
    (K s u : ℕ) (f : Polynomial.degreeLT F K) (i : Fin N) (j : Fin s) :
    frobeniusPVLinearMap Fr α E hE K s u f i j =
      ((f.1 ^ ((Fintype.card Fr) ^ (u * j.1))) %ₘ E).eval (α i) := by rfl

/-- When `α` is injective, `1 ≤ s`, `E.natDegree = K`, and `K ≤ N`, `frobeniusPVLinearMap` is
injective because its `0`-th component coincides with standard Reed–Solomon evaluation. -/
theorem injective_frobeniusPVLinearMap (Fr : Type*) [Field Fr] [Fintype Fr]
    {F : Type*} [Field F] [Algebra Fr F] {N : ℕ} {α : Fin N → F} (hα : Function.Injective α)
    {E : F[X]} (hE : E.Monic) {K s : ℕ} (hs : 1 ≤ s) (hEK : E.natDegree = K) (hKN : K ≤ N)
    (u : ℕ) :
    Function.Injective (frobeniusPVLinearMap Fr α E hE K s u) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  have hf_lt : f.degree < E.degree := by
    rw [Polynomial.degree_eq_natDegree hE.ne_zero, hEK]
    exact Polynomial.mem_degreeLT.mp hf
  have hmod : f %ₘ E = f := (Polynomial.modByMonic_eq_self_iff hE).mpr hf_lt
  have hdeg_card : f.degree < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr hKN)
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg_card ?_
  intro i _
  have hi := congrFun (congrFun h0 i) ⟨0, hs⟩
  simpa [frobeniusPVLinearMap_apply, hmod] using hi

/-! ### Weighted-Simplex Dimension, Base-`h` Digits, and Root Counting in `AdjoinRoot E` -/

private def simplexSum : ℕ → ℕ → ℕ
  | 0, M => M
  | s + 1, M => ∑ r ∈ Finset.Icc 1 M, simplexSum s r

private lemma pow_succ_sub_le_mul_pow (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (u + 1) ^ (n + 1) - u ^ (n + 1) ≤ (n + 1 : ℝ) * (u + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (u + 1) ^ (n + 2) - u ^ (n + 2) =
        (u + 1) * ((u + 1) ^ (n + 1) - u ^ (n + 1)) + u ^ (n + 1) := by ring
    have hm := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ u + 1)
    have hpow : u ^ (n + 1) ≤ (u + 1) ^ (n + 1) :=
      pow_le_pow_left₀ hu (by linarith) (n + 1)
    push_cast at ih ⊢
    linarith [show (u + 1) * (((n : ℝ) + 1) * (u + 1) ^ n) + (u + 1) ^ (n + 1) =
      ((n : ℝ) + 1 + 1) * (u + 1) ^ (n + 1) by ring]

private lemma factorial_mul_simplexSum_ge (s M : ℕ) :
    (M : ℝ) ^ (s + 1) ≤ ((s + 1).factorial : ℝ) * (simplexSum s M : ℝ) := by
  induction s generalizing M with
  | zero => simp [simplexSum]
  | succ s ih =>
    simp only [simplexSum, Nat.cast_sum]
    have hfac : ((s + 2).factorial : ℝ) = (s + 2 : ℝ) * ((s + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    have hbij : (∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ) ^ (s + 2) - (j : ℝ) ^ (s + 2))) =
        ∑ r ∈ Finset.Icc 1 M, ((r : ℝ) ^ (s + 2) - ((r - 1 : ℕ) : ℝ) ^ (s + 2)) := by
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
      · intro a _ b _ h; omega
      · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; simp
    have htel : (∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ) ^ (s + 2) - (j : ℝ) ^ (s + 2))) =
        (M : ℝ) ^ (s + 2) := by
      simpa using Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (s + 2)) M
    rw [← htel, hbij]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have h1 := mul_le_mul_of_nonneg_left (ih r) (by positivity : (0 : ℝ) ≤ (s : ℝ) + 2)
    have h2 := pow_succ_sub_le_mul_pow (s + 1) (u := ((r - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have hr_eq : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr1
    rw [hr_eq] at h2
    push_cast at h2
    rw [show (s : ℝ) + 1 + 1 = (s : ℝ) + 2 by ring] at h2
    exact h2.trans h1

private def weightedSimplex (K' s M : ℕ) :
    Finset ((Fin s → Fin (M + 1)) × Fin (K' * M + 1)) :=
  Finset.univ.filter fun ed ↦ ed.2.1 + K' * (∑ j : Fin s, (ed.1 j).1) ≤ K' * M

private lemma simplexSum_le_sum_sub :
    ∀ (s M : ℕ), simplexSum s M ≤
      ∑ e : Fin s → Fin (M + 1), (M - ∑ j : Fin s, (e j).1)
  | 0, M => by simp [simplexSum]
  | s + 1, M => by
    simp only [simplexSum]
    let emb (r : ℕ) (hr : r ≤ M) (f : Fin s → Fin (r + 1)) : Fin (s + 1) → Fin (M + 1) :=
      Fin.cons ⟨M - r, by omega⟩ (fun j ↦ ⟨(f j).1, by have := (f j).2; omega⟩)
    have hle_each : ∀ r ∈ Finset.Icc 1 M,
        simplexSum s r ≤
          ∑ e ∈ Finset.univ.filter (fun e : Fin (s + 1) → Fin (M + 1) ↦ (e 0).1 = M - r),
            (M - ∑ j : Fin (s + 1), (e j).1) := by
      intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrM⟩
      refine (simplexSum_le_sum_sub s r).trans ?_
      have hinj : ∀ f₁ f₂ : Fin s → Fin (r + 1), emb r hrM f₁ = emb r hrM f₂ → f₁ = f₂ := by
        intro f₁ f₂ heq; ext j
        have hj := congrFun heq j.succ
        simpa [emb] using congrArg Fin.val hj
      let mapEmb : (Fin s → Fin (r + 1)) ↪ (Fin (s + 1) → Fin (M + 1)) := ⟨emb r hrM, hinj⟩
      have hsub : Finset.univ.map mapEmb ⊆
          Finset.univ.filter (fun e : Fin (s + 1) → Fin (M + 1) ↦ (e 0).1 = M - r) := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨f, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
      rw [Finset.sum_map]
      refine Finset.sum_le_sum fun f _ ↦ ?_
      have hsum_cons : (∑ j : Fin (s + 1), (mapEmb f j).1) = (M - r) + ∑ j : Fin s, (f j).1 := by
        rw [Fin.sum_univ_succ]; rfl
      rw [hsum_cons]
      omega
    refine (Finset.sum_le_sum hle_each).trans ?_
    rw [← Finset.sum_biUnion]
    · exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
    · intro r₁ hr₁ r₂ hr₂ hne
      have h1 := (Finset.mem_Icc.mp hr₁).2
      have h2 := (Finset.mem_Icc.mp hr₂).2
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      have eq1 := (Finset.mem_filter.mp he₁).2
      have eq2 := (Finset.mem_filter.mp he₂).2
      omega

private lemma card_weightedSimplex_gt {K' s M : ℕ} (hK' : 1 ≤ K') :
    K' * simplexSum s M < (weightedSimplex K' s M).card := by
  let ValidE : Finset (Fin s → Fin (M + 1)) :=
    Finset.univ.filter fun e ↦ ∑ j : Fin s, (e j).1 ≤ M
  have hfib : (weightedSimplex K' s M).card =
      ∑ e ∈ ValidE, (K' * (M - ∑ j : Fin s, (e j).1) + 1) := by
    have hpart : weightedSimplex K' s M = ValidE.biUnion fun e ↦
        (Finset.Iic (⟨K' * (M - ∑ j : Fin s, (e j).1),
          Nat.lt_succ_of_le (Nat.mul_le_mul_left K' (Nat.sub_le M _))⟩ :
            Fin (K' * M + 1))).map
          ⟨fun d ↦ (e, d), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨e, d⟩
      simp only [weightedSimplex, ValidE, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map, Finset.mem_Iic, Fin.le_def]
      constructor
      · intro hd
        have heM : ∑ j : Fin s, (e j).1 ≤ M := by nlinarith
        refine ⟨e, heM, d, ?_, rfl⟩
        rw [Nat.mul_sub_left_distrib]; omega
      · rintro ⟨_, heM, d', hd', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rw [Nat.mul_sub_left_distrib] at hd'
        have := Nat.mul_le_mul_left K' heM; omega
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.card_map]
      simp
    · intro e₁ _ e₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1.symm
  have hzero_mem : (fun _ : Fin s ↦ (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1))) ∈ ValidE := by
    simp [ValidE]
  have hpos_ones : 1 ≤ ∑ _ ∈ ValidE, 1 := by
    simpa using Finset.card_pos.mpr ⟨_, hzero_mem⟩
  have hsum_all : (∑ e : Fin s → Fin (M + 1), (M - ∑ j : Fin s, (e j).1)) =
      ∑ e ∈ ValidE, (M - ∑ j : Fin s, (e j).1) := by
    rw [← Finset.sum_subset (s₁ := ValidE) (s₂ := Finset.univ) (Finset.subset_univ _)]
    intro e _ hnot
    have hgt : M < ∑ j : Fin s, (e j).1 := not_le.mp fun hle ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hle⟩)
    omega
  rw [hfib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum_all]
  have hle := Nat.mul_le_mul_left K' (simplexSum_le_sum_sub s M)
  omega

private def digitSum (h : ℕ) {s M : ℕ} (e : Fin s → Fin (M + 1)) : ℕ :=
  ∑ j : Fin s, (e j).1 * h ^ j.1

private lemma digitSum_lt_pow {h s M : ℕ} (hM : M + 1 ≤ h) (e : Fin s → Fin (M + 1)) :
    digitSum h e < h ^ s := by
  induction s with
  | zero => simp [digitSum]
  | succ s ih =>
    have he0 : (e 0).1 + 1 ≤ h := (Nat.add_le_add_right (Fin.is_le (e 0)) 1).trans
      (by simpa using hM)
    have htail := ih (fun j : Fin s ↦ e j.succ)
    have hsplit : digitSum h e = (e 0).1 + h * digitSum h (fun j : Fin s ↦ e j.succ) := by
      simp only [digitSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        pow_succ', ← mul_left_comm h, Finset.mul_sum]
    rw [hsplit, pow_succ']
    nlinarith

private lemma digitSum_injective_of_le {h s M : ℕ} (hM : M + 1 ≤ h) :
    Function.Injective (digitSum h (s := s) (M := M)) := by
  induction s with
  | zero => intro e₁ e₂ _; exact Subsingleton.elim e₁ e₂
  | succ s ih =>
    intro e₁ e₂ heq
    have hh_pos : 0 < h := by omega
    have hsplit : ∀ e : Fin (s + 1) → Fin (M + 1),
        digitSum h e = (e 0).1 + h * digitSum h (fun j : Fin s ↦ e j.succ) := fun e ↦ by
      simp only [digitSum, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
        pow_succ', ← mul_left_comm h, Finset.mul_sum]
    rw [hsplit e₁, hsplit e₂] at heq
    have he1_lt : (e₁ 0).1 < h := lt_of_lt_of_le (e₁ 0).2 hM
    have he2_lt : (e₂ 0).1 < h := lt_of_lt_of_le (e₂ 0).2 hM
    have h0_val : (e₁ 0).1 = (e₂ 0).1 := by
      have hm := congrArg (· % h) heq
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he1_lt, Nat.mod_eq_of_lt he2_lt] using hm
    have htail_eq : digitSum h (fun j : Fin s ↦ e₁ j.succ) =
        digitSum h (fun j : Fin s ↦ e₂ j.succ) := by nlinarith
    have htail_fun := ih htail_eq
    funext j
    refine Fin.cases (Fin.ext h0_val) (fun j' ↦ ?_) j
    exact congrFun htail_fun j'

private lemma exists_div_pow_not_dvd {F ι : Type*} [Field F] [Finite ι]
    {E : F[X]} (hE : E.Monic) (hE_deg : 1 ≤ E.natDegree)
    (A : ι → F[X]) (hne : ∃ e : ι, A e ≠ 0) :
    ∃ (m : ℕ) (B : ι → F[X]),
      (∀ e : ι, A e = E ^ m * B e) ∧ (∃ e₀ : ι, ¬ (E ∣ B e₀)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hE_ne : E ≠ 0 := hE.ne_zero
  suffices ∀ D : ℕ, (∑ e : ι, (A e).natDegree) ≤ D →
      ∃ (m : ℕ) (B : ι → F[X]), (∀ e, A e = E ^ m * B e) ∧ (∃ e₀, ¬ (E ∣ B e₀)) from
    this _ le_rfl
  intro D
  induction D generalizing A with
  | zero =>
    intro hsum
    by_cases hall : ∀ e : ι, E ∣ A e
    · rcases hne with ⟨e₀, he₀⟩
      rcases hall e₀ with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ he₀ (by simp [hq, h0])
      have hdeg_ge : E.natDegree ≤ (A e₀).natDegree := by
        rw [hq, Polynomial.natDegree_mul hE_ne hq_ne]; omega
      have hle_sum : (A e₀).natDegree ≤ ∑ e : ι, (A e).natDegree :=
        Finset.single_le_sum (f := fun e : ι ↦ (A e).natDegree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e₀)
      omega
    · push Not at hall
      exact ⟨0, A, fun e ↦ by simp, hall⟩
  | succ D ih =>
    intro hsum
    by_cases hall : ∀ e : ι, E ∣ A e
    · choose Q hQ using hall
      rcases hne with ⟨e₀, he₀⟩
      have hQ_ne : Q e₀ ≠ 0 := fun h0 ↦ he₀ (by simp [hQ e₀, h0])
      have hdeg_lt : ∀ e : ι, (Q e).natDegree ≤ (A e).natDegree := fun e ↦ by
        by_cases hQe : Q e = 0
        · simp [hQe]
        · rw [hQ e, Polynomial.natDegree_mul hE_ne hQe]; omega
      have hdeg_strict : (Q e₀).natDegree < (A e₀).natDegree := by
        rw [hQ e₀, Polynomial.natDegree_mul hE_ne hQ_ne]; omega
      have hsum_lt : (∑ e : ι, (Q e).natDegree) < ∑ e : ι, (A e).natDegree :=
        Finset.sum_lt_sum (fun e _ ↦ hdeg_lt e) ⟨e₀, Finset.mem_univ e₀, hdeg_strict⟩
      rcases ih Q ⟨e₀, hQ_ne⟩ (by omega) with ⟨m, B, hB, hex⟩
      refine ⟨m + 1, B, fun e ↦ ?_, hex⟩
      rw [hQ e, hB e, pow_succ', mul_assoc]
    · push Not at hall
      exact ⟨0, A, fun e ↦ by simp, hall⟩

private lemma exists_nonzero_interpolant {F : Type*} [Field F] {K' s M N : ℕ}
    (α : Fin N → F) (S : Fin N → Finset (Fin s → F))
    (hcard_lt : (∑ i : Fin N, (S i).card) < (weightedSimplex K' s M).card) :
    ∃ A : (Fin s → Fin (M + 1)) → F[X],
      (∃ e, A e ≠ 0) ∧
      (∀ e d, (A e).coeff d ≠ 0 → d + K' * (∑ j : Fin s, (e j).1) ≤ K' * M) ∧
      (∀ (i : Fin N), ∀ y ∈ S i,
        (∑ e : Fin s → Fin (M + 1),
          (A e).eval (α i) * ∏ j : Fin s, (y j) ^ (e j).1) = 0) := by
  classical
  let W := weightedSimplex K' s M
  let Pts : Finset (Fin N × (Fin s → F)) :=
    Finset.univ.biUnion fun i ↦ (S i).map ⟨fun y ↦ (i, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hPts_card : Pts.card = ∑ i : Fin N, (S i).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1.symm
  let evalMap : (W → F) →ₗ[F] (Pts → F) :=
    { toFun := fun c pt ↦ ∑ ed ∈ W.attach,
        c ed * (α pt.1.1) ^ ed.1.2.1 * ∏ j : Fin s, (pt.1.2 j) ^ (ed.1.1 j).1
      map_add' := fun c₁ c₂ ↦ by
        ext pt; simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext ed; ring
      map_smul' := fun r c ↦ by
        ext pt; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        congr 1; ext ed; ring }
  have hfr_lt : Module.finrank F (Pts → F) < Module.finrank F (W → F) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hPts_card]
    exact hcard_lt
  have hker_ne := LinearMap.ker_ne_bot_of_finrank_lt (f := evalMap) hfr_lt
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨ed₀, hed₀_ne⟩ : ∃ ed₀ : W, c ed₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hc_ne (funext hall)
  let A (e : Fin s → Fin (M + 1)) : F[X] :=
    ∑ d : Fin (K' * M + 1),
      if h : (e, d) ∈ W then Polynomial.monomial d.1 (c ⟨(e, d), h⟩) else 0
  have hcoeff : ∀ (e : Fin s → Fin (M + 1)) (d : Fin (K' * M + 1)) (h : (e, d) ∈ W),
      (A e).coeff d.1 = c ⟨(e, d), h⟩ := fun e d h ↦ by
    simp only [A, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single d]
    · simp [h]
    · intro d' _ hd'
      have hne_val : d'.1 ≠ d.1 := Fin.val_ne_of_ne hd'
      by_cases h' : (e, d') ∈ W <;> simp [h', Polynomial.coeff_monomial, hne_val]
    · intro hd_not; exact absurd (Finset.mem_univ d) hd_not
  refine ⟨A, ⟨ed₀.1.1, fun h0 ↦ hed₀_ne ?_⟩, ?_, ?_⟩
  · have hc0 := hcoeff ed₀.1.1 ed₀.1.2 ed₀.2
    rw [h0, Polynomial.coeff_zero] at hc0
    exact hc0.symm
  · intro e d hcd_ne
    by_cases hd_lt : d < K' * M + 1
    · by_cases hw : (e, (⟨d, hd_lt⟩ : Fin (K' * M + 1))) ∈ W
      · exact (Finset.mem_filter.mp hw).2
      · exfalso; apply hcd_ne
        simp only [A, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun d' _ ↦ ?_
        by_cases h' : (e, d') ∈ W
        · have hne_d : d'.1 ≠ d := fun heq ↦ hw (by
            have hd_eq : d' = ⟨d, hd_lt⟩ := Fin.ext heq
            rwa [← hd_eq])
          simp [h', Polynomial.coeff_monomial, hne_d]
        · simp [h']
    · exfalso; apply hcd_ne
      simp only [A, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun d' _ ↦ ?_
      have hne_d : d'.1 ≠ d := by have := d'.2; omega
      by_cases h' : (e, d') ∈ W <;> simp [h', Polynomial.coeff_monomial, hne_d]
  · intro i y hy
    have hpt_mem : (i, y) ∈ Pts := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
    have hzero : evalMap c ⟨(i, y), hpt_mem⟩ = 0 := congrFun (LinearMap.mem_ker.mp hc_mem) _
    rw [← hzero]
    dsimp [evalMap, A]
    simp_rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Finset.sum_mul]
    have hbij : (∑ x : Fin s → Fin (M + 1), ∑ x_1 : Fin (K' * M + 1),
          (if h : (x, x_1) ∈ W then Polynomial.monomial x_1.1 (c ⟨(x, x_1), h⟩) else 0).eval (α i) *
            ∏ j : Fin s, y j ^ (x j).1) =
        ∑ p : (Fin s → Fin (M + 1)) × Fin (K' * M + 1),
          if h : p ∈ W then
            c ⟨p, h⟩ * (α i) ^ p.2.1 * ∏ j : Fin s, y j ^ (p.1 j).1
          else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun ⟨e, d⟩ _ ↦ ?_
      by_cases h : (e, d) ∈ W <;> simp [h, mul_assoc]
    rw [hbij, ← Finset.sum_subset (s₁ := W) (s₂ := Finset.univ) (Finset.subset_univ W)
      (fun p _ hp ↦ dite_eq_right_of_eq_false (eq_false hp))]
    rw [← Finset.sum_attach W]
    exact Finset.sum_congr rfl fun ed _ ↦ dite_eq_left_of_eq_true (eq_true ed.2)

private lemma eval_interpolant_eq_zero_of_agree {F : Type*} [Field F] [DecidableEq F]
    {K K' s M N : ℕ} (hK : K = K' + 1) {α : Fin N → F} (hα : Function.Injective α)
    {E : F[X]} (hE : E.Monic) (hEK : E.natDegree = K)
    {A : (Fin s → Fin (M + 1)) → F[X]}
    (hdegA : ∀ e d, (A e).coeff d ≠ 0 → d + K' * (∑ j : Fin s, (e j).1) ≤ K' * M)
    {S : Fin N → Finset (Fin s → F)}
    (hvanish : ∀ (i : Fin N), ∀ y ∈ S i,
      (∑ e : Fin s → Fin (M + 1), (A e).eval (α i) * ∏ j : Fin s, (y j) ^ (e j).1) = 0)
    (h : ℕ) (f : Polynomial.degreeLT F K)
    (hagree : K' * M < (Finset.univ.filter fun i : Fin N ↦
      (fun j : Fin s ↦ ((f.1 ^ (h ^ j.1)) %ₘ E).eval (α i)) ∈ S i).card) :
    (∑ e : Fin s → Fin (M + 1),
      A e * ∏ j : Fin s, ((f.1 ^ (h ^ j.1)) %ₘ E) ^ (e j).1) = 0 := by
  classical
  let fj (j : Fin s) : F[X] := (f.1 ^ (h ^ j.1)) %ₘ E
  have hfj_deg : ∀ j : Fin s, (fj j).degree ≤ (K' : WithBot ℕ) := fun j ↦ by
    have hlt : (fj j).degree < E.degree := Polynomial.degree_modByMonic_lt _ hE
    rw [Polynomial.degree_eq_natDegree hE.ne_zero, hEK, hK] at hlt
    cases hd : (fj j).degree with
    | bot => exact bot_le
    | coe d =>
      rw [hd] at hlt
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt))
  let R : F[X] := ∑ e : Fin s → Fin (M + 1), A e * ∏ j : Fin s, (fj j) ^ (e j).1
  have hR_deg : R.degree ≤ (K' * M : ℕ) := by
    refine Polynomial.degree_sum_le _ _ |>.trans (Finset.sup_le fun e _ ↦ ?_)
    by_cases hAe : A e = 0
    · simp [hAe]
    · have hA_deg : (A e).natDegree + K' * (∑ j : Fin s, (e j).1) ≤ K' * M :=
        hdegA e (A e).natDegree (Polynomial.leadingCoeff_ne_zero.mpr hAe)
      have hprod_deg : (∏ j : Fin s, (fj j) ^ (e j).1).degree ≤
          ((K' * ∑ j : Fin s, (e j).1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_prod_le _ _).trans ?_
        have h1 : (∑ j : Fin s, ((fj j) ^ (e j).1).degree) ≤
            ∑ j : Fin s, (e j).1 • (K' : WithBot ℕ) :=
          Finset.sum_le_sum fun j _ ↦ (Polynomial.degree_pow_le _ _).trans
            (nsmul_le_nsmul_right (hfj_deg j) _)
        refine h1.trans ?_
        have hnat_eq : (∑ j : Fin s, (e j).1 * K') = K' * ∑ j : Fin s, (e j).1 := by
          rw [← Finset.sum_mul, mul_comm]
        simp only [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_sum, hnat_eq]
        exact le_rfl
      calc
        (A e * ∏ j : Fin s, (fj j) ^ (e j).1).degree
          ≤ (A e).degree + (∏ j : Fin s, (fj j) ^ (e j).1).degree := Polynomial.degree_mul_le _ _
        _ ≤ ((A e).natDegree : WithBot ℕ) + ((K' * ∑ j : Fin s, (e j).1 : ℕ) : WithBot ℕ) :=
            add_le_add Polynomial.degree_le_natDegree hprod_deg
        _ ≤ ((K' * M : ℕ) : WithBot ℕ) := by exact_mod_cast hA_deg
  let I_ag := Finset.univ.filter fun i : Fin N ↦ (fun j : Fin s ↦ (fj j).eval (α i)) ∈ S i
  have hdeg_lt : R.degree < (I_ag.card : WithBot ℕ) :=
    hR_deg.trans_lt (WithBot.coe_lt_coe.mpr hagree)
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero I_ag hα.injOn hdeg_lt ?_
  intro i hi
  have hmemS := (Finset.mem_filter.mp hi).2
  change (∑ e : Fin s → Fin (M + 1), A e * ∏ j : Fin s, (fj j) ^ (e j).1).eval (α i) = 0
  rw [← Polynomial.coe_evalRingHom]
  simp only [map_sum, map_mul, map_prod, map_pow, Polynomial.coe_evalRingHom]
  exact hvanish i _ hmemS

private lemma card_agree_frobeniusPV_lt_pow (Fr : Type*) [Field Fr] [Fintype Fr]
    {F : Type*} [Field F] [Finite F] [Algebra Fr F] {N : ℕ} {α : Fin N → F}
    (hα : Function.Injective α) {E : F[X]} (hE : E.Monic) (hE_irr : Irreducible E)
    {K s M u : ℕ} (hK : 1 < K) (hEK : E.natDegree = K)
    (hM_le : M + 1 ≤ (Fintype.card Fr) ^ u)
    (S : Fin N → Finset (Fin s → F))
    (hS_card : (∑ i : Fin N, (S i).card) ≤ (K - 1) * simplexSum s M) :
    (Set.ncard {f : Polynomial.degreeLT F K |
      (K - 1) * M < (Set.ncard {i : Fin N |
        frobeniusPVLinearMap Fr α E hE K s u f i ∈ S i})}) <
      ((Fintype.card Fr) ^ u) ^ s := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (Polynomial.degreeLT F K) :=
    Fintype.ofEquiv (Fin K → F) (Polynomial.degreeLTEquiv F K).symm.toEquiv
  set K' : ℕ := K - 1
  have hK'1 : 1 ≤ K' := by omega
  have hK_eq : K = K' + 1 := by omega
  set h : ℕ := (Fintype.card Fr) ^ u
  have hcard_lt : (∑ i : Fin N, (S i).card) < (weightedSimplex K' s M).card :=
    lt_of_le_of_lt hS_card (card_weightedSimplex_gt hK'1)
  obtain ⟨A, hA_ne, hdegA, hvanish⟩ := exists_nonzero_interpolant α S hcard_lt
  obtain ⟨m_pow, B, hAB, e₀, he₀_ndvd⟩ :=
    exists_div_pow_not_dvd hE (by omega : 1 ≤ E.natDegree) A hA_ne
  have _ : Fact (Irreducible E) := ⟨hE_irr⟩
  let QL : Polynomial (AdjoinRoot E) :=
    ∑ e : Fin s → Fin (M + 1),
      Polynomial.monomial (digitSum h e) (AdjoinRoot.mk E (B e))
  have hQL_coeff : ∀ e : Fin s → Fin (M + 1),
      QL.coeff (digitSum h e) = AdjoinRoot.mk E (B e) := fun e ↦ by
    simp only [QL, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ he'
      have hne_d : digitSum h e' ≠ digitSum h e := (digitSum_injective_of_le hM_le).ne he'
      simp [Polynomial.coeff_monomial, hne_d]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  have hQL_ne : QL ≠ 0 := fun h0 ↦ by
    have hc0 := (hQL_coeff e₀).symm
    rw [h0, Polynomial.coeff_zero, AdjoinRoot.mk_eq_zero] at hc0
    exact he₀_ndvd hc0
  have hQL_deg_lt : QL.natDegree < h ^ s := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hQL_ne).mpr ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    have hh_pos : 0 < h ^ s := Nat.pos_of_ne_zero (pow_ne_zero s (by have := hM_le; omega))
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (h ^ s))).mpr fun e _ ↦ ?_
    exact (Polynomial.degree_monomial_le _ _).trans_lt
      (WithBot.coe_lt_coe.mpr (digitSum_lt_pow hM_le e))
  let GoodF : Finset (Polynomial.degreeLT F K) := Finset.univ.filter fun f ↦
    K' * M < (Finset.univ.filter fun i : Fin N ↦
      frobeniusPVLinearMap Fr α E hE K s u f i ∈ S i).card
  have hGood_eq : {f : Polynomial.degreeLT F K |
      (K - 1) * M < Set.ncard {i : Fin N |
        frobeniusPVLinearMap Fr α E hE K s u f i ∈ S i}} = (GoodF : Set _) := by
    ext f; simp only [Set.mem_ofPred_eq, Finset.mem_coe, GoodF, Finset.mem_filter, Finset.mem_univ,
      true_and, K']
    have hcoe : ({i : Fin N | frobeniusPVLinearMap Fr α E hE K s u f i ∈ S i}) =
        ((Finset.univ.filter fun i : Fin N ↦
          frobeniusPVLinearMap Fr α E hE K s u f i ∈ S i : Finset _) : Set _) := by ext i; simp
    rw [hcoe, Set.ncard_coe_finset]
  rw [hGood_eq, Set.ncard_coe_finset]
  let toRoot (f : Polynomial.degreeLT F K) : AdjoinRoot E := AdjoinRoot.mk E f.1
  have htoRoot_inj : Function.Injective toRoot := by
    intro f₁ f₂ heq
    ext1
    have hdvd : E ∣ f₁.1 - f₂.1 := AdjoinRoot.mk_eq_mk.mp heq
    by_contra hne
    have hsub_ne : f₁.1 - f₂.1 ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_ge : E.degree ≤ (f₁.1 - f₂.1).degree := Polynomial.degree_le_of_dvd hdvd hsub_ne
    have hsub_mem : f₁.1 - f₂.1 ∈ Polynomial.degreeLT F K := Submodule.sub_mem _ f₁.2 f₂.2
    have hdeg_lt_E : (f₁.1 - f₂.1).degree < E.degree := by
      rw [Polynomial.degree_eq_natDegree hE.ne_zero, hEK]
      exact Polynomial.mem_degreeLT.mp hsub_mem
    exact not_lt_of_ge hdeg_ge hdeg_lt_E
  have hmaps_roots : ∀ f ∈ GoodF, toRoot f ∈ QL.roots.toFinset := by
    intro f hf
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQL_ne, Polynomial.IsRoot.def]
    have hagree := (Finset.mem_filter.mp hf).2
    have hpow_eq : ∀ j : Fin s, h ^ j.1 = (Fintype.card Fr) ^ (u * j.1) := fun j ↦ by
      dsimp [h]; rw [← pow_mul]
    have hagree' : K' * M < (Finset.univ.filter fun i : Fin N ↦
        (fun j : Fin s ↦ ((f.1 ^ (h ^ j.1)) %ₘ E).eval (α i)) ∈ S i).card := by
      convert hagree using 2; ext i
      have hfun : (fun j : Fin s ↦ ((f.1 ^ (h ^ j.1)) %ₘ E).eval (α i)) =
          frobeniusPVLinearMap Fr α E hE K s u f i := by
        funext j; rw [frobeniusPVLinearMap_apply, hpow_eq j]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfun]
    have hRA0 := eval_interpolant_eq_zero_of_agree hK_eq hα hE hEK hdegA hvanish h f hagree'
    have hRB0 : (∑ e : Fin s → Fin (M + 1),
        B e * ∏ j : Fin s, ((f.1 ^ (h ^ j.1)) %ₘ E) ^ (e j).1) = 0 := by
      have hmul : E ^ m_pow * (∑ e : Fin s → Fin (M + 1),
          B e * ∏ j : Fin s, ((f.1 ^ (h ^ j.1)) %ₘ E) ^ (e j).1) = 0 := by
        rw [Finset.mul_sum]
        convert hRA0 using 2 with e
        rw [hAB e, mul_assoc]
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m_pow hE.ne_zero)
    have hmod_mk : ∀ j : Fin s,
        AdjoinRoot.mk E ((f.1 ^ (h ^ j.1)) %ₘ E) = (toRoot f) ^ (h ^ j.1) := fun j ↦ by
      have hdvd := Polynomial.dvd_modByMonic_sub (f.1 ^ (h ^ j.1)) E
      have hmk := AdjoinRoot.mk_eq_mk.mpr hdvd
      simpa [toRoot] using hmk
    have hpow_digit : ∀ e : Fin s → Fin (M + 1),
        (toRoot f) ^ (digitSum h e) =
          ∏ j : Fin s, AdjoinRoot.mk E ((f.1 ^ (h ^ j.1)) %ₘ E) ^ (e j).1 := fun e ↦ by
      rw [digitSum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_comm, pow_mul, ← hmod_mk j]
    dsimp [QL]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, hpow_digit]
    have hmap : (∑ e : Fin s → Fin (M + 1),
          AdjoinRoot.mk E (B e) *
            ∏ j : Fin s, AdjoinRoot.mk E ((f.1 ^ (h ^ j.1)) %ₘ E) ^ (e j).1) =
        AdjoinRoot.mk E (∑ e : Fin s → Fin (M + 1),
          B e * ∏ j : Fin s, ((f.1 ^ (h ^ j.1)) %ₘ E) ^ (e j).1) := by
      simp only [map_sum, map_mul, map_prod, map_pow]
    rw [hmap, hRB0, map_zero]
  have hcard_roots : GoodF.card ≤ QL.roots.toFinset.card :=
    Finset.card_le_card_of_injOn toRoot hmaps_roots fun _ _ _ _ h ↦ htoRoot_inj h
  have htoFin_le : QL.roots.toFinset.card ≤ Multiset.card QL.roots := Multiset.toFinset_card_le _
  exact (hcard_roots.trans (htoFin_le.trans (Polynomial.card_roots' QL))).trans_lt hQL_deg_lt

private lemma succ_rpow_div_le_add_half {s : ℕ} (hs : 1 ≤ s) :
    ((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) ≤ (s : ℝ) + 1 / 2 := by
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hbern : 1 / ((s : ℝ) + 1) ≤ (1 - 1 / (2 * ((s : ℝ) + 1))) ^ (s + 1) := by
    have hsub_ge : -2 ≤ -(1 / (2 * ((s : ℝ) + 1))) := by
      have hle1 : 1 / (2 * ((s : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ s := by exact_mod_cast hs
        linarith
      linarith
    have hb := one_add_mul_le_pow hsub_ge (s + 1)
    have h1 : 1 + (s + 1 : ℕ) * (-(1 / (2 * ((s : ℝ) + 1)))) = 1 / 2 := by
      push_cast; field_simp [hs1_pos.ne']; ring
    rw [h1] at hb
    have hs_ge1_r : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hhalf : 1 / ((s : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith)
    simpa [sub_eq_add_neg] using hhalf.trans hb
  have hpow_le : ((s : ℝ) + 1) ^ s ≤ ((s : ℝ) + 1 / 2) ^ (s + 1) := by
    have hm := mul_le_mul_of_nonneg_left hbern (pow_nonneg hs1_pos.le (s + 1))
    have hl : ((s : ℝ) + 1) ^ (s + 1) * (1 / ((s : ℝ) + 1)) = ((s : ℝ) + 1) ^ s := by
      rw [pow_succ]; field_simp [hs1_pos.ne']
    have hr : ((s : ℝ) + 1) ^ (s + 1) * (1 - 1 / (2 * ((s : ℝ) + 1))) ^ (s + 1) =
        ((s : ℝ) + 1 / 2) ^ (s + 1) := by
      rw [← mul_pow]; congr 1; field_simp [hs1_pos.ne']; ring
    rwa [hl, hr] at hm
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le
    (by positivity : 0 ≤ 1 / ((s : ℝ) + 1))
  have hl_eq : (((s : ℝ) + 1) ^ s) ^ (1 / ((s : ℝ) + 1)) =
      ((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs1_pos.le]; congr 1; ring
  have hr_eq : (((s : ℝ) + 1 / 2) ^ (s + 1)) ^ (1 / ((s : ℝ) + 1)) = (s : ℝ) + 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast; rw [mul_one_div_cancel hs1_pos.ne', Real.rpow_one]
  rwa [hl_eq, hr_eq] at hrpow

private lemma factorial_le_pow_succ {s : ℕ} (hs : 1 ≤ s) :
    ((s + 1).factorial : ℝ) ≤ ((s : ℝ) + 1) ^ s := by
  have hnat : (s + 1).factorial ≤ (s + 1) ^ s := by
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hs0 : s = 0
      · subst hs0; norm_num
      · have hs1 : 1 ≤ s := by omega
        calc
          (s + 2).factorial = (s + 2) * (s + 1).factorial := Nat.factorial_succ _
          _ ≤ (s + 2) * (s + 1) ^ s := Nat.mul_le_mul_left _ (ih hs1)
          _ ≤ (s + 2) * (s + 2) ^ s :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) s)
          _ = (s + 2) ^ (s + 1) := (pow_succ' (s + 2) s).symm
  exact_mod_cast hnat

private lemma pv_threshold_gap {s K N ℓ : ℕ} (hs : 1 ≤ s) (hK : 1 < K) (hKN : K ≤ N)
    (hℓ : 1 ≤ ℓ)
    (h_feas : ((s : ℝ) + 1) * (K : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
      ((N : ℝ) * (ℓ : ℝ)) ^ (1 / ((s : ℝ) + 1)) ≤ (N : ℝ)) :
    ((K - 1 : ℕ) : ℝ) * (((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
        (((N : ℝ) * (ℓ : ℝ)) / ((K - 1 : ℕ) : ℝ)) ^ (1 / ((s : ℝ) + 1)) + 1) ≤
      ((s : ℝ) + 1) * (K : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
        ((N : ℝ) * (ℓ : ℝ)) ^ (1 / ((s : ℝ) + 1)) := by
  set K' : ℕ := K - 1
  have hK'1 : 1 ≤ K' := by omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK'_pos : (0 : ℝ) < K' := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hℓ_ge1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hN_le_Nℓ : (N : ℝ) ≤ (N : ℝ) * (ℓ : ℝ) := le_mul_of_one_le_right hN_pos.le hℓ_ge1
  set hs1 : ℝ := (s : ℝ) + 1
  have h_s1_pos : 0 < hs1 := by dsimp [hs1]; positivity
  set B : ℝ := hs1 ^ ((s : ℝ) / hs1) * ((K' : ℝ) ^ ((s : ℝ) / hs1) *
    ((N : ℝ) * (ℓ : ℝ)) ^ (1 / hs1))
  set A : ℝ := hs1 * (K : ℝ) ^ ((s : ℝ) / hs1) * ((N : ℝ) * (ℓ : ℝ)) ^ (1 / hs1)
  have hB_eq : ((K' : ℝ) * (hs1 ^ ((s : ℝ) / hs1) *
      (((N : ℝ) * (ℓ : ℝ)) / (K' : ℝ)) ^ (1 / hs1) + 1)) = B + (K' : ℝ) := by
    have hdiv_rpow : (((N : ℝ) * (ℓ : ℝ)) / (K' : ℝ)) ^ (1 / hs1) =
        ((N : ℝ) * (ℓ : ℝ)) ^ (1 / hs1) / (K' : ℝ) ^ (1 / hs1) :=
      Real.div_rpow (by positivity) hK'_pos.le (1 / hs1)
    have hK'_pow : (K' : ℝ) / (K' : ℝ) ^ (1 / hs1) = (K' : ℝ) ^ ((s : ℝ) / hs1) := by
      nth_rw 1 [← Real.rpow_one (K' : ℝ)]
      rw [← Real.rpow_sub hK'_pos]
      congr 1; dsimp [hs1]; field_simp [h_s1_pos.ne']; ring
    rw [mul_add, mul_one, hdiv_rpow]
    dsimp [B]
    have h1 : (K' : ℝ) * (hs1 ^ ((s : ℝ) / hs1) *
        (((N : ℝ) * (ℓ : ℝ)) ^ (1 / hs1) / (K' : ℝ) ^ (1 / hs1))) =
        hs1 ^ ((s : ℝ) / hs1) * (((K' : ℝ) / (K' : ℝ) ^ (1 / hs1)) *
          ((N : ℝ) * (ℓ : ℝ)) ^ (1 / hs1)) := by ring
    rw [h1, hK'_pow]
  rw [hB_eq]
  have hA_pow : A ^ (s + 1) = hs1 ^ (s + 1) * (K : ℝ) ^ s * ((N : ℝ) * (ℓ : ℝ)) := by
    dsimp [A]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ _), ← Real.rpow_mul hK_pos.le,
      ← Real.rpow_natCast (((N : ℝ) * (ℓ : ℝ)) ^ _), ← Real.rpow_mul (by positivity)]
    have he1 : (s : ℝ) / hs1 * ((s + 1 : ℕ) : ℝ) = (s : ℝ) := by
      dsimp [hs1]; push_cast; field_simp [h_s1_pos.ne']
    have he2 : 1 / hs1 * ((s + 1 : ℕ) : ℝ) = 1 := by
      dsimp [hs1]; push_cast; field_simp [h_s1_pos.ne']
    rw [he1, he2, Real.rpow_natCast, Real.rpow_one]
  have hB_pow : B ^ (s + 1) = hs1 ^ s * (K' : ℝ) ^ s * ((N : ℝ) * (ℓ : ℝ)) := by
    dsimp [B]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (hs1 ^ _), ← Real.rpow_mul h_s1_pos.le,
      ← Real.rpow_natCast ((K' : ℝ) ^ _), ← Real.rpow_mul hK'_pos.le,
      ← Real.rpow_natCast (((N : ℝ) * (ℓ : ℝ)) ^ _), ← Real.rpow_mul (by positivity)]
    have he1 : (s : ℝ) / hs1 * ((s + 1 : ℕ) : ℝ) = (s : ℝ) := by
      dsimp [hs1]; push_cast; field_simp [h_s1_pos.ne']
    have he2 : 1 / hs1 * ((s + 1 : ℕ) : ℝ) = 1 := by
      dsimp [hs1]; push_cast; field_simp [h_s1_pos.ne']
    rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
    ring
  have hA_le_Nℓ : A ^ (s + 1) ≤ ((N : ℝ) * (ℓ : ℝ)) ^ (s + 1) :=
    pow_le_pow_left₀ (by dsimp [A]; positivity) (h_feas.trans hN_le_Nℓ) (s + 1)
  have hsK_pow : hs1 ^ (s + 1) * (K : ℝ) ^ s ≤ ((N : ℝ) * (ℓ : ℝ)) ^ s := by
    rw [hA_pow, pow_succ] at hA_le_Nℓ
    exact le_of_mul_le_mul_right hA_le_Nℓ (by positivity)
  by_cases hs_eq1 : s = 1
  · subst hs_eq1
    have h4K : 4 * (K : ℝ) ≤ (N : ℝ) * (ℓ : ℝ) := by
      dsimp [hs1] at hsK_pow; push_cast at hsK_pow; linarith
    have hA_ge : 4 * (K : ℝ) ≤ A := by
      have hpow : (4 * (K : ℝ)) ^ 2 ≤ A ^ 2 := by
        rw [hA_pow]; dsimp [hs1]; push_cast; nlinarith [h4K, hK_pos]
      nlinarith [show 0 ≤ A by dsimp [A]; positivity]
    have hB_le : B ≤ (3 / 4) * A := by
      have hpow : B ^ 2 ≤ ((3 / 4) * A) ^ 2 := by
        rw [hB_pow, mul_pow, hA_pow]; dsimp [hs1]; push_cast
        have hK'_le : (K' : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
        have hprod : (K' : ℝ) * ((N : ℝ) * (ℓ : ℝ)) ≤ (K : ℝ) * ((N : ℝ) * (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_right hK'_le (by positivity)
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) * ((N : ℝ) * (ℓ : ℝ)) by positivity]
      nlinarith [show 0 ≤ B by dsimp [B]; positivity, show 0 ≤ A by dsimp [A]; positivity]
    have hK'_lt : (K' : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    linarith
  · have hs_ge2 : 2 ≤ s := by omega
    have hsK_le : hs1 * (K' : ℝ) ≤ (N : ℝ) * (ℓ : ℝ) := by
      have h1 : (hs1 * (K : ℝ)) ^ s ≤ ((N : ℝ) * (ℓ : ℝ)) ^ s := by
        rw [mul_pow]
        refine le_trans ?_ hsK_pow
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) (by dsimp [hs1]; linarith)) (by positivity)
      have h2 : hs1 * (K : ℝ) ≤ (N : ℝ) * (ℓ : ℝ) :=
        le_of_pow_le_pow_left₀ (by omega) (by positivity) h1
      have hK'_le : (K' : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
      exact (mul_le_mul_of_nonneg_left hK'_le h_s1_pos.le).trans h2
    have hB_ge : hs1 * (K' : ℝ) ≤ B := by
      have hpow : (hs1 * (K' : ℝ)) ^ (s + 1) ≤ B ^ (s + 1) := by
        rw [hB_pow, pow_succ, mul_pow]
        exact mul_le_mul_of_nonneg_left hsK_le (by positivity)
      exact le_of_pow_le_pow_left₀ (by omega) (by dsimp [B]; positivity) hpow
    have hK'_B : B + (K' : ℝ) ≤ B * (1 + 1 / hs1) := by
      have hdiv : (K' : ℝ) ≤ B / hs1 := (le_div_iff₀ h_s1_pos).mpr (by rwa [mul_comm])
      linarith [show B * (1 + 1 / hs1) = B + B / hs1 by ring]
    have hexp_le : (1 + 1 / hs1) ^ (s + 1) ≤ hs1 := by
      have h1 : 1 + 1 / hs1 ≤ Real.exp (1 / hs1) := by
        linarith [Real.add_one_le_exp (1 / hs1)]
      have h2 : (1 + 1 / hs1) ^ (s + 1) ≤ Real.exp 1 := by
        refine (pow_le_pow_left₀ (by positivity) h1 (s + 1)).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; dsimp [hs1]; push_cast
        exact mul_one_div_cancel h_s1_pos.ne'
      have he3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
      have hs2_r : (2 : ℝ) ≤ s := by exact_mod_cast hs_ge2
      have hs3 : (3 : ℝ) ≤ hs1 := by dsimp [hs1]; linarith
      exact h2.trans (he3.trans hs3)
    have hpow_le : (B * (1 + 1 / hs1)) ^ (s + 1) ≤ A ^ (s + 1) := by
      rw [mul_pow, hB_pow, hA_pow]
      have hK'_pow_le : (K' : ℝ) ^ s ≤ (K : ℝ) ^ s :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le K 1) s
      calc
        hs1 ^ s * (K' : ℝ) ^ s * ((N : ℝ) * (ℓ : ℝ)) * (1 + 1 / hs1) ^ (s + 1)
          ≤ hs1 ^ s * (K' : ℝ) ^ s * ((N : ℝ) * (ℓ : ℝ)) * hs1 :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (hs1 ^ s * hs1) * (K' : ℝ) ^ s * ((N : ℝ) * (ℓ : ℝ)) := by ring
        _ ≤ hs1 ^ (s + 1) * (K : ℝ) ^ s * ((N : ℝ) * (ℓ : ℝ)) := by
            rw [← pow_succ]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hK'_pow_le (by positivity)) (by positivity)
    exact hK'_B.trans (le_of_pow_le_pow_left₀ (by omega) (by dsimp [A]; positivity) hpow_le)

private lemma exists_pow_sandwich {r B : ℕ} (hr : 2 ≤ r) (hB : 1 ≤ B) :
    ∃ u : ℕ, B ≤ r ^ u ∧ r ^ u < r * B := by
  classical
  have hex : ∃ u : ℕ, B ≤ r ^ u := ⟨B, (Nat.lt_pow_self (by omega)).le⟩
  let u := Nat.find hex
  have hu_ge : B ≤ r ^ u := Nat.find_spec hex
  refine ⟨u, hu_ge, ?_⟩
  rcases eq_or_ne u 0 with hu0 | hu_pos
  · rw [hu0, pow_zero]; nlinarith
  · have hv_lt : u - 1 < u := by omega
    have hlt_B : r ^ (u - 1) < B := not_le.mp (Nat.find_min hex hv_lt)
    have hu_eq : r ^ u = r * r ^ (u - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hu_pos), pow_succ']
    rw [hu_eq]
    exact Nat.mul_lt_mul_of_pos_left hlt_B (by omega)

private lemma pv_list_size_bound {r s K N ℓ M u : ℕ} (hs : 1 ≤ s) (hK : 1 < K) (hKN : K ≤ N)
    (hℓ : 1 ≤ ℓ) (hM_ub : (M : ℝ) ≤ ((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
      (((N : ℝ) * (ℓ : ℝ)) / ((K - 1 : ℕ) : ℝ)) ^ (1 / ((s : ℝ) + 1)) + 1)
    (hu_ub : r ^ u < r * (M + 1)) :
    (((r ^ u) ^ s : ℕ) : ℝ) ≤
      512 * ((r * s : ℕ) : ℝ) ^ s * (((N : ℝ) * (ℓ : ℝ)) / (K : ℝ)) := by
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  have hK_pos : (0 : ℝ) < K := by positivity
  have hK'_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by
    have : 1 ≤ K - 1 := by omega
    exact_mod_cast this
  set xRatio : ℝ := ((N : ℝ) * (ℓ : ℝ)) / (K : ℝ)
  have hX_ge1 : 1 ≤ xRatio := by
    rw [one_le_div hK_pos]
    have h1 : (K : ℝ) ≤ N := by exact_mod_cast hKN
    have h2 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    nlinarith
  have hKK' : ((N : ℝ) * (ℓ : ℝ)) / ((K - 1 : ℕ) : ℝ) ≤ 2 * xRatio := by
    rw [← mul_div_assoc, div_le_div_iff₀ hK'_pos hK_pos]
    have h2K' : (K : ℝ) ≤ 2 * ((K - 1 : ℕ) : ℝ) := by
      have : K ≤ 2 * (K - 1) := by omega
      exact_mod_cast this
    have hNℓ_nn : 0 ≤ (N : ℝ) * (ℓ : ℝ) := by positivity
    nlinarith
  have hs_succ_pow : ((s : ℝ) + 1) ^ s ≤ 3 * (s : ℝ) ^ s := by
    have h1 : ((s : ℝ) + 1) ^ s = (s : ℝ) ^ s * (1 + 1 / (s : ℝ)) ^ s := by
      rw [← mul_pow]; congr 1; field_simp [hs_pos.ne']
    have h2 : (1 + 1 / (s : ℝ)) ^ s ≤ 3 := by
      have he1 : 1 + 1 / (s : ℝ) ≤ Real.exp (1 / (s : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (s : ℝ))]
      have he2 : (1 + 1 / (s : ℝ)) ^ s ≤ Real.exp 1 := by
        refine (pow_le_pow_left₀ (by positivity) he1 s).trans_eq ?_
        rw [← Real.exp_nat_mul, mul_one_div_cancel hs_pos.ne']
      exact he2.trans ((Real.exp_one_lt_d9).le.trans (by norm_num))
    rw [h1, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  set A₀ : ℝ := ((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
    (((N : ℝ) * (ℓ : ℝ)) / ((K - 1 : ℕ) : ℝ)) ^ (1 / ((s : ℝ) + 1))
  have hA₀_pow : A₀ ^ s ≤ 6 * (s : ℝ) ^ s * xRatio := by
    have hpow1 : A₀ ^ (s + 1) ≤ 6 * (s : ℝ) ^ s * xRatio := by
      dsimp [A₀]
      rw [mul_pow, ← Real.rpow_natCast (((s : ℝ) + 1) ^ _), ← Real.rpow_mul hs1_pos.le,
        ← Real.rpow_natCast (_ ^ (1 / _)), ← Real.rpow_mul (by positivity)]
      have he1 : (s : ℝ) / ((s : ℝ) + 1) * ((s + 1 : ℕ) : ℝ) = (s : ℝ) := by
        push_cast; field_simp [hs1_pos.ne']
      have he2 : 1 / ((s : ℝ) + 1) * ((s + 1 : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hs1_pos.ne']
      rw [he1, he2, Real.rpow_natCast, Real.rpow_one]
      have hm := mul_le_mul hs_succ_pow hKK' (by positivity) (by positivity)
      linarith
    have hA₀_ge1 : 1 ≤ A₀ := by
      dsimp [A₀]
      have h1 : 1 ≤ ((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have h2 : 1 ≤ (((N : ℝ) * (ℓ : ℝ)) / ((K - 1 : ℕ) : ℝ)) := by
        have hK'_le : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
        exact hX_ge1.trans (div_le_div_of_nonneg_left (by positivity) hK'_pos hK'_le)
      have h3 : 1 ≤ (((N : ℝ) * (ℓ : ℝ)) / ((K - 1 : ℕ) : ℝ)) ^ (1 / ((s : ℝ) + 1)) :=
        Real.one_le_rpow h2 (by positivity)
      nlinarith
    exact (pow_le_pow_right₀ hA₀_ge1 (Nat.le_succ s)).trans hpow1
  have hA₀_ge_s : (s : ℝ) / 2 ≤ A₀ := by
    have hpow2 : (((s : ℝ) + 1) / 2) ^ (s + 1) ≤ ((s : ℝ) + 1) ^ s := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h2pow : ((s : ℝ) + 1) ≤ 2 ^ (s + 1) := by
        have hnat : s + 1 ≤ 2 ^ (s + 1) := (Nat.lt_pow_self (n := s + 1) (by norm_num)).le
        exact_mod_cast hnat
      calc
        ((s : ℝ) + 1) ^ (s + 1) = ((s : ℝ) + 1) ^ s * ((s : ℝ) + 1) := pow_succ _ _
        _ ≤ ((s : ℝ) + 1) ^ s * 2 ^ (s + 1) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
    have hrp := Real.rpow_le_rpow (by positivity) hpow2 (by positivity : 0 ≤ 1 / ((s : ℝ) + 1))
    have hl : ((((s : ℝ) + 1) / 2) ^ (s + 1)) ^ (1 / ((s : ℝ) + 1)) = ((s : ℝ) + 1) / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      push_cast; rw [mul_one_div_cancel hs1_pos.ne', Real.rpow_one]
    have hr : (((s : ℝ) + 1) ^ s) ^ (1 / ((s : ℝ) + 1)) =
        ((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs1_pos.le]; congr 1; ring
    rw [hl, hr] at hrp
    have h2 : 1 ≤ (((N : ℝ) * (ℓ : ℝ)) / ((K - 1 : ℕ) : ℝ)) ^ (1 / ((s : ℝ) + 1)) := by
      have hK'_le : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
      exact Real.one_le_rpow
        (hX_ge1.trans (div_le_div_of_nonneg_left (by positivity) hK'_pos hK'_le)) (by positivity)
    dsimp [A₀]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((s : ℝ) + 1) / 2)]
  have hM1_pow : ((M + 1 : ℕ) : ℝ) ^ s ≤ 81 * A₀ ^ s := by
    have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ A₀ * (1 + 4 / (s : ℝ)) := by
      have h2_le : (2 : ℝ) ≤ A₀ * (4 / (s : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ hs_pos]; linarith
      push_cast; linarith
    have hexp4 : (1 + 4 / (s : ℝ)) ^ s ≤ 81 := by
      have he1 : 1 + 4 / (s : ℝ) ≤ Real.exp (4 / (s : ℝ)) := by
        linarith [Real.add_one_le_exp (4 / (s : ℝ))]
      have he2 : (1 + 4 / (s : ℝ)) ^ s ≤ (Real.exp 1) ^ 4 := by
        refine (pow_le_pow_left₀ (by positivity) he1 s).trans_eq ?_
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; push_cast; field_simp [hs_pos.ne']
      have he3 : (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le ((Real.exp_one_lt_d9).le.trans (by norm_num)) 4
      exact he2.trans (he3.trans (by norm_num))
    calc
      ((M + 1 : ℕ) : ℝ) ^ s ≤ (A₀ * (1 + 4 / (s : ℝ))) ^ s :=
        pow_le_pow_left₀ (by positivity) hM1_le s
      _ = A₀ ^ s * (1 + 4 / (s : ℝ)) ^ s := mul_pow _ _ _
      _ ≤ A₀ ^ s * 81 := mul_le_mul_of_nonneg_left hexp4 (by positivity)
      _ = 81 * A₀ ^ s := by ring
  have hru_le : ((r ^ u : ℕ) : ℝ) ≤ (r : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hu_ub.le
  calc
    (((r ^ u) ^ s : ℕ) : ℝ) = ((r ^ u : ℕ) : ℝ) ^ s := by push_cast; rfl
    _ ≤ ((r : ℝ) * ((M + 1 : ℕ) : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hru_le s
    _ = (r : ℝ) ^ s * ((M + 1 : ℕ) : ℝ) ^ s := mul_pow _ _ _
    _ ≤ (r : ℝ) ^ s * (81 * (6 * (s : ℝ) ^ s * xRatio)) :=
        mul_le_mul_of_nonneg_left (hM1_pow.trans (mul_le_mul_of_nonneg_left hA₀_pow (by norm_num)))
          (by positivity)
    _ = 486 * ((r : ℝ) * (s : ℝ)) ^ s * xRatio := by rw [mul_pow]; ring
    _ ≤ 512 * ((r * s : ℕ) : ℝ) ^ s * xRatio := by
        push_cast
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

/-- **Frobenius Parvaresh–Vardy `Fr`-Linear List-Recoverable Codes**: for every finite base field
`Fr` of size `r`, every finite extension field `F` of size `q` (`[Algebra Fr F]`), every `s ≥ 1`,
every `1 < K ≤ N ≤ q`, and every average input-list bound `ℓ ≥ 1`, there exist an injective locus
`α : Fin N → F`, a monic irreducible polynomial `E ∈ F[X]` of degree `K`, and an exponent `u : ℕ`
such that the explicit `Fr`-linear map `L_map := frobeniusPVLinearMap Fr α E hE K s u` is injective
and its image `Set.range L_map` satisfies: for every family `S : Fin N → Finset (Fin s → F)` with
`∑ i, (S i).card ≤ N * ℓ` and every `α_ag : ℝ` with
`(s + 1 : ℝ) * ((K : ℝ) / (N : ℝ)) ^ ((s : ℝ) / (s + 1 : ℝ)) * (ℓ : ℝ) ^ (1 / (s + 1 : ℝ)) < α_ag`,
there exists a finite list `Out : Finset (Fin N → (Fin s → F))` containing precisely the codewords
in `Set.range L_map` agreeing with `S` on at least `α_ag * N` coordinates and satisfying
`(Out.card : ℝ) ≤ 512 * ((Fintype.card Fr * s : ℕ) : ℝ) ^ s * ((N * ℓ : ℝ) / (K : ℝ))`. -/
theorem exists_frobeniusPV_listRecover (Fr : Type*) [Field Fr] [Fintype Fr]
    (F : Type*) [Field F] [Fintype F] [Algebra Fr F]
    {s K N ℓ : ℕ} (hs : 1 ≤ s) (hK : 1 < K) (hKN : K ≤ N) (hNq : N ≤ Fintype.card F)
    (hℓ : 1 ≤ ℓ) :
    ∃ (α : Fin N → F) (E : F[X]) (hE : E.Monic) (u : ℕ),
      Function.Injective α ∧ Irreducible E ∧ E.natDegree = K ∧
      Function.Injective (frobeniusPVLinearMap Fr α E hE K s u) ∧
      ∀ (S : Fin N → Finset (Fin s → F)),
        (∑ i : Fin N, (S i).card) ≤ N * ℓ →
        ∀ {α_ag : ℝ},
          ((s : ℝ) + 1) * ((K : ℝ) / (N : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
            (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1)) < α_ag →
          ∃ Out : Finset (Fin N → (Fin s → F)),
            (∀ c : Fin N → (Fin s → F),
              c ∈ Out ↔
                c ∈ Set.range (frobeniusPVLinearMap Fr α E hE K s u) ∧
                α_ag * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S i} : ℝ)) ∧
            (Out.card : ℝ) ≤
              512 * ((Fintype.card Fr * s : ℕ) : ℝ) ^ s * (((N : ℝ) * (ℓ : ℝ)) / (K : ℝ)) := by
  classical
  let _ : Fintype (Polynomial.degreeLT F K) :=
    Fintype.ofEquiv (Fin K → F) (Polynomial.degreeLTEquiv F K).symm.toEquiv
  obtain ⟨E, hE, hE_irr, hEK⟩ := exists_monic_irreducible_natDegree (F := F) (K := K) (by omega)
  let α : Fin N → F := fun i ↦ (Fintype.equivFin F).symm (Fin.castLE hNq i)
  have hα : Function.Injective α :=
    (Fintype.equivFin F).symm.injective.comp (Fin.strictMono_castLE hNq).injective
  set K' : ℕ := K - 1
  have hK'1 : 1 ≤ K' := by omega
  set A_real : ℝ := ((s : ℝ) + 1) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
    (((N : ℝ) * (ℓ : ℝ)) / (K' : ℝ)) ^ (1 / ((s : ℝ) + 1))
  set M : ℕ := Nat.floor A_real + 1
  obtain ⟨u, hM_le, hu_lt⟩ :=
    exists_pow_sandwich (r := Fintype.card Fr) Fintype.one_lt_card (by omega : 1 ≤ M + 1)
  have hinj := injective_frobeniusPVLinearMap Fr hα hE hs hEK hKN u
  refine ⟨α, E, hE, u, hα, hE_irr, hEK, hinj, ?_⟩
  intro S hS_sum α_ag hα_ag
  let L_map := frobeniusPVLinearMap Fr α E hE K s u
  let Out : Finset (Fin N → (Fin s → F)) :=
    (Finset.univ.image L_map).filter fun c ↦
      α_ag * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S i} : ℝ)
  have hOut_mem : ∀ c : Fin N → (Fin s → F),
      c ∈ Out ↔ c ∈ Set.range L_map ∧
        α_ag * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S i} : ℝ) := by
    intro c
    simp only [Out, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  refine ⟨Out, hOut_mem, ?_⟩
  by_cases hOut_ne : Out.Nonempty
  · rcases hOut_ne with ⟨c₀, hc₀⟩
    have hc₀_ag : α_ag * (N : ℝ) ≤ (N : ℝ) := by
      refine ((hOut_mem c₀).mp hc₀).2.trans ?_
      have hle_u : Set.ncard {i : Fin N | c₀ i ∈ S i} ≤ N :=
        (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
          (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
      exact_mod_cast hle_u
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have h_rhs_eq : (((s : ℝ) + 1) * ((K : ℝ) / (N : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
        (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1))) * (N : ℝ) =
        ((s : ℝ) + 1) * (K : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
          ((N : ℝ) * (ℓ : ℝ)) ^ (1 / ((s : ℝ) + 1)) := by
      have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [Real.div_rpow (by positivity) hN_pos.le, Real.mul_rpow hN_pos.le (by positivity)]
      have hN_pow : (N : ℝ) / (N : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) =
          (N : ℝ) ^ (1 / ((s : ℝ) + 1)) := by
        nth_rw 1 [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]
        congr 1; field_simp [hs1_pos.ne']; ring
      calc
        ((s : ℝ) + 1) * ((K : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) /
            (N : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1))) * (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1)) * (N : ℝ)
          = ((s : ℝ) + 1) * (K : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
              ((N : ℝ) / (N : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1))) *
              (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1)) := by ring
        _ = ((s : ℝ) + 1) * (K : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
              ((N : ℝ) ^ (1 / ((s : ℝ) + 1)) * (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1))) := by
              rw [hN_pow]; ring
    have hαN_gt : ((s : ℝ) + 1) * (K : ℝ) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
        ((N : ℝ) * (ℓ : ℝ)) ^ (1 / ((s : ℝ) + 1)) < α_ag * (N : ℝ) := by
      rw [← h_rhs_eq]; exact mul_lt_mul_of_pos_right hα_ag hN_pos
    have hM_ub : (M : ℝ) ≤ A_real + 1 := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ A_real)
      have hMeq : (M : ℝ) = (Nat.floor A_real : ℝ) + 1 := by exact_mod_cast rfl
      linarith
    have hKM_lt : ((K' * M : ℕ) : ℝ) < α_ag * (N : ℝ) := by
      have h1 : ((K' * M : ℕ) : ℝ) ≤ (K' : ℝ) * (A_real + 1) := by
        push_cast; exact mul_le_mul_of_nonneg_left hM_ub (Nat.cast_nonneg _)
      exact (h1.trans (pv_threshold_gap hs hK hKN hℓ (hαN_gt.le.trans hc₀_ag))).trans_lt hαN_gt
    have hS_simplex : N * ℓ ≤ K' * simplexSum s M := by
      have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      have hK'_pos : (0 : ℝ) < K' := Nat.cast_pos.mpr (by omega)
      have hMeq : (M : ℝ) = (Nat.floor A_real : ℝ) + 1 := by exact_mod_cast rfl
      have hA_lt_M : A_real ≤ (M : ℝ) := (Nat.lt_floor_add_one A_real).le.trans_eq hMeq.symm
      have hA_pow : A_real ^ (s + 1) =
          ((s : ℝ) + 1) ^ s * (((N : ℝ) * (ℓ : ℝ)) / (K' : ℝ)) := by
        dsimp [A_real]
        rw [mul_pow, ← Real.rpow_natCast (((s : ℝ) + 1) ^ _), ← Real.rpow_mul hs1_pos.le,
          ← Real.rpow_natCast (_ ^ (1 / _)), ← Real.rpow_mul (by positivity)]
        have he1 : (s : ℝ) / ((s : ℝ) + 1) * ((s + 1 : ℕ) : ℝ) = (s : ℝ) := by
          push_cast; field_simp [hs1_pos.ne']
        have he2 : 1 / ((s : ℝ) + 1) * ((s + 1 : ℕ) : ℝ) = 1 := by
          push_cast; field_simp [hs1_pos.ne']
        rw [he1, he2, Real.rpow_natCast, Real.rpow_one]
      have hM_pow : ((s : ℝ) + 1) ^ s * (((N : ℝ) * (ℓ : ℝ)) / (K' : ℝ)) ≤
          ((s : ℝ) + 1) ^ s * (simplexSum s M : ℝ) := by
        calc
          ((s : ℝ) + 1) ^ s * (((N : ℝ) * (ℓ : ℝ)) / (K' : ℝ)) = A_real ^ (s + 1) := hA_pow.symm
          _ ≤ (M : ℝ) ^ (s + 1) :=
              pow_le_pow_left₀ (by dsimp [A_real]; positivity) hA_lt_M (s + 1)
          _ ≤ ((s + 1).factorial : ℝ) * (simplexSum s M : ℝ) := factorial_mul_simplexSum_ge s M
          _ ≤ ((s : ℝ) + 1) ^ s * (simplexSum s M : ℝ) :=
              mul_le_mul_of_nonneg_right (factorial_le_pow_succ hs) (Nat.cast_nonneg _)
      have hdiv_le : ((N : ℝ) * (ℓ : ℝ)) / (K' : ℝ) ≤ (simplexSum s M : ℝ) :=
        le_of_mul_le_mul_left hM_pow (by positivity)
      have hreal : (N : ℝ) * (ℓ : ℝ) ≤ (K' : ℝ) * (simplexSum s M : ℝ) := by
        rw [div_le_iff₀ hK'_pos] at hdiv_le; linarith
      exact_mod_cast hreal
    have hcard_lt := card_agree_frobeniusPV_lt_pow Fr hα hE hE_irr hK hEK hM_le S
      (hS_sum.trans hS_simplex)
    let GoodSet : Set (Polynomial.degreeLT F K) :=
      {f | (K - 1) * M < Set.ncard {i : Fin N | L_map f i ∈ S i}}
    have hOut_le_Good : Out.card ≤ GoodSet.ncard := by
      rw [← Set.ncard_coe_finset]
      have hsub : (Out : Set _) ⊆ L_map '' GoodSet := by
        intro c hc
        rcases (hOut_mem c).mp hc with ⟨⟨f, rfl⟩, hag⟩
        refine ⟨f, ?_, rfl⟩
        dsimp [GoodSet]
        have hlt_r : ((K' * M : ℕ) : ℝ) < (Set.ncard {i : Fin N | L_map f i ∈ S i} : ℝ) :=
          hKM_lt.trans_le hag
        exact_mod_cast hlt_r
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_image_of_injective GoodSet hinj).le
    have hOut_lt_pow : (Out.card : ℝ) ≤ (((Fintype.card Fr ^ u) ^ s : ℕ) : ℝ) := by
      exact_mod_cast hOut_le_Good.trans hcard_lt.le
    exact hOut_lt_pow.trans (pv_list_size_bound hs hK hKN hℓ hM_ub hu_lt)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hOut_ne, Finset.card_empty, Nat.cast_zero]
    positivity

end FrobeniusParvareshVardy

end TauCeti
