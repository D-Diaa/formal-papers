module

public import PaperLib.NumberTheory.Additive.GeneralizedZeckendorf.Asymptotics
public import PaperLib.NumberTheory.Additive.GeneralizedZeckendorf.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Infinite Generalized Zeckendorf Expansions on the Unit Interval

Infinite admissible generalized Zeckendorf expansions $\mathcal{H}^*$ for real numbers in $(0, 1)$,
associated with a principal maximal block $L = (a_1, \dots, a_N) \in \mathbb{N}^N$ ($N \ge 2$,
$a_1 \ge 1$) and its inverse dominant root $\theta = \psi_L^{-1} \in (0, 1)$, formalized under
standard Lean axioms: finite prefixes `PaperLib.GeneralizedZeckendorf.seqPrefix`, unit-interval
admissible class `PaperLib.GeneralizedZeckendorf.IsUnitIntervalRep` ($\mathcal{H}^*$), convergent
inverse-power series `PaperLib.GeneralizedZeckendorf.evalInvPower`, greedy $(0, 1)$-expansion
`PaperLib.GeneralizedZeckendorf.greedyUnitIntervalRep`, uniqueness (`existsUnique_unitIntervalRep`),
order equivalence, and bijection onto $[0, 1)$
(`PaperLib.GeneralizedZeckendorf.unitIntervalHeadPosEquiv`).

## Main definitions

- `PaperLib.GeneralizedZeckendorf.seqPrefix`, `PaperLib.GeneralizedZeckendorf.IsUnitIntervalRep`,
  `PaperLib.GeneralizedZeckendorf.evalInvPower`,
  `PaperLib.GeneralizedZeckendorf.greedyUnitIntervalState`,
  `PaperLib.GeneralizedZeckendorf.greedyUnitIntervalRep`,
  `PaperLib.GeneralizedZeckendorf.unitIntervalHeadPosEquiv`

## Main results

- `PaperLib.GeneralizedZeckendorf.isUnitIntervalRep_iff_smallest_pos`,
  `PaperLib.GeneralizedZeckendorf.isUnitIntervalRep_fib_iff`
- `PaperLib.GeneralizedZeckendorf.summable_evalInvPower`,
  `PaperLib.GeneralizedZeckendorf.evalInvPower_lt_dominantZero`,
  `PaperLib.GeneralizedZeckendorf.evalInvPower_sub_dotList_lt`,
  `PaperLib.GeneralizedZeckendorf.dotList_seqPrefix_lt_iff_lex`
- `PaperLib.GeneralizedZeckendorf.greedyUnitIntervalState_mem`,
  `PaperLib.GeneralizedZeckendorf.greedyUnitIntervalRep_sum_add_rem`,
  `PaperLib.GeneralizedZeckendorf.invPower_mul_evalInvPower_greedyUnitIntervalRep`,
  `PaperLib.GeneralizedZeckendorf.isUnitIntervalRep_greedyUnitIntervalRep`
- `PaperLib.GeneralizedZeckendorf.existsUnique_unitIntervalRep`,
  `PaperLib.GeneralizedZeckendorf.evalInvPower_lt_iff_exists_prefix_lt`,
  `PaperLib.GeneralizedZeckendorf.evalInvPower_lt_iff_exists_dotList_lt`,
  `PaperLib.GeneralizedZeckendorf.unitIntervalHeadPos_iff`

## References

* William Parry, *On the $\beta$-expansions of real numbers*, Acta Mathematica Academiae
  Scientiarum Hungaricae **11** (1960), 401–416, `doi:10.1007/bf02020954`.
* Peter J. Grabner, Robert F. Tichy, István Nemes, and Attila Pethő, *Generalized Zeckendorf
  expansions*, Applied Mathematics Letters **7** (1994), no. 2, 25–28,
  `doi:10.1016/0893-9659(94)90025-6`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and Its
  Applications **90**, Cambridge University Press, Cambridge, 2002,
  `doi:10.1017/cbo9781107326019`.
* Eugene Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer Series in
  Statistics, Springer, New York, 1981, `doi:10.1007/0-387-32792-4`.
-/

public section

open Filter Topology

namespace PaperLib.GeneralizedZeckendorf

/-! ### 1. Sequence prefixes and unit-interval admissible expansions -/

/-- Finite length-`s` prefix `[μ 0, μ 1, ..., μ (s - 1)]` of `μ : ℕ → ℕ`. -/
def seqPrefix (μ : ℕ → ℕ) (s : ℕ) : List ℕ := List.ofFn fun i : Fin s ↦ μ i

theorem seqPrefix_def (μ : ℕ → ℕ) (s : ℕ) :
    seqPrefix μ s = List.ofFn fun i : Fin s ↦ μ i := by rfl

/-- The length-`0` prefix of a sequence is empty. -/
@[simp, grind =] theorem seqPrefix_zero (μ : ℕ → ℕ) : seqPrefix μ 0 = [] := by simp [seqPrefix_def]

/-- Recurrence for `seqPrefix μ (s + 1)`. -/
@[simp, grind =] theorem seqPrefix_succ (μ : ℕ → ℕ) (s : ℕ) :
    seqPrefix μ (s + 1) = seqPrefix μ s ++ [μ s] := by
  rw [seqPrefix_def, List.ofFn_succ']; simp [seqPrefix_def]

/-- The length of `seqPrefix μ s` is `s`. -/
@[simp, grind =] theorem length_seqPrefix (μ : ℕ → ℕ) (s : ℕ) : (seqPrefix μ s).length = s := by
  simp [seqPrefix_def]

/-- Indexing formula `(seqPrefix μ s)[i] = μ i`. -/
@[simp, grind =] theorem getElem_seqPrefix (μ : ℕ → ℕ) (s i : ℕ)
    (hi : i < (seqPrefix μ s).length) : (seqPrefix μ s)[i] = μ i := by simp [seqPrefix_def]

/-- Taking `r` elements of `seqPrefix μ s` equals `seqPrefix μ (min r s)`. -/
theorem take_seqPrefix (μ : ℕ → ℕ) (k s : ℕ) : (seqPrefix μ s).take k = seqPrefix μ (min k s) :=
  List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp at hi₁ hi₂ ⊢

/-- Splitting `seqPrefix μ (s + t)` into prefix and shifted suffix. -/
theorem seqPrefix_add (μ : ℕ → ℕ) (a b : ℕ) :
    seqPrefix μ (a + b) = seqPrefix μ a ++ seqPrefix (fun k ↦ μ (a + k)) b := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_seqPrefix] at hi; rw [getElem_seqPrefix]
  rcases lt_or_ge i a with h | h
  · rw [List.getElem_append_left (by simpa), getElem_seqPrefix]
  · rw [List.getElem_append_right (by simpa), getElem_seqPrefix]; congr 1; simp; omega

/-- Dropping `k` elements from `seqPrefix μ (k + t)`. -/
theorem drop_seqPrefix (μ : ℕ → ℕ) (a b : ℕ) :
    (seqPrefix μ (a + b)).drop a = seqPrefix (fun k ↦ μ (a + k)) b := by
  rw [seqPrefix_add, List.drop_left' (by simp)]

/-- `seqPrefix μ s` coincides with `truncList s μ`. -/
theorem seqPrefix_eq_truncList (μ : ℕ → ℕ) (s : ℕ) :
    seqPrefix μ s = truncList (fun k ↦ μ (k - 1)) s := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [length_seqPrefix] at hi; rw [getElem_seqPrefix, getElem_truncList]; simp

/-- An infinite sequence `μ : ℕ → ℕ` belongs to `ℋ*` for `L` if `L` is a principal maximal block,
`μ` has a positive entry, every prefix `seqPrefix μ s` lies in `ℋ°`, and no tail equals `Θ`. -/
def IsUnitIntervalRep (L : List ℕ) (μ : ℕ → ℕ) : Prop :=
  IsPrincipalBlock L ∧ (∃ i : ℕ, 0 < μ i) ∧ (∀ s : ℕ, IsGenZeckendorfCirc L (seqPrefix μ s)) ∧
    (∀ j : ℕ, ∃ n : ℕ, μ (j + n) ≠ periodicSeq L (n + 1))

theorem isUnitIntervalRep_def (L : List ℕ) (μ : ℕ → ℕ) :
    IsUnitIntervalRep L μ = (IsPrincipalBlock L ∧ (∃ i : ℕ, 0 < μ i) ∧
      (∀ s : ℕ, IsGenZeckendorfCirc L (seqPrefix μ s)) ∧
      (∀ j : ℕ, ∃ n : ℕ, μ (j + n) ≠ periodicSeq L (n + 1))) := by rfl

@[grind =] theorem isUnitIntervalRep_iff (L : List ℕ) (μ : ℕ → ℕ) :
    IsUnitIntervalRep L μ ↔ IsPrincipalBlock L ∧ (∃ i : ℕ, 0 < μ i) ∧
      (∀ s : ℕ, IsGenZeckendorfCirc L (seqPrefix μ s)) ∧
      (∀ j : ℕ, ∃ n : ℕ, μ (j + n) ≠ periodicSeq L (n + 1)) := Iff.rfl

/-- Every unit-interval representation has a principal maximal block `L`. -/
theorem IsUnitIntervalRep.isPrincipalBlock {L : List ℕ} {μ : ℕ → ℕ}
    (h : IsUnitIntervalRep L μ) : IsPrincipalBlock L := h.1

private lemma seqPrefix_eq_replicate_zero {μ : ℕ → ℕ} {i : ℕ} (h : ∀ j < i, μ j = 0) :
    seqPrefix μ i = List.replicate i 0 := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [length_seqPrefix] at hj; rw [getElem_seqPrefix, List.getElem_replicate, h j hj]

/-- Equivalence with the smallest-positive-index formulation: there is a smallest `i` with
`0 < μ i`, every segment `[μ i, ..., μ k]` (`k ≥ i`) belongs to `ℋ`, and no tail equals `Θ`. -/
theorem isUnitIntervalRep_iff_smallest_pos (L : List ℕ) (μ : ℕ → ℕ) :
    IsUnitIntervalRep L μ ↔ IsPrincipalBlock L ∧
      (∃ i : ℕ, 0 < μ i ∧ (∀ j < i, μ j = 0) ∧ ∀ k : ℕ, i ≤ k →
        IsGenZeckendorf L (seqPrefix (fun t ↦ μ (i + t)) (k - i + 1))) ∧
      (∀ j : ℕ, ∃ n : ℕ, μ (j + n) ≠ periodicSeq L (n + 1)) := by
  refine ⟨fun ⟨hL, hex, hcirc, hnotail⟩ ↦ ?_, fun ⟨hL, ⟨i, hi_pos, hi_min, hgz⟩, hnotail⟩ ↦ ?_⟩
  · let i := Nat.find hex
    have hi_min : ∀ j < i, μ j = 0 := fun j hj ↦ Nat.eq_zero_of_not_pos (Nat.find_min hex hj)
    refine ⟨hL, ⟨i, Nat.find_spec hex, hi_min, fun k hik ↦ (isGenZeckendorf_iff L _).mpr ⟨?_, ?_⟩⟩,
      hnotail⟩
    · have hsp : seqPrefix μ (k + 1) =
          List.replicate i 0 ++ seqPrefix (fun t ↦ μ (i + t)) (k - i + 1) := by
        rw [← seqPrefix_eq_replicate_zero hi_min, ← seqPrefix_add,
          show i + (k - i + 1) = k + 1 by omega]
      exact (IsGenZeckendorfCirc.replicate_zero_append_iff hL i _).mp (hsp ▸ hcirc (k + 1))
    · refine (isCoeffFn_iff _).mpr ⟨by rw [← List.length_pos_iff, length_seqPrefix]; omega, ?_⟩
      rw [show k - i + 1 = (k - i) + 1 by rfl, seqPrefix_def, List.ofFn_succ]
      simpa using Nat.find_spec hex
  · refine ⟨hL, ⟨i, hi_pos⟩, fun s ↦ ?_, hnotail⟩
    rcases le_or_gt s i with hsi | hsi
    · have hrep := seqPrefix_eq_replicate_zero fun j hj ↦ hi_min j (lt_of_lt_of_le hj hsi)
      rw [← List.append_nil (seqPrefix μ s), hrep,
        IsGenZeckendorfCirc.replicate_zero_append_iff hL s [], isGenZeckendorfCirc_nil_iff]
      exact hL
    · have hsp : seqPrefix μ s =
          List.replicate i 0 ++ seqPrefix (fun t ↦ μ (i + t)) ((s - 1) - i + 1) := by
        rw [← seqPrefix_eq_replicate_zero hi_min, ← seqPrefix_add,
          show i + (s - 1 - i + 1) = s by omega]
      rw [hsp, IsGenZeckendorfCirc.replicate_zero_append_iff hL i _]
      exact ((isGenZeckendorf_iff _ _).mp (hgz (s - 1) (by omega))).1

private lemma genZeckStep_apply (L : List ℕ) (u : Fin L.length) (d : ℕ) :
    genZeckStep L u d = if d < L[u] then some ⟨0, Fin.pos u⟩
      else if d = L[u] then some ⟨(u + 1) % L.length, Nat.mod_lt _ (Fin.pos u)⟩
      else none :=
  genZeckStep_def L u d

private lemma runGenZeck_cons_isSome {L : List ℕ} {u : Fin L.length} {d : ℕ} {t : List ℕ}
    (h : (runGenZeck L u (d :: t)).isSome) :
    d ≤ L[u] ∧ (d < L[u] → (runGenZeck L ⟨0, Fin.pos u⟩ t).isSome) := by
  rw [runGenZeck_cons, genZeckStep_apply] at h
  split_ifs at h with h1 h2 <;>
    [exact ⟨h1.le, fun _ ↦ h⟩; exact ⟨h2.le, fun _ ↦ by omega⟩; simp at h]

private lemma runGenZeck_fib_seqPrefix {μ : ℕ → ℕ}
    (hμ : ∀ k : ℕ, μ k ≤ 1 ∧ ¬ (μ k = 1 ∧ μ (k + 1) = 1)) (s : ℕ) :
    runGenZeck [1, 0] ⟨0, by decide⟩ (seqPrefix μ s) =
      some (if s = 0 ∨ μ (s - 1) = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [seqPrefix_succ, runGenZeck_append, ih]
    simp only [Option.bind_some, runGenZeck_cons, genZeckStep_apply, runGenZeck_nil,
      Option.bind_eq_some_iff, Option.some.injEq]
    split_ifs with h0
    · rcases eq_or_lt_of_le (hμ s).1 with h | h <;> [simp [h]; simp [show μ s = 0 by omega]]
    · have h1 := (hμ (s - 1)).1; have h2 := (hμ (s - 1)).2; have h3 := (hμ s).1
      rw [show s - 1 + 1 = s by omega] at h2; simp [show μ s = 0 by omega]

/-- Specialization of `∀ s, IsGenZeckendorfCirc [1, 0] (seqPrefix μ s)` to the Fibonacci
no-adjacent-ones condition. -/
theorem isGenZeckendorfCirc_seqPrefix_fib_iff (μ : ℕ → ℕ) :
    (∀ s : ℕ, IsGenZeckendorfCirc [1, 0] (seqPrefix μ s)) ↔
      ∀ k : ℕ, μ k ≤ 1 ∧ ¬ (μ k = 1 ∧ μ (k + 1) = 1) := by
  have hL : IsPrincipalBlock [1, 0] := by simp [isPrincipalBlock_def]
  refine ⟨fun h k ↦ ?_, fun h s ↦ (isGenZeckendorfCirc_iff_runGenZeck hL _).mpr
    (by rw [runGenZeck_fib_seqPrefix h s]; rfl)⟩
  have hrun := (isGenZeckendorfCirc_iff_runGenZeck hL _).mp (h (k + 2))
  rw [seqPrefix_succ, seqPrefix_succ, runGenZeck_append, runGenZeck_append] at hrun
  cases hu : runGenZeck [1, 0] ⟨0, hL.pos_length⟩ (seqPrefix μ k) with
  | none => rw [hu] at hrun; simp at hrun
  | some u =>
    rw [hu, Option.bind_some, runGenZeck_cons, genZeckStep_apply] at hrun
    rcases u with ⟨_ | _ | _, hu_lt⟩ <;> simp only [Fin.getElem_fin, List.getElem_cons_zero,
      List.getElem_cons_succ, runGenZeck_nil] at hrun
    · split_ifs at hrun
      · exact ⟨by omega, by omega⟩
      · rw [Option.bind_some] at hrun; have hle := (runGenZeck_cons_isSome hrun).1
        simp at hle; exact ⟨by omega, by omega⟩
      · simp at hrun
    · split_ifs at hrun <;> [omega; exact ⟨by omega, by omega⟩; simp at hrun]
    · simp at hu_lt

private lemma fib_periodic_tail_of_no_zero_zero {μ : ℕ → ℕ}
    (hfib : ∀ k : ℕ, μ k ≤ 1 ∧ ¬ (μ k = 1 ∧ μ (k + 1) = 1)) {j : ℕ} (hj1 : μ j = 1)
    (hno : ∀ k ≥ j, ¬ (μ k = 0 ∧ μ (k + 1) = 0)) (n : ℕ) :
    μ (j + n) = periodicSeq [1, 0] (n + 1) := by
  have hne : ([1, 0] : List ℕ) ≠ [] := by simp
  induction n with
  | zero => simp [hj1, periodicSeq_of_pos hne]
  | succ n ih =>
    rw [periodicSeq_succ_mod hne (n + 1)]; rw [periodicSeq_succ_mod hne n] at ih
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;>
      simp only [hm, List.length_cons, List.length_nil, Nat.zero_add, List.getElem_cons_zero,
        List.getElem_cons_succ] at ih <;> have h1 := (hfib (j + (n + 1))).1
    · have h := (hfib (j + n)).2; rw [show j + n + 1 = j + (n + 1) by omega, ih] at h
      simp [show (n + 1) % 2 = 1 by omega, show μ (j + (n + 1)) = 0 by omega]
    · have h := hno (j + n) (by omega); rw [show j + n + 1 = j + (n + 1) by omega, ih] at h
      simp [show (n + 1) % 2 = 0 by omega, show μ (j + (n + 1)) = 1 by omega]

/-- Specialization of `IsUnitIntervalRep` for the Fibonacci principal maximal block `[1, 0]`. -/
theorem isUnitIntervalRep_fib_iff (μ : ℕ → ℕ) :
    IsUnitIntervalRep [1, 0] μ ↔ (∃ i : ℕ, 0 < μ i) ∧
      (∀ k : ℕ, μ k ≤ 1 ∧ ¬ (μ k = 1 ∧ μ (k + 1) = 1)) ∧
      (∀ j : ℕ, ∃ k ≥ j, μ k = 0 ∧ μ (k + 1) = 0) := by
  have hL : IsPrincipalBlock [1, 0] := by simp [isPrincipalBlock_def]
  have hne : ([1, 0] : List ℕ) ≠ [] := by simp
  rw [isUnitIntervalRep_iff, and_iff_right hL, isGenZeckendorfCirc_seqPrefix_fib_iff]
  refine ⟨fun ⟨hex, hfib, hnotail⟩ ↦ ⟨hex, hfib, fun j ↦ ?_⟩,
      fun ⟨hex, hfib, hzz⟩ ↦ ⟨hex, hfib, fun j ↦ ?_⟩⟩
  · by_contra hno; push Not at hno
    have hno' : ∀ k ≥ j, ¬ (μ k = 0 ∧ μ (k + 1) = 0) := fun k hk h ↦ hno k hk h.1 h.2
    rcases Nat.eq_zero_or_pos (μ j) with hj0 | hj1
    · exact (hnotail (j + 1)).elim fun n hn ↦ hn (fib_periodic_tail_of_no_zero_zero hfib
        (by have := hno j le_rfl hj0; have := (hfib (j + 1)).1; omega)
        (fun k hk ↦ hno' k (by omega)) n)
    · exact (hnotail j).elim fun n hn ↦
        hn (fib_periodic_tail_of_no_zero_zero hfib (by have := (hfib j).1; omega) hno' n)
  · obtain ⟨k, hkj, hk0, hk1⟩ := hzz j
    rcases Nat.mod_two_eq_zero_or_one (k - j) with hm | hm
    · exact ⟨k - j, by rw [show j + (k - j) = k by omega, periodicSeq_succ_mod hne]; simp [hm, hk0]⟩
    · exact ⟨k - j + 1, by
        rw [show j + (k - j + 1) = k + 1 by omega, periodicSeq_succ_mod hne]
        simp [show (k - j + 1) % 2 = 0 by omega, hk1]⟩

/-! ### 2. Inverse-power evaluation, tail bounds, and prefix order -/

/-- Infinite inverse-power series `evalInvPower L μ = ∑' k, (μ k : ℝ) * (dominantZero L)⁻¹ ^ k`
($\mu \cdot \widehat{H}$). -/
noncomputable def evalInvPower (L : List ℕ) (μ : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (μ k : ℝ) * (dominantZero L)⁻¹ ^ k

theorem evalInvPower_def (L : List ℕ) (μ : ℕ → ℕ) :
    evalInvPower L μ = ∑' k : ℕ, (μ k : ℝ) * (dominantZero L)⁻¹ ^ k := by rfl

/-- Bounded digit sequences have summable `invPowerSeq L` weighted series. -/
theorem summable_evalInvPower_of_bdd {L : List ℕ} (hL : IsPrincipalBlock L) {μ : ℕ → ℕ}
    (hM : ∃ M : ℕ, ∀ k : ℕ, μ k ≤ M) :
    Summable fun k : ℕ ↦ (μ k : ℝ) * (dominantZero L)⁻¹ ^ k := by
  obtain ⟨M, hM⟩ := hM; have hθ := inv_pos.mpr (dominantZero_pos hL)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM k)) (by positivity))
    ((summable_geometric_of_lt_one hθ.le (inv_lt_one_of_one_lt₀ (one_lt_dominantZero hL))).mul_left
      (M : ℝ))

/-- Every sequence bounded by `L.max` has summable `evalInvPower L` series. -/
theorem summable_evalInvPower {L : List ℕ} {μ : ℕ → ℕ}
    (hμ : ∀ s : ℕ, IsGenZeckendorfCirc L (seqPrefix μ s)) :
    Summable fun k : ℕ ↦ (μ k : ℝ) * (dominantZero L)⁻¹ ^ k :=
  summable_evalInvPower_of_bdd (hμ 0).isPrincipalBlock ⟨L.foldr max 0, fun k ↦ by
    simpa using (hμ (k + 1)).getElem_le (i := k) (by simp)⟩

/-- Every unit-interval representation has a summable `evalInvPower L` series. -/
theorem IsUnitIntervalRep.summable {L : List ℕ} {μ : ℕ → ℕ} (hμ : IsUnitIntervalRep L μ) :
    Summable fun k : ℕ ↦ (μ k : ℝ) * (dominantZero L)⁻¹ ^ k := summable_evalInvPower hμ.2.2.1

/-- `evalInvPower L μ` is nonnegative. -/
theorem evalInvPower_nonneg (L : List ℕ) (μ : ℕ → ℕ) : 0 ≤ evalInvPower L μ :=
  tsum_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (by
    by_cases hL : IsPrincipalBlock L
    · exact (dominantZero_pos hL).le
    · rw [dominantZero_of_not_isPrincipalBlock hL])) _)

/-- Every unit-interval representation has strictly positive `evalInvPower L μ`. -/
theorem evalInvPower_pos_of_isUnitIntervalRep {L : List ℕ} {μ : ℕ → ℕ}
    (hμ : IsUnitIntervalRep L μ) : 0 < evalInvPower L μ := by
  obtain ⟨i, hi⟩ := hμ.2.1; have hψ := dominantZero_pos hμ.isPrincipalBlock
  exact (mul_pos (Nat.cast_pos.mpr hi) (pow_pos (inv_pos.mpr hψ) i)).trans_le
    (hμ.summable.le_tsum i fun _ _ ↦ by positivity)

/-- Finite partial sum formula for `dotList (seqPrefix μ s) (invPowerSeq L)`. -/
theorem dotList_seqPrefix_invPowerSeq (L : List ℕ) (μ : ℕ → ℕ) (s : ℕ) :
    dotList (seqPrefix μ s) (invPowerSeq L) =
      ∑ k ∈ Finset.range s, (μ k : ℝ) * (dominantZero L)⁻¹ ^ k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [seqPrefix_succ, dotList_concat, length_seqPrefix, invPowerSeq_add_one, ih,
      Finset.sum_range_succ]

/-- Splits `evalInvPower L μ` into a length-`s` finite dot product plus tail series. -/
theorem evalInvPower_eq_dotList_add_tsum {L : List ℕ} {μ : ℕ → ℕ} (s : ℕ)
    (hμ : ∀ t : ℕ, IsGenZeckendorfCirc L (seqPrefix μ t)) :
    evalInvPower L μ = dotList (seqPrefix μ s) (invPowerSeq L) +
      (dominantZero L)⁻¹ ^ s * evalInvPower L (fun k ↦ μ (s + k)) := by
  rw [evalInvPower_def, ← (summable_evalInvPower hμ).sum_add_tsum_nat_add s,
    dotList_seqPrefix_invPowerSeq, evalInvPower_def, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k ↦ ?_; rw [pow_add, add_comm k s]; ring

private lemma dotList_shift_invPowerSeq (L : List ℕ) (t : List ℕ) (k : ℕ) :
    dotList t (fun m ↦ invPowerSeq L (m + k)) =
      (dominantZero L)⁻¹ ^ k * dotList t (invPowerSeq L) := by
  simp only [dotList_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [invPowerSeq_def, invPowerSeq_def,
    show (i : ℕ) + 1 + k - 1 = k + ((i : ℕ) + 1 - 1) by omega, pow_add]; ring

private lemma rightPerronVec_eq_step {L : List ℕ} (hL : IsPrincipalBlock L) (u : Fin L.length) :
    rightPerronVec L u = (L[u] : ℝ) * (dominantZero L)⁻¹ + (dominantZero L)⁻¹ *
      rightPerronVec L ⟨((u : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩ := by
  have hψ := dominantZero_pos hL
  have hmv := congrFun (transitionMatrix_mulVec_rightPerronVec hL) u
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
  simp_rw [transitionMatrix_apply, add_mul, Finset.sum_add_distrib] at hmv
  rw [Finset.sum_eq_single ⟨0, hL.pos_length⟩ (fun w _ hw ↦ by
    simp [show (w : ℕ) ≠ 0 from fun h ↦ hw (Fin.ext h)]) (by simp)] at hmv
  simp only [↓reduceIte, rightPerronVec_zero hL, mul_one] at hmv
  have hstep : (L[u] : ℝ) +
      rightPerronVec L ⟨((u : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩ =
      dominantZero L * rightPerronVec L u := by
    by_cases hlast : (u : ℕ) + 1 = L.length
    · have h1 : ∑ w : Fin L.length, (if (u : ℕ) + 1 = (w : ℕ) then (1 : ℝ) else 0) *
          rightPerronVec L w = 0 := Finset.sum_eq_zero fun w _ ↦ by
        simp [show (u : ℕ) + 1 ≠ (w : ℕ) by have := w.isLt; omega]
      rw [h1, add_zero] at hmv
      simp only [hlast, ↓reduceIte, Nat.mod_self, rightPerronVec_zero hL] at hmv ⊢; linarith
    · have hu' : (u : ℕ) + 1 < L.length := by have := u.isLt; omega
      have h1 : ∑ w : Fin L.length, (if (u : ℕ) + 1 = (w : ℕ) then (1 : ℝ) else 0) *
          rightPerronVec L w = rightPerronVec L ⟨(u : ℕ) + 1, hu'⟩ := by
        rw [Finset.sum_eq_single ⟨(u : ℕ) + 1, hu'⟩ (fun w _ hw ↦ by
          simp [show (u : ℕ) + 1 ≠ (w : ℕ) from fun h ↦ hw (Fin.ext h.symm)]) (by simp)]; simp
      rw [h1] at hmv; simp only [hlast, ↓reduceIte, Nat.mod_eq_of_lt hu'] at hmv ⊢; exact hmv
  have h := congrArg ((dominantZero L)⁻¹ * ·) hstep.symm
  rw [← mul_assoc, inv_mul_cancel₀ hψ.ne', one_mul, mul_add] at h; simpa [mul_comm] using h

/-- Automaton path inequality: for `runGenZeck L u ε = some u'`,
`θ * dotList ε (invPowerSeq L) + θ ^ ε.length * rightPerronVec L u' ≤ rightPerronVec L u`. -/
theorem dotList_invPowerSeq_le_rightPerronVec {L : List ℕ} (hL : IsPrincipalBlock L)
    {u u' : Fin L.length} {ε : List ℕ} (hrun : runGenZeck L u ε = some u') :
    (dominantZero L)⁻¹ * dotList ε (invPowerSeq L) +
        (dominantZero L)⁻¹ ^ ε.length * rightPerronVec L u' ≤ rightPerronVec L u := by
  have hθ := inv_pos.mpr (dominantZero_pos hL)
  induction ε generalizing u with
  | nil => simp only [runGenZeck_nil, Option.some.injEq] at hrun; subst hrun; simp
  | cons d t ih =>
    rw [runGenZeck_cons] at hrun
    cases hst : genZeckStep L u d with
    | none => simp [hst] at hrun
    | some w =>
      rw [hst, Option.bind_some] at hrun; have hih := ih hrun
      have hdot := dotList_shift_invPowerSeq L t 1; simp only [pow_one] at hdot
      rw [dotList_cons, invPowerSeq_one, mul_one, hdot, mul_add, ← mul_assoc _ _ (dotList _ _),
        List.length_cons, pow_succ, mul_assoc ((dominantZero L)⁻¹)]
      have hstep : (dominantZero L)⁻¹ * ((d : ℝ) + rightPerronVec L w) ≤ rightPerronVec L u := by
        rw [genZeckStep_apply] at hst; split_ifs at hst with hlt heq <;> cases hst
        · rw [rightPerronVec_zero hL, mul_add, mul_comm ((dominantZero L)⁻¹) (d : ℝ)]
          have := mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : (d : ℝ) + 1 ≤ L[u]) hθ.le
          have := mul_pos hθ
            (rightPerronVec_pos hL ⟨((u : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩)
          linarith [rightPerronVec_eq_step hL u]
        · rw [heq, mul_add, mul_comm ((dominantZero L)⁻¹) (L[u] : ℝ), ← rightPerronVec_eq_step hL u]
      nlinarith

/-- Every finite tuple `ε ∈ ℋ°` satisfies `dotList ε (invPowerSeq L) < dominantZero L`. -/
theorem dotList_lt_dominantZero_of_isGenZeckendorfCirc {L ε : List ℕ}
    (hε : IsGenZeckendorfCirc L ε) : dotList ε (invPowerSeq L) < dominantZero L := by
  have hL := hε.isPrincipalBlock; have hrun := (isGenZeckendorfCirc_iff_runGenZeck hL ε).mp hε
  cases hu' : runGenZeck L ⟨0, hL.pos_length⟩ ε with
  | none => simp [hu'] at hrun
  | some u' =>
    have hle := dotList_invPowerSeq_le_rightPerronVec hL hu'; rw [rightPerronVec_zero hL] at hle
    have := mul_pos (pow_pos (inv_pos.mpr (dominantZero_pos hL)) ε.length)
      (rightPerronVec_pos hL u')
    have hm := mul_lt_mul_of_pos_left
      (show (dominantZero L)⁻¹ * dotList ε (invPowerSeq L) < 1 by linarith) (dominantZero_pos hL)
    rwa [← mul_assoc, mul_inv_cancel₀ (dominantZero_pos hL).ne', one_mul, mul_one] at hm

private lemma evalInvPower_le_dominantZero {L : List ℕ} {μ : ℕ → ℕ}
    (hμ : ∀ s : ℕ, IsGenZeckendorfCirc L (seqPrefix μ s)) : evalInvPower L μ ≤ dominantZero L := by
  have htend : Tendsto (fun m ↦ dotList (seqPrefix μ m) (invPowerSeq L)) atTop
      (𝓝 (evalInvPower L μ)) := by
    simp_rw [dotList_seqPrefix_invPowerSeq]; exact (summable_evalInvPower hμ).hasSum.tendsto_sum_nat
  exact le_of_tendsto htend
    (Eventually.of_forall fun m ↦ (dotList_lt_dominantZero_of_isGenZeckendorfCirc (hμ m)).le)

private lemma isGenZeckendorfCirc_tail_of_runGenZeck_zero {L : List ℕ} (hL : IsPrincipalBlock L)
    {μ : ℕ → ℕ} (hμ : ∀ t : ℕ, IsGenZeckendorfCirc L (seqPrefix μ t)) {s : ℕ}
    (h0 : runGenZeck L ⟨0, hL.pos_length⟩ (seqPrefix μ s) = some ⟨0, hL.pos_length⟩) :
    ∀ t : ℕ, IsGenZeckendorfCirc L (seqPrefix (fun k ↦ μ (s + k)) t) := fun t ↦ by
  have hrun := (isGenZeckendorfCirc_iff_runGenZeck hL _).mp (hμ (s + t))
  rw [seqPrefix_add, runGenZeck_append, h0, Option.bind_some] at hrun
  exact (isGenZeckendorfCirc_iff_runGenZeck hL _).mpr hrun

private lemma tail_eq_periodic_of_runGenZeck_eq {L : List ℕ} (hL : IsPrincipalBlock L)
    {μ : ℕ → ℕ} (hμ : ∀ s : ℕ, IsGenZeckendorfCirc L (seqPrefix μ s))
    (hne : ∃ n : ℕ, μ n ≠ periodicSeq L (n + 1)) :
    ∃ n₀ : ℕ, seqPrefix μ n₀ = truncList (periodicSeq L) n₀ ∧ μ n₀ < periodicSeq L (n₀ + 1) := by
  have hLne := List.length_pos_iff.mp hL.pos_length
  let n₀ := Nat.find hne; have hn₀ : μ n₀ ≠ periodicSeq L (n₀ + 1) := Nat.find_spec hne
  have htrunc : seqPrefix μ n₀ = truncList (periodicSeq L) n₀ :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [length_seqPrefix] at hi
      rw [getElem_seqPrefix, getElem_truncList]; simpa using Nat.find_min hne hi
  have hrun := (isGenZeckendorfCirc_iff_runGenZeck hL _).mp (hμ (n₀ + 1))
  rw [seqPrefix_succ, runGenZeck_append, htrunc, runGenZeck_truncList_periodic L hL.pos_length,
    Option.bind_some] at hrun
  have hle := (runGenZeck_cons_isSome hrun).1; simp only [Fin.getElem_fin] at hle
  have hmod : μ n₀ ≠ L[n₀ % L.length]'(Nat.mod_lt _ hL.pos_length) := by
    simpa [periodicSeq_succ_mod hLne n₀] using hn₀
  exact ⟨n₀, htrunc, by rw [periodicSeq_succ_mod hLne n₀]; omega⟩

/-- If every prefix `seqPrefix μ s` is in `ℋ°` and `μ` differs from `Θ` at some index, then
`evalInvPower L μ < dominantZero L`. -/
theorem evalInvPower_lt_dominantZero {L : List ℕ} {μ : ℕ → ℕ}
    (hμ : ∀ s : ℕ, IsGenZeckendorfCirc L (seqPrefix μ s))
    (hne : ∃ n : ℕ, μ n ≠ periodicSeq L (n + 1)) : evalInvPower L μ < dominantZero L := by
  have hL := (hμ 0).isPrincipalBlock; have hLne := List.length_pos_iff.mp hL.pos_length
  have hψ := dominantZero_pos hL; have hθ := inv_pos.mpr hψ
  obtain ⟨n₀, htrunc, hlt⟩ := tail_eq_periodic_of_runGenZeck_eq hL hμ hne
  let u₀ : Fin L.length := ⟨n₀ % L.length, Nat.mod_lt _ hL.pos_length⟩
  let u₁ : Fin L.length := ⟨((u₀ : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩
  have hrun₀ : runGenZeck L ⟨0, hL.pos_length⟩ (seqPrefix μ n₀) = some u₀ := by
    rw [htrunc, runGenZeck_truncList_periodic L hL.pos_length]
  have hlt' : μ n₀ < L[u₀] := by simpa [u₀, periodicSeq_succ_mod hLne n₀] using hlt
  have hrun₁ : runGenZeck L ⟨0, hL.pos_length⟩ (seqPrefix μ (n₀ + 1)) =
      some ⟨0, hL.pos_length⟩ := by
    rw [seqPrefix_succ, runGenZeck_append, hrun₀, Option.bind_some, runGenZeck_cons,
      genZeckStep_apply]; simp only [Fin.getElem_fin] at hlt' ⊢; simp [hlt']
  have htail_le : (dominantZero L)⁻¹ * evalInvPower L (fun k ↦ μ (n₀ + 1 + k)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (evalInvPower_le_dominantZero
      (isGenZeckendorfCirc_tail_of_runGenZeck_zero hL hμ hrun₁)) hθ.le
    rwa [inv_mul_cancel₀ hψ.ne'] at this
  have hle₀ := dotList_invPowerSeq_le_rightPerronVec hL hrun₀
  rw [rightPerronVec_zero hL, length_seqPrefix] at hle₀
  have heq := evalInvPower_eq_dotList_add_tsum (n₀ + 1) hμ
  rw [seqPrefix_succ, dotList_concat, length_seqPrefix, invPowerSeq_add_one] at heq
  set ψ := dominantZero L; set θ := ψ⁻¹
  have h1 : θ * evalInvPower L μ ≤ θ * dotList (seqPrefix μ n₀) (invPowerSeq L) +
      θ ^ n₀ * (θ * ((μ n₀ : ℝ) + 1)) := by
    have hm := mul_le_mul_of_nonneg_left htail_le (pow_pos hθ (n₀ + 1)).le
    calc θ * evalInvPower L μ
        = θ * dotList (seqPrefix μ n₀) (invPowerSeq L) + θ ^ n₀ * (θ * (μ n₀ : ℝ)) +
            θ ^ (n₀ + 1) * (θ * evalInvPower L fun k ↦ μ (n₀ + 1 + k)) := by rw [heq]; ring
      _ ≤ θ * dotList (seqPrefix μ n₀) (invPowerSeq L) + θ ^ n₀ * (θ * (μ n₀ : ℝ)) +
            θ ^ (n₀ + 1) * 1 := by linarith
      _ = θ * dotList (seqPrefix μ n₀) (invPowerSeq L) + θ ^ n₀ * (θ * ((μ n₀ : ℝ) + 1)) := by
            rw [pow_succ]; ring
  have hgap : θ * ((μ n₀ : ℝ) + 1) ≤ rightPerronVec L u₀ - θ * rightPerronVec L u₁ := by
    linarith [mul_le_mul_of_nonneg_left (by exact_mod_cast hlt' : (μ n₀ : ℝ) + 1 ≤ L[u₀]) hθ.le,
      rightPerronVec_eq_step hL u₀]
  have hlt1 : θ * evalInvPower L μ < 1 := by
    have hδ := mul_pos (pow_pos hθ (n₀ + 1)) (rightPerronVec_pos hL u₁)
    have hm := mul_le_mul_of_nonneg_left hgap (pow_pos hθ n₀).le
    rw [mul_sub, show θ ^ n₀ * (θ * rightPerronVec L u₁) =
      θ ^ (n₀ + 1) * rightPerronVec L u₁ by rw [pow_succ]; ring] at hm
    linarith
  have hm := mul_lt_mul_of_pos_left hlt1 hψ
  rwa [← mul_assoc, mul_inv_cancel₀ hψ.ne', one_mul, mul_one] at hm

/-- For `1 ≤ s`, if `μ` and its shifted tail from `s` are both admissible in `ℋ°` and the tail
does not equal `Θ`, then the remainder after `s` terms is `< (dominantZero L)⁻¹ ^ (s - 1)`. -/
theorem evalInvPower_sub_dotList_lt {L : List ℕ} {μ : ℕ → ℕ} {s : ℕ} (hs : 1 ≤ s)
    (hμ : ∀ t : ℕ, IsGenZeckendorfCirc L (seqPrefix μ t))
    (htail : ∀ t : ℕ, IsGenZeckendorfCirc L (seqPrefix (fun k ↦ μ (s + k)) t))
    (hne : ∃ n : ℕ, μ (s + n) ≠ periodicSeq L (n + 1)) :
    evalInvPower L μ - dotList (seqPrefix μ s) (invPowerSeq L) < (dominantZero L)⁻¹ ^ (s - 1) := by
  have hψ := dominantZero_pos (hμ 0).isPrincipalBlock
  rw [evalInvPower_eq_dotList_add_tsum s hμ, add_sub_cancel_left]
  have hm := mul_lt_mul_of_pos_left (evalInvPower_lt_dominantZero htail hne)
    (pow_pos (inv_pos.mpr hψ) s)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  simpa only [Nat.add_sub_cancel, pow_succ, mul_assoc, inv_mul_cancel₀ hψ.ne', mul_one] using hm

private lemma exists_first_lt_of_lex_same_length {ε₁ ε₂ : List ℕ}
    (hlen : ε₁.length = ε₂.length) (hlex : List.Lex (· < ·) ε₁ ε₂) :
    ∃ j : ℕ, ∃ _ : j < ε₁.length, ∃ _ : j < ε₂.length,
      ε₁.take j = ε₂.take j ∧ ε₁[j] < ε₂[j] := by
  induction ε₁ generalizing ε₂ with
  | nil => cases hlex; simp at hlen
  | cons _ _ ih =>
    cases ε₂ with
    | nil => simp at hlen
    | cons _ _ =>
      cases hlex with
      | rel hab => exact ⟨0, by simp, by simp, rfl, hab⟩
      | cons htail =>
        obtain ⟨j, hj₁, hj₂, htake, hlt⟩ := ih (by simpa using hlen) htail
        exact ⟨j + 1, by simp; omega, by simp; omega, by simp [htake], by simpa using hlt⟩

private lemma dotList_lt_of_lex {L ε₁ ε₂ : List ℕ}
    (h₁ : IsGenZeckendorfCirc L ε₁) (h₂ : IsGenZeckendorfCirc L ε₂)
    (hlen : ε₁.length = ε₂.length) (hlex : List.Lex (· < ·) ε₁ ε₂) :
    dotList ε₁ (invPowerSeq L) < dotList ε₂ (invPowerSeq L) := by
  have hL := h₁.isPrincipalBlock; have hψ := dominantZero_pos hL; have hθ := inv_pos.mpr hψ
  obtain ⟨j, hj₁, hj₂, htake, hlt⟩ := exists_first_lt_of_lex_same_length hlen hlex
  have hsp₁ : ε₁ = ε₁.take j ++ (ε₁[j] :: ε₁.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j ε₁, List.drop_eq_getElem_cons hj₁]
  have hsp₂ : ε₂ = ε₂.take j ++ (ε₂[j] :: ε₂.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j ε₂, List.drop_eq_getElem_cons hj₂]
  have hr₁ := (isGenZeckendorfCirc_iff_runGenZeck hL ε₁).mp h₁
  have hr₂ := (isGenZeckendorfCirc_iff_runGenZeck hL ε₂).mp h₂
  rw [hsp₁, runGenZeck_append] at hr₁; rw [hsp₂, runGenZeck_append, ← htake] at hr₂
  cases hpre : runGenZeck L ⟨0, hL.pos_length⟩ (ε₁.take j) with
  | none => simp [hpre] at hr₁
  | some u =>
    rw [hpre, Option.bind_some] at hr₁ hr₂
    have hdrop := dotList_lt_dominantZero_of_isGenZeckendorfCirc
      ((isGenZeckendorfCirc_iff_runGenZeck hL _).mpr
        ((runGenZeck_cons_isSome hr₁).2 (lt_of_lt_of_le hlt (runGenZeck_cons_isSome hr₂).1)))
    nth_rw 1 [hsp₁]; nth_rw 1 [hsp₂]
    rw [dotList_append, dotList_append, List.length_take_of_le hj₁.le,
      List.length_take_of_le hj₂.le, htake, dotList_cons, dotList_cons,
      show (fun k ↦ invPowerSeq L (k + 1 + j)) = (fun k ↦ invPowerSeq L (k + (j + 1))) from
        funext fun k ↦ congrArg (invPowerSeq L) (by omega),
      dotList_shift_invPowerSeq, dotList_shift_invPowerSeq, show 1 + j = j + 1 by omega,
      invPowerSeq_add_one]
    have h1 : (dominantZero L)⁻¹ ^ (j + 1) * dotList (ε₁.drop (j + 1)) (invPowerSeq L) <
        (dominantZero L)⁻¹ ^ j := by
      simpa only [pow_succ, mul_assoc, inv_mul_cancel₀ hψ.ne', mul_one] using
        mul_lt_mul_of_pos_left hdrop (pow_pos hθ (j + 1))
    have h2 : (ε₁[j] : ℝ) + 1 ≤ ε₂[j] := by exact_mod_cast hlt
    have hnn : 0 ≤ (dominantZero L)⁻¹ ^ (j + 1) *
        dotList (ε₂.drop (j + 1)) (invPowerSeq L) := by
      refine mul_nonneg (pow_nonneg hθ.le _) ?_
      rw [dotList_def]
      exact Finset.sum_nonneg fun _ _ ↦ by rw [invPowerSeq_def]; positivity
    nlinarith [pow_pos hθ j]

/-- On equal-length prefixes in `ℋ°`, `dotList · (invPowerSeq L)` preserves and reflects the
lexicographical order. -/
theorem dotList_seqPrefix_lt_iff_lex {L : List ℕ} {μ τ : ℕ → ℕ} {s : ℕ}
    (hμ : IsGenZeckendorfCirc L (seqPrefix μ s)) (hτ : IsGenZeckendorfCirc L (seqPrefix τ s)) :
    dotList (seqPrefix μ s) (invPowerSeq L) < dotList (seqPrefix τ s) (invPowerSeq L) ↔
      List.Lex (· < ·) (seqPrefix μ s) (seqPrefix τ s) := by
  refine ⟨fun hlt ↦ ?_, dotList_lt_of_lex hμ hτ (by simp)⟩
  rcases lt_trichotomy (seqPrefix μ s) (seqPrefix τ s) with h | h | h
  · exact h
  · rw [h] at hlt; exact False.elim (lt_irrefl _ hlt)
  · exact False.elim (lt_asymm hlt (dotList_lt_of_lex hτ hμ (by simp) h))

/-- Strict prefix order equivalence for finite dot products. -/
theorem dotList_seqPrefix_lt_iff {L : List ℕ} {μ τ : ℕ → ℕ} {s : ℕ}
    (hμ : IsGenZeckendorfCirc L (seqPrefix μ s)) (hτ : IsGenZeckendorfCirc L (seqPrefix τ s)) :
    dotList (seqPrefix μ s) (invPowerSeq L) < dotList (seqPrefix τ s) (invPowerSeq L) ↔
      seqPrefix μ s < seqPrefix τ s := dotList_seqPrefix_lt_iff_lex hμ hτ

/-! ### 3. Greedy `(0, 1)` expansion via automaton and right Perron eigenvector -/

/-- Automaton-remainder state `(r_k, u_k)` of the greedy unit-interval expansion at step `k`. -/
noncomputable def greedyUnitIntervalState {L : List ℕ} (hL : IsPrincipalBlock L) (β : ℝ) :
    ℕ → ℝ × Fin L.length
  | 0 => (β, ⟨0, hL.pos_length⟩)
  | k + 1 =>
    let st := greedyUnitIntervalState hL β k
    let d := min (Nat.floor (dominantZero L * st.1)) L[st.2]
    (dominantZero L * st.1 - d, if d < L[st.2] then ⟨0, hL.pos_length⟩
      else ⟨((st.2 : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩)

theorem greedyUnitIntervalState_def {L : List ℕ} (hL : IsPrincipalBlock L) (β : ℝ) (k : ℕ) :
    greedyUnitIntervalState hL β k = match k with
      | 0 => (β, ⟨0, hL.pos_length⟩)
      | k' + 1 =>
        let st := greedyUnitIntervalState hL β k'
        let d := min (Nat.floor (dominantZero L * st.1)) L[st.2]
        (dominantZero L * st.1 - d, if d < L[st.2] then ⟨0, hL.pos_length⟩
          else ⟨((st.2 : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩) := by cases k <;> rfl

/-- Initial state of the greedy unit-interval expansion algorithm. -/
@[simp] theorem greedyUnitIntervalState_zero {L : List ℕ} (hL : IsPrincipalBlock L) (β : ℝ) :
    greedyUnitIntervalState hL β 0 = (β, ⟨0, hL.pos_length⟩) := by rfl

/-- Recurrence step of the greedy unit-interval expansion algorithm. -/
theorem greedyUnitIntervalState_succ {L : List ℕ} (hL : IsPrincipalBlock L) (β : ℝ) (k : ℕ) :
    greedyUnitIntervalState hL β (k + 1) =
      let st := greedyUnitIntervalState hL β k
      let d := min (Nat.floor (dominantZero L * st.1)) L[st.2]
      (dominantZero L * st.1 - d, if d < L[st.2] then ⟨0, hL.pos_length⟩
        else ⟨((st.2 : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩) := by rfl

/-- Greedy `(0, 1)` digit sequence `greedyUnitIntervalRep L β : ℕ → ℕ` (returning `0` when
`¬ IsPrincipalBlock L`). -/
noncomputable def greedyUnitIntervalRep (L : List ℕ) (β : ℝ) (k : ℕ) : ℕ :=
  if hL : IsPrincipalBlock L then
    let st := greedyUnitIntervalState hL β k; min (Nat.floor (dominantZero L * st.1)) L[st.2]
  else 0

theorem greedyUnitIntervalRep_def (L : List ℕ) (β : ℝ) (k : ℕ) :
    greedyUnitIntervalRep L β k = if hL : IsPrincipalBlock L then
      let st := greedyUnitIntervalState hL β k
      min (Nat.floor (dominantZero L * st.1)) L[st.2] else 0 := by rfl

private lemma greedyStep_mem {L : List ℕ} (hL : IsPrincipalBlock L) (st : ℝ × Fin L.length)
    (hr0 : 0 ≤ st.1) (hr_lt : st.1 < rightPerronVec L st.2) :
    let d := min (Nat.floor (dominantZero L * st.1)) L[st.2]
    0 ≤ dominantZero L * st.1 - d ∧ dominantZero L * st.1 - d < rightPerronVec L
      (if d < L[st.2] then ⟨0, hL.pos_length⟩
        else ⟨((st.2 : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩) := by
  have hψ := dominantZero_pos hL; have hr := mul_nonneg hψ.le hr0; dsimp only
  by_cases hlt : Nat.floor (dominantZero L * st.1) < L[st.2]
  · simp only [min_eq_left hlt.le, hlt, ↓reduceIte, rightPerronVec_zero hL]
    exact ⟨sub_nonneg.mpr (Nat.floor_le hr), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  · simp only [min_eq_right (not_lt.mp hlt), lt_self_iff_false, ↓reduceIte]
    have hle : (L[st.2] : ℝ) ≤ dominantZero L * st.1 := (Nat.le_floor_iff hr).mp (not_lt.mp hlt)
    have hstep : dominantZero L * rightPerronVec L st.2 = (L[st.2] : ℝ) + rightPerronVec L
        ⟨((st.2 : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩ := by
      rw [rightPerronVec_eq_step hL st.2]; field_simp [hψ.ne']
    exact ⟨sub_nonneg.mpr hle, by linarith [mul_lt_mul_of_pos_left hr_lt hψ]⟩

/-- State invariant `0 ≤ r_k < rightPerronVec L u_k` for `β ∈ [0, 1)`. -/
theorem greedyUnitIntervalState_mem {L : List ℕ} (hL : IsPrincipalBlock L) {β : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (greedyUnitIntervalState hL β k).1 ∧
      (greedyUnitIntervalState hL β k).1 < rightPerronVec L (greedyUnitIntervalState hL β k).2 := by
  induction k with
  | zero => simp [rightPerronVec_zero hL, hβ.1, hβ.2]
  | succ _ ih => exact greedyStep_mem hL _ ih.1 ih.2

/-- Partial-sum remainder identity `β = ∑_{k < m} μ_k θ^{k+1} + θ^m r_m`. -/
theorem greedyUnitIntervalRep_sum_add_rem {L : List ℕ} (hL : IsPrincipalBlock L) (β : ℝ) (m : ℕ) :
    β = (∑ k ∈ Finset.range m, (greedyUnitIntervalRep L β k : ℝ) * (dominantZero L)⁻¹ ^ (k + 1)) +
      (dominantZero L)⁻¹ ^ m * (greedyUnitIntervalState hL β m).1 := by
  have hψ := (dominantZero_pos hL).ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, greedyUnitIntervalState_succ, greedyUnitIntervalRep_def]
    simp only [hL, ↓reduceDIte]
    set st := greedyUnitIntervalState hL β m; set d := min ⌊dominantZero L * st.1⌋₊ L[st.2]
    have heq : (dominantZero L)⁻¹ ^ m * st.1 = (d : ℝ) * (dominantZero L)⁻¹ ^ (m + 1) +
        (dominantZero L)⁻¹ ^ (m + 1) * (dominantZero L * st.1 - d) := by
      rw [pow_succ']; field_simp [hψ]; ring
    linarith

/-- Automaton tracking for prefixes of `greedyUnitIntervalRep L β`. -/
theorem runGenZeck_seqPrefix_greedyUnitIntervalRep {L : List ℕ} (hL : IsPrincipalBlock L)
    (β : ℝ) (k : ℕ) :
    runGenZeck L ⟨0, hL.pos_length⟩ (seqPrefix (greedyUnitIntervalRep L β) k) =
      some (greedyUnitIntervalState hL β k).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seqPrefix_succ, runGenZeck_append, ih, Option.bind_some, runGenZeck_cons,
      genZeckStep_apply, greedyUnitIntervalState_succ, greedyUnitIntervalRep_def]
    simp only [hL, ↓reduceDIte, runGenZeck_nil, Fin.getElem_fin]
    have _hle : min (Nat.floor (dominantZero L * (greedyUnitIntervalState hL β k).1))
        L[(greedyUnitIntervalState hL β k).2] ≤ L[(greedyUnitIntervalState hL β k).2] :=
      Nat.min_le_right _ _
    split_ifs <;> [rfl; rfl; omega]

/-- Series convergence `(dominantZero L)⁻¹ * evalInvPower L (greedyUnitIntervalRep L β) = β`
for `β ∈ [0, 1)`. -/
theorem invPower_mul_evalInvPower_greedyUnitIntervalRep {L : List ℕ} (hL : IsPrincipalBlock L)
    {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    (dominantZero L)⁻¹ * evalInvPower L (greedyUnitIntervalRep L β) = β := by
  have hθ := inv_pos.mpr (dominantZero_pos hL)
  have hcirc : ∀ s, IsGenZeckendorfCirc L (seqPrefix (greedyUnitIntervalRep L β) s) := fun s ↦
    (isGenZeckendorfCirc_iff_runGenZeck hL _).mpr
      (by rw [runGenZeck_seqPrefix_greedyUnitIntervalRep hL β s]; rfl)
  have htend_sum : Tendsto (fun m ↦ ∑ k ∈ Finset.range m,
      (greedyUnitIntervalRep L β k : ℝ) * (dominantZero L)⁻¹ ^ (k + 1))
      atTop (𝓝 ((dominantZero L)⁻¹ * evalInvPower L (greedyUnitIntervalRep L β))) := by
    rw [evalInvPower_def]
    convert (summable_evalInvPower hcirc).hasSum.tendsto_sum_nat.const_mul (dominantZero L)⁻¹
      using 2
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hL.pos_length⟩, Finset.mem_univ _⟩ (rightPerronVec L)
  have htend_rem : Tendsto
      (fun m ↦ (dominantZero L)⁻¹ ^ m * (greedyUnitIntervalState hL β m).1) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ mul_nonneg (pow_nonneg hθ.le _) (greedyUnitIntervalState_mem hL hβ m).1)
      (fun m ↦ mul_le_mul_of_nonneg_left ((greedyUnitIntervalState_mem hL hβ m).2.le.trans
        (Finset.le_sup' (rightPerronVec L) (Finset.mem_univ _))) (pow_nonneg hθ.le _))
      (by simpa [mul_comm M] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le
        (inv_lt_one_of_one_lt₀ (one_lt_dominantZero hL))).const_mul M)
  have htend_add := ((tendsto_const_nhds (x := β)).sub htend_rem).congr fun m ↦
    (eq_sub_of_add_eq (greedyUnitIntervalRep_sum_add_rem hL β m).symm).symm
  rw [sub_zero] at htend_add; exact tendsto_nhds_unique htend_sum htend_add

private lemma tsum_periodicSeq_eq_rightPerronVec {L : List ℕ} (hL : IsPrincipalBlock L)
    (u : Fin L.length) :
    (∑' m : ℕ, (periodicSeq L ((u : ℕ) + m + 1) : ℝ) * (dominantZero L)⁻¹ ^ (m + 1)) =
      rightPerronVec L u := by
  have hLne := List.length_pos_iff.mp hL.pos_length; have hθ := inv_pos.mpr (dominantZero_pos hL)
  let f : Fin L.length → ℝ := fun v ↦
    ∑' m : ℕ, (periodicSeq L ((v : ℕ) + m + 1) : ℝ) * (dominantZero L)⁻¹ ^ (m + 1)
  have hf_step : ∀ v, f v = (L[v] : ℝ) * (dominantZero L)⁻¹ +
      (dominantZero L)⁻¹ * f ⟨((v : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩ := fun v ↦ by
    have hs := (summable_evalInvPower_of_bdd hL (μ := fun m ↦ periodicSeq L ((v : ℕ) + m + 1))
      ⟨L.foldr max 0, fun m ↦ periodicSeq_le_max hLne _⟩).mul_left (dominantZero L)⁻¹
    have hs' : Summable fun m : ℕ ↦
        (periodicSeq L ((v : ℕ) + m + 1) : ℝ) * (dominantZero L)⁻¹ ^ (m + 1) := by
      convert hs using 1; ext m; rw [pow_succ']; ring
    dsimp only [f]; rw [hs'.tsum_eq_zero_add, ← tsum_mul_left]
    have h0 : periodicSeq L ((v : ℕ) + 0 + 1) = L[v] := by
      rw [add_zero, periodicSeq_succ_mod hLne]; congr 1; exact Nat.mod_eq_of_lt v.isLt
    rw [h0, zero_add, pow_one]; congr 1; refine tsum_congr fun m ↦ ?_
    rw [periodicSeq_succ_mod hLne, periodicSeq_succ_mod hLne, pow_succ']
    have hm : ((v : ℕ) + (m + 1)) % L.length = (((v : ℕ) + 1) % L.length + m) % L.length := by
      rw [show (v : ℕ) + (m + 1) = (v : ℕ) + 1 + m by omega, Nat.mod_add_mod]
    simp only [hm]; ring
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin L.length ↦ |f v - rightPerronVec L v|) ⟨⟨0, hL.pos_length⟩, Finset.mem_univ _⟩
  let u₁ : Fin L.length := ⟨((u₀ : ℕ) + 1) % L.length, Nat.mod_lt _ hL.pos_length⟩
  have hdiff : |f u₀ - rightPerronVec L u₀| =
      (dominantZero L)⁻¹ * |f u₁ - rightPerronVec L u₁| := by
    rw [hf_step u₀, rightPerronVec_eq_step hL u₀]; simp only [add_sub_add_left_eq_sub, ← mul_sub]
    rw [abs_mul, abs_of_pos hθ]
  have hu₀_zero : |f u₀ - rightPerronVec L u₀| = 0 := by
    have := hu₀ u₁ (Finset.mem_univ _); have := inv_lt_one_of_one_lt₀ (one_lt_dominantZero hL)
    nlinarith [abs_nonneg (f u₁ - rightPerronVec L u₁)]
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm ((hu₀ u (Finset.mem_univ _)).trans_eq hu₀_zero) (abs_nonneg _)))

/-- For `β ∈ (0, 1)`, `greedyUnitIntervalRep L β` belongs to `ℋ*`. -/
theorem isUnitIntervalRep_greedyUnitIntervalRep {L : List ℕ} (hL : IsPrincipalBlock L)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : IsUnitIntervalRep L (greedyUnitIntervalRep L β) := by
  have hβ_Ico : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ.1.le, hβ.2⟩
  have hcirc : ∀ s, IsGenZeckendorfCirc L (seqPrefix (greedyUnitIntervalRep L β) s) := fun s ↦
    (isGenZeckendorfCirc_iff_runGenZeck hL _).mpr
      (by rw [runGenZeck_seqPrefix_greedyUnitIntervalRep hL β s]; rfl)
  have hpos : ∃ i : ℕ, 0 < greedyUnitIntervalRep L β i := by
    by_contra h0; push Not at h0
    have hmul := invPower_mul_evalInvPower_greedyUnitIntervalRep hL hβ_Ico
    simp [evalInvPower_def, fun k ↦ Nat.eq_zero_of_le_zero (h0 k)] at hmul; linarith [hβ.1]
  refine ⟨hL, hpos, hcirc, fun j ↦ ?_⟩
  by_contra htail; push Not at htail
  obtain ⟨u_max, _, hu_max⟩ := Finset.exists_max_image Finset.univ (rightPerronVec L)
    ⟨⟨0, hL.pos_length⟩, Finset.mem_univ _⟩
  let k := j + (u_max : ℕ)
  have heq_rem : (greedyUnitIntervalState hL β k).1 =
      (dominantZero L)⁻¹ * evalInvPower L (fun m ↦ greedyUnitIntervalRep L β (k + m)) := by
    have hsplit := congrArg ((dominantZero L)⁻¹ * ·) (evalInvPower_eq_dotList_add_tsum k hcirc)
    rw [invPower_mul_evalInvPower_greedyUnitIntervalRep hL hβ_Ico, mul_add,
      dotList_seqPrefix_invPowerSeq, Finset.mul_sum] at hsplit
    have hsum_k : ∑ i ∈ Finset.range k, (dominantZero L)⁻¹ *
        ((greedyUnitIntervalRep L β i : ℝ) * (dominantZero L)⁻¹ ^ i) = ∑ i ∈ Finset.range k,
        (greedyUnitIntervalRep L β i : ℝ) * (dominantZero L)⁻¹ ^ (i + 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
    have hrem := greedyUnitIntervalRep_sum_add_rem hL β k; rw [hsum_k, mul_left_comm] at hsplit
    exact mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero (dominantZero_pos hL).ne')) (by linarith)
  have hper_eq : (greedyUnitIntervalState hL β k).1 = rightPerronVec L u_max := by
    rw [heq_rem, evalInvPower_def, ← tsum_mul_left, ← tsum_periodicSeq_eq_rightPerronVec hL u_max]
    exact tsum_congr fun m ↦ by
      rw [show k + m = j + ((u_max : ℕ) + m) by omega, htail ((u_max : ℕ) + m), pow_succ]; ring
  linarith [(greedyUnitIntervalState_mem hL hβ_Ico k).2,
    hu_max (greedyUnitIntervalState hL β k).2 (Finset.mem_univ _)]

/-! ### 4. Uniqueness, order theorem, and `[0, 1)` correspondence -/

private lemma append_singleton_lt_append_singleton (p : List ℕ) {a b : ℕ} (hab : a < b) :
    p ++ [a] < p ++ [b] := by
  induction p with | nil => exact List.Lex.rel hab | cons _ _ ih => exact List.Lex.cons ih

private lemma seqPrefix_lt_of_ne {μ τ : ℕ → ℕ} (hne : μ ≠ τ) :
    ∃ s : ℕ, seqPrefix μ s < seqPrefix τ s ∨ seqPrefix τ s < seqPrefix μ s := by
  have hex : ∃ k, μ k ≠ τ k := by by_contra h0; push Not at h0; exact hne (funext h0)
  let k := Nat.find hex
  have hpre : seqPrefix μ k = seqPrefix τ k := List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [length_seqPrefix] at hi
    rw [getElem_seqPrefix, getElem_seqPrefix]; exact not_not.mp (Nat.find_min hex hi)
  rcases lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hgt
  · exact ⟨k + 1, Or.inl (by
      rw [seqPrefix_succ, seqPrefix_succ, hpre]; exact append_singleton_lt_append_singleton _ hlt)⟩
  · exact ⟨k + 1, Or.inr (by
      rw [seqPrefix_succ, seqPrefix_succ, ← hpre]
      exact append_singleton_lt_append_singleton _ hgt)⟩

/-- Order theorem on `ℋ*`: `evalInvPower L μ < evalInvPower L τ` iff `seqPrefix μ s < seqPrefix τ s`
for some `s`. -/
theorem evalInvPower_lt_iff_exists_prefix_lt {L : List ℕ} {μ τ : ℕ → ℕ}
    (hμ : IsUnitIntervalRep L μ) (hτ : IsUnitIntervalRep L τ) :
    evalInvPower L μ < evalInvPower L τ ↔ ∃ s : ℕ, seqPrefix μ s < seqPrefix τ s := by
  have hL := hμ.isPrincipalBlock; have hθ := inv_pos.mpr (dominantZero_pos hL)
  have hfwd : ∀ μ' τ', IsUnitIntervalRep L μ' → IsUnitIntervalRep L τ' →
      (∃ s, seqPrefix μ' s < seqPrefix τ' s) → evalInvPower L μ' < evalInvPower L τ' := by
    rintro μ' τ' hμ' hτ' ⟨s, hs⟩
    obtain ⟨k, hk1, hk2, htake, hlt⟩ := exists_first_lt_of_lex_same_length
      (by simp : (seqPrefix μ' s).length = (seqPrefix τ' s).length) hs
    simp only [length_seqPrefix] at hk1 hk2
    have hpre : seqPrefix μ' k = seqPrefix τ' k := by
      simpa [take_seqPrefix, min_eq_left hk1.le, min_eq_left hk2.le] using
        congrArg (List.take k) htake
    have hlt_k : μ' k < τ' k := by simpa [getElem_seqPrefix, hk1, hk2] using hlt
    have hrun_μ := (isGenZeckendorfCirc_iff_runGenZeck hL _).mp (hμ'.2.2.1 (k + 1))
    have hrun_τ := (isGenZeckendorfCirc_iff_runGenZeck hL _).mp (hτ'.2.2.1 (k + 1))
    rw [seqPrefix_succ, runGenZeck_append] at hrun_μ hrun_τ; rw [← hpre] at hrun_τ
    cases hu : runGenZeck L ⟨0, hL.pos_length⟩ (seqPrefix μ' k) with
    | none => simp [hu] at hrun_μ
    | some u =>
      rw [hu, Option.bind_some] at hrun_μ hrun_τ
      have hμ_lt : μ' k < L[u] := lt_of_lt_of_le hlt_k (runGenZeck_cons_isSome hrun_τ).1
      have hrun_k1 : runGenZeck L ⟨0, hL.pos_length⟩ (seqPrefix μ' (k + 1)) =
          some ⟨0, hL.pos_length⟩ := by
        rw [seqPrefix_succ, runGenZeck_append, hu, Option.bind_some, runGenZeck_cons,
          genZeckStep_apply]; simp only [Fin.getElem_fin] at hμ_lt ⊢; simp [hμ_lt]
      have hsub := evalInvPower_sub_dotList_lt (Nat.le_add_left 1 k) hμ'.2.2.1
        (isGenZeckendorfCirc_tail_of_runGenZeck_zero hL hμ'.2.2.1 hrun_k1) (hμ'.2.2.2 (k + 1))
      rw [Nat.add_sub_cancel, seqPrefix_succ, dotList_concat, length_seqPrefix,
        invPowerSeq_add_one] at hsub
      have hτ_ge : dotList (seqPrefix μ' k) (invPowerSeq L) +
          (τ' k : ℝ) * (dominantZero L)⁻¹ ^ k ≤ evalInvPower L τ' := by
        rw [evalInvPower_eq_dotList_add_tsum (k + 1) hτ'.2.2.1, seqPrefix_succ, dotList_concat,
          length_seqPrefix, invPowerSeq_add_one, ← hpre]
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hθ.le _) (evalInvPower_nonneg _ _))
      have hcast : (μ' k : ℝ) + 1 ≤ τ' k := by exact_mod_cast hlt_k
      nlinarith [pow_pos hθ k]
  refine ⟨fun hlt ↦ ?_, hfwd μ τ hμ hτ⟩
  obtain ⟨s, hs | hs⟩ := seqPrefix_lt_of_ne
    (fun heq : μ = τ ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt)
  · exact ⟨s, hs⟩
  · exact False.elim (lt_asymm hlt (hfwd τ μ hτ hμ ⟨s, hs⟩))

/-- Order theorem on `ℋ*` in terms of partial dot products. -/
theorem evalInvPower_lt_iff_exists_dotList_lt {L : List ℕ} {μ τ : ℕ → ℕ}
    (hμ : IsUnitIntervalRep L μ) (hτ : IsUnitIntervalRep L τ) :
    evalInvPower L μ < evalInvPower L τ ↔ ∃ s : ℕ,
      dotList (seqPrefix μ s) (invPowerSeq L) < dotList (seqPrefix τ s) (invPowerSeq L) := by
  rw [evalInvPower_lt_iff_exists_prefix_lt hμ hτ]
  exact exists_congr fun s ↦ (dotList_seqPrefix_lt_iff (hμ.2.2.1 s) (hτ.2.2.1 s)).symm

/-- **Generalized Zeckendorf Theorem for `(0, 1)`**: for a principal maximal block `L`, every
`β ∈ (0, 1)` admits a unique `μ ∈ ℋ*` such that `(dominantZero L)⁻¹ * evalInvPower L μ = β`. -/
theorem existsUnique_unitIntervalRep {L : List ℕ} (hL : IsPrincipalBlock L) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! μ : ℕ → ℕ, IsUnitIntervalRep L μ ∧ (dominantZero L)⁻¹ * evalInvPower L μ = β := by
  refine ⟨greedyUnitIntervalRep L β, ⟨isUnitIntervalRep_greedyUnitIntervalRep hL hβ,
    invPower_mul_evalInvPower_greedyUnitIntervalRep hL ⟨hβ.1.le, hβ.2⟩⟩, fun μ ⟨hμ, heq⟩ ↦ ?_⟩
  have hev : evalInvPower L μ = evalInvPower L (greedyUnitIntervalRep L β) :=
    mul_left_cancel₀ (inv_ne_zero (dominantZero_pos hL).ne')
      (heq.trans (invPower_mul_evalInvPower_greedyUnitIntervalRep hL ⟨hβ.1.le, hβ.2⟩).symm)
  by_contra hne
  obtain ⟨s, hs | hs⟩ := seqPrefix_lt_of_ne hne
  · linarith [(evalInvPower_lt_iff_exists_prefix_lt hμ
      (isUnitIntervalRep_greedyUnitIntervalRep hL hβ)).mpr ⟨s, hs⟩]
  · linarith [(evalInvPower_lt_iff_exists_prefix_lt
      (isUnitIntervalRep_greedyUnitIntervalRep hL hβ) hμ).mpr ⟨s, hs⟩]

/-- For `μ ∈ ℋ*`, the initial digit `μ 0` is positive iff `1 ≤ evalInvPower L μ`. -/
theorem unitIntervalHeadPos_iff {L : List ℕ} {μ : ℕ → ℕ} (hμ : IsUnitIntervalRep L μ) :
    0 < μ 0 ↔ 1 ≤ evalInvPower L μ := by
  have hL := hμ.isPrincipalBlock; have hθ := inv_nonneg.mpr (dominantZero_pos hL).le
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ (μ 0 : ℝ) * (dominantZero L)⁻¹ ^ 0 := by
      simpa using (by exact_mod_cast h0 : (1 : ℝ) ≤ (μ 0 : ℝ))
    rw [evalInvPower_def]; exact h1.trans (hμ.summable.le_tsum 0 fun _ _ ↦ by positivity)
  · by_contra h0; have hμ0 : μ 0 = 0 := by omega
    have hrun1 : runGenZeck L ⟨0, hL.pos_length⟩ (seqPrefix μ 1) = some ⟨0, hL.pos_length⟩ := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, seqPrefix_succ, seqPrefix_zero, List.nil_append,
        runGenZeck_cons, genZeckStep_apply, hμ0]; simp [hL.head_pos]
    have hsub := evalInvPower_sub_dotList_lt le_rfl hμ.2.2.1
      (isGenZeckendorfCirc_tail_of_runGenZeck_zero hL hμ.2.2.1 hrun1) (hμ.2.2.2 1)
    rw [show (1 : ℕ) = 0 + 1 by rfl, seqPrefix_succ, seqPrefix_zero, List.nil_append,
      dotList_singleton, hμ0, Nat.cast_zero, zero_mul, sub_zero, Nat.add_sub_cancel, pow_zero]
      at hsub; linarith

/-- Explicit bijection from `{μ : ℕ → ℕ // IsUnitIntervalRep L μ ∧ 0 < μ 0}` onto
`Set.Ico (0 : ℝ) 1` given by `μ ↦ (evalInvPower L μ - 1) / (dominantZero L - 1)`. -/
noncomputable def unitIntervalHeadPosEquiv {L : List ℕ} (hL : IsPrincipalBlock L) :
    {μ : ℕ → ℕ // IsUnitIntervalRep L μ ∧ 0 < μ 0} ≃ Set.Ico (0 : ℝ) 1 where
  toFun x := ⟨(evalInvPower L x.1 - 1) / (dominantZero L - 1),
    div_nonneg (sub_nonneg.mpr ((unitIntervalHeadPos_iff x.2.1).mp x.2.2))
      (sub_pos.mpr (one_lt_dominantZero hL)).le,
    (div_lt_one (sub_pos.mpr (one_lt_dominantZero hL))).mpr (by
      linarith [evalInvPower_lt_dominantZero x.2.1.2.2.1 (by simpa using x.2.1.2.2.2 0)])⟩
  invFun y :=
    let β := (dominantZero L)⁻¹ + (y : ℝ) * (1 - (dominantZero L)⁻¹)
    let hθ := inv_lt_one_of_one_lt₀ (one_lt_dominantZero hL)
    let hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [inv_pos.mpr (dominantZero_pos hL), mul_nonneg y.2.1 (sub_nonneg.mpr hθ.le)],
        by linarith [mul_lt_mul_of_pos_right y.2.2 (sub_pos.mpr hθ)]⟩
    let hrep := isUnitIntervalRep_greedyUnitIntervalRep hL hβ
    ⟨greedyUnitIntervalRep L β, hrep, (unitIntervalHeadPos_iff hrep).mpr (by
      have hψ := (dominantZero_pos hL).ne'
      have hmul := congrArg (dominantZero L * ·)
        (invPower_mul_evalInvPower_greedyUnitIntervalRep hL ⟨hβ.1.le, hβ.2⟩)
      rw [← mul_assoc, mul_inv_cancel₀ hψ, one_mul] at hmul
      have hdb : dominantZero L * β = 1 + (y : ℝ) * (dominantZero L - 1) := by
        dsimp only [β]; field_simp [hψ]
      rw [hmul, hdb]; linarith [mul_nonneg y.2.1 (sub_nonneg.mpr (one_lt_dominantZero hL).le)])⟩
  left_inv x := Subtype.ext <| by
    have hψ := dominantZero_pos hL; have hψ1 := sub_pos.mpr (one_lt_dominantZero hL)
    have hge1 := (unitIntervalHeadPos_iff x.2.1).mp x.2.2
    have hlt := evalInvPower_lt_dominantZero x.2.1.2.2.1 (by simpa using x.2.1.2.2.2 0)
    have hm : (dominantZero L)⁻¹ * evalInvPower L x.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos (inv_pos.mpr hψ) (by linarith), by
        simpa [inv_mul_cancel₀ hψ.ne'] using mul_lt_mul_of_pos_left hlt (inv_pos.mpr hψ)⟩
    have hβ : (dominantZero L)⁻¹ + ((evalInvPower L x.1 - 1) / (dominantZero L - 1)) *
        (1 - (dominantZero L)⁻¹) = (dominantZero L)⁻¹ * evalInvPower L x.1 := by
      field_simp [hψ.ne', hψ1.ne']; ring
    simpa [hβ] using (existsUnique_unitIntervalRep hL hm).unique
      ⟨isUnitIntervalRep_greedyUnitIntervalRep hL hm,
        invPower_mul_evalInvPower_greedyUnitIntervalRep hL ⟨hm.1.le, hm.2⟩⟩ ⟨x.2.1, rfl⟩
  right_inv y := Subtype.ext <| by
    have hψ := dominantZero_pos hL; have hθ := inv_lt_one_of_one_lt₀ (one_lt_dominantZero hL)
    let β := (dominantZero L)⁻¹ + (y : ℝ) * (1 - (dominantZero L)⁻¹)
    have hβ : β ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [inv_pos.mpr hψ, mul_nonneg y.2.1 (sub_nonneg.mpr hθ.le)],
        by linarith [mul_lt_mul_of_pos_right y.2.2 (sub_pos.mpr hθ)]⟩
    have hmul := congrArg (dominantZero L * ·)
      (invPower_mul_evalInvPower_greedyUnitIntervalRep hL ⟨hβ.1.le, hβ.2⟩)
    rw [← mul_assoc, mul_inv_cancel₀ hψ.ne', one_mul] at hmul
    dsimp only; rw [show (dominantZero L)⁻¹ + (y : ℝ) * (1 - (dominantZero L)⁻¹) = β from rfl, hmul]
    dsimp only [β]; field_simp [hψ.ne', (sub_pos.mpr (one_lt_dominantZero hL)).ne']; ring

@[simp] theorem unitIntervalHeadPosEquiv_apply {L : List ℕ} (hL : IsPrincipalBlock L)
    (x : {μ : ℕ → ℕ // IsUnitIntervalRep L μ ∧ 0 < μ 0}) :
    ((unitIntervalHeadPosEquiv hL x : Set.Ico (0 : ℝ) 1) : ℝ) =
      (evalInvPower L x.1 - 1) / (dominantZero L - 1) := by rfl

/-- Order equivalence between `unitIntervalHeadPosEquiv` and `evalInvPower`. -/
theorem unitIntervalHeadPosEquiv_lt_iff_evalInvPower {L : List ℕ} (hL : IsPrincipalBlock L)
    (x y : {μ : ℕ → ℕ // IsUnitIntervalRep L μ ∧ 0 < μ 0}) :
    (unitIntervalHeadPosEquiv hL x : Set.Ico (0 : ℝ) 1) <
        (unitIntervalHeadPosEquiv hL y : Set.Ico (0 : ℝ) 1) ↔
      evalInvPower L x.1 < evalInvPower L y.1 := by
  have hpos : 0 < dominantZero L - 1 := sub_pos.mpr (one_lt_dominantZero hL)
  rw [← Subtype.coe_lt_coe, unitIntervalHeadPosEquiv_apply, unitIntervalHeadPosEquiv_apply,
    div_lt_div_iff_of_pos_right hpos, sub_lt_sub_iff_right]

/-- Order equivalence between `unitIntervalHeadPosEquiv` and prefix lexicographic order. -/
theorem unitIntervalHeadPosEquiv_lt_iff_exists_prefix_lt {L : List ℕ} (hL : IsPrincipalBlock L)
    (x y : {μ : ℕ → ℕ // IsUnitIntervalRep L μ ∧ 0 < μ 0}) :
    (unitIntervalHeadPosEquiv hL x : Set.Ico (0 : ℝ) 1) <
        (unitIntervalHeadPosEquiv hL y : Set.Ico (0 : ℝ) 1) ↔
      ∃ s : ℕ, seqPrefix x.1 s < seqPrefix y.1 s := by
  rw [unitIntervalHeadPosEquiv_lt_iff_evalInvPower hL x y,
    evalInvPower_lt_iff_exists_prefix_lt x.2.1 y.2.1]

end PaperLib.GeneralizedZeckendorf
