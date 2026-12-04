module

public import PaperLib.Computability.Complexity.SetCoverHardness.ParallelRepetition
public import PaperLib.Computability.Complexity.SetCoverHardness.HypercubePartition
public import PaperLib.Computability.Complexity.SetCoverHardness.SetCoverReductionCore1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal `(1 - ε) ln N` Inapproximability Reduction from 3SAT to Set Cover

This module composes the `r`-fold parallel repetition of the clause-variable projection game
for distinct-variable 3CNF formulas with the Label Cover to Set Cover reduction from
`SetCoverReductionCore1`, proving the sharp `(1 - ε) ln N` inapproximability gap under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Definitions

- `satLabelCover`: Re-indexed `r`-fold parallel repetition of `clauseVarGame hm φ` whose
  second-prover alphabet is `Fin (2 ^ r)`.
- `satToSetCover`: The Set Cover instance obtained by composing `satLabelCover hm φ r` with a
  partition system `PS : PartitionSystem U (2 ^ r) k`.

## Main Results

- `clauseVarGame_hasUniformLeftMarginal`: The clause-variable game of a `DistinctCNF3` formula
  has uniform left marginal `1 / m`.
- `projParallelRep_hasUniformLeftMarginal`: Parallel repetition preserves uniform left marginal.
- `satLabelCover_val_eq`: Re-indexing the second-prover alphabet preserves the game value.
- `satToSetCover_exists_cover`: Every `satToSetCover` instance admits a valid cover.
- `satToSetCover_completeness`: Satisfiable formulas map to Set Cover instances of optimum
  at most `m ^ r`.
- `satToSetCover_inapproximability`: For any `ε ∈ (0, 1)`, there exists `k` depending only on `ε`
  (`2 ≤ k ≤ 5 / ε`) such that for every `r : ℕ`, there exist explicitly bounded `d, N₀` and a
  partition system `PS : PartitionSystem (Fin N₀) (2 ^ r) k` yielding the `(1 - ε) ln N` gap
  whenever `val (projParallelRep (clauseVarGame hm φ) r).toGame < (ε / 4) / (k^2 * d^2)`.

## References

- U. Feige, *A threshold of ln n for approximating set cover*, J. ACM 45(4) (1998), 634–652,
  DOI `10.1145/285055.285059`.
- I. Dinur and D. Steurer, *Analytical approach to parallel repetition*, Proc. 46th ACM STOC
  (2014), 624–633, DOI `10.1145/2591796.2591884`.
-/

public section

namespace PaperLib.Computability.Complexity.SetCoverHardness.SetCoverReduction

open PaperLib.Computability.Complexity.SetCoverHardness.ParallelRepetition
open PaperLib.Computability.Complexity.SetCoverHardness.HypercubePartition
open scoped BigOperators

/-! ### Uniform Left Marginals -/

/-- The clause-variable projection game for a distinct-variable 3CNF formula has uniform left
marginal (`1 / m` per clause). -/
lemma clauseVarGame_hasUniformLeftMarginal {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) :
    HasUniformLeftMarginal (clauseVarGame hm φ) := by
  intro j
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hdist : ∀ v : Fin n, (clauseVarGame hm φ).dist (j, v) =
      if ∃ t : Fin 3, (φ.clauses j t).1 = v then (1 : ℝ) / (3 * m) else 0 :=
    fun _ => rfl
  simp_rw [hdist]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun v : Fin n => ∃ t : Fin 3, (φ.clauses j t).1 = v) =
      Finset.univ.image (fun t : Fin 3 => (φ.clauses j t).1) := by
    ext v
    simp
  rw [hset, Finset.sum_const, Finset.card_image_of_injective _ (φ.distinct_vars j),
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hm_ne]

/-- Parallel repetition of a projection game preserves uniform left marginal. -/
lemma projParallelRep_hasUniformLeftMarginal {Q₁ Q₂ A₁ A₂ : Type*}
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    (P : ProjectionGame Q₁ Q₂ A₁ A₂) (r : ℕ) (hunif : HasUniformLeftMarginal P) :
    HasUniformLeftMarginal (projParallelRep P r) := by
  intro q₁
  change ∑ q₂ : Fin r → Q₂, ∏ t : Fin r, P.dist (q₁ t, q₂ t) = _
  rw [← Fintype.prod_sum (fun t q₂ => P.dist (q₁ t, q₂))]
  simp only [hunif _, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, one_div_pow]

/-! ### Re-Indexed Parallel Repetition and Set Cover Instance -/

/-- Re-indexed `r`-fold parallel repetition of `clauseVarGame hm φ` whose second-prover alphabet
is `Fin (2 ^ r)` via the canonical equivalence `(Fin r → Bool) ≃ Fin (2 ^ r)`. -/
@[expose] noncomputable def satLabelCover {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) (r : ℕ) :
    ProjectionGame (Fin r → Fin m) (Fin r → Fin n)
      (Fin r → { a : Fin 3 → Bool // ∃ t : Fin 3, a t = true }) (Fin (2 ^ r)) :=
  let P := projParallelRep (clauseVarGame hm φ) r
  let e : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))
  { dist := P.dist
    dist_nonneg := P.dist_nonneg
    dist_sum_eq_one := P.dist_sum_eq_one
    proj := fun q₁ q₂ a₁ => e (P.proj q₁ q₂ a₁) }

/-- Re-indexing the second-prover alphabet preserves the game value. -/
lemma satLabelCover_val_eq {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) (r : ℕ) :
    val (satLabelCover hm φ r).toGame = val (projParallelRep (clauseVarGame hm φ) r).toGame := by
  let P := projParallelRep (clauseVarGame hm φ) r
  let e : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))
  have hwin : ∀ f₁ f₂,
      winProb (satLabelCover hm φ r).toGame f₁ (fun q₂ => e (f₂ q₂)) =
        winProb P.toGame f₁ f₂ := by
    intro f₁ f₂
    change (∑ q : (Fin r → Fin m) × (Fin r → Fin n),
        if decide (e (P.proj q.1 q.2 (f₁ q.1)) = e (f₂ q.2)) then P.dist q else 0) =
      ∑ q : (Fin r → Fin m) × (Fin r → Fin n),
        if decide (P.proj q.1 q.2 (f₁ q.1) = f₂ q.2) then P.dist q else 0
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [e.apply_eq_iff_eq]
  have hwin' : ∀ f₁ g₂,
      winProb (satLabelCover hm φ r).toGame f₁ g₂ =
        winProb P.toGame f₁ (fun q₂ => e.symm (g₂ q₂)) := by
    intro f₁ g₂
    simpa [Equiv.apply_symm_apply] using hwin f₁ (fun q₂ => e.symm (g₂ q₂))
  change sSup (Set.range fun s : _ × _ => winProb (satLabelCover hm φ r).toGame s.1 s.2) =
    sSup (Set.range fun s : _ × _ => winProb P.toGame s.1 s.2)
  congr 1
  ext x
  simp only [Set.mem_range, Prod.exists]
  exact ⟨fun ⟨f₁, g₂, h⟩ => ⟨f₁, fun q₂ => e.symm (g₂ q₂), hwin' f₁ g₂ ▸ h⟩,
         fun ⟨f₁, f₂, h⟩ => ⟨f₁, fun q₂ => e (f₂ q₂), (hwin f₁ f₂).symm ▸ h⟩⟩

/-- The Set Cover instance obtained by composing the `r`-fold parallel repetition of the
clause-variable game for `φ` with a partition system `PS`. -/
@[expose] noncomputable def satToSetCover {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) (r : ℕ)
    {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    (PS : PartitionSystem U (2 ^ r) k) :
    SetCoverInstance (SCUniverse (satLabelCover hm φ r) PS)
      ((Fin r → Fin m) × (Fin r → { a : Fin 3 → Bool // ∃ t : Fin 3, a t = true })) :=
  labelCoverToSetCover (satLabelCover hm φ r) PS

/-- Because every clause-variable projection is surjective onto `Bool`, the full family of sets
always covers `satToSetCover hm φ r PS`. -/
lemma satToSetCover_exists_cover {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) (r : ℕ)
    {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    (PS : PartitionSystem U (2 ^ r) k) :
    ∃ C, (satToSetCover hm φ r PS).IsCover C := by
  classical
  refine ⟨Finset.univ, fun x => ?_⟩
  obtain ⟨p, -, hp⟩ :=
    (PartitionSystem.isCover_iff_mem_part PS _).mp
      (PS.singlePartitionCover_isCover ⟨0, by positivity⟩) x.1.2.2
  let e : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))
  have hdist : ∀ j v, (clauseVarGame hm φ).dist (j, v) =
      if ∃ t : Fin 3, (φ.clauses j t).1 = v then (1 : ℝ) / (3 * m) else 0 :=
    fun _ _ => rfl
  have hproj_pos : ∀ j v a (h : ∃ t : Fin 3, (φ.clauses j t).1 = v),
      (clauseVarGame hm φ).proj j v a = (a.1 h.choose == (φ.clauses j h.choose).2) :=
    fun _ _ _ h => dite_eq_left h
  have hpos : ∀ s : Fin r, 0 < (clauseVarGame hm φ).dist (x.1.2.1 p.2 s, x.1.1 s) := by
    intro s
    have hprod : 0 < ∏ i : Fin r, (clauseVarGame hm φ).dist (x.1.2.1 p.2 i, x.1.1 i) := x.2 p.2
    by_contra hle
    have h0 : (clauseVarGame hm φ).dist (x.1.2.1 p.2 s, x.1.1 s) = 0 :=
      le_antisymm (not_lt.mp hle) ((clauseVarGame hm φ).dist_nonneg _)
    have hprod0 : ∏ i : Fin r, (clauseVarGame hm φ).dist (x.1.2.1 p.2 i, x.1.1 i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) h0
    linarith
  have hex : ∀ s : Fin r, ∃ a : { a : Fin 3 → Bool // ∃ t : Fin 3, a t = true },
      (clauseVarGame hm φ).proj (x.1.2.1 p.2 s) (x.1.1 s) a = e.symm p.1 s := by
    intro s
    have hsupp : ∃ t : Fin 3, (φ.clauses (x.1.2.1 p.2 s) t).1 = x.1.1 s := by
      by_contra h
      have hs := hpos s
      rw [hdist, ite_eq_right h] at hs
      exact lt_irrefl _ hs
    let t := hsupp.choose
    let a₁ : { a : Fin 3 → Bool // ∃ u : Fin 3, a u = true } := ⟨fun _ => true, ⟨0, rfl⟩⟩
    let a₂ : { a : Fin 3 → Bool // ∃ u : Fin 3, a u = true } :=
      ⟨fun u => decide (u ≠ t), by
        by_cases ht : t = 0
        · exact ⟨1, by simp [ht]⟩
        · exact ⟨0, by simp [Ne.symm ht]⟩⟩
    by_contra hnot
    push Not at hnot
    have h1 := hnot a₁
    have h2 := hnot a₂
    rw [hproj_pos _ _ _ hsupp] at h1 h2
    simp only [a₁, a₂, ne_eq] at h1 h2
    cases hval : (e.symm p.1 s) <;> cases hpol : (φ.clauses (x.1.2.1 p.2 s) t).2 <;>
      simp_all [t]
  choose a₁ ha₁ using hex
  have hproj : (satLabelCover hm φ r).proj (x.1.2.1 p.2) x.1.1 a₁ = p.1 := by
    change e (fun s => (clauseVarGame hm φ).proj (x.1.2.1 p.2 s) (x.1.1 s) (a₁ s)) = p.1
    rw [funext ha₁, e.apply_symm_apply]
  refine ⟨(x.1.2.1 p.2, a₁), Finset.mem_univ _, ?_⟩
  change x ∈ Finset.univ.filter fun y : SCUniverse (satLabelCover hm φ r) PS =>
    ∃ j : Fin k, y.1.2.1 j = x.1.2.1 p.2 ∧
      y.1.2.2 ∈ PS.part ((satLabelCover hm φ r).proj (x.1.2.1 p.2) y.1.1 a₁) j
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, rfl, hproj ▸ hp⟩

/-! ### Completeness and Optimal Inapproximability Gap -/

/-- Completeness of the 3SAT-to-Set-Cover reduction: any satisfiable 3CNF formula maps to a Set
Cover instance with optimal cover size at most `m ^ r`. -/
theorem satToSetCover_completeness {n m : ℕ} (hm : 0 < m) (φ : DistinctCNF3 n m) (r : ℕ)
    {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    (PS : PartitionSystem U (2 ^ r) k)
    (hsat : ∃ σ : Fin n → Bool, ∀ j : Fin m, ∃ t : Fin 3,
      σ (φ.clauses j t).1 = (φ.clauses j t).2) :
    (satToSetCover hm φ r PS).opt ≤ m ^ r := by
  have hval : val (satLabelCover hm φ r).toGame = 1 := by
    rw [satLabelCover_val_eq]
    exact gapAmplifiedLabelCover_completeness hm φ r hsat
  simpa [satToSetCover] using labelCoverToSetCover_completeness (satLabelCover hm φ r) PS hval

/-- Explicit parameter selection with `k = ⌈4 / ε⌉` independent of `r` and explicit upper bounds
on `d` and `N₀` in terms of `ε, n, m, r`. -/
private lemma exists_explicit_sat_partitionSystem_params {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (r : ℕ) :
    let k := Nat.ceil (4 / ε)
    ∃ d N₀ : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 5 / ε ∧ 1 ≤ d ∧
      (d : ℝ) ≤ (2000 / ε ^ 4) * ((r : ℝ) * (Real.log n + Real.log m + 1) + 1) ∧
      1 ≤ N₀ ∧
      (N₀ : ℝ) ≤ ((d : ℝ) * Real.log ((2 ^ r : ℝ) * (k : ℝ) + 1) + 2) /
        (1 - 1 / (k : ℝ)) ^ d ∧
      (((2 ^ r : ℕ) * k + 1 : ℝ) ^ d) * (1 - (1 - 1 / (k : ℝ)) ^ d) ^ N₀ < 1 ∧
      (k : ℝ) * ((1 - ε) * Real.log ((n ^ r * (m ^ r) ^ k * N₀ : ℕ) : ℝ)) ≤
        (1 - ε / 4) * (d : ℝ) := by
  intro k
  have hk_ge : 4 / ε ≤ (k : ℝ) := Nat.le_ceil (4 / ε)
  have h4lt : (4 : ℝ) < 4 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have hk_gt4 : (4 : ℝ) < (k : ℝ) := lt_of_lt_of_le h4lt hk_ge
  have hk5 : 5 ≤ k := by
    have : 4 < k := by exact_mod_cast hk_gt4
    omega
  have hk2 : 2 ≤ k := by omega
  have hk_le : (k : ℝ) ≤ 5 / ε := by
    have hlt : (k : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) < 1 / ε := (one_lt_div hε0).mpr hε1
    have hsum : 4 / ε + 1 / ε = 5 / ε := by ring
    linarith only [hlt, h1, hsum]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk_gt4]
  have hk_ratio : (1 - ε) * ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 - ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hk1_pos]
    have hεk : 4 ≤ ε * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_ge hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at this
    have hdiff : (1 - ε / 2) * ((k : ℝ) - 1) - (1 - ε) * (k : ℝ) =
        ε * (k : ℝ) / 2 - 1 + ε / 2 := by ring
    linarith only [hdiff, hεk, hε0]
  set C : ℝ := Real.log ((2 ^ r : ℝ) * (k : ℝ) + 1)
  have h2r_ge : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have hk5' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
  have harg_ge6 : (6 : ℝ) ≤ (2 ^ r : ℝ) * (k : ℝ) + 1 := by
    have := mul_le_mul h2r_ge hk5' (by norm_num) (by positivity)
    linarith only [this]
  have hC_gt1 : 1 < C := by
    have hexp : Real.exp 1 < 6 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog : Real.log (Real.exp 1) < C :=
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp harg_ge6)
    simpa [Real.log_exp] using hlog
  have hC_pos : 0 < C := lt_trans zero_lt_one hC_gt1
  have hC_le : C ≤ (r : ℝ) + (k : ℝ) := by
    have hle1 : (2 ^ r : ℝ) * (k : ℝ) + 1 ≤ (2 ^ r : ℝ) * ((k : ℝ) + 1) := by
      linarith only [h2r_ge]
    have hlog1 : C ≤ Real.log ((2 ^ r : ℝ) * ((k : ℝ) + 1)) :=
      Real.log_le_log (by linarith only [harg_ge6]) hle1
    have hlog2 : Real.log ((2 ^ r : ℝ) * ((k : ℝ) + 1)) =
        (r : ℝ) * Real.log 2 + Real.log ((k : ℝ) + 1) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk1 : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hr2 : (r : ℝ) * Real.log 2 ≤ (r : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg r)
      simpa using this
    linarith only [hlog1, hlog2, hr2, hk1]
  set Q : ℝ := ((n ^ r * (m ^ r) ^ k : ℕ) : ℝ)
  have hQ_pos : 0 < Q :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos hn) (Nat.pow_pos (Nat.pow_pos hm)))
  have hlogQ_eq : Real.log Q = (r : ℝ) * (Real.log n + (k : ℝ) * Real.log m) := by
    have hcast : Q = (n : ℝ) ^ r * ((m : ℝ) ^ r) ^ k := by
      simp only [Q]
      push_cast
      rfl
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow]
    ring
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hlogQ_nonneg : 0 ≤ Real.log Q := by
    rw [hlogQ_eq]
    positivity
  have h1le5 : (1 : ℝ) ≤ 5 / ε := by
    rw [le_div_iff₀ hε0]
    linarith only [hε1]
  have hlogQ_le : Real.log Q ≤ (5 / ε) * (r : ℝ) * (Real.log n + Real.log m) := by
    rw [hlogQ_eq]
    have h1 : Real.log n ≤ (5 / ε) * Real.log n := by
      simpa using mul_le_mul_of_nonneg_right h1le5 hlogn_nonneg
    have h2 : (k : ℝ) * Real.log m ≤ (5 / ε) * Real.log m :=
      mul_le_mul_of_nonneg_right hk_le hlogm_nonneg
    have h3 : Real.log n + (k : ℝ) * Real.log m ≤ (5 / ε) * (Real.log n + Real.log m) := by
      linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r)
    linarith only [h4]
  set M : ℝ := 8 * (k : ℝ) * C / ε
  have hM_gt2 : 2 < M := by
    have h1 : (40 : ℝ) < 8 * (k : ℝ) * C := by
      have hk8 : (40 : ℝ) ≤ 8 * (k : ℝ) := by linarith only [hk5']
      calc (40 : ℝ) = 40 * 1 := by ring
        _ < (8 * (k : ℝ)) * C :=
          mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hk8 hC_gt1 (by norm_num) (by linarith only [hk8])
    have h2 : (40 : ℝ) < 40 / ε := by
      rw [lt_div_iff₀ hε0]
      linarith only [hε1]
    have h3 : 40 / ε < M := div_lt_div_of_pos_right h1 hε0
    linarith only [h2, h3]
  have hM_pos : 0 < M := lt_trans two_pos hM_gt2
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith only [hM_gt2])
  have hlogM_le : Real.log M ≤ (r : ℝ) + 45 / ε ^ 2 := by
    have hMeq : M = (8 * (k : ℝ) / ε) * C := by simp only [M]; ring
    rw [hMeq, Real.log_mul (by positivity) hC_pos.ne']
    have h1 : Real.log (8 * (k : ℝ) / ε) ≤ 8 * (k : ℝ) / ε - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 8 * (k : ℝ) / ε ≤ 40 / ε ^ 2 := by
      calc 8 * (k : ℝ) / ε ≤ 8 * (5 / ε) / ε := by gcongr
        _ = 40 / ε ^ 2 := by field_simp; ring
    have h3 : Real.log C ≤ C - 1 := Real.log_le_sub_one_of_pos hC_pos
    have h4 : 5 / ε ≤ 5 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      have : 5 * ε ^ 2 ≤ 5 * ε := by
        have := mul_le_mul_of_nonneg_left hε1.le (by positivity : (0 : ℝ) ≤ 5 * ε)
        linarith only [this]
      linarith only [this]
    have hsum : 40 / ε ^ 2 + 5 / ε ^ 2 = 45 / ε ^ 2 := by ring
    linarith only [h1, h2, h3, hC_le, hk_le, h4, hsum]
  set R : ℝ := (1 - ε) * (k : ℝ) * (Real.log Q + Real.log M)
  have hR_pos : 0 < R := by
    have : 0 < 1 - ε := by linarith only [hε1]
    have : 0 < Real.log Q + Real.log M := by linarith only [hlogQ_nonneg, hlogM_pos]
    positivity
  set d : ℕ := Nat.ceil (8 * R / ε)
  have hd1 : 1 ≤ d := Nat.ceil_pos.mpr (by positivity)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hR_le : R ≤ (ε / 8) * (d : ℝ) := by
    have h1 : 8 * R / ε ≤ (d : ℝ) := Nat.le_ceil (8 * R / ε)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 8)
    have h3 : ε / 8 * (8 * R / ε) = R := by field_simp
    linarith only [h2, h3]
  have hd_upper : (d : ℝ) ≤ (2000 / ε ^ 4) * ((r : ℝ) * (Real.log n + Real.log m + 1) + 1) := by
    have hlt : (d : ℝ) < 8 * R / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcoeff : 8 * (1 - ε) * (k : ℝ) / ε ≤ 40 / ε ^ 2 := by
      have h1 : 8 * (1 - ε) * (k : ℝ) ≤ 8 * (5 / ε) := by
        have h1a : 8 * (1 - ε) * (k : ℝ) ≤ 8 * 1 * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hε0]) hk_pos.le
        linarith only [h1a, hk_le]
      calc 8 * (1 - ε) * (k : ℝ) / ε ≤ 8 * (5 / ε) / ε :=
            div_le_div_of_nonneg_right h1 hε0.le
        _ = 40 / ε ^ 2 := by field_simp; ring
    have hsum_le : Real.log Q + Real.log M ≤
        (5 / ε) * (r : ℝ) * (Real.log n + Real.log m + 1) + 45 / ε ^ 2 := by
      have hr : (r : ℝ) ≤ (5 / ε) * (r : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right h1le5 (Nat.cast_nonneg r)
      linarith only [hlogQ_le, hlogM_le, hr]
    have h8R_eq : 8 * R / ε = (8 * (1 - ε) * (k : ℝ) / ε) * (Real.log Q + Real.log M) := by
      simp only [R]
      ring
    have h8R_le : 8 * R / ε ≤
        (200 / ε ^ 3) * ((r : ℝ) * (Real.log n + Real.log m + 1)) + 1800 / ε ^ 4 := by
      rw [h8R_eq]
      calc (8 * (1 - ε) * (k : ℝ) / ε) * (Real.log Q + Real.log M)
          ≤ (40 / ε ^ 2) *
              ((5 / ε) * (r : ℝ) * (Real.log n + Real.log m + 1) + 45 / ε ^ 2) :=
            mul_le_mul hcoeff hsum_le (by linarith only [hlogQ_nonneg, hlogM_pos]) (by positivity)
        _ = (200 / ε ^ 3) * ((r : ℝ) * (Real.log n + Real.log m + 1)) + 1800 / ε ^ 4 := by
            field_simp
            ring
    have hε4_lt1 : ε ^ 4 < 1 := pow_lt_one₀ hε0.le hε1 (by norm_num)
    have h1_le_inv4 : (1 : ℝ) ≤ 1 / ε ^ 4 := (one_le_div (by positivity)).mpr hε4_lt1.le
    have hinv3_le : 200 / ε ^ 3 ≤ 2000 / ε ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hε3_pos : (0 : ℝ) < ε ^ 3 := by positivity
      have h1 : 200 * ε ≤ 2000 := by linarith only [hε1]
      have h2 := mul_le_mul_of_nonneg_right h1 hε3_pos.le
      linarith only [h2]
    have hr_nonneg : 0 ≤ (r : ℝ) * (Real.log n + Real.log m + 1) := by positivity
    have hterm1 : (200 / ε ^ 3) * ((r : ℝ) * (Real.log n + Real.log m + 1)) ≤
        (2000 / ε ^ 4) * ((r : ℝ) * (Real.log n + Real.log m + 1)) :=
      mul_le_mul_of_nonneg_right hinv3_le hr_nonneg
    have hterm2 : 1800 / ε ^ 4 + 1 ≤ 2000 / ε ^ 4 := by
      have hsum : 1800 / ε ^ 4 + 1 / ε ^ 4 ≤ 2000 / ε ^ 4 := by
        have : 2000 / ε ^ 4 - (1800 / ε ^ 4 + 1 / ε ^ 4) = 199 / ε ^ 4 := by ring
        have hpos : (0 : ℝ) ≤ 199 / ε ^ 4 := by positivity
        linarith only [this, hpos]
      linarith only [h1_le_inv4, hsum]
    linarith only [hlt, h8R_le, hterm1, hterm2]
  set p : ℝ := (1 - 1 / (k : ℝ)) ^ d
  have hbase_pos : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hk_pos]
    linarith
  have hbase_le : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 < 1 / (k : ℝ) := div_pos one_pos hk_pos
    linarith
  have hp_pos : 0 < p := pow_pos hbase_pos d
  have hp_le : p ≤ 1 := pow_le_one₀ hbase_pos.le hbase_le
  set x : ℝ := ((d : ℝ) * C + 1) / p
  have hx_pos : 0 < x := by positivity
  set N₀ : ℕ := Nat.ceil x
  have hN₀1 : 1 ≤ N₀ := Nat.ceil_pos.mpr hx_pos
  have hN₀_ge : x ≤ (N₀ : ℝ) := Nat.le_ceil x
  have hN₀_le : (N₀ : ℝ) ≤ ((d : ℝ) * C + 2) / p := by
    have hlt : (N₀ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    have h1p : 1 ≤ 1 / p := (one_le_div hp_pos).mpr hp_le
    have : x + 1 ≤ x + 1 / p := by linarith
    have hsum : x + 1 / p = ((d : ℝ) * C + 2) / p := by
      simp only [x]
      ring
    linarith
  refine ⟨d, N₀, hk2, hk_le, hd1, hd_upper, hN₀1, hN₀_le, ?_, ?_⟩
  · have hcast2 : (((2 ^ r : ℕ) * k + 1 : ℝ)) = (2 ^ r : ℝ) * (k : ℝ) + 1 := by
      push_cast
      rfl
    have h1 : (((2 ^ r : ℕ) * k + 1 : ℝ)) ^ d = Real.exp ((d : ℝ) * C) := by
      rw [hcast2, ← Real.exp_log (by linarith : (0 : ℝ) < (2 ^ r : ℝ) * (k : ℝ) + 1),
        ← Real.exp_nat_mul]
    have h2 : (1 - p) ^ N₀ ≤ Real.exp (-((N₀ : ℝ) * p)) := by
      have hsub : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      calc (1 - p) ^ N₀
          ≤ (Real.exp (-p)) ^ N₀ := pow_le_pow_left₀ (by linarith) hsub N₀
        _ = Real.exp ((N₀ : ℝ) * (-p)) := (Real.exp_nat_mul (-p) N₀).symm
        _ = Real.exp (-((N₀ : ℝ) * p)) := by ring_nf
    have h3 : (d : ℝ) * C + 1 ≤ (N₀ : ℝ) * p := by
      have := mul_le_mul_of_nonneg_right hN₀_ge hp_pos.le
      rwa [div_mul_cancel₀ _ hp_pos.ne'] at this
    calc (((2 ^ r : ℕ) * k + 1 : ℝ) ^ d) * (1 - p) ^ N₀
        ≤ Real.exp ((d : ℝ) * C) * Real.exp (-((N₀ : ℝ) * p)) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp ((d : ℝ) * C - (N₀ : ℝ) * p) := by
          rw [← Real.exp_add]
          ring_nf
      _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  · have hcast : ((n ^ r * (m ^ r) ^ k * N₀ : ℕ) : ℝ) = Q * (N₀ : ℝ) := by
      simp only [Q]
      push_cast
      ring
    rw [hcast]
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (by omega : 0 < N₀)
    have hy_pos : 0 < (d : ℝ) * C + 2 := by positivity
    have hlog_le : Real.log (Q * (N₀ : ℝ)) ≤
        Real.log Q + Real.log ((d : ℝ) * C + 2) - Real.log p := by
      have h1 : Q * (N₀ : ℝ) ≤ Q * (((d : ℝ) * C + 2) / p) :=
        mul_le_mul_of_nonneg_left hN₀_le hQ_pos.le
      calc Real.log (Q * (N₀ : ℝ))
          ≤ Real.log (Q * (((d : ℝ) * C + 2) / p)) :=
            Real.log_le_log (mul_pos hQ_pos hN₀_pos) h1
        _ = Real.log Q + Real.log (((d : ℝ) * C + 2) / p) :=
            Real.log_mul hQ_pos.ne' (div_pos hy_pos hp_pos).ne'
        _ = Real.log Q + (Real.log ((d : ℝ) * C + 2) - Real.log p) := by
            rw [Real.log_div hy_pos.ne' hp_pos.ne']
        _ = Real.log Q + Real.log ((d : ℝ) * C + 2) - Real.log p := by ring
    have hlog_y : Real.log ((d : ℝ) * C + 2) ≤ (C / M) * (d : ℝ) + Real.log M := by
      have hdiv : (d : ℝ) * C + 2 = ((d : ℝ) * C + 2) / M * M := by
        rw [div_mul_cancel₀ _ hM_pos.ne']
      rw [hdiv, Real.log_mul (div_pos hy_pos hM_pos).ne' hM_pos.ne']
      have hsub := Real.log_le_sub_one_of_pos (div_pos hy_pos hM_pos)
      have h2M : 2 / M ≤ 1 := (div_le_one hM_pos).mpr hM_gt2.le
      have hring : ((d : ℝ) * C + 2) / M = (C / M) * (d : ℝ) + 2 / M := by ring
      linarith
    have hneg_log_p : -Real.log p ≤ (d : ℝ) / ((k : ℝ) - 1) := by
      have hbase_eq : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp
      have hp_log : Real.log p = (d : ℝ) * Real.log (((k : ℝ) - 1) / (k : ℝ)) := by
        simp only [p, hbase_eq, Real.log_pow]
      have hinv : -Real.log (((k : ℝ) - 1) / (k : ℝ)) = Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
        rw [Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_div hk_pos.ne' hk1_pos.ne']
        ring
      have hle : Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ 1 / ((k : ℝ) - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        have h2 : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
          field_simp
          ring
        linarith
      rw [hp_log, ← mul_neg, hinv]
      have := mul_le_mul_of_nonneg_left hle hd_pos.le
      rwa [mul_one_div] at this
    have hCM : (1 - ε) * (k : ℝ) * (C / M) ≤ ε / 8 := by
      have h1 : (k : ℝ) * (C / M) = ε / 8 := by
        simp only [M]
        field_simp
      nlinarith
    have hlog_total : Real.log (Q * (N₀ : ℝ)) ≤
        (Real.log Q + Real.log M) + (C / M) * (d : ℝ) + (d : ℝ) / ((k : ℝ) - 1) := by
      linarith
    have hcoeff_nonneg : 0 ≤ (1 - ε) * (k : ℝ) := mul_nonneg (by linarith) hk_pos.le
    have hmul := mul_le_mul_of_nonneg_left hlog_total hcoeff_nonneg
    have hterm2 : (1 - ε) * (k : ℝ) * ((C / M) * (d : ℝ)) ≤ (ε / 8) * (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hCM hd_pos.le
      have h2 : (1 - ε) * (k : ℝ) * ((C / M) * (d : ℝ)) =
          (1 - ε) * (k : ℝ) * (C / M) * (d : ℝ) := by ring
      linarith
    have hterm3 : (1 - ε) * (k : ℝ) * ((d : ℝ) / ((k : ℝ) - 1)) ≤ (1 - ε / 2) * (d : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hk_ratio hd_pos.le
      have h2 : (1 - ε) * (k : ℝ) * ((d : ℝ) / ((k : ℝ) - 1)) =
          (1 - ε) * ((k : ℝ) / ((k : ℝ) - 1)) * (d : ℝ) := by ring
      linarith
    have hdist : (1 - ε) * (k : ℝ) *
        ((Real.log Q + Real.log M) + (C / M) * (d : ℝ) + (d : ℝ) / ((k : ℝ) - 1)) =
        R + (1 - ε) * (k : ℝ) * ((C / M) * (d : ℝ)) +
        (1 - ε) * (k : ℝ) * ((d : ℝ) / ((k : ℝ) - 1)) := by
      simp only [R]
      ring
    have hlhs : (k : ℝ) * ((1 - ε) * Real.log (Q * (N₀ : ℝ))) =
        (1 - ε) * (k : ℝ) * Real.log (Q * (N₀ : ℝ)) := by ring
    linarith

/-- Optimal `(1 - ε) ln N` inapproximability reduction from 3SAT to Set Cover: for any
`ε ∈ (0, 1)` and any `DistinctCNF3 n m` formula `φ` (with `0 < n, m`), there exists a partition
arity `k` depending only on `ε` (`2 ≤ k` and `(k : ℝ) ≤ 5 / ε`) such that for every repetition
parameter `r : ℕ`, there exist explicitly bounded `d, N₀` and a partition system
`PS : PartitionSystem (Fin N₀) (2 ^ r) k` with:
- `1 ≤ d` and `(d : ℝ) ≤ (2000 / ε ^ 4) * ((r : ℝ) * (Real.log n + Real.log m + 1) + 1)`;
- `1 ≤ N₀` and
  `(N₀ : ℝ) ≤ ((d : ℝ) * Real.log ((2 ^ r : ℝ) * (k : ℝ) + 1) + 2) / (1 - 1 / (k : ℝ)) ^ d`;
- if `φ` is satisfiable, then `(satToSetCover hm φ r PS).opt ≤ m ^ r`;
- if `val (projParallelRep (clauseVarGame hm φ) r).toGame < (ε / 4) / (k^2 * d^2)`, then
  `(satToSetCover hm φ r PS).opt > (1 - ε) * ln N * m ^ r`, where `N` is the universe size of
  `satToSetCover hm φ r PS`. -/
theorem satToSetCover_inapproximability {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (φ : DistinctCNF3 n m) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 5 / ε ∧
      ∀ r : ℕ, ∃ (d N₀ : ℕ) (PS : PartitionSystem (Fin N₀) (2 ^ r) k),
        1 ≤ d ∧
        (d : ℝ) ≤ (2000 / ε ^ 4) * ((r : ℝ) * (Real.log n + Real.log m + 1) + 1) ∧
        1 ≤ N₀ ∧
        (N₀ : ℝ) ≤ ((d : ℝ) * Real.log ((2 ^ r : ℝ) * (k : ℝ) + 1) + 2) /
          (1 - 1 / (k : ℝ)) ^ d ∧
        ((∃ σ : Fin n → Bool, ∀ j : Fin m, ∃ t : Fin 3,
            σ (φ.clauses j t).1 = (φ.clauses j t).2) →
          (satToSetCover hm φ r PS).opt ≤ m ^ r) ∧
        (val (projParallelRep (clauseVarGame hm φ) r).toGame <
            (ε / 4) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2) →
          (1 - ε) * Real.log (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ) *
            ((m ^ r : ℕ) : ℝ) < ((satToSetCover hm φ r PS).opt : ℝ)) := by
  set k : ℕ := Nat.ceil (4 / ε)
  have hk0_bounds := exists_explicit_sat_partitionSystem_params hn hm ε hε0 hε1 0
  obtain ⟨_, _, hk2, hk_le, _⟩ := hk0_bounds
  refine ⟨k, hk2, hk_le, fun r => ?_⟩
  obtain ⟨d, N₀, -, -, hd1, hd_upper, hN₀1, hN₀_le, hbound, hslack⟩ :=
    exists_explicit_sat_partitionSystem_params hn hm ε hε0 hε1 r
  obtain ⟨PS, hsound⟩ := exists_collisionFreeSound_partitionSystem (2 ^ r) k d N₀ hk2 hbound
  refine ⟨d, N₀, PS, hd1, hd_upper, hN₀1, hN₀_le, satToSetCover_completeness hm φ r PS, ?_⟩
  intro hval
  have : Nonempty (Fin r → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  have : Nonempty (Fin r → Fin n) := ⟨fun _ => ⟨0, hn⟩⟩
  have : Nonempty (Fin r → { a : Fin 3 → Bool // ∃ t : Fin 3, a t = true }) :=
    ⟨fun _ => ⟨fun _ => true, ⟨0, rfl⟩⟩⟩
  have : Nonempty (Fin N₀) := ⟨⟨0, by omega⟩⟩
  have hunif : HasUniformLeftMarginal (satLabelCover hm φ r) :=
    projParallelRep_hasUniformLeftMarginal (clauseVarGame hm φ) r
      (clauseVarGame_hasUniformLeftMarginal hm φ)
  obtain ⟨C, hC, hcard⟩ :=
    (satToSetCover hm φ r PS).exists_isCover_card_eq_opt (satToSetCover_exists_cover hm φ r PS)
  rw [← hcard]
  by_contra hnot
  push Not at hnot
  have hC_bound : (C.card : ℝ) ≤
      (1 - ε) * Real.log (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ) *
        (Fintype.card (Fin r → Fin m) : ℝ) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hnot
  have hs := labelCoverToSetCover_soundness (satLabelCover hm φ r) PS C
    ((1 - ε) * Real.log (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ)) d
    hk2 hd1 Nat.one_le_two_pow hunif hsound hC hC_bound
  have hpos : (0 : ℝ) < (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ) :=
    Nat.cast_pos.mpr (card_scUniverse_pos (satLabelCover hm φ r) PS)
  have hle : (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ) ≤
      ((n ^ r * (m ^ r) ^ k * N₀ : ℕ) : ℝ) := by
    exact_mod_cast (card_scUniverse_le (satLabelCover hm φ r) PS).trans_eq (by
      simp [Fintype.card_fin])
  have hlog : Real.log (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ) ≤
      Real.log ((n ^ r * (m ^ r) ^ k * N₀ : ℕ) : ℝ) :=
    Real.log_le_log hpos hle
  have hkc1 : (k : ℝ) *
      ((1 - ε) * Real.log (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ)) ≤
      (1 - ε / 4) * (d : ℝ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by linarith))
      (Nat.cast_nonneg k)).trans hslack
  have hkc : (k : ℝ) *
      ((1 - ε) * Real.log (Fintype.card (SCUniverse (satLabelCover hm φ r) PS) : ℝ)) /
      ((d : ℝ) + 1) ≤ 1 - ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden : (0 : ℝ) < (k : ℝ) ^ 2 * (d : ℝ) ^ 2 := by positivity
  have hval_ge : (ε / 4) / ((k : ℝ) ^ 2 * (d : ℝ) ^ 2) ≤ val (satLabelCover hm φ r).toGame :=
    le_trans (div_le_div_of_nonneg_right (by linarith) hden.le) hs
  rw [satLabelCover_val_eq] at hval_ge
  linarith

end PaperLib.Computability.Complexity.SetCoverHardness.SetCoverReduction
