module

public import PaperLib.Optimization.SubmodularityRatio.CurvatureBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extended Greedy Curvature Bounds for Submodular Maximization

Trajectory-dependent a posteriori and curvature-refined approximation bounds for unconstrained
and cardinality-constrained greedy maximization of monotone submodular set functions, proved
under standard Lean axioms:

1. **Block upper bounds and extended greedy curvature (`Optimization.extGreedyBlockUpper`,
   `Optimization.extGreedyIndexVal`, `Optimization.extGreedyValidIndices`,
   `Optimization.extGreedyCurvature`, `Optimization.extGreedyCurvatureStd`,
   `Optimization.extGreedyBound`)**: modular marginal-return block upper bounds starting from an
   intermediate greedy iterate, index-wise upper-bound profile across block boundaries and the
   terminal unconstrained iterate, extended greedy curvature $\alpha_u$, and the resulting
   approximation ratio lower bound $f(S_N) / \alpha_u$.
2. **Greedy prefixes and contracted block trajectories
   (`Optimization.IsGreedyFamilyRun.prefix_eq_budget`,
   `Optimization.greedyFamilySeq_unconstrained_eq_budget`,
   `Optimization.IsGreedyFamilyRun.contract_block_run`,
   `Optimization.totalCurvatureOn_contractSetFn_le`,
   `Optimization.elementalCurvature_contractSetFn_le`)**: exact agreement between unconstrained
   and budget-`N` greedy trajectories up to step `min N U.card`, contracted greedy dynamics on
   remaining blocks, and contraction-monotonicity of subset total and elemental curvatures.
3. **Extended greedy approximation theorems and tightening comparisons
   (`Optimization.le_extGreedyCurvature_of_approx`, `Optimization.extGreedyBound_le_ratio`,
   `Optimization.extGreedy_approx`, `Optimization.extGreedy_approx_totalCurvature`,
   `Optimization.extGreedy_approx_elementalCurvature`, `Optimization.extGreedy_totalCurvature_ge`,
   `Optimization.extGreedy_elementalCurvature_ge`)**: general extended greedy guarantee from any
   block approximation ratio $\beta > 0$, specializations to the standard $(1 - (1 - 1/N)^N)$,
   Conforti--Cornu\'ejols total-curvature, and Wang--Moran--Wang--Pan elemental-curvature block
   factors, and dominance of the curvature-refined extended bounds over the standard extended
   greedy bound.
4. **Special index evaluations and witness (`Optimization.extGreedyCurvature_one_eq`,
   `Optimization.extGreedyCurvature_twoN_eq`, `Optimization.exists_polymatroid_extGreedy_tight`)**:
   closed forms at indices `1` and `2 * N`, plus a concrete `Fin 3` polymatroid witness with
   `totalCurvature = 1` where the extended greedy bound strictly exceeds `1 - (1 - 1 / 2) ^ 2`.
-/

public section

namespace Optimization

/-! ### 1. Definitions and Basic API -/

section ExtendedGreedyDefs

/-- Modular marginal-return upper bound starting from an intermediate subset `Sprev ⊆ U` for
blocks of cardinality at most `N` inside `U`. -/
noncomputable def extGreedyBlockUpper {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U Sprev : Finset E) (N : ℕ) : ℝ :=
  f Sprev + (@Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
    (U \ Sprev).powerset).sup' ⟨∅, by simp⟩
    (fun S ↦ ∑ y ∈ S, marginalReturn f y Sprev)

/-- Definitional formula for `Optimization.extGreedyBlockUpper`. -/
theorem extGreedyBlockUpper_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U Sprev : Finset E) (N : ℕ) :
    extGreedyBlockUpper f U Sprev N =
      f Sprev + (@Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
        (U \ Sprev).powerset).sup' ⟨∅, by simp⟩
        (fun S ↦ ∑ y ∈ S, marginalReturn f y Sprev) := by rfl

/-- When `f ∅ = 0`, `extGreedyBlockUpper f U ∅ N` reduces to the maximum sum of at most `N`
singleton values in `U`. -/
theorem extGreedyBlockUpper_empty {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (U : Finset E) (N : ℕ) :
    extGreedyBlockUpper f U ∅ N =
      (@Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
        U.powerset).sup' ⟨∅, by simp⟩ (fun S ↦ ∑ y ∈ S, f {y}) := by
  rw [extGreedyBlockUpper_def, h0, zero_add]
  simp only [Finset.sdiff_empty]
  refine Finset.sup'_congr _ rfl fun S _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  exact marginalReturn_empty_of_map_empty h0 y

/-- Every subset `T ⊆ U` of cardinality at most `N` has value at most
`extGreedyBlockUpper f U Sprev N` whenever `f` is monotone and submodular on `{S | S ⊆ U}` and
`Sprev ⊆ U`. -/
theorem le_extGreedyBlockUpper {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U Sprev T : Finset E} {N : ℕ}
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hSprev : Sprev ⊆ U) (hTU : T ⊆ U) (hTN : T.card ≤ N) :
    f T ≤ extGreedyBlockUpper f U Sprev N := by
  have hlower : IsLowerSet {S : Finset E | S ⊆ U} := fun _ _ hAB hB ↦ hAB.trans hB
  have hdiff_le : f T - f Sprev ≤ ∑ y ∈ T \ Sprev, marginalReturn f y Sprev :=
    hsub.sub_le_sum_marginalReturn_of_isMonotoneOver hmono hlower
      (Finset.union_subset hSprev hTU)
  have hmem : T \ Sprev ∈ @Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
      (U \ Sprev).powerset := by
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.sdiff_subset_sdiff hTU Finset.Subset.rfl,
      (Finset.card_le_card Finset.sdiff_subset).trans hTN⟩
  have hsup : ∑ y ∈ T \ Sprev, marginalReturn f y Sprev ≤
      (@Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
        (U \ Sprev).powerset).sup' ⟨∅, by simp⟩
        (fun S ↦ ∑ y ∈ S, marginalReturn f y Sprev) :=
    Finset.le_sup' (fun S ↦ ∑ y ∈ S, marginalReturn f y Sprev) hmem
  rw [extGreedyBlockUpper_def]
  linarith

/-- Index-wise upper-bound profile for the extended greedy curvature at index `i : ℕ` with block
size `N` and block approximation factor `β`. -/
noncomputable def extGreedyIndexVal {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (N : ℕ) (β : ℝ) (i : ℕ) : ℝ :=
  @ite ℝ (∃ n, n < U.card / N ∧ i = n * N + 1) (Classical.propDecidable _)
    (extGreedyBlockUpper f U (seq (i - 1)) N)
    (@ite ℝ (∃ n, 1 ≤ n ∧ n ≤ U.card / N ∧ i = n * N) (Classical.propDecidable _)
      (f (seq (i - N)) + (f (seq i) - f (seq (i - N))) / β)
      (f (seq U.card)))

/-- Definitional formula for `Optimization.extGreedyIndexVal`. -/
theorem extGreedyIndexVal_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (N : ℕ) (β : ℝ) (i : ℕ) :
    extGreedyIndexVal f U seq N β i =
      @ite ℝ (∃ n, n < U.card / N ∧ i = n * N + 1) (Classical.propDecidable _)
        (extGreedyBlockUpper f U (seq (i - 1)) N)
        (@ite ℝ (∃ n, 1 ≤ n ∧ n ≤ U.card / N ∧ i = n * N) (Classical.propDecidable _)
          (f (seq (i - N)) + (f (seq i) - f (seq (i - N))) / β)
          (f (seq U.card))) := by rfl

/-- Valid checkpoint indices in `{1, ..., U.card}` for extended greedy curvature with block size
`N`: block starts `n * N + 1`, block ends `n * N`, and the terminal index `U.card`. -/
noncomputable def extGreedyValidIndices {E : Type*} (U : Finset E) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun i ↦ (∃ n, n < U.card / N ∧ i = n * N + 1) ∨
      (∃ n, 1 ≤ n ∧ n ≤ U.card / N ∧ i = n * N) ∨ i = U.card)
    (Classical.decPred _) (Finset.Icc 1 U.card)

/-- Definitional formula for `Optimization.extGreedyValidIndices`. -/
theorem extGreedyValidIndices_def {E : Type*} (U : Finset E) (N : ℕ) :
    extGreedyValidIndices U N =
      @Finset.filter ℕ
        (fun i ↦ (∃ n, n < U.card / N ∧ i = n * N + 1) ∨
          (∃ n, 1 ≤ n ∧ n ≤ U.card / N ∧ i = n * N) ∨ i = U.card)
        (Classical.decPred _) (Finset.Icc 1 U.card) := by rfl

/-- Membership characterization for `Optimization.extGreedyValidIndices`. -/
@[simp, grind =]
theorem mem_extGreedyValidIndices_iff {E : Type*} {U : Finset E} {N i : ℕ} :
    i ∈ extGreedyValidIndices U N ↔
      1 ≤ i ∧ i ≤ U.card ∧
        ((∃ n, n < U.card / N ∧ i = n * N + 1) ∨
          (∃ n, 1 ≤ n ∧ n ≤ U.card / N ∧ i = n * N) ∨ i = U.card) := by
  simp only [extGreedyValidIndices_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Extended greedy curvature upper bound $\alpha_u(f, U, \mathrm{seq}, Q, N, \beta)$ taken as
the minimum of `extGreedyIndexVal` over `Q` (defaulting to `f (seq U.card)` when `Q` is
empty). -/
noncomputable def extGreedyCurvature {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (Q : Finset ℕ) (N : ℕ) (β : ℝ) : ℝ :=
  if h : Q.Nonempty then Q.inf' h (extGreedyIndexVal f U seq N β) else f (seq U.card)

/-- Definitional formula for `Optimization.extGreedyCurvature`. -/
theorem extGreedyCurvature_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (Q : Finset ℕ) (N : ℕ) (β : ℝ) :
    extGreedyCurvature f U seq Q N β =
      if h : Q.Nonempty then Q.inf' h (extGreedyIndexVal f U seq N β) else f (seq U.card) := by
  rfl

/-- Standard extended greedy curvature $\alpha_u$ instantiated with the classical greedy block
factor $\beta = 1 - (1 - 1 / N)^N$. -/
noncomputable def extGreedyCurvatureStd {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (Q : Finset ℕ) (N : ℕ) : ℝ :=
  extGreedyCurvature f U seq Q N (1 - (1 - 1 / (N : ℝ)) ^ N)

/-- Definitional formula for `Optimization.extGreedyCurvatureStd`. -/
theorem extGreedyCurvatureStd_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) (Q : Finset ℕ) (N : ℕ) :
    extGreedyCurvatureStd f U seq Q N =
      extGreedyCurvature f U seq Q N (1 - (1 - 1 / (N : ℝ)) ^ N) := by rfl

/-- Extended greedy approximation ratio lower bound $f(S_N) / \alpha_u$, defaulting to `1` when
`αu ≤ 0`. -/
noncomputable def extGreedyBound {E : Type*} (f : Finset E → ℝ) (seq : ℕ → Finset E)
    (N : ℕ) (αu : ℝ) : ℝ :=
  if 0 < αu then f (seq N) / αu else 1

/-- Definitional formula for `Optimization.extGreedyBound`. -/
theorem extGreedyBound_def {E : Type*} (f : Finset E → ℝ) (seq : ℕ → Finset E)
    (N : ℕ) (αu : ℝ) :
    extGreedyBound f seq N αu = if 0 < αu then f (seq N) / αu else 1 := by rfl

/-- For `0 ≤ f (seq N)`, `extGreedyBound f seq N` is antitone on positive upper bounds `αu`. -/
theorem extGreedyBound_antitone {E : Type*} {f : Finset E → ℝ} {seq : ℕ → Finset E}
    {N : ℕ} {α₁ α₂ : ℝ} (hfN : 0 ≤ f (seq N)) (hα1 : 0 < α₁) (hα12 : α₁ ≤ α₂) :
    extGreedyBound f seq N α₂ ≤ extGreedyBound f seq N α₁ := by
  have hα2 : 0 < α₂ := hα1.trans_le hα12
  simp only [extGreedyBound_def, hα1, hα2, ↓reduceIte]
  exact div_le_div_of_nonneg_left hfN hα1 hα12

end ExtendedGreedyDefs

/-! ### 2. Prefix Equivalence and Contracted Block Greedy Dynamics -/

section PrefixAndContraction

private lemma greedyUnconstrained_card_and_cand {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut) :
    ∀ i ≤ U.card, (seq i).card = i ∧
      (i < U.card → (greedyCandidates U {S : Finset E | S ⊆ U} (seq i)).Nonempty) := by
  let ℱᵤ : Set (Finset E) := {S : Finset E | S ⊆ U}
  have hcand_of : ∀ i < U.card, (seq i).card = i →
      (greedyCandidates U ℱᵤ (seq i)).Nonempty := by
    intro i hi hcard
    have hsdiff : (U \ seq i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hle : U.card ≤ (seq i).card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨x, hx⟩ := hsdiff
    rw [Finset.mem_sdiff] at hx
    exact ⟨x, mem_greedyCandidates_iff.mpr
      ⟨hx.1, hx.2, Finset.insert_subset_iff.mpr ⟨hx.1, hrun.seq_subset i⟩⟩⟩
  have hcard : ∀ i ≤ U.card, (seq i).card = i := by
    intro i hi
    induction i with
    | zero => simp [hrun.1]
    | succ j ih =>
      have hj : j < U.card := hi
      have hjle : j ≤ U.card := hj.le
      rw [(hrun.2.1 j).card_eq_succ (hcand_of j hj (ih hjle)), ih hjle]
  exact fun i hi ↦ ⟨hcard i hi, fun hlt ↦ hcand_of i hlt (hcard i hi)⟩

private lemma greedyUnconstrained_seq_card_eq {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut) :
    seq U.card = U :=
  Finset.eq_of_subset_of_card_le (hrun.seq_subset U.card)
    (greedyUnconstrained_card_and_cand hrun U.card le_rfl).1.ge

private lemma greedyCandidates_unconstrained_eq_budget {E : Type*} [DecidableEq E]
    (U S : Finset E) {N : ℕ} (hScard : S.card < N) :
    greedyCandidates U {A : Finset E | A ⊆ U ∧ A.card ≤ N} S =
      greedyCandidates U {A : Finset E | A ⊆ U} S := by
  ext ℓ
  simp only [mem_greedyCandidates_iff]
  constructor
  · exact fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩
  · intro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_⟩
    rw [Finset.card_insert_of_notMem h2]
    omega

private lemma greedyCandidates_budget_empty_at_min {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut) (N : ℕ) :
    greedyCandidates U {S : Finset E | S ⊆ U ∧ S.card ≤ N} (seq (min N U.card)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ℓ hℓ
  have hm := mem_greedyCandidates_iff.mp hℓ
  have hcard : (seq (min N U.card)).card = min N U.card :=
    (greedyUnconstrained_card_and_cand hrun (min N U.card) (min_le_right _ _)).1
  have hins : (insert ℓ (seq (min N U.card))).card = min N U.card + 1 := by
    rw [Finset.card_insert_of_notMem hm.2.1, hcard]
  have h1 : min N U.card + 1 ≤ N := hins ▸ hm.2.2.2
  have h2 : min N U.card + 1 ≤ U.card := hins ▸ Finset.card_le_card hm.2.2.1
  omega

/-- Truncating an unconstrained greedy run `hrun` over `U` at step `min N U.card` produces a
valid cardinality-`N` constrained greedy run
`(fun i ↦ seq (min i (min N U.card)), seq (min N U.card))`. -/
theorem IsGreedyFamilyRun.prefix_eq_budget {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut) (N : ℕ) :
    IsGreedyFamilyRun f U {S : Finset E | S ⊆ U ∧ S.card ≤ N}
      (fun i ↦ seq (min i (min N U.card))) (seq (min N U.card)) := by
  let M : ℕ := min N U.card
  let ℱN : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ N}
  have hstop : greedyCandidates U ℱN (seq M) = ∅ :=
    greedyCandidates_budget_empty_at_min hrun N
  refine ⟨by simp [hrun.1], fun i ↦ ?_, M, ?_, ?_⟩
  · change IsGreedyFamilyStep f U ℱN (seq (min i M)) (seq (min (i + 1) M))
    by_cases hi : i < M
    · have hmin1 : min i M = i := min_eq_left hi.le
      have hmin2 : min (i + 1) M = i + 1 := min_eq_left hi
      rw [hmin1, hmin2]
      have hcard_i : (seq i).card = i :=
        (greedyUnconstrained_card_and_cand hrun i (hi.le.trans (min_le_right _ _))).1
      have hcand_eq := greedyCandidates_unconstrained_eq_budget U (seq i)
        (by rw [hcard_i]; exact lt_of_lt_of_le hi (min_le_left _ _))
      rcases isGreedyFamilyStep_iff.mp (hrun.2.1 i) with ⟨hemp, heq⟩ | ⟨m, hm, heq, hmax⟩
      · rw [isGreedyFamilyStep_iff]
        exact Or.inl ⟨by rwa [hcand_eq], heq⟩
      · rw [isGreedyFamilyStep_iff]
        exact Or.inr ⟨m, by rwa [hcand_eq], heq, fun y hy ↦ hmax y (hcand_eq ▸ hy)⟩
    · have hmin1 : min i M = M := min_eq_right (Nat.le_of_not_gt hi)
      have hmin2 : min (i + 1) M = M :=
        min_eq_right (Nat.le_trans (Nat.le_of_not_gt hi) (Nat.le_succ i))
      rw [hmin1, hmin2]
      exact Or.inl ⟨hstop, rfl⟩
  · change greedyCandidates U ℱN (seq (min M M)) = ∅
    simpa [min_self] using hstop
  · change seq M = seq (min M M)
    simp [min_self]

/-- The canonical functional unconstrained greedy sequence `greedyFamilySeq` agrees identically
with the cardinality-`N` constrained greedy sequence for all `i ≤ N`, and at `min N U.card`
equals the canonical budget-`N` output `greedyFamilyOut`. -/
theorem greedyFamilySeq_unconstrained_eq_budget {E : Type*} [DecidableEq E]
    (f : Finset E → ℝ) (U : Finset E) (N : ℕ) :
    (∀ i ≤ N, greedyFamilySeq f U {S : Finset E | S ⊆ U} i =
        greedyFamilySeq f U {S : Finset E | S ⊆ U ∧ S.card ≤ N} i) ∧
      greedyFamilySeq f U {S : Finset E | S ⊆ U} (min N U.card) =
        greedyFamilyOut f U {S : Finset E | S ⊆ U ∧ S.card ≤ N} := by
  let ℱᵤ : Set (Finset E) := {S : Finset E | S ⊆ U}
  let ℱN : Set (Finset E) := {S : Finset E | S ⊆ U ∧ S.card ≤ N}
  let seq₁ := greedyFamilySeq f U ℱᵤ
  let seq₂ := greedyFamilySeq f U ℱN
  have hrun₁ := greedyFamilyOut_isGreedyFamilyRun f U ℱᵤ
  have hprefix : ∀ i ≤ min N U.card, seq₁ i = seq₂ i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ j ih =>
      have hj : j < min N U.card := hi
      have hcard_j : (seq₁ j).card = j :=
        (greedyUnconstrained_card_and_cand hrun₁ j (hj.le.trans (min_le_right _ _))).1
      have hcand_eq := greedyCandidates_unconstrained_eq_budget U (seq₁ j)
        (by rw [hcard_j]; exact lt_of_lt_of_le hj (min_le_left _ _))
      change greedyFamilyStep f U ℱᵤ (seq₁ j) = greedyFamilyStep f U ℱN (seq₂ j)
      rw [← ih hj.le, greedyFamilyStep_def, greedyFamilyStep_def, hcand_eq]
  have hstop₁ : ∀ d : ℕ, seq₁ (U.card + d) = seq₁ U.card := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hfull : seq₁ (U.card + d) = U := by
        rw [ih]
        exact greedyUnconstrained_seq_card_eq hrun₁
      have hemp : greedyCandidates U ℱᵤ (seq₁ (U.card + d)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ℓ hℓ
        have hm := mem_greedyCandidates_iff.mp hℓ
        rw [hfull] at hm
        exact hm.2.1 hm.1
      change greedyFamilyStep f U ℱᵤ (seq₁ (U.card + d)) = seq₁ U.card
      rw [greedyFamilyStep_of_candidates_empty f U ℱᵤ hemp, ih]
  have hstop₂_gen : ∀ k : ℕ, greedyCandidates U ℱN (seq₂ k) = ∅ →
      ∀ d : ℕ, seq₂ (k + d) = seq₂ k := by
    intro k hk d
    induction d with
    | zero => rfl
    | succ d ih =>
      change greedyFamilyStep f U ℱN (seq₂ (k + d)) = seq₂ k
      rw [greedyFamilyStep_of_candidates_empty f U ℱN (by rwa [ih]), ih]
  have hstop_min : greedyCandidates U ℱN (seq₂ (min N U.card)) = ∅ := by
    rw [← hprefix (min N U.card) le_rfl]
    exact greedyCandidates_budget_empty_at_min hrun₁ N
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · change seq₁ i = seq₂ i
    by_cases hiU : i ≤ U.card
    · exact hprefix i (le_min hi hiU)
    · have hUi : U.card ≤ i := Nat.le_of_not_ge hiU
      have hUN : U.card ≤ N := hUi.trans hi
      have hmin_eq : min N U.card = U.card := min_eq_right hUN
      have h1 : seq₁ i = seq₁ U.card := by
        rw [← Nat.add_sub_of_le hUi, hstop₁ (i - U.card)]
      have h2 : seq₂ i = seq₂ U.card := by
        rw [← Nat.add_sub_of_le hUi, hstop₂_gen U.card (hmin_eq ▸ hstop_min) (i - U.card)]
      rw [h1, h2]
      exact hprefix U.card (le_min hUN le_rfl)
  · rw [greedyFamilyOut_def]
    change seq₁ (min N U.card) = seq₂ U.card
    have hcard_eq : min N U.card + (U.card - min N U.card) = U.card :=
      Nat.add_sub_of_le (min_le_right N U.card)
    rw [show seq₂ U.card = seq₂ (min N U.card + (U.card - min N U.card)) by rw [hcard_eq],
      hstop₂_gen (min N U.card) hstop_min (U.card - min N U.card),
      hprefix (min N U.card) le_rfl]

/-- Contracting an unconstrained greedy run `hrun` after `k` steps yields a valid unconstrained
greedy run of `(contractSetFn f (seq k))` on `U \ seq k`. When `k + N ≤ U.card`, the remaining
pool has cardinality at least `N` and the contracted run gains `f (seq (k + N)) - f (seq k)` at
step `N`. -/
theorem IsGreedyFamilyRun.contract_block_run {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut) (k N : ℕ) :
    IsGreedyFamilyRun (contractSetFn f (seq k)) (U \ seq k) {S : Finset E | S ⊆ U \ seq k}
        (fun r ↦ seq (k + r) \ seq k) (seqOut \ seq k) ∧
      (k + N ≤ U.card →
        N ≤ (U \ seq k).card ∧
        seq (k + min N (U \ seq k).card) \ seq k = seq (k + N) \ seq k ∧
        contractSetFn f (seq k) (seq (k + N) \ seq k) = f (seq (k + N)) - f (seq k)) := by
  let C : Finset E := seq k
  let U' : Finset E := U \ C
  let f' : Finset E → ℝ := contractSetFn f C
  let ℱ' : Set (Finset E) := {S : Finset E | S ⊆ U'}
  let ℱᵤ : Set (Finset E) := {S : Finset E | S ⊆ U}
  let seq' : ℕ → Finset E := fun r ↦ seq (k + r) \ C
  have hcand_eq : ∀ r : ℕ,
      greedyCandidates U' ℱ' (seq' r) = greedyCandidates U ℱᵤ (seq (k + r)) := by
    intro r
    have hCsub : C ⊆ seq (k + r) := hrun.seq_mono (Nat.le_add_right k r)
    ext ℓ
    simp only [mem_greedyCandidates_iff, ℱ', ℱᵤ, U', seq', Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hℓU, hℓC⟩, hℓdiff, _⟩
      have hℓnot : ℓ ∉ seq (k + r) := fun h ↦ hℓdiff ⟨h, hℓC⟩
      exact ⟨hℓU, hℓnot, Finset.insert_subset_iff.mpr ⟨hℓU, hrun.seq_subset (k + r)⟩⟩
    · rintro ⟨hℓU, hℓnot, _⟩
      have hℓC : ℓ ∉ C := fun h ↦ hℓnot (hCsub h)
      refine ⟨⟨hℓU, hℓC⟩, fun h ↦ hℓnot h.1,
        Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hℓU, hℓC⟩,
          Finset.sdiff_subset_sdiff (hrun.seq_subset (k + r)) Finset.Subset.rfl⟩⟩
  have hmr_eq : ∀ r y, marginalReturn f' y (seq' r) = marginalReturn f y (seq (k + r)) := by
    intro r y
    have hCsub : C ⊆ seq (k + r) := hrun.seq_mono (Nat.le_add_right k r)
    rw [show f' = contractSetFn f C from rfl, marginalReturn_contractSetFn,
      show seq' r ∪ C = seq (k + r) from Finset.sdiff_union_of_subset hCsub]
  have hsteps : ∀ r, IsGreedyFamilyStep f' U' ℱ' (seq' r) (seq' (r + 1)) := by
    intro r
    rw [isGreedyFamilyStep_iff]
    rcases (isGreedyFamilyStep_iff.mp (hrun.2.1 (k + r))) with ⟨hemp, heq⟩ | ⟨m, hm, heq, hmax⟩
    · refine Or.inl ⟨by rw [hcand_eq r, hemp], ?_⟩
      dsimp [seq']
      rw [show k + (r + 1) = k + r + 1 by omega, heq]
    · have hmC : m ∉ C := fun h ↦
        (mem_greedyCandidates_iff.mp hm).2.1 (hrun.seq_mono (Nat.le_add_right k r) h)
      refine Or.inr ⟨m, by rw [hcand_eq r]; exact hm, ?_, ?_⟩
      · dsimp [seq']
        rw [show k + (r + 1) = k + r + 1 by omega, heq, Finset.insert_sdiff_of_notMem _ hmC]
      · intro y hy
        rw [hmr_eq r y, hmr_eq r m]
        exact hmax y (hcand_eq r ▸ hy)
  have hterm : ∃ r₀, greedyCandidates U' ℱ' (seq' r₀) = ∅ ∧ seqOut \ C = seq' r₀ := by
    obtain ⟨k₀, hcand_k₀, hseqOut⟩ := hrun.2.2
    have hfix : ∀ j ≥ k₀, seq j = seq k₀ := by
      intro j hj
      have hadd : ∀ d : ℕ, seq (k₀ + d) = seq k₀ := by
        intro d
        induction d with
        | zero => rfl
        | succ d ih =>
          rcases hrun.2.1 (k₀ + d) with ⟨_, heq⟩ | ⟨m, hm, _⟩
          · exact heq.trans ih
          · rw [ih, hcand_k₀] at hm
            exact False.elim (Finset.notMem_empty m hm)
      rw [← Nat.add_sub_of_le hj]
      exact hadd (j - k₀)
    by_cases hkk₀ : k ≤ k₀
    · refine ⟨k₀ - k, ?_, ?_⟩
      · rw [hcand_eq (k₀ - k), Nat.add_sub_of_le hkk₀]
        exact hcand_k₀
      · dsimp [seq']
        rw [Nat.add_sub_of_le hkk₀, hseqOut]
    · have hk₀k : k₀ ≤ k := Nat.le_of_not_ge hkk₀
      refine ⟨0, ?_, ?_⟩
      · rw [hcand_eq 0, add_zero, hfix k hk₀k]
        exact hcand_k₀
      · dsimp [seq']
        rw [hseqOut, hfix k hk₀k]
  refine ⟨⟨by simp, hsteps, hterm⟩, fun hkN ↦ ?_⟩
  have hcard_k : (seq k).card = k :=
    (greedyUnconstrained_card_and_cand hrun k (Nat.le_trans (Nat.le_add_right k N) hkN)).1
  have hUdiff : (U \ seq k).card = U.card - k := by
    rw [Finset.card_sdiff_of_subset (hrun.seq_subset k), hcard_k]
  have hN_le : N ≤ (U \ seq k).card := by omega
  have hCsubN : seq k ⊆ seq (k + N) := hrun.seq_mono (Nat.le_add_right k N)
  refine ⟨hN_le, by rw [min_eq_left hN_le], ?_⟩
  rw [contractSetFn_def, Finset.sdiff_union_of_subset hCsubN]

/-- Contraction preserves monotonicity over the restricted domain `{S | S ⊆ U \ C}`. -/
private lemma isMonotoneOver_contractSetFn {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U C : Finset E} (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U}) (hCU : C ⊆ U) :
    IsMonotoneOver (contractSetFn f C) {S : Finset E | S ⊆ U \ C} := by
  intro A B hA hB hAB
  rw [contractSetFn_def, contractSetFn_def]
  exact sub_le_sub_right (hmono (Finset.union_subset (hA.trans Finset.sdiff_subset) hCU)
    (Finset.union_subset (hB.trans Finset.sdiff_subset) hCU)
    (Finset.union_subset_union_left hAB)) (f C)

/-- Contraction preserves submodularity over the restricted domain `{S | S ⊆ U \ C}`. -/
private lemma isSubmodularOver_contractSetFn {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U C : Finset E} (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U}) (hCU : C ⊆ U) :
    IsSubmodularOver (contractSetFn f C) {S : Finset E | S ⊆ U \ C} := by
  intro S T i hST hiT hiTmem
  have hiU : i ∈ U \ C := hiTmem (Finset.mem_insert_self i T)
  have hiC : i ∉ C := (Finset.mem_sdiff.mp hiU).2
  rw [marginalReturn_contractSetFn, marginalReturn_contractSetFn]
  refine hsub (Finset.union_subset_union_left hST) (by simp [hiT, hiC]) ?_
  rw [← Finset.insert_union]
  exact Finset.union_subset (hiTmem.trans Finset.sdiff_subset) hCU

/-- Contracting `f` by `C ⊆ U` cannot increase subset total curvature when `0 ≤ f ∅` and `f` is
monotone and submodular on `{S | S ⊆ U}`. -/
theorem totalCurvatureOn_contractSetFn_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U C : Finset E} (h0 : 0 ≤ f ∅) (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U}) (hCU : C ⊆ U) :
    totalCurvatureOn (contractSetFn f C) (U \ C) ≤ totalCurvatureOn f U := by
  let g : Finset E → ℝ := contractSetFn f C
  let U' : Finset E := U \ C
  let act := U'.filter (fun e ↦ 0 < g {e})
  rw [totalCurvatureOn_def]
  change (if h : act.Nonempty then
      1 - act.inf' h (fun e ↦ marginalReturn g e (U' \ {e}) / g {e}) else 0) ≤
    totalCurvatureOn f U
  by_cases hne : act.Nonempty
  · simp only [hne, ↓reduceDIte]
    have hle : 1 - totalCurvatureOn f U ≤
        act.inf' hne (fun e ↦ marginalReturn g e (U' \ {e}) / g {e}) := by
      rw [Finset.le_inf'_iff]
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heU', he_pos⟩
      rcases Finset.mem_sdiff.mp heU' with ⟨heU, heC⟩
      have hg_eq : g {e} = marginalReturn f e C := by
        dsimp [g]
        rw [contractSetFn_def, Finset.singleton_union, marginalReturn_def]
      have hge_le : g {e} ≤ f {e} := by
        rw [hg_eq]
        have hmr := hsub (Finset.empty_subset C) heC
          (Finset.insert_subset_iff.mpr ⟨heU, hCU⟩)
        rw [marginalReturn_empty] at hmr
        linarith
      have hfe_pos : 0 < f {e} := lt_of_lt_of_le he_pos hge_le
      have hunion : (U' \ {e}) ∪ C = U \ {e} := by
        ext x
        simp only [U', Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro (⟨⟨hxU, _⟩, hxe⟩ | hxC)
          · exact ⟨hxU, hxe⟩
          · exact ⟨hCU hxC, fun hxe ↦ heC (hxe ▸ hxC)⟩
        · rintro ⟨hxU, hxe⟩
          by_cases hxC : x ∈ C
          · exact Or.inr hxC
          · exact Or.inl ⟨⟨hxU, hxC⟩, hxe⟩
      have hmr_g : marginalReturn g e (U' \ {e}) = marginalReturn f e (U \ {e}) := by
        dsimp [g]
        rw [marginalReturn_contractSetFn, hunion]
      have hmr_nn : 0 ≤ marginalReturn f e (U \ {e}) := by
        rw [marginalReturn_def, sub_nonneg]
        refine hmono Finset.sdiff_subset ?_ (Finset.subset_insert e (U \ {e}))
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact heU
        · exact (Finset.mem_sdiff.mp hx').1
      have hact_f : e ∈ U.filter (fun x ↦ 0 < f {x}) := Finset.mem_filter.mpr ⟨heU, hfe_pos⟩
      have hne_f : (U.filter (fun x ↦ 0 < f {x})).Nonempty := ⟨e, hact_f⟩
      have htc : 1 - totalCurvatureOn f U ≤ marginalReturn f e (U \ {e}) / f {e} := by
        rw [totalCurvatureOn_def]
        simp only [hne_f, ↓reduceDIte, sub_sub_cancel]
        exact Finset.inf'_le _ hact_f
      have hdiv : marginalReturn f e (U \ {e}) / f {e} ≤ marginalReturn f e (U \ {e}) / g {e} :=
        div_le_div_of_nonneg_left hmr_nn he_pos hge_le
      rw [hmr_g]
      exact htc.trans hdiv
    linarith
  · simp only [hne, ↓reduceDIte]
    exact totalCurvatureOn_nonneg h0 hsub

/-- Contracting `f` by `C ⊆ U` cannot increase elemental curvature when `f` is monotone on
`{S | S ⊆ U}`. -/
theorem elementalCurvature_contractSetFn_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U C : Finset E} (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U}) (hCU : C ⊆ U) :
    elementalCurvature (contractSetFn f C) (U \ C) ≤ elementalCurvature f U := by
  let g : Finset E → ℝ := contractSetFn f C
  let U' : Finset E := U \ C
  let act := @Finset.filter (Finset E × E × E)
    (fun p ↦ p.2.1 ∉ p.1 ∧ p.2.2 ∉ p.1 ∧ p.2.1 ≠ p.2.2 ∧ 0 < marginalReturn g p.2.1 p.1)
    (Classical.decPred _) (U'.powerset ×ˢ (U' ×ˢ U'))
  rw [elementalCurvature_def]
  change (if h : act.Nonempty then
      act.sup' h (fun p ↦ marginalReturn g p.2.1 (insert p.2.2 p.1) / marginalReturn g p.2.1 p.1)
    else 0) ≤ elementalCurvature f U
  by_cases hne : act.Nonempty
  · simp only [hne, ↓reduceDIte, Finset.sup'_le_iff]
    intro p hp
    simp only [act, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    rcases hp with ⟨⟨hSU', hy1', hy2'⟩, hy1S, hy2S, hne12, hpos⟩
    rcases Finset.mem_sdiff.mp hy1' with ⟨hy1U, hy1C⟩
    rcases Finset.mem_sdiff.mp hy2' with ⟨hy2U, hy2C⟩
    have hSC_U : p.1 ∪ C ⊆ U := Finset.union_subset (hSU'.trans Finset.sdiff_subset) hCU
    have hy1SC : p.2.1 ∉ p.1 ∪ C := by simp [hy1S, hy1C]
    have hy2SC : p.2.2 ∉ p.1 ∪ C := by simp [hy2S, hy2C]
    have hmr1 : marginalReturn g p.2.1 p.1 = marginalReturn f p.2.1 (p.1 ∪ C) := by
      dsimp [g]; rw [marginalReturn_contractSetFn]
    have hmr2 : marginalReturn g p.2.1 (insert p.2.2 p.1) =
        marginalReturn f p.2.1 (insert p.2.2 (p.1 ∪ C)) := by
      dsimp [g]; rw [marginalReturn_contractSetFn, Finset.insert_union]
    have hact_f : (p.1 ∪ C, p.2.1, p.2.2) ∈ @Finset.filter (Finset E × E × E)
        (fun q ↦ q.2.1 ∉ q.1 ∧ q.2.2 ∉ q.1 ∧ q.2.1 ≠ q.2.2 ∧ 0 < marginalReturn f q.2.1 q.1)
        (Classical.decPred _) (U.powerset ×ˢ (U ×ˢ U)) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨hSC_U, hy1U, hy2U⟩, hy1SC, hy2SC, hne12, hmr1 ▸ hpos⟩
    have hne_f : (@Finset.filter (Finset E × E × E)
        (fun q ↦ q.2.1 ∉ q.1 ∧ q.2.2 ∉ q.1 ∧ q.2.1 ≠ q.2.2 ∧ 0 < marginalReturn f q.2.1 q.1)
        (Classical.decPred _) (U.powerset ×ˢ (U ×ˢ U))).Nonempty := ⟨_, hact_f⟩
    rw [hmr1, hmr2, elementalCurvature_def]
    simp only [hne_f, ↓reduceDIte]
    exact Finset.le_sup'
      (fun q ↦ marginalReturn f q.2.1 (insert q.2.2 q.1) / marginalReturn f q.2.1 q.1) hact_f
  · simp only [hne, ↓reduceDIte]
    exact elementalCurvature_nonneg hmono

end PrefixAndContraction

/-! ### 3. Extended Greedy Curvature Bounds and Comparisons -/

section ExtendedGreedyBounds

/-- Enlarging the checkpoint index set `Q₁ ⊆ Q₂` (with `Q₁` nonempty) tightens
`extGreedyCurvature`. -/
theorem extGreedyCurvature_mono_subset {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) {Q₁ Q₂ : Finset ℕ} (hQ₁₂ : Q₁ ⊆ Q₂)
    (hQ₁ : Q₁.Nonempty) (N : ℕ) (β : ℝ) :
    extGreedyCurvature f U seq Q₂ N β ≤ extGreedyCurvature f U seq Q₁ N β := by
  have hQ₂ : Q₂.Nonempty := hQ₁.mono hQ₁₂
  simp only [extGreedyCurvature_def, hQ₁, hQ₂, ↓reduceDIte]
  exact Finset.inf'_mono (extGreedyIndexVal f U seq N β) hQ₁₂ hQ₁

/-- Increasing the block approximation factor `β₁ ≤ β₂` (with `0 < β₁`) tightens
`extGreedyCurvature` downward whenever `f` is monotone on `{S | S ⊆ U}` along an unconstrained
greedy run. -/
theorem extGreedyCurvature_antitone_beta {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (Q : Finset ℕ) (N : ℕ) {β₁ β₂ : ℝ} (hβ1 : 0 < β₁) (hβ12 : β₁ ≤ β₂) :
    extGreedyCurvature f U seq Q N β₂ ≤ extGreedyCurvature f U seq Q N β₁ := by
  by_cases hQ : Q.Nonempty
  · simp only [extGreedyCurvature_def, hQ, ↓reduceDIte, Finset.le_inf'_iff]
    intro i hi
    refine (Finset.inf'_le (extGreedyIndexVal f U seq N β₂) hi).trans ?_
    rw [extGreedyIndexVal_def, extGreedyIndexVal_def]
    split_ifs
    · exact le_rfl
    · have hdiff_nn : 0 ≤ f (seq i) - f (seq (i - N)) := sub_nonneg.mpr
        (hmono (hrun.seq_subset (i - N)) (hrun.seq_subset i) (hrun.seq_mono (Nat.sub_le i N)))
      exact add_le_add_right (div_le_div_of_nonneg_left hdiff_nn hβ1 hβ12) _
    · exact le_rfl
  · simp [extGreedyCurvature_def, hQ]

/-- For `0 ≤ f (seq N)`, enlarging the checkpoint index set `Q₁ ⊆ Q₂` (with `Q₁` nonempty and
`0 < extGreedyCurvature f U seq Q₂ N β`) improves the lower bound `extGreedyBound`. -/
theorem extGreedyBound_mono_subset {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {Q₁ Q₂ : Finset ℕ} {N : ℕ} {β : ℝ}
    (hfN : 0 ≤ f (seq N)) (hQ₁₂ : Q₁ ⊆ Q₂) (hQ₁ : Q₁.Nonempty)
    (hpos : 0 < extGreedyCurvature f U seq Q₂ N β) :
    extGreedyBound f seq N (extGreedyCurvature f U seq Q₁ N β) ≤
      extGreedyBound f seq N (extGreedyCurvature f U seq Q₂ N β) :=
  extGreedyBound_antitone hfN hpos (extGreedyCurvature_mono_subset f U seq hQ₁₂ hQ₁ N β)

/-- **General Extended Greedy Curvature Upper Bound**: under monotonicity and submodularity on
`{S | S ⊆ U}`, if every block `n < U.card / N` achieves approximation ratio `β > 0` on
`contractSetFn f (seq (n * N))`, then `f T ≤ extGreedyCurvature f U seq Q N β` for all `T ⊆ U`
with `T.card ≤ N` and any valid checkpoint subset `Q ⊆ extGreedyValidIndices U N`. -/
theorem le_extGreedyCurvature_of_approx {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ} {β : ℝ}
    (_hN : 1 ≤ N) (_hNU : N ≤ U.card)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (_hQ : Q ⊆ extGreedyValidIndices U N) (hβ : 0 < β)
    (hblock : ∀ n < U.card / N, ∀ T' ⊆ U \ seq (n * N), T'.card ≤ N →
      β * contractSetFn f (seq (n * N)) T' ≤
        contractSetFn f (seq (n * N)) (seq ((n + 1) * N) \ seq (n * N)))
    {T : Finset E} (hTU : T ⊆ U) (hTN : T.card ≤ N) :
    f T ≤ extGreedyCurvature f U seq Q N β := by
  have hfull : seq U.card = U := greedyUnconstrained_seq_card_eq hrun
  have hT_le_full : f T ≤ f (seq U.card) :=
    hmono hTU (hrun.seq_subset U.card) (by rw [hfull]; exact hTU)
  rw [extGreedyCurvature_def]
  by_cases hQne : Q.Nonempty
  · simp only [hQne, ↓reduceDIte, Finset.le_inf'_iff]
    intro i hiQ
    rw [extGreedyIndexVal_def]
    split_ifs with h1 h2
    · exact le_extGreedyBlockUpper hmono hsub (hrun.seq_subset (i - 1)) hTU hTN
    · rcases h2 with ⟨n, hn1, hn_div, rfl⟩
      let m : ℕ := n - 1
      have hm_lt : m < U.card / N := by omega
      have hmN : m * N = n * N - N := by rw [Nat.sub_mul, one_mul]
      have hm1N : (m + 1) * N = n * N := by rw [Nat.sub_add_cancel hn1]
      have hT'_sub : T \ seq (m * N) ⊆ U \ seq (m * N) :=
        Finset.sdiff_subset_sdiff hTU Finset.Subset.rfl
      have hT'_card : (T \ seq (m * N)).card ≤ N :=
        (Finset.card_le_card Finset.sdiff_subset).trans hTN
      have hbl := hblock m hm_lt (T \ seq (m * N)) hT'_sub hT'_card
      have hcon_T : f T - f (seq (m * N)) ≤ contractSetFn f (seq (m * N)) (T \ seq (m * N)) := by
        rw [contractSetFn_def, Finset.sdiff_union_self_eq_union]
        exact sub_le_sub_right
          (hmono hTU (Finset.union_subset hTU (hrun.seq_subset (m * N))) Finset.subset_union_left)
          (f (seq (m * N)))
      have hcon_seq : contractSetFn f (seq (m * N)) (seq ((m + 1) * N) \ seq (m * N)) =
          f (seq (n * N)) - f (seq (m * N)) := by
        rw [contractSetFn_def, hm1N,
          Finset.sdiff_union_of_subset (hrun.seq_mono (Nat.mul_le_mul_right N (Nat.sub_le n 1)))]
      have hmul : β * (f T - f (seq (m * N))) ≤ f (seq (n * N)) - f (seq (m * N)) :=
        (mul_le_mul_of_nonneg_left hcon_T hβ.le).trans (hbl.trans_eq hcon_seq)
      have hdiv : f T - f (seq (m * N)) ≤ (f (seq (n * N)) - f (seq (m * N))) / β :=
        (le_div_iff₀' hβ).mpr hmul
      rw [← hmN]
      linarith
    · exact hT_le_full
  · simp only [hQne, ↓reduceDIte]
    exact hT_le_full

/-- **Extended Greedy Approximation Ratio Bound**: under the hypotheses of
`le_extGreedyCurvature_of_approx` together with `0 ≤ f ∅`, every `T ⊆ U` with `T.card ≤ N`
satisfies `extGreedyBound f seq N (extGreedyCurvature f U seq Q N β) * f T ≤ f (seq N)`. -/
theorem extGreedyBound_le_ratio {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ} {β : ℝ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : 0 ≤ f ∅)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hQ : Q ⊆ extGreedyValidIndices U N) (hβ : 0 < β)
    (hblock : ∀ n < U.card / N, ∀ T' ⊆ U \ seq (n * N), T'.card ≤ N →
      β * contractSetFn f (seq (n * N)) T' ≤
        contractSetFn f (seq (n * N)) (seq ((n + 1) * N) \ seq (n * N)))
    {T : Finset E} (hTU : T ⊆ U) (hTN : T.card ≤ N) :
    extGreedyBound f seq N (extGreedyCurvature f U seq Q N β) * f T ≤ f (seq N) := by
  have hle := le_extGreedyCurvature_of_approx hN hNU hmono hsub hrun hQ hβ hblock hTU hTN
  have h0T : 0 ≤ f T := h0.trans (hmono (Finset.empty_subset U) hTU (Finset.empty_subset T))
  have hfN : 0 ≤ f (seq N) :=
    h0.trans (hmono (Finset.empty_subset U) (hrun.seq_subset N) (Finset.empty_subset _))
  let αu : ℝ := extGreedyCurvature f U seq Q N β
  change extGreedyBound f seq N αu * f T ≤ f (seq N)
  rw [extGreedyBound_def]
  by_cases hpos : 0 < αu
  · simp only [hpos, ↓reduceIte]
    calc (f (seq N) / αu) * f T ≤ (f (seq N) / αu) * αu :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hfN hpos.le)
      _ = f (seq N) := div_mul_cancel₀ _ hpos.ne'
  · simp only [hpos, ↓reduceIte, one_mul]
    have hαu_le : αu ≤ 0 := not_lt.mp hpos
    have hTf0 : f T = 0 := le_antisymm (hle.trans hαu_le) h0T
    rw [hTf0]
    exact hfN

private lemma fundamentalBound_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < 1 - (1 - 1 / (N : ℝ)) ^ N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbase_nn : 0 ≤ 1 - 1 / (N : ℝ) := by
    rw [sub_nonneg, div_le_one hN_pos]
    exact_mod_cast hN
  have hbase_lt : 1 - 1 / (N : ℝ) < 1 := by
    linarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have hpow_lt : (1 - 1 / (N : ℝ)) ^ N < 1 := pow_lt_one₀ hbase_nn hbase_lt (by omega)
  linarith

private lemma contract_block_prefix_run {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    {N n : ℕ} (hn : n < U.card / N) :
    let C := seq (n * N)
    IsGreedyFamilyRun (contractSetFn f C) (U \ C) {S : Finset E | S ⊆ U \ C ∧ S.card ≤ N}
      (fun r ↦ seq (n * N + min r (min N (U \ C).card)) \ C) (seq ((n + 1) * N) \ C) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have hn1_le : n + 1 ≤ U.card / N := hn
  have hmul_le : (n + 1) * N ≤ U.card :=
    (Nat.mul_le_mul_right N hn1_le).trans (Nat.div_mul_le_self U.card N)
  have hkN : n * N + N ≤ U.card := by simpa [Nat.add_mul, one_mul] using hmul_le
  have hcr := IsGreedyFamilyRun.contract_block_run hrun (n * N) N
  have hpref := IsGreedyFamilyRun.prefix_eq_budget hcr.1 N
  have h2 := (hcr.2 hkN).2.1
  rw [show n * N + N = (n + 1) * N by ring] at h2
  rwa [h2] at hpref

/-- **Standard Extended Greedy Approximation Theorem (Welikala--Cassandras--Lin--Antsaklis)**:
for `1 ≤ N ≤ U.card`, `0 ≤ f ∅`, and `f` monotone and submodular on `{S | S ⊆ U}`, every
`T ⊆ U` with `T.card ≤ N` satisfies `f T ≤ extGreedyCurvatureStd f U seq Q N` and
`extGreedyBound f seq N (extGreedyCurvatureStd f U seq Q N) * f T ≤ f (seq N)`. -/
theorem extGreedy_approx {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {U : Finset E}
    {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : 0 ≤ f ∅)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hQ : Q ⊆ extGreedyValidIndices U N)
    {T : Finset E} (hTU : T ⊆ U) (hTN : T.card ≤ N) :
    f T ≤ extGreedyCurvatureStd f U seq Q N ∧
      extGreedyBound f seq N (extGreedyCurvatureStd f U seq Q N) * f T ≤ f (seq N) := by
  have hβ : 0 < 1 - (1 - 1 / (N : ℝ)) ^ N := fundamentalBound_pos hN
  have hblock : ∀ n < U.card / N, ∀ T' ⊆ U \ seq (n * N), T'.card ≤ N →
      (1 - (1 - 1 / (N : ℝ)) ^ N) * contractSetFn f (seq (n * N)) T' ≤
        contractSetFn f (seq (n * N)) (seq ((n + 1) * N) \ seq (n * N)) := by
    intro n hn T' hT'sub hT'card
    have hCU := hrun.seq_subset (n * N)
    have hmono_c : IsMonotoneOver (contractSetFn f (seq (n * N)))
        {S : Finset E | S ⊆ U \ seq (n * N) ∧ S.card ≤ 2 * N} :=
      (isMonotoneOver_contractSetFn hmono hCU).mono fun _ hS ↦ hS.1
    have hsub_c : IsSubmodularOver (contractSetFn f (seq (n * N)))
        {S : Finset E | S ⊆ U \ seq (n * N) ∧ S.card ≤ 2 * N} :=
      (isSubmodularOver_contractSetFn hsub hCU).mono fun _ hS ↦ hS.1
    have happrox := ((contract_block_prefix_run hrun hn).approx_of_isSubmodularOver hN
      hmono_c hsub_c ⟨hT'sub, hT'card⟩).1
    simpa [contractSetFn_empty_right] using happrox
  rw [extGreedyCurvatureStd_def]
  exact ⟨le_extGreedyCurvature_of_approx hN hNU hmono hsub hrun hQ hβ hblock hTU hTN,
    extGreedyBound_le_ratio hN hNU h0 hmono hsub hrun hQ hβ hblock hTU hTN⟩

/-- **Total-Curvature Extended Greedy Approximation Theorem**: specialization of
`le_extGreedyCurvature_of_approx` and `extGreedyBound_le_ratio` using the Conforti--Cornu\'ejols
block factor `totalCurvatureBound (totalCurvatureOn f U) N`. -/
theorem extGreedy_approx_totalCurvature {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : 0 ≤ f ∅)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hQ : Q ⊆ extGreedyValidIndices U N)
    {T : Finset E} (hTU : T ⊆ U) (hTN : T.card ≤ N) :
    f T ≤ extGreedyCurvature f U seq Q N (totalCurvatureBound (totalCurvatureOn f U) N) ∧
      extGreedyBound f seq N
        (extGreedyCurvature f U seq Q N (totalCurvatureBound (totalCurvatureOn f U) N)) * f T ≤
          f (seq N) := by
  have htc0 : 0 ≤ totalCurvatureOn f U := totalCurvatureOn_nonneg h0 hsub
  have htc1 : totalCurvatureOn f U ≤ 1 := totalCurvatureOn_le_one hmono
  have hβ_ge : 1 - (1 - 1 / (N : ℝ)) ^ N ≤ totalCurvatureBound (totalCurvatureOn f U) N :=
    fundamentalBound_le_totalCurvatureBound hN htc0 htc1
  have hβ : 0 < totalCurvatureBound (totalCurvatureOn f U) N :=
    (fundamentalBound_pos hN).trans_le hβ_ge
  have hblock : ∀ n < U.card / N, ∀ T' ⊆ U \ seq (n * N), T'.card ≤ N →
      totalCurvatureBound (totalCurvatureOn f U) N * contractSetFn f (seq (n * N)) T' ≤
        contractSetFn f (seq (n * N)) (seq ((n + 1) * N) \ seq (n * N)) := by
    intro n hn T' hT'sub hT'card
    have hCU := hrun.seq_subset (n * N)
    have hmono_c := isMonotoneOver_contractSetFn hmono hCU
    have hsub_c := isSubmodularOver_contractSetFn hsub hCU
    have h0_c : 0 ≤ contractSetFn f (seq (n * N)) ∅ := by rw [contractSetFn_empty_right]
    have happrox := totalCurvatureOn_approx hN h0_c hmono_c hsub_c
      (contract_block_prefix_run hrun hn) ⟨hT'sub, hT'card⟩
    rw [contractSetFn_empty_right, sub_zero, sub_zero] at happrox
    have htc_le := totalCurvatureOn_contractSetFn_le h0 hmono hsub hCU
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have htc_c0 : 0 ≤ totalCurvatureOn (contractSetFn f (seq (n * N))) (U \ seq (n * N)) :=
      totalCurvatureOn_nonneg h0_c hsub_c
    have hbound_le : totalCurvatureBound (totalCurvatureOn f U) N ≤
        totalCurvatureBound (totalCurvatureOn (contractSetFn f (seq (n * N))) (U \ seq (n * N)))
          N :=
      totalCurvatureBound_antitoneOn hN ⟨htc_c0, (totalCurvatureOn_le_one hmono_c).trans h1N⟩
        ⟨htc0, htc1.trans h1N⟩ htc_le
    have hT'_nn : 0 ≤ contractSetFn f (seq (n * N)) T' := by
      rw [← contractSetFn_empty_right f (seq (n * N))]
      exact hmono_c (Finset.empty_subset _) hT'sub (Finset.empty_subset T')
    exact (mul_le_mul_of_nonneg_right hbound_le hT'_nn).trans happrox
  exact ⟨le_extGreedyCurvature_of_approx hN hNU hmono hsub hrun hQ hβ hblock hTU hTN,
    extGreedyBound_le_ratio hN hNU h0 hmono hsub hrun hQ hβ hblock hTU hTN⟩

/-- **Elemental-Curvature Extended Greedy Approximation Theorem**: specialization of
`le_extGreedyCurvature_of_approx` and `extGreedyBound_le_ratio` using the Wang--Moran--Wang--Pan
block factor `elementalCurvatureBound (elementalCurvature f U) N`. -/
theorem extGreedy_approx_elementalCurvature {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : 0 ≤ f ∅)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hQ : Q ⊆ extGreedyValidIndices U N)
    {T : Finset E} (hTU : T ⊆ U) (hTN : T.card ≤ N) :
    f T ≤ extGreedyCurvature f U seq Q N (elementalCurvatureBound (elementalCurvature f U) N) ∧
      extGreedyBound f seq N
        (extGreedyCurvature f U seq Q N (elementalCurvatureBound (elementalCurvature f U) N)) *
          f T ≤ f (seq N) := by
  have hec0 : 0 ≤ elementalCurvature f U := elementalCurvature_nonneg hmono
  have hec1 : elementalCurvature f U ≤ 1 := elementalCurvature_le_one hsub
  have hβ_ge : 1 - (1 - 1 / (N : ℝ)) ^ N ≤ elementalCurvatureBound (elementalCurvature f U) N := by
    rw [← elementalCurvatureBound_one N]
    exact elementalCurvatureBound_antitoneOn hN hec0 zero_le_one hec1
  have hβ : 0 < elementalCurvatureBound (elementalCurvature f U) N :=
    (fundamentalBound_pos hN).trans_le hβ_ge
  have hblock : ∀ n < U.card / N, ∀ T' ⊆ U \ seq (n * N), T'.card ≤ N →
      elementalCurvatureBound (elementalCurvature f U) N * contractSetFn f (seq (n * N)) T' ≤
        contractSetFn f (seq (n * N)) (seq ((n + 1) * N) \ seq (n * N)) := by
    intro n hn T' hT'sub hT'card
    have hCU := hrun.seq_subset (n * N)
    have hmono_c := isMonotoneOver_contractSetFn hmono hCU
    have hsub_c := isSubmodularOver_contractSetFn hsub hCU
    have happrox := elementalCurvature_approx hN hmono_c hsub_c
      (contract_block_prefix_run hrun hn) ⟨hT'sub, hT'card⟩
    rw [contractSetFn_empty_right, sub_zero, sub_zero] at happrox
    have hec_le := elementalCurvature_contractSetFn_le hmono hCU
    have hbound_le : elementalCurvatureBound (elementalCurvature f U) N ≤
        elementalCurvatureBound
          (elementalCurvature (contractSetFn f (seq (n * N))) (U \ seq (n * N))) N :=
      elementalCurvatureBound_antitoneOn hN (elementalCurvature_nonneg hmono_c) hec0 hec_le
    have hT'_nn : 0 ≤ contractSetFn f (seq (n * N)) T' := by
      rw [← contractSetFn_empty_right f (seq (n * N))]
      exact hmono_c (Finset.empty_subset _) hT'sub (Finset.empty_subset T')
    exact (mul_le_mul_of_nonneg_right hbound_le hT'_nn).trans happrox
  exact ⟨le_extGreedyCurvature_of_approx hN hNU hmono hsub hrun hQ hβ hblock hTU hTN,
    extGreedyBound_le_ratio hN hNU h0 hmono hsub hrun hQ hβ hblock hTU hTN⟩

private lemma all_zero_of_seq_N_eq_zero {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : f ∅ = 0)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hfN : f (seq N) = 0) :
    ∀ S ⊆ U, f S = 0 := by
  have hf1_le : f (seq 1) ≤ f (seq N) :=
    hmono (hrun.seq_subset 1) (hrun.seq_subset N) (hrun.seq_mono hN)
  have hf1_ge : 0 ≤ f (seq 1) :=
    h0 ▸ hmono (Finset.empty_subset U) (hrun.seq_subset 1) (Finset.empty_subset _)
  have hf1 : f (seq 1) = 0 := le_antisymm (hfN ▸ hf1_le) hf1_ge
  have hcand0 : (greedyCandidates U {S : Finset E | S ⊆ U} (seq 0)).Nonempty :=
    (greedyUnconstrained_card_and_cand hrun 0 (Nat.zero_le _)).2 (lt_of_lt_of_le hN hNU)
  have hsing : ∀ e ∈ U, f {e} = 0 := by
    intro e heU
    rcases (isGreedyFamilyStep_iff.mp (hrun.2.1 0)) with ⟨hemp, _⟩ | ⟨m, _, hm_eq, hm_max⟩
    · exact False.elim (hcand0.ne_empty hemp)
    · have hecand : e ∈ greedyCandidates U {S : Finset E | S ⊆ U} (seq 0) :=
        mem_greedyCandidates_iff.mpr
          ⟨heU, by rw [hrun.1]; simp, Finset.insert_subset_iff.mpr ⟨heU, hrun.seq_subset 0⟩⟩
      have hmr_le := hm_max e hecand
      rw [marginalReturn_def, marginalReturn_def, ← hm_eq, hrun.1,
        h0, hf1, sub_zero, sub_zero] at hmr_le
      change f {e} ≤ 0 at hmr_le
      exact le_antisymm hmr_le
        (h0 ▸ hmono (Finset.empty_subset U) (Finset.singleton_subset_iff.mpr heU)
          (Finset.empty_subset _))
  intro S hSU
  have hlower : IsLowerSet {A : Finset E | A ⊆ U} := fun _ _ hAB hB ↦ hAB.trans hB
  have hbound := hsub.sub_le_sum_marginalReturn hlower (Finset.disjoint_empty_left S)
    (by simpa using hSU)
  rw [Finset.empty_union, h0, sub_zero] at hbound
  have hsum0 : ∑ x ∈ S, marginalReturn f x ∅ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [marginalReturn_empty_of_map_empty h0, hsing x (hSU hx)]
  exact le_antisymm (hbound.trans_eq hsum0)
    (h0 ▸ hmono (Finset.empty_subset U) hSU (Finset.empty_subset S))

private lemma extGreedyCurvature_eq_zero_of_all_zero {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E}
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hzero : ∀ S ⊆ U, f S = 0) (Q : Finset ℕ) (N : ℕ) (β : ℝ) :
    extGreedyCurvature f U seq Q N β = 0 := by
  have hval0 : ∀ i : ℕ, extGreedyIndexVal f U seq N β i = 0 := by
    intro i
    rw [extGreedyIndexVal_def]
    split_ifs
    · rw [extGreedyBlockUpper_def, hzero _ (hrun.seq_subset (i - 1)), zero_add]
      let B := @Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
        (U \ seq (i - 1)).powerset
      let hB : B.Nonempty := ⟨∅, by simp [B]⟩
      change B.sup' hB (fun S ↦ ∑ y ∈ S, marginalReturn f y (seq (i - 1))) = 0
      refine le_antisymm (Finset.sup'_le hB _ fun S hS ↦ ?_) ?_
      · have hSU : S ⊆ U := by
          simp only [B, Finset.mem_filter, Finset.mem_powerset] at hS
          exact hS.1.trans Finset.sdiff_subset
        have hsum0 : ∑ y ∈ S, marginalReturn f y (seq (i - 1)) = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            rw [marginalReturn_def, hzero _ (Finset.insert_subset_iff.mpr
              ⟨hSU hy, hrun.seq_subset (i - 1)⟩), hzero _ (hrun.seq_subset (i - 1)), sub_self]
        exact hsum0.le
      · exact (by simp : (∑ y ∈ (∅ : Finset E), marginalReturn f y (seq (i - 1))) = 0).ge.trans
          (Finset.le_sup' (fun S ↦ ∑ y ∈ S, marginalReturn f y (seq (i - 1)))
            (by simp [B] : (∅ : Finset E) ∈ B))
    · rw [hzero _ (hrun.seq_subset (i - N)), hzero _ (hrun.seq_subset i), sub_self, zero_div,
        add_zero]
    · exact hzero _ (hrun.seq_subset U.card)
  rw [extGreedyCurvature_def]
  by_cases hQne : Q.Nonempty
  · simp only [hQne, ↓reduceDIte]
    exact le_antisymm
      (let ⟨i, hi⟩ := hQne; (Finset.inf'_le _ hi).trans_eq (hval0 i))
      (Finset.le_inf' hQne _ fun i _ ↦ (hval0 i).ge)
  · simp only [hQne, ↓reduceDIte]
    exact hzero _ (hrun.seq_subset U.card)

private lemma extGreedyBound_ge_of_beta_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : f ∅ = 0)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    {β₁ β₂ : ℝ} (hβ1 : 0 < β₁) (hβ12 : β₁ ≤ β₂)
    (hle_curv : 0 < f (seq N) → f (seq N) ≤ extGreedyCurvature f U seq Q N β₂) :
    extGreedyBound f seq N (extGreedyCurvature f U seq Q N β₁) ≤
      extGreedyBound f seq N (extGreedyCurvature f U seq Q N β₂) := by
  have hfN_nn : 0 ≤ f (seq N) :=
    h0 ▸ hmono (Finset.empty_subset U) (hrun.seq_subset N) (Finset.empty_subset _)
  rcases eq_or_lt_of_le hfN_nn with hfN0 | hfN_pos
  · have hzero := all_zero_of_seq_N_eq_zero hN hNU h0 hmono hsub hrun hfN0.symm
    rw [extGreedyCurvature_eq_zero_of_all_zero hrun hzero Q N β₁,
      extGreedyCurvature_eq_zero_of_all_zero hrun hzero Q N β₂]
  · have hα2_pos : 0 < extGreedyCurvature f U seq Q N β₂ :=
      hfN_pos.trans_le (hle_curv hfN_pos)
    exact extGreedyBound_antitone hfN_nn hα2_pos
      (extGreedyCurvature_antitone_beta hmono hrun Q N hβ1 hβ12)

/-- The subset total-curvature extended greedy bound dominates `extGreedyBound` with
`extGreedyCurvatureStd`. -/
theorem extGreedy_totalCurvature_ge {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : f ∅ = 0)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hQ : Q ⊆ extGreedyValidIndices U N) (_hQne : Q.Nonempty) :
    extGreedyBound f seq N (extGreedyCurvatureStd f U seq Q N) ≤
      extGreedyBound f seq N
        (extGreedyCurvature f U seq Q N (totalCurvatureBound (totalCurvatureOn f U) N)) := by
  have hβ1 : 0 < 1 - (1 - 1 / (N : ℝ)) ^ N := fundamentalBound_pos hN
  have hβ12 : 1 - (1 - 1 / (N : ℝ)) ^ N ≤ totalCurvatureBound (totalCurvatureOn f U) N :=
    fundamentalBound_le_totalCurvatureBound hN (totalCurvatureOn_nonneg h0.ge hsub)
      (totalCurvatureOn_le_one hmono)
  have hcard_N : (seq N).card = N :=
    (greedyUnconstrained_card_and_cand hrun N hNU).1
  rw [extGreedyCurvatureStd_def]
  exact extGreedyBound_ge_of_beta_le hN hNU h0 hmono hsub hrun hβ1 hβ12 fun _ ↦
    (extGreedy_approx_totalCurvature hN hNU h0.ge hmono hsub hrun hQ (hrun.seq_subset N)
      hcard_N.le).1

/-- The elemental-curvature extended greedy bound dominates `extGreedyBound` with
`extGreedyCurvatureStd`. -/
theorem extGreedy_elementalCurvature_ge {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {Q : Finset ℕ} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : f ∅ = 0)
    (hmono : IsMonotoneOver f {S : Finset E | S ⊆ U})
    (hsub : IsSubmodularOver f {S : Finset E | S ⊆ U})
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut)
    (hQ : Q ⊆ extGreedyValidIndices U N) (_hQne : Q.Nonempty) :
    extGreedyBound f seq N (extGreedyCurvatureStd f U seq Q N) ≤
      extGreedyBound f seq N
        (extGreedyCurvature f U seq Q N (elementalCurvatureBound (elementalCurvature f U) N)) := by
  have hβ1 : 0 < 1 - (1 - 1 / (N : ℝ)) ^ N := fundamentalBound_pos hN
  have hβ12 : 1 - (1 - 1 / (N : ℝ)) ^ N ≤ elementalCurvatureBound (elementalCurvature f U) N := by
    rw [← elementalCurvatureBound_one N]
    exact elementalCurvatureBound_antitoneOn hN (elementalCurvature_nonneg hmono) zero_le_one
      (elementalCurvature_le_one hsub)
  have hcard_N : (seq N).card = N :=
    (greedyUnconstrained_card_and_cand hrun N hNU).1
  rw [extGreedyCurvatureStd_def]
  exact extGreedyBound_ge_of_beta_le hN hNU h0 hmono hsub hrun hβ1 hβ12 fun _ ↦
    (extGreedy_approx_elementalCurvature hN hNU h0.ge hmono hsub hrun hQ (hrun.seq_subset N)
      hcard_N.le).1

end ExtendedGreedyBounds

/-! ### 4. Special Index Evaluations and Strict Tightness Witness -/

section IndexEvalAndWitness

/-- At index `i = 1` (when `1 ≤ N ≤ U.card` and `f ∅ = 0`), `extGreedyIndexVal` and
`extGreedyCurvature` over `{1}` evaluate to the maximum sum of at most `N` singleton values in
`U`. -/
theorem extGreedyCurvature_one_eq {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    {U : Finset E} {seq : ℕ → Finset E} {seqOut : Finset E} {N : ℕ}
    (hN : 1 ≤ N) (hNU : N ≤ U.card) (h0 : f ∅ = 0)
    (hrun : IsGreedyFamilyRun f U {S : Finset E | S ⊆ U} seq seqOut) (β : ℝ) :
    extGreedyIndexVal f U seq N β 1 =
        (@Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
          U.powerset).sup' ⟨∅, by simp⟩ (fun S ↦ ∑ y ∈ S, f {y}) ∧
      extGreedyCurvature f U seq {1} N β =
        (@Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
          U.powerset).sup' ⟨∅, by simp⟩ (fun S ↦ ∑ y ∈ S, f {y}) := by
  have hdiv : 0 < U.card / N := Nat.div_pos hNU hN
  have hcond : ∃ n, n < U.card / N ∧ 1 = n * N + 1 := ⟨0, hdiv, by simp⟩
  have hval : extGreedyIndexVal f U seq N β 1 =
      (@Finset.filter (Finset E) (fun S ↦ S.card ≤ N) (Classical.decPred _)
        U.powerset).sup' ⟨∅, by simp⟩ (fun S ↦ ∑ y ∈ S, f {y}) := by
    rw [extGreedyIndexVal_def]
    split_ifs
    rw [Nat.sub_self, hrun.1, extGreedyBlockUpper_empty h0 U N]
  refine ⟨hval, ?_⟩
  rw [extGreedyCurvature_def]
  split_ifs with hne
  · rw [Finset.inf'_singleton]
    exact hval
  · exact False.elim (hne (Finset.singleton_nonempty 1))

/-- At index `i = 2 * N` (when `2 ≤ N` and `2 * N ≤ U.card`), `extGreedyIndexVal` and
`extGreedyCurvature` over `{2 * N}` evaluate to
`f (seq N) + (f (seq (2 * N)) - f (seq N)) / β`. -/
theorem extGreedyCurvature_twoN_eq {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (U : Finset E) (seq : ℕ → Finset E) {N : ℕ} (hN : 2 ≤ N) (h2NU : 2 * N ≤ U.card)
    (β : ℝ) :
    extGreedyIndexVal f U seq N β (2 * N) =
        f (seq N) + (f (seq (2 * N)) - f (seq N)) / β ∧
      extGreedyCurvature f U seq {2 * N} N β =
        f (seq N) + (f (seq (2 * N)) - f (seq N)) / β := by
  have hnot1 : ¬ ∃ n, n < U.card / N ∧ 2 * N = n * N + 1 := by
    rintro ⟨n, _, heq⟩
    have hlt : n < 2 ∨ 2 ≤ n := lt_or_ge n 2
    rcases hlt with hn | hn
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> omega
    · have : 2 * N ≤ n * N := Nat.mul_le_mul_right N hn
      omega
  have hcond2 : ∃ n, 1 ≤ n ∧ n ≤ U.card / N ∧ 2 * N = n * N :=
    ⟨2, by omega, (Nat.le_div_iff_mul_le (by omega)).mpr h2NU, rfl⟩
  have hval : extGreedyIndexVal f U seq N β (2 * N) =
      f (seq N) + (f (seq (2 * N)) - f (seq N)) / β := by
    rw [extGreedyIndexVal_def]
    split_ifs
    rw [show 2 * N - N = N by omega]
  refine ⟨hval, ?_⟩
  rw [extGreedyCurvature_def]
  split_ifs with hne
  · rw [Finset.inf'_singleton]
    exact hval
  · exact False.elim (hne (Finset.singleton_nonempty (2 * N)))

/-- Concrete `Fin 3` polymatroid witness (`N = 2`) with `totalCurvature f = 1` where the canonical
extended greedy bound strictly beats the worst-case bound `1 - (1 - 1 / 2) ^ 2 = 3 / 4`. -/
theorem exists_polymatroid_extGreedy_tight :
    ∃ (f : Finset (Fin 3) → ℝ) (seq : ℕ → Finset (Fin 3)),
      IsPolymatroidFn f ∧
        IsGreedyFamilyRun f Finset.univ {S : Finset (Fin 3) | S ⊆ Finset.univ}
          seq (greedyFamilyOut f Finset.univ {S : Finset (Fin 3) | S ⊆ Finset.univ}) ∧
        totalCurvature f = 1 ∧
        1 - (1 - 1 / (2 : ℝ)) ^ 2 <
          extGreedyBound f seq 2
            (extGreedyCurvatureStd f Finset.univ seq
              (extGreedyValidIndices (Finset.univ : Finset (Fin 3)) 2) 2) := by
  let w : Fin 3 → ℝ := ![4, 3, 1]
  let g : Finset (Fin 3) → ℝ := fun S ↦ ∑ e ∈ S, w e
  let f : Finset (Fin 3) → ℝ := fun S ↦ min 6 (g S)
  have hw_nn : ∀ e : Fin 3, 0 ≤ w e := fun e ↦ by fin_cases e <;> norm_num [w]
  have hg_mono : Monotone g := fun _ _ hAB ↦
    Finset.sum_le_sum_of_subset_of_nonneg hAB fun e _ _ ↦ hw_nn e
  have hf : IsPolymatroidFn f := by
    rw [isPolymatroidFn_iff]
    refine ⟨by simp [f, g], fun _ _ hAB ↦ min_le_min_left 6 (hg_mono hAB), ?_⟩
    rw [TauCeti.isSubmodular_def]
    intro A B
    have hmod : g (A ⊔ B) + g (A ⊓ B) = g A + g B := Finset.sum_union_inter
    have hIA : g (A ⊓ B) ≤ g A := hg_mono inf_le_left
    change min 6 (g (A ⊔ B)) + min 6 (g (A ⊓ B)) ≤ min 6 (g A) + min 6 (g B)
    rcases le_total (g A) 6 with hA | hA <;> rcases le_total (g B) 6 with hB | hB
    · have hI6 : g (A ⊓ B) ≤ 6 := hIA.trans hA
      rw [min_eq_right hA, min_eq_right hB, min_eq_right hI6]
      linarith [min_le_right (6 : ℝ) (g (A ⊔ B))]
    · rw [min_eq_right hA, min_eq_left hB]
      linarith [min_le_left (6 : ℝ) (g (A ⊔ B)), min_le_right (6 : ℝ) (g (A ⊓ B))]
    · rw [min_eq_left hA, min_eq_right hB]
      linarith [min_le_left (6 : ℝ) (g (A ⊔ B)), min_le_right (6 : ℝ) (g (A ⊓ B)),
        (hg_mono inf_le_right : g (A ⊓ B) ≤ g B)]
    · rw [min_eq_left hA, min_eq_left hB]
      linarith [min_le_left (6 : ℝ) (g (A ⊔ B)), min_le_left (6 : ℝ) (g (A ⊓ B))]
  let ℱᵤ : Set (Finset (Fin 3)) := {S : Finset (Fin 3) | S ⊆ Finset.univ}
  let seq := greedyFamilySeq f Finset.univ ℱᵤ
  have hrun : IsGreedyFamilyRun f Finset.univ ℱᵤ seq (greedyFamilyOut f Finset.univ ℱᵤ) :=
    greedyFamilyOut_isGreedyFamilyRun f Finset.univ ℱᵤ
  have hf0 : f ({0} : Finset (Fin 3)) = 4 := by
    dsimp [f, g]; rw [Finset.sum_singleton]; norm_num [w]
  have hf1 : f ({1} : Finset (Fin 3)) = 3 := by
    dsimp [f, g]; rw [Finset.sum_singleton]; norm_num [w]
  have hf2 : f ({2} : Finset (Fin 3)) = 1 := by
    dsimp [f, g]; rw [Finset.sum_singleton]; norm_num [w]
  have hf01 : f ({0, 1} : Finset (Fin 3)) = 6 := by
    dsimp [f, g]; rw [Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [w]
  have hf02 : f ({0, 2} : Finset (Fin 3)) = 5 := by
    dsimp [f, g]; rw [Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num [w]
  have hfuniv : f (Finset.univ : Finset (Fin 3)) = 6 := by
    have hun : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    dsimp [f, g]; rw [hun, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]; norm_num [w]
  have hseq1 : seq 1 = ({0} : Finset (Fin 3)) := by
    have hcand : (0 : Fin 3) ∈ greedyCandidates Finset.univ ℱᵤ ∅ :=
      mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ _, by decide, Finset.subset_univ _⟩
    obtain ⟨m, _, hm_eq, hm_max⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱᵤ ⟨0, hcand⟩
    have hm0 : m = 0 := by
      have hle := hm_max 0 hcand
      rw [marginalReturn_empty_of_map_empty hf.map_empty,
        marginalReturn_empty_of_map_empty hf.map_empty, hf0] at hle
      fin_cases m
      · rfl
      · change 4 ≤ f ({1} : Finset (Fin 3)) at hle; rw [hf1] at hle; norm_num at hle
      · change 4 ≤ f ({2} : Finset (Fin 3)) at hle; rw [hf2] at hle; norm_num at hle
    change greedyFamilySeq f Finset.univ ℱᵤ 1 = ({0} : Finset (Fin 3))
    rw [greedyFamilySeq_succ, greedyFamilySeq_zero, hm_eq, hm0]
    rfl
  have hseq2 : seq 2 = ({0, 1} : Finset (Fin 3)) := by
    have hcand : (1 : Fin 3) ∈ greedyCandidates Finset.univ ℱᵤ ({0} : Finset (Fin 3)) :=
      mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ _, by decide, Finset.subset_univ _⟩
    obtain ⟨m, hm, hm_eq, hm_max⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱᵤ ⟨1, hcand⟩
    have hm0 : m ≠ 0 := fun h ↦
      (mem_greedyCandidates_iff.mp hm).2.1 (h ▸ Finset.mem_singleton_self (0 : Fin 3))
    have hm1 : m = 1 := by
      have hle := hm_max 1 hcand
      rw [marginalReturn_def, marginalReturn_def,
        show ({1, 0} : Finset (Fin 3)) = {0, 1} by decide, hf01] at hle
      fin_cases m
      · exact absurd rfl hm0
      · rfl
      · change (6 : ℝ) - f {0} ≤ f ({2, 0} : Finset (Fin 3)) - f {0} at hle
        rw [show ({2, 0} : Finset (Fin 3)) = {0, 2} by decide, hf02] at hle
        linarith
    change greedyFamilySeq f Finset.univ ℱᵤ 2 = ({0, 1} : Finset (Fin 3))
    rw [greedyFamilySeq_succ, show greedyFamilySeq f Finset.univ ℱᵤ 1 = {0} from hseq1,
      hm_eq, hm1]
    decide
  have hseq3 : seq 3 = (Finset.univ : Finset (Fin 3)) := by
    have hcand : (2 : Fin 3) ∈ greedyCandidates Finset.univ ℱᵤ ({0, 1} : Finset (Fin 3)) :=
      mem_greedyCandidates_iff.mpr ⟨Finset.mem_univ _, by decide, Finset.subset_univ _⟩
    obtain ⟨m, hm, hm_eq, _⟩ := exists_mem_greedyFamilyStep f Finset.univ ℱᵤ ⟨2, hcand⟩
    have hm2 : m = 2 := by
      have hnot := (mem_greedyCandidates_iff.mp hm).2.1
      fin_cases m
      · exact absurd (by decide) hnot
      · exact absurd (by decide) hnot
      · rfl
    change greedyFamilySeq f Finset.univ ℱᵤ 3 = (Finset.univ : Finset (Fin 3))
    rw [greedyFamilySeq_succ, show greedyFamilySeq f Finset.univ ℱᵤ 2 = {0, 1} from hseq2,
      hm_eq, hm2]
    decide
  have htc : totalCurvature f = 1 := by
    refine le_antisymm (totalCurvature_le_one hf) ?_
    have hmr := one_sub_totalCurvature_mul_le_marginalReturn hf (A := ({0, 1} : Finset (Fin 3)))
      (e := (2 : Fin 3)) (by decide)
    rw [marginalReturn_def, show ({2, 0, 1} : Finset (Fin 3)) = Finset.univ by decide,
      hfuniv, hf01, hf2] at hmr
    linarith
  let Q := extGreedyValidIndices (Finset.univ : Finset (Fin 3)) 2
  have h3Q : 3 ∈ Q := by
    rw [mem_extGreedyValidIndices_iff]
    have hcard3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    exact ⟨by norm_num, by omega, Or.inr (Or.inr hcard3.symm)⟩
  have hval3 : extGreedyIndexVal f Finset.univ seq 2 (1 - (1 - 1 / (2 : ℝ)) ^ 2) 3 = 6 := by
    have hcard3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
    have hnot1 : ¬ ∃ n, n < (Finset.univ : Finset (Fin 3)).card / 2 ∧ 3 = n * 2 + 1 := by
      rintro ⟨n, hn, heq⟩; rw [hcard3] at hn; omega
    have hnot2 : ¬ ∃ n, 1 ≤ n ∧ n ≤ (Finset.univ : Finset (Fin 3)).card / 2 ∧ 3 = n * 2 := by
      rintro ⟨n, _, hn, heq⟩; rw [hcard3] at hn; omega
    rw [extGreedyIndexVal_def]
    split_ifs
    rw [hcard3, hseq3, hfuniv]
  have hcurv_le : extGreedyCurvatureStd f Finset.univ seq Q 2 ≤ 6 := by
    rw [extGreedyCurvatureStd_def, extGreedyCurvature_def]
    split_ifs with hne
    · exact (Finset.inf'_le _ h3Q).trans_eq hval3
    · exact False.elim (hne ⟨3, h3Q⟩)
  have hcurv_ge : 6 ≤ extGreedyCurvatureStd f Finset.univ seq Q 2 := by
    have happrox := (extGreedy_approx (U := (Finset.univ : Finset (Fin 3))) (N := 2)
      (by norm_num) (by decide) hf.map_empty.ge (hf.monotone.isMonotoneOver _)
      (hf.submodular.isSubmodularOver _) hrun Finset.Subset.rfl
      (T := ({0, 1} : Finset (Fin 3))) (Finset.subset_univ _) (by decide)).1
    rwa [hf01] at happrox
  have hcurv_eq : extGreedyCurvatureStd f Finset.univ seq Q 2 = 6 :=
    le_antisymm hcurv_le hcurv_ge
  refine ⟨f, seq, hf, hrun, htc, ?_⟩
  rw [hcurv_eq, extGreedyBound_def]
  split_ifs with hpos
  · rw [hseq2, hf01]; norm_num
  · norm_num at hpos

end IndexEvalAndWitness

end Optimization
