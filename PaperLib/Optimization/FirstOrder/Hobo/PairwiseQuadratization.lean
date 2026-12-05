module

public import PaperLib.Optimization.FirstOrder.Hobo.Quadratization
public import PaperLib.Optimization.FirstOrder.Hobo.TensorIsing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise Multivariate Boolean and Ising Quadratization

Exact multivariate order reduction of Higher-Order Binary Optimization (HOBO) objectives and
higher-order Ising spin Hamiltonians to quadratic order (`IsOrderBounded 2`, QUBO, and `2`-body
Ising spin models) via iterative pairwise variable substitution with quadratic penalty couplings.

## Main definitions

- `PaperLib.Optimization.Hobo.excessDegWeight`: excess multilinear degree potential.
- `PaperLib.Optimization.Hobo.pairwiseSubstTerm`,
  `PaperLib.Optimization.Hobo.pairwiseSubstCoeffs`,
  `PaperLib.Optimization.Hobo.rosenbergPairCoeffs`,
  `PaperLib.Optimization.Hobo.pairwiseBooleanStepCoeffs`: single-step pairwise Boolean
  quadratization operators.
- `PaperLib.Optimization.Hobo.isingPairPenalty`, `PaperLib.Optimization.Hobo.isingPairWitnessD`,
  `PaperLib.Optimization.Hobo.isingPairCoeffs`, `PaperLib.Optimization.Hobo.isingSubstCoeffs`,
  `PaperLib.Optimization.Hobo.pairwiseIsingStepCoeffs`: two-ancilla Ising conjunction penalty and
  pairwise Ising quadratization operators.
- `PaperLib.Optimization.Hobo.quarticFin4Coeffs`,
  `PaperLib.Optimization.Hobo.negQuarticFin4Coeffs`: degree-`4` benchmark families on `Fin 4`.

## Main results

- **Excess degree**: `excessDegWeight_eq_zero_iff`, `zero_lt_excessDegWeight_iff`,
  `exists_pair_of_zero_lt_excessDegWeight`.
- **Pairwise Boolean step**: `isHOBOMinSol_pairwiseBooleanStepCoeffs_iff`,
  `excessDegWeight_pairwiseBooleanStepCoeffs_lt`.
- **Two-ancilla Ising step**: `isIsingGroundState_pairwiseIsingStepCoeffs_iff`,
  `excessDegWeight_pairwiseIsingStepCoeffs_lt`.
- **Iterated reductions & `Fin 4` benchmarks**: `exists_pairwiseQuadratized_pseudoBoolean`,
  `exists_pairwiseQubo_of_pseudoBoolean`, `exists_pairwiseQuadratized_ising`,
  `isOrderBounded_two_twoStep_quarticFin4`, `isHOBOMinSol_pairwiseBooleanStep_quarticFin4_iff`,
  `isHOBOMinSol_negQuarticFin4Coeffs_one`.

## References

- M. Anthony, E. Boros, Y. Crama, and A. Gruber, *Quadratization of symmetric pseudo-Boolean
  functions*, Discrete Appl. Math. **203** (2016), 1–12, `doi:10.1016/j.dam.2016.01.001`.
- A. Lucas, *Ising formulations of many NP problems*, Front. Phys. **2** (2014),
  `doi:10.3389/fphy.2014.00005`.
- Y. Crama and P. L. Hammer, *Boolean Functions*, Cambridge Univ. Press (2011),
  `doi:10.1017/cbo9780511852008`.
-/

public section

open Optimization.Hobo

namespace PaperLib.Optimization.Hobo

open Optimization.Qubo PaperLib.UnitCommitment

private lemma ne_of_card_le_two {α : Type*} {S T : Finset α} (hS : S.card ≤ 2)
    (hT : 2 < T.card) : T ≠ S := fun h ↦ by subst h; omega

private abbrev tc {α : Type*} [DecidableEq α] (S : Finset α) (a : ℝ) (T : Finset α) : ℝ :=
  if T = S then a else 0

/-! ### Excess degree potential -/
section ExcessDegreePotential
variable {V : Type*} [Fintype V]

/-- Total excess multilinear degree potential `∑_{2 < |S|, c S ≠ 0} (|S| - 2)`. -/
noncomputable def excessDegWeight (c : Finset V → ℝ) : ℕ := by
  classical exact ∑ S : Finset V, if 2 < S.card ∧ c S ≠ 0 then S.card - 2 else 0

/-- Definitional expansion of `excessDegWeight`. -/
theorem excessDegWeight_def [DecidableEq ℝ] (c : Finset V → ℝ) :
    excessDegWeight c = ∑ S : Finset V, if 2 < S.card ∧ c S ≠ 0 then S.card - 2 else 0 := by
  dsimp only [excessDegWeight]; congr!

/-- `excessDegWeight c = 0` holds if and only if `c` is order-bounded by `2`. -/
theorem excessDegWeight_eq_zero_iff (c : Finset V → ℝ) :
    excessDegWeight c = 0 ↔ IsOrderBounded 2 c := by
  classical
  rw [excessDegWeight_def, Finset.sum_eq_zero_iff, isOrderBounded_iff]
  refine ⟨fun h S hc ↦ by_contra fun hne ↦ ?_, fun h S _ ↦ by by_cases hc : 2 < S.card <;>
    simp [hc, h]⟩
  have hS := h S (Finset.mem_univ S)
  simp only [hc, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hS; omega

/-- `0 < excessDegWeight c` holds if and only if `c` is not order-bounded by `2`. -/
theorem zero_lt_excessDegWeight_iff (c : Finset V → ℝ) :
    0 < excessDegWeight c ↔ ¬ IsOrderBounded 2 c := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, excessDegWeight_eq_zero_iff]

/-- Whenever `0 < excessDegWeight c`, some nonzero higher-order monomial contains `u ≠ v`. -/
theorem exists_pair_of_zero_lt_excessDegWeight {c : Finset V → ℝ} (hc : 0 < excessDegWeight c) :
    ∃ u v : V, u ≠ v ∧ ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ 2 < S.card ∧ c S ≠ 0 := by
  have hnb := (zero_lt_excessDegWeight_iff c).mp hc; rw [isOrderBounded_iff, not_forall] at hnb
  obtain ⟨S, hS⟩ := hnb; rw [not_imp] at hS
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact ⟨u, v, huv, S, hu, hv, hS.1, hS.2⟩
end ExcessDegreePotential

/-! ### Pairwise substitution engine and Boolean step on `Option V` -/
section PairwiseBooleanStep

/-- Replaces `{u, v}` inside monomials `S` with `2 < S.card` by `none : Option V`. -/
def pairwiseSubstTerm {V : Type*} [DecidableEq V] (u v : V) (S : Finset V) :
    Finset (Option V) :=
  if u ∈ S ∧ v ∈ S ∧ 2 < S.card then
    insert none (((S.erase u).erase v).map ⟨Option.some, Option.some_injective V⟩)
  else S.map ⟨Option.some, Option.some_injective V⟩

/-- Definitional expansion of `pairwiseSubstTerm`. -/
theorem pairwiseSubstTerm_def {V : Type*} [DecidableEq V] (u v : V) (S : Finset V) :
    pairwiseSubstTerm u v S = if u ∈ S ∧ v ∈ S ∧ 2 < S.card then
      insert none (((S.erase u).erase v).map ⟨Option.some, Option.some_injective V⟩)
    else S.map ⟨Option.some, Option.some_injective V⟩ := by rfl

/-- Applied expansion of `pairwiseSubstTerm`. -/
@[grind =] lemma pairwiseSubstTerm_apply {V : Type*} [DecidableEq V] (u v : V)
    (S : Finset V) : pairwiseSubstTerm u v S = if u ∈ S ∧ v ∈ S ∧ 2 < S.card then
      insert none (((S.erase u).erase v).map ⟨Option.some, Option.some_injective V⟩)
    else S.map ⟨Option.some, Option.some_injective V⟩ := by rfl

private lemma notMem_map_some {V : Type*} (S : Finset V) :
    (none : Option V) ∉ S.map ⟨Option.some, Option.some_injective V⟩ := by simp

private lemma mem_pairwiseSubstTerm_none_iff {V : Type*} [DecidableEq V] (u v : V)
    (S : Finset V) : none ∈ pairwiseSubstTerm u v S ↔ u ∈ S ∧ v ∈ S ∧ 2 < S.card := by
  rw [pairwiseSubstTerm_def]; split_ifs with h <;> simp [h]

/-- `pairwiseSubstTerm u v` is injective on `Finset V` for arbitrary `u, v : V`. -/
theorem pairwiseSubstTerm_injective {V : Type*} [DecidableEq V] (u v : V) :
    Function.Injective (pairwiseSubstTerm u v) := by
  intro S₁ S₂ heq; by_cases h1 : u ∈ S₁ ∧ v ∈ S₁ ∧ 2 < S₁.card
  · have h2 := (mem_pairwiseSubstTerm_none_iff u v S₂).mp
      (heq ▸ (mem_pairwiseSubstTerm_none_iff u v S₁).mpr h1)
    rw [pairwiseSubstTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)] at heq
    rw [pairwiseSubstTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)] at heq
    have he' := congrArg (Finset.erase · none) heq
    rw [Finset.erase_insert (notMem_map_some _), Finset.erase_insert (notMem_map_some _)] at he'
    have her := Finset.map_injective ⟨Option.some, Option.some_injective V⟩ he'
    ext w; by_cases hwu : w = u; · simp [hwu, h1.1, h2.1]
    · by_cases hwv : w = v; · simp [hwv, h1.2.1, h2.2.1]
      · simpa [Finset.mem_erase, hwu, hwv] using congrArg (w ∈ ·) her
  · have h2 := mt (mem_pairwiseSubstTerm_none_iff u v S₂).mpr
      (heq ▸ mt (mem_pairwiseSubstTerm_none_iff u v S₁).mp h1)
    rw [pairwiseSubstTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)] at heq
    rw [pairwiseSubstTerm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at heq
    exact Finset.map_injective ⟨Option.some, Option.some_injective V⟩ heq

/-- For `u ≠ v` and `u ∈ S ∧ v ∈ S ∧ 2 < S.card`, `pairwiseSubstTerm u v S` drops card by 1. -/
theorem card_pairwiseSubstTerm_of_mem {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v)
    {S : Finset V} (hS : u ∈ S ∧ v ∈ S ∧ 2 < S.card) :
    (pairwiseSubstTerm u v S).card = S.card - 1 := by
  rw [pairwiseSubstTerm_def, ite_eq_left_iff.mpr (by tauto),
    Finset.card_insert_of_notMem (notMem_map_some _), Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hS.2.1⟩),
    Finset.card_erase_of_mem hS.1]; omega

/-- Outside `u ∈ S ∧ v ∈ S ∧ 2 < S.card`, `pairwiseSubstTerm u v S` preserves cardinality. -/
theorem card_pairwiseSubstTerm_of_not {V : Type*} [DecidableEq V] (u v : V) {S : Finset V}
    (hS : ¬ (u ∈ S ∧ v ∈ S ∧ 2 < S.card)) : (pairwiseSubstTerm u v S).card = S.card := by
  rw [pairwiseSubstTerm_def, ite_eq_right_iff.mpr (by tauto), Finset.card_map]

private noncomputable def mappedSubstCoeffs {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (f : Option V ↪ W) (u v : V) (c : Finset V → ℝ) (T : Finset W) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S ↦ (pairwiseSubstTerm u v S).map f = T), c S

private lemma mappedSubstCoeffs_eq_of_injective {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (f : Option V ↪ W) (u v : V) (c : Finset V → ℝ)
    (S : Finset V) : mappedSubstCoeffs f u v c ((pairwiseSubstTerm u v S).map f) = c S := by
  have hf : Finset.univ.filter (fun S' ↦ (pairwiseSubstTerm u v S').map f =
      (pairwiseSubstTerm u v S).map f) = {S} := by
    ext S'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ pairwiseSubstTerm_injective u v (Finset.map_injective f h), fun h ↦ h ▸ rfl⟩
  rw [mappedSubstCoeffs, hf, Finset.sum_singleton]

private lemma evalPseudoBoolean_mappedSubstCoeffs {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : Option V ↪ W) (u v : V) (c : Finset V → ℝ) (w : W → ℝ) :
    evalPseudoBoolean (mappedSubstCoeffs f u v c) w =
      ∑ S : Finset V, c S * ∏ o ∈ pairwiseSubstTerm u v S, w (f o) := by
  rw [evalPseudoBoolean_def]; simp_rw [mappedSubstCoeffs, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]; simp [Finset.prod_map]

private lemma evalPseudoBoolean_mappedSubstCoeffs_of_mul {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : Option V ↪ W) {u v : V} (huv : u ≠ v) (c : Finset V → ℝ)
    {y : W → ℝ} (hmul : y (f none) = y (f (some u)) * y (f (some v))) :
    evalPseudoBoolean (mappedSubstCoeffs f u v c) y =
      evalPseudoBoolean c (fun w ↦ y (f (some w))) := by
  rw [evalPseudoBoolean_mappedSubstCoeffs, evalPseudoBoolean_def]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (c S * ·) ?_
  rw [pairwiseSubstTerm_def]; split_ifs with hS
  · rw [Finset.prod_insert (notMem_map_some _), Finset.prod_map]; dsimp
    rw [hmul, mul_assoc, Finset.mul_prod_erase (S.erase u) (fun w ↦ y (f (some w)))
        (Finset.mem_erase.mpr ⟨huv.symm, hS.2.1⟩),
      Finset.mul_prod_erase S (fun w ↦ y (f (some w))) hS.1]
  · rw [Finset.prod_map]; rfl

private lemma excessDegWeight_mappedSubstCoeffs_add_lt {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : Option V ↪ W) {u v : V} (huv : u ≠ v) (c : Finset V → ℝ)
    {p : Finset W → ℝ} (hp : IsOrderBounded 2 p)
    (hS₀ : ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ 2 < S.card ∧ c S ≠ 0) :
    excessDegWeight (mappedSubstCoeffs f u v c + p) < excessDegWeight c := by
  classical
  let g (S : Finset V) : Finset W := (pairwiseSubstTerm u v S).map f
  have hg : Function.Injective g := fun _ _ h ↦
    pairwiseSubstTerm_injective u v (Finset.map_injective f h)
  have h1 : (∑ T : Finset W, if 2 < T.card ∧ (mappedSubstCoeffs f u v c + p) T ≠ 0 then
        T.card - 2 else 0) =
      ∑ T : Finset W, if 2 < T.card ∧ mappedSubstCoeffs f u v c T ≠ 0 then T.card - 2 else 0 :=
    Finset.sum_congr rfl fun T _ ↦ by by_cases hc : 2 < T.card <;> simp [hc, hp T]
  have h2 : (∑ T : Finset W, if 2 < T.card ∧ mappedSubstCoeffs f u v c T ≠ 0 then
        T.card - 2 else 0) =
      ∑ T ∈ Finset.univ.image g,
        if 2 < T.card ∧ mappedSubstCoeffs f u v c T ≠ 0 then T.card - 2 else 0 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_).symm
    have h0 : mappedSubstCoeffs f u v c T = 0 := Finset.sum_eq_zero fun S hS ↦
      absurd (Finset.mem_image.mpr ⟨S, Finset.mem_univ S, (Finset.mem_filter.mp hS).2⟩) hT
    simp [h0]
  rw [excessDegWeight_def, excessDegWeight_def, h1, h2,
    Finset.sum_image (fun _ _ _ _ h ↦ hg h), Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.card_map, mappedSubstCoeffs_eq_of_injective f u v c S]]
  refine Finset.sum_lt_sum (fun S _ ↦ ?_) ?_
  · by_cases hcS : c S = 0; · simp [hcS]
    · simp only [hcS, ne_eq, not_false_eq_true, and_true]
      by_cases hS : u ∈ S ∧ v ∈ S ∧ 2 < S.card
      · rw [card_pairwiseSubstTerm_of_mem huv hS]; split_ifs <;> omega
      · rw [card_pairwiseSubstTerm_of_not u v hS]
  · obtain ⟨S, hSu, hSv, hcard, hcS⟩ := hS₀; refine ⟨S, Finset.mem_univ S, ?_⟩
    rw [card_pairwiseSubstTerm_of_mem huv ⟨hSu, hSv, hcard⟩]
    simp only [hcS, ne_eq, not_false_eq_true, and_true, hcard, ↓reduceIte]; split_ifs <;> omega

private lemma abs_mappedSubst_sub_le {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (f : Option V ↪ W) {u v : V} (huv : u ≠ v)
    (c : Finset V → ℝ) {y : W → ℝ} {K : ℝ}
    (hK : |y (f none) - y (f (some u)) * y (f (some v))| ≤ K)
    (hb : ∀ w : V, |y (f (some w))| ≤ 1) :
    evalPseudoBoolean c (fun w ↦ y (f (some w))) -
        K * ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S| ≤
      evalPseudoBoolean (mappedSubstCoeffs f u v c) y := by
  have hprod (T : Finset V) : |∏ w ∈ T, y (f (some w))| ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      exact (mul_le_mul (hb a) ih (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hdiff : evalPseudoBoolean (mappedSubstCoeffs f u v c) y -
      evalPseudoBoolean c (fun w ↦ y (f (some w))) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card),
        c S * (y (f none) - y (f (some u)) * y (f (some v))) *
          ∏ w ∈ (S.erase u).erase v, y (f (some w)) := by
    rw [evalPseudoBoolean_mappedSubstCoeffs, evalPseudoBoolean_def, ← Finset.sum_sub_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [pairwiseSubstTerm_def]; split_ifs with hS
    · rw [Finset.prod_insert (notMem_map_some _), Finset.prod_map]; dsimp
      rw [← Finset.mul_prod_erase S (fun w ↦ y (f (some w))) hS.1, ← Finset.mul_prod_erase
        (S.erase u) (fun w ↦ y (f (some w))) (Finset.mem_erase.mpr ⟨huv.symm, hS.2.1⟩)]; ring
    · rw [Finset.prod_map]; simp
  suffices -(K * ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card),
      |c S|) ≤ evalPseudoBoolean (mappedSubstCoeffs f u v c) y -
        evalPseudoBoolean c (fun w ↦ y (f (some w))) by linarith
  rw [hdiff, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun S _ ↦ (abs_le.mp ?_).1; rw [abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hK (abs_nonneg _)) (hprod _) (abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (le_trans (abs_nonneg _) hK))).trans_eq (by ring)

private lemma isMin_step_iff {V W : Type*} [Fintype V] [Fintype W]
    (P : (V → ℝ) → Prop) (Q : (W → ℝ) → Prop) (proj : (W → ℝ) → (V → ℝ))
    (lift : (V → ℝ) → (W → ℝ)) (cond : (W → ℝ) → Prop) (c : Finset V → ℝ) (c' : Finset W → ℝ)
    (hproj : ∀ y, Q y → P (proj y)) (hlift_Q : ∀ x, P x → Q (lift x))
    (hproj_lift : ∀ x, proj (lift x) = x) (hcond_lift : ∀ x, cond (lift x))
    (hcond_eta : ∀ y, P (proj y) → cond y → y = lift (proj y))
    (heval_eq : ∀ y, P (proj y) → cond y → evalPseudoBoolean c' y = evalPseudoBoolean c (proj y))
    (hle_all : ∀ y, Q y → evalPseudoBoolean c (proj y) ≤ evalPseudoBoolean c' y)
    (hlt_ne : ∀ y, Q y → ¬ cond y → evalPseudoBoolean c (proj y) < evalPseudoBoolean c' y)
    (y : W → ℝ) :
    (Q y ∧ ∀ y', Q y' → evalPseudoBoolean c' y ≤ evalPseudoBoolean c' y') ↔
      (P (proj y) ∧ ∀ x', P x' → evalPseudoBoolean c (proj y) ≤ evalPseudoBoolean c x') ∧
        cond y := by
  refine ⟨fun ⟨hy, hmin⟩ ↦ ?_, fun ⟨⟨hpy, hmin⟩, hcy⟩ ↦ ?_⟩
  · have hpy := hproj y hy
    have hcy : cond y := by_contra fun hne ↦ by
      have hv := heval_eq (lift (proj y)) (by rw [hproj_lift]; exact hpy) (hcond_lift _)
      rw [hproj_lift] at hv; linarith [hmin (lift (proj y)) (hlift_Q _ hpy), hlt_ne y hy hne]
    refine ⟨⟨hpy, fun x' hx' ↦ ?_⟩, hcy⟩
    have hv := heval_eq (lift x') (by rw [hproj_lift]; exact hx') (hcond_lift x')
    rw [hproj_lift] at hv; linarith [hmin (lift x') (hlift_Q x' hx'), heval_eq y hpy hcy]
  · refine ⟨hcond_eta y hpy hcy ▸ hlift_Q (proj y) hpy, fun y' hy' ↦ ?_⟩
    rw [heval_eq y hpy hcy]; exact (hmin (proj y') (hproj y' hy')).trans (hle_all y' hy')

/-- Pseudo-Boolean coefficients substituting `none` for `{u, v}` in monomials with `|S| > 2`. -/
noncomputable def pairwiseSubstCoeffs {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (c : Finset V → ℝ) (T : Finset (Option V)) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S ↦ pairwiseSubstTerm u v S = T), c S

/-- Definitional expansion of `pairwiseSubstCoeffs`. -/
theorem pairwiseSubstCoeffs_def {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (c : Finset V → ℝ) (T : Finset (Option V)) : pairwiseSubstCoeffs u v c T =
      ∑ S ∈ Finset.univ.filter (fun S ↦ pairwiseSubstTerm u v S = T), c S := by rfl

private lemma pairwiseSubstCoeffs_eq_mapped {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (c : Finset V → ℝ) :
    pairwiseSubstCoeffs u v c = mappedSubstCoeffs (Function.Embedding.refl (Option V)) u v c := by
  ext T; simp [pairwiseSubstCoeffs_def, mappedSubstCoeffs]

/-- Exact substitution evaluation when `u ≠ v` and `y none = y (some u) * y (some v)`. -/
theorem evalPseudoBoolean_pairwiseSubstCoeffs_of_mul {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (c : Finset V → ℝ) {y : Option V → ℝ}
    (hmul : y none = y (some u) * y (some v)) :
    evalPseudoBoolean (pairwiseSubstCoeffs u v c) y = evalPseudoBoolean c (y ∘ Option.some) := by
  rw [pairwiseSubstCoeffs_eq_mapped]
  exact evalPseudoBoolean_mappedSubstCoeffs_of_mul (Function.Embedding.refl (Option V)) huv c hmul

/-- Quadratic pseudo-Boolean coefficients on `Option V` realizing `M * rosenbergPenalty`. -/
def rosenbergPairCoeffs {V : Type*} [DecidableEq V] (u v : V) (M : ℝ)
    (T : Finset (Option V)) : ℝ :=
  (if T = {some u, some v} then M else 0) + (if T = {some u, none} then -2 * M else 0) +
    (if T = {some v, none} then -2 * M else 0) + (if T = {none} then 3 * M else 0)

/-- Definitional expansion of `rosenbergPairCoeffs`. -/
theorem rosenbergPairCoeffs_def {V : Type*} [DecidableEq V] (u v : V) (M : ℝ)
    (T : Finset (Option V)) : rosenbergPairCoeffs u v M T =
      (if T = {some u, some v} then M else 0) + (if T = {some u, none} then -2 * M else 0) +
        (if T = {some v, none} then -2 * M else 0) + (if T = {none} then 3 * M else 0) := by rfl

/-- `rosenbergPairCoeffs u v M` is always order-bounded by `2`. -/
theorem isOrderBounded_two_rosenbergPairCoeffs {V : Type*} [DecidableEq V] (u v : V) (M : ℝ) :
    IsOrderBounded 2 (rosenbergPairCoeffs u v M) := fun T hT ↦ by
  rw [rosenbergPairCoeffs_def]; simp only [ne_of_card_le_two Finset.card_le_two hT,
    ne_of_card_le_two (by simp : ({none} : Finset (Option V)).card ≤ 2) hT, ↓reduceIte, add_zero]

/-- Whenever `u ≠ v`, `evalPseudoBoolean (rosenbergPairCoeffs u v M) y` equals
`M * rosenbergPenalty (y (some u)) (y (some v)) (y none)`. -/
theorem evalPseudoBoolean_rosenbergPairCoeffs {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (M : ℝ) (y : Option V → ℝ) :
    evalPseudoBoolean (rosenbergPairCoeffs u v M) y =
      M * rosenbergPenalty (y (some u)) (y (some v)) (y none) := by
  rw [show rosenbergPairCoeffs u v M = tc {some u, some v} M + tc {some u, none} (-2 * M) +
      tc {some v, none} (-2 * M) + tc {none} (3 * M) from rfl]
  simp only [evalPseudoBoolean_add, evalPseudoBoolean_ite_eq,
    Finset.prod_pair ((Option.some_injective V).ne huv),
    Finset.prod_pair (by simp : (some u : Option V) ≠ none),
    Finset.prod_pair (by simp : (some v : Option V) ≠ none),
    Finset.prod_singleton, rosenbergPenalty_def]; ring

/-- Single pairwise Boolean substitution step on `Option V`. -/
noncomputable def pairwiseBooleanStepCoeffs {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (M : ℝ) (c : Finset V → ℝ) : Finset (Option V) → ℝ :=
  pairwiseSubstCoeffs u v c + rosenbergPairCoeffs u v M

/-- Definitional expansion of `pairwiseBooleanStepCoeffs`. -/
theorem pairwiseBooleanStepCoeffs_def {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (M : ℝ) (c : Finset V → ℝ) : pairwiseBooleanStepCoeffs u v M c =
      pairwiseSubstCoeffs u v c + rosenbergPairCoeffs u v M := by rfl

/-- Applied expansion of `pairwiseBooleanStepCoeffs`. -/
@[grind =] lemma pairwiseBooleanStepCoeffs_apply {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (M : ℝ) (c : Finset V → ℝ) (T : Finset (Option V)) :
    pairwiseBooleanStepCoeffs u v M c T =
      pairwiseSubstCoeffs u v c T + rosenbergPairCoeffs u v M T := by rfl

/-- Exact agreement of `pairwiseBooleanStepCoeffs` when `y none = y (some u) * y (some v)`. -/
theorem evalPseudoBoolean_pairwiseBooleanStepCoeffs_mul {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (M : ℝ) (c : Finset V → ℝ) {y : Option V → ℝ}
    (hy : IsBinaryVec (y ∘ Option.some)) (hmul : y none = y (some u) * y (some v)) :
    evalPseudoBoolean (pairwiseBooleanStepCoeffs u v M c) y =
      evalPseudoBoolean c (y ∘ Option.some) := by
  have hyu : y (some u) = 0 ∨ y (some u) = 1 := (isBinaryVec_iff _).mp hy u
  have hyv : y (some v) = 0 ∨ y (some v) = 1 := (isBinaryVec_iff _).mp hy v
  rw [pairwiseBooleanStepCoeffs_def, evalPseudoBoolean_add,
    evalPseudoBoolean_pairwiseSubstCoeffs_of_mul huv c hmul,
    evalPseudoBoolean_rosenbergPairCoeffs huv M y, hmul, rosenbergPenalty_mul_self hyu hyv,
    mul_zero, add_zero]

/-- Quantitative penalty gap when binary `y` violates `y none = y (some u) * y (some v)`. -/
theorem evalPseudoBoolean_add_gap_le_pairwiseBooleanStepCoeffs_of_ne {V : Type*} [Fintype V]
    [DecidableEq V] {u v : V} (huv : u ≠ v) {M : ℝ} (c : Finset V → ℝ) (hM : 0 ≤ M)
    {y : Option V → ℝ} (hy : IsBinaryVec y) (hne : y none ≠ y (some u) * y (some v)) :
    evalPseudoBoolean c (y ∘ Option.some) +
        (M - ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S|) ≤
      evalPseudoBoolean (pairwiseBooleanStepCoeffs u v M c) y := by
  have hK : |y none - y (some u) * y (some v)| ≤ 1 := by
    rcases (isBinaryVec_iff y).mp hy none with h0 | h0 <;>
      rcases (isBinaryVec_iff y).mp hy (some u) with h1 | h1 <;>
      rcases (isBinaryVec_iff y).mp hy (some v) with h2 | h2 <;> norm_num [h0, h1, h2]
  have hb (w : V) : |y (some w)| ≤ 1 := by
    rcases (isBinaryVec_iff y).mp hy (some w) with hw | hw <;> norm_num [hw]
  have hsub := abs_mappedSubst_sub_le (Function.Embedding.refl (Option V)) huv c hK hb
  rw [show (fun w ↦ y ((Function.Embedding.refl (Option V)) (some w))) = y ∘ Option.some from rfl,
    one_mul, ← pairwiseSubstCoeffs_eq_mapped] at hsub
  have hpen : M ≤ evalPseudoBoolean (rosenbergPairCoeffs u v M) y := by
    rw [evalPseudoBoolean_rosenbergPairCoeffs huv M y]
    exact le_mul_of_one_le_right hM (one_le_rosenbergPenalty_of_ne
      ((isBinaryVec_iff y).mp hy (some u)) ((isBinaryVec_iff y).mp hy (some v))
      ((isBinaryVec_iff y).mp hy none) hne)
  rw [pairwiseBooleanStepCoeffs_def, evalPseudoBoolean_add]; linarith

/-- Strict penalty gap for binary `y` with `y none ≠ y (some u) * y (some v)` (`∑ |c S| < M`). -/
theorem evalPseudoBoolean_lt_pairwiseBooleanStepCoeffs_of_ne {V : Type*} [Fintype V]
    [DecidableEq V] {u v : V} (huv : u ≠ v) {M : ℝ} (c : Finset V → ℝ)
    (hM : (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S|) < M)
    {y : Option V → ℝ} (hy : IsBinaryVec y) (hne : y none ≠ y (some u) * y (some v)) :
    evalPseudoBoolean c (y ∘ Option.some) <
      evalPseudoBoolean (pairwiseBooleanStepCoeffs u v M c) y := by
  have hs : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith [evalPseudoBoolean_add_gap_le_pairwiseBooleanStepCoeffs_of_ne huv c (by linarith)
    hy hne]

/-- Lower bound on `pairwiseBooleanStepCoeffs` for binary `y` when `∑ |c S| < M`. -/
theorem evalPseudoBoolean_le_pairwiseBooleanStepCoeffs {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) {M : ℝ} (c : Finset V → ℝ)
    (hM : (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S|) < M)
    {y : Option V → ℝ} (hy : IsBinaryVec y) :
    evalPseudoBoolean c (y ∘ Option.some) ≤
      evalPseudoBoolean (pairwiseBooleanStepCoeffs u v M c) y := by
  by_cases hmul : y none = y (some u) * y (some v)
  · rw [evalPseudoBoolean_pairwiseBooleanStepCoeffs_mul huv M c
      ((isBinaryVec_iff _).mpr fun w ↦ (isBinaryVec_iff y).mp hy (some w)) hmul]
  · exact (evalPseudoBoolean_lt_pairwiseBooleanStepCoeffs_of_ne huv c hM hy hmul).le

private lemma isBinaryVec_rosenbergLift_mul {V : Type*} {x : V → ℝ} (hx : IsBinaryVec x)
    (u v : V) : IsBinaryVec (rosenbergLift x (x u * x v)) :=
  (isBinaryVec_rosenbergLift_iff _ _).mpr ⟨hx, by
    rcases (isBinaryVec_iff x).mp hx u with hu | hu <;>
      rcases (isBinaryVec_iff x).mp hx v with hv | hv <;> simp [hu, hv]⟩

/-- **Exact Single-Step Boolean Quadratization** when `u ≠ v` and `∑ |c S| < M`. -/
theorem isHOBOMinSol_pairwiseBooleanStepCoeffs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) {M : ℝ} (c : Finset V → ℝ)
    (hM : (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S|) < M)
    (y : Option V → ℝ) :
    IsHOBOMinSol (pairwiseBooleanStepCoeffs u v M c) y ↔
      IsHOBOMinSol c (y ∘ Option.some) ∧ y none = y (some u) * y (some v) := by
  rw [isHOBOMinSol_iff, isHOBOMinSol_iff]
  exact isMin_step_iff IsBinaryVec IsBinaryVec (· ∘ Option.some)
    (fun x ↦ rosenbergLift x (x u * x v)) (fun y ↦ y none = y (some u) * y (some v)) c
    (pairwiseBooleanStepCoeffs u v M c)
    (fun y hy ↦ (isBinaryVec_iff _).mpr fun w ↦ (isBinaryVec_iff y).mp hy (some w))
    (fun x hx ↦ isBinaryVec_rosenbergLift_mul hx u v) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y _ hmul ↦ by ext (_ | _) <;> simp [hmul])
    (fun y hy hmul ↦ evalPseudoBoolean_pairwiseBooleanStepCoeffs_mul huv M c hy hmul)
    (fun y hy ↦ evalPseudoBoolean_le_pairwiseBooleanStepCoeffs huv c hM hy)
    (fun y hy hne ↦ evalPseudoBoolean_lt_pairwiseBooleanStepCoeffs_of_ne huv c hM hy hne) y

/-- Strict `excessDegWeight` decrease for `pairwiseBooleanStepCoeffs u v M c`. -/
theorem excessDegWeight_pairwiseBooleanStepCoeffs_lt {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (M : ℝ) (c : Finset V → ℝ)
    (hS₀ : ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ 2 < S.card ∧ c S ≠ 0) :
    excessDegWeight (pairwiseBooleanStepCoeffs u v M c) < excessDegWeight c := by
  rw [pairwiseBooleanStepCoeffs_def, pairwiseSubstCoeffs_eq_mapped]
  exact excessDegWeight_mappedSubstCoeffs_add_lt (Function.Embedding.refl (Option V)) huv c
    (isOrderBounded_two_rosenbergPairCoeffs u v M) hS₀
end PairwiseBooleanStep

/-! ### Two-ancilla Ising pairwise penalty and step reduction -/
section IsingPairwisePenalty

/-- Quadratic two-ancilla Ising spin conjunction penalty on `(xu, xv, y, d) ∈ {-1, 1}^4`. -/
def isingPairPenalty (xu xv y d : ℝ) : ℝ :=
  4 + xu + xv - y - 2 * d + xu * xv - xu * y - xv * y - 2 * xu * d - 2 * xv * d + 2 * y * d

/-- Definitional expansion of `isingPairPenalty`. -/
theorem isingPairPenalty_def (xu xv y d : ℝ) : isingPairPenalty xu xv y d =
    4 + xu + xv - y - 2 * d + xu * xv - xu * y - xv * y - 2 * xu * d - 2 * xv * d +
      2 * y * d := by rfl

/-- Applied expansion of `isingPairPenalty`. -/
@[grind =] lemma isingPairPenalty_apply (xu xv y d : ℝ) : isingPairPenalty xu xv y d =
    4 + xu + xv - y - 2 * d + xu * xv - xu * y - xv * y - 2 * xu * d - 2 * xv * d +
      2 * y * d := by rfl

/-- Witness spin `d ∈ {-1, 1}` paired with `(xu, xv)` to attain `isingPairPenalty = 0`. -/
noncomputable def isingPairWitnessD (xu xv : ℝ) : ℝ := by
  classical exact if xu = -1 ∧ xv = -1 then -1 else 1

/-- Definitional expansion of `isingPairWitnessD`. -/
theorem isingPairWitnessD_def [DecidableEq ℝ] (xu xv : ℝ) :
    isingPairWitnessD xu xv = if xu = -1 ∧ xv = -1 then -1 else 1 := by
  dsimp only [isingPairWitnessD]; congr!

/-- `isingPairWitnessD xu xv` always belongs to `{1, -1}`. -/
theorem isingPairWitnessD_eq_one_or_neg_one (xu xv : ℝ) :
    isingPairWitnessD xu xv = 1 ∨ isingPairWitnessD xu xv = -1 := by
  classical rw [isingPairWitnessD_def]; split_ifs <;> simp

/-- On `{-1, 1}^4`, `isingPairPenalty` is nonnegative. -/
theorem isingPairPenalty_nonneg {xu xv y d : ℝ} (hxu : xu = 1 ∨ xu = -1)
    (hxv : xv = 1 ∨ xv = -1) (hy : y = 1 ∨ y = -1) (hd : d = 1 ∨ d = -1) :
    0 ≤ isingPairPenalty xu xv y d := by
  rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;>
    rcases hy with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num [isingPairPenalty_def]

/-- On `{-1, 1}^4`, `isingPairPenalty = 0` iff `y = xu * xv` and `d = isingPairWitnessD xu xv`. -/
theorem isingPairPenalty_eq_zero_iff {xu xv y d : ℝ} (hxu : xu = 1 ∨ xu = -1)
    (hxv : xv = 1 ∨ xv = -1) (hy : y = 1 ∨ y = -1) (hd : d = 1 ∨ d = -1) :
    isingPairPenalty xu xv y d = 0 ↔ y = xu * xv ∧ d = isingPairWitnessD xu xv := by
  classical rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;>
    rcases hy with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num [isingPairPenalty_def, isingPairWitnessD_def]

private theorem isingPairPenalty_mul_witness {xu xv : ℝ} (hxu : xu = 1 ∨ xu = -1)
    (hxv : xv = 1 ∨ xv = -1) :
    isingPairPenalty xu xv (xu * xv) (isingPairWitnessD xu xv) = 0 := by
  classical rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;>
    norm_num [isingPairPenalty_def, isingPairWitnessD_def]

/-- On `{-1, 1}^4`, any spin assignment violating `y = xu * xv` incurs penalty at least `2`. -/
theorem two_le_isingPairPenalty_of_ne {xu xv y d : ℝ} (hxu : xu = 1 ∨ xu = -1)
    (hxv : xv = 1 ∨ xv = -1) (hy : y = 1 ∨ y = -1) (hd : d = 1 ∨ d = -1)
    (hne : y ≠ xu * xv) : 2 ≤ isingPairPenalty xu xv y d := by
  rcases hxu with rfl | rfl <;> rcases hxv with rfl | rfl <;>
    rcases hy with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num at hne <;> norm_num [isingPairPenalty_def]

/-- On `{-1, 1}^4`, `y ≠ xu * xv` or `d ≠ isingPairWitnessD xu xv` gives `0 < penalty`. -/
theorem zero_lt_isingPairPenalty_of_ne {xu xv y d : ℝ} (hxu : xu = 1 ∨ xu = -1)
    (hxv : xv = 1 ∨ xv = -1) (hy : y = 1 ∨ y = -1) (hd : d = 1 ∨ d = -1)
    (hne : y ≠ xu * xv ∨ d ≠ isingPairWitnessD xu xv) : 0 < isingPairPenalty xu xv y d :=
  lt_of_le_of_ne (isingPairPenalty_nonneg hxu hxv hy hd) fun h0 ↦ by
    rw [eq_comm, isingPairPenalty_eq_zero_iff hxu hxv hy hd] at h0; tauto
end IsingPairwisePenalty

section PairwiseIsingStep

/-- Quadratic pseudo-Boolean coefficients on `Option (Option V)` realizing `isingPairPenalty`. -/
def isingPairCoeffs {V : Type*} [DecidableEq V] (u v : V) (M : ℝ)
    (T : Finset (Option (Option V))) : ℝ :=
  (if T = ∅ then 4 * M else 0) + (if T = {some (some u)} then M else 0) +
  (if T = {some (some v)} then M else 0) + (if T = {none} then -M else 0) +
  (if T = {some none} then -2 * M else 0) + (if T = {some (some u), none} then -M else 0) +
  (if T = {some (some v), none} then -M else 0) + (if T = {none, some none} then 2 * M else 0) +
  (if T = {some (some u), some (some v)} then M else 0) +
  (if T = {some (some u), some none} then -2 * M else 0) +
  (if T = {some (some v), some none} then -2 * M else 0)

/-- Definitional expansion of `isingPairCoeffs`. -/
theorem isingPairCoeffs_def {V : Type*} [DecidableEq V] (u v : V) (M : ℝ)
    (T : Finset (Option (Option V))) : isingPairCoeffs u v M T =
      (if T = ∅ then 4 * M else 0) + (if T = {some (some u)} then M else 0) +
      (if T = {some (some v)} then M else 0) + (if T = {none} then -M else 0) +
      (if T = {some none} then -2 * M else 0) + (if T = {some (some u), none} then -M else 0) +
      (if T = {some (some v), none} then -M else 0) +
      (if T = {none, some none} then 2 * M else 0) +
      (if T = {some (some u), some (some v)} then M else 0) +
      (if T = {some (some u), some none} then -2 * M else 0) +
      (if T = {some (some v), some none} then -2 * M else 0) := by rfl

/-- `isingPairCoeffs u v M` is always order-bounded by `2`. -/
theorem isOrderBounded_two_isingPairCoeffs {V : Type*} [DecidableEq V] (u v : V) (M : ℝ) :
    IsOrderBounded 2 (isingPairCoeffs u v M) := fun T hT ↦ by
  have h1 (a : Option (Option V)) : ({a} : Finset (Option (Option V))).card ≤ 2 := by simp
  rw [isingPairCoeffs_def]; simp only [ne_of_card_le_two Finset.card_le_two hT,
    ne_of_card_le_two (by simp : (∅ : Finset (Option (Option V))).card ≤ 2) hT,
    ne_of_card_le_two (h1 _) hT, ↓reduceIte, add_zero]

/-- Whenever `u ≠ v`, `evalPseudoBoolean (isingPairCoeffs u v M) w` equals
`M * isingPairPenalty (w (some (some u))) (w (some (some v))) (w none) (w (some none))`. -/
theorem evalPseudoBoolean_isingPairCoeffs {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) (M : ℝ) (w : Option (Option V) → ℝ) :
    evalPseudoBoolean (isingPairCoeffs u v M) w =
      M * isingPairPenalty (w (some (some u))) (w (some (some v))) (w none) (w (some none)) := by
  have huv' : some (some u) ≠ some (some v) :=
    fun h ↦ huv (Option.some_injective V (Option.some_injective _ h))
  rw [show isingPairCoeffs u v M = tc ∅ (4 * M) + tc {some (some u)} M +
      tc {some (some v)} M + tc {none} (-M) + tc {some none} (-2 * M) +
      tc {some (some u), none} (-M) + tc {some (some v), none} (-M) +
      tc {none, some none} (2 * M) + tc {some (some u), some (some v)} M +
      tc {some (some u), some none} (-2 * M) + tc {some (some v), some none} (-2 * M) from rfl]
  simp only [evalPseudoBoolean_add, evalPseudoBoolean_ite_eq, Finset.prod_empty,
    Finset.prod_singleton, Finset.prod_pair huv', Finset.prod_pair (Option.some_ne_none _),
    Finset.prod_pair ((Option.some_injective _).ne (Option.some_ne_none _)),
    Finset.prod_pair (Option.some_ne_none _).symm, isingPairPenalty_def]; ring

/-- Pairwise substitution of `none` for `{u, v}` inside `Option (Option V)`. -/
noncomputable def isingSubstCoeffs {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (J : Finset V → ℝ) (T : Finset (Option (Option V))) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S ↦ (pairwiseSubstTerm u v S).map
    ⟨Option.map Option.some, Option.map_injective (Option.some_injective V)⟩ = T), J S

/-- Definitional expansion of `isingSubstCoeffs`. -/
theorem isingSubstCoeffs_def {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (J : Finset V → ℝ) (T : Finset (Option (Option V))) : isingSubstCoeffs u v J T =
      ∑ S ∈ Finset.univ.filter (fun S ↦ (pairwiseSubstTerm u v S).map
        ⟨Option.map Option.some, Option.map_injective (Option.some_injective V)⟩ = T), J S := by
  rfl

private abbrev someSomeEmb (V : Type*) : Option V ↪ Option (Option V) :=
  ⟨Option.map Option.some, Option.map_injective (Option.some_injective V)⟩

private lemma isingSubstCoeffs_eq_mapped {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (J : Finset V → ℝ) :
    isingSubstCoeffs u v J = mappedSubstCoeffs (someSomeEmb V) u v J := by ext T; rfl

/-- Single pairwise Ising substitution step on `Option (Option V)`. -/
noncomputable def pairwiseIsingStepCoeffs {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (M : ℝ) (J : Finset V → ℝ) : Finset (Option (Option V)) → ℝ :=
  isingSubstCoeffs u v J + isingPairCoeffs u v M

/-- Definitional expansion of `pairwiseIsingStepCoeffs`. -/
theorem pairwiseIsingStepCoeffs_def {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (M : ℝ) (J : Finset V → ℝ) :
    pairwiseIsingStepCoeffs u v M J = isingSubstCoeffs u v J + isingPairCoeffs u v M := by rfl

/-- Applied expansion of `pairwiseIsingStepCoeffs`. -/
@[grind =] lemma pairwiseIsingStepCoeffs_apply {V : Type*} [Fintype V] [DecidableEq V]
    (u v : V) (M : ℝ) (J : Finset V → ℝ) (T : Finset (Option (Option V))) :
    pairwiseIsingStepCoeffs u v M J T =
      isingSubstCoeffs u v J T + isingPairCoeffs u v M T := by rfl

private lemma evalPseudoBoolean_isingSubstCoeffs_of_mul {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (J : Finset V → ℝ) {w : Option (Option V) → ℝ}
    (hmul : w none = w (some (some u)) * w (some (some v))) :
    evalPseudoBoolean (isingSubstCoeffs u v J) w =
      evalPseudoBoolean J (w ∘ Option.some ∘ Option.some) := by
  rw [isingSubstCoeffs_eq_mapped]
  exact evalPseudoBoolean_mappedSubstCoeffs_of_mul (someSomeEmb V) huv J hmul

/-- Exact agreement of `pairwiseIsingStepCoeffs` on aligned spin assignments. -/
theorem evalPseudoBoolean_pairwiseIsingStepCoeffs_mul {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (M : ℝ) (J : Finset V → ℝ) {w : Option (Option V) → ℝ}
    (hw : IsIsingSpinVec (w ∘ Option.some ∘ Option.some))
    (hmul : w none = w (some (some u)) * w (some (some v)))
    (hwit : w (some none) = isingPairWitnessD (w (some (some u))) (w (some (some v)))) :
    evalPseudoBoolean (pairwiseIsingStepCoeffs u v M J) w =
      evalPseudoBoolean J (w ∘ Option.some ∘ Option.some) := by
  have hwu : w (some (some u)) = 1 ∨ w (some (some u)) = -1 := (isIsingSpinVec_iff _).mp hw u
  have hwv : w (some (some v)) = 1 ∨ w (some (some v)) = -1 := (isIsingSpinVec_iff _).mp hw v
  rw [pairwiseIsingStepCoeffs_def, evalPseudoBoolean_add,
    evalPseudoBoolean_isingSubstCoeffs_of_mul huv J hmul,
    evalPseudoBoolean_isingPairCoeffs huv M w, hmul, hwit,
    isingPairPenalty_mul_witness hwu hwv, mul_zero, add_zero]

private lemma abs_le_one_of_isIsingSpinVec {V : Type*} {w : V → ℝ} (hw : IsIsingSpinVec w)
    (v : V) : |w v| ≤ 1 := by rcases (isIsingSpinVec_iff w).mp hw v with h | h <;> norm_num [h]

/-- Strict energy gap for Ising spin vectors violating either ancilla constraint. -/
theorem evalPseudoBoolean_lt_pairwiseIsingStepCoeffs_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) {M : ℝ} (J : Finset V → ℝ)
    (hM : (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |J S|) < M)
    {w : Option (Option V) → ℝ} (hw : IsIsingSpinVec w)
    (hne : w none ≠ w (some (some u)) * w (some (some v)) ∨
      w (some none) ≠ isingPairWitnessD (w (some (some u))) (w (some (some v)))) :
    evalPseudoBoolean J (w ∘ Option.some ∘ Option.some) <
      evalPseudoBoolean (pairwiseIsingStepCoeffs u v M J) w := by
  have hMpos : 0 < M := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hM
  have s := (isIsingSpinVec_iff w).mp hw
  by_cases hmul : w none = w (some (some u)) * w (some (some v))
  · rw [pairwiseIsingStepCoeffs_def, evalPseudoBoolean_add,
      evalPseudoBoolean_isingSubstCoeffs_of_mul huv J hmul,
      evalPseudoBoolean_isingPairCoeffs huv M w]
    linarith [mul_pos hMpos (zero_lt_isingPairPenalty_of_ne
      (s (some (some u))) (s (some (some v))) (s none) (s (some none))
      (Or.inr (hne.resolve_left (fun h ↦ h hmul))))]
  · have hK : |w none - w (some (some u)) * w (some (some v))| ≤ 2 := by
      rcases s none with h0 | h0 <;> rcases s (some (some u)) with h1 | h1 <;>
        rcases s (some (some v)) with h2 | h2 <;> norm_num [h0, h1, h2]
    have hpen := two_le_isingPairPenalty_of_ne (s (some (some u))) (s (some (some v))) (s none)
      (s (some none)) hmul
    have hsub := abs_mappedSubst_sub_le (someSomeEmb V) huv J hK
      fun x ↦ abs_le_one_of_isIsingSpinVec hw (some (some x))
    rw [show (fun x ↦ w (someSomeEmb V (some x))) = w ∘ Option.some ∘ Option.some from rfl,
      ← isingSubstCoeffs_eq_mapped] at hsub
    rw [pairwiseIsingStepCoeffs_def, evalPseudoBoolean_add,
      evalPseudoBoolean_isingPairCoeffs huv M w]
    linarith [mul_le_mul_of_nonneg_left hpen hMpos.le]

/-- Lower bound on `pairwiseIsingStepCoeffs` for all Ising spin vectors `w`. -/
theorem evalPseudoBoolean_le_pairwiseIsingStepCoeffs {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) {M : ℝ} (J : Finset V → ℝ)
    (hM : (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |J S|) < M)
    {w : Option (Option V) → ℝ} (hw : IsIsingSpinVec w) :
    evalPseudoBoolean J (w ∘ Option.some ∘ Option.some) ≤
      evalPseudoBoolean (pairwiseIsingStepCoeffs u v M J) w := by
  by_cases hc : w none = w (some (some u)) * w (some (some v)) ∧
      w (some none) = isingPairWitnessD (w (some (some u))) (w (some (some v)))
  · rw [evalPseudoBoolean_pairwiseIsingStepCoeffs_mul huv M J
      ((isIsingSpinVec_iff _).mpr fun x ↦ (isIsingSpinVec_iff w).mp hw (some (some x))) hc.1 hc.2]
  · exact (evalPseudoBoolean_lt_pairwiseIsingStepCoeffs_of_ne huv J hM hw (by tauto)).le

private noncomputable def isingStepLift {V : Type*} (u v : V) (z : V → ℝ) : Option (Option V) → ℝ
  | none => z u * z v | some none => isingPairWitnessD (z u) (z v) | some (some x) => z x

private lemma isIsingSpinVec_isingStepLift {V : Type*} (u v : V) {z : V → ℝ}
    (hz : IsIsingSpinVec z) : IsIsingSpinVec (isingStepLift u v z) := by
  intro o; rcases o with _ | (_ | x)
  · rcases (isIsingSpinVec_iff z).mp hz u with hu | hu <;>
      rcases (isIsingSpinVec_iff z).mp hz v with hv | hv <;> simp [isingStepLift, hu, hv]
  · exact isingPairWitnessD_eq_one_or_neg_one (z u) (z v)
  · exact (isIsingSpinVec_iff z).mp hz x

/-- **Exact Single-Step Ising Quadratization** when `u ≠ v` and `∑ |J S| < M`. -/
theorem isIsingGroundState_pairwiseIsingStepCoeffs_iff {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) {M : ℝ} (J : Finset V → ℝ)
    (hM : (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |J S|) < M)
    (w : Option (Option V) → ℝ) :
    IsIsingGroundState (pairwiseIsingStepCoeffs u v M J) w ↔
      IsIsingGroundState J (w ∘ Option.some ∘ Option.some) ∧
        w none = w (some (some u)) * w (some (some v)) ∧
        w (some none) = isingPairWitnessD (w (some (some u))) (w (some (some v))) := by
  rw [isIsingGroundState_iff, isIsingGroundState_iff]
  exact isMin_step_iff IsIsingSpinVec IsIsingSpinVec (· ∘ Option.some ∘ Option.some)
    (isingStepLift u v) (fun w ↦ w none = w (some (some u)) * w (some (some v)) ∧
      w (some none) = isingPairWitnessD (w (some (some u))) (w (some (some v))))
    J (pairwiseIsingStepCoeffs u v M J)
    (fun w hw ↦ (isIsingSpinVec_iff _).mpr fun x ↦ (isIsingSpinVec_iff w).mp hw (some (some x)))
    (fun z hz ↦ isIsingSpinVec_isingStepLift u v hz) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun w _ ⟨hmul, hwit⟩ ↦ by ext o; rcases o with _ | (_ | _) <;> [exact hmul; exact hwit; rfl])
    (fun w hw ⟨hmul, hwit⟩ ↦ evalPseudoBoolean_pairwiseIsingStepCoeffs_mul huv M J hw hmul hwit)
    (fun w hw ↦ evalPseudoBoolean_le_pairwiseIsingStepCoeffs huv J hM hw)
    (fun w hw hne ↦ evalPseudoBoolean_lt_pairwiseIsingStepCoeffs_of_ne huv J hM hw
      (not_and_or.mp hne)) w

/-- Strict `excessDegWeight` decrease for `pairwiseIsingStepCoeffs u v M J`. -/
theorem excessDegWeight_pairwiseIsingStepCoeffs_lt {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (M : ℝ) (J : Finset V → ℝ)
    (hS₀ : ∃ S : Finset V, u ∈ S ∧ v ∈ S ∧ 2 < S.card ∧ J S ≠ 0) :
    excessDegWeight (pairwiseIsingStepCoeffs u v M J) < excessDegWeight J := by
  rw [pairwiseIsingStepCoeffs_def, isingSubstCoeffs_eq_mapped]
  exact excessDegWeight_mappedSubstCoeffs_add_lt (someSomeEmb V) huv J
    (isOrderBounded_two_isingPairCoeffs u v M) hS₀
end PairwiseIsingStep

/-! ### Iterated multivariate quadratization (Boolean, QUBO, and Ising) -/
section IteratedQuadratization

private def mapCoeffs {α β : Type*} (e : α ≃ β) (c : Finset α → ℝ)
    (T : Finset β) : ℝ := c (T.map e.symm.toEmbedding)

private lemma sum_finset_map_equiv {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (e : α ≃ β) (g : Finset β → M) :
    (∑ T : Finset β, g T) = ∑ S : Finset α, g (S.map e.toEmbedding) := by
  classical exact (Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)
    (fun T _ ↦ ⟨T.map e.symm.toEmbedding, Finset.mem_univ _, by ext b; simp⟩)
    (fun _ _ ↦ rfl)).symm

private lemma map_equiv_symm_map {α β : Type*} (e : α ≃ β) (S : Finset α) :
    (S.map e.toEmbedding).map e.symm.toEmbedding = S := by ext a; simp

private lemma evalPseudoBoolean_mapCoeffs {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (c : Finset α → ℝ) (y : β → ℝ) :
    evalPseudoBoolean (mapCoeffs e c) y = evalPseudoBoolean c (y ∘ e) := by
  classical rw [evalPseudoBoolean_def, sum_finset_map_equiv e, evalPseudoBoolean_def]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [mapCoeffs, map_equiv_symm_map, Finset.prod_map]; rfl

private lemma excessDegWeight_mapCoeffs {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (c : Finset α → ℝ) : excessDegWeight (mapCoeffs e c) = excessDegWeight c := by
  classical rw [excessDegWeight_def, sum_finset_map_equiv e, excessDegWeight_def]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [mapCoeffs, map_equiv_symm_map, Finset.card_map]

private lemma forall_comp_equiv_iff {α β : Type*} (e : α ≃ β) (P : ℝ → Prop) (y : β → ℝ) :
    (∀ a, P ((y ∘ e) a)) ↔ ∀ b, P (y b) :=
  ⟨fun h b ↦ e.apply_symm_apply b ▸ h (e.symm b), fun h a ↦ h (e a)⟩

private lemma isBinaryVec_comp_equiv {α β : Type*} (e : α ≃ β) (y : β → ℝ) :
    IsBinaryVec (y ∘ e) ↔ IsBinaryVec y := by
  rw [isBinaryVec_iff, isBinaryVec_iff]
  exact forall_comp_equiv_iff e (fun t : ℝ ↦ t = 0 ∨ t = 1) y

private lemma isIsingSpinVec_comp_equiv {α β : Type*} (e : α ≃ β) (w : β → ℝ) :
    IsIsingSpinVec (w ∘ e) ↔ IsIsingSpinVec w := by
  rw [isIsingSpinVec_iff, isIsingSpinVec_iff]
  exact forall_comp_equiv_iff e (fun t : ℝ ↦ t = 1 ∨ t = -1) w

private lemma isMin_mapCoeffs_iff.{u} {α β : Type u} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : ∀ {W : Type u}, (W → ℝ) → Prop)
    (hP : ∀ {X Y : Type u} (f : X ≃ Y) (z : Y → ℝ), P (z ∘ f) ↔ P z)
    (c : Finset α → ℝ) (y : β → ℝ) :
    (P y ∧ ∀ y', P y' → evalPseudoBoolean (mapCoeffs e c) y ≤
        evalPseudoBoolean (mapCoeffs e c) y') ↔
      (P (y ∘ e) ∧ ∀ x', P x' → evalPseudoBoolean c (y ∘ e) ≤ evalPseudoBoolean c x') := by
  rw [← hP e y]; refine and_congr_right fun _ ↦ ⟨fun h x' hx' ↦ ?_, fun h y' hy' ↦ ?_⟩
  · simpa [evalPseudoBoolean_mapCoeffs, Function.comp_assoc] using
      h (x' ∘ e.symm) ((hP e.symm x').mpr hx')
  · rw [evalPseudoBoolean_mapCoeffs, evalPseudoBoolean_mapCoeffs]
    exact h (y' ∘ e) ((hP e y').mpr hy')

private def QuadStepWitness.{u} (P : ∀ {W : Type u}, (W → ℝ) → Prop)
    {V W : Type u} [Fintype V] [Fintype W] (c : Finset V → ℝ) (c' : Finset W → ℝ)
    (proj : V → W) (lift : (V → ℝ) → (W → ℝ)) : Prop :=
  (∀ x, P x → P (lift x)) ∧ (∀ x v, lift x (proj v) = x v) ∧
  (∀ x, P x → evalPseudoBoolean c' (lift x) = evalPseudoBoolean c x) ∧
  (∀ y, P y → evalPseudoBoolean c (y ∘ proj) ≤ evalPseudoBoolean c' y) ∧
  (∀ y, (P y ∧ ∀ y', P y' → evalPseudoBoolean c' y ≤ evalPseudoBoolean c' y') ↔
    (P (y ∘ proj) ∧ ∀ x', P x' → evalPseudoBoolean c (y ∘ proj) ≤ evalPseudoBoolean c x') ∧
    y = lift (y ∘ proj))

private lemma quadStepWitness_comp_equiv.{u} (P : ∀ {W : Type u}, (W → ℝ) → Prop)
    (hP_eq : ∀ {α β : Type u} (e : α ≃ β) (y : β → ℝ), P (y ∘ e) ↔ P y)
    {V W₀ : Type u} {B : Type} [Fintype V] [Fintype W₀] [Fintype B]
    (e₀ : W₀ ≃ V ⊕ B) (proj₀ : V → W₀) (hproj : ∀ v, e₀ (proj₀ v) = Sum.inl v)
    (c : Finset V → ℝ) (c₀ : Finset W₀ → ℝ) (lift₀ : (V → ℝ) → (W₀ → ℝ))
    (hw : QuadStepWitness P c c₀ proj₀ lift₀) :
    QuadStepWitness P c (mapCoeffs e₀ c₀) Sum.inl (fun x p ↦ lift₀ x (e₀.symm p)) := by
  classical rcases hw with ⟨hP, hpr, hev, hlb, hmin⟩
  have hcl x : (fun p ↦ lift₀ x (e₀.symm p)) ∘ e₀ = lift₀ x := funext fun _ ↦ by simp
  have hcp (y : V ⊕ B → ℝ) : (y ∘ e₀) ∘ proj₀ = y ∘ Sum.inl := funext fun v ↦ by simp [hproj v]
  refine ⟨fun x hx ↦ (hP_eq e₀.symm _).mpr (hP x hx),
    fun x v ↦ by simpa [← hproj v] using hpr x v,
    fun x hx ↦ by rw [evalPseudoBoolean_mapCoeffs, hcl, hev x hx],
    fun y hy ↦ by rw [evalPseudoBoolean_mapCoeffs, ← hcp y]; exact hlb _ ((hP_eq e₀ y).mpr hy),
    fun y ↦ by
      rw [isMin_mapCoeffs_iff e₀ P hP_eq c₀ y, hmin, hcp]; exact and_congr_right fun _ ↦
        ⟨fun he ↦ by ext p; simpa using congrFun he (e₀.symm p),
         fun he ↦ by ext o; simpa using congrFun he (e₀ o)⟩⟩

private lemma exists_pairwiseQuadratized_gen.{u} (m : ℕ) (anc : ℕ → Type)
    [∀ k, Fintype (anc k)] (h0 : IsEmpty (anc 0)) (hsucc : ∀ k, Fin m ⊕ anc k ≃ anc (k + 1))
    (P : ∀ {W : Type u}, (W → ℝ) → Prop)
    (hP_eq : ∀ {α β : Type u} (e : α ≃ β) (y : β → ℝ), P (y ∘ e) ↔ P y)
    (hP_inl : ∀ {α : Type u} {β : Type} (y : α ⊕ β → ℝ), P y → P (y ∘ Sum.inl))
    (hP_min : ∀ {W : Type u} [Fintype W] (c : Finset W → ℝ),
      ∃ x, P x ∧ ∀ x', P x' → evalPseudoBoolean c x ≤ evalPseudoBoolean c x')
    (hstep : ∀ {W : Type u} [Fintype W] (c : Finset W → ℝ), 0 < excessDegWeight c →
      ∃ (c₁ : Finset (W ⊕ Fin m) → ℝ) (slift : (W → ℝ) → (W ⊕ Fin m → ℝ)),
        excessDegWeight c₁ < excessDegWeight c ∧ QuadStepWitness P c c₁ Sum.inl slift)
    {V : Type u} [Fintype V] (c : Finset V → ℝ) :
    ∃ (k : ℕ) (c' : Finset (V ⊕ anc k) → ℝ) (lift : (V → ℝ) → (V ⊕ anc k → ℝ)),
      k ≤ excessDegWeight c ∧ IsOrderBounded 2 c' ∧ QuadStepWitness P c c' Sum.inl lift ∧
      sInf (evalPseudoBoolean c' '' {y | P y}) = sInf (evalPseudoBoolean c '' {x | P x}) := by
  classical
  have hzero {W : Type u} [Fintype W] (d : Finset W → ℝ) (hd : excessDegWeight d = 0) :
      ∃ (k : ℕ) (d' : Finset (W ⊕ anc k) → ℝ) (lift : (W → ℝ) → (W ⊕ anc k → ℝ)),
        k ≤ excessDegWeight d ∧ IsOrderBounded 2 d' ∧ QuadStepWitness P d d' Sum.inl lift := by
    let e : W ≃ W ⊕ anc 0 := (Equiv.sumEmpty W (anc 0)).symm
    refine ⟨0, mapCoeffs e d, fun x p ↦ x (e.symm p), Nat.zero_le _,
      fun T hT ↦ (excessDegWeight_eq_zero_iff d).mp hd _ (by simpa using hT),
      ⟨fun x hx ↦ (hP_eq e.symm x).mpr hx, fun _ _ ↦ rfl,
       fun x _ ↦ by rw [evalPseudoBoolean_mapCoeffs]; rfl,
       fun y _ ↦ by rw [evalPseudoBoolean_mapCoeffs]; rfl, fun y ↦ by
         rw [isMin_mapCoeffs_iff e P hP_eq d y]
         exact ⟨fun h ↦ ⟨h, by ext (_ | j) <;> [rfl; exact h0.elim j]⟩, fun h ↦ h.1⟩⟩⟩
  have haux : ∀ (n : ℕ) {W : Type u} [Fintype W] (d : Finset W → ℝ), excessDegWeight d ≤ n →
      ∃ (k : ℕ) (d' : Finset (W ⊕ anc k) → ℝ) (lift : (W → ℝ) → (W ⊕ anc k → ℝ)),
        k ≤ excessDegWeight d ∧ IsOrderBounded 2 d' ∧ QuadStepWitness P d d' Sum.inl lift := by
    intro n; induction n with
    | zero => exact fun d hd ↦ hzero d (Nat.le_zero.mp hd)
    | succ n ih =>
      intro W _ d hd; by_cases hz : excessDegWeight d = 0; · exact hzero d hz
      obtain ⟨d₁, slift, hdrop, hP₀, hinl₀, hev₀, hlb₀, hmin₀⟩ := hstep d (Nat.pos_of_ne_zero hz)
      obtain ⟨k, d₁', lift₁, hk, hbd₁, hP₁, hsum₁, heval₁, hlb₁, hmin₁⟩ := ih d₁ (by omega)
      let e : (W ⊕ Fin m) ⊕ anc k ≃ W ⊕ anc (k + 1) :=
        (Equiv.sumAssoc W (Fin m) (anc k)).trans (Equiv.sumCongr (Equiv.refl W) (hsucc k))
      let lift (x : W → ℝ) (p : W ⊕ anc (k + 1)) : ℝ := lift₁ (slift x) (e.symm p)
      have hcl x : lift x ∘ e = lift₁ (slift x) := by ext p; simp [lift]
      refine ⟨k + 1, mapCoeffs e d₁', lift, by omega, fun T hT ↦ hbd₁ _ (by simpa using hT),
        ⟨fun x hx ↦ (hP_eq e.symm _).mpr (hP₁ _ (hP₀ x hx)), fun x v ↦ by
           simp [lift, show e.symm (Sum.inl v) = Sum.inl (Sum.inl v) by simp [e], hsum₁, hinl₀],
         fun x hx ↦ by rw [evalPseudoBoolean_mapCoeffs, hcl, heval₁ _ (hP₀ x hx), hev₀ x hx],
         fun y hy ↦ by
           rw [evalPseudoBoolean_mapCoeffs]
           have hy₁ := (hP_eq e y).mpr hy; exact (hlb₀ _ (hP_inl _ hy₁)).trans (hlb₁ _ hy₁),
         fun y ↦ by
           rw [isMin_mapCoeffs_iff e P hP_eq d₁' y, hmin₁, hmin₀,
             show ((y ∘ e) ∘ Sum.inl) ∘ Sum.inl = y ∘ Sum.inl from funext fun v ↦ by simp [e]]
           refine ⟨fun ⟨⟨hm, hs⟩, h1⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hy⟩ ↦ ?_⟩
           · rw [hs] at h1; ext p; simpa [lift] using congrFun h1 (e.symm p)
           · have h1 := (congrArg (· ∘ e) hy).trans (hcl (y ∘ Sum.inl))
             have hs : (y ∘ e) ∘ Sum.inl = slift (y ∘ Sum.inl) := by
               ext o; simpa [hsum₁] using congrFun h1 (Sum.inl o)
             exact ⟨⟨hm, hs⟩, hs ▸ h1⟩⟩⟩
  obtain ⟨k, c', lift, hk, hbd, hw⟩ := haux (excessDegWeight c) c le_rfl
  obtain ⟨xs, hxP, hxle⟩ := hP_min c
  have h1 : IsLeast (evalPseudoBoolean c' '' {y | P y}) (evalPseudoBoolean c xs) :=
    ⟨⟨lift xs, hw.1 xs hxP, hw.2.2.1 xs hxP⟩,
      by rintro _ ⟨y, hy, rfl⟩; exact (hxle _ (hP_inl y hy)).trans (hw.2.2.2.1 y hy)⟩
  have h2 : IsLeast (evalPseudoBoolean c '' {x | P x}) (evalPseudoBoolean c xs) :=
    ⟨⟨xs, hxP, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hxle x hx⟩
  exact ⟨k, c', lift, hk, hbd, hw, by rw [h1.csInf_eq, h2.csInf_eq]⟩

private def optionEquivSumFinOne (V : Type*) : Option V ≃ V ⊕ Fin 1 where
  toFun | some v => Sum.inl v | none => Sum.inr 0
  invFun | Sum.inl v => some v | Sum.inr _ => none
  left_inv | some _ => rfl | none => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr j => congrArg Sum.inr (Subsingleton.elim 0 j)

private def optionOptionEquivSumFinTwo (V : Type*) : Option (Option V) ≃ V ⊕ Fin 2 where
  toFun | some (some v) => Sum.inl v | none => Sum.inr 0 | some none => Sum.inr 1
  invFun | Sum.inl v => some (some v) | Sum.inr ⟨0, _⟩ => none | Sum.inr ⟨1, _⟩ => some none
  left_inv | some (some _) => rfl | none => rfl | some none => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr ⟨0, _⟩ => rfl | Sum.inr ⟨1, _⟩ => rfl

/-- **Iterated Multivariate Boolean Quadratization** to `V ⊕ Fin k` (`k ≤ excessDegWeight c`). -/
theorem exists_pairwiseQuadratized_pseudoBoolean.{u} {V : Type u} [Fintype V]
    (c : Finset V → ℝ) :
    ∃ (k : ℕ) (c' : Finset (V ⊕ Fin k) → ℝ) (lift : (V → ℝ) → (V ⊕ Fin k → ℝ)),
      k ≤ excessDegWeight c ∧ IsOrderBounded 2 c' ∧
      (∀ x, IsBinaryVec x → IsBinaryVec (lift x)) ∧ (∀ x v, lift x (Sum.inl v) = x v) ∧
      (∀ x, IsBinaryVec x → evalPseudoBoolean c' (lift x) = evalPseudoBoolean c x) ∧
      (∀ y, IsBinaryVec y → evalPseudoBoolean c (y ∘ Sum.inl) ≤ evalPseudoBoolean c' y) ∧
      (∀ y, IsHOBOMinSol c' y ↔ IsHOBOMinSol c (y ∘ Sum.inl) ∧ y = lift (y ∘ Sum.inl)) ∧
      sInf (evalPseudoBoolean c' '' {y | IsBinaryVec y}) =
        sInf (evalPseudoBoolean c '' {x | IsBinaryVec x}) := by
  classical
  have hstep : ∀ {W : Type u} [Fintype W] (c : Finset W → ℝ), 0 < excessDegWeight c →
      ∃ (c₁ : Finset (W ⊕ Fin 1) → ℝ) (slift : (W → ℝ) → (W ⊕ Fin 1 → ℝ)),
        excessDegWeight c₁ < excessDegWeight c ∧
        QuadStepWitness (fun {W} (x : W → ℝ) ↦ IsBinaryVec x) c c₁ Sum.inl slift := by
    intro W _ c hc; obtain ⟨u, v, huv, hS₀⟩ := exists_pair_of_zero_lt_excessDegWeight hc
    let M := (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S|) + 1
    have hM := lt_add_one (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |c S|)
    exact ⟨_, _, (excessDegWeight_mapCoeffs _ _).trans_lt
        (excessDegWeight_pairwiseBooleanStepCoeffs_lt huv M c hS₀),
      quadStepWitness_comp_equiv _ isBinaryVec_comp_equiv
        (optionEquivSumFinOne W) Option.some (fun _ ↦ rfl) _ _ _
        ⟨fun x hx ↦ isBinaryVec_rosenbergLift_mul hx u v, fun _ _ ↦ rfl,
         fun x hx ↦ evalPseudoBoolean_pairwiseBooleanStepCoeffs_mul huv M c (by simpa using hx)
           (by simp), fun y hy ↦ evalPseudoBoolean_le_pairwiseBooleanStepCoeffs huv c hM hy,
         fun y ↦ by
           have hiff := isHOBOMinSol_pairwiseBooleanStepCoeffs_iff huv c hM y
           rw [isHOBOMinSol_iff, isHOBOMinSol_iff] at hiff; rw [hiff]
           exact and_congr_right fun _ ↦
             ⟨fun hm ↦ by ext (_ | _) <;> simp [hm], fun he ↦ by simpa using congrFun he none⟩⟩⟩
  obtain ⟨k, c', lift, hk, hbd, hw, hs⟩ :=
    exists_pairwiseQuadratized_gen.{u} 1 Fin ⟨fun j ↦ absurd j.isLt (by omega)⟩
      (fun k ↦ finSumFinEquiv.trans (finCongr (by ring)))
      (fun {W} (x : W → ℝ) ↦ IsBinaryVec x) isBinaryVec_comp_equiv
      (fun y hy ↦ (isBinaryVec_iff _).mpr fun v ↦ (isBinaryVec_iff y).mp hy (Sum.inl v))
      (fun c ↦ let ⟨xs, hxs⟩ := exists_isHOBOMinSol c
        ⟨xs, hxs.isBinaryVec, fun _ hx ↦ hxs.le_of_isBinaryVec hx⟩) hstep c
  exact ⟨k, c', lift, hk, hbd, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
    fun y ↦ by simpa only [isHOBOMinSol_iff] using hw.2.2.2.2 y, hs⟩

/-- **Multivariate HOBO-to-QUBO Reduction** on `V ⊕ Fin k` (`k ≤ excessDegWeight c`). -/
theorem exists_pairwiseQubo_of_pseudoBoolean {V : Type*} [Fintype V] (c : Finset V → ℝ) :
    ∃ (k : ℕ) (A : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) (b : V ⊕ Fin k → ℝ) (c₀ : ℝ)
      (lift : (V → ℝ) → (V ⊕ Fin k → ℝ)),
      k ≤ excessDegWeight c ∧
      (∀ x, IsBinaryVec x → IsBinaryVec (lift x)) ∧ (∀ x v, lift x (Sum.inl v) = x v) ∧
      (∀ x, IsBinaryVec x → quboObj A b c₀ (lift x) = evalPseudoBoolean c x) ∧
      (∀ y, IsBinaryVec y → evalPseudoBoolean c (y ∘ Sum.inl) ≤ quboObj A b c₀ y) ∧
      (∀ y, IsQUBOMinSol A b c₀ y ↔ IsHOBOMinSol c (y ∘ Sum.inl) ∧ y = lift (y ∘ Sum.inl)) ∧
      sInf (quboObj A b c₀ '' {y | IsBinaryVec y}) =
        sInf (evalPseudoBoolean c '' {x | IsBinaryVec x}) := by
  obtain ⟨k, c', lift, hk, hbd, hbin, hsum, heval, hlb, hmin, hsInf⟩ :=
    exists_pairwiseQuadratized_pseudoBoolean c
  obtain ⟨A, b, c₀, hqubo⟩ := isOrderBounded_two_iff_exists_quboObj.mp hbd
  refine ⟨k, A, b, c₀, lift, hk, hbin, hsum,
    fun x hx ↦ by rw [← hqubo (lift x) (hbin x hx), heval x hx],
    fun y hy ↦ by rw [← hqubo y hy]; exact hlb y hy, fun y ↦ ?_, ?_⟩
  · rw [isQUBOMinSol_iff, ← hmin y, isHOBOMinSol_iff]
    exact and_congr_right fun hy ↦
      ⟨fun h y' hy' ↦ by rw [hqubo y hy, hqubo y' hy']; exact h y' hy',
       fun h y' hy' ↦ by rw [← hqubo y hy, ← hqubo y' hy']; exact h y' hy'⟩
  · rw [show quboObj A b c₀ '' {y | IsBinaryVec y} = evalPseudoBoolean c' '' {y | IsBinaryVec y}
      by ext r; exact ⟨fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, (hqubo y hy).trans hr⟩,
        fun ⟨y, hy, hr⟩ ↦ ⟨y, hy, (hqubo y hy).symm.trans hr⟩⟩, hsInf]

/-- **Iterated Multivariate Ising Quadratization** on `V ⊕ Fin (2 * k)`. -/
theorem exists_pairwiseQuadratized_ising.{u} {V : Type u} [Fintype V] (J : Finset V → ℝ) :
    ∃ (k : ℕ) (J' : Finset (V ⊕ Fin (2 * k)) → ℝ)
      (lift : (V → ℝ) → (V ⊕ Fin (2 * k) → ℝ)),
      k ≤ excessDegWeight J ∧ IsOrderBounded 2 J' ∧
      (∀ z, IsIsingSpinVec z → IsIsingSpinVec (lift z)) ∧ (∀ z v, lift z (Sum.inl v) = z v) ∧
      (∀ z, IsIsingSpinVec z → evalPseudoBoolean J' (lift z) = evalPseudoBoolean J z) ∧
      (∀ w, IsIsingSpinVec w → evalPseudoBoolean J (w ∘ Sum.inl) ≤ evalPseudoBoolean J' w) ∧
      (∀ w, IsIsingGroundState J' w ↔
        IsIsingGroundState J (w ∘ Sum.inl) ∧ w = lift (w ∘ Sum.inl)) ∧
      sInf (evalPseudoBoolean J' '' {w | IsIsingSpinVec w}) =
        sInf (evalPseudoBoolean J '' {z | IsIsingSpinVec z}) := by
  classical
  have hstep : ∀ {W : Type u} [Fintype W] (J : Finset W → ℝ), 0 < excessDegWeight J →
      ∃ (J₁ : Finset (W ⊕ Fin 2) → ℝ) (slift : (W → ℝ) → (W ⊕ Fin 2 → ℝ)),
        excessDegWeight J₁ < excessDegWeight J ∧
        QuadStepWitness (fun {W} (z : W → ℝ) ↦ IsIsingSpinVec z) J J₁ Sum.inl slift := by
    intro W _ J hJ; obtain ⟨u, v, huv, hS₀⟩ := exists_pair_of_zero_lt_excessDegWeight hJ
    let M := (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |J S|) + 1
    have hM := lt_add_one (∑ S ∈ Finset.univ.filter (fun S ↦ u ∈ S ∧ v ∈ S ∧ 2 < S.card), |J S|)
    exact ⟨_, _, (excessDegWeight_mapCoeffs _ _).trans_lt
        (excessDegWeight_pairwiseIsingStepCoeffs_lt huv M J hS₀),
      quadStepWitness_comp_equiv _ isIsingSpinVec_comp_equiv
        (optionOptionEquivSumFinTwo W) (Option.some ∘ Option.some) (fun _ ↦ rfl) _ _ _
        ⟨fun z hz ↦ isIsingSpinVec_isingStepLift u v hz, fun _ _ ↦ rfl,
         fun z hz ↦ evalPseudoBoolean_pairwiseIsingStepCoeffs_mul huv M J
           (by simpa [isingStepLift] using hz) rfl rfl,
         fun w hw ↦ evalPseudoBoolean_le_pairwiseIsingStepCoeffs huv J hM hw,
         fun w ↦ by
           have hiff := isIsingGroundState_pairwiseIsingStepCoeffs_iff huv J hM w
           rw [isIsingGroundState_iff, isIsingGroundState_iff] at hiff; rw [hiff]
           exact and_congr_right fun _ ↦
             ⟨fun ⟨hm, hd⟩ ↦ by ext o; rcases o with _ | (_ | _) <;> [exact hm; exact hd; rfl],
              fun he ↦ ⟨congrFun he none, congrFun he (some none)⟩⟩⟩⟩
  obtain ⟨k, J', lift, hk, hbd, hw, hs⟩ :=
    exists_pairwiseQuadratized_gen.{u} 2 (fun k ↦ Fin (2 * k))
      ⟨fun j ↦ absurd j.isLt (by omega)⟩ (fun k ↦ finSumFinEquiv.trans (finCongr (by ring)))
      (fun {W} (z : W → ℝ) ↦ IsIsingSpinVec z) isIsingSpinVec_comp_equiv
      (fun w hw ↦ (isIsingSpinVec_iff _).mpr fun x ↦ (isIsingSpinVec_iff w).mp hw (Sum.inl x))
      (fun J ↦ let ⟨zs, hzs⟩ := exists_isIsingGroundState J
        ⟨zs, hzs.isIsingSpinVec, fun _ hz ↦ hzs.le_of_isIsingSpinVec hz⟩) hstep J
  exact ⟨k, J', lift, hk, hbd, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
    fun w ↦ by simpa only [isIsingGroundState_iff] using hw.2.2.2.2 w, hs⟩
end IteratedQuadratization

/-! ### Degree-4 `Fin 4` concrete benchmarks -/
section QuarticBenchmarks

private lemma zero_ne_one_fin4 : (0 : Fin 4) ≠ 1 := by decide

/-- Degree-4 monomial `x 0 * x 1 * x 2 * x 3` on `Fin 4`. -/
def quarticFin4Coeffs (S : Finset (Fin 4)) : ℝ := if S = Finset.univ then 1 else 0

/-- Definitional expansion of `quarticFin4Coeffs`. -/
theorem quarticFin4Coeffs_def (S : Finset (Fin 4)) :
    quarticFin4Coeffs S = if S = Finset.univ then 1 else 0 := by rfl

/-- Applied expansion of `quarticFin4Coeffs`. -/
@[grind =] lemma quarticFin4Coeffs_apply (S : Finset (Fin 4)) :
    quarticFin4Coeffs S = if S = Finset.univ then 1 else 0 := by rfl

private lemma evalPseudoBoolean_univ_fin4 (a : ℝ) (x : Fin 4 → ℝ) :
    evalPseudoBoolean (tc Finset.univ a) x = a * (x 0 * x 1 * x 2 * x 3) := by
  rw [evalPseudoBoolean_ite_eq]; simp [Fin.prod_univ_four]

/-- Evaluating `quarticFin4Coeffs` at `x : Fin 4 → ℝ` yields `x 0 * x 1 * x 2 * x 3`. -/
theorem evalPseudoBoolean_quarticFin4Coeffs (x : Fin 4 → ℝ) :
    evalPseudoBoolean quarticFin4Coeffs x = x 0 * x 1 * x 2 * x 3 := by
  rw [show quarticFin4Coeffs = tc Finset.univ 1 from rfl, evalPseudoBoolean_univ_fin4, one_mul]

/-- Exact excess degree weight of `quarticFin4Coeffs`: `4 - 2 = 2`. -/
theorem excessDegWeight_quarticFin4Coeffs : excessDegWeight quarticFin4Coeffs = 2 := by
  rw [excessDegWeight_def, Finset.sum_eq_single Finset.univ
    (fun _ _ h ↦ by simp [quarticFin4Coeffs_apply, h]) (by simp)]
  simp [quarticFin4Coeffs_apply]

private lemma sum_abs_quartic_lt {c : Finset (Fin 4) → ℝ} {a : ℝ} (ha : |a| = 1)
    (hc : ∀ S : Finset (Fin 4), c S = if S = Finset.univ then a else 0) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦
      (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S ∧ 2 < S.card), |c S|) < 2 := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset
      (fun S : Finset (Fin 4) ↦ (0 : Fin 4) ∈ S ∧ (1 : Fin 4) ∈ S ∧ 2 < S.card) Finset.univ)
    (f := fun S ↦ |c S|) (fun _ _ _ ↦ abs_nonneg _)
  have hsum : (∑ S : Finset (Fin 4), |c S|) = 1 := (Finset.sum_eq_single Finset.univ
    (fun _ _ h ↦ by simp [hc, h]) (by simp)).trans (by simp [hc, ha])
  linarith

private lemma pairwiseSubstTerm_quarticFin4 :
    pairwiseSubstTerm (0 : Fin 4) 1 Finset.univ = {none, some 2, some 3} := by
  rw [pairwiseSubstTerm_def, ite_eq_left_iff.mpr (by decide)]
  ext (_ | i) <;> [simp; (fin_cases i <;> simp)]

private lemma excessDegWeight_quarticFin4_step {W : Type*} [Fintype W] [DecidableEq W]
    (f : Option (Fin 4) ↪ W) {p : Finset W → ℝ} (hp : IsOrderBounded 2 p) :
    excessDegWeight (mappedSubstCoeffs f (0 : Fin 4) 1 quarticFin4Coeffs + p) = 1 := by
  let T₀ : Finset W := ({none, some 2, some 3} : Finset (Option (Fin 4))).map f
  have hT₀ : (pairwiseSubstTerm (0 : Fin 4) 1 Finset.univ).map f = T₀ := by
    rw [pairwiseSubstTerm_quarticFin4]
  have hsT₀ : mappedSubstCoeffs f (0 : Fin 4) 1 quarticFin4Coeffs T₀ = 1 := by
    rw [← hT₀, mappedSubstCoeffs_eq_of_injective f 0 1]
    simp [quarticFin4Coeffs_apply]
  rw [excessDegWeight_def, Finset.sum_eq_single T₀ _ (fun h ↦ absurd (Finset.mem_univ T₀) h)]
  · simp [Pi.add_apply, hsT₀, hp T₀ (by rw [Finset.card_map]; decide),
      show T₀.card = 3 by rw [Finset.card_map]; decide]
  · intro T _ hne; by_cases hc : 2 < T.card
    · have h0 : mappedSubstCoeffs f (0 : Fin 4) 1 quarticFin4Coeffs T = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by simp [quarticFin4Coeffs_apply, show S ≠ Finset.univ from
          fun e ↦ hne ((Finset.mem_filter.mp hS).2.symm.trans (e ▸ hT₀))]
      simp [hc, h0, hp T hc]
    · simp [hc]

/-- Pairwise Boolean step on `(0, 1)` reduces `excessDegWeight` of `quarticFin4Coeffs` to `1`. -/
theorem excessDegWeight_pairwiseBooleanStep_quarticFin4 :
    excessDegWeight (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) = 1 ∧
      excessDegWeight (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) <
        excessDegWeight quarticFin4Coeffs := by
  have h1 :
      excessDegWeight (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) = 1 := by
    rw [pairwiseBooleanStepCoeffs_def, pairwiseSubstCoeffs_eq_mapped]
    exact excessDegWeight_quarticFin4_step (Function.Embedding.refl _)
      (isOrderBounded_two_rosenbergPairCoeffs 0 1 2)
  exact ⟨h1, by rw [h1, excessDegWeight_quarticFin4Coeffs]; omega⟩

/-- Two pairwise Boolean substitution steps reduce `quarticFin4Coeffs` to `IsOrderBounded 2`. -/
theorem isOrderBounded_two_twoStep_quarticFin4 :
    IsOrderBounded 2 (pairwiseBooleanStepCoeffs (none : Option (Fin 4)) (some 2) 2
      (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs)) := by
  rw [← excessDegWeight_eq_zero_iff]; have h1 := excessDegWeight_pairwiseBooleanStep_quarticFin4.1
  have hlt := excessDegWeight_pairwiseBooleanStepCoeffs_lt
    (u := (none : Option (Fin 4))) (v := some (2 : Fin 4)) (by simp) 2
    (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs)
    ⟨{none, some 2, some 3}, by simp, by simp, by decide, by
      have hsub := mappedSubstCoeffs_eq_of_injective (Function.Embedding.refl _) 0 1
        quarticFin4Coeffs Finset.univ
      rw [pairwiseSubstTerm_quarticFin4, ← pairwiseSubstCoeffs_eq_mapped] at hsub
      simp only [Finset.map_refl, quarticFin4Coeffs_apply, ↓reduceIte] at hsub
      rw [pairwiseBooleanStepCoeffs_apply, hsub,
        isOrderBounded_two_rosenbergPairCoeffs 0 1 2 _ (by decide)]; norm_num⟩
  omega

private lemma binary_prod_four_bounds {x : Fin 4 → ℝ} (hx : IsBinaryVec x) :
    0 ≤ x 0 * x 1 * x 2 * x 3 ∧ x 0 * x 1 * x 2 * x 3 ≤ 1 := by
  have b := (isBinaryVec_iff x).mp hx
  rcases b 0 with h0 | h0 <;> rcases b 1 with h1 | h1 <;> rcases b 2 with h2 | h2 <;>
    rcases b 3 with h3 | h3 <;> norm_num [h0, h1, h2, h3]

/-- Exact HOBO minimizer equivalence and minimum value `0` for `quarticFin4Coeffs`. -/
theorem isHOBOMinSol_pairwiseBooleanStep_quarticFin4_iff (y : Option (Fin 4) → ℝ) :
    (IsHOBOMinSol (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) y ↔
        IsHOBOMinSol quarticFin4Coeffs (y ∘ Option.some) ∧ y none = y (some 0) * y (some 1)) ∧
      IsHOBOMinSol quarticFin4Coeffs (0 : Fin 4 → ℝ) ∧
      IsHOBOMinSol (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) 0 ∧
      evalPseudoBoolean (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) 0 =
        evalPseudoBoolean quarticFin4Coeffs 0 := by
  have hM := sum_abs_quartic_lt (by norm_num) quarticFin4Coeffs_apply
  have hmin0 : IsHOBOMinSol quarticFin4Coeffs (0 : Fin 4 → ℝ) :=
    ⟨isBinaryVec_zero, fun x' hx' ↦ by
      rw [evalPseudoBoolean_zero, quarticFin4Coeffs_apply, ite_eq_right_iff.mpr (by decide),
        evalPseudoBoolean_quarticFin4Coeffs]; exact (binary_prod_four_bounds hx').1⟩
  exact ⟨isHOBOMinSol_pairwiseBooleanStepCoeffs_iff zero_ne_one_fin4 quarticFin4Coeffs hM y,
    hmin0, (isHOBOMinSol_pairwiseBooleanStepCoeffs_iff zero_ne_one_fin4
      quarticFin4Coeffs hM 0).mpr ⟨hmin0, by norm_num⟩,
    evalPseudoBoolean_pairwiseBooleanStepCoeffs_mul zero_ne_one_fin4 2
      quarticFin4Coeffs isBinaryVec_zero (by norm_num)⟩

/-- Negated degree-4 monomial `- x 0 * x 1 * x 2 * x 3` on `Fin 4`. -/
def negQuarticFin4Coeffs (S : Finset (Fin 4)) : ℝ := if S = Finset.univ then -1 else 0

/-- Definitional expansion of `negQuarticFin4Coeffs`. -/
theorem negQuarticFin4Coeffs_def (S : Finset (Fin 4)) :
    negQuarticFin4Coeffs S = if S = Finset.univ then -1 else 0 := by rfl

/-- Applied expansion of `negQuarticFin4Coeffs`. -/
@[grind =] lemma negQuarticFin4Coeffs_apply (S : Finset (Fin 4)) :
    negQuarticFin4Coeffs S = if S = Finset.univ then -1 else 0 := by rfl

/-- `1` minimizes `negQuarticFin4Coeffs` and its Boolean step with value `-1`. -/
theorem isHOBOMinSol_negQuarticFin4Coeffs_one :
    IsHOBOMinSol negQuarticFin4Coeffs (1 : Fin 4 → ℝ) ∧
      IsHOBOMinSol (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 negQuarticFin4Coeffs) 1 ∧
      evalPseudoBoolean (pairwiseBooleanStepCoeffs (0 : Fin 4) 1 2 negQuarticFin4Coeffs) 1 = -1 ∧
      evalPseudoBoolean negQuarticFin4Coeffs 1 = -1 := by
  have heval (x : Fin 4 → ℝ) :
      evalPseudoBoolean negQuarticFin4Coeffs x = -(x 0 * x 1 * x 2 * x 3) := by
    rw [show negQuarticFin4Coeffs = tc Finset.univ (-1) from rfl, evalPseudoBoolean_univ_fin4]
    ring
  have hmin1 : IsHOBOMinSol negQuarticFin4Coeffs (1 : Fin 4 → ℝ) :=
    ⟨isBinaryVec_one, fun x' hx' ↦ by
      rw [heval, heval]; have h1 := (binary_prod_four_bounds hx').2; norm_num; linarith⟩
  have hv1 : evalPseudoBoolean negQuarticFin4Coeffs 1 = -1 := by rw [heval]; norm_num
  refine ⟨hmin1, (isHOBOMinSol_pairwiseBooleanStepCoeffs_iff zero_ne_one_fin4
    negQuarticFin4Coeffs (sum_abs_quartic_lt (by norm_num) negQuarticFin4Coeffs_apply) 1).mpr
    ⟨hmin1, by norm_num⟩, ?_, hv1⟩
  rw [evalPseudoBoolean_pairwiseBooleanStepCoeffs_mul zero_ne_one_fin4 2 negQuarticFin4Coeffs
    isBinaryVec_one (by norm_num), show (1 : Option (Fin 4) → ℝ) ∘ Option.some = 1 from rfl, hv1]

/-- Pairwise Ising step on `(0, 1)` reduces `excessDegWeight` of `quarticFin4Coeffs` to `1`. -/
theorem excessDegWeight_pairwiseIsingStep_quarticFin4 :
    excessDegWeight (pairwiseIsingStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) = 1 ∧
      excessDegWeight (pairwiseIsingStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) <
        excessDegWeight quarticFin4Coeffs := by
  have h1 : excessDegWeight (pairwiseIsingStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) = 1 := by
    rw [pairwiseIsingStepCoeffs_def, isingSubstCoeffs_eq_mapped]
    exact excessDegWeight_quarticFin4_step (someSomeEmb (Fin 4))
      (isOrderBounded_two_isingPairCoeffs 0 1 2)
  exact ⟨h1, by rw [h1, excessDegWeight_quarticFin4Coeffs]; omega⟩

private theorem isIsingGroundState_pairwiseIsingStep_quarticFin4_witness :
    let z : Fin 4 → ℝ := ![-1, 1, 1, 1]
    let w : Option (Option (Fin 4)) → ℝ
      | none => -1 | some none => 1 | some (some i) => z i
    IsIsingGroundState quarticFin4Coeffs z ∧
      IsIsingGroundState (pairwiseIsingStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) w ∧
      evalPseudoBoolean (pairwiseIsingStepCoeffs (0 : Fin 4) 1 2 quarticFin4Coeffs) w = -1 ∧
      evalPseudoBoolean quarticFin4Coeffs z = -1 := by
  let z : Fin 4 → ℝ := ![-1, 1, 1, 1]
  let w : Option (Option (Fin 4)) → ℝ | none => -1 | some none => 1 | some (some i) => z i
  have hzs : IsIsingSpinVec z := (isIsingSpinVec_iff z).mpr fun i ↦ by fin_cases i <;> simp [z]
  have hgs : IsIsingGroundState quarticFin4Coeffs z := ⟨hzs, fun z' hz' ↦ by
    rw [evalPseudoBoolean_quarticFin4Coeffs, evalPseudoBoolean_quarticFin4Coeffs,
      show z 0 * z 1 * z 2 * z 3 = -1 by norm_num [z]]
    have habs (i : Fin 4) : |z' i| = 1 := by
      rcases (isIsingSpinVec_iff z').mp hz' i with h | h <;> norm_num [h]
    exact (abs_le.mp (show |z' 0 * z' 1 * z' 2 * z' 3| ≤ 1 by simp [abs_mul, habs])).1⟩
  have hwm : w none = w (some (some 0)) * w (some (some 1)) := by norm_num [w, z]
  have hww : w (some none) = isingPairWitnessD (w (some (some 0))) (w (some (some 1))) := by
    norm_num [w, z, isingPairWitnessD_def]
  have hez : evalPseudoBoolean quarticFin4Coeffs z = -1 := by
    rw [evalPseudoBoolean_quarticFin4Coeffs]; norm_num [z]
  have hwz : w ∘ Option.some ∘ Option.some = z := by ext i; rfl
  have hws : IsIsingSpinVec (w ∘ Option.some ∘ Option.some) := hwz ▸ hzs
  refine ⟨hgs, (isIsingGroundState_pairwiseIsingStepCoeffs_iff zero_ne_one_fin4 quarticFin4Coeffs
    (sum_abs_quartic_lt (by norm_num) quarticFin4Coeffs_apply) w).mpr ⟨hgs, hwm, hww⟩, ?_, hez⟩
  rw [evalPseudoBoolean_pairwiseIsingStepCoeffs_mul zero_ne_one_fin4 2
    quarticFin4Coeffs hws hwm hww, hwz, hez]
end QuarticBenchmarks

end PaperLib.Optimization.Hobo
