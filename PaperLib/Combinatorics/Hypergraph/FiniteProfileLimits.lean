module

public import PaperLib.Combinatorics.Hypergraph.DenseLimitSpace
public import PaperLib.Combinatorics.Hypergraph.Pattern

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite Profiles, Dense-Limit Stability Predicates, and Weighted Optimizer Spaces

Finite `r`-uniform hypergraph profiles, their largest-fractional-parts realizations and dense
limits in `DenseLimitSpace r`, asymptotically extremal sequences, edit distance to hypergraph
classes, five topological and structural stability predicates on `extremalSpace r ℱ` (uniqueness,
connectedness, quantum-statistic symmetry breaking, separated two-phase decomposition, and
Erdős–Simonovits stability), and weighted homomorphism-density models with their closed limit and
optimizer spaces:

1. **Weighted uniform patterns, partition sizes, and realizations**: `WeightedUniformPattern`,
   `profilePartitionSizes`, `sum_profilePartitionSizes_eq`, `profileRealizations`, and
   `profileRealizations_nonempty`.
2. **Profile homomorphism densities and dense limits**: `profileHomDensity`, `profileLimitVec`,
   `profileLimitVec_mem_closure`, `profileLimit`, and `homDensityLimit_profileLimit`.
3. **Asymptotic extremality, edit distance, and structural predicates**: `IsAsymptoticallyExtremal`,
   `editDistToClass`, `HasUniqueExtremalLimit`, `HasConnectedExtremalSpace`,
   `HasSymmetryBreaking`, `HasTwoPhaseDecomposition`, `HasErdosSimonovitsStability`, and their
   structural implications.
4. **Weighted models and optimizer spaces**: `weightedDensity`, `weightedDensR`,
   `weightedDensR_eq_factorial_mul_lagrangianPoly`, `weightedLimitVec`, `weightedLimitSpace`,
   `isClosed_weightedLimitSpace`, `optimizerSpace`, and `isClosed_optimizerSpace`.
5. **Non-vacuity and separation witnesses**: concrete 0-axiom witnesses on 2-graphs for
   `WeightedUniformPattern`, `profileLimit`, `HasUniqueExtremalLimit`, `HasConnectedExtremalSpace`,
   `HasErdosSimonovitsStability`, `weightedDensR`, and `optimizerSpace`.

All results use only standard Lean axioms.

## Main declarations

- `Hypergraph.WeightedUniformPattern`, `Hypergraph.profilePartitionSizes`,
  `Hypergraph.floor_le_profilePartitionSizes`, `Hypergraph.profilePartitionSizes_le_floor_add_one`,
  `Hypergraph.sum_profilePartitionSizes_eq`
- `Hypergraph.profileRealizations`, `Hypergraph.mem_profileRealizations_iff`,
  `Hypergraph.profileRealizations_nonempty`
- `Hypergraph.profileHomDensity`, `Hypergraph.profileHomDensity_nonneg`,
  `Hypergraph.profileHomDensity_le_one`, `Hypergraph.profileLimitVec`,
  `Hypergraph.profileLimitVec_mem_closure`, `Hypergraph.profileLimit`,
  `Hypergraph.homDensityLimit_profileLimit`, `Hypergraph.edgeDensityLimit_profileLimit`
- `Hypergraph.IsAsymptoticallyExtremal`, `Hypergraph.editDistToClass`,
  `Hypergraph.HasUniqueExtremalLimit`, `Hypergraph.HasConnectedExtremalSpace`,
  `Hypergraph.HasSymmetryBreaking`, `Hypergraph.HasTwoPhaseDecomposition`,
  `Hypergraph.HasErdosSimonovitsStability`
- `Hypergraph.weightedDensity`, `Hypergraph.weightedDensR`,
  `Hypergraph.weightedDensR_eq_factorial_mul_lagrangianPoly`, `Hypergraph.weightedLimitVec`,
  `Hypergraph.weightedLimitSpace`, `Hypergraph.isClosed_weightedLimitSpace`,
  `Hypergraph.optimizerSpace`, `Hypergraph.isClosed_optimizerSpace`
-/

public section

open Finset Filter Topology TauCeti TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### 1. Finite profiles, partition sizes, and realizations -/

section WeightedUniformPatterns

/-- A finite `r`-uniform hypergraph profile `P = (a, M_P)` consisting of `q > 0` probability
weights `a : Fin q → ℝ` and an `r`-uniform pattern `M_P` on `Fin q`. -/
structure WeightedUniformPattern (r : ℕ) : Type where
  /-- Number of vertex types `q`. -/
  q : ℕ
  /-- Positivity of the number of vertex types. -/
  hq : 0 < q
  /-- Type probability weights `a : Fin q → ℝ`. -/
  weights : Fin q → ℝ
  /-- Nonnegativity of type weights. -/
  weights_nonneg : ∀ i, 0 ≤ weights i
  /-- Normalization of type weights to sum to `1`. -/
  weights_sum : ∑ i, weights i = 1
  /-- Pattern `M_P` of `r`-multisets on `Fin q`. -/
  pattern : TauCeti.UniformPattern r q

/-- The weight vector of a finite profile lies in the probability simplex `simplexSet (Fin P.q)`. -/
theorem WeightedUniformPattern.weights_mem_simplexSet {r : ℕ} (P : WeightedUniformPattern r) :
    P.weights ∈ simplexSet (Fin P.q) :=
  mem_simplexSet_iff.mpr ⟨P.weights_nonneg, P.weights_sum⟩

/-- Every weight coordinate of a finite profile is at most `1`. -/
theorem WeightedUniformPattern.weights_le_one {r : ℕ} (P : WeightedUniformPattern r) (i : Fin P.q) :
    P.weights i ≤ 1 := by
  have hle : P.weights i ≤ ∑ j : Fin P.q, P.weights j :=
    Finset.single_le_sum (fun j _ ↦ P.weights_nonneg j) (Finset.mem_univ i)
  exact hle.trans_eq P.weights_sum

private noncomputable def profileRank {q : ℕ} (a : Fin q → ℝ) (n : ℕ) (i : Fin q) : ℕ :=
  (Finset.univ.filter fun j : Fin q ↦ Int.fract (a i * n) < Int.fract (a j * n) ∨
    (Int.fract (a i * n) = Int.fract (a j * n) ∧ j.1 < i.1)).card

private lemma profileRank_lt {q : ℕ} (a : Fin q → ℝ) (n : ℕ) (i : Fin q) :
    profileRank a n i < q := by
  refine (Finset.card_le_card (t := Finset.univ.erase i) fun j hj ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ by
      subst h
      rcases (Finset.mem_filter.mp hj).2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h,
      Finset.mem_univ _⟩).trans_lt ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  exact Nat.sub_lt i.pos one_pos

private lemma profileRank_injective {q : ℕ} (a : Fin q → ℝ) (n : ℕ) :
    Function.Injective (profileRank a n) := by
  let key : Fin q → Lex (ℝ × ℕ) := fun i ↦ toLex (-Int.fract (a i * n), i.1)
  have hrank : ∀ i, profileRank a n i = (Finset.univ.filter fun j ↦ key j < key i).card :=
    fun i ↦ congrArg Finset.card (Finset.ext fun j ↦ by
      simp [key, Prod.Lex.lt_iff, neg_lt_neg_iff, neg_inj, eq_comm])
  have hlt : ∀ {x y}, key x < key y → profileRank a n x < profileRank a n y := fun {x y} h ↦ by
    rw [hrank x, hrank y]
    have hmem : x ∈ Finset.univ.filter fun j ↦ key j < key y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
    exact Finset.card_lt_card
      ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩,
        fun hs ↦ lt_irrefl _ (Finset.mem_filter.mp (hs hmem)).2⟩
  intro i j hij
  rcases lt_trichotomy (key i) (key j) with h | h | h
  · exact absurd hij (hlt h).ne
  · exact Fin.ext (congrArg (fun x : Lex (ℝ × ℕ) ↦ (ofLex x).2) h)
  · exact absurd hij.symm (hlt h).ne

private lemma card_filter_profileRank_lt {q : ℕ} (a : Fin q → ℝ) (n rem : ℕ) (hrem : rem ≤ q) :
    (Finset.univ.filter fun i : Fin q ↦ profileRank a n i < rem).card = rem := by
  have heq : (Finset.univ : Finset (Fin q)).image (profileRank a n) = Finset.range q :=
    Finset.eq_of_subset_of_card_le
      (fun _ hk ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hk
        hi ▸ Finset.mem_range.mpr (profileRank_lt a n i))
      (by
        rw [Finset.card_image_of_injective _ (profileRank_injective a n), Finset.card_univ,
          Fintype.card_fin, Finset.card_range])
  rw [← Finset.card_image_of_injective _ (profileRank_injective a n),
    show (Finset.univ.filter fun i : Fin q ↦ profileRank a n i < rem).image (profileRank a n) =
        Finset.range rem from Finset.ext fun k ↦ by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨_, hi, hk⟩ ↦ hk ▸ hi, fun hk ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr (hk.trans_le hrem))
        ⟨i, hi ▸ hk, hi⟩⟩,
    Finset.card_range]

/-- Largest-fractional-parts partition sizes of `n` vertices for weight vector `a : Fin q → ℝ`,
with ties broken in favor of smaller type indices. -/
noncomputable def profilePartitionSizes {q : ℕ} (a : Fin q → ℝ) (n : ℕ) : Fin q → ℕ :=
  let base : Fin q → ℕ := fun i ↦ Int.toNat ⌊a i * (n : ℝ)⌋
  fun i ↦ base i + if profileRank a n i < n - ∑ j : Fin q, base j then 1 else 0

/-- Definitional unfolding of `profilePartitionSizes` at coordinate `i`. -/
lemma profilePartitionSizes_def {q : ℕ} (a : Fin q → ℝ) (n : ℕ) (i : Fin q) :
    profilePartitionSizes a n i = Int.toNat ⌊a i * (n : ℝ)⌋ +
      if (Finset.univ.filter fun j : Fin q ↦
          Int.fract (a i * (n : ℝ)) < Int.fract (a j * (n : ℝ)) ∨
            (Int.fract (a i * (n : ℝ)) = Int.fract (a j * (n : ℝ)) ∧ j.1 < i.1)).card <
        n - ∑ j : Fin q, Int.toNat ⌊a j * (n : ℝ)⌋ then 1 else 0 := by rfl

/-- Each part size is at least the floor `⌊a i * n⌋₊`. -/
theorem floor_le_profilePartitionSizes {q : ℕ} (a : Fin q → ℝ) (n : ℕ) (i : Fin q) :
    Int.toNat ⌊a i * (n : ℝ)⌋ ≤ profilePartitionSizes a n i :=
  Nat.le_add_right _ _

/-- Each part size is at most `⌊a i * n⌋₊ + 1`. -/
theorem profilePartitionSizes_le_floor_add_one {q : ℕ} (a : Fin q → ℝ) (n : ℕ) (i : Fin q) :
    profilePartitionSizes a n i ≤ Int.toNat ⌊a i * (n : ℝ)⌋ + 1 := by
  rw [profilePartitionSizes_def]
  split_ifs <;> omega

/-- The largest-fractional-parts partition sizes sum to `n` for every probability weight vector. -/
theorem sum_profilePartitionSizes_eq {q : ℕ} (a : Fin q → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i = 1) (n : ℕ) : ∑ i : Fin q, profilePartitionSizes a n i = n := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at hsum
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let base : Fin q → ℕ := fun i ↦ Int.toNat ⌊a i * (n : ℝ)⌋
  have hcast : ∀ i, (base i : ℝ) = ((⌊a i * (n : ℝ)⌋ : ℤ) : ℝ) := fun i ↦ by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (ha i) n.cast_nonneg))
  have hsum_eq : ∑ i : Fin q, a i * (n : ℝ) = n := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsum_le : ∑ i : Fin q, base i ≤ n := by
    exact_mod_cast (Finset.sum_le_sum fun i _ ↦ (hcast i).symm ▸ Int.floor_le _).trans_eq hsum_eq
  have hn_lt : n < (∑ i : Fin q, base i) + q := by
    have hreal : (n : ℝ) < ((∑ i : Fin q, base i) + q : ℕ) := by
      push_cast
      exact hsum_eq.symm.trans_lt ((Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun i _ ↦ (hcast i).symm ▸ Int.lt_floor_add_one _).trans_eq (by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]))
    exact_mod_cast hreal
  change ∑ i : Fin q, (base i + if profileRank a n i < n - ∑ j, base j then 1 else 0) = n
  rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
    card_filter_profileRank_lt a n _ (by omega), Nat.add_sub_cancel' hsum_le]

/-- Set `𝔅_P(V)` of blowup realizations of a finite profile `P` on vertex type `V` with exact
largest-fractional-parts class sizes. -/
def profileRealizations {r : ℕ} (P : WeightedUniformPattern r) (V : Type*) [Fintype V] :
    Set (UniformHypergraph r V) :=
  {H | ∃ c : V → Fin P.q,
    (∀ i, (Finset.univ.filter (c · = i)).card = profilePartitionSizes P.weights (Fintype.card V) i)
    ∧ H = P.pattern.blowup c}

/-- Definitional unfolding of `profileRealizations`. -/
lemma profileRealizations_def {r : ℕ} (P : WeightedUniformPattern r) (V : Type*) [Fintype V] :
    profileRealizations P V =
      {H | ∃ c : V → Fin P.q,
        (∀ i, (Finset.univ.filter (c · = i)).card =
          profilePartitionSizes P.weights (Fintype.card V) i)
        ∧ H = P.pattern.blowup c} := by rfl

/-- Membership characterization for `profileRealizations`. -/
@[simp] lemma mem_profileRealizations_iff {r : ℕ} {P : WeightedUniformPattern r} {V : Type*}
  [Fintype V]
    {H : UniformHypergraph r V} :
    H ∈ profileRealizations P V ↔
      ∃ c : V → Fin P.q,
        (∀ i, (Finset.univ.filter (c · = i)).card =
          profilePartitionSizes P.weights (Fintype.card V) i)
        ∧ H = P.pattern.blowup c := by rfl

private lemma exists_coloring_card_eq {q : ℕ} {V : Type*} [Fintype V] (sz : Fin q → ℕ)
    (hsum : ∑ i : Fin q, sz i = Fintype.card V) :
    ∃ c : V → Fin q, ∀ i, (Finset.univ.filter (c · = i)).card = sz i := by
  let e : V ≃ Σ i : Fin q, Fin (sz i) := (Fintype.equivFin V).trans
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hsum])).symm
  refine ⟨fun v ↦ (e v).1, fun i ↦ ?_⟩
  have e₁ : {v : V // (e v).1 = i} ≃ {p : Σ j : Fin q, Fin (sz j) // p.1 = i} :=
    Equiv.subtypeEquiv e fun _ ↦ Iff.rfl
  have e₂ : {p : Σ j : Fin q, Fin (sz j) // p.1 = i} ≃ Fin (sz i) :=
    ⟨fun ⟨⟨_, u⟩, hj⟩ ↦ hj ▸ u, fun u ↦ ⟨⟨i, u⟩, rfl⟩,
      fun ⟨⟨_, _⟩, hj⟩ ↦ by subst hj; rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (e₁.trans e₂), Fintype.card_fin]

/-- Every finite profile admits at least one realization on every finite vertex type `V`. -/
theorem profileRealizations_nonempty {r : ℕ} (P : WeightedUniformPattern r) (V : Type*) [Fintype V]
    :
    (profileRealizations P V).Nonempty := by
  obtain ⟨c, hc⟩ := exists_coloring_card_eq (profilePartitionSizes P.weights (Fintype.card V))
    (sum_profilePartitionSizes_eq P.weights P.weights_nonneg P.weights_sum (Fintype.card V))
  exact ⟨P.pattern.blowup c, c, hc, rfl⟩

end WeightedUniformPatterns

/-! ### 2. Profile homomorphism densities and dense limits -/

section ProfileLimits

/-- Limiting homomorphism density `t(F, W_P)` of a finite `r`-uniform hypergraph `F` in a finite
profile `P`. -/
noncomputable def profileHomDensity {r : ℕ} (P : WeightedUniformPattern r) {m : ℕ}
    (F : UniformHypergraph r (Fin m)) : ℝ :=
  ∑ φ : Fin m → Fin P.q, (∏ u : Fin m, P.weights (φ u)) *
    (if ∀ e ∈ F.edges, (e.val.map φ) ∈ P.pattern.edges then 1 else 0)

/-- Definitional unfolding of `profileHomDensity`. -/
lemma profileHomDensity_def {r : ℕ} (P : WeightedUniformPattern r) {m : ℕ}
    (F : UniformHypergraph r (Fin m)) :
    profileHomDensity P F = ∑ φ : Fin m → Fin P.q, (∏ u : Fin m, P.weights (φ u)) *
      (if ∀ e ∈ F.edges, (e.val.map φ) ∈ P.pattern.edges then 1 else 0) := by rfl

/-- Nonnegativity of `profileHomDensity`. -/
theorem profileHomDensity_nonneg {r : ℕ} (P : WeightedUniformPattern r) {m : ℕ}
    (F : UniformHypergraph r (Fin m)) : 0 ≤ profileHomDensity P F := by
  rw [profileHomDensity_def]
  exact Finset.sum_nonneg fun φ _ ↦ mul_nonneg
    (Finset.prod_nonneg fun u _ ↦ P.weights_nonneg (φ u)) (by split_ifs <;> norm_num)

/-- Upper bound `profileHomDensity P F ≤ 1`. -/
theorem profileHomDensity_le_one {r : ℕ} (P : WeightedUniformPattern r) {m : ℕ}
    (F : UniformHypergraph r (Fin m)) : profileHomDensity P F ≤ 1 := by
  rw [profileHomDensity_def]
  calc
    ∑ φ : Fin m → Fin P.q, (∏ u : Fin m, P.weights (φ u)) *
        (if ∀ e ∈ F.edges, (e.val.map φ) ∈ P.pattern.edges then (1 : ℝ) else 0)
      ≤ ∑ φ : Fin m → Fin P.q, ∏ u : Fin m, P.weights (φ u) := by
          refine Finset.sum_le_sum fun φ _ ↦ ?_
          have hprod : 0 ≤ ∏ u : Fin m, P.weights (φ u) :=
            Finset.prod_nonneg fun u _ ↦ P.weights_nonneg (φ u)
          split_ifs <;> linarith
    _ = ∏ _u : Fin m, ∑ i : Fin P.q, P.weights i := by
          simpa [Fintype.piFinset_univ] using
            (Fintype.prod_sum (fun (_ : Fin m) (i : Fin P.q) ↦ P.weights i)).symm
    _ = 1 := by simp [P.weights_sum]

/-- Homomorphism-density coordinate sequence `(t(F_ℓ, W_P))_{ℓ ∈ ℕ}` of a finite profile `P`. -/
noncomputable def profileLimitVec {r : ℕ} (P : WeightedUniformPattern r) (ℓ : ℕ) : ℝ :=
  profileHomDensity P (enumFinHypergraph r ℓ).2

/-- Definitional unfolding of `profileLimitVec`. -/
lemma profileLimitVec_def {r : ℕ} (P : WeightedUniformPattern r) :
    profileLimitVec P = fun ℓ ↦ profileHomDensity P (enumFinHypergraph r ℓ).2 := by rfl

/-- Pointwise evaluation of `profileLimitVec`. -/
@[simp] lemma profileLimitVec_apply {r : ℕ} (P : WeightedUniformPattern r) (ℓ : ℕ) :
    profileLimitVec P ℓ = profileHomDensity P (enumFinHypergraph r ℓ).2 := by rfl

private lemma tendsto_profilePartitionSizes_div {q : ℕ} (a : Fin q → ℝ) (ha : ∀ i, 0 ≤ a i)
    (i : Fin q) :
    Tendsto (fun n : ℕ ↦ (profilePartitionSizes a (n + 1) i : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (nhds (a i)) := by
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_)
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))))
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hfl : (Int.toNat ⌊a i * ((n + 1 : ℕ) : ℝ)⌋ : ℝ) = ⌊a i * ((n + 1 : ℕ) : ℝ)⌋ := by
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (ha i) hn0.le))
  have hlo : ⌊a i * ((n + 1 : ℕ) : ℝ)⌋ ≤ (profilePartitionSizes a (n + 1) i : ℝ) :=
    hfl ▸ Nat.cast_le.mpr (floor_le_profilePartitionSizes a (n + 1) i)
  have hhi : (profilePartitionSizes a (n + 1) i : ℝ) ≤ ⌊a i * ((n + 1 : ℕ) : ℝ)⌋ + 1 := by
    have h := Nat.cast_le (α := ℝ).mpr (profilePartitionSizes_le_floor_add_one a (n + 1) i)
    rwa [Nat.cast_add, Nat.cast_one, hfl] at h
  have hfl1 := Int.floor_le (a i * ((n + 1 : ℕ) : ℝ))
  have hfl2 := Int.lt_floor_add_one (a i * ((n + 1 : ℕ) : ℝ))
  simp only [Function.comp_apply, Real.norm_eq_abs]
  have hsub : (profilePartitionSizes a (n + 1) i : ℝ) / ((n + 1 : ℕ) : ℝ) - a i =
      ((profilePartitionSizes a (n + 1) i : ℝ) - a i * ((n + 1 : ℕ) : ℝ)) /
        ((n + 1 : ℕ) : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hn0.ne']
  rw [hsub, abs_div, abs_of_pos hn0, div_le_div_iff_of_pos_right hn0, abs_le]
  constructor <;> linarith

private lemma card_filter_abs_diff_le_of_injOn {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (I : Finset α)
    (hpq : ∀ x ∈ I, p x ↔ q x) :
    |((Finset.univ.filter p).card : ℝ) - ((Finset.univ.filter q).card : ℝ)| ≤
      ((Finset.univ \ I).card : ℝ) := by
  have hI : ((Finset.univ.filter p).filter (· ∈ I)).card =
      ((Finset.univ.filter q).filter (· ∈ I)).card := congrArg Finset.card (Finset.ext fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hx⟩ ↦ ⟨(hpq x hx).mp h, hx⟩, fun ⟨h, hx⟩ ↦ ⟨(hpq x hx).mpr h, hx⟩⟩)
  have hle : ∀ r : α → Prop, ∀ [DecidablePred r],
      (((Finset.univ.filter r).filter (fun x ↦ ¬x ∈ I)).card : ℝ) ≤ (Finset.univ \ I).card :=
    fun r _ ↦ Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  rw [← (Finset.univ.filter p).card_filter_add_card_filter_not (· ∈ I),
    ← (Finset.univ.filter q).card_filter_add_card_filter_not (· ∈ I), hI, Nat.cast_add,
    Nat.cast_add, add_sub_add_left_eq_sub, abs_le]
  constructor <;> linarith [hle p, hle q, Nat.cast_nonneg (α := ℝ)
    ((Finset.univ.filter p).filter (fun x ↦ ¬x ∈ I)).card,
    Nat.cast_nonneg (α := ℝ) ((Finset.univ.filter q).filter (fun x ↦ ¬x ∈ I)).card]

/-- The homomorphism-density coordinate sequence of every finite profile lies in the closure
`closure (finiteHomDensitySet r)`. -/
theorem profileLimitVec_mem_closure {r : ℕ} (P : WeightedUniformPattern r) :
    profileLimitVec P ∈ closure (finiteHomDensitySet r) := by
  choose B hB using fun n : ℕ ↦ profileRealizations_nonempty P (Fin (n + 1))
  have hlim : Tendsto (fun n : ℕ ↦ graphHomDensityVec r ⟨n + 1, B n⟩) atTop
      (nhds (profileLimitVec P)) := by
    rw [tendsto_pi_nhds]
    intro ℓ
    rcases hFl : enumFinHypergraph r ℓ with ⟨m, F⟩
    choose c hc_fib hc_eq using fun n : ℕ ↦ by
      simpa [Fintype.card_fin] using mem_profileRealizations_iff.mp (hB n)
    let approx : ℕ → ℝ := fun n ↦ ∑ φ : Fin m → Fin P.q,
      (∏ u : Fin m, (profilePartitionSizes P.weights (n + 1) (φ u) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        (if ∀ e ∈ F.edges, (e.val.map φ) ∈ P.pattern.edges then (1 : ℝ) else 0)
    have happrox_lim : Tendsto approx atTop (nhds (profileLimitVec P ℓ)) := by
      rw [profileLimitVec_apply, hFl, profileHomDensity_def]
      exact tendsto_finsetSum _ fun φ _ ↦ (tendsto_finsetProd _ fun u _ ↦
        tendsto_profilePartitionSizes_div P.weights P.weights_nonneg (φ u)).mul
        (tendsto_const_nhds
          (x := if ∀ e ∈ F.edges, e.val.map φ ∈ P.pattern.edges then (1 : ℝ) else 0))
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        graphHomDensityVec r ⟨n + 1, B n⟩ ℓ - approx n) atTop (nhds 0) := by
      have hdesc : Tendsto (fun n : ℕ ↦
          ((n + 1).descFactorial m : ℝ) / ((n + 1 : ℕ) : ℝ) ^ m) atTop (nhds 1) :=
        ((tendsto_factorial_mul_choose_div_pow m).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp [Function.comp_apply]
          rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_)
        (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdesc)
      rw [Real.norm_eq_abs, graphHomDensityVec_apply, hFl, F.homDensity_def, hc_eq n]
      simp only [Fintype.card_fin, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, homCount_def]
      let p : (Fin m → Fin (n + 1)) → Prop := fun ψ ↦ F.IsHom (P.pattern.blowup (c n)) ψ
      let q : (Fin m → Fin (n + 1)) → Prop :=
        fun ψ ↦ ∀ e ∈ F.edges, (e.val.map (c n ∘ ψ)) ∈ P.pattern.edges
      let I : Finset (Fin m → Fin (n + 1)) :=
        (Finset.univ : Finset (Fin m ↪ Fin (n + 1))).map ⟨DFunLike.coe, DFunLike.coe_injective⟩
      have hpq : ∀ ψ ∈ I, p ψ ↔ q ψ := by
        rintro _ hψ
        rcases Finset.mem_map.mp hψ with ⟨emb, _, rfl⟩
        simp only [p, q, isHom_iff, UniformPattern.mem_edges_blowup_iff,
          Function.Embedding.coeFn_mk]
        exact forall₂_congr fun e _ ↦ by
          rw [UniformPattern.profile_image emb.injective, UniformPattern.profile_def]
      have hcard_I : I.card = (n + 1).descFactorial m := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_fin]
      have happrox_eq : approx n = ((Finset.univ.filter q).card : ℝ) / ((n + 1 : ℕ) : ℝ) ^ m := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun ψ ↦ c n ∘ ψ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _), Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun φ _ ↦ ?_
        rw [← div_eq_mul_inv]
        have hfib : (Finset.univ.filter fun ψ : Fin m → Fin (n + 1) ↦ c n ∘ ψ = φ).card =
            ∏ u : Fin m, profilePartitionSizes P.weights (n + 1) (φ u) := by
          rw [show (Finset.univ.filter fun ψ : Fin m → Fin (n + 1) ↦ c n ∘ ψ = φ) =
            Fintype.piFinset (fun u : Fin m ↦ Finset.univ.filter (c n · = φ u)) from
              Finset.ext fun ψ ↦ by simp [funext_iff], Fintype.card_piFinset]
          exact Finset.prod_congr rfl fun u _ ↦ hc_fib n (φ u)
        split_ifs with hφ
        · rw [mul_one, show (Finset.univ.filter q).filter (c n ∘ · = φ) =
              Finset.univ.filter (c n ∘ · = φ) from Finset.ext fun ψ ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, q]
                exact ⟨And.right, fun h ↦ ⟨fun e he ↦ h ▸ hφ e he, h⟩⟩,
            hfib, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        · rw [mul_zero, show (Finset.univ.filter q).filter (c n ∘ · = φ) = ∅ from
              Finset.eq_empty_iff_forall_notMem.mpr fun ψ hψ ↦ hφ fun e he ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, q] at hψ
                exact hψ.2 ▸ hψ.1 e he, Finset.card_empty, Nat.cast_zero, zero_div]
      have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ m := by positivity
      have hle_pow : (n + 1).descFactorial m ≤ (n + 1) ^ m := by
        simpa [hcard_I, Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ I
      rw [happrox_eq, ← sub_div, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      refine (card_filter_abs_diff_le_of_injOn p q I hpq).trans_eq ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, hcard_I, Nat.cast_sub hle_pow, Nat.cast_pow]
      field_simp [hden.ne']
    simpa using hdiff_lim.add happrox_lim
  exact mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ mem_finiteHomDensitySet_iff.mpr ⟨⟨n +
      1, B n⟩, Nat.succ_pos n, rfl⟩)

/-- The dense limit object `W_P ∈ DenseLimitSpace r` associated with a finite profile `P`. -/
noncomputable def profileLimit {r : ℕ} (P : WeightedUniformPattern r) : DenseLimitSpace r :=
  ⟨profileLimitVec P, profileLimitVec_mem_closure P⟩

/-- Definitional unfolding of `profileLimit`. -/
lemma profileLimit_def {r : ℕ} (P : WeightedUniformPattern r) :
    profileLimit P = ⟨profileLimitVec P, profileLimitVec_mem_closure P⟩ := by rfl

/-- Coordinate sequence of `profileLimit P`. -/
@[simp] lemma profileLimit_val {r : ℕ} (P : WeightedUniformPattern r) :
    (profileLimit P).val = profileLimitVec P := by rfl

/-- Limit homomorphism density of `F` in `profileLimit P` equals `profileHomDensity P F.2`. -/
@[simp] theorem homDensityLimit_profileLimit {r : ℕ} (P : WeightedUniformPattern r)
    (F : Σ m : ℕ, UniformHypergraph r (Fin m)) :
    homDensityLimit (profileLimit P) F = profileHomDensity P F.2 := by
  rw [homDensityLimit_def, profileLimit_val, profileLimitVec_apply,
    enumFinHypergraph_indexOfFinHypergraph]

/-- Limit edge density of `profileLimit P` equals `profileHomDensity P (oneEdgeGraph r)`. -/
theorem edgeDensityLimit_profileLimit {r : ℕ} (P : WeightedUniformPattern r) :
    edgeDensityLimit r (profileLimit P) = profileHomDensity P (oneEdgeGraph r) := by
  rw [edgeDensityLimit_def, homDensityLimit_profileLimit]

end ProfileLimits

/-! ### 3. Asymptotic extremality, edit distance, and structural stability predicates -/

section StructuralPredicates

/-- A sequence `(G_n)` of finite `r`-uniform hypergraphs is asymptotically extremal for `ℱ` if each
`G_n` is `ℱ`-free, the vertex counts diverge to infinity, and the edge densities converge to
`turanDensity r ℱ`. -/
def IsAsymptoticallyExtremal (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    (G : ℕ → Σ m : ℕ, UniformHypergraph r (Fin m)) : Prop :=
  (∀ n, (G n).2.IsFree ℱ) ∧ Tendsto (fun n ↦ (G n).1) atTop atTop ∧
    Tendsto (fun n ↦ ((G n).2.edges.card : ℝ) / ((G n).1.choose r : ℝ))
      atTop (nhds (turanDensity r ℱ))

/-- Definitional unfolding of `IsAsymptoticallyExtremal`. -/
lemma isAsymptoticallyExtremal_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)))
    (G : ℕ → Σ m : ℕ, UniformHypergraph r (Fin m)) :
    IsAsymptoticallyExtremal r ℱ G =
      ((∀ n, (G n).2.IsFree ℱ) ∧ Tendsto (fun n ↦ (G n).1) atTop atTop ∧
        Tendsto (fun n ↦ ((G n).2.edges.card : ℝ) / ((G n).1.choose r : ℝ))
          atTop (nhds (turanDensity r ℱ))) := by rfl

/-- Characterization of `IsAsymptoticallyExtremal`. -/
lemma isAsymptoticallyExtremal_iff {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : ℕ → Σ m : ℕ, UniformHypergraph r (Fin m)} :
    IsAsymptoticallyExtremal r ℱ G ↔
      (∀ n, (G n).2.IsFree ℱ) ∧ Tendsto (fun n ↦ (G n).1) atTop atTop ∧
        Tendsto (fun n ↦ ((G n).2.edges.card : ℝ) / ((G n).1.choose r : ℝ))
          atTop (nhds (turanDensity r ℱ)) := by rfl

/-- Minimum edit distance `edit(G, ℭ)` from `G` to a class `ℭ` of `r`-uniform hypergraphs on vertex
type `V`. -/
noncomputable def editDistToClass {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) (ℭ : Set (UniformHypergraph r V)) : ℕ :=
  sInf {d | ∃ H ∈ ℭ, G.editDist H = d}

/-- Definitional unfolding of `editDistToClass`. -/
lemma editDistToClass_def {r : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph r V)
    (ℭ : Set (UniformHypergraph r V)) :
    editDistToClass G ℭ = sInf {d | ∃ H ∈ ℭ, G.editDist H = d} := by rfl

/-- Upper bound `editDistToClass G ℭ ≤ G.editDist H` for any `H ∈ ℭ`. -/
theorem editDistToClass_le_of_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {G H : UniformHypergraph r V} {ℭ : Set (UniformHypergraph r V)} (hH : H ∈ ℭ) :
    editDistToClass G ℭ ≤ G.editDist H :=
  Nat.sInf_le ⟨H, hH, rfl⟩

/-- If `G ∈ ℭ`, then `editDistToClass G ℭ = 0`. -/
theorem editDistToClass_eq_zero_of_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {ℭ : Set (UniformHypergraph r V)} (hG : G ∈ ℭ) :
    editDistToClass G ℭ = 0 :=
  Nat.eq_zero_of_le_zero ((editDistToClass_le_of_mem hG).trans_eq (G.editDist_self))

/-- For every nonempty class `ℭ`, the minimum edit distance `editDistToClass G ℭ` is attained. -/
theorem exists_mem_editDist_eq_editDistToClass {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) {ℭ : Set (UniformHypergraph r V)} (hℭ : ℭ.Nonempty) :
    ∃ H ∈ ℭ, G.editDist H = editDistToClass G ℭ := by
  rcases hℭ with ⟨H₀, hH₀⟩
  have hne : ({d | ∃ H ∈ ℭ, G.editDist H = d} : Set ℕ).Nonempty := ⟨G.editDist H₀, H₀, hH₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Uniqueness of extremal limits: `extremalSpace r ℱ` is a singleton (`|ℰ(ℱ)| = 1`). -/
def HasUniqueExtremalLimit (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  (extremalSpace r ℱ).Subsingleton ∧ (extremalSpace r ℱ).Nonempty

/-- Definitional unfolding of `HasUniqueExtremalLimit`. -/
lemma hasUniqueExtremalLimit_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    HasUniqueExtremalLimit r ℱ =
      ((extremalSpace r ℱ).Subsingleton ∧ (extremalSpace r ℱ).Nonempty) := by rfl

/-- Characterization of `HasUniqueExtremalLimit`. -/
lemma hasUniqueExtremalLimit_iff {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    HasUniqueExtremalLimit r ℱ ↔
      (extremalSpace r ℱ).Subsingleton ∧ (extremalSpace r ℱ).Nonempty := by rfl

/-- Connectedness of the extremal limit space `extremalSpace r ℱ` as a subspace of
`DenseLimitSpace r`. -/
def HasConnectedExtremalSpace (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  IsConnected (extremalSpace r ℱ)

/-- Definitional unfolding of `HasConnectedExtremalSpace`. -/
lemma hasConnectedExtremalSpace_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    HasConnectedExtremalSpace r ℱ = IsConnected (extremalSpace r ℱ) := by rfl

/-- Characterization of `HasConnectedExtremalSpace`. -/
lemma hasConnectedExtremalSpace_iff {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    HasConnectedExtremalSpace r ℱ ↔ IsConnected (extremalSpace r ℱ) := by rfl

/-- Quantum-statistic symmetry breaking on `extremalSpace r ℱ`: `Sep.eval` attains strictly
positive and strictly negative values on `extremalSpace r ℱ`. -/
def HasSymmetryBreaking (r : ℕ) (Sep : QuantumStat r)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  ∃ Wp ∈ extremalSpace r ℱ, ∃ Wm ∈ extremalSpace r ℱ, Sep.eval Wp > 0 ∧ Sep.eval Wm < 0

/-- Definitional unfolding of `HasSymmetryBreaking`. -/
lemma hasSymmetryBreaking_def (r : ℕ) (Sep : QuantumStat r)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    HasSymmetryBreaking r Sep ℱ =
      (∃ Wp ∈ extremalSpace r ℱ, ∃ Wm ∈ extremalSpace r ℱ,
        Sep.eval Wp > 0 ∧ Sep.eval Wm < 0) := by rfl

/-- Characterization of `HasSymmetryBreaking`. -/
lemma hasSymmetryBreaking_iff {r : ℕ} {Sep : QuantumStat r}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    HasSymmetryBreaking r Sep ℱ ↔
      ∃ Wp ∈ extremalSpace r ℱ, ∃ Wm ∈ extremalSpace r ℱ,
        Sep.eval Wp > 0 ∧ Sep.eval Wm < 0 := by rfl

/-- Separated two-phase decomposition of `extremalSpace r ℱ` with respect to a quantum statistic
`Sep`: there is a margin `η > 0` separating every extremal limit into `Sep.eval ≥ η` or
`Sep.eval ≤ -η`, with both phases inhabited. -/
def HasTwoPhaseDecomposition (r : ℕ) (Sep : QuantumStat r)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  ∃ η > 0, (∀ W ∈ extremalSpace r ℱ, Sep.eval W ≥ η ∨ Sep.eval W ≤ -η) ∧
    (∃ Wp ∈ extremalSpace r ℱ, Sep.eval Wp ≥ η) ∧
    (∃ Wm ∈ extremalSpace r ℱ, Sep.eval Wm ≤ -η)

/-- Definitional unfolding of `HasTwoPhaseDecomposition`. -/
lemma hasTwoPhaseDecomposition_def (r : ℕ) (Sep : QuantumStat r)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    HasTwoPhaseDecomposition r Sep ℱ =
      (∃ η > 0, (∀ W ∈ extremalSpace r ℱ, Sep.eval W ≥ η ∨ Sep.eval W ≤ -η) ∧
        (∃ Wp ∈ extremalSpace r ℱ, Sep.eval Wp ≥ η) ∧
        (∃ Wm ∈ extremalSpace r ℱ, Sep.eval Wm ≤ -η)) := by rfl

/-- Characterization of `HasTwoPhaseDecomposition`. -/
lemma hasTwoPhaseDecomposition_iff {r : ℕ} {Sep : QuantumStat r}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    HasTwoPhaseDecomposition r Sep ℱ ↔
      ∃ η > 0, (∀ W ∈ extremalSpace r ℱ, Sep.eval W ≥ η ∨ Sep.eval W ≤ -η) ∧
        (∃ Wp ∈ extremalSpace r ℱ, Sep.eval Wp ≥ η) ∧
        (∃ Wm ∈ extremalSpace r ℱ, Sep.eval Wm ≤ -η) := by rfl

/-- Erdős–Simonovits stability with respect to a single finite profile `P`: `profileLimit P` is
extremal and every asymptotically extremal sequence is within `o(n^r)` edits of
`profileRealizations P (Fin n)`. -/
def HasErdosSimonovitsStability (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  ∃ P : WeightedUniformPattern r, profileLimit P ∈ extremalSpace r ℱ ∧
    ∀ G : ℕ → Σ m : ℕ, UniformHypergraph r (Fin m), IsAsymptoticallyExtremal r ℱ G →
      ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀,
        (editDistToClass (G n).2 (profileRealizations P (Fin (G n).1)) : ℝ) ≤
          ε * ((G n).1 : ℝ) ^ r

/-- Definitional unfolding of `HasErdosSimonovitsStability`. -/
lemma hasErdosSimonovitsStability_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    HasErdosSimonovitsStability r ℱ =
      (∃ P : WeightedUniformPattern r, profileLimit P ∈ extremalSpace r ℱ ∧
        ∀ G : ℕ → Σ m : ℕ, UniformHypergraph r (Fin m), IsAsymptoticallyExtremal r ℱ G →
          ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀,
            (editDistToClass (G n).2 (profileRealizations P (Fin (G n).1)) : ℝ) ≤
              ε * ((G n).1 : ℝ) ^ r) := by rfl

/-- Characterization of `HasErdosSimonovitsStability`. -/
lemma hasErdosSimonovitsStability_iff {r : ℕ} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    HasErdosSimonovitsStability r ℱ ↔
      ∃ P : WeightedUniformPattern r, profileLimit P ∈ extremalSpace r ℱ ∧
        ∀ G : ℕ → Σ m : ℕ, UniformHypergraph r (Fin m), IsAsymptoticallyExtremal r ℱ G →
          ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀,
            (editDistToClass (G n).2 (profileRealizations P (Fin (G n).1)) : ℝ) ≤
              ε * ((G n).1 : ℝ) ^ r := by rfl

/-- A unique extremal limit implies a connected extremal limit space. -/
theorem HasUniqueExtremalLimit.hasConnectedExtremalSpace {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : HasUniqueExtremalLimit r ℱ) :
    HasConnectedExtremalSpace r ℱ := by
  rw [hasUniqueExtremalLimit_iff] at h
  rcases h.2 with ⟨W, hW⟩
  rw [hasConnectedExtremalSpace_iff, show extremalSpace r ℱ = {W} from
    Set.ext fun W' ↦ ⟨fun hW' ↦ h.1 hW' hW, fun hEq ↦ hEq ▸ hW⟩]
  exact isConnected_singleton

/-- A separated two-phase decomposition implies symmetry breaking for the same quantum statistic. -/
theorem HasTwoPhaseDecomposition.hasSymmetryBreaking {r : ℕ} {Sep : QuantumStat r}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : HasTwoPhaseDecomposition r Sep ℱ) :
    HasSymmetryBreaking r Sep ℱ := by
  rw [hasTwoPhaseDecomposition_iff] at h
  rcases h with ⟨η, hη, _, ⟨Wp, hWp, hWpη⟩, ⟨Wm, hWm, hWmη⟩⟩
  exact hasSymmetryBreaking_iff.mpr ⟨Wp, hWp, Wm, hWm, by linarith, by linarith⟩

/-- Symmetry breaking precludes a unique extremal limit. -/
theorem HasSymmetryBreaking.not_hasUniqueExtremalLimit {r : ℕ} {Sep : QuantumStat r}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : HasSymmetryBreaking r Sep ℱ) :
    ¬ HasUniqueExtremalLimit r ℱ := by
  rw [hasSymmetryBreaking_iff] at h
  rintro huniq
  rw [hasUniqueExtremalLimit_iff] at huniq
  rcases h with ⟨Wp, hWp, Wm, hWm, hpos, hneg⟩
  have heq : Wp = Wm := huniq.1 hWp hWm
  rw [heq] at hpos
  linarith

/-- A separated two-phase decomposition precludes connectedness of `extremalSpace r ℱ`. -/
theorem HasTwoPhaseDecomposition.not_hasConnectedExtremalSpace {r : ℕ} {Sep : QuantumStat r}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (h : HasTwoPhaseDecomposition r Sep ℱ) :
    ¬ HasConnectedExtremalSpace r ℱ := by
  rw [hasTwoPhaseDecomposition_iff] at h
  rcases h with ⟨η, hη, hsplit, ⟨Wp, hWp, hWpη⟩, ⟨Wm, hWm, hWmη⟩⟩
  intro hconn
  rw [hasConnectedExtremalSpace_iff] at hconn
  have him : IsPreconnected (Sep.eval '' extremalSpace r ℱ) :=
    hconn.isPreconnected.image Sep.eval Sep.continuous_eval.continuousOn
  have hzero : (0 : ℝ) ∈ Sep.eval '' extremalSpace r ℱ :=
    him.ordConnected.out ⟨Wm, hWm, rfl⟩ ⟨Wp, hWp, rfl⟩ ⟨by linarith, by linarith⟩
  rcases hzero with ⟨W, hW, hW0⟩
  rcases hsplit W hW with hhi | hlo <;> linarith

end StructuralPredicates

/-! ### 4. Weighted models and optimizer spaces -/

section WeightedModels

/-- Weighted homomorphism density `t(F, G, x)` of `F` in a vertex-weighted `r`-uniform hypergraph
`(G, x)`. -/
def weightedDensity {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (G : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  weightedPatternHomDensity F G x

/-- Definitional unfolding of `weightedDensity`. -/
lemma weightedDensity_def {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (F : UniformHypergraph r U) (G : UniformHypergraph r V)
    (x : V → ℝ) : weightedDensity F G x = weightedPatternHomDensity F G x := by rfl

/-- Explicit sum expansion of `weightedDensity`. -/
lemma weightedDensity_eq_sum {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (F : UniformHypergraph r U) (G : UniformHypergraph r V)
    (x : V → ℝ) :
    weightedDensity F G x = ∑ φ : U → V, if F.IsHom G φ then ∏ u : U, x (φ u) else 0 :=
  weightedPatternHomDensity_def F G x

/-- Nonnegativity of `weightedDensity` for nonnegative vertex weights. -/
theorem weightedDensity_nonneg {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (F : UniformHypergraph r U) (G : UniformHypergraph r V)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ weightedDensity F G x := by
  rw [weightedDensity_eq_sum]
  exact Finset.sum_nonneg fun φ _ ↦ by
    split_ifs
    · exact Finset.prod_nonneg fun u _ ↦ hx (φ u)
    · exact le_rfl

/-- Weighted one-edge density `dens_r(G, x) = t(K_r^{(r)}, G, x)`. -/
def weightedDensR {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  weightedDensity (oneEdgeGraph r) G x

/-- Definitional unfolding of `weightedDensR`. -/
lemma weightedDensR_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (x : V → ℝ) :
    weightedDensR G x = weightedDensity (oneEdgeGraph r) G x := by rfl

/-- Nonnegativity of `weightedDensR` for nonnegative vertex weights. -/
theorem weightedDensR_nonneg {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : 0 ≤ weightedDensR G x :=
  weightedDensity_nonneg (oneEdgeGraph r) G hx

/-- Weighted one-edge density equals `r!` times the Lagrangian polynomial `G.lagrangianPoly x`. -/
theorem weightedDensR_eq_factorial_mul_lagrangianPoly {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (G : UniformHypergraph r V) (x : V → ℝ) :
    weightedDensR G x = (r.factorial : ℝ) * G.lagrangianPoly x := by
  rw [weightedDensR_def, weightedDensity_eq_sum, G.lagrangianPoly_def, Finset.mul_sum]
  have hhom_iff : ∀ φ : Fin r → V, (oneEdgeGraph r).IsHom G φ ↔ Finset.univ.image φ ∈ G.edges := by
    intro φ
    rw [isHom_iff]
    refine ⟨fun h ↦ h Finset.univ ?_, fun h e he ↦ ?_⟩
    · rw [oneEdgeGraph_def, mem_edges_complete, Finset.card_univ, Fintype.card_fin]
    · have heu : e = Finset.univ := Finset.eq_univ_of_card e (by
        rw [oneEdgeGraph_def, mem_edges_complete] at he
        simpa [Fintype.card_fin] using he)
      exact heu ▸ h
  rw [← Finset.sum_filter]
  have hmaps : ∀ φ ∈ Finset.univ.filter (fun φ : Fin r → V ↦ (oneEdgeGraph r).IsHom G φ),
      Finset.univ.image φ ∈ G.edges := fun φ hφ ↦ (hhom_iff φ).mp (Finset.mem_filter.mp hφ).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hcard_e : e.card = r := G.edge_card e he
  have hterm : ∀ φ ∈ (Finset.univ.filter fun φ : Fin r → V ↦ (oneEdgeGraph r).IsHom G φ).filter
      (fun φ ↦ Finset.univ.image φ = e), ∏ u : Fin r, x (φ u) = ∏ v ∈ e, x v := by
    intro φ hφ
    have him : Finset.univ.image φ = e := (Finset.mem_filter.mp hφ).2
    have hinj : Function.Injective φ := by
      have hcard_im : (Finset.univ.image φ).card = (Finset.univ : Finset (Fin r)).card := by
        rw [him, hcard_e, Finset.card_univ, Fintype.card_fin]
      have hset := Finset.injOn_of_card_image_eq hcard_im
      intro a b hab
      exact hset (Finset.mem_univ a) (Finset.mem_univ b) hab
    rw [← him, Finset.prod_image fun a _ b _ h ↦ hinj h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hfib_eq :
      (Finset.univ.filter fun φ : Fin r → V ↦ (oneEdgeGraph r).IsHom G φ).filter
        (fun φ ↦ Finset.univ.image φ = e) =
      Finset.univ.filter (fun φ : Fin r → V ↦ Finset.univ.image φ = e) := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhom_iff]
    exact ⟨And.right, fun h ↦ ⟨h ▸ he, h⟩⟩
  rw [hfib_eq]
  have hbij : Nonempty ({φ : Fin r → V // Finset.univ.image φ = e} ≃ (Fin r ≃ e)) := by
    refine ⟨⟨fun ⟨φ, hφ⟩ ↦ Equiv.ofBijective (fun i ↦ ⟨φ i, hφ ▸ Finset.mem_image_of_mem φ
        (Finset.mem_univ i)⟩) ?_,
      fun σ ↦ ⟨fun i ↦ (σ i).1, ?_⟩, ?_, ?_⟩⟩
    · have hsurj : Function.Surjective (fun i : Fin r ↦
          (⟨φ i, hφ ▸ Finset.mem_image_of_mem φ (Finset.mem_univ i)⟩ : e)) := by
        rintro ⟨v, hv⟩
        rw [← hφ, Finset.mem_image] at hv
        rcases hv with ⟨i, _, hi⟩
        exact ⟨i, Subtype.ext hi⟩
      exact ⟨(Finite.injective_iff_surjective_of_equiv
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard_e]))).mpr hsurj,
        hsurj⟩
    · ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ i).2, fun hv ↦ ⟨σ.symm ⟨v, hv⟩, by simp⟩⟩
    · rintro ⟨φ, hφ⟩
      ext i
      rfl
    · intro σ
      ext i
      rfl
  rcases hbij with ⟨eEquiv⟩
  have hcard_fib :
      (Finset.univ.filter (fun φ : Fin r → V ↦ Finset.univ.image φ = e)).card = r.factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr eEquiv]
    have hce : Fintype.card e = r := by rw [Fintype.card_coe, hcard_e]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin r))
      (Fintype.equivOfCardEq (hce.trans (Fintype.card_fin r).symm))),
      Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard_fib

/-- Homomorphism-density coordinate sequence `(t(F_ℓ, G, x))_{ℓ ∈ ℕ}` of a vertex-weighted
`r`-uniform hypergraph `(G, x)`. -/
def weightedLimitVec {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (x : V → ℝ) (ℓ : ℕ) : ℝ :=
  weightedDensity (enumFinHypergraph r ℓ).2 G x

/-- Definitional unfolding of `weightedLimitVec`. -/
lemma weightedLimitVec_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (x : V → ℝ) :
    weightedLimitVec G x = fun ℓ ↦ weightedDensity (enumFinHypergraph r ℓ).2 G x := by rfl

/-- Pointwise evaluation of `weightedLimitVec`. -/
@[simp] lemma weightedLimitVec_apply {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (x : V → ℝ) (ℓ : ℕ) :
    weightedLimitVec G x ℓ = weightedDensity (enumFinHypergraph r ℓ).2 G x := by rfl

/-- Closure `𝔚(𝒞)` in `DenseLimitSpace r` of vertex-weighted members `(G, x)` with `G ∈ 𝒞` and
`x ∈ simplexSet (Fin G.1)`. -/
noncomputable def weightedLimitSpace (r : ℕ)
    (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Set (DenseLimitSpace r) :=
  closure {W : DenseLimitSpace r | ∃ G ∈ 𝒞, ∃ x ∈ simplexSet (Fin G.1),
    W.val = weightedLimitVec G.2 x}

/-- Definitional unfolding of `weightedLimitSpace`. -/
lemma weightedLimitSpace_def (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    weightedLimitSpace r 𝒞 =
      closure {W : DenseLimitSpace r | ∃ G ∈ 𝒞, ∃ x ∈ simplexSet (Fin G.1),
        W.val = weightedLimitVec G.2 x} := by rfl

/-- `weightedLimitSpace r 𝒞` is closed in `DenseLimitSpace r`. -/
theorem isClosed_weightedLimitSpace (r : ℕ)
    (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : IsClosed (weightedLimitSpace r 𝒞) :=
  isClosed_closure

/-- Optimizer space `𝔏(𝒞) = {W ∈ 𝔚(𝒞) | dens_r(W) = Λ_r(𝒞)}` of a class `𝒞` of finite
`r`-uniform hypergraphs. -/
noncomputable def optimizerSpace (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Set (DenseLimitSpace r) :=
  {W ∈ weightedLimitSpace r 𝒞 | edgeDensityLimit r W = normClassLagrangian 𝒞}

/-- Definitional unfolding of `optimizerSpace`. -/
lemma optimizerSpace_def (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    optimizerSpace r 𝒞 =
      {W ∈ weightedLimitSpace r 𝒞 | edgeDensityLimit r W = normClassLagrangian 𝒞} := by rfl

/-- Membership characterization for `optimizerSpace`. -/
@[simp] lemma mem_optimizerSpace_iff {r : ℕ} {𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {W : DenseLimitSpace r} :
    W ∈ optimizerSpace r 𝒞 ↔
      W ∈ weightedLimitSpace r 𝒞 ∧ edgeDensityLimit r W = normClassLagrangian 𝒞 := by rfl

/-- `optimizerSpace r 𝒞` is closed in `DenseLimitSpace r`. -/
theorem isClosed_optimizerSpace (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsClosed (optimizerSpace r 𝒞) :=
  (isClosed_weightedLimitSpace r 𝒞).inter
    (isClosed_eq (continuous_edgeDensityLimit r) continuous_const)

end WeightedModels

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

private lemma edges_eq_empty_of_isFree_singleEdge2 {m : ℕ} (H : UniformHypergraph 2 (Fin m))
    (hfree : H.IsFree ({⟨2, oneEdgeGraph 2⟩} : Set (Σ k : ℕ, UniformHypergraph 2 (Fin k)))) :
    H.edges = ∅ := by
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
  rcases Finset.card_eq_two.mp (H.edge_card e he) with ⟨u, v, huv, rfl⟩
  let f : Fin 2 → Fin m := fun i ↦ if i = 0 then u else v
  have hfinj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine (isFree_iff.mp hfree) ⟨2, oneEdgeGraph 2⟩ (Set.mem_singleton _)
    (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e' he' ↦ ?_⟩⟩)
  rw [oneEdgeGraph_def, mem_edges_complete] at he'
  have he'u : e' = {0, 1} :=
    (Finset.eq_univ_of_card e' (by simpa [Fintype.card_fin] using he')).trans (by decide)
  subst he'u
  simpa [f, Finset.image_insert, Finset.image_singleton] using he

private lemma homDensity_empty2_eq_one {m k : ℕ} (hk : 0 < k)
    (F : UniformHypergraph 2 (Fin m)) (G : UniformHypergraph 2 (Fin k)) (hF : F.edges = ∅) :
    (F.homDensity G : ℝ) = 1 := by
  rw [F.homDensity_def, homCount_def]
  have hfilt : (Finset.univ.filter fun φ : Fin m → Fin k ↦ F.IsHom G φ) = Finset.univ :=
    Finset.filter_eq_self.mpr fun φ _ ↦ isHom_iff.mpr fun e he ↦ by simp [hF] at he
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp [div_self (pow_ne_zero m hk0)]

private lemma homDensity_le_of_nonempty_edges_two {m k : ℕ} (hk : 0 < k)
    (F : UniformHypergraph 2 (Fin m)) (G : UniformHypergraph 2 (Fin k))
    (he : F.edges.Nonempty) :
    (F.homDensity G : ℝ) ≤ ((oneEdgeGraph 2).homDensity G : ℝ) := by
  rcases he with ⟨e, heF⟩
  rcases Finset.card_eq_two.mp (F.edge_card e heF) with ⟨u, v, huv, rfl⟩
  rw [F.homDensity_def, (oneEdgeGraph 2).homDensity_def]
  simp only [Fintype.card_fin, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2m : 2 ≤ m := by
    have hcard := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset (Fin m)))
    rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hcount : F.homCount G ≤ (oneEdgeGraph 2).homCount G * k ^ (m - 2) := by
    let proj : (Fin m → Fin k) → (Fin 2 → Fin k) × ({w : Fin m // w ≠ u ∧ w ≠ v} → Fin k) :=
      fun φ ↦ (fun i ↦ if i = 0 then φ u else φ v, fun w ↦ φ w.1)
    have hpinj : Function.Injective proj := by
      intro φ₁ φ₂ hφ
      funext w
      by_cases hwu : w = u
      · subst hwu
        simpa [proj] using congrFun (congrArg Prod.fst hφ) 0
      · by_cases hwv : w = v
        · subst hwv
          simpa [proj] using congrFun (congrArg Prod.fst hφ) 1
        · exact congrFun (congrArg Prod.snd hφ) ⟨w, hwu, hwv⟩
    let S₁ : Finset (Fin 2 → Fin k) :=
      Finset.univ.filter fun ψ : Fin 2 → Fin k ↦ (oneEdgeGraph 2).IsHom G ψ
    let S₂ : Finset ({w : Fin m // w ≠ u ∧ w ≠ v} → Fin k) := Finset.univ
    have hsub : (Finset.univ.filter fun φ : Fin m → Fin k ↦ F.IsHom G φ).image proj ⊆ S₁ ×ˢ S₂ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨φ, hφ, rfl⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isHom_iff.mpr fun e' he' ↦ ?_⟩,
        Finset.mem_univ _⟩
      rw [oneEdgeGraph_def, mem_edges_complete] at he'
      have he'u : e' = {0, 1} :=
        (Finset.eq_univ_of_card e' (by simpa [Fintype.card_fin] using he')).trans (by decide)
      subst he'u
      have hφhom := isHom_iff.mp (Finset.mem_filter.mp hφ).2 {u, v} heF
      simpa [proj, Finset.image_insert, Finset.image_singleton] using hφhom
    have hcard_rest : Fintype.card {w : Fin m // w ≠ u ∧ w ≠ v} = m - 2 := by
      have hfilt : (Finset.univ.filter fun w : Fin m ↦ w ≠ u ∧ w ≠ v) =
          (Finset.univ.erase u).erase v := by
        ext w
        simp [and_comm]
      rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    calc
      F.homCount G = ((Finset.univ.filter fun φ : Fin m → Fin k ↦ F.IsHom G φ).image proj).card :=
        by rw [homCount_def, Finset.card_image_of_injective _ hpinj]
      _ ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card hsub
      _ = (oneEdgeGraph 2).homCount G * k ^ (m - 2) := by
          rw [Finset.card_product, homCount_def, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, hcard_rest]
  have hcountR : (F.homCount G : ℝ) ≤ ((oneEdgeGraph 2).homCount G : ℝ) * (k : ℝ) ^ (m - 2) := by
    exact_mod_cast hcount
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    (F.homCount G : ℝ) * (k : ℝ) ^ 2
      ≤ (((oneEdgeGraph 2).homCount G : ℝ) * (k : ℝ) ^ (m - 2)) * (k : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcountR (by positivity)
    _ = ((oneEdgeGraph 2).homCount G : ℝ) * (k : ℝ) ^ m := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h2m]

private lemma turanDensity_singleEdge2 :
    turanDensity 2 ({⟨2, oneEdgeGraph 2⟩} : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m))) = 0 := by
  let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨2, oneEdgeGraph 2⟩}
  have htn : turanNumber 2 ℱ 2 = 0 := by
    rw [turanNumber_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
    rw [mem_freeHypergraphs_iff] at hH
    simp [edges_eq_empty_of_isFree_singleEdge2 H hH]
  refine le_antisymm ?_ (turanDensity_nonneg 2 ℱ)
  have hle := turanDensity_le_turanNumber_div_choose ℱ (le_rfl : 2 ≤ 2)
  rw [htn] at hle
  simpa using hle

/-- Concrete 0-axiom positive witness for `WeightedUniformPattern`, `profileLimit`,
`HasUniqueExtremalLimit`, `HasConnectedExtremalSpace`, and `HasErdosSimonovitsStability`:
the 1-type empty 2-graph profile has dense limit equal to `finiteLimit (empty 2 (Fin 1))` and
witnesses uniqueness, connectedness, and Erdős–Simonovits stability for the single-edge forbidden
family `{K_2}`. -/
theorem emptyProfile2_stability_witness :
    let P₀ : WeightedUniformPattern 2 :=
      { q := 1
        hq := Nat.one_pos
        weights := fun _ ↦ 1
        weights_nonneg := fun _ ↦ zero_le_one
        weights_sum := by simp
        pattern := UniformPattern.empty 2 1 }
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨2, oneEdgeGraph 2⟩}
    (∀ n, profilePartitionSizes P₀.weights n 0 = n) ∧
      profileLimit P₀ = finiteLimit (by decide : 0 < 1) (empty 2 (Fin 1)) ∧
      edgeDensityLimit 2 (profileLimit P₀) = 0 ∧
      HasUniqueExtremalLimit 2 ℱ ∧
      HasConnectedExtremalSpace 2 ℱ ∧
      HasErdosSimonovitsStability 2 ℱ := by
  intro P₀ ℱ
  have hpart : ∀ n, profilePartitionSizes P₀.weights n 0 = n := fun n ↦ by
    have hsum := sum_profilePartitionSizes_eq P₀.weights P₀.weights_nonneg P₀.weights_sum n
    simpa [P₀] using hsum
  have hlim_eq : profileLimit P₀ = finiteLimit (by decide : 0 < 1) (empty 2 (Fin 1)) := by
    apply DenseLimitSpace.ext
    funext ℓ
    rw [profileLimit_val, profileLimitVec_apply, finiteLimit_val, graphHomDensityVec_apply,
      profileHomDensity_def]
    rcases enumFinHypergraph 2 ℓ with ⟨m, F⟩
    dsimp only
    by_cases hF : F.edges = ∅
    · have huniq : Unique (Fin m → Fin P₀.q) := by
        dsimp only [P₀]
        infer_instance
      have hleft : ∑ φ : Fin m → Fin P₀.q, (∏ u : Fin m, P₀.weights (φ u)) *
          (if ∀ e ∈ F.edges, e.val.map φ ∈ P₀.pattern.edges then (1 : ℝ) else 0) = 1 := by
        simp [P₀, hF]
      exact hleft.trans (homDensity_empty2_eq_one Nat.one_pos F (empty 2 (Fin 1)) hF).symm
    · rcases Finset.nonempty_iff_ne_empty.mpr hF with ⟨e, heF⟩
      have hleft : ∑ φ : Fin m → Fin P₀.q, (∏ u : Fin m, P₀.weights (φ u)) *
          (if ∀ e ∈ F.edges, e.val.map φ ∈ P₀.pattern.edges then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun φ _ ↦ ?_
        have hnot : ¬ ∀ e' ∈ F.edges, e'.val.map φ ∈ P₀.pattern.edges := fun h ↦ by
          have := h e heF
          simp [P₀, UniformPattern.edges_empty] at this
        simp [hnot]
      have hright : (F.homDensity (empty 2 (Fin 1)) : ℝ) = 0 := by
        rw [F.homDensity_def, homCount_def]
        have hfilt : (Finset.univ.filter fun φ : Fin m → Fin 1 ↦ F.IsHom (empty 2 (Fin 1)) φ) =
            ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun φ hφ ↦ by
          have hmem := isHom_iff.mp (Finset.mem_filter.mp hφ).2 e heF
          simp at hmem
        rw [hfilt, Finset.card_empty]
        simp
      exact hleft.trans hright.symm
  have hedge0 : edgeDensityLimit 2 (profileLimit P₀) = 0 := by
    rw [hlim_eq, edgeDensityLimit_finiteLimit]
    simp
  have hP₀_mem : profileLimit P₀ ∈ extremalSpace 2 ℱ := by
    rw [mem_extremalSpace_iff, turanDensity_singleEdge2]
    refine ⟨fun F hF ↦ ?_, hedge0⟩
    rw [Set.mem_singleton_iff.mp hF, ← edgeDensityLimit_def]
    exact hedge0
  have huniq : HasUniqueExtremalLimit 2 ℱ := by
    rw [hasUniqueExtremalLimit_iff]
    refine ⟨fun W₁ hW₁ W₂ hW₂ ↦ ?_, ⟨profileLimit P₀, hP₀_mem⟩⟩
    have hEqW₀ : ∀ W ∈ extremalSpace 2 ℱ, W = profileLimit P₀ := fun W hW ↦ by
      rw [mem_extremalSpace_iff, turanDensity_singleEdge2] at hW
      apply DenseLimitSpace.ext
      funext ℓ
      rw [← homDensityLimit_enumFinHypergraph W ℓ, ← homDensityLimit_enumFinHypergraph
        (profileLimit P₀) ℓ, hlim_eq, homDensityLimit_finiteLimit]
      rcases enumFinHypergraph 2 ℓ with ⟨m, F⟩
      dsimp only
      by_cases hF : F.edges = ∅
      · have hconst : finiteHomDensitySet 2 ⊆
            {v : ℕ → ℝ | v (indexOfFinHypergraph 2 ⟨m, F⟩) = 1} := by
          intro v hv
          rcases mem_finiteHomDensitySet_iff.mp hv with ⟨⟨k, G⟩, hk, rfl⟩
          rw [Set.mem_ofPred_eq, graphHomDensityVec_apply, enumFinHypergraph_indexOfFinHypergraph]
          exact homDensity_empty2_eq_one hk F G hF
        have hWval : homDensityLimit W ⟨m, F⟩ = 1 := by
          rw [homDensityLimit_def]
          exact closure_minimal hconst (isClosed_eq (continuous_apply _) continuous_const)
            W.mem_closure
        exact hWval.trans (homDensity_empty2_eq_one Nat.one_pos F (empty 2 (Fin 1)) hF).symm
      · have hle_set : finiteHomDensitySet 2 ⊆
            {v : ℕ → ℝ | v (indexOfFinHypergraph 2 ⟨m, F⟩) ≤
              v (indexOfFinHypergraph 2 ⟨2, oneEdgeGraph 2⟩)} := by
          intro v hv
          rcases mem_finiteHomDensitySet_iff.mp hv with ⟨⟨k, G⟩, hk, rfl⟩
          rw [Set.mem_ofPred_eq, graphHomDensityVec_apply, graphHomDensityVec_apply,
            enumFinHypergraph_indexOfFinHypergraph, enumFinHypergraph_indexOfFinHypergraph]
          exact homDensity_le_of_nonempty_edges_two hk F G (Finset.nonempty_iff_ne_empty.mpr hF)
        have hWle : homDensityLimit W ⟨m, F⟩ ≤ edgeDensityLimit 2 W := by
          rw [edgeDensityLimit_def, homDensityLimit_def, homDensityLimit_def]
          exact closure_minimal hle_set (isClosed_le (continuous_apply _) (continuous_apply _))
            W.mem_closure
        have hW0 : homDensityLimit W ⟨m, F⟩ = 0 :=
          le_antisymm (hWle.trans_eq hW.2) (homDensityLimit_nonneg W ⟨m, F⟩)
        have hE : (F.homDensity (empty 2 (Fin 1)) : ℝ) = 0 := by
          rcases Finset.nonempty_iff_ne_empty.mpr hF with ⟨e, heF⟩
          rw [F.homDensity_def, homCount_def]
          have hfilt : (Finset.univ.filter fun φ : Fin m → Fin 1 ↦ F.IsHom (empty 2 (Fin 1)) φ) =
              ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun φ hφ ↦ by
            have hmem := isHom_iff.mp (Finset.mem_filter.mp hφ).2 e heF
            simp at hmem
          rw [hfilt, Finset.card_empty]
          simp
        exact hW0.trans hE.symm
    exact (hEqW₀ W₁ hW₁).trans (hEqW₀ W₂ hW₂).symm
  have hstab : HasErdosSimonovitsStability 2 ℱ := by
    rw [hasErdosSimonovitsStability_iff]
    refine ⟨P₀, hP₀_mem, fun G hG ε hε ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    have hedges := edges_eq_empty_of_isFree_singleEdge2 (G n).2
      ((isAsymptoticallyExtremal_iff.mp hG).1 n)
    have hmem : (G n).2 ∈ profileRealizations P₀ (Fin (G n).1) := by
      refine mem_profileRealizations_iff.mpr ⟨fun _ ↦ 0, fun i ↦ ?_, ?_⟩
      · fin_cases i
        simp [hpart]
      · ext e
        simp [P₀, hedges, UniformPattern.mem_edges_blowup_iff, UniformPattern.edges_empty]
    rw [editDistToClass_eq_zero_of_mem hmem, Nat.cast_zero]
    positivity
  exact ⟨hpart, hlim_eq, hedge0, huniq, huniq.hasConnectedExtremalSpace, hstab⟩

/-- Concrete 0-axiom negative witness: forbidding the one-vertex edgeless 2-graph yields an empty
extremal space, refuting `HasUniqueExtremalLimit`, `HasConnectedExtremalSpace`, and
`HasErdosSimonovitsStability`. -/
theorem emptyExtremalSpace_negation_witness :
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨1, empty 2 (Fin 1)⟩}
    extremalSpace 2 ℱ = ∅ ∧
      ¬ HasUniqueExtremalLimit 2 ℱ ∧
      ¬ HasConnectedExtremalSpace 2 ℱ ∧
      ¬ HasErdosSimonovitsStability 2 ℱ := by
  intro ℱ
  have hempty : extremalSpace 2 ℱ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦ ?_
    have hzero := (mem_extremalSpace_iff.mp hW).1 ⟨1, empty 2 (Fin 1)⟩ (Set.mem_singleton _)
    have hone_set : finiteHomDensitySet 2 ⊆
        {v : ℕ → ℝ | v (indexOfFinHypergraph 2 ⟨1, empty 2 (Fin 1)⟩) = 1} := by
      intro v hv
      rcases mem_finiteHomDensitySet_iff.mp hv with ⟨⟨k, G⟩, hk, rfl⟩
      rw [Set.mem_ofPred_eq, graphHomDensityVec_apply, enumFinHypergraph_indexOfFinHypergraph]
      exact homDensity_empty2_eq_one hk (empty 2 (Fin 1)) G (by simp)
    have hone : homDensityLimit W ⟨1, empty 2 (Fin 1)⟩ = 1 := by
      rw [homDensityLimit_def]
      exact closure_minimal hone_set (isClosed_eq (continuous_apply _) continuous_const)
        W.mem_closure
    linarith
  refine ⟨hempty, ?_, ?_, ?_⟩
  · intro h
    rw [hasUniqueExtremalLimit_iff, hempty] at h
    exact Set.not_nonempty_empty h.2
  · intro h
    rw [hasConnectedExtremalSpace_iff, hempty] at h
    exact Set.not_nonempty_empty h.nonempty
  · intro h
    rw [hasErdosSimonovitsStability_iff] at h
    rcases h with ⟨P, hP, _⟩
    rw [hempty] at hP
    exact hP

/-- Concrete 0-axiom separation witness for `weightedDensR` and `optimizerSpace`: on `K_2`, uniform
weights `(1/2, 1/2)` give weighted edge density `1 / 2` while point mass `(1, 0)` gives `0`; for
the singleton empty-graph class `{∅_1}`, the empty-graph limit lies in `optimizerSpace` whereas the
`K_2` limit does not. -/
theorem weightedDensR_and_optimizerSpace_witness :
    let G₁ : UniformHypergraph 2 (Fin 2) := complete 2 (Fin 2)
    let xUnif : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let xDirac : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let 𝒞 : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨1, empty 2 (Fin 1)⟩}
    let W₀ : DenseLimitSpace 2 := finiteLimit (by decide : 0 < 1) (empty 2 (Fin 1))
    let W₁ : DenseLimitSpace 2 := finiteLimit (by decide : 0 < 2) G₁
    weightedDensR G₁ xUnif = 1 / 2 ∧
      weightedDensR G₁ xDirac = 0 ∧
      W₀ ∈ optimizerSpace 2 𝒞 ∧
      W₁ ∉ optimizerSpace 2 𝒞 := by
  intro G₁ xUnif xDirac 𝒞 W₀ W₁
  have hedgesG₁ : G₁.edges = {{0, 1}} := by
    ext e
    simp only [G₁, mem_edges_complete, Finset.mem_singleton]
    refine ⟨fun h ↦ (Finset.eq_univ_of_card e (by simpa [Fintype.card_fin] using h)).trans
      (by decide), fun h ↦ by subst h; decide⟩
  have hUnif : weightedDensR G₁ xUnif = 1 / 2 := by
    rw [weightedDensR_eq_factorial_mul_lagrangianPoly, G₁.lagrangianPoly_def, hedgesG₁]
    norm_num [xUnif]
  have hDirac : weightedDensR G₁ xDirac = 0 := by
    rw [weightedDensR_eq_factorial_mul_lagrangianPoly, G₁.lagrangianPoly_def, hedgesG₁]
    norm_num [xDirac]
  have hclassLag : normClassLagrangian 𝒞 = 0 := by
    rw [normClassLagrangian_def, classLagrangian_def]
    have hset : {x : ℝ | ∃ G ∈ 𝒞, 0 < G.1 ∧ x = G.2.lagrangian} = {0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, 𝒞]
      refine ⟨fun ⟨G, hG, _, hy⟩ ↦ ?_, fun hy ↦ ⟨⟨1, empty 2 (Fin 1)⟩, rfl, Nat.one_pos, ?_⟩⟩
      · subst hG
        rw [hy, lagrangian_empty]
      · rw [hy, lagrangian_empty]
    rw [hset, csSup_singleton, mul_zero]
  have hW₀_edge : edgeDensityLimit 2 W₀ = 0 := by
    rw [edgeDensityLimit_finiteLimit]
    simp
  have hW₁_edge : edgeDensityLimit 2 W₁ = 1 / 2 := by
    rw [edgeDensityLimit_finiteLimit, hedgesG₁]
    norm_num
  have hW₀_mem : W₀ ∈ optimizerSpace 2 𝒞 := by
    rw [mem_optimizerSpace_iff, hW₀_edge, hclassLag]
    refine ⟨subset_closure ?_, rfl⟩
    refine ⟨⟨1, empty 2 (Fin 1)⟩, Set.mem_singleton _, fun _ ↦ 1,
      mem_simplexSet_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩, ?_⟩
    funext ℓ
    rw [finiteLimit_val, graphHomDensityVec_apply, weightedLimitVec_apply, weightedDensity_eq_sum]
    rcases enumFinHypergraph 2 ℓ with ⟨m, F⟩
    dsimp only
    rw [F.homDensity_def, homCount_def]
    by_cases hF : F.edges = ∅
    · simp [hF]
    · rcases Finset.nonempty_iff_ne_empty.mpr hF with ⟨e, heF⟩
      have hnot : ∀ φ : Fin m → Fin 1, ¬ F.IsHom (empty 2 (Fin 1)) φ := fun φ hφ ↦ by
        have hmem := isHom_iff.mp hφ e heF
        simp at hmem
      simp [hnot]
  have hW₁_nmem : W₁ ∉ optimizerSpace 2 𝒞 := by
    rw [mem_optimizerSpace_iff, hW₁_edge, hclassLag]
    rintro ⟨_, hEq⟩
    norm_num at hEq
  exact ⟨hUnif, hDirac, hW₀_mem, hW₁_nmem⟩

end Witnesses

end Hypergraph
