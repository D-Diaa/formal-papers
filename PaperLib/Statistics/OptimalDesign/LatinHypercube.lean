module

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm

/-!
# Latin Hypercube and Symmetric Latin Hypercube Designs

This module develops the combinatorial and geometric theory of Latin hypercube designs
(McKay–Beckman–Conover 1979) and symmetric Latin hypercube designs (Ye–Li–Sudjianto 2000) for
space-filling computer experiments on hyperrectangles under standard Lean axioms:

1. **Discrete Latin hypercube designs and marginal stratification**:
   `ProbabilityTheory.IsLatinHypercube` characterizes $N$-run designs $L : \mathrm{Fin}\,N \to \iota
   \to \mathrm{Fin}\,N$ whose coordinate projections are bijections, with equivalences to coordinate
   injectivity, surjectivity, unique stratum occupancy, and unit marginal stratum counts, marginal
   sum invariance `sum_apply_of_isLatinHypercube`, the permutation parametrization
   `latinHypercubeEquivPerm` of cardinality $(N!)^{|\iota|}$, the two-dimensional rook-placement
   characterization `isLatinHypercube_fin_two_iff_unique_row_col`, and the decomposition bridge to
   `IsLatinSquare`.
2. **Symmetric Latin hypercube designs**:
   `ProbabilityTheory.IsSymmetricLatinHypercube` imposes antipodal index-reversal equivariance
   $L(\mathrm{rev}(i), j) = \mathrm{rev}(L(i, j))$, equivalent to the index-complement identity
   $L(\mathrm{rev}(i), j) + L(i, j) = N - 1$. Every run size and dimension admits the canonical
   `diagonalLatinHypercube`, every odd-run symmetric design places its middle run in the center
   stratum (`apply_mid_eq_mid_of_isSymmetricLatinHypercube`), and three-run cyclic designs witness
   strict inclusion inside `IsLatinHypercube`.
3. **Continuous stratified box realizations and minimum pairwise Euclidean separation**:
   `ProbabilityTheory.stratifiedBoxSample` and `ProbabilityTheory.centeredBoxSample` map discrete
   designs into $[b_{\min}, b_{\max}] \subseteq \mathbb{R}^{\iota}$, satisfying box containment,
   exact half-open marginal stratum occupancy, $O(1/N)$ boundary proximity, antipodal reflection
   symmetry, and exact midpoint sample mean. Using `ProbabilityTheory.minPairwiseSquaredDist`, the
   four-run knight-move symmetric Latin hypercube design on $[0, 1]^2$ achieves squared separation
   $5 / 16 > 1 / 8$, strictly dominating the diagonal design and attaining the global maximum over
   all four-run two-dimensional Latin hypercube designs.

## Main declarations

* `ProbabilityTheory.IsLatinHypercube`, `ProbabilityTheory.isLatinHypercube_def`,
  `ProbabilityTheory.isLatinHypercube_iff`, `ProbabilityTheory.isLatinHypercube_iff_existsUnique`,
  `ProbabilityTheory.sum_apply_of_isLatinHypercube`, `ProbabilityTheory.latinHypercubeEquivPerm`,
  `ProbabilityTheory.card_latinHypercube`, `ProbabilityTheory.lhsGridIndicator`,
  `ProbabilityTheory.isLatinHypercube_fin_two_iff_unique_row_col`,
  `ProbabilityTheory.isLatinSquare_iff_isLatinHypercube`.
* `ProbabilityTheory.IsSymmetricLatinHypercube`, `ProbabilityTheory.isSymmetricLatinHypercube_def`,
  `ProbabilityTheory.isSymmetricLatinHypercube_iff`,
  `ProbabilityTheory.isSymmetricLatinHypercube_iff_val_add`,
  `ProbabilityTheory.diagonalLatinHypercube`,
  `ProbabilityTheory.isSymmetricLatinHypercube_diagonalLatinHypercube`,
  `ProbabilityTheory.apply_mid_eq_mid_of_isSymmetricLatinHypercube`,
  `ProbabilityTheory.exists_isLatinHypercube_not_isSymmetricLatinHypercube`.
* `ProbabilityTheory.stratifiedBoxSample`, `ProbabilityTheory.centeredBoxSample`,
  `ProbabilityTheory.stratifiedBoxSample_mem_Icc`, `ProbabilityTheory.centeredBoxSample_mem_Icc`,
  `ProbabilityTheory.existsUnique_mem_stratum_of_isLatinHypercube`,
  `ProbabilityTheory.exists_dist_lower_le_div_of_isLatinHypercube`,
  `ProbabilityTheory.exists_dist_upper_le_div_of_isLatinHypercube`,
  `ProbabilityTheory.centeredBoxSample_rev_add_of_isSymmetricLatinHypercube`,
  `ProbabilityTheory.mean_centeredBoxSample_of_isLatinHypercube`,
  `ProbabilityTheory.mean_centeredBoxSample_of_isSymmetricLatinHypercube`.
* `ProbabilityTheory.minPairwiseSquaredDist`,
  `ProbabilityTheory.minPairwiseSquaredDist_le_norm_sub_sq`,
  `ProbabilityTheory.minPairwiseSquaredDist_le`,
  `ProbabilityTheory.minPairwiseSquaredDist_le_five_div_sixteen_of_isLatinHypercube`,
  `ProbabilityTheory.exists_slhs_gt_lhs_minPairwiseSquaredDist`.
-/

@[expose] public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Discrete Latin Hypercube Designs and Marginal Stratification -/

section DiscreteLatinHypercube

variable {N : ℕ} {ι : Type*}

/-- An `N`-run discrete design `L : Fin N → ι → Fin N` is a Latin hypercube design when every
coordinate projection `fun i ↦ L i j` is a bijection of `Fin N`. -/
def IsLatinHypercube (L : Fin N → ι → Fin N) : Prop :=
  ∀ j : ι, Function.Bijective (fun i ↦ L i j)

/-- Definitional unfolding of `IsLatinHypercube`. -/
theorem isLatinHypercube_def (L : Fin N → ι → Fin N) :
    IsLatinHypercube L = ∀ j : ι, Function.Bijective (fun i ↦ L i j) := rfl

/-- Characterization of `IsLatinHypercube` by bijectivity of every coordinate projection. -/
@[simp, grind =]
theorem isLatinHypercube_iff {L : Fin N → ι → Fin N} :
    IsLatinHypercube L ↔ ∀ j : ι, Function.Bijective (fun i ↦ L i j) := Iff.rfl

/-- Every coordinate projection of a Latin hypercube design is bijective. -/
theorem IsLatinHypercube.bijective {L : Fin N → ι → Fin N} (hL : IsLatinHypercube L) (j : ι) :
    Function.Bijective (fun i ↦ L i j) := hL j

/-- Every coordinate projection of a Latin hypercube design is injective. -/
theorem IsLatinHypercube.injective {L : Fin N → ι → Fin N} (hL : IsLatinHypercube L) (j : ι) :
    Function.Injective (fun i ↦ L i j) := (hL j).injective

/-- Every coordinate projection of a Latin hypercube design is surjective. -/
theorem IsLatinHypercube.surjective {L : Fin N → ι → Fin N} (hL : IsLatinHypercube L) (j : ι) :
    Function.Surjective (fun i ↦ L i j) := (hL j).surjective

/-- When the coordinate index type `ι` is nonempty, the sample map `i ↦ L i` of a Latin hypercube
design is injective. -/
theorem IsLatinHypercube.sample_injective [Nonempty ι] {L : Fin N → ι → Fin N}
    (hL : IsLatinHypercube L) : Function.Injective L := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  intro i₁ i₂ h
  exact hL.injective j₀ (congrFun h j₀)

/-- On the finite stratum index `Fin N`, `L` is a Latin hypercube design if and only if every
coordinate projection `fun i ↦ L i j` is injective. -/
theorem isLatinHypercube_iff_injective {L : Fin N → ι → Fin N} :
    IsLatinHypercube L ↔ ∀ j : ι, Function.Injective (fun i ↦ L i j) :=
  forall_congr' fun _ ↦ Finite.injective_iff_bijective.symm

/-- On the finite stratum index `Fin N`, `L` is a Latin hypercube design if and only if every
coordinate projection `fun i ↦ L i j` is surjective. -/
theorem isLatinHypercube_iff_surjective {L : Fin N → ι → Fin N} :
    IsLatinHypercube L ↔ ∀ j : ι, Function.Surjective (fun i ↦ L i j) :=
  forall_congr' fun _ ↦ Finite.surjective_iff_bijective.symm

/-- `L` is a Latin hypercube design if and only if every axis-aligned hyperplane stratum `(j, k)`
is occupied by a unique sample index `i : Fin N`. -/
theorem isLatinHypercube_iff_existsUnique {L : Fin N → ι → Fin N} :
    IsLatinHypercube L ↔ ∀ (j : ι) (k : Fin N), ∃! i : Fin N, L i j = k :=
  forall_congr' fun _ ↦ Function.bijective_iff_existsUnique _

/-- Decidability of `IsLatinHypercube` over a finite coordinate index set `ι`. -/
instance instDecidableIsLatinHypercube [Fintype ι] (L : Fin N → ι → Fin N) :
    Decidable (IsLatinHypercube L) :=
  decidable_of_iff (∀ j : ι, Function.Injective (fun i ↦ L i j)) isLatinHypercube_iff_injective.symm

/-- In a Latin hypercube design, every coordinate `j` and stratum `k` is hit by exactly one sample
index. -/
theorem card_filter_eq_one_of_isLatinHypercube {L : Fin N → ι → Fin N}
    (hL : IsLatinHypercube L) (j : ι) (k : Fin N) :
    (Finset.univ.filter (fun i : Fin N ↦ L i j = k)).card = 1 := by
  rw [Finset.card_eq_one]
  obtain ⟨i, hi, huniq⟩ := (isLatinHypercube_iff_existsUnique.mp hL) j k
  refine ⟨i, Finset.ext fun i' ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ huniq i' h, fun h ↦ h ▸ hi⟩

/-- `L` is a Latin hypercube design if and only if every coordinate fiber `{i | L i j = k}` has
cardinality `1`. -/
theorem isLatinHypercube_iff_card_filter_eq_one {L : Fin N → ι → Fin N} :
    IsLatinHypercube L ↔
      ∀ (j : ι) (k : Fin N), (Finset.univ.filter (fun i : Fin N ↦ L i j = k)).card = 1 := by
  refine ⟨card_filter_eq_one_of_isLatinHypercube, fun h ↦ isLatinHypercube_iff_surjective.mpr ?_⟩
  intro j k
  have hne : (Finset.univ.filter (fun i : Fin N ↦ L i j = k)).Nonempty :=
    Finset.card_pos.mp (by rw [h j k]; exact Nat.one_pos)
  obtain ⟨i, hi⟩ := hne
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- Marginal sum invariance: summing any function `f : Fin N → M` along coordinate `j` of a Latin
hypercube design agrees with summing `f` over all strata `k : Fin N`. -/
theorem sum_apply_of_isLatinHypercube {M : Type*} [AddCommMonoid M] {L : Fin N → ι → Fin N}
    (hL : IsLatinHypercube L) (j : ι) (f : Fin N → M) :
    ∑ i : Fin N, f (L i j) = ∑ k : Fin N, f k :=
  Equiv.sum_comp (Equiv.ofBijective (fun i ↦ L i j) (hL j)) f

/-- Permuting the run indices of a design by `σ : Equiv.Perm (Fin N)` preserves the Latin hypercube
property. -/
theorem isLatinHypercube_comp_perm {L : Fin N → ι → Fin N} (σ : Equiv.Perm (Fin N)) :
    IsLatinHypercube (fun i j ↦ L (σ i) j) ↔ IsLatinHypercube L :=
  forall_congr' fun j ↦ ⟨fun h ↦ by simpa using h.comp σ.symm.bijective,
    fun h ↦ h.comp σ.bijective⟩

/-- Reindexing or projecting coordinates along any map `e : ι' → ι` preserves `IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_coord {ι' : Type*} {L : Fin N → ι → Fin N}
    (hL : IsLatinHypercube L) (e : ι' → ι) :
    IsLatinHypercube (fun i j' ↦ L i (e j')) :=
  fun j' ↦ hL (e j')

/-- Post-composing each coordinate `j` with a stratum permutation `τ j : Equiv.Perm (Fin N)`
preserves the Latin hypercube property. -/
theorem isLatinHypercube_perm_apply {L : Fin N → ι → Fin N} (τ : ι → Equiv.Perm (Fin N)) :
    IsLatinHypercube (fun i j ↦ τ j (L i j)) ↔ IsLatinHypercube L :=
  forall_congr' fun j ↦ ⟨fun h ↦ by simpa [Function.comp_def] using (τ j).symm.bijective.comp h,
    fun h ↦ (τ j).bijective.comp h⟩

/-- Canonical equivalence between `N`-run Latin hypercube designs over `ι` and families of
coordinate permutations `ι → Equiv.Perm (Fin N)`. -/
noncomputable def latinHypercubeEquivPerm (N : ℕ) (ι : Type*) :
    {L : Fin N → ι → Fin N // IsLatinHypercube L} ≃ (ι → Equiv.Perm (Fin N)) where
  toFun L j := Equiv.ofBijective (fun i ↦ L.1 i j) (L.2 j)
  invFun σ := ⟨fun i j ↦ σ j i, fun j ↦ (σ j).bijective⟩
  left_inv L := by ext i j; rfl
  right_inv σ := by ext j i; rfl

/-- Definitional characterization of `latinHypercubeEquivPerm` on coordinate `j` and run `i`. -/
theorem latinHypercubeEquivPerm_def (L : {L : Fin N → ι → Fin N // IsLatinHypercube L}) :
    latinHypercubeEquivPerm N ι L = fun j ↦ Equiv.ofBijective (fun i ↦ L.1 i j) (L.2 j) := rfl

/-- Evaluating `latinHypercubeEquivPerm N ι L j` at `i` returns `L.1 i j`. -/
@[simp, grind =]
theorem latinHypercubeEquivPerm_apply (L : {L : Fin N → ι → Fin N // IsLatinHypercube L})
    (j : ι) (i : Fin N) : latinHypercubeEquivPerm N ι L j i = L.1 i j := rfl

/-- Evaluating `(latinHypercubeEquivPerm N ι).symm` at `σ` returns `σ j i`. -/
@[simp, grind =]
theorem latinHypercubeEquivPerm_symm_apply (σ : ι → Equiv.Perm (Fin N)) (i : Fin N) (j : ι) :
    ((latinHypercubeEquivPerm N ι).symm σ).1 i j = σ j i := rfl

/-- Exact enumeration of `N`-run Latin hypercube designs over a finite coordinate set `ι`: there
are `(N!) ^ |ι|` distinct designs. -/
theorem card_latinHypercube (N : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card {L : Fin N → ι → Fin N // IsLatinHypercube L} =
      (Nat.factorial N) ^ Fintype.card ι := by
  rw [Fintype.card_congr (latinHypercubeEquivPerm N ι), Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin]

/-- Grid occupancy predicate for a two-dimensional discrete design `L : Fin N → Fin 2 → Fin N`:
cell `(r, c)` is occupied when some run `i` satisfies `(L i 0, L i 1) = (r, c)`. -/
def lhsGridIndicator (L : Fin N → Fin 2 → Fin N) (r c : Fin N) : Prop :=
  ∃ i : Fin N, L i 0 = r ∧ L i 1 = c

/-- Definitional unfolding of `lhsGridIndicator`. -/
theorem lhsGridIndicator_def (L : Fin N → Fin 2 → Fin N) (r c : Fin N) :
    lhsGridIndicator L r c = ∃ i : Fin N, L i 0 = r ∧ L i 1 = c := rfl

/-- Simp characterization of `lhsGridIndicator`. -/
@[simp, grind =]
theorem lhsGridIndicator_iff {L : Fin N → Fin 2 → Fin N} {r c : Fin N} :
    lhsGridIndicator L r c ↔ ∃ i : Fin N, L i 0 = r ∧ L i 1 = c := Iff.rfl

/-- Rook-placement characterization of two-dimensional Latin hypercube designs: `L` is a Latin
hypercube design if and only if its sample map `i ↦ L i` is injective and every row `r` and every
column `c` of the `N × N` grid contains a unique occupied cell under `lhsGridIndicator L`. -/
theorem isLatinHypercube_fin_two_iff_unique_row_col {L : Fin N → Fin 2 → Fin N} :
    IsLatinHypercube L ↔
      Function.Injective L ∧
      (∀ r : Fin N, ∃! c : Fin N, lhsGridIndicator L r c) ∧
      (∀ c : Fin N, ∃! r : Fin N, lhsGridIndicator L r c) := by
  constructor
  · intro hL
    refine ⟨hL.sample_injective, fun r ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨i₀, hi₀, huniq₀⟩ := (isLatinHypercube_iff_existsUnique.mp hL) 0 r
      refine ⟨L i₀ 1, ⟨i₀, hi₀, rfl⟩, ?_⟩
      rintro c ⟨i, hi, rfl⟩
      exact congrArg (fun k ↦ L k 1) (huniq₀ i hi)
    · obtain ⟨i₁, hi₁, huniq₁⟩ := (isLatinHypercube_iff_existsUnique.mp hL) 1 c
      refine ⟨L i₁ 0, ⟨i₁, rfl, hi₁⟩, ?_⟩
      rintro r ⟨i, rfl, hi⟩
      exact congrArg (fun k ↦ L k 0) (huniq₁ i hi)
  · rintro ⟨_, hRow, hCol⟩
    rw [isLatinHypercube_iff_surjective]
    intro j
    fin_cases j
    · intro r
      obtain ⟨c, ⟨i, hi, _⟩, _⟩ := hRow r
      exact ⟨i, hi⟩
    · intro c
      obtain ⟨r, ⟨i, _, hi⟩, _⟩ := hCol c
      exact ⟨i, hi⟩

/-- Two-dimensional Latin hypercube design `i ↦ ![i, σ i]` associated with a permutation
`σ : Equiv.Perm (Fin N)`. -/
def permTwoDimLatinHypercube (σ : Equiv.Perm (Fin N)) : Fin N → Fin 2 → Fin N :=
  fun i ↦ ![i, σ i]

/-- Definitional unfolding of `permTwoDimLatinHypercube`. -/
theorem permTwoDimLatinHypercube_def (σ : Equiv.Perm (Fin N)) :
    permTwoDimLatinHypercube σ = fun i ↦ ![i, σ i] := rfl

/-- Coordinate `0` of `permTwoDimLatinHypercube σ` is `i`. -/
@[simp, grind =]
theorem permTwoDimLatinHypercube_apply_zero (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    permTwoDimLatinHypercube σ i 0 = i := rfl

/-- Coordinate `1` of `permTwoDimLatinHypercube σ` is `σ i`. -/
@[simp, grind =]
theorem permTwoDimLatinHypercube_apply_one (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    permTwoDimLatinHypercube σ i 1 = σ i := rfl

/-- Every permutation `σ : Equiv.Perm (Fin N)` induces a two-dimensional Latin hypercube design. -/
theorem isLatinHypercube_permTwoDimLatinHypercube (σ : Equiv.Perm (Fin N)) :
    IsLatinHypercube (permTwoDimLatinHypercube σ) := by
  intro j
  fin_cases j
  · exact Function.bijective_id
  · exact σ.bijective

/-- Cell `(r, c)` is occupied in `permTwoDimLatinHypercube σ` if and only if `c = σ r`. -/
@[grind =]
theorem lhsGridIndicator_permTwoDimLatinHypercube_iff (σ : Equiv.Perm (Fin N)) (r c : Fin N) :
    lhsGridIndicator (permTwoDimLatinHypercube σ) r c ↔ c = σ r := by
  constructor
  · rintro ⟨i, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨r, rfl, rfl⟩

/-- Bridge to `IsLatinSquare`: a square array `A : Fin N → Fin N → Fin N` is a Latin square if and
only if both `Function.swap A` (its rows) and `A` (its columns) are `N`-run Latin hypercube designs
over `Fin N`. -/
theorem isLatinSquare_iff_isLatinHypercube {A : Fin N → Fin N → Fin N} :
    IsLatinSquare A ↔ IsLatinHypercube (Function.swap A) ∧ IsLatinHypercube A := Iff.rfl

/-- Every row `r` of a Latin square `A : Fin N → Fin N → Fin N` induces a two-dimensional Latin
hypercube rook placement `i ↦ ![i, A r i]`. -/
theorem isLatinHypercube_rowPair_of_isLatinSquare {A : Fin N → Fin N → Fin N}
    (hA : IsLatinSquare A) (r : Fin N) :
    IsLatinHypercube (fun i : Fin N ↦ ![i, A r i]) :=
  isLatinHypercube_permTwoDimLatinHypercube (Equiv.ofBijective (A r) (hA.1 r))

/-- The `N` two-dimensional Latin hypercube designs `i ↦ ![i, A r i]` induced by the rows of a
Latin square `A` partition all `N²` cells `(x, y)` of the `Fin N × Fin N` grid. -/
theorem existsUnique_lhsGridIndicator_rowPair_of_isLatinSquare {A : Fin N → Fin N → Fin N}
    (hA : IsLatinSquare A) (x y : Fin N) :
    ∃! r : Fin N, lhsGridIndicator (fun i : Fin N ↦ ![i, A r i]) x y := by
  have heq : ∀ r : Fin N, lhsGridIndicator (fun i : Fin N ↦ ![i, A r i]) x y ↔ A r x = y := by
    intro r
    constructor
    · rintro ⟨i, hi, hy⟩
      have hix : i = x := hi
      subst hix; exact hy
    · intro h; exact ⟨x, rfl, h⟩
  simp_rw [heq]
  exact Function.bijective_iff_existsUnique (fun r ↦ A r x) |>.mp (hA.2 x) y

end DiscreteLatinHypercube

/-! ### 2. Symmetric Latin Hypercube Designs -/

section SymmetricLatinHypercube

variable {N : ℕ} {ι : Type*}

/-- An `N`-run design `L : Fin N → ι → Fin N` is a symmetric Latin hypercube design (SLHS) when it
is a Latin hypercube design and commutes with order reversal `Fin.rev` on every coordinate:
`L (Fin.rev i) j = Fin.rev (L i j)`. -/
def IsSymmetricLatinHypercube (L : Fin N → ι → Fin N) : Prop :=
  IsLatinHypercube L ∧ ∀ (i : Fin N) (j : ι), L (Fin.rev i) j = Fin.rev (L i j)

/-- Definitional unfolding of `IsSymmetricLatinHypercube`. -/
theorem isSymmetricLatinHypercube_def (L : Fin N → ι → Fin N) :
    IsSymmetricLatinHypercube L =
      (IsLatinHypercube L ∧ ∀ (i : Fin N) (j : ι), L (Fin.rev i) j = Fin.rev (L i j)) := rfl

/-- Characterization of `IsSymmetricLatinHypercube`. -/
@[simp, grind =]
theorem isSymmetricLatinHypercube_iff {L : Fin N → ι → Fin N} :
    IsSymmetricLatinHypercube L ↔
      IsLatinHypercube L ∧ ∀ (i : Fin N) (j : ι), L (Fin.rev i) j = Fin.rev (L i j) := Iff.rfl

/-- Every symmetric Latin hypercube design is a Latin hypercube design. -/
theorem IsSymmetricLatinHypercube.isLatinHypercube {L : Fin N → ι → Fin N}
    (hL : IsSymmetricLatinHypercube L) : IsLatinHypercube L := hL.1

/-- Index-reversal equivariance `L (Fin.rev i) j = Fin.rev (L i j)` for a symmetric Latin hypercube
design. -/
theorem IsSymmetricLatinHypercube.apply_rev {L : Fin N → ι → Fin N}
    (hL : IsSymmetricLatinHypercube L) (i : Fin N) (j : ι) :
    L (Fin.rev i) j = Fin.rev (L i j) := hL.2 i j

/-- Decidability of `IsSymmetricLatinHypercube` over a finite coordinate index set `ι`. -/
instance instDecidableIsSymmetricLatinHypercube [Fintype ι] (L : Fin N → ι → Fin N) :
    Decidable (IsSymmetricLatinHypercube L) :=
  decidable_of_iff _ isSymmetricLatinHypercube_iff.symm

/-- Equivalence of `IsSymmetricLatinHypercube` with the natural-number index-complement identity
`(L (Fin.rev i) j : ℕ) + (L i j : ℕ) = N - 1`. -/
theorem isSymmetricLatinHypercube_iff_val_add {L : Fin N → ι → Fin N} :
    IsSymmetricLatinHypercube L ↔
      IsLatinHypercube L ∧ ∀ (i : Fin N) (j : ι), (L (Fin.rev i) j : ℕ) + (L i j : ℕ) = N - 1 := by
  refine and_congr_right' (forall₂_congr fun i j ↦ ?_)
  have hi : (L i j : ℕ) < N := (L i j).isLt
  have hri : (L (Fin.rev i) j : ℕ) < N := (L (Fin.rev i) j).isLt
  rw [Fin.ext_iff, Fin.val_rev]
  omega

/-- In a symmetric Latin hypercube design, complementary runs sum to `N - 1` in every coordinate. -/
theorem IsSymmetricLatinHypercube.val_add_rev {L : Fin N → ι → Fin N}
    (hL : IsSymmetricLatinHypercube L) (i : Fin N) (j : ι) :
    (L (Fin.rev i) j : ℕ) + (L i j : ℕ) = N - 1 :=
  (isSymmetricLatinHypercube_iff_val_add.mp hL).2 i j

/-- Reindexing or projecting coordinates along `e : ι' → ι` preserves
`IsSymmetricLatinHypercube`. -/
theorem IsSymmetricLatinHypercube.comp_coord {ι' : Type*} {L : Fin N → ι → Fin N}
    (hL : IsSymmetricLatinHypercube L) (e : ι' → ι) :
    IsSymmetricLatinHypercube (fun i j' ↦ L i (e j')) :=
  ⟨hL.1.comp_coord e, fun i j' ↦ hL.2 i (e j')⟩

/-- The canonical diagonal Latin hypercube design `D_{N, ι}(i, j) = i`. -/
def diagonalLatinHypercube (N : ℕ) (ι : Type*) : Fin N → ι → Fin N :=
  fun i _ ↦ i

/-- Definitional unfolding of `diagonalLatinHypercube`. -/
theorem diagonalLatinHypercube_def (N : ℕ) (ι : Type*) :
    diagonalLatinHypercube N ι = fun i _ ↦ i := rfl

/-- Evaluating `diagonalLatinHypercube N ι` at `(i, j)` returns `i`. -/
@[simp, grind =]
theorem diagonalLatinHypercube_apply (N : ℕ) (ι : Type*) (i : Fin N) (j : ι) :
    diagonalLatinHypercube N ι i j = i := rfl

/-- `diagonalLatinHypercube N ι` is a Latin hypercube design for every `N` and `ι`. -/
theorem isLatinHypercube_diagonalLatinHypercube (N : ℕ) (ι : Type*) :
    IsLatinHypercube (diagonalLatinHypercube N ι) :=
  fun _ ↦ Function.bijective_id

/-- `diagonalLatinHypercube N ι` is a symmetric Latin hypercube design for every `N` and `ι`. -/
theorem isSymmetricLatinHypercube_diagonalLatinHypercube (N : ℕ) (ι : Type*) :
    IsSymmetricLatinHypercube (diagonalLatinHypercube N ι) :=
  ⟨isLatinHypercube_diagonalLatinHypercube N ι, fun _ _ ↦ rfl⟩

/-- Symmetric Latin hypercube designs exist for every run size `N` and coordinate index type `ι`. -/
theorem exists_isSymmetricLatinHypercube (N : ℕ) (ι : Type*) :
    ∃ L : Fin N → ι → Fin N, IsSymmetricLatinHypercube L :=
  ⟨diagonalLatinHypercube N ι, isSymmetricLatinHypercube_diagonalLatinHypercube N ι⟩

/-- The middle index `⟨m, _⟩` of `Fin (2 * m + 1)` is fixed by order reversal `Fin.rev`. -/
@[simp]
theorem rev_mid_eq_mid (m : ℕ) :
    Fin.rev (⟨m, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
  ext; simp only [Fin.val_rev]; omega

/-- Center-stratum theorem for odd run sizes `2 * m + 1`: every symmetric Latin hypercube design
must assign its middle run `⟨m, _⟩` to the middle stratum `⟨m, _⟩` in every coordinate `j`. -/
theorem apply_mid_eq_mid_of_isSymmetricLatinHypercube {m : ℕ}
    {L : Fin (2 * m + 1) → ι → Fin (2 * m + 1)}
    (hL : IsSymmetricLatinHypercube L) (j : ι) :
    L ⟨m, by omega⟩ j = ⟨m, by omega⟩ := by
  have hsum := hL.val_add_rev ⟨m, by omega⟩ j
  rw [rev_mid_eq_mid] at hsum
  ext; dsimp only; omega

/-- Odd-size center-stratum theorem phrased via `Odd N`: for `hOdd : Odd N`, the midpoint index
`⟨N / 2, _⟩ : Fin N` satisfies `L ⟨N / 2, _⟩ j = ⟨N / 2, _⟩` for every symmetric Latin hypercube
design `L`. -/
theorem apply_half_eq_half_of_isSymmetricLatinHypercube (hOdd : Odd N)
    {L : Fin N → ι → Fin N} (hL : IsSymmetricLatinHypercube L) (j : ι) :
    L ⟨N / 2, by obtain ⟨m, rfl⟩ := hOdd; omega⟩ j =
      ⟨N / 2, by obtain ⟨m, rfl⟩ := hOdd; omega⟩ := by
  obtain ⟨m, rfl⟩ := hOdd
  have hm : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (2 * m + 1)) = ⟨m, by omega⟩ := by
    ext; dsimp only; omega
  simpa only [hm] using apply_mid_eq_mid_of_isSymmetricLatinHypercube hL j

/-- Explicit three-run two-dimensional cyclic design `L(i, 0) = i`, `L(i, 1) = i + 1` on `Fin 3`,
which is a Latin hypercube design but fails symmetric reflection at the middle run `i = 1`. -/
def asymmetricCyclicLHS : Fin 3 → Fin 2 → Fin 3 := fun i ↦ ![i, i + 1]

/-- `asymmetricCyclicLHS` is a Latin hypercube design. -/
theorem isLatinHypercube_asymmetricCyclicLHS : IsLatinHypercube asymmetricCyclicLHS := by decide

/-- `asymmetricCyclicLHS` is not a symmetric Latin hypercube design. -/
theorem not_isSymmetricLatinHypercube_asymmetricCyclicLHS :
    ¬ IsSymmetricLatinHypercube asymmetricCyclicLHS := by
  intro hSym
  have hmid := apply_mid_eq_mid_of_isSymmetricLatinHypercube (m := 1) hSym 1
  have hval : asymmetricCyclicLHS ⟨1, by omega⟩ 1 = ⟨2, by omega⟩ := rfl
  rw [hval] at hmid
  exact absurd (congrArg Fin.val hmid) (by decide)

/-- Strict inclusion of symmetric Latin hypercube designs inside Latin hypercube designs, witnessed
at `N = 3` and `ι = Fin 2`. -/
theorem exists_isLatinHypercube_not_isSymmetricLatinHypercube :
    ∃ L : Fin 3 → Fin 2 → Fin 3, IsLatinHypercube L ∧ ¬ IsSymmetricLatinHypercube L :=
  ⟨asymmetricCyclicLHS, isLatinHypercube_asymmetricCyclicLHS,
    not_isSymmetricLatinHypercube_asymmetricCyclicLHS⟩

end SymmetricLatinHypercube

/-! ### 3. Continuous Stratified Box Realizations and Antipodal Symmetry -/

section StratifiedBoxRealization

variable {N : ℕ} {ι : Type*}

/-- Continuous stratified sample realization in the hyperrectangle `[bMin, bMax] ⊆ ℝ^ι`, mapping
run `i : Fin N` and coordinate `j : ι` with discrete stratum `L i j` and cell offset `ξ i j` to
`bMin j + ((L i j + ξ i j) / N) * (bMax j - bMin j)`. -/
noncomputable def stratifiedBoxSample (bMin bMax : ι → ℝ) (L : Fin N → ι → Fin N)
    (ξ : Fin N → ι → ℝ) (i : Fin N) (j : ι) : ℝ :=
  bMin j + (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) * (bMax j - bMin j)

/-- Definitional unfolding of `stratifiedBoxSample`. -/
theorem stratifiedBoxSample_def (bMin bMax : ι → ℝ) (L : Fin N → ι → Fin N)
    (ξ : Fin N → ι → ℝ) :
    stratifiedBoxSample bMin bMax L ξ =
      fun i j ↦ bMin j + (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) * (bMax j - bMin j) := rfl

/-- Pointwise evaluation of `stratifiedBoxSample`. -/
@[simp, grind =]
theorem stratifiedBoxSample_apply (bMin bMax : ι → ℝ) (L : Fin N → ι → Fin N)
    (ξ : Fin N → ι → ℝ) (i : Fin N) (j : ι) :
    stratifiedBoxSample bMin bMax L ξ i j =
      bMin j + (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) * (bMax j - bMin j) := rfl

/-- Midpoint-centered stratified box design (`ξ i j = 1 / 2`), placing every coordinate of run `i`
at the midpoint of its assigned marginal stratum in `[bMin, bMax]`. -/
noncomputable def centeredBoxSample (bMin bMax : ι → ℝ) (L : Fin N → ι → Fin N) :
    Fin N → ι → ℝ :=
  stratifiedBoxSample bMin bMax L (fun _ _ ↦ 1 / 2)

/-- Definitional unfolding of `centeredBoxSample` in terms of `stratifiedBoxSample`. -/
theorem centeredBoxSample_def (bMin bMax : ι → ℝ) (L : Fin N → ι → Fin N) :
    centeredBoxSample bMin bMax L = stratifiedBoxSample bMin bMax L (fun _ _ ↦ 1 / 2) := rfl

/-- Pointwise evaluation of `centeredBoxSample`. -/
@[simp, grind =]
theorem centeredBoxSample_apply (bMin bMax : ι → ℝ) (L : Fin N → ι → Fin N)
    (i : Fin N) (j : ι) :
    centeredBoxSample bMin bMax L i j =
      bMin j + (((L i j : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (bMax j - bMin j) := rfl

/-- Box containment: when `bMin j ≤ bMax j` and `0 ≤ ξ i j ≤ 1`, `stratifiedBoxSample` lies in the
closed interval `[bMin j, bMax j]`. -/
theorem stratifiedBoxSample_mem_Icc {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N}
    {ξ : Fin N → ι → ℝ} {i : Fin N} {j : ι}
    (hb : bMin j ≤ bMax j) (hξ₀ : 0 ≤ ξ i j) (hξ₁ : ξ i j ≤ 1) :
    stratifiedBoxSample bMin bMax L ξ i j ∈ Set.Icc (bMin j) (bMax j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hL_le : ((L i j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (L i j).isLt
  have hL_nonneg : (0 : ℝ) ≤ ((L i j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ bMax j - bMin j := sub_nonneg.mpr hb
  have hq₀ : 0 ≤ (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) := div_nonneg (by linarith) hNpos.le
  have hq₁ : (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by linarith)
  rw [Set.mem_Icc, stratifiedBoxSample_apply]
  exact ⟨by linarith [mul_nonneg hq₀ hw],
    by linarith [mul_le_mul_of_nonneg_right hq₁ hw]⟩

/-- Box containment for the midpoint-centered design `centeredBoxSample`. -/
theorem centeredBoxSample_mem_Icc {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N}
    {i : Fin N} {j : ι} (hb : bMin j ≤ bMax j) :
    centeredBoxSample bMin bMax L i j ∈ Set.Icc (bMin j) (bMax j) :=
  stratifiedBoxSample_mem_Icc hb (by norm_num) (by norm_num)

/-- Stratum membership equivalence: when `bMin j < bMax j` and `0 ≤ ξ i j < 1`, coordinate `j` of
run `i` lies in the `k`th half-open marginal interval if and only if `L i j = k`. -/
theorem stratifiedBoxSample_mem_stratum_iff {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N}
    {ξ : Fin N → ι → ℝ} {i k : Fin N} {j : ι}
    (hb : bMin j < bMax j) (hξ₀ : 0 ≤ ξ i j) (hξ₁ : ξ i j < 1) :
    stratifiedBoxSample bMin bMax L ξ i j ∈
      Set.Ico (bMin j + ((k : ℕ) : ℝ) / (N : ℝ) * (bMax j - bMin j))
        (bMin j + (((k : ℕ) : ℝ) + 1) / (N : ℝ) * (bMax j - bMin j)) ↔
      L i j = k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hw : 0 < bMax j - bMin j := sub_pos.mpr hb
  rw [Set.mem_Ico, stratifiedBoxSample_apply]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : ((k : ℕ) : ℝ) ≤ ((L i j : ℕ) : ℝ) + ξ i j :=
      (div_le_div_iff_of_pos_right hNpos).mp (le_of_mul_le_mul_right (by linarith) hw)
    have h2 : ((L i j : ℕ) : ℝ) + ξ i j < ((k : ℕ) : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_mul_lt_mul_right (by linarith) hw.le)
    have hk_lt : (k : ℕ) < (L i j : ℕ) + 1 := by
      exact_mod_cast (by linarith : ((k : ℕ) : ℝ) < ((L i j : ℕ) : ℝ) + 1)
    have hL_lt : (L i j : ℕ) < (k : ℕ) + 1 := by
      exact_mod_cast (by linarith : ((L i j : ℕ) : ℝ) < ((k : ℕ) : ℝ) + 1)
    ext; omega
  · rintro rfl
    have h1 : ((L i j : ℕ) : ℝ) / (N : ℝ) ≤ (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) :=
      (div_le_div_iff_of_pos_right hNpos).mpr (by linarith)
    have h2 : (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) < (((L i j : ℕ) : ℝ) + 1) / (N : ℝ) :=
      (div_lt_div_iff_of_pos_right hNpos).mpr (by linarith)
    exact ⟨by linarith [mul_le_mul_of_nonneg_right h1 hw.le],
      by linarith [mul_lt_mul_of_pos_right h2 hw]⟩

/-- Exact one-dimensional marginal stratum occupancy: for `bMin j < bMax j`, a Latin hypercube
design `L`, and half-open offsets `0 ≤ ξ i j < 1`, every marginal stratum `k : Fin N` contains a
unique sample point `stratifiedBoxSample bMin bMax L ξ i j`. -/
theorem existsUnique_mem_stratum_of_isLatinHypercube {bMin bMax : ι → ℝ}
    {L : Fin N → ι → Fin N} {ξ : Fin N → ι → ℝ} {j : ι}
    (hb : bMin j < bMax j) (hL : IsLatinHypercube L)
    (hξ : ∀ i : Fin N, 0 ≤ ξ i j ∧ ξ i j < 1) (k : Fin N) :
    ∃! i : Fin N, stratifiedBoxSample bMin bMax L ξ i j ∈
      Set.Ico (bMin j + ((k : ℕ) : ℝ) / (N : ℝ) * (bMax j - bMin j))
        (bMin j + (((k : ℕ) : ℝ) + 1) / (N : ℝ) * (bMax j - bMin j)) := by
  have heq : ∀ i : Fin N,
      stratifiedBoxSample bMin bMax L ξ i j ∈
        Set.Ico (bMin j + ((k : ℕ) : ℝ) / (N : ℝ) * (bMax j - bMin j))
          (bMin j + (((k : ℕ) : ℝ) + 1) / (N : ℝ) * (bMax j - bMin j)) ↔ L i j = k :=
    fun i ↦ stratifiedBoxSample_mem_stratum_iff hb (hξ i).1 (hξ i).2
  simp_rw [heq]
  exact (isLatinHypercube_iff_existsUnique.mp hL) j k

/-- Stratum membership equivalence for the midpoint-centered design `centeredBoxSample`. -/
theorem centeredBoxSample_mem_stratum_iff {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N}
    {i k : Fin N} {j : ι} (hb : bMin j < bMax j) :
    centeredBoxSample bMin bMax L i j ∈
      Set.Ico (bMin j + ((k : ℕ) : ℝ) / (N : ℝ) * (bMax j - bMin j))
        (bMin j + (((k : ℕ) : ℝ) + 1) / (N : ℝ) * (bMax j - bMin j)) ↔
      L i j = k :=
  stratifiedBoxSample_mem_stratum_iff hb (by norm_num) (by norm_num)

/-- Exact one-dimensional marginal stratum occupancy for `centeredBoxSample`. -/
theorem existsUnique_centeredBoxSample_mem_stratum_of_isLatinHypercube
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N} {j : ι}
    (hb : bMin j < bMax j) (hL : IsLatinHypercube L) (k : Fin N) :
    ∃! i : Fin N, centeredBoxSample bMin bMax L i j ∈
      Set.Ico (bMin j + ((k : ℕ) : ℝ) / (N : ℝ) * (bMax j - bMin j))
        (bMin j + (((k : ℕ) : ℝ) + 1) / (N : ℝ) * (bMax j - bMin j)) :=
  existsUnique_mem_stratum_of_isLatinHypercube hb hL (fun _ ↦ ⟨by norm_num, by norm_num⟩) k

/-- Lower-boundary proximity: for `0 < N`, `bMin j ≤ bMax j`, a Latin hypercube design `L`, and
`0 ≤ ξ i j ≤ 1`, some sample index `i₀` lies within `(bMax j - bMin j) / N` of `bMin j`. -/
theorem exists_dist_lower_le_div_of_isLatinHypercube (hN : 0 < N)
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N} {ξ : Fin N → ι → ℝ} {j : ι}
    (hb : bMin j ≤ bMax j) (hL : IsLatinHypercube L)
    (hξ : ∀ i : Fin N, 0 ≤ ξ i j ∧ ξ i j ≤ 1) :
    ∃ i₀ : Fin N,
      |stratifiedBoxSample bMin bMax L ξ i₀ j - bMin j| ≤ (bMax j - bMin j) / (N : ℝ) := by
  obtain ⟨i₀, hi₀ : L i₀ j = ⟨0, hN⟩⟩ := hL.surjective j ⟨0, hN⟩
  refine ⟨i₀, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw : 0 ≤ bMax j - bMin j := sub_nonneg.mpr hb
  obtain ⟨hξ₀, hξ₁⟩ := hξ i₀
  have hdiff : stratifiedBoxSample bMin bMax L ξ i₀ j - bMin j =
      ξ i₀ j * ((bMax j - bMin j) / (N : ℝ)) := by
    rw [stratifiedBoxSample_apply, hi₀]; simp only [Nat.cast_zero, zero_add]; ring
  rw [hdiff, abs_of_nonneg (mul_nonneg hξ₀ (div_nonneg hw hNpos.le))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hξ₁ (div_nonneg hw hNpos.le)

/-- Upper-boundary proximity: for `0 < N`, `bMin j ≤ bMax j`, a Latin hypercube design `L`, and
`0 ≤ ξ i j ≤ 1`, some sample index `i₁` lies within `(bMax j - bMin j) / N` of `bMax j`. -/
theorem exists_dist_upper_le_div_of_isLatinHypercube (hN : 0 < N)
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N} {ξ : Fin N → ι → ℝ} {j : ι}
    (hb : bMin j ≤ bMax j) (hL : IsLatinHypercube L)
    (hξ : ∀ i : Fin N, 0 ≤ ξ i j ∧ ξ i j ≤ 1) :
    ∃ i₁ : Fin N,
      |bMax j - stratifiedBoxSample bMin bMax L ξ i₁ j| ≤ (bMax j - bMin j) / (N : ℝ) := by
  obtain ⟨i₁, hi₁ : L i₁ j = ⟨N - 1, _⟩⟩ :=
    hL.surjective j ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  refine ⟨i₁, ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hw : 0 ≤ bMax j - bMin j := sub_nonneg.mpr hb
  obtain ⟨hξ₀, hξ₁⟩ := hξ i₁
  have hdiff : bMax j - stratifiedBoxSample bMin bMax L ξ i₁ j =
      (1 - ξ i₁ j) * ((bMax j - bMin j) / (N : ℝ)) := by
    rw [stratifiedBoxSample_apply, hi₁]; dsimp only
    rw [Nat.cast_pred hN]; field_simp [hN_ne]; ring
  rw [hdiff, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hξ₁) (div_nonneg hw hNpos.le))]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (by linarith : 1 - ξ i₁ j ≤ 1) (div_nonneg hw hNpos.le)

/-- Antipodal reflection symmetry of `stratifiedBoxSample` for a symmetric Latin hypercube design
under complementary cell offsets `ξ (Fin.rev i) j + ξ i j = 1`. -/
theorem stratifiedBoxSample_rev_add_of_isSymmetricLatinHypercube
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N} {ξ : Fin N → ι → ℝ}
    (hL : IsSymmetricLatinHypercube L) {i : Fin N} {j : ι}
    (hξ : ξ (Fin.rev i) j + ξ i j = 1) :
    stratifiedBoxSample bMin bMax L ξ (Fin.rev i) j +
      stratifiedBoxSample bMin bMax L ξ i j = bMin j + bMax j := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hsum_nat : (L (Fin.rev i) j : ℕ) + (L i j : ℕ) + 1 = N := by
    have h := hL.val_add_rev i j; omega
  have hsum_real : ((L (Fin.rev i) j : ℕ) : ℝ) + ((L i j : ℕ) : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast hsum_nat
  rw [stratifiedBoxSample_apply, stratifiedBoxSample_apply]
  have hnum : (((L (Fin.rev i) j : ℕ) : ℝ) + ξ (Fin.rev i) j) +
      (((L i j : ℕ) : ℝ) + ξ i j) = (N : ℝ) := by linarith
  calc
    bMin j + (((L (Fin.rev i) j : ℕ) : ℝ) + ξ (Fin.rev i) j) / (N : ℝ) * (bMax j - bMin j) +
        (bMin j + (((L i j : ℕ) : ℝ) + ξ i j) / (N : ℝ) * (bMax j - bMin j))
      = 2 * bMin j + ((((L (Fin.rev i) j : ℕ) : ℝ) + ξ (Fin.rev i) j +
          (((L i j : ℕ) : ℝ) + ξ i j)) / (N : ℝ)) * (bMax j - bMin j) := by ring
    _ = 2 * bMin j + ((N : ℝ) / (N : ℝ)) * (bMax j - bMin j) := by rw [hnum]
    _ = bMin j + bMax j := by rw [div_self hN_ne]; ring

/-- Exact sample mean of `stratifiedBoxSample` for a symmetric Latin hypercube design with
complementary cell offsets `ξ (Fin.rev i) j + ξ i j = 1`. -/
theorem mean_stratifiedBoxSample_of_isSymmetricLatinHypercube (hN : 0 < N)
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N} {ξ : Fin N → ι → ℝ}
    (hL : IsSymmetricLatinHypercube L) {j : ι}
    (hξ : ∀ i : Fin N, ξ (Fin.rev i) j + ξ i j = 1) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, stratifiedBoxSample bMin bMax L ξ i j =
      (bMin j + bMax j) / 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hrev_sum : ∑ i : Fin N, stratifiedBoxSample bMin bMax L ξ (Fin.rev i) j =
      ∑ i : Fin N, stratifiedBoxSample bMin bMax L ξ i j :=
    Equiv.sum_comp Fin.revPerm (fun i ↦ stratifiedBoxSample bMin bMax L ξ i j)
  have h2sum : 2 * ∑ i : Fin N, stratifiedBoxSample bMin bMax L ξ i j =
      (N : ℝ) * (bMin j + bMax j) := by
    calc
      2 * ∑ i : Fin N, stratifiedBoxSample bMin bMax L ξ i j
        = (∑ i : Fin N, stratifiedBoxSample bMin bMax L ξ (Fin.rev i) j) +
            ∑ i : Fin N, stratifiedBoxSample bMin bMax L ξ i j := by rw [hrev_sum]; ring
      _ = ∑ i : Fin N, (stratifiedBoxSample bMin bMax L ξ (Fin.rev i) j +
            stratifiedBoxSample bMin bMax L ξ i j) := (Finset.sum_add_distrib).symm
      _ = ∑ _i : Fin N, (bMin j + bMax j) :=
        Finset.sum_congr rfl fun i _ ↦
          stratifiedBoxSample_rev_add_of_isSymmetricLatinHypercube hL (hξ i)
      _ = (N : ℝ) * (bMin j + bMax j) := by simp [mul_add]
  field_simp [hN_ne]
  linarith

/-- Antipodal reflection symmetry of `centeredBoxSample` for a symmetric Latin hypercube design:
every complementary pair `(Fin.rev i, i)` reflects across `(bMin j + bMax j) / 2`. -/
theorem centeredBoxSample_rev_add_of_isSymmetricLatinHypercube
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N}
    (hL : IsSymmetricLatinHypercube L) (i : Fin N) (j : ι) :
    centeredBoxSample bMin bMax L (Fin.rev i) j + centeredBoxSample bMin bMax L i j =
      bMin j + bMax j :=
  stratifiedBoxSample_rev_add_of_isSymmetricLatinHypercube hL (by norm_num)

/-- Exact midpoint sample mean of `centeredBoxSample` for every Latin hypercube design `L` when
`0 < N`. -/
theorem mean_centeredBoxSample_of_isLatinHypercube (hN : 0 < N)
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N}
    (hL : IsLatinHypercube L) (j : ι) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, centeredBoxSample bMin bMax L i j =
      (bMin j + bMax j) / 2 := by
  have hreindex : ∑ i : Fin N, centeredBoxSample bMin bMax L i j =
      ∑ k : Fin N, centeredBoxSample bMin bMax (diagonalLatinHypercube N ι) k j :=
    sum_apply_of_isLatinHypercube hL j
      (fun k ↦ bMin j + (((k : ℕ) : ℝ) + 1 / 2) / (N : ℝ) * (bMax j - bMin j))
  rw [hreindex]
  exact mean_stratifiedBoxSample_of_isSymmetricLatinHypercube hN
    (isSymmetricLatinHypercube_diagonalLatinHypercube N ι) (fun _ ↦ by norm_num)

/-- Exact midpoint sample mean of `centeredBoxSample` for every symmetric Latin hypercube design
`L` when `0 < N`. -/
theorem mean_centeredBoxSample_of_isSymmetricLatinHypercube (hN : 0 < N)
    {bMin bMax : ι → ℝ} {L : Fin N → ι → Fin N}
    (hL : IsSymmetricLatinHypercube L) (j : ι) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, centeredBoxSample bMin bMax L i j =
      (bMin j + bMax j) / 2 :=
  mean_centeredBoxSample_of_isLatinHypercube hN hL.isLatinHypercube j

end StratifiedBoxRealization

/-! ### 4. Minimum Pairwise Euclidean Distance and Maximin SLHS Witness -/

section MinPairwiseSquaredDist

/-- When `2 ≤ N`, the off-diagonal finset `(Finset.univ : Finset (Fin N)).offDiag` is nonempty. -/
theorem offDiag_univ_fin_nonempty {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.univ : Finset (Fin N)).offDiag).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩

/-- Minimum squared Euclidean distance `min_{i₁ ≠ i₂} ‖X i₁ - X i₂‖²` over off-diagonal index
pairs of `X : Fin N → EuclideanSpace ℝ ι` when `2 ≤ N`, totalized to `0` when `N < 2`. -/
noncomputable def minPairwiseSquaredDist {N : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin N → EuclideanSpace ℝ ι) : ℝ :=
  if hN : 2 ≤ N then
    ((Finset.univ : Finset (Fin N)).offDiag).inf'
      (offDiag_univ_fin_nonempty hN) (fun p ↦ ‖X p.1 - X p.2‖ ^ 2)
  else 0

/-- Definitional unfolding of `minPairwiseSquaredDist`. -/
theorem minPairwiseSquaredDist_def {N : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin N → EuclideanSpace ℝ ι) :
    minPairwiseSquaredDist X =
      if hN : 2 ≤ N then
        ((Finset.univ : Finset (Fin N)).offDiag).inf'
          (offDiag_univ_fin_nonempty hN) (fun p ↦ ‖X p.1 - X p.2‖ ^ 2)
      else 0 := rfl

/-- When `N < 2`, `minPairwiseSquaredDist X` evaluates to `0`. -/
@[simp]
theorem minPairwiseSquaredDist_of_lt_two {N : ℕ} {ι : Type*} [Fintype ι]
    (hN : N < 2) (X : Fin N → EuclideanSpace ℝ ι) :
    minPairwiseSquaredDist X = 0 := by
  rw [minPairwiseSquaredDist_def]
  split_ifs with h
  · omega
  · rfl

/-- `minPairwiseSquaredDist X` is nonnegative for every `N` and configuration `X`. -/
theorem minPairwiseSquaredDist_nonneg {N : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin N → EuclideanSpace ℝ ι) :
    0 ≤ minPairwiseSquaredDist X := by
  rw [minPairwiseSquaredDist_def]
  split_ifs with hN
  · exact Finset.le_inf' _ _ fun p _ ↦ sq_nonneg _
  · exact le_rfl

/-- Lower-bound characterization of `minPairwiseSquaredDist` when `2 ≤ N`: `c` bounds
`minPairwiseSquaredDist X` from below if and only if `c ≤ ‖X i₁ - X i₂‖ ^ 2` for all `i₁ ≠ i₂`. -/
theorem le_minPairwiseSquaredDist_iff {N : ℕ} {ι : Type*} [Fintype ι]
    (hN : 2 ≤ N) {X : Fin N → EuclideanSpace ℝ ι} {c : ℝ} :
    c ≤ minPairwiseSquaredDist X ↔
      ∀ i₁ i₂ : Fin N, i₁ ≠ i₂ → c ≤ ‖X i₁ - X i₂‖ ^ 2 := by
  rw [minPairwiseSquaredDist_def]
  split_ifs
  rw [Finset.le_inf'_iff]
  exact ⟨fun hc i₁ i₂ hne ↦ hc (i₁, i₂) (by simp [hne]),
    fun hc ⟨i₁, i₂⟩ hp ↦ hc i₁ i₂ (by simpa using hp)⟩

/-- Every distinct pair `i₁ ≠ i₂` satisfies `minPairwiseSquaredDist X ≤ ‖X i₁ - X i₂‖ ^ 2`. -/
theorem minPairwiseSquaredDist_le_norm_sub_sq {N : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin N → EuclideanSpace ℝ ι) {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) :
    minPairwiseSquaredDist X ≤ ‖X i₁ - X i₂‖ ^ 2 := by
  have hN : 2 ≤ N := by
    by_contra hlt; push Not at hlt; interval_cases N
    · exact Fin.elim0 i₁
    · exact hne (Subsingleton.elim i₁ i₂)
  exact (le_minPairwiseSquaredDist_iff hN).mp le_rfl i₁ i₂ hne

/-- Upper-bound lemma for `minPairwiseSquaredDist`: if `‖X i₁ - X i₂‖ ^ 2 ≤ c` for some distinct
indices `i₁ ≠ i₂`, then `minPairwiseSquaredDist X ≤ c`. -/
theorem minPairwiseSquaredDist_le {N : ℕ} {ι : Type*} [Fintype ι]
    {X : Fin N → EuclideanSpace ℝ ι} {i₁ i₂ : Fin N} {c : ℝ}
    (hne : i₁ ≠ i₂) (hc : ‖X i₁ - X i₂‖ ^ 2 ≤ c) :
    minPairwiseSquaredDist X ≤ c :=
  (minPairwiseSquaredDist_le_norm_sub_sq X hne).trans hc

/-- Attainment of `minPairwiseSquaredDist`: when `2 ≤ N`, there exist distinct indices `i₁ ≠ i₂`
achieving `‖X i₁ - X i₂‖ ^ 2 = minPairwiseSquaredDist X`. -/
theorem exists_ne_norm_sub_sq_eq_minPairwiseSquaredDist {N : ℕ} {ι : Type*} [Fintype ι]
    (hN : 2 ≤ N) (X : Fin N → EuclideanSpace ℝ ι) :
    ∃ i₁ i₂ : Fin N, i₁ ≠ i₂ ∧ ‖X i₁ - X i₂‖ ^ 2 = minPairwiseSquaredDist X := by
  rw [minPairwiseSquaredDist_def]
  split_ifs
  obtain ⟨⟨i₁, i₂⟩, hp, heq⟩ :=
    Finset.exists_mem_eq_inf' (offDiag_univ_fin_nonempty hN) (fun p ↦ ‖X p.1 - X p.2‖ ^ 2)
  exact ⟨i₁, i₂, by simpa using hp, heq.symm⟩

/-- Reindexing sample points by any permutation `σ : Equiv.Perm (Fin N)` preserves
`minPairwiseSquaredDist`. -/
@[simp]
theorem minPairwiseSquaredDist_comp_perm {N : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin N → EuclideanSpace ℝ ι) (σ : Equiv.Perm (Fin N)) :
    minPairwiseSquaredDist (X ∘ σ) = minPairwiseSquaredDist X := by
  by_cases hN : 2 ≤ N
  · apply le_antisymm <;> rw [le_minPairwiseSquaredDist_iff hN] <;> intro i₁ i₂ hne
    · simpa [Function.comp_apply] using
        minPairwiseSquaredDist_le_norm_sub_sq (X ∘ σ) (σ.symm.injective.ne hne)
    · exact minPairwiseSquaredDist_le_norm_sub_sq X (σ.injective.ne hne)
  · rw [minPairwiseSquaredDist_of_lt_two (not_le.mp hN),
      minPairwiseSquaredDist_of_lt_two (not_le.mp hN)]

/-- Squared Euclidean distance between two midpoint-centered unit-box sample points `[0, 1]^ι`:
`‖X i₁ - X i₂‖² = (∑ j, (L i₁ j - L i₂ j)²) / N²`. -/
theorem norm_toLp_centeredBoxSample_unit_sub_sq {N : ℕ} {ι : Type*} [Fintype ι]
    (L : Fin N → ι → Fin N) (i₁ i₂ : Fin N) :
    ‖WithLp.toLp 2 (centeredBoxSample 0 1 L i₁) -
        WithLp.toLp 2 (centeredBoxSample 0 1 L i₂)‖ ^ 2 =
      (∑ j : ι, (((L i₁ j : ℕ) : ℝ) - ((L i₂ j : ℕ) : ℝ)) ^ 2) / (N : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (centeredBoxSample 0 1 L i₁ j - centeredBoxSample 0 1 L i₂ j) ^ 2 =
    (((L i₁ j : ℕ) : ℝ) - ((L i₂ j : ℕ) : ℝ)) ^ 2 / (N : ℝ) ^ 2
  simp only [centeredBoxSample_apply, Pi.zero_apply, Pi.one_apply, sub_zero, mul_one, zero_add]
  ring

/-- Global maximin upper bound for four-run two-dimensional Latin hypercube designs on `[0, 1]^2`:
every `IsLatinHypercube (L : Fin 4 → Fin 2 → Fin 4)` has minimum pairwise squared Euclidean
distance at most `5 / 16`. -/
theorem minPairwiseSquaredDist_le_five_div_sixteen_of_isLatinHypercube
    {L : Fin 4 → Fin 2 → Fin 4} (hL : IsLatinHypercube L) :
    minPairwiseSquaredDist
      (fun i ↦ WithLp.toLp 2 (centeredBoxSample 0 1 L i)) ≤ 5 / 16 := by
  obtain ⟨i₀, hi₀ : L i₀ 0 = 0⟩ := hL.surjective 0 0
  obtain ⟨i₁, hi₁ : L i₁ 0 = 1⟩ := hL.surjective 0 1
  obtain ⟨i₂, hi₂ : L i₂ 0 = 2⟩ := hL.surjective 0 2
  have hne01 : i₀ ≠ i₁ := fun h ↦ by subst h; rw [hi₀] at hi₁; exact absurd hi₁ (by decide)
  have hne12 : i₁ ≠ i₂ := fun h ↦ by subst h; rw [hi₁] at hi₂; exact absurd hi₂ (by decide)
  have hne02 : i₀ ≠ i₂ := fun h ↦ by subst h; rw [hi₀] at hi₂; exact absurd hi₂ (by decide)
  set y₀ : Fin 4 := L i₀ 1
  set y₁ : Fin 4 := L i₁ 1
  set y₂ : Fin 4 := L i₂ 1
  have hy02 : (y₀ : ℕ) ≠ (y₂ : ℕ) := Fin.val_ne_of_ne ((hL.injective 1).ne hne02)
  have hnat : ((y₁ : ℕ) ≤ (y₀ : ℕ) + 2 ∧ (y₀ : ℕ) ≤ (y₁ : ℕ) + 2) ∨
      ((y₂ : ℕ) ≤ (y₁ : ℕ) + 2 ∧ (y₁ : ℕ) ≤ (y₂ : ℕ) + 2) := by
    have := y₀.isLt; have := y₁.isLt; have := y₂.isLt; omega
  rcases hnat with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine minPairwiseSquaredDist_le hne01 ?_
    rw [norm_toLp_centeredBoxSample_unit_sub_sq, Fin.sum_univ_two, hi₀, hi₁]
    have ha' : ((y₁ : ℕ) : ℝ) ≤ ((y₀ : ℕ) : ℝ) + 2 := by exact_mod_cast ha
    have hb' : ((y₀ : ℕ) : ℝ) ≤ ((y₁ : ℕ) : ℝ) + 2 := by exact_mod_cast hb
    change ((((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) ^ 2 +
      (((y₀ : ℕ) : ℝ) - ((y₁ : ℕ) : ℝ)) ^ 2) / (4 : ℝ) ^ 2 ≤ 5 / 16
    nlinarith
  · refine minPairwiseSquaredDist_le hne12 ?_
    rw [norm_toLp_centeredBoxSample_unit_sub_sq, Fin.sum_univ_two, hi₁, hi₂]
    have ha' : ((y₂ : ℕ) : ℝ) ≤ ((y₁ : ℕ) : ℝ) + 2 := by exact_mod_cast ha
    have hb' : ((y₁ : ℕ) : ℝ) ≤ ((y₂ : ℕ) : ℝ) + 2 := by exact_mod_cast hb
    change ((((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) ^ 2 +
      (((y₁ : ℕ) : ℝ) - ((y₂ : ℕ) : ℝ)) ^ 2) / (4 : ℝ) ^ 2 ≤ 5 / 16
    nlinarith

/-- Exact minimum pairwise squared Euclidean distance `1 / 8` of the four-run diagonal Latin
hypercube design on `[0, 1]^2`. -/
theorem minPairwiseSquaredDist_diagonal_fin_four :
    minPairwiseSquaredDist
      (fun i ↦ WithLp.toLp 2 (centeredBoxSample 0 1 (diagonalLatinHypercube 4 (Fin 2)) i)) =
      1 / 8 := by
  apply le_antisymm
  · refine minPairwiseSquaredDist_le (i₁ := 0) (i₂ := 1) (by decide) ?_
    rw [norm_toLp_centeredBoxSample_unit_sub_sq, Fin.sum_univ_two]
    norm_num [diagonalLatinHypercube]
  · rw [le_minPairwiseSquaredDist_iff (by decide)]
    intro i₁ i₂ hne
    rw [norm_toLp_centeredBoxSample_unit_sub_sq, Fin.sum_univ_two]
    simp only [diagonalLatinHypercube_apply]
    have hsq : (1 : ℝ) ≤ (((i₁ : ℕ) : ℝ) - ((i₂ : ℕ) : ℝ)) ^ 2 := by
      rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | heq | hgt
      · have hle : ((i₁ : ℕ) : ℝ) + 1 ≤ ((i₂ : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith
      · exact absurd heq (Fin.val_ne_of_ne hne)
      · have hle : ((i₂ : ℕ) : ℝ) + 1 ≤ ((i₁ : ℕ) : ℝ) := by exact_mod_cast hgt
        nlinarith
    linarith

/-- The four-run two-dimensional knight-move symmetric Latin hypercube design `K` with sample
points `(0, 1), (1, 3), (2, 0), (3, 2)`. -/
def knightSymmetricLHS : Fin 4 → Fin 2 → Fin 4 := fun i ↦ ![i, ![1, 3, 0, 2] i]

/-- Definitional unfolding of `knightSymmetricLHS`. -/
theorem knightSymmetricLHS_def : knightSymmetricLHS = fun i ↦ ![i, ![1, 3, 0, 2] i] := rfl

/-- `knightSymmetricLHS` is a symmetric Latin hypercube design (`1 + 2 = 3`, `3 + 0 = 3`). -/
theorem isSymmetricLatinHypercube_knightSymmetricLHS :
    IsSymmetricLatinHypercube knightSymmetricLHS := by decide

/-- Exact minimum pairwise squared Euclidean distance `5 / 16` of `knightSymmetricLHS` on
`[0, 1]^2`. -/
theorem minPairwiseSquaredDist_knightSymmetricLHS :
    minPairwiseSquaredDist
      (fun i ↦ WithLp.toLp 2 (centeredBoxSample 0 1 knightSymmetricLHS i)) = 5 / 16 := by
  apply le_antisymm
  · exact minPairwiseSquaredDist_le_five_div_sixteen_of_isLatinHypercube
      isSymmetricLatinHypercube_knightSymmetricLHS.isLatinHypercube
  · rw [le_minPairwiseSquaredDist_iff (by decide)]
    intro i₁ i₂ hne
    rw [norm_toLp_centeredBoxSample_unit_sub_sq, Fin.sum_univ_two]
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [knightSymmetricLHS] <;> norm_num

/-- Existence of a four-run symmetric Latin hypercube design on `[0, 1]^2` with strictly larger
minimum pairwise squared Euclidean distance than a four-run Latin hypercube design
(`5 / 16 > 1 / 8`), simultaneously attaining the global maximum over all four-run two-dimensional
Latin hypercube designs. -/
theorem exists_slhs_gt_lhs_minPairwiseSquaredDist :
    ∃ L_slhs L_lhs : Fin 4 → Fin 2 → Fin 4,
      IsSymmetricLatinHypercube L_slhs ∧
      IsLatinHypercube L_lhs ∧
      minPairwiseSquaredDist (fun i ↦ WithLp.toLp 2 (centeredBoxSample 0 1 L_lhs i)) <
        minPairwiseSquaredDist (fun i ↦ WithLp.toLp 2 (centeredBoxSample 0 1 L_slhs i)) ∧
      ∀ L : Fin 4 → Fin 2 → Fin 4, IsLatinHypercube L →
        minPairwiseSquaredDist (fun i ↦ WithLp.toLp 2 (centeredBoxSample 0 1 L i)) ≤
          minPairwiseSquaredDist (fun i ↦ WithLp.toLp 2 (centeredBoxSample 0 1 L_slhs i)) := by
  refine ⟨knightSymmetricLHS, diagonalLatinHypercube 4 (Fin 2),
    isSymmetricLatinHypercube_knightSymmetricLHS,
    isLatinHypercube_diagonalLatinHypercube 4 (Fin 2), ?_, ?_⟩
  · rw [minPairwiseSquaredDist_diagonal_fin_four, minPairwiseSquaredDist_knightSymmetricLHS]
    norm_num
  · intro L hL
    rw [minPairwiseSquaredDist_knightSymmetricLHS]
    exact minPairwiseSquaredDist_le_five_div_sixteen_of_isLatinHypercube hL

end MinPairwiseSquaredDist

end ProbabilityTheory
