module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Split Disjunctions and Parametrized Cut-Generating Programs

This module develops the polyhedral and convex-analytic foundations of split cutting planes and
parametrized cut-generating programs (CGPs) for mixed-integer linear optimization over finite index
types `m` (constraints) and `n` (decision variables):

- Continuous linear relaxations `PaperLib.Optimization.SplitCuts.relaxRegion` ($\tilde{X}(A, b) =
  \{x \mid A x \le b,\, x \ge 0\}$), mixed-integer feasible regions
  `PaperLib.Optimization.SplitCuts.mipRegion`
  ($X(A, b, I) = \tilde{X}(A, b) \cap \mathrm{mixedIntPoints}(I)$), and pure-integer feasible
  regions `PaperLib.Optimization.SplitCuts.pureIntRegion` ($\tilde{X}(A, b) \cap \mathbb{Z}^n$).
- Valid linear inequalities `PaperLib.Optimization.SplitCuts.ValidHalfspaceIneq`, cutting planes
  `PaperLib.Optimization.SplitCuts.IsCut`, convex-hull equivalence
  (`validHalfspaceIneq_convexHull_iff`), and monotonic lower-bound improvement under appended
  valid inequalities.
- Two-sided split disjunctions `PaperLib.Optimization.SplitCuts.ValidSplitDisj`, the split
  disjunction hull `PaperLib.Optimization.SplitCuts.splitHull`, and the integrality sufficiency
  criterion (`validSplitDisj_of_int`).
- The homogeneous disjunctive cut cone `PaperLib.Optimization.SplitCuts.InCutCone`, the
  $\ell_p$-normalized cut-generating program feasible set
  `PaperLib.Optimization.SplitCuts.IsCgpFeasible` (parametrized by an arbitrary normalization
  matrix $D$ and extended exponent $p \in [1, \infty]$ via `PiLp p`), the trivial $\ell_1$
  normalization `PaperLib.Optimization.SplitCuts.trivialNormMatrix`, cone soundness
  (`InCutCone.validHalfspaceIneq_splitHull`), convexity of the CGP feasible set
  (`convex_cgpFeasibleSet`), unboundedness without normalization (`exists_inCutCone_obj_gt`), and
  exact coordinatewise elimination of $(g, h)$ (`cgpOptimalCut`, `cgpOptimalRhs`,
  `InCutCone.obj_le_optimal`, and the four-term multiplier upper bound).

## Main declarations

- `PaperLib.Optimization.SplitCuts.relaxRegion`, `PaperLib.Optimization.SplitCuts.mipRegion`,
  `PaperLib.Optimization.SplitCuts.pureIntRegion`: linear relaxation, mixed-integer, and
  pure-integer feasible sets.
- `PaperLib.Optimization.SplitCuts.ValidHalfspaceIneq`, `PaperLib.Optimization.SplitCuts.IsCut`,
  `PaperLib.Optimization.SplitCuts.validHalfspaceIneq_convexHull_iff`,
  `PaperLib.Optimization.SplitCuts.sInf_le_sInf_inter_validIneq`: valid inequalities, cuts, and
  monotonic relaxation bounds.
- `PaperLib.Optimization.SplitCuts.ValidSplitDisj`, `PaperLib.Optimization.SplitCuts.splitHull`,
  `PaperLib.Optimization.SplitCuts.validSplitDisj_of_int`,
  `PaperLib.Optimization.SplitCuts.convexHull_subset_splitHull`: split disjunctions and split hulls.
- `PaperLib.Optimization.SplitCuts.InCutCone`, `PaperLib.Optimization.SplitCuts.IsCgpFeasible`,
  `PaperLib.Optimization.SplitCuts.IsCgpOptimal`,
  `PaperLib.Optimization.SplitCuts.trivialNormMatrix`,
  `PaperLib.Optimization.SplitCuts.InCutCone.validHalfspaceIneq_splitHull`,
  `PaperLib.Optimization.SplitCuts.convex_cgpFeasibleSet`,
  `PaperLib.Optimization.SplitCuts.exists_inCutCone_obj_gt`,
  `PaperLib.Optimization.SplitCuts.cgpOptimalCut`, `PaperLib.Optimization.SplitCuts.cgpOptimalRhs`,
  `PaperLib.Optimization.SplitCuts.InCutCone.obj_le_optimal`,
  `PaperLib.Optimization.SplitCuts.cgpOptimal_obj_le_four_min`: CGP formulation, soundness,
  convexity, unboundedness, and elimination.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics
  271, Springer, 2014, DOI `10.1007/978-3-319-11008-0`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  1988, DOI `10.1002/9781118627372`.
- W. Cook, R. Kannan, and A. Schrijver, *Chvátal closures for mixed integer programming problems*,
  Math. Program. 47 (1990), 155–174, DOI `10.1007/bf01580858`.
- E. Balas, S. Ceria, and G. Cornuéjols, *A lift-and-project cutting plane algorithm for mixed 0–1
  programs*, Math. Program. 58 (1993), 295–324, DOI `10.1007/bf01581273`.
- A. Caprara and A. N. Letchford, *On the separation of split cuts and related inequalities*,
  Math. Program. 94 (2003), 279–294, DOI `10.1007/s10107-002-0320-3`.
- G. Cornuéjols, *Valid inequalities for mixed integer linear programs*, Math. Program. 112 (2008),
  3–44, DOI `10.1007/s10107-006-0086-0`.
-/

public section

open scoped Matrix ENNReal

namespace PaperLib.Optimization.SplitCuts

/-! ### Linear relaxations, mixed-integer regions, valid inequalities, and cuts -/

section FeasibleRegions

variable {m n : Type*} [Fintype n]

/-- The continuous linear relaxation $\tilde{X}(A, b) = \{x \in \mathbb{R}^n \mid A x \le b,\;
x \ge 0\}$. -/
@[expose] def relaxRegion (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | A *ᵥ x ≤ b ∧ 0 ≤ x}

/-- Definitional equality for `relaxRegion`. -/
lemma relaxRegion_def (A : Matrix m n ℝ) (b : m → ℝ) :
    relaxRegion A b = {x | A *ᵥ x ≤ b ∧ 0 ≤ x} :=
  rfl

/-- Membership characterization for `relaxRegion`. -/
@[grind =]
lemma mem_relaxRegion_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ relaxRegion A b ↔ A *ᵥ x ≤ b ∧ 0 ≤ x :=
  Iff.rfl

/-- The continuous linear relaxation is convex. -/
theorem convex_relaxRegion (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (relaxRegion A b) := by
  intro x hx y hy a b₀ ha hb hab
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hmul : (A *ᵥ (a • x + b₀ • y)) i = a * (A *ᵥ x) i + b₀ * (A *ᵥ y) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left (hx.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 i) hb
    linarith [show a * b i + b₀ * b i = b i by linear_combination b i * hab]
  · exact add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb (hy.2 j))

/-- The mixed-integer feasible region $X(A, b, I) = \{x \in \tilde{X}(A, b) \mid \forall i \in I,\;
x_i \in \mathbb{Z}\}$. -/
@[expose] def mipRegion (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n) : Set (n → ℝ) :=
  relaxRegion A b ∩ mixedIntPoints I

/-- Definitional equality for `mipRegion`. -/
lemma mipRegion_def (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n) :
    mipRegion A b I = relaxRegion A b ∩ mixedIntPoints I :=
  rfl

/-- Membership characterization for `mipRegion`. -/
@[grind =]
lemma mem_mipRegion_iff {A : Matrix m n ℝ} {b : m → ℝ} {I : Set n} {x : n → ℝ} :
    x ∈ mipRegion A b I ↔ A *ᵥ x ≤ b ∧ 0 ≤ x ∧ ∀ i ∈ I, ∃ z : ℤ, (z : ℝ) = x i := by
  simp [mipRegion, mem_relaxRegion_iff, and_assoc]

/-- The pure-integer feasible region
$X_{\mathrm{int}}(A, b) = \tilde{X}(A, b) \cap \mathbb{Z}^n$. -/
@[expose] def pureIntRegion (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  relaxRegion A b ∩ intPoints n

/-- Definitional equality for `pureIntRegion`. -/
lemma pureIntRegion_def (A : Matrix m n ℝ) (b : m → ℝ) :
    pureIntRegion A b = relaxRegion A b ∩ intPoints n :=
  rfl

/-- Membership characterization for `pureIntRegion`. -/
@[grind =]
lemma mem_pureIntRegion_iff {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ pureIntRegion A b ↔ A *ᵥ x ≤ b ∧ 0 ≤ x ∧ x ∈ intPoints n := by
  simp [pureIntRegion, mem_relaxRegion_iff, and_assoc]

/-- When all variables are integer-constrained, `mipRegion` coincides with `pureIntRegion`. -/
@[simp]
lemma mipRegion_univ (A : Matrix m n ℝ) (b : m → ℝ) :
    mipRegion A b Set.univ = pureIntRegion A b := by
  simp [mipRegion, pureIntRegion]

/-- The convex hull of `mipRegion A b I` is contained in `relaxRegion A b`. -/
theorem convexHull_mipRegion_subset_relaxRegion (A : Matrix m n ℝ) (b : m → ℝ) (I : Set n) :
    convexHull ℝ (mipRegion A b I) ⊆ relaxRegion A b :=
  convexHull_min Set.inter_subset_left (convex_relaxRegion A b)

/-- The convex hull of `pureIntRegion A b` is contained in `relaxRegion A b`. -/
theorem convexHull_pureIntRegion_subset_relaxRegion (A : Matrix m n ℝ) (b : m → ℝ) :
    convexHull ℝ (pureIntRegion A b) ⊆ relaxRegion A b :=
  convexHull_min Set.inter_subset_left (convex_relaxRegion A b)

end FeasibleRegions

section ValidInequalities

variable {n : Type*} [Fintype n]

/-- A linear inequality $g^\top x \le h$ is *valid* for a set $S \subseteq \mathbb{R}^n$ if every
$x \in S$ satisfies $g \cdot x \le h$. -/
class ValidHalfspaceIneq (S : Set (n → ℝ)) (g : n → ℝ) (h : ℝ) : Prop where
  /-- Every point `x ∈ S` satisfies `g ⬝ᵥ x ≤ h`. -/
  dotProduct_le : ∀ x ∈ S, g ⬝ᵥ x ≤ h

/-- Definitional equality for `ValidHalfspaceIneq`. -/
lemma validHalfspaceIneq_def (S : Set (n → ℝ)) (g : n → ℝ) (h : ℝ) :
    ValidHalfspaceIneq S g h ↔ ∀ x ∈ S, g ⬝ᵥ x ≤ h :=
  ⟨fun hvalid ↦ hvalid.dotProduct_le, fun hvalid ↦ ⟨hvalid⟩⟩

/-- Unfolding equivalence for `ValidHalfspaceIneq`. -/
@[grind =]
lemma validHalfspaceIneq_iff {S : Set (n → ℝ)} {g : n → ℝ} {h : ℝ} :
    ValidHalfspaceIneq S g h ↔ ∀ x ∈ S, g ⬝ᵥ x ≤ h :=
  ⟨fun hvalid ↦ hvalid.dotProduct_le, fun hvalid ↦ ⟨hvalid⟩⟩

/-- A linear inequality $g^\top x \le h$ is a *cutting plane* (or *cut*) separating `xbar` from `S`
if it is valid for `S` and strictly violated at `xbar` ($g \cdot \bar{x} > h$). -/
@[expose] def IsCut (S : Set (n → ℝ)) (xbar g : n → ℝ) (h : ℝ) : Prop :=
  ValidHalfspaceIneq S g h ∧ h < g ⬝ᵥ xbar

/-- Definitional equality for `IsCut`. -/
lemma isCut_def (S : Set (n → ℝ)) (xbar g : n → ℝ) (h : ℝ) :
    IsCut S xbar g h = (ValidHalfspaceIneq S g h ∧ h < g ⬝ᵥ xbar) :=
  rfl

/-- Unfolding equivalence for `IsCut`. -/
@[grind =]
lemma isCut_iff {S : Set (n → ℝ)} {xbar g : n → ℝ} {h : ℝ} :
    IsCut S xbar g h ↔ ValidHalfspaceIneq S g h ∧ h < g ⬝ᵥ xbar :=
  Iff.rfl

/-- A closed linear half-space $\{x \mid g^\top x \le h\}$ is convex. -/
theorem convex_halfspace_le (g : n → ℝ) (h : ℝ) :
    Convex ℝ {x : n → ℝ | g ⬝ᵥ x ≤ h} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  linarith [show a * h + b * h = h by linear_combination h * hab]

/-- A linear inequality $g^\top x \le h$ is valid for $S$ if and only if it is valid for
$\mathrm{conv}(S)$. -/
theorem validHalfspaceIneq_convexHull_iff {S : Set (n → ℝ)} {g : n → ℝ} {h : ℝ} :
    ValidHalfspaceIneq (convexHull ℝ S) g h ↔ ValidHalfspaceIneq S g h := by
  rw [validHalfspaceIneq_iff, validHalfspaceIneq_iff]
  constructor
  · intro hconv x hx
    exact hconv x (subset_convexHull ℝ S hx)
  · intro hS x hx
    exact convexHull_min (fun y hy ↦ hS y hy) (convex_halfspace_le g h) hx

/-- Antitonicity of `ValidHalfspaceIneq` in the target set. -/
lemma ValidHalfspaceIneq.mono {S T : Set (n → ℝ)} {g : n → ℝ} {h : ℝ}
    (hT : ValidHalfspaceIneq T g h) (hST : S ⊆ T) :
    ValidHalfspaceIneq S g h :=
  ⟨fun x hx ↦ hT.dotProduct_le x (hST hx)⟩

/-- Positive scaling preserves validity of linear inequalities. -/
lemma ValidHalfspaceIneq.smul {S : Set (n → ℝ)} {g : n → ℝ} {h : ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hvalid : ValidHalfspaceIneq S g h) :
    ValidHalfspaceIneq S (c • g) (c * h) := by
  refine ⟨fun x hx ↦ ?_⟩
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hvalid.dotProduct_le x hx) hc

/-- Adding a valid inequality $G x \le h$ to a relaxation $P \supseteq S$ produces a monotonically
non-decreasing relaxation lower bound. -/
theorem sInf_le_sInf_inter_validIneq {k : Type*}
    {P S : Set (n → ℝ)} (hSP : S ⊆ P) (hSne : S.Nonempty)
    (c : n → ℝ) (hbdd : BddBelow ((fun x ↦ c ⬝ᵥ x) '' P))
    (G : Matrix k n ℝ) (h : k → ℝ) (hvalid : ∀ i, ValidHalfspaceIneq S (G i) (h i)) :
    sInf ((fun x ↦ c ⬝ᵥ x) '' P) ≤
      sInf ((fun x ↦ c ⬝ᵥ x) '' (P ∩ {x | G *ᵥ x ≤ h})) := by
  have hSub : S ⊆ P ∩ {x | G *ᵥ x ≤ h} :=
    fun x hx ↦ ⟨hSP hx, fun i ↦ (hvalid i).dotProduct_le x hx⟩
  exact csInf_le_csInf hbdd ((hSne.mono hSub).image _)
    (Set.image_mono Set.inter_subset_left)

/-- The optimal value of a relaxation tightened with valid inequalities for $S$ remains a lower
bound on the optimal value over $S$. -/
theorem sInf_inter_validIneq_le_sInf {k : Type*}
    {P S : Set (n → ℝ)} (hSP : S ⊆ P) (hSne : S.Nonempty)
    (c : n → ℝ) (hbdd : BddBelow ((fun x ↦ c ⬝ᵥ x) '' P))
    (G : Matrix k n ℝ) (h : k → ℝ) (hvalid : ∀ i, ValidHalfspaceIneq S (G i) (h i)) :
    sInf ((fun x ↦ c ⬝ᵥ x) '' (P ∩ {x | G *ᵥ x ≤ h})) ≤
      sInf ((fun x ↦ c ⬝ᵥ x) '' S) := by
  have hSub : S ⊆ P ∩ {x | G *ᵥ x ≤ h} :=
    fun x hx ↦ ⟨hSP hx, fun i ↦ (hvalid i).dotProduct_le x hx⟩
  have hbdd' : BddBelow ((fun x ↦ c ⬝ᵥ x) '' (P ∩ {x | G *ᵥ x ≤ h})) :=
    hbdd.mono (Set.image_mono Set.inter_subset_left)
  exact csInf_le_csInf hbdd' (hSne.image _) (Set.image_mono hSub)

end ValidInequalities

/-! ### Split disjunctions and split disjunction hulls -/

section SplitDisjunction

variable {n : Type*} [Fintype n]

/-- A two-sided split disjunction $(\pi^\top x \le \eta) \lor (\pi^\top x \ge \eta + 1)$ is *valid*
for `S` if every `x ∈ S` satisfies one of the two branches. -/
class ValidSplitDisj (S : Set (n → ℝ)) (π : n → ℝ) (η : ℝ) : Prop where
  /-- Every point `x ∈ S` satisfies `π ⬝ᵥ x ≤ η` or `η + 1 ≤ π ⬝ᵥ x`. -/
  le_or_ge : ∀ x ∈ S, π ⬝ᵥ x ≤ η ∨ η + 1 ≤ π ⬝ᵥ x

/-- Definitional equality for `ValidSplitDisj`. -/
lemma validSplitDisj_def (S : Set (n → ℝ)) (π : n → ℝ) (η : ℝ) :
    ValidSplitDisj S π η ↔ ∀ x ∈ S, π ⬝ᵥ x ≤ η ∨ η + 1 ≤ π ⬝ᵥ x :=
  ⟨fun h ↦ h.le_or_ge, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `ValidSplitDisj`. -/
@[grind =]
lemma validSplitDisj_iff {S : Set (n → ℝ)} {π : n → ℝ} {η : ℝ} :
    ValidSplitDisj S π η ↔ ∀ x ∈ S, π ⬝ᵥ x ≤ η ∨ η + 1 ≤ π ⬝ᵥ x :=
  ⟨fun h ↦ h.le_or_ge, fun h ↦ ⟨h⟩⟩

/-- The lower branch $\{x \in P \mid \pi^\top x \le \eta\}$ of a split disjunction. -/
@[expose] def splitLeftBranch (P : Set (n → ℝ)) (π : n → ℝ) (η : ℝ) : Set (n → ℝ) :=
  {x ∈ P | π ⬝ᵥ x ≤ η}

/-- The upper branch $\{x \in P \mid \pi^\top x \ge \eta + 1\}$ of a split disjunction. -/
@[expose] def splitRightBranch (P : Set (n → ℝ)) (π : n → ℝ) (η : ℝ) : Set (n → ℝ) :=
  {x ∈ P | η + 1 ≤ π ⬝ᵥ x}

/-- The split disjunction hull
$\mathrm{conv}(\{x \in P \mid \pi^\top x \le \eta\} \cup
\{x \in P \mid \pi^\top x \ge \eta + 1\})$. -/
@[expose] def splitHull (P : Set (n → ℝ)) (π : n → ℝ) (η : ℝ) : Set (n → ℝ) :=
  convexHull ℝ (splitLeftBranch P π η ∪ splitRightBranch P π η)

/-- Definitional equality for `splitHull`. -/
lemma splitHull_def (P : Set (n → ℝ)) (π : n → ℝ) (η : ℝ) :
    splitHull P π η = convexHull ℝ (splitLeftBranch P π η ∪ splitRightBranch P π η) :=
  rfl

/-- Membership in `splitLeftBranch`. -/
@[grind =]
lemma mem_splitLeftBranch_iff {P : Set (n → ℝ)} {π : n → ℝ} {η : ℝ} {x : n → ℝ} :
    x ∈ splitLeftBranch P π η ↔ x ∈ P ∧ π ⬝ᵥ x ≤ η :=
  Iff.rfl

/-- Membership in `splitRightBranch`. -/
@[grind =]
lemma mem_splitRightBranch_iff {P : Set (n → ℝ)} {π : n → ℝ} {η : ℝ} {x : n → ℝ} :
    x ∈ splitRightBranch P π η ↔ x ∈ P ∧ η + 1 ≤ π ⬝ᵥ x :=
  Iff.rfl

/-- Every integer vector `π : n → ℤ` supported on `I` and every integer `η : ℤ` define a valid
split disjunction for any subset of `mixedIntPoints I`. -/
theorem validSplitDisj_of_int {S : Set (n → ℝ)} {I : Set n}
    (hS : S ⊆ mixedIntPoints I) (π : n → ℤ) (hsupp : ∀ j, j ∉ I → π j = 0) (η : ℤ) :
    ValidSplitDisj S (fun j ↦ (π j : ℝ)) (η : ℝ) := by
  refine ⟨fun x hx ↦ ?_⟩
  have hterm : ∀ j, ∃ k : ℤ, (k : ℝ) = (π j : ℝ) * x j := by
    intro j
    by_cases hj : j ∈ I
    · obtain ⟨z, hz⟩ := hS hx j hj
      exact ⟨π j * z, by rw [← hz]; push_cast; rfl⟩
    · refine ⟨0, ?_⟩
      simp [hsupp j hj]
  choose k hk using hterm
  have hsum : (∑ j, (k j : ℝ)) = (fun j ↦ (π j : ℝ)) ⬝ᵥ x := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ hk j
  have hint : ∃ m : ℤ, (m : ℝ) = (fun j ↦ (π j : ℝ)) ⬝ᵥ x :=
    ⟨∑ j, k j, by push_cast; exact hsum⟩
  obtain ⟨m, hm⟩ := hint
  rw [← hm]
  rcases le_or_gt m η with hle | hgt
  · exact Or.inl (by exact_mod_cast hle)
  · exact Or.inr (by exact_mod_cast Int.add_one_le_of_lt hgt)

/-- If $(\pi, \eta)$ is a valid split disjunction for $X \subseteq P$, then
$\mathrm{conv}(X) \subseteq \mathrm{splitHull}(P, \pi, \eta)$. -/
theorem convexHull_subset_splitHull {P X : Set (n → ℝ)} {π : n → ℝ} {η : ℝ}
    (hXP : X ⊆ P) (hvalid : ValidSplitDisj X π η) :
    convexHull ℝ X ⊆ splitHull P π η := by
  refine convexHull_mono fun x hx ↦ ?_
  rcases hvalid.le_or_ge x hx with hle | hge
  · exact Or.inl ⟨hXP hx, hle⟩
  · exact Or.inr ⟨hXP hx, hge⟩

end SplitDisjunction

/-! ### Cut-generating cone and normalized cut-generating programs (CGP) -/

section CutConeDefs

variable {m n : Type*} [Fintype m]

/-- The left-hand side upper bound $A^\top u_{\mathrm{row}} + u_0 \pi$ from the lower split
branch. -/
@[expose] def disjLhsU (A : Matrix m n ℝ) (π : n → ℝ) (u : m ⊕ Unit → ℝ) : n → ℝ :=
  Aᵀ *ᵥ (fun i ↦ u (Sum.inl i)) + u (Sum.inr ()) • π

/-- The left-hand side upper bound $A^\top v_{\mathrm{row}} - v_0 \pi$ from the upper split
branch. -/
@[expose] def disjLhsV (A : Matrix m n ℝ) (π : n → ℝ) (v : m ⊕ Unit → ℝ) : n → ℝ :=
  Aᵀ *ᵥ (fun i ↦ v (Sum.inl i)) - v (Sum.inr ()) • π

/-- The right-hand side lower bound $b^\top u_{\mathrm{row}} + u_0 \eta$ from the lower split
branch. -/
@[expose] def disjRhsU (b : m → ℝ) (η : ℝ) (u : m ⊕ Unit → ℝ) : ℝ :=
  b ⬝ᵥ (fun i ↦ u (Sum.inl i)) + u (Sum.inr ()) * η

/-- The right-hand side lower bound $b^\top v_{\mathrm{row}} - v_0 (\eta + 1)$ from the upper
split branch. -/
@[expose] def disjRhsV (b : m → ℝ) (η : ℝ) (v : m ⊕ Unit → ℝ) : ℝ :=
  b ⬝ᵥ (fun i ↦ v (Sum.inl i)) - v (Sum.inr ()) * (η + 1)

/-- Coordinate evaluation of `disjLhsU`. -/
@[grind =]
lemma disjLhsU_apply (A : Matrix m n ℝ) (π : n → ℝ) (u : m ⊕ Unit → ℝ) (j : n) :
    disjLhsU A π u j = (Aᵀ *ᵥ (fun i ↦ u (Sum.inl i))) j + u (Sum.inr ()) * π j :=
  rfl

/-- Coordinate evaluation of `disjLhsV`. -/
@[grind =]
lemma disjLhsV_apply (A : Matrix m n ℝ) (π : n → ℝ) (v : m ⊕ Unit → ℝ) (j : n) :
    disjLhsV A π v j = (Aᵀ *ᵥ (fun i ↦ v (Sum.inl i))) j - v (Sum.inr ()) * π j :=
  rfl

/-- Unfolding lemma for `disjRhsU`. -/
@[grind =]
lemma disjRhsU_eq (b : m → ℝ) (η : ℝ) (u : m ⊕ Unit → ℝ) :
    disjRhsU b η u = b ⬝ᵥ (fun i ↦ u (Sum.inl i)) + u (Sum.inr ()) * η :=
  rfl

/-- Unfolding lemma for `disjRhsV`. -/
@[grind =]
lemma disjRhsV_eq (b : m → ℝ) (η : ℝ) (v : m ⊕ Unit → ℝ) :
    disjRhsV b η v = b ⬝ᵥ (fun i ↦ v (Sum.inl i)) - v (Sum.inr ()) * (η + 1) :=
  rfl

/-- At `0`, `disjLhsU A π 0 = 0`. -/
@[simp]
lemma disjLhsU_zero (A : Matrix m n ℝ) (π : n → ℝ) :
    disjLhsU A π 0 = 0 := by
  ext j
  simp [disjLhsU_apply, Matrix.mulVec, dotProduct]

/-- At `0`, `disjLhsV A π 0 = 0`. -/
@[simp]
lemma disjLhsV_zero (A : Matrix m n ℝ) (π : n → ℝ) :
    disjLhsV A π 0 = 0 := by
  ext j
  simp [disjLhsV_apply, Matrix.mulVec, dotProduct]

/-- At `0`, `disjRhsU b η 0 = 0`. -/
@[simp]
lemma disjRhsU_zero (b : m → ℝ) (η : ℝ) :
    disjRhsU b η 0 = 0 := by
  simp [disjRhsU_eq]

/-- At `0`, `disjRhsV b η 0 = 0`. -/
@[simp]
lemma disjRhsV_zero (b : m → ℝ) (η : ℝ) :
    disjRhsV b η 0 = 0 := by
  simp [disjRhsV_eq]

/-- Membership in the homogeneous disjunctive cut cone $\mathcal{C}(A, b, \pi, \eta)$ corresponding
to constraints (4b)–(4e) and (4g) of the cut-generating program without normalization. -/
@[expose] def InCutCone (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ) : Prop :=
  g ≤ disjLhsU A π u ∧
  g ≤ disjLhsV A π v ∧
  disjRhsU b η u ≤ h ∧
  disjRhsV b η v ≤ h ∧
  0 ≤ u ∧
  0 ≤ v

/-- Definitional equality for `InCutCone`. -/
lemma inCutCone_def (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ) :
    InCutCone A b π η g h u v =
      (g ≤ disjLhsU A π u ∧ g ≤ disjLhsV A π v ∧
       disjRhsU b η u ≤ h ∧ disjRhsV b η v ≤ h ∧ 0 ≤ u ∧ 0 ≤ v) :=
  rfl

/-- Unfolding equivalence for `InCutCone`. -/
@[grind =]
lemma inCutCone_iff {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ} :
    InCutCone A b π η g h u v ↔
      g ≤ disjLhsU A π u ∧ g ≤ disjLhsV A π v ∧
      disjRhsU b η u ≤ h ∧ disjRhsV b η v ≤ h ∧ 0 ≤ u ∧ 0 ≤ v :=
  Iff.rfl

/-- The zero quadruple belongs to the disjunctive cut cone. -/
lemma zero_inCutCone (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ) :
    InCutCone A b π η 0 0 0 0 := by
  simp [inCutCone_iff]

/-- Nonnegative scaling preserves membership in the disjunctive cut cone. -/
lemma InCutCone.smul {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcone : InCutCone A b π η g h u v) :
    InCutCone A b π η (t • g) (t * h) (t • u) (t • v) := by
  rcases hcone with ⟨hgu, hgv, hhu, hhv, hu0, hv0⟩
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun i ↦ mul_nonneg ht (hu0 i),
    fun i ↦ mul_nonneg ht (hv0 i)⟩
  · have hstep : t * g j ≤ t * disjLhsU A π u j := mul_le_mul_of_nonneg_left (hgu j) ht
    have heq : disjLhsU A π (t • u) j = t * disjLhsU A π u j := by
      simp only [disjLhsU_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_add,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    rw [Pi.smul_apply, smul_eq_mul, heq]
    exact hstep
  · have hstep : t * g j ≤ t * disjLhsV A π v j := mul_le_mul_of_nonneg_left (hgv j) ht
    have heq : disjLhsV A π (t • v) j = t * disjLhsV A π v j := by
      simp only [disjLhsV_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sub,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    rw [Pi.smul_apply, smul_eq_mul, heq]
    exact hstep
  · have hstep : t * disjRhsU b η u ≤ t * h := mul_le_mul_of_nonneg_left hhu ht
    have heq : disjRhsU b η (t • u) = t * disjRhsU b η u := by
      simp only [disjRhsU, Pi.smul_apply, smul_eq_mul, dotProduct, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    rw [heq]
    exact hstep
  · have hstep : t * disjRhsV b η v ≤ t * h := mul_le_mul_of_nonneg_left hhv ht
    have heq : disjRhsV b η (t • v) = t * disjRhsV b η v := by
      simp only [disjRhsV, Pi.smul_apply, smul_eq_mul, dotProduct, mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · ring
    rw [heq]
    exact hstep

/-- Addition preserves membership in the disjunctive cut cone. -/
lemma InCutCone.add {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {g₁ g₂ : n → ℝ} {h₁ h₂ : ℝ} {u₁ u₂ v₁ v₂ : m ⊕ Unit → ℝ}
    (hc₁ : InCutCone A b π η g₁ h₁ u₁ v₁) (hc₂ : InCutCone A b π η g₂ h₂ u₂ v₂) :
    InCutCone A b π η (g₁ + g₂) (h₁ + h₂) (u₁ + u₂) (v₁ + v₂) := by
  rcases hc₁ with ⟨hgu₁, hgv₁, hhu₁, hhv₁, hu₁, hv₁⟩
  rcases hc₂ with ⟨hgu₂, hgv₂, hhu₂, hhv₂, hu₂, hv₂⟩
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun i ↦ add_nonneg (hu₁ i) (hu₂ i),
    fun i ↦ add_nonneg (hv₁ i) (hv₂ i)⟩
  · have heq : disjLhsU A π (u₁ + u₂) j = disjLhsU A π u₁ j + disjLhsU A π u₂ j := by
      simp only [disjLhsU_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, add_mul,
        Finset.sum_add_distrib]
      ring
    rw [Pi.add_apply, heq]
    exact add_le_add (hgu₁ j) (hgu₂ j)
  · have heq : disjLhsV A π (v₁ + v₂) j = disjLhsV A π v₁ j + disjLhsV A π v₂ j := by
      simp only [disjLhsV_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, add_mul,
        Finset.sum_add_distrib]
      ring
    rw [Pi.add_apply, heq]
    exact add_le_add (hgv₁ j) (hgv₂ j)
  · have heq : disjRhsU b η (u₁ + u₂) = disjRhsU b η u₁ + disjRhsU b η u₂ := by
      simp only [disjRhsU, Pi.add_apply, dotProduct, mul_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [heq]
    exact add_le_add hhu₁ hhu₂
  · have heq : disjRhsV b η (v₁ + v₂) = disjRhsV b η v₁ + disjRhsV b η v₂ := by
      simp only [disjRhsV, Pi.add_apply, dotProduct, mul_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [heq]
    exact add_le_add hhv₁ hhv₂

/-- The disjunctive cut cone is convex. -/
theorem convex_cutCone (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ) :
    Convex ℝ {q : (n → ℝ) × ℝ × (m ⊕ Unit → ℝ) × (m ⊕ Unit → ℝ) |
      InCutCone A b π η q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  intro q₁ hq₁ q₂ hq₂ a b₀ ha hb _
  exact (hq₁.smul ha).add (hq₂.smul hb)

/-- Feasibility in the $\ell_p$-normalized cut-generating program $\mathrm{CGP}(A, b, \pi, \eta,
D, p)$: membership in the disjunctive cut cone together with $\|D \begin{bmatrix} u \\ v
\end{bmatrix}\|_p \le 1$. -/
@[expose]
def IsCgpFeasible {d : Type*} [Fintype d] (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) (p : ℝ≥0∞)
    (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ) : Prop :=
  InCutCone A b π η g h u v ∧
  ‖(WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim u v)‖ ≤ 1

/-- Definitional equality for `IsCgpFeasible`. -/
lemma isCgpFeasible_def {d : Type*} [Fintype d] (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ)
    (η : ℝ) (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) (p : ℝ≥0∞)
    (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ) :
    IsCgpFeasible A b π η D p g h u v =
      (InCutCone A b π η g h u v ∧
       ‖(WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim u v)‖ ≤ 1) :=
  rfl

/-- Unfolding equivalence for `IsCgpFeasible`. -/
@[grind =]
lemma isCgpFeasible_iff {d : Type*} [Fintype d] {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ}
    {η : ℝ} {D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ} {p : ℝ≥0∞}
    {g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ} :
    IsCgpFeasible A b π η D p g h u v ↔
      InCutCone A b π η g h u v ∧
      ‖(WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim u v)‖ ≤ 1 :=
  Iff.rfl

/-- The feasible set of the $\ell_p$-normalized cut-generating program, viewed as a subset of
the product vector space $(n \to \mathbb{R}) \times \mathbb{R} \times ((m \oplus 1) \to \mathbb{R})
\times ((m \oplus 1) \to \mathbb{R})$. -/
@[expose]
def cgpFeasibleSet {d : Type*} [Fintype d] (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) (p : ℝ≥0∞) :
    Set ((n → ℝ) × ℝ × (m ⊕ Unit → ℝ) × (m ⊕ Unit → ℝ)) :=
  {q | IsCgpFeasible A b π η D p q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- Definitional equality for `cgpFeasibleSet`. -/
lemma cgpFeasibleSet_def {d : Type*} [Fintype d] (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ)
    (η : ℝ) (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) (p : ℝ≥0∞) :
    cgpFeasibleSet A b π η D p = {q | IsCgpFeasible A b π η D p q.1 q.2.1 q.2.2.1 q.2.2.2} :=
  rfl

/-- Membership characterization for `cgpFeasibleSet`. -/
@[simp, grind =]
lemma mem_cgpFeasibleSet_iff {d : Type*} [Fintype d] {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ}
    {η : ℝ} {D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ} {p : ℝ≥0∞}
    {q : (n → ℝ) × ℝ × (m ⊕ Unit → ℝ) × (m ⊕ Unit → ℝ)} :
    q ∈ cgpFeasibleSet A b π η D p ↔ IsCgpFeasible A b π η D p q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  Iff.rfl

/-- The zero quadruple is always feasible in the $\ell_p$-normalized cut-generating program
for every $p \ge 1$. -/
lemma zero_isCgpFeasible {d : Type*} [Fintype d] (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ)
    (η : ℝ) (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsCgpFeasible A b π η D p 0 0 0 0 := by
  refine ⟨zero_inCutCone A b π η, ?_⟩
  have hsum : Sum.elim (0 : m ⊕ Unit → ℝ) (0 : m ⊕ Unit → ℝ) = 0 := by
    ext x
    cases x <;> rfl
  simp [hsum]

/-- For every matrix $D$ and every $p \in [1, \infty]$, the feasible set of the $\ell_p$-normalized
cut-generating program is convex. -/
theorem convex_cgpFeasibleSet {d : Type*} [Fintype d] (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ)
    (η : ℝ) (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Convex ℝ (cgpFeasibleSet A b π η D p) := by
  intro q₁ hq₁ q₂ hq₂ a b₀ ha hb hab
  refine ⟨(hq₁.1.smul ha).add (hq₂.1.smul hb), ?_⟩
  have hlin :
      Sum.elim (a • q₁ + b₀ • q₂).2.2.1 (a • q₁ + b₀ • q₂).2.2.2 =
        a • Sum.elim q₁.2.2.1 q₁.2.2.2 + b₀ • Sum.elim q₂.2.2.1 q₂.2.2.2 := by
    ext x
    cases x <;> rfl
  have hmv :
      D *ᵥ Sum.elim (a • q₁ + b₀ • q₂).2.2.1 (a • q₁ + b₀ • q₂).2.2.2 =
        a • (D *ᵥ Sum.elim q₁.2.2.1 q₁.2.2.2) + b₀ • (D *ᵥ Sum.elim q₂.2.2.1 q₂.2.2.2) := by
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have heq :
      (WithLp.equiv p (d → ℝ)).symm
          (D *ᵥ Sum.elim (a • q₁ + b₀ • q₂).2.2.1 (a • q₁ + b₀ • q₂).2.2.2) =
        a • (WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₁.2.2.1 q₁.2.2.2) +
          b₀ • (WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₂.2.2.1 q₂.2.2.2) := by
    rw [hmv]
    rfl
  rw [heq]
  calc
    ‖a • (WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₁.2.2.1 q₁.2.2.2) +
        b₀ • (WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₂.2.2.1 q₂.2.2.2)‖
      ≤ ‖a • (WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₁.2.2.1 q₁.2.2.2)‖ +
          ‖b₀ • (WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₂.2.2.1 q₂.2.2.2)‖ :=
        norm_add_le _ _
    _ = a * ‖(WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₁.2.2.1 q₁.2.2.2)‖ +
          b₀ * ‖(WithLp.equiv p (d → ℝ)).symm (D *ᵥ Sum.elim q₂.2.2.1 q₂.2.2.2)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b₀ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb)
    _ = 1 := by linarith

/-- The trivial normalization matrix $D_{\mathrm{triv}}$ on $(m \oplus 1) \oplus (m \oplus 1)$:
all entries are $0$ except the two diagonal entries corresponding to the disjunction multipliers
$u_0$ (`Sum.inl (Sum.inr ())`) and $v_0$ (`Sum.inr (Sum.inr ())`), which equal $1$. -/
@[expose] def trivialNormMatrix (m : Type*) :
    Matrix ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (Sum.inr ()), Sum.inl (Sum.inr ()) => 1
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => 1
    | _, _ => 0

/-- Action of `trivialNormMatrix m` on `Sum.elim u v`. -/
lemma trivialNormMatrix_mulVec (u v : m ⊕ Unit → ℝ) :
    trivialNormMatrix m *ᵥ Sum.elim u v = fun r ↦
      match r with
      | Sum.inl (Sum.inr ()) => u (Sum.inr ())
      | Sum.inr (Sum.inr ()) => v (Sum.inr ())
      | _ => 0 := by
  ext r
  cases r with
  | inl r₁ =>
    cases r₁ with
    | inl i => simp [trivialNormMatrix, Matrix.mulVec, dotProduct]
    | inr x =>
      cases x
      simp [trivialNormMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr r₂ =>
    cases r₂ with
    | inl i => simp [trivialNormMatrix, Matrix.mulVec, dotProduct]
    | inr x =>
      cases x
      simp [trivialNormMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Under the trivial normalization matrix, the $\ell_1$ norm of $D_{\mathrm{triv}} (u, v)$ is
$|u_0| + |v_0|$. -/
theorem norm_trivialNormMatrix_mulVec_one (u v : m ⊕ Unit → ℝ) :
    ‖(WithLp.equiv (1 : ℝ≥0∞) _).symm (trivialNormMatrix m *ᵥ Sum.elim u v)‖ =
      |u (Sum.inr ())| + |v (Sum.inr ())| := by
  rw [PiLp.norm_eq_of_L1, trivialNormMatrix_mulVec]
  simp [Fintype.sum_sum_type]

/-- For nonnegative multipliers $u, v \ge 0$, trivial $\ell_1$ normalization is equivalent to
$u_0 + v_0 \le 1$. -/
theorem isCgpFeasible_trivial_one_iff {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ} :
    IsCgpFeasible A b π η (trivialNormMatrix m) 1 g h u v ↔
      InCutCone A b π η g h u v ∧ u (Sum.inr ()) + v (Sum.inr ()) ≤ 1 := by
  rw [isCgpFeasible_iff, norm_trivialNormMatrix_mulVec_one]
  refine and_congr_right fun hcone ↦ ?_
  rw [abs_of_nonneg (hcone.2.2.2.2.1 (Sum.inr ())), abs_of_nonneg (hcone.2.2.2.2.2 (Sum.inr ()))]

/-- The tightest cut coefficient vector
$g^\star_j(u, v) = \min((A^\top u_{\mathrm{row}} + u_0 \pi)_j,\;
(A^\top v_{\mathrm{row}} - v_0 \pi)_j)$ for fixed multipliers $(u, v)$. -/
@[expose] def cgpOptimalCut (A : Matrix m n ℝ) (π : n → ℝ) (u v : m ⊕ Unit → ℝ) : n → ℝ :=
  fun j ↦ min (disjLhsU A π u j) (disjLhsV A π v j)

/-- The tightest cut right-hand side $h^\star(u, v) = \max(b^\top u_{\mathrm{row}} + u_0 \eta,\;
b^\top v_{\mathrm{row}} - v_0 (\eta + 1))$ for fixed multipliers $(u, v)$. -/
@[expose] def cgpOptimalRhs (b : m → ℝ) (η : ℝ) (u v : m ⊕ Unit → ℝ) : ℝ :=
  max (disjRhsU b η u) (disjRhsV b η v)

/-- Coordinate evaluation of `cgpOptimalCut`. -/
@[grind =]
lemma cgpOptimalCut_apply (A : Matrix m n ℝ) (π : n → ℝ) (u v : m ⊕ Unit → ℝ) (j : n) :
    cgpOptimalCut A π u v j = min (disjLhsU A π u j) (disjLhsV A π v j) :=
  rfl

/-- Definitional equality for `cgpOptimalRhs`. -/
lemma cgpOptimalRhs_def (b : m → ℝ) (η : ℝ) (u v : m ⊕ Unit → ℝ) :
    cgpOptimalRhs b η u v = max (disjRhsU b η u) (disjRhsV b η v) :=
  rfl

/-- For any nonnegative multipliers `u, v ≥ 0`, `(cgpOptimalCut A π u v, cgpOptimalRhs b η u v,
u, v)` lies in the disjunctive cut cone. -/
theorem cgpOptimal_inCutCone (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    {u v : m ⊕ Unit → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    InCutCone A b π η (cgpOptimalCut A π u v) (cgpOptimalRhs b η u v) u v :=
  ⟨fun _ ↦ min_le_left _ _, fun _ ↦ min_le_right _ _,
    le_max_left _ _, le_max_right _ _, hu, hv⟩

end CutConeDefs

section CutConeTheorems

variable {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]

/-- **Soundness of the disjunctive cut cone.** Every quadruple `(g, h, u, v)` in the disjunctive
cut cone defines a valid linear inequality $g^\top x \le h$ for the split disjunction hull
$\mathrm{SplitHull}(\tilde{X}(A, b), \pi, \eta)$. -/
theorem InCutCone.validHalfspaceIneq_splitHull {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ}
    (hcone : InCutCone A b π η g h u v) :
    ValidHalfspaceIneq (splitHull (relaxRegion A b) π η) g h := by
  rw [splitHull_def, validHalfspaceIneq_convexHull_iff]
  rcases hcone with ⟨hgu, hgv, hhu, hhv, hu0, hv0⟩
  refine ⟨fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨hAx, hx0⟩, hπle⟩ | ⟨⟨hAx, hx0⟩, hπge⟩
  · have h1 : g ⬝ᵥ x ≤ disjLhsU A π u ⬝ᵥ x :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hgu j) (hx0 j)
    have h2 : disjLhsU A π u ⬝ᵥ x =
        (fun i ↦ u (Sum.inl i)) ⬝ᵥ (A *ᵥ x) + u (Sum.inr ()) * (π ⬝ᵥ x) := by
      simp only [disjLhsU, add_dotProduct, smul_dotProduct, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (fun i ↦ u (Sum.inl i)) ⬝ᵥ (A *ᵥ x) ≤ b ⬝ᵥ (fun i ↦ u (Sum.inl i)) := by
      rw [dotProduct_comm b]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAx i) (hu0 (Sum.inl i))
    have h4 : u (Sum.inr ()) * (π ⬝ᵥ x) ≤ u (Sum.inr ()) * η :=
      mul_le_mul_of_nonneg_left hπle (hu0 (Sum.inr ()))
    have hhu' : b ⬝ᵥ (fun i ↦ u (Sum.inl i)) + u (Sum.inr ()) * η ≤ h := hhu
    linarith [h1, h2, h3, h4, hhu']
  · have h1 : g ⬝ᵥ x ≤ disjLhsV A π v ⬝ᵥ x :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hgv j) (hx0 j)
    have h2 : disjLhsV A π v ⬝ᵥ x =
        (fun i ↦ v (Sum.inl i)) ⬝ᵥ (A *ᵥ x) - v (Sum.inr ()) * (π ⬝ᵥ x) := by
      simp only [disjLhsV, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (fun i ↦ v (Sum.inl i)) ⬝ᵥ (A *ᵥ x) ≤ b ⬝ᵥ (fun i ↦ v (Sum.inl i)) := by
      rw [dotProduct_comm b]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hAx i) (hv0 (Sum.inl i))
    have h4 : v (Sum.inr ()) * (η + 1) ≤ v (Sum.inr ()) * (π ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_left hπge (hv0 (Sum.inr ()))
    have hhv' : b ⬝ᵥ (fun i ↦ v (Sum.inl i)) - v (Sum.inr ()) * (η + 1) ≤ h := hhv
    linarith [h1, h2, h3, h4, hhv']

/-- Every quadruple in the disjunctive cut cone defines a valid inequality for $\mathrm{conv}(X)$
whenever $(\pi, \eta)$ is a valid split disjunction for $X \subseteq \tilde{X}(A, b)$. -/
theorem InCutCone.validHalfspaceIneq_convexHull {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {X : Set (n → ℝ)} (hX : X ⊆ relaxRegion A b) (hsplit : ValidSplitDisj X π η)
    {g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ}
    (hcone : InCutCone A b π η g h u v) :
    ValidHalfspaceIneq (convexHull ℝ X) g h :=
  hcone.validHalfspaceIneq_splitHull.mono (convexHull_subset_splitHull hX hsplit)

/-- Every quadruple in the disjunctive cut cone with positive separation objective
$g^\top \bar{x} - h > 0$ defines a cutting plane separating $\bar{x}$ from $\mathrm{conv}(X)$. -/
theorem InCutCone.isCut_convexHull {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {X : Set (n → ℝ)} (hX : X ⊆ relaxRegion A b) (hsplit : ValidSplitDisj X π η)
    {xbar g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ}
    (hcone : InCutCone A b π η g h u v) (hpos : 0 < g ⬝ᵥ xbar - h) :
    IsCut (convexHull ℝ X) xbar g h :=
  ⟨hcone.validHalfspaceIneq_convexHull hX hsplit, sub_pos.mp hpos⟩

/-- Without a normalization constraint, if any point in the disjunctive cut cone has positive
violation $g^\top \bar{x} - h > 0$, then the separation objective is unbounded above on the cone. -/
theorem exists_inCutCone_obj_gt {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {xbar g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ}
    (hcone : InCutCone A b π η g h u v) (hpos : 0 < g ⬝ᵥ xbar - h) (M : ℝ) :
    ∃ g' h' u' v', InCutCone A b π η g' h' u' v' ∧ M < g' ⬝ᵥ xbar - h' := by
  let t : ℝ := max 1 ((M + 1) / (g ⬝ᵥ xbar - h))
  have ht0 : 0 ≤ t := le_trans zero_le_one (le_max_left _ _)
  have htM : (M + 1) / (g ⬝ᵥ xbar - h) ≤ t := le_max_right _ _
  refine ⟨t • g, t * h, t • u, t • v, hcone.smul ht0, ?_⟩
  rw [smul_dotProduct, smul_eq_mul, ← mul_sub]
  have hmul : M + 1 ≤ t * (g ⬝ᵥ xbar - h) := by
    calc
      M + 1 = (M + 1) / (g ⬝ᵥ xbar - h) * (g ⬝ᵥ xbar - h) :=
        (div_mul_cancel₀ _ hpos.ne').symm
      _ ≤ t * (g ⬝ᵥ xbar - h) := mul_le_mul_of_nonneg_right htM hpos.le
  linarith

/-- Optimality of `(g, h, u, v)` for the $\ell_p$-normalized cut-generating program separating
`xbar`: feasibility together with maximizing $g^\top \bar{x} - h$ over all CGP-feasible points. -/
@[expose] def IsCgpOptimal (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) (p : ℝ≥0∞) (xbar : n → ℝ)
    (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ) : Prop :=
  IsCgpFeasible A b π η D p g h u v ∧
  ∀ g' h' u' v', IsCgpFeasible A b π η D p g' h' u' v' →
    g' ⬝ᵥ xbar - h' ≤ g ⬝ᵥ xbar - h

/-- Definitional equality for `IsCgpOptimal`. -/
lemma isCgpOptimal_def (A : Matrix m n ℝ) (b : m → ℝ) (π : n → ℝ) (η : ℝ)
    (D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ) (p : ℝ≥0∞) (xbar : n → ℝ)
    (g : n → ℝ) (h : ℝ) (u v : m ⊕ Unit → ℝ) :
    IsCgpOptimal A b π η D p xbar g h u v =
      (IsCgpFeasible A b π η D p g h u v ∧
       ∀ g' h' u' v', IsCgpFeasible A b π η D p g' h' u' v' →
         g' ⬝ᵥ xbar - h' ≤ g ⬝ᵥ xbar - h) :=
  rfl

/-- Unfolding equivalence for `IsCgpOptimal`. -/
@[grind =]
lemma isCgpOptimal_iff {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {D : Matrix d ((m ⊕ Unit) ⊕ (m ⊕ Unit)) ℝ} {p : ℝ≥0∞} {xbar : n → ℝ}
    {g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ} :
    IsCgpOptimal A b π η D p xbar g h u v ↔
      IsCgpFeasible A b π η D p g h u v ∧
      ∀ g' h' u' v', IsCgpFeasible A b π η D p g' h' u' v' →
        g' ⬝ᵥ xbar - h' ≤ g ⬝ᵥ xbar - h :=
  Iff.rfl

/-- For any `xbar ≥ 0` and any `(g, h, u, v)` in the disjunctive cut cone, eliminating `(g, h)`
to `(cgpOptimalCut, cgpOptimalRhs)` never decreases the separation objective
$g^\top \bar{x} - h$. -/
theorem InCutCone.obj_le_optimal {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {xbar g : n → ℝ} {h : ℝ} {u v : m ⊕ Unit → ℝ}
    (hxbar : 0 ≤ xbar) (hcone : InCutCone A b π η g h u v) :
    g ⬝ᵥ xbar - h ≤ cgpOptimalCut A π u v ⬝ᵥ xbar - cgpOptimalRhs b η u v := by
  have hg : g ⬝ᵥ xbar ≤ cgpOptimalCut A π u v ⬝ᵥ xbar :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (le_min (hcone.1 j) (hcone.2.1 j)) (hxbar j)
  have hh : cgpOptimalRhs b η u v ≤ h :=
    max_le hcone.2.2.1 hcone.2.2.2.1
  linarith

/-- The exact reduced CGP objective `(cgpOptimalCut A π u v) ⬝ᵥ xbar - cgpOptimalRhs b η u v` is
bounded above by the four-term minimum
$\min((q_1 + q_3)^\top u,\, (q_2 + q_4)^\top v,\,
q_1^\top u + q_4^\top v,\, q_2^\top v + q_3^\top u)$,
where $q_1^\top u = (A^\top u_{\mathrm{row}} + u_0 \pi)^\top \bar{x}$,
$q_2^\top v = (A^\top v_{\mathrm{row}} - v_0 \pi)^\top \bar{x}$,
$q_3^\top u = -(b^\top u_{\mathrm{row}} + u_0 \eta)$, and
$q_4^\top v = -(b^\top v_{\mathrm{row}} - v_0(\eta + 1))$. -/
theorem cgpOptimal_obj_le_four_min {A : Matrix m n ℝ} {b : m → ℝ} {π : n → ℝ} {η : ℝ}
    {xbar : n → ℝ} (hxbar : 0 ≤ xbar) (u v : m ⊕ Unit → ℝ) :
    cgpOptimalCut A π u v ⬝ᵥ xbar - cgpOptimalRhs b η u v ≤
      min (min (disjLhsU A π u ⬝ᵥ xbar - disjRhsU b η u)
               (disjLhsV A π v ⬝ᵥ xbar - disjRhsV b η v))
          (min (disjLhsU A π u ⬝ᵥ xbar - disjRhsV b η v)
               (disjLhsV A π v ⬝ᵥ xbar - disjRhsU b η u)) := by
  have hgu : cgpOptimalCut A π u v ⬝ᵥ xbar ≤ disjLhsU A π u ⬝ᵥ xbar :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (hxbar j)
  have hgv : cgpOptimalCut A π u v ⬝ᵥ xbar ≤ disjLhsV A π v ⬝ᵥ xbar :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) (hxbar j)
  have hhu : disjRhsU b η u ≤ cgpOptimalRhs b η u v := le_max_left _ _
  have hhv : disjRhsV b η v ≤ cgpOptimalRhs b η u v := le_max_right _ _
  exact le_min (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))

end CutConeTheorems

end PaperLib.Optimization.SplitCuts
