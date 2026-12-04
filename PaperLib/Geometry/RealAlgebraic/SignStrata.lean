module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Connected.Basic
public import TauCeti.Algebra.MvPolynomial.Monad

import PaperLib.NumericalAnalysis.NeuralNetwork.SignPattern
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components

/-!
# Real Polynomial Sign Strata, Connected-Component Cells, and Ternary Sign-Pattern Bounds

This module develops (under standard Lean axioms) the topological cell decomposition of
Euclidean spaces induced by real multivariate polynomial arrangements
`P : ι → MvPolynomial σ ℝ`:

1. **Sign strata and connected-component cells**:
   - `MvPolynomial.signStratum P s`: the semialgebraic stratum where each `P i` has prescribed
     ternary sign `s i : SignType`.
   - `MvPolynomial.signVector P x`: the ternary sign vector `i ↦ SignType.sign (eval x (P i))`.
   - `MvPolynomial.signCell P x`: the connected component of `x` within its sign stratum
     `signStratum P (signVector P x)`.
   - `MvPolynomial.signCells P`: the set of all sign cells partitioning `σ → ℝ` into pairwise
     disjoint connected sets (`MvPolynomial.signCells_pairwiseDisjoint`,
     `MvPolynomial.sUnion_signCells_eq_univ`), which is finite whenever `σ` and `ι` are finite
     (`MvPolynomial.finite_signCells`).
   - When every `P i` has total degree at most `1`, each sign stratum is convex
     (`MvPolynomial.isConvex_signStratum_of_totalDegree_le_one`) and equals its sign cells
     (`MvPolynomial.signCell_eq_signStratum_of_totalDegree_le_one`).

2. **Reindexing, overlay, and polynomial substitution (`bind₁`)**:
   - `MvPolynomial.signCell_comp_subset`, `MvPolynomial.signCell_sumElim_subset_left`,
     `MvPolynomial.signCell_sumElim_subset_right`: cell refinement under reindexing and
     superposition.
   - `MvPolynomial.totalDegree_bind₁_le` (re-exported from `TauCeti.Algebra.MvPolynomial.Monad`):
     degree multiplicativity under `bind₁`.
   - `MvPolynomial.image_signCell_bind₁_subset`: continuity and connectedness carry cells of the
     substituted family `i ↦ bind₁ Q (P i)` into cells of `P`.

3. **Real ternary sign-pattern bounds**:
   - `MvPolynomial.ternarySignPatterns` and `MvPolynomial.ternarySignPatternsOn`: realized ternary
     sign vectors over `Fin k → ℝ` (or a subset `S`), bounded in cardinality by
     `(4 * m * d + 3) ^ k` (`MvPolynomial.card_ternarySignPatterns_le`,
     `MvPolynomial.card_ternarySignPatternsOn_le`) via interleaving `P i` and `-P i` and
     applying the Milnor–Thom / Warren strict sign-pattern theorem.

4. **Concrete witnesses**:
   - `MvPolynomial.signCells_coord_fin_one`, `MvPolynomial.card_ternarySignPatterns_coord_one`,
     and `MvPolynomial.card_ternarySignPatterns_coord_two`.

## Main declarations

- `MvPolynomial.signStratum`, `MvPolynomial.signStratum_def`, `MvPolynomial.mem_signStratum_iff`
- `MvPolynomial.signVector`, `MvPolynomial.signVector_def`, `MvPolynomial.signVector_apply`,
  `MvPolynomial.mem_signStratum_signVector`
- `MvPolynomial.signCell`, `MvPolynomial.signCell_def`, `MvPolynomial.signCells`,
  `MvPolynomial.signCells_def`, `MvPolynomial.mem_signCells_iff`
- `MvPolynomial.mem_signCell_self`, `MvPolynomial.signCell_subset_signStratum`,
  `MvPolynomial.isConnected_signCell`, `MvPolynomial.signVector_eq_of_mem_signCell`,
  `MvPolynomial.eval_eq_zero_iff_of_mem_signCell`, `MvPolynomial.eval_pos_iff_of_mem_signCell`,
  `MvPolynomial.eval_le_iff_of_mem_signCell`, `MvPolynomial.eval_lt_iff_of_mem_signCell`,
  `MvPolynomial.signCell_eq_of_mem`, `MvPolynomial.disjoint_or_eq_of_mem_signCells`,
  `MvPolynomial.signCells_pairwiseDisjoint`, `MvPolynomial.sUnion_signCells_eq_univ`,
  `MvPolynomial.finite_signCells`
- `MvPolynomial.isConvex_signStratum_of_totalDegree_le_one`,
  `MvPolynomial.signCell_eq_signStratum_of_totalDegree_le_one`
- `MvPolynomial.signCell_comp_subset`, `MvPolynomial.signCell_sumElim_subset_left`,
  `MvPolynomial.signCell_sumElim_subset_right`, `MvPolynomial.totalDegree_bind₁_le`,
  `MvPolynomial.image_signCell_bind₁_subset`
- `MvPolynomial.ternarySignPatterns`, `MvPolynomial.ternarySignPatterns_def`,
  `MvPolynomial.mem_ternarySignPatterns_iff`, `MvPolynomial.ternarySignPatternsOn`,
  `MvPolynomial.ternarySignPatternsOn_def`, `MvPolynomial.mem_ternarySignPatternsOn_iff`,
  `MvPolynomial.card_ternarySignPatternsOn_le_card_ternarySignPatterns`,
  `MvPolynomial.card_ternarySignPatterns_le`, `MvPolynomial.card_ternarySignPatternsOn_le`
- `MvPolynomial.signCells_coord_fin_one`, `MvPolynomial.card_ternarySignPatterns_coord_one`,
  `MvPolynomial.card_ternarySignPatterns_coord_two`
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Real Polynomial Sign Strata and Connected-Component Cells -/

section SignStrata

variable {σ ι : Type*}

/-- The real sign stratum of a polynomial family `P : ι → MvPolynomial σ ℝ` corresponding to a
ternary sign vector `s : ι → SignType`. -/
noncomputable def signStratum (P : ι → MvPolynomial σ ℝ) (s : ι → SignType) : Set (σ → ℝ) :=
  {x | ∀ i, SignType.sign (eval x (P i)) = s i}

/-- Definitional expansion of `MvPolynomial.signStratum`. -/
theorem signStratum_def (P : ι → MvPolynomial σ ℝ) (s : ι → SignType) :
    signStratum P s = {x | ∀ i, SignType.sign (eval x (P i)) = s i} := rfl

/-- Membership characterization for `MvPolynomial.signStratum`. -/
@[simp, grind =]
theorem mem_signStratum_iff (P : ι → MvPolynomial σ ℝ) (s : ι → SignType) (x : σ → ℝ) :
    x ∈ signStratum P s ↔ ∀ i, SignType.sign (eval x (P i)) = s i := Iff.rfl

/-- The ternary sign vector of `x : σ → ℝ` with respect to a polynomial family
`P : ι → MvPolynomial σ ℝ`. -/
noncomputable def signVector (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) : ι → SignType :=
  fun i ↦ SignType.sign (eval x (P i))

/-- Definitional expansion of `MvPolynomial.signVector`. -/
theorem signVector_def (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    signVector P x = fun i ↦ SignType.sign (eval x (P i)) := rfl

/-- Coordinate evaluation of `MvPolynomial.signVector`. -/
@[simp, grind =]
theorem signVector_apply (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) (i : ι) :
    signVector P x i = SignType.sign (eval x (P i)) := rfl

/-- Every point `x` belongs to the sign stratum determined by `signVector P x`. -/
theorem mem_signStratum_signVector (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    x ∈ signStratum P (signVector P x) :=
  fun _ ↦ rfl

/-- The sign cell of `x : σ → ℝ` with respect to `P`, defined as the connected component of `x`
inside its sign stratum `signStratum P (signVector P x)`. -/
noncomputable def signCell (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) : Set (σ → ℝ) :=
  connectedComponentIn (signStratum P (signVector P x)) x

/-- Definitional expansion of `MvPolynomial.signCell`. -/
theorem signCell_def (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    signCell P x = connectedComponentIn (signStratum P (signVector P x)) x := rfl

/-- The collection of all sign cells of a real polynomial family `P`. -/
noncomputable def signCells (P : ι → MvPolynomial σ ℝ) : Set (Set (σ → ℝ)) :=
  Set.range (signCell P)

/-- Definitional expansion of `MvPolynomial.signCells`. -/
theorem signCells_def (P : ι → MvPolynomial σ ℝ) :
    signCells P = Set.range (signCell P) := rfl

/-- Membership characterization for `MvPolynomial.signCells`. -/
@[simp, grind =]
theorem mem_signCells_iff (P : ι → MvPolynomial σ ℝ) (C : Set (σ → ℝ)) :
    C ∈ signCells P ↔ ∃ x, signCell P x = C := Iff.rfl

/-- Every point lies in its own sign cell. -/
theorem mem_signCell_self (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) : x ∈ signCell P x :=
  mem_connectedComponentIn (mem_signStratum_signVector P x)

/-- Every sign cell is contained in the sign stratum of its base point. -/
theorem signCell_subset_signStratum (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    signCell P x ⊆ signStratum P (signVector P x) :=
  connectedComponentIn_subset _ x

/-- Every sign cell is connected. -/
theorem isConnected_signCell (P : ι → MvPolynomial σ ℝ) (x : σ → ℝ) :
    IsConnected (signCell P x) :=
  isConnected_connectedComponentIn_iff.mpr (mem_signStratum_signVector P x)

/-- All points in the same sign cell share the same ternary sign vector. -/
theorem signVector_eq_of_mem_signCell {P : ι → MvPolynomial σ ℝ} {x y : σ → ℝ}
    (hy : y ∈ signCell P x) : signVector P y = signVector P x :=
  funext fun i ↦ signCell_subset_signStratum P x hy i

/-- Polynomial vanishing is constant across a sign cell. -/
theorem eval_eq_zero_iff_of_mem_signCell {P : ι → MvPolynomial σ ℝ} {x y : σ → ℝ}
    (hy : y ∈ signCell P x) (i : ι) : eval y (P i) = 0 ↔ eval x (P i) = 0 := by
  have hi : SignType.sign (eval y (P i)) = SignType.sign (eval x (P i)) :=
    congrFun (signVector_eq_of_mem_signCell hy) i
  rw [← sign_eq_zero_iff (α := ℝ), hi, sign_eq_zero_iff]

/-- Strict polynomial positivity is constant across a sign cell. -/
theorem eval_pos_iff_of_mem_signCell {P : ι → MvPolynomial σ ℝ} {x y : σ → ℝ}
    (hy : y ∈ signCell P x) (i : ι) : 0 < eval y (P i) ↔ 0 < eval x (P i) := by
  have hi : SignType.sign (eval y (P i)) = SignType.sign (eval x (P i)) :=
    congrFun (signVector_eq_of_mem_signCell hy) i
  rw [← sign_eq_one_iff (α := ℝ), hi, sign_eq_one_iff]

/-- Nonpositivity of a polynomial is constant across a sign cell. -/
theorem eval_le_iff_of_mem_signCell {P : ι → MvPolynomial σ ℝ} {x y : σ → ℝ}
    (hy : y ∈ signCell P x) (i : ι) : eval y (P i) ≤ 0 ↔ eval x (P i) ≤ 0 := by
  have hi : SignType.sign (eval y (P i)) = SignType.sign (eval x (P i)) :=
    congrFun (signVector_eq_of_mem_signCell hy) i
  rw [← sign_nonpos_iff (α := ℝ), hi, sign_nonpos_iff]

/-- Strict polynomial negativity is constant across a sign cell. -/
theorem eval_lt_iff_of_mem_signCell {P : ι → MvPolynomial σ ℝ} {x y : σ → ℝ}
    (hy : y ∈ signCell P x) (i : ι) : eval y (P i) < 0 ↔ eval x (P i) < 0 := by
  have hi : SignType.sign (eval y (P i)) = SignType.sign (eval x (P i)) :=
    congrFun (signVector_eq_of_mem_signCell hy) i
  rw [← sign_eq_neg_one_iff (α := ℝ), hi, sign_eq_neg_one_iff]

/-- Nonnegativity of a polynomial is constant across a sign cell. -/
theorem eval_nonneg_iff_of_mem_signCell {P : ι → MvPolynomial σ ℝ} {x y : σ → ℝ}
    (hy : y ∈ signCell P x) (i : ι) : 0 ≤ eval y (P i) ↔ 0 ≤ eval x (P i) := by
  have hi : SignType.sign (eval y (P i)) = SignType.sign (eval x (P i)) :=
    congrFun (signVector_eq_of_mem_signCell hy) i
  rw [← sign_nonneg_iff (α := ℝ), hi, sign_nonneg_iff]

/-- Two points with one lying in the sign cell of the other determine the same sign cell. -/
theorem signCell_eq_of_mem {P : ι → MvPolynomial σ ℝ} {x y : σ → ℝ}
    (hy : y ∈ signCell P x) : signCell P y = signCell P x := by
  rw [signCell_def, signCell_def, signVector_eq_of_mem_signCell hy]
  exact (connectedComponentIn_eq hy).symm

/-- Any two sign cells of `P` are either disjoint or equal. -/
theorem disjoint_or_eq_of_mem_signCells {P : ι → MvPolynomial σ ℝ} {C₁ C₂ : Set (σ → ℝ)}
    (h₁ : C₁ ∈ signCells P) (h₂ : C₂ ∈ signCells P) : Disjoint C₁ C₂ ∨ C₁ = C₂ := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  by_cases hdisj : Disjoint (signCell P x) (signCell P y)
  · exact Or.inl hdisj
  · obtain ⟨z, hzx, hzy⟩ := Set.not_disjoint_iff.mp hdisj
    exact Or.inr ((signCell_eq_of_mem hzx).symm.trans (signCell_eq_of_mem hzy))

/-- The sign cells of `P` are pairwise disjoint. -/
theorem signCells_pairwiseDisjoint (P : ι → MvPolynomial σ ℝ) :
    (signCells P).PairwiseDisjoint id :=
  fun _ h₁ _ h₂ hne ↦ (disjoint_or_eq_of_mem_signCells h₁ h₂).resolve_right hne

/-- The sign cells of `P` cover the ambient space `σ → ℝ`. -/
theorem sUnion_signCells_eq_univ (P : ι → MvPolynomial σ ℝ) : ⋃₀ signCells P = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦
    Set.mem_sUnion.mpr ⟨signCell P x, ⟨x, rfl⟩, mem_signCell_self P x⟩

/-- A finite family of polynomials in finitely many real variables has only finitely many sign
cells. -/
theorem finite_signCells [Finite σ] [Finite ι] (P : ι → MvPolynomial σ ℝ) :
    (signCells P).Finite := by
  have hsem : ∀ s : ι → SignType, TauCeti.IsSemialgebraic (signStratum P s) := fun s ↦ by
    convert TauCeti.isSemialgebraic_setOf_sign_eval P (· = s) using 1
    ext x
    simp [funext_iff]
  refine (Set.finite_iUnion fun s : ι → SignType ↦
    (hsem s).finite_image_connectedComponentIn).subset ?_
  rintro _ ⟨x, rfl⟩
  exact Set.mem_iUnion.mpr ⟨signVector P x, x, mem_signStratum_signVector P x, rfl⟩

/-- Affine linearity of evaluation for polynomials of total degree at most `1`. -/
theorem eval_convex_combo_of_totalDegree_le_one {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ 1) {a b : ℝ} (hab : a + b = 1) (x y : σ → ℝ) :
    eval (a • x + b • y) p = a * eval x p + b * eval y p := by
  classical
  rw [eval_eq, eval_eq, eval_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d.sum (fun _ e ↦ e) ≤ 1 := (le_totalDegree hd).trans hp
  by_cases hd0 : d = 0
  · subst hd0
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one]
    calc
      p.coeff 0 = (a + b) * p.coeff 0 := by rw [hab, one_mul]
      _ = a * p.coeff 0 + b * p.coeff 0 := by ring
  · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd0
    have hdj : d j = 1 := by
      have hge : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hle : d j ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj).trans hd_le
      omega
    have hsupp : d.support = {j} := by
      ext i
      refine ⟨fun hi ↦ Finset.mem_singleton.mpr ?_, fun hi ↦ Finset.mem_singleton.mp hi ▸ hj⟩
      by_contra hij
      have h2 : d i + d j ≤ 1 :=
        (Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hi hj hij).trans hd_le
      have hdi : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      omega
    simp only [hsupp, Finset.prod_singleton, hdj, pow_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- Every sign stratum of a family of affine polynomials (total degree at most `1`) is convex. -/
theorem isConvex_signStratum_of_totalDegree_le_one
    (P : ι → MvPolynomial σ ℝ) (hP : ∀ i, (P i).totalDegree ≤ 1) (s : ι → SignType) :
    Convex ℝ (signStratum P s) := by
  intro x hx y hy a b ha hb hab i
  have hxi : SignType.sign (eval x (P i)) = s i := hx i
  have hyi : SignType.sign (eval y (P i)) = s i := hy i
  rw [eval_convex_combo_of_totalDegree_le_one (hP i) hab]
  cases hs : s i
  · rw [hs, SignType.zero_eq_zero, sign_eq_zero_iff] at hxi hyi
    simp [hxi, hyi]
  · rw [hs, SignType.neg_eq_neg_one, sign_eq_neg_one_iff] at hxi hyi
    rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' hxi)
        (mul_nonpos_of_nonneg_of_nonpos hb hyi.le)
    · rw [zero_add] at hab; subst hab; simpa using hyi
  · rw [hs, SignType.pos_eq_one, sign_eq_one_iff] at hxi hyi
    rw [SignType.pos_eq_one, sign_eq_one_iff]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxi) (mul_nonneg hb hyi.le)
    · rw [zero_add] at hab; subst hab; simpa using hyi

/-- For an affine polynomial family (total degree at most `1`), every sign cell coincides with
its full sign stratum. -/
theorem signCell_eq_signStratum_of_totalDegree_le_one
    (P : ι → MvPolynomial σ ℝ) (hP : ∀ i, (P i).totalDegree ≤ 1) (x : σ → ℝ) :
    signCell P x = signStratum P (signVector P x) :=
  (isConvex_signStratum_of_totalDegree_le_one P hP
    (signVector P x)).isPreconnected.connectedComponentIn (mem_signStratum_signVector P x)

end SignStrata

/-! ### 2. Reindexing, Overlay, and Polynomial Substitution -/

section ReindexAndBind

variable {σ σ' ι ι₁ ι₂ : Type*}

/-- Reindexing a polynomial family coarsens its sign cells. -/
theorem signCell_comp_subset (P : ι₂ → MvPolynomial σ ℝ) (f : ι₁ → ι₂) (x : σ → ℝ) :
    signCell P x ⊆ signCell (P ∘ f) x := by
  refine connectedComponentIn_mono x fun y hy i ↦ ?_
  exact hy (f i)

/-- The sign cell of a disjoint-sum overlay `Sum.elim P₁ P₂` refines the sign cell of `P₁`. -/
theorem signCell_sumElim_subset_left
    (P₁ : ι₁ → MvPolynomial σ ℝ) (P₂ : ι₂ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    signCell (Sum.elim P₁ P₂) x ⊆ signCell P₁ x :=
  signCell_comp_subset (Sum.elim P₁ P₂) Sum.inl x

/-- The sign cell of a disjoint-sum overlay `Sum.elim P₁ P₂` refines the sign cell of `P₂`. -/
theorem signCell_sumElim_subset_right
    (P₁ : ι₁ → MvPolynomial σ ℝ) (P₂ : ι₂ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    signCell (Sum.elim P₁ P₂) x ⊆ signCell P₂ x :=
  signCell_comp_subset (Sum.elim P₁ P₂) Sum.inr x

private lemma eval_bind₁_eq (Q : σ → MvPolynomial σ' ℝ) (u : σ' → ℝ) (p : MvPolynomial σ ℝ) :
    eval u (bind₁ Q p) = eval (fun j ↦ eval u (Q j)) p := by
  simp only [← aeval_eq_eval]
  exact aeval_bind₁ u Q p

/-- Polynomial substitution `u ↦ (j ↦ eval u (Q j))` maps each sign cell of
`i ↦ bind₁ Q (P i)` into the corresponding sign cell of `P`. -/
theorem image_signCell_bind₁_subset
    (P : ι → MvPolynomial σ ℝ) (Q : σ → MvPolynomial σ' ℝ) (u₀ : σ' → ℝ) :
    (fun u j ↦ eval u (Q j)) '' signCell (fun i ↦ bind₁ Q (P i)) u₀ ⊆
      signCell P (fun j ↦ eval u₀ (Q j)) := by
  let φ : (σ' → ℝ) → (σ → ℝ) := fun u j ↦ eval u (Q j)
  have hφ : Continuous φ := continuous_pi fun j ↦ MvPolynomial.continuous_eval (Q j)
  refine ((isConnected_signCell _ u₀).isPreconnected.image φ
    hφ.continuousOn).subset_connectedComponentIn ⟨u₀, mem_signCell_self _ u₀, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩ i
  have h := signCell_subset_signStratum _ u₀ hu i
  simpa only [eval_bind₁_eq, signVector_apply] using h

end ReindexAndBind

/-! ### 3. Real Ternary Sign-Pattern Cardinality Bound -/

section TernarySignPatterns

/-- The finite set of ternary sign vectors `s : Fin m → SignType` realized as `signVector P θ` by
some `θ : Fin k → ℝ`. -/
noncomputable def ternarySignPatterns {m k : ℕ}
    (P : Fin m → MvPolynomial (Fin k) ℝ) : Finset (Fin m → SignType) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun s : Fin m → SignType ↦ ∃ θ : Fin k → ℝ, signVector P θ = s

/-- Definitional expansion of `MvPolynomial.ternarySignPatterns`. -/
theorem ternarySignPatterns_def {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ) :
    let _ := Classical.propDecidable
    ternarySignPatterns P =
      Finset.univ.filter fun s : Fin m → SignType ↦ ∃ θ : Fin k → ℝ, signVector P θ = s := rfl

/-- Membership characterization for `MvPolynomial.ternarySignPatterns`. -/
@[simp, grind =]
theorem mem_ternarySignPatterns_iff {m k : ℕ} {P : Fin m → MvPolynomial (Fin k) ℝ}
    {s : Fin m → SignType} :
    s ∈ ternarySignPatterns P ↔ ∃ θ : Fin k → ℝ, signVector P θ = s := by
  let _ := Classical.propDecidable
  rw [ternarySignPatterns_def]; simp

/-- Every realized sign vector belongs to `MvPolynomial.ternarySignPatterns`. -/
theorem signVector_mem_ternarySignPatterns {m k : ℕ}
    (P : Fin m → MvPolynomial (Fin k) ℝ) (θ : Fin k → ℝ) :
    signVector P θ ∈ ternarySignPatterns P :=
  mem_ternarySignPatterns_iff.mpr ⟨θ, rfl⟩

/-- Every tuple of `m` real polynomials realizes at least one ternary sign pattern. -/
theorem ternarySignPatterns_nonempty {m k : ℕ} (P : Fin m → MvPolynomial (Fin k) ℝ) :
    (ternarySignPatterns P).Nonempty :=
  ⟨signVector P 0, signVector_mem_ternarySignPatterns P 0⟩

/-- The finite set of ternary sign vectors realized by `P` at points `θ ∈ S`. -/
noncomputable def ternarySignPatternsOn {m k : ℕ} (S : Set (Fin k → ℝ))
    (P : Fin m → MvPolynomial (Fin k) ℝ) : Finset (Fin m → SignType) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun s : Fin m → SignType ↦ ∃ θ ∈ S, signVector P θ = s

/-- Definitional expansion of `MvPolynomial.ternarySignPatternsOn`. -/
theorem ternarySignPatternsOn_def {m k : ℕ} (S : Set (Fin k → ℝ))
    (P : Fin m → MvPolynomial (Fin k) ℝ) :
    let _ := Classical.propDecidable
    ternarySignPatternsOn S P =
      Finset.univ.filter fun s : Fin m → SignType ↦ ∃ θ ∈ S, signVector P θ = s := rfl

/-- Membership characterization for `MvPolynomial.ternarySignPatternsOn`. -/
@[simp, grind =]
theorem mem_ternarySignPatternsOn_iff {m k : ℕ} {S : Set (Fin k → ℝ)}
    {P : Fin m → MvPolynomial (Fin k) ℝ} {s : Fin m → SignType} :
    s ∈ ternarySignPatternsOn S P ↔ ∃ θ ∈ S, signVector P θ = s := by
  let _ := Classical.propDecidable
  rw [ternarySignPatternsOn_def]; simp

/-- Ternary sign patterns realized on `S` form a subset of all ternary sign patterns. -/
theorem ternarySignPatternsOn_subset {m k : ℕ} (S : Set (Fin k → ℝ))
    (P : Fin m → MvPolynomial (Fin k) ℝ) :
    ternarySignPatternsOn S P ⊆ ternarySignPatterns P := by
  intro s hs
  obtain ⟨θ, _, hθ⟩ := mem_ternarySignPatternsOn_iff.mp hs
  exact mem_ternarySignPatterns_iff.mpr ⟨θ, hθ⟩

/-- Restricting to a subset `S` cannot increase the number of realized ternary sign patterns. -/
theorem card_ternarySignPatternsOn_le_card_ternarySignPatterns {m k : ℕ} (S : Set (Fin k → ℝ))
    (P : Fin m → MvPolynomial (Fin k) ℝ) :
    (ternarySignPatternsOn S P).card ≤ (ternarySignPatterns P).card :=
  Finset.card_le_card (ternarySignPatternsOn_subset S P)

/-- **Ternary Milnor–Thom / Warren Sign-Pattern Bound**: `m` real polynomials in `k` variables of
total degree at most `d` realize at most `(4 * m * d + 3) ^ k` ternary sign vectors in
`Fin m → SignType`. -/
theorem card_ternarySignPatterns_le {m k d : ℕ}
    (P : Fin m → MvPolynomial (Fin k) ℝ) (hP : ∀ i : Fin m, (P i).totalDegree ≤ d) :
    (ternarySignPatterns P).card ≤ (4 * m * d + 3) ^ k := by
  classical
  let P' : Fin (2 * m) → MvPolynomial (Fin k) ℝ := fun j ↦
    let i : Fin m := ⟨j.1 / 2, by omega⟩
    if j.1 % 2 = 0 then P i else -P i
  have hP'_deg : ∀ j : Fin (2 * m), (P' j).totalDegree ≤ d := fun j ↦ by
    dsimp only [P']
    split_ifs
    · exact hP _
    · rw [totalDegree_neg]; exact hP _
  let decode : (Fin (2 * m) → Bool) → (Fin m → SignType) := fun γ i ↦
    if γ ⟨2 * i.1, by omega⟩ then 1 else if γ ⟨2 * i.1 + 1, by omega⟩ then -1 else 0
  have hsub : ternarySignPatterns P ⊆ (signPatterns P').image decode := by
    intro s hs
    obtain ⟨θ, rfl⟩ := mem_ternarySignPatterns_iff.mp hs
    refine Finset.mem_image.mpr ⟨fun j ↦ decide (0 < eval θ (P' j)),
      mem_signPatterns_iff.mpr ⟨θ, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩
    have h0 : P' ⟨2 * i.1, by omega⟩ = P i := by
      simp [P', Nat.mul_div_right _ (by decide : 0 < 2)]
    have h1 : P' ⟨2 * i.1 + 1, by omega⟩ = -P i := by
      have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
      simp [P', hdiv]
    simp only [decode, h0, h1, map_neg, decide_eq_true_eq, neg_pos, signVector_apply,
      sign_apply]
  calc
    (ternarySignPatterns P).card ≤ ((signPatterns P').image decode).card :=
      Finset.card_le_card hsub
    _ ≤ (signPatterns P').card := Finset.card_image_le
    _ ≤ (2 * (2 * m) * d + 3) ^ k := card_signPatterns_le_mul_pow P' hP'_deg
    _ = (4 * m * d + 3) ^ k := by ring_nf

/-- Restricting to a subset `S ⊆ Fin k → ℝ`, `m` polynomials of total degree at most `d` realize
at most `(4 * m * d + 3) ^ k` ternary sign vectors. -/
theorem card_ternarySignPatternsOn_le {m k d : ℕ} (S : Set (Fin k → ℝ))
    (P : Fin m → MvPolynomial (Fin k) ℝ) (hP : ∀ i : Fin m, (P i).totalDegree ≤ d) :
    (ternarySignPatternsOn S P).card ≤ (4 * m * d + 3) ^ k :=
  (card_ternarySignPatternsOn_le_card_ternarySignPatterns S P).trans
    (card_ternarySignPatterns_le P hP)

end TernarySignPatterns

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

private lemma sign_cast_real (s : SignType) : SignType.sign (s : ℝ) = s := by
  cases s <;> simp

private lemma card_signType_eq_three : Fintype.card SignType = 3 := by
  decide

/-- Concrete 1-dimensional witness: the single coordinate polynomial `X 0` on `Fin 1 → ℝ`
partitions `Fin 1 → ℝ` into the three sign cells `{x | x 0 < 0}`, `{0}`, and `{x | 0 < x 0}`. -/
theorem signCells_coord_fin_one :
    signCells ![(X 0 : MvPolynomial (Fin 1) ℝ)] =
      {{x : Fin 1 → ℝ | x 0 < 0}, {0}, {x : Fin 1 → ℝ | 0 < x 0}} := by
  let P : Fin 1 → MvPolynomial (Fin 1) ℝ := ![(X 0 : MvPolynomial (Fin 1) ℝ)]
  have hP_deg : ∀ i : Fin 1, (P i).totalDegree ≤ 1 := fun i ↦ by
    fin_cases i; simp [P]
  ext C
  simp only [mem_signCells_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [signCell_eq_signStratum_of_totalDegree_le_one P hP_deg x]
    rcases lt_trichotomy (x 0) 0 with hx | hx | hx
    · refine Or.inl ?_
      ext y
      simp only [mem_signStratum_iff, Fin.forall_fin_one, signVector_apply, P, Matrix.cons_val_zero,
        eval_X, sign_neg hx, sign_eq_neg_one_iff, Set.mem_ofPred_eq]
    · refine Or.inr (Or.inl ?_)
      ext y
      simp only [mem_signStratum_iff, Fin.forall_fin_one, signVector_apply, P, Matrix.cons_val_zero,
        eval_X, hx, sign_zero, sign_eq_zero_iff, Set.mem_singleton_iff, funext_iff,
        Pi.zero_apply]
    · refine Or.inr (Or.inr ?_)
      ext y
      simp only [mem_signStratum_iff, Fin.forall_fin_one, signVector_apply, P, Matrix.cons_val_zero,
        eval_X, sign_pos hx, sign_eq_one_iff, Set.mem_ofPred_eq]
  · rintro (rfl | rfl | rfl)
    · refine ⟨fun _ ↦ -1, ?_⟩
      rw [signCell_eq_signStratum_of_totalDegree_le_one P hP_deg]
      ext y
      simp [P, sign_eq_neg_one_iff]
    · refine ⟨0, ?_⟩
      rw [signCell_eq_signStratum_of_totalDegree_le_one P hP_deg]
      ext y
      simp [P, funext_iff, Fin.forall_fin_one]
    · refine ⟨fun _ ↦ 1, ?_⟩
      rw [signCell_eq_signStratum_of_totalDegree_le_one P hP_deg]
      ext y
      simp [P, sign_eq_one_iff]

/-- Concrete 1-dimensional witness: `![(X 0 : MvPolynomial (Fin 1) ℝ)]` realizes all `3` ternary
sign patterns `(-1, 0, 1)`. -/
theorem card_ternarySignPatterns_coord_one :
    (ternarySignPatterns ![(X 0 : MvPolynomial (Fin 1) ℝ)]).card = 3 := by
  have hfull : ternarySignPatterns ![(X 0 : MvPolynomial (Fin 1) ℝ)] = Finset.univ := by
    ext s
    simp only [mem_ternarySignPatterns_iff, Finset.mem_univ, iff_true]
    refine ⟨fun _ ↦ (s 0 : ℝ), funext fun i ↦ ?_⟩
    fin_cases i
    simp [sign_cast_real]
  rw [hfull, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_signType_eq_three,
    pow_one]

/-- Concrete 2-dimensional witness: `![(X 0 : MvPolynomial (Fin 2) ℝ), X 1]` realizes all
`9 = 3 ^ 2` ternary sign patterns. -/
theorem card_ternarySignPatterns_coord_two :
    (ternarySignPatterns ![(X 0 : MvPolynomial (Fin 2) ℝ), X 1]).card = 9 := by
  have hfull : ternarySignPatterns ![(X 0 : MvPolynomial (Fin 2) ℝ), X 1] = Finset.univ := by
    ext s
    simp only [mem_ternarySignPatterns_iff, Finset.mem_univ, iff_true]
    refine ⟨fun j ↦ (s j : ℝ), funext fun i ↦ ?_⟩
    fin_cases i <;> simp [sign_cast_real]
  rw [hfull, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_signType_eq_three]
  norm_num

end Witnesses

end MvPolynomial
