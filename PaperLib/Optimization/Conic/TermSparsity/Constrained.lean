module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Optimization.Conic.TermSparsity.BlockClosure
public import PaperLib.Optimization.Conic.TermSparsity.NewtonPolytope

/-!
# Constrained Term-Sparsity Sum-of-Squares Hierarchy and Stabilization

Foundational theory of the constrained term-sparsity sum-of-squares (TSSOS) moment hierarchy over
`ℝ`, establishing symmetry, binary sparsity patterns, positive semidefiniteness, step monotonicity,
simultaneous finite stabilization, and exact convergence to the dense Lasserre relaxation value.
An internal `private` witness on the two-dimensional unit disk illustrates nontrivial block sparsity
and zero-gap stabilization, alongside a public quartic sharpness witness for the half-degree bound.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Optimization.SumOfSquares.conPolyExt`: augments `g : Fin m → MvPolynomial σ ℝ` with
  `g₀ = 1`.
- `PaperLib.Optimization.SumOfSquares.conBasis`: assigns
  `PaperLib.MvPolynomial.boundedDegreeFinset σ (dHat - polyHalfDegree (conPolyExt g j))` to
  `j : Fin (m + 1)`.
- `PaperLib.Optimization.SumOfSquares.tssosConInitSupps`,
  `PaperLib.Optimization.SumOfSquares.tssosConUnionSupp`,
  `PaperLib.Optimization.SumOfSquares.tssosConExtMatrix`,
  `PaperLib.Optimization.SumOfSquares.tssosConNextSupp`,
  `PaperLib.Optimization.SumOfSquares.tssosConState`,
  `PaperLib.Optimization.SumOfSquares.tssosConSupp`,
  `PaperLib.Optimization.SumOfSquares.tssosConMatrix`: coupled support-extension and transitive
  block-closure hierarchy.
- `PaperLib.Optimization.SumOfSquares.tssosConStabOrder`,
  `PaperLib.Optimization.SumOfSquares.tssosConStabilizedMatrix`: uniform stabilization bound and
  stabilized block matrices.
- `PaperLib.Optimization.SumOfSquares.conRieszMap`,
  `PaperLib.Optimization.SumOfSquares.lasserreMomentFeasibleSet`,
  `PaperLib.Optimization.SumOfSquares.lasserreMomentOptVal`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentFeasibleSet`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentOptVal`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentStabilizedVal`: Riesz functional and dense
  Lasserre and sparse TSSOS moment relaxations in `EReal`.

## Main results

- `PaperLib.Optimization.SumOfSquares.isSymm_tssosConMatrix`,
  `PaperLib.Optimization.SumOfSquares.isBinaryMatrix_tssosConMatrix`,
  `PaperLib.Optimization.SumOfSquares.posSemidef_tssosConMatrix`,
  `PaperLib.Optimization.SumOfSquares.diag_tssosConMatrix_zero`,
  `PaperLib.Optimization.SumOfSquares.support_subset_tssosConSupp_zero`,
  `PaperLib.Optimization.SumOfSquares.degree_le_two_mul_of_mem_tssosConSupp`: structural,
  support-coverage, and degree invariants.
- `PaperLib.Optimization.SumOfSquares.tssosConMatrix_apply_eq_one_of_le`,
  `PaperLib.Optimization.SumOfSquares.tssosConSupp_mono`,
  `PaperLib.Optimization.SumOfSquares.tssosConMatrix_eq_stabilized`,
  `PaperLib.Optimization.SumOfSquares.tssosConSupp_eq_stabilized`,
  `PaperLib.Optimization.SumOfSquares.tssosConMatrix_le_tssosConStabilizedMatrix`: monotonicity for
  `k ≥ 1` and joint finite stabilization.
- `PaperLib.Optimization.SumOfSquares.lasserreMomentFeasibleSet_subset_tssosConMomentFeasibleSet`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentFeasibleSet_antitone`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentOptVal_mono`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentOptVal_le_lasserreMomentOptVal`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentOptVal_eq_stabilized`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentStabilizedVal_eq_lasserreMomentOptVal`,
  `PaperLib.Optimization.SumOfSquares.eval_mem_lasserreMomentFeasibleSet`,
  `PaperLib.Optimization.SumOfSquares.lasserreMomentOptVal_le_eval`,
  `PaperLib.Optimization.SumOfSquares.tssosConMomentOptVal_le_eval`: feasibility antitonicity,
  optimal-value monotonicity, semialgebraic soundness, and exact Lasserre stabilization under
  `polyHalfDegree f ≤ dHat`.
- `PaperLib.Optimization.SumOfSquares.not_support_subset_tssosConSupp_of_lt_polyHalfDegree`:
  necessity of `polyHalfDegree f ≤ dHat` for objective-support coverage.

## References

- J. Wang, V. Magron, and J. B. Lasserre, *TSSOS: A Moment-SOS Hierarchy That Exploits Term
  Sparsity*, SIAM J. Optim. **31** (2021), DOI `10.1137/19m1307871`.
- J. B. Lasserre, *Global Optimization with Polynomials and the Problem of Moments*,
  SIAM J. Optim. **11** (2001), 796–817, DOI `10.1137/s1052623400366802`.
- P. A. Parrilo, *Semidefinite programming relaxations for semialgebraic problems*,
  Math. Program. **96** (2003), 293–320, DOI `10.1007/s10107-003-0387-5`.
- J. B. Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College Press,
  2009, DOI `10.1142/p665`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
-/

public section

open _root_.MvPolynomial Optimization.SumOfSquares PaperLib.MvPolynomial
open scoped Matrix

namespace PaperLib.Optimization.SumOfSquares

/-! ### Private exponent-decomposition and matrix helpers -/

section Helpers

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {α : σ →₀ ℕ} (hdeg : α.degree = 0) :
    α = 0 := by
  ext s
  by_cases hs : α s = 0
  · exact hs
  · have hle : α s ≤ α.degree :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
    omega

private lemma exists_peel_exponent {σ : Type*} {m : ℕ} {α : σ →₀ ℕ}
    (hdeg : α.degree = m + 1) :
    ∃ (s : σ) (β : σ →₀ ℕ), Finsupp.single s 1 + β = α ∧ β.degree = m := by
  classical
  have hne : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdeg; exact Nat.zero_ne_add_one m hdeg
  obtain ⟨s, hs⟩ : ∃ s : σ, α s ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  have hadd : Finsupp.single s 1 + (α - Finsupp.single s 1) = α := by
    ext t
    by_cases hts : t = s
    · subst hts; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hts]
  have hdeg_add := congrArg Finsupp.degree hadd
  rw [map_add, Finsupp.degree_single, hdeg] at hdeg_add
  exact ⟨s, α - Finsupp.single s 1, hadd, by omega⟩

private lemma exists_add_of_degree_le_two_mul {σ : Type*} {d : ℕ} :
    ∀ m : ℕ, ∀ α : σ →₀ ℕ, α.degree = m → m ≤ 2 * d →
      ∃ β γ : σ →₀ ℕ, α = β + γ ∧ β.degree ≤ d ∧ γ.degree ≤ d := by
  intro m
  induction m with
  | zero =>
    intro α hdeg _
    exact ⟨0, 0, by simp [eq_zero_of_degree_eq_zero hdeg], by simp, by simp⟩
  | succ m ih =>
    intro α hdeg hle
    obtain ⟨s, α', hadd, hdeg'⟩ := exists_peel_exponent hdeg
    obtain ⟨β, γ, hEq, hβ, hγ⟩ := ih α' hdeg' (by omega)
    have hsum : β.degree + γ.degree = m := by rw [← map_add, ← hEq, hdeg']
    by_cases hβlt : β.degree < d
    · exact ⟨β + Finsupp.single s 1, γ, by rw [← hadd, hEq]; abel,
        by rw [map_add, Finsupp.degree_single]; omega, hγ⟩
    · exact ⟨β, γ + Finsupp.single s 1, by rw [← hadd, hEq]; abel,
        hβ, by rw [map_add, Finsupp.degree_single]; omega⟩

private lemma hadamard_eq_left_of_binary {ι : Type*} {A B : Matrix ι ι ℝ}
    (hbinA : PaperLib.UnitCommitment.IsBinaryMatrix A) (hAB : ∀ i j, A i j = 1 → B i j = 1) :
    A ⊙ B = A := by
  ext i j
  rcases hbinA i j with h0 | h1
  · simp [Matrix.hadamard_apply, h0]
  · simp [Matrix.hadamard_apply, h1, hAB i j h1]

private lemma posSemidef_one_matrix {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).PosSemidef := by
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one, fun x ↦ ?_⟩
  simp only [Matrix.one_apply, star_trivial, Finsupp.sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with hij
  · subst hij; nlinarith [sq_nonneg (x i)]
  · simp

private lemma diag_nonneg_of_posSemidef {ι : Type*} {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (i : ι) : 0 ≤ M i i := by
  classical
  simpa [Finsupp.sum_single_index, star_trivial] using hM.2 (Finsupp.single i (1 : ℝ))

end Helpers

/-! ### Constraint extension and degree-reduced bases -/

section ConstraintSetup

/-- Augment `g : Fin m → MvPolynomial σ ℝ` with `g₀ = 1` at index `0 : Fin (m + 1)`. -/
noncomputable def conPolyExt {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) :
    Fin (m + 1) → MvPolynomial σ ℝ :=
  Fin.cases 1 g

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.conPolyExt`. -/
theorem conPolyExt_def {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) :
    conPolyExt g = Fin.cases 1 g := by
  rfl

/-- At index `0`, `conPolyExt g 0 = 1`. -/
@[simp] theorem conPolyExt_zero {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) :
    conPolyExt g 0 = 1 := by
  exact Fin.cases_zero

/-- At successor index `i.succ`, `conPolyExt g i.succ = g i`. -/
@[simp] theorem conPolyExt_succ {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (i : Fin m) : conPolyExt g i.succ = g i := by
  exact Fin.cases_succ i

/-- Monomial basis `B^{(j)} = ℕ_{dHat - d_j}^σ` assigned to constraint index `j : Fin (m + 1)`
at relaxation order `dHat`. -/
noncomputable def conBasis {σ : Type*} [Fintype σ] {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) (j : Fin (m + 1)) : Finset (σ →₀ ℕ) :=
  MvPolynomial.boundedDegreeFinset σ (dHat - polyHalfDegree (conPolyExt g j))

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.conBasis`. -/
theorem conBasis_def {σ : Type*} [Fintype σ] {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) (j : Fin (m + 1)) :
    conBasis g dHat j =
      MvPolynomial.boundedDegreeFinset σ (dHat - polyHalfDegree (conPolyExt g j)) := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.conBasis`. -/
@[simp, grind =] theorem mem_conBasis_iff {σ : Type*} [Fintype σ] {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat : ℕ} {j : Fin (m + 1)} {α : σ →₀ ℕ} :
    α ∈ conBasis g dHat j ↔ α.degree ≤ dHat - polyHalfDegree (conPolyExt g j) := by
  rw [conBasis_def, mem_boundedDegreeFinset_iff]

/-- At `j = 0`, `conBasis g dHat 0` equals `boundedDegreeFinset σ dHat`. -/
@[simp] theorem conBasis_zero {σ : Type*} [Fintype σ] {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) : conBasis g dHat 0 = MvPolynomial.boundedDegreeFinset σ dHat := by
  simp [conBasis_def, polyHalfDegree_one]

/-- At `j = i.succ`, `conBasis g dHat i.succ` is
`boundedDegreeFinset σ (dHat - polyHalfDegree (g i))`. -/
@[simp] theorem conBasis_succ {σ : Type*} [Fintype σ] {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) (i : Fin m) :
    conBasis g dHat i.succ = MvPolynomial.boundedDegreeFinset σ (dHat - polyHalfDegree (g i)) := by
  simp [conBasis_def]

/-- The zero exponent `0` belongs to `conBasis g dHat j` for every `j` and `dHat`. -/
theorem zero_mem_conBasis {σ : Type*} [Fintype σ] {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    (0 : σ →₀ ℕ) ∈ conBasis g dHat j := by
  simp [mem_conBasis_iff]

end ConstraintSetup

/-! ### Constrained TSSOS iterative support extension and block closure -/

section ConstrainedTSSOSIter

/-- Initial support family `(S_{j,dHat}^{(0)})_{j=0}^m` for constrained TSSOS:
`S_{0,dHat}^{(0)} = (supp(f) ∪ ⋃ i, supp(g_i)) ∪ 2 ℕ_{dHat}^σ`, and `S_{j,dHat}^{(0)} = ∅` for
`j ≥ 1`. -/
noncomputable def tssosConInitSupps {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    Fin (m + 1) → Finset (σ →₀ ℕ) := by
  classical
  exact Fin.cases
    ((f.support ∪ Finset.univ.biUnion fun i : Fin m ↦ (g i).support) ∪
      (MvPolynomial.boundedDegreeFinset σ dHat).image (2 • ·))
    (fun _ ↦ ∅)

/-- For `j = i.succ`, the initial constrained TSSOS support is empty. -/
@[simp] theorem tssosConInitSupps_succ {σ : Type*} [Fintype σ] {m : ℕ}
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (i : Fin m) :
    tssosConInitSupps f g dHat i.succ = ∅ := by
  classical
  dsimp only [tssosConInitSupps]
  simp

/-- Membership characterization for `tssosConInitSupps f g dHat 0`. -/
@[grind =] theorem mem_tssosConInitSupps_zero_iff {σ : Type*} [Fintype σ] {m : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {dHat : ℕ} {α : σ →₀ ℕ} :
    α ∈ tssosConInitSupps f g dHat 0 ↔
      α ∈ f.support ∨ (∃ i : Fin m, α ∈ (g i).support) ∨
        ∃ β ∈ MvPolynomial.boundedDegreeFinset σ dHat, 2 • β = α := by
  classical
  dsimp only [tssosConInitSupps]
  simp only [Fin.cases_zero, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  tauto

/-- Total exponent support union `⋃_{j=0}^m S_j` of a constraint-indexed support family. -/
noncomputable def tssosConUnionSupp {σ : Type*} {m : ℕ}
    (S : Fin (m + 1) → Finset (σ →₀ ℕ)) : Finset (σ →₀ ℕ) := by
  classical exact Finset.univ.biUnion S

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.tssosConUnionSupp`. -/
@[grind =] theorem mem_tssosConUnionSupp_iff {σ : Type*} {m : ℕ}
    {S : Fin (m + 1) → Finset (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ tssosConUnionSupp S ↔ ∃ j : Fin (m + 1), α ∈ S j := by
  classical simp [tssosConUnionSupp]

/-- Each component `S j` is contained in `tssosConUnionSupp S`. -/
theorem subset_tssosConUnionSupp {σ : Type*} {m : ℕ} (S : Fin (m + 1) → Finset (σ →₀ ℕ))
    (j : Fin (m + 1)) : S j ⊆ tssosConUnionSupp S := fun _ hα ↦
  mem_tssosConUnionSupp_iff.mpr ⟨j, hα⟩

/-- Support-extension matrix `C_{j,dHat}^{(k)}` on basis `B` relative to support union `U`: entry
`(β, γ)` is `1` iff `(supp(g_j) + β + γ) ∩ U ≠ ∅`, and `0` otherwise. -/
noncomputable def tssosConExtMatrix {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (B : Finset (σ →₀ ℕ)) (U : Finset (σ →₀ ℕ)) (j : Fin (m + 1)) : Matrix B B ℝ := by
  classical
  exact Matrix.of fun β γ ↦ if ∃ α ∈ (conPolyExt g j).support, α + β.1 + γ.1 ∈ U then 1 else 0

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosConExtMatrix`. -/
theorem tssosConExtMatrix_def {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (B : Finset (σ →₀ ℕ)) (U : Finset (σ →₀ ℕ)) (j : Fin (m + 1)) :
    tssosConExtMatrix g B U j = (by
      classical
      exact Matrix.of fun β γ ↦
        if ∃ α ∈ (conPolyExt g j).support, α + β.1 + γ.1 ∈ U then 1 else 0) := by
  rfl

/-- Entry evaluation formula for `PaperLib.Optimization.SumOfSquares.tssosConExtMatrix`. -/
@[grind =] lemma tssosConExtMatrix_apply {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (U : Finset (σ →₀ ℕ))
    (j : Fin (m + 1)) (β γ : B) :
    tssosConExtMatrix g B U j β γ = (by
      classical
      exact if ∃ α ∈ (conPolyExt g j).support, α + β.1 + γ.1 ∈ U then 1 else 0) := by
  rfl

/-- Entry `(β, γ)` of `tssosConExtMatrix g B U j` is `1` iff `(supp(g_j) + β + γ) ∩ U ≠ ∅`. -/
theorem tssosConExtMatrix_apply_eq_one_iff {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (U : Finset (σ →₀ ℕ))
    (j : Fin (m + 1)) (β γ : B) :
    tssosConExtMatrix g B U j β γ = 1 ↔ ∃ α ∈ (conPolyExt g j).support, α + β.1 + γ.1 ∈ U := by
  classical
  simp only [tssosConExtMatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Entry `(β, γ)` of `tssosConExtMatrix g B U j` is `0` iff `(supp(g_j) + β + γ) ∩ U = ∅`. -/
theorem tssosConExtMatrix_apply_eq_zero_iff {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (U : Finset (σ →₀ ℕ))
    (j : Fin (m + 1)) (β γ : B) :
    tssosConExtMatrix g B U j β γ = 0 ↔ ¬ ∃ α ∈ (conPolyExt g j).support, α + β.1 + γ.1 ∈ U := by
  classical
  simp only [tssosConExtMatrix_apply]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Every support-extension matrix `tssosConExtMatrix g B U j` is binary (`{0, 1}`-valued). -/
theorem isBinaryMatrix_tssosConExtMatrix {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (U : Finset (σ →₀ ℕ))
    (j : Fin (m + 1)) : PaperLib.UnitCommitment.IsBinaryMatrix (tssosConExtMatrix g B U j) := by
  intro β γ
  classical
  simp only [tssosConExtMatrix_apply]
  split_ifs <;> simp

/-- Every support-extension matrix `tssosConExtMatrix g B U j` is symmetric. -/
theorem isSymm_tssosConExtMatrix {σ : Type*} {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (B : Finset (σ →₀ ℕ)) (U : Finset (σ →₀ ℕ))
    (j : Fin (m + 1)) : (tssosConExtMatrix g B U j).IsSymm := by
  ext β γ
  classical
  simp only [Matrix.transpose_apply, tssosConExtMatrix_apply]
  exact if_congr (exists_congr fun α ↦ and_congr_right fun _ ↦ by rw [add_right_comm α γ.1 β.1])
    rfl rfl

/-- Support-extension matrix `tssosConExtMatrix` is monotone in the support union `U`. -/
theorem tssosConExtMatrix_mono {σ : Type*} {m : ℕ} {g : Fin m → MvPolynomial σ ℝ}
    {B U₁ U₂ : Finset (σ →₀ ℕ)} (hU : U₁ ⊆ U₂) {j : Fin (m + 1)} {β γ : B}
    (h : tssosConExtMatrix g B U₁ j β γ = 1) : tssosConExtMatrix g B U₂ j β γ = 1 := by
  rw [tssosConExtMatrix_apply_eq_one_iff] at h ⊢
  obtain ⟨α, hα, hmem⟩ := h
  exact ⟨α, hα, hU hmem⟩

/-- Support-update set `supp(g_j) + {β + γ : Bmat β γ = 1}` generated from `Bmat : Matrix B B ℝ`.
-/
noncomputable def tssosConNextSupp {σ : Type*} {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    (B : Finset (σ →₀ ℕ)) (Bmat : Matrix B B ℝ) (j : Fin (m + 1)) : Finset (σ →₀ ℕ) := by
  classical
  exact (conPolyExt g j).support.biUnion fun α ↦
    ((Finset.univ : Finset (B × B)).filter fun p ↦ Bmat p.1 p.2 = 1).image
      fun p ↦ α + p.1.1 + p.2.1

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.tssosConNextSupp`. -/
@[grind =] theorem mem_tssosConNextSupp_iff {σ : Type*} {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {B : Finset (σ →₀ ℕ)} {Bmat : Matrix B B ℝ}
    {j : Fin (m + 1)} {γ : σ →₀ ℕ} :
    γ ∈ tssosConNextSupp g B Bmat j ↔
      ∃ α ∈ (conPolyExt g j).support, ∃ β₁ β₂ : B,
        Bmat β₁ β₂ = 1 ∧ α + β₁.1 + β₂.1 = γ := by
  classical
  simp [tssosConNextSupp]

/-- Any sum `α + β₁ + β₂` with `α ∈ (conPolyExt g j).support` and `Bmat β₁ β₂ = 1` lies in
`tssosConNextSupp g B Bmat j`. -/
theorem add_mem_tssosConNextSupp {σ : Type*} {m : ℕ} {g : Fin m → MvPolynomial σ ℝ}
    {B : Finset (σ →₀ ℕ)} {Bmat : Matrix B B ℝ} {j : Fin (m + 1)} {α : σ →₀ ℕ} {β₁ β₂ : B}
    (hα : α ∈ (conPolyExt g j).support) (hB : Bmat β₁ β₂ = 1) :
    α + β₁.1 + β₂.1 ∈ tssosConNextSupp g B Bmat j :=
  mem_tssosConNextSupp_iff.mpr ⟨α, hα, β₁, β₂, hB, rfl⟩

/-- Coupled recursive state `(S_{j,dHat}^{(k)}, B_{j,dHat}^{(k)})_{j=0}^m` of constrained TSSOS. -/
noncomputable def tssosConState {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    ℕ → ∀ j : Fin (m + 1), Finset (σ →₀ ℕ) × Matrix (conBasis g dHat j) (conBasis g dHat j) ℝ
  | 0 => fun j ↦ (tssosConInitSupps f g dHat j, by classical exact 1)
  | k + 1 =>
    let prev := tssosConState f g dHat k
    let U := tssosConUnionSupp (fun i ↦ (prev i).1)
    fun j ↦
      let Bmat := Matrix.blockClosure (tssosConExtMatrix g (conBasis g dHat j) U j)
      (tssosConNextSupp g (conBasis g dHat j) Bmat j, Bmat)

/-- Step-`0` unfolding formula for `PaperLib.Optimization.SumOfSquares.tssosConState`. -/
@[simp] theorem tssosConState_zero {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    tssosConState f g dHat 0 j = (tssosConInitSupps f g dHat j, by classical exact 1) := by
  rfl

/-- Step-`(k + 1)` unfolding formula for `PaperLib.Optimization.SumOfSquares.tssosConState`. -/
theorem tssosConState_succ {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosConState f g dHat (k + 1) j =
      let U := tssosConUnionSupp (fun i ↦ (tssosConState f g dHat k i).1)
      let Bmat := Matrix.blockClosure (tssosConExtMatrix g (conBasis g dHat j) U j)
      (tssosConNextSupp g (conBasis g dHat j) Bmat j, Bmat) := by
  rfl

/-- Step-`k` exponent support `S_{j,dHat}^{(k)}` associated to constraint index `j`. -/
noncomputable def tssosConSupp {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) : Finset (σ →₀ ℕ) :=
  (tssosConState f g dHat k j).1

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosConSupp`. -/
theorem tssosConSupp_def {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosConSupp f g dHat k j = (tssosConState f g dHat k j).1 := by
  rfl

/-- Step-`k` block-closure sparsity matrix `B_{j,dHat}^{(k)}` indexed by `conBasis g dHat j`. -/
noncomputable def tssosConMatrix {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    Matrix (conBasis g dHat j) (conBasis g dHat j) ℝ :=
  (tssosConState f g dHat k j).2

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosConMatrix`. -/
theorem tssosConMatrix_def {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosConMatrix f g dHat k j = (tssosConState f g dHat k j).2 := by
  rfl

/-- Characterization of `PaperLib.Optimization.SumOfSquares.tssosConState` in terms of
`tssosConSupp` and `tssosConMatrix`. -/
theorem tssosConState_def {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosConState f g dHat k j =
      (tssosConSupp f g dHat k j, tssosConMatrix f g dHat k j) := by
  rfl

/-- At `k = 0`, `tssosConSupp f g dHat 0 j` equals `tssosConInitSupps f g dHat j`. -/
@[simp] theorem tssosConSupp_zero {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    tssosConSupp f g dHat 0 j = tssosConInitSupps f g dHat j := by
  rfl

/-- At `k = 0`, `tssosConMatrix f g dHat 0 j` equals `1`. -/
@[simp] theorem tssosConMatrix_zero {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    tssosConMatrix f g dHat 0 j = by classical exact 1 := by
  rfl

/-- Recursive block-closure formula for `tssosConMatrix` at step `k + 1`. -/
theorem blockClosure_tssosConMatrix {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosConMatrix f g dHat (k + 1) j =
      Matrix.blockClosure
        (tssosConExtMatrix g (conBasis g dHat j)
          (tssosConUnionSupp (tssosConSupp f g dHat k)) j) := by
  rfl

/-- Recursive support-update formula for `tssosConSupp` at step `k + 1`. -/
theorem tssosConSupp_succ {σ : Type*} [Fintype σ] {m : ℕ} (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) (j : Fin (m + 1)) :
    tssosConSupp f g dHat (k + 1) j =
      tssosConNextSupp g (conBasis g dHat j) (tssosConMatrix f g dHat (k + 1) j) j := by
  rfl

/-- Membership characterization for `tssosConSupp f g dHat (k + 1) j`. -/
theorem mem_tssosConSupp_succ_iff {σ : Type*} [Fintype σ] {m : ℕ} {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat k : ℕ} {j : Fin (m + 1)} {γ : σ →₀ ℕ} :
    γ ∈ tssosConSupp f g dHat (k + 1) j ↔
      ∃ α ∈ (conPolyExt g j).support, ∃ β₁ β₂ : conBasis g dHat j,
        tssosConMatrix f g dHat (k + 1) j β₁ β₂ = 1 ∧ α + β₁.1 + β₂.1 = γ := by
  rw [tssosConSupp_succ, mem_tssosConNextSupp_iff]

end ConstrainedTSSOSIter

/-! ### Structural properties, monotonicity, and simultaneous stabilization -/

section StructuralAndStabilization

variable {σ : Type*} [Fintype σ] {m : ℕ}

/-- Every constrained TSSOS block matrix `tssosConMatrix f g dHat k j` is symmetric. -/
theorem isSymm_tssosConMatrix (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) (j : Fin (m + 1)) : (tssosConMatrix f g dHat k j).IsSymm := by
  cases k with
  | zero => classical rw [tssosConMatrix_zero]; exact Matrix.isSymm_one
  | succ k =>
    rw [blockClosure_tssosConMatrix]
    exact Matrix.isSymm_blockClosure (isSymm_tssosConExtMatrix g _ _ j)

/-- Every constrained TSSOS block matrix `tssosConMatrix f g dHat k j` is binary (`{0, 1}`). -/
theorem isBinaryMatrix_tssosConMatrix (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) (j : Fin (m + 1)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosConMatrix f g dHat k j) := by
  cases k with
  | zero =>
    intro α β
    classical
    simp only [tssosConMatrix_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k =>
    rw [blockClosure_tssosConMatrix]
    exact Matrix.isBinaryMatrix_blockClosure _

/-- Every constrained TSSOS block matrix `tssosConMatrix f g dHat k j` is positive semidefinite.
-/
theorem posSemidef_tssosConMatrix (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) (j : Fin (m + 1)) : (tssosConMatrix f g dHat k j).PosSemidef := by
  cases k with
  | zero =>
    classical
    rw [tssosConMatrix_zero]
    exact posSemidef_one_matrix
  | succ k =>
    rw [blockClosure_tssosConMatrix]
    exact Matrix.posSemidef_blockClosure (isSymm_tssosConExtMatrix g _ _ j)

/-- For every `k : ℕ` and `β ∈ conBasis g dHat 0`, `2 • β ∈ tssosConSupp f g dHat k 0`. -/
theorem two_nsmul_mem_tssosConSupp_zero (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) :
    ∀ (k : ℕ) {β : σ →₀ ℕ}, β ∈ conBasis g dHat 0 → 2 • β ∈ tssosConSupp f g dHat k 0 := by
  intro k
  induction k with
  | zero =>
    intro β hβ
    rw [tssosConSupp_zero, mem_tssosConInitSupps_zero_iff]
    exact Or.inr (Or.inr ⟨β, conBasis_zero g dHat ▸ hβ, rfl⟩)
  | succ k ih =>
    intro β hβ
    have hprev : 2 • β ∈ tssosConUnionSupp (tssosConSupp f g dHat k) :=
      subset_tssosConUnionSupp _ 0 (ih hβ)
    have h0 : (0 : σ →₀ ℕ) ∈ (conPolyExt g 0).support := by simp
    have hext : tssosConExtMatrix g (conBasis g dHat 0)
        (tssosConUnionSupp (tssosConSupp f g dHat k)) 0 ⟨β, hβ⟩ ⟨β, hβ⟩ = 1 :=
      (tssosConExtMatrix_apply_eq_one_iff _ _ _ _ _ _).mpr
        ⟨0, h0, by simpa only [zero_add, two_nsmul] using hprev⟩
    have hmat : tssosConMatrix f g dHat (k + 1) 0 ⟨β, hβ⟩ ⟨β, hβ⟩ = 1 := by
      rw [blockClosure_tssosConMatrix]
      exact Matrix.apply_eq_one_blockClosure_of_eq_one hext
    rw [mem_tssosConSupp_succ_iff]
    refine ⟨0, h0, ⟨β, hβ⟩, ⟨β, hβ⟩, hmat, by simp [two_nsmul]⟩

/-- The `0`-th block matrix `tssosConMatrix f g dHat k 0` has all `1`s on its diagonal. -/
theorem diag_tssosConMatrix_zero (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) (β : conBasis g dHat 0) :
    tssosConMatrix f g dHat k 0 β β = 1 := by
  cases k with
  | zero => classical simp [tssosConMatrix_zero]
  | succ k =>
    have hprev : 2 • β.1 ∈ tssosConUnionSupp (tssosConSupp f g dHat k) :=
      subset_tssosConUnionSupp _ 0 (two_nsmul_mem_tssosConSupp_zero f g dHat k β.2)
    have h0 : (0 : σ →₀ ℕ) ∈ (conPolyExt g 0).support := by simp
    have hext : tssosConExtMatrix g (conBasis g dHat 0)
        (tssosConUnionSupp (tssosConSupp f g dHat k)) 0 β β = 1 :=
      (tssosConExtMatrix_apply_eq_one_iff _ _ _ _ _ _).mpr
        ⟨0, h0, by simpa only [zero_add, two_nsmul] using hprev⟩
    rw [blockClosure_tssosConMatrix]
    exact Matrix.apply_eq_one_blockClosure_of_eq_one hext

/-- The zero exponent `(0 : σ →₀ ℕ)` lies in `tssosConSupp f g dHat k 0` for every step `k`. -/
theorem zero_mem_tssosConSupp_zero (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) : (0 : σ →₀ ℕ) ∈ tssosConSupp f g dHat k 0 := by
  simpa only [smul_zero] using
    two_nsmul_mem_tssosConSupp_zero f g dHat k (zero_mem_conBasis g dHat 0)

private lemma tssosConMatrix_one_step {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k : ℕ} {j : Fin (m + 1)} {β γ : conBasis g dHat j}
    (h : tssosConMatrix f g dHat (k + 1) j β γ = 1) :
    tssosConMatrix f g dHat (k + 2) j β γ = 1 := by
  rw [blockClosure_tssosConMatrix] at h ⊢
  refine Matrix.blockClosure_mono (fun β₁ γ₁ h₁ ↦ ?_) β γ h
  obtain ⟨α, hα, -⟩ := (tssosConExtMatrix_apply_eq_one_iff _ _ _ _ _ _).mp h₁
  refine (tssosConExtMatrix_apply_eq_one_iff _ _ _ _ _ _).mpr ⟨α, hα, ?_⟩
  refine subset_tssosConUnionSupp _ j ?_
  rw [mem_tssosConSupp_succ_iff]
  refine ⟨α, hα, β₁, γ₁, ?_, rfl⟩
  rw [blockClosure_tssosConMatrix]
  exact Matrix.apply_eq_one_blockClosure_of_eq_one h₁

/-- Support-inclusion monotonicity of constrained TSSOS matrices for `1 ≤ k₁ ≤ k₂`. -/
theorem tssosConMatrix_apply_eq_one_of_le {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) {j : Fin (m + 1)} {β γ : conBasis g dHat j}
    (h : tssosConMatrix f g dHat k₁ j β γ = 1) :
    tssosConMatrix f g dHat k₂ j β γ = 1 := by
  induction hk with
  | refl => exact h
  | @step k hle ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hk₁.trans hle))
    exact tssosConMatrix_one_step ih

/-- Entrywise `≤` monotonicity of constrained TSSOS matrices for `1 ≤ k₁ ≤ k₂`. -/
theorem tssosConMatrix_le_of_le {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (j : Fin (m + 1))
    (β γ : conBasis g dHat j) :
    tssosConMatrix f g dHat k₁ j β γ ≤ tssosConMatrix f g dHat k₂ j β γ := by
  rcases isBinaryMatrix_tssosConMatrix f g dHat k₁ j β γ with h0 | h1
  · rw [h0]
    rcases isBinaryMatrix_tssosConMatrix f g dHat k₂ j β γ with hb0 | hb1
    · rw [hb0]
    · rw [hb1]; exact zero_le_one
  · rw [h1, tssosConMatrix_apply_eq_one_of_le hk₁ hk h1]

/-- Support monotonicity `tssosConSupp f g dHat k₁ j ⊆ tssosConSupp f g dHat k₂ j` for
`1 ≤ k₁ ≤ k₂`. -/
theorem tssosConSupp_mono {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (j : Fin (m + 1)) :
    tssosConSupp f g dHat k₁ j ⊆ tssosConSupp f g dHat k₂ j := by
  obtain ⟨k₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk₁)
  obtain ⟨k₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hk₁.trans hk))
  intro γ hγ
  rw [mem_tssosConSupp_succ_iff] at hγ ⊢
  obtain ⟨α, hα, β₁, β₂, hmat, rfl⟩ := hγ
  exact ⟨α, hα, β₁, β₂, tssosConMatrix_apply_eq_one_of_le hk₁ hk hmat, rfl⟩

/-- Combined support union monotonicity for `1 ≤ k₁ ≤ k₂`. -/
theorem tssosConUnionSupp_mono {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    tssosConUnionSupp (tssosConSupp f g dHat k₁) ⊆
      tssosConUnionSupp (tssosConSupp f g dHat k₂) := by
  intro α hα
  rw [mem_tssosConUnionSupp_iff] at hα ⊢
  obtain ⟨j, hj⟩ := hα
  exact ⟨j, tssosConSupp_mono hk₁ hk j hj⟩

/-- Whenever `polyHalfDegree f ≤ dHat`, `f.support ⊆ tssosConSupp f g dHat k 0` for all `k`. -/
theorem support_subset_tssosConSupp_zero {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat : ℕ} (hf : polyHalfDegree f ≤ dHat) (k : ℕ) :
    f.support ⊆ tssosConSupp f g dHat k 0 := by
  intro α hα
  cases k with
  | zero =>
    rw [tssosConSupp_zero, mem_tssosConInitSupps_zero_iff]
    exact Or.inl hα
  | succ k =>
    have hdeg_le : α.degree ≤ 2 * dHat :=
      (MvPolynomial.le_totalDegree hα).trans
        ((totalDegree_le_two_mul_polyHalfDegree f).trans (Nat.mul_le_mul_left 2 hf))
    obtain ⟨β, γ, rfl, hβ, hγ⟩ := exists_add_of_degree_le_two_mul α.degree α rfl hdeg_le
    have hβ_mem : β ∈ conBasis g dHat 0 := conBasis_zero g dHat ▸ mem_boundedDegreeFinset_iff.mpr hβ
    have hγ_mem : γ ∈ conBasis g dHat 0 := conBasis_zero g dHat ▸ mem_boundedDegreeFinset_iff.mpr hγ
    have h0 : (0 : σ →₀ ℕ) ∈ (conPolyExt g 0).support := by simp
    have hU0 : β + γ ∈ tssosConUnionSupp (tssosConSupp f g dHat 0) :=
      subset_tssosConUnionSupp _ 0
        (by rw [tssosConSupp_zero, mem_tssosConInitSupps_zero_iff]; exact Or.inl hα)
    have hext1 : tssosConExtMatrix g (conBasis g dHat 0)
        (tssosConUnionSupp (tssosConSupp f g dHat 0)) 0 ⟨β, hβ_mem⟩ ⟨γ, hγ_mem⟩ = 1 :=
      (tssosConExtMatrix_apply_eq_one_iff _ _ _ _ _ _).mpr
        ⟨0, h0, by simpa only [zero_add] using hU0⟩
    have hmat1 : tssosConMatrix f g dHat 1 0 ⟨β, hβ_mem⟩ ⟨γ, hγ_mem⟩ = 1 := by
      rw [blockClosure_tssosConMatrix]
      exact Matrix.apply_eq_one_blockClosure_of_eq_one hext1
    have hsupp1 : β + γ ∈ tssosConSupp f g dHat 1 0 :=
      mem_tssosConSupp_succ_iff.mpr ⟨0, h0, ⟨β, hβ_mem⟩, ⟨γ, hγ_mem⟩, hmat1, by rw [zero_add]⟩
    exact tssosConSupp_mono le_rfl (Nat.succ_le_succ (Nat.zero_le k)) 0 hsupp1

/-- Under `polyHalfDegree f ≤ dHat` and `∀ i, polyHalfDegree (g i) ≤ dHat`, every exponent in
`tssosConSupp f g dHat k j` has total degree at most `2 * dHat`. -/
theorem degree_le_two_mul_of_mem_tssosConSupp {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat : ℕ} (hf : polyHalfDegree f ≤ dHat)
    (hg : ∀ i : Fin m, polyHalfDegree (g i) ≤ dHat) :
    ∀ {k : ℕ} {j : Fin (m + 1)} {α : σ →₀ ℕ},
      α ∈ tssosConSupp f g dHat k j → α.degree ≤ 2 * dHat := by
  intro k j α hα
  cases k with
  | zero =>
    refine Fin.cases (fun h0 ↦ ?_) (fun i hi ↦ ?_) j hα
    · rw [tssosConSupp_zero, mem_tssosConInitSupps_zero_iff] at h0
      rcases h0 with hfα | ⟨i, hgi⟩ | ⟨β, hβ, rfl⟩
      · exact (MvPolynomial.le_totalDegree hfα).trans
          ((totalDegree_le_two_mul_polyHalfDegree f).trans (Nat.mul_le_mul_left 2 hf))
      · exact (MvPolynomial.le_totalDegree hgi).trans
          ((totalDegree_le_two_mul_polyHalfDegree (g i)).trans (Nat.mul_le_mul_left 2 (hg i)))
      · have hβ_deg : β.degree ≤ dHat := mem_boundedDegreeFinset_iff.mp hβ
        rw [two_nsmul, map_add]
        omega
    · simp only [tssosConSupp_zero, tssosConInitSupps_succ, Finset.notMem_empty] at hi
  | succ k =>
    rw [mem_tssosConSupp_succ_iff] at hα
    obtain ⟨δ, hδ, β₁, β₂, -, rfl⟩ := hα
    have hgj_deg : polyHalfDegree (conPolyExt g j) ≤ dHat :=
      Fin.cases (by simp [polyHalfDegree_one]) hg j
    have hδ_deg : δ.degree ≤ 2 * polyHalfDegree (conPolyExt g j) :=
      (MvPolynomial.le_totalDegree hδ).trans (totalDegree_le_two_mul_polyHalfDegree _)
    have hβ₁_deg : β₁.1.degree ≤ dHat - polyHalfDegree (conPolyExt g j) :=
      mem_conBasis_iff.mp β₁.2
    have hβ₂_deg : β₂.1.degree ≤ dHat - polyHalfDegree (conPolyExt g j) :=
      mem_conBasis_iff.mp β₂.2
    rw [map_add, map_add]
    omega

/-- Uniform upper bound `1 + ∑ j, |B^{(j)}|^2` on the simultaneous stabilization step of the
constrained TSSOS hierarchy. -/
noncomputable def tssosConStabOrder (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) : ℕ :=
  1 + ∑ j : Fin (m + 1), (conBasis g dHat j).card * (conBasis g dHat j).card

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosConStabOrder`. -/
theorem tssosConStabOrder_def (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    tssosConStabOrder g dHat =
      1 + ∑ j : Fin (m + 1), (conBasis g dHat j).card * (conBasis g dHat j).card := by
  rfl

/-- `tssosConStabOrder` is always at least `1`. -/
theorem one_le_tssosConStabOrder (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    1 ≤ tssosConStabOrder g dHat := by
  rw [tssosConStabOrder_def]
  exact Nat.le_add_right 1 _

private noncomputable def tssosConOnesCount (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) : ℕ := by
  classical
  exact ∑ j : Fin (m + 1),
    ((Finset.univ : Finset (conBasis g dHat j × conBasis g dHat j)).filter
      fun p ↦ tssosConMatrix f g dHat k j p.1 p.2 = 1).card

private lemma tssosConOnesCount_le (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) :
    tssosConOnesCount f g dHat k ≤
      ∑ j : Fin (m + 1), (conBasis g dHat j).card * (conBasis g dHat j).card := by
  classical
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc ((Finset.univ : Finset (conBasis g dHat j × conBasis g dHat j)).filter
        fun p ↦ tssosConMatrix f g dHat k j p.1 p.2 = 1).card
      ≤ (Finset.univ : Finset (conBasis g dHat j × conBasis g dHat j)).card :=
        Finset.card_filter_le _ _
    _ = (conBasis g dHat j).card * (conBasis g dHat j).card := by
        rw [← Finset.univ_product_univ, Finset.card_product]
        simp

private lemma tssosConOnesCount_mono {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k : ℕ} (hk : 1 ≤ k) :
    tssosConOnesCount f g dHat k ≤ tssosConOnesCount f g dHat (k + 1) := by
  classical
  refine Finset.sum_le_sum fun j _ ↦ Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact tssosConMatrix_apply_eq_one_of_le hk (Nat.le_succ k) hp

private lemma tssosConMatrix_eq_of_onesCount_eq {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat k : ℕ} (hk : 1 ≤ k)
    (heq : tssosConOnesCount f g dHat k = tssosConOnesCount f g dHat (k + 1))
    (j : Fin (m + 1)) :
    tssosConMatrix f g dHat (k + 1) j = tssosConMatrix f g dHat k j := by
  classical
  let S₁ : ∀ i : Fin (m + 1), Finset (conBasis g dHat i × conBasis g dHat i) := fun i ↦
    (Finset.univ : Finset (conBasis g dHat i × conBasis g dHat i)).filter
      fun p ↦ tssosConMatrix f g dHat k i p.1 p.2 = 1
  let S₂ : ∀ i : Fin (m + 1), Finset (conBasis g dHat i × conBasis g dHat i) := fun i ↦
    (Finset.univ : Finset (conBasis g dHat i × conBasis g dHat i)).filter
      fun p ↦ tssosConMatrix f g dHat (k + 1) i p.1 p.2 = 1
  have hsub : ∀ i : Fin (m + 1), S₁ i ⊆ S₂ i := fun i p hp ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, tssosConMatrix_apply_eq_one_of_le hk (Nat.le_succ k) hp.2⟩
  have hcard_le : ∀ i : Fin (m + 1), (S₁ i).card ≤ (S₂ i).card := fun i ↦
    Finset.card_le_card (hsub i)
  have hcard_eq : (S₁ j).card = (S₂ j).card := by
    by_contra hne
    have hlt : (S₁ j).card < (S₂ j).card := lt_of_le_of_ne (hcard_le j) hne
    exact (Finset.sum_lt_sum (fun i _ ↦ hcard_le i) ⟨j, Finset.mem_univ j, hlt⟩).ne heq
  have hSet_eq : S₁ j = S₂ j := Finset.eq_of_subset_of_card_le (hsub j) hcard_eq.ge
  ext β γ
  have hiff : tssosConMatrix f g dHat k j β γ = 1 ↔
      tssosConMatrix f g dHat (k + 1) j β γ = 1 := by
    simpa [S₁, S₂] using congrArg (fun s ↦ (β, γ) ∈ s) hSet_eq
  rcases isBinaryMatrix_tssosConMatrix f g dHat k j β γ with h0 | h1
  · have hnot1 : tssosConMatrix f g dHat (k + 1) j β γ ≠ 1 := fun h1' ↦ by
      have hk1 := hiff.mpr h1'; linarith [h0, hk1]
    rcases isBinaryMatrix_tssosConMatrix f g dHat (k + 1) j β γ with h0' | h1'
    · rw [h0, h0']
    · exact absurd h1' hnot1
  · rw [h1, hiff.mp h1]

private lemma tssosConMatrix_eq_of_succ_eq {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hstep : ∀ j : Fin (m + 1), tssosConMatrix f g dHat (k₀ + 1) j = tssosConMatrix f g dHat k₀ j) :
    ∀ t : ℕ, k₀ ≤ t → ∀ j : Fin (m + 1),
      tssosConMatrix f g dHat t j = tssosConMatrix f g dHat k₀ j := by
  intro t ht
  induction ht with
  | refl => intro j; rfl
  | @step t hkt ih =>
    intro j
    obtain ⟨k₀', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk₀)
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hk₀.trans hkt))
    have hU : tssosConUnionSupp (tssosConSupp f g dHat (t' + 1)) =
        tssosConUnionSupp (tssosConSupp f g dHat (k₀' + 1)) := by
      ext α
      simp only [mem_tssosConUnionSupp_iff, tssosConSupp_succ]
      exact exists_congr fun i ↦ by rw [ih i]
    rw [blockClosure_tssosConMatrix, hU, ← blockClosure_tssosConMatrix, hstep j]

private lemma exists_stable_step_le_stabOrder (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ tssosConStabOrder g dHat ∧
      tssosConOnesCount f g dHat k = tssosConOnesCount f g dHat (k + 1) := by
  let N := ∑ j : Fin (m + 1), (conBasis g dHat j).card * (conBasis g dHat j).card
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ t : ℕ, t ≤ N →
      tssosConOnesCount f g dHat (1 + t) < tssosConOnesCount f g dHat (1 + (t + 1)) := by
    intro t ht
    have hne := hnone (1 + t) (Nat.le_add_right 1 t) (by rw [tssosConStabOrder_def]; omega)
    rw [← Nat.add_assoc]
    exact lt_of_le_of_ne (tssosConOnesCount_mono (Nat.le_add_right 1 t)) hne
  have hgrow : ∀ t : ℕ, t ≤ N + 1 → t ≤ tssosConOnesCount f g dHat (1 + t) := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have h1 := ih (Nat.le_of_succ_le ht)
      have h2 := hstrict t (Nat.lt_succ_iff.mp ht)
      omega
  have hbig := hgrow (N + 1) le_rfl
  have hle := tssosConOnesCount_le f g dHat (1 + (N + 1))
  change _ ≤ N at hle
  omega

/-- Simultaneous stabilization of `tssosConMatrix`: for all `k ≥ tssosConStabOrder g dHat` and
all `j`, `tssosConMatrix f g dHat k j = tssosConMatrix f g dHat (tssosConStabOrder g dHat) j`. -/
theorem tssosConMatrix_eq_stabilized {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k : ℕ} (hk : tssosConStabOrder g dHat ≤ k) (j : Fin (m + 1)) :
    tssosConMatrix f g dHat k j = tssosConMatrix f g dHat (tssosConStabOrder g dHat) j := by
  obtain ⟨k₀, hk₀1, hk₀le, hcnt⟩ := exists_stable_step_le_stabOrder f g dHat
  have hconst := tssosConMatrix_eq_of_succ_eq hk₀1
    (tssosConMatrix_eq_of_onesCount_eq hk₀1 hcnt)
  exact (hconst k (hk₀le.trans hk) j).trans (hconst (tssosConStabOrder g dHat) hk₀le j).symm

/-- Simultaneous stabilization of `tssosConSupp`: for all `k ≥ tssosConStabOrder g dHat` and all
`j`, `tssosConSupp f g dHat k j = tssosConSupp f g dHat (tssosConStabOrder g dHat) j`. -/
theorem tssosConSupp_eq_stabilized {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k : ℕ} (hk : tssosConStabOrder g dHat ≤ k) (j : Fin (m + 1)) :
    tssosConSupp f g dHat k j = tssosConSupp f g dHat (tssosConStabOrder g dHat) j := by
  obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.pos_iff_ne_zero.mp (one_le_tssosConStabOrder g dHat))
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.pos_iff_ne_zero.mp ((one_le_tssosConStabOrder g dHat).trans hk))
  have hmat := tssosConMatrix_eq_stabilized (f := f) hk j
  rw [hk', hK'] at hmat ⊢
  rw [tssosConSupp_succ, tssosConSupp_succ, hmat]

/-- Stabilized constrained TSSOS block matrix `B_{j,dHat}^*` at order `tssosConStabOrder g dHat`.
-/
noncomputable def tssosConStabilizedMatrix (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    Matrix (conBasis g dHat j) (conBasis g dHat j) ℝ :=
  tssosConMatrix f g dHat (tssosConStabOrder g dHat) j

/-- Definitional formula for
`PaperLib.Optimization.SumOfSquares.tssosConStabilizedMatrix`. -/
theorem tssosConStabilizedMatrix_def (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) (j : Fin (m + 1)) :
    tssosConStabilizedMatrix f g dHat j =
      tssosConMatrix f g dHat (tssosConStabOrder g dHat) j := by
  rfl

/-- Every stabilized matrix `tssosConStabilizedMatrix f g dHat j` is symmetric. -/
theorem isSymm_tssosConStabilizedMatrix (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) (j : Fin (m + 1)) : (tssosConStabilizedMatrix f g dHat j).IsSymm :=
  isSymm_tssosConMatrix f g dHat (tssosConStabOrder g dHat) j

/-- Every stabilized matrix `tssosConStabilizedMatrix f g dHat j` is binary. -/
theorem isBinaryMatrix_tssosConStabilizedMatrix (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    PaperLib.UnitCommitment.IsBinaryMatrix (tssosConStabilizedMatrix f g dHat j) :=
  isBinaryMatrix_tssosConMatrix f g dHat (tssosConStabOrder g dHat) j

/-- Every stabilized matrix `tssosConStabilizedMatrix f g dHat j` is positive semidefinite. -/
theorem posSemidef_tssosConStabilizedMatrix (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) (j : Fin (m + 1)) :
    (tssosConStabilizedMatrix f g dHat j).PosSemidef :=
  posSemidef_tssosConMatrix f g dHat (tssosConStabOrder g dHat) j

/-- Every step-`k` (`1 ≤ k`) constrained TSSOS matrix is entrywise bounded above by
`tssosConStabilizedMatrix f g dHat j`. -/
theorem tssosConMatrix_le_tssosConStabilizedMatrix (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) {k : ℕ} (hk : 1 ≤ k) (j : Fin (m + 1))
    (β γ : conBasis g dHat j) :
    tssosConMatrix f g dHat k j β γ ≤ tssosConStabilizedMatrix f g dHat j β γ := by
  rw [tssosConStabilizedMatrix_def]
  rcases le_total k (tssosConStabOrder g dHat) with hle | hge
  · exact tssosConMatrix_le_of_le hk hle j β γ
  · rw [tssosConMatrix_eq_stabilized (f := f) hge j]

end StructuralAndStabilization

/-! ### Lasserre and constrained TSSOS moment relaxations -/

section MomentRelaxations

/-- Riesz linear functional `L_y : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` associated to a moment sequence
`y : (σ →₀ ℕ) → ℝ`, given by `L_y(p) = ∑ α ∈ p.support, p.coeff α * y α`. -/
noncomputable def conRieszMap {σ : Type*} (y : (σ →₀ ℕ) → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ α ∈ p.support, p.coeff α * y α
  map_add' p q := by
    classical
    have hsub : ∀ r : MvPolynomial σ ℝ, ∀ s : Finset (σ →₀ ℕ), r.support ⊆ s →
        ∑ α ∈ s, r.coeff α * y α = ∑ α ∈ r.support, r.coeff α * y α := fun r s hrs ↦
      (Finset.sum_subset hrs fun α _ hα ↦ by simp [notMem_support_iff.mp hα]).symm
    rw [← hsub (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
      ← hsub p (p.support ∪ q.support) Finset.subset_union_left,
      ← hsub q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, add_mul]
  map_smul' c p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsub : (c • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.mul_sum]
    calc ∑ α ∈ (c • p).support, (c • p).coeff α * y α
        = ∑ α ∈ (c • p).support, c * (p.coeff α * y α) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [← lcoeff_apply, map_smul, smul_eq_mul, lcoeff_apply, mul_assoc]
      _ = ∑ α ∈ p.support, c * (p.coeff α * y α) := by
            refine Finset.sum_subset hsub fun α _ hα ↦ ?_
            have h0 : (c • p).coeff α = 0 := notMem_support_iff.mp hα
            rw [← lcoeff_apply, map_smul, smul_eq_mul, lcoeff_apply] at h0
            rw [← mul_assoc, h0, zero_mul]

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.conRieszMap`. -/
theorem conRieszMap_def {σ : Type*} (y : (σ →₀ ℕ) → ℝ) (p : MvPolynomial σ ℝ) :
    conRieszMap y p = ∑ α ∈ p.support, p.coeff α * y α := by
  rfl

/-- Evaluating `conRieszMap y` on `monomial α c` returns `c * y α`. -/
@[simp] theorem conRieszMap_monomial {σ : Type*} (y : (σ →₀ ℕ) → ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    conRieszMap y (monomial α c) = c * y α := by
  classical
  rw [conRieszMap_def, MvPolynomial.support_monomial]
  split_ifs with hc
  · simp [hc]
  · simp

/-- Evaluating `conRieszMap y` at `1` returns `y 0`. -/
@[simp] theorem conRieszMap_one {σ : Type*} (y : (σ →₀ ℕ) → ℝ) :
    conRieszMap y 1 = y 0 := by
  have h1 : (1 : MvPolynomial σ ℝ) = monomial (0 : σ →₀ ℕ) 1 := rfl
  rw [h1, conRieszMap_monomial, one_mul]

/-- Evaluating `conRieszMap y` on `X i` returns `y (Finsupp.single i 1)`. -/
@[simp] theorem conRieszMap_X {σ : Type*} (y : (σ →₀ ℕ) → ℝ) (i : σ) :
    conRieszMap y (X i) = y (Finsupp.single i 1) := by
  change conRieszMap y (monomial (Finsupp.single i 1) 1) = y (Finsupp.single i 1)
  rw [conRieszMap_monomial, one_mul]

/-- Expansion of `conRieszMap y (g * monomial β 1)` over the support of `g`. -/
theorem conRieszMap_mul_monomial {σ : Type*} (y : (σ →₀ ℕ) → ℝ) (g : MvPolynomial σ ℝ)
    (β : σ →₀ ℕ) :
    conRieszMap y (g * monomial β 1) = ∑ α ∈ g.support, g.coeff α * y (α + β) := by
  conv_lhs => rw [g.as_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [monomial_mul_monomial, mul_one, conRieszMap_monomial]

/-- If `y₁` and `y₂` agree on `p.support`, then `conRieszMap y₁ p = conRieszMap y₂ p`. -/
theorem conRieszMap_eq_of_eq_on_support {σ : Type*} {y₁ y₂ : (σ →₀ ℕ) → ℝ}
    {p : MvPolynomial σ ℝ} (h : ∀ α ∈ p.support, y₁ α = y₂ α) :
    conRieszMap y₁ p = conRieszMap y₂ p := by
  simp only [conRieszMap_def]
  exact Finset.sum_congr rfl fun α hα ↦ by rw [h α hα]

/-- Evaluating `conRieszMap` on `α ↦ eval x (monomial α 1)` recovers `eval x p`. -/
@[simp] theorem conRieszMap_eval {σ : Type*} (x : σ → ℝ) (p : MvPolynomial σ ℝ) :
    conRieszMap (fun α ↦ eval x (monomial α 1)) p = eval x p := by
  simp only [conRieszMap_def]
  conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change p.coeff α * eval x (monomial α 1) = eval x (monomial α (p.coeff α))
  rw [← mul_one (p.coeff α), ← C_mul_monomial, map_mul, eval_C, mul_one]

variable {σ : Type*} [Fintype σ] {m : ℕ}

/-- Feasible moment-sequence set of the dense order-`dHat` Lasserre SDP relaxation. -/
def lasserreMomentFeasibleSet (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    Set ((σ →₀ ℕ) → ℝ) :=
  {y | y 0 = 1 ∧ ∀ j : Fin (m + 1),
    (basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j) (conRieszMap y)).PosSemidef}

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.lasserreMomentFeasibleSet`. -/
theorem lasserreMomentFeasibleSet_def (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) :
    lasserreMomentFeasibleSet g dHat =
      {y | y 0 = 1 ∧ ∀ j : Fin (m + 1),
        (basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j)
          (conRieszMap y)).PosSemidef} := by
  rfl

/-- Membership characterization for
`PaperLib.Optimization.SumOfSquares.lasserreMomentFeasibleSet`. -/
@[grind =] theorem mem_lasserreMomentFeasibleSet_iff {g : Fin m → MvPolynomial σ ℝ}
    {dHat : ℕ} {y : (σ →₀ ℕ) → ℝ} :
    y ∈ lasserreMomentFeasibleSet g dHat ↔
      y 0 = 1 ∧ ∀ j : Fin (m + 1),
        (basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j)
          (conRieszMap y)).PosSemidef := by
  exact Iff.rfl

/-- Optimal value `θ_{dHat}` in `EReal` of the dense order-`dHat` Lasserre moment relaxation. -/
noncomputable def lasserreMomentOptVal (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) : EReal :=
  sInf ((fun y ↦ (conRieszMap y f : EReal)) '' lasserreMomentFeasibleSet g dHat)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.lasserreMomentOptVal`. -/
theorem lasserreMomentOptVal_def (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) :
    lasserreMomentOptVal f g dHat =
      sInf ((fun y ↦ (conRieszMap y f : EReal)) '' lasserreMomentFeasibleSet g dHat) := by
  rfl

/-- Lower-bound characterization for `PaperLib.Optimization.SumOfSquares.lasserreMomentOptVal`. -/
theorem le_lasserreMomentOptVal_iff {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat : ℕ} {v : EReal} :
    v ≤ lasserreMomentOptVal f g dHat ↔
      ∀ y ∈ lasserreMomentFeasibleSet g dHat, v ≤ (conRieszMap y f : EReal) := by
  rw [lasserreMomentOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every Lasserre-feasible sequence upper-bounds `lasserreMomentOptVal`. -/
theorem lasserreMomentOptVal_le_of_mem {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat : ℕ} {y : (σ →₀ ℕ) → ℝ} (hy : y ∈ lasserreMomentFeasibleSet g dHat) :
    lasserreMomentOptVal f g dHat ≤ (conRieszMap y f : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

/-- Feasible moment-sequence set of the step-`k` constrained TSSOS relaxation of order `dHat`. -/
def tssosConMomentFeasibleSet (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) : Set ((σ →₀ ℕ) → ℝ) :=
  {y | y 0 = 1 ∧ ∀ j : Fin (m + 1),
    (tssosConMatrix f g dHat k j ⊙
      basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j) (conRieszMap y)).PosSemidef}

/-- Definitional formula for
`PaperLib.Optimization.SumOfSquares.tssosConMomentFeasibleSet`. -/
theorem tssosConMomentFeasibleSet_def (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) :
    tssosConMomentFeasibleSet f g dHat k =
      {y | y 0 = 1 ∧ ∀ j : Fin (m + 1),
        (tssosConMatrix f g dHat k j ⊙
          basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j)
            (conRieszMap y)).PosSemidef} := by
  rfl

/-- Membership characterization for
`PaperLib.Optimization.SumOfSquares.tssosConMomentFeasibleSet`. -/
@[grind =] theorem mem_tssosConMomentFeasibleSet_iff {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat k : ℕ} {y : (σ →₀ ℕ) → ℝ} :
    y ∈ tssosConMomentFeasibleSet f g dHat k ↔
      y 0 = 1 ∧ ∀ j : Fin (m + 1),
        (tssosConMatrix f g dHat k j ⊙
          basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j)
            (conRieszMap y)).PosSemidef := by
  exact Iff.rfl

/-- Optimal value `θ_{dHat}^{(k)}` in `EReal` of the step-`k` constrained TSSOS moment relaxation.
-/
noncomputable def tssosConMomentOptVal (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) : EReal :=
  sInf ((fun y ↦ (conRieszMap y f : EReal)) '' tssosConMomentFeasibleSet f g dHat k)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.tssosConMomentOptVal`. -/
theorem tssosConMomentOptVal_def (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat k : ℕ) :
    tssosConMomentOptVal f g dHat k =
      sInf ((fun y ↦ (conRieszMap y f : EReal)) '' tssosConMomentFeasibleSet f g dHat k) := by
  rfl

/-- Lower-bound characterization for `PaperLib.Optimization.SumOfSquares.tssosConMomentOptVal`. -/
theorem le_tssosConMomentOptVal_iff {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k : ℕ} {v : EReal} :
    v ≤ tssosConMomentOptVal f g dHat k ↔
      ∀ y ∈ tssosConMomentFeasibleSet f g dHat k, v ≤ (conRieszMap y f : EReal) := by
  rw [tssosConMomentOptVal_def, le_sInf_iff, Set.forall_mem_image]

/-- Every step-`k` TSSOS-feasible sequence upper-bounds `tssosConMomentOptVal f g dHat k`. -/
theorem tssosConMomentOptVal_le_of_mem {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    {dHat k : ℕ} {y : (σ →₀ ℕ) → ℝ} (hy : y ∈ tssosConMomentFeasibleSet f g dHat k) :
    tssosConMomentOptVal f g dHat k ≤ (conRieszMap y f : EReal) :=
  sInf_le ⟨y, hy, rfl⟩

/-- Stabilized constrained TSSOS optimal value `θ_{dHat}^*` in `EReal`, evaluated at
`tssosConStabOrder g dHat`. -/
noncomputable def tssosConMomentStabilizedVal (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) : EReal :=
  tssosConMomentOptVal f g dHat (tssosConStabOrder g dHat)

/-- Definitional formula for
`PaperLib.Optimization.SumOfSquares.tssosConMomentStabilizedVal`. -/
theorem tssosConMomentStabilizedVal_def (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) :
    tssosConMomentStabilizedVal f g dHat =
      tssosConMomentOptVal f g dHat (tssosConStabOrder g dHat) := by
  rfl

/-- Every Lasserre-feasible sequence at order `dHat` is feasible for every constrained TSSOS
relaxation step `k`. -/
theorem lasserreMomentFeasibleSet_subset_tssosConMomentFeasibleSet
    (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) :
    lasserreMomentFeasibleSet g dHat ⊆ tssosConMomentFeasibleSet f g dHat k := by
  rintro y ⟨hy0, hy_psd⟩
  exact ⟨hy0, fun j ↦ (posSemidef_tssosConMatrix f g dHat k j).hadamard (hy_psd j)⟩

/-- Feasibility sets of constrained TSSOS shrink monotonically for `1 ≤ k₁ ≤ k₂`. -/
theorem tssosConMomentFeasibleSet_antitone (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat : ℕ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    tssosConMomentFeasibleSet f g dHat k₂ ⊆ tssosConMomentFeasibleSet f g dHat k₁ := by
  rintro y ⟨hy0, hy_psd⟩
  refine ⟨hy0, fun j ↦ ?_⟩
  have hhad := hadamard_eq_left_of_binary (B := tssosConMatrix f g dHat k₂ j)
    (isBinaryMatrix_tssosConMatrix f g dHat k₁ j)
    (fun _ _ h1 ↦ tssosConMatrix_apply_eq_one_of_le hk₁ hk h1)
  rw [← hhad, Matrix.hadamard_assoc]
  exact (posSemidef_tssosConMatrix f g dHat k₁ j).hadamard (hy_psd j)

/-- Optimal values `θ_{dHat}^{(k)}` of constrained TSSOS are monotone nondecreasing for
`1 ≤ k₁ ≤ k₂`. -/
theorem tssosConMomentOptVal_mono (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ)
    (dHat : ℕ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    tssosConMomentOptVal f g dHat k₁ ≤ tssosConMomentOptVal f g dHat k₂ :=
  sInf_le_sInf (Set.image_mono (tssosConMomentFeasibleSet_antitone f g dHat hk₁ hk))

/-- Every constrained TSSOS relaxation lower-bounds the dense Lasserre value:
`tssosConMomentOptVal f g dHat k ≤ lasserreMomentOptVal f g dHat`. -/
theorem tssosConMomentOptVal_le_lasserreMomentOptVal (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (dHat k : ℕ) :
    tssosConMomentOptVal f g dHat k ≤ lasserreMomentOptVal f g dHat :=
  sInf_le_sInf
    (Set.image_mono (lasserreMomentFeasibleSet_subset_tssosConMomentFeasibleSet f g dHat k))

/-- Once `k ≥ tssosConStabOrder g dHat`, the step-`k` constrained TSSOS optimal value equals
`tssosConMomentStabilizedVal f g dHat`. -/
theorem tssosConMomentOptVal_eq_stabilized (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) {dHat k : ℕ} (hk : tssosConStabOrder g dHat ≤ k) :
    tssosConMomentOptVal f g dHat k = tssosConMomentStabilizedVal f g dHat := by
  have hset : tssosConMomentFeasibleSet f g dHat k =
      tssosConMomentFeasibleSet f g dHat (tssosConStabOrder g dHat) := by
    ext y
    simp only [mem_tssosConMomentFeasibleSet_iff]
    exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by
      rw [tssosConMatrix_eq_stabilized (f := f) hk j]
  rw [tssosConMomentStabilizedVal_def, tssosConMomentOptVal_def, tssosConMomentOptVal_def, hset]

/-- **Exact Stabilization of Constrained TSSOS**: assuming `polyHalfDegree f ≤ dHat`, the
stabilized constrained TSSOS optimal value equals the dense Lasserre optimal value:
`tssosConMomentStabilizedVal f g dHat = lasserreMomentOptVal f g dHat`. -/
theorem tssosConMomentStabilizedVal_eq_lasserreMomentOptVal {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {dHat : ℕ} (hf : polyHalfDegree f ≤ dHat) :
    tssosConMomentStabilizedVal f g dHat = lasserreMomentOptVal f g dHat := by
  refine le_antisymm
    (tssosConMomentOptVal_le_lasserreMomentOptVal f g dHat (tssosConStabOrder g dHat)) ?_
  rw [tssosConMomentStabilizedVal_def, le_tssosConMomentOptVal_iff]
  intro y hy
  let K := tssosConStabOrder g dHat
  let U := tssosConUnionSupp (tssosConSupp f g dHat K)
  let y' : (σ →₀ ℕ) → ℝ := fun α ↦ if α ∈ U then y α else 0
  have hy'_0 : y' 0 = 1 := by
    have h0U : (0 : σ →₀ ℕ) ∈ U :=
      subset_tssosConUnionSupp _ 0 (zero_mem_tssosConSupp_zero f g dHat K)
    simpa only [y', h0U, ↓reduceIte] using hy.1
  have hy'_mat : ∀ j : Fin (m + 1),
      basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j) (conRieszMap y') =
        tssosConMatrix f g dHat K j ⊙
          basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j) (conRieszMap y) := by
    intro j
    ext β γ
    simp only [basisLocalizingMatrix_apply, Matrix.hadamard_apply, conRieszMap_mul_monomial]
    rcases isBinaryMatrix_tssosConMatrix f g dHat K j β γ with h0 | h1
    · have hK1 : tssosConMatrix f g dHat (K + 1) j β γ = 0 := by
        rwa [tssosConMatrix_eq_stabilized (Nat.le_succ K) j]
      have hnex : ¬ ∃ α ∈ (conPolyExt g j).support, α + β.1 + γ.1 ∈ U := by
        intro hex
        have hext : tssosConExtMatrix g (conBasis g dHat j) U j β γ = 1 :=
          (tssosConExtMatrix_apply_eq_one_iff _ _ _ _ _ _).mpr hex
        have hmat1 : tssosConMatrix f g dHat (K + 1) j β γ = 1 := by
          rw [blockClosure_tssosConMatrix]
          exact Matrix.apply_eq_one_blockClosure_of_eq_one hext
        linarith
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hnotU : α + (β.1 + γ.1) ∉ U := fun hmem ↦
        hnex ⟨α, hα, by simpa only [add_assoc] using hmem⟩
      simp [y', hnotU]
    · rw [h1, one_mul]
      obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.pos_iff_ne_zero.mp (one_le_tssosConStabOrder g dHat))
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hUmem : α + (β.1 + γ.1) ∈ U := by
        refine subset_tssosConUnionSupp _ j ?_
        change α + (β.1 + γ.1) ∈ tssosConSupp f g dHat (tssosConStabOrder g dHat) j
        rw [hK', mem_tssosConSupp_succ_iff]
        refine ⟨α, hα, β, γ, ?_, add_assoc α β.1 γ.1⟩
        rw [← Nat.succ_eq_add_one, ← hK']
        exact h1
      simp [y', hUmem]
  have hy'_feas : y' ∈ lasserreMomentFeasibleSet g dHat := ⟨hy'_0, fun j ↦ by
    rw [hy'_mat j]
    exact hy.2 j⟩
  have hf_obj : conRieszMap y' f = conRieszMap y f := by
    refine conRieszMap_eq_of_eq_on_support fun α hα ↦ ?_
    have hαU : α ∈ U := subset_tssosConUnionSupp _ 0 (support_subset_tssosConSupp_zero hf K hα)
    simp [y', hαU]
  rw [← hf_obj]
  exact lasserreMomentOptVal_le_of_mem hy'_feas

/-- Every semialgebraically feasible point `x : σ → ℝ` (`∀ i, 0 ≤ eval x (g i)`) yields a
Lasserre-feasible moment sequence `α ↦ eval x (monomial α 1)`. -/
theorem eval_mem_lasserreMomentFeasibleSet {g : Fin m → MvPolynomial σ ℝ} (dHat : ℕ)
    {x : σ → ℝ} (hx : ∀ i : Fin m, 0 ≤ eval x (g i)) :
    (fun α ↦ eval x (monomial α 1)) ∈ lasserreMomentFeasibleSet g dHat := by
  refine ⟨by simp, fun j ↦ ?_⟩
  have hmat :
      basisLocalizingMatrix (conBasis g dHat j) (conPolyExt g j)
          (conRieszMap (fun α ↦ eval x (monomial α 1))) =
        eval x (conPolyExt g j) •
          Matrix.vecMulVec (basisMonomialVec (conBasis g dHat j) x)
            (basisMonomialVec (conBasis g dHat j) x) := by
    ext β γ
    simp only [basisLocalizingMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, basisMonomialVec_mul_basisMonomialVec, conRieszMap_eval]
    rw [map_mul]
  rw [hmat]
  have hg_nonneg : 0 ≤ eval x (conPolyExt g j) := Fin.cases (by simp) hx j
  exact (by simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (basisMonomialVec (conBasis g dHat j) x) :
    (Matrix.vecMulVec (basisMonomialVec (conBasis g dHat j) x)
      (basisMonomialVec (conBasis g dHat j) x)).PosSemidef).smul hg_nonneg

/-- Soundness lower bound for dense Lasserre: for every point `x : σ → ℝ` satisfying
`∀ i, 0 ≤ eval x (g i)`, `lasserreMomentOptVal f g dHat ≤ (eval x f : EReal)`. -/
theorem lasserreMomentOptVal_le_eval (f : MvPolynomial σ ℝ) {g : Fin m → MvPolynomial σ ℝ}
    (dHat : ℕ) {x : σ → ℝ} (hx : ∀ i : Fin m, 0 ≤ eval x (g i)) :
    lasserreMomentOptVal f g dHat ≤ (eval x f : EReal) := by
  simpa only [conRieszMap_eval] using
    lasserreMomentOptVal_le_of_mem (eval_mem_lasserreMomentFeasibleSet dHat hx)

/-- Soundness lower bound for constrained TSSOS: for every step `k` and point `x : σ → ℝ`
satisfying `∀ i, 0 ≤ eval x (g i)`, `tssosConMomentOptVal f g dHat k ≤ (eval x f : EReal)`. -/
theorem tssosConMomentOptVal_le_eval (f : MvPolynomial σ ℝ) {g : Fin m → MvPolynomial σ ℝ}
    (dHat k : ℕ) {x : σ → ℝ} (hx : ∀ i : Fin m, 0 ≤ eval x (g i)) :
    tssosConMomentOptVal f g dHat k ≤ (eval x f : EReal) :=
  (tssosConMomentOptVal_le_lasserreMomentOptVal f g dHat k).trans
    (lasserreMomentOptVal_le_eval f dHat hx)

end MomentRelaxations

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `Fin 2` non-vacuity witness on the unit disk `1 - (X 0 ^ 2 + X 1 ^ 2) ≥ 0`:
for `f = X 0 ^ 2 + X 1 ^ 2`, `g 0 = 1 - (X 0 ^ 2 + X 1 ^ 2)`, and `dHat = 1`, both half-degrees
are at most `1`, `tssosConStabOrder g 1 = 11`, `tssosConMatrix f g 1 1 0 ≠ Matrix.of 1`, the Dirac
sequence at `(0, 0)` is Lasserre-feasible, and
`tssosConMomentOptVal f g 1 1 = tssosConMomentStabilizedVal f g 1 = lasserreMomentOptVal f g 1 = 0`.
-/
private theorem tssosCon_ball_finTwo_witness :
    let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
    let g : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 1 - (X 0 ^ 2 + X 1 ^ 2)
    polyHalfDegree f ≤ 1 ∧ polyHalfDegree (g 0) ≤ 1 ∧
      tssosConStabOrder g 1 = 11 ∧
      tssosConMatrix f g 1 1 0 ≠ Matrix.of 1 ∧
      (fun α : Fin 2 →₀ ℕ ↦ if α = 0 then (1 : ℝ) else 0) ∈ lasserreMomentFeasibleSet g 1 ∧
      tssosConMomentOptVal f g 1 1 = 0 ∧
      tssosConMomentStabilizedVal f g 1 = 0 ∧
      lasserreMomentOptVal f g 1 = 0 := by
  classical
  intro f g
  have hf_deg : polyHalfDegree f ≤ 1 := by
    rw [polyHalfDegree_le_iff]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by rw [MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by rw [MvPolynomial.totalDegree_X])
  have hg_deg : polyHalfDegree (g 0) ≤ 1 := by
    rw [polyHalfDegree_le_iff]
    change (1 - f).totalDegree ≤ 2 * 1
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [show -f = (-1 : ℝ) • f by simp]
    exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) f).trans (polyHalfDegree_le_iff.mp hf_deg)
  have hcard0 : (conBasis g 1 0).card = 3 := by
    rw [conBasis_zero]
    have hbij : (MvPolynomial.boundedDegreeFinset (Fin 2) 1).card =
        Fintype.card (BoundedDegreeIndex (Fin 2) 1) := by
      let emb : BoundedDegreeIndex (Fin 2) 1 ↪ Fin 2 →₀ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
      have hset : MvPolynomial.boundedDegreeFinset (Fin 2) 1 =
          (Finset.univ : Finset (BoundedDegreeIndex (Fin 2) 1)).map emb := by
        ext α; simp [mem_boundedDegreeFinset_iff, emb]
      rw [hset, Finset.card_map, Finset.card_univ]
    rw [hbij, card_boundedDegreeIndex, Fintype.card_fin]
    decide
  have hcard1 : (conBasis g 1 1).card = 1 := by
    have hsub : polyHalfDegree (g 0) = 1 := by
      refine le_antisymm hg_deg ?_
      by_contra hlt
      have h0 : polyHalfDegree (g 0) = 0 := by omega
      have hd0 : (g 0).totalDegree = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [h0] using totalDegree_le_two_mul_polyHalfDegree (g 0))
      have hc : (g 0).coeff (Finsupp.single 0 2) = 0 :=
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by simp [hd0])
      have hc1 : (g 0).coeff (Finsupp.single 0 2) = -1 := by
        rw [← lcoeff_apply]
        change lcoeff ℝ (Finsupp.single 0 2)
          (1 - ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2)) = -1
        rw [map_sub, map_add, lcoeff_apply, lcoeff_apply, lcoeff_apply, coeff_one,
          coeff_X_pow, coeff_X_pow]
        have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by
          have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h; simp at this
        have h10 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := fun h ↦ by
          have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h; simp at this
        simp [h00, h10]
      linarith
    have hset : conBasis g 1 1 = {0} := by
      ext α
      rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, conBasis_succ, hsub, Nat.sub_self,
        mem_boundedDegreeFinset_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ eq_zero_of_degree_eq_zero (Nat.eq_zero_of_le_zero h), fun h ↦ by simp [h]⟩
    rw [hset, Finset.card_singleton]
  have hstab : tssosConStabOrder g 1 = 11 := by
    rw [tssosConStabOrder_def, Fin.sum_univ_two, hcard0, hcard1]
    norm_num
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have he0_mem : e0 ∈ conBasis g 1 0 := by
    rw [conBasis_zero, mem_boundedDegreeFinset_iff]; simp [e0]
  have he1_mem : e1 ∈ conBasis g 1 0 := by
    rw [conBasis_zero, mem_boundedDegreeFinset_iff]; simp [e1]
  have hnot_sparse : tssosConMatrix f g 1 1 0 ≠ Matrix.of 1 := by
    intro heq
    have h01 := congrFun (congrFun heq ⟨e0, he0_mem⟩) ⟨e1, he1_mem⟩
    have h1_eq : (Matrix.of 1 : Matrix (conBasis g 1 0) (conBasis g 1 0) ℝ)
        ⟨e0, he0_mem⟩ ⟨e1, he1_mem⟩ = 1 := rfl
    rw [h1_eq, blockClosure_tssosConMatrix, Matrix.blockClosure_apply_eq_one_iff] at h01
    have hnot_adj : ∀ β γ : conBasis g 1 0,
        Matrix.adjRel (tssosConExtMatrix g (conBasis g 1 0)
          (tssosConUnionSupp (tssosConSupp f g 1 0)) 0) β γ →
        (β.1 0 % 2 = γ.1 0 % 2 ∧ β.1 1 % 2 = γ.1 1 % 2) := by
      intro β γ hadj
      rw [Matrix.adjRel_iff, tssosConExtMatrix_apply_eq_one_iff] at hadj
      obtain ⟨α, hα, hU⟩ := hadj
      have hα0 : α = 0 := by
        rw [conPolyExt_zero, MvPolynomial.support_one, Finset.mem_singleton] at hα; exact hα
      subst hα0
      rw [zero_add, mem_tssosConUnionSupp_iff] at hU
      obtain ⟨j, hj⟩ := hU
      have hj0 : j = 0 := by
        fin_cases j
        · rfl
        · simp only [Fin.mk_one, tssosConSupp_zero] at hj
          rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, tssosConInitSupps_succ] at hj
          exact absurd hj (Finset.notMem_empty _)
      subst hj0
      rw [tssosConSupp_zero, mem_tssosConInitSupps_zero_iff] at hj
      have hsum_even : ∀ i : Fin 2, (β.1 + γ.1) i % 2 = 0 := by
        rcases hj with hf_mem | ⟨_, hg_mem⟩ | ⟨δ, _, hδ⟩
        · have hc : lcoeff ℝ (β.1 + γ.1) f ≠ 0 := MvPolynomial.mem_support_iff.mp hf_mem
          change lcoeff ℝ (β.1 + γ.1)
            ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ≠ 0 at hc
          rw [map_add, lcoeff_apply, lcoeff_apply, coeff_X_pow, coeff_X_pow] at hc
          intro i
          by_cases h0 : β.1 + γ.1 = Finsupp.single 0 2
          · rw [h0]; fin_cases i <;> simp
          · by_cases h1 : β.1 + γ.1 = Finsupp.single 1 2
            · rw [h1]; fin_cases i <;> simp
            · simp [Ne.symm h0, Ne.symm h1] at hc
        · have hc : lcoeff ℝ (β.1 + γ.1) (g 0) ≠ 0 := MvPolynomial.mem_support_iff.mp hg_mem
          change lcoeff ℝ (β.1 + γ.1)
            (1 - ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2)) ≠ 0 at hc
          rw [map_sub, map_add, lcoeff_apply, lcoeff_apply, lcoeff_apply, coeff_one,
            coeff_X_pow, coeff_X_pow] at hc
          intro i
          by_cases h0 : β.1 + γ.1 = 0
          · rw [h0]; simp
          · by_cases h1 : β.1 + γ.1 = Finsupp.single 0 2
            · rw [h1]; fin_cases i <;> simp
            · by_cases h2 : β.1 + γ.1 = Finsupp.single 1 2
              · rw [h2]; fin_cases i <;> simp
              · simp [Ne.symm h0, Ne.symm h1, Ne.symm h2] at hc
        · rw [← hδ]
          intro i
          simp only [two_nsmul, Finsupp.add_apply]
          omega
      exact ⟨by have := hsum_even 0; simp only [Finsupp.add_apply] at this; omega,
        by have := hsum_even 1; simp only [Finsupp.add_apply] at this; omega⟩
    have htr_even : ∀ β γ : conBasis g 1 0,
        Relation.TransGen (Matrix.adjRel (tssosConExtMatrix g (conBasis g 1 0)
          (tssosConUnionSupp (tssosConSupp f g 1 0)) 0)) β γ →
        (β.1 0 % 2 = γ.1 0 % 2 ∧ β.1 1 % 2 = γ.1 1 % 2) := by
      intro β γ htr
      induction htr with
      | single h => exact hnot_adj β _ h
      | @tail b c _ hbc ih =>
        have hbc' := hnot_adj b c hbc
        exact ⟨ih.1.trans hbc'.1, ih.2.trans hbc'.2⟩
    have hmod := (htr_even ⟨e0, he0_mem⟩ ⟨e1, he1_mem⟩ h01).1
    simp [e0, e1] at hmod
  let y0 : (Fin 2 →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 1 else 0
  have hy0_eq : y0 = fun α ↦ eval (0 : Fin 2 → ℝ) (monomial α 1) := by
    ext α
    by_cases hα : α = 0
    · subst hα; simp [y0]
    · have hne : ∃ i : Fin 2, α i ≠ 0 := by
        by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hne
      have hev0 : eval (0 : Fin 2 → ℝ) (monomial α (1 : ℝ)) = 0 := by
        rw [eval_monomial, one_mul]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) (by simp [zero_pow hi])
      simp only [y0, hα, ↓reduceIte, hev0]
  have hy0_feas : y0 ∈ lasserreMomentFeasibleSet g 1 := by
    rw [hy0_eq]
    exact eval_mem_lasserreMomentFeasibleSet 1 fun _ ↦ by simp [g]
  have hy0_obj : conRieszMap y0 f = 0 := by
    rw [hy0_eq, conRieszMap_eval]; simp [f]
  have hlb_all : ∀ k ≥ 1, (0 : EReal) ≤ tssosConMomentOptVal f g 1 k := by
    intro k _
    rw [le_tssosConMomentOptVal_iff]
    intro y hy
    have hdiag0 : 0 ≤ (tssosConMatrix f g 1 k 0 ⊙
        basisLocalizingMatrix (conBasis g 1 0) (conPolyExt g 0) (conRieszMap y))
        ⟨e0, he0_mem⟩ ⟨e0, he0_mem⟩ :=
      diag_nonneg_of_posSemidef (hy.2 0) ⟨e0, he0_mem⟩
    have hdiag1 : 0 ≤ (tssosConMatrix f g 1 k 0 ⊙
        basisLocalizingMatrix (conBasis g 1 0) (conPolyExt g 0) (conRieszMap y))
        ⟨e1, he1_mem⟩ ⟨e1, he1_mem⟩ :=
      diag_nonneg_of_posSemidef (hy.2 0) ⟨e1, he1_mem⟩
    simp only [Matrix.hadamard_apply, diag_tssosConMatrix_zero, one_mul,
      basisLocalizingMatrix_apply, conPolyExt_zero, one_mul, conRieszMap_monomial] at hdiag0 hdiag1
    have hf_val : conRieszMap y f = y (e0 + e0) + y (e1 + e1) := by
      simp only [f, map_add, sq, X, monomial_mul_monomial, mul_one, conRieszMap_monomial, one_mul,
        e0, e1]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hval1 : tssosConMomentOptVal f g 1 1 = 0 := le_antisymm
    ((tssosConMomentOptVal_le_of_mem
      (lasserreMomentFeasibleSet_subset_tssosConMomentFeasibleSet f g 1 1 hy0_feas)).trans_eq
        (by simp [hy0_obj]))
    (hlb_all 1 le_rfl)
  have hstab_val : tssosConMomentStabilizedVal f g 1 = 0 :=
    (tssosConMomentStabilizedVal_eq_lasserreMomentOptVal hf_deg).trans <|
      le_antisymm ((lasserreMomentOptVal_le_of_mem hy0_feas).trans_eq (by simp [hy0_obj]))
        ((tssosConMomentOptVal_le_lasserreMomentOptVal f g 1 1).trans' (hlb_all 1 le_rfl))
  have hlas_val : lasserreMomentOptVal f g 1 = 0 :=
    (tssosConMomentStabilizedVal_eq_lasserreMomentOptVal hf_deg).symm.trans hstab_val
  exact ⟨hf_deg, hg_deg, hstab, hnot_sparse, hy0_feas, hval1, hstab_val, hlas_val⟩

/-- Sharpness witness for `polyHalfDegree f ≤ dHat`: for `f = X 0 ^ 4` in one variable,
empty constraint family `g = Fin.elim0`, and relaxation order `dHat = 1 < polyHalfDegree f`,
`Finsupp.single 0 4 ∈ f.support` cannot be decomposed as `β + γ` in `conBasis g 1 0`,
and consequently `¬ (f.support ⊆ tssosConSupp f g 1 k 0)` for every `k ≥ 1`. -/
theorem not_support_subset_tssosConSupp_of_lt_polyHalfDegree :
    let f : MvPolynomial (Fin 1) ℝ := X 0 ^ 4
    let g : Fin 0 → MvPolynomial (Fin 1) ℝ := Fin.elim0
    1 < polyHalfDegree f ∧
      Finsupp.single (0 : Fin 1) 4 ∈ f.support ∧
      (¬ ∃ β ∈ conBasis g 1 0, ∃ γ ∈ conBasis g 1 0, β + γ = Finsupp.single 0 4) ∧
      ∀ k : ℕ, 1 ≤ k → ¬ (f.support ⊆ tssosConSupp f g 1 k 0) := by
  intro f g
  have hf_eq : f = monomial (Finsupp.single (0 : Fin 1) 4) (1 : ℝ) := by
    simp [f, X, monomial_pow]
  have hsupp : Finsupp.single (0 : Fin 1) 4 ∈ f.support := by
    rw [hf_eq, MvPolynomial.support_monomial]
    simp
  have hdeg : 1 < polyHalfDegree f := by
    have h4 : (Finsupp.single (0 : Fin 1) 4).degree ≤ f.totalDegree :=
      MvPolynomial.le_totalDegree hsupp
    rw [Finsupp.degree_single] at h4
    rw [polyHalfDegree_def]
    omega
  have hnot_sum : ¬ ∃ β ∈ conBasis g 1 0, ∃ γ ∈ conBasis g 1 0,
      β + γ = Finsupp.single 0 4 := by
    rintro ⟨β, hβ, γ, hγ, heq⟩
    rw [conBasis_zero, mem_boundedDegreeFinset_iff] at hβ hγ
    have hd := congrArg Finsupp.degree heq
    rw [map_add, Finsupp.degree_single] at hd
    omega
  refine ⟨hdeg, hsupp, hnot_sum, fun k hk hsub ↦ ?_⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hmem := hsub hsupp
  rw [mem_tssosConSupp_succ_iff] at hmem
  obtain ⟨α, hα, β, γ, -, hsum⟩ := hmem
  have hα0 : α = 0 := by
    rw [conPolyExt_zero, MvPolynomial.support_one, Finset.mem_singleton] at hα
    exact hα
  subst hα0
  rw [zero_add] at hsum
  exact hnot_sum ⟨β.1, β.2, γ.1, γ.2, hsum⟩

end Witnesses

end PaperLib.Optimization.SumOfSquares
