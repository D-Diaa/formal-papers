module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin

/-!
# Symmetric Galerkin Pythagorean Telescoping and Single-Step Coercive Bounds

This module formalizes exact `B`-Pythagorean telescoping and ambient-norm quasi-orthogonality
(`C_orth = 1`, `δ = 1`) for symmetric coercive bilinear forms on nested sequences of complete
subspaces of a real Hilbert space, the unconditional single-step (`N = 0`) increment bound
`(c_bnd / c_ell) ^ 2` for general (possibly nonsymmetric) coercive forms, and the planar
skew-advection sharpness counterexample refuting `(C_orth, δ) = (1, 1)` for nonsymmetric coercive
forms, all proved under standard Lean axioms.

## Main declarations

* `IsCoercive.sum_apply_galerkinProjector_sub_eq_of_symm`,
  `IsCoercive.sum_apply_galerkinProjector_sub_le_of_symm`,
  `IsCoercive.sum_norm_galerkinProjector_sub_sq_le_of_symm`,
  `IsCoercive.sum_apply_galerkinSolution_sub_eq_of_symm`,
  `IsCoercive.sum_apply_galerkinSolution_sub_le_of_symm`,
  `IsCoercive.sum_norm_galerkinSolution_sub_sq_le_of_symm`: exact `B`-Pythagorean telescoping
  identity and ambient-norm quasi-orthogonality (`δ = 1`) for symmetric coercive forms, proved in
  standard Lean axioms.
* `IsCoercive.norm_galerkinProjector_sub_galerkinProjector_le`,
  `IsCoercive.norm_galerkinProjector_sub_galerkinProjector_sq_le`,
  `IsCoercive.norm_galerkinSolution_sub_galerkinSolution_sq_le`: unconditional single-step (`N = 0`)
  increment bound `(c_bnd / c_ell) ^ 2` for arbitrary coercive forms on nested complete subspaces,
  proved under standard Lean axioms.
* `ContinuousLinearMap.exists_nonsymmetric_quasiOrthogonality_counterexample`: planar
  skew-advection counterexample (`planarSkewAdvectionBilin 2` on `EuclideanSpace ℝ (Fin 2)`) with
  `‖u₁ - u₀‖ ^ 2 + ‖u₂ - u₁‖ ^ 2 = 9` and `‖u - u₀‖ ^ 2 = 1`, refuting `(C_orth, δ) = (1, 1)` for
  nonsymmetric coercive forms under standard Lean axioms.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace IsCoercive

/-! ### 1. Symmetric Pythagorean Telescoping and Single-Step Increment Bounds -/

section SymmetricAndSingleStep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- **Symmetric `B`-Pythagorean telescoping identity**: for a symmetric coercive continuous
bilinear form `B` and any monotone sequence `X : ℕ → Submodule ℝ V` of complete subspaces, the sum
of the `B`-energies of consecutive Galerkin increments from level `ℓ` to `ℓ + N + 1` equals the
drop in `B`-energy error between `X ℓ` and `X (ℓ + N + 1)`. -/
theorem sum_apply_galerkinProjector_sub_eq_of_symm (hB : IsCoercive B)
    (hSymm : ∀ v w : V, B v w = B w v) {X : ℕ → Submodule ℝ V} (hX_mono : Monotone X)
    (hX_compl : ∀ m : ℕ, CompleteSpace (X m)) (u : V) (ℓ N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        B (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u)
          (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u) =
      B (u - hB.galerkinProjector (X ℓ) u) (u - hB.galerkinProjector (X ℓ) u) -
        B (u - hB.galerkinProjector (X (ℓ + N + 1)) u)
          (u - hB.galerkinProjector (X (ℓ + N + 1)) u) := by
  let e : ℕ → ℝ := fun k ↦
    B (u - hB.galerkinProjector (X (ℓ + k)) u) (u - hB.galerkinProjector (X (ℓ + k)) u)
  have hstep : ∀ k : ℕ,
      B (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u)
        (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u) =
        e k - e (k + 1) := by
    intro k
    have hmem : hB.galerkinProjector (X (ℓ + k)) u ∈ X (ℓ + k + 1) :=
      hX_mono (Nat.le_succ (ℓ + k)) (hB.galerkinProjector_mem (X (ℓ + k)) u)
    have hpyth := hB.apply_sub_self_eq_add_of_symm (X (ℓ + k + 1)) hSymm u hmem
    change _ = B (u - hB.galerkinProjector (X (ℓ + k)) u)
        (u - hB.galerkinProjector (X (ℓ + k)) u) -
      B (u - hB.galerkinProjector (X (ℓ + k + 1)) u)
        (u - hB.galerkinProjector (X (ℓ + k + 1)) u)
    linarith
  calc
    ∑ k ∈ Finset.range (N + 1),
        B (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u)
          (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u)
      = ∑ k ∈ Finset.range (N + 1), (e k - e (k + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ hstep k
    _ = e 0 - e (N + 1) := Finset.sum_range_sub' e (N + 1)
    _ = B (u - hB.galerkinProjector (X ℓ) u) (u - hB.galerkinProjector (X ℓ) u) -
          B (u - hB.galerkinProjector (X (ℓ + N + 1)) u)
            (u - hB.galerkinProjector (X (ℓ + N + 1)) u) := by
        simp only [e, add_zero, Nat.add_assoc]

/-- **Symmetric `B`-energy quasi-orthogonality** (`C_orth = 1`, `δ = 1`): for a symmetric coercive
continuous bilinear form `B` and a monotone sequence `X` of complete subspaces, the `B`-energy sum
of consecutive Galerkin increments is bounded above by the initial `B`-energy error on `X ℓ`. -/
theorem sum_apply_galerkinProjector_sub_le_of_symm (hB : IsCoercive B)
    (hSymm : ∀ v w : V, B v w = B w v) {X : ℕ → Submodule ℝ V} (hX_mono : Monotone X)
    (hX_compl : ∀ m : ℕ, CompleteSpace (X m)) (u : V) (ℓ N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        B (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u)
          (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u) ≤
      B (u - hB.galerkinProjector (X ℓ) u) (u - hB.galerkinProjector (X ℓ) u) := by
  rw [hB.sum_apply_galerkinProjector_sub_eq_of_symm hSymm hX_mono hX_compl u ℓ N]
  linarith [hB.apply_self_nonneg (u - hB.galerkinProjector (X (ℓ + N + 1)) u)]

/-- **Symmetric ambient-norm quasi-orthogonality**: if `B` is symmetric with coercivity constant
`c_ell > 0` and continuity bound `c_bnd`, then the sum of squared norms of consecutive Galerkin
increments is bounded by `(c_bnd / c_ell) * ‖u - P_{X ℓ} u‖ ^ 2` uniformly in `N`. -/
theorem sum_norm_galerkinProjector_sub_sq_le_of_symm (hB : IsCoercive B)
    (hSymm : ∀ v w : V, B v w = B w v) {c_ell c_bnd : ℝ} (hc_ell : 0 < c_ell)
    (hcoer : ∀ v : V, c_ell * ‖v‖ ^ 2 ≤ B v v)
    (hbnd : ∀ v w : V, |B v w| ≤ c_bnd * ‖v‖ * ‖w‖)
    {X : ℕ → Submodule ℝ V} (hX_mono : Monotone X)
    (hX_compl : ∀ m : ℕ, CompleteSpace (X m)) (u : V) (ℓ N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        ‖hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u‖ ^ 2 ≤
      (c_bnd / c_ell) * ‖u - hB.galerkinProjector (X ℓ) u‖ ^ 2 := by
  set e_ℓ : V := u - hB.galerkinProjector (X ℓ) u
  have hsum_coer :
      c_ell * ∑ k ∈ Finset.range (N + 1),
          ‖hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1),
          B (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u)
            (hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hcoer _
  have hB_le : B e_ℓ e_ℓ ≤ c_bnd * ‖e_ℓ‖ ^ 2 := by
    calc
      B e_ℓ e_ℓ ≤ |B e_ℓ e_ℓ| := le_abs_self _
      _ ≤ c_bnd * ‖e_ℓ‖ * ‖e_ℓ‖ := hbnd e_ℓ e_ℓ
      _ = c_bnd * ‖e_ℓ‖ ^ 2 := by ring
  have hchain :
      c_ell * ∑ k ∈ Finset.range (N + 1),
          ‖hB.galerkinProjector (X (ℓ + k + 1)) u - hB.galerkinProjector (X (ℓ + k)) u‖ ^ 2 ≤
        c_bnd * ‖e_ℓ‖ ^ 2 :=
    hsum_coer.trans ((hB.sum_apply_galerkinProjector_sub_le_of_symm hSymm hX_mono hX_compl u ℓ N
      ).trans hB_le)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_ell]
  linarith

/-- **Single-step Galerkin increment bound** (norm form): for any nested pair `W₁ ≤ W₂` of complete
subspaces and any (possibly nonsymmetric) coercive continuous bilinear form `B` with coercivity
constant `c_ell > 0` and continuity constant `c_bnd ≥ 0`,
`‖P_{W₂} u - P_{W₁} u‖ ≤ (c_bnd / c_ell) * ‖u - P_{W₁} u‖`. -/
theorem norm_galerkinProjector_sub_galerkinProjector_le (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₁] [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    {c_ell c_bnd : ℝ} (hc_ell : 0 < c_ell) (hc_bnd : 0 ≤ c_bnd)
    (hcoer : ∀ v : V, c_ell * ‖v‖ ^ 2 ≤ B v v)
    (hbnd : ∀ v w : V, |B v w| ≤ c_bnd * ‖v‖ * ‖w‖) (u : V) :
    ‖hB.galerkinProjector W₂ u - hB.galerkinProjector W₁ u‖ ≤
      (c_bnd / c_ell) * ‖u - hB.galerkinProjector W₁ u‖ := by
  set d : V := hB.galerkinProjector W₂ u - hB.galerkinProjector W₁ u
  set e₁ : V := u - hB.galerkinProjector W₁ u
  rcases eq_or_lt_of_le (norm_nonneg d) with hd | hd
  · rw [← hd]
    exact mul_nonneg (div_nonneg hc_bnd hc_ell.le) (norm_nonneg e₁)
  · have hd_mem : d ∈ W₂ :=
      W₂.sub_mem (hB.galerkinProjector_mem W₂ u) (hW (hB.galerkinProjector_mem W₁ u))
    have horth : B d d = B e₁ d := by
      have h1 : B (hB.galerkinProjector W₂ u) d = B u d :=
        hB.apply_galerkinProjector_eq W₂ u hd_mem
      simp only [d, e₁, map_sub, sub_apply] at h1 ⊢
      linarith
    have h1 : c_ell * ‖d‖ * ‖d‖ ≤ c_bnd * ‖e₁‖ * ‖d‖ := by
      calc
        c_ell * ‖d‖ * ‖d‖ = c_ell * ‖d‖ ^ 2 := by ring
        _ ≤ B d d := hcoer d
        _ = B e₁ d := horth
        _ ≤ |B e₁ d| := le_abs_self _
        _ ≤ c_bnd * ‖e₁‖ * ‖d‖ := hbnd e₁ d
    have h2 : c_ell * ‖d‖ ≤ c_bnd * ‖e₁‖ := le_of_mul_le_mul_right h1 hd
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_ell]
    linarith

/-- **Unconditional single-step (`N = 0`) squared increment bound**: for any nested pair `W₁ ≤ W₂`
of complete subspaces and any (possibly nonsymmetric) coercive continuous bilinear form `B` with
coercivity constant `c_ell > 0` and continuity constant `c_bnd ≥ 0`,
`‖P_{W₂} u - P_{W₁} u‖ ^ 2 ≤ (c_bnd / c_ell) ^ 2 * ‖u - P_{W₁} u‖ ^ 2`. -/
theorem norm_galerkinProjector_sub_galerkinProjector_sq_le (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₁] [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    {c_ell c_bnd : ℝ} (hc_ell : 0 < c_ell) (hc_bnd : 0 ≤ c_bnd)
    (hcoer : ∀ v : V, c_ell * ‖v‖ ^ 2 ≤ B v v)
    (hbnd : ∀ v w : V, |B v w| ≤ c_bnd * ‖v‖ * ‖w‖) (u : V) :
    ‖hB.galerkinProjector W₂ u - hB.galerkinProjector W₁ u‖ ^ 2 ≤
      (c_bnd / c_ell) ^ 2 * ‖u - hB.galerkinProjector W₁ u‖ ^ 2 := by
  have h := hB.norm_galerkinProjector_sub_galerkinProjector_le hW hc_ell hc_bnd hcoer hbnd u
  calc
    ‖hB.galerkinProjector W₂ u - hB.galerkinProjector W₁ u‖ ^ 2
      ≤ ((c_bnd / c_ell) * ‖u - hB.galerkinProjector W₁ u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = (c_bnd / c_ell) ^ 2 * ‖u - hB.galerkinProjector W₁ u‖ ^ 2 := mul_pow _ _ 2

end SymmetricAndSingleStep

section CompleteSymmetricAndSingleStep

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- **Symmetric `B`-Pythagorean telescoping identity** in terms of discrete Galerkin solutions
`hB.galerkinSolution (X m) F` and the exact Lax–Milgram solution `hB.solutionOfFunctional F`. -/
theorem sum_apply_galerkinSolution_sub_eq_of_symm (hB : IsCoercive B)
    (hSymm : ∀ v w : V, B v w = B w v) {X : ℕ → Submodule ℝ V} (hX_mono : Monotone X)
    (hX_compl : ∀ m : ℕ, CompleteSpace (X m)) (F : StrongDual ℝ V) (ℓ N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        B ((hB.galerkinSolution (X (ℓ + k + 1)) F : V) -
            (hB.galerkinSolution (X (ℓ + k)) F : V))
          ((hB.galerkinSolution (X (ℓ + k + 1)) F : V) -
            (hB.galerkinSolution (X (ℓ + k)) F : V)) =
      B (hB.solutionOfFunctional F - (hB.galerkinSolution (X ℓ) F : V))
          (hB.solutionOfFunctional F - (hB.galerkinSolution (X ℓ) F : V)) -
        B (hB.solutionOfFunctional F - (hB.galerkinSolution (X (ℓ + N + 1)) F : V))
          (hB.solutionOfFunctional F - (hB.galerkinSolution (X (ℓ + N + 1)) F : V)) := by
  simpa only [hB.coe_galerkinSolution_eq_galerkinProjector _ F] using
    hB.sum_apply_galerkinProjector_sub_eq_of_symm hSymm hX_mono hX_compl
      (hB.solutionOfFunctional F) ℓ N

/-- **Symmetric `B`-energy quasi-orthogonality** in terms of discrete Galerkin solutions
`hB.galerkinSolution (X m) F` and the exact Lax–Milgram solution `hB.solutionOfFunctional F`. -/
theorem sum_apply_galerkinSolution_sub_le_of_symm (hB : IsCoercive B)
    (hSymm : ∀ v w : V, B v w = B w v) {X : ℕ → Submodule ℝ V} (hX_mono : Monotone X)
    (hX_compl : ∀ m : ℕ, CompleteSpace (X m)) (F : StrongDual ℝ V) (ℓ N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        B ((hB.galerkinSolution (X (ℓ + k + 1)) F : V) -
            (hB.galerkinSolution (X (ℓ + k)) F : V))
          ((hB.galerkinSolution (X (ℓ + k + 1)) F : V) -
            (hB.galerkinSolution (X (ℓ + k)) F : V)) ≤
      B (hB.solutionOfFunctional F - (hB.galerkinSolution (X ℓ) F : V))
        (hB.solutionOfFunctional F - (hB.galerkinSolution (X ℓ) F : V)) := by
  simpa only [hB.coe_galerkinSolution_eq_galerkinProjector _ F] using
    hB.sum_apply_galerkinProjector_sub_le_of_symm hSymm hX_mono hX_compl
      (hB.solutionOfFunctional F) ℓ N

/-- **Symmetric ambient-norm quasi-orthogonality** in terms of `hB.galerkinSolution` and
`hB.solutionOfFunctional`. -/
theorem sum_norm_galerkinSolution_sub_sq_le_of_symm (hB : IsCoercive B)
    (hSymm : ∀ v w : V, B v w = B w v) {c_ell c_bnd : ℝ} (hc_ell : 0 < c_ell)
    (hcoer : ∀ v : V, c_ell * ‖v‖ ^ 2 ≤ B v v)
    (hbnd : ∀ v w : V, |B v w| ≤ c_bnd * ‖v‖ * ‖w‖)
    {X : ℕ → Submodule ℝ V} (hX_mono : Monotone X)
    (hX_compl : ∀ m : ℕ, CompleteSpace (X m)) (F : StrongDual ℝ V) (ℓ N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        ‖(hB.galerkinSolution (X (ℓ + k + 1)) F : V) -
          (hB.galerkinSolution (X (ℓ + k)) F : V)‖ ^ 2 ≤
      (c_bnd / c_ell) * ‖hB.solutionOfFunctional F - (hB.galerkinSolution (X ℓ) F : V)‖ ^ 2 := by
  simpa only [hB.coe_galerkinSolution_eq_galerkinProjector _ F] using
    hB.sum_norm_galerkinProjector_sub_sq_le_of_symm hSymm hc_ell hcoer hbnd hX_mono hX_compl
      (hB.solutionOfFunctional F) ℓ N

/-- **Unconditional single-step (`N = 0`) squared increment bound** in terms of
`hB.galerkinSolution` and `hB.solutionOfFunctional`. -/
theorem norm_galerkinSolution_sub_galerkinSolution_sq_le (hB : IsCoercive B)
    {W₁ W₂ : Submodule ℝ V} [CompleteSpace W₁] [CompleteSpace W₂] (hW : W₁ ≤ W₂)
    {c_ell c_bnd : ℝ} (hc_ell : 0 < c_ell) (hc_bnd : 0 ≤ c_bnd)
    (hcoer : ∀ v : V, c_ell * ‖v‖ ^ 2 ≤ B v v)
    (hbnd : ∀ v w : V, |B v w| ≤ c_bnd * ‖v‖ * ‖w‖) (F : StrongDual ℝ V) :
    ‖(hB.galerkinSolution W₂ F : V) - (hB.galerkinSolution W₁ F : V)‖ ^ 2 ≤
      (c_bnd / c_ell) ^ 2 * ‖hB.solutionOfFunctional F - (hB.galerkinSolution W₁ F : V)‖ ^ 2 := by
  simpa only [hB.coe_galerkinSolution_eq_galerkinProjector _ F] using
    hB.norm_galerkinProjector_sub_galerkinProjector_sq_le hW hc_ell hc_bnd hcoer hbnd
      (hB.solutionOfFunctional F)

end CompleteSymmetricAndSingleStep

end IsCoercive

/-! ### 2. Nonsymmetric Sharpness Counterexample Refuting `(C_orth, δ) = (1, 1)` -/

namespace ContinuousLinearMap

section NonsymmetricSharpness

private def planarNestedSubspaces : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2))
  | 0 => ⊥
  | 1 => ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  | _ + 2 => ⊤

private lemma monotone_planarNestedSubspaces : Monotone planarNestedSubspaces := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  match n with
  | 0 => exact bot_le
  | 1 => exact le_top
  | _ + 2 => exact le_rfl

/-- **Failure of `(C_orth, δ) = (1, 1)` for nonsymmetric coercive forms**: on
`EuclideanSpace ℝ (Fin 2)`, the skew-perturbed coercive bilinear form `planarSkewAdvectionBilin 2`
and the nested sequence `X 0 = ⊥`, `X 1 = ℝ ∙ e₀`, `X (m + 2) = ⊤` with target `u = e₁` satisfy
`IsCoercive B`, `Monotone X`, `∀ m, CompleteSpace (X m)`,
`‖u₁ - u₀‖ ^ 2 + ‖u₂ - u₁‖ ^ 2 = 9`, and `‖u - u₀‖ ^ 2 = 1`, strictly violating the symmetric
quasi-orthogonality constant `(C_orth, δ) = (1, 1)` at `ℓ = 0, N = 1`. -/
theorem exists_nonsymmetric_quasiOrthogonality_counterexample :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (hB : IsCoercive B)
      (X : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (u : EuclideanSpace ℝ (Fin 2)),
      (∀ v, ‖v‖ ^ 2 ≤ B v v) ∧
      Monotone X ∧
      (∀ m : ℕ, CompleteSpace (X m)) ∧
      ‖hB.galerkinProjector (X 1) u - hB.galerkinProjector (X 0) u‖ ^ 2 +
        ‖hB.galerkinProjector (X 2) u - hB.galerkinProjector (X 1) u‖ ^ 2 = 9 ∧
      ‖u - hB.galerkinProjector (X 0) u‖ ^ 2 = 1 ∧
      ¬ (∑ k ∈ Finset.range (1 + 1),
          ‖hB.galerkinProjector (X (0 + k + 1)) u -
            hB.galerkinProjector (X (0 + k)) u‖ ^ 2 ≤
          (1 : ℝ) * ((1 + 1 : ℝ) ^ (1 - (1 : ℝ))) *
            ‖u - hB.galerkinProjector (X 0) u‖ ^ 2) := by
  let B := planarSkewAdvectionBilin 2
  let hB := isCoercive_planarSkewAdvectionBilin 2
  let X := planarNestedSubspaces
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hu₀ : hB.galerkinProjector (X 0) u = 0 := by
    have hmem := hB.galerkinProjector_mem (X 0) u
    rwa [show X 0 = ⊥ from rfl, Submodule.mem_bot] at hmem
  have hu₁ : hB.galerkinProjector (X 1) u = (2 : ℝ) • e₀ :=
    galerkinProjector_planarSkewAdvectionBilin_single_one 2
  have hu₂ : hB.galerkinProjector (X 2) u = u :=
    hB.galerkinProjector_of_mem (X 2) Submodule.mem_top
  have he₀ : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [e₀]
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [u]
  have hstep₀ : ‖hB.galerkinProjector (X 1) u - hB.galerkinProjector (X 0) u‖ ^ 2 = 4 := by
    rw [hu₁, hu₀, sub_zero, norm_smul, he₀]
    norm_num
  have hstep₁ : ‖hB.galerkinProjector (X 2) u - hB.galerkinProjector (X 1) u‖ ^ 2 = 5 := by
    rw [hu₂]
    have hnorm := norm_sub_galerkinProjector_planarSkewAdvectionBilin_single_one 2
    change ‖u - hB.galerkinProjector (X 1) u‖ = Real.sqrt (1 + 2 ^ 2) at hnorm
    rw [hnorm, Real.sq_sqrt (by positivity)]
    norm_num
  have herr₀ : ‖u - hB.galerkinProjector (X 0) u‖ ^ 2 = 1 := by
    rw [hu₀, sub_zero, hu_norm, one_pow]
  have hsum9 :
      ‖hB.galerkinProjector (X 1) u - hB.galerkinProjector (X 0) u‖ ^ 2 +
        ‖hB.galerkinProjector (X 2) u - hB.galerkinProjector (X 1) u‖ ^ 2 = 9 := by
    linarith
  refine ⟨B, hB, X, u, fun v ↦ (planarSkewAdvectionBilin_apply_self 2 v).ge,
    monotone_planarNestedSubspaces, fun _ ↦ inferInstance, hsum9, herr₀, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_add, Nat.reduceAdd, sub_self, Real.rpow_zero, mul_one, one_mul]
  linarith

end NonsymmetricSharpness

end ContinuousLinearMap

end
