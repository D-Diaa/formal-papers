module

public import PaperLib.NumericalAnalysis.TimeIntegration.GaussCollocation
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Dynamics.Flow.Variational

/-!
# Symplectic Collocation, Time-Reversibility, $\mu$-Parametrization, and Alekseev–Gröbner Order

Structural geometric-integration theory for symmetric and symplectic Runge–Kutta collocation
methods:

1. **Symmetric nodes & time-reversible tableaus**: reflection symmetry of shifted Legendre
   polynomials and `Quadrature.gaussLegendreUnitNodes` under `Fin.rev`, symmetry of Lagrange basis
   polynomials under `τ ↦ 1 - τ`, `ButcherTableau.IsSymmetricTableau`, symmetry of symmetric-node
   collocation and `gaussCollocation`, non-autonomous and autonomous backward-step reversibility,
   and Banach-contraction step inversion `T.rkStep (-h) (T.rkStep h y₀) = y₀`.
2. **Symplecticity of $(2M + 1)$-exact collocation & explicit barrier**: Cooper–Lasagni–Sanz-Serna
   symplecticity (`IsSymplecticTableau`) for every injective collocation tableau whose
   interpolatory quadrature rule is exact of degree `2 * M + 1` (in particular all
   `gaussCollocation M`, which are therefore `IsSpecialSymplecticTableau`), together with the
   impossibility of a consistent explicit symplectic Runge–Kutta tableau.
3. **Vandermonde uniqueness & polynomial collocation**: unique solvability of transposed
   Vandermonde moment systems on injective nodes, uniqueness of `(A, b)` from simplifying
   assumptions `B(M + 1)` and `C(M + 1)`, and uniqueness of Banach-valued polynomial collocation
   interpolants.
4. **$\mu$-parametrization (`ButcherTableau.ofMu`)**: stage-flux reformulation
   `μ_{ij} = a_{ij} / b_j`, exact equivalence with `IsStageSolution` / `IsStageSolutionNonauto`,
   and algebraic symplecticity characterization guaranteeing exact symplecticity under
   `μ_{ii} = 1 / 2` and `μ_{ij} = 1 - μ_{ji}` (`i < j`).
5. **Alekseev–Gröbner superconvergence**: exact first-argument time derivative of
   `TauCeti.timeDependentFlow`, the nonlinear Alekseev–Gröbner variation-of-constants integral
   formula, and the resulting order-`d + 1` (`2M + 2 = 2s` for `gaussCollocation M`) local error
   estimate against `TauCeti.timeDependentFlow`.

## Main declarations

* `Lagrange.eval_basis_rev_one_sub`, `Quadrature.gaussLegendreUnitNodes_rev`: node and Lagrange
  basis reflection symmetry under `Fin.rev`.
* `ButcherTableau.IsSymmetricTableau`, `ButcherTableau.collocation_isSymmetricTableau`,
  `ButcherTableau.gaussCollocation_isSymmetricTableau`,
  `ButcherTableau.IsSymmetricTableau.isStageSolutionNonauto_neg`,
  `ButcherTableau.IsSymmetricTableau.isStageSolution_neg`,
  `ButcherTableau.IsSymmetricTableau.rkStep_neg_rkStep`,
  `ButcherTableau.not_isSymmetricTableau_forwardEulerTableau`,
  `ButcherTableau.not_isSymmetricTableau_backwardEulerTableau`.
* `ButcherTableau.collocation_isSymplecticTableau`,
  `ButcherTableau.gaussCollocation_isSymplecticTableau`,
  `ButcherTableau.gaussCollocation_isSpecialSymplecticTableau`,
  `ButcherTableau.eq_zero_weights_of_isExplicit_of_isSymplecticTableau`,
  `ButcherTableau.not_isSymplecticTableau_of_isExplicit_of_isOrderOne`.
* `ButcherTableau.existsUnique_vandermonde_weights`,
  `ButcherTableau.eq_collocation_of_hasQuadratureOrder_of_hasStageOrder`,
  `ButcherTableau.collocationPoly_unique_of_poly`.
* `ButcherTableau.ofMu`, `ButcherTableau.IsStageSolutionMuNonauto`,
  `ButcherTableau.isStageSolutionNonauto_ofMu_iff`, `ButcherTableau.stageOutNonauto_ofMu`,
  `ButcherTableau.isSymplecticTableau_ofMu_iff`,
  `ButcherTableau.isSymplecticTableau_ofMu_of_skewComplement`.
* `NumericalAnalysis.hasDerivAt_timeDependentFlow_fst`,
  `NumericalAnalysis.alekseev_grobner_formula`,
  `ButcherTableau.alekseevGrobnerIntegrand`, `ButcherTableau.contDiff_alekseevGrobnerIntegrand`,
  `ButcherTableau.norm_collocation_stageOut_sub_timeDependentFlow_le`,
  `ButcherTableau.norm_gaussCollocation_stageOut_sub_timeDependentFlow_le`.
-/

@[expose] public section

open scoped Polynomial Topology ContDiff Matrix

/-! ### 1. Symmetric Nodes and Gauss–Legendre Reflection Symmetry -/

namespace Lagrange

/-- Reflection identity for Lagrange basis polynomials on symmetric nodes
`ξ (Fin.rev i) = 1 - ξ i`:
`(Lagrange.basis Finset.univ ξ (Fin.rev r)).eval (1 - τ) =`
`(Lagrange.basis Finset.univ ξ r).eval τ`. -/
theorem eval_basis_rev_one_sub {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : ∀ i : Fin (M + 1), ξ (Fin.rev i) = 1 - ξ i) (r : Fin (M + 1)) (τ : ℝ) :
    (Lagrange.basis Finset.univ ξ (Fin.rev r)).eval (1 - τ) =
      (Lagrange.basis Finset.univ ξ r).eval τ := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  refine Finset.prod_bij (fun j _ ↦ Fin.rev j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun hrev ↦ hj.1 (Fin.rev_injective (by simpa [Fin.rev_rev] using hrev)),
      Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h
    exact Fin.rev_injective h
  · intro j hj
    rw [Finset.mem_erase] at hj
    refine ⟨Fin.rev j, Finset.mem_erase.mpr
      ⟨fun h ↦ hj.1 (Fin.rev_injective (by simpa [Fin.rev_rev] using h)),
        Finset.mem_univ _⟩, Fin.rev_rev j⟩
  · intro j _
    rw [hξ r, hξ j]
    have hden : 1 - ξ r - ξ j = -(ξ r - (1 - ξ j)) := by ring
    have hnum : 1 - τ - ξ j = -(τ - (1 - ξ j)) := by ring
    rw [hden, hnum, inv_neg, neg_mul_neg]

end Lagrange

namespace Quadrature

/-- Reflection symmetry of Gauss–Legendre nodes on `[0, 1]`:
`gaussLegendreUnitNodes M (Fin.rev i) = 1 - gaussLegendreUnitNodes M i`. -/
theorem gaussLegendreUnitNodes_rev (M : ℕ) (i : Fin (M + 1)) :
    gaussLegendreUnitNodes M (Fin.rev i) = 1 - gaussLegendreUnitNodes M i := by
  let η : Fin (M + 1) → ℝ := fun j ↦ 1 - gaussLegendreUnitNodes M (Fin.rev j)
  have hη_mono : StrictMono η := by
    intro a b hab
    dsimp only [η]
    exact sub_lt_sub_left (strictMono_gaussLegendreUnitNodes M (Fin.rev_lt_rev.mpr hab)) 1
  have hη_root : ∀ j : Fin (M + 1), (shiftedLegendreReal (M + 1)).eval (η j) = 0 := by
    intro j
    have hsym := Polynomial.shiftedLegendre_eval_symm (M + 1)
      (1 - gaussLegendreUnitNodes M (Fin.rev j))
    have hroot : (shiftedLegendreReal (M + 1)).eval (gaussLegendreUnitNodes M (Fin.rev j)) = 0 :=
      eval_shiftedLegendreReal_gaussLegendreUnitNodes M (Fin.rev j)
    have haeval : ∀ x : ℝ,
        Polynomial.aeval x (Polynomial.shiftedLegendre (M + 1)) =
          (shiftedLegendreReal (M + 1)).eval x := fun x ↦ by
      rw [shiftedLegendreReal_def, Polynomial.aeval_def, Polynomial.eval_map]
      rfl
    rw [haeval, haeval, show 1 - (1 - gaussLegendreUnitNodes M (Fin.rev j)) =
      gaussLegendreUnitNodes M (Fin.rev j) by ring, hroot, mul_zero] at hsym
    exact hsym
  have hEq : η = gaussLegendreUnitNodes M :=
    eq_gaussLegendreUnitNodes_of_strictMono_roots hη_mono hη_root
  have hi := congrFun hEq (Fin.rev i)
  dsimp only [η] at hi
  rw [Fin.rev_rev] at hi
  exact hi.symm

end Quadrature

/-! ### 2. Time-Reversible Symmetric Butcher Tableaus -/

namespace ButcherTableau

section SymmetricTableau

variable {s : ℕ}

/-- A Butcher tableau `T` is symmetric (time-reversible under stage reversal `Fin.rev`) if
`b_{rev i} = b_i`, `c_{rev i} = 1 - c_i`, and `a_{rev i, rev j} + a_{ij} = b_j` for all `i, j`. -/
def IsSymmetricTableau (T : ButcherTableau s) : Prop :=
  (∀ i : Fin s, T.weights (Fin.rev i) = T.weights i) ∧
    (∀ i : Fin s, T.nodes (Fin.rev i) = 1 - T.nodes i) ∧
    (∀ i j : Fin s, T.matrix (Fin.rev i) (Fin.rev j) + T.matrix i j = T.weights j)

lemma isSymmetricTableau_def (T : ButcherTableau s) :
    T.IsSymmetricTableau =
      ((∀ i : Fin s, T.weights (Fin.rev i) = T.weights i) ∧
        (∀ i : Fin s, T.nodes (Fin.rev i) = 1 - T.nodes i) ∧
        (∀ i j : Fin s, T.matrix (Fin.rev i) (Fin.rev j) + T.matrix i j = T.weights j)) := rfl

@[simp, grind =]
lemma isSymmetricTableau_iff {T : ButcherTableau s} :
    T.IsSymmetricTableau ↔
      (∀ i : Fin s, T.weights (Fin.rev i) = T.weights i) ∧
        (∀ i : Fin s, T.nodes (Fin.rev i) = 1 - T.nodes i) ∧
        (∀ i j : Fin s, T.matrix (Fin.rev i) (Fin.rev j) + T.matrix i j = T.weights j) := Iff.rfl

lemma IsSymmetricTableau.weights_rev {T : ButcherTableau s} (hT : T.IsSymmetricTableau)
    (i : Fin s) : T.weights (Fin.rev i) = T.weights i := hT.1 i

lemma IsSymmetricTableau.nodes_rev {T : ButcherTableau s} (hT : T.IsSymmetricTableau)
    (i : Fin s) : T.nodes (Fin.rev i) = 1 - T.nodes i := hT.2.1 i

lemma IsSymmetricTableau.matrix_rev_add {T : ButcherTableau s} (hT : T.IsSymmetricTableau)
    (i j : Fin s) : T.matrix (Fin.rev i) (Fin.rev j) + T.matrix i j = T.weights j := hT.2.2 i j

lemma IsSymmetricTableau.weights_sub_matrix_rev {T : ButcherTableau s} (hT : T.IsSymmetricTableau)
    (i j : Fin s) : T.weights j - T.matrix i (Fin.rev j) = T.matrix (Fin.rev i) j := by
  have h := hT.matrix_rev_add (Fin.rev i) j
  rw [Fin.rev_rev] at h
  linarith

private lemma polynomial_continuous_eval (p : ℝ[X]) : Continuous fun t : ℝ ↦ p.eval t :=
  p.continuous

/-- Every `(M + 1)`-stage collocation tableau on symmetric nodes `ξ (Fin.rev i) = 1 - ξ i` is
time-reversible symmetric (`IsSymmetricTableau`). -/
theorem collocation_isSymmetricTableau {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : ∀ i : Fin (M + 1), ξ (Fin.rev i) = 1 - ξ i) :
    (collocation ξ).IsSymmetricTableau := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [collocation_weights_apply, collocation_weights_apply]
    have hcongr :
        (∫ τ in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ (Fin.rev i)).eval τ) =
          ∫ τ in (0 : ℝ)..1, (Lagrange.basis Finset.univ ξ i).eval (1 - τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have h := Lagrange.eval_basis_rev_one_sub hξ i (1 - τ)
      simpa using h
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun τ ↦ (Lagrange.basis Finset.univ ξ i).eval τ) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hcomp
    exact hcongr.trans hcomp
  · simpa [collocation_nodes_apply] using hξ i
  · rw [collocation_matrix_apply, collocation_matrix_apply, collocation_weights_apply, hξ i]
    have hcongr :
        (∫ τ in (0 : ℝ)..(1 - ξ i), (Lagrange.basis Finset.univ ξ (Fin.rev j)).eval τ) =
          ∫ τ in (0 : ℝ)..(1 - ξ i), (Lagrange.basis Finset.univ ξ j).eval (1 - τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have h := Lagrange.eval_basis_rev_one_sub hξ j (1 - τ)
      simpa using h
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun τ ↦ (Lagrange.basis Finset.univ ξ j).eval τ)
      (a := (0 : ℝ)) (b := 1 - ξ i) 1
    simp only [sub_sub_cancel, sub_zero] at hcomp
    rw [hcongr, hcomp, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((polynomial_continuous_eval _).intervalIntegrable 0 (ξ i))
      ((polynomial_continuous_eval _).intervalIntegrable (ξ i) 1)

/-- Every `(M + 1)`-stage Gauss–Legendre collocation tableau `gaussCollocation M` is
time-reversible symmetric (`IsSymmetricTableau`). -/
theorem gaussCollocation_isSymmetricTableau (M : ℕ) : (gaussCollocation M).IsSymmetricTableau := by
  rw [gaussCollocation_def]
  exact collocation_isSymmetricTableau (Quadrature.gaussLegendreUnitNodes_rev M)

section TimeReversibility

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Non-autonomous time-reversibility** of a symmetric Butcher tableau: if `Y` solves the stage
equations at `(t₀, h, y₀)` with step output `y₁`, then `fun i ↦ Y (Fin.rev i)` solves the stage
equations at `(t₀ + h, -h, y₁)` with step output `y₀`. -/
theorem IsSymmetricTableau.isStageSolutionNonauto_neg {T : ButcherTableau s}
    (hT : T.IsSymmetricTableau) {f : ℝ → E → E} {t₀ h : ℝ} {y₀ : E} {Y : Fin s → E}
    (hY : T.IsStageSolutionNonauto f t₀ h y₀ Y) :
    T.IsStageSolutionNonauto f (t₀ + h) (-h) (T.stageOutNonauto f t₀ h y₀ Y)
        (fun i ↦ Y (Fin.rev i)) ∧
      T.stageOutNonauto f (t₀ + h) (-h) (T.stageOutNonauto f t₀ h y₀ Y)
        (fun i ↦ Y (Fin.rev i)) = y₀ := by
  have htime : ∀ j : Fin s, t₀ + h + -h * T.nodes (Fin.rev j) = t₀ + h * T.nodes j := fun j ↦ by
    rw [hT.nodes_rev j]
    ring
  have hsum_out :
      (∑ k : Fin s, T.weights k • f (t₀ + h + -h * T.nodes k) (Y (Fin.rev k))) =
        ∑ j : Fin s, T.weights j • f (t₀ + h * T.nodes j) (Y j) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change T.weights j.rev • f (t₀ + h + -h * T.nodes j.rev) (Y j.rev.rev) = _
    rw [hT.weights_rev j, htime j, Fin.rev_rev]
  constructor
  · rw [isStageSolutionNonauto_iff_forall]
    intro i
    rw [stageOutNonauto_apply]
    have hsum_i :
        (∑ k : Fin s, T.matrix i k • f (t₀ + h + -h * T.nodes k) (Y (Fin.rev k))) =
          ∑ j : Fin s, T.matrix i (Fin.rev j) • f (t₀ + h * T.nodes j) (Y j) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change T.matrix i j.rev • f (t₀ + h + -h * T.nodes j.rev) (Y j.rev.rev) = _
      rw [htime j, Fin.rev_rev]
    have hstage := isStageSolutionNonauto_iff_forall.mp hY (Fin.rev i)
    rw [hsum_i, neg_smul, ← sub_eq_add_neg, add_sub_assoc, ← smul_sub, ← Finset.sum_sub_distrib]
    have hdiff :
        (∑ j : Fin s,
            (T.weights j • f (t₀ + h * T.nodes j) (Y j) -
              T.matrix i (Fin.rev j) • f (t₀ + h * T.nodes j) (Y j))) =
          ∑ j : Fin s, T.matrix (Fin.rev i) j • f (t₀ + h * T.nodes j) (Y j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul, hT.weights_sub_matrix_rev i j]
    rw [hdiff]
    exact hstage
  · rw [stageOutNonauto_apply, stageOutNonauto_apply, hsum_out, neg_smul, add_assoc,
      add_neg_cancel, add_zero]

/-- **Autonomous time-reversibility** of a symmetric Butcher tableau. -/
theorem IsSymmetricTableau.isStageSolution_neg {T : ButcherTableau s}
    (hT : T.IsSymmetricTableau) {f : E → E} {h : ℝ} {y₀ : E} {Y : Fin s → E}
    (hY : T.IsStageSolution f h y₀ Y) :
    T.IsStageSolution f (-h) (T.stageOut f h y₀ Y) (fun i ↦ Y (Fin.rev i)) ∧
      T.stageOut f (-h) (T.stageOut f h y₀ Y) (fun i ↦ Y (Fin.rev i)) = y₀ := by
  have h1 := hT.isStageSolutionNonauto_neg (f := fun _ ↦ f) (t₀ := 0)
    (isStageSolutionNonauto_const.mpr hY)
  rwa [isStageSolutionNonauto_const, stageOutNonauto_const, stageOutNonauto_const] at h1

end TimeReversibility

/-- **Contraction-regime step reversibility**: on a real Banach space `E`, under
`|h| * T.rowSumNorm * L ≤ θ < 1`, the backward Runge–Kutta step `T.rkStep (-h)` is the exact left
inverse of `T.rkStep h` for every symmetric Butcher tableau `T`. -/
theorem IsSymmetricTableau.rkStep_neg_rkStep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ButcherTableau s} (hT : T.IsSymmetricTableau)
    {f : E → E} {L θ h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    T.rkStep hf hL hθ (by simpa [abs_neg] using hh : |-h| * T.rowSumNorm * L ≤ θ)
      (T.rkStep hf hL hθ hh y₀) = y₀ := by
  let Y := T.stages hf hL hθ hh y₀
  have hY : T.IsStageSolution f h y₀ Y := T.isStageSolution_stages hf hL hθ hh y₀
  obtain ⟨hY_neg, hout_neg⟩ := hT.isStageSolution_neg hY
  have hstages_neg :
      T.stages hf hL hθ (by simpa [abs_neg] using hh : |-h| * T.rowSumNorm * L ≤ θ)
        (T.stageOut f h y₀ Y) = fun i ↦ Y (Fin.rev i) :=
    (T.eq_stages_of_isStageSolution hf hL hθ (by simpa [abs_neg] using hh) hY_neg).symm
  rw [rkStep_def]
  dsimp only
  change T.stageOut f (-h) (T.stageOut f h y₀ Y)
    (T.stages hf hL hθ (by simpa [abs_neg] using hh : |-h| * T.rowSumNorm * L ≤ θ)
      (T.stageOut f h y₀ Y)) = y₀
  rw [hstages_neg]
  exact hout_neg

/-- Negative witness: Forward Euler is not a symmetric Butcher tableau. -/
theorem not_isSymmetricTableau_forwardEulerTableau :
    ¬ forwardEulerTableau.IsSymmetricTableau := fun h ↦ by
  have hn := h.nodes_rev 0
  norm_num at hn

/-- Negative witness: Backward Euler is not a symmetric Butcher tableau. -/
theorem not_isSymmetricTableau_backwardEulerTableau :
    ¬ backwardEulerTableau.IsSymmetricTableau := fun h ↦ by
  have hn := h.nodes_rev 0
  norm_num at hn

end SymmetricTableau

/-! ### 3. Symplecticity of $(2M + 1)$-Exact Collocation and Explicit Impossibility -/

section SymplecticityAndExplicitBarrier

private lemma natDegree_lagrange_basis_le {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (i : Fin (M + 1)) :
    (Lagrange.basis Finset.univ ξ i).natDegree ≤ M := by
  have h := Lagrange.natDegree_basis (s := (Finset.univ : Finset (Fin (M + 1)))) hξ.injOn
    (Finset.mem_univ i)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h
  exact h.le

private lemma exists_lagrange_antideriv {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (i : Fin (M + 1)) :
    ∃ L : ℝ[X], L.natDegree ≤ M + 1 ∧ L.derivative = Lagrange.basis Finset.univ ξ i ∧
      L.eval 0 = 0 ∧ L.eval 1 = (collocation ξ).weights i ∧
      ∀ m : Fin (M + 1), L.eval (ξ m) = (collocation ξ).matrix m i := by
  let p := Lagrange.basis Finset.univ ξ i
  let Q : ℝ[X] := ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
  have hQ0 : Q.eval 0 = 0 := by
    simp [Q, Polynomial.eval_finsetSum]
  have hQ_deriv : Q.derivative = p := by
    rw [map_sum]
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hcoeff : p.coeff k / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = p.coeff k := by
      push_cast
      exact div_mul_cancel₀ _ hne
    rw [hcoeff]
  have hQ_deg : Q.natDegree ≤ M + 1 := by
    have hp_deg : p.natDegree ≤ M := natDegree_lagrange_basis_le hξ i
    dsimp only [Q]
    refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (p.natDegree + 1)) _
      fun k hk ↦ ?_
    have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  have hQ_int : ∀ x : ℝ, Q.eval x = ∫ τ in (0 : ℝ)..x, p.eval τ := fun x ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ Q.eval τ) (f' := fun τ ↦ p.eval τ) (a := (0 : ℝ)) (b := x)
      (fun τ _ ↦ by simpa [hQ_deriv] using Q.hasDerivAt τ)
      (p.continuous.intervalIntegrable 0 x)
    rw [hQ0, sub_zero] at hftc
    exact hftc.symm
  refine ⟨Q, hQ_deg, hQ_deriv, hQ0, ?_, ?_⟩
  · rw [hQ_int 1, collocation_weights_apply]
  · intro m
    rw [hQ_int (ξ m), collocation_matrix_apply]

/-- **Cooper–Lasagni–Sanz-Serna Symplecticity of High-Order Collocation**: every `(M + 1)`-stage
collocation tableau on pairwise distinct nodes whose interpolatory quadrature rule is exact of
degree `2 * M + 1` is a symplectic Butcher tableau (`IsSymplecticTableau`). -/
theorem collocation_isSymplecticTableau {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ)
    (hQ : (Quadrature.interpolatoryUnitRule ξ).IsExactOfDegree (2 * M + 1)) :
    (collocation ξ).IsSymplecticTableau := by
  rw [isSymplecticTableau_iff_forall]
  intro i j
  obtain ⟨Li, hLi_deg, hLi_deriv, hLi_0, hLi_1, hLi_node⟩ := exists_lagrange_antideriv hξ i
  obtain ⟨Lj, hLj_deg, hLj_deriv, hLj_0, hLj_1, hLj_node⟩ := exists_lagrange_antideriv hξ j
  let ℓi := Lagrange.basis Finset.univ ξ i
  let ℓj := Lagrange.basis Finset.univ ξ j
  have hℓi_deg : ℓi.natDegree ≤ M := natDegree_lagrange_basis_le hξ i
  have hℓj_deg : ℓj.natDegree ≤ M := natDegree_lagrange_basis_le hξ j
  let P : ℝ[X] := ℓi * Lj + Li * ℓj
  have hP_deriv : (Li * Lj).derivative = P := by
    rw [Polynomial.derivative_mul, hLi_deriv, hLj_deriv]
  have hP_deg : P.natDegree ≤ 2 * M + 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  have hint : ∫ τ in (0 : ℝ)..1, P.eval τ =
      (collocation ξ).weights i * (collocation ξ).weights j := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ (Li * Lj).eval τ) (f' := fun τ ↦ P.eval τ) (a := (0 : ℝ)) (b := 1)
      (fun τ _ ↦ by simpa [hP_deriv] using (Li * Lj).hasDerivAt τ)
      (P.continuous.intervalIntegrable 0 1)
    simpa [Polynomial.eval_mul, hLi_0, hLj_0, hLi_1, hLj_1] using hftc
  have hquad := hQ P hP_deg
  rw [hint, Quadrature.UnitRule.eval_apply, Quadrature.interpolatoryUnitRule_nodes,
    ← collocation_weights_eq_interpolatoryUnitRule] at hquad
  have heval_sum :
      (∑ k : Fin (M + 1), (collocation ξ).weights k • P.eval (ξ k)) =
        (collocation ξ).weights i * (collocation ξ).matrix i j +
          (collocation ξ).weights j * (collocation ξ).matrix j i := by
    have hterm1 : (∑ k : Fin (M + 1), (collocation ξ).weights k * (ℓi.eval (ξ k) * Lj.eval (ξ k))) =
        (collocation ξ).weights i * (collocation ξ).matrix i j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i), one_mul, hLj_node i]
      have hzero :
          ∑ k ∈ Finset.univ.erase i,
            (collocation ξ).weights k * (ℓi.eval (ξ k) * Lj.eval (ξ k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_ne : i ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp [ℓi, Lagrange.eval_basis_of_ne hk_ne (Finset.mem_univ k)]
      rw [hzero, add_zero]
    have hterm2 : (∑ k : Fin (M + 1), (collocation ξ).weights k * (Li.eval (ξ k) * ℓj.eval (ξ k))) =
        (collocation ξ).weights j * (collocation ξ).matrix j i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ j), mul_one, hLi_node j]
      have hzero :
          ∑ k ∈ Finset.univ.erase j,
            (collocation ξ).weights k * (Li.eval (ξ k) * ℓj.eval (ξ k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk_ne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp [ℓj, Lagrange.eval_basis_of_ne hk_ne (Finset.mem_univ k)]
      rw [hzero, add_zero]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    rw [hterm1, hterm2]
  rw [heval_sum] at hquad
  linarith

/-- Every `(M + 1)`-stage Gauss–Legendre collocation tableau is symplectic. -/
theorem gaussCollocation_isSymplecticTableau (M : ℕ) :
    (gaussCollocation M).IsSymplecticTableau := by
  rw [gaussCollocation_def]
  exact collocation_isSymplecticTableau (Quadrature.injective_gaussLegendreUnitNodes M)
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M)

/-- Every `(M + 1)`-stage Gauss–Legendre collocation tableau is special symplectic (symplectic with
nonzero quadrature weights). -/
theorem gaussCollocation_isSpecialSymplecticTableau (M : ℕ) :
    (gaussCollocation M).IsSpecialSymplecticTableau :=
  ⟨gaussCollocation_isSymplecticTableau M, fun i ↦ (gaussCollocation_weights_pos M i).ne'⟩

/-- Every explicit symplectic Runge–Kutta tableau has identically zero quadrature weights. -/
theorem eq_zero_weights_of_isExplicit_of_isSymplecticTableau {s : ℕ} {T : ButcherTableau s}
    (hexp : T.IsExplicit) (hsym : T.IsSymplecticTableau) : T.weights = 0 := by
  ext i
  have hdiag := isSymplecticTableau_iff_forall.mp hsym i i
  rw [isExplicit_iff.mp hexp i i le_rfl, mul_zero, add_zero, zero_sub, neg_eq_zero,
    mul_self_eq_zero] at hdiag
  exact hdiag

/-- **Impossibility of explicit symplectic Runge–Kutta methods**: no consistent (`IsOrderOne`)
explicit Butcher tableau can be symplectic. -/
theorem not_isSymplecticTableau_of_isExplicit_of_isOrderOne {s : ℕ} {T : ButcherTableau s}
    (hexp : T.IsExplicit) (hord : T.IsOrderOne) : ¬ T.IsSymplecticTableau := by
  intro hsym
  have hw := eq_zero_weights_of_isExplicit_of_isSymplecticTableau hexp hsym
  rw [isOrderOne_iff, hw] at hord
  simp at hord

end SymplecticityAndExplicitBarrier

/-! ### 4. Vandermonde Uniqueness and Collocation Polynomial Uniqueness -/

section VandermondeUniqueness

/-- **Unique solvability of Vandermonde moment systems**: for pairwise distinct nodes
`c : Fin s → ℝ` and any target moment vector `rhs : Fin s → ℝ`, there exists a unique weight
vector `w : Fin s → ℝ` satisfying `∑ j, w j * c j ^ k = rhs k` for all `k : Fin s`. -/
theorem existsUnique_vandermonde_weights {s : ℕ} {c : Fin s → ℝ} (hc : Function.Injective c)
    (rhs : Fin s → ℝ) :
    ∃! w : Fin s → ℝ, ∀ k : Fin s, ∑ j : Fin s, w j * c j ^ (k : ℕ) = rhs k := by
  let V : Matrix (Fin s) (Fin s) ℝ := (Matrix.vandermonde c)ᵀ
  have hdet : V.det ≠ 0 := by
    dsimp only [V]
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hc
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hsol : ∀ k : Fin s, ∑ j : Fin s, (V⁻¹ *ᵥ rhs) j * c j ^ (k : ℕ) = rhs k := fun k ↦ by
    have hmul : V *ᵥ (V⁻¹ *ᵥ rhs) = rhs := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have hmul_k := congrFun hmul k
    rw [← hmul_k, Matrix.mulVec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [V, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm]
  refine ⟨V⁻¹ *ᵥ rhs, hsol, fun w hw ↦ ?_⟩
  have hdiff : w - V⁻¹ *ᵥ rhs = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hc fun k ↦ ?_
    simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hw k, hsol k, sub_self]
  exact sub_eq_zero.mp hdiff

/-- **Vandermonde uniqueness of collocation tableaus**: any `(M + 1)`-stage Butcher tableau `T`
with pairwise distinct nodes `T.nodes` satisfying the Butcher simplifying assumptions `B(M + 1)` and
`C(M + 1)` coincides identically with `collocation T.nodes`. -/
theorem eq_collocation_of_hasQuadratureOrder_of_hasStageOrder {M : ℕ}
    {T : ButcherTableau (M + 1)} (hξ : Function.Injective T.nodes)
    (hB : T.HasQuadratureOrder (M + 1)) (hC : T.HasStageOrder (M + 1)) :
    T = collocation T.nodes := by
  have hB_coll : (collocation T.nodes).HasQuadratureOrder (M + 1) :=
    collocation_hasQuadratureOrder (Quadrature.isExactOfDegree_interpolatoryUnitRule hξ)
  have hC_coll : (collocation T.nodes).HasStageOrder (M + 1) := collocation_hasStageOrder hξ
  have hw : T.weights = (collocation T.nodes).weights := by
    have hdiff : T.weights - (collocation T.nodes).weights = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hξ fun k ↦ ?_
      have hk1 : 1 ≤ (k : ℕ) + 1 := Nat.succ_pos _
      have hkM : (k : ℕ) + 1 ≤ M + 1 := Nat.succ_le_of_lt k.isLt
      have h1 := hasQuadratureOrder_iff.mp hB ((k : ℕ) + 1) hk1 hkM
      have h2 := hasQuadratureOrder_iff.mp hB_coll ((k : ℕ) + 1) hk1 hkM
      simp only [Nat.add_sub_cancel, collocation_nodes_apply] at h1 h2
      simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
    exact sub_eq_zero.mp hdiff
  have hm : T.matrix = (collocation T.nodes).matrix := by
    ext i j
    have hrow : T.matrix i - (collocation T.nodes).matrix i = 0 := by
      refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hξ fun k ↦ ?_
      have hk1 : 1 ≤ (k : ℕ) + 1 := Nat.succ_pos _
      have hkM : (k : ℕ) + 1 ≤ M + 1 := Nat.succ_le_of_lt k.isLt
      have h1 := hasStageOrder_iff.mp hC i ((k : ℕ) + 1) hk1 hkM
      have h2 := hasStageOrder_iff.mp hC_coll i ((k : ℕ) + 1) hk1 hkM
      simp only [Nat.add_sub_cancel, collocation_nodes_apply] at h1 h2
      simp_rw [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
    exact congrFun (sub_eq_zero.mp hrow) j
  ext i j
  · exact congrFun (congrFun hm i) j
  · exact congrFun hw i
  · rfl

/-- **Uniqueness of Banach-valued polynomial collocation**: if `h ≠ 0`, `ξ : Fin (M + 1) → ℝ` is
injective, and a vector-valued polynomial `P(t) = ∑ k : Fin (M + 2), t^k • v k` satisfies
`P t₀ = y₀` and `HasDerivAt P (K i) (t₀ + h * ξ i)` for all `i`, then
`P = collocationPoly t₀ h ξ y₀ K`. -/
theorem collocationPoly_unique_of_poly {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t₀ h : ℝ} (hh : h ≠ 0) {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (y₀ : E) (K : Fin (M + 1) → E)
    (v : Fin (M + 2) → E) (hP0 : (∑ k : Fin (M + 2), t₀ ^ (k : ℕ) • v k) = y₀)
    (hPK : ∀ i : Fin (M + 1),
      HasDerivAt (fun t : ℝ ↦ ∑ k : Fin (M + 2), t ^ (k : ℕ) • v k) (K i) (t₀ + h * ξ i)) :
    (fun t : ℝ ↦ ∑ k : Fin (M + 2), t ^ (k : ℕ) • v k) = collocationPoly t₀ h ξ y₀ K := by
  let P : ℝ → E := fun t ↦ ∑ k : Fin (M + 2), t ^ (k : ℕ) • v k
  let nodes : Fin (M + 1) → ℝ := fun j ↦ t₀ + h * ξ j
  have hnodes_inj : Function.Injective nodes := fun _ _ hij ↦
    hξ (mul_left_cancel₀ hh (add_left_cancel hij))
  let dP : ℝ → E := fun t ↦ ∑ k : Fin (M + 1), (((k : ℕ) + 1 : ℝ) * t ^ (k : ℕ)) • v k.succ
  have hdP : ∀ t : ℝ, HasDerivAt P (dP t) t := fun t ↦ by
    have hterm : ∀ k : Fin (M + 2),
        HasDerivAt (fun r : ℝ ↦ r ^ (k : ℕ) • v k)
          ((((k : ℕ) : ℝ) * t ^ ((k : ℕ) - 1)) • v k) t := fun k ↦ by
      simpa [smul_smul] using (hasDerivAt_pow (k : ℕ) t).smul_const (v k)
    have hsum : HasDerivAt P
        (∑ k : Fin (M + 2), (((k : ℕ) : ℝ) * t ^ ((k : ℕ) - 1)) • v k) t :=
      HasDerivAt.fun_sum fun k _ ↦ hterm k
    refine hsum.congr_deriv ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_smul, zero_add, Fin.val_succ,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  have hdP_node : ∀ i : Fin (M + 1), dP (nodes i) = K i := fun i ↦
    (hdP (nodes i)).unique (hPK i)
  have hdP_recon : ∀ t : ℝ, dP t = Lagrange.nodalReconstruct nodes K t := fun t ↦ by
    have hrepro : ∀ k : Fin (M + 1),
        Lagrange.nodalReconstruct nodes (fun j ↦ nodes j ^ (k : ℕ) • v k.succ) t =
          t ^ (k : ℕ) • v k.succ := fun k ↦ by
      rw [Lagrange.nodalReconstruct_apply]
      simp_rw [smul_smul, ← Finset.sum_smul]
      have hpoly : (Polynomial.X ^ (k : ℕ) : ℝ[X]).natDegree ≤ M := by
        rw [Polynomial.natDegree_X_pow]
        exact Nat.lt_succ_iff.mp k.isLt
      have hr := Lagrange.nodalReconstruct_eval_poly hnodes_inj hpoly t
      simp only [Lagrange.nodalReconstruct_apply, Polynomial.eval_pow, Polynomial.eval_X,
        smul_eq_mul] at hr
      rw [hr]
    calc
      dP t = ∑ k : Fin (M + 1), ((k : ℕ) + 1 : ℝ) • (t ^ (k : ℕ) • v k.succ) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
      _ = ∑ k : Fin (M + 1), ((k : ℕ) + 1 : ℝ) •
            Lagrange.nodalReconstruct nodes (fun j ↦ nodes j ^ (k : ℕ) • v k.succ) t := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [hrepro k]
      _ = ∑ k : Fin (M + 1), ∑ j : Fin (M + 1),
            (Lagrange.basis Finset.univ nodes j).eval t •
              (((k : ℕ) + 1 : ℝ) * nodes j ^ (k : ℕ)) • v k.succ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Lagrange.nodalReconstruct_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [smul_smul, smul_smul, smul_smul]
            congr 1
            ring
      _ = ∑ j : Fin (M + 1), (Lagrange.basis Finset.univ nodes j).eval t • dP (nodes j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.smul_sum]
      _ = Lagrange.nodalReconstruct nodes K t := by
            rw [Lagrange.nodalReconstruct_apply]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hdP_node j]
  ext t
  have hcont : Continuous (Lagrange.nodalReconstruct nodes K) :=
    (Lagrange.contDiff_nodalReconstruct nodes K 0).continuous
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P)
    (f' := Lagrange.nodalReconstruct nodes K) (a := t₀) (b := t)
    (fun s _ ↦ (hdP_recon s) ▸ hdP s) (hcont.intervalIntegrable t₀ t)
  have hPt0 : P t₀ = y₀ := hP0
  rw [collocationPoly_apply]
  change P t = y₀ + ∫ s in t₀..t, Lagrange.nodalReconstruct nodes K s
  rw [hint, hPt0]
  abel

end VandermondeUniqueness

/-! ### 5. $\mu$-Parametrization of Symplectic Implicit Runge–Kutta Schemes -/

section MuParametrization

/-- Construct an `s`-stage Butcher tableau from stage-flux multipliers
`μ : Matrix (Fin s) (Fin s) ℝ`, weights `b : Fin s → ℝ`, and nodes `c : Fin s → ℝ` via
`a_{ij} = μ_{ij} * b_j`. -/
def ofMu {s : ℕ} (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ μ i j * b j
  weights := b
  nodes := c

lemma ofMu_def {s : ℕ} (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) :
    ofMu μ b c = ⟨Matrix.of fun i j ↦ μ i j * b j, b, c⟩ := rfl

@[simp, grind =]
lemma ofMu_matrix_apply {s : ℕ} (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) (i j : Fin s) :
    (ofMu μ b c).matrix i j = μ i j * b j := rfl

@[simp, grind =]
lemma ofMu_weights_apply {s : ℕ} (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) (i : Fin s) :
    (ofMu μ b c).weights i = b i := rfl

@[simp, grind =]
lemma ofMu_nodes_apply {s : ℕ} (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) (i : Fin s) :
    (ofMu μ b c).nodes i = c i := rfl

/-- Any Butcher tableau with nonzero weights `∀ j, T.weights j ≠ 0` coincides with
`ofMu (Matrix.of fun i j ↦ T.matrix i j / T.weights j) T.weights T.nodes`. -/
theorem eq_ofMu_of_weights_ne_zero {s : ℕ} {T : ButcherTableau s}
    (hb : ∀ j : Fin s, T.weights j ≠ 0) :
    T = ofMu (Matrix.of fun i j ↦ T.matrix i j / T.weights j) T.weights T.nodes := by
  ext i j
  · simp [div_mul_cancel₀ _ (hb j)]
  · rfl
  · rfl

/-- Characterization of symplecticity for `ofMu μ b c`:
`b_i * b_j * (μ_{ij} + μ_{ji} - 1) = 0` for all `i, j`. -/
theorem isSymplecticTableau_ofMu_iff {s : ℕ} (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ) :
    (ofMu μ b c).IsSymplecticTableau ↔
      ∀ i j : Fin s, b i * b j * (μ i j + μ j i - 1) = 0 := by
  rw [isSymplecticTableau_iff_forall]
  refine forall₂_congr fun i j ↦ ?_
  simp only [ofMu_weights_apply, ofMu_matrix_apply]
  constructor <;> intro h <;> linarith

/-- **Floating-point symplecticity preservation**: for arbitrary `b, c : Fin s → ℝ` (including
arbitrary floating-point approximations), if `μ` satisfies `μ i i = 1 / 2` and
`μ i j = 1 - μ j i` for all `i < j`, then `ofMu μ b c` is exactly symplectic. -/
theorem isSymplecticTableau_ofMu_of_skewComplement {s : ℕ} {μ : Matrix (Fin s) (Fin s) ℝ}
    (hdiag : ∀ i : Fin s, μ i i = 1 / 2) (hoff : ∀ i j : Fin s, i < j → μ i j = 1 - μ j i)
    (b c : Fin s → ℝ) :
    (ofMu μ b c).IsSymplecticTableau := by
  rw [isSymplecticTableau_ofMu_iff]
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hoff i j hij]
    ring
  · rw [hdiag i]
    ring
  · rw [hoff j i hij]
    ring

section MuStageFormulation

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Non-autonomous stage-flux formulation of the `μ`-parametrized IRK stage equations:
`Y_i = y₀ + ∑ j, μ_{ij} • (h * b_j • f (t₀ + h * c_j) (Y_j))`. -/
def IsStageSolutionMuNonauto (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) : Prop :=
  ∀ i : Fin s,
    Y i = y₀ + ∑ j : Fin s, μ i j • ((h * b j) • f (t₀ + h * c j) (Y j))

lemma isStageSolutionMuNonauto_def (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) :
    IsStageSolutionMuNonauto μ b c f t₀ h y₀ Y =
      (∀ i : Fin s,
        Y i = y₀ + ∑ j : Fin s, μ i j • ((h * b j) • f (t₀ + h * c j) (Y j))) := rfl

@[simp, grind =]
lemma isStageSolutionMuNonauto_iff {μ : Matrix (Fin s) (Fin s) ℝ} {b c : Fin s → ℝ}
    {f : ℝ → E → E} {t₀ h : ℝ} {y₀ : E} {Y : Fin s → E} :
    IsStageSolutionMuNonauto μ b c f t₀ h y₀ Y ↔
      ∀ i : Fin s,
        Y i = y₀ + ∑ j : Fin s, μ i j • ((h * b j) • f (t₀ + h * c j) (Y j)) := Iff.rfl

/-- Equivalence between `IsStageSolutionMuNonauto` and `(ofMu μ b c).IsStageSolutionNonauto`. -/
theorem isStageSolutionNonauto_ofMu_iff (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) :
    (ofMu μ b c).IsStageSolutionNonauto f t₀ h y₀ Y ↔
      IsStageSolutionMuNonauto μ b c f t₀ h y₀ Y := by
  rw [isStageSolutionNonauto_iff_forall, isStageSolutionMuNonauto_iff]
  refine forall_congr' fun i ↦ ?_
  have hsum :
      h • ∑ j : Fin s, (ofMu μ b c).matrix i j • f (t₀ + h * (ofMu μ b c).nodes j) (Y j) =
        ∑ j : Fin s, μ i j • ((h * b j) • f (t₀ + h * c j) (Y j)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ofMu_matrix_apply, ofMu_nodes_apply, smul_smul]
    congr 1
    ring
  rw [hsum, eq_comm]

/-- The step readout of `ofMu μ b c` equals `y₀ + ∑ i, (h * b i) • f (t₀ + h * c i) (Y i)`. -/
theorem stageOutNonauto_ofMu (μ : Matrix (Fin s) (Fin s) ℝ) (b c : Fin s → ℝ)
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (Y : Fin s → E) :
    (ofMu μ b c).stageOutNonauto f t₀ h y₀ Y =
      y₀ + ∑ i : Fin s, (h * b i) • f (t₀ + h * c i) (Y i) := by
  rw [stageOutNonauto_apply, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [smul_smul]

end MuStageFormulation

end MuParametrization

end ButcherTableau

/-! ### 6. Alekseev–Gröbner Formula and Order-$2s$ Superconvergence -/

namespace NumericalAnalysis

open TauCeti

section AlekseevGrobner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E → E} {K : NNReal}

/-- **Initial-time derivative of a time-dependent flow**: for a jointly `C¹` vector field `v`
whose suspension is globally Lipschitz,
`∂_s φ(s, t, x) = -D_x φ(s, t)(x)(v s x)`. -/
theorem hasDerivAt_timeDependentFlow_fst (hv : LipschitzWith K (timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (s t : ℝ) (x : E) :
    HasDerivAt (fun r ↦ timeDependentFlow v hv r t x)
      (-(fderiv ℝ (timeDependentFlow v hv s t) x (v s x))) s := by
  let G : ℝ × E → E := fun p ↦ timeDependentFlow v hv p.1 t p.2
  have hG_cd : ContDiff ℝ 1 G :=
    (contDiff_timeDependentFlow hv 0 hvs).comp
      (by fun_prop : ContDiff ℝ 1 fun p : ℝ × E ↦ ((p.1, t), p.2))
  have hG_at : HasFDerivAt G (fderiv ℝ G (s, x)) (s, x) :=
    (hG_cd.differentiable one_ne_zero (s, x)).hasFDerivAt
  have hfst : HasDerivAt (fun r ↦ timeDependentFlow v hv r t x)
      (fderiv ℝ G (s, x) (1, 0)) s := by
    have hr : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    exact hG_at.comp_hasDerivAt s hr
  have hsnd : HasFDerivAt (timeDependentFlow v hv s t)
      ((fderiv ℝ G (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    have hx : HasFDerivAt (fun y : E ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    exact hG_at.comp x hx
  have hcurve : HasDerivAt (fun r ↦ (r, timeDependentFlow v hv s r x)) (1, v s x) s := by
    refine (hasDerivAt_id s).prodMk ?_
    simpa [timeDependentFlow_self] using hasDerivAt_timeDependentFlow v hv s s x
  have hcomp : HasDerivAt (fun r ↦ G (r, timeDependentFlow v hv s r x))
      (fderiv ℝ G (s, x) (1, v s x)) s := by
    have hG_at' : HasFDerivAt G (fderiv ℝ G (s, x)) (s, timeDependentFlow v hv s s x) := by
      simpa [timeDependentFlow_self] using hG_at
    exact hG_at'.comp_hasDerivAt s hcurve
  have hconst_eq :
      (fun r ↦ G (r, timeDependentFlow v hv s r x)) = fun _ ↦ timeDependentFlow v hv s t x :=
    funext fun r ↦ timeDependentFlow_trans v hv s r t x
  rw [hconst_eq] at hcomp
  have hzero : fderiv ℝ G (s, x) (1, v s x) = 0 :=
    hcomp.unique (hasDerivAt_const s _)
  have hsplit : (1, v s x) = ((1 : ℝ), (0 : E)) + (0, v s x) := by ext <;> simp
  rw [hsplit, map_add] at hzero
  have hsnd_apply : fderiv ℝ (timeDependentFlow v hv s t) x (v s x) =
      fderiv ℝ G (s, x) (0, v s x) := by
    rw [hsnd.fderiv]; rfl
  have hderiv_eq : fderiv ℝ G (s, x) (1, 0) = -fderiv ℝ (timeDependentFlow v hv s t) x (v s x) := by
    rw [hsnd_apply]
    exact eq_neg_of_add_eq_zero_left hzero
  exact hderiv_eq ▸ hfst

/-- **Alekseev–Gröbner nonlinear variation-of-constants formula**: for any `C¹` curve `u : ℝ → E`
with continuous derivative `u'`,
`u b - φ(a, b, u a) = ∫ s in a..b, D_x φ(s, b)(u s)(u' s - v s (u s))`. -/
theorem alekseev_grobner_formula (hv : LipschitzWith K (timeDependentSuspension v))
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {u u' : ℝ → E}
    (hu : ∀ s : ℝ, HasDerivAt u (u' s) s) (hu' : Continuous u') (a b : ℝ) :
    u b - timeDependentFlow v hv a b (u a) =
      ∫ s in a..b, fderiv ℝ (timeDependentFlow v hv s b) (u s) (u' s - v s (u s)) := by
  let G : ℝ × E → E := fun p ↦ timeDependentFlow v hv p.1 b p.2
  have hG_cd : ContDiff ℝ 1 G :=
    (contDiff_timeDependentFlow hv 0 hvs).comp
      (by fun_prop : ContDiff ℝ 1 fun p : ℝ × E ↦ ((p.1, b), p.2))
  have hG_diff : Differentiable ℝ G := hG_cd.differentiable one_ne_zero
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hu s).continuousAt
  have hw_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ G (r, u r))
        (fderiv ℝ (timeDependentFlow v hv s b) (u s) (u' s - v s (u s))) s := fun s ↦ by
    have hG_at : HasFDerivAt G (fderiv ℝ G (s, u s)) (s, u s) := (hG_diff (s, u s)).hasFDerivAt
    have hsnd : HasFDerivAt (timeDependentFlow v hv s b)
        ((fderiv ℝ G (s, u s)).comp (ContinuousLinearMap.inr ℝ ℝ E)) (u s) :=
      hG_at.comp (u s) ((hasFDerivAt_const s (u s)).prodMk (hasFDerivAt_id (u s)))
    have hfst : HasDerivAt (fun r ↦ timeDependentFlow v hv r b (u s))
        (fderiv ℝ G (s, u s) (1, 0)) s := by
      change HasDerivAt (fun r ↦ G (r, u s)) (fderiv ℝ G (s, u s) (1, 0)) s
      exact hG_at.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (u s)))
    have hfst_val : fderiv ℝ G (s, u s) (1, 0) =
        -(fderiv ℝ (timeDependentFlow v hv s b) (u s) (v s (u s))) :=
      hfst.unique (hasDerivAt_timeDependentFlow_fst hv hvs s b (u s))
    have hsnd_val : fderiv ℝ (timeDependentFlow v hv s b) (u s) (u' s) =
        fderiv ℝ G (s, u s) (0, u' s) := by
      rw [hsnd.fderiv]; rfl
    have hcomp := hG_at.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hu s))
    have hsplit : (1, u' s) = ((1 : ℝ), (0 : E)) + (0, u' s) := by ext <;> simp
    refine hcomp.congr_deriv ?_
    rw [hsplit, map_add, hfst_val, ← hsnd_val, map_sub]
    abel
  have hcont_int :
      Continuous fun s ↦ fderiv ℝ (timeDependentFlow v hv s b) (u s) (u' s - v s (u s)) := by
    have hG_fderiv_cont : Continuous fun s ↦
        (fderiv ℝ G (s, u s)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
        |>.continuous.comp
        ((hG_cd.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk hu_cont))
    have hfderiv_eq : ∀ s : ℝ,
        fderiv ℝ (timeDependentFlow v hv s b) (u s) =
          (fderiv ℝ G (s, u s)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun s ↦ by
      have hG_at : HasFDerivAt G (fderiv ℝ G (s, u s)) (s, u s) :=
        (hG_diff (s, u s)).hasFDerivAt
      exact (hG_at.comp (u s) ((hasFDerivAt_const s (u s)).prodMk (hasFDerivAt_id (u s)))).fderiv
    have hv_cont : Continuous fun s ↦ v s (u s) :=
      (hvs.continuous).comp (continuous_id.prodMk hu_cont)
    simp_rw [hfderiv_eq]
    exact hG_fderiv_cont.clm_apply (hu'.sub hv_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hw_deriv s) (hcont_int.intervalIntegrable a b)
  simpa [G, timeDependentFlow_self] using hftc.symm

end AlekseevGrobner

end NumericalAnalysis

namespace ButcherTableau

section Superconvergence

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E → E} {K : NNReal}

/-- The Alekseev–Gröbner integrand associated with a collocation polynomial `u` on
`[t₀, t₀ + h]`: `s ↦ D_x φ(s, t₀ + h)(u s)(deriv u s - v s (u s))`. -/
noncomputable def alekseevGrobnerIntegrand
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (t₀ h : ℝ) (ξ : Fin (M + 1) → ℝ) (y₀ : E) (slopes : Fin (M + 1) → E) (s : ℝ) : E :=
  let u := collocationPoly t₀ h ξ y₀ slopes
  fderiv ℝ (TauCeti.timeDependentFlow v hv s (t₀ + h)) (u s) (deriv u s - v s (u s))

lemma alekseevGrobnerIntegrand_def (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (t₀ h : ℝ) (ξ : Fin (M + 1) → ℝ) (y₀ : E) (slopes : Fin (M + 1) → E) :
    alekseevGrobnerIntegrand hv t₀ h ξ y₀ slopes = fun s ↦
      let u := collocationPoly t₀ h ξ y₀ slopes
      fderiv ℝ (TauCeti.timeDependentFlow v hv s (t₀ + h)) (u s) (deriv u s - v s (u s)) := rfl

/-- Regularity of `alekseevGrobnerIntegrand`: if `v` is jointly `C^(d + 2)`, then the
Alekseev–Gröbner integrand is globally `C^(d + 1)` on `ℝ`. -/
theorem contDiff_alekseevGrobnerIntegrand {d : ℕ}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ ((d + 2 : ℕ) : ℕ∞ω) fun p : ℝ × E ↦ v p.1 p.2)
    (t₀ h : ℝ) (ξ : Fin (M + 1) → ℝ) (y₀ : E) (slopes : Fin (M + 1) → E) :
    ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) (alekseevGrobnerIntegrand hv t₀ h ξ y₀ slopes) := by
  let u := collocationPoly t₀ h ξ y₀ slopes
  let nodes : Fin (M + 1) → ℝ := fun j ↦ t₀ + h * ξ j
  have hu_deriv_eq : deriv u = Lagrange.nodalReconstruct nodes slopes := by
    funext s
    exact (hasDerivAt_collocationPoly t₀ h ξ y₀ slopes s).deriv
  have hu_cd_inf : ContDiff ℝ ∞ u := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_collocationPoly t₀ h ξ y₀ slopes s).differentiableAt, ?_⟩
    rw [hu_deriv_eq]
    exact Lagrange.contDiff_nodalReconstruct nodes slopes ∞
  have hu_cd : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) u := hu_cd_inf.of_le (by simp)
  have hdu_cd : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) (deriv u) := by
    rw [hu_deriv_eq]
    exact Lagrange.contDiff_nodalReconstruct nodes slopes ((d + 1 : ℕ) : ℕ∞ω)
  have hcast : ((d + 2 : ℕ) : ℕ∞ω) = ((d + 1 : ℕ) + 1 : ℕ∞ω) := by norm_cast
  have hvs' : ContDiff ℝ (((d + 1 : ℕ) + 1 : ℕ∞ω)) fun p : ℝ × E ↦ v p.1 p.2 := by
    rwa [← hcast]
  have hflow_cd :
      ContDiff ℝ ((d + 2 : ℕ) : ℕ∞ω)
        fun p : ℝ × E ↦ TauCeti.timeDependentFlow v hv p.1 (t₀ + h) p.2 := by
    have hcd := TauCeti.contDiff_timeDependentFlow hv (d + 1) hvs'
    have hcomp := hcd.comp
      (by fun_prop : ContDiff ℝ (((d + 1 : ℕ) + 1 : ℕ∞ω)) fun p : ℝ × E ↦ ((p.1, t₀ + h), p.2))
    rw [hcast]
    exact hcomp
  have hv_cd : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) fun s : ℝ ↦ v s (u s) :=
    (hvs.of_le (by exact_mod_cast Nat.le_succ (d + 1))).comp (contDiff_id.prodMk hu_cd)
  have hres_cd : ContDiff ℝ ((d + 1 : ℕ) : ℕ∞ω) fun s : ℝ ↦ deriv u s - v s (u s) :=
    hdu_cd.sub hv_cd
  have hflow_un : ContDiff ℝ ((d + 2 : ℕ) : ℕ∞ω)
      (Function.uncurry fun s y ↦ TauCeti.timeDependentFlow v hv s (t₀ + h) y) := hflow_cd
  exact hflow_un.fderiv_apply hu_cd hres_cd (by
    rw [show (((d + 1 : ℕ) : ℕ∞ω) + 1) = ((d + 2 : ℕ) : ℕ∞ω) by norm_cast])

/-- **Alekseev–Gröbner Collocation Superconvergence Theorem**: for `0 < h`, injective collocation
nodes `ξ` in `[0, 1]` whose interpolatory unit quadrature rule is exact of degree `d`, a jointly
`C^(d + 2)` time-dependent vector field `v` with globally Lipschitz suspension, and any stage
solution `Y` of `(collocation ξ)` at `(t₀, h, y₀)`, the local readout error against the exact
time-dependent flow satisfies
`‖(collocation ξ).stageOutNonauto v t₀ h y₀ Y - timeDependentFlow v hv t₀ (t₀ + h) y₀‖ ≤
  (1 + ‖b‖₁) * B / (d + 1)! * h ^ (d + 2)`,
where `B` bounds the `(d + 1)`-st derivative of `alekseevGrobnerIntegrand` on `[t₀, t₀ + h]`. -/
theorem norm_collocation_stageOut_sub_timeDependentFlow_le {d : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) (hξ_mem : ∀ j : Fin (M + 1), ξ j ∈ Set.Icc (0 : ℝ) 1)
    (hQ : (Quadrature.interpolatoryUnitRule ξ).IsExactOfDegree d)
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ ((d + 2 : ℕ) : ℕ∞ω) fun p : ℝ × E ↦ v p.1 p.2)
    {t₀ h B : ℝ} (hh : 0 < h) (y₀ : E) {Y : Fin (M + 1) → E}
    (hY : (collocation ξ).IsStageSolutionNonauto v t₀ h y₀ Y)
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin (d + 1)
        (alekseevGrobnerIntegrand hv t₀ h ξ y₀ (fun j ↦ v (t₀ + h * ξ j) (Y j)))
        (Set.Icc t₀ (t₀ + h)) s‖ ≤ B) :
    ‖(collocation ξ).stageOutNonauto v t₀ h y₀ Y -
        TauCeti.timeDependentFlow v hv t₀ (t₀ + h) y₀‖ ≤
      (1 + (Quadrature.interpolatoryUnitRule ξ).weightNorm) * B / ((d + 1).factorial : ℝ) *
        h ^ (d + 2) := by
  let slopes : Fin (M + 1) → E := fun j ↦ v (t₀ + h * ξ j) (Y j)
  let u := collocationPoly t₀ h ξ y₀ slopes
  let nodes : Fin (M + 1) → ℝ := fun j ↦ t₀ + h * ξ j
  let g := alekseevGrobnerIntegrand hv t₀ h ξ y₀ slopes
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (Lagrange.nodalReconstruct nodes slopes s) s :=
    hasDerivAt_collocationPoly t₀ h ξ y₀ slopes
  have hdu_cont : Continuous (Lagrange.nodalReconstruct nodes slopes) :=
    (Lagrange.contDiff_nodalReconstruct nodes slopes 0).continuous
  have hvs1 : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2 :=
    hvs.of_le (by exact_mod_cast (by omega : 1 ≤ d + 2))
  have hAG := NumericalAnalysis.alekseev_grobner_formula hv hvs1 hu_deriv hdu_cont t₀ (t₀ + h)
  have hg_eq : (fun s ↦ fderiv ℝ (TauCeti.timeDependentFlow v hv s (t₀ + h)) (u s)
      (Lagrange.nodalReconstruct nodes slopes s - v s (u s))) = g := by
    funext s
    have hds : deriv u s = Lagrange.nodalReconstruct nodes slopes s := (hu_deriv s).deriv
    simp [g, alekseevGrobnerIntegrand_def, u, hds]
  have hu0 : u t₀ = y₀ := collocationPoly_left t₀ h ξ y₀ slopes
  rw [hu0] at hAG
  rw [← collocationPoly_right_eq_stageOutNonauto hh.ne' ξ v y₀ Y,
    show collocationPoly t₀ h ξ y₀ slopes (t₀ + h) = u (t₀ + h) from rfl, hAG, hg_eq]
  have hnode : ∀ j : Fin (M + 1), g (t₀ + h * ξ j) = 0 := by
    intro j
    have hu_coll := (isStageSolutionNonauto_collocation_iff hh.ne' hξ).mp hY j
    have hds : deriv u (t₀ + h * ξ j) = v (t₀ + h * ξ j) (u (t₀ + h * ξ j)) :=
      hu_coll.2.deriv
    simp [g, alekseevGrobnerIntegrand_def, u, hds]
  have hQ_zero : (Quadrature.interpolatoryUnitRule ξ).evalInterval t₀ h g = 0 := by
    rw [Quadrature.UnitRule.evalInterval_apply]
    have hsum0 : ∑ j : Fin (M + 1),
        (Quadrature.interpolatoryUnitRule ξ).weights j •
          g (t₀ + h * (Quadrature.interpolatoryUnitRule ξ).nodes j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [Quadrature.interpolatoryUnitRule_nodes, hnode j, smul_zero]
    rw [hsum0, smul_zero]
  rw [← sub_zero (∫ s in t₀..(t₀ + h), g s), ← hQ_zero]
  have hg_cd : ContDiffOn ℝ (d + 1 : ℕ) g (Set.Icc t₀ (t₀ + h)) :=
    (contDiff_alekseevGrobnerIntegrand hv hvs t₀ h ξ y₀ slopes).contDiffOn
  have hQ_mem : (Quadrature.interpolatoryUnitRule ξ).IsInUnitInterval :=
    (Quadrature.UnitRule.isInUnitInterval_iff _).mpr hξ_mem
  exact (Quadrature.interpolatoryUnitRule ξ).norm_integral_sub_evalInterval_le_of_contDiff
    hQ_mem hQ hh hg_cd hB

/-- **Gauss–Legendre Order-$2s$ (`2M + 2`) Superconvergence Theorem**: for `0 < h`, a jointly
`C^(2M + 3)` time-dependent vector field `v` with globally Lipschitz suspension, and any stage
solution `Y` of `gaussCollocation M` at `(t₀, h, y₀)`, the one-step error against the exact
time-dependent flow is bounded by `2 * B / (2 * M + 2)! * h ^ (2 * M + 3)`. -/
theorem norm_gaussCollocation_stageOut_sub_timeDependentFlow_le
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hvs : ContDiff ℝ ((2 * M + 3 : ℕ) : ℕ∞ω) fun p : ℝ × E ↦ v p.1 p.2)
    {t₀ h B : ℝ} (hh : 0 < h) (y₀ : E) {Y : Fin (M + 1) → E}
    (hY : (gaussCollocation M).IsStageSolutionNonauto v t₀ h y₀ Y)
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + h),
      ‖iteratedDerivWithin (2 * M + 2)
        (alekseevGrobnerIntegrand hv t₀ h (Quadrature.gaussLegendreUnitNodes M) y₀
          (fun j ↦ v (t₀ + h * Quadrature.gaussLegendreUnitNodes M j) (Y j)))
        (Set.Icc t₀ (t₀ + h)) s‖ ≤ B) :
    ‖(gaussCollocation M).stageOutNonauto v t₀ h y₀ Y -
        TauCeti.timeDependentFlow v hv t₀ (t₀ + h) y₀‖ ≤
      2 * B / ((2 * M + 2).factorial : ℝ) * h ^ (2 * M + 3) := by
  have hvs' : ContDiff ℝ (((2 * M + 1 + 2 : ℕ) : ℕ∞ω)) fun p : ℝ × E ↦ v p.1 p.2 := by
    simpa [show 2 * M + 1 + 2 = 2 * M + 3 by omega] using hvs
  have hbound := norm_collocation_stageOut_sub_timeDependentFlow_le (M := M) (d := 2 * M + 1)
    (Quadrature.injective_gaussLegendreUnitNodes M)
    (Quadrature.gaussLegendreUnitNodes_mem_Icc M)
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule M)
    hv hvs' hh y₀ (by simpa [gaussCollocation_def] using hY)
    (by simpa using hB)
  rw [gaussCollocation_def]
  rwa [← Quadrature.gaussLegendreUnitRule_def, Quadrature.weightNorm_gaussLegendreUnitRule,
    show (1 : ℝ) + 1 = 2 by norm_num,
    show 2 * M + 1 + 1 = 2 * M + 2 by omega,
    show 2 * M + 1 + 2 = 2 * M + 3 by omega] at hbound

end Superconvergence

end ButcherTableau
