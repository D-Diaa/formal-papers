/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.Doubling
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.Analysis.EllipticCriticalSet.Counterexample
import PaperLib.Analysis.EllipticCriticalSet.Pushforward

/-!
# Scale-Normalized Unit-Ball Critical-Set Bounds and Local-to-Global Reductions

This module formulates the fixed-parameter scale-normalized unit-ball codimension-two Hausdorff
critical-set bound for divergence-form elliptic equations $\mathrm{div}(A \nabla u) = 0$ with
Hölder coefficients under normalized ball $L^2$-oscillation doubling, establishes basic parameter
monotonicity, one-dimensional critical-set emptiness, combined hypothesis non-vacuity, and planar
counting finiteness, and proves parameter equivalences, Lipschitz coefficient extension,
arbitrary-ball rescaling, diffeomorphism and boundary-collar transfers, and finite global covering
reductions under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fixed-parameter unit-ball critical-set bound (`2 ≤ d`)**:
   `HasUniformCriticalSetBound` at $(d, \lambda_0, \alpha, M, N_0)$ restricted to dimensions
   $d \ge 2$, together with its characterization `hasUniformCriticalSetBound_iff`, dimension guard
   `HasUniformCriticalSetBound.two_le` / `not_hasUniformCriticalSetBound_of_lt_two`, and parameter
   monotonicity lemmas (`mono_const`, `mono_ellipticity`, `mono_freq`).
2. **One-dimensional emptiness, non-vacuity, and planar finiteness**:
   `ellipticCriticalSet_unitBall_one_dim_eq_empty` and
   `ellipticCriticalSet_unitBall_one_dim_inter_eq_empty` ($d = 1$ emptiness without doubling or
   negative-dimension Hausdorff measures), `exists_nontrivial_unitBall_elliptic_solution`
   ($d \ge 2$, $A \equiv I_d$, $u(x) = \langle e_0, x \rangle$), and
   `HasUniformCriticalSetBound.exists_finite_and_ncard_le_two` ($d = 2$, cardinality bounded by
   $\lfloor C \rfloor$).
3. **Parameter equivalences and Lipschitz extension**:
   singular-set inheritance (`HasUniformCriticalSetBound.exists_singularSet_bound`), single-constant
   $\Lambda \ge 1$ form, contained-subball doubling form via `doublingFreqOfConst`, two-constant
   $(\lambda_*, \Lambda_*)$ form via `ellipticityRatioConst`, and extension/equivalence from
   $\alpha \in (0, 1)$ to $\alpha \in (0, 1]$ (`HasUniformCriticalSetBound.lipschitz_of_holder`,
   `hasUniformCriticalSetBound_of_forall_lt_one`,
   `forall_hasUniformCriticalSetBound_lt_one_iff_le_one`).
4. **Scale-invariant arbitrary-ball, diffeomorphism, boundary-collar, and global covering bounds**:
   scale-normalized $M_0 r_0^{-\alpha}$ ball bounds, bounded-radius $0 < r_0 \le R_{\max}$ and
   fixed-radius center-uniform ball bounds, $C^1$-immersion and Lipschitz boundary-collar bounds,
   and `Finset`-indexed interior and collar-plus-interior covering estimates.

## Main declarations

- `HasUniformCriticalSetBound`, `hasUniformCriticalSetBound_iff`,
  `HasUniformCriticalSetBound.two_le`, `not_hasUniformCriticalSetBound_of_lt_two`,
  `HasUniformCriticalSetBound.mono_const`, `HasUniformCriticalSetBound.mono_ellipticity`,
  `HasUniformCriticalSetBound.mono_freq`:
  fixed-parameter unit-ball codimension-two critical-set predicate (`2 ≤ d`) and basic API.
- `ellipticCriticalSet_unitBall_one_dim_eq_empty`,
  `ellipticCriticalSet_unitBall_one_dim_inter_eq_empty`,
  `exists_nontrivial_unitBall_elliptic_solution`,
  `HasUniformCriticalSetBound.exists_finite_and_ncard_le_two`:
  unconditional $d = 1$ emptiness, combined non-vacuity witness for $d \ge 2$, and planar
  finiteness with floor cardinality bound.
- `HasUniformCriticalSetBound.exists_singularSet_bound`,
  `exists_singleConst_criticalSet_bound_of_hasUniformCriticalSetBound`,
  `exists_subball_criticalSet_bound_of_hasUniformCriticalSetBound`,
  `exists_twoConst_criticalSet_bound_of_hasUniformCriticalSetBound`,
  `HasUniformCriticalSetBound.lipschitz_of_holder`,
  `hasUniformCriticalSetBound_of_forall_lt_one`,
  `forall_hasUniformCriticalSetBound_lt_one_iff_le_one`:
  parameter equivalences and Lipschitz extension.
- `HasUniformCriticalSetBound.exists_scaleNorm_ball_bound`,
  `HasUniformCriticalSetBound.exists_boundedRadius_ball_bound`,
  `HasUniformCriticalSetBound.exists_ball_criticalSet_bound`,
  `HasUniformCriticalSetBound.exists_diffeo_criticalSet_bound`,
  `HasUniformCriticalSetBound.exists_collar_boundaryCriticalSet_bound`,
  `HasUniformCriticalSetBound.exists_finset_ball_criticalSet_bound`,
  `HasUniformCriticalSetBound.exists_finset_collar_boundaryCriticalSet_bound`:
  arbitrary-ball rescaling, diffeomorphism, boundary-collar, and finite-covering reductions.

## References

- J. Cheeger and A. Naber, *Quantitative Stratification and the Regularity of Harmonic Maps and
  Minimal Currents*, Comm. Pure Appl. Math. 66 (2013), no. 6, 965–990.
  DOI: 10.1002/cpa.21446.
- J. Cheeger, A. Naber, and D. Valtorta, *Critical Sets of Elliptic Equations*,
  Comm. Pure Appl. Math. 68 (2015), no. 2, 173–209. DOI: 10.1002/cpa.21518.
- Q. Han and F. Lin, *Elliptic Partial Differential Equations*, Courant Lecture Notes,
  American Mathematical Society, 2000. DOI: 10.1090/cln/001. ISBN: 9780821826911.
- A. Logunov, *Nodal sets of Laplace eigenfunctions: polynomial upper estimates of the Hausdorff
  measure*, Ann. of Math. (2) 187 (2018), no. 1, 221–239. DOI: 10.4007/annals.2018.187.1.4.
- L. Simon, *Theorems on Regularity and Singularity of Energy Minimizing Maps*,
  Birkhäuser, 1996. DOI: 10.1007/978-3-0348-9193-6. ISBN: 9783764353971.
-/

public section

namespace PaperLib.Analysis.EllipticCriticalSet

section UniformUnitBallCriticalSetBound

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

/-- Fixed-parameter unit-ball codimension-two critical-set bound at
$(d, \lambda_0, \alpha, M, N_0)$: we have $d \ge 2$ and there exists $C > 0$ such that
$\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) \le C$ for every symmetric
$(\lambda_0, \lambda_0^{-1})$-uniformly elliptic, entrywise $(\alpha, M)$-Hölder matrix field $A$
on $B_4(0) \subseteq \mathbb{R}^d$ and every non-constant weak solution $u$ of
$\mathrm{div}(A \nabla u) = 0$ on $B_4(0)$ satisfying normalized ball $L^2$-oscillation doubling at
$(0, 1)$ with frequency parameter $N_0$. -/
@[expose] def HasUniformCriticalSetBound (d : ℕ) (lam α M N₀ : ℝ) : Prop :=
  2 ≤ d ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsUniformlyEllipticMatrixField lam A (ball 0 4) →
      HasHolderMatrixBound α M A (ball 0 4) →
      IsWeakDivFormSolutionOn A u (ball 0 4) →
      HasNormalizedBallL2DoublingOn u 0 1 N₀ →
      (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
        ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
      μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C

/-- Characterization of `HasUniformCriticalSetBound` at $(d, \lambda_0, \alpha, M, N_0)$. -/
theorem hasUniformCriticalSetBound_iff {d : ℕ} {lam α M N₀ : ℝ} :
    HasUniformCriticalSetBound d lam α M N₀ ↔
      2 ≤ d ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ),
          IsUniformlyEllipticMatrixField lam A (ball 0 4) →
          HasHolderMatrixBound α M A (ball 0 4) →
          IsWeakDivFormSolutionOn A u (ball 0 4) →
          HasNormalizedBallL2DoublingOn u 0 1 N₀ →
          (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
            ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
          μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C :=
  Iff.rfl

/-- Dimension lower bound `2 ≤ d` implied by `HasUniformCriticalSetBound d lam α M N₀`. -/
theorem HasUniformCriticalSetBound.two_le {d : ℕ} {lam α M N₀ : ℝ}
    (h : HasUniformCriticalSetBound d lam α M N₀) : 2 ≤ d :=
  h.1

/-- Failure of `HasUniformCriticalSetBound` in dimensions $d < 2$. -/
theorem not_hasUniformCriticalSetBound_of_lt_two {d : ℕ} (hd : d < 2) (lam α M N₀ : ℝ) :
    ¬ HasUniformCriticalSetBound d lam α M N₀ :=
  fun h ↦ absurd h.two_le (Nat.not_le_of_lt hd)

/-- Antitonicity of `HasUniformCriticalSetBound` in the Hölder seminorm constant $M$. -/
theorem HasUniformCriticalSetBound.mono_const {d : ℕ} {lam α M M' N₀ : ℝ}
    (h : HasUniformCriticalSetBound d lam α M' N₀) (hle : M ≤ M') :
    HasUniformCriticalSetBound d lam α M N₀ := by
  obtain ⟨hd, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  exact hasUniformCriticalSetBound_iff.mpr ⟨hd, C, hC_pos, fun A u hell hhol hsol hdoub hnc ↦
    hC A u hell (hhol.mono_const hle) hsol hdoub hnc⟩

/-- Monotonicity of `HasUniformCriticalSetBound` under tightening the ellipticity constant from
$\lambda_1 > 0$ to $\lambda \ge \lambda_1$. -/
theorem HasUniformCriticalSetBound.mono_ellipticity {d : ℕ} {lam lam₁ α M N₀ : ℝ}
    (h : HasUniformCriticalSetBound d lam₁ α M N₀) (hpos : 0 < lam₁) (hle : lam₁ ≤ lam) :
    HasUniformCriticalSetBound d lam α M N₀ := by
  obtain ⟨hd, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  exact hasUniformCriticalSetBound_iff.mpr ⟨hd, C, hC_pos, fun A u hell hhol hsol hdoub hnc ↦
    hC A u (hell.mono_ellipticity hpos hle) hhol hsol hdoub hnc⟩

/-- Antitonicity of `HasUniformCriticalSetBound` in the normalized doubling frequency parameter
$N_0$. -/
theorem HasUniformCriticalSetBound.mono_freq {d : ℕ} {lam α M N₀ N₁ : ℝ}
    (h : HasUniformCriticalSetBound d lam α M N₁) (hle : N₀ ≤ N₁) :
    HasUniformCriticalSetBound d lam α M N₀ := by
  obtain ⟨hd, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  exact hasUniformCriticalSetBound_iff.mpr ⟨hd, C, hC_pos, fun A u hell hhol hsol hdoub hnc ↦
    hC A u hell hhol hsol (hdoub.mono_freq hle) hnc⟩

/-- Unconditional one-dimensional critical-set emptiness on $B_4(0) \subseteq \mathbb{R}^1$:
every non-constant weak solution $u$ of $\mathrm{div}(A \nabla u) = 0$ on $B_4(0)$ with
uniformly elliptic, entrywise Hölder coefficient $A$ satisfies $\mathcal{C}(u, B_4(0)) = \emptyset$
without requiring oscillation doubling. -/
theorem ellipticCriticalSet_unitBall_one_dim_eq_empty {lam α M : ℝ}
    {A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hell : IsUniformlyEllipticMatrixField lam A (ball 0 4))
    (hhol : HasHolderMatrixBound α M A (ball 0 4))
    (hsol : IsWeakDivFormSolutionOn A u (ball 0 4))
    (hnc : ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 4,
      ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 4, u x ≠ u y) :
    ellipticCriticalSet u (ball 0 4) = ∅ :=
  ellipticCriticalSet_one_dim_eq_empty hell (hhol.continuousOn_entry 0 0) hsol hnc

/-- Unconditional one-dimensional interior critical-set emptiness on
$\mathcal{C}(u, B_4(0)) \cap B_1(0)$ for non-constant weak divergence-form elliptic solutions with
uniformly elliptic Hölder coefficients. -/
theorem ellipticCriticalSet_unitBall_one_dim_inter_eq_empty {lam α M : ℝ}
    {A : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hell : IsUniformlyEllipticMatrixField lam A (ball 0 4))
    (hhol : HasHolderMatrixBound α M A (ball 0 4))
    (hsol : IsWeakDivFormSolutionOn A u (ball 0 4))
    (hnc : ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 4,
      ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 4, u x ≠ u y) :
    ellipticCriticalSet u (ball 0 4) ∩ ball 0 1 = ∅ := by
  rw [ellipticCriticalSet_unitBall_one_dim_eq_empty hell hhol hsol hnc, empty_inter]

/-- Combined non-vacuity witness for the unit-ball critical-set hypotheses in every dimension
$d \ge 2$ and for every $\alpha \in (0, 1]$: $A \equiv I_d$ and $u(x) = \langle e_0, x \rangle$ on
$B_4(0) \subseteq \mathbb{R}^d$ simultaneously satisfy symmetric $(1, 1)$-uniform ellipticity,
$(\alpha, 0)$-Hölder regularity, weak divergence-form solvability, normalized ball
$L^2$-oscillation doubling at $(0, 1)$ with $N_0 = 1$, non-constancy on $B_4(0)$, and
$\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) = 0$. -/
theorem exists_nontrivial_unitBall_elliptic_solution {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∃ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsUniformlyEllipticMatrixField 1 A (ball 0 4) ∧
      HasHolderMatrixBound α 0 A (ball 0 4) ∧
      IsWeakDivFormSolutionOn A u (ball 0 4) ∧
      HasNormalizedBallL2DoublingOn u 0 1 1 ∧
      (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
        ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) ∧
      μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by intro h; rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  refine ⟨fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ), fun x ↦ ⟪e₀, x⟫ + 0,
    isUniformlyEllipticMatrixField_one d (ball 0 4),
    hasHolderMatrixBound_const hα_pos hα_le 1 (ball 0 4),
    isWeakDivFormSolutionOn_const_matrix_inner_add_const 1 e₀ 0 isOpen_ball,
    hasNormalizedBallL2DoublingOn_inner_add_const e₀ 0 0 zero_lt_one,
    ?_,
    hausdorffMeasure_ellipticCriticalSet_inner_add_const_of_ne_zero he₀_ne 0
      (ball 0 4) (ball 0 1) (d - 2 : ℝ)⟩
  refine ⟨0, mem_ball_self (by norm_num), e₀, by rw [mem_ball_zero_iff, he₀_norm]; norm_num, ?_⟩
  simp [he₀_norm]

/-- Planar finiteness and explicit floor cardinality bound: if `HasUniformCriticalSetBound 2` holds
at $(\lambda_0, \alpha, M, N_0)$, there exists $C > 0$ such that for every admissible pair $(A, u)$
on $B_4(0) \subseteq \mathbb{R}^2$, the set $\mathcal{C}(u, B_4(0)) \cap B_1(0)$ is finite with
cardinality bounded by $\lfloor C \rfloor$. -/
theorem HasUniformCriticalSetBound.exists_finite_and_ncard_le_two {lam α M N₀ : ℝ}
    (h : HasUniformCriticalSetBound 2 lam α M N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4, u x ≠ u y) →
        (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1).Finite ∧
          (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1).ncard ≤ ⌊C⌋₊ := by
  obtain ⟨_, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  refine ⟨C, hC_pos, fun A u hell hhol hsol hdoub hnc ↦ ?_⟩
  have hmeas := hC A u hell hhol hsol hdoub hnc
  rw [Nat.cast_ofNat] at hmeas
  exact finite_and_ncard_le_of_hausdorffMeasure_planar_le hC_pos.le hmeas

end UniformUnitBallCriticalSetBound

section ParameterEquivalences

open MeasureTheory Metric Set
open scoped ENNReal

/-- Singular-set codimension-two Hausdorff measure bound deduced from
`HasUniformCriticalSetBound`: $\mathcal{H}^{d-2}(\mathcal{S}(u, B_4(0)) \cap B_1(0)) \le C$
under the unit-ball elliptic, $(\alpha, M)$-Hölder, and normalized doubling hypotheses. -/
theorem HasUniformCriticalSetBound.exists_singularSet_bound {d : ℕ} {lam α M N₀ : ℝ}
    (h : HasUniformCriticalSetBound d lam α M N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticSingularSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  obtain ⟨_, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  exact ⟨C, hC_pos, fun A u hell hhol hsol hdoub hnc ↦
    (measure_mono (inter_subset_inter_left _
      (ellipticSingularSet_subset_ellipticCriticalSet u (ball 0 4)))).trans
      (hC A u hell hhol hsol hdoub hnc)⟩

/-- Single-constant form deduced from `HasUniformCriticalSetBound d Λ⁻¹ α Λ N₀`: for
$\Lambda \ge 1$, a single constant $C > 0$ bounds
$\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) \le C$ uniformly over all $\lambda_0 > 0$
and $M$ with $\lambda_0^{-1} \le \Lambda$ and $M \le \Lambda$. -/
theorem exists_singleConst_criticalSet_bound_of_hasUniformCriticalSetBound
    {d : ℕ} {α Λ N₀ : ℝ} (hΛ : 1 ≤ Λ) (h : HasUniformCriticalSetBound d Λ⁻¹ α Λ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam M : ℝ) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        0 < lam → lam⁻¹ ≤ Λ → M ≤ Λ →
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨_, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  refine ⟨C, hC_pos, fun lam M A u hlam_pos hlam_inv hM_le hell hhol hsol hdoub hnc ↦ ?_⟩
  have hlam_ge : Λ⁻¹ ≤ lam := (inv_le_comm₀ hlam_pos hΛ_pos).mp hlam_inv
  exact hC A u (hell.mono_ellipticity (inv_pos.mpr hΛ_pos) hlam_ge)
    (hhol.mono_const hM_le) hsol hdoub hnc

/-- Contained-subball doubling form deduced from
`HasUniformCriticalSetBound d lam α M (doublingFreqOfConst D₀)`: replacing normalized doubling at
$(0, 1)$ by `HasSubballL2DoublingOn u (ball 0 4) D₀` for any $D_0 \in \mathbb{R}$ yields a uniform
bound $\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) \le C$. -/
theorem exists_subball_criticalSet_bound_of_hasUniformCriticalSetBound
    {d : ℕ} {lam α M : ℝ} (D₀ : ℝ)
    (h : HasUniformCriticalSetBound d lam α M (doublingFreqOfConst D₀)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasSubballL2DoublingOn u (ball 0 4) D₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  obtain ⟨_, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  refine ⟨C, hC_pos, fun A u hell hhol hsol hsub_doub hnc ↦ ?_⟩
  have h4 : (4 : ℝ) * 1 = 4 := mul_one 4
  exact hC A u hell hhol hsol ((h4.symm ▸ hsub_doub).hasNormalizedBallL2DoublingOn zero_lt_one) hnc

/-- Two-constant $(\lambda_*, \Lambda_*)$ ellipticity form ($0 < \lambda_* \le \Lambda_*$) deduced
from `HasUniformCriticalSetBound d (ellipticityRatioConst lam_lo lam_hi) α M N₀` on
$B_4(0) \subseteq \mathbb{R}^d$. -/
theorem exists_twoConst_criticalSet_bound_of_hasUniformCriticalSetBound
    {d : ℕ} {lam_lo lam_hi α M N₀ : ℝ} (hlo : 0 < lam_lo) (hle : lam_lo ≤ lam_hi)
    (h : HasUniformCriticalSetBound d (ellipticityRatioConst lam_lo lam_hi) α M N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, (A x).IsSymm) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, ∀ ξ : EuclideanSpace ℝ (Fin d),
          lam_lo * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A x i j * ξ i * ξ j ≤ lam_hi * ‖ξ‖ ^ 2) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  obtain ⟨_, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  exact ⟨C, hC_pos, fun A u hsymm hquad hhol hsol hdoub hnc ↦
    hC A u (isUniformlyEllipticMatrixField_ellipticityRatioConst hlo hle hsymm hquad)
      hhol hsol hdoub hnc⟩

/-- Lipschitz unit-ball critical-set bound ($\alpha = 1$) deduced from any Hölder bound
`HasUniformCriticalSetBound d lam α (L * (2 * 4) ^ (1 - α)) N₀` with $\alpha \in (0, 1]$. -/
theorem HasUniformCriticalSetBound.lipschitz_of_holder {d : ℕ} {lam α L N₀ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (h : HasUniformCriticalSetBound d lam α (L * (2 * 4 : ℝ) ^ (1 - α)) N₀) :
    HasUniformCriticalSetBound d lam 1 L N₀ := by
  obtain ⟨hd, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  exact hasUniformCriticalSetBound_iff.mpr ⟨hd, C, hC_pos, fun A u hell hLip hsol hdoub hnc ↦
    hC A u hell (hLip.of_lipschitz_ball hα_pos hα_le (by norm_num)) hsol hdoub hnc⟩

/-- Pointwise extension of `HasUniformCriticalSetBound` from $\alpha' \in (0, 1)$ (across all
$M' \ge 0$) to every exponent $\alpha \in (0, 1]$ and $M \ge 0$ at fixed $(d, \lambda_0, N_0)$. -/
theorem hasUniformCriticalSetBound_of_forall_lt_one {d : ℕ} {lam α M N₀ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M)
    (h : ∀ α' : ℝ, 0 < α' → α' < 1 → ∀ M' : ℝ, 0 ≤ M' →
      HasUniformCriticalSetBound d lam α' M' N₀) :
    HasUniformCriticalSetBound d lam α M N₀ := by
  rcases lt_or_eq_of_le hα_le with hα_lt | rfl
  · exact h α hα_pos hα_lt M hM
  · have hM' : 0 ≤ M * (2 * 4 : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
      mul_nonneg hM (Real.rpow_nonneg (by norm_num) _)
    exact (h (1 / 2) (by norm_num) (by norm_num) _ hM').lipschitz_of_holder
      (by norm_num) (by norm_num)

/-- Equivalence at fixed $(d, \lambda_0, N_0)$ between validity of `HasUniformCriticalSetBound`
over all $\alpha \in (0, 1)$, $M \ge 0$ and validity over all $\alpha \in (0, 1]$, $M \ge 0$. -/
theorem forall_hasUniformCriticalSetBound_lt_one_iff_le_one {d : ℕ} {lam N₀ : ℝ} :
    (∀ α, 0 < α → α < 1 → ∀ M, 0 ≤ M → HasUniformCriticalSetBound d lam α M N₀) ↔
      (∀ α, 0 < α → α ≤ 1 → ∀ M, 0 ≤ M → HasUniformCriticalSetBound d lam α M N₀) :=
  ⟨fun h _ hα_pos hα_le _ hM ↦ hasUniformCriticalSetBound_of_forall_lt_one hα_pos hα_le hM h,
    fun h _ hα_pos hα_lt _ hM ↦ h _ hα_pos hα_lt.le _ hM⟩

end ParameterEquivalences

section GlobalCoveringReductions

open MeasureTheory Metric Set Finset
open scoped ContDiff ENNReal NNReal

/-- Scale-invariant arbitrary-ball codimension-two critical-set bound deduced from
`HasUniformCriticalSetBound d lam α M₀ N₀`: there exists $C > 0$ such that for every center
$x_0 \in \mathbb{R}^d$ and radius $r_0 > 0$, every admissible $(A, u)$ on $B_{4 r_0}(x_0)$ with
scale-normalized Hölder constant $M_0 r_0^{-\alpha}$ satisfies
$\mathcal{H}^{d-2}(\mathcal{C}(u, B_{4 r_0}(x_0)) \cap B_{r_0}(x_0)) \le C r_0^{d-2}$. -/
theorem HasUniformCriticalSetBound.exists_scaleNorm_ball_bound
    {d : ℕ} {lam α M₀ N₀ : ℝ} (h : HasUniformCriticalSetBound d lam α M₀ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ), 0 < r₀ →
        ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ),
          IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α (M₀ * (r₀ ^ α)⁻¹) A (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A u (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u x ≠ u y) →
          μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) ≤
            ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) := by
  obtain ⟨hd, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp h
  refine ⟨C, hC_pos, fun x₀ r₀ hr₀ A u hell hhol hsol hdoub hnc ↦ ?_⟩
  have hmaps : MapsTo (fun z ↦ x₀ + r₀ • z) (ball 0 4) (ball x₀ (4 * r₀)) := fun z hz ↦ by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
    have hz' : ‖z‖ < 4 := mem_ball_zero_iff.mp hz
    nlinarith
  have hell_z : IsUniformlyEllipticMatrixField lam (fun z ↦ A (x₀ + r₀ • z)) (ball 0 4) :=
    hell.comp_add_smul hmaps
  have hhol_z : HasHolderMatrixBound α M₀ (fun z ↦ A (x₀ + r₀ • z)) (ball 0 4) :=
    inv_mul_cancel_right₀ (Real.rpow_pos_of_pos hr₀ α).ne' M₀ ▸ hhol.comp_add_smul hr₀.le hmaps
  have hsol_z : IsWeakDivFormSolutionOn (fun z ↦ A (x₀ + r₀ • z))
      (fun z ↦ u (x₀ + r₀ • z)) (ball 0 4) :=
    hsol.comp_add_smul hr₀ isOpen_ball hmaps
  have hdoub_z : HasNormalizedBallL2DoublingOn (fun z ↦ u (x₀ + r₀ • z)) 0 1 N₀ := by
    have hd1 : HasNormalizedBallL2DoublingOn (fun z ↦ 1 * u (x₀ + r₀ • z) + 0) 0 1 N₀ := by
      rw [hasNormalizedBallL2DoublingOn_comp_add_smul_iff u x₀ 0 hr₀ one_ne_zero 0 N₀,
        smul_zero, add_zero, mul_one]
      exact hdoub
    simpa only [one_mul, add_zero] using hd1
  have hnc_z : ∃ z₁ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
      ∃ z₂ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
        u (x₀ + r₀ • z₁) ≠ u (x₀ + r₀ • z₂) := by
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnc
    have hz_mem : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ ball x₀ (4 * r₀) →
        r₀⁻¹ • (x - x₀) ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4 := fun {x} hx ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀),
        inv_mul_lt_iff₀ hr₀]
      linarith [show ‖x - x₀‖ < 4 * r₀ by simpa [mem_ball, dist_eq_norm] using hx]
    exact ⟨r₀⁻¹ • (x₁ - x₀), hz_mem hx₁, r₀⁻¹ • (x₂ - x₀), hz_mem hx₂,
      by simpa [smul_inv_smul₀ hr₀.ne'] using hne⟩
  have hunit := hC (fun z ↦ A (x₀ + r₀ • z)) (fun z ↦ u (x₀ + r₀ • z))
    hell_z hhol_z hsol_z hdoub_z hnc_z
  have himg_eq : (fun z ↦ x₀ + r₀ • z) ''
      (ellipticCriticalSet (fun z ↦ u (x₀ + r₀ • z)) (ball 0 4) ∩ ball 0 1) =
      ellipticCriticalSet u (ball x₀ (4 * r₀)) ∩ ball x₀ r₀ := by
    simpa only [one_mul, add_zero] using
      image_add_smul_ellipticCriticalSet_inter_ball u x₀ (c := 1) (R := 4) (r := 1) hr₀
        one_ne_zero 0
  have hd2_nonneg : 0 ≤ (d - 2 : ℝ) := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hd)
  rw [← himg_eq, hausdorffMeasure_add_smul_image x₀ hr₀ hd2_nonneg,
    ENNReal.ofReal_mul hC_pos.le, mul_comm (ENNReal.ofReal C)]
  exact mul_le_mul_right hunit (ENNReal.ofReal (r₀ ^ (d - 2 : ℝ)))

/-- Bounded-radius arbitrary-ball codimension-two critical-set bound ($0 < r_0 \le R_{\max}$)
deduced from `HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀` at unscaled
$(\alpha, M)$-Hölder seminorm ($\alpha \ge 0$, $M \ge 0$, $R_{\max} > 0$). -/
theorem HasUniformCriticalSetBound.exists_boundedRadius_ball_bound
    {d : ℕ} {lam α M R_max N₀ : ℝ} (hα_nonneg : 0 ≤ α) (hM : 0 ≤ M) (hR_max : 0 < R_max)
    (h : HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ), 0 < r₀ → r₀ ≤ R_max →
        ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ),
          IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α M A (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A u (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u x ≠ u y) →
          μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) ≤
            ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := h.exists_scaleNorm_ball_bound
  refine ⟨C, hC_pos, fun x₀ r₀ hr₀ hr₀_le A u hell hhol hsol hdoub hnc ↦ ?_⟩
  have hM_le : M ≤ M * R_max ^ α * (r₀ ^ α)⁻¹ := by
    have hRpow_pos : 0 < R_max ^ α := Real.rpow_pos_of_pos hR_max α
    calc
      M = M * R_max ^ α * (R_max ^ α)⁻¹ := (mul_inv_cancel_right₀ hRpow_pos.ne' M).symm
      _ ≤ M * R_max ^ α * (r₀ ^ α)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (inv_anti₀ (Real.rpow_pos_of_pos hr₀ α) (Real.rpow_le_rpow hr₀.le hr₀_le hα_nonneg))
          (mul_nonneg hM hRpow_pos.le)
  exact hC x₀ r₀ hr₀ A u hell (hhol.mono_const hM_le) hsol hdoub hnc

/-- Arbitrary-ball codimension-two critical-set bound at fixed radius $r_0 > 0$, uniform over all
centers $x_0 \in \mathbb{R}^d$, deduced from
`HasUniformCriticalSetBound d lam α (M * r₀ ^ α) N₀`. -/
theorem HasUniformCriticalSetBound.exists_ball_criticalSet_bound
    {d : ℕ} {lam α M r₀ N₀ : ℝ} (hα_nonneg : 0 ≤ α) (hM : 0 ≤ M) (hr₀ : 0 < r₀)
    (h : HasUniformCriticalSetBound d lam α (M * r₀ ^ α) N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d))
        (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
        HasHolderMatrixBound α M A (ball x₀ (4 * r₀)) →
        IsWeakDivFormSolutionOn A u (ball x₀ (4 * r₀)) →
        HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ →
        (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) ≤
          ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := h.exists_boundedRadius_ball_bound hα_nonneg hM hr₀
  exact ⟨C, hC_pos, fun x₀ A u ↦ hC x₀ r₀ hr₀ le_rfl A u⟩

/-- $C^1$-diffeomorphism interior critical-set bound deduced from
`HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀`: if $G \in C^1(B_{4 r_0}(x_0))$ has
bijective differential on $B_{r_0}(x_0)$ and is $K$-Lipschitz on $B_{r_0}(x_0)$, and
$\tilde{u} = u \circ G$ on $B_{4 r_0}(x_0)$ for an admissible pair $(A, \tilde{u})$ with
$0 < r_0 \le R_{\max}$, then
$\mathcal{H}^{d-2}(\mathcal{C}(u, G(B_{4 r_0}(x_0))) \cap G(B_{r_0}(x_0))) \le
K^{d-2} C r_0^{d-2}$. -/
theorem HasUniformCriticalSetBound.exists_diffeo_criticalSet_bound
    {d : ℕ} {lam α M R_max N₀ : ℝ} (hα_nonneg : 0 ≤ α) (hM : 0 ≤ M) (hR_max : 0 < R_max)
    (h : HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ), 0 < r₀ → r₀ ≤ R_max →
        ∀ (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0)
          (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u u_tilde : EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiffOn ℝ 1 G (ball x₀ (4 * r₀)) →
          (∀ x ∈ ball x₀ r₀, Function.Bijective (fderiv ℝ G x)) →
          LipschitzOnWith K G (ball x₀ r₀) →
          EqOn u_tilde (u ∘ G) (ball x₀ (4 * r₀)) →
          IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α M A (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A u_tilde (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u_tilde x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u_tilde x ≠ u_tilde y) →
          μH[(d - 2 : ℝ)]
            (ellipticCriticalSet u (G '' ball x₀ (4 * r₀)) ∩ G '' ball x₀ r₀) ≤
            ENNReal.ofReal ((K : ℝ) ^ (d - 2) * C * r₀ ^ (d - 2 : ℝ)) := by
  have hd : 2 ≤ d := h.two_le
  obtain ⟨C, hC_pos, hC⟩ := h.exists_boundedRadius_ball_bound hα_nonneg hM hR_max
  refine ⟨C, hC_pos, fun x₀ r₀ hr₀ hr₀_le G K A u u_tilde hG_c1 hG_bij hG_lip heq
    hell hhol hsol hdoub hnc ↦ ?_⟩
  have hdiffeo := hausdorffMeasure_ellipticCriticalSet_image_le_of_contDiffOn hd hG_lip
    isOpen_ball (ball_subset_ball (by linarith)) hG_c1 hG_bij heq
  have hbound := hC x₀ r₀ hr₀ hr₀_le A u_tilde hell hhol hsol hdoub hnc
  calc μH[(d - 2 : ℝ)] (ellipticCriticalSet u (G '' ball x₀ (4 * r₀)) ∩ G '' ball x₀ r₀)
      ≤ (K : ℝ≥0∞) ^ (d - 2 : ℝ) *
          μH[(d - 2 : ℝ)] (ellipticCriticalSet u_tilde (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) := hdiffeo
    _ ≤ ENNReal.ofReal ((K : ℝ) ^ (d - 2)) * ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) := by
          have hK : ((K : ℝ≥0∞) ^ (d - 2 : ℝ)) = ENNReal.ofReal ((K : ℝ) ^ (d - 2)) := by
            rw [show (d - 2 : ℝ) = ((d - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hd]; norm_num,
              ENNReal.rpow_natCast, ENNReal.ofReal_pow (NNReal.coe_nonneg K),
              ENNReal.ofReal_coe_nnreal]
          rw [hK]
          exact mul_le_mul_right hbound _
    _ = ENNReal.ofReal ((K : ℝ) ^ (d - 2) * C * r₀ ^ (d - 2 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg K) _), mul_assoc]

/-- Boundary-collar critical-set bound deduced from
`HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀` along a $K$-Lipschitz collar map $G$ on
$S \subseteq B_{r_0}(x_0)$ ($0 < r_0 \le R_{\max}$) transferring closure-relative critical points
of $u$ on $\overline{D}$ to interior critical points of an admissible solution $\tilde{u}$ on
$B_{4 r_0}(x_0)$. -/
theorem HasUniformCriticalSetBound.exists_collar_boundaryCriticalSet_bound
    {d : ℕ} {lam α M R_max N₀ : ℝ} (hα_nonneg : 0 ≤ α) (hM : 0 ≤ M) (hR_max : 0 < R_max)
    (h : HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ),
        0 < r₀ → r₀ ≤ R_max →
        ∀ (S : Set (EuclideanSpace ℝ (Fin d)))
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0)
          (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u u_tilde : EuclideanSpace ℝ (Fin d) → ℝ),
          S ⊆ ball x₀ r₀ →
          (∀ x ∈ S, fderivWithin ℝ u (closure D) (G x) = 0 → fderiv ℝ u_tilde x = 0) →
          LipschitzOnWith K G S →
          IsUniformlyEllipticMatrixField lam A_tilde (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α M A_tilde (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A_tilde u_tilde (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u_tilde x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u_tilde x ≠ u_tilde y) →
          μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ G '' S) ≤
            ENNReal.ofReal ((K : ℝ) ^ (d - 2) * C * r₀ ^ (d - 2 : ℝ)) := by
  have hd : 2 ≤ d := h.two_le
  obtain ⟨C, hC_pos, hC⟩ := h.exists_boundedRadius_ball_bound hα_nonneg hM hR_max
  refine ⟨C, hC_pos, fun D x₀ r₀ hr₀ hr₀_le S G K A_tilde u u_tilde hS_sub hcrit hLip
    hell hhol hsol hdoub hnc ↦ ?_⟩
  refine (hausdorffMeasure_boundaryCriticalSet_image_le_of_ball_bound hd hr₀ hS_sub hcrit hLip
    (hC x₀ r₀ hr₀ hr₀_le A_tilde u_tilde hell hhol hsol hdoub hnc)).trans_eq ?_
  congr 1; ring

/-- Finite ball-covering interior critical-set bound deduced from
`HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀`: if
$W \subseteq \bigcup_{i \in I} B_{r_i}(x_i)$ with $0 < r_i \le R_{\max}$ and
$B_{4 r_i}(x_i) \subseteq U$, and on $U$ an admissible pair $(A, u)$ is non-constant with
normalized doubling $(x_i, r_i, N_0)$ on each $B_{4 r_i}(x_i)$, then
$\mathcal{H}^{d-2}(\mathcal{C}(u, U) \cap W) \le C \sum_{i \in I} r_i^{d-2}$. -/
theorem HasUniformCriticalSetBound.exists_finset_ball_criticalSet_bound
    {d : ℕ} {lam α M R_max N₀ : ℝ} (hα_nonneg : 0 ≤ α) (hM : 0 ≤ M) (hR_max : 0 < R_max)
    (h : HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
        (U W : Set (EuclideanSpace ℝ (Fin d)))
        (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        W ⊆ ⋃ i ∈ I, ball (x i) (r i) →
        (∀ i ∈ I, 0 < r i ∧ r i ≤ R_max ∧ ball (x i) (4 * r i) ⊆ U) →
        IsUniformlyEllipticMatrixField lam A U →
        HasHolderMatrixBound α M A U →
        IsWeakDivFormSolutionOn A u U →
        (∀ i ∈ I, HasNormalizedBallL2DoublingOn u (x i) (r i) N₀) →
        (∀ i ∈ I, ∃ p ∈ ball (x i) (4 * r i), ∃ q ∈ ball (x i) (4 * r i), u p ≠ u q) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u U ∩ W) ≤
          ENNReal.ofReal (C * ∑ i ∈ I, (r i) ^ (d - 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := h.exists_boundedRadius_ball_bound hα_nonneg hM hR_max
  refine ⟨C, hC_pos, fun I x r U W A u hcov hballs hell hhol hsol hdoub hnc ↦ ?_⟩
  have hcov_le := hausdorffMeasure_inter_le_sum_of_subset_biUnion (d - 2 : ℝ)
    (ellipticCriticalSet u U) I (fun i ↦ ball (x i) (r i)) hcov
  have hterm : ∀ i ∈ I,
      μH[(d - 2 : ℝ)] (ellipticCriticalSet u U ∩ ball (x i) (r i)) ≤
        ENNReal.ofReal (C * (r i) ^ (d - 2 : ℝ)) := fun i hi ↦ by
    obtain ⟨hri_pos, hri_le, hsub_U⟩ := hballs i hi
    have heq_inter : ellipticCriticalSet u U ∩ ball (x i) (r i) =
        ellipticCriticalSet u (ball (x i) (4 * r i)) ∩ ball (x i) (r i) := by
      ext y; simp only [mem_inter_iff, mem_ellipticCriticalSet_iff]
      exact ⟨fun ⟨⟨_, hfy⟩, hyr⟩ ↦ ⟨⟨ball_subset_ball (by linarith) hyr, hfy⟩, hyr⟩,
        fun ⟨⟨hy4, hfy⟩, hyr⟩ ↦ ⟨⟨hsub_U hy4, hfy⟩, hyr⟩⟩
    rw [heq_inter]
    exact hC (x i) (r i) hri_pos hri_le A u (hell.mono_set hsub_U) (hhol.mono_set hsub_U)
      (hsol.mono_open isOpen_ball hsub_U) (hdoub i hi) (hnc i hi)
  have hsum_eq : (∑ i ∈ I, ENNReal.ofReal (C * (r i) ^ (d - 2 : ℝ))) =
      ENNReal.ofReal (C * ∑ i ∈ I, (r i) ^ (d - 2 : ℝ)) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i hi ↦
      mul_nonneg hC_pos.le (Real.rpow_nonneg (hballs i hi).1.le _)]
  exact hcov_le.trans ((Finset.sum_le_sum hterm).trans_eq hsum_eq)

/-- Global finite boundary-collar and interior-ball covering bound deduced from
`HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀`: when $W \subseteq \mathbb{R}^d$ is
covered by finitely many Lipschitz boundary-collar patches $G_j(S_j)$ ($j \in J$,
$0 < \rho_j \le R_{\max}$) and interior balls $B_{r_i}(x_i)$ ($i \in I$, $0 < r_i \le R_{\max}$,
$B_{4 r_i}(x_i) \subseteq D$) inside an open domain $D$,
$\mathcal{H}^{d-2}(\mathcal{C}_{\overline{D}}(u) \cap W) \le
C \bigl(\sum_{j \in J} K_j^{d-2} \rho_j^{d-2} + \sum_{i \in I} r_i^{d-2}\bigr)$. -/
theorem HasUniformCriticalSetBound.exists_finset_collar_boundaryCriticalSet_bound
    {d : ℕ} {lam α M R_max N₀ : ℝ} (hα_nonneg : 0 ≤ α) (hM : 0 ≤ M) (hR_max : 0 < R_max)
    (h : HasUniformCriticalSetBound d lam α (M * R_max ^ α) N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι κ : Type*} (D W : Set (EuclideanSpace ℝ (Fin d)))
        (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (J : Finset κ) (z : κ → EuclideanSpace ℝ (Fin d)) (ρ : κ → ℝ)
        (S : κ → Set (EuclideanSpace ℝ (Fin d)))
        (G : κ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : κ → ℝ≥0)
        (A_bdry : κ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u_bdry : κ → EuclideanSpace ℝ (Fin d) → ℝ)
        (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
        (A_int : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsOpen D →
        W ⊆ (⋃ j ∈ J, G j '' S j) ∪ (⋃ i ∈ I, ball (x i) (r i)) →
        (∀ j ∈ J, 0 < ρ j ∧ ρ j ≤ R_max ∧ S j ⊆ ball (z j) (ρ j) ∧
          (∀ y ∈ S j, fderivWithin ℝ u (closure D) (G j y) = 0 → fderiv ℝ (u_bdry j) y = 0) ∧
          LipschitzOnWith (K j) (G j) (S j) ∧
          IsUniformlyEllipticMatrixField lam (A_bdry j) (ball (z j) (4 * ρ j)) ∧
          HasHolderMatrixBound α M (A_bdry j) (ball (z j) (4 * ρ j)) ∧
          IsWeakDivFormSolutionOn (A_bdry j) (u_bdry j) (ball (z j) (4 * ρ j)) ∧
          HasNormalizedBallL2DoublingOn (u_bdry j) (z j) (ρ j) N₀ ∧
          (∃ p ∈ ball (z j) (4 * ρ j), ∃ q ∈ ball (z j) (4 * ρ j),
            u_bdry j p ≠ u_bdry j q)) →
        (∀ i ∈ I, 0 < r i ∧ r i ≤ R_max ∧ ball (x i) (4 * r i) ⊆ D ∧
          HasNormalizedBallL2DoublingOn u (x i) (r i) N₀ ∧
          (∃ p ∈ ball (x i) (4 * r i), ∃ q ∈ ball (x i) (4 * r i), u p ≠ u q)) →
        IsUniformlyEllipticMatrixField lam A_int D →
        HasHolderMatrixBound α M A_int D →
        IsWeakDivFormSolutionOn A_int u D →
        μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ W) ≤
          ENNReal.ofReal (C * ((∑ j ∈ J, ((K j : ℝ) ^ (d - 2) * (ρ j) ^ (d - 2 : ℝ))) +
            ∑ i ∈ I, (r i) ^ (d - 2 : ℝ))) := by
  have hd : 2 ≤ d := h.two_le
  obtain ⟨C, hC_pos, hC⟩ := h.exists_boundedRadius_ball_bound hα_nonneg hM hR_max
  refine ⟨C, hC_pos, fun D W u J z ρ S G K A_bdry u_bdry I x r A_int hD_open hcov
    hbdry hint_balls hell_int hhol_int hsol_int ↦ ?_⟩
  let W_bdry : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j ∈ J, G j '' S j
  let W_int : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i ∈ I, ball (x i) (r i)
  have hsplit : boundaryCriticalSet u D ∩ W ⊆
      (boundaryCriticalSet u D ∩ W_bdry) ∪ (boundaryCriticalSet u D ∩ W_int) :=
    fun _ ⟨hyc, hyW⟩ ↦ (hcov hyW).imp (⟨hyc, ·⟩) (⟨hyc, ·⟩)
  have hmeas_split : μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ W) ≤
      μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ W_bdry) +
        μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ W_int) :=
    (measure_mono hsplit).trans (measure_union_le _ _)
  have hbdry_sum : μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ W_bdry) ≤
      ∑ j ∈ J, ENNReal.ofReal (C * ((K j : ℝ) ^ (d - 2) * (ρ j) ^ (d - 2 : ℝ))) := by
    refine (hausdorffMeasure_inter_le_sum_of_subset_biUnion (d - 2 : ℝ)
      (boundaryCriticalSet u D) J (fun j ↦ G j '' S j) Subset.rfl).trans
      (Finset.sum_le_sum fun j hj ↦ ?_)
    obtain ⟨hρ_pos, hρ_le, hSj_sub, hcrit_j, hLip_j, hell_j, hhol_j, hsol_j,
      hdoub_j, hnc_j⟩ := hbdry j hj
    exact hausdorffMeasure_boundaryCriticalSet_image_le_of_ball_bound hd hρ_pos hSj_sub hcrit_j
      hLip_j (hC (z j) (ρ j) hρ_pos hρ_le (A_bdry j) (u_bdry j) hell_j hhol_j hsol_j hdoub_j hnc_j)
  have hint_sum : μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ W_int) ≤
      ∑ i ∈ I, ENNReal.ofReal (C * (r i) ^ (d - 2 : ℝ)) := by
    refine (hausdorffMeasure_inter_le_sum_of_subset_biUnion (d - 2 : ℝ)
      (boundaryCriticalSet u D) I (fun i ↦ ball (x i) (r i)) Subset.rfl).trans
      (Finset.sum_le_sum fun i hi ↦ ?_)
    obtain ⟨hri_pos, hri_le, hsub_D, hdoub_i, hnc_i⟩ := hint_balls i hi
    have hr_sub_D : ball (x i) (r i) ⊆ D :=
      (ball_subset_ball (by linarith : r i ≤ 4 * r i)).trans hsub_D
    have heq_int : boundaryCriticalSet u D ∩ ball (x i) (r i) =
        ellipticCriticalSet u (ball (x i) (4 * r i)) ∩ ball (x i) (r i) := by
      have hopen_eq := boundaryCriticalSet_inter_eq_ellipticCriticalSet_of_isOpen (u := u) hD_open
      ext y; refine ⟨fun ⟨hyb, hyr⟩ ↦ ?_, fun ⟨⟨_, hfy⟩, hyr⟩ ↦ ?_⟩
      · have hyD : y ∈ boundaryCriticalSet u D ∩ D := ⟨hyb, hr_sub_D hyr⟩
        rw [hopen_eq, mem_ellipticCriticalSet_iff] at hyD
        exact ⟨⟨ball_subset_ball (by linarith) hyr, hyD.2⟩, hyr⟩
      · have hyc : y ∈ ellipticCriticalSet u D :=
          mem_ellipticCriticalSet_iff.mpr ⟨hr_sub_D hyr, hfy⟩
        rw [← hopen_eq] at hyc; exact ⟨hyc.1, hyr⟩
    rw [heq_int]
    exact hC (x i) (r i) hri_pos hri_le A_int u (hell_int.mono_set hsub_D)
      (hhol_int.mono_set hsub_D) (hsol_int.mono_open isOpen_ball hsub_D) hdoub_i hnc_i
  have hrhs_combine :
      (∑ j ∈ J, ENNReal.ofReal (C * ((K j : ℝ) ^ (d - 2) * (ρ j) ^ (d - 2 : ℝ)))) +
        (∑ i ∈ I, ENNReal.ofReal (C * (r i) ^ (d - 2 : ℝ))) =
      ENNReal.ofReal (C * ((∑ j ∈ J, ((K j : ℝ) ^ (d - 2) * (ρ j) ^ (d - 2 : ℝ))) +
        ∑ i ∈ I, (r i) ^ (d - 2 : ℝ))) := by
    have hnonneg_j : ∀ j ∈ J, 0 ≤ C * ((K j : ℝ) ^ (d - 2) * (ρ j) ^ (d - 2 : ℝ)) :=
      fun j hj ↦ mul_nonneg hC_pos.le (mul_nonneg (pow_nonneg (NNReal.coe_nonneg (K j)) _)
        (Real.rpow_nonneg (hbdry j hj).1.le _))
    have hnonneg_i : ∀ i ∈ I, 0 ≤ C * (r i) ^ (d - 2 : ℝ) :=
      fun i hi ↦ mul_nonneg hC_pos.le (Real.rpow_nonneg (hint_balls i hi).1.le _)
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg_j, ← ENNReal.ofReal_sum_of_nonneg hnonneg_i,
      ← ENNReal.ofReal_add (Finset.sum_nonneg hnonneg_j) (Finset.sum_nonneg hnonneg_i),
      ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  exact hmeas_split.trans ((add_le_add hbdry_sum hint_sum).trans_eq hrhs_combine)

end GlobalCoveringReductions

end PaperLib.Analysis.EllipticCriticalSet

end
