module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.FDeriv.Pow
import PaperLib.Optimization.NonlinearProgramming.CRCQ

/-!
# Safe Gradient Flows and Parametric CBF-QP Minimum-Norm Operators

Affine–polyhedral Control Barrier Function Quadratic Program (CBF-QP) velocity sets and
minimum-norm shift operators on `EuclideanSpace ℝ ι`, global Lipschitz gluing on compact convex
parameter sets under Mangasarian–Fromovitz and constant-rank constraint qualifications (MFCQ and
CRCQ), and Safe Gradient Flow (SGF) vector fields for smooth nonlinear programs under
standard Lean axioms (Allibhoy & Cortés 2024; Janin 1984; Liu 1995):

1. **Affine–polyhedral CBF-QP feasible set and minimum-norm step**: `cbfFeasibleSet`, `cbfStep`,
   closedness and convexity, obtuse-angle variational inequality, strict quadratic optimality,
   and polyhedral Farkas–KKT multiplier equivalence (`eq_cbfStep_iff_exists_kkt`).
2. **Compact-convex Lipschitz gluing and parametric `cbfStep` stability**: general seminormed
   local-to-global Lipschitz lemma `exists_lipschitz_on_compact_convex_of_locallyLipschitz`, plus
   local and global compact-convex Lipschitz stability of parametric `cbfStep` under MFCQ and CRCQ
   (`exists_locallyLipschitz_cbfStep_of_mfcq_constantRank`,
   `exists_lipschitz_cbfStep_on_compact_convex_of_mfcq_constantRank`).
3. **Nonlinear-programming Safe Gradient Flow**:
   `PaperLib.Optimization.NonlinearProgram.safeGradientSet`,
   `PaperLib.Optimization.NonlinearProgram.safeGradientFlow`, unconditional KKT equilibrium
   sufficiency for `0 ≤ β` (`safeGradientFlow_eq_zero_of_isKKTPoint`), exact equilibrium–KKT
   equivalence for `0 < β` (`safeGradientFlow_eq_zero_iff_exists_isKKTPoint`), feasible-set forward
   invariance along `x ↦ η • safeGradientFlow P β x`
   (`isForwardInvariantOn_feasibleSet_safeGradientFlow`,
   `isForwardInvariant_feasibleSet_safeGradientFlow`), and exponential decay of constraint
   violation (`barrierViolation_safeGradientFlow_le_mul_exp`).
4. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: active-constraint KKT equilibrium, feasible
   non-KKT descent, and global forward invariance (`exists_safeGradientFlow_kkt_invariance_fin2`),
   plus sharpness of `0 < β` at `β = 0`
   (`exists_safeGradientFlow_zero_not_feasible_when_beta_zero_fin2`).

## Main declarations

- `PaperLib.Optimization.cbfFeasibleSet`, `PaperLib.Optimization.cbfFeasibleSet_def`,
  `PaperLib.Optimization.mem_cbfFeasibleSet_iff`, `PaperLib.Optimization.isClosed_cbfFeasibleSet`,
  `PaperLib.Optimization.convex_cbfFeasibleSet`, `PaperLib.Optimization.cbfStep`,
  `PaperLib.Optimization.cbfStep_def`, `PaperLib.Optimization.cbfStep_eq_hilbertProjection`,
  `PaperLib.Optimization.cbfStep_of_not_nonempty`, `PaperLib.Optimization.cbfStep_mem`,
  `PaperLib.Optimization.cbfStep_eq_neg_of_neg_mem`,
  `PaperLib.Optimization.inner_neg_sub_cbfStep_le_zero`,
  `PaperLib.Optimization.eq_cbfStep_iff_inner_le_zero`,
  `PaperLib.Optimization.norm_add_cbfStep_sq_lt_of_ne`,
  `PaperLib.Optimization.norm_add_cbfStep_sq_le`, `PaperLib.Optimization.norm_add_cbfStep_le`,
  `PaperLib.Optimization.eq_cbfStep_of_mem_of_forall_norm_add_sq_le`,
  `PaperLib.Optimization.eq_cbfStep_of_mem_of_forall_norm_add_le`,
  `PaperLib.Optimization.eq_cbfStep_iff_exists_kkt`.
- `PaperLib.Optimization.exists_lipschitz_on_compact_convex_of_locallyLipschitz`,
  `PaperLib.Optimization.exists_locallyLipschitz_cbfStep_of_mfcq_constantRank`,
  `PaperLib.Optimization.exists_lipschitz_cbfStep_on_compact_convex_of_mfcq_constantRank`.
- `PaperLib.Optimization.NonlinearProgram.safeGradientSet`,
  `PaperLib.Optimization.NonlinearProgram.safeGradientSet_def`,
  `PaperLib.Optimization.NonlinearProgram.mem_safeGradientSet_iff`,
  `PaperLib.Optimization.NonlinearProgram.isClosed_safeGradientSet`,
  `PaperLib.Optimization.NonlinearProgram.convex_safeGradientSet`,
  `PaperLib.Optimization.NonlinearProgram.safeGradientFlow`,
  `PaperLib.Optimization.NonlinearProgram.safeGradientFlow_def`,
  `PaperLib.Optimization.NonlinearProgram.safeGradientFlow_mem`,
  `PaperLib.Optimization.NonlinearProgram.eq_safeGradientFlow_iff_exists_kkt`,
  `PaperLib.Optimization.NonlinearProgram.safeGradientFlow_eq_zero_of_isKKTPoint`,
  `PaperLib.Optimization.NonlinearProgram.safeGradientFlow_eq_zero_iff_exists_isKKTPoint`,
  `PaperLib.Optimization.NonlinearProgram.isForwardInvariantOn_feasibleSet_safeGradientFlow`,
  `PaperLib.Optimization.NonlinearProgram.isForwardInvariant_feasibleSet_safeGradientFlow`,
  `PaperLib.Optimization.NonlinearProgram.barrierViolation_safeGradientFlow_le_mul_exp`.
- `PaperLib.Optimization.exists_safeGradientFlow_kkt_invariance_fin2`,
  `PaperLib.Optimization.exists_safeGradientFlow_zero_not_feasible_when_beta_zero_fin2`.

## References

- A. Allibhoy and J. Cortés, *Control Barrier Function-Based Design of Gradient Flows for
  Constrained Nonlinear Programming*, IEEE Transactions on Automatic Control 69(6) (2024),
  3479–3494.
- A. D. Ames, X. Xu, J. W. Grizzle, and P. Tabuada, *Control Barrier Function Based Quadratic
  Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017;
  published online 2016), 3861–3876, DOI: 10.1109/TAC.2016.2638961.
- R. Janin, *Directional derivative of the marginal function in nonlinear programming*,
  Mathematical Programming Study 21 (1984), 127–138.
- J. Liu, *Sensitivity analysis in nonlinear programs and variational inequalities via continuous
  selections*, SIAM Journal on Control and Optimization 33(4) (1995), 1040–1060.
- R. T. Rockafellar and R. J. B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften, Vol. 317, Springer, 1998, DOI: 10.1007/978-3-642-02431-3.
-/

public section

open Filter Set _root_.Optimization
open scoped Topology BigOperators Gradient InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Affine–Polyhedral CBF-QP Feasible Set and Minimum-Norm Shift -/

section CBFFeasibleAndStep

variable {ι κEq κIneq : Type*} [Fintype ι]

/-- Affine–polyhedral CBF-QP feasible velocity set
`{z | (∀ i, ⟪A i, z⟫_ℝ = b i) ∧ (∀ j, ⟪C j, z⟫_ℝ ≤ d j)}` in `EuclideanSpace ℝ ι`. -/
@[expose]
def cbfFeasibleSet (A : κEq → EuclideanSpace ℝ ι) (b : κEq → ℝ)
    (C : κIneq → EuclideanSpace ℝ ι) (d : κIneq → ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | (∀ i, ⟪A i, z⟫_ℝ = b i) ∧ (∀ j, ⟪C j, z⟫_ℝ ≤ d j)}

/-- Definitional unfolding of `PaperLib.Optimization.cbfFeasibleSet`. -/
theorem cbfFeasibleSet_def (A : κEq → EuclideanSpace ℝ ι) (b : κEq → ℝ)
    (C : κIneq → EuclideanSpace ℝ ι) (d : κIneq → ℝ) :
    cbfFeasibleSet A b C d = {z | (∀ i, ⟪A i, z⟫_ℝ = b i) ∧ (∀ j, ⟪C j, z⟫_ℝ ≤ d j)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.cbfFeasibleSet`. -/
@[grind =]
theorem mem_cbfFeasibleSet_iff {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ} {z : EuclideanSpace ℝ ι} :
    z ∈ cbfFeasibleSet A b C d ↔ (∀ i, ⟪A i, z⟫_ℝ = b i) ∧ (∀ j, ⟪C j, z⟫_ℝ ≤ d j) :=
  Iff.rfl

/-- Every `cbfFeasibleSet` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_cbfFeasibleSet (A : κEq → EuclideanSpace ℝ ι) (b : κEq → ℝ)
    (C : κIneq → EuclideanSpace ℝ ι) (d : κIneq → ℝ) :
    IsClosed (cbfFeasibleSet A b C d) := by
  have heq : cbfFeasibleSet A b C d =
      (⋂ i : κEq, {z : EuclideanSpace ℝ ι | ⟪A i, z⟫_ℝ = b i}) ∩
      (⋂ j : κIneq, {z : EuclideanSpace ℝ ι | ⟪C j, z⟫_ℝ ≤ d j}) := by
    ext z; simp [mem_cbfFeasibleSet_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_eq (continuous_const.inner continuous_id)
    continuous_const).inter (isClosed_iInter fun j ↦
      isClosed_le (continuous_const.inner continuous_id) continuous_const)

/-- Every `cbfFeasibleSet` is convex over `ℝ`. -/
theorem convex_cbfFeasibleSet (A : κEq → EuclideanSpace ℝ ι) (b : κEq → ℝ)
    (C : κIneq → EuclideanSpace ℝ ι) (d : κIneq → ℝ) :
    Convex ℝ (cbfFeasibleSet A b C d) :=
  fun z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hab ↦
    ⟨fun i ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hz₁.1 i, hz₂.1 i,
        ← add_mul, hab, one_mul],
     fun j ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a₁ * ⟪C j, z₁⟫_ℝ + a₂ * ⟪C j, z₂⟫_ℝ
          ≤ a₁ * d j + a₂ * d j :=
            add_le_add (mul_le_mul_of_nonneg_left (hz₁.2 j) ha₁)
              (mul_le_mul_of_nonneg_left (hz₂.2 j) ha₂)
        _ = d j := by rw [← add_mul, hab, one_mul]⟩

/-- Minimum-norm CBF-QP shift `arg min_{z ∈ cbfFeasibleSet A b C d} 1/2 ‖z + g‖²`, realized as
the Hilbert metric projection of `-g` onto `cbfFeasibleSet A b C d` when nonempty and `0` when
empty. -/
@[expose]
noncomputable def cbfStep (g : EuclideanSpace ℝ ι) (A : κEq → EuclideanSpace ℝ ι) (b : κEq → ℝ)
    (C : κIneq → EuclideanSpace ℝ ι) (d : κIneq → ℝ) : EuclideanSpace ℝ ι := by
  classical
  exact
    if hne : (cbfFeasibleSet A b C d).Nonempty then
      GameTheory.hilbertProjection (cbfFeasibleSet A b C d) hne
        (isClosed_cbfFeasibleSet A b C d).isComplete (convex_cbfFeasibleSet A b C d) (-g)
    else 0

/-- Definitional unfolding of `PaperLib.Optimization.cbfStep`. -/
theorem cbfStep_def (g : EuclideanSpace ℝ ι) (A : κEq → EuclideanSpace ℝ ι) (b : κEq → ℝ)
    (C : κIneq → EuclideanSpace ℝ ι) (d : κIneq → ℝ) :
    cbfStep g A b C d =
      (by
        classical
        exact
          if hne : (cbfFeasibleSet A b C d).Nonempty then
            GameTheory.hilbertProjection (cbfFeasibleSet A b C d) hne
              (isClosed_cbfFeasibleSet A b C d).isComplete (convex_cbfFeasibleSet A b C d) (-g)
          else 0) :=
  rfl

/-- When `cbfFeasibleSet A b C d` is nonempty, `cbfStep` coincides with the Hilbert metric
projection of `-g` onto `cbfFeasibleSet A b C d`. -/
theorem cbfStep_eq_hilbertProjection {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    (hne : (cbfFeasibleSet A b C d).Nonempty) :
    cbfStep g A b C d =
      GameTheory.hilbertProjection (cbfFeasibleSet A b C d) hne
        (isClosed_cbfFeasibleSet A b C d).isComplete (convex_cbfFeasibleSet A b C d) (-g) := by
  classical
  rw [cbfStep_def, dite_eq_left hne]

/-- When `cbfFeasibleSet A b C d` is empty, `cbfStep` returns `0` by convention. -/
theorem cbfStep_of_not_nonempty {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    (h : ¬(cbfFeasibleSet A b C d).Nonempty) :
    cbfStep g A b C d = 0 := by
  classical
  rw [cbfStep_def]
  simp [h]

/-- Membership of `cbfStep g A b C d` in `cbfFeasibleSet A b C d` whenever nonempty. -/
theorem cbfStep_mem {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    (hne : (cbfFeasibleSet A b C d).Nonempty) :
    cbfStep g A b C d ∈ cbfFeasibleSet A b C d := by
  rw [cbfStep_eq_hilbertProjection hne]
  exact GameTheory.hilbertProjection_mem _ hne _ _ (-g)

/-- If the unconstrained descent step `-g` already lies in `cbfFeasibleSet A b C d`, then
`cbfStep g A b C d = -g`. -/
theorem cbfStep_eq_neg_of_neg_mem {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    (hg : -g ∈ cbfFeasibleSet A b C d) :
    cbfStep g A b C d = -g := by
  rw [cbfStep_eq_hilbertProjection ⟨-g, hg⟩]
  exact GameTheory.hilbertProjection_eq_self ⟨-g, hg⟩ _ _ hg

/-- Obtuse-angle variational inequality for `cbfStep`: for every `ξ ∈ cbfFeasibleSet A b C d`,
`⟪-g - cbfStep g A b C d, ξ - cbfStep g A b C d⟫_ℝ ≤ 0`. -/
theorem inner_neg_sub_cbfStep_le_zero {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ cbfFeasibleSet A b C d) :
    ⟪-g - cbfStep g A b C d, ξ - cbfStep g A b C d⟫_ℝ ≤ 0 := by
  rw [cbfStep_eq_hilbertProjection ⟨ξ, hξ⟩]
  exact GameTheory.inner_hilbertProjection_le_zero ⟨ξ, hξ⟩ _ _ (-g) hξ

/-- Variational inequality uniqueness characterization of `cbfStep` when nonempty. -/
theorem eq_cbfStep_iff_inner_le_zero {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    (hne : (cbfFeasibleSet A b C d).Nonempty) {z : EuclideanSpace ℝ ι} :
    z = cbfStep g A b C d ↔
      z ∈ cbfFeasibleSet A b C d ∧ ∀ ξ ∈ cbfFeasibleSet A b C d, ⟪-g - z, ξ - z⟫_ℝ ≤ 0 := by
  rw [cbfStep_eq_hilbertProjection hne, GameTheory.eq_hilbertProjection_iff hne]

/-- Strict quadratic optimality of `cbfStep`: every feasible `ξ ≠ cbfStep g A b C d` has strictly
larger shifted squared norm `‖cbfStep g A b C d + g‖ ^ 2 < ‖ξ + g‖ ^ 2`. -/
theorem norm_add_cbfStep_sq_lt_of_ne {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ cbfFeasibleSet A b C d)
    (hne_z : ξ ≠ cbfStep g A b C d) :
    ‖cbfStep g A b C d + g‖ ^ 2 < ‖ξ + g‖ ^ 2 := by
  let zStar := cbfStep g A b C d
  have hvi : ⟪-g - zStar, ξ - zStar⟫_ℝ ≤ 0 := inner_neg_sub_cbfStep_le_zero hξ
  have hinner_nn : 0 ≤ ⟪zStar + g, ξ - zStar⟫_ℝ := by
    have hneg : zStar + g = -(-g - zStar) := by abel
    rw [hneg, inner_neg_left]
    linarith
  have hpos : 0 < ‖ξ - zStar‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne_z))
  have hsplit : ξ + g = (zStar + g) + (ξ - zStar) := by abel
  have hexp : ‖(zStar + g) + (ξ - zStar)‖ ^ 2 =
      ‖zStar + g‖ ^ 2 + 2 * ⟪zStar + g, ξ - zStar⟫_ℝ + ‖ξ - zStar‖ ^ 2 :=
    norm_add_sq_real (zStar + g) (ξ - zStar)
  change ‖zStar + g‖ ^ 2 < ‖ξ + g‖ ^ 2
  rw [hsplit, hexp]
  linarith

/-- Quadratic optimality of `cbfStep`: `‖cbfStep g A b C d + g‖ ^ 2 ≤ ‖ξ + g‖ ^ 2` for every
`ξ ∈ cbfFeasibleSet A b C d`. -/
theorem norm_add_cbfStep_sq_le {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ cbfFeasibleSet A b C d) :
    ‖cbfStep g A b C d + g‖ ^ 2 ≤ ‖ξ + g‖ ^ 2 := by
  by_cases h : ξ = cbfStep g A b C d
  · rw [h]
  · exact (norm_add_cbfStep_sq_lt_of_ne hξ h).le

/-- Norm optimality of `cbfStep`: `‖cbfStep g A b C d + g‖ ≤ ‖ξ + g‖` for every
`ξ ∈ cbfFeasibleSet A b C d`. -/
theorem norm_add_cbfStep_le {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    {ξ : EuclideanSpace ℝ ι} (hξ : ξ ∈ cbfFeasibleSet A b C d) :
    ‖cbfStep g A b C d + g‖ ≤ ‖ξ + g‖ := by
  nlinarith [norm_add_cbfStep_sq_le (g := g) hξ, norm_nonneg (cbfStep g A b C d + g),
    norm_nonneg (ξ + g)]

/-- Unique squared-norm minimizer characterization of `cbfStep`. -/
theorem eq_cbfStep_of_mem_of_forall_norm_add_sq_le {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    {z : EuclideanSpace ℝ ι} (hz : z ∈ cbfFeasibleSet A b C d)
    (hmin : ∀ ξ ∈ cbfFeasibleSet A b C d, ‖z + g‖ ^ 2 ≤ ‖ξ + g‖ ^ 2) :
    z = cbfStep g A b C d := by
  by_contra hne_z
  have hlt := norm_add_cbfStep_sq_lt_of_ne (g := g) hz hne_z
  have hle := hmin (cbfStep g A b C d) (cbfStep_mem ⟨z, hz⟩)
  linarith

/-- Unique norm minimizer characterization of `cbfStep`. -/
theorem eq_cbfStep_of_mem_of_forall_norm_add_le {g : EuclideanSpace ℝ ι}
    {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    {z : EuclideanSpace ℝ ι} (hz : z ∈ cbfFeasibleSet A b C d)
    (hmin : ∀ ξ ∈ cbfFeasibleSet A b C d, ‖z + g‖ ≤ ‖ξ + g‖) :
    z = cbfStep g A b C d :=
  eq_cbfStep_of_mem_of_forall_norm_add_sq_le hz fun ξ hξ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hmin ξ hξ) 2

/-- **Polyhedral KKT Multiplier Equivalence for `cbfStep`**: for finite constraint index types, a
feasible velocity `z ∈ cbfFeasibleSet A b C d` equals `cbfStep g A b C d` if and only if there
exist multipliers `μ : κEq → ℝ` and `lam : κIneq → ℝ` satisfying dual nonnegativity `0 ≤ lam`,
complementary slackness `lam j * (⟪C j, z⟫_ℝ - d j) = 0`, and stationarity
`z + g + ∑ i, μ i • A i + ∑ j, lam j • C j = 0`. -/
theorem eq_cbfStep_iff_exists_kkt [Fintype κEq] [Fintype κIneq]
    {g : EuclideanSpace ℝ ι} {A : κEq → EuclideanSpace ℝ ι} {b : κEq → ℝ}
    {C : κIneq → EuclideanSpace ℝ ι} {d : κIneq → ℝ}
    {z : EuclideanSpace ℝ ι} (hz : z ∈ cbfFeasibleSet A b C d) :
    z = cbfStep g A b C d ↔
      ∃ (μ : κEq → ℝ) (lam : κIneq → ℝ),
        (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * (⟪C j, z⟫_ℝ - d j) = 0) ∧
        z + g + ∑ i, μ i • A i + ∑ j, lam j • C j = 0 := by
  classical
  let E := EuclideanSpace ℝ ι
  refine ⟨fun hz_eq ↦ ?_, fun ⟨μ, lam, hlam_nn, hcompl, hstat⟩ ↦ ?_⟩
  · let Act := {j : κIneq // ⟪C j, z⟫_ℝ = d j}
    let f : (κEq ⊕ κEq) ⊕ Act → StrongDual ℝ E :=
      Sum.elim
        (Sum.elim (fun i ↦ InnerProductSpace.toDual ℝ E (A i))
          (fun i ↦ InnerProductSpace.toDual ℝ E (-A i)))
        (fun j ↦ InnerProductSpace.toDual ℝ E (-C j.1))
    let gDual : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (z + g)
    obtain ⟨c, hc_nn, hcsum⟩ := exists_nonneg_sum_smul_eq_of_forall_nonneg f gDual fun u hu ↦ by
      have huA : ∀ i, ⟪A i, u⟫_ℝ = 0 := fun i ↦ by
        have h1 : 0 ≤ ⟪A i, u⟫_ℝ := by
          simpa [f] using hu (Sum.inl (Sum.inl i))
        have h2 : 0 ≤ ⟪-A i, u⟫_ℝ := by
          simpa [f] using hu (Sum.inl (Sum.inr i))
        rw [inner_neg_left] at h2
        linarith
      have huC : ∀ j : κIneq, ⟪C j, z⟫_ℝ = d j → ⟪C j, u⟫_ℝ ≤ 0 := fun j hj ↦ by
        have h1 : 0 ≤ ⟪-C j, u⟫_ℝ := by
          simpa [f] using hu (Sum.inr ⟨j, hj⟩)
        rw [inner_neg_left] at h1
        linarith
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), z + t • u ∈ cbfFeasibleSet A b C d := by
        have heq_part : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i, ⟪A i, z + t • u⟫_ℝ = b i :=
          Eventually.of_forall fun t i ↦ by
            rw [inner_add_right, real_inner_smul_right, hz.1 i, huA i, mul_zero, add_zero]
        have hineq_part : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j, ⟪C j, z + t • u⟫_ℝ ≤ d j :=
          Filter.eventually_all.2 fun j ↦ by
            by_cases hj : ⟪C j, z⟫_ℝ = d j
            · refine Filter.Eventually.mono (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) fun t ht ↦ ?_
              rw [inner_add_right, real_inner_smul_right, hj]
              linarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (huC j hj)]
            · have hlt : ⟪C j, z⟫_ℝ < d j := lt_of_le_of_ne (hz.2 j) hj
              have hcont : Continuous (fun t : ℝ ↦ ⟪C j, z + t • u⟫_ℝ) :=
                continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
              exact nhdsWithin_le_nhds <|
                ((hcont.tendsto 0).eventually (Iio_mem_nhds (by simpa using hlt))).mono
                  fun _ ht ↦ ht.le
        exact heq_part.and hineq_part
      obtain ⟨t, ht_pos, htu⟩ :=
        (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) hev).exists
      have hvi := inner_neg_sub_cbfStep_le_zero (g := g) htu
      rw [← hz_eq, add_sub_cancel_left, real_inner_smul_right] at hvi
      have hneg := nonpos_of_mul_nonpos_right hvi ht_pos
      have hrew : ⟪z + g, u⟫_ℝ = -⟪-g - z, u⟫_ℝ := by
        rw [show z + g = -(-g - z) by abel, inner_neg_left]
      change 0 ≤ ⟪z + g, u⟫_ℝ
      linarith
    let μ : κEq → ℝ := fun i ↦ -(c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i)))
    let lam : κIneq → ℝ := fun j ↦ if h : ⟪C j, z⟫_ℝ = d j then c (Sum.inr ⟨j, h⟩) else 0
    have hlam_nn : ∀ j, 0 ≤ lam j := fun j ↦ by
      dsimp only [lam]
      split_ifs with h
      · exact hc_nn (Sum.inr ⟨j, h⟩)
      · exact le_rfl
    have hcompl : ∀ j, lam j * (⟪C j, z⟫_ℝ - d j) = 0 := fun j ↦ by
      dsimp only [lam]
      split_ifs with h
      · rw [h, sub_self, mul_zero]
      · rw [zero_mul]
    have hvec : z + g = ∑ i : κEq, (c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))) • A i +
        ∑ j : Act, c (Sum.inr j) • (-C j.1) := by
      apply (InnerProductSpace.toDual ℝ E).injective
      change gDual = _
      rw [← hcsum, Fintype.sum_sum_type, Fintype.sum_sum_type, map_add, map_sum, map_sum]
      simp only [f, Sum.elim_inl, Sum.elim_inr, sub_smul, map_sub, map_smul, map_neg,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib, smul_neg]
      abel
    have hsum_lam : ∑ j : κIneq, lam j • C j = ∑ j : Act, c (Sum.inr j) • C j.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : κIneq ↦ ⟪C j, z⟫_ℝ = d j)]
      have hinact :
          ∑ j ∈ Finset.univ.filter (fun j : κIneq ↦ ¬⟪C j, z⟫_ℝ = d j), lam j • C j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnj : ¬⟪C j, z⟫_ℝ = d j := (Finset.mem_filter.1 hj).2
          simp [lam, hnj]
      rw [hinact, add_zero]
      rw [Finset.sum_subtype (Finset.univ.filter (fun j : κIneq ↦ ⟪C j, z⟫_ℝ = d j))
        (p := fun j : κIneq ↦ ⟪C j, z⟫_ℝ = d j) (fun _ ↦ by simp) (fun j ↦ lam j • C j)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [lam, j.2]
    have hsum_μ : ∑ i : κEq, μ i • A i =
        -(∑ i : κEq, (c (Sum.inl (Sum.inl i)) - c (Sum.inl (Sum.inr i))) • A i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; rw [neg_smul]
    refine ⟨μ, lam, hlam_nn, hcompl, ?_⟩
    rw [hvec, hsum_μ, hsum_lam]
    simp only [smul_neg, Finset.sum_neg_distrib]
    abel
  · refine (eq_cbfStep_iff_inner_le_zero ⟨z, hz⟩).2 ⟨hz, fun ξ hξ ↦ ?_⟩
    have hneg : -g - z = ∑ i : κEq, μ i • A i + ∑ j : κIneq, lam j • C j := by
      apply eq_of_sub_eq_zero
      have h0 := congr_arg Neg.neg hstat
      abel_nf at h0 ⊢
      exact h0
    rw [hneg, inner_add_left, sum_inner, sum_inner]
    have hA_zero : ∑ i : κEq, ⟪μ i • A i, ξ - z⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_smul_left, inner_sub_right, hξ.1 i, hz.1 i, sub_self, mul_zero]
    have hC_le : ∑ j : κIneq, ⟪lam j • C j, ξ - z⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]
        have hsplit : lam j * (⟪C j, ξ⟫_ℝ - ⟪C j, z⟫_ℝ) =
            lam j * (⟪C j, ξ⟫_ℝ - d j) - lam j * (⟪C j, z⟫_ℝ - d j) := by ring
        rw [hsplit, hcompl j, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (sub_nonpos.2 (hξ.2 j))
    linarith

end CBFFeasibleAndStep

/-! ### 2. Global Lipschitz Gluing on Compact Convex Sets & Parametric `cbfStep` Stability -/

section ParametricLipschitz

/-- **Local-to-Global Lipschitz Continuity on Compact Convex Sets**: if `K ⊆ X` is compact and
convex in a real seminormed space and `f : X → Y` is locally Lipschitz on open balls centered at
every `x ∈ K`, then `f` admits a uniform Lipschitz constant on `K`. -/
theorem exists_lipschitz_on_compact_convex_of_locallyLipschitz
    {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y]
    {K : Set X} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {f : X → Y}
    (hloc : ∀ x ∈ K, ∃ r > 0, ∃ L ≥ 0,
      ∀ u ∈ Metric.ball x r, ∀ w ∈ Metric.ball x r, ‖f u - f w‖ ≤ L * ‖u - w‖) :
    ∃ L ≥ 0, ∀ u ∈ K, ∀ w ∈ K, ‖f u - f w‖ ≤ L * ‖u - w‖ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
  choose r hr_pos Lx hLx_nn hball using fun x : K ↦ hloc x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x / 2) := fun z hz ↦
    Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
  obtain ⟨S, hScov⟩ :=
    hK_comp.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x / 2))
      (fun _ ↦ Metric.isOpen_ball) hcov
  have hSne : S.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hKne
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (hScov hz₀)
    obtain ⟨hxS, -⟩ := Set.mem_iUnion.1 hx
    exact ⟨x, hxS⟩
  let L : ℝ := S.sup' hSne Lx
  let δ : ℝ := S.inf' hSne fun x ↦ r x / 2
  have hL_nn : 0 ≤ L :=
    (hLx_nn hSne.choose).trans (Finset.le_sup' Lx hSne.choose_spec)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff hSne).2 fun x _ ↦ half_pos (hr_pos x)
  refine ⟨L, hL_nn, fun u hu w hw ↦ ?_⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (‖w - u‖ / δ)
  have hN_pos_real : 0 < (N : ℝ) :=
    lt_of_le_of_lt (div_nonneg (norm_nonneg _) hδ_pos.le) hN_gt
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos_real.ne'
  have hstep_lt : (1 / (N : ℝ)) * ‖w - u‖ < δ := by
    have hmul := (div_lt_iff₀ hδ_pos).1 hN_gt
    have hdiv : ‖w - u‖ / (N : ℝ) < δ := (div_lt_iff₀ hN_pos_real).2 (by linarith)
    simpa [one_div, inv_mul_eq_div] using hdiv
  let p : ℕ → X := fun k ↦ (1 - (k : ℝ) / (N : ℝ)) • u + ((k : ℝ) / (N : ℝ)) • w
  have hp_mem : ∀ k ≤ N, p k ∈ K := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have ht_nn : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hN_pos_real.le
    have ht_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos_real).2 hk_le
    exact hK_conv hu hw (sub_nonneg.2 ht_le) ht_nn (by ring)
  have hp_diff : ∀ k : ℕ, p (k + 1) - p k = (1 / (N : ℝ)) • (w - u) := fun k ↦ by
    dsimp only [p]
    have h2 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) = (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      push_cast; ring
    have h1 : 1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ) = (1 - (k : ℝ) / (N : ℝ)) - 1 / (N : ℝ) := by
      rw [h2]; ring
    rw [h1, h2, sub_smul, add_smul, smul_sub]
    abel
  have hp_step_bound : ∀ k < N, ‖f (p (k + 1)) - f (p k)‖ ≤ L * ((1 / (N : ℝ)) * ‖w - u‖) := by
    intro k hk
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (hScov (hp_mem k hk.le))
    obtain ⟨hxS, hpk_ball⟩ := Set.mem_iUnion.1 hx
    have hpk_dist : dist (p k) x.1 < r x / 2 := Metric.mem_ball.1 hpk_ball
    have hδ_le : δ ≤ r x / 2 := Finset.inf'_le (fun y ↦ r y / 2) hxS
    have hnorm_diff : ‖p (k + 1) - p k‖ = (1 / (N : ℝ)) * ‖w - u‖ := by
      rw [hp_diff k, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpk_in : p k ∈ Metric.ball x.1 (r x) :=
      Metric.mem_ball.2 (by linarith [hr_pos x])
    have hpk1_in : p (k + 1) ∈ Metric.ball x.1 (r x) := by
      rw [Metric.mem_ball]
      calc dist (p (k + 1)) x.1
          ≤ dist (p (k + 1)) (p k) + dist (p k) x.1 := dist_triangle _ _ _
        _ = ‖p (k + 1) - p k‖ + dist (p k) x.1 := by rw [dist_eq_norm]
        _ < δ + r x / 2 := by rw [hnorm_diff]; linarith
        _ ≤ r x := by linarith
    calc ‖f (p (k + 1)) - f (p k)‖
        ≤ Lx x * ‖p (k + 1) - p k‖ := hball x (p (k + 1)) hpk1_in (p k) hpk_in
      _ ≤ L * ‖p (k + 1) - p k‖ :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' Lx hxS) (norm_nonneg _)
      _ = L * ((1 / (N : ℝ)) * ‖w - u‖) := by rw [hnorm_diff]
  have htele : ∀ m ≤ N, ‖f (p m) - f (p 0)‖ ≤ (m : ℝ) * (L * ((1 / (N : ℝ)) * ‖w - u‖)) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      calc ‖f (p (m + 1)) - f (p 0)‖
          ≤ ‖f (p (m + 1)) - f (p m)‖ + ‖f (p m) - f (p 0)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * ((1 / (N : ℝ)) * ‖w - u‖) + (m : ℝ) * (L * ((1 / (N : ℝ)) * ‖w - u‖)) :=
            add_le_add (hp_step_bound m hm_lt) (ih hm_lt.le)
        _ = ((m + 1 : ℕ) : ℝ) * (L * ((1 / (N : ℝ)) * ‖w - u‖)) := by push_cast; ring
  have hp0 : p 0 = u := by simp [p]
  have hpN : p N = w := by simp [p, div_self hN_ne]
  have hN_bound := htele N le_rfl
  rw [hpN, hp0] at hN_bound
  have hrhs : (N : ℝ) * (L * ((1 / (N : ℝ)) * ‖w - u‖)) = L * ‖u - w‖ := by
    rw [norm_sub_rev w u]
    field_simp [hN_ne]
  rw [norm_sub_rev (f u) (f w), ← hrhs]
  exact hN_bound

/-- **Local Nonemptiness and Lipschitz Stability of Parametric `cbfStep` under MFCQ and CRCQ**:
around a parameter `x₀` where the data `(g, A, b, C, d)` are locally Lipschitz, the feasible set
is nonempty, `A x₀` is linearly independent, a Slater direction exists at the nominal step
`cbfStep (g x₀) (A x₀) (b x₀) (C x₀) (d x₀)`, and CRCQ holds for active inequality subsets, the
CBF-QP feasible set remains nonempty and `cbfStep` is Lipschitz on an open ball around `x₀`. -/
theorem exists_locallyLipschitz_cbfStep_of_mfcq_constantRank
    {X ι κEq κIneq : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [Finite κEq] [Finite κIneq]
    (g : X → EuclideanSpace ℝ ι)
    (A : X → κEq → EuclideanSpace ℝ ι) (b : X → κEq → ℝ)
    (C : X → κIneq → EuclideanSpace ℝ ι) (d : X → κIneq → ℝ)
    {x₀ : X} {r₀ L₀ : ℝ} (hr₀ : 0 < r₀) (hL₀ : 0 ≤ L₀)
    (hgLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖g x - g y‖ ≤ L₀ * ‖x - y‖)
    (hALip : ∀ i, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖A x i - A y i‖ ≤ L₀ * ‖x - y‖)
    (hbLip : ∀ i, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, |b x i - b y i| ≤ L₀ * ‖x - y‖)
    (hCLip : ∀ j, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖C x j - C y j‖ ≤ L₀ * ‖x - y‖)
    (hdLip : ∀ j, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, |d x j - d y j| ≤ L₀ * ‖x - y‖)
    (hne₀ : (cbfFeasibleSet (A x₀) (b x₀) (C x₀) (d x₀)).Nonempty)
    (hA_indep : LinearIndependent ℝ (A x₀))
    (hSlater : ∃ dir : EuclideanSpace ℝ ι, (∀ i, ⟪A x₀ i, dir⟫_ℝ = 0) ∧
      (∀ j, ⟪C x₀ j, cbfStep (g x₀) (A x₀) (b x₀) (C x₀) (d x₀)⟫_ℝ = d x₀ j →
        ⟪C x₀ j, dir⟫_ℝ < 0))
    (hCRCQ : ∀ I : Finset κIneq,
      (∀ j ∈ I, ⟪C x₀ j, cbfStep (g x₀) (A x₀) (b x₀) (C x₀) (d x₀)⟫_ℝ = d x₀ j) →
      ∀ᶠ x in 𝓝 x₀,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x) (fun j : I ↦ C x j.1)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x₀) (fun j : I ↦ C x₀ j.1))))) :
    ∃ r > 0, ∃ L ≥ 0,
      (∀ x ∈ Metric.ball x₀ r, (cbfFeasibleSet (A x) (b x) (C x) (d x)).Nonempty) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        ‖cbfStep (g x) (A x) (b x) (C x) (d x) - cbfStep (g y) (A y) (b y) (C y) (d y)‖ ≤
          L * ‖x - y‖) := by
  have hvLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
      ‖(-g x) - (-g y)‖ ≤ L₀ * ‖x - y‖ := fun x hx y hy ↦ by
    rw [neg_sub_neg, norm_sub_rev]
    exact hgLip x hx y hy
  obtain ⟨r, hr_pos, L, hL_nn, P, -, hP_spec, hP_lip⟩ :=
    exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank
      (fun x ↦ -g x) A b C d hr₀ hL₀ hvLip hALip hbLip hCLip hdLip hA_indep
      (cbfStep_mem hne₀)
      (fun ξ h1 h2 ↦ inner_neg_sub_cbfStep_le_zero ⟨h1, h2⟩)
      hSlater hCRCQ
  have hP_eq : ∀ x ∈ Metric.ball x₀ r,
      (cbfFeasibleSet (A x) (b x) (C x) (d x)).Nonempty ∧
      P x = cbfStep (g x) (A x) (b x) (C x) (d x) := fun x hx ↦ by
    have ⟨hfeas, hproj⟩ := hP_spec x hx
    have hne_x : (cbfFeasibleSet (A x) (b x) (C x) (d x)).Nonempty := ⟨P x, hfeas⟩
    exact ⟨hne_x, (eq_cbfStep_iff_inner_le_zero hne_x).2 ⟨hfeas, fun ξ hξ ↦ hproj ξ hξ.1 hξ.2⟩⟩
  refine ⟨r, hr_pos, L, hL_nn, fun x hx ↦ (hP_eq x hx).1, fun x hx y hy ↦ ?_⟩
  rw [← (hP_eq x hx).2, ← (hP_eq y hy).2]
  exact hP_lip x hx y hy

/-- **Global Lipschitz Continuity of Parametric `cbfStep` on Compact Convex Sets**: if `K ⊆ X` is
compact and convex and at every `x₀ ∈ K` the CBF-QP data are locally Lipschitz, the feasible set is
nonempty, and MFCQ + CRCQ hold at `cbfStep (g x₀) (A x₀) (b x₀) (C x₀) (d x₀)`, then `cbfStep` is
globally Lipschitz on `K`. -/
theorem exists_lipschitz_cbfStep_on_compact_convex_of_mfcq_constantRank
    {X ι κEq κIneq : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [Finite κEq] [Finite κIneq]
    {K : Set X} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (g : X → EuclideanSpace ℝ ι)
    (A : X → κEq → EuclideanSpace ℝ ι) (b : X → κEq → ℝ)
    (C : X → κIneq → EuclideanSpace ℝ ι) (d : X → κIneq → ℝ)
    (hLip : ∀ x₀ ∈ K, ∃ r₀ > 0, ∃ L₀ ≥ 0,
      (∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖g x - g y‖ ≤ L₀ * ‖x - y‖) ∧
      (∀ i, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖A x i - A y i‖ ≤ L₀ * ‖x - y‖) ∧
      (∀ i, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, |b x i - b y i| ≤ L₀ * ‖x - y‖) ∧
      (∀ j, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖C x j - C y j‖ ≤ L₀ * ‖x - y‖) ∧
      (∀ j, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, |d x j - d y j| ≤ L₀ * ‖x - y‖))
    (hne : ∀ x₀ ∈ K, (cbfFeasibleSet (A x₀) (b x₀) (C x₀) (d x₀)).Nonempty)
    (hA_indep : ∀ x₀ ∈ K, LinearIndependent ℝ (A x₀))
    (hSlater : ∀ x₀ ∈ K, ∃ dir : EuclideanSpace ℝ ι, (∀ i, ⟪A x₀ i, dir⟫_ℝ = 0) ∧
      (∀ j, ⟪C x₀ j, cbfStep (g x₀) (A x₀) (b x₀) (C x₀) (d x₀)⟫_ℝ = d x₀ j →
        ⟪C x₀ j, dir⟫_ℝ < 0))
    (hCRCQ : ∀ x₀ ∈ K, ∀ I : Finset κIneq,
      (∀ j ∈ I, ⟪C x₀ j, cbfStep (g x₀) (A x₀) (b x₀) (C x₀) (d x₀)⟫_ℝ = d x₀ j) →
      ∀ᶠ x in 𝓝 x₀,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x) (fun j : I ↦ C x j.1)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x₀) (fun j : I ↦ C x₀ j.1))))) :
    ∃ L ≥ 0, ∀ x ∈ K, ∀ y ∈ K,
      ‖cbfStep (g x) (A x) (b x) (C x) (d x) - cbfStep (g y) (A y) (b y) (C y) (d y)‖ ≤
        L * ‖x - y‖ :=
  exists_lipschitz_on_compact_convex_of_locallyLipschitz hK_comp hK_conv fun x₀ hx₀ ↦ by
    obtain ⟨r₀, hr₀, L₀, hL₀, hgL, hAL, hbL, hCL, hdL⟩ := hLip x₀ hx₀
    obtain ⟨r, hr, L, hL, -, hball⟩ :=
      exists_locallyLipschitz_cbfStep_of_mfcq_constantRank g A b C d hr₀ hL₀ hgL hAL hbL hCL hdL
        (hne x₀ hx₀) (hA_indep x₀ hx₀) (hSlater x₀ hx₀) (hCRCQ x₀ hx₀)
    exact ⟨r, hr, L, hL, hball⟩

end ParametricLipschitz

/-! ### 3. Nonlinear-Programming Safe Gradient Set, Vector Field, KKT Equivalence & Invariance -/

namespace NonlinearProgram

section SafeGradientFlow

variable {ι ιEq ιIneq : Type*} [Fintype ι]

/-- Safe gradient velocity set of `P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq` at state
`x` with barrier rate `β : ℝ`: velocities `z` satisfying `⟪∇ (P.eqCon i) x, z⟫ = -β * P.eqCon i x`
and `⟪-∇ (P.ineqCon j) x, z⟫ ≤ β * P.ineqCon j x`. -/
@[expose]
noncomputable def safeGradientSet (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (x : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  cbfFeasibleSet (fun i ↦ ∇ (P.eqCon i) x) (fun i ↦ -β * P.eqCon i x)
    (fun j ↦ -∇ (P.ineqCon j) x) (fun j ↦ β * P.ineqCon j x)

/-- Definitional unfolding of `PaperLib.Optimization.NonlinearProgram.safeGradientSet`. -/
theorem safeGradientSet_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (x : EuclideanSpace ℝ ι) :
    safeGradientSet P β x =
      cbfFeasibleSet (fun i ↦ ∇ (P.eqCon i) x) (fun i ↦ -β * P.eqCon i x)
        (fun j ↦ -∇ (P.ineqCon j) x) (fun j ↦ β * P.ineqCon j x) :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.NonlinearProgram.safeGradientSet`. -/
@[grind =]
theorem mem_safeGradientSet_iff (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {β : ℝ} {x z : EuclideanSpace ℝ ι} :
    z ∈ safeGradientSet P β x ↔
      (∀ i, ⟪∇ (P.eqCon i) x, z⟫_ℝ = -β * P.eqCon i x) ∧
      (∀ j, ⟪-∇ (P.ineqCon j) x, z⟫_ℝ ≤ β * P.ineqCon j x) :=
  Iff.rfl

/-- `safeGradientSet P β x` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_safeGradientSet (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (x : EuclideanSpace ℝ ι) :
    IsClosed (safeGradientSet P β x) :=
  isClosed_cbfFeasibleSet _ _ _ _

/-- `safeGradientSet P β x` is convex over `ℝ`. -/
theorem convex_safeGradientSet (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (x : EuclideanSpace ℝ ι) :
    Convex ℝ (safeGradientSet P β x) :=
  convex_cbfFeasibleSet _ _ _ _

/-- Safe Gradient Flow vector field of `P` with barrier rate `β : ℝ`: minimum-norm CBF-QP shift
of the objective gradient `∇ P.obj x` onto `safeGradientSet P β x`. -/
@[expose]
noncomputable def safeGradientFlow (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  cbfStep (∇ P.obj x) (fun i ↦ ∇ (P.eqCon i) x) (fun i ↦ -β * P.eqCon i x)
    (fun j ↦ -∇ (P.ineqCon j) x) (fun j ↦ β * P.ineqCon j x)

/-- Definitional unfolding of `PaperLib.Optimization.NonlinearProgram.safeGradientFlow`. -/
theorem safeGradientFlow_def (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    (β : ℝ) (x : EuclideanSpace ℝ ι) :
    safeGradientFlow P β x =
      cbfStep (∇ P.obj x) (fun i ↦ ∇ (P.eqCon i) x) (fun i ↦ -β * P.eqCon i x)
        (fun j ↦ -∇ (P.ineqCon j) x) (fun j ↦ β * P.ineqCon j x) :=
  rfl

/-- Membership of `safeGradientFlow P β x` in `safeGradientSet P β x` whenever nonempty. -/
theorem safeGradientFlow_mem {P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq}
    {β : ℝ} {x : EuclideanSpace ℝ ι} (hne : (safeGradientSet P β x).Nonempty) :
    safeGradientFlow P β x ∈ safeGradientSet P β x :=
  cbfStep_mem hne

/-- KKT characterization of `safeGradientFlow P β x` at any safe velocity
`z ∈ safeGradientSet P β x`. -/
theorem eq_safeGradientFlow_iff_exists_kkt [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq} {β : ℝ}
    {x z : EuclideanSpace ℝ ι} (hz : z ∈ safeGradientSet P β x) :
    z = safeGradientFlow P β x ↔
      ∃ (μ : ιEq → ℝ) (lam : ιIneq → ℝ),
        (∀ j, 0 ≤ lam j) ∧
        (∀ j, lam j * (⟪-∇ (P.ineqCon j) x, z⟫_ℝ - β * P.ineqCon j x) = 0) ∧
        z + ∇ P.obj x + ∑ i, μ i • ∇ (P.eqCon i) x + ∑ j, lam j • (-∇ (P.ineqCon j) x) = 0 :=
  eq_cbfStep_iff_exists_kkt hz

/-- **Unconditional KKT Equilibrium Sufficiency (`0 ≤ β`)**: at any KKT point `(x, μ, lam)` of `P`
with differentiable objective and constraints and `0 ≤ β`, `0` belongs to `safeGradientSet P β x`
(witnessing nonemptiness) and `safeGradientFlow P β x = 0`. -/
theorem safeGradientFlow_eq_zero_of_isKKTPoint [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq} {β : ℝ} {x : EuclideanSpace ℝ ι}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (hβ : 0 ≤ β)
    (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x)
    (hkkt : P.IsKKTPoint x μ lam) :
    (0 : EuclideanSpace ℝ ι) ∈ safeGradientSet P β x ∧ safeGradientFlow P β x = 0 := by
  obtain ⟨hfeas, hlam_nn, hcompl, hlag⟩ :=
    (P.isKKTPoint_iff_gradient_lagrangian μ lam hf hEq hIneq).1 hkkt
  rw [P.gradient_lagrangian μ lam hf hEq hIneq] at hlag
  obtain ⟨heq_zero, hineq_nn⟩ := (P.isFeasible_iff x).1 hfeas
  have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ safeGradientSet P β x := by
    rw [mem_safeGradientSet_iff P]
    exact ⟨fun i ↦ by rw [inner_zero_right, heq_zero i, mul_zero],
      fun j ↦ by rw [inner_zero_right]; exact mul_nonneg hβ (hineq_nn j)⟩
  refine ⟨h0_mem, symm ?_⟩
  refine (eq_safeGradientFlow_iff_exists_kkt h0_mem).2 ⟨fun i ↦ -μ i, lam, hlam_nn, fun j ↦ ?_, ?_⟩
  · rw [inner_zero_right, zero_sub]
    have hrew : lam j * -(β * P.ineqCon j x) = -β * (lam j * P.ineqCon j x) := by ring
    rw [hrew, hcompl j, mul_zero]
  · simp only [zero_add, neg_smul, smul_neg, Finset.sum_neg_distrib]
    abel_nf at hlag ⊢
    exact hlag

/-- **Equilibrium–KKT Equivalence (`0 < β`)**: when `0 < β`, `(safeGradientSet P β x).Nonempty`,
and the objective and constraints are differentiable at `x`, `safeGradientFlow P β x = 0` holds if
and only if `x` is a KKT point of `P`. -/
theorem safeGradientFlow_eq_zero_iff_exists_isKKTPoint [Fintype ιEq] [Fintype ιIneq]
    {P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq} {β : ℝ} {x : EuclideanSpace ℝ ι}
    (hβ : 0 < β) (hne : (safeGradientSet P β x).Nonempty)
    (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    safeGradientFlow P β x = 0 ↔ ∃ μ lam, P.IsKKTPoint x μ lam := by
  refine ⟨fun hzero ↦ ?_, fun ⟨μ, lam, hkkt⟩ ↦
    (safeGradientFlow_eq_zero_of_isKKTPoint hβ.le hf hEq hIneq hkkt).2⟩
  have h0_mem : (0 : EuclideanSpace ℝ ι) ∈ safeGradientSet P β x := by
    rw [← hzero]
    exact safeGradientFlow_mem hne
  obtain ⟨h0_eq, h0_ineq⟩ := (mem_safeGradientSet_iff P).1 h0_mem
  have hfeas : P.IsFeasible x := by
    rw [P.isFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := h0_eq i
      rw [inner_zero_right] at hi
      nlinarith [hβ]
    · have hj := h0_ineq j
      rw [inner_zero_right] at hj
      exact nonneg_of_mul_nonneg_right hj hβ
  obtain ⟨μ_qp, lam, hlam_nn, hcompl_qp, hstat_qp⟩ :=
    (eq_safeGradientFlow_iff_exists_kkt h0_mem).1 hzero.symm
  refine ⟨fun i ↦ -μ_qp i, lam,
    (P.isKKTPoint_iff_gradient_lagrangian (fun i ↦ -μ_qp i) lam hf hEq hIneq).2
      ⟨hfeas, hlam_nn, fun j ↦ ?_, ?_⟩⟩
  · have hj := hcompl_qp j
    rw [inner_zero_right, zero_sub] at hj
    have hmul : β * (lam j * P.ineqCon j x) = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left hβ.ne'
  · rw [P.gradient_lagrangian (fun i ↦ -μ_qp i) lam hf hEq hIneq]
    simp only [zero_add, neg_smul, smul_neg, Finset.sum_neg_distrib] at hstat_qp ⊢
    abel_nf at hstat_qp ⊢
    exact hstat_qp

private lemma safeGradientFlow_fderiv_eq_and_ineq
    {P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq} {η β : ℝ} (hη : 0 ≤ η)
    {x : EuclideanSpace ℝ ι} (hne : (safeGradientSet P β x).Nonempty)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    (∀ j, fderiv ℝ (fun y ↦ -P.ineqCon j y) x (η • safeGradientFlow P β x) ≤
      -(η * β) * (-P.ineqCon j x)) ∧
    (∀ i, fderiv ℝ (P.eqCon i) x (η • safeGradientFlow P β x) =
      -(η * β) * P.eqCon i x) := by
  obtain ⟨hmem_eq, hmem_ineq⟩ := (mem_safeGradientSet_iff P).1 (safeGradientFlow_mem hne)
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hfderiv_g :
        fderiv ℝ (fun y ↦ -P.ineqCon j y) x =
          -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∇ (P.ineqCon j) x) :=
      ((hasGradientAt_iff_hasFDerivAt.1 (hIneq j).hasGradientAt).neg).fderiv
    have heval :
        fderiv ℝ (fun y ↦ -P.ineqCon j y) x (η • safeGradientFlow P β x) =
          η * ⟪-∇ (P.ineqCon j) x, safeGradientFlow P β x⟫_ℝ := by
      rw [hfderiv_g]
      simp [inner_neg_left, mul_neg]
    rw [heval]
    have h1 := mul_le_mul_of_nonneg_left (hmem_ineq j) hη
    linarith
  · have hfderiv_h :
        fderiv ℝ (P.eqCon i) x =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∇ (P.eqCon i) x) :=
      (hasGradientAt_iff_hasFDerivAt.1 (hEq i).hasGradientAt).fderiv
    have heval :
        fderiv ℝ (P.eqCon i) x (η • safeGradientFlow P β x) =
          η * ⟪∇ (P.eqCon i) x, safeGradientFlow P β x⟫_ℝ := by
      rw [hfderiv_h]
      simp
    rw [heval, hmem_eq i]
    ring

/-- **Feasible-Set Forward Invariance along Scaled Safe Gradient Flow**: on any domain `X` where
`safeGradientSet P β x` is nonempty and all constraints are differentiable, `P.feasibleSet` is
forward invariant under `x ↦ η • safeGradientFlow P β x` for `0 ≤ η`. -/
theorem isForwardInvariantOn_feasibleSet_safeGradientFlow
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {η β : ℝ} (hη : 0 ≤ η)
    {X : Set (EuclideanSpace ℝ ι)}
    (hne : ∀ x ∈ X, (safeGradientSet P β x).Nonempty)
    (hEq : ∀ x ∈ X, ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ x ∈ X, ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    ODE.IsForwardInvariantOn (fun x ↦ η • safeGradientFlow P β x) X P.feasibleSet := by
  have hset : P.feasibleSet = ODE.barrierSafeSet (fun j y ↦ -P.ineqCon j y) P.eqCon := by
    ext y
    rw [P.mem_feasibleSet_iff, P.isFeasible_iff, ODE.mem_barrierSafeSet_iff, and_comm]
    exact and_congr_left fun _ ↦ forall_congr' fun j ↦ neg_nonpos.symm
  rw [hset]
  exact ODE.isForwardInvariantOn_barrierSafeSet_of_fderiv (α := η * β)
    (fun z hz j ↦ (hIneq z hz j).neg)
    (fun z hz i ↦ hEq z hz i)
    (fun z hz j ↦
      (safeGradientFlow_fderiv_eq_and_ineq hη (hne z hz) (hEq z hz) (hIneq z hz)).1 j)
    (fun z hz i ↦
      (safeGradientFlow_fderiv_eq_and_ineq hη (hne z hz) (hEq z hz) (hIneq z hz)).2 i)

/-- Global feasible-set forward invariance for `safeGradientFlow P β` when `safeGradientSet P β` is
everywhere nonempty and all constraints are differentiable. -/
theorem isForwardInvariant_feasibleSet_safeGradientFlow
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {β : ℝ}
    (hne : ∀ x, (safeGradientSet P β x).Nonempty)
    (hEq : ∀ x i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ x j, DifferentiableAt ℝ (P.ineqCon j) x) :
    ODE.IsForwardInvariant (safeGradientFlow P β) P.feasibleSet := by
  rw [ODE.isForwardInvariant_def]
  have hfun : safeGradientFlow P β = fun x ↦ (1 : ℝ) • safeGradientFlow P β x :=
    funext fun x ↦ (one_smul ℝ _).symm
  rw [hfun]
  exact isForwardInvariantOn_feasibleSet_safeGradientFlow P zero_le_one
    (fun x _ ↦ hne x) (fun x _ i ↦ hEq x i) (fun x _ j ↦ hIneq x j)

/-- **Exponential Constraint-Violation Decay along Safe Gradient Flow**: along any global forward
trajectory `x` of `y ↦ η • safeGradientFlow P β y` in `X` (`0 ≤ η`), total constraint violation
decays by `exp (-(η * β) * t)` and is non-increasing whenever `0 ≤ β`. -/
theorem barrierViolation_safeGradientFlow_le_mul_exp [Fintype ιEq] [Fintype ιIneq]
    (P : NonlinearProgram (EuclideanSpace ℝ ι) ιEq ιIneq) {η β : ℝ} (hη : 0 ≤ η) (hβ : 0 ≤ β)
    {X : Set (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι} {x : ℝ → EuclideanSpace ℝ ι}
    (hx : ODE.IsGlobalForwardODESol (fun y ↦ η • safeGradientFlow P β y) X x₀ x)
    (hne : ∀ z ∈ X, (safeGradientSet P β z).Nonempty)
    (hEq : ∀ z ∈ X, ∀ i, DifferentiableAt ℝ (P.eqCon i) z)
    (hIneq : ∀ z ∈ X, ∀ j, DifferentiableAt ℝ (P.ineqCon j) z)
    {t : ℝ} (ht : 0 ≤ t) :
    ODE.barrierViolation (fun j y ↦ -P.ineqCon j y) P.eqCon (x t) ≤
      ODE.barrierViolation (fun j y ↦ -P.ineqCon j y) P.eqCon x₀ * Real.exp (-(η * β) * t) ∧
    ODE.barrierViolation (fun j y ↦ -P.ineqCon j y) P.eqCon (x t) ≤
      ODE.barrierViolation (fun j y ↦ -P.ineqCon j y) P.eqCon x₀ := by
  have hexp := ODE.barrierViolation_le_mul_exp (α := η * β) hx
    (fun z hz j ↦ (hIneq z hz j).neg)
    (fun z hz i ↦ hEq z hz i)
    (fun z hz j ↦
      (safeGradientFlow_fderiv_eq_and_ineq hη (hne z hz) (hEq z hz) (hIneq z hz)).1 j)
    (fun z hz i ↦
      (safeGradientFlow_fderiv_eq_and_ineq hη (hne z hz) (hEq z hz) (hIneq z hz)).2 i) ht
  refine ⟨hexp, hexp.trans ?_⟩
  have hexp_le : Real.exp (-(η * β) * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hη hβ])
  exact mul_le_of_le_one_right (ODE.barrierViolation_nonneg _ _ x₀) hexp_le

end SafeGradientFlow

end NonlinearProgram

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev sgfE0 : R2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable abbrev sgfE1 : R2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma hasGradientAt_coord_fin2 (i : Fin 2) (x : R2) :
    HasGradientAt (fun y : R2 ↦ y i) (EuclideanSpace.single i (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : InnerProductSpace.toDual ℝ R2 (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v
    simp [EuclideanSpace.inner_single_left]
  rw [hdual]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private noncomputable def sgfWitnessNLP : NonlinearProgram R2 (Fin 1) (Fin 1) where
  obj y := y 0 + (1 / 2 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2)
  eqCon _ y := y 1
  ineqCon _ y := y 0

private lemma hasGradientAt_sgfWitness_obj (x : R2) :
    HasGradientAt sgfWitnessNLP.obj ((x 0 + 1) • sgfE0 + x 1 • sgfE1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hsq0 : HasFDerivAt (fun y : R2 ↦ (y 0) ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
    simpa [pow_one] using h0.pow 2
  have hsq1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    simpa [pow_one] using h1.pow 2
  refine (h0.fun_add ((hsq0.fun_add hsq1).const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  ext v
  simp [sgfE0, sgfE1, EuclideanSpace.inner_single_left]
  ring

private lemma gradient_sgfWitness_obj (x : R2) :
    ∇ sgfWitnessNLP.obj x = (x 0 + 1) • sgfE0 + x 1 • sgfE1 :=
  (hasGradientAt_sgfWitness_obj x).gradient

private lemma gradient_sgfWitness_eq (i : Fin 1) (x : R2) :
    ∇ (sgfWitnessNLP.eqCon i) x = sgfE1 :=
  (hasGradientAt_coord_fin2 1 x).gradient

private lemma gradient_sgfWitness_ineq (j : Fin 1) (x : R2) :
    ∇ (sgfWitnessNLP.ineqCon j) x = sgfE0 :=
  (hasGradientAt_coord_fin2 0 x).gradient

/-- **Positive `EuclideanSpace ℝ (Fin 2)` Safe Gradient Flow Witness**: for the smooth constrained
program `min {x₀ + 1/2 (x₀² + x₁²) | x₁ = 0, x₀ ≥ 0}` with barrier rate `β = 1`, the safe
gradient set is globally nonempty, `P.feasibleSet` is globally forward invariant under
`NonlinearProgram.safeGradientFlow P 1`, the boundary optimum `xStar = (0, 0)` has an active
inequality, satisfies LICQ, is a KKT point with strict complementarity, and satisfies
`NonlinearProgram.safeGradientFlow P 1 xStar = 0`, while a feasible non-KKT point `xFeas` has
`NonlinearProgram.safeGradientFlow P 1 xFeas ≠ 0`. -/
theorem exists_safeGradientFlow_kkt_invariance_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (xStar xFeas : EuclideanSpace ℝ (Fin 2)) (μ lam : Fin 1 → ℝ),
      (∀ x, (NonlinearProgram.safeGradientSet P 1 x).Nonempty) ∧
      ODE.IsForwardInvariant (NonlinearProgram.safeGradientFlow P 1) P.feasibleSet ∧
      P.IsFeasible xStar ∧ (0 : Fin 1) ∈ P.activeSet xStar ∧ P.HasLICQ xStar ∧
      P.IsKKTPoint xStar μ lam ∧ 0 < lam 0 ∧ NonlinearProgram.safeGradientFlow P 1 xStar = 0 ∧
      P.IsFeasible xFeas ∧ NonlinearProgram.safeGradientFlow P 1 xFeas ≠ 0 := by
  have hne : ∀ x : R2, (NonlinearProgram.safeGradientSet sgfWitnessNLP 1 x).Nonempty := fun x ↦ by
    refine ⟨-x, ?_⟩
    rw [NonlinearProgram.mem_safeGradientSet_iff sgfWitnessNLP]
    exact ⟨fun i ↦ by
        rw [gradient_sgfWitness_eq i x]
        simp [sgfWitnessNLP, sgfE1, EuclideanSpace.inner_single_left],
      fun j ↦ by
        rw [gradient_sgfWitness_ineq j x, inner_neg_left, inner_neg_right]
        simp [sgfWitnessNLP, sgfE0, EuclideanSpace.inner_single_left]⟩
  have hinv :
      ODE.IsForwardInvariant (NonlinearProgram.safeGradientFlow sgfWitnessNLP 1)
        sgfWitnessNLP.feasibleSet :=
    NonlinearProgram.isForwardInvariant_feasibleSet_safeGradientFlow sgfWitnessNLP hne
      (fun x _ ↦ (hasGradientAt_coord_fin2 1 x).differentiableAt)
      (fun x _ ↦ (hasGradientAt_coord_fin2 0 x).differentiableAt)
  have hfeas0 : sgfWitnessNLP.IsFeasible 0 := by
    rw [sgfWitnessNLP.isFeasible_iff]
    exact ⟨fun _ ↦ by simp [sgfWitnessNLP], fun _ ↦ by simp [sgfWitnessNLP]⟩
  have hact0 : (0 : Fin 1) ∈ sgfWitnessNLP.activeSet 0 := by
    rw [sgfWitnessNLP.mem_activeSet_iff]
    simp [sgfWitnessNLP]
  have hlicq0 : sgfWitnessNLP.HasLICQ 0 := by
    rw [sgfWitnessNLP.hasLICQ_iff_forall_sum_eq_zero 0]
    intro μ lam _ hsum
    have hf1 : ∀ i, fderiv ℝ (sgfWitnessNLP.eqCon i) 0 = EuclideanSpace.proj (𝕜 := ℝ) 1 :=
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.fderiv
    have hf0 : ∀ j, fderiv ℝ (sgfWitnessNLP.ineqCon j) 0 = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.fderiv
    have hμ0 : μ 0 = 0 := by
      have h := congr_arg (fun L : StrongDual ℝ R2 ↦ L sgfE1) hsum
      simpa [hf1, hf0, sgfE1] using h
    have hlam0 : lam 0 = 0 := by
      have h := congr_arg (fun L : StrongDual ℝ R2 ↦ L sgfE0) hsum
      simpa [hf1, hf0, sgfE0] using h
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, funext fun j ↦ by fin_cases j; exact hlam0⟩
  have hkkt0 : sgfWitnessNLP.IsKKTPoint 0 (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [sgfWitnessNLP.isKKTPoint_iff_gradient]
    refine ⟨hfeas0, fun _ ↦ zero_le_one, fun _ ↦ by simp [sgfWitnessNLP], ?_⟩
    rw [gradient_sgfWitness_obj 0]
    ext k
    fin_cases k <;> simp [gradient_sgfWitness_eq, gradient_sgfWitness_ineq, sgfE0, sgfE1]
  have hsgf0 : NonlinearProgram.safeGradientFlow sgfWitnessNLP 1 0 = 0 :=
    (NonlinearProgram.safeGradientFlow_eq_zero_of_isKKTPoint zero_le_one
      (hasGradientAt_sgfWitness_obj 0).differentiableAt
      (fun _ ↦ (hasGradientAt_coord_fin2 1 0).differentiableAt)
      (fun _ ↦ (hasGradientAt_coord_fin2 0 0).differentiableAt) hkkt0).2
  have hfeas1 : sgfWitnessNLP.IsFeasible sgfE0 := by
    rw [sgfWitnessNLP.isFeasible_iff]
    exact ⟨fun _ ↦ by simp [sgfWitnessNLP, sgfE0], fun _ ↦ by simp [sgfWitnessNLP, sgfE0]⟩
  have hsgf1_ne : NonlinearProgram.safeGradientFlow sgfWitnessNLP 1 sgfE0 ≠ 0 := by
    intro h0
    obtain ⟨μ, lam, hkkt1⟩ :=
      (NonlinearProgram.safeGradientFlow_eq_zero_iff_exists_isKKTPoint zero_lt_one (hne sgfE0)
        (hasGradientAt_sgfWitness_obj sgfE0).differentiableAt
        (fun _ ↦ (hasGradientAt_coord_fin2 1 sgfE0).differentiableAt)
        (fun _ ↦ (hasGradientAt_coord_fin2 0 sgfE0).differentiableAt)).1 h0
    obtain ⟨-, -, hcompl1, hstat1⟩ := (sgfWitnessNLP.isKKTPoint_iff_gradient _ _ _).1 hkkt1
    have hlam0 : lam 0 = 0 := by
      simpa [sgfWitnessNLP, sgfE0] using hcompl1 0
    have hcoord0 := congr_arg (fun v : R2 ↦ v 0) hstat1
    rw [gradient_sgfWitness_obj sgfE0] at hcoord0
    simp only [Fintype.sum_unique, gradient_sgfWitness_eq, gradient_sgfWitness_ineq] at hcoord0
    norm_num [sgfE0, sgfE1] at hcoord0
    linarith
  exact ⟨sgfWitnessNLP, 0, sgfE0, fun _ ↦ 0, fun _ ↦ 1, hne, hinv, hfeas0, hact0, hlicq0, hkkt0,
    zero_lt_one, hsgf0, hfeas1, hsgf1_ne⟩

/-- **Sharpness Witness for `0 < β` in `safeGradientFlow_eq_zero_iff_exists_isKKTPoint`**: when
`β = 0`, an infeasible point `xBad ∈ EuclideanSpace ℝ (Fin 2)` can have nonempty
`NonlinearProgram.safeGradientSet P 0 xBad`, differentiable objective and constraints, and
`NonlinearProgram.safeGradientFlow P 0 xBad = 0`, while failing feasibility and admitting no KKT
multipliers. -/
theorem exists_safeGradientFlow_zero_not_feasible_when_beta_zero_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (xBad : EuclideanSpace ℝ (Fin 2)),
      (NonlinearProgram.safeGradientSet P 0 xBad).Nonempty ∧
      DifferentiableAt ℝ P.obj xBad ∧
      (∀ i, DifferentiableAt ℝ (P.eqCon i) xBad) ∧
      (∀ j, DifferentiableAt ℝ (P.ineqCon j) xBad) ∧
      NonlinearProgram.safeGradientFlow P 0 xBad = 0 ∧
      ¬P.IsFeasible xBad ∧
      ¬∃ μ lam, P.IsKKTPoint xBad μ lam := by
  let xBad : R2 := -sgfE0
  have h0_mem : (0 : R2) ∈ NonlinearProgram.safeGradientSet sgfWitnessNLP 0 xBad :=
    ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hneg0 : -(0 : R2) ∈ NonlinearProgram.safeGradientSet sgfWitnessNLP 0 xBad := by
    rw [neg_zero]; exact h0_mem
  have hgrad0 : ∇ sgfWitnessNLP.obj xBad = 0 := by
    rw [gradient_sgfWitness_obj xBad]
    ext k
    fin_cases k <;> simp [xBad, sgfE0, sgfE1]
  have hsgf0 : NonlinearProgram.safeGradientFlow sgfWitnessNLP 0 xBad = 0 := by
    rw [NonlinearProgram.safeGradientFlow_def, hgrad0]
    simpa only [neg_zero] using cbfStep_eq_neg_of_neg_mem hneg0
  have hnot_feas : ¬sgfWitnessNLP.IsFeasible xBad := by
    rw [sgfWitnessNLP.isFeasible_iff]
    rintro ⟨-, hineq⟩
    have h0 := hineq 0
    norm_num [sgfWitnessNLP, xBad, sgfE0] at h0
  refine ⟨sgfWitnessNLP, xBad, ⟨0, h0_mem⟩,
    (hasGradientAt_sgfWitness_obj xBad).differentiableAt,
    fun _ ↦ (hasGradientAt_coord_fin2 1 xBad).differentiableAt,
    fun _ ↦ (hasGradientAt_coord_fin2 0 xBad).differentiableAt,
    hsgf0, hnot_feas, ?_⟩
  rintro ⟨μ, lam, hkkt⟩
  exact hnot_feas ((sgfWitnessNLP.isKKTPoint_iff xBad μ lam).1 hkkt).1

end Witnesses

end PaperLib.Optimization
