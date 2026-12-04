/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphic Polydisc Embeddings into the Complex Unit Ball and Curvature-Radius Bounds

Develops the textbook geometry of holomorphic polydisc embeddings into the complex unit ball
$B_d \cong U(d, 1) / (U(d) \times U(1))$, weighted Taylor jet norm bounds on polydiscs around CM
points, and explicit curvature-radius comparison inequalities under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Complex Unit Ball, $U(d, 1)$ Fractional-Linear Action, and Polydisc Embeddings**:
   bridges the Euclidean ball `ballNormSq` / `InUnitBall` with `SpecialDivisorGreen.ballLift`,
   defines the $U(d, 1)$ fractional-linear action `unitaryBallAct` and canonical automorphy factor
   `unitaryAutomorphyFactor`, proves the exact group-action and $1$-cocycle laws
   (`unitaryBallAct_mul`, `unitaryAutomorphyFactor_cocycle`) and boundary-distance transformation
   `one_sub_ballNormSq_unitaryBallAct`, and proves holomorphic polydisc embedding theorems at the
   origin (`polydiscEmbedOrigin_mem_unitBall`, isotropic $1/\sqrt{d}$ sharpness), at $U(d, 1)$-moved
   CM points (`polydiscEmbedAt_mem_unitBall`), and around arbitrary basepoints via Minkowski's
   safety radius (`affinePolydiscEmbed_mem_unitBall`).
2. **Weighted Taylor Jet Norm Bounds, Szegő Kernel, Tail Contraction, and Cauchy Inequality**:
   defines `ballMultiIndices`, `weightedJetEval`, `taylorJetSupBound`, `taylorJetL2NormSq`, and
   `taylorJetTail`, proving the Wiener majorant bound, concentric Szegő reproducing-kernel
   $L^2$-to-supremum bound (`norm_weightedJetEval_sq_le_szego`), order-$m$ Schwarz/Taylor tail
   contraction (`norm_taylorJetTail_le`), and the exact analytic $1$-dimensional Cauchy integral
   coefficient and derivative inequality (`cauchy_coeff_bound_of_circle_sup`).
3. **Curvature-Radius Comparison Inequalities**:
   defines the unit-ball Bergman potential `ballBergmanPotential` and single-variable Cauchy
   envelope `radialCauchyEnvelope`, proves the exact $U(d, 1)$ pluripotential transformation law
   (`ballBergmanPotential_unitaryBallAct`), compares ball and polydisc curvature potentials
   (`bergmanLogWeight_le_ballBergmanPotential`, `ballBergmanPotential_le_isotropic`), bridges
   `BergmanCauchyPair.polydiscRegularizedRate` / `polydiscShiftedRate` with ball curvature radii,
   and derives the Stirling-to-polydisc remainder sandwich on compact polydiscs $r_i^2 \le 3/4$.

## References

* S. G. Krantz, *Function Theory of Several Complex Variables*, 2nd ed., AMS Chelsea, 2001.
* W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, Grundlehren **241**, Springer,
  1980, Chapters 1–3.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421**, SMF, 2020, Section 7.2.
-/

public noncomputable section

open Complex Finset Matrix MeasureTheory
open PaperLib.SpecialDivisorGreen
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open scoped BigOperators Matrix Real

namespace PaperLib.UnitaryBallPolydisc

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (hfa.trans hfga)

private lemma sum_piFinset_range_prod (d K : ℕ) (f : Fin d → ℕ → ℝ) :
    ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range K), ∏ i : Fin d, f i (α i) =
      ∏ i : Fin d, ∑ n ∈ Finset.range K, f i n := by
  have hbij :
      ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range K), ∏ i : Fin d, f i (α i) =
        ∑ p : Fin d → Fin K, ∏ i : Fin d, f i (p i).val := by
    refine Finset.sum_bij (fun α hα i ↦
        ⟨α i, Finset.mem_range.mp ((Fintype.mem_piFinset.mp hα) i)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun i ↦ congrArg Fin.val (congrFun h i))
      (fun p _ ↦ ⟨fun i ↦ (p i).val,
        Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (p i).isLt,
        funext fun i ↦ Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, ← Fintype.prod_sum (fun i (j : Fin K) ↦ f i j.val)]
  exact Finset.prod_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (f i) K

/-! ### Section 1: Complex Unit Ball, `U(d, 1)` Automorphisms, and Polydisc Embeddings -/

section BallAndPolydiscEmbeddings

/-- Euclidean squared norm `∑_{i < d} ‖z_i‖^2` on `ℂ^d`. -/
@[expose] def ballNormSq {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ‖z i‖ ^ 2

/-- Definitional unfolding of `ballNormSq`. -/
theorem ballNormSq_def {d : ℕ} (z : Fin d → ℂ) :
    ballNormSq z = ∑ i : Fin d, ‖z i‖ ^ 2 :=
  rfl

/-- Origin value `ballNormSq 0 = 0`. -/
@[scoped simp]
theorem ballNormSq_zero (d : ℕ) : ballNormSq (0 : Fin d → ℂ) = 0 := by
  rw [ballNormSq_def]
  simp

/-- Nonnegativity `0 ≤ ballNormSq z`. -/
theorem ballNormSq_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ ballNormSq z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Coordinate bound `‖z i‖^2 ≤ ballNormSq z`. -/
theorem norm_sq_le_ballNormSq {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    ‖z i‖ ^ 2 ≤ ballNormSq z :=
  Finset.single_le_sum (f := fun j : Fin d ↦ ‖z j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i)

/-- Open complex unit-ball membership `ballNormSq z < 1` on `ℂ^d`. -/
@[expose] def InUnitBall {d : ℕ} (z : Fin d → ℂ) : Prop :=
  ballNormSq z < 1

/-- Open polydisc membership `∀ i, ‖z i‖ < rad i` on `ℂ^d`. -/
@[expose] def InPolydisc {d : ℕ} (rad : Fin d → ℝ) (z : Fin d → ℂ) : Prop :=
  ∀ i : Fin d, ‖z i‖ < rad i

/-- Closed polydisc membership `∀ i, ‖z i‖ ≤ rad i` on `ℂ^d`. -/
@[expose] def InClosedPolydisc {d : ℕ} (rad : Fin d → ℝ) (z : Fin d → ℂ) : Prop :=
  ∀ i : Fin d, ‖z i‖ ≤ rad i

/-- Origin lies in the open unit ball `B_d`. -/
theorem inUnitBall_zero (d : ℕ) : InUnitBall (0 : Fin d → ℂ) := by
  change ballNormSq (0 : Fin d → ℂ) < 1
  rw [ballNormSq_zero]
  exact zero_lt_one

/-- Exact identification of `1 - ballNormSq z` with `-hermNormSq (ballLift z)`. -/
theorem one_sub_ballNormSq_eq_neg_hermNormSq {d : ℕ} (z : Fin d → ℂ) :
    1 - ballNormSq z = -hermNormSq (ballLift z) := by
  rw [hermNormSq_ballLift, ballNormSq_def]
  ring

/-- Equivalence between `InUnitBall z` and negative-cone membership `hermNormSq (ballLift z) < 0`.
-/
theorem inUnitBall_iff_hermNormSq_ballLift_neg {d : ℕ} (z : Fin d → ℂ) :
    InUnitBall z ↔ hermNormSq (ballLift z) < 0 := by
  change ballNormSq z < 1 ↔ hermNormSq (ballLift z) < 0
  rw [hermNormSq_ballLift_neg_iff, ballNormSq_def]

/-- Strict positivity `0 < 1 - ballNormSq z` for every `z ∈ B_d`. -/
theorem one_sub_ballNormSq_pos {d : ℕ} {z : Fin d → ℂ} (hz : InUnitBall z) :
    0 < 1 - ballNormSq z :=
  sub_pos.mpr hz

/-- Canonical `U(d, 1)` automorphy factor `j(g, z) = (g *ᵥ ballLift z)_d` on `B_d`. -/
@[expose] def unitaryAutomorphyFactor {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) : ℂ :=
  (g *ᵥ ballLift z) (Fin.last d)

/-- Definitional unfolding of `unitaryAutomorphyFactor`. -/
theorem unitaryAutomorphyFactor_def {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) :
    unitaryAutomorphyFactor g z = (g *ᵥ ballLift z) (Fin.last d) :=
  rfl

/-- Fractional-linear `U(d, 1)` holomorphic action `g · z = ballProj (g *ᵥ ballLift z)` on `B_d`.
-/
@[expose] def unitaryBallAct {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) : Fin d → ℂ :=
  ballProj (g *ᵥ ballLift z)

/-- Definitional unfolding of `unitaryBallAct`. -/
theorem unitaryBallAct_def {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin d → ℂ) :
    unitaryBallAct g z = ballProj (g *ᵥ ballLift z) :=
  rfl

/-- Identity automorphy factor `j(1, z) = 1`. -/
@[scoped simp]
theorem unitaryAutomorphyFactor_one {d : ℕ} (z : Fin d → ℂ) :
    unitaryAutomorphyFactor (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) z = 1 := by
  rw [unitaryAutomorphyFactor_def, Matrix.one_mulVec]
  exact Fin.snoc_last (α := fun _ ↦ ℂ) (1 : ℂ) z

/-- Identity action `1 · z = z` on `ℂ^d`. -/
@[scoped simp]
theorem unitaryBallAct_one {d : ℕ} (z : Fin d → ℂ) :
    unitaryBallAct (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) z = z := by
  rw [unitaryBallAct_def, Matrix.one_mulVec]
  ext i
  change Fin.snoc (α := fun _ ↦ ℂ) z (1 : ℂ) i.castSucc /
    Fin.snoc (α := fun _ ↦ ℂ) z (1 : ℂ) (Fin.last d) = z i
  rw [Fin.snoc_castSucc, Fin.snoc_last, div_one]

/-- Nonvanishing `j(g, z) ≠ 0` of the automorphy factor for every `g ∈ U(d, 1)` and `z ∈ B_d`. -/
theorem unitaryAutomorphyFactor_ne_zero {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) {z : Fin d → ℂ} (hz : InUnitBall z) :
    unitaryAutomorphyFactor g z ≠ 0 := by
  rw [unitaryAutomorphyFactor_def]
  have hneg : hermNormSq (g *ᵥ ballLift z) < 0 := by
    rw [hermNormSq_mulVec_of_isUnitarySig hg]
    exact (inUnitBall_iff_hermNormSq_ballLift_neg z).mp hz
  exact last_ne_zero_of_hermNormSq_neg hneg

/-- Exact `ballLift` transport law: `ballLift (g · z) = j(g, z)⁻¹ • (g *ᵥ ballLift z)`. -/
theorem ballLift_unitaryBallAct {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) {z : Fin d → ℂ} (hz : InUnitBall z) :
    ballLift (unitaryBallAct g z) = (unitaryAutomorphyFactor g z)⁻¹ • (g *ᵥ ballLift z) := by
  rw [unitaryBallAct_def, unitaryAutomorphyFactor_def]
  exact ballLift_ballProj (unitaryAutomorphyFactor_ne_zero hg hz)

/-- **Exact `U(d, 1)` Boundary-Distance Transformation Law**: for every `g ∈ U(d, 1)` and
`z ∈ B_d`, `1 - ‖g · z‖^2 = (1 - ‖z‖^2) / ‖j(g, z)‖^2`. -/
theorem one_sub_ballNormSq_unitaryBallAct {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) {z : Fin d → ℂ} (hz : InUnitBall z) :
    1 - ballNormSq (unitaryBallAct g z) =
      (1 - ballNormSq z) / ‖unitaryAutomorphyFactor g z‖ ^ 2 := by
  rw [one_sub_ballNormSq_eq_neg_hermNormSq, ballLift_unitaryBallAct hg hz, hermNormSq_smul,
    hermNormSq_mulVec_of_isUnitarySig hg, norm_inv, inv_pow, ← mul_neg,
    ← one_sub_ballNormSq_eq_neg_hermNormSq, div_eq_inv_mul]

/-- Invariance of the open complex unit ball `B_d` under `U(d, 1)`. -/
theorem unitaryBallAct_mem_unitBall {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) {z : Fin d → ℂ} (hz : InUnitBall z) :
    InUnitBall (unitaryBallAct g z) := by
  change ballNormSq (unitaryBallAct g z) < 1
  have hpos : 0 < 1 - ballNormSq (unitaryBallAct g z) := by
    rw [one_sub_ballNormSq_unitaryBallAct hg hz]
    exact div_pos (one_sub_ballNormSq_pos hz)
      (sq_pos_of_pos (norm_pos_iff.mpr (unitaryAutomorphyFactor_ne_zero hg hz)))
  linarith

/-- **Exact `U(d, 1)` Automorphy $1$-Cocycle Law**: for `g₁, g₂ ∈ U(d, 1)` and `z ∈ B_d`,
`j(g₁ g₂, z) = j(g₁, g₂ · z) * j(g₂, z)`. -/
theorem unitaryAutomorphyFactor_cocycle {d : ℕ}
    {g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg₂ : IsUnitarySig d g₂) {z : Fin d → ℂ} (hz : InUnitBall z) :
    unitaryAutomorphyFactor (g₁ * g₂) z =
      unitaryAutomorphyFactor g₁ (unitaryBallAct g₂ z) * unitaryAutomorphyFactor g₂ z := by
  have hj2 : unitaryAutomorphyFactor g₂ z ≠ 0 := unitaryAutomorphyFactor_ne_zero hg₂ hz
  rw [unitaryAutomorphyFactor_def, unitaryAutomorphyFactor_def, ballLift_unitaryBallAct hg₂ hz,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
  rw [mul_comm (unitaryAutomorphyFactor g₂ z)⁻¹ _, mul_assoc, inv_mul_cancel₀ hj2, mul_one]

/-- **Exact `U(d, 1)` Group-Action Law** on `B_d`: `(g₁ * g₂) · z = g₁ · (g₂ · z)`. -/
theorem unitaryBallAct_mul {d : ℕ}
    {g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg₂ : IsUnitarySig d g₂) {z : Fin d → ℂ} (hz : InUnitBall z) :
    unitaryBallAct (g₁ * g₂) z = unitaryBallAct g₁ (unitaryBallAct g₂ z) := by
  have hj2 : unitaryAutomorphyFactor g₂ z ≠ 0 := unitaryAutomorphyFactor_ne_zero hg₂ hz
  ext i
  rw [unitaryBallAct_def, unitaryBallAct_def, ballLift_unitaryBallAct hg₂ hz, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec]
  change ((g₁ * g₂) *ᵥ ballLift z) i.castSucc / ((g₁ * g₂) *ᵥ ballLift z) (Fin.last d) =
    ((unitaryAutomorphyFactor g₂ z)⁻¹ * ((g₁ * g₂) *ᵥ ballLift z) i.castSucc) /
      ((unitaryAutomorphyFactor g₂ z)⁻¹ * ((g₁ * g₂) *ᵥ ballLift z) (Fin.last d))
  rw [mul_div_mul_left _ _ (inv_ne_zero hj2)]

/-- Holomorphic origin-centered polydisc embedding `w ↦ (rad_i · w_i)` from the open unit polydisc
`Δ(1)` into `ℂ^d`. -/
@[expose] def polydiscEmbedOrigin {d : ℕ} (rad : Fin d → ℝ) (w : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ (rad i : ℂ) * w i

/-- Definitional unfolding of `polydiscEmbedOrigin`. -/
theorem polydiscEmbedOrigin_apply {d : ℕ} (rad : Fin d → ℝ) (w : Fin d → ℂ) (i : Fin d) :
    polydiscEmbedOrigin rad w i = (rad i : ℂ) * w i :=
  rfl

/-- **Origin-Centered Holomorphic Polydisc Embedding into `B_d`**: whenever `0 ≤ rad i` and
`∑ i, rad i ^ 2 ≤ 1`, every point `w` of the open unit polydisc `InPolydisc (fun _ ↦ 1) w` embeds
into `B_d` with radial margin `1 - ∑ i, rad i ^ 2 ≤ 1 - ballNormSq (polydiscEmbedOrigin rad w)`.
-/
theorem polydiscEmbedOrigin_mem_unitBall {d : ℕ} (hd : 1 ≤ d) {rad : Fin d → ℝ}
    (hrad_nn : ∀ i, 0 ≤ rad i) (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ 1)
    {w : Fin d → ℂ} (hw : InPolydisc (fun _ ↦ 1) w) :
    InUnitBall (polydiscEmbedOrigin rad w) ∧
      1 - ∑ i : Fin d, rad i ^ 2 ≤ 1 - ballNormSq (polydiscEmbedOrigin rad w) := by
  have hle : ballNormSq (polydiscEmbedOrigin rad w) ≤ ∑ i : Fin d, rad i ^ 2 := by
    rw [ballNormSq_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [polydiscEmbedOrigin_apply, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (hrad_nn i)]
    have hwsq : ‖w i‖ ^ 2 ≤ 1 := by nlinarith [hw i, norm_nonneg (w i)]
    nlinarith [sq_nonneg (rad i)]
  have hlt : ballNormSq (polydiscEmbedOrigin rad w) < 1 := by
    by_cases hzero : ∑ i : Fin d, rad i ^ 2 = 0
    · linarith
    · have hex : ∃ i : Fin d, 0 < rad i := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin d, rad i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have hi0 : rad i = 0 := le_antisymm (hall i) (hrad_nn i)
          rw [hi0, zero_pow two_ne_zero]
        exact hzero h0
      obtain ⟨i₀, hi₀⟩ := hex
      have hstrict : ballNormSq (polydiscEmbedOrigin rad w) < ∑ i : Fin d, rad i ^ 2 := by
        rw [ballNormSq_def]
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · rw [polydiscEmbedOrigin_apply, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (hrad_nn i)]
          have hwsq : ‖w i‖ ^ 2 ≤ 1 := by nlinarith [hw i, norm_nonneg (w i)]
          nlinarith [sq_nonneg (rad i)]
        · rw [polydiscEmbedOrigin_apply, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (hrad_nn i₀)]
          have hwsq : ‖w i₀‖ ^ 2 < 1 := by nlinarith [hw i₀, norm_nonneg (w i₀)]
          nlinarith [sq_pos_of_pos hi₀]
      have _ := hd
      linarith
  exact ⟨hlt, by linarith⟩

/-- **Isotropic Maximal Polydisc Radius `1 / √d` in `B_d` (with Boundary Sharpness)**: for `1 ≤ d`,
the open isotropic polydisc `InPolydisc (fun _ ↦ 1 / √d)` embeds into `B_d`, while the constant
boundary point `fun _ ↦ (1 / √d : ℂ)` has `ballNormSq = 1`. -/
theorem isotropicPolydisc_mem_unitBall_and_sharp {d : ℕ} (hd : 1 ≤ d) :
    (∀ z : Fin d → ℂ, InPolydisc (fun _ ↦ 1 / Real.sqrt (d : ℝ)) z → InUnitBall z) ∧
      ballNormSq (fun _ : Fin d ↦ ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)) = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · change ballNormSq z < 1
    rw [ballNormSq_def]
    have hlt_each : ∀ i : Fin d, ‖z i‖ ^ 2 < (1 / Real.sqrt (d : ℝ)) ^ 2 := fun i ↦
      pow_lt_pow_left₀ (hz i) (norm_nonneg _) two_ne_zero
    have hsum_lt : ∑ i : Fin d, ‖z i‖ ^ 2 < ∑ _i : Fin d, (1 / Real.sqrt (d : ℝ)) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i _ ↦ hlt_each i
    have hconst : ∑ _i : Fin d, (1 / Real.sqrt (d : ℝ)) ^ 2 = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
        Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne']
    linarith
  · rw [ballNormSq_def]
    have hpt : ‖((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)‖ ^ 2 = (d : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow,
        Real.sq_sqrt hd_pos.le, one_div]
    rw [Finset.sum_congr rfl (fun _ _ ↦ hpt), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne']

/-- Holomorphic polydisc embedding into `B_d` centered at an arbitrary CM / basepoint `g · 0`
transported by `g ∈ U(d, 1)`. -/
@[expose] def polydiscEmbedAt {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (rad : Fin d → ℝ) (w : Fin d → ℂ) : Fin d → ℂ :=
  unitaryBallAct g (polydiscEmbedOrigin rad w)

/-- Definitional unfolding of `polydiscEmbedAt`. -/
theorem polydiscEmbedAt_def {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (rad : Fin d → ℝ) (w : Fin d → ℂ) :
    polydiscEmbedAt g rad w = unitaryBallAct g (polydiscEmbedOrigin rad w) :=
  rfl

/-- Center evaluation `polydiscEmbedAt g rad 0 = g · 0`. -/
@[scoped simp]
theorem polydiscEmbedAt_zero {d : ℕ} (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (rad : Fin d → ℝ) :
    polydiscEmbedAt g rad 0 = unitaryBallAct g 0 := by
  rw [polydiscEmbedAt_def]
  have h0 : polydiscEmbedOrigin rad 0 = 0 := funext fun i ↦ by
    rw [polydiscEmbedOrigin_apply, Pi.zero_apply, mul_zero]
  rw [h0]

/-- **`U(d, 1)`-Transported Polydisc Embedding into `B_d`**: whenever `g ∈ U(d, 1)`, `1 ≤ d`,
`0 ≤ rad i`, and `∑ i, rad i ^ 2 ≤ 1`, `polydiscEmbedAt g rad` maps the open unit polydisc
holomorphically into `B_d` with explicit boundary-distance formula. -/
theorem polydiscEmbedAt_mem_unitBall {d : ℕ} (hd : 1 ≤ d)
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {rad : Fin d → ℝ} (hrad_nn : ∀ i, 0 ≤ rad i) (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ 1)
    {w : Fin d → ℂ} (hw : InPolydisc (fun _ ↦ 1) w) :
    InUnitBall (polydiscEmbedAt g rad w) ∧
      1 - ballNormSq (polydiscEmbedAt g rad w) =
        (1 - ballNormSq (polydiscEmbedOrigin rad w)) /
          ‖unitaryAutomorphyFactor g (polydiscEmbedOrigin rad w)‖ ^ 2 := by
  have horig := (polydiscEmbedOrigin_mem_unitBall hd hrad_nn hrad_sum hw).1
  rw [polydiscEmbedAt_def]
  exact ⟨unitaryBallAct_mem_unitBall hg horig, one_sub_ballNormSq_unitaryBallAct hg horig⟩

/-- Euclidean affine polydisc embedding `w ↦ z₀ + rad · w` around a basepoint `z₀ ∈ B_d`. -/
@[expose] def affinePolydiscEmbed {d : ℕ} (z₀ : Fin d → ℂ) (rad : Fin d → ℝ)
    (w : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ z₀ i + (rad i : ℂ) * w i

/-- Definitional unfolding of `affinePolydiscEmbed`. -/
theorem affinePolydiscEmbed_apply {d : ℕ} (z₀ : Fin d → ℂ) (rad : Fin d → ℝ)
    (w : Fin d → ℂ) (i : Fin d) :
    affinePolydiscEmbed z₀ rad w i = z₀ i + (rad i : ℂ) * w i :=
  rfl

/-- **Minkowski Safety-Radius Theorem for Affine Polydisc Embeddings around `z₀ ∈ B_d`**:
whenever `z₀ ∈ B_d`, `0 ≤ rad i`, and `√(ballNormSq z₀) + √(∑ i, rad i ^ 2) ≤ 1`, every point `w`
in the open unit polydisc embeds into `B_d` via `affinePolydiscEmbed z₀ rad w`. -/
theorem affinePolydiscEmbed_mem_unitBall {d : ℕ} {z₀ : Fin d → ℂ} (hz₀ : InUnitBall z₀)
    {rad : Fin d → ℝ} (hrad_nn : ∀ i, 0 ≤ rad i)
    (hmink : Real.sqrt (ballNormSq z₀) + Real.sqrt (∑ i : Fin d, rad i ^ 2) ≤ 1)
    {w : Fin d → ℂ} (hw : InPolydisc (fun _ ↦ 1) w) :
    InUnitBall (affinePolydiscEmbed z₀ rad w) := by
  have htri : ballNormSq (affinePolydiscEmbed z₀ rad w) ≤
      (Real.sqrt (ballNormSq z₀) + Real.sqrt (ballNormSq (polydiscEmbedOrigin rad w))) ^ 2 := by
    have hcs := finset_sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin d ↦ ‖z₀ i‖) (fun i : Fin d ↦ ‖polydiscEmbedOrigin rad w i‖)
    have hcs_sqrt : ∑ i : Fin d, ‖z₀ i‖ * ‖polydiscEmbedOrigin rad w i‖ ≤
        Real.sqrt (ballNormSq z₀) * Real.sqrt (ballNormSq (polydiscEmbedOrigin rad w)) := by
      have hnn : 0 ≤ ∑ i : Fin d, ‖z₀ i‖ * ‖polydiscEmbedOrigin rad w i‖ :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (ballNormSq_nonneg z₀)]
      exact Real.sqrt_le_sqrt hcs
    have hpt : ballNormSq (affinePolydiscEmbed z₀ rad w) ≤
        ballNormSq z₀ + 2 * (∑ i : Fin d, ‖z₀ i‖ * ‖polydiscEmbedOrigin rad w i‖) +
          ballNormSq (polydiscEmbedOrigin rad w) := by
      rw [ballNormSq_def, ballNormSq_def, ballNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have ht := norm_add_le (z₀ i) ((rad i : ℂ) * w i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
      rw [affinePolydiscEmbed_apply, polydiscEmbedOrigin_apply]
      nlinarith
    have hsq1 := Real.sq_sqrt (ballNormSq_nonneg z₀)
    have hsq2 := Real.sq_sqrt (ballNormSq_nonneg (polydiscEmbedOrigin rad w))
    nlinarith
  change ballNormSq (affinePolydiscEmbed z₀ rad w) < 1
  by_cases hzero : ∑ i : Fin d, rad i ^ 2 = 0
  · have hrad0 : ∀ i : Fin d, rad i = 0 := fun i ↦ by
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    have heq : affinePolydiscEmbed z₀ rad w = z₀ := funext fun i ↦ by
      rw [affinePolydiscEmbed_apply, hrad0 i]
      simp
    rw [heq]
    exact hz₀
  · have hrad_lt : ballNormSq (polydiscEmbedOrigin rad w) < ∑ i : Fin d, rad i ^ 2 := by
      have hex : ∃ i : Fin d, 0 < rad i := by
        by_contra hall
        push Not at hall
        exact hzero (Finset.sum_eq_zero fun i _ ↦ by
          rw [le_antisymm (hall i) (hrad_nn i), zero_pow two_ne_zero])
      obtain ⟨i₀, hi₀⟩ := hex
      rw [ballNormSq_def]
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rw [polydiscEmbedOrigin_apply, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (hrad_nn i)]
        have hwsq : ‖w i‖ ^ 2 ≤ 1 := by nlinarith [hw i, norm_nonneg (w i)]
        nlinarith [sq_nonneg (rad i)]
      · rw [polydiscEmbedOrigin_apply, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (hrad_nn i₀)]
        have hwsq : ‖w i₀‖ ^ 2 < 1 := by nlinarith [hw i₀, norm_nonneg (w i₀)]
        nlinarith [sq_pos_of_pos hi₀]
    have hsqrt_lt : Real.sqrt (ballNormSq (polydiscEmbedOrigin rad w)) <
        Real.sqrt (∑ i : Fin d, rad i ^ 2) :=
      Real.sqrt_lt_sqrt (ballNormSq_nonneg _) hrad_lt
    have hsum_nn2 : 0 ≤ Real.sqrt (ballNormSq z₀) +
        Real.sqrt (ballNormSq (polydiscEmbedOrigin rad w)) := by positivity
    have hsq_lt1 : (Real.sqrt (ballNormSq z₀) +
        Real.sqrt (ballNormSq (polydiscEmbedOrigin rad w))) ^ 2 < 1 := by nlinarith
    linarith

end BallAndPolydiscEmbeddings

/-! ### Section 2: Weighted Taylor Jet Norm Bounds, Szegő Kernel, and Cauchy Inequality -/

section WeightedTaylorJets

/-- Finite set of multi-indices `α : Fin d → ℕ` of total order `∑ i, α i < K`. -/
@[expose] def ballMultiIndices (d K : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range K).filter (fun α ↦ ∑ i : Fin d, α i < K)

/-- Membership characterization for `ballMultiIndices d K`. -/
theorem mem_ballMultiIndices_iff {d K : ℕ} {α : Fin d → ℕ} :
    α ∈ ballMultiIndices d K ↔ ∑ i : Fin d, α i < K := by
  simp only [ballMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hlt i
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hlt

/-- Truncated holomorphic Taylor jet evaluation `∑_{α ∈ J^(<K)} c(α) ∏_i z_i^(α_i)` on `ℂ^d`. -/
@[expose] def weightedJetEval (d K : ℕ) (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ α ∈ ballMultiIndices d K, c α * ∏ i : Fin d, z i ^ α i

/-- Definitional unfolding of `weightedJetEval`. -/
theorem weightedJetEval_def (d K : ℕ) (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) :
    weightedJetEval d K c z = ∑ α ∈ ballMultiIndices d K, c α * ∏ i : Fin d, z i ^ α i :=
  rfl

/-- Polydisc Wiener / $\ell^1$ majorant jet norm `∑_{α ∈ J^(<K)} ‖c(α)‖ ∏_i rad(i)^(α_i)`. -/
@[expose] def taylorJetSupBound (d K : ℕ) (rad : Fin d → ℝ) (c : (Fin d → ℕ) → ℂ) : ℝ :=
  ∑ α ∈ ballMultiIndices d K, ‖c α‖ * ∏ i : Fin d, rad i ^ α i

/-- Definitional unfolding of `taylorJetSupBound`. -/
theorem taylorJetSupBound_def (d K : ℕ) (rad : Fin d → ℝ) (c : (Fin d → ℕ) → ℂ) :
    taylorJetSupBound d K rad c = ∑ α ∈ ballMultiIndices d K, ‖c α‖ * ∏ i : Fin d, rad i ^ α i :=
  rfl

/-- Polydisc Shilov-torus $L^2$ jet norm squared `∑_{α ∈ J^(<K)} ‖c(α)‖^2 ∏_i rad(i)^(2 α_i)`. -/
@[expose] def taylorJetL2NormSq (d K : ℕ) (rad : Fin d → ℝ) (c : (Fin d → ℕ) → ℂ) : ℝ :=
  ∑ α ∈ ballMultiIndices d K, ‖c α‖ ^ 2 * ∏ i : Fin d, rad i ^ (2 * α i)

/-- Definitional unfolding of `taylorJetL2NormSq`. -/
theorem taylorJetL2NormSq_def (d K : ℕ) (rad : Fin d → ℝ) (c : (Fin d → ℕ) → ℂ) :
    taylorJetL2NormSq d K rad c =
      ∑ α ∈ ballMultiIndices d K, ‖c α‖ ^ 2 * ∏ i : Fin d, rad i ^ (2 * α i) :=
  rfl

/-- Nonnegativity of `taylorJetSupBound` on nonnegative radii. -/
theorem taylorJetSupBound_nonneg (d K : ℕ) {rad : Fin d → ℝ} (hrad : ∀ i, 0 ≤ rad i)
    (c : (Fin d → ℕ) → ℂ) : 0 ≤ taylorJetSupBound d K rad c :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hrad i) _)

/-- Nonnegativity of `taylorJetL2NormSq`. -/
theorem taylorJetL2NormSq_nonneg (d K : ℕ) {rad : Fin d → ℝ} (hrad : ∀ i, 0 ≤ rad i)
    (c : (Fin d → ℕ) → ℂ) : 0 ≤ taylorJetL2NormSq d K rad c :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hrad i) _)

/-- **Polydisc Wiener Majorant Supremum Bound**: on the closed polydisc `‖z i‖ ≤ rad i`,
`‖weightedJetEval d K c z‖ ≤ taylorJetSupBound d K rad c`. -/
theorem norm_weightedJetEval_le_supBound (d K : ℕ) {rad : Fin d → ℝ} {z : Fin d → ℂ}
    (hz : InClosedPolydisc rad z) (c : (Fin d → ℕ) → ℂ) :
    ‖weightedJetEval d K c z‖ ≤ taylorJetSupBound d K rad c := by
  rw [weightedJetEval_def, taylorJetSupBound_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact prod_le_prod_nonneg (fun i _ ↦ norm_nonneg _) fun i _ ↦ by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hz i) (α i)

/-- Diagonal Szegő reproducing kernel `∏_i rad(i)^2 / (rad(i)^2 - ρ(i)^2)` on concentric
polydiscs. -/
@[expose] def polydiscSzegoDiag {d : ℕ} (rad ρ : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, rad i ^ 2 / (rad i ^ 2 - ρ i ^ 2)

/-- Definitional unfolding of `polydiscSzegoDiag`. -/
theorem polydiscSzegoDiag_def {d : ℕ} (rad ρ : Fin d → ℝ) :
    polydiscSzegoDiag rad ρ = ∏ i : Fin d, rad i ^ 2 / (rad i ^ 2 - ρ i ^ 2) :=
  rfl

private theorem sum_range_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ n ∈ Finset.range K, q ^ n ≤ 1 / (1 - q) := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom : (1 - q) * ∑ n ∈ Finset.range K, q ^ n = 1 - q ^ K := by
    induction K with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hqK : 0 ≤ q ^ K := pow_nonneg hq0 K
  rw [le_div_iff₀ h1mq, mul_comm]
  linarith

/-- **Concentric Polydisc Szegő $L^2$-to-Majorant Bound**: for `0 ≤ ρ i < rad i`,
`(taylorJetSupBound d K ρ c)^2 ≤ polydiscSzegoDiag rad ρ * taylorJetL2NormSq d K rad c`. -/
theorem taylorJetSupBound_sq_le_szego_mul_l2 (d K : ℕ) {rad ρ : Fin d → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρlt : ∀ i, ρ i < rad i) (c : (Fin d → ℕ) → ℂ) :
    taylorJetSupBound d K ρ c ^ 2 ≤
      polydiscSzegoDiag rad ρ * taylorJetL2NormSq d K rad c := by
  have hrad_pos : ∀ i : Fin d, 0 < rad i := fun i ↦ lt_of_le_of_lt (hρ0 i) (hρlt i)
  have hsplit : taylorJetSupBound d K ρ c =
      ∑ α ∈ ballMultiIndices d K,
        (∏ i : Fin d, (ρ i / rad i) ^ α i) * (‖c α‖ * ∏ i : Fin d, rad i ^ α i) := by
    rw [taylorJetSupBound_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hprod : (∏ i : Fin d, (ρ i / rad i) ^ α i) * (∏ i : Fin d, rad i ^ α i) =
        ∏ i : Fin d, ρ i ^ α i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (hrad_pos i).ne')]
    calc ‖c α‖ * ∏ i : Fin d, ρ i ^ α i
        = ‖c α‖ * ((∏ i : Fin d, (ρ i / rad i) ^ α i) * ∏ i : Fin d, rad i ^ α i) := by rw [hprod]
      _ = (∏ i : Fin d, (ρ i / rad i) ^ α i) * (‖c α‖ * ∏ i : Fin d, rad i ^ α i) := by ring
  have hcs := finset_sum_mul_sq_le_sq_mul_sq (ballMultiIndices d K)
    (fun α ↦ ∏ i : Fin d, (ρ i / rad i) ^ α i)
    (fun α ↦ ‖c α‖ * ∏ i : Fin d, rad i ^ α i)
  have hr : ∑ α ∈ ballMultiIndices d K, (‖c α‖ * ∏ i : Fin d, rad i ^ α i) ^ 2 =
      taylorJetL2NormSq d K rad c := by
    rw [taylorJetL2NormSq_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]
  have hl : ∑ α ∈ ballMultiIndices d K, (∏ i : Fin d, (ρ i / rad i) ^ α i) ^ 2 ≤
      polydiscSzegoDiag rad ρ := by
    have hterm : ∀ α : Fin d → ℕ, (∏ i : Fin d, (ρ i / rad i) ^ α i) ^ 2 =
        ∏ i : Fin d, (ρ i ^ 2 / rad i ^ 2) ^ α i := fun α ↦ by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← pow_mul, mul_comm (α i) 2, pow_mul, div_pow]
    have hsub : ∑ α ∈ ballMultiIndices d K, (∏ i : Fin d, (ρ i / rad i) ^ α i) ^ 2 ≤
        ∑ α ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range K),
          ∏ i : Fin d, (ρ i ^ 2 / rad i ^ 2) ^ α i :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _).trans (le_of_eq (Finset.sum_congr rfl fun α _ ↦ hterm α))
    refine hsub.trans ?_
    rw [sum_piFinset_range_prod d K (fun i n ↦ (ρ i ^ 2 / rad i ^ 2) ^ n), polydiscSzegoDiag_def]
    refine prod_le_prod_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hq1 : ρ i ^ 2 / rad i ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos (hrad_pos i))).mpr (pow_lt_pow_left₀ (hρlt i) (hρ0 i) two_ne_zero)
    have h1d := sum_range_geom_le (by positivity) hq1 K
    have hden : rad i ^ 2 - ρ i ^ 2 ≠ 0 := by
      nlinarith [pow_lt_pow_left₀ (hρlt i) (hρ0 i) two_ne_zero]
    have heq : 1 / (1 - ρ i ^ 2 / rad i ^ 2) = rad i ^ 2 / (rad i ^ 2 - ρ i ^ 2) := by
      field_simp [(hrad_pos i).ne', hden]
    linarith
  rw [hsplit]
  rw [hr] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hl
    (taylorJetL2NormSq_nonneg d K (fun i ↦ (hrad_pos i).le) c))

/-- **Szegő Reproducing-Kernel Pointwise Bound on the Open Polydisc**: for every `z` with
`‖z i‖ < rad i`, `‖weightedJetEval d K c z‖^2 ≤ polydiscSzegoDiag rad (‖z ·‖) * taylorJetL2NormSq`.
-/
theorem norm_weightedJetEval_sq_le_szego (d K : ℕ) {rad : Fin d → ℝ} {z : Fin d → ℂ}
    (hz : InPolydisc rad z) (c : (Fin d → ℕ) → ℂ) :
    ‖weightedJetEval d K c z‖ ^ 2 ≤
      polydiscSzegoDiag rad (fun i ↦ ‖z i‖) * taylorJetL2NormSq d K rad c := by
  have hsup := norm_weightedJetEval_le_supBound d K (rad := fun i ↦ ‖z i‖) (fun _ ↦ le_rfl) c
  exact (pow_le_pow_left₀ (norm_nonneg _) hsup 2).trans
    (taylorJetSupBound_sq_le_szego_mul_l2 d K (fun _ ↦ norm_nonneg _) hz c)

/-- Order-`≥ m` Taylor jet remainder `∑_{α ∈ J^(<K), m ≤ |α|} c(α) z^α` on `ℂ^d`. -/
@[expose] def taylorJetTail (d m K : ℕ) (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ α ∈ (ballMultiIndices d K).filter (fun α ↦ m ≤ ∑ i : Fin d, α i),
    c α * ∏ i : Fin d, z i ^ α i

/-- Definitional unfolding of `taylorJetTail`. -/
theorem taylorJetTail_def (d m K : ℕ) (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) :
    taylorJetTail d m K c z =
      ∑ α ∈ (ballMultiIndices d K).filter (fun α ↦ m ≤ ∑ i : Fin d, α i),
        c α * ∏ i : Fin d, z i ^ α i :=
  rfl

/-- **Order-`m` Schwarz / Taylor Tail Contraction on Concentric Polydiscs**: whenever
`0 ≤ θ ≤ 1`, `0 ≤ rad i`, and `‖z i‖ ≤ θ * rad i`, the order-`≥ m` Taylor remainder obeys
`‖taylorJetTail d m K c z‖ ≤ θ^m * taylorJetSupBound d K rad c`. -/
theorem norm_taylorJetTail_le (d m K : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {rad : Fin d → ℝ} (hrad : ∀ i, 0 ≤ rad i) {z : Fin d → ℂ}
    (hz : InClosedPolydisc (fun i ↦ θ * rad i) z) (c : (Fin d → ℕ) → ℂ) :
    ‖taylorJetTail d m K c z‖ ≤ θ ^ m * taylorJetSupBound d K rad c := by
  rw [taylorJetTail_def, taylorJetSupBound_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ α ∈ (ballMultiIndices d K).filter (fun α ↦ m ≤ ∑ i : Fin d, α i),
      ‖c α * ∏ i : Fin d, z i ^ α i‖ ≤ θ ^ m * (‖c α‖ * ∏ i : Fin d, rad i ^ α i) := by
    intro α hα
    have hdeg : m ≤ ∑ i : Fin d, α i := (Finset.mem_filter.mp hα).2
    rw [norm_mul, norm_prod]
    have hprod_le : ∏ i : Fin d, ‖z i ^ α i‖ ≤
        θ ^ (∑ i : Fin d, α i) * ∏ i : Fin d, rad i ^ α i := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact prod_le_prod_nonneg (fun i _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hz i) (α i)
    have hpow_le : θ ^ (∑ i : Fin d, α i) ≤ θ ^ m := pow_le_pow_of_le_one hθ0 hθ1 hdeg
    have hr_nn : 0 ≤ ∏ i : Fin d, rad i ^ α i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hrad i) _
    calc ‖c α‖ * ∏ i : Fin d, ‖z i ^ α i‖
        ≤ ‖c α‖ * (θ ^ (∑ i : Fin d, α i) * ∏ i : Fin d, rad i ^ α i) :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ ≤ ‖c α‖ * (θ ^ m * ∏ i : Fin d, rad i ^ α i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hr_nn) (norm_nonneg _)
      _ = θ ^ m * (‖c α‖ * ∏ i : Fin d, rad i ^ α i) := by ring
  exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun α _ _ ↦
      mul_nonneg (pow_nonneg hθ0 m)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hrad i) _)))

private theorem integral_cexp_int_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, mul_one, Complex.real_smul]
    push_cast; rfl
  · simp only [hk, ↓reduceIte]
    have hki_ne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) / ((k : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)))
          (Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) * ((k : ℂ) * Complex.I)) θ := by
        simpa [mul_one] using
          ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((k : ℂ) * Complex.I)).cexp
      have hdiv := hexp.div_const ((k : ℂ) * Complex.I)
      rwa [mul_div_cancel_right₀ _ hki_ne] at hdiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    have h2pi : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    dsimp only [F]; rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- **Exact 1D Cauchy Integral Coefficient Extraction** for a truncated Taylor polynomial
`P(z) = ∑_{j < K} a_j z^j` on the circle `|z| = R` (`R > 0`):
`(2π)⁻¹ ∫_0^{2π} P(R e^{iθ}) e^{-i m θ} dθ = a_m R^m` for `m < K`. -/
theorem cauchy_circle_coeff_extract {K m : ℕ} (hm : m < K) {R : ℝ} (a : ℕ → ℂ) :
    (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j) *
          Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) =
      a m * (R : ℂ) ^ m := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hexpand : ∀ θ : ℝ,
      (∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j) *
          Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) =
        ∑ j ∈ Finset.range K, (a j * (R : ℂ) ^ j) *
          Complex.exp ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := fun θ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← Complex.exp_nat_mul]
    have he : Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
        Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ))) =
        Complex.exp ((((j : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc a j * ((R : ℂ) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ)))) *
          Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ)))
        = (a j * (R : ℂ) ^ j) * (Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ)))) := by ring
      _ = _ := by rw [he]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)]
  simp_rw [intervalIntegral.integral_const_mul, integral_cexp_int_I]
  rw [Finset.sum_eq_single m]
  · simp only [sub_self, ↓reduceIte]
    rw [mul_comm (a m * (R : ℂ) ^ m) _, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
  · intro j _ hjm
    simp only [show (j : ℤ) - (m : ℤ) ≠ 0 by omega, ↓reduceIte, mul_zero]
  · intro hnm
    exact absurd (Finset.mem_range.mpr hm) hnm

/-- **Analytic Cauchy Coefficient & `m`-th Derivative Inequality on the Circle `|z| = R`**:
whenever `‖∑_{j < K} a_j (R e^{iθ})^j‖ ≤ M` for all `θ ∈ [0, 2π]` (`R > 0`, `m < K`),
`‖a m‖ * R^m ≤ M` and `‖(m! : ℂ) * a m‖ ≤ m! * M / R^m`. -/
theorem cauchy_coeff_bound_of_circle_sup {K m : ℕ} (hm : m < K) {R M : ℝ} (hR : 0 < R)
    (a : ℕ → ℂ)
    (hM : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ‖∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j‖ ≤ M) :
    ‖a m‖ * R ^ m ≤ M ∧ ‖((m.factorial : ℂ) * a m)‖ ≤ (m.factorial : ℝ) * M / R ^ m := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hnorm_eq : ‖a m‖ * R ^ m =
      (2 * Real.pi)⁻¹ *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j) *
            Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ)))‖ := by
    have he := congrArg norm (cauchy_circle_coeff_extract hm (R := R) a)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_inv,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le] at he
    exact he.symm
  have hint_le :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j) *
            Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ)))‖ ≤ M * (2 * Real.pi) := by
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖(∑ j ∈ Finset.range K, a j * ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j) *
            Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ)))‖ ≤ M := fun θ hθ ↦ by
      rw [norm_mul]
      have hunit : ‖Complex.exp (-((m : ℂ) * Complex.I * (θ : ℂ)))‖ = 1 := by
        rw [show -((m : ℂ) * Complex.I * (θ : ℂ)) = ((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [hunit, mul_one]
      exact hM θ (Set.uIoc_subset_uIcc hθ)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rwa [sub_zero, abs_of_pos h2pi_pos] at hle
  have h1 : ‖a m‖ * R ^ m ≤ M := by
    rw [hnorm_eq]
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)
      _ = M := by field_simp [h2pi_pos.ne']
  refine ⟨h1, ?_⟩
  rw [norm_mul, Complex.norm_natCast, le_div_iff₀ (pow_pos hR m), mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

end WeightedTaylorJets

/-! ### Section 3: Curvature-Radius Comparison Inequalities and Stirling Bridge -/

section CurvatureRadiusComparison

/-- Unit-ball hyperbolic Bergman logarithmic potential `1 - log(1 - ‖z‖^2)` on `B_d`, extending
`BergmanCauchyPair.bergmanLogWeight` from the unit disc `d = 1` to `B_d`. -/
@[expose] def ballBergmanPotential {d : ℕ} (z : Fin d → ℂ) : ℝ :=
  1 - Real.log (1 - ballNormSq z)

/-- Definitional unfolding of `ballBergmanPotential`. -/
theorem ballBergmanPotential_def {d : ℕ} (z : Fin d → ℂ) :
    ballBergmanPotential z = 1 - Real.log (1 - ballNormSq z) :=
  rfl

/-- Origin normalization `ballBergmanPotential 0 = 1`. -/
@[scoped simp]
theorem ballBergmanPotential_zero (d : ℕ) : ballBergmanPotential (0 : Fin d → ℂ) = 1 := by
  rw [ballBergmanPotential_def, ballNormSq_zero, sub_zero, Real.log_one, sub_zero]

/-- Positivity lower bound `1 ≤ ballBergmanPotential z` on `B_d`. -/
theorem one_le_ballBergmanPotential {d : ℕ} {z : Fin d → ℂ} (hz : InUnitBall z) :
    1 ≤ ballBergmanPotential z := by
  rw [ballBergmanPotential_def]
  have hlog : Real.log (1 - ballNormSq z) ≤ 0 :=
    Real.log_nonpos (one_sub_ballNormSq_pos hz).le (by linarith [ballNormSq_nonneg z])
  linarith

/-- **Coordinate Curvature Dominance**: for every `z ∈ B_d` and every coordinate `i : Fin d`,
the 1D Bergman weight `bergmanLogWeight ‖z i‖` is bounded above by `ballBergmanPotential z`. -/
theorem bergmanLogWeight_le_ballBergmanPotential {d : ℕ} {z : Fin d → ℂ} (hz : InUnitBall z)
    (i : Fin d) : bergmanLogWeight ‖z i‖ ≤ ballBergmanPotential z := by
  rw [bergmanLogWeight_def, ballBergmanPotential_def]
  have hle : 1 - ballNormSq z ≤ 1 - ‖z i‖ ^ 2 := by linarith [norm_sq_le_ballNormSq z i]
  linarith [Real.log_le_log (one_sub_ballNormSq_pos hz) hle]

/-- **Exact `U(d, 1)` Pluripotential Transformation Law**: for every `g ∈ U(d, 1)` and `z ∈ B_d`,
`ballBergmanPotential (g · z) = ballBergmanPotential z + 2 * log ‖j(g, z)‖`. -/
theorem ballBergmanPotential_unitaryBallAct {d : ℕ}
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsUnitarySig d g)
    {z : Fin d → ℂ} (hz : InUnitBall z) :
    ballBergmanPotential (unitaryBallAct g z) =
      ballBergmanPotential z + 2 * Real.log ‖unitaryAutomorphyFactor g z‖ := by
  have hj_pos : 0 < ‖unitaryAutomorphyFactor g z‖ :=
    norm_pos_iff.mpr (unitaryAutomorphyFactor_ne_zero hg hz)
  rw [ballBergmanPotential_def, ballBergmanPotential_def, one_sub_ballNormSq_unitaryBallAct hg hz,
    Real.log_div (one_sub_ballNormSq_pos hz).ne' (pow_ne_zero 2 hj_pos.ne'), Real.log_pow]
  norm_num
  ring

/-- **Polydisc-to-Ball Curvature-Radius Comparison**: if `rad : Fin d → ℝ` satisfies
`∑ i, rad i ^ 2 ≤ ρ^2 < 1` (`0 ≤ ρ < 1`) and `‖z i‖ ≤ rad i`, then `z ∈ B_d` and
`bergmanLogWeight ‖z i‖ ≤ ballBergmanPotential z ≤ bergmanLogWeight ρ`. -/
theorem polydisc_to_ball_curvature_comparison {d : ℕ} {rad : Fin d → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ ρ ^ 2)
    {z : Fin d → ℂ} (hz : InClosedPolydisc rad z) :
    InUnitBall z ∧
      (∀ i : Fin d, bergmanLogWeight ‖z i‖ ≤ ballBergmanPotential z) ∧
      ballBergmanPotential z ≤ bergmanLogWeight ρ := by
  have hnorm_le : ballNormSq z ≤ ρ ^ 2 := by
    refine le_trans ?_ hrad_sum
    rw [ballNormSq_def]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hz i) 2
  have hρsq : ρ ^ 2 < 1 := by nlinarith
  have hball : InUnitBall z := lt_of_le_of_lt hnorm_le hρsq
  refine ⟨hball, fun i ↦ bergmanLogWeight_le_ballBergmanPotential hball i, ?_⟩
  rw [ballBergmanPotential_def, bergmanLogWeight_def]
  have h1mρ : 0 < 1 - ρ ^ 2 := by linarith
  linarith [Real.log_le_log h1mρ (by linarith : 1 - ρ ^ 2 ≤ 1 - ballNormSq z)]

/-- Single-variable Cauchy–Bergman radial envelope `(1 + K * u) * (1 - log u)` for derivation
weight `K ≥ 0` and boundary distance `u = 1 - r^2 ∈ (0, 1]`. -/
@[expose] def radialCauchyEnvelope (K u : ℝ) : ℝ :=
  (1 + K * u) * (1 - Real.log u)

/-- Definitional unfolding of `radialCauchyEnvelope`. -/
theorem radialCauchyEnvelope_def (K u : ℝ) :
    radialCauchyEnvelope K u = (1 + K * u) * (1 - Real.log u) :=
  rfl

/-- **Sharp Single-Variable Curvature-Radius Lower Bound**: for `0 ≤ K` and `u ∈ (0, 1]`,
`1 + log(1 + K) ≤ radialCauchyEnvelope K u`. -/
theorem one_add_log_le_radialCauchyEnvelope {K u : ℝ} (hK : 0 ≤ K) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 + Real.log (1 + K) ≤ radialCauchyEnvelope K u := by
  rw [radialCauchyEnvelope_def]
  have h1K : 0 < 1 + K := by linarith
  have h1Ku : 0 < 1 + K * u := by nlinarith
  have hquot : 1 + K ≤ (1 + K * u) / u := by rw [le_div_iff₀ hu0]; nlinarith
  have hlog_q : Real.log (1 + K) ≤ Real.log (1 + K * u) - Real.log u := by
    have h := Real.log_le_log h1K hquot
    rwa [Real.log_div h1Ku.ne' hu0.ne'] at h
  have hlog_u : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hlog_lin : Real.log (1 + K * u) ≤ K * u := by
    linarith [Real.log_le_sub_one_of_pos h1Ku]
  have hprod : 0 ≤ (K * u) * (-Real.log u) := mul_nonneg (mul_nonneg hK hu0.le) (by linarith)
  nlinarith

/-- **Ball-Embedded Polydisc Rate-to-Curvature Comparison** (bridging `BergmanCauchyPair` and
`HarmonicStirlingRem`): if `rad : Fin d → ℝ` (`1 ≤ d`, `0 ≤ rad i`) embeds into the ball of radius
`ρ < 1` (`∑ i, rad i ^ 2 ≤ ρ^2`), then for `1 ≤ R_ten ≤ K_ord` and cutoffs `1 ≤ ν i ≤ ν_max`:
1. `(1 + log K_ord) / R_ten ≤ polydiscRegularizedRate univ R_ten K_ord ν rad ≤
   ((ν_max + K_ord) / R_ten) * bergmanLogWeight ρ`;
2. on `ρ^2 ≤ 3 / 4`, the tensor-normalized Stirling remainder satisfies
   `(log(K_ord!) - (K_ord log K_ord - K_ord)) / R_ten ≤
    8 * polydiscRegularizedRate univ R_ten K_ord ν rad * (1 + log(1 + K_ord / R_ten))`. -/
theorem ball_polydisc_rate_and_stirling_comparison {d : ℕ} (hd : 1 ≤ d)
    {R_ten K_ord ν_max : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : Fin d → ℕ} (hν_lo : ∀ i, 1 ≤ ν i) (hν_hi : ∀ i, ν i ≤ ν_max)
    {rad : Fin d → ℝ} {ρ : ℝ} (hrad_nn : ∀ i, 0 ≤ rad i) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrad_sum : ∑ i : Fin d, rad i ^ 2 ≤ ρ ^ 2) :
    (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤
        polydiscRegularizedRate (Finset.univ : Finset (Fin d)) R_ten K_ord ν rad ∧
      polydiscRegularizedRate (Finset.univ : Finset (Fin d)) R_ten K_ord ν rad ≤
        (((ν_max : ℝ) / (R_ten : ℝ)) + (K_ord : ℝ) / (R_ten : ℝ)) * bergmanLogWeight ρ ∧
      (ρ ^ 2 ≤ 3 / 4 →
        (Real.log (K_ord.factorial : ℝ) -
            ((K_ord : ℝ) * Real.log (K_ord : ℝ) - (K_ord : ℝ))) / (R_ten : ℝ) ≤
          8 * polydiscRegularizedRate (Finset.univ : Finset (Fin d)) R_ten K_ord ν rad *
            (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)))) := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hK1 : 1 ≤ K_ord := hR.trans hRK
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrad_le_ρ : ∀ i : Fin d, rad i ≤ ρ := fun i ↦ by
    have hsq : rad i ^ 2 ≤ ρ ^ 2 :=
      (Finset.single_le_sum (f := fun j : Fin d ↦ rad j ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans hrad_sum
    have habs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (hrad_nn i), Real.sqrt_sq hρ0] at habs
  have hrad_lt1 : ∀ i : Fin d, 0 ≤ rad i ∧ rad i < 1 :=
    fun i ↦ ⟨hrad_nn i, lt_of_le_of_lt (hrad_le_ρ i) hρ1⟩
  have hbw_le : ∀ i : Fin d, bergmanLogWeight (rad i) ≤ bergmanLogWeight ρ := fun i ↦ by
    rw [bergmanLogWeight_def, bergmanLogWeight_def]
    have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
    have h2 : 1 - ρ ^ 2 ≤ 1 - rad i ^ 2 := by nlinarith [hrad_le_ρ i, hrad_nn i]
    linarith [Real.log_le_log h1 h2]
  have hrate_eq : polydiscRegularizedRate (Finset.univ : Finset (Fin d)) R_ten K_ord ν rad =
      (d : ℝ)⁻¹ * ∑ i : Fin d,
        (((ν i : ℝ) / (R_ten : ℝ)) + (1 - rad i ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogWeight (rad i) := by
    change ((Finset.univ : Finset (Fin d)).card : ℝ)⁻¹ * ∑ i : Fin d,
      (((ν i : ℝ) / (R_ten : ℝ)) + (1 - rad i ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogWeight (rad i) = _
    rw [Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrate_eq]
    have hsum : ∑ _i : Fin d, (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤
        ∑ i : Fin d, (((ν i : ℝ) / (R_ten : ℝ)) +
            (1 - rad i ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) * bergmanLogWeight (rad i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hr0, hr1⟩ := hrad_lt1 i
      have hsc : 1 + Real.log (K_ord : ℝ) ≤
          (1 + (1 - rad i ^ 2) * (K_ord : ℝ)) * bergmanLogWeight (rad i) :=
        one_add_log_le_mul_bergmanLogPotential (rad i) (K_ord : ℝ) hr0 hr1 (Nat.one_le_cast.mpr hK1)
      have hbw_nn : 0 ≤ bergmanLogWeight (rad i) := by linarith [one_le_bergmanLogWeight hr0 hr1]
      have hν1 : (1 : ℝ) / (R_ten : ℝ) ≤ (ν i : ℝ) / (R_ten : ℝ) :=
        div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (hν_lo i)) hR_pos.le
      have hcoef : (1 + (1 - rad i ^ 2) * (K_ord : ℝ)) / (R_ten : ℝ) ≤
          (ν i : ℝ) / (R_ten : ℝ) + (1 - rad i ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ)) := by
        rw [add_div, mul_div_assoc]; linarith
      calc (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ)
          ≤ ((1 + (1 - rad i ^ 2) * (K_ord : ℝ)) / (R_ten : ℝ)) * bergmanLogWeight (rad i) := by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsc hR_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hbw_nn
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
    rwa [inv_mul_cancel_left₀ hd_pos.ne'] at hm
  · rw [hrate_eq]
    have hsum : ∑ i : Fin d, (((ν i : ℝ) / (R_ten : ℝ)) +
            (1 - rad i ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) * bergmanLogWeight (rad i) ≤
        ∑ _i : Fin d, (((ν_max : ℝ) / (R_ten : ℝ)) + (K_ord : ℝ) / (R_ten : ℝ)) *
          bergmanLogWeight ρ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hbw_nn : 0 ≤ bergmanLogWeight (rad i) := by
        linarith [one_le_bergmanLogWeight (hrad_lt1 i).1 (hrad_lt1 i).2]
      have hνm : (ν i : ℝ) / (R_ten : ℝ) ≤ (ν_max : ℝ) / (R_ten : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hν_hi i)) hR_pos.le
      have hKnn : 0 ≤ (K_ord : ℝ) / (R_ten : ℝ) := by positivity
      exact mul_le_mul (by nlinarith [sq_nonneg (rad i)]) (hbw_le i) hbw_nn (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
    rwa [inv_mul_cancel_left₀ hd_pos.ne'] at hm
  · intro hρ34
    have hA1 : (1 : ℝ) ≤ (K_ord : ℝ) / (R_ten : ℝ) :=
      (one_le_div hR_pos).mpr (Nat.cast_le.mpr hRK)
    have hq : (1 / 4 : ℝ) ≤
        polydiscRegularizedRate (Finset.univ : Finset (Fin d)) R_ten K_ord ν rad := by
      rw [hrate_eq]
      have hsum : ∑ _i : Fin d, (1 / 4 : ℝ) ≤
          ∑ i : Fin d, (((ν i : ℝ) / (R_ten : ℝ)) +
              (1 - rad i ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) * bergmanLogWeight (rad i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbw1 : 1 ≤ bergmanLogWeight (rad i) :=
          one_le_bergmanLogWeight (hrad_lt1 i).1 (hrad_lt1 i).2
        have hrsq : rad i ^ 2 ≤ 3 / 4 := by nlinarith [hrad_le_ρ i, hrad_nn i]
        have hνnn : 0 ≤ (ν i : ℝ) / (R_ten : ℝ) := by positivity
        have hcoef : (1 / 4 : ℝ) ≤ (ν i : ℝ) / (R_ten : ℝ) +
            (1 - rad i ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ)) := by nlinarith
        nlinarith
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hd_pos.le)
      rwa [inv_mul_cancel_left₀ hd_pos.ne'] at hm
    have hfac := div_le_div_of_nonneg_right (factorial_log_le hK1) hR_pos.le
    have hscale := log_ord_scale hR K_ord
    have hlog_nn : 0 ≤ 1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := by
      have hnn : 0 ≤ Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) :=
        Real.log_nonneg (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) K_ord) hR_pos.le])
      linarith
    have hmul : 2 * (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) ≤
        8 * polydiscRegularizedRate (Finset.univ : Finset (Fin d)) R_ten K_ord ν rad *
          (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    linarith [show 2 * (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) =
      2 * ((1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ)) by ring]

end CurvatureRadiusComparison

/-! ### Section 4: Closed `0`-Binder Concrete Non-Vacuity Realization -/

section ConcreteWitness

/-- Closed `0`-binder realization of `UnitaryBallPolydisc` on the complex `2`-ball `B_2`:
verifies isotropic maximal-polydisc boundary sharpness (`r = 1/√2`), polydisc embedding at radius
`1/2` into `B_2`, `U(2, 1)` automorphy invariance, order-`2` Taylor tail contraction at `θ = 1/2`,
and the compact-polydisc Stirling-curvature comparison at `(R_ten, K_ord) = (2, 4)`. -/
theorem unitaryBallPolydisc_ground_realization :
    ballNormSq (fun _ : Fin 2 ↦ ((1 / Real.sqrt (2 : ℝ) : ℝ) : ℂ)) = 1 ∧
      InUnitBall (polydiscEmbedOrigin (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 2)) ∧
      ballBergmanPotential (unitaryBallAct (1 : Matrix (Fin 3) (Fin 3) ℂ) 0) = 1 ∧
      ‖taylorJetTail 2 2 3 (fun _ ↦ 1) (fun _ ↦ 1 / 4)‖ ≤
        (1 / 2 : ℝ) ^ 2 * taylorJetSupBound 2 3 (fun _ ↦ 1 / 2) (fun _ ↦ 1) ∧
      (Real.log ((4 : ℕ).factorial : ℝ) - ((4 : ℝ) * Real.log (4 : ℝ) - (4 : ℝ))) / (2 : ℝ) ≤
        8 * polydiscRegularizedRate (Finset.univ : Finset (Fin 2)) 2 4
            (fun _ ↦ 1) (fun _ ↦ 1 / 2) * (1 + Real.log (1 + (4 : ℝ) / (2 : ℝ))) := by
  have hsharp := (isotropicPolydisc_mem_unitBall_and_sharp (d := 2) (by decide)).2
  have hembed : InUnitBall (polydiscEmbedOrigin (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 2)) :=
    (polydiscEmbedOrigin_mem_unitBall (d := 2) (by decide) (fun _ ↦ by norm_num)
      (by rw [Fin.sum_univ_two]; norm_num) (fun _ ↦ by norm_num)).1
  have hpot : ballBergmanPotential (unitaryBallAct (1 : Matrix (Fin 3) (Fin 3) ℂ) 0) = 1 := by
    rw [unitaryBallAct_one, ballBergmanPotential_zero]
  have htail := norm_taylorJetTail_le 2 2 3 (θ := 1 / 2) (by norm_num) (by norm_num)
    (rad := fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)
    (z := fun _ ↦ 1 / 4) (fun _ ↦ by norm_num) (fun _ ↦ 1)
  have hst := (ball_polydisc_rate_and_stirling_comparison (d := 2) (by decide)
    (R_ten := 2) (K_ord := 4) (ν_max := 1) (by decide) (by decide)
    (ν := fun _ ↦ 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (rad := fun _ ↦ 1 / 2) (ρ := 1 / Real.sqrt 2)
    (fun _ ↦ by norm_num) (by positivity)
    (by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      have hsq : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      exact hsq)
    (by
      simp only [Fin.sum_univ_two, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num)).2.2
    (by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num)
  exact ⟨hsharp, hembed, hpot, htail, hst⟩

end ConcreteWitness

end PaperLib.UnitaryBallPolydisc
