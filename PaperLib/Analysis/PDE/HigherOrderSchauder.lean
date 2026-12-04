module

public import PaperLib.Analysis.PDE.Schauder.DifferenceQuotient
public import PaperLib.Analysis.PDE.Schauder.LowerOrderOperator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Higher-Order Interior Schauder Regularity

This module establishes higher-order interior Schauder regularity (`C^{2,α} → C^{k+2,α} → C^∞`,
Gilbarg–Trudinger Theorem 6.17) and quantitative interior Schauder estimates on concentric balls
for linear second-order elliptic PDEs in non-divergence form (`TauCeti.PDE.nonDivergenceOp`) on
`EuclideanSpace ℝ (Fin (n + 1))`, proved solely under standard Lean axioms.

## Main declarations

* `PDE.Schauder.locallyContDiffHolderOn_three_of_elliptic`: one-step `C^{2,α} → C^{3,α}`
  Schauder bootstrap via difference quotients.
* `PDE.Schauder.locallyContDiffHolderOn_add_two_of_elliptic`: inductive `C^{k+2,α}` interior
  regularity.
* `PDE.Schauder.contDiffOn_infty_of_elliptic`: `C^∞` interior regularity.
* `PDE.Schauder.exists_higherOrder_schauder_closedBall_estimate`: quantitative `C^{k+2,α}`
  interior estimate on concentric balls.
* `PDE.Schauder.concrete_quadratic_elliptic_witness`: non-degenerate concrete witness on the unit
  ball.
-/

public section

noncomputable section

open Metric Set Filter Topology
open scoped NNReal ContDiff

namespace PDE.Schauder

open TauCeti.PDE

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### One-Step `C^{2,α} → C^{3,α}` Bootstrap -/

section StepThree

private lemma holderOnWith_of_convex_fderiv_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {s : Set E} (hs : Convex ℝ s) {α : ℝ≥0} (hα : α ≤ 1)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z) {M₀ M₁ : ℝ≥0}
    (hM₀ : ∀ z ∈ s, ‖g z‖ ≤ M₀) (hM₁ : ∀ z ∈ s, ‖fderiv ℝ g z‖ ≤ M₁) :
    HolderOnWith (M₁ + 2 * M₀) α g s :=
  (HolderOnWith.of_le_of_dist_le (δ := 1) (β := 1) (K := M₁) (D := 2 * M₀)
    (fun _ hy _ hw _ => by
      rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
      exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hg z hz).hasFDerivAt.hasFDerivWithinAt) hM₁ hw hy)
    (fun y hy w hw => by
      push_cast; rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hM₀ y hy, hM₀ w hw])) hα one_pos).mono_const
    (by simp)

private lemma holderOnWith_shift {E F : Type*} [NormedAddCommGroup E] [SeminormedAddCommGroup F]
    {g : E → F} {H α : ℝ≥0} {s t : Set E} {v : E} (hg : HolderOnWith H α g t)
    (hst : ∀ y ∈ s, y + v ∈ t) : HolderOnWith H α (fun y => g (y + v)) s :=
  .of_dist_le fun x hx y hy => by simpa only [dist_add_right] using hg.dist_le (hst x hx) (hst y hy)

private lemma holderOnWith_sum {ι X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]
    {s : Finset ι} {C : ι → ℝ≥0} {α : ℝ≥0} {f : ι → X → Y} {U : Set X}
    (hf : ∀ i ∈ s, HolderOnWith (C i) α (f i) U) :
    HolderOnWith (∑ i ∈ s, C i) α (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_dist_le fun _ _ _ _ => by simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact ((hf a (Finset.mem_insert_self a s)).add (ih fun i hi =>
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ => by simp [Finset.sum_insert ha]

private lemma uniformlyEllipticOn_ball_of_continuousOn {n : ℕ} {Ω : Set (Euc (n + 1))}
    (hΩ : IsOpen Ω) {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ha_cont : ∀ i j, ContinuousOn (fun y => a y i j) Ω)
    (ha_ell : ∀ x ∈ Ω, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : Euc (n + 1), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    {x : Euc (n + 1)} (hx : x ∈ Ω) : ∃ r > 0, ∃ lam Lam : ℝ, ball x (2 * r) ⊆ Ω ∧
      UniformlyEllipticOn (ball x (2 * r)) a lam Lam := by
  obtain ⟨lam₀, hlam₀, hlow⟩ := ha_ell x hx
  let N : ℝ := (n + 1) * (n + 1)
  have hcont (i j : Fin (n + 1)) :
      ∃ δ > 0, ∀ {y}, dist y x < δ → |a y i j - a x i j| < lam₀ / (2 * N) :=
    let ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 ((ha_cont i j).continuousAt (hΩ.mem_nhds hx))
      (lam₀ / (2 * N)) (by positivity)
    ⟨δ, hδ, fun hy => by simpa only [Real.dist_eq] using h hy⟩
  choose δij hδij_pos hδij using hcont
  obtain ⟨δ₁, hδ₁, hδ₁Ω⟩ := Metric.isOpen_iff.1 hΩ x hx
  set δ₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin (n + 1) × Fin (n + 1) => δij p.1 p.2)
  set r : ℝ := min δ₁ δ₂ / 4
  have hδ₂ : 0 < δ₂ := (Finset.lt_inf'_iff _).2 fun p _ => hδij_pos p.1 p.2
  have hdiff_bd {y} (hy : y ∈ ball x (2 * r)) : ‖matrixBilinearForm (a y - a x)‖ ≤ lam₀ / 2 := by
    have hdy : dist y x < δ₂ :=
      (mem_ball.1 hy).trans_le (by dsimp [r]; linarith [min_le_right δ₁ δ₂])
    refine (norm_matrixBilinearForm_le_sum_abs (a y - a x)).trans <|
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hδij i j (hdy.trans_le
        (Finset.inf'_le (f := fun p : Fin (n + 1) × Fin (n + 1) => δij p.1 p.2)
          (Finset.mem_univ (i, j))))).le).trans_eq ?_
    dsimp [N]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]; field_simp
  refine ⟨r, by positivity, lam₀ / 2, ‖matrixBilinearForm (a x)‖ + lam₀ / 2,
    (ball_subset_ball (by dsimp [r]; linarith [min_le_left δ₁ δ₂])).trans hδ₁Ω,
    UniformlyEllipticOn.of_bounds (by positivity)
      (by linarith [norm_nonneg (matrixBilinearForm (a x))]) (fun {y} hy ξ => ?_)
      (fun {y} hy η ξ => ?_)⟩
  · have hq : |matrixBilinearForm (a y - a x) ξ ξ| ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      exact ((matrixBilinearForm (a y - a x)).le_opNorm₂ ξ ξ).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdiff_bd hy) (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring)
    have hsub : (a y).toQuadraticForm' ξ - (a x).toQuadraticForm' ξ =
        matrixBilinearForm (a y - a x) ξ ξ := by
      simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', matrixBilinearForm_apply]
    linarith [hlow ξ, (abs_le.1 hq).1]
  · have hnorm : ‖matrixBilinearForm (a y)‖ ≤ ‖matrixBilinearForm (a x)‖ + lam₀ / 2 := by
      rw [show matrixBilinearForm (a y) = matrixBilinearForm (a y - a x) +
          matrixBilinearForm (a x) by rw [matrixBilinearForm_sub]; abel]
      linarith [norm_add_le (matrixBilinearForm (a y - a x)) (matrixBilinearForm (a x)),
        hdiff_bd hy]
    have h1 := (matrixBilinearForm (a y)).le_opNorm₂ η ξ
    rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (norm_nonneg _))

private lemma stepThree_shift_mem {n : ℕ} {x : Euc (n + 1)} {r h : ℝ} (hh0 : 0 < h)
    (hhh0 : h ≤ r / 2) (p : Fin (n + 1)) :
    (∀ y ∈ ball x (2 * r), ∀ τ ∈ Icc (0 : ℝ) 1,
      y + τ • (h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) ∈ closedBall x (4 * r)) ∧
    (∀ y ∈ ball x (2 * r),
      segment ℝ y (y + h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) ⊆ ball x (3 * r)) := by
  let ep : Euc (n + 1) := EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)
  have htri (y : Euc (n + 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
      dist (y + τ • (h • ep)) x ≤ r / 2 + dist y x := by
    refine (dist_triangle _ y x).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hτ.1,
      Real.norm_of_nonneg hh0.le, PiLp.norm_single, norm_one, mul_one]
    linarith [mul_le_of_le_one_left hh0.le hτ.2]
  refine ⟨fun y hy τ hτ => mem_closedBall.2 (by rw [mem_ball] at hy; linarith [htri y hτ]),
    fun y hy z hz => ?_⟩
  rw [segment_eq_image ℝ] at hz
  rcases hz with ⟨τ, hτ, rfl⟩
  dsimp only
  rw [show (1 - τ) • y + τ • (y + h • ep) = y + τ • (h • ep) by module, mem_ball]
  rw [mem_ball] at hy; linarith [htri y hτ]

private abbrev C1Jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α M : ℝ≥0) (g : E → F) (Ω K : Set E) : Prop :=
  ContDiffOn ℝ 1 g Ω ∧ (∀ y ∈ K, ‖g y‖ ≤ M) ∧ (∀ y ∈ K, ‖fderiv ℝ g y‖ ≤ M) ∧
    HolderOnWith M α g K ∧ HolderOnWith M α (fderiv ℝ g) K

private lemma C1Jet.mono_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M M' : ℝ≥0} {g : E → F} {Ω K : Set E}
    (h : C1Jet α M g Ω K) (hM : M ≤ M') : C1Jet α M' g Ω K :=
  ⟨h.1, fun y hy => (h.2.1 y hy).trans (NNReal.coe_le_coe.2 hM),
   fun y hy => (h.2.2.1 y hy).trans (NNReal.coe_le_coe.2 hM),
   h.2.2.2.1.mono_const hM, h.2.2.2.2.mono_const hM⟩

private lemma c1_bounds_of_isCompact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hK : IsCompact K) {g : E → F}
    (hg : LocallyContDiffHolderOn 1 α g Ω) : ∃ M : ℝ≥0, C1Jet α M g Ω K := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hg.1.continuousOn.mono hKΩ)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    ((hg.1.fderiv_of_isOpen hΩ (m := 0) le_rfl).continuousOn.mono hKΩ)
  obtain ⟨H₁, hH₁⟩ := ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hg).2.2 K hKΩ hK
  obtain ⟨H₀, hH₀⟩ := (hg.of_le hα1 (Nat.zero_le 1) hΩ).2 K hKΩ hK
  refine ⟨max (max M₀.toNNReal M₁.toNNReal) (max H₀ H₁), hg.1,
    fun y hy => (hM₀ y hy).trans ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 ((le_max_left _ _).trans (le_max_left _ _)))),
    fun y hy => (hM₁ y hy).trans ((Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.2 ((le_max_right _ _).trans (le_max_left _ _)))),
    (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 hH₀).mono_const
      ((le_max_left _ _).trans (le_max_right _ _)),
    (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 hH₁).mono_const
      ((le_max_right _ _).trans (le_max_right _ _))⟩

private abbrev stepThreeK (n : ℕ) (Mu Hu2 M : ℝ≥0) : ℝ≥0 :=
  M + (((n + 1) * (n + 1) : ℕ) • (‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (M * Hu2 + Mu * M)) +
    ‖ContinuousLinearMap.id ℝ (Euc (n + 1) →L[ℝ] ℝ)‖₊ * (Mu * M + M * (Mu + 2 * Mu)) +
    ‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (M * (Mu + 2 * Mu) + Mu * M))

private lemma stepThree_dq_holder {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α M : ℝ≥0} {Ω : Set (Euc (n + 1))} (hΩ : IsOpen Ω) {x : Euc (n + 1)} {r h : ℝ}
    (hK4 : closedBall x (4 * r) ⊆ Ω) (p : Fin (n + 1)) (hh0 : 0 < h) (hhh0 : h ≤ r / 2)
    {g : Euc (n + 1) → F} (hg : C1Jet α M g Ω (closedBall x (4 * r))) :
    HolderOnWith M α (diffQuotient h (EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) g)
      (ball x (2 * r)) := by
  have hshift := (stepThree_shift_mem (x := x) hh0 hhh0 p).1
  have he1 : ‖EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)‖₊ = 1 := NNReal.eq (by simp)
  simpa only [he1, mul_one] using holderOnWith_diffQuotient hΩ hg.1 hg.2.2.2.2 hK4 hshift

private lemma stepThree_dq_bound {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α M : ℝ≥0} {Ω : Set (Euc (n + 1))} (hΩ : IsOpen Ω) {x : Euc (n + 1)} {r h : ℝ}
    (hK4 : closedBall x (4 * r) ⊆ Ω) (p : Fin (n + 1)) (hh0 : 0 < h) (hhh0 : h ≤ r / 2)
    {g : Euc (n + 1) → F} (hg : C1Jet α M g Ω (closedBall x (4 * r)))
    {y : Euc (n + 1)} (hy : y ∈ ball x (2 * r)) :
    ‖diffQuotient h (EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) g y‖ ≤ M := by
  have hseg3 := (stepThree_shift_mem (x := x) hh0 hhh0 p).2
  have hB3 : ball x (3 * r) ⊆ closedBall x (4 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have he1 : ‖EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)‖ = 1 := by simp
  simpa only [he1, mul_one] using norm_diffQuotient_le
    (fun z hz => (hg.1.contDiffAt (hΩ.mem_nhds (hK4 (hB3 (hseg3 y hy hz))))).differentiableAt
      one_ne_zero) (fun z hz => hg.2.2.1 z (hB3 (hseg3 y hy hz)))

private lemma stepThree_a_term_holder {n : ℕ} {α Mu Hu2 M : ℝ≥0}
    {Ω : Set (Euc (n + 1))} (hΩ : IsOpen Ω) {x : Euc (n + 1)} {r h : ℝ}
    (hK4 : closedBall x (4 * r) ⊆ Ω) (p i j : Fin (n + 1)) (hh0 : 0 < h) (hhh0 : h ≤ r / 2)
    {aij u : Euc (n + 1) → ℝ} (haij : C1Jet α M aij Ω (closedBall x (4 * r)))
    (hMu2 : ∀ y ∈ closedBall x (4 * r), ‖iteratedFDeriv ℝ 2 u y‖ ≤ Mu)
    (hHu2 : HolderOnWith Hu2 α (iteratedFDeriv ℝ 2 u) (closedBall x (4 * r))) :
    let e : Fin (n + 1) → Euc (n + 1) := fun q => EuclideanSpace.single (𝕜 := ℝ) q (1 : ℝ)
    HolderOnWith (‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (M * Hu2 + Mu * M)) α
      (fun y => diffQuotient h (e p) aij y *
        fderiv ℝ (fderiv ℝ u) (y + h • e p) (e i) (e j)) (ball x (2 * r)) := by
  intro e
  have hshift1 {y} (hy : y ∈ ball x (2 * r)) : y + h • e p ∈ closedBall x (4 * r) := by
    simpa only [one_smul] using
      (stepThree_shift_mem (x := x) hh0 hhh0 p).1 y hy 1 (right_mem_Icc.2 zero_le_one)
  have he1 (q : Fin (n + 1)) : ‖e q‖ = 1 := by simp [e]
  have hD2_sh := holderOnWith_shift
    ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2 hHu2) fun _ hy => hshift1 hy
  have hD2_ij : HolderOnWith Hu2 α
      (fun y => fderiv ℝ (fderiv ℝ u) (y + h • e p) (e i) (e j)) (ball x (2 * r)) :=
    HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ => by
      rw [dist_eq_norm, ← sub_apply, ← sub_apply]
      exact ((fderiv ℝ (fderiv ℝ u) (y₁ + h • e p) - fderiv ℝ (fderiv ℝ u)
        (y₂ + h • e p)).le_opNorm₂ (e i) (e j)).trans <| by
          simpa only [he1, mul_one, dist_eq_norm] using hD2_sh.dist_le hy₁ hy₂
  have hD2_bd : ∀ y ∈ ball x (2 * r),
      ‖fderiv ℝ (fderiv ℝ u) (y + h • e p) (e i) (e j)‖ ≤ Mu := fun y hy =>
    ((fderiv ℝ (fderiv ℝ u) (y + h • e p)).le_opNorm₂ (e i) (e j)).trans <| by
      simpa only [he1, mul_one, ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two u,
        LinearIsometryEquiv.norm_map] using hMu2 _ (hshift1 hy)
  simpa only [ContinuousLinearMap.mul_apply'] using
    (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂
      (stepThree_dq_holder hΩ hK4 p hh0 hhh0 haij) hD2_ij
      (fun _ hy => stepThree_dq_bound hΩ hK4 p hh0 hhh0 haij hy) hD2_bd

private lemma stepThree_diffQuotient_rhs_holder {n : ℕ} {α : ℝ≥0} (hα1 : α < 1)
    {Ω : Set (Euc (n + 1))} (hΩ : IsOpen Ω)
    {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : Euc (n + 1) → Euc (n + 1)}
    {c f u : Euc (n + 1) → ℝ} {x : Euc (n + 1)} {r : ℝ} (hK4 : closedBall x (4 * r) ⊆ Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (heq : EqOn (nonDivergenceOp a b c u) f Ω) {Mu Hu2 M : ℝ≥0}
    (hMu : ∀ j ≤ 2, ∀ y ∈ closedBall x (4 * r), ‖iteratedFDeriv ℝ j u y‖ ≤ Mu)
    (hHu2 : HolderOnWith Hu2 α (iteratedFDeriv ℝ 2 u) (closedBall x (4 * r)))
    (ha1 : ∀ i j, C1Jet α M (fun z => a z i j) Ω (closedBall x (4 * r)))
    (hb1 : C1Jet α M b Ω (closedBall x (4 * r))) (hc1 : C1Jet α M c Ω (closedBall x (4 * r)))
    (hf1 : C1Jet α M f Ω (closedBall x (4 * r)))
    {p : Fin (n + 1)} {h : ℝ} (hh0 : 0 < h) (hhh0 : h ≤ r / 2) :
    HolderOnWith (stepThreeK n Mu Hu2 M) α
      (nonDivergenceOp a b c (diffQuotient h (EuclideanSpace.single p 1) u)) (ball x (2 * r)) := by
  let E := Euc (n + 1)
  let e : Fin (n + 1) → E := fun q => EuclideanSpace.single (𝕜 := ℝ) q (1 : ℝ)
  have hshift1 {y} (hy : y ∈ ball x (2 * r)) : y + h • e p ∈ closedBall x (4 * r) := by
    simpa only [one_smul] using
      (stepThree_shift_mem (x := x) hh0 hhh0 p).1 y hy 1 (right_mem_Icc.2 zero_le_one)
  have hB3 : ball x (3 * r) ⊆ closedBall x (4 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hMu0 {y} (hy : y ∈ closedBall x (4 * r)) : ‖u y‖ ≤ Mu := by
    simpa only [norm_iteratedFDeriv_zero] using hMu 0 (by omega) y hy
  have hMu1 {y} (hy : y ∈ closedBall x (4 * r)) : ‖fderiv ℝ u y‖ ≤ Mu := by
    simpa only [norm_iteratedFDeriv_one] using hMu 1 (by omega) y hy
  have hHu0 := holderOnWith_of_convex_fderiv_norm_le (convex_closedBall x (4 * r)) hα1.le
    (fun z hz => (hu.contDiffAt (hΩ.mem_nhds (hK4 hz))).differentiableAt (by norm_num))
    (fun _ hy => hMu0 hy) (fun _ hy => hMu1 hy)
  have hHDu := holderOnWith_of_convex_fderiv_norm_le (convex_closedBall x (4 * r)) hα1.le
    (fun z hz => ((hu.contDiffAt (hΩ.mem_nhds (hK4 hz))).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero) (fun _ hy => hMu1 hy) fun z hz => by
      rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
        LinearIsometryEquiv.norm_map]; exact hMu 2 le_rfl z hz
  have hK_f : HolderOnWith M α (diffQuotient h (e p) (nonDivergenceOp a b c u)) (ball x (2 * r)) :=
    (stepThree_dq_holder hΩ hK4 p hh0 hhh0 hf1).congr fun y hy => by
      have hs : y + h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ) ∈ Ω := hK4 (hshift1 hy)
      have hyΩ : y ∈ Ω := hK4 (hB3 (ball_subset_ball (by linarith) hy))
      dsimp only [e]
      simp only [diffQuotient_apply, heq hs, heq hyΩ]
  have hK_a : HolderOnWith
      (((n + 1) * (n + 1) : ℕ) • (‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (M * Hu2 + Mu * M))) α
      (fun y => ∑ i, ∑ j, diffQuotient h (e p) (fun z => a z i j) y *
        fderiv ℝ (fderiv ℝ u) (y + h • e p) (e i) (e j)) (ball x (2 * r)) :=
    (holderOnWith_sum (s := (Finset.univ : Finset (Fin (n + 1)))) fun i _ =>
      holderOnWith_sum (s := (Finset.univ : Finset (Fin (n + 1)))) fun j _ =>
        stepThree_a_term_holder hΩ hK4 p i j hh0 hhh0 (ha1 i j) (hMu 2 le_rfl) hHu2).mono_const
      (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← mul_nsmul]
        exact le_rfl)
  have hK_b : HolderOnWith
      (‖ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)‖₊ * (Mu * M + M * (Mu + 2 * Mu))) α
      (fun y => fderiv ℝ u (y + h • e p) (diffQuotient h (e p) b y)) (ball x (2 * r)) := by
    simpa only [ContinuousLinearMap.id_apply] using
      (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).holderOnWith_comp₂
        (holderOnWith_shift hHDu fun _ hy => hshift1 hy)
        (stepThree_dq_holder hΩ hK4 p hh0 hhh0 hb1)
        (fun _ hy => hMu1 (hshift1 hy)) (fun _ hy => stepThree_dq_bound hΩ hK4 p hh0 hhh0 hb1 hy)
  have hK_c : HolderOnWith
      (‖ContinuousLinearMap.mul ℝ ℝ‖₊ * (M * (Mu + 2 * Mu) + Mu * M)) α
      (fun y => diffQuotient h (e p) c y * u (y + h • e p)) (ball x (2 * r)) := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_comp₂
        (stepThree_dq_holder hΩ hK4 p hh0 hhh0 hc1)
        (holderOnWith_shift hHu0 fun _ hy => hshift1 hy)
        (fun _ hy => stepThree_dq_bound hΩ hK4 p hh0 hhh0 hc1 hy) (fun _ hy => hMu0 (hshift1 hy))
  refine (hK_f.sub ((hK_a.add hK_b).add hK_c)).congr fun y hy => ?_
  simp only [Pi.sub_def, Pi.add_def]
  exact (nonDivergenceOp_diffQuotient a b c
    (hu.contDiffAt (hΩ.mem_nhds (hK4 (hB3 (ball_subset_ball (by linarith) hy)))))
    (hu.contDiffAt (hΩ.mem_nhds (hK4 (hshift1 hy))))).symm

private lemma stepThree_ball_bounds {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (Euc (n + 1))} (hΩ : IsOpen Ω)
    {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : Euc (n + 1) → Euc (n + 1)}
    {c f u : Euc (n + 1) → ℝ} {x : Euc (n + 1)} {r lam Lam : ℝ} (hr : 0 < r)
    (hK4 : closedBall x (4 * r) ⊆ Ω) (hEll : UniformlyEllipticOn (ball x (2 * r)) a lam Lam)
    (hu : ContDiffOn ℝ 2 u Ω) (heq : EqOn (nonDivergenceOp a b c u) f Ω) {Mu Hu2 M : ℝ≥0}
    (hMu : ∀ j ≤ 2, ∀ y ∈ closedBall x (4 * r), ‖iteratedFDeriv ℝ j u y‖ ≤ Mu)
    (hHu2 : HolderOnWith Hu2 α (iteratedFDeriv ℝ 2 u) (closedBall x (4 * r)))
    (ha1 : ∀ i j, C1Jet α M (fun z => a z i j) Ω (closedBall x (4 * r)))
    (hb1 : C1Jet α M b Ω (closedBall x (4 * r))) (hc1 : C1Jet α M c Ω (closedBall x (4 * r)))
    (hf1 : C1Jet α M f Ω (closedBall x (4 * r)))
    {S : Set (Euc (n + 1))} (hS_sub : S ⊆ ball x (r / 2)) :
    ∃ h₀ > 0, ∃ M_fin H_fin : ℝ≥0, ∀ (p : Fin (n + 1)) (h : ℝ), 0 < h → h ≤ h₀ →
      (∀ j ≤ 2, ∀ y ∈ S,
        ‖iteratedFDeriv ℝ j (diffQuotient h (EuclideanSpace.single p 1) u) y‖ ≤ M_fin) ∧
      HolderOnWith H_fin α
        (iteratedFDeriv ℝ 2 (diffQuotient h (EuclideanSpace.single p 1) u)) S := by
  obtain ⟨C_sc, _, hEst⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_fixedRadius hα hα1 lam Lam M hr (n := n)
  let H_fin : ℝ≥0 := (C_sc * (r ^ (-(2 + (α : ℝ))) * Mu + stepThreeK n Mu Hu2 M)).toNNReal
  let ε : ℝ := r / 4; have hε : 0 < ε := by positivity
  let M_fin : ℝ≥0 := Mu + (Mu / ε + H_fin * ε ^ (1 + (α : ℝ))).toNNReal +
    (2 * Mu / ε ^ 2 + 3 * H_fin * ε ^ (α : ℝ)).toNNReal
  refine ⟨r / 2, by positivity, M_fin, H_fin, fun p h hh0 hhh0 => ?_⟩
  obtain ⟨hshift, hseg3⟩ := stepThree_shift_mem (x := x) hh0 hhh0 p
  have hshift1 {y} (hy : y ∈ ball x (2 * r)) :
      y + h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ) ∈ closedBall x (4 * r) := by
    simpa only [one_smul] using hshift y hy 1 (right_mem_Icc.2 zero_le_one)
  have hB3 : ball x (3 * r) ⊆ closedBall x (4 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hB2 : ball x (2 * r) ⊆ ball x (3 * r) := ball_subset_ball (by linarith)
  let v := diffQuotient h (EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) u
  have hv_cd : ContDiffOn ℝ 2 v (ball x (2 * r)) :=
    contDiffOn_diffQuotient h _ hu (hB2.trans (hB3.trans hK4)) fun _ hy => hK4 (hshift1 hy)
  have hv_bd {y} (hy : y ∈ ball x (2 * r)) : |v y| ≤ Mu := by
    rw [← Real.norm_eq_abs]
    simpa only [PiLp.norm_single, norm_one, mul_one] using norm_diffQuotient_le
      (fun z hz => (hu.contDiffAt (hΩ.mem_nhds (hK4 (hB3 (hseg3 y hy hz))))).differentiableAt
        (by norm_num)) (fun z hz => by
          simpa only [norm_iteratedFDeriv_one] using hMu 1 (by omega) z (hB3 (hseg3 y hy hz)))
  have hH_fin : HolderOnWith H_fin α (iteratedFDeriv ℝ 2 v) (closedBall x r) :=
    hEst (Mu := Mu) (K := stepThreeK n Mu Hu2 M) hEll
      (fun i j => (ha1 i j).2.2.2.1.mono (hB2.trans hB3))
      (fun y hy => hb1.2.1 y (hB3 (hB2 hy))) (hb1.2.2.2.1.mono (hB2.trans hB3))
      (fun y hy => by simpa only [Real.norm_eq_abs] using hc1.2.1 y (hB3 (hB2 hy)))
      (hc1.2.2.2.1.mono (hB2.trans hB3)) hv_cd (fun _ hy => hv_bd hy) (fun ρ hρ =>
        ⟨(h⁻¹).toNNReal * (Hu2 + Hu2), HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ => by
          have hb1' := closedBall_subset_ball hρ hy₁; have hb2' := closedBall_subset_ball hρ hy₂
          have hat {z} (hz : z ∈ closedBall x (4 * r)) : ContDiffAt ℝ 2 u z :=
            hu.contDiffAt (hΩ.mem_nhds (hK4 hz))
          rw [iteratedFDeriv_diffQuotient (hat (hB3 (hB2 hb1'))) (hat (hshift1 hb1')),
            iteratedFDeriv_diffQuotient (hat (hB3 (hB2 hb2'))) (hat (hshift1 hb2')),
            diffQuotient_apply, diffQuotient_apply, dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          have hd_sh := hHu2.dist_le (hshift1 hb1') (hshift1 hb2')
          rw [dist_add_right, dist_eq_norm] at hd_sh
          have hd_base : ‖iteratedFDeriv ℝ 2 u y₁ - iteratedFDeriv ℝ 2 u y₂‖ ≤
              (Hu2 : ℝ) * dist y₁ y₂ ^ (α : ℝ) := by
            rw [← dist_eq_norm]
            exact hHu2.dist_le (hB3 (hB2 hb1')) (hB3 (hB2 hb2'))
          have hsub_tri :
              ‖(iteratedFDeriv ℝ 2 u (y₁ + h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) -
                  iteratedFDeriv ℝ 2 u y₁) -
                (iteratedFDeriv ℝ 2 u (y₂ + h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) -
                  iteratedFDeriv ℝ 2 u y₂)‖ ≤
              ‖iteratedFDeriv ℝ 2 u (y₁ + h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)) -
                  iteratedFDeriv ℝ 2 u (y₂ + h • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ))‖ +
                ‖iteratedFDeriv ℝ 2 u y₁ - iteratedFDeriv ℝ 2 u y₂‖ := by
            rw [sub_sub_sub_comm]; exact norm_sub_le _ _
          refine (mul_le_mul_of_nonneg_left (hsub_tri.trans
            (add_le_add hd_sh hd_base)) (by positivity)).trans_eq ?_
          rw [NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]; ring⟩)
      (stepThree_diffQuotient_rhs_holder hα1 hΩ hK4 hu heq hMu hHu2 ha1 hb1 hc1 hf1
        (p := p) hh0 hhh0)
  have hS_cb : S ⊆ closedBall x r :=
    hS_sub.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  refine ⟨fun j hj y hy => ?_, hH_fin.mono hS_cb⟩
  have hsub2 : closedBall y (2 * ε) ⊆ closedBall x r := fun w hw => by
    have hyS := mem_ball.1 (hS_sub hy); rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w y x, show 2 * ε + r / 2 = r by dsimp [ε]; ring]
  have hv_ball_bd : ∀ w ∈ closedBall x r, ‖v w‖ ≤ Mu := fun w hw => by
    rw [Real.norm_eq_abs]; exact hv_bd (closedBall_subset_ball (by linarith) hw)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    exact (hv_ball_bd y (hS_cb hy)).trans (NNReal.coe_le_coe.2 (le_self_add.trans le_self_add))
  · rw [norm_iteratedFDeriv_one]
    exact (hH_fin.norm_fderiv_le_of_contDiffOn isOpen_ball hv_cd
      (closedBall_subset_ball (by linarith)) hv_ball_bd hε
      ((closedBall_subset_closedBall (by linarith)).trans hsub2)).trans
      ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_add_self.trans le_self_add)))
  · exact (hH_fin.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hv_cd
      (closedBall_subset_ball (by linarith)) hv_ball_bd hε hsub2).trans
      ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 le_add_self))

/-- **One-step `C^{2,α} → C^{3,α}` interior Schauder regularity.** If `u` is locally `C^{2,α}`
on an open set `Ω` and solves `nonDivergenceOp a b c u = f` on `Ω`, where `a` is pointwise
elliptic and `a, b, c, f` are locally `C^{1,α}` on `Ω` (`0 < α < 1`), then `u` is locally
`C^{3,α}` on `Ω`. -/
theorem locallyContDiffHolderOn_three_of_elliptic {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c f u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha_ell : ∀ x ∈ Ω, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (ha : ∀ i j, LocallyContDiffHolderOn 1 α (fun x => a x i j) Ω)
    (hb : LocallyContDiffHolderOn 1 α b Ω) (hc : LocallyContDiffHolderOn 1 α c Ω)
    (hf : LocallyContDiffHolderOn 1 α f Ω) (hu : LocallyContDiffHolderOn 2 α u Ω)
    (heq : EqOn (nonDivergenceOp a b c u) f Ω) : LocallyContDiffHolderOn 3 α u Ω := by
  refine LocallyContDiffHolderOn.of_locally fun x hx => ?_
  obtain ⟨r₀, hr₀, lam, Lam, h2r₀Ω, hEll⟩ := uniformlyEllipticOn_ball_of_continuousOn hΩ
    (fun i j => (ha i j).1.continuousOn) ha_ell hx
  set r : ℝ := r₀ / 4; have hr : 0 < r := by positivity
  have hK4 : closedBall x (4 * r) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans h2r₀Ω
  have hK3c : IsCompact (closedBall x (4 * r)) := isCompact_closedBall x (4 * r)
  choose Muj hMuj using fun (j : ℕ) (hj : j ≤ 2) => hK3c.exists_bound_of_continuousOn
    (((hu.1.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
      hΩ.uniqueDiffOn).congr fun y hy => (iteratedFDerivWithin_of_isOpen j hΩ hy).symm).mono hK4)
  obtain ⟨Hu2, hHu2⟩ := hu.2 (closedBall x (4 * r)) hK4 hK3c
  let Mu : ℝ≥0 :=
    max (Muj 0 (by omega)).toNNReal (max (Muj 1 (by omega)).toNNReal (Muj 2 le_rfl).toNNReal)
  have hMu : ∀ j ≤ 2, ∀ y ∈ closedBall x (4 * r), ‖iteratedFDeriv ℝ j u y‖ ≤ Mu := fun j hj y hy =>
    (hMuj j hj y hy).trans <| (Real.le_coe_toNNReal _).trans <| NNReal.coe_le_coe.2 <| by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
  choose Mai ha1 using fun i j => c1_bounds_of_isCompact hα1.le hΩ hK4 hK3c (ha i j)
  obtain ⟨Mb, hb1⟩ := c1_bounds_of_isCompact hα1.le hΩ hK4 hK3c hb
  obtain ⟨Mc, hc1⟩ := c1_bounds_of_isCompact hα1.le hΩ hK4 hK3c hc
  obtain ⟨Mf, hf1⟩ := c1_bounds_of_isCompact hα1.le hΩ hK4 hK3c hf
  let M : ℝ≥0 := max (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) => Mai p.1 p.2)
    (max Mb (max Mc Mf))
  refine ⟨ball x (r / 2), isOpen_ball, mem_ball_self (by positivity),
    (ball_subset_ball (by dsimp [r]; linarith)).trans h2r₀Ω,
    locallyContDiffHolderOn_succ_of_diffQuotient hα isOpen_ball
      (hu.1.mono ((ball_subset_ball (by dsimp [r]; linarith)).trans h2r₀Ω))
      fun S hS_sub _ => stepThree_ball_bounds hα hα1 hΩ hr hK4
        (hEll.mono_set (ball_subset_ball (by dsimp [r]; linarith))) hu.1 heq hMu hHu2
        (fun i j => (ha1 i j).mono_const ((Finset.le_sup (f := fun p : Fin (n + 1) × Fin (n + 1) =>
          Mai p.1 p.2) (Finset.mem_univ (i, j))).trans (le_max_left _ _)))
        (hb1.mono_const ((le_max_left _ _).trans (le_max_right _ _)))
        (hc1.mono_const ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        (hf1.mono_const ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        hS_sub⟩

end StepThree

/-! ### Higher-Order `C^{k+2,α}` and `C^∞` Interior Regularity -/

section HigherOrder

private lemma nonDivergenceOp_fderiv_apply {d : ℕ} {a : Euc d → Matrix (Fin d) (Fin d) ℝ}
    {b : Euc d → Euc d} {c f u : Euc d → ℝ} {x v : Euc d}
    (ha : ∀ i j, ContDiffAt ℝ 1 (fun y => a y i j) x) (hb : ContDiffAt ℝ 1 b x)
    (hc : ContDiffAt ℝ 1 c x) (hu : ContDiffAt ℝ 3 u x)
    (heq : nonDivergenceOp a b c u =ᶠ[𝓝 x] f) :
    nonDivergenceOp a b c (fun y => fderiv ℝ u y v) x = fderiv ℝ f x v -
      (∑ i, ∑ j, fderiv ℝ (fun y => a y i j) x v *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (fderiv ℝ b x v) + fderiv ℝ c x v * u x) := by
  let e : Fin d → Euc d := fun k => EuclideanSpace.single (𝕜 := ℝ) k (1 : ℝ)
  let u_v : Euc d → ℝ := fun y => fderiv ℝ u y v
  have hu2 (y : Euc d) (hy : ContDiffAt ℝ 2 u y) : fderiv ℝ u_v y = fderiv ℝ (fderiv ℝ u) y v := by
    rw [show u_v = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ u from rfl,
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y
        ((hy.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
    ext ξ; exact (hy.isSymmSndFDerivAt (by simp)).eq ξ v
  have hd2u : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (m := 2) (by norm_num)
  have hd3u : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    (hd2u.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hu_v_2 (i j : Fin d) : fderiv ℝ (fderiv ℝ u_v) x (e i) (e j) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v (e i) (e j) := by
    have hev : fderiv ℝ u_v =ᶠ[𝓝 x] fun y => fderiv ℝ (fderiv ℝ u) y v :=
      (hu.eventually (by norm_num)).mono fun y hy => hu2 y (hy.of_le (by norm_num))
    rw [hev.fderiv_eq, (hd3u.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
      (hd2u.isSymmSndFDerivAt (by simp)).eq (e i) v]
  have hL := ((HasFDerivAt.sum (u := (Finset.univ : Finset (Fin d))) fun i _ =>
    HasFDerivAt.sum (u := (Finset.univ : Finset (Fin d))) fun j _ =>
      ((ha i j).differentiableAt one_ne_zero).hasFDerivAt.mul
        ((hd3u.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x)).clm_apply
          (hasFDerivAt_const (e j) x))).add
    ((hd2u.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (hb.differentiableAt one_ne_zero).hasFDerivAt)).add
    ((hc.differentiableAt one_ne_zero).hasFDerivAt.mul
      (hu.differentiableAt (by norm_num)).hasFDerivAt)
  rw [← show nonDivergenceOp a b c u = (∑ i : Fin d, ∑ j : Fin d, (fun y => a y i j) *
      fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) + (fun y => fderiv ℝ u y (b y)) + c * u from
    by ext y; simp [nonDivergenceOp_apply, Finset.sum_apply, Pi.mul_apply, e]] at hL
  have h_eq : fderiv ℝ f x v = fderiv ℝ (nonDivergenceOp a b c u) x v := by rw [heq.fderiv_eq]
  rw [hL.fderiv] at h_eq
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply,
    zero_add, smul_eq_mul, Finset.sum_add_distrib] at h_eq
  simp only [nonDivergenceOp_apply]
  change ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u_v) x (e i) (e j) +
    fderiv ℝ u_v x (b x) + c x * u_v x = _
  simp only [hu_v_2, hu2 x (hu.of_le (by norm_num)), e] at h_eq ⊢; dsimp only [u_v]; rw [h_eq]
  simp_rw [mul_comm (fderiv ℝ (fderiv ℝ u) x _ _) (fderiv ℝ (fun y => a y _ _) x v)]; ring

private lemma fderiv_eq_sum_smulRightL_proj {d : ℕ} (u : Euc d → ℝ) (x : Euc d) :
    fderiv ℝ u x = ∑ p : Fin d, ContinuousLinearMap.smulRightL ℝ (Euc d) ℝ
      (EuclideanSpace.proj p) (fderiv ℝ u x (EuclideanSpace.single p 1)) := by
  ext ξ; simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]
  conv_lhs => rw [show ξ = ∑ p : Fin d, (ξ p) • EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ) by
    ext q; rw [WithLp.ofLp_sum]; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]

/-- **Inductive `C^{k+2,α}` interior Schauder regularity (Gilbarg–Trudinger Theorem 6.17).**
If `u` is locally `C^{2,α}` on an open set `Ω` and solves `nonDivergenceOp a b c u = f` on `Ω`,
where `a` is pointwise elliptic and `a, b, c, f` are locally `C^{k,α}` on `Ω` (`0 < α < 1`),
then `u` is locally `C^{k+2,α}` on `Ω`. -/
theorem locallyContDiffHolderOn_add_two_of_elliptic {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c f u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha_ell : ∀ x ∈ Ω, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (k : ℕ) (ha : ∀ i j, LocallyContDiffHolderOn k α (fun x => a x i j) Ω)
    (hb : LocallyContDiffHolderOn k α b Ω) (hc : LocallyContDiffHolderOn k α c Ω)
    (hf : LocallyContDiffHolderOn k α f Ω) (hu : LocallyContDiffHolderOn 2 α u Ω)
    (heq : EqOn (nonDivergenceOp a b c u) f Ω) : LocallyContDiffHolderOn (k + 2) α u Ω := by
  let E := Euc (n + 1)
  let e : Fin (n + 1) → E := fun p => EuclideanSpace.single (𝕜 := ℝ) p (1 : ℝ)
  induction k generalizing f u with
  | zero => exact hu
  | succ k ih =>
    rcases k with _ | m
    · exact locallyContDiffHolderOn_three_of_elliptic hα hα1 hΩ ha_ell ha hb hc hf hu heq
    let dwn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : E → A}
        (hg : LocallyContDiffHolderOn (m + 2) α g Ω) := hg.of_le hα1.le (Nat.le_succ _) hΩ
    have hu_prev := ih (fun i j => dwn (ha i j)) (dwn hb) (dwn hc) (dwn hf) hu heq
    have hat {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : E → A} {q : ℕ} (r : ℕ)
        (hg : LocallyContDiffHolderOn q α g Ω) (hr : r ≤ q) {y : E} (hy : y ∈ Ω) :
        ContDiffAt ℝ r g y :=
          (hg.1.contDiffAt (hΩ.mem_nhds hy)).of_le (by exact_mod_cast hr)
    have hu_step (p : Fin (n + 1)) :
        LocallyContDiffHolderOn (m + 3) α (fun y => fderiv ℝ u y (e p)) Ω := by
      have hDu_prev : LocallyContDiffHolderOn (m + 2) α (fderiv ℝ u) Ω :=
        ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hu_prev).2
      have hD2 : LocallyContDiffHolderOn (m + 1) α (fderiv ℝ (fderiv ℝ u)) Ω :=
        ((locallyContDiffHolderOn_succ_iff_fderiv hΩ).1 hDu_prev).2
      have h2 := LocallyContDiffHolderOn.sum (s := Finset.univ) hΩ fun i _ =>
        LocallyContDiffHolderOn.sum (s := Finset.univ) hΩ fun j _ =>
          locallyContDiffHolderOn_mul hα hα1.le hΩ
            (locallyContDiffHolderOn_fderiv_apply hΩ (ha i j) (e p))
            (locallyContDiffHolderOn_clm_apply hα hα1.le hΩ
              (locallyContDiffHolderOn_clm_apply hα hα1.le hΩ hD2
                (LocallyContDiffHolderOn.const (e i) Ω))
              (LocallyContDiffHolderOn.const (e j) Ω))
      have h3 := (hDu_prev.of_le hα1.le (Nat.le_succ _) hΩ).clm_apply hα1.le hΩ
        (locallyContDiffHolderOn_fderiv_apply hΩ hb (e p))
      have h4 := (locallyContDiffHolderOn_fderiv_apply hΩ hc (e p)).mul hα1.le hΩ
        (hu_prev.of_le hα1.le (by omega) hΩ)
      exact ih (fun i j => dwn (ha i j)) (dwn hb) (dwn hc)
        ((locallyContDiffHolderOn_fderiv_apply hΩ hf (e p)).sub hΩ ((h2.add hΩ h3).add hΩ h4))
        ((locallyContDiffHolderOn_fderiv_apply hΩ hu_prev (e p)).of_le hα1.le (by omega) hΩ)
        fun y hy => nonDivergenceOp_fderiv_apply (fun i j => hat 1 (ha i j) (by omega) hy)
          (hat 1 hb (by omega) hy) (hat 1 hc (by omega) hy) (hat 3 hu_prev (by omega) hy)
          (Filter.eventually_of_mem (hΩ.mem_nhds hy) fun z hz => heq hz)
    have hDu : LocallyContDiffHolderOn (m + 3) α (fderiv ℝ u) Ω :=
      (LocallyContDiffHolderOn.sum (s := Finset.univ) hΩ fun p _ =>
        (hu_step p).clm_comp hΩ
          (ContinuousLinearMap.smulRightL ℝ E ℝ (EuclideanSpace.proj p))).congr_of_isOpen hΩ
        fun y _ => (fderiv_eq_sum_smulRightL_proj u y).symm
    exact (locallyContDiffHolderOn_succ_iff_fderiv hΩ).2
      ⟨(hu_prev.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 3))).differentiableOn
        one_ne_zero, hDu⟩

/-- **Smooth (`C^∞`) interior Schauder regularity.** If `u` is locally `C^{2,α}` on an open set
`Ω` (`0 < α < 1`) and solves `nonDivergenceOp a b c u = f` on `Ω` where `a` is pointwise
elliptic and `a, b, c, f` are smooth (`C^∞`) on `Ω`, then `u` is `C^∞` on `Ω`. -/
theorem contDiffOn_infty_of_elliptic {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {c f u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (ha_ell : ∀ x ∈ Ω, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hb : ContDiffOn ℝ ∞ b Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hu : LocallyContDiffHolderOn 2 α u Ω) (heq : EqOn (nonDivergenceOp a b c u) f Ω) :
    ContDiffOn ℝ ∞ u Ω := contDiffOn_infty.2 fun k =>
  (locallyContDiffHolderOn_add_two_of_elliptic hα hα1 hΩ ha_ell k
    (fun i j => LocallyContDiffHolderOn.of_contDiffOn_infty k hα1.le hΩ (ha i j))
    (LocallyContDiffHolderOn.of_contDiffOn_infty k hα1.le hΩ hb)
    (LocallyContDiffHolderOn.of_contDiffOn_infty k hα1.le hΩ hc)
    (LocallyContDiffHolderOn.of_contDiffOn_infty k hα1.le hΩ hf) hu heq).1.of_le
    (by exact_mod_cast Nat.le_add_right k 2)

section JetHelpers
variable {E A Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma holderOnWith_iteratedFDeriv_comp_left_of_norm_le_one (T : A →L[ℝ] Z)
    (hT : ‖T‖ ≤ 1) {k : ℕ} {α H : ℝ≥0} {s : Set E} {g : E → A}
    (hg : ∀ x ∈ s, ContDiffAt ℝ k g x) (hH : HolderOnWith H α (iteratedFDeriv ℝ k g) s) :
    HolderOnWith H α (iteratedFDeriv ℝ k (fun x => T (g x))) s :=
  .of_dist_le fun x hx y hy => by
    rw [show (fun x => T (g x)) = T ∘ g from rfl, dist_eq_norm,
      T.iteratedFDeriv_comp_left (hg x hx) le_rfl,
      T.iteratedFDeriv_comp_left (hg y hy) le_rfl, show T.compContinuousMultilinearMap _ -
        T.compContinuousMultilinearMap _ = T.compContinuousMultilinearMap
          (iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y) from by ext m; simp]
    refine (T.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hT).trans (hH.dist_le hx hy)

private abbrev HasJetBound (k : ℕ) (α M H : ℝ≥0) (g : E → A) (U : Set E) : Prop :=
  ContDiffOn ℝ k g U ∧ (∀ j ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ j g x‖ ≤ M) ∧
    HolderOnWith H α (iteratedFDeriv ℝ k g) U

private lemma HasJetBound.mono {k : ℕ} {α M H : ℝ≥0} {g : E → A} {V U : Set E}
    (h : HasJetBound k α M H g U) (hVU : V ⊆ U) : HasJetBound k α M H g V :=
  ⟨h.1.mono hVU, fun j hj x hx => h.2.1 j hj x (hVU hx), h.2.2.mono hVU⟩

private lemma HasJetBound.mono_const {k : ℕ} {α M M' H H' : ℝ≥0} {g : E → A} {U : Set E}
    (h : HasJetBound k α M H g U) (hM : M ≤ M') (hH : H ≤ H') : HasJetBound k α M' H' g U :=
  ⟨h.1, fun j hj x hx => (h.2.1 j hj x hx).trans (NNReal.coe_le_coe.2 hM), h.2.2.mono_const hH⟩

private lemma HasJetBound.isLocally {k : ℕ} {α M H : ℝ≥0} {g : E → A} {U : Set E}
    (h : HasJetBound k α M H g U) : LocallyContDiffHolderOn k α g U :=
  ⟨h.1, fun _ hK _ => ⟨H, h.2.2.mono hK⟩⟩

private lemma HasJetBound.of_succ {m : ℕ} {α M H : ℝ≥0} (hα : α ≤ 1) {g : E → A} {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h : HasJetBound (m + 1) α M H g U) :
    HasJetBound m α M (3 * M) g U :=
  ⟨h.1.of_le (by exact_mod_cast Nat.le_succ m),
    fun j hj x hx => h.2.1 j (hj.trans (Nat.le_succ m)) x hx, by
    rw [show (3 : ℝ≥0) * M = M + 2 * M by ring]
    exact h.1.holderOnWith_iteratedFDeriv_of_lt hU hconv (Nat.lt_succ_self m) hα
      (fun x hx => h.2.1 m (Nat.le_succ m) x hx) (fun x hx => h.2.1 (m + 1) le_rfl x hx)⟩

private lemma HasJetBound.fderiv {k : ℕ} {α M H : ℝ≥0} {U : Set E} (hU : IsOpen U) {g : E → A}
    (hg : HasJetBound (k + 1) α M H g U) : HasJetBound k α M H (fderiv ℝ g) U :=
  ⟨hg.1.fderiv_of_isOpen hU (m := k) (by exact_mod_cast le_rfl),
    fun j hj x hx => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hg.2.1 (j + 1) (Nat.succ_le_succ hj) x hx,
    TauCeti.holderOnWith_iteratedFDeriv_succ_iff.1 hg.2.2⟩

private lemma HasJetBound.comp_clm_unit_at (T : A →L[ℝ] Z) (hT : ‖T‖ ≤ 1) {k : ℕ}
    {α M H : ℝ≥0} {U : Set E} {g : E → A} (hat : ∀ x ∈ U, ContDiffAt ℝ k g x)
    (hg : HasJetBound k α M H g U) : HasJetBound k α M H (fun x => T (g x)) U :=
  ⟨T.contDiff.comp_contDiffOn hg.1, fun j hj x hx =>
    (T.norm_iteratedFDeriv_comp_left (hat x hx) (by exact_mod_cast hj)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hT).trans (hg.2.1 j hj x hx)),
    holderOnWith_iteratedFDeriv_comp_left_of_norm_le_one T hT hat hg.2.2⟩

private lemma HasJetBound.comp_clm_unit (T : A →L[ℝ] Z) (hT : ‖T‖ ≤ 1) {k : ℕ} {α M H : ℝ≥0}
    {U : Set E} (hU : IsOpen U) {g : E → A} (hg : HasJetBound k α M H g U) :
    HasJetBound k α M H (fun x => T (g x)) U :=
  hg.comp_clm_unit_at T hT fun _ hx => hg.1.contDiffAt (hU.mem_nhds hx)

private lemma HasJetBound.add {k : ℕ} {α M₁ H₁ M₂ H₂ : ℝ≥0} {g₁ g₂ : E → A} {U : Set E}
    (hU : IsOpen U) (h₁ : HasJetBound k α M₁ H₁ g₁ U) (h₂ : HasJetBound k α M₂ H₂ g₂ U) :
    HasJetBound k α (M₁ + M₂) (H₁ + H₂) (fun x => g₁ x + g₂ x) U :=
  ⟨h₁.1.add h₂.1, fun j hj x hx => by
    rw [fun_iteratedFDeriv_add_apply
      ((h₁.1.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hj))
      ((h₂.1.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hj))]
    exact (norm_add_le _ _).trans (add_le_add (h₁.2.1 j hj x hx) (h₂.2.1 j hj x hx)),
  (h₁.2.2.add h₂.2.2).congr fun x hx => (fun_iteratedFDeriv_add_apply
    (h₁.1.contDiffAt (hU.mem_nhds hx)) (h₂.1.contDiffAt (hU.mem_nhds hx))).symm⟩

private lemma HasJetBound.sub {k : ℕ} {α M₁ H₁ M₂ H₂ : ℝ≥0} {g₁ g₂ : E → A} {U : Set E}
    (hU : IsOpen U) (h₁ : HasJetBound k α M₁ H₁ g₁ U) (h₂ : HasJetBound k α M₂ H₂ g₂ U) :
    HasJetBound k α (M₁ + M₂) (H₁ + H₂) (fun x => g₁ x - g₂ x) U :=
  ⟨h₁.1.sub h₂.1, fun j hj x hx => by
    rw [fun_iteratedFDeriv_sub_apply
      ((h₁.1.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hj))
      ((h₂.1.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast hj))]
    exact (norm_sub_le _ _).trans (add_le_add (h₁.2.1 j hj x hx) (h₂.2.1 j hj x hx)),
  (h₁.2.2.sub h₂.2.2).congr fun x hx => (fun_iteratedFDeriv_sub_apply
    (h₁.1.contDiffAt (hU.mem_nhds hx)) (h₂.1.contDiffAt (hU.mem_nhds hx))).symm⟩

private lemma HasJetBound.sum {ι : Type*} (s : Finset ι) {k : ℕ} {α : ℝ≥0} {M H : ι → ℝ≥0}
    {g : ι → E → A} {U : Set E} (hat : ∀ i ∈ s, ∀ x ∈ U, ContDiffAt ℝ k (g i) x)
    (hg : ∀ i ∈ s, HasJetBound k α (M i) (H i) (g i) U) :
    HasJetBound k α (∑ i ∈ s, M i) (∑ i ∈ s, H i) (fun x => ∑ i ∈ s, g i x) U := by
  have hfun : (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, g i := by ext x; simp
  refine ⟨ContDiffOn.sum fun i hi => (hg i hi).1, fun j hj x hx => ?_, ?_⟩
  · rw [hfun, iteratedFDeriv_sum_apply fun i hi => (hat i hi x hx).of_le (by exact_mod_cast hj),
      NNReal.coe_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (hg i hi).2.1 j hj x hx)
  · refine (holderOnWith_sum fun i hi => (hg i hi).2.2).congr fun x hx => ?_
    rw [hfun, iteratedFDeriv_sum_apply fun i hi => hat i hi x hx]

end JetHelpers

private lemma exists_bilinear_jet_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1)
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] Y →L[ℝ] Z)
    (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : E → X} {g : E → Y} {M₁ M₂ H₁ H₂ : ℝ≥0}
    (hf : HasJetBound k α M₁ H₁ f U) (hg : HasJetBound k α M₂ H₂ g U) :
    HasJetBound k α (2 ^ k * M₁ * M₂) ((8 ^ k : ℝ≥0) * (M₁ * H₂ + M₂ * H₁ + M₁ * M₂))
      (fun y => B (f y) (g y)) U := by
  have hBop : ‖B‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y => hB x y
  refine ⟨B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf.1 hg.1, fun j hj x hx => ?_, ?_⟩
  · have hle := B.norm_iteratedFDeriv_le_of_bilinear_of_forall_le hU hx
      (hf.1.of_le (by exact_mod_cast hj)) (hg.1.of_le (by exact_mod_cast hj))
      (fun i hi => hf.2.1 i (hi.trans hj) x hx) (fun i hi => hg.2.1 i (hi.trans hj) x hx)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hj
    calc ‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖
        ≤ ‖B‖ * 2 ^ j * M₁ * M₂ := hle
      _ ≤ 1 * 2 ^ k * M₁ * M₂ := by gcongr
      _ = ((2 ^ k * M₁ * M₂ : ℝ≥0) : ℝ) := by push_cast; ring
  · clear hBop
    induction k generalizing X Y Z f g M₁ M₂ H₁ H₂ with
    | zero =>
      have hf0 : ∀ x ∈ U, ‖f x‖ ≤ M₁ := fun x hx => by
        simpa only [norm_iteratedFDeriv_zero] using hf.2.1 0 le_rfl x hx
      have hg0 : ∀ x ∈ U, ‖g x‖ ≤ M₂ := fun x hx => by
        simpa only [norm_iteratedFDeriv_zero] using hg.2.1 0 le_rfl x hx
      have hBnn : ‖B‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
          rw [one_mul]
          exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y => hB x y
      refine TauCeti.holderOnWith_iteratedFDeriv_zero_iff.2 <| (B.holderOnWith_comp₂
        (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 hf.2.2)
        (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 hg.2.2)
        (Mf := M₁) (Mg := M₂) hf0 hg0).mono_const (by
          rw [pow_zero, one_mul]
          exact (mul_le_of_le_one_left zero_le hBnn).trans le_self_add)
    | succ m ih =>
      have hBR : ∀ x (L : E →L[ℝ] Y), ‖B.precompR E x L‖ ≤ ‖x‖ * ‖L‖ := fun x L =>
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg L)) fun v =>
          (hB x (L v)).trans <| by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg x)
      have hBL : ∀ (L : E →L[ℝ] X) y, ‖B.precompL E L y‖ ≤ ‖L‖ * ‖y‖ := fun L y =>
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg L) (norm_nonneg y)) fun v =>
          (hB (L v) y).trans <| by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg y)
      have hR := ih (B.precompR E) hBR (hf.of_succ hα hU hconv) (hg.fderiv hU)
      have hL := ih (B.precompL E) hBL (hf.fderiv hU) (hg.of_succ hα hU hconv)
      have hR_cd : ContDiffOn ℝ m (fun y => B.precompR E (f y) (fderiv ℝ g y)) U :=
        (B.precompR E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
          (hf.of_succ hα hU hconv).1 (hg.fderiv hU).1
      have hL_cd : ContDiffOn ℝ m (fun y => B.precompL E (fderiv ℝ f y) (g y)) U :=
        (B.precompL E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn
          (hf.fderiv hU).1 (hg.of_succ hα hU hconv).1
      refine TauCeti.holderOnWith_iteratedFDeriv_succ_iff.2 <|
        ((hR.add hL).congr fun x hx => ?_).mono_const ?_
      · have hev : fderiv ℝ (fun y => B (f y) (g y)) =ᶠ[𝓝 x]
            fun y => B.precompR E (f y) (fderiv ℝ g y) +
              B.precompL E (fderiv ℝ f y) (g y) :=
          Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => B.fderiv_of_bilinear
            ((hf.1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
            ((hg.1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num))
        rw [Pi.add_apply, ← fun_iteratedFDeriv_add_apply (hR_cd.contDiffAt (hU.mem_nhds hx))
          (hL_cd.contDiffAt (hU.mem_nhds hx)), ← (hev.iteratedFDeriv ℝ m).eq_of_nhds]
      · calc (8 ^ m : ℝ≥0) * (M₁ * H₂ + M₂ * (3 * M₁) + M₁ * M₂) +
              (8 ^ m : ℝ≥0) * (M₁ * (3 * M₂) + M₂ * H₁ + M₁ * M₂)
            = (8 ^ m : ℝ≥0) * (M₁ * H₂ + M₂ * H₁ + 8 * (M₁ * M₂)) := by ring
          _ ≤ (8 ^ m : ℝ≥0) * (8 * (M₁ * H₂ + M₂ * H₁ + M₁ * M₂)) := by
              gcongr
              exact NNReal.coe_le_coe.1 <| by
                push_cast; nlinarith [M₁.coe_nonneg, M₂.coe_nonneg, H₁.coe_nonneg, H₂.coe_nonneg]
          _ = (8 ^ (m + 1) : ℝ≥0) * (M₁ * H₂ + M₂ * H₁ + M₁ * M₂) := by rw [pow_succ]; ring

private lemma closedBall_estimate_zero {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) (M : ℝ≥0) {r R : ℝ} (_hr : 0 < r) (hrR : r < R) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : Euc (n + 1) → Euc (n + 1)}
        {c f u : Euc (n + 1) → ℝ} {x₀ : Euc (n + 1)} {Mu Kf : ℝ≥0},
        UniformlyEllipticOn (ball x₀ R) a lam Lam →
        (∀ i j, HasJetBound 0 α M M (fun x => a x i j) (ball x₀ R)) →
        HasJetBound 0 α M M b (ball x₀ R) → HasJetBound 0 α M M c (ball x₀ R) →
        HasJetBound 0 α Kf Kf f (ball x₀ R) → LocallyContDiffHolderOn 2 α u (ball x₀ R) →
        (∀ x ∈ ball x₀ R, |u x| ≤ Mu) → EqOn (nonDivergenceOp a b c u) f (ball x₀ R) →
        HasJetBound 2 α (C * (Mu + Kf)).toNNReal (C * (Mu + Kf)).toNNReal u (closedBall x₀ r) := by
  set ρ : ℝ := (R - r) / 3; have hρ : 0 < ρ := by dsimp [ρ]; linarith
  obtain ⟨C_sc, hC_sc, hEst⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_fixedRadius hα hα1 lam Lam M hρ (n := n)
  set ε : ℝ := ρ / 2; have hε : 0 < ε := by positivity
  set CH : ℝ := C_sc * max (ρ ^ (-(2 + (α : ℝ)))) 1
  set CN : ℝ := max 1 (max (1 / ε + CH * ε ^ (1 + (α : ℝ))) (2 / ε ^ 2 + 3 * CH * ε ^ (α : ℝ)))
  set C₀ : ℝ := max CN (CH + 2 * CN * ρ ^ (-(α : ℝ)))
  refine ⟨C₀, by positivity, fun {a b c f u x₀ Mu Kf} hEll ha hb hc hf hu hMu heq => ?_⟩
  have hball_z {z : Euc (n + 1)} (hz : z ∈ closedBall x₀ r) : ball z (2 * ρ) ⊆ ball x₀ R :=
    fun w hw => by
      rw [mem_closedBall] at hz; rw [mem_ball] at hw ⊢
      linarith [dist_triangle w z x₀, show 2 * ρ + r < R by dsimp [ρ]; linarith]
  have hcb_z {z : Euc (n + 1)} (hz : z ∈ closedBall x₀ r) : closedBall z ρ ⊆ ball x₀ R :=
    (closedBall_subset_ball (by linarith)).trans (hball_z hz)
  set H_val : ℝ := C_sc * (ρ ^ (-(2 + (α : ℝ))) * Mu + Kf)
  have hH_val : 0 ≤ H_val := by positivity
  have hH_le : H_val ≤ CH * (Mu + Kf) := by
    dsimp [H_val, CH]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC_sc
    nlinarith [le_max_left (ρ ^ (-(2 + (α : ℝ)))) 1, le_max_right (ρ ^ (-(2 + (α : ℝ)))) 1,
      Mu.coe_nonneg, Kf.coe_nonneg]
  have h0m {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Euc (n + 1) → F} {H : ℝ≥0}
      (h : HasJetBound 0 α H H g (ball x₀ R)) {z : Euc (n + 1)} (hz : z ∈ closedBall x₀ r) :
      HolderOnWith H α g (ball z (2 * ρ)) :=
    (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.1 h.2.2).mono (hball_z hz)
  have hz_hol {z : Euc (n + 1)} (hz : z ∈ closedBall x₀ r) :
      HolderOnWith H_val.toNNReal α (iteratedFDeriv ℝ 2 u) (closedBall z ρ) :=
    hEst (Mu := Mu) (K := Kf) (hEll.mono_set (hball_z hz)) (fun i j => h0m (ha i j) hz)
      (fun y hy => by
        simpa only [norm_iteratedFDeriv_zero] using hb.2.1 0 le_rfl y (hball_z hz hy))
      (h0m hb hz) (fun y hy => by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
          hc.2.1 0 le_rfl y (hball_z hz hy))
      (h0m hc hz) (hu.1.mono (hball_z hz)) (fun y hy => hMu y (hball_z hz hy))
      (fun ρ' hρ' => hu.2 (closedBall z ρ') ((closedBall_subset_ball hρ').trans (hball_z hz))
        (isCompact_closedBall z ρ'))
      ((h0m hf hz).congr fun y hy => (heq (hball_z hz hy)).symm)
  have hnorm_z : ∀ j ≤ 2, ∀ z ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ j u z‖ ≤ CN * (Mu + Kf) := by
    intro j hj z hz
    have hz_bd : ∀ w ∈ closedBall z ρ, ‖u w‖ ≤ Mu := fun w hw => by
      rw [Real.norm_eq_abs]; exact hMu w (hcb_z hz hw)
    have h2e : closedBall z (2 * ε) ⊆ closedBall z ρ :=
      closedBall_subset_closedBall (by dsimp [ε]; linarith)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hMu z (hcb_z hz (mem_closedBall_self hρ.le))).trans
        (by nlinarith [Mu.coe_nonneg, Kf.coe_nonneg, show (1 : ℝ) ≤ CN from le_max_left _ _])
    · have h1 := (hz_hol hz).norm_fderiv_le_of_contDiffOn isOpen_ball hu.1
        (hcb_z hz) hz_bd hε ((closedBall_subset_closedBall (by linarith)).trans h2e)
      rw [Real.coe_toNNReal _ hH_val] at h1
      rw [norm_iteratedFDeriv_one]
      have hCN : 1 / ε + CH * ε ^ (1 + (α : ℝ)) ≤ CN :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc ‖fderiv ℝ u z‖
          ≤ Mu / ε + H_val * ε ^ (1 + (α : ℝ)) := h1
        _ ≤ (Mu + Kf) / ε + (CH * (Mu + Kf)) * ε ^ (1 + (α : ℝ)) := by
            gcongr; linarith [Kf.coe_nonneg]
        _ = (1 / ε + CH * ε ^ (1 + (α : ℝ))) * (Mu + Kf) := by ring
        _ ≤ CN * (Mu + Kf) := by gcongr
    · have h2 := (hz_hol hz).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hu.1
        (hcb_z hz) hz_bd hε h2e
      rw [Real.coe_toNNReal _ hH_val] at h2
      have hCN : 2 / ε ^ 2 + 3 * CH * ε ^ (α : ℝ) ≤ CN :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc ‖iteratedFDeriv ℝ 2 u z‖
          ≤ 2 * Mu / ε ^ 2 + 3 * H_val * ε ^ (α : ℝ) := h2
        _ ≤ 2 * (Mu + Kf) / ε ^ 2 + 3 * (CH * (Mu + Kf)) * ε ^ (α : ℝ) := by
            gcongr; linarith [Kf.coe_nonneg]
        _ = (2 / ε ^ 2 + 3 * CH * ε ^ (α : ℝ)) * (Mu + Kf) := by ring
        _ ≤ CN * (Mu + Kf) := by gcongr
  refine ⟨hu.1.mono (closedBall_subset_ball hrR), fun j hj z hz =>
    ((hnorm_z j hj z hz).trans (by gcongr; exact le_max_left _ _)).trans (Real.le_coe_toNNReal _),
    (HolderOnWith.of_dist_lt_of_dist_le (δ := ρ.toNNReal) (K := H_val.toNNReal)
      (D := (2 * (CN * (Mu + Kf))).toNNReal) (Real.toNNReal_pos.2 hρ)
      (fun y₁ hy₁ y₂ hy₂ hxy => by
        rw [Real.coe_toNNReal _ hρ.le] at hxy
        exact (hz_hol hy₁).dist_le (mem_closedBall_self hρ.le)
          (mem_closedBall.2 (by rw [dist_comm]; exact hxy.le)))
      (fun y₁ hy₁ y₂ hy₂ => by
        rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
        exact (norm_sub_le _ _).trans
          (by linarith [hnorm_z 2 le_rfl y₁ hy₁, hnorm_z 2 le_rfl y₂ hy₂]))).mono_const ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow,
    Real.coe_toNNReal _ hH_val, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hρ.le]
  calc H_val + 2 * (CN * (Mu + Kf)) * ρ ^ (-(α : ℝ))
      = H_val + 2 * CN * ρ ^ (-(α : ℝ)) * (Mu + Kf) := by ring
    _ ≤ CH * (Mu + Kf) + 2 * CN * ρ ^ (-(α : ℝ)) * (Mu + Kf) := by gcongr
    _ = (CH + 2 * CN * ρ ^ (-(α : ℝ))) * (Mu + Kf) := by ring
    _ ≤ C₀ * (Mu + Kf) := by gcongr; exact le_max_right _ _
    _ ≤ (C₀ * (Mu + Kf)).toNNReal := Real.le_coe_toNNReal _

private lemma higherOrder_step_rhs_bounds {n m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {x₀ : Euc (n + 1)} {r₁ R : ℝ} (hr₁R : r₁ < R)
    {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : Euc (n + 1) → Euc (n + 1)}
    {c f u : Euc (n + 1) → ℝ} {M B_u Kf : ℝ≥0}
    (ha : ∀ i j, HasJetBound (m + 1) α M M (fun x => a x i j) (ball x₀ R))
    (hb : HasJetBound (m + 1) α M M b (ball x₀ R))
    (hc : HasJetBound (m + 1) α M M c (ball x₀ R))
    (hf : HasJetBound (m + 1) α Kf Kf f (ball x₀ R))
    (hprev : HasJetBound (m + 2) α B_u B_u u (closedBall x₀ r₁)) (p : Fin (n + 1)) :
    let e : Fin (n + 1) → Euc (n + 1) := fun q => EuclideanSpace.single (𝕜 := ℝ) q (1 : ℝ)
    HasJetBound m α (Kf + (((n + 1) * (n + 1) : ℕ) * 3 + 10) * 8 ^ m * M * B_u)
      (Kf + (((n + 1) * (n + 1) : ℕ) * 3 + 10) * 8 ^ m * M * B_u)
      (fun y => fderiv ℝ f y (e p) -
        (∑ i, ∑ j, fderiv ℝ (fun z => a z i j) y (e p) * fderiv ℝ (fderiv ℝ u) y (e i) (e j) +
          fderiv ℝ u y (fderiv ℝ b y (e p)) + fderiv ℝ c y (e p) * u y)) (ball x₀ r₁) := by
  let E := Euc (n + 1)
  let e : Fin (n + 1) → E := fun q => EuclideanSpace.single (𝕜 := ℝ) q (1 : ℝ)
  have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball hr₁R.le
  have hnorm_app {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (q : Fin (n + 1)) :
      ‖ContinuousLinearMap.apply ℝ F (e q)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    rw [one_mul, ContinuousLinearMap.apply_apply]
    exact (L.le_opNorm (e q)).trans_eq
      (by rw [show ‖e q‖ = 1 by dsimp only [e]; rw [PiLp.norm_single, norm_one], mul_one])
  have hnorm_mul : ∀ x y : ℝ, ‖ContinuousLinearMap.mul ℝ ℝ x y‖ ≤ ‖x‖ * ‖y‖ := fun x y => by
    simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul, le_rfl]
  have hid : ∀ (L : E →L[ℝ] ℝ) (v : E), ‖ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ) L v‖ ≤ ‖L‖ * ‖v‖ :=
    fun L v => L.le_opNorm v
  have hu_jet := hprev.mono ball_subset_closedBall
  have hf1 := ((hf.mono hsub).fderiv isOpen_ball).comp_clm_unit _ (hnorm_app p) isOpen_ball
  have hD2u := (hu_jet.fderiv isOpen_ball).fderiv isOpen_ball
  have ha_t (i j : Fin (n + 1)) :=
    exists_bilinear_jet_bound m hα1 (ContinuousLinearMap.mul ℝ ℝ) hnorm_mul
      isOpen_ball (convex_ball x₀ r₁)
      ((((ha i j).mono hsub).fderiv isOpen_ball).comp_clm_unit _ (hnorm_app p) isOpen_ball)
      ((hD2u.comp_clm_unit _ (hnorm_app i) isOpen_ball).comp_clm_unit _ (hnorm_app j) isOpen_ball)
  have hb_t := exists_bilinear_jet_bound m hα1 (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)) hid
    isOpen_ball (convex_ball x₀ r₁)
    ((hu_jet.fderiv isOpen_ball).of_succ hα1 isOpen_ball (convex_ball x₀ r₁))
    (((hb.mono hsub).fderiv isOpen_ball).comp_clm_unit _ (hnorm_app p) isOpen_ball)
  have hc_t := exists_bilinear_jet_bound m hα1 (ContinuousLinearMap.mul ℝ ℝ) hnorm_mul
    isOpen_ball (convex_ball x₀ r₁)
    (((hc.mono hsub).fderiv isOpen_ball).comp_clm_unit _ (hnorm_app p) isOpen_ball)
    ((hu_jet.of_succ hα1 isOpen_ball (convex_ball x₀ r₁)).of_succ hα1 isOpen_ball
      (convex_ball x₀ r₁))
  have hsum_ij (i : Fin (n + 1)) := HasJetBound.sum Finset.univ
    (fun j _ _ hy => (ha_t i j).1.contDiffAt (isOpen_ball.mem_nhds hy)) fun j _ => ha_t i j
  have hsum := HasJetBound.sum Finset.univ
    (fun i _ _ hy => (hsum_ij i).1.contDiffAt (isOpen_ball.mem_nhds hy)) fun i _ => hsum_ij i
  refine (hf1.sub isOpen_ball ((hsum.add isOpen_ball hb_t).add isOpen_ball hc_t)).mono_const
    (NNReal.coe_le_coe.1 ?_) (le_of_eq ?_)
  · have h2le8 : (2 : ℝ) ^ m ≤ 8 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hMB : 0 ≤ (M : ℝ) * B_u := mul_nonneg M.coe_nonneg B_u.coe_nonneg
    have hcoeff : (n + 1 : ℝ) * (n + 1 : ℝ) + 2 ≤ (n + 1 : ℝ) * (n + 1 : ℝ) * 3 + 10 := by
      nlinarith
    have hpow : (2 : ℝ) ^ m * ((M : ℝ) * B_u) ≤ 8 ^ m * ((M : ℝ) * B_u) :=
      mul_le_mul_of_nonneg_right h2le8 hMB
    have hprod : ((n + 1 : ℝ) * (n + 1 : ℝ) + 2) * (2 ^ m * ((M : ℝ) * B_u)) ≤
        ((n + 1 : ℝ) * (n + 1 : ℝ) * 3 + 10) * (8 ^ m * ((M : ℝ) * B_u)) :=
      mul_le_mul hcoeff hpow (by positivity) (by positivity)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    ring

private lemma exists_higherOrder_schauder_jet {n : ℕ} (k : ℕ) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) (lam Lam : ℝ) (M : ℝ≥0) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Euc (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {b : Euc (n + 1) → Euc (n + 1)}
        {c f u : Euc (n + 1) → ℝ} {x₀ : Euc (n + 1)} {Mu Kf : ℝ≥0},
        UniformlyEllipticOn (ball x₀ R) a lam Lam →
        (∀ i j, HasJetBound k α M M (fun x => a x i j) (ball x₀ R)) →
        HasJetBound k α M M b (ball x₀ R) → HasJetBound k α M M c (ball x₀ R) →
        HasJetBound k α Kf Kf f (ball x₀ R) → LocallyContDiffHolderOn 2 α u (ball x₀ R) →
        (∀ x ∈ ball x₀ R, |u x| ≤ Mu) → EqOn (nonDivergenceOp a b c u) f (ball x₀ R) →
        HasJetBound (k + 2) α (C * (Mu + Kf)).toNNReal (C * (Mu + Kf)).toNNReal u
          (closedBall x₀ r) := by
  let E := Euc (n + 1)
  let e : Fin (n + 1) → E := fun q => EuclideanSpace.single (𝕜 := ℝ) q (1 : ℝ)
  induction k generalizing M r R with
  | zero => exact closedBall_estimate_zero hα hα1 lam Lam M hr hrR (n := n)
  | succ m ih =>
    set r₁ : ℝ := (r + R) / 2
    have hrr₁ : r < r₁ := by dsimp [r₁]; linarith
    have hr₁R : r₁ < R := by dsimp [r₁]; linarith
    obtain ⟨C_prev, hC_prev, hIH_prev⟩ := ih (3 * M) (hr.trans hrr₁) hr₁R
    obtain ⟨C_step, hC_step, hIH_step⟩ := ih (3 * M) hr hrr₁
    set C₁ : ℝ := 3 * C_prev
    set C_rhs : ℝ := C₁ + 1 + (((n + 1) * (n + 1) : ℕ) * 3 + 10) * 8 ^ m * M * C₁
    set C_fin : ℝ := max 1 ((n + 1 : ℝ) * (C_step * C_rhs))
    refine ⟨C_fin, by positivity, fun {a b c f u x₀ Mu Kf} hEll ha hb hc hf hu hMu heq => ?_⟩
    have hsub : ball x₀ r₁ ⊆ ball x₀ R := ball_subset_ball hr₁R.le
    have hcb : closedBall x₀ r ⊆ ball x₀ r₁ := closedBall_subset_ball hrr₁
    have hdn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : E → A} {Mg : ℝ≥0}
        (hg : HasJetBound (m + 1) α Mg Mg g (ball x₀ R)) :
        HasJetBound m α (3 * Mg) (3 * Mg) g (ball x₀ R) :=
      (hg.of_succ hα1.le isOpen_ball (convex_ball x₀ R)).mono_const
        (le_mul_of_one_le_left zero_le (by norm_num)) le_rfl
    have hprev := hIH_prev (Kf := 3 * Kf) hEll (fun i j => hdn (ha i j)) (hdn hb) (hdn hc)
      (hdn hf) hu hMu heq
    let B_u : ℝ≥0 := (C₁ * (Mu + Kf)).toNNReal
    have hB_u_eq : (B_u : ℝ) = C₁ * (Mu + Kf) := Real.coe_toNNReal _ (by positivity)
    have hB_le : (C_prev * (Mu + 3 * Kf)).toNNReal ≤ B_u :=
      Real.toNNReal_le_toNNReal (by dsimp [C₁]; nlinarith [Mu.coe_nonneg, Kf.coe_nonneg, hC_prev])
    have hprev' := hprev.mono_const hB_le hB_le
    have hu_reg : LocallyContDiffHolderOn (m + 3) α u (ball x₀ R) :=
      locallyContDiffHolderOn_add_two_of_elliptic hα hα1 isOpen_ball
        (fun x hx => ⟨lam, hEll.pos, fun ξ => hEll.lower_bound hx ξ⟩) (m + 1)
        (fun i j => (ha i j).isLocally) hb.isLocally hc.isLocally hf.isLocally hu heq
    have hstep (p : Fin (n + 1)) : HasJetBound (m + 2) α (C_step * C_rhs * (Mu + Kf)).toNNReal
          (C_step * C_rhs * (Mu +
            Kf)).toNNReal (fun y => fderiv ℝ u y (e p)) (closedBall x₀ r) := by
      let Kf_p : ℝ≥0 := Kf + (((n + 1) * (n + 1) : ℕ) * 3 + 10) * 8 ^ m * M * B_u
      have hat1 {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : E → A} {y : E}
          (hy : y ∈ ball x₀ r₁) (hg : ContDiffOn ℝ (m + 1) g (ball x₀ R)) : ContDiffAt ℝ 1 g y :=
        (hg.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).of_le
          (by exact_mod_cast (by omega : 1 ≤ m + 1))
      have hres := hIH_step (Kf := Kf_p) (hEll.mono_set hsub) (fun i j => (hdn (ha i j)).mono hsub)
        ((hdn hb).mono hsub) ((hdn hc).mono hsub)
        (higherOrder_step_rhs_bounds hα1.le hr₁R ha hb hc hf hprev' p)
        (((locallyContDiffHolderOn_fderiv_apply isOpen_ball hu_reg (e p)).of_le hα1.le
          (by omega) isOpen_ball).mono hsub)
        (fun y hy => by
          rw [← Real.norm_eq_abs]; refine ((fderiv ℝ u y).le_opNorm (e p)).trans ?_
          rw [show ‖e p‖ = 1 by dsimp only [e]; rw [PiLp.norm_single, norm_one], mul_one]
          simpa only [norm_iteratedFDeriv_one, ← hB_u_eq] using
            hprev'.2.1 1 (by omega) y (ball_subset_closedBall hy))
        (fun y hy => nonDivergenceOp_fderiv_apply (fun i j => hat1 hy (ha i j).1) (hat1 hy hb.1)
          (hat1 hy hc.1) ((hu_reg.1.contDiffAt (isOpen_ball.mem_nhds (hsub hy))).of_le
            (by exact_mod_cast (by omega : 3 ≤ m + 3)))
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hsub hy)) fun z hz => heq hz))
      have hB_Kf : C_step * (B_u + Kf_p) ≤ C_step * C_rhs * (Mu + Kf) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC_step
        have hdiff : C_rhs * (Mu + Kf) - (B_u + Kf_p) = Mu := by
          dsimp [Kf_p, C_rhs]; push_cast; rw [hB_u_eq]; ring
        linarith [Mu.coe_nonneg]
      exact hres.mono_const (Real.toNNReal_le_toNNReal hB_Kf) (Real.toNNReal_le_toNNReal hB_Kf)
    let T_p (p : Fin (n + 1)) : ℝ →L[ℝ] (E →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRightL ℝ E ℝ (EuclideanSpace.proj p)
    have hT_norm (p : Fin (n + 1)) : ‖T_p p‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
      rw [one_mul, ContinuousLinearMap.smulRightL_apply_apply]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, PiLp.proj_apply, mul_comm ‖c‖]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le ξ p) (norm_nonneg c)
    have hu_p_cd (p : Fin (n + 1)) :
        ContDiffOn ℝ (m + 2) (fun y => fderiv ℝ u y (e p)) (ball x₀ r₁) :=
      ((locallyContDiffHolderOn_fderiv_apply isOpen_ball hu_reg (e p)).1).mono hsub
    have hDu_jet := HasJetBound.sum Finset.univ
      (fun p _ _ hy => ((T_p p).contDiff.comp_contDiffOn (hu_p_cd p)).contDiffAt
        (isOpen_ball.mem_nhds (hcb hy)))
      fun p _ => (hstep p).comp_clm_unit_at (T_p p) (hT_norm p)
        (fun _ hy => (hu_p_cd p).contDiffAt (isOpen_ball.mem_nhds (hcb hy)))
    rw [show (fun x => ∑ i : Fin (n + 1), (⇑(T_p i) ∘ fun y => fderiv ℝ u y (e i)) x) =
        fderiv ℝ u from funext fun y => (fderiv_eq_sum_smulRightL_proj u y).symm] at hDu_jet
    have hDu_bd : ∑ _p : Fin (n + 1), (C_step * C_rhs * (Mu + Kf)).toNNReal ≤
        (C_fin * (Mu + Kf)).toNNReal := NNReal.coe_le_coe.1 <| by
      have h0 : 0 ≤ C_step * C_rhs := mul_nonneg hC_step (by positivity)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        NNReal.coe_mul, NNReal.coe_natCast]
      rw [Real.coe_toNNReal _ (mul_nonneg h0 (by positivity))]
      have hmul : ((n + 1 : ℕ) : ℝ) * (C_step * C_rhs * (Mu + Kf)) =
          ((n + 1 : ℝ) * (C_step * C_rhs)) * (Mu + Kf) := by push_cast; ring
      rw [hmul]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
        (Real.le_coe_toNNReal _)
    have hDu_fin := hDu_jet.mono_const hDu_bd hDu_bd
    refine ⟨hu_reg.1.mono (closedBall_subset_ball hrR), fun j hj x hx => ?_,
      TauCeti.holderOnWith_iteratedFDeriv_succ_iff.2 hDu_fin.2.2⟩
    rcases j with _ | s
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact ((hMu x (hsub (hcb hx))).trans (by
        nlinarith [Mu.coe_nonneg, Kf.coe_nonneg, show (1 : ℝ) ≤ C_fin from le_max_left _ _])).trans
        (Real.le_coe_toNNReal _)
    · rw [← norm_iteratedFDeriv_fderiv]
      exact hDu_fin.2.1 s (Nat.le_of_succ_le_succ hj) x hx

/-- **Quantitative higher-order interior Schauder estimate on concentric balls.**
For any `k : ℕ`, `0 < α < 1`, ellipticity bounds `lam, Lam`, coefficient `C^{k,α}` bound `M`,
and radii `0 < r < R`, there exists `C ≥ 0` depending only on `n, k, α, lam, Lam, M, r, R`
such that every local `C^{2,α}` solution `u` of `nonDivergenceOp a b c u = f` on `ball x₀ R`
satisfies `‖u‖_{C^{k+2,α}(closedBall x₀ r)} ≤
  C (‖u‖_{L^∞(ball x₀ R)} + ‖f‖_{C^{k,α}(ball x₀ R)})`. -/
theorem exists_higherOrder_schauder_closedBall_estimate
    {n : ℕ} (k : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (lam Lam : ℝ) (M : ℝ≥0) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {c f u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
        {Mu Kf : ℝ≥0}, UniformlyEllipticOn (ball x₀ R) a lam Lam →
        (∀ i j, ContDiffOn ℝ k (fun x => a x i j) (ball x₀ R)) →
        (∀ i j, ∀ j' ≤ k, ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ j' (fun y => a y i j) x‖ ≤ M) →
        (∀ i j, HolderOnWith M α (iteratedFDeriv ℝ k (fun x => a x i j)) (ball x₀ R)) →
        ContDiffOn ℝ k b (ball x₀ R) →
        (∀ j' ≤ k, ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ j' b x‖ ≤ M) →
        HolderOnWith M α (iteratedFDeriv ℝ k b) (ball x₀ R) → ContDiffOn ℝ k c (ball x₀ R) →
        (∀ j' ≤ k, ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ j' c x‖ ≤ M) →
        HolderOnWith M α (iteratedFDeriv ℝ k c) (ball x₀ R) → ContDiffOn ℝ k f (ball x₀ R) →
        (∀ j' ≤ k, ∀ x ∈ ball x₀ R, ‖iteratedFDeriv ℝ j' f x‖ ≤ Kf) →
        HolderOnWith Kf α (iteratedFDeriv ℝ k f) (ball x₀ R) →
        LocallyContDiffHolderOn 2 α u (ball x₀ R) → (∀ x ∈ ball x₀ R, |u x| ≤ Mu) →
        EqOn (nonDivergenceOp a b c u) f (ball x₀ R) →
        (∀ j ≤ k + 2, ∀ x ∈ closedBall x₀ r, ‖iteratedFDeriv ℝ j u x‖ ≤ C * (Mu + Kf)) ∧
          HolderOnWith (C * (Mu + Kf)).toNNReal α
            (iteratedFDeriv ℝ (k + 2) u) (closedBall x₀ r) := by
  obtain ⟨C, hC, hJet⟩ := exists_higherOrder_schauder_jet k hα hα1 lam Lam M hr hrR (n := n)
  refine ⟨C, hC, fun hEll ha ha_bd ha_hol hb hb_bd hb_hol hc hc_bd hc_hol
      hf hf_bd hf_hol hu hMu heq => ?_⟩
  have h := hJet hEll (fun i j => ⟨ha i j, ha_bd i j, ha_hol i j⟩)
    ⟨hb, hb_bd, hb_hol⟩ ⟨hc, hc_bd, hc_hol⟩ ⟨hf, hf_bd, hf_hol⟩ hu hMu heq
  exact ⟨fun j hj x hx => (h.2.1 j hj x hx).trans_eq
    (Real.coe_toNNReal _ (mul_nonneg hC (by positivity))), h.2.2⟩

/-- Non-degenerate concrete elliptic witness on the unit ball in
`EuclideanSpace ℝ (Fin (n + 1))`, witnessing uniform ellipticity of the identity matrix with
bounds `(1, 1)`, the PDE identity for `nonDivergenceOp`, `0 ∈ ball 0 1`, and `C^{k+2,1/2}` / `C^∞`
regularity. -/
theorem concrete_quadratic_elliptic_witness (n k : ℕ) :
    UniformlyEllipticOn (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        (fun _ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 1 1 ∧
      EqOn (nonDivergenceOp (fun _ => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
          (fun x => x) (fun _ => 1) (fun x => ‖x‖ ^ 2))
        (fun x => 2 * ((n + 1 : ℕ) : ℝ) + 3 * ‖x‖ ^ 2) (ball 0 1) ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ ball 0 1 ∧
      LocallyContDiffHolderOn (k + 2) (1 / 2 : ℝ≥0)
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖ ^ 2) (ball 0 1) ∧
      ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖ ^ 2) (ball 0 1) := by
  let E := Euc (n + 1); let a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun _ => 1
  let b : E → E := fun x => x; let c : E → ℝ := fun _ => 1
  let u : E → ℝ := fun x => ‖x‖ ^ 2
  let f : E → ℝ := fun x => 2 * ((n + 1 : ℕ) : ℝ) + 3 * ‖x‖ ^ 2
  have hu_inf : ContDiff ℝ ∞ u := contDiff_norm_sq ℝ
  have hf_inf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul hu_inf)
  have hα0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hell : ∀ x ∈ ball (0 : E) 1, ∃ lam : ℝ, 0 < lam ∧
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := fun _ _ =>
    ⟨1, one_pos, fun ξ => by simp only [a, toQuadraticForm'_one, one_mul, le_rfl]⟩
  have heq : EqOn (nonDivergenceOp a b c u) f (ball (0 : E) 1) := fun x _ => by
    have hd1 : fderiv ℝ u x x = 2 * ‖x‖ ^ 2 := by
      simp [u, fderiv_norm_sq_apply]
    have hd2 (i : Fin (n + 1)) : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) = 2 := by
      rw [show fderiv ℝ u = ⇑((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) from by
        ext y v; simp [u, fderiv_norm_sq_apply, innerSL_apply_apply],
        ContinuousLinearMap.fderiv]
      rw [smul_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
        PiLp.norm_single, norm_one]
      norm_num
    simp only [nonDivergenceOp_apply, a, b, c, f, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hd2, hd1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hu2 : LocallyContDiffHolderOn 2 (1 / 2 : ℝ≥0) u (ball (0 : E) 1) :=
    LocallyContDiffHolderOn.of_contDiffOn_infty 2 hα1.le isOpen_ball hu_inf.contDiffOn
  let loc {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : E → A}
      (hg : ContDiff ℝ ∞ g) : LocallyContDiffHolderOn k (1 / 2 : ℝ≥0) g (ball (0 : E) 1) :=
    LocallyContDiffHolderOn.of_contDiffOn_infty k hα1.le isOpen_ball hg.contDiffOn
  refine ⟨uniformlyEllipticOn_const_one_one (n := Fin (n + 1)) (ball (0 : E) 1), heq,
    mem_ball_self zero_lt_one,
    locallyContDiffHolderOn_add_two_of_elliptic hα0 hα1 isOpen_ball hell k
      (fun i j => LocallyContDiffHolderOn.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j) _)
      (loc contDiff_id) (LocallyContDiffHolderOn.const (1 : ℝ) _) (loc hf_inf) hu2 heq,
    contDiffOn_infty_of_elliptic hα0 hα1 isOpen_ball hell
      (fun _ _ => contDiffOn_const) contDiff_id.contDiffOn contDiffOn_const hf_inf.contDiffOn
      hu2 heq⟩

end HigherOrder

end PDE.Schauder

end
