/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.WassersteinDRO.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Linear Pushforward and Orthomonotone Projection for Translation-Invariant Ambiguity Sets

Reusable transport theory for linear pushforwards and Moore–Penrose preimage lifts of
translation-invariant optimal-transport ambiguity sets on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι` (Kuhn–Esfahani–Nguyen–Shafieezadeh-Abadeh, *Wasserstein distributionally
robust optimization: theory and applications in machine learning*, Proposition 3.4 / Section 3):

1. **Orthomonotonicity**: `Optimization.IsOrthomonotone` on `EuclideanSpace ℝ ι → ℝ`
   (`0 ≤ c 0` and `c x₁ ≤ c (x₁ + x₂)` whenever `inner ℝ x₁ x₂ = 0`), nonnegativity,
   orthomonotonicity of the Euclidean norm `‖·‖`, and orthogonal projection inequality
   `c ((A.pinv * A).toEuclideanLin z) ≤ c z` via the Moore–Penrose Hermitian projection
   `A.pinv * A`.
2. **Translation-invariant transport discrepancies and ambiguity balls**:
   `Optimization.translationTransportEDist c p Q P := TauCeti.transportCost (fun z ↦
   ENNReal.ofReal (c (z.1 - z.2)) ^ p) Q P ^ (1 / p)` (coinciding with `TauCeti.wassersteinEDist`
   when `c = norm` and `0 < p`), together with `Optimization.translationAmbiguityBall`,
   `Optimization.translationAmbiguityBallUniv`, and `Optimization.translationAmbiguityBallMemLpTwo`,
   monotonicity/antitonicity APIs, and exact shift equivariance under `Measure.map (b + ·)`.
3. **Linear pushforward equality and operator-norm bounds**:
   - Universal outer inclusion:
     `A_\# \mathbb{B}_{\varepsilon, p}^{c, \mathcal{S}}(P) \subseteq
     \mathbb{B}_{\varepsilon, p}^{c \circ A^\dagger, \mathcal{S}'}(A_\# P)`
     for orthomonotone measurable `c` and `0 < p` (both on `Univ` and on `MemLp id 2`), proved via
     the pushforward coupling along `A × A` and `Optimization.IsOrthomonotone.pinv_mul_le`.
   - Exact equality for surjective `A` (`Function.Injective A.vecMul`, equivalently
     `A.rank = Fintype.card κ`) and orthomonotone lower semicontinuous `c`, both on `Univ` and on
     `MemLp id 2`, proved via optimal coupling attainment on the Polish Borel space
     `EuclideanSpace ℝ κ`, standard Borel gluing
     (`MeasureTheory.Measure.exists_glue_of_standardBorel_right`), and the Moore–Penrose
     preimage lift `(y, y', x) ↦ x + A.pinv (y - A x)`.
   - Operator-norm comparison: `‖A‖`-scaled Euclidean Wasserstein ball inclusion
     `translationAmbiguityBallUniv (norm ∘ A.pinv.toEuclideanLin)` into
     `translationAmbiguityBallUniv norm` (and on `MemLp id 2`) when `Function.Injective A.vecMul`,
     together with `‖A‖`-Lipschitz pushforward contraction without rank assumptions.
4. **Non-vacuity and sharpness witnesses**: active `Fin 2 → Fin 1` orthogonal-projection
   equality witness for `A = !![1, 0]`, strict inclusion counterexample for non-orthomonotone
   `c x = ‖B x‖`, and failure of equality / squared-norm bound for non-surjective `A = 0` and
   `A = (1 / 2) • 1`.

## Main declarations

- `Optimization.IsOrthomonotone`, `Optimization.isOrthomonotone_def`,
  `Optimization.isOrthomonotone_iff`, `Optimization.IsOrthomonotone.nonneg`,
  `Optimization.IsOrthomonotone.le_add_of_inner_eq_zero`, `Optimization.isOrthomonotone_norm`,
  `Optimization.IsOrthomonotone.pinv_mul_le`.
- `Optimization.translationTransportEDist`, `Optimization.translationTransportEDist_def`,
  `Optimization.translationTransportEDist_apply`,
  `Optimization.translationTransportEDist_norm_eq_wassersteinEDist`,
  `Optimization.translationAmbiguityBall`, `Optimization.translationAmbiguityBall_def`,
  `Optimization.mem_translationAmbiguityBall_iff`,
  `Optimization.translationAmbiguityBallUniv`, `Optimization.translationAmbiguityBallUniv_def`,
  `Optimization.mem_translationAmbiguityBallUniv_iff`,
  `Optimization.translationAmbiguityBallMemLpTwo`,
  `Optimization.translationAmbiguityBallMemLpTwo_def`,
  `Optimization.mem_translationAmbiguityBallMemLpTwo_iff`,
  `Optimization.translationAmbiguityBall_mono_radius`,
  `Optimization.translationAmbiguityBall_mono_set`,
  `Optimization.translationAmbiguityBall_anti_cost`,
  `Optimization.translationTransportEDist_map_add_left`,
  `Optimization.image_map_add_left_translationAmbiguityBallUniv`,
  `Optimization.image_map_add_left_translationAmbiguityBallMemLpTwo`.
- `Optimization.mul_pinv_of_vecMul_injective`,
  `Optimization.l2_opNorm_pos_of_vecMul_injective`,
  `Optimization.norm_le_l2_opNorm_mul_norm_pinv`,
  `Optimization.image_map_translationAmbiguityBallUniv_subset`,
  `Optimization.image_map_translationAmbiguityBallMemLpTwo_subset`,
  `Optimization.image_map_translationAmbiguityBallUniv_eq`,
  `Optimization.image_map_translationAmbiguityBallMemLpTwo_eq`,
  `Optimization.translationAmbiguityBallUniv_pinv_subset_norm`,
  `Optimization.translationAmbiguityBallMemLpTwo_pinv_subset_norm`,
  `Optimization.image_map_translationAmbiguityBallUniv_norm_subset`,
  `Optimization.image_map_translationAmbiguityBallMemLpTwo_norm_subset`.
- `Optimization.orthomonotone_proj_finTwo_witness`,
  `Optimization.linear_pushforward_equality_finTwo_to_finOne_witness`,
  `Optimization.linear_pushforward_strict_of_not_orthomonotone_witness`,
  `Optimization.linear_pushforward_strict_of_not_surjective_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Optimization

/-! ### 1. Orthomonotonicity on Euclidean spaces -/

section Orthomonotone

variable {ι : Type*} [Fintype ι]

/-- A real-valued cost `c : EuclideanSpace ℝ ι → ℝ` is **orthomonotone** if `0 ≤ c 0` and
`c x₁ ≤ c (x₁ + x₂)` whenever `x₁` and `x₂` are orthogonal (`inner ℝ x₁ x₂ = 0`). -/
@[expose] def IsOrthomonotone (c : EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 ≤ c 0 ∧ ∀ x₁ x₂ : EuclideanSpace ℝ ι, inner ℝ x₁ x₂ = 0 → c x₁ ≤ c (x₁ + x₂)

/-- Definitional unfolding of `Optimization.IsOrthomonotone`. -/
theorem isOrthomonotone_def (c : EuclideanSpace ℝ ι → ℝ) :
    IsOrthomonotone c =
      (0 ≤ c 0 ∧ ∀ x₁ x₂ : EuclideanSpace ℝ ι, inner ℝ x₁ x₂ = 0 → c x₁ ≤ c (x₁ + x₂)) :=
  rfl

/-- Characterization of `Optimization.IsOrthomonotone`. -/
theorem isOrthomonotone_iff (c : EuclideanSpace ℝ ι → ℝ) :
    IsOrthomonotone c ↔
      0 ≤ c 0 ∧ ∀ x₁ x₂ : EuclideanSpace ℝ ι, inner ℝ x₁ x₂ = 0 → c x₁ ≤ c (x₁ + x₂) :=
  Iff.rfl

/-- Every orthomonotone cost function is nonnegative everywhere (`inner ℝ 0 x = 0`). -/
theorem IsOrthomonotone.nonneg {c : EuclideanSpace ℝ ι → ℝ} (hc : IsOrthomonotone c)
    (x : EuclideanSpace ℝ ι) : 0 ≤ c x := by
  have h0 := hc.2 0 x (by simp)
  rw [zero_add] at h0
  exact hc.1.trans h0

/-- Monotonicity of an orthomonotone cost under adding an orthogonal vector. -/
theorem IsOrthomonotone.le_add_of_inner_eq_zero {c : EuclideanSpace ℝ ι → ℝ}
    (hc : IsOrthomonotone c) {x₁ x₂ : EuclideanSpace ℝ ι} (h : inner ℝ x₁ x₂ = 0) :
    c x₁ ≤ c (x₁ + x₂) :=
  hc.2 x₁ x₂ h

/-- The Euclidean norm `‖·‖` on `EuclideanSpace ℝ ι` is orthomonotone. -/
theorem isOrthomonotone_norm : IsOrthomonotone (norm : EuclideanSpace ℝ ι → ℝ) := by
  refine ⟨by simp, fun x₁ x₂ h ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg x₁) (norm_nonneg (x₁ + x₂))).mp ?_
  rw [norm_add_sq_real, h, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg ‖x₂‖)

end Orthomonotone

section OrthomonotoneProjection

/-- **Moore–Penrose orthogonal projection inequality**: for any orthomonotone cost `c` on
`EuclideanSpace ℝ ι` and any matrix `A : Matrix κ ι ℝ`, evaluating `c` at the orthogonal
projection `A.pinv (A z)` onto the row space of `A` never exceeds `c z`. -/
theorem IsOrthomonotone.pinv_mul_le {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {c : EuclideanSpace ℝ ι → ℝ} (hc : IsOrthomonotone c) (A : Matrix κ ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    c ((A.pinv * A).toEuclideanLin z) ≤ c z := by
  let P : Matrix ι ι ℝ := A.pinv * A
  let x₁ : EuclideanSpace ℝ ι := P.toEuclideanLin z
  let x₂ : EuclideanSpace ℝ ι := z - x₁
  have hP_herm : P.IsHermitian := Matrix.isHermitian_pinv_mul A
  have hP_idem : P * P = P :=
    (Matrix.isMinNormInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right
  have hx1_idem : P.toEuclideanLin x₁ = x₁ := by
    dsimp [x₁]
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, hP_idem]
  have hPx2 : P.toEuclideanLin x₂ = 0 := by
    dsimp [x₂]
    rw [map_sub, hx1_idem, sub_self]
  have hinner : inner ℝ x₁ x₂ = 0 := by
    have hadj : P.toEuclideanLin.adjoint = P.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP_herm.eq]
    calc
      inner ℝ x₁ x₂ = inner ℝ (P.toEuclideanLin z) x₂ := rfl
      _ = inner ℝ z (P.toEuclideanLin.adjoint x₂) := (LinearMap.adjoint_inner_right _ _ _).symm
      _ = inner ℝ z (P.toEuclideanLin x₂) := by rw [hadj]
      _ = inner ℝ z 0 := by rw [hPx2]
      _ = 0 := inner_zero_right z
  simpa [x₁, x₂, add_sub_cancel] using hc.le_add_of_inner_eq_zero hinner

end OrthomonotoneProjection

/-! ### 2. Translation-invariant transport discrepancies and ambiguity balls -/

section TranslationBall

private lemma measurable_add_left {ι : Type*} (b : EuclideanSpace ℝ ι) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ b + x) := by
  have hpi : Measurable (fun x : EuclideanSpace ℝ ι ↦ fun i : ι ↦ b i + x i) :=
    Measurable.of_eval fun i ↦
      measurable_const.add ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
  exact (WithLp.measurable_toLp 2 _).comp hpi

section Core

variable {ι : Type*}

/-- The translation-invariant `p`-order optimal-transport discrepancy between measures `Q` and `P`
on `EuclideanSpace ℝ ι` with ground cost `c : EuclideanSpace ℝ ι → ℝ`:
`(TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c (z.1 - z.2)) ^ p) Q P) ^ (1 / p)`. -/
@[expose] def translationTransportEDist (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (Q P : Measure (EuclideanSpace ℝ ι)) : ℝ≥0∞ :=
  TauCeti.transportCost (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    ENNReal.ofReal (c (z.1 - z.2)) ^ p) Q P ^ (1 / p)

/-- Definitional unfolding of `Optimization.translationTransportEDist`. -/
theorem translationTransportEDist_def (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ) :
    translationTransportEDist c p = fun Q P ↦
      TauCeti.transportCost (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (c (z.1 - z.2)) ^ p) Q P ^ (1 / p) :=
  rfl

/-- Evaluation formula for `Optimization.translationTransportEDist`. -/
@[simp, grind =]
theorem translationTransportEDist_apply (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (Q P : Measure (EuclideanSpace ℝ ι)) :
    translationTransportEDist c p Q P =
      TauCeti.transportCost (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (c (z.1 - z.2)) ^ p) Q P ^ (1 / p) :=
  rfl

/-- The translation-invariant optimal-transport ambiguity ball of radius `ε` around `P`
restricted to a structural ambiguity class `S : Set (Measure (EuclideanSpace ℝ ι))`:
`{Q ∈ S | IsProbabilityMeasure Q ∧ translationTransportEDist c p Q P ≤ ENNReal.ofReal ε}`. -/
@[expose] def translationAmbiguityBall (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (S : Set (Measure (EuclideanSpace ℝ ι))) (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    Set (Measure (EuclideanSpace ℝ ι)) :=
  {Q | Q ∈ S ∧ IsProbabilityMeasure Q ∧
    translationTransportEDist c p Q P ≤ ENNReal.ofReal ε}

/-- Definitional unfolding of `Optimization.translationAmbiguityBall`. -/
theorem translationAmbiguityBall_def (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (S : Set (Measure (EuclideanSpace ℝ ι))) (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    translationAmbiguityBall c p S P ε =
      {Q | Q ∈ S ∧ IsProbabilityMeasure Q ∧
        translationTransportEDist c p Q P ≤ ENNReal.ofReal ε} :=
  rfl

/-- Membership characterization for `Optimization.translationAmbiguityBall`. -/
@[simp, grind =]
theorem mem_translationAmbiguityBall_iff {c : EuclideanSpace ℝ ι → ℝ} {p : ℝ}
    {S : Set (Measure (EuclideanSpace ℝ ι))} {P : Measure (EuclideanSpace ℝ ι)} {ε : ℝ}
    {Q : Measure (EuclideanSpace ℝ ι)} :
    Q ∈ translationAmbiguityBall c p S P ε ↔
      Q ∈ S ∧ IsProbabilityMeasure Q ∧
        translationTransportEDist c p Q P ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- Unconstrained (`S = Set.univ`) translation-invariant optimal-transport ambiguity ball. -/
@[expose] def translationAmbiguityBallUniv (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) : Set (Measure (EuclideanSpace ℝ ι)) :=
  translationAmbiguityBall c p Set.univ P ε

/-- Definitional unfolding of `Optimization.translationAmbiguityBallUniv`. -/
theorem translationAmbiguityBallUniv_def (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    translationAmbiguityBallUniv c p P ε = translationAmbiguityBall c p Set.univ P ε :=
  rfl

/-- Membership characterization for `Optimization.translationAmbiguityBallUniv`. -/
@[simp, grind =]
theorem mem_translationAmbiguityBallUniv_iff {c : EuclideanSpace ℝ ι → ℝ} {p : ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} {ε : ℝ} {Q : Measure (EuclideanSpace ℝ ι)} :
    Q ∈ translationAmbiguityBallUniv c p P ε ↔
      IsProbabilityMeasure Q ∧ translationTransportEDist c p Q P ≤ ENNReal.ofReal ε := by
  simp [translationAmbiguityBallUniv_def]

/-- Enlarging the radius `ε` enlarges `Optimization.translationAmbiguityBall`. -/
theorem translationAmbiguityBall_mono_radius (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (S : Set (Measure (EuclideanSpace ℝ ι))) (P : Measure (EuclideanSpace ℝ ι))
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    translationAmbiguityBall c p S P ε₁ ⊆ translationAmbiguityBall c p S P ε₂ := fun _ hQ ↦
  ⟨hQ.1, hQ.2.1, hQ.2.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- Enlarging the structural ambiguity set `S` enlarges `Optimization.translationAmbiguityBall`. -/
theorem translationAmbiguityBall_mono_set (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    {S₁ S₂ : Set (Measure (EuclideanSpace ℝ ι))} (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ)
    (hS : S₁ ⊆ S₂) :
    translationAmbiguityBall c p S₁ P ε ⊆ translationAmbiguityBall c p S₂ P ε := fun _ hQ ↦
  ⟨hS hQ.1, hQ.2.1, hQ.2.2⟩

/-- Pointwise decreasing the ground cost `c` (when `0 ≤ p`) enlarges
`Optimization.translationAmbiguityBall`. -/
theorem translationAmbiguityBall_anti_cost {c₁ c₂ : EuclideanSpace ℝ ι → ℝ} (hc : c₂ ≤ c₁)
    {p : ℝ} (hp : 0 ≤ p) (S : Set (Measure (EuclideanSpace ℝ ι)))
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    translationAmbiguityBall c₁ p S P ε ⊆ translationAmbiguityBall c₂ p S P ε := by
  intro Q hQ
  refine ⟨hQ.1, hQ.2.1, le_trans ?_ hQ.2.2⟩
  rw [translationTransportEDist_apply, translationTransportEDist_apply]
  refine ENNReal.rpow_le_rpow (TauCeti.transportCost_mono fun z ↦ ?_) (by positivity)
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hc (z.1 - z.2))) hp

/-- Exact translation invariance of `Optimization.translationTransportEDist` under simultaneous
shift `x ↦ b + x` of both marginals. -/
theorem translationTransportEDist_map_add_left (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (Q P : Measure (EuclideanSpace ℝ ι)) (b : EuclideanSpace ℝ ι) :
    translationTransportEDist c p (Q.map (b + ·)) (P.map (b + ·)) =
      translationTransportEDist c p Q P := by
  let e : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    ⟨Equiv.addLeft b, measurable_add_left b, measurable_add_left (-b)⟩
  have he : (⇑e : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = (b + ·) := rfl
  rw [translationTransportEDist_apply, translationTransportEDist_apply, ← he,
    ← TauCeti.transportCost_comp_prodMap e e Q P]
  have hfun : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (c (e z.1 - e z.2)) ^ p) =
      fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c (z.1 - z.2)) ^ p := by
    funext z; simp [he]
  rw [hfun]

/-- **Translation equivariance on `Univ`**: pushing `Optimization.translationAmbiguityBallUniv`
forward by `x ↦ b + x` produces `translationAmbiguityBallUniv c p (P.map (b + ·)) ε`. -/
theorem image_map_add_left_translationAmbiguityBallUniv (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (P : Measure (EuclideanSpace ℝ ι)) (b : EuclideanSpace ℝ ι) (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map (b + ·)) ''
        translationAmbiguityBallUniv c p P ε =
      translationAmbiguityBallUniv c p (P.map (b + ·)) ε := by
  ext R
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rw [mem_translationAmbiguityBallUniv_iff] at hQ ⊢
    have : IsProbabilityMeasure Q := hQ.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_add_left b).aemeasurable).mpr
      inferInstance, ?_⟩
    rw [translationTransportEDist_map_add_left]
    exact hQ.2
  · intro hR
    rw [mem_translationAmbiguityBallUniv_iff] at hR
    have : IsProbabilityMeasure R := hR.1
    refine ⟨R.map ((-b) + ·), ?_, ?_⟩
    · rw [mem_translationAmbiguityBallUniv_iff]
      refine ⟨(Measure.isProbabilityMeasure_map_iff
        (measurable_add_left (-b)).aemeasurable).mpr inferInstance, ?_⟩
      have hback : translationTransportEDist c p (R.map ((-b) + ·)) P =
          translationTransportEDist c p R (P.map (b + ·)) := by
        rw [← translationTransportEDist_map_add_left c p (R.map ((-b) + ·)) P b,
          Measure.map_map (measurable_add_left b) (measurable_add_left (-b))]
        simp
      rw [hback]
      exact hR.2
    · dsimp only
      rw [Measure.map_map (measurable_add_left b) (measurable_add_left (-b))]
      simp

end Core

section FiniteDim

variable {ι : Type*} [Fintype ι]

/-- When `c = norm` and `0 < p`, `Optimization.translationTransportEDist` coincides with
`TauCeti.wassersteinEDist (ENNReal.ofReal p)`. -/
theorem translationTransportEDist_norm_eq_wassersteinEDist {p : ℝ} (hp : 0 < p)
    (Q P : Measure (EuclideanSpace ℝ ι)) :
    translationTransportEDist (norm : EuclideanSpace ℝ ι → ℝ) p Q P =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) Q P := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have htop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hcost : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal ‖z.1 - z.2‖ ^ p) =
      fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        edist z.1 z.2 ^ (ENNReal.ofReal p).toReal := by
    funext z
    rw [ENNReal.toReal_ofReal hp.le, edist_dist, dist_eq_norm]
  rw [translationTransportEDist_apply, hcost,
    ← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp_ne htop Q P,
    ← ENNReal.rpow_mul, ENNReal.toReal_ofReal hp.le, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Second-moment-constrained (`S = {Q | MemLp id 2 Q}`) translation-invariant ambiguity ball. -/
@[expose] def translationAmbiguityBallMemLpTwo (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) : Set (Measure (EuclideanSpace ℝ ι)) :=
  translationAmbiguityBall c p {Q | MemLp id 2 Q} P ε

/-- Definitional unfolding of `Optimization.translationAmbiguityBallMemLpTwo`. -/
theorem translationAmbiguityBallMemLpTwo_def (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    translationAmbiguityBallMemLpTwo c p P ε =
      translationAmbiguityBall c p {Q | MemLp id 2 Q} P ε :=
  rfl

/-- Membership characterization for `Optimization.translationAmbiguityBallMemLpTwo`. -/
@[simp, grind =]
theorem mem_translationAmbiguityBallMemLpTwo_iff {c : EuclideanSpace ℝ ι → ℝ} {p : ℝ}
    {P : Measure (EuclideanSpace ℝ ι)} {ε : ℝ} {Q : Measure (EuclideanSpace ℝ ι)} :
    Q ∈ translationAmbiguityBallMemLpTwo c p P ε ↔
      MemLp id 2 Q ∧ IsProbabilityMeasure Q ∧
        translationTransportEDist c p Q P ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- **Translation equivariance on `MemLp id 2`**: pushing
`Optimization.translationAmbiguityBallMemLpTwo` forward by `x ↦ b + x` produces
`translationAmbiguityBallMemLpTwo c p (P.map (b + ·)) ε`. -/
theorem image_map_add_left_translationAmbiguityBallMemLpTwo (c : EuclideanSpace ℝ ι → ℝ) (p : ℝ)
    (P : Measure (EuclideanSpace ℝ ι)) (b : EuclideanSpace ℝ ι) (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map (b + ·)) ''
        translationAmbiguityBallMemLpTwo c p P ε =
      translationAmbiguityBallMemLpTwo c p (P.map (b + ·)) ε := by
  ext R
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    rw [mem_translationAmbiguityBallMemLpTwo_iff] at hQ ⊢
    have : IsProbabilityMeasure Q := hQ.2.1
    have hmemQ : MemLp (fun x : EuclideanSpace ℝ ι ↦ b + x) 2 Q :=
      (memLp_const (p := (2 : ℝ≥0∞)) b).add hQ.1
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_add_left b).aemeasurable).mpr hmemQ,
      (Measure.isProbabilityMeasure_map_iff (measurable_add_left b).aemeasurable).mpr inferInstance,
      ?_⟩
    rw [translationTransportEDist_map_add_left]
    exact hQ.2.2
  · intro hR
    rw [mem_translationAmbiguityBallMemLpTwo_iff] at hR
    have : IsProbabilityMeasure R := hR.2.1
    have hmemR : MemLp (fun x : EuclideanSpace ℝ ι ↦ (-b) + x) 2 R :=
      (memLp_const (p := (2 : ℝ≥0∞)) (-b)).add hR.1
    refine ⟨R.map ((-b) + ·), ?_, ?_⟩
    · rw [mem_translationAmbiguityBallMemLpTwo_iff]
      refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id
          (measurable_add_left (-b)).aemeasurable).mpr hmemR,
        (Measure.isProbabilityMeasure_map_iff
          (measurable_add_left (-b)).aemeasurable).mpr inferInstance, ?_⟩
      have hback : translationTransportEDist c p (R.map ((-b) + ·)) P =
          translationTransportEDist c p R (P.map (b + ·)) := by
        rw [← translationTransportEDist_map_add_left c p (R.map ((-b) + ·)) P b,
          Measure.map_map (measurable_add_left b) (measurable_add_left (-b))]
        simp
      rw [hback]
      exact hR.2.2
    · dsimp only
      rw [Measure.map_map (measurable_add_left b) (measurable_add_left (-b))]
      simp

end FiniteDim

end TranslationBall

/-! ### 3. Linear pushforward, surjective Moore–Penrose equality, and operator-norm bounds -/

section LinearPushforward

/-- **Full-row-rank right pseudoinverse identity**: if `A : Matrix κ ι ℝ` has injective `vecMul`
(equivalently full row rank `A.rank = Fintype.card κ`), then `A * A.pinv = 1`. -/
theorem mul_pinv_of_vecMul_injective {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {A : Matrix κ ι ℝ} (hA : Function.Injective A.vecMul) :
    A * A.pinv = 1 := by
  classical
  have hunit : IsUnit (A * Aᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mpr hA
  have hdet : IsUnit (A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hA, ← Matrix.mul_assoc, (A * Aᴴ).mul_nonsing_inv hdet]

/-- For a full-row-rank matrix `A : Matrix κ ι ℝ`, `‖y‖ ≤ ‖A‖ * ‖A.pinv.toEuclideanLin y‖` for
every `y : EuclideanSpace ℝ κ`. -/
theorem norm_le_l2_opNorm_mul_norm_pinv {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {A : Matrix κ ι ℝ} (hA : Function.Injective A.vecMul)
    (y : EuclideanSpace ℝ κ) :
    ‖y‖ ≤ ‖A‖ * ‖A.pinv.toEuclideanLin y‖ := by
  have hy : y = A.toEuclideanLin (A.pinv.toEuclideanLin y) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, mul_pinv_of_vecMul_injective hA, Matrix.one_mulVec, WithLp.toLp_ofLp]
  calc
    ‖y‖ = ‖A.toEuclideanLin (A.pinv.toEuclideanLin y)‖ := congrArg norm hy
    _ = ‖(EuclideanSpace.equiv κ ℝ).symm (A *ᵥ (A.pinv.toEuclideanLin y).ofLp)‖ := rfl
    _ ≤ ‖A‖ * ‖A.pinv.toEuclideanLin y‖ := A.l2_opNorm_mulVec (A.pinv.toEuclideanLin y)

/-- Any real matrix `A : Matrix κ ι ℝ` on a nonempty codomain `κ` with injective `vecMul`
has strictly positive `ℓ²` operator norm `0 < ‖A‖`. -/
theorem l2_opNorm_pos_of_vecMul_injective {κ ι : Type*} [Fintype κ] [Nonempty κ]
    [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} (hA : Function.Injective A.vecMul) :
    0 < ‖A‖ := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let e₀ : EuclideanSpace ℝ κ := EuclideanSpace.single k₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hle : 1 ≤ ‖A‖ * ‖A.pinv.toEuclideanLin e₀‖ := by
    simpa [he₀] using norm_le_l2_opNorm_mul_norm_pinv hA e₀
  by_contra hnot
  have hA0 : ‖A‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg A)
  rw [hA0, zero_mul] at hle
  linarith

private lemma continuous_toEuclideanLin {κ ι : Type*} [Finite κ] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) :
    Continuous (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
  let _ := Fintype.ofFinite κ
  A.toEuclideanLin.continuous_of_finiteDimensional

private lemma measurable_toEuclideanLin {κ ι : Type*} [Finite κ] [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) :
    Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
  let _ := Fintype.ofFinite κ
  (continuous_toEuclideanLin A).measurable

private lemma translationTransportEDist_map_le_pinv {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) {c : EuclideanSpace ℝ ι → ℝ}
    (hc : IsOrthomonotone c) (hc_meas : Measurable c) {p : ℝ} (hp : 0 < p)
    (Qtilde P : Measure (EuclideanSpace ℝ ι)) :
    translationTransportEDist (fun y ↦ c (A.pinv.toEuclideanLin y)) p
        (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin) ≤
      translationTransportEDist c p Qtilde P := by
  rw [translationTransportEDist_apply, translationTransportEDist_apply]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    measurable_toEuclideanLin A
  have hpi_map : TauCeti.IsCoupling (π.map (Prod.map A.toEuclideanLin A.toEuclideanLin))
      (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin) :=
    hπ.map hA_meas hA_meas
  refine (TauCeti.transportCost_le_lintegral hpi_map _).trans ?_
  have hApinv_meas : Measurable (A.pinv.toEuclideanLin : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :=
    measurable_toEuclideanLin A.pinv
  have hsub_meas : Measurable (fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦ w.1 - w.2) :=
    (measurable_fst.sub measurable_snd)
  have hcost_meas : Measurable fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      ENNReal.ofReal (c (A.pinv.toEuclideanLin (w.1 - w.2))) ^ p :=
    ((hc_meas.comp (hApinv_meas.comp hsub_meas)).ennreal_ofReal).pow_const p
  rw [lintegral_map hcost_meas (hA_meas.prodMap hA_meas)]
  refine lintegral_mono fun z ↦ ?_
  change ENNReal.ofReal
      (c (A.pinv.toEuclideanLin (A.toEuclideanLin z.1 - A.toEuclideanLin z.2))) ^ p ≤
    ENNReal.ofReal (c (z.1 - z.2)) ^ p
  rw [← map_sub]
  have hmul : A.pinv.toEuclideanLin (A.toEuclideanLin (z.1 - z.2)) =
      (A.pinv * A).toEuclideanLin (z.1 - z.2) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hc.pinv_mul_le A (z.1 - z.2))) hp.le

/-- **Universal outer linear-pushforward inclusion on `Univ`**: for any matrix
`A : Matrix κ ι ℝ`, orthomonotone Borel measurable cost `c`, `0 < p`, and `P`,
`A_# (translationAmbiguityBallUniv c p P ε) ⊆
  translationAmbiguityBallUniv (c ∘ A.pinv) p (P.map A) ε`. -/
theorem image_map_translationAmbiguityBallUniv_subset {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) {c : EuclideanSpace ℝ ι → ℝ}
    (hc : IsOrthomonotone c) (hc_meas : Measurable c) {p : ℝ} (hp : 0 < p)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map A.toEuclideanLin) ''
        translationAmbiguityBallUniv c p P ε ⊆
      translationAmbiguityBallUniv (fun y ↦ c (A.pinv.toEuclideanLin y)) p
        (P.map A.toEuclideanLin) ε := by
  rintro Q ⟨Qtilde, hQtilde, rfl⟩
  rw [mem_translationAmbiguityBallUniv_iff] at hQtilde ⊢
  have : IsProbabilityMeasure Qtilde := hQtilde.1
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    measurable_toEuclideanLin A
  refine ⟨(Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance, ?_⟩
  exact (translationTransportEDist_map_le_pinv A hc hc_meas hp Qtilde P).trans hQtilde.2

/-- **Universal outer linear-pushforward inclusion on `MemLp id 2`**: for any matrix
`A : Matrix κ ι ℝ`, orthomonotone Borel measurable cost `c`, `0 < p`, and `P`,
`A_# (translationAmbiguityBallMemLpTwo c p P ε) ⊆
  translationAmbiguityBallMemLpTwo (c ∘ A.pinv) p (P.map A) ε`. -/
theorem image_map_translationAmbiguityBallMemLpTwo_subset {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) {c : EuclideanSpace ℝ ι → ℝ}
    (hc : IsOrthomonotone c) (hc_meas : Measurable c) {p : ℝ} (hp : 0 < p)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map A.toEuclideanLin) ''
        translationAmbiguityBallMemLpTwo c p P ε ⊆
      translationAmbiguityBallMemLpTwo (fun y ↦ c (A.pinv.toEuclideanLin y)) p
        (P.map A.toEuclideanLin) ε := by
  rintro Q ⟨Qtilde, hQtilde, rfl⟩
  rw [mem_translationAmbiguityBallMemLpTwo_iff] at hQtilde ⊢
  have : IsProbabilityMeasure Qtilde := hQtilde.2.1
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    measurable_toEuclideanLin A
  have hmem : MemLp id 2 (Qtilde.map A.toEuclideanLin) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hA_meas.aemeasurable).mpr
      (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hQtilde.1)
  refine ⟨hmem, (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance, ?_⟩
  exact (translationTransportEDist_map_le_pinv A hc hc_meas hp Qtilde P).trans hQtilde.2.2

private lemma polishSpace_euclideanSpace (ι : Type*) [Finite ι] :
    PolishSpace (EuclideanSpace ℝ ι) :=
  (PiLp.homeomorph 2 fun _ : ι ↦ ℝ).isClosedEmbedding.polishSpace

private lemma lowerSemicontinuous_pinv_cost {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] (A : Matrix κ ι ℝ) {c : EuclideanSpace ℝ ι → ℝ}
    (hc_lsc : LowerSemicontinuous c) {p : ℝ} (hp : 0 < p) :
    LowerSemicontinuous (fun z : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      ENNReal.ofReal (c (A.pinv.toEuclideanLin (z.1 - z.2))) ^ p) := by
  classical
  have hlsc1 : LowerSemicontinuous (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c x)) :=
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hc_lsc fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  have hlsc2 : LowerSemicontinuous (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c x) ^ p) :=
    ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hlsc1 fun _ _ h ↦
      ENNReal.rpow_le_rpow h hp.le
  have hcont : Continuous (fun z : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      A.pinv.toEuclideanLin (z.1 - z.2)) :=
    (continuous_toEuclideanLin A.pinv).comp (continuous_fst.sub continuous_snd)
  exact hlsc2.comp hcont

private lemma exists_preimage_lift_of_vecMul_injective {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} (hA : Function.Injective A.vecMul)
    {c : EuclideanSpace ℝ ι → ℝ} (hc_lsc : LowerSemicontinuous c) {p : ℝ} (hp : 0 < p)
    (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    {Q : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure Q] :
    ∃ Qtilde : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure Qtilde ∧
      Qtilde.map A.toEuclideanLin = Q ∧
      translationTransportEDist c p Qtilde P ≤
        translationTransportEDist (fun y ↦ c (A.pinv.toEuclideanLin y)) p
          Q (P.map A.toEuclideanLin) ∧
      (MemLp id 2 P → MemLp id 2 Q → MemLp id 2 Qtilde) := by
  have : PolishSpace (EuclideanSpace ℝ κ) := polishSpace_euclideanSpace κ
  have : PolishSpace (EuclideanSpace ℝ ι) := polishSpace_euclideanSpace ι
  have : StandardBorelSpace (EuclideanSpace ℝ ι) := inferInstance
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    measurable_toEuclideanLin A
  have hApinv_meas : Measurable (A.pinv.toEuclideanLin : EuclideanSpace ℝ κ → EuclideanSpace ℝ ι) :=
    measurable_toEuclideanLin A.pinv
  let PA : Measure (EuclideanSpace ℝ κ) := P.map A.toEuclideanLin
  have : IsProbabilityMeasure PA :=
    (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance
  let cost : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (c (A.pinv.toEuclideanLin (z.1 - z.2))) ^ p
  have hcost_lsc : LowerSemicontinuous cost := lowerSemicontinuous_pinv_cost A hc_lsc hp
  obtain ⟨γstar, hγstar⟩ := TauCeti.exists_isOptimalCoupling Q PA hcost_lsc
  let η : Measure (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) :=
    P.map fun ξ ↦ (A.toEuclideanLin ξ, ξ)
  have hη_meas : Measurable (fun ξ : EuclideanSpace ℝ ι ↦ (A.toEuclideanLin ξ, ξ)) :=
    hA_meas.prodMk measurable_id
  have hη_coup : TauCeti.IsCoupling η PA P :=
    ⟨Measure.fst_map_prodMk hA_meas measurable_id,
      (Measure.snd_map_prodMk hA_meas measurable_id).trans Measure.map_id⟩
  have : IsProbabilityMeasure η := hη_coup.isProbabilityMeasure
  obtain ⟨σ, hσ_xy, hσ_yz⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right γstar η
    (hγstar.snd_eq.trans hη_coup.fst_eq.symm)
  have : IsProbabilityMeasure σ := ⟨by rw [← Measure.snd_univ, hσ_yz, measure_univ]⟩
  let Φ_fst : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun w ↦ w.2.2 + A.pinv.toEuclideanLin (w.1 - A.toEuclideanLin w.2.2)
  have hΦ_fst_meas : Measurable Φ_fst :=
    measurable_snd.snd.add (hApinv_meas.comp
      ((continuous_fst.sub ((continuous_toEuclideanLin A).comp
        (continuous_snd.comp continuous_snd))).measurable))
  let Φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun w ↦ (Φ_fst w, w.2.2)
  have hΦ_meas : Measurable Φ := hΦ_fst_meas.prodMk measurable_snd.snd
  let π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := σ.map Φ
  let Qtilde : Measure (EuclideanSpace ℝ ι) := π.fst
  have : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure Qtilde := inferInstance
  have hπ_snd : π.snd = P := by
    dsimp [π]
    rw [Measure.snd, Measure.map_map measurable_snd hΦ_meas]
    have hcomp : (Prod.snd ∘ Φ) = Prod.snd ∘ (Prod.snd :
        EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι →
          EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd]
    change (σ.snd).snd = P
    rw [hσ_yz, ← hη_coup.snd_eq]
  have hπ_coup : TauCeti.IsCoupling π Qtilde P := ⟨rfl, hπ_snd⟩
  have hQtilde_eq : Qtilde = σ.map Φ_fst := by
    dsimp [Qtilde, π]
    rw [Measure.fst, Measure.map_map measurable_fst hΦ_meas]
    rfl
  have hQtilde_map : Qtilde.map A.toEuclideanLin = Q := by
    rw [hQtilde_eq, Measure.map_map hA_meas hΦ_fst_meas]
    have hcomp : A.toEuclideanLin ∘ Φ_fst = fun w ↦ w.1 := by
      funext w
      dsimp only [Function.comp_apply, Φ_fst]
      rw [map_add]
      have hmul : A.toEuclideanLin (A.pinv.toEuclideanLin (w.1 - A.toEuclideanLin w.2.2)) =
          w.1 - A.toEuclideanLin w.2.2 := by
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec_mulVec, mul_pinv_of_vecMul_injective hA, Matrix.one_mulVec,
          WithLp.toLp_ofLp]
      rw [hmul, add_sub_cancel]
    have hfst_eq : σ.map Prod.fst = Q := by
      have hfst_comp : (Prod.fst :
          EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) =
          Prod.fst ∘ Prod.map id Prod.fst := rfl
      rw [hfst_comp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hσ_xy,
        ← Measure.fst, hγstar.fst_eq]
    rw [hcomp]
    exact hfst_eq
  have hae_η : ∀ᵐ p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ∂η,
      p.1 = A.toEuclideanLin p.2 := by
    have hset : MeasurableSet {p : EuclideanSpace ℝ κ × EuclideanSpace ℝ ι |
        p.1 ≠ A.toEuclideanLin p.2} :=
      (isClosed_eq continuous_fst
        ((continuous_toEuclideanLin A).comp continuous_snd)).isOpen_compl.measurableSet
    rw [ae_iff]
    dsimp [η]
    rw [Measure.map_apply hη_meas hset]
    simp
  have hae_σ : ∀ᵐ w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ∂σ,
      w.2.1 = A.toEuclideanLin w.2.2 :=
    (⟨measurable_snd, hσ_yz⟩ : MeasurePreserving Prod.snd σ η).quasiMeasurePreserving.ae hae_η
  have hle_cost : TauCeti.transportCost
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c (z.1 - z.2)) ^ p)
      Qtilde P ≤ TauCeti.transportCost cost Q PA := by
    calc
      TauCeti.transportCost
          (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c (z.1 - z.2)) ^ p)
          Qtilde P
          ≤ ∫⁻ z, ENNReal.ofReal (c (z.1 - z.2)) ^ p ∂π :=
            TauCeti.transportCost_le_lintegral hπ_coup _
      _ = ∫⁻ w, ENNReal.ofReal (c (Φ_fst w - w.2.2)) ^ p ∂σ := by
            have hmeas_int : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
                ENNReal.ofReal (c (z.1 - z.2)) ^ p :=
              ((hc_lsc.measurable.comp
                (continuous_fst.sub continuous_snd).measurable).ennreal_ofReal).pow_const p
            exact lintegral_map hmeas_int hΦ_meas
      _ = ∫⁻ w, ENNReal.ofReal (c (A.pinv.toEuclideanLin (w.1 - w.2.1))) ^ p ∂σ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hae_σ] with w hw
            simp [Φ_fst, hw]
      _ = ∫⁻ z, cost z ∂γstar := by
            rw [← hσ_xy, lintegral_map hcost_lsc.measurable (measurable_id.prodMap measurable_fst)]
            rfl
      _ = TauCeti.transportCost cost Q PA := hγstar.lintegral_eq
  refine ⟨Qtilde, inferInstance, hQtilde_map, ?_, fun hP hQ_mem ↦ ?_⟩
  · rw [translationTransportEDist_apply, translationTransportEDist_apply]
    exact ENNReal.rpow_le_rpow hle_cost (by positivity)
  · have hmem_fst : MemLp (fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
        w.1) 2 σ := by
      have hmap_fst : σ.map Prod.fst = Q := by
        have hcomp : (Prod.fst :
            EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) =
            Prod.fst ∘ Prod.map id Prod.fst := rfl
        rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hσ_xy,
          ← Measure.fst, hγstar.fst_eq]
      exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
        (hmap_fst.symm ▸ hQ_mem)
    have hmem_snd2 : MemLp (fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
        w.2.2) 2 σ := by
      have hmap_snd2 : σ.map (fun w ↦ w.2.2) = P := by
        have hcomp : (fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ × EuclideanSpace ℝ ι ↦
            w.2.2) = Prod.snd ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map measurable_snd measurable_snd]
        change (σ.snd).snd = P
        rw [hσ_yz, ← hη_coup.snd_eq]
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_snd.snd).aemeasurable).mp (hmap_snd2.symm ▸ hP)
    have hmem_Φ_fst : MemLp Φ_fst 2 σ :=
      hmem_snd2.add (A.pinv.toEuclideanLin.toContinuousLinearMap.comp_memLp'
        (hmem_fst.sub (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hmem_snd2)))
    rw [hQtilde_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hΦ_fst_meas.aemeasurable).mpr hmem_Φ_fst

/-- **Full-row-rank linear pushforward equality on `Univ`**: when `A : Matrix κ ι ℝ` has
injective `vecMul` (full row rank `A.rank = Fintype.card κ`), `c` is orthomonotone and lower
semicontinuous, `0 < p`, and `P` is a probability measure, pushing
`translationAmbiguityBallUniv c p P ε` forward by `A.toEuclideanLin` equals
`translationAmbiguityBallUniv (c ∘ A.pinv.toEuclideanLin) p (P.map A.toEuclideanLin) ε`. -/
theorem image_map_translationAmbiguityBallUniv_eq {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} (hA : Function.Injective A.vecMul)
    {c : EuclideanSpace ℝ ι → ℝ} (hc : IsOrthomonotone c) (hc_lsc : LowerSemicontinuous c)
    {p : ℝ} (hp : 0 < p) (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P] (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map A.toEuclideanLin) ''
        translationAmbiguityBallUniv c p P ε =
      translationAmbiguityBallUniv (fun y ↦ c (A.pinv.toEuclideanLin y)) p
        (P.map A.toEuclideanLin) ε := by
  refine Subset.antisymm
    (image_map_translationAmbiguityBallUniv_subset A hc hc_lsc.measurable hp P ε) ?_
  intro Q hQ
  rw [mem_translationAmbiguityBallUniv_iff] at hQ
  have : IsProbabilityMeasure Q := hQ.1
  obtain ⟨Qtilde, hprob, hmap, hle, _⟩ :=
    exists_preimage_lift_of_vecMul_injective hA hc_lsc hp P (Q := Q)
  exact ⟨Qtilde, mem_translationAmbiguityBallUniv_iff.mpr ⟨hprob, hle.trans hQ.2⟩, hmap⟩

/-- **Full-row-rank linear pushforward equality on `MemLp id 2`**: when `A : Matrix κ ι ℝ` has
injective `vecMul`, `c` is orthomonotone and lower semicontinuous, `0 < p`, and `P` is a
probability measure with `MemLp id 2 P`, pushing `translationAmbiguityBallMemLpTwo c p P ε` forward
by `A.toEuclideanLin` equals
`translationAmbiguityBallMemLpTwo (c ∘ A.pinv.toEuclideanLin) p (P.map A.toEuclideanLin) ε`. -/
theorem image_map_translationAmbiguityBallMemLpTwo_eq {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} (hA : Function.Injective A.vecMul)
    {c : EuclideanSpace ℝ ι → ℝ} (hc : IsOrthomonotone c) (hc_lsc : LowerSemicontinuous c)
    {p : ℝ} (hp : 0 < p) (P : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map A.toEuclideanLin) ''
        translationAmbiguityBallMemLpTwo c p P ε =
      translationAmbiguityBallMemLpTwo (fun y ↦ c (A.pinv.toEuclideanLin y)) p
        (P.map A.toEuclideanLin) ε := by
  refine Subset.antisymm
    (image_map_translationAmbiguityBallMemLpTwo_subset A hc hc_lsc.measurable hp P ε) ?_
  intro Q hQ
  rw [mem_translationAmbiguityBallMemLpTwo_iff] at hQ
  have : IsProbabilityMeasure Q := hQ.2.1
  obtain ⟨Qtilde, hprob, hmap, hle, hmem⟩ :=
    exists_preimage_lift_of_vecMul_injective hA hc_lsc hp P (Q := Q)
  exact ⟨Qtilde,
    mem_translationAmbiguityBallMemLpTwo_iff.mpr ⟨hmem hP hQ.1, hprob, hle.trans hQ.2.2⟩, hmap⟩

private lemma translationTransportEDist_le_mul_of_le {ι : Type*}
    {c₁ c₂ : EuclideanSpace ℝ ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x, c₂ x ≤ M * c₁ x) {p : ℝ} (hp : 0 < p)
    {Q P : Measure (EuclideanSpace ℝ ι)} (hfin : translationTransportEDist c₁ p Q P < ∞) :
    translationTransportEDist c₂ p Q P ≤
      ENNReal.ofReal M * translationTransportEDist c₁ p Q P := by
  by_cases hM0 : M = 0
  · subst hM0
    have hcost_lt : TauCeti.transportCost
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c₁ (z.1 - z.2)) ^ p)
        Q P < ∞ := by
      rw [translationTransportEDist_apply] at hfin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hfin
      exact lt_irrefl _ hfin
    obtain ⟨π, hπ, _⟩ := TauCeti.transportCost_lt_iff.mp hcost_lt
    have hzero : ∀ x, ENNReal.ofReal (c₂ x) ^ p = 0 := fun x ↦ by
      rw [ENNReal.ofReal_eq_zero.mpr (by simpa using hle x), ENNReal.zero_rpow_of_pos hp]
    rw [translationTransportEDist_apply]
    have htc0 : TauCeti.transportCost
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c₂ (z.1 - z.2)) ^ p)
        Q P = 0 := by
      simp_rw [hzero]; exact TauCeti.transportCost_zero ⟨π, hπ⟩
    rw [htc0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]
    exact bot_le
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    have ha0 : ENNReal.ofReal M ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hMpos) ENNReal.ofReal_ne_top).ne'
    have ha_top : ENNReal.ofReal M ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
    rw [translationTransportEDist_apply, translationTransportEDist_apply]
    have htc : TauCeti.transportCost
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c₂ (z.1 - z.2)) ^ p)
        Q P ≤
        ENNReal.ofReal M ^ p * TauCeti.transportCost
          (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (c₁ (z.1 - z.2)) ^ p)
          Q P := by
      rw [← TauCeti.transportCost_const_mul ha0 ha_top]
      refine TauCeti.transportCost_mono fun z ↦ ?_
      calc
        ENNReal.ofReal (c₂ (z.1 - z.2)) ^ p
            ≤ ENNReal.ofReal (M * c₁ (z.1 - z.2)) ^ p :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hle (z.1 - z.2))) hp.le
        _ = (ENNReal.ofReal M * ENNReal.ofReal (c₁ (z.1 - z.2))) ^ p := by
              rw [ENNReal.ofReal_mul hM]
        _ = ENNReal.ofReal M ^ p * ENNReal.ofReal (c₁ (z.1 - z.2)) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp.le
    calc
      TauCeti.transportCost _ Q P ^ (1 / p)
          ≤ (ENNReal.ofReal M ^ p * TauCeti.transportCost _ Q P) ^ (1 / p) :=
            ENNReal.rpow_le_rpow htc (by positivity)
      _ = (ENNReal.ofReal M ^ p) ^ (1 / p) *
            TauCeti.transportCost _ Q P ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal M * TauCeti.transportCost _ Q P ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- **Spectral-norm outer ball relaxation on `Univ`**: when `A : Matrix κ ι ℝ` has injective
`vecMul`, the `‖·‖ ∘ A.pinv.toEuclideanLin` ball of radius `ε` is contained in the Euclidean
`‖·‖` ball of radius `ε * ‖A‖`. -/
theorem translationAmbiguityBallUniv_pinv_subset_norm {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ} (hA : Function.Injective A.vecMul)
    {p : ℝ} (hp : 0 < p) (Phat : Measure (EuclideanSpace ℝ κ)) (ε : ℝ) :
    translationAmbiguityBallUniv (fun y ↦ ‖A.pinv.toEuclideanLin y‖) p Phat ε ⊆
      translationAmbiguityBallUniv norm p Phat (ε * ‖A‖) := by
  intro Q hQ
  rw [mem_translationAmbiguityBallUniv_iff] at hQ ⊢
  refine ⟨hQ.1, ?_⟩
  have hfin : translationTransportEDist (fun y ↦ ‖A.pinv.toEuclideanLin y‖) p Q Phat < ∞ :=
    lt_of_le_of_lt hQ.2 ENNReal.ofReal_lt_top
  calc
    translationTransportEDist norm p Q Phat
        ≤ ENNReal.ofReal ‖A‖ *
            translationTransportEDist (fun y ↦ ‖A.pinv.toEuclideanLin y‖) p Q Phat :=
          translationTransportEDist_le_mul_of_le (norm_nonneg A)
            (norm_le_l2_opNorm_mul_norm_pinv hA) hp hfin
    _ ≤ ENNReal.ofReal ‖A‖ * ENNReal.ofReal ε := mul_le_mul_of_nonneg_left hQ.2 (by positivity)
    _ = ENNReal.ofReal (ε * ‖A‖) := by rw [← ENNReal.ofReal_mul (norm_nonneg A), mul_comm]

/-- **Spectral-norm outer ball relaxation on `MemLp id 2`**: when `A : Matrix κ ι ℝ` has
injective `vecMul`, the `‖·‖ ∘ A.pinv.toEuclideanLin` second-moment ball of radius `ε` is
contained in the Euclidean `‖·‖` second-moment ball of radius `ε * ‖A‖`. -/
theorem translationAmbiguityBallMemLpTwo_pinv_subset_norm {κ ι : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] {A : Matrix κ ι ℝ}
    (hA : Function.Injective A.vecMul) {p : ℝ} (hp : 0 < p)
    (Phat : Measure (EuclideanSpace ℝ κ)) (ε : ℝ) :
    translationAmbiguityBallMemLpTwo (fun y ↦ ‖A.pinv.toEuclideanLin y‖) p Phat ε ⊆
      translationAmbiguityBallMemLpTwo norm p Phat (ε * ‖A‖) := by
  intro Q hQ
  rw [mem_translationAmbiguityBallMemLpTwo_iff] at hQ ⊢
  refine ⟨hQ.1, hQ.2.1, ?_⟩
  have hfin : translationTransportEDist (fun y ↦ ‖A.pinv.toEuclideanLin y‖) p Q Phat < ∞ :=
    lt_of_le_of_lt hQ.2.2 ENNReal.ofReal_lt_top
  calc
    translationTransportEDist norm p Q Phat
        ≤ ENNReal.ofReal ‖A‖ *
            translationTransportEDist (fun y ↦ ‖A.pinv.toEuclideanLin y‖) p Q Phat :=
          translationTransportEDist_le_mul_of_le (norm_nonneg A)
            (norm_le_l2_opNorm_mul_norm_pinv hA) hp hfin
    _ ≤ ENNReal.ofReal ‖A‖ * ENNReal.ofReal ε := mul_le_mul_of_nonneg_left hQ.2.2 (by positivity)
    _ = ENNReal.ofReal (ε * ‖A‖) := by rw [← ENNReal.ofReal_mul (norm_nonneg A), mul_comm]

private lemma translationTransportEDist_map_norm_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (A : Matrix κ ι ℝ) {p : ℝ} (hp : 0 < p)
    {Qtilde P : Measure (EuclideanSpace ℝ ι)}
    (hfin : translationTransportEDist norm p Qtilde P < ∞) :
    translationTransportEDist norm p (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin) ≤
      ENNReal.ofReal ‖A‖ * translationTransportEDist norm p Qtilde P := by
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    measurable_toEuclideanLin A
  have hcost_meas : Measurable (fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦
      ENNReal.ofReal ‖w.1 - w.2‖ ^ p) :=
    ((continuous_norm.comp
      (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).pow_const p
  by_cases hA0 : ‖A‖ = 0
  · have htc_lt : TauCeti.transportCost
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal ‖z.1 - z.2‖ ^ p)
        Qtilde P < ∞ := by
      rw [translationTransportEDist_apply] at hfin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hfin
      exact lt_irrefl _ hfin
    obtain ⟨π, hπ, _⟩ := TauCeti.transportCost_lt_iff.mp htc_lt
    have hpi_map := hπ.map hA_meas hA_meas
    have hle0 : TauCeti.transportCost
        (fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦ ENNReal.ofReal ‖w.1 - w.2‖ ^ p)
        (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin) ≤ 0 := by
      refine (TauCeti.transportCost_le_lintegral hpi_map _).trans ?_
      rw [lintegral_map hcost_meas (hA_meas.prodMap hA_meas)]
      have hint0 : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ENNReal.ofReal ‖(Prod.map A.toEuclideanLin A.toEuclideanLin z).1 -
            (Prod.map A.toEuclideanLin A.toEuclideanLin z).2‖ ^ p) = fun _ ↦ 0 := by
        funext z
        have hnorm : ‖A.toEuclideanLin z.1 - A.toEuclideanLin z.2‖ ≤ 0 := by
          rw [← map_sub]
          have hvec := A.l2_opNorm_mulVec (z.1 - z.2)
          rw [hA0, zero_mul] at hvec
          exact hvec
        change ENNReal.ofReal ‖A.toEuclideanLin z.1 - A.toEuclideanLin z.2‖ ^ p = 0
        rw [ENNReal.ofReal_eq_zero.mpr hnorm, ENNReal.zero_rpow_of_pos hp]
      change ∫⁻ z, ENNReal.ofReal ‖(Prod.map A.toEuclideanLin A.toEuclideanLin z).1 -
          (Prod.map A.toEuclideanLin A.toEuclideanLin z).2‖ ^ p ∂π ≤ 0
      rw [hint0]
      simp
    rw [translationTransportEDist_apply, le_antisymm hle0 bot_le,
      ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]
    exact bot_le
  · have hApos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
    have ha0 : ENNReal.ofReal ‖A‖ ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hApos) ENNReal.ofReal_ne_top).ne'
    have ha_top : ENNReal.ofReal ‖A‖ ^ p ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
    have htc : TauCeti.transportCost
        (fun w : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ ↦ ENNReal.ofReal ‖w.1 - w.2‖ ^ p)
        (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin) ≤
        ENNReal.ofReal ‖A‖ ^ p * TauCeti.transportCost
          (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal ‖z.1 - z.2‖ ^ p)
          Qtilde P := by
      rw [← TauCeti.transportCost_const_mul ha0 ha_top]
      refine TauCeti.le_transportCost fun π hπ ↦ ?_
      refine (TauCeti.transportCost_le_lintegral (hπ.map hA_meas hA_meas) _).trans ?_
      rw [lintegral_map hcost_meas (hA_meas.prodMap hA_meas)]
      refine lintegral_mono fun z ↦ ?_
      change ENNReal.ofReal ‖A.toEuclideanLin z.1 - A.toEuclideanLin z.2‖ ^ p ≤
        ENNReal.ofReal ‖A‖ ^ p * ENNReal.ofReal ‖z.1 - z.2‖ ^ p
      rw [← map_sub]
      calc
        ENNReal.ofReal ‖A.toEuclideanLin (z.1 - z.2)‖ ^ p
            ≤ ENNReal.ofReal (‖A‖ * ‖z.1 - z.2‖) ^ p :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (A.l2_opNorm_mulVec (z.1 - z.2))) hp.le
        _ = (ENNReal.ofReal ‖A‖ * ENNReal.ofReal ‖z.1 - z.2‖) ^ p := by
              rw [ENNReal.ofReal_mul (norm_nonneg A)]
        _ = ENNReal.ofReal ‖A‖ ^ p * ENNReal.ofReal ‖z.1 - z.2‖ ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp.le
    rw [translationTransportEDist_apply, translationTransportEDist_apply]
    calc
      TauCeti.transportCost _ (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin) ^ (1 / p)
          ≤ (ENNReal.ofReal ‖A‖ ^ p * TauCeti.transportCost _ Qtilde P) ^ (1 / p) :=
            ENNReal.rpow_le_rpow htc (by positivity)
      _ = (ENNReal.ofReal ‖A‖ ^ p) ^ (1 / p) * TauCeti.transportCost _ Qtilde P ^ (1 / p) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal ‖A‖ * TauCeti.transportCost _ Qtilde P ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- **Spectral-norm pushforward contraction on `Univ`**: for any matrix `A : Matrix κ ι ℝ`
(without rank hypotheses), `0 < p`, and `P`,
`A_# (translationAmbiguityBallUniv norm p P ε) ⊆
  translationAmbiguityBallUniv norm p (P.map A) (ε * ‖A‖)`. -/
theorem image_map_translationAmbiguityBallUniv_norm_subset {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] (A : Matrix κ ι ℝ) {p : ℝ} (hp : 0 < p)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map A.toEuclideanLin) ''
        translationAmbiguityBallUniv norm p P ε ⊆
      translationAmbiguityBallUniv norm p (P.map A.toEuclideanLin) (ε * ‖A‖) := by
  rintro Q ⟨Qtilde, hQtilde, rfl⟩
  rw [mem_translationAmbiguityBallUniv_iff] at hQtilde ⊢
  have : IsProbabilityMeasure Qtilde := hQtilde.1
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    measurable_toEuclideanLin A
  have hfin : translationTransportEDist norm p Qtilde P < ∞ :=
    lt_of_le_of_lt hQtilde.2 ENNReal.ofReal_lt_top
  refine ⟨(Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance, ?_⟩
  calc
    translationTransportEDist norm p (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin)
        ≤ ENNReal.ofReal ‖A‖ * translationTransportEDist norm p Qtilde P :=
          translationTransportEDist_map_norm_le A hp hfin
    _ ≤ ENNReal.ofReal ‖A‖ * ENNReal.ofReal ε := mul_le_mul_of_nonneg_left hQtilde.2 (by positivity)
    _ = ENNReal.ofReal (ε * ‖A‖) := by rw [← ENNReal.ofReal_mul (norm_nonneg A), mul_comm]

/-- **Spectral-norm pushforward contraction on `MemLp id 2`**: for any matrix `A : Matrix κ ι ℝ`
(without rank hypotheses), `0 < p`, and `P`,
`A_# (translationAmbiguityBallMemLpTwo norm p P ε) ⊆
  translationAmbiguityBallMemLpTwo norm p (P.map A) (ε * ‖A‖)`. -/
theorem image_map_translationAmbiguityBallMemLpTwo_norm_subset {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℝ) {p : ℝ} (hp : 0 < p)
    (P : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    (fun Q : Measure (EuclideanSpace ℝ ι) ↦ Q.map A.toEuclideanLin) ''
        translationAmbiguityBallMemLpTwo norm p P ε ⊆
      translationAmbiguityBallMemLpTwo norm p (P.map A.toEuclideanLin) (ε * ‖A‖) := by
  rintro Q ⟨Qtilde, hQtilde, rfl⟩
  rw [mem_translationAmbiguityBallMemLpTwo_iff] at hQtilde ⊢
  have : IsProbabilityMeasure Qtilde := hQtilde.2.1
  have hA_meas : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    measurable_toEuclideanLin A
  have hmem : MemLp id 2 (Qtilde.map A.toEuclideanLin) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hA_meas.aemeasurable).mpr
      (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hQtilde.1)
  have hfin : translationTransportEDist norm p Qtilde P < ∞ :=
    lt_of_le_of_lt hQtilde.2.2 ENNReal.ofReal_lt_top
  refine ⟨hmem, (Measure.isProbabilityMeasure_map_iff hA_meas.aemeasurable).mpr inferInstance, ?_⟩
  calc
    translationTransportEDist norm p (Qtilde.map A.toEuclideanLin) (P.map A.toEuclideanLin)
        ≤ ENNReal.ofReal ‖A‖ * translationTransportEDist norm p Qtilde P :=
          translationTransportEDist_map_norm_le A hp hfin
    _ ≤ ENNReal.ofReal ‖A‖ * ENNReal.ofReal ε :=
          mul_le_mul_of_nonneg_left hQtilde.2.2 (by positivity)
    _ = ENNReal.ofReal (ε * ‖A‖) := by rw [← ENNReal.ofReal_mul (norm_nonneg A), mul_comm]

end LinearPushforward

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma finOneTwo_proj_vecMul_injective :
    Function.Injective (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ).vecMul := by
  intro u v huv
  funext i
  fin_cases i
  simpa [Matrix.vecMul, dotProduct] using congrFun huv 0

private lemma finOneTwo_proj_pinv :
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ).pinv = !![1; 0] := by
  have hinj := finOneTwo_proj_vecMul_injective
  have hAA : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, hAA, inv_one, Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Active orthogonal-projection witness on `EuclideanSpace ℝ (Fin 2)` with
`A = !![1, 0]`: `A.vecMul` is injective, `(A.pinv * A).toEuclideanLin ![3, 4] = ![3, 0]`,
and `‖(A.pinv * A).toEuclideanLin ![3, 4]‖ = 3 < 5 = ‖![3, 4]‖`. -/
theorem orthomonotone_proj_finTwo_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    Function.Injective A.vecMul ∧
      (A.pinv * A).toEuclideanLin z = WithLp.toLp 2 ![3, 0] ∧
      ‖(A.pinv * A).toEuclideanLin z‖ = 3 ∧
      ‖z‖ = 5 := by
  intro A z
  have hinj := finOneTwo_proj_vecMul_injective
  have hproj : (A.pinv * A).toEuclideanLin z = WithLp.toLp 2 ![3, 0] := by
    ext i
    fin_cases i <;>
      simp [A, finOneTwo_proj_pinv, z, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hn1 : ‖(A.pinv * A).toEuclideanLin z‖ = 3 := by
    rw [hproj, EuclideanSpace.norm_eq]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn2 : ‖z‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    simp only [z, Fin.sum_univ_two, Fin.isValue]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hinj, hproj, hn1, hn2⟩

/-- Non-vacuous linear-pushforward equality witness from `EuclideanSpace ℝ (Fin 2)` to
`EuclideanSpace ℝ (Fin 1)`: for `A = !![1, 0]`, `P = δ_0`, `p = 2`, and `ε = 1`, exact set
equality holds and `δ_{![1]}` lies in the pushforward ball while `δ_{![2]}` lies outside. -/
theorem linear_pushforward_equality_finTwo_to_finOne_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    (fun Q : Measure (EuclideanSpace ℝ (Fin 2)) ↦ Q.map A.toEuclideanLin) ''
        translationAmbiguityBallUniv norm 2 P 1 =
      translationAmbiguityBallUniv (fun y ↦ ‖A.pinv.toEuclideanLin y‖) 2
        (P.map A.toEuclideanLin) 1 ∧
      Measure.dirac (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
        translationAmbiguityBallUniv (fun y ↦ ‖A.pinv.toEuclideanLin y‖) 2
          (P.map A.toEuclideanLin) 1 ∧
      Measure.dirac (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) ∉
        translationAmbiguityBallUniv (fun y ↦ ‖A.pinv.toEuclideanLin y‖) 2
          (P.map A.toEuclideanLin) 1 := by
  intro A P
  have hinj := finOneTwo_proj_vecMul_injective
  have hPA : P.map A.toEuclideanLin = Measure.dirac 0 := by
    dsimp [P]; rw [Measure.map_dirac' (measurable_toEuclideanLin A), map_zero]
  have heq := image_map_translationAmbiguityBallUniv_eq hinj isOrthomonotone_norm
    continuous_norm.lowerSemicontinuous (by norm_num : (0 : ℝ) < 2) P 1
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal ‖A.pinv.toEuclideanLin (z.1 - z.2)‖ ^ (2 : ℝ)) :=
    ((continuous_norm.comp ((continuous_toEuclideanLin A.pinv).comp
      (continuous_fst.sub continuous_snd))).measurable.ennreal_ofReal).pow_const 2
  have hmem1 : Measure.dirac (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ∈
      translationAmbiguityBallUniv (fun y ↦ ‖A.pinv.toEuclideanLin y‖) 2
        (P.map A.toEuclideanLin) 1 := by
    rw [mem_translationAmbiguityBallUniv_iff, hPA, translationTransportEDist_apply]
    refine ⟨inferInstance, ?_⟩
    have hpinv1 : A.pinv.toEuclideanLin (WithLp.toLp 2 ![1] - 0) = WithLp.toLp 2 ![1, 0] := by
      ext i; fin_cases i <;>
        simp [A, finOneTwo_proj_pinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hnorm1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; norm_num
    rw [TauCeti.transportCost_dirac_dirac hmeas, hpinv1, hnorm1]
    norm_num
  have hnot2 : Measure.dirac (WithLp.toLp 2 ![2] : EuclideanSpace ℝ (Fin 1)) ∉
      translationAmbiguityBallUniv (fun y ↦ ‖A.pinv.toEuclideanLin y‖) 2
        (P.map A.toEuclideanLin) 1 := by
    intro h
    rw [mem_translationAmbiguityBallUniv_iff, hPA, translationTransportEDist_apply] at h
    have hpinv2 : A.pinv.toEuclideanLin (WithLp.toLp 2 ![2] - 0) = WithLp.toLp 2 ![2, 0] := by
      ext i; fin_cases i <;>
        simp [A, finOneTwo_proj_pinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hnorm2 : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_ofNat, norm_zero]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdist := h.2
    rw [TauCeti.transportCost_dirac_dirac hmeas, hpinv2, hnorm2] at hdist
    have hbad : (2 : ℝ≥0∞) ≤ 1 := by
      have hpow : ((ENNReal.ofReal 2 ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) = 2 := by
        rw [← ENNReal.rpow_mul]; norm_num
      rw [← hpow]
      simpa using hdist
    norm_num at hbad
  exact ⟨heq, hmem1, hnot2⟩

/-- Sharpness witness for orthomonotonicity: for `A = !![1, 0]` and the non-orthomonotone cost
`c x = ‖B.toEuclideanLin x‖` with `B = !![1, 1]`, `δ_{(1, -1)}` lies in
`translationAmbiguityBallUniv c 2 (δ_0) 0`, yet its pushforward `δ_{(1)}` falls outside
`translationAmbiguityBallUniv (c ∘ A.pinv) 2 (A_# δ_0) 0`. -/
theorem linear_pushforward_strict_of_not_orthomonotone_witness :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖B.toEuclideanLin x‖
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let Qtilde : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (WithLp.toLp 2 ![1, -1])
    ¬ IsOrthomonotone c ∧
      Qtilde ∈ translationAmbiguityBallUniv c 2 P 0 ∧
      Qtilde.map A.toEuclideanLin ∉
        translationAmbiguityBallUniv (fun y ↦ c (A.pinv.toEuclideanLin y)) 2
          (P.map A.toEuclideanLin) 0 := by
  intro A B c P Qtilde
  have hnot_ortho : ¬ IsOrthomonotone c := by
    intro hc
    have hinner : inner ℝ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![0, -1]) = 0 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two]
    have hle := hc.le_add_of_inner_eq_zero hinner
    have hc1 : c (WithLp.toLp 2 ![1, 0]) = 1 := by
      dsimp [c]; rw [EuclideanSpace.norm_eq]
      simp [B]
    have hc2 : c (WithLp.toLp 2 ![1, 0] + WithLp.toLp 2 ![0, -1]) = 0 := by
      dsimp [c]; rw [EuclideanSpace.norm_eq]
      simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    linarith
  have hmem : Qtilde ∈ translationAmbiguityBallUniv c 2 P 0 := by
    rw [mem_translationAmbiguityBallUniv_iff, translationTransportEDist_apply]
    refine ⟨inferInstance, ?_⟩
    have hc0 : c (WithLp.toLp 2 ![1, -1] - 0) = 0 := by
      dsimp [c]; rw [sub_zero, EuclideanSpace.norm_eq]
      simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (c (z.1 - z.2)) ^ (2 : ℝ)) :=
      ((continuous_norm.comp ((continuous_toEuclideanLin B).comp
        (continuous_fst.sub continuous_snd))).measurable.ennreal_ofReal).pow_const 2
    rw [TauCeti.transportCost_dirac_dirac hmeas, hc0]
    simp
  have hnot_mem : Qtilde.map A.toEuclideanLin ∉
      translationAmbiguityBallUniv (fun y ↦ c (A.pinv.toEuclideanLin y)) 2
        (P.map A.toEuclideanLin) 0 := by
    intro h
    have hQmap : Qtilde.map A.toEuclideanLin = Measure.dirac (WithLp.toLp 2 ![1]) := by
      dsimp [Qtilde]
      rw [Measure.map_dirac' (measurable_toEuclideanLin A)]
      congr 1; ext i; fin_cases i
      simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hPmap : P.map A.toEuclideanLin = Measure.dirac 0 := by
      dsimp [P]; rw [Measure.map_dirac' (measurable_toEuclideanLin A), map_zero]
    rw [mem_translationAmbiguityBallUniv_iff, hQmap, hPmap, translationTransportEDist_apply] at h
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (c (A.pinv.toEuclideanLin (z.1 - z.2))) ^ (2 : ℝ)) :=
      ((continuous_norm.comp ((continuous_toEuclideanLin B).comp
        ((continuous_toEuclideanLin A.pinv).comp
          (continuous_fst.sub continuous_snd)))).measurable.ennreal_ofReal).pow_const 2
    have hval : c (A.pinv.toEuclideanLin (WithLp.toLp 2 ![1] - 0)) = 1 := by
      dsimp [c]
      have hAp : A.pinv.toEuclideanLin (WithLp.toLp 2 ![1] - 0) = WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;>
          simp [A, finOneTwo_proj_pinv, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hAp, EuclideanSpace.norm_eq]
      simp [B]
    have hdist := h.2
    rw [TauCeti.transportCost_dirac_dirac hmeas, hval] at hdist
    simp at hdist
  exact ⟨hnot_ortho, hmem, hnot_mem⟩

/-- Sharpness witness for full row rank and first-power operator-norm scaling:
1. For `A = 0 : Matrix (Fin 1) (Fin 1) ℝ`, `δ_{![1]}` lies in
   `translationAmbiguityBallUniv (norm ∘ A.pinv) 2 (A_# δ_0) 0` yet not in
   `A_# (translationAmbiguityBallUniv norm 2 δ_0 0)`.
2. For `A₁ = (1 / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `δ_{![1/2]}` lies in the pushforward of
   `translationAmbiguityBallUniv norm 2 δ_0 1`, while its Wasserstein distance to `δ_0` is
   `1 / 2 > 1 / 4 = 1 * ‖A₁‖ ^ 2`. -/
theorem linear_pushforward_strict_of_not_surjective_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let Q : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (WithLp.toLp 2 ![1])
    (Q ∈ translationAmbiguityBallUniv (fun y ↦ ‖A.pinv.toEuclideanLin y‖) 2
        (P.map A.toEuclideanLin) 0 ∧
      Q ∉ (fun R : Measure (EuclideanSpace ℝ (Fin 1)) ↦ R.map A.toEuclideanLin) ''
        translationAmbiguityBallUniv norm 2 P 0) ∧
    (let A₁ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
     let Q₁ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (WithLp.toLp 2 ![1 / 2])
     ‖A₁‖ = 1 / 2 ∧
       Q₁ ∈ (fun R : Measure (EuclideanSpace ℝ (Fin 1)) ↦ R.map A₁.toEuclideanLin) ''
         translationAmbiguityBallUniv norm 2 P 1 ∧
       (ENNReal.ofReal (1 * ‖A₁‖ ^ 2) <
         translationTransportEDist norm 2 Q₁ (P.map A₁.toEuclideanLin))) := by
  intro A P Q
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_translationAmbiguityBallUniv_iff, translationTransportEDist_apply]
    refine ⟨inferInstance, ?_⟩
    have hPA : P.map A.toEuclideanLin = Measure.dirac 0 := by
      dsimp [P]; rw [Measure.map_dirac' (measurable_toEuclideanLin A), map_zero]
    rw [hPA]
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ‖A.pinv.toEuclideanLin (z.1 - z.2)‖ ^ (2 : ℝ)) :=
      ((continuous_norm.comp ((continuous_toEuclideanLin A.pinv).comp
        (continuous_fst.sub continuous_snd))).measurable.ennreal_ofReal).pow_const 2
    rw [TauCeti.transportCost_dirac_dirac hmeas]
    simp [A]
  · rintro ⟨R, hR, hRQ⟩
    rw [mem_translationAmbiguityBallUniv_iff] at hR
    have : IsProbabilityMeasure R := hR.1
    have hA0 : (A.toEuclideanLin : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext x i; simp [A, Matrix.toEuclideanLin]
    have hR0 : R.map A.toEuclideanLin = Measure.dirac 0 := by
      rw [hA0]
      change R.map (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EuclideanSpace ℝ (Fin 1))) =
        Measure.dirac 0
      rw [Measure.map_const, measure_univ, one_smul]
    change R.map A.toEuclideanLin = Q at hRQ
    rw [hR0] at hRQ
    have heq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ {0}) hRQ
    have hne : (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
      intro h0
      have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h0
      simp at h00
    simp [Q] at heq
  · intro A₁ Q₁
    have hA₁_norm : ‖A₁‖ = 1 / 2 := by
      have hdiag : A₁ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := by
        ext i j; fin_cases i; fin_cases j; simp [A₁]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      norm_num [Pi.norm_def]
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ‖z.1 - z.2‖ ^ (2 : ℝ)) :=
      ((continuous_norm.comp
        (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).pow_const 2
    refine ⟨hA₁_norm, ⟨Measure.dirac (WithLp.toLp 2 ![1]), ?_, ?_⟩, ?_⟩
    · rw [mem_translationAmbiguityBallUniv_iff, translationTransportEDist_apply]
      refine ⟨inferInstance, ?_⟩
      rw [TauCeti.transportCost_dirac_dirac hmeas]
      have hn : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) - 0‖ = 1 := by
        rw [sub_zero, EuclideanSpace.norm_eq]; simp
      rw [hn]; norm_num
    · change (Measure.dirac (WithLp.toLp 2 ![1])).map A₁.toEuclideanLin = Q₁
      rw [Measure.map_dirac' (measurable_toEuclideanLin A₁)]
      congr 1; ext i; fin_cases i
      simp [A₁, Matrix.toEuclideanLin]
    · have hPA₁ : P.map A₁.toEuclideanLin = Measure.dirac 0 := by
        dsimp [P]; rw [Measure.map_dirac' (measurable_toEuclideanLin A₁), map_zero]
      rw [hPA₁, translationTransportEDist_apply, TauCeti.transportCost_dirac_dirac hmeas]
      have hn : ‖(WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)) - 0‖ = 1 / 2 := by
        rw [sub_zero, EuclideanSpace.norm_eq]; simp
      rw [hn, hA₁_norm]
      have hlhs : ENNReal.ofReal (1 * (1 / 2 : ℝ) ^ 2) = ENNReal.ofReal (1 / 4) := by norm_num
      have hrhs : (ENNReal.ofReal (1 / 2) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
          ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.rpow_mul]; norm_num
      rw [hlhs, hrhs]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end Witnesses

end Optimization
