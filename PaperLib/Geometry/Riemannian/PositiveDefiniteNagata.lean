/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.InnerProductSpace
public import PaperLib.MeasureTheory.Function.MetricBundle.NagataSnowflake
public import PaperLib.Topology.Coarse.AssouadNagataDimension
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Rpow

/-!
# Finite Assouad--Nagata Dimension of Positive Definite Matrices and Inner Product Spaces

This module under standard Lean axioms proves that for every `m : ℕ`, the cone
`Matrix.PosDefMatrix (Fin m)` of real
symmetric positive definite `m × m` matrices equipped with its canonical affine-invariant metric
has finite Assouad--Nagata dimension (`Metric.assouadNagataDim (Matrix.PosDefMatrix (Fin m)) < ⊤`),
and consequently admits an $\alpha$-snowflake embedding into $\ell^2(\mathbb{N}, \mathbb{R})$ for
every $\alpha \in (0, 1)$. Transporting along `InnerProductForm.gramMatrixIsometryEquiv` yields the
same conclusions for the basis-independent metric space `InnerProductForm V` of inner products on
any finite-dimensional real vector space `V`.

The proof is completely elementary and avoids Lie-group or Riemannian-curvature machinery:
1. General Assouad--Nagata permanence principles: product permanence, a Hurewicz-type
   fiber-retraction theorem, and invariance under the concave radial metric deformation
   `r ↦ 2 * √2 * Real.arsinh (r / 2)`.
2. Induction on `m : ℕ` via block Schur complement decomposition of `PosDefMatrix (Fin (m + 1))`
   into the leading `m × m` block `Q' : PosDefMatrix (Fin m)`, the positive Schur complement
   `schur Q > 0`, and the upper unitriangular shear `N_w` with `Q = N_wᵀ * blockDiag(Q', s) * N_w`.
   The projection `Q ↦ (Q', log (schur Q))` is Lipschitz, fibers retract onto a horosphere model
   whose exact affine-invariant distance is `2 * √2 * Real.arsinh (dist u₁ u₂ / 2)`, and the
   Hurewicz fiber-retraction theorem closes the induction step.

## Main declarations

* `Metric.HasAssouadNagataDimLE.prod`, `Metric.assouadNagataDim_prod_lt_top`: product permanence
  for Assouad--Nagata dimension.
* `Metric.hasAssouadNagataDimLE_of_fiber_retraction`: Hurewicz-type fiber-retraction theorem for
  Assouad--Nagata dimension.
* `Metric.hasAssouadNagataDimLE_of_arsinh_dist`: preservation of `HasAssouadNagataDimLE` under the
  concave radial metric deformation `dist (e u) (e v) = 2 * √2 * Real.arsinh (dist u v / 2)`.
* `Matrix.PosDefMatrix.posDefNagataBound`, `Matrix.PosDefMatrix.hasAssouadNagataDimLE`,
  `Matrix.PosDefMatrix.assouadNagataDim_lt_top`: finite Assouad--Nagata dimension of
  `PosDefMatrix (Fin m)` for all `m : ℕ`.
* `Matrix.PosDefMatrix.exists_isSnowflakeEmbedding`,
  `Matrix.PosDefMatrix.exists_isSnowflakeEmbedding_of_mem_Ioo`: existence of snowflake embeddings
  of `PosDefMatrix (Fin m)` into $\ell^2(\mathbb{N}, \mathbb{R})$.
* `InnerProductForm.assouadNagataDim_lt_top`, `InnerProductForm.exists_isSnowflakeEmbedding`,
  `InnerProductForm.exists_isSnowflakeEmbedding_of_mem_Ioo`: finite Assouad--Nagata dimension and
  snowflake embeddings for `InnerProductForm V` on every finite-dimensional real vector space `V`.
* Concrete witnesses for `PosDefMatrix (Fin 2)` and `InnerProductForm (Fin 2 → ℝ)`.
-/

@[expose] public section

noncomputable section

open Set Matrix
open scoped MatrixOrder

/-! ### 1. General Assouad--Nagata Permanence Principles -/

namespace Metric

section AssouadNagataPermanence

/-- **Product permanence for Assouad--Nagata dimension**: if `HasAssouadNagataDimLE n X` and
`HasAssouadNagataDimLE k Y`, then `HasAssouadNagataDimLE ((n + 1) * (k + 1) - 1) (X × Y)`. -/
theorem HasAssouadNagataDimLE.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {n k : ℕ} (hX : HasAssouadNagataDimLE n X) (hY : HasAssouadNagataDimLE k Y) :
    HasAssouadNagataDimLE ((n + 1) * (k + 1) - 1) (X × Y) := by
  obtain ⟨cX, hcX, hcolX⟩ := hasAssouadNagataDimLE_iff_coloring.mp hX
  obtain ⟨cY, hcY, hcolY⟩ := hasAssouadNagataDimLE_iff_coloring.mp hY
  have hpos : 0 < (n + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos k)
  have hcard : (n + 1) * (k + 1) - 1 + 1 = (n + 1) * (k + 1) := Nat.sub_add_cancel hpos
  let e : Fin ((n + 1) * (k + 1) - 1 + 1) ≃ Fin (n + 1) × Fin (k + 1) :=
    (finCongr hcard).trans finProdFinEquiv.symm
  refine hasAssouadNagataDimLE_iff_coloring.mpr
    ⟨max cX cY, lt_max_of_lt_left hcX, fun s hs ↦ ?_⟩
  obtain ⟨𝒰, h𝒰⟩ := hcolX s hs
  obtain ⟨𝒱, h𝒱⟩ := hcolY s hs
  let 𝒲 : Fin ((n + 1) * (k + 1) - 1 + 1) → Set (Set (X × Y)) := fun c ↦
    Set.image2 (· ×ˢ ·) (𝒰 (e c).1) (𝒱 (e c).2)
  refine ⟨𝒲, fun c ↦ ?_, fun c ↦ ?_, fun ⟨x, y⟩ ↦ ?_⟩
  · rintro _ ⟨U, hU, V, hV, rfl⟩ p hp q hq
    rw [Prod.dist_eq]
    exact max_le
      ((h𝒰.1 (e c).1 U hU p.1 hp.1 q.1 hq.1).trans
        (mul_le_mul_of_nonneg_right (le_max_left cX cY) hs.le))
      ((h𝒱.1 (e c).2 V hV p.2 hp.2 q.2 hq.2).trans
        (mul_le_mul_of_nonneg_right (le_max_right cX cY) hs.le))
  · rintro _ ⟨U₁, hU₁, V₁, hV₁, rfl⟩ _ ⟨U₂, hU₂, V₂, hV₂, rfl⟩ hne p hp q hq
    rw [Prod.dist_eq]
    by_cases hU : U₁ = U₂
    · have hV : V₁ ≠ V₂ := fun hV ↦ hne (by rw [hU, hV])
      exact lt_max_of_lt_right (h𝒱.2.1 (e c).2 hV₁ hV₂ hV p.2 hp.2 q.2 hq.2)
    · exact lt_max_of_lt_left (h𝒰.2.1 (e c).1 hU₁ hU₂ hU p.1 hp.1 q.1 hq.1)
  · obtain ⟨U, hU, hx⟩ := h𝒰.2.2 x
    obtain ⟨V, hV, hy⟩ := h𝒱.2.2 y
    rcases mem_iUnion.mp hU with ⟨i, hi⟩
    rcases mem_iUnion.mp hV with ⟨j, hj⟩
    refine ⟨U ×ˢ V, mem_iUnion.mpr ⟨e.symm (i, j), U, ?_, V, ?_, rfl⟩, hx, hy⟩
    · simpa only [Equiv.apply_symm_apply] using hi
    · simpa only [Equiv.apply_symm_apply] using hj

/-- Product of two pseudometric spaces with finite Assouad--Nagata dimension has finite
Assouad--Nagata dimension. -/
theorem assouadNagataDim_prod_lt_top {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : assouadNagataDim X < ⊤) (hY : assouadNagataDim Y < ⊤) :
    assouadNagataDim (X × Y) < ⊤ := by
  have hX' : ∃ n : ℕ, HasAssouadNagataDimLE n X := by
    have h : ¬ assouadNagataDim X = ⊤ := hX.ne
    rw [assouadNagataDim_eq_top_iff] at h; push Not at h; exact h
  have hY' : ∃ k : ℕ, HasAssouadNagataDimLE k Y := by
    have h : ¬ assouadNagataDim Y = ⊤ := hY.ne
    rw [assouadNagataDim_eq_top_iff] at h; push Not at h; exact h
  obtain ⟨n, hn⟩ := hX'
  obtain ⟨k, hk⟩ := hY'
  exact lt_of_le_of_lt (assouadNagataDim_le_natCast_iff.mpr (hn.prod hk)) (WithTop.coe_lt_top _)

/-- **Hurewicz-type fiber-retraction theorem for Assouad--Nagata dimension**: if `f : X → Y` is
`L`-Lipschitz (`0 < L`), `HasAssouadNagataDimLE n Y`, and every preimage of a closed ball
`closedBall y₀ R` admits an `(A * R)`-rough isometry into a fixed pseudometric fiber model `F`
satisfying `HasAssouadNagataDimLE k F`, then `HasAssouadNagataDimLE ((n + 1) * (k + 1) - 1) X`. -/
theorem hasAssouadNagataDimLE_of_fiber_retraction {X Y F : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace F] {f : X → Y} {L : ℝ} (hL : 0 < L)
    (hf : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ L * dist x₁ x₂) {n k : ℕ}
    (hY : HasAssouadNagataDimLE n Y) (hF : HasAssouadNagataDimLE k F) {A : ℝ} (hA : 0 ≤ A)
    (hfib : ∀ (y₀ : Y) (R : ℝ), 0 < R →
      ∃ π : {x : X // dist (f x) y₀ ≤ R} → F,
        ∀ x₁ x₂ : {x : X // dist (f x) y₀ ≤ R},
          |dist x₁.1 x₂.1 - dist (π x₁) (π x₂)| ≤ A * R) :
    HasAssouadNagataDimLE ((n + 1) * (k + 1) - 1) X := by
  classical
  obtain ⟨cY, hcY, hcolY⟩ := hasAssouadNagataDimLE_iff_coloring.mp hY
  obtain ⟨cF, hcF, hcolF⟩ := hasAssouadNagataDimLE_iff_coloring.mp hF
  have hpos : 0 < (n + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos k)
  have hcard : (n + 1) * (k + 1) - 1 + 1 = (n + 1) * (k + 1) := Nat.sub_add_cancel hpos
  let e : Fin ((n + 1) * (k + 1) - 1 + 1) ≃ Fin (n + 1) × Fin (k + 1) :=
    (finCongr hcard).trans finProdFinEquiv.symm
  let C : ℝ := cF * (1 + A * cY * L) + A * cY * L
  have hCpos : 0 < C := by positivity
  refine hasAssouadNagataDimLE_iff_coloring.mpr ⟨C, hCpos, fun s hs ↦ ?_⟩
  let R : ℝ := cY * (L * s)
  have hR : 0 < R := by positivity
  let s' : ℝ := (1 + A * cY * L) * s
  have hs' : 0 < s' := by positivity
  obtain ⟨𝒰, h𝒰⟩ := hcolY (L * s) (by positivity)
  obtain ⟨𝒱, h𝒱⟩ := hcolF s' hs'
  let basePt : ∀ U : Set Y, U.Nonempty → Y := fun _ hne ↦ hne.choose
  have hbaseMem : ∀ (U : Set Y) (hne : U.Nonempty), basePt U hne ∈ U :=
    fun _ hne ↦ hne.choose_spec
  let πOf (U : Set Y) (hne : U.Nonempty) : {x : X // dist (f x) (basePt U hne) ≤ R} → F :=
    (hfib (basePt U hne) R hR).choose
  have hπOf (U : Set Y) (hne : U.Nonempty) :
      ∀ x₁ x₂ : {x : X // dist (f x) (basePt U hne) ≤ R},
        |dist x₁.1 x₂.1 - dist (πOf U hne x₁) (πOf U hne x₂)| ≤ A * R :=
    (hfib (basePt U hne) R hR).choose_spec
  let Wset (i : Fin (n + 1)) (j : Fin (k + 1)) : Set (Set X) :=
    {W : Set X | ∃ (U : Set Y) (hUi : U ∈ 𝒰 i) (hne : U.Nonempty) (V : Set F) (_ : V ∈ 𝒱 j),
      W = {x : X | ∃ hx : f x ∈ U,
        πOf U hne ⟨x, h𝒰.1 i U hUi (f x) hx (basePt U hne) (hbaseMem U hne)⟩ ∈ V}}
  refine ⟨fun c ↦ Wset (e c).1 (e c).2, fun c ↦ ?_, fun c ↦ ?_, fun x ↦ ?_⟩
  · rintro W ⟨U, hUi, hne, V, hVj, rfl⟩ x₁ ⟨hx₁, hπ₁⟩ x₂ ⟨hx₂, hπ₂⟩
    have hdistπ := h𝒱.1 (e c).2 V hVj _ hπ₁ _ hπ₂
    have hrough := hπOf U hne
      ⟨x₁, h𝒰.1 (e c).1 U hUi (f x₁) hx₁ (basePt U hne) (hbaseMem U hne)⟩
      ⟨x₂, h𝒰.1 (e c).1 U hUi (f x₂) hx₂ (basePt U hne) (hbaseMem U hne)⟩
    have h1 : dist x₁ x₂ - dist
        (πOf U hne ⟨x₁, h𝒰.1 (e c).1 U hUi (f x₁) hx₁ (basePt U hne) (hbaseMem U hne)⟩)
        (πOf U hne ⟨x₂, h𝒰.1 (e c).1 U hUi (f x₂) hx₂ (basePt U hne) (hbaseMem U hne)⟩) ≤ A * R :=
      (abs_le.mp hrough).2
    have hCs : C * s = cF * s' + A * R := by dsimp only [C, s', R]; ring
    linarith
  · rintro W₁ ⟨U₁, hU₁, hne₁, V₁, hV₁, rfl⟩ W₂ ⟨U₂, hU₂, hne₂, V₂, hV₂, rfl⟩ hneW
      x₁ ⟨hx₁, hπ₁⟩ x₂ ⟨hx₂, hπ₂⟩
    by_cases hUeq : U₁ = U₂
    · subst hUeq
      have hVne : V₁ ≠ V₂ := fun hV ↦ hneW (by subst hV; rfl)
      have hsepπ : s' < dist
          (πOf U₁ hne₁ ⟨x₁, h𝒰.1 (e c).1 U₁ hU₁ (f x₁) hx₁ (basePt U₁ hne₁) (hbaseMem U₁ hne₁)⟩)
          (πOf U₁ hne₁ ⟨x₂, h𝒰.1 (e c).1 U₁ hU₁ (f x₂) hx₂ (basePt U₁ hne₁) (hbaseMem U₁ hne₁)⟩) :=
        h𝒱.2.1 (e c).2 hV₁ hV₂ hVne _ hπ₁ _ hπ₂
      have hrough := hπOf U₁ hne₁
        ⟨x₁, h𝒰.1 (e c).1 U₁ hU₁ (f x₁) hx₁ (basePt U₁ hne₁) (hbaseMem U₁ hne₁)⟩
        ⟨x₂, h𝒰.1 (e c).1 U₁ hU₁ (f x₂) hx₂ (basePt U₁ hne₁) (hbaseMem U₁ hne₁)⟩
      have h1 : -(A * R) ≤ dist x₁ x₂ - dist
          (πOf U₁ hne₁ ⟨x₁, h𝒰.1 (e c).1 U₁ hU₁ (f x₁) hx₁ (basePt U₁ hne₁) (hbaseMem U₁ hne₁)⟩)
          (πOf U₁ hne₁ ⟨x₂, h𝒰.1 (e c).1 U₁ hU₁ (f x₂) hx₂ (basePt U₁ hne₁) (hbaseMem U₁ hne₁)⟩) :=
        (abs_le.mp hrough).1
      have hAR : s' - A * R = s := by dsimp only [s', R]; ring
      linarith
    · have hsepY : L * s < dist (f x₁) (f x₂) :=
        h𝒰.2.1 (e c).1 hU₁ hU₂ hUeq (f x₁) hx₁ (f x₂) hx₂
      have hLip : dist (f x₁) (f x₂) ≤ L * dist x₁ x₂ := hf x₁ x₂
      exact lt_of_mul_lt_mul_left (hsepY.trans_le hLip) hL.le
  · obtain ⟨U, hUmem, hfx⟩ := h𝒰.2.2 (f x)
    rcases mem_iUnion.mp hUmem with ⟨i, hUi⟩
    have hne : U.Nonempty := ⟨f x, hfx⟩
    obtain ⟨V, hVmem, hπx⟩ := h𝒱.2.2
      (πOf U hne ⟨x, h𝒰.1 i U hUi (f x) hfx (basePt U hne) (hbaseMem U hne)⟩)
    rcases mem_iUnion.mp hVmem with ⟨j, hVj⟩
    refine ⟨{y : X | ∃ hy : f y ∈ U,
        πOf U hne ⟨y, h𝒰.1 i U hUi (f y) hy (basePt U hne) (hbaseMem U hne)⟩ ∈ V},
      mem_iUnion.mpr ⟨e.symm (i, j), ?_⟩, hfx, hπx⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨U, hUi, hne, V, hVj, rfl⟩

private lemma mul_sinh_le_sinh_mul {C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t) :
    C * Real.sinh t ≤ Real.sinh (C * t) := by
  let g : ℝ → ℝ := fun u ↦ Real.sinh (C * u) - C * Real.sinh u
  have hderiv : ∀ u : ℝ, HasDerivAt g (C * (Real.cosh (C * u) - Real.cosh u)) u := fun u ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ C * x) C u := by
      have h := (hasDerivAt_id' u).const_mul C
      rwa [mul_one] at h
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sinh (C * x)) (Real.cosh (C * u) * C) u :=
      (Real.hasDerivAt_sinh (C * u)).comp u hlin
    have h2 : HasDerivAt (fun x : ℝ ↦ C * Real.sinh x) (C * Real.cosh u) u :=
      (Real.hasDerivAt_sinh u).const_mul C
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hderiv u).deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    have hcosh : Real.cosh u ≤ Real.cosh (C * u) := by
      have hle : u ≤ C * u := by nlinarith
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp u ≤ Real.exp (C * u) := Real.exp_le_exp.mpr hle
      have h2 : Real.exp (C * u) * Real.exp (-(C * u)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp_le : Real.exp (-u) * Real.exp (-(C * u)) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      have hid : (Real.exp (C * u) + Real.exp (-(C * u))) - (Real.exp u + Real.exp (-u)) =
          (Real.exp (C * u) - Real.exp u) * (1 - Real.exp (-u) * Real.exp (-(C * u))) := by
        calc (Real.exp (C * u) + Real.exp (-(C * u))) - (Real.exp u + Real.exp (-u))
            = Real.exp (C * u) - Real.exp u +
                (Real.exp (-(C * u)) * (Real.exp u * Real.exp (-u)) -
                  Real.exp (-u) * (Real.exp (C * u) * Real.exp (-(C * u)))) := by
              rw [h2, h3]; ring
          _ = (Real.exp (C * u) - Real.exp u) * (1 - Real.exp (-u) * Real.exp (-(C * u))) := by
              ring
      have hdiff :
          0 ≤ (Real.exp (C * u) - Real.exp u) * (1 - Real.exp (-u) * Real.exp (-(C * u))) :=
        mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hexp_le)
      linarith
    have hC0 : 0 ≤ C := by linarith
    exact mul_nonneg hC0 (sub_nonneg.mpr hcosh)
  have hge := hmono (by simp : (0 : ℝ) ∈ Ici 0) ht ht
  simp only [g, mul_zero, Real.sinh_zero, sub_self, sub_nonneg] at hge
  exact hge

/-- **Concave radial metric deformation preserves Assouad--Nagata dimension**: if `E` has
`HasAssouadNagataDimLE d E` and `e : E ≃ F` satisfies
`dist (e u) (e v) = 2 * √2 * Real.arsinh (dist u v / 2)`, then `F` satisfies
`HasAssouadNagataDimLE d F`. -/
theorem hasAssouadNagataDimLE_of_arsinh_dist {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {d : ℕ} (hE : HasAssouadNagataDimLE d E) (e : E ≃ F)
    (hdist : ∀ u v : E, dist (e u) (e v) = 2 * √2 * Real.arsinh (dist u v / 2)) :
    HasAssouadNagataDimLE d F := by
  obtain ⟨c₀, _, hcolE⟩ := hasAssouadNagataDimLE_iff_coloring.mp hE
  let C : ℝ := max c₀ 1
  have hC1 : 1 ≤ C := le_max_right c₀ 1
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have h2sq : (0 : ℝ) < 2 * √2 := by positivity
  refine hasAssouadNagataDimLE_iff_coloring.mpr ⟨C, hCpos, fun s hs ↦ ?_⟩
  let t : ℝ := s / (2 * √2)
  have ht : 0 < t := div_pos hs h2sq
  let r : ℝ := 2 * Real.sinh t
  have hr : 0 < r := mul_pos two_pos (Real.sinh_pos_iff.mpr ht)
  obtain ⟨𝒰, h𝒰₀⟩ := hcolE r hr
  have h𝒰 : HasMetricColoring r (C * r) d 𝒰 :=
    h𝒰₀.mono_bound (mul_le_mul_of_nonneg_right (le_max_left c₀ 1) hr.le)
  let 𝒱 : Fin (d + 1) → Set (Set F) := fun i ↦ (fun U ↦ e '' U) '' 𝒰 i
  refine ⟨𝒱, fun i ↦ ?_, fun i ↦ ?_, fun y ↦ ?_⟩
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hdist u v]
    have huv : dist u v / 2 ≤ Real.sinh (C * t) := by
      have h1 : dist u v ≤ C * r := h𝒰.1 i U hU u hu v hv
      have h2 : C * (r / 2) ≤ Real.sinh (C * t) := by
        have hr2 : r / 2 = Real.sinh t := by dsimp only [r]; ring
        rw [hr2]
        exact mul_sinh_le_sinh_mul hC1 ht.le
      linarith
    have hars : Real.arsinh (dist u v / 2) ≤ C * t := by
      simpa only [Real.arsinh_sinh] using Real.arsinh_le_arsinh.mpr huv
    calc 2 * √2 * Real.arsinh (dist u v / 2)
        ≤ 2 * √2 * (C * t) := mul_le_mul_of_nonneg_left hars h2sq.le
      _ = C * s := by dsimp only [t]; field_simp [h2sq.ne']
  · rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hUne : U₁ ≠ U₂ := fun h ↦ hne (by subst h; rfl)
    have hsep : r < dist u v := h𝒰.2.1 i hU₁ hU₂ hUne u hu v hv
    have hlt : Real.sinh t < dist u v / 2 := by dsimp only [r] at hsep; linarith
    have hars : t < Real.arsinh (dist u v / 2) := by
      simpa only [Real.arsinh_sinh] using Real.arsinh_lt_arsinh.mpr hlt
    rw [hdist u v]
    calc s = 2 * √2 * t := by dsimp only [t]; field_simp [h2sq.ne']
      _ < 2 * √2 * Real.arsinh (dist u v / 2) := mul_lt_mul_of_pos_left hars h2sq
  · obtain ⟨U, hU, hy⟩ := h𝒰.2.2 (e.symm y)
    rcases mem_iUnion.mp hU with ⟨i, hi⟩
    exact ⟨e '' U, mem_iUnion.mpr ⟨i, U, hi, rfl⟩, e.symm y, hy, e.apply_symm_apply y⟩

private lemma hasAssouadNagataDimLE_pi_fin_real (m : ℕ) :
    HasAssouadNagataDimLE (2 ^ m - 1) (Fin m → ℝ) := by
  induction m with
  | zero =>
    simpa using (hasAssouadNagataDimLE_zero_of_subsingleton (X := Fin 0 → ℝ))
  | succ m ih =>
    have hprod := ih.prod hasAssouadNagataDimLE_one_real
    have hpow : (2 ^ m - 1 + 1) * (1 + 1) - 1 = 2 ^ (m + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    rw [hpow] at hprod
    refine (Isometry.of_dist_eq (f := fun x : Fin (m + 1) → ℝ ↦
      (fun i : Fin m ↦ x i.castSucc, x (Fin.last m))) fun x y ↦ ?_).hasAssouadNagataDimLE hprod
    refine le_antisymm ?_ ?_
    · rw [Prod.dist_eq]
      exact max_le
        ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist x y i.castSucc)
        (dist_le_pi_dist x y (Fin.last m))
    · refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
      rw [Prod.dist_eq]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact le_max_right _ _
      · exact (dist_le_pi_dist (fun k : Fin m ↦ x k.castSucc)
          (fun k : Fin m ↦ y k.castSucc) j).trans (le_max_left _ _)

private lemma hasAssouadNagataDimLE_euclideanSpace_fin (m : ℕ) :
    HasAssouadNagataDimLE (2 ^ m - 1) (EuclideanSpace ℝ (Fin m)) := by
  refine (biLipschitzWith_iff_dist (K₁ := ⟨Real.sqrt m, Real.sqrt_nonneg m⟩) (K₂ := 1)
    (f := WithLp.equiv 2 (Fin m → ℝ)).mpr fun x y ↦ ⟨?_, ?_⟩).hasAssouadNagataDimLE
      (hasAssouadNagataDimLE_pi_fin_real m)
  · change dist x y ≤ Real.sqrt m * dist x.ofLp y.ofLp
    rw [PiLp.dist_eq_of_L2]
    calc Real.sqrt (∑ i : Fin m, dist (x.ofLp i) (y.ofLp i) ^ 2)
        ≤ Real.sqrt (∑ _i : Fin m, dist x.ofLp y.ofLp ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x.ofLp y.ofLp i) 2)
      _ = Real.sqrt (m * dist x.ofLp y.ofLp ^ 2) := by simp [Finset.sum_const]
      _ = Real.sqrt m * dist x.ofLp y.ofLp := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq dist_nonneg]
  · change dist x.ofLp y.ofLp ≤ (1 : NNReal) * dist x y
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).mpr fun i ↦ ?_
    rw [dist_eq_norm, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le (x - y) i).trans_eq (dist_eq_norm x y).symm

end AssouadNagataPermanence

end Metric

/-! ### 2. Quadratic-Form Comparison, Block Decomposition, and Horosphere Distance -/

namespace Matrix

namespace PosDefMatrix

section QuadraticComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posDef_conj_invSqrt (P Q : PosDefMatrix n) :
    ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)).PosDef := by
  simpa only [← conjTranspose_eq_transpose_of_trivial, P.invSqrt.prop.1.eq] using
    Q.prop.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit P.invSqrt.prop.isUnit)

private lemma frobNormSq_cfc_eq_sum_eigenvalues {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (f : ℝ → ℝ) :
    frobNormSq (cfc f B) = ∑ i, f (hB.eigenvalues i) ^ 2 := by
  have hc : (cfc f B).IsHermitian := cfc_predicate f B
  have hsq : (cfc f B)ᵀ * cfc f B = cfc (fun x ↦ f x ^ 2) B := by
    rw [← conjTranspose_eq_transpose_of_trivial, hc.eq,
      ← cfc_mul f f B (B.finite_real_spectrum.continuousOn _)
        (B.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ (sq (f x)).symm
  rw [frobNormSq_eq_trace_transpose_mul, hsq, Matrix.IsHermitian.trace_cfc hB]
  simp

private lemma dist_eq_sqrt_sum_eigenvalues (P Q : PosDefMatrix n) :
    dist P Q = √(∑ i, Real.log ((posDef_conj_invSqrt P Q).1.eigenvalues i) ^ 2) := by
  rw [dist_def, frobNorm_def]
  change √(frobNormSq (cfc Real.log
    ((P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)))) = _
  rw [frobNormSq_cfc_eq_sum_eigenvalues (posDef_conj_invSqrt P Q).1]

private lemma abs_log_eigenvalue_le_dist (P Q : PosDefMatrix n) (i : n) :
    |Real.log ((posDef_conj_invSqrt P Q).1.eigenvalues i)| ≤ dist P Q := by
  have hsq : Real.log ((posDef_conj_invSqrt P Q).1.eigenvalues i) ^ 2 ≤ dist P Q ^ 2 := by
    rw [dist_eq_sqrt_sum_eigenvalues, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.single_le_sum
      (f := fun k ↦ Real.log ((posDef_conj_invSqrt P Q).1.eigenvalues k) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [← sq_abs] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq

private lemma quadForm_isHermitian_spectral {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ n) :
    w.ofLp ⬝ᵥ M *ᵥ w.ofLp = ∑ i, hM.eigenvalues i * ‖hM.eigenvectorBasis.repr w i‖ ^ 2 := by
  have heq : w.ofLp ⬝ᵥ M *ᵥ w.ofLp = @inner ℝ _ _ w (M.toEuclideanLin w) := by
    simp [PiLp.inner_apply, dotProduct, mulVec, toEuclideanLin, toLpLin_apply, mul_comm]
  rw [heq]
  let e := hM.eigenvectorBasis
  have hMe (j : n) : M.toEuclideanLin (e j) = hM.eigenvalues j • e j :=
    WithLp.ofLp_injective 2 (by
      simpa [toEuclideanLin, toLpLin_apply] using hM.mulVec_eigenvectorBasis j)
  conv_lhs => rw [← e.sum_repr' w]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [hMe i, real_inner_smul_right, e.orthonormal.inner_eq_zero hj,
      mul_zero, mul_zero, mul_zero]) (by simp),
    hMe i, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one i, one_pow,
    mul_one, ← e.repr_apply_apply w i, Real.norm_eq_abs, sq_abs]
  ring

private lemma mulVec_dotProduct_mulVec_of_symm {k : Type*} [Fintype k] {A M : Matrix k k ℝ}
    (hA : Aᵀ = A) (z : k → ℝ) :
    (A *ᵥ z) ⬝ᵥ M *ᵥ (A *ᵥ z) = z ⬝ᵥ (A * M * A) *ᵥ z := by
  symm
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hA]

private lemma quadForm_comparison (P Q : PosDefMatrix n) (z : n → ℝ) :
    Real.exp (-dist P Q) * (z ⬝ᵥ (P : Matrix n n ℝ) *ᵥ z) ≤ z ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ z ∧
      z ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ z ≤ Real.exp (dist P Q) * (z ⬝ᵥ (P : Matrix n n ℝ) *ᵥ z) := by
  let M : Matrix n n ℝ :=
    (P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)
  have hM : M.PosDef := posDef_conj_invSqrt P Q
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 ((P.sqrt : Matrix n n ℝ) *ᵥ z)
  have hPsqrtT : (P.sqrt : Matrix n n ℝ)ᵀ = (P.sqrt : Matrix n n ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact P.sqrt.prop.1.eq
  have hquadP : ‖w‖ ^ 2 = z ⬝ᵥ (P : Matrix n n ℝ) *ᵥ z := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : ∑ i, ‖w i‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hnorm]
    have h1 := mulVec_dotProduct_mulVec_of_symm hPsqrtT (M := 1) z
    simpa only [w, Matrix.mul_one, one_mulVec, sqrt_mul_sqrt] using h1
  have hquadQ : w.ofLp ⬝ᵥ M *ᵥ w.ofLp = z ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ z := by
    have hconj : (P.sqrt : Matrix n n ℝ) * M * (P.sqrt : Matrix n n ℝ) = (Q : Matrix n n ℝ) := by
      simp only [M, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P.sqrt : Matrix n n ℝ) (P.invSqrt : Matrix n n ℝ),
        sqrt_mul_invSqrt, Matrix.one_mul, invSqrt_mul_sqrt, Matrix.mul_one]
    have h1 := mulVec_dotProduct_mulVec_of_symm hPsqrtT (M := M) z
    simpa only [w, hconj] using h1
  rw [← hquadP, ← hquadQ, quadForm_isHermitian_spectral hM.1 w,
    ← hM.1.eigenvectorBasis.repr.norm_map w, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.exp_log (hM.eigenvalues_pos i)]
    exact Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_log_eigenvalue_le_dist P Q i))
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← Real.exp_log (hM.eigenvalues_pos i)]
    exact Real.exp_le_exp.mpr (le_of_abs_le (abs_log_eigenvalue_le_dist P Q i))

private lemma dist_le_sqrt_card_mul_of_quadForm {P Q : PosDefMatrix n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : ∀ z : n → ℝ, Real.exp (-δ) * (z ⬝ᵥ (P : Matrix n n ℝ) *ᵥ z) ≤
      z ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ z)
    (hhi : ∀ z : n → ℝ, z ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ z ≤
      Real.exp δ * (z ⬝ᵥ (P : Matrix n n ℝ) *ᵥ z)) :
    dist P Q ≤ √(Fintype.card n : ℝ) * δ := by
  let M : Matrix n n ℝ :=
    (P.invSqrt : Matrix n n ℝ) * (Q : Matrix n n ℝ) * (P.invSqrt : Matrix n n ℝ)
  have hM : M.PosDef := posDef_conj_invSqrt P Q
  have hPinvT : (P.invSqrt : Matrix n n ℝ)ᵀ = (P.invSqrt : Matrix n n ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact P.invSqrt.prop.1.eq
  have heig : ∀ i : n, |Real.log (hM.1.eigenvalues i)| ≤ δ := fun i ↦ by
    let v : EuclideanSpace ℝ n := hM.1.eigenvectorBasis i
    let z : n → ℝ := (P.invSqrt : Matrix n n ℝ) *ᵥ v.ofLp
    have hvnorm : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 := hM.1.eigenvectorBasis.norm_eq_one i
      have hsq : ‖v‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
    have hzP : z ⬝ᵥ (P : Matrix n n ℝ) *ᵥ z = 1 := by
      have hconj : (P.invSqrt : Matrix n n ℝ) * (P : Matrix n n ℝ) *
          (P.invSqrt : Matrix n n ℝ) = 1 := by
        have h := congrArg PosDefMatrix.val (congr_invSqrt_self P)
        simpa only [coe_congr, coe_one, hPinvT] using h
      dsimp only [z]
      rw [mulVec_dotProduct_mulVec_of_symm hPinvT, hconj, one_mulVec, hvnorm]
    have hzQ : z ⬝ᵥ (Q : Matrix n n ℝ) *ᵥ z = hM.1.eigenvalues i := by
      dsimp only [z]
      rw [mulVec_dotProduct_mulVec_of_symm hPinvT]
      change v.ofLp ⬝ᵥ M *ᵥ v.ofLp = _
      rw [hM.1.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hvnorm, mul_one]
    have h1 : Real.exp (-δ) ≤ hM.1.eigenvalues i := by simpa [hzP, hzQ] using hlo z
    have h2 : hM.1.eigenvalues i ≤ Real.exp δ := by simpa [hzP, hzQ] using hhi z
    rw [abs_le]
    exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1,
      by simpa only [Real.log_exp] using Real.log_le_log (hM.eigenvalues_pos i) h2⟩
  rw [dist_eq_sqrt_sum_eigenvalues]
  have hsum : ∑ i : n, Real.log (hM.1.eigenvalues i) ^ 2 ≤ (Fintype.card n : ℝ) * δ ^ 2 := by
    calc ∑ i : n, Real.log (hM.1.eigenvalues i) ^ 2
        ≤ ∑ _i : n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
      _ = (Fintype.card n : ℝ) * δ ^ 2 := by simp
  calc √(∑ i : n, Real.log (hM.1.eigenvalues i) ^ 2)
      ≤ √((Fintype.card n : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(Fintype.card n : ℝ) * δ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]

end QuadraticComparison

/-! ### 3. Block Schur Decomposition, Block-Diagonal Distance, and Exact Horosphere Distance -/

section BlockSchur

private def splitLastEquiv (m : ℕ) : Fin (m + 1) ≃ Fin m ⊕ Unit where
  toFun := Fin.lastCases (Sum.inr ()) Sum.inl
  invFun
    | Sum.inl i => i.castSucc
    | Sum.inr () => Fin.last m
  left_inv x := by refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp
  right_inv
    | Sum.inl i => by simp
    | Sum.inr () => by simp

private def blockDiagMat {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (Matrix.fromBlocks P (0 : Matrix (Fin m) Unit ℝ) (0 : Matrix Unit (Fin m) ℝ)
    (Matrix.of fun _ _ ↦ s)).submatrix (splitLastEquiv m) (splitLastEquiv m)

private lemma blockDiagMat_castSucc_castSucc {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (i j : Fin m) : blockDiagMat P s i.castSucc j.castSucc = P i j := by
  simp [blockDiagMat, splitLastEquiv]

private lemma blockDiagMat_castSucc_last {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (i : Fin m) : blockDiagMat P s i.castSucc (Fin.last m) = 0 := by
  simp [blockDiagMat, splitLastEquiv]

private lemma blockDiagMat_last_castSucc {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ)
    (j : Fin m) : blockDiagMat P s (Fin.last m) j.castSucc = 0 := by
  simp [blockDiagMat, splitLastEquiv]

private lemma blockDiagMat_last_last {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    blockDiagMat P s (Fin.last m) (Fin.last m) = s := by
  simp [blockDiagMat, splitLastEquiv]

private lemma blockDiagMat_mul {m : ℕ} (P₁ P₂ : Matrix (Fin m) (Fin m) ℝ) (s₁ s₂ : ℝ) :
    blockDiagMat P₁ s₁ * blockDiagMat P₂ s₂ = blockDiagMat (P₁ * P₂) (s₁ * s₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [blockDiagMat_last_castSucc, blockDiagMat_castSucc_last, blockDiagMat_last_last]
  · simp [blockDiagMat_last_castSucc, blockDiagMat_castSucc_castSucc, blockDiagMat_last_last]
  · simp [blockDiagMat_castSucc_castSucc, blockDiagMat_castSucc_last, blockDiagMat_last_last]
  · simp [blockDiagMat_castSucc_castSucc, blockDiagMat_castSucc_last, blockDiagMat_last_castSucc,
      Matrix.mul_apply]

private lemma blockDiagMat_transpose {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (blockDiagMat P s)ᵀ = blockDiagMat Pᵀ s := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagMat_castSucc_castSucc, blockDiagMat_castSucc_last, blockDiagMat_last_castSucc,
      blockDiagMat_last_last]

private lemma blockDiagMat_one {m : ℕ} :
    blockDiagMat (1 : Matrix (Fin m) (Fin m) ℝ) 1 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiagMat_castSucc_castSucc, blockDiagMat_castSucc_last, blockDiagMat_last_castSucc,
      blockDiagMat_last_last, Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

private lemma quadForm_nonneg_of_posDef {k : Type*} [Fintype k] {P : Matrix k k ℝ} (hP : P.PosDef)
    (v : k → ℝ) : 0 ≤ v ⬝ᵥ P *ᵥ v := by
  by_cases hv : v = 0
  · simp [hv]
  · simpa only [star_trivial] using (hP.dotProduct_mulVec_pos hv).le

private lemma blockDiagMat_posDef {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    {s : ℝ} (hs : 0 < s) : (blockDiagMat P s).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, blockDiagMat_transpose,
      ← conjTranspose_eq_transpose_of_trivial, hP.1.eq]
  · rw [star_trivial, dotProduct, Fin.sum_univ_castSucc]
    have hmul_cast : ∀ i : Fin m,
        (blockDiagMat P s *ᵥ x) i.castSucc = (P *ᵥ fun j ↦ x j.castSucc) i := fun i ↦ by
      simp [mulVec, dotProduct, Fin.sum_univ_castSucc, blockDiagMat_castSucc_castSucc,
        blockDiagMat_castSucc_last]
    have hmul_last : (blockDiagMat P s *ᵥ x) (Fin.last m) = s * x (Fin.last m) := by
      simp [mulVec, dotProduct, Fin.sum_univ_castSucc, blockDiagMat_last_castSucc,
        blockDiagMat_last_last]
    simp_rw [hmul_cast, hmul_last]
    change (fun j : Fin m ↦ x j.castSucc) ⬝ᵥ (P *ᵥ fun j ↦ x j.castSucc) +
        x (Fin.last m) * (s * x (Fin.last m)) > 0
    have h1 : 0 ≤ (fun j : Fin m ↦ x j.castSucc) ⬝ᵥ (P *ᵥ fun j ↦ x j.castSucc) :=
      quadForm_nonneg_of_posDef hP (fun j ↦ x j.castSucc)
    have h2 : 0 ≤ x (Fin.last m) * (s * x (Fin.last m)) := by nlinarith [sq_nonneg (x (Fin.last m))]
    by_cases hlast : x (Fin.last m) = 0
    · have hcast : (fun j : Fin m ↦ x j.castSucc) ≠ 0 := by
        intro h0
        apply hx
        funext k
        refine Fin.lastCases hlast (fun j ↦ congrFun h0 j) k
      have hpos := hP.dotProduct_mulVec_pos hcast
      rw [star_trivial] at hpos
      linarith
    · have hpos2 : 0 < x (Fin.last m) * (s * x (Fin.last m)) := by
        have hsq : 0 < x (Fin.last m) ^ 2 := sq_pos_of_ne_zero hlast
        nlinarith
      linarith

private def blockDiag {m : ℕ} (P : PosDefMatrix (Fin m)) {s : ℝ} (hs : 0 < s) :
    PosDefMatrix (Fin (m + 1)) :=
  ⟨blockDiagMat P.val s, blockDiagMat_posDef P.prop hs⟩

private lemma cfc_log_blockDiagMat {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    {s : ℝ} (hs : 0 < s) :
    cfc Real.log (blockDiagMat P s) = blockDiagMat (cfc Real.log P) (Real.log s) := by
  have h1 : (blockDiagMat P s).IsHermitian := (blockDiagMat_posDef hP hs).1
  let V₁ : Matrix (Fin (m + 1)) (Fin m) ℝ := Matrix.of fun i j ↦ if i = j.castSucc then 1 else 0
  let V₂ : Matrix (Fin (m + 1)) Unit ℝ := Matrix.of fun i _ ↦ if i = Fin.last m then 1 else 0
  have hint₁ : blockDiagMat P s * V₁ = V₁ * P := by
    ext i j
    simp only [Matrix.mul_apply, V₁, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [blockDiagMat_last_castSucc, (Fin.castSucc_ne_last _).symm]
    · simp [blockDiagMat_castSucc_castSucc, Fin.castSucc_inj]
  have hint₂ : blockDiagMat P s * V₂ = V₂ * Matrix.of (fun _ _ : Unit ↦ s) := by
    ext i j
    simp only [Matrix.mul_apply, V₂, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, one_smul]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [blockDiagMat_last_last]
    · simp [blockDiagMat_castSucc_last, Fin.castSucc_ne_last]
  have hcfc₁ := Matrix.IsHermitian.cfc_mul_eq_mul_cfc h1 hP.1 hint₁ Real.log
  have hS_herm : (Matrix.of (fun _ _ : Unit ↦ s)).IsHermitian := by ext a b; simp
  have hcfc₂ := Matrix.IsHermitian.cfc_mul_eq_mul_cfc h1 hS_herm hint₂ Real.log
  have hcfcS : cfc Real.log (Matrix.of (fun _ _ : Unit ↦ s)) =
      Matrix.of (fun _ _ : Unit ↦ Real.log s) := by
    have hdiag : Matrix.of (fun _ _ : Unit ↦ s) = Matrix.diagonal (fun _ : Unit ↦ s) := by
      ext ⟨⟩ ⟨⟩; simp
    rw [hdiag, show Matrix.diagonal (fun _ : Unit ↦ s) =
        NormedSpace.exp (Matrix.diagonal (fun _ : Unit ↦ Real.log s)) by
      rw [Matrix.exp_diagonal]; congr 1; ext ⟨⟩; simp [← Real.exp_eq_exp_ℝ, Real.exp_log hs],
      IsHermitian.cfc_log_exp (Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _))]
    ext ⟨⟩ ⟨⟩; simp
  rw [hcfcS] at hcfc₂
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hcol := congrFun (congrFun hcfc₂ i) ()
    simp only [Matrix.mul_apply, V₂, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_unique, one_smul] at hcol
    rw [hcol]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [blockDiagMat_last_last]
    · simp [blockDiagMat_castSucc_last, Fin.castSucc_ne_last]
  · have hcol := congrFun (congrFun hcfc₁ i) j'
    simp only [Matrix.mul_apply, V₁, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcol
    rw [hcol]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [blockDiagMat_last_castSucc, (Fin.castSucc_ne_last _).symm]
    · simp [blockDiagMat_castSucc_castSucc, Fin.castSucc_inj]

private lemma frobNormSq_blockDiagMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    frobNormSq (blockDiagMat A t) = frobNormSq A + t ^ 2 := by
  rw [frobNormSq_def, frobNormSq_def, Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc, blockDiagMat_castSucc_castSucc, blockDiagMat_castSucc_last,
    blockDiagMat_last_castSucc, blockDiagMat_last_last]
  simp

private lemma dist_blockDiag {m : ℕ} (P₁ P₂ : PosDefMatrix (Fin m)) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    dist (blockDiag P₁ hs₁) (blockDiag P₂ hs₂) =
      √(dist P₁ P₂ ^ 2 + (Real.log s₁ - Real.log s₂) ^ 2) := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    blockDiagMat (P₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) (√s₁)⁻¹
  have hA : IsUnit A := by
    refine isUnit_iff_exists.mpr ⟨blockDiagMat (P₁.sqrt : Matrix (Fin m) (Fin m) ℝ) (√s₁), ?_, ?_⟩
    · rw [blockDiagMat_mul, invSqrt_mul_sqrt, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs₁).ne',
        blockDiagMat_one]
    · rw [blockDiagMat_mul, sqrt_mul_invSqrt, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs₁).ne',
        blockDiagMat_one]
  have hAT : Aᵀ = A := by
    dsimp only [A]
    rw [blockDiagMat_transpose, ← conjTranspose_eq_transpose_of_trivial, P₁.invSqrt.prop.1.eq]
  have hcongr1 : congr A hA (blockDiag P₁ hs₁) = 1 := by
    ext : 1
    rw [coe_congr, coe_one, hAT]
    change A * blockDiagMat P₁.val s₁ * A = 1
    dsimp only [A]
    rw [blockDiagMat_mul, blockDiagMat_mul]
    have hP1 : (P₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) * P₁.val *
        (P₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      have h := congrArg PosDefMatrix.val (congr_invSqrt_self P₁)
      simpa only [coe_congr, coe_one, ← conjTranspose_eq_transpose_of_trivial,
        P₁.invSqrt.prop.1.eq] using h
    have hs1' : (√s₁)⁻¹ * s₁ * (√s₁)⁻¹ = 1 := by
      have hsq : √s₁ ^ 2 = s₁ := Real.sq_sqrt hs₁.le
      have hne : √s₁ ≠ 0 := (Real.sqrt_pos.mpr hs₁).ne'
      field_simp [hne]; exact hsq.symm
    rw [hP1, hs1', blockDiagMat_one]
  have hcongr2_val : (congr A hA (blockDiag P₂ hs₂) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) =
      blockDiagMat ((P₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) * P₂.val *
        (P₁.invSqrt : Matrix (Fin m) (Fin m) ℝ)) (s₂ / s₁) := by
    rw [coe_congr, hAT]
    change A * blockDiagMat P₂.val s₂ * A = _
    dsimp only [A]
    rw [blockDiagMat_mul, blockDiagMat_mul]
    congr 1
    have hsq : √s₁ ^ 2 = s₁ := Real.sq_sqrt hs₁.le
    have hne : √s₁ ≠ 0 := (Real.sqrt_pos.mpr hs₁).ne'
    field_simp [hne]; nlinarith
  rw [← dist_congr A hA, hcongr1, dist_comm, dist_one_right_eq_frobNorm, hcongr2_val,
    cfc_log_blockDiagMat (posDef_conj_invSqrt P₁ P₂) (div_pos hs₂ hs₁),
    frobNorm_def, frobNormSq_blockDiagMat]
  congr 1
  have h1 : frobNormSq (cfc Real.log ((P₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) * P₂.val *
      (P₁.invSqrt : Matrix (Fin m) (Fin m) ℝ))) = dist P₁ P₂ ^ 2 := by
    rw [dist_def, frobNorm_sq]; rfl
  have h2 : Real.log (s₂ / s₁) ^ 2 = (Real.log s₁ - Real.log s₂) ^ 2 := by
    rw [Real.log_div hs₂.ne' hs₁.ne']; ring
  rw [h1, h2]

private def leadingBlock {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) : PosDefMatrix (Fin m) :=
  ⟨Q.val.submatrix Fin.castSucc Fin.castSucc, Q.prop.submatrix (Fin.castSucc_injective m)⟩

private def lastCol {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) : Fin m → ℝ :=
  fun i ↦ Q.val i.castSucc (Fin.last m)

private def schurVec {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) : Fin m → ℝ :=
  (leadingBlock Q).val⁻¹ *ᵥ lastCol Q

private def schurVal {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) : ℝ :=
  Q.val (Fin.last m) (Fin.last m) - lastCol Q ⬝ᵥ schurVec Q

private lemma quadForm_snoc_one {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) (v : Fin m → ℝ) :
    Fin.snoc v (1 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc v (1 : ℝ) =
      (v + schurVec Q) ⬝ᵥ (leadingBlock Q).val *ᵥ (v + schurVec Q) + schurVal Q := by
  let Q' := (leadingBlock Q).val
  let b := lastCol Q
  let w := schurVec Q
  have hQsymm : ∀ a c, Q.val a c = Q.val c a := fun a c ↦ by
    have h := congrFun (congrFun Q.prop.1.eq c) a
    simpa [conjTranspose_apply] using h
  have hQ'w : Q' *ᵥ w = b := by
    dsimp only [Q', w, schurVec]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (leadingBlock Q).prop.isUnit), one_mulVec]
  have hQ'symm : Q'ᵀ = Q' := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact (leadingBlock Q).prop.1.eq
  have hlhs : Fin.snoc v (1 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc v (1 : ℝ) =
      v ⬝ᵥ Q' *ᵥ v + 2 * (v ⬝ᵥ b) + Q.val (Fin.last m) (Fin.last m) := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, one_mul]
    have h1 : ∀ i : Fin m, (Q.val *ᵥ Fin.snoc v (1 : ℝ)) i.castSucc = (Q' *ᵥ v) i + b i := by
      intro i
      rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp [Q', b, leadingBlock, lastCol, mulVec, dotProduct]
    have h2 : (Q.val *ᵥ Fin.snoc v (1 : ℝ)) (Fin.last m) =
        b ⬝ᵥ v + Q.val (Fin.last m) (Fin.last m) := by
      rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_one]
      congr 1
      simp only [dotProduct, b, lastCol]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hQsymm (Fin.last m) j.castSucc]
    simp_rw [h1, h2, mul_add, Finset.sum_add_distrib]
    change v ⬝ᵥ Q' *ᵥ v + v ⬝ᵥ b + (b ⬝ᵥ v + Q.val (Fin.last m) (Fin.last m)) = _
    rw [dotProduct_comm b v]; ring
  have hrhs : (v + w) ⬝ᵥ Q' *ᵥ (v + w) = v ⬝ᵥ Q' *ᵥ v + 2 * (v ⬝ᵥ b) + b ⬝ᵥ w := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hQ'w]
    have hcross : w ⬝ᵥ Q' *ᵥ v = v ⬝ᵥ b := by
      calc w ⬝ᵥ Q' *ᵥ v = (w ᵥ* Q') ⬝ᵥ v := dotProduct_mulVec w Q' v
        _ = (Q' *ᵥ w) ⬝ᵥ v := by rw [← mulVec_transpose, hQ'symm]
        _ = v ⬝ᵥ b := by rw [hQ'w, dotProduct_comm]
    rw [hcross, dotProduct_comm w b]; ring
  rw [hlhs, hrhs]
  dsimp only [schurVal, b, w]
  ring

private lemma schurVal_pos {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) : 0 < schurVal Q := by
  have h := quadForm_snoc_one Q (-schurVec Q)
  simp only [neg_add_cancel, mulVec_zero, dotProduct_zero, zero_add] at h
  rw [← h]
  have hne : (Fin.snoc (α := fun _ ↦ ℝ) (-schurVec Q) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have hlast := congrFun h0 (Fin.last m); simp at hlast
  simpa only [star_trivial] using Q.prop.dotProduct_mulVec_pos hne

private lemma schurVal_le_quadForm_snoc_one {m : ℕ} (Q : PosDefMatrix (Fin (m + 1)))
    (v : Fin m → ℝ) :
    schurVal Q ≤ Fin.snoc v (1 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc v (1 : ℝ) := by
  rw [quadForm_snoc_one Q v]
  linarith [quadForm_nonneg_of_posDef (leadingBlock Q).prop (v + schurVec Q)]

private lemma quadForm_snoc_one_neg_schurVec {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) :
    Fin.snoc (-schurVec Q) (1 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc (-schurVec Q) (1 : ℝ) = schurVal Q := by
  rw [quadForm_snoc_one Q (-schurVec Q)]; simp

private def shearMat {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if j = Fin.last m then Fin.lastCases 0 w i else 0

private lemma shearMat_castSucc_castSucc {m : ℕ} (w : Fin m → ℝ) (i j : Fin m) :
    shearMat w i.castSucc j.castSucc = if i = j then 1 else 0 := by
  simp [shearMat, Fin.castSucc_inj, Fin.castSucc_ne_last]

private lemma shearMat_castSucc_last {m : ℕ} (w : Fin m → ℝ) (i : Fin m) :
    shearMat w i.castSucc (Fin.last m) = w i := by
  simp [shearMat, Fin.castSucc_ne_last]

private lemma shearMat_last_castSucc {m : ℕ} (w : Fin m → ℝ) (j : Fin m) :
    shearMat w (Fin.last m) j.castSucc = 0 := by
  simp [shearMat, (Fin.castSucc_ne_last j).symm, Fin.castSucc_ne_last]

private lemma shearMat_last_last {m : ℕ} (w : Fin m → ℝ) :
    shearMat w (Fin.last m) (Fin.last m) = 1 := by simp [shearMat]

private lemma shearMat_mul {m : ℕ} (w₁ w₂ : Fin m → ℝ) :
    shearMat w₁ * shearMat w₂ = shearMat (w₁ + w₂) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [shearMat_last_castSucc, shearMat_last_last]
  · simp [shearMat_last_castSucc, shearMat_last_last]
  · simp [shearMat_castSucc_castSucc, shearMat_castSucc_last, shearMat_last_last, add_comm]
  · simp [shearMat_castSucc_castSucc, shearMat_last_castSucc, Finset.sum_ite_eq']

private lemma shearMat_zero {m : ℕ} : shearMat (0 : Fin m → ℝ) = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [shearMat_castSucc_castSucc, shearMat_castSucc_last, shearMat_last_castSucc,
      shearMat_last_last, Matrix.one_apply, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

private lemma isUnit_shearMat {m : ℕ} (w : Fin m → ℝ) : IsUnit (shearMat w) :=
  isUnit_iff_exists.mpr ⟨shearMat (-w),
    by rw [shearMat_mul, add_neg_cancel, shearMat_zero],
    by rw [shearMat_mul, neg_add_cancel, shearMat_zero]⟩

private lemma eq_congr_shearMat_blockDiag {m : ℕ} (Q : PosDefMatrix (Fin (m + 1))) :
    Q = congr (shearMat (schurVec Q)) (isUnit_shearMat (schurVec Q))
      (blockDiag (leadingBlock Q) (schurVal_pos Q)) := by
  let w := schurVec Q; let Q' := (leadingBlock Q).val; let b := lastCol Q
  have hQsymm : ∀ a c, Q.val a c = Q.val c a := fun a c ↦ by
    simpa [conjTranspose_apply] using congrFun (congrFun Q.prop.1.eq c) a
  have hQ'w : Q' *ᵥ w = b := by
    dsimp only [Q', w, schurVec]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (leadingBlock Q).prop.isUnit), one_mulVec]
  have hQ'symm : Q'ᵀ = Q' := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact (leadingBlock Q).prop.1.eq
  have hmid : (shearMat w)ᵀ * blockDiagMat Q' (schurVal Q) =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases (schurVal Q) (fun j' ↦ b j') j)
          (fun i' ↦ Fin.lastCases 0 (fun j' ↦ Q' i' j') j) i := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [shearMat_castSucc_last, shearMat_last_last, blockDiagMat_castSucc_last,
        blockDiagMat_last_last]
    · simp only [transpose_apply, shearMat_castSucc_last, shearMat_last_last,
        blockDiagMat_castSucc_castSucc, blockDiagMat_last_castSucc, mul_zero, add_zero,
        Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hrow : ∑ x : Fin m, w x * Q' x j' = (Q' *ᵥ w) j' := by
        simp only [mulVec, dotProduct]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_comm, show Q' x j' = Q' j' x by
            simpa [transpose_apply] using congrFun (congrFun hQ'symm j') x]
      rw [hrow, hQ'w]
    · simp [shearMat_castSucc_castSucc, shearMat_last_castSucc, blockDiagMat_castSucc_last,
        blockDiagMat_last_last]
    · simp [shearMat_castSucc_castSucc, shearMat_last_castSucc, blockDiagMat_castSucc_castSucc,
        blockDiagMat_last_castSucc]
  ext i j; rw [coe_congr]
  change Q.val i j = ((shearMat w)ᵀ * blockDiagMat Q' (schurVal Q) * shearMat w) i j
  rw [hmid, Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      shearMat_castSucc_last, shearMat_last_last, mul_one]
    change Q.val (Fin.last m) (Fin.last m) = b ⬝ᵥ w + schurVal Q
    dsimp only [schurVal, b, w]; ring
  · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      shearMat_castSucc_castSucc, shearMat_last_castSucc, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]
    rw [hQsymm (Fin.last m) j'.castSucc]; rfl
  · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      shearMat_castSucc_last, shearMat_last_last, zero_mul, add_zero]
    change b i' = (Q' *ᵥ w) i'; rw [hQ'w]
  · simp only [Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
      shearMat_castSucc_castSucc, shearMat_last_castSucc, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_zero]; rfl

private lemma lipschitz_schurProj (m : ℕ) (P Q : PosDefMatrix (Fin (m + 1))) :
    dist (leadingBlock P, Real.log (schurVal P)) (leadingBlock Q, Real.log (schurVal Q)) ≤
      max √(m : ℝ) 1 * dist P Q := by
  rw [Prod.dist_eq, max_le_iff]
  have hcomp := quadForm_comparison P Q
  constructor
  · have hsub : dist (leadingBlock P) (leadingBlock Q) ≤ √(m : ℝ) * dist P Q := by
      have hcard : (Fintype.card (Fin m) : ℝ) = (m : ℝ) := by simp
      rw [← hcard]
      refine dist_le_sqrt_card_mul_of_quadForm dist_nonneg (fun v ↦ ?_) (fun v ↦ ?_)
      · have h := (hcomp (Fin.snoc v (0 : ℝ))).1
        have hP : Fin.snoc v (0 : ℝ) ⬝ᵥ P.val *ᵥ Fin.snoc v (0 : ℝ) =
            v ⬝ᵥ (leadingBlock P).val *ᵥ v := by
          simp [dotProduct, mulVec, Fin.sum_univ_castSucc, leadingBlock]
        have hQ : Fin.snoc v (0 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc v (0 : ℝ) =
            v ⬝ᵥ (leadingBlock Q).val *ᵥ v := by
          simp [dotProduct, mulVec, Fin.sum_univ_castSucc, leadingBlock]
        rwa [hP, hQ] at h
      · have h := (hcomp (Fin.snoc v (0 : ℝ))).2
        have hP : Fin.snoc v (0 : ℝ) ⬝ᵥ P.val *ᵥ Fin.snoc v (0 : ℝ) =
            v ⬝ᵥ (leadingBlock P).val *ᵥ v := by
          simp [dotProduct, mulVec, Fin.sum_univ_castSucc, leadingBlock]
        have hQ : Fin.snoc v (0 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc v (0 : ℝ) =
            v ⬝ᵥ (leadingBlock Q).val *ᵥ v := by
          simp [dotProduct, mulVec, Fin.sum_univ_castSucc, leadingBlock]
        rwa [hP, hQ] at h
    exact hsub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hlog : |Real.log (schurVal P) - Real.log (schurVal Q)| ≤ dist P Q := by
      have h1 : Real.exp (-dist P Q) * schurVal P ≤ schurVal Q := by
        calc Real.exp (-dist P Q) * schurVal P
            ≤ Real.exp (-dist P Q) *
                (Fin.snoc (-schurVec Q) (1 : ℝ) ⬝ᵥ P.val *ᵥ Fin.snoc (-schurVec Q) (1 : ℝ)) :=
              mul_le_mul_of_nonneg_left (schurVal_le_quadForm_snoc_one P (-schurVec Q))
                (Real.exp_pos _).le
          _ ≤ Fin.snoc (-schurVec Q) (1 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc (-schurVec Q) (1 : ℝ) :=
              (hcomp (Fin.snoc (-schurVec Q) (1 : ℝ))).1
          _ = schurVal Q := quadForm_snoc_one_neg_schurVec Q
      have h2 : schurVal Q ≤ Real.exp (dist P Q) * schurVal P := by
        calc schurVal Q
            ≤ Fin.snoc (-schurVec P) (1 : ℝ) ⬝ᵥ Q.val *ᵥ Fin.snoc (-schurVec P) (1 : ℝ) :=
              schurVal_le_quadForm_snoc_one Q (-schurVec P)
          _ ≤ Real.exp (dist P Q) *
                (Fin.snoc (-schurVec P) (1 : ℝ) ⬝ᵥ P.val *ᵥ Fin.snoc (-schurVec P) (1 : ℝ)) :=
              (hcomp (Fin.snoc (-schurVec P) (1 : ℝ))).2
          _ = Real.exp (dist P Q) * schurVal P := by rw [quadForm_snoc_one_neg_schurVec P]
      have hlog1 := Real.log_le_log (mul_pos (Real.exp_pos _) (schurVal_pos P)) h1
      have hlog2 := Real.log_le_log (schurVal_pos Q) h2
      rw [Real.log_mul (Real.exp_pos _).ne' (schurVal_pos P).ne', Real.log_exp] at hlog1 hlog2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [Real.dist_eq]
    calc |Real.log (schurVal P) - Real.log (schurVal Q)|
        ≤ 1 * dist P Q := by simpa only [one_mul] using hlog
      _ ≤ max √(m : ℝ) 1 * dist P Q :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

private def horospherePt {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : PosDefMatrix (Fin (m + 1)) :=
  congr (shearMat u.ofLp) (isUnit_shearMat u.ofLp) 1

private lemma dist_horospherePt_one {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    dist (horospherePt u) 1 = 2 * √2 * Real.arsinh (‖u‖ / 2) := by
  by_cases hu : u = 0
  · subst hu
    have h1 : horospherePt (0 : EuclideanSpace ℝ (Fin m)) = 1 := by
      ext : 1
      simp only [horospherePt, coe_congr, coe_one, Matrix.mul_one]
      change (shearMat (0 : Fin m → ℝ))ᵀ * shearMat (0 : Fin m → ℝ) = 1
      rw [shearMat_zero, transpose_one, Matrix.one_mul]
    rw [h1, dist_self, norm_zero, zero_div, Real.arsinh_zero, mul_zero]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let r : ℝ := ‖u‖
    let v : EuclideanSpace ℝ (Fin m) := r⁻¹ • u
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq] using hsq
    have hu_eq : u.ofLp = r • v.ofLp := by
      ext i; simp only [v, r, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
      rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
    let t : ℝ := Real.arsinh (r / 2)
    have ht : 0 < t := Real.arsinh_pos_iff.mpr (by positivity)
    let lp : ℝ := Real.exp (2 * t)
    let lm : ℝ := Real.exp (-(2 * t))
    have hsinh : Real.sinh t = r / 2 := Real.sinh_arsinh (r / 2)
    have hexp_inv : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_diff : Real.exp t - Real.exp (-t) = r := by
      have := Real.sinh_eq t; linarith [hsinh]
    have hlp_eq : lp = 1 + r * Real.exp t := by
      have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
        rw [show 2 * t = t + t by ring, Real.exp_add]
      dsimp only [lp]; rw [h2t]; linear_combination Real.exp t * hexp_diff + hexp_inv
    have hlm_eq : lm = 1 - r * Real.exp (-t) := by
      have h2t : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
        rw [show -(2 * t) = -t + -t by ring, Real.exp_add]
      dsimp only [lm]; rw [h2t]; linear_combination -Real.exp (-t) * hexp_diff + hexp_inv
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := (horospherePt u).val
    have hM_entry : ∀ i j, M i j =
        Fin.lastCases
          (Fin.lastCases (1 + r ^ 2) (fun j' ↦ u.ofLp j') j)
          (fun i' ↦ Fin.lastCases (u.ofLp i') (fun j' ↦ if i' = j' then 1 else 0) j) i := by
      intro i j
      have hM_def : M = (shearMat u.ofLp)ᵀ * shearMat u.ofLp := by
        simp [M, horospherePt, coe_congr, coe_one]
      rw [hM_def, Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [transpose_apply, shearMat_castSucc_last, shearMat_last_last, mul_one,
          Fin.lastCases_last]
        have hsum_u : ∑ x : Fin m, u.ofLp x * u.ofLp x = r ^ 2 := by
          have hsq : r ^ 2 = ∑ x : Fin m, ‖u.ofLp x‖ ^ 2 := EuclideanSpace.norm_sq_eq u
          rw [hsq]; refine Finset.sum_congr rfl fun x _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
        rw [hsum_u, add_comm]
      · simp [shearMat_castSucc_last, shearMat_castSucc_castSucc, shearMat_last_castSucc]
      · simp [shearMat_castSucc_castSucc, shearMat_castSucc_last, shearMat_last_castSucc]
      · simp [shearMat_castSucc_castSucc, shearMat_last_castSucc, eq_comm]
    have hM_mulVec : ∀ (x : Fin m → ℝ) (a : ℝ),
        M *ᵥ Fin.snoc x a = Fin.snoc (x + a • u.ofLp) (u.ofLp ⬝ᵥ x + (1 + r ^ 2) * a) := by
      intro x a; ext i; rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [hM_entry, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last]; rfl
      · simp only [hM_entry, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.snoc v.ofLp (Real.exp t))
    let em : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.snoc v.ofLp (-Real.exp (-t)))
    have hM_ep : M.toEuclideanLin ep = lp • ep := by
      apply WithLp.ofLp_injective 2
      change M *ᵥ Fin.snoc v.ofLp (Real.exp t) = lp • Fin.snoc v.ofLp (Real.exp t)
      rw [hM_mulVec, hu_eq]; ext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, smul_dotProduct, hv_dot, mul_one]
        rw [hlp_eq]; linear_combination -r * hexp_inv - r * Real.exp t * hexp_diff
      · simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hlp_eq]; ring
    have hM_em : M.toEuclideanLin em = lm • em := by
      apply WithLp.ofLp_injective 2
      change M *ᵥ Fin.snoc v.ofLp (-Real.exp (-t)) = lm • Fin.snoc v.ofLp (-Real.exp (-t))
      rw [hM_mulVec, hu_eq]; ext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul, smul_dotProduct, hv_dot, mul_one]
        rw [hlm_eq]; linear_combination -r * hexp_inv + r * Real.exp (-t) * hexp_diff
      · simp only [Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hlm_eq]; ring
    have hep_norm : ‖ep‖ ^ 2 = 1 + Real.exp (2 * t) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [ep, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs]
      have h1 : ∑ i : Fin m, v.ofLp i ^ 2 = 1 := by simpa [dotProduct, sq] using hv_dot
      rw [h1, ← Real.exp_nat_mul]; norm_num
    have hem_norm : ‖em‖ ^ 2 = 1 + Real.exp (-(2 * t)) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [em, Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, abs_neg, sq_abs]
      have h1 : ∑ i : Fin m, v.ofLp i ^ 2 = 1 := by simpa [dotProduct, sq] using hv_dot
      rw [h1, ← Real.exp_nat_mul]; congr 2; ring
    have hep_em_inner : @inner ℝ _ _ ep em = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp only [ep, em, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial]
      have h1 : ∑ i : Fin m, v.ofLp i * v.ofLp i = 1 := hv_dot
      rw [h1]; linarith [hexp_inv]
    have hem_ep_inner : @inner ℝ _ _ em ep = 0 := by rw [real_inner_comm, hep_em_inner]
    have hep_ne : ep ≠ 0 := fun h ↦ by
      have h0 : ‖ep‖ ^ 2 = 0 := by rw [h, norm_zero, zero_pow two_ne_zero]
      linarith [hep_norm, Real.exp_pos (2 * t)]
    have hem_ne : em ≠ 0 := fun h ↦ by
      have h0 : ‖em‖ ^ 2 = 0 := by rw [h, norm_zero, zero_pow two_ne_zero]
      linarith [hem_norm, Real.exp_pos (-(2 * t))]
    let H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      (2 * t / ‖ep‖ ^ 2) • Matrix.vecMulVec ep.ofLp ep.ofLp +
        (-(2 * t) / ‖em‖ ^ 2) • Matrix.vecMulVec em.ofLp em.ofLp
    have hcfc_eq : cfc Real.log M = H := by
      apply Matrix.toEuclideanLin.injective
      refine LinearMap.ext fun z ↦ ?_
      let c₁ : ℝ := @inner ℝ _ _ ep z / ‖ep‖ ^ 2
      let c₂ : ℝ := @inner ℝ _ _ em z / ‖em‖ ^ 2
      let w₀ : EuclideanSpace ℝ (Fin (m + 1)) := z - c₁ • ep - c₂ • em
      have hw₀_ep : @inner ℝ _ _ ep w₀ = 0 := by
        dsimp only [w₀, c₁, c₂]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hep_em_inner, mul_zero, sub_zero,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hep_ne)), sub_self]
      have hw₀_em : @inner ℝ _ _ em w₀ = 0 := by
        dsimp only [w₀, c₁, c₂]
        rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          hem_ep_inner, mul_zero, sub_zero, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hem_ne)), sub_self]
      have hinner_ep : (v.ofLp ⬝ᵥ fun i ↦ w₀.ofLp i.castSucc) +
          Real.exp t * w₀.ofLp (Fin.last m) = 0 := by
        rw [← hw₀_ep, PiLp.inner_apply, Fin.sum_univ_castSucc]
        simp only [ep, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial,
          dotProduct]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) (mul_comm _ _)
      have hinner_em : (v.ofLp ⬝ᵥ fun i ↦ w₀.ofLp i.castSucc) -
          Real.exp (-t) * w₀.ofLp (Fin.last m) = 0 := by
        rw [← hw₀_em, PiLp.inner_apply, Fin.sum_univ_castSucc]
        simp only [em, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial,
          dotProduct]
        have hs : ∑ i : Fin m, w₀.ofLp i.castSucc * v.ofLp i =
            ∑ i : Fin m, v.ofLp i * w₀.ofLp i.castSucc :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hs]; ring
      have hw₀_last : w₀.ofLp (Fin.last m) = 0 := by
        have hsum : (Real.exp t + Real.exp (-t)) * w₀.ofLp (Fin.last m) = 0 := by linarith
        exact (mul_eq_zero.mp hsum).resolve_left
          (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
      have hw₀_v : v.ofLp ⬝ᵥ (fun i ↦ w₀.ofLp i.castSucc) = 0 := by
        rw [hw₀_last, mul_zero, add_zero] at hinner_ep; exact hinner_ep
      have hM_w₀ : M.toEuclideanLin w₀ = (1 : ℝ) • w₀ := by
        apply WithLp.ofLp_injective 2
        have hw₀_snoc : w₀.ofLp = Fin.snoc (fun i ↦ w₀.ofLp i.castSucc) 0 := by
          ext i; refine Fin.lastCases (by simp [hw₀_last]) (fun j ↦ by simp) i
        change M *ᵥ w₀.ofLp = (1 : ℝ) • w₀.ofLp
        rw [one_smul, hw₀_snoc, hM_mulVec, zero_smul, add_zero, mul_zero, add_zero, hu_eq,
          smul_dotProduct, hw₀_v, smul_zero]
      have hcfc_ep : (cfc Real.log M).toEuclideanLin ep = (2 * t) • ep := by
        have h := (horospherePt u).prop.1.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hM_ep
        change (cfc Real.log M).toEuclideanLin ep = (Real.log lp) • ep at h
        rwa [Real.log_exp] at h
      have hcfc_em : (cfc Real.log M).toEuclideanLin em = (-(2 * t)) • em := by
        have h := (horospherePt u).prop.1.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hM_em
        change (cfc Real.log M).toEuclideanLin em = (Real.log lm) • em at h
        rwa [Real.log_exp] at h
      have hcfc_w₀ : (cfc Real.log M).toEuclideanLin w₀ = 0 := by
        have h := (horospherePt u).prop.1.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log hM_w₀
        change (cfc Real.log M).toEuclideanLin w₀ = (Real.log 1) • w₀ at h
        rwa [Real.log_one, zero_smul] at h
      have hz_decomp : z = c₁ • ep + c₂ • em + w₀ := by dsimp only [w₀]; abel
      have hLHS : (cfc Real.log M).toEuclideanLin z =
          (c₁ * (2 * t)) • ep + (c₂ * (-(2 * t))) • em := by
        conv_lhs => rw [hz_decomp]
        rw [map_add, map_add, map_smul, map_smul, hcfc_ep, hcfc_em, hcfc_w₀, add_zero,
          smul_smul, smul_smul]
      have hRHS : H.toEuclideanLin z = (c₁ * (2 * t)) • ep + (c₂ * (-(2 * t))) • em := by
        apply WithLp.ofLp_injective 2
        change H *ᵥ z.ofLp = _
        have hvec (a : EuclideanSpace ℝ (Fin (m + 1))) :
            Matrix.vecMulVec a.ofLp a.ofLp *ᵥ z.ofLp = (@inner ℝ _ _ a z) • a.ofLp := by
          ext i
          simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rw [mul_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        dsimp only [H]
        rw [add_mulVec, smul_mulVec, smul_mulVec, hvec ep, hvec em, smul_smul, smul_smul]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul,
          c₁, c₂]
        ring
      exact hLHS.trans hRHS.symm
    rw [dist_one_right_eq_frobNorm]
    change frobNorm (cfc Real.log M) = _
    rw [hcfc_eq, frobNorm_def, frobNormSq_eq_trace_transpose_mul]
    have hHT : Hᵀ = H := by
      dsimp only [H]
      rw [transpose_add, transpose_smul, transpose_smul, transpose_vecMulVec, transpose_vecMulVec]
    have hvv (a b : EuclideanSpace ℝ (Fin (m + 1))) :
        Matrix.vecMulVec a.ofLp a.ofLp * Matrix.vecMulVec b.ofLp b.ofLp =
          (@inner ℝ _ _ a b) • Matrix.vecMulVec a.ofLp b.ofLp := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have htr_vv (a : EuclideanSpace ℝ (Fin (m + 1))) :
        (Matrix.vecMulVec a.ofLp a.ofLp).trace = ‖a‖ ^ 2 := by
      rw [trace, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [diag_apply, vecMulVec_apply, Real.norm_eq_abs, sq]
    have hH2_tr : (Hᵀ * H).trace = 8 * t ^ 2 := by
      rw [hHT]; dsimp only [H]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, hvv ep ep, hvv ep em, hvv em ep, hvv em em,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hep_em_inner, hem_ep_inner]
      simp only [zero_smul, smul_zero, add_zero, zero_add, trace_add, trace_smul, htr_vv,
        smul_eq_mul]
      have hnp : ‖ep‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hep_ne)
      have hnm : ‖em‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hem_ne)
      field_simp [hnp, hnm]; ring
    rw [hH2_tr]
    have h8 : 8 * t ^ 2 = (2 * √2 * t) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
    rw [h8, Real.sqrt_sq (by positivity)]

private lemma dist_horospherePt {m : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin m)) :
    dist (horospherePt u₁) (horospherePt u₂) = 2 * √2 * Real.arsinh (dist u₁ u₂ / 2) := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := shearMat (-u₂.ofLp)
  have hA : IsUnit A := isUnit_shearMat (-u₂.ofLp)
  have hcongr1 : congr A hA (horospherePt u₁) = horospherePt (u₁ - u₂) := by
    ext : 1; simp only [horospherePt, coe_congr, coe_one, Matrix.mul_one, A]
    have h1 : (shearMat (-u₂.ofLp))ᵀ * ((shearMat u₁.ofLp)ᵀ * shearMat u₁.ofLp) *
        shearMat (-u₂.ofLp) =
        (shearMat u₁.ofLp * shearMat (-u₂.ofLp))ᵀ * (shearMat u₁.ofLp * shearMat (-u₂.ofLp)) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [h1, shearMat_mul]
    have heq : u₁.ofLp + -u₂.ofLp = (u₁ - u₂).ofLp := by ext i; simp [sub_eq_add_neg]
    rw [heq]
  have hcongr2 : congr A hA (horospherePt u₂) = 1 := by
    ext : 1; simp only [horospherePt, coe_congr, coe_one, Matrix.mul_one, A]
    have h1 : (shearMat (-u₂.ofLp))ᵀ * ((shearMat u₂.ofLp)ᵀ * shearMat u₂.ofLp) *
        shearMat (-u₂.ofLp) =
        (shearMat u₂.ofLp * shearMat (-u₂.ofLp))ᵀ * (shearMat u₂.ofLp * shearMat (-u₂.ofLp)) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [h1, shearMat_mul, add_neg_cancel, shearMat_zero, transpose_one, Matrix.one_mul]
  rw [← dist_congr A hA, hcongr1, hcongr2, dist_horospherePt_one, dist_eq_norm]

private def HorosphereModel (m : ℕ) : Type :=
  Set.range (horospherePt (m := m))

private instance instMetricSpaceHorosphereModel (m : ℕ) : MetricSpace (HorosphereModel m) :=
  Subtype.metricSpace

private lemma horospherePt_injective (m : ℕ) : Function.Injective (horospherePt (m := m)) := by
  intro u₁ u₂ h
  have hdist : dist (horospherePt u₁) (horospherePt u₂) = 0 := by rw [h, dist_self]
  rw [dist_horospherePt] at hdist
  have hars : Real.arsinh (dist u₁ u₂ / 2) = 0 :=
    (mul_eq_zero.mp hdist).resolve_left (by positivity)
  have hd0 : dist u₁ u₂ = 0 := by have := Real.arsinh_eq_zero_iff.mp hars; linarith
  exact dist_eq_zero.mp hd0

private lemma hasAssouadNagataDimLE_horosphereModel (m : ℕ) :
    Metric.HasAssouadNagataDimLE (2 ^ m - 1) (HorosphereModel m) := by
  let e : EuclideanSpace ℝ (Fin m) ≃ HorosphereModel m :=
    Equiv.ofInjective (horospherePt (m := m)) (horospherePt_injective m)
  exact Metric.hasAssouadNagataDimLE_of_arsinh_dist
    (Metric.hasAssouadNagataDimLE_euclideanSpace_fin m) e fun u v ↦ by
      change dist (horospherePt u) (horospherePt v) = _; exact dist_horospherePt u v

end BlockSchur

/-! ### 4. Finite Assouad--Nagata Dimension and Snowflake Embeddings for `PosDefMatrix (Fin m)` -/

section MainTheorems

/-- Explicit finite upper bound on the Assouad--Nagata dimension of `PosDefMatrix (Fin m)` produced
by the block Schur complement induction on `m : ℕ`. -/
def posDefNagataBound : ℕ → ℕ
  | 0 => 0
  | m + 1 => ((posDefNagataBound m + 1) * 2) * (2 ^ m) - 1

/-- For every `m : ℕ`, the affine-invariant metric space `Matrix.PosDefMatrix (Fin m)` has finite
Assouad--Nagata dimension bounded above by `posDefNagataBound m`. -/
theorem hasAssouadNagataDimLE (m : ℕ) :
    Metric.HasAssouadNagataDimLE (posDefNagataBound m) (PosDefMatrix (Fin m)) := by
  induction m with
  | zero =>
    have : Subsingleton (PosDefMatrix (Fin 0)) := ⟨fun P Q ↦ by ext i; exact Fin.elim0 i⟩
    exact Metric.hasAssouadNagataDimLE_zero_of_subsingleton
  | succ m ih =>
    let f : PosDefMatrix (Fin (m + 1)) → PosDefMatrix (Fin m) × ℝ :=
      fun Q ↦ (leadingBlock Q, Real.log (schurVal Q))
    let L : ℝ := max √(m : ℝ) 1
    have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
    have hY : Metric.HasAssouadNagataDimLE ((posDefNagataBound m + 1) * (1 + 1) - 1)
        (PosDefMatrix (Fin m) × ℝ) :=
      ih.prod Metric.hasAssouadNagataDimLE_one_real
    have hF : Metric.HasAssouadNagataDimLE (2 ^ m - 1) (HorosphereModel m) :=
      hasAssouadNagataDimLE_horosphereModel m
    have hdim : (((posDefNagataBound m + 1) * (1 + 1) - 1) + 1) * ((2 ^ m - 1) + 1) - 1 =
        posDefNagataBound (m + 1) := by
      have h1 : (posDefNagataBound m + 1) * (1 + 1) - 1 + 1 = (posDefNagataBound m + 1) * 2 := by
        omega
      have h2 : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
      rw [h1, h2]; rfl
    rw [← hdim]
    refine Metric.hasAssouadNagataDimLE_of_fiber_retraction (f := f) hL (lipschitz_schurProj m)
      hY hF (A := 2 * √2) (by positivity) fun ⟨Q₀, t₀⟩ R hR ↦ ?_
    let s₀ : ℝ := Real.exp t₀
    have hs₀ : 0 < s₀ := Real.exp_pos t₀
    let A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      blockDiagMat (Q₀.invSqrt : Matrix (Fin m) (Fin m) ℝ) (√s₀)⁻¹
    have hA₀ : IsUnit A₀ := isUnit_iff_exists.mpr
      ⟨blockDiagMat (Q₀.sqrt : Matrix (Fin m) (Fin m) ℝ) (√s₀),
        by rw [blockDiagMat_mul, invSqrt_mul_sqrt, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs₀).ne',
            blockDiagMat_one],
        by rw [blockDiagMat_mul, sqrt_mul_invSqrt, mul_inv_cancel₀ (Real.sqrt_pos.mpr hs₀).ne',
            blockDiagMat_one]⟩
    let uOf (Q : PosDefMatrix (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 ((√s₀)⁻¹ • ((Q₀.sqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ schurVec Q))
    let π : {Q : PosDefMatrix (Fin (m + 1)) // dist (f Q) (Q₀, t₀) ≤ R} → HorosphereModel m :=
      fun Q ↦ ⟨horospherePt (uOf Q.1), uOf Q.1, rfl⟩
    have hcongr_eq (Q : PosDefMatrix (Fin (m + 1))) :
        congr A₀ hA₀ (congr (shearMat (schurVec Q)) (isUnit_shearMat (schurVec Q))
          (blockDiag Q₀ hs₀)) = horospherePt (uOf Q) := by
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        blockDiagMat (Q₀.sqrt : Matrix (Fin m) (Fin m) ℝ) (√s₀)
      have hBT : Bᵀ = B := by
        dsimp only [B]
        rw [blockDiagMat_transpose, ← conjTranspose_eq_transpose_of_trivial, Q₀.sqrt.prop.1.eq]
      have hB2 : B * B = blockDiagMat Q₀.val s₀ := by
        dsimp only [B]; rw [blockDiagMat_mul, sqrt_mul_sqrt, Real.mul_self_sqrt hs₀.le]
      have hshear_conj : B * shearMat (schurVec Q) * A₀ = shearMat (uOf Q).ofLp := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hBA : ∀ r c, (B * shearMat (schurVec Q)) r c =
            Fin.lastCases
              (Fin.lastCases (√s₀) (fun _ ↦ 0) c)
              (fun r' ↦ Fin.lastCases ((Q₀.sqrt.val *ᵥ schurVec Q) r')
                (fun c' ↦ Q₀.sqrt.val r' c') c) r := by
          intro r c; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
          refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun c' ↦ ?_) c
          · simp [B, blockDiagMat_last_castSucc, blockDiagMat_last_last, shearMat_last_last]
          · simp [B, blockDiagMat_last_castSucc, blockDiagMat_last_last, shearMat_last_castSucc]
          · simp [B, blockDiagMat_castSucc_castSucc, blockDiagMat_castSucc_last,
              shearMat_castSucc_last, mulVec, dotProduct]
          · simp [B, blockDiagMat_castSucc_castSucc, blockDiagMat_castSucc_last,
              shearMat_castSucc_castSucc]
        simp_rw [hBA]
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [A₀, blockDiagMat_last_last, shearMat_last_last,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hs₀).ne']
        · simp [A₀, blockDiagMat_last_castSucc, shearMat_last_castSucc]
        · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, A₀, blockDiagMat_castSucc_last,
            blockDiagMat_last_last, mul_zero, Finset.sum_const_zero, zero_add,
            shearMat_castSucc_last, uOf, Pi.smul_apply, smul_eq_mul]
          ring
        · simp only [Fin.lastCases_castSucc, Fin.lastCases_last, A₀,
            blockDiagMat_castSucc_castSucc, blockDiagMat_last_castSucc, mul_zero, add_zero,
            shearMat_castSucc_castSucc]
          have hmul : ∑ x : Fin m, Q₀.sqrt.val i' x * Q₀.invSqrt.val x j' =
              (Q₀.sqrt.val * Q₀.invSqrt.val) i' j' := rfl
          rw [hmul, sqrt_mul_invSqrt, Matrix.one_apply]
      ext : 1; simp only [coe_congr, horospherePt, coe_one, Matrix.mul_one]
      change A₀ᵀ * ((shearMat (schurVec Q))ᵀ * blockDiagMat Q₀.val s₀ * shearMat (schurVec Q)) *
          A₀ = (shearMat (uOf Q).ofLp)ᵀ * shearMat (uOf Q).ofLp
      rw [← hB2, ← hshear_conj]
      simp only [transpose_mul, hBT, Matrix.mul_assoc]
    have hretract : ∀ Q : {Q : PosDefMatrix (Fin (m + 1)) // dist (f Q) (Q₀, t₀) ≤ R},
        dist Q.1 (congr (shearMat (schurVec Q.1)) (isUnit_shearMat (schurVec Q.1))
          (blockDiag Q₀ hs₀)) ≤ √2 * R := by
      intro Q
      have hdist_eq : dist Q.1 (congr (shearMat (schurVec Q.1)) (isUnit_shearMat (schurVec Q.1))
          (blockDiag Q₀ hs₀)) =
          dist (blockDiag (leadingBlock Q.1) (schurVal_pos Q.1)) (blockDiag Q₀ hs₀) := by
        nth_rw 1 [eq_congr_shearMat_blockDiag Q.1]
        exact dist_congr _ _ _ _
      rw [hdist_eq, dist_blockDiag, show Real.log s₀ = t₀ from Real.log_exp t₀]
      have hle : dist (f Q.1) (Q₀, t₀) ≤ R := Q.2
      rw [Prod.dist_eq, max_le_iff] at hle
      have h1 : dist (leadingBlock Q.1) Q₀ ≤ R := hle.1
      have h2 : |Real.log (schurVal Q.1) - t₀| ≤ R := by simpa only [Real.dist_eq] using hle.2
      have hsum : dist (leadingBlock Q.1) Q₀ ^ 2 + (Real.log (schurVal Q.1) - t₀) ^ 2 ≤
          2 * R ^ 2 := by
        have hs1 : dist (leadingBlock Q.1) Q₀ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
        have hs2 : (Real.log (schurVal Q.1) - t₀) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        linarith
      exact (Real.sqrt_le_sqrt hsum).trans_eq
        (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hR.le])
    refine ⟨π, fun Q₁ Q₂ ↦ ?_⟩
    let Qtilde₁ :=
      congr (shearMat (schurVec Q₁.1)) (isUnit_shearMat (schurVec Q₁.1)) (blockDiag Q₀ hs₀)
    let Qtilde₂ :=
      congr (shearMat (schurVec Q₂.1)) (isUnit_shearMat (schurVec Q₂.1)) (blockDiag Q₀ hs₀)
    have hπdist : dist (π Q₁) (π Q₂) = dist Qtilde₁ Qtilde₂ := by
      change dist (horospherePt (uOf Q₁.1)) (horospherePt (uOf Q₂.1)) = _
      rw [← hcongr_eq Q₁.1, ← hcongr_eq Q₂.1, dist_congr]
    rw [hπdist, abs_le]
    have hr1 : dist Q₁.1 Qtilde₁ ≤ √2 * R := hretract Q₁
    have hr2 : dist Q₂.1 Qtilde₂ ≤ √2 * R := hretract Q₂
    constructor
    · have h1 := dist_triangle Qtilde₁ Q₂.1 Qtilde₂
      have h2 := dist_triangle Qtilde₁ Q₁.1 Q₂.1
      rw [dist_comm Qtilde₁ Q₁.1] at h2; linarith
    · have h1 := dist_triangle Q₁.1 Qtilde₂ Q₂.1
      have h2 := dist_triangle Q₁.1 Qtilde₁ Qtilde₂
      rw [dist_comm Qtilde₂ Q₂.1] at h1; linarith

/-- For every `m : ℕ`, the cone of positive definite matrices `Matrix.PosDefMatrix (Fin m)` equipped
with its affine-invariant Riemannian metric has finite Assouad--Nagata dimension. -/
theorem assouadNagataDim_lt_top (m : ℕ) :
    Metric.assouadNagataDim (PosDefMatrix (Fin m)) < ⊤ :=
  lt_of_le_of_lt (Metric.assouadNagataDim_le_natCast_iff.mpr (hasAssouadNagataDimLE m))
    (WithTop.coe_lt_top _)

/-- For every `m : ℕ`, `Matrix.PosDefMatrix (Fin m)` admits an $\alpha$-snowflake embedding into
$\ell^2(\mathbb{N}, \mathbb{R})$ for some $\alpha \in (0, 1]$ (in fact for every
$\alpha \in (0, 1)$). -/
theorem exists_isSnowflakeEmbedding (m : ℕ) :
    ∃ (α : ℝ), 0 < α ∧ α ≤ 1 ∧
      ∃ f : PosDefMatrix (Fin m) → lp (fun _ : ℕ ↦ ℝ) 2,
        PaperLib.Metric.IsSnowflakeEmbedding α f := by
  obtain ⟨f, hf⟩ := PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top
    (assouadNagataDim_lt_top m) (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨1 / 2, by norm_num, by norm_num, f, hf⟩

/-- Every $\alpha \in (0, 1)$ admits an $\alpha$-snowflake embedding of `PosDefMatrix (Fin m)`
into $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isSnowflakeEmbedding_of_mem_Ioo (m : ℕ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ f : PosDefMatrix (Fin m) → lp (fun _ : ℕ ↦ ℝ) 2, PaperLib.Metric.IsSnowflakeEmbedding α f :=
  PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top
    (assouadNagataDim_lt_top m) hα

end MainTheorems

end PosDefMatrix

end Matrix

/-! ### 5. Transfer to `InnerProductForm V` and Concrete Witnesses -/

namespace InnerProductForm

section AssouadNagata

/-- The canonical affine-invariant metric space `InnerProductForm V` of inner products on any
finite-dimensional real vector space `V` has finite Assouad--Nagata dimension. -/
theorem assouadNagataDim_lt_top (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    Metric.assouadNagataDim (InnerProductForm V) < ⊤ := by
  rw [(gramMatrixIsometryEquiv (Module.finBasis ℝ V)).assouadNagataDim_eq]
  exact Matrix.PosDefMatrix.assouadNagataDim_lt_top (Module.finrank ℝ V)

/-- For every finite-dimensional real vector space `V`, `InnerProductForm V` admits an
$\alpha$-snowflake embedding into $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isSnowflakeEmbedding (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ (α : ℝ), 0 < α ∧ α ≤ 1 ∧
      ∃ f : InnerProductForm V → lp (fun _ : ℕ ↦ ℝ) 2,
        PaperLib.Metric.IsSnowflakeEmbedding α f := by
  obtain ⟨f, hf⟩ := PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top
    (assouadNagataDim_lt_top V) (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨1 / 2, by norm_num, by norm_num, f, hf⟩

/-- Every $\alpha \in (0, 1)$ admits an $\alpha$-snowflake embedding of `InnerProductForm V` into
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem exists_isSnowflakeEmbedding_of_mem_Ioo (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ f : InnerProductForm V → lp (fun _ : ℕ ↦ ℝ) 2, PaperLib.Metric.IsSnowflakeEmbedding α f :=
  PaperLib.Metric.exists_isSnowflakeEmbedding_lp_two_of_assouadNagataDim_lt_top
    (assouadNagataDim_lt_top V) hα

end AssouadNagata

section Witnesses

/-- Concrete witness: `Matrix.PosDefMatrix (Fin 2)` has finite Assouad--Nagata dimension and
admits a `(1 / 2)`-snowflake embedding into $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem witness_posDefMatrix_finTwo_nagata_and_snowflake :
    Metric.assouadNagataDim (Matrix.PosDefMatrix (Fin 2)) < ⊤ ∧
      ∃ f : Matrix.PosDefMatrix (Fin 2) → lp (fun _ : ℕ ↦ ℝ) 2,
        PaperLib.Metric.IsSnowflakeEmbedding (1 / 2 : ℝ) f :=
  ⟨Matrix.PosDefMatrix.assouadNagataDim_lt_top 2,
    Matrix.PosDefMatrix.exists_isSnowflakeEmbedding_of_mem_Ioo 2 ⟨by norm_num, by norm_num⟩⟩

/-- Concrete witness: `InnerProductForm (Fin 2 → ℝ)` has finite Assouad--Nagata dimension and
admits a `(1 / 2)`-snowflake embedding into $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem witness_innerProductForm_finTwo_nagata_and_snowflake :
    Metric.assouadNagataDim (InnerProductForm (Fin 2 → ℝ)) < ⊤ ∧
      ∃ f : InnerProductForm (Fin 2 → ℝ) → lp (fun _ : ℕ ↦ ℝ) 2,
        PaperLib.Metric.IsSnowflakeEmbedding (1 / 2 : ℝ) f :=
  ⟨assouadNagataDim_lt_top (Fin 2 → ℝ),
    exists_isSnowflakeEmbedding_of_mem_Ioo (Fin 2 → ℝ) ⟨by norm_num, by norm_num⟩⟩

end Witnesses

end InnerProductForm
