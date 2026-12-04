/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.EuclideanHessian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Reciprocal Involution and Convexity Preservation

The Godunov–Romenskii reciprocal involution on `EuclideanSpace ℝ (Fin (n + 1))` (with first
coordinate nonzero):

1. **Coordinate and function involutions**: `PaperLib.Convex.reciprocalCoord`
   (`w₀ = u₀⁻¹`, `w_{i+1} = u_{i+1} / u₀`) and `PaperLib.Convex.reciprocalTransform`
   (`ψ(w) = w₀ * φ(reciprocalCoord w)`), with algebraic involutivity on `{u | u.ofLp 0 ≠ 0}`,
   $C^\infty$ regularity, openness, and convexity preservation of `reciprocalCoord '' D` when
   `u₀ > 0` or `u₀ < 0` on `D`.
2. **Zero-order convexity and concavity laws**: exact convex-combination identity
   `PaperLib.Convex.reciprocalTransform_combo_eq`, yielding full `↔` equivalences for `ConvexOn`,
   `StrictConvexOn`, `ConcaveOn`, and `StrictConcaveOn` (preserving type when `u₀ > 0` and
   reversing convex/concave when `u₀ < 0`).
3. **$C^1$ gradient and $C^2$ Hessian congruence**: exact Fréchet derivatives, the invertible
   Frobenius–diagonal congruence matrix `PaperLib.Convex.reciprocalCongruenceMat`, the bilinear
   second derivative identity, and
   `(M u)ᵀ * hessianMat (reciprocalTransform φ) w * M u = u₀ • hessianMat φ u`,
   deducing `↔` equivalences for `IsPosConvexOn`, `IsNegConcaveOn`, `IsPosSemidefHessianOn`, and
   `IsNegSemidefHessianOn`.
4. **Uniform positive convexity sharpness and repairs**: two counterexamples showing
   `IsUnifPosConvexOn` can fail on unbounded `reciprocalCoord '' D` (`u²` on `(0, 1)` and
   `½‖u‖²` on `{1 < u₀}`), together with the compact-subset theorem and the global theorem when
   `reciprocalCoord '' D` is bounded.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Matrix

namespace PaperLib

namespace Convex

section ReciprocalDefinitions

variable {n : ℕ}

/-- The reciprocal coordinate map
`u ↦ (u₀⁻¹, u₁ / u₀, ..., uₙ / u₀)` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def reciprocalCoord (u : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (u.ofLp 0)⁻¹ fun i : Fin n ↦ u.ofLp i.succ / u.ofLp 0)

theorem reciprocalCoord_def (u : EuclideanSpace ℝ (Fin (n + 1))) :
    reciprocalCoord u =
      WithLp.toLp 2 (Fin.cons (u.ofLp 0)⁻¹ fun i : Fin n ↦ u.ofLp i.succ / u.ofLp 0) := by
  rw [reciprocalCoord]

@[grind =] theorem reciprocalCoord_apply (u : EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) :
    (reciprocalCoord u).ofLp k =
      (Fin.cons (u.ofLp 0)⁻¹ (fun i : Fin n ↦ u.ofLp i.succ / u.ofLp 0) :
        Fin (n + 1) → ℝ) k := by
  rw [reciprocalCoord_def]

@[simp] theorem reciprocalCoord_fst (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (reciprocalCoord u).ofLp 0 = (u.ofLp 0)⁻¹ := by
  rw [reciprocalCoord_apply, Fin.cons_zero]

@[simp] theorem reciprocalCoord_succ (u : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (reciprocalCoord u).ofLp i.succ = u.ofLp i.succ / u.ofLp 0 := by
  rw [reciprocalCoord_apply, Fin.cons_succ]

/-- The reciprocal function transformation `ψ(w) = w₀ * φ(reciprocalCoord w)`. -/
noncomputable def reciprocalTransform (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  w.ofLp 0 * φ (reciprocalCoord w)

theorem reciprocalTransform_def (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    reciprocalTransform φ w = w.ofLp 0 * φ (reciprocalCoord w) := by
  rw [reciprocalTransform]

@[simp, grind =] theorem reciprocalTransform_apply (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    reciprocalTransform φ w = w.ofLp 0 * φ (reciprocalCoord w) := by
  rw [reciprocalTransform_def]

@[simp] theorem reciprocalTransform_neg (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    reciprocalTransform (-φ) = -reciprocalTransform φ := by
  ext w; simp only [Pi.neg_apply, reciprocalTransform_apply]; ring

/-- Algebraic involutivity of `reciprocalCoord` on `{u | u.ofLp 0 ≠ 0}`. -/
theorem reciprocalCoord_involutive_of_ne_zero {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u.ofLp 0 ≠ 0) : reciprocalCoord (reciprocalCoord u) = u := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [inv_inv]
  · intro i
    simp only [reciprocalCoord_succ, reciprocalCoord_fst]
    field_simp [hu]

/-- Algebraic involutivity of `reciprocalTransform` at any point with `u.ofLp 0 ≠ 0`. -/
theorem reciprocalTransform_involutive_of_ne_zero
    (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u.ofLp 0 ≠ 0) :
    reciprocalTransform (reciprocalTransform φ) u = φ u := by
  rw [reciprocalTransform_apply, reciprocalTransform_apply,
    reciprocalCoord_involutive_of_ne_zero hu, reciprocalCoord_fst]
  field_simp [hu]

theorem mem_reciprocalCoord_image_iff {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hD : ∀ u ∈ D, u.ofLp 0 ≠ 0) {w : EuclideanSpace ℝ (Fin (n + 1))} :
    w ∈ reciprocalCoord '' D ↔ w.ofLp 0 ≠ 0 ∧ reciprocalCoord w ∈ D := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    have hu0 : u.ofLp 0 ≠ 0 := hD u hu
    refine ⟨?_, ?_⟩
    · simpa [reciprocalCoord_fst] using inv_ne_zero hu0
    · rwa [reciprocalCoord_involutive_of_ne_zero hu0]
  · rintro ⟨hw0, hmem⟩
    exact ⟨reciprocalCoord w, hmem, reciprocalCoord_involutive_of_ne_zero hw0⟩

end ReciprocalDefinitions

section RegularityAndGeometry

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}

/-- `reciprocalCoord` is $C^\infty$ on `{u | u.ofLp 0 ≠ 0}`. -/
theorem contDiffOn_reciprocalCoord :
    ContDiffOn ℝ ⊤ (reciprocalCoord (n := n)) {u | u.ofLp 0 ≠ 0} := by
  let S : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearEquiv
  let p : (k : Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj
  have heq : reciprocalCoord (n := n) =
      fun u ↦ S (fun k ↦ Fin.cases (u.ofLp 0)⁻¹ (fun i : Fin n ↦ u.ofLp i.succ / u.ofLp 0) k) := by
    ext u k
    change (reciprocalCoord u).ofLp k = _
    rw [reciprocalCoord_apply]
    refine Fin.cases rfl (fun _ ↦ rfl) k
  rw [heq]
  refine S.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k ↦ ?_)
  refine Fin.cases ?_ ?_ k
  · have hinv : ContDiffOn ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ (p 0 u)⁻¹)
        {u | u.ofLp 0 ≠ 0} :=
      ((p 0).contDiff.contDiffOn (𝕜 := ℝ)).inv (fun u hu ↦ hu)
    simpa [p] using hinv
  · intro i
    have hi : (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Fin.cases (u.ofLp 0)⁻¹ (fun j : Fin n ↦ u.ofLp j.succ / u.ofLp 0) i.succ) =
        fun u ↦ p i.succ u / p 0 u := by
      ext u; rfl
    rw [hi]
    exact (p i.succ).contDiff.contDiffOn.div (p 0).contDiff.contDiffOn (fun u hu ↦ hu)

/-- When `D` is open and avoids `{u.ofLp 0 = 0}`, `reciprocalCoord '' D` is open. -/
theorem isOpen_reciprocalCoord_image (hD_open : IsOpen D) (hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0) :
    IsOpen (reciprocalCoord '' D) := by
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hopen_nz : IsOpen {w : EuclideanSpace ℝ (Fin (n + 1)) | w.ofLp 0 ≠ 0} :=
    (isOpen_ne (x := (0 : ℝ))).preimage p0.continuous
  have hcont : ContinuousOn (reciprocalCoord (n := n)) {w | w.ofLp 0 ≠ 0} :=
    contDiffOn_reciprocalCoord.continuousOn
  have heq : reciprocalCoord '' D =
      {w | w.ofLp 0 ≠ 0} ∩ reciprocalCoord ⁻¹' D := by
    ext w
    simp only [mem_inter_iff, mem_preimage]
    exact mem_reciprocalCoord_image_iff hD_ne
  rw [heq]
  exact hcont.isOpen_inter_preimage hopen_nz hD_open

/-- `reciprocalTransform φ` inherits $C^k$ regularity from `φ` on `reciprocalCoord '' D`. -/
theorem contDiffOn_reciprocalTransform {k : WithTop ℕ∞}
    (hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0) {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hφ : ContDiffOn ℝ k φ D) :
    ContDiffOn ℝ k (reciprocalTransform φ) (reciprocalCoord '' D) := by
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : reciprocalTransform φ = fun w ↦ p0 w * φ (reciprocalCoord w) := by
    ext w; exact reciprocalTransform_def φ w
  rw [heq]
  have hsub : reciprocalCoord '' D ⊆ {w : EuclideanSpace ℝ (Fin (n + 1)) | w.ofLp 0 ≠ 0} := by
    intro w hw; exact ((mem_reciprocalCoord_image_iff hD_ne).mp hw).1
  have hmap : MapsTo (reciprocalCoord (n := n)) (reciprocalCoord '' D) D := by
    intro w hw; exact ((mem_reciprocalCoord_image_iff hD_ne).mp hw).2
  exact p0.contDiff.contDiffOn.mul
    (hφ.comp ((contDiffOn_reciprocalCoord.of_le le_top).mono hsub) hmap)

private lemma reciprocalCoord_combo_of_same_sign {u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hsign : (0 < u₁.ofLp 0 ∧ 0 < u₂.ofLp 0) ∨ (u₁.ofLp 0 < 0 ∧ u₂.ofLp 0 < 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let w₁ := reciprocalCoord u₁
    let w₂ := reciprocalCoord u₂
    let w := a • w₁ + b • w₂
    let t := b * w₂.ofLp 0 / w.ofLp 0
    w.ofLp 0 ≠ 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ 1 - t = a * w₁.ofLp 0 / w.ofLp 0 ∧
      reciprocalCoord ((1 - t) • u₁ + t • u₂) = w := by
  intro w₁ w₂ w t
  have hu₁ : u₁.ofLp 0 ≠ 0 := by rcases hsign with h | h <;> linarith
  have hu₂ : u₂.ofLp 0 ≠ 0 := by rcases hsign with h | h <;> linarith
  have hw0_eq : a * w₁.ofLp 0 + b * w₂.ofLp 0 = w.ofLp 0 := by simp [w]
  have hw0_ne : w.ofLp 0 ≠ 0 := by
    change a * (u₁.ofLp 0)⁻¹ + b * (u₂.ofLp 0)⁻¹ ≠ 0
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hw1 : 0 < (u₁.ofLp 0)⁻¹ := inv_pos.mpr h1
      have hw2 : 0 < (u₂.ofLp 0)⁻¹ := inv_pos.mpr h2
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · exact ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos ha' hw1) (mul_nonneg hb hw2.le))
    · have hw1 : (u₁.ofLp 0)⁻¹ < 0 := inv_lt_zero.mpr h1
      have hw2 : (u₂.ofLp 0)⁻¹ < 0 := inv_lt_zero.mpr h2
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · exact ne_of_lt (add_neg_of_neg_of_nonpos (by nlinarith) (by nlinarith))
  have ht_nonneg : 0 ≤ t := by
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hw1 : 0 < w₁.ofLp 0 := by simpa [w₁] using inv_pos.mpr h1
      have hw2 : 0 < w₂.ofLp 0 := by simpa [w₂] using inv_pos.mpr h2
      have hw0_pos : 0 < w.ofLp 0 := by
        rw [← hw0_eq]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hw1) (mul_nonneg hb hw2.le)
      exact div_nonneg (mul_nonneg hb hw2.le) hw0_pos.le
    · have hw1 : w₁.ofLp 0 < 0 := by simpa [w₁] using inv_lt_zero.mpr h1
      have hw2 : w₂.ofLp 0 < 0 := by simpa [w₂] using inv_lt_zero.mpr h2
      have hw0_neg : w.ofLp 0 < 0 := by
        rw [← hw0_eq]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · exact add_neg_of_neg_of_nonpos (by nlinarith) (by nlinarith)
      exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb hw2.le) hw0_neg.le
  have h1t : 1 - t = a * w₁.ofLp 0 / w.ofLp 0 := by
    dsimp [t]; rw [← hw0_eq]; field_simp [show a * w₁.ofLp 0 + b * w₂.ofLp 0 ≠
      0 from by rwa [hw0_eq]]
    ring
  have ht_le1 : t ≤ 1 := by
    have hnonneg : 0 ≤ 1 - t := by
      rw [h1t]
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hw1 : 0 < w₁.ofLp 0 := by simpa [w₁] using inv_pos.mpr h1
        have hw2 : 0 < w₂.ofLp 0 := by simpa [w₂] using inv_pos.mpr h2
        have hw0_pos : 0 < w.ofLp 0 := by
          rw [← hw0_eq]
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · exact add_pos_of_pos_of_nonneg (mul_pos ha' hw1) (mul_nonneg hb hw2.le)
        exact div_nonneg (mul_nonneg ha hw1.le) hw0_pos.le
      · have hw1 : w₁.ofLp 0 < 0 := by simpa [w₁] using inv_lt_zero.mpr h1
        have hw2 : w₂.ofLp 0 < 0 := by simpa [w₂] using inv_lt_zero.mpr h2
        have hw0_neg : w.ofLp 0 < 0 := by
          rw [← hw0_eq]
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · exact add_neg_of_neg_of_nonpos (by nlinarith) (by nlinarith)
        exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hw1.le) hw0_neg.le
    linarith
  have hu0_eq : ((1 - t) • u₁ + t • u₂).ofLp 0 = (w.ofLp 0)⁻¹ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1t]
    dsimp [t]
    have hw1_f : w₁.ofLp 0 = (u₁.ofLp 0)⁻¹ := reciprocalCoord_fst u₁
    have hw2_f : w₂.ofLp 0 = (u₂.ofLp 0)⁻¹ := reciprocalCoord_fst u₂
    rw [hw1_f, hw2_f]
    calc a * (u₁.ofLp 0)⁻¹ / w.ofLp 0 * u₁.ofLp 0 + b * (u₂.ofLp 0)⁻¹ / w.ofLp 0 * u₂.ofLp 0
        = (a + b) / w.ofLp 0 := by field_simp [hu₁, hu₂, hw0_ne]
      _ = (w.ofLp 0)⁻¹ := by rw [hab, one_div]
  refine ⟨hw0_ne, ht_nonneg, ht_le1, h1t, ?_⟩
  ext k
  refine Fin.cases ?_ ?_ k
  · rw [reciprocalCoord_fst, hu0_eq, inv_inv]
  · intro i
    rw [reciprocalCoord_succ, hu0_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1t]
    dsimp [t, w₁, w₂]
    simp only [reciprocalCoord_fst]
    have hwi : w.ofLp i.succ =
        a * (u₁.ofLp i.succ / u₁.ofLp 0) + b * (u₂.ofLp i.succ / u₂.ofLp 0) := by
      simp [w, w₁, w₂]
    rw [hwi]
    field_simp [hu₁, hu₂, hw0_ne]

/-- If `D` is convex and `u.ofLp 0 > 0` on `D`, then `reciprocalCoord '' D` is convex. -/
theorem convex_reciprocalCoord_image_of_pos (hD_conv : Convex ℝ D)
    (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) : Convex ℝ (reciprocalCoord '' D) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  obtain ⟨_, ht0, ht1, _, hrec⟩ :=
    reciprocalCoord_combo_of_same_sign (Or.inl ⟨hD_pos u₁ hu₁, hD_pos u₂ hu₂⟩) ha hb hab
  refine ⟨_, hD_conv hu₁ hu₂ (by linarith) ht0 (by ring), hrec⟩

/-- If `D` is convex and `u.ofLp 0 < 0` on `D`, then `reciprocalCoord '' D` is convex. -/
theorem convex_reciprocalCoord_image_of_neg (hD_conv : Convex ℝ D)
    (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) : Convex ℝ (reciprocalCoord '' D) := by
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
  obtain ⟨_, ht0, ht1, _, hrec⟩ :=
    reciprocalCoord_combo_of_same_sign (Or.inr ⟨hD_neg u₁ hu₁, hD_neg u₂ hu₂⟩) ha hb hab
  refine ⟨_, hD_conv hu₁ hu₂ (by linarith) ht0 (by ring), hrec⟩

end RegularityAndGeometry

section ZeroOrderConvexity

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- Exact convex-combination defect identity for `reciprocalTransform`. -/
theorem reciprocalTransform_combo_eq {u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hsign : (0 < u₁.ofLp 0 ∧ 0 < u₂.ofLp 0) ∨ (u₁.ofLp 0 < 0 ∧ u₂.ofLp 0 < 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let w₁ := reciprocalCoord u₁
    let w₂ := reciprocalCoord u₂
    let w := a • w₁ + b • w₂
    let t := b * w₂.ofLp 0 / w.ofLp 0
    reciprocalTransform φ w - (a * reciprocalTransform φ w₁ + b * reciprocalTransform φ w₂) =
      w.ofLp 0 * (φ ((1 - t) • u₁ + t • u₂) - ((1 - t) * φ u₁ + t * φ u₂)) := by
  intro w₁ w₂ w t
  obtain ⟨hw0, _, _, h1t, hrec⟩ := reciprocalCoord_combo_of_same_sign hsign ha hb hab
  have hu₁ : u₁.ofLp 0 ≠ 0 := by rcases hsign with h | h <;> linarith
  have hu₂ : u₂.ofLp 0 ≠ 0 := by rcases hsign with h | h <;> linarith
  change w.ofLp 0 * φ (reciprocalCoord w) -
      (a * (w₁.ofLp 0 * φ (reciprocalCoord w₁)) + b * (w₂.ofLp 0 * φ (reciprocalCoord w₂))) =
    w.ofLp 0 * (φ ((1 - t) • u₁ + t • u₂) - ((1 - t) * φ u₁ + t * φ u₂))
  have hrec_w : reciprocalCoord w = (1 - t) • u₁ + t • u₂ := by
    have hrec' : reciprocalCoord ((1 - t) • u₁ + t • u₂) = w := hrec
    have hx0 : ((1 - t) • u₁ + t • u₂).ofLp 0 ≠ 0 := by
      have hfst := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v.ofLp 0) hrec'
      rw [reciprocalCoord_fst] at hfst
      exact fun h0 ↦ hw0 (by rw [← hfst, h0, inv_zero])
    rw [← hrec']
    exact reciprocalCoord_involutive_of_ne_zero hx0
  rw [hrec_w, show reciprocalCoord w₁ = u₁ from reciprocalCoord_involutive_of_ne_zero hu₁,
    show reciprocalCoord w₂ = u₂ from reciprocalCoord_involutive_of_ne_zero hu₂]
  have h1 : w.ofLp 0 * (1 - t) = a * w₁.ofLp 0 := by
    dsimp only [w, w₁, w₂, t] at h1t ⊢; rw [h1t]; field_simp [hw0]
  have h2 : w.ofLp 0 * t = b * w₂.ofLp 0 := by
    dsimp only [w, w₁, w₂, t]; field_simp [hw0]
  calc w.ofLp 0 * φ ((1 - t) • u₁ + t • u₂) - (a * (w₁.ofLp 0 * φ u₁) + b * (w₂.ofLp 0 * φ u₂))
      = w.ofLp 0 * φ ((1 - t) • u₁ + t • u₂) -
          (w.ofLp 0 * (1 - t) * φ u₁ + w.ofLp 0 * t * φ u₂) := by rw [h1, h2]; ring
    _ = w.ofLp 0 * (φ ((1 - t) • u₁ + t • u₂) - ((1 - t) * φ u₁ + t * φ u₂)) := by ring

private lemma reciprocalTransform_le_of_pos_defect
    {u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))} (hu₁ : 0 < u₁.ofLp 0) (hu₂ : 0 < u₂.ofLp 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hdef : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      φ ((1 - t) • u₁ + t • u₂) ≤ (1 - t) * φ u₁ + t * φ u₂) :
    reciprocalTransform φ (a • reciprocalCoord u₁ + b • reciprocalCoord u₂) ≤
      a * reciprocalTransform φ (reciprocalCoord u₁) +
        b * reciprocalTransform φ (reciprocalCoord u₂) := by
  have hcomb := reciprocalTransform_combo_eq (φ := φ) (Or.inl ⟨hu₁, hu₂⟩) ha hb hab
  obtain ⟨_, ht0, ht1, _, _⟩ :=
    reciprocalCoord_combo_of_same_sign (Or.inl ⟨hu₁, hu₂⟩) ha hb hab
  have hw0_nonneg : 0 ≤ (a • reciprocalCoord u₁ + b • reciprocalCoord u₂).ofLp 0 := by
    change 0 ≤ a * (u₁.ofLp 0)⁻¹ + b * (u₂.ofLp 0)⁻¹
    exact add_nonneg (mul_nonneg ha (inv_pos.mpr hu₁).le) (mul_nonneg hb (inv_pos.mpr hu₂).le)
  have hphi := hdef ht0 ht1
  nlinarith [hcomb, hw0_nonneg, hphi]

private lemma reciprocalTransform_lt_of_pos_defect
    {u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))} (hu₁ : 0 < u₁.ofLp 0) (hu₂ : 0 < u₂.ofLp 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hdef : ∀ {t : ℝ}, 0 < t → t < 1 →
      φ ((1 - t) • u₁ + t • u₂) < (1 - t) * φ u₁ + t * φ u₂) :
    reciprocalTransform φ (a • reciprocalCoord u₁ + b • reciprocalCoord u₂) <
      a * reciprocalTransform φ (reciprocalCoord u₁) +
        b * reciprocalTransform φ (reciprocalCoord u₂) := by
  have hcomb := reciprocalTransform_combo_eq (φ := φ) (Or.inl ⟨hu₁, hu₂⟩) ha.le hb.le hab
  obtain ⟨_, _, _, h1t, _⟩ :=
    reciprocalCoord_combo_of_same_sign (Or.inl ⟨hu₁, hu₂⟩) ha.le hb.le hab
  have hw1_pos : 0 < (reciprocalCoord u₁).ofLp 0 := by simpa using inv_pos.mpr hu₁
  have hw2_pos : 0 < (reciprocalCoord u₂).ofLp 0 := by simpa using inv_pos.mpr hu₂
  have hw0_pos : 0 < (a • reciprocalCoord u₁ + b • reciprocalCoord u₂).ofLp 0 := by
    change 0 < a * (reciprocalCoord u₁).ofLp 0 + b * (reciprocalCoord u₂).ofLp 0
    exact add_pos (mul_pos ha hw1_pos) (mul_pos hb hw2_pos)
  set t := b * (reciprocalCoord u₂).ofLp 0 / (a • reciprocalCoord u₁ +
    b • reciprocalCoord u₂).ofLp 0
  have ht_pos : 0 < t := div_pos (mul_pos hb hw2_pos) hw0_pos
  have ht_lt1 : t < 1 := by
    have h1t_pos : 0 < 1 - t := by rw [h1t]; exact div_pos (mul_pos ha hw1_pos) hw0_pos
    linarith
  have hphi := hdef ht_pos ht_lt1
  nlinarith [hcomb, hw0_pos, hphi]

private lemma reciprocalTransform_le_of_neg_defect
    {u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))} (hu₁ : u₁.ofLp 0 < 0) (hu₂ : u₂.ofLp 0 < 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hdef : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      (1 - t) * φ u₁ + t * φ u₂ ≤ φ ((1 - t) • u₁ + t • u₂)) :
    reciprocalTransform φ (a • reciprocalCoord u₁ + b • reciprocalCoord u₂) ≤
      a * reciprocalTransform φ (reciprocalCoord u₁) +
        b * reciprocalTransform φ (reciprocalCoord u₂) := by
  have hcomb := reciprocalTransform_combo_eq (φ := φ) (Or.inr ⟨hu₁, hu₂⟩) ha hb hab
  obtain ⟨_, ht0, ht1, _, _⟩ :=
    reciprocalCoord_combo_of_same_sign (Or.inr ⟨hu₁, hu₂⟩) ha hb hab
  have hw0_nonpos : (a • reciprocalCoord u₁ + b • reciprocalCoord u₂).ofLp 0 ≤ 0 := by
    change a * (u₁.ofLp 0)⁻¹ + b * (u₂.ofLp 0)⁻¹ ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (inv_lt_zero.mpr hu₁).le)
      (mul_nonpos_of_nonneg_of_nonpos hb (inv_lt_zero.mpr hu₂).le)
  have hphi := hdef ht0 ht1
  nlinarith [hcomb, hw0_nonpos, hphi]

private lemma reciprocalTransform_lt_of_neg_defect
    {u₁ u₂ : EuclideanSpace ℝ (Fin (n + 1))} (hu₁ : u₁.ofLp 0 < 0) (hu₂ : u₂.ofLp 0 < 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hdef : ∀ {t : ℝ}, 0 < t → t < 1 →
      (1 - t) * φ u₁ + t * φ u₂ < φ ((1 - t) • u₁ + t • u₂)) :
    reciprocalTransform φ (a • reciprocalCoord u₁ + b • reciprocalCoord u₂) <
      a * reciprocalTransform φ (reciprocalCoord u₁) +
        b * reciprocalTransform φ (reciprocalCoord u₂) := by
  have hcomb := reciprocalTransform_combo_eq (φ := φ) (Or.inr ⟨hu₁, hu₂⟩) ha.le hb.le hab
  obtain ⟨_, _, _, h1t, _⟩ :=
    reciprocalCoord_combo_of_same_sign (Or.inr ⟨hu₁, hu₂⟩) ha.le hb.le hab
  have hw1_neg : (reciprocalCoord u₁).ofLp 0 < 0 := by simpa using inv_lt_zero.mpr hu₁
  have hw2_neg : (reciprocalCoord u₂).ofLp 0 < 0 := by simpa using inv_lt_zero.mpr hu₂
  have hw0_neg : (a • reciprocalCoord u₁ + b • reciprocalCoord u₂).ofLp 0 < 0 := by
    change a * (reciprocalCoord u₁).ofLp 0 + b * (reciprocalCoord u₂).ofLp 0 < 0; nlinarith
  set t := b * (reciprocalCoord u₂).ofLp 0 / (a • reciprocalCoord u₁ +
    b • reciprocalCoord u₂).ofLp 0
  have ht_pos : 0 < t := div_pos_of_neg_of_neg (by nlinarith) hw0_neg
  have ht_lt1 : t < 1 := by
    have h1t_pos : 0 < 1 - t := by rw [h1t]; exact div_pos_of_neg_of_neg (by nlinarith) hw0_neg
    linarith
  have hphi := hdef ht_pos ht_lt1
  nlinarith [hcomb, hw0_neg, hphi]

private lemma strictConvexOn_reciprocalTransform_of_pos (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0)
    (hsc : StrictConvexOn ℝ D φ) :
    StrictConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) :=
  ⟨convex_reciprocalCoord_image_of_pos hsc.1 hD_pos, by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne a b ha hb hab
    exact reciprocalTransform_lt_of_pos_defect (hD_pos u₁ hu₁) (hD_pos u₂ hu₂) ha hb hab
      fun ht0 ht1 ↦ by
        simpa [smul_eq_mul] using
          hsc.2 hu₁ hu₂ (fun h ↦ hne (congrArg reciprocalCoord h)) (sub_pos.mpr ht1) ht0
            (sub_add_cancel 1 _)⟩

private lemma convexOn_reciprocalTransform_of_pos (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0)
    (hconv : ConvexOn ℝ D φ) :
    ConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) :=
  ⟨convex_reciprocalCoord_image_of_pos hconv.1 hD_pos, by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
    exact reciprocalTransform_le_of_pos_defect (hD_pos u₁ hu₁) (hD_pos u₂ hu₂) ha hb hab
      fun ht0 ht1 ↦ by
        simpa [smul_eq_mul] using hconv.2 hu₁ hu₂ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)⟩

private lemma image_reciprocalCoord_involutive (hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0) :
    reciprocalCoord '' (reciprocalCoord '' D) = D := by
  ext u
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    rwa [reciprocalCoord_involutive_of_ne_zero (hD_ne v hv)]
  · intro hu
    exact ⟨reciprocalCoord u, ⟨u, hu, rfl⟩, reciprocalCoord_involutive_of_ne_zero (hD_ne u hu)⟩

private lemma pos_on_reciprocalCoord_image (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) :
    ∀ w ∈ reciprocalCoord '' D, 0 < w.ofLp 0 := by
  rintro _ ⟨u, hu, rfl⟩; simpa using inv_pos.mpr (hD_pos u hu)

private lemma neg_on_reciprocalCoord_image (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) :
    ∀ w ∈ reciprocalCoord '' D, w.ofLp 0 < 0 := by
  rintro _ ⟨u, hu, rfl⟩; simpa using inv_lt_zero.mpr (hD_neg u hu)

/-- Convexity equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem convexOn_reciprocalTransform_iff (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) :
    ConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ ConvexOn ℝ D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_pos u hu).ne'
  refine ⟨fun hψ ↦ ?_, convexOn_reciprocalTransform_of_pos hD_pos⟩
  have hψ2 := convexOn_reciprocalTransform_of_pos (pos_on_reciprocalCoord_image hD_pos) hψ
  rw [image_reciprocalCoord_involutive hD_ne] at hψ2
  exact hψ2.congr (fun u hu ↦ reciprocalTransform_involutive_of_ne_zero φ (hD_ne u hu))

/-- Strict convexity equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem strictConvexOn_reciprocalTransform_iff (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) :
    StrictConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ StrictConvexOn ℝ D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_pos u hu).ne'
  refine ⟨fun hψ ↦ ?_, strictConvexOn_reciprocalTransform_of_pos hD_pos⟩
  have hψ2 := strictConvexOn_reciprocalTransform_of_pos (pos_on_reciprocalCoord_image hD_pos) hψ
  rw [image_reciprocalCoord_involutive hD_ne] at hψ2
  exact hψ2.congr (fun u hu ↦ reciprocalTransform_involutive_of_ne_zero φ (hD_ne u hu))

/-- Concavity equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem concaveOn_reciprocalTransform_iff (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) :
    ConcaveOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ ConcaveOn ℝ D φ := by
  rw [← neg_convexOn_iff, ← neg_convexOn_iff, ← reciprocalTransform_neg]
  exact convexOn_reciprocalTransform_iff hD_pos

/-- Strict concavity equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem strictConcaveOn_reciprocalTransform_iff (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) :
    StrictConcaveOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ StrictConcaveOn ℝ D φ := by
  rw [← neg_strictConvexOn_iff, ← neg_strictConvexOn_iff, ← reciprocalTransform_neg]
  exact strictConvexOn_reciprocalTransform_iff hD_pos

private lemma convexOn_reciprocalTransform_of_concave_neg (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0)
    (hconc : ConcaveOn ℝ D φ) :
    ConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) :=
  ⟨convex_reciprocalCoord_image_of_neg hconc.1 hD_neg, by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
    exact reciprocalTransform_le_of_neg_defect (hD_neg u₁ hu₁) (hD_neg u₂ hu₂) ha hb hab
      fun ht0 ht1 ↦ by
        simpa [smul_eq_mul] using hconc.2 hu₁ hu₂ (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)⟩

private lemma strictConvexOn_reciprocalTransform_of_strictConcave_neg
    (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) (hsc : StrictConcaveOn ℝ D φ) :
    StrictConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) :=
  ⟨convex_reciprocalCoord_image_of_neg hsc.1 hD_neg, by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne a b ha hb hab
    exact reciprocalTransform_lt_of_neg_defect (hD_neg u₁ hu₁) (hD_neg u₂ hu₂) ha hb hab
      fun ht0 ht1 ↦ by
        simpa [smul_eq_mul] using
          hsc.2 hu₁ hu₂ (fun h ↦ hne (congrArg reciprocalCoord h)) (sub_pos.mpr ht1) ht0
            (sub_add_cancel 1 _)⟩

/-- When `u₀ < 0` on `D`, `reciprocalTransform` switches convexity and concavity. -/
theorem convexOn_reciprocalTransform_iff_neg (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) :
    ConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ ConcaveOn ℝ D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_neg u hu).ne
  refine ⟨fun hψ ↦ ?_, convexOn_reciprocalTransform_of_concave_neg hD_neg⟩
  have hψ_neg : ConcaveOn ℝ (reciprocalCoord '' D) (reciprocalTransform (-φ)) := by
    rw [reciprocalTransform_neg]; exact hψ.neg
  have hconv2 := convexOn_reciprocalTransform_of_concave_neg
    (neg_on_reciprocalCoord_image hD_neg) hψ_neg
  rw [image_reciprocalCoord_involutive hD_ne] at hconv2
  have hconv_neg : ConvexOn ℝ D (-φ) :=
    hconv2.congr (fun u hu ↦ reciprocalTransform_involutive_of_ne_zero (-φ) (hD_ne u hu))
  exact neg_convexOn_iff.mp hconv_neg

/-- When `u₀ < 0` on `D`, `reciprocalTransform` switches concavity and convexity. -/
theorem concaveOn_reciprocalTransform_iff_neg (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) :
    ConcaveOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ ConvexOn ℝ D φ := by
  have hiff := convexOn_reciprocalTransform_iff_neg (φ := -φ) hD_neg
  rw [reciprocalTransform_neg, neg_convexOn_iff, neg_concaveOn_iff] at hiff
  exact hiff

/-- When `u₀ < 0` on `D`, `reciprocalTransform` switches strict convexity and strict concavity. -/
theorem strictConvexOn_reciprocalTransform_iff_neg (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) :
    StrictConvexOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ StrictConcaveOn ℝ D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_neg u hu).ne
  refine ⟨fun hψ ↦ ?_, strictConvexOn_reciprocalTransform_of_strictConcave_neg hD_neg⟩
  have hψ_neg : StrictConcaveOn ℝ (reciprocalCoord '' D) (reciprocalTransform (-φ)) := by
    rw [reciprocalTransform_neg]; exact hψ.neg
  have hsc_neg := strictConvexOn_reciprocalTransform_of_strictConcave_neg
    (neg_on_reciprocalCoord_image hD_neg) hψ_neg
  rw [image_reciprocalCoord_involutive hD_ne] at hsc_neg
  have hsc_phi_neg : StrictConvexOn ℝ D (-φ) :=
    hsc_neg.congr (fun u hu ↦ reciprocalTransform_involutive_of_ne_zero (-φ) (hD_ne u hu))
  exact neg_strictConvexOn_iff.mp hsc_phi_neg

/-- When `u₀ < 0` on `D`, `reciprocalTransform` switches strict concavity and strict convexity. -/
theorem strictConcaveOn_reciprocalTransform_iff_neg (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) :
    StrictConcaveOn ℝ (reciprocalCoord '' D) (reciprocalTransform φ) ↔ StrictConvexOn ℝ D φ := by
  have hiff := strictConvexOn_reciprocalTransform_iff_neg (φ := -φ) hD_neg
  rw [reciprocalTransform_neg, neg_strictConvexOn_iff, neg_strictConcaveOn_iff] at hiff
  exact hiff

end ZeroOrderConvexity

section CongruenceAndSecondOrder

variable {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}

/-- The Frobenius–diagonal congruence matrix `M(u)` associated with the reciprocal involution:
`M 0 0 = -u₀⁻¹`, `M 0 (j+1) = 0`, `M (i+1) 0 = -u_{i+1} / u₀`, `M (i+1) (j+1) = δ_{ij}`. -/
noncomputable def reciprocalCongruenceMat (u : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases (-(u.ofLp 0)⁻¹) (fun _ ↦ 0) c)
      (fun i ↦ Fin.cases (-u.ofLp i.succ / u.ofLp 0) (fun j ↦ if i = j then 1 else 0) c)
      r

theorem reciprocalCongruenceMat_def (u : EuclideanSpace ℝ (Fin (n + 1))) :
    reciprocalCongruenceMat u = Matrix.of fun r c ↦
      Fin.cases
        (Fin.cases (-(u.ofLp 0)⁻¹) (fun _ ↦ 0) c)
        (fun i ↦ Fin.cases (-u.ofLp i.succ / u.ofLp 0) (fun j ↦ if i = j then 1 else 0) c)
        r := by
  rw [reciprocalCongruenceMat]

@[simp] theorem reciprocalCongruenceMat_mulVec (u z : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z.ofLp) =
      z - (z.ofLp 0) • (reciprocalCoord u + EuclideanSpace.single 0 1) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [reciprocalCongruenceMat_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      zero_mul, Finset.sum_const_zero, add_zero, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, reciprocalCoord_fst]
    have hs : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [hs]; ring
  · intro i
    rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [reciprocalCongruenceMat_def, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, reciprocalCoord_succ]
    have hsum : (∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * z.ofLp j.succ) = z.ofLp i.succ := by
      simp
    rw [hsum]
    have hs0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp i.succ = 0 := by
      simp [EuclideanSpace.single, Fin.succ_ne_zero]
    rw [hs0]; ring

private noncomputable def reciprocalCongruenceInvMat (u : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases
      (Fin.cases (-u.ofLp 0) (fun _ ↦ 0) c)
      (fun i ↦ Fin.cases (-u.ofLp i.succ) (fun j ↦ if i = j then 1 else 0) c)
      r

private lemma reciprocalCongruenceMat_mul_invMat {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u.ofLp 0 ≠ 0) :
    reciprocalCongruenceMat u * reciprocalCongruenceInvMat u = 1 := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ c
  · simp [reciprocalCongruenceMat_def, reciprocalCongruenceInvMat, hu]
  · intro j
    simp [reciprocalCongruenceMat_def, reciprocalCongruenceInvMat, (Fin.succ_ne_zero j).symm]
  · intro i
    simp only [reciprocalCongruenceMat_def, reciprocalCongruenceInvMat, Matrix.of_apply,
      Fin.cases_succ, Fin.cases_zero, Matrix.one_apply, Fin.succ_ne_zero, ↓reduceIte,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    field_simp [hu]; ring
  · intro i j
    simp only [reciprocalCongruenceMat_def, reciprocalCongruenceInvMat, Matrix.of_apply,
      Fin.cases_succ, Fin.cases_zero, mul_zero, zero_add, Matrix.one_apply, Fin.succ_inj,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Invertibility of `reciprocalCongruenceMat u` whenever `u.ofLp 0 ≠ 0`. -/
theorem isUnit_det_reciprocalCongruenceMat {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u.ofLp 0 ≠ 0) : IsUnit (reciprocalCongruenceMat u).det :=
  isUnit_iff_exists_inv.mpr ⟨(reciprocalCongruenceInvMat u).det, by
    rw [← Matrix.det_mul, reciprocalCongruenceMat_mul_invMat hu, Matrix.det_one]⟩

/-- Fréchet derivative of `reciprocalCoord` at `w` with `w.ofLp 0 ≠ 0`. -/
noncomputable def reciprocalCoordFDeriv (w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  let S : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearEquiv
  let p : (k : Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj
  S.comp (ContinuousLinearMap.pi fun k ↦
    Fin.cases
      (-((w.ofLp 0) ^ 2)⁻¹ • p 0)
      (fun i : Fin n ↦ (w.ofLp 0)⁻¹ • p i.succ - (w.ofLp i.succ / (w.ofLp 0) ^ 2) • p 0)
      k)

/-- `reciprocalCoord` has Fréchet derivative `reciprocalCoordFDeriv w` whenever `w.ofLp 0 ≠ 0`. -/
theorem hasFDerivAt_reciprocalCoord {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w.ofLp 0 ≠ 0) :
    HasFDerivAt (reciprocalCoord (n := n)) (reciprocalCoordFDeriv w) w := by
  let S : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearEquiv
  let p : (k : Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj
  have heq : reciprocalCoord (n := n) =
      fun x ↦ S (fun k ↦ Fin.cases (x.ofLp 0)⁻¹ (fun i : Fin n ↦ x.ofLp i.succ / x.ofLp 0) k) := by
    ext x k
    change (reciprocalCoord x).ofLp k = _
    rw [reciprocalCoord_apply]
    refine Fin.cases rfl (fun _ ↦ rfl) k
  rw [heq]
  refine S.hasFDerivAt.comp w (hasFDerivAt_pi.mpr fun k ↦ ?_)
  refine Fin.cases ?_ ?_ k
  · exact (hasDerivAt_inv hw).comp_hasFDerivAt w (p 0).hasFDerivAt
  · intro i
    have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (p 0 x)⁻¹)
        ((-((w.ofLp 0) ^ 2)⁻¹) • p 0) w :=
      (hasDerivAt_inv hw).comp_hasFDerivAt w (p 0).hasFDerivAt
    have hdiv := (p i.succ).hasFDerivAt.mul hinv
    have hfun : (⇑(p i.succ) * fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (p 0 x)⁻¹) =
        fun x ↦ Fin.cases (x.ofLp 0)⁻¹ (fun j : Fin n ↦ x.ofLp j.succ / x.ofLp 0) i.succ := by
      ext x; rfl
    rw [hfun] at hdiv
    refine hdiv.congr_fderiv ?_
    have hp : ∀ (k : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1))),
        EuclideanSpace.proj (𝕜 := ℝ) k v = v.ofLp k := fun _ _ ↦ rfl
    ext h
    dsimp only [p]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Fin.cases_succ, hp]
    ring

/-- Applying `reciprocalCoordFDeriv (reciprocalCoord u)` to `M(u) *ᵥ z` yields `u₀ • z`. -/
theorem reciprocalCoordFDeriv_mulVec_congruence
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u.ofLp 0 ≠ 0)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    reciprocalCoordFDeriv (reciprocalCoord u)
        (WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z.ofLp)) =
      (u.ofLp 0) • z := by
  let w := reciprocalCoord u
  have hw0 : w.ofLp 0 = (u.ofLp 0)⁻¹ := reciprocalCoord_fst u
  rw [reciprocalCoordFDeriv, ContinuousLinearMap.comp_apply]
  ext k
  refine Fin.cases ?_ ?_ k
  · change -((w.ofLp 0) ^ 2)⁻¹ * (WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z.ofLp)).ofLp 0 =
      u.ofLp 0 * z.ofLp 0
    rw [reciprocalCongruenceMat_mulVec]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hw0,
      reciprocalCoord_fst]
    have hs : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [hs]; field_simp [hu]; ring
  · intro i
    change (w.ofLp 0)⁻¹ * (WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z.ofLp)).ofLp i.succ -
        w.ofLp i.succ / (w.ofLp 0) ^ 2 *
          (WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z.ofLp)).ofLp 0 =
      u.ofLp 0 * z.ofLp i.succ
    rw [reciprocalCongruenceMat_mulVec]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hw0,
      reciprocalCoord_fst, reciprocalCoord_succ]
    have hs0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    have hsi : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp i.succ = 0 := by
      simp [EuclideanSpace.single, Fin.succ_ne_zero]
    rw [hs0, hsi]
    change ((u.ofLp 0)⁻¹)⁻¹ * (z.ofLp i.succ - z.ofLp 0 * (u.ofLp i.succ / u.ofLp 0 + 0)) -
        u.ofLp i.succ / u.ofLp 0 / ((u.ofLp 0)⁻¹) ^ 2 *
          (z.ofLp 0 - z.ofLp 0 * ((u.ofLp 0)⁻¹ + 1)) = u.ofLp 0 * z.ofLp i.succ
    field_simp [hu]; ring

/-- First-order Fréchet derivative of `reciprocalTransform φ` at `w` with `w.ofLp 0 ≠ 0`. -/
theorem hasFDerivAt_reciprocalTransform {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w.ofLp 0 ≠ 0) (hφ : DifferentiableAt ℝ φ (reciprocalCoord w)) :
    HasFDerivAt (reciprocalTransform φ)
      (φ (reciprocalCoord w) • (EuclideanSpace.proj 0) +
        w.ofLp 0 • ((fderiv ℝ φ (reciprocalCoord w)).comp (reciprocalCoordFDeriv w))) w := by
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : reciprocalTransform φ = fun x ↦ p0 x * φ (reciprocalCoord x) := by
    ext x; exact reciprocalTransform_def φ x
  rw [heq]
  have hcomp := hφ.hasFDerivAt.comp w (hasFDerivAt_reciprocalCoord hw)
  have hmul := p0.hasFDerivAt.mul hcomp
  refine hmul.congr_fderiv ?_
  ext h
  simp [p0, add_comm]

/-- Explicit first partial derivatives of `ψ = reciprocalTransform φ`:
`∂_{w_0} ψ(w) = φ(u) - ⟪gradient φ u, u⟫_ℝ` and `∂_{w_{i+1}} ψ(w) = (gradient φ u)_{i+1}`. -/
theorem fderiv_reciprocalTransform_single {w : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w.ofLp 0 ≠ 0) (hφ : DifferentiableAt ℝ φ (reciprocalCoord w)) :
    let u := reciprocalCoord w
    fderiv ℝ (reciprocalTransform φ) w (EuclideanSpace.single 0 1) =
        φ u - ⟪gradient φ u, u⟫_ℝ ∧
      ∀ i : Fin n,
        fderiv ℝ (reciprocalTransform φ) w (EuclideanSpace.single i.succ 1) =
          (gradient φ u).ofLp i.succ := by
  intro u
  have hfd := (hasFDerivAt_reciprocalTransform hw hφ).fderiv
  have hgrad : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      fderiv ℝ φ u v = ⟪gradient φ u, v⟫_ℝ := fun v ↦ by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      ← (hasGradientAt_iff_hasFDerivAt.mp hφ.hasGradientAt).fderiv]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hfd]
    have hs0 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    change φ u * (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 +
        w.ofLp 0 * fderiv ℝ φ u (reciprocalCoordFDeriv w (EuclideanSpace.single 0 1)) = _
    rw [hs0, mul_one, hgrad]
    have hrec : w.ofLp 0 • reciprocalCoordFDeriv w (EuclideanSpace.single 0 1) = -u := by
      ext k
      refine Fin.cases ?_ ?_ k
      · change w.ofLp 0 * (-((w.ofLp 0) ^ 2)⁻¹ *
            (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0) = -(w.ofLp 0)⁻¹
        rw [hs0]; field_simp [hw]
      · intro i
        have hsi : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp i.succ = 0 := by
          simp [EuclideanSpace.single, Fin.succ_ne_zero]
        change w.ofLp 0 * ((w.ofLp 0)⁻¹ *
            (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp i.succ -
            w.ofLp i.succ / (w.ofLp 0) ^ 2 *
              (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0) =
          -(w.ofLp i.succ / w.ofLp 0)
        rw [hsi, hs0]; field_simp [hw]; ring
    rw [← real_inner_smul_right, hrec, inner_neg_right]; ring
  · rw [hfd]
    have hs0 : (EuclideanSpace.single i.succ (1 : ℝ)).ofLp 0 = 0 := by
      simp [EuclideanSpace.single, (Fin.succ_ne_zero i).symm]
    change φ u * (EuclideanSpace.single i.succ (1 : ℝ)).ofLp 0 +
        w.ofLp 0 * fderiv ℝ φ u (reciprocalCoordFDeriv w (EuclideanSpace.single i.succ 1)) = _
    rw [hs0, mul_zero, zero_add, hgrad]
    have hrec : w.ofLp 0 • reciprocalCoordFDeriv w (EuclideanSpace.single i.succ 1) =
        EuclideanSpace.single i.succ 1 := by
      ext k
      refine Fin.cases ?_ ?_ k
      · change w.ofLp 0 * (-((w.ofLp 0) ^ 2)⁻¹ *
            (EuclideanSpace.single i.succ (1 : ℝ)).ofLp 0) =
          (EuclideanSpace.single i.succ (1 : ℝ)).ofLp 0
        rw [hs0]; simp
      · intro j
        change w.ofLp 0 * ((w.ofLp 0)⁻¹ *
            (EuclideanSpace.single i.succ (1 : ℝ)).ofLp j.succ -
            w.ofLp j.succ / (w.ofLp 0) ^ 2 *
              (EuclideanSpace.single i.succ (1 : ℝ)).ofLp 0) =
          (EuclideanSpace.single i.succ (1 : ℝ)).ofLp j.succ
        rw [hs0, mul_zero, sub_zero]
        by_cases hij : i = j
        · subst hij; simp [EuclideanSpace.single, hw]
        · have hj0 : (EuclideanSpace.single i.succ (1 : ℝ)).ofLp j.succ = 0 := by
            simp [EuclideanSpace.single, Fin.succ_inj, hij]
          rw [hj0, mul_zero]; ring
    rw [← real_inner_smul_right, hrec, EuclideanSpace.inner_single_right]; simp

private lemma fderiv_reciprocalTransform_apply_congruence
    {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w.ofLp 0 ≠ 0)
    (hφ : DifferentiableAt ℝ φ (reciprocalCoord w)) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (reciprocalTransform φ) w
        (z - (z.ofLp 0) • (w + EuclideanSpace.single 0 1)) =
      -(z.ofLp 0) * reciprocalTransform φ w +
        fderiv ℝ φ (reciprocalCoord w) z := by
  have hu0 : (reciprocalCoord w).ofLp 0 ≠ 0 := by
    simpa [reciprocalCoord_fst] using inv_ne_zero hw
  have hvec : z - (z.ofLp 0) • (w + EuclideanSpace.single 0 1) =
      WithLp.toLp 2 (reciprocalCongruenceMat (reciprocalCoord w) *ᵥ z.ofLp) := by
    rw [reciprocalCongruenceMat_mulVec, reciprocalCoord_involutive_of_ne_zero hw]
  rw [(hasFDerivAt_reciprocalTransform hw hφ).fderiv]
  change φ (reciprocalCoord w) *
      (z - (z.ofLp 0) • (w + EuclideanSpace.single 0 1)).ofLp 0 +
      w.ofLp 0 * fderiv ℝ φ (reciprocalCoord w)
        (reciprocalCoordFDeriv w (z - (z.ofLp 0) • (w + EuclideanSpace.single 0 1))) = _
  have h0 : (z - (z.ofLp 0) • (w + EuclideanSpace.single 0 1)).ofLp 0 = -z.ofLp 0 * w.ofLp 0 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hs : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)).ofLp 0 = 1 := by
      simp [EuclideanSpace.single]
    rw [hs]; ring
  have hcongr_w : reciprocalCoordFDeriv w
      (WithLp.toLp 2 (reciprocalCongruenceMat (reciprocalCoord w) *ᵥ z.ofLp)) =
      (reciprocalCoord w).ofLp 0 • z := by
    have h := reciprocalCoordFDeriv_mulVec_congruence hu0 z
    rwa [reciprocalCoord_involutive_of_ne_zero hw] at h
  rw [h0, hvec, hcongr_w, map_smul, smul_eq_mul, reciprocalCoord_fst, reciprocalTransform_apply]
  field_simp [hw]

/-- Coordinate-free bilinear second-derivative identity for `reciprocalTransform`:
`D²(reciprocalTransform φ)(w)(P z₁, P z₂) = u₀ * D²φ(u)(z₁, z₂)`. -/
theorem fderiv_fderiv_reciprocalTransform_congruence
    (hD_open : IsOpen D) (hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0)
    (hφ : ContDiffOn ℝ 2 φ D) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D)
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n + 1))) :
    let w := reciprocalCoord u
    let P₁ := WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z₁.ofLp)
    let P₂ := WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z₂.ofLp)
    fderiv ℝ (fderiv ℝ (reciprocalTransform φ)) w P₁ P₂ =
      u.ofLp 0 * fderiv ℝ (fderiv ℝ φ) u z₁ z₂ := by
  intro w P₁ P₂
  have hu0 : u.ofLp 0 ≠ 0 := hD_ne u hu
  have hw0 : w.ofLp 0 ≠ 0 := by simpa [w, reciprocalCoord_fst] using inv_ne_zero hu0
  have hrec_w : reciprocalCoord w = u := reciprocalCoord_involutive_of_ne_zero hu0
  have hopen_im : IsOpen (reciprocalCoord '' D) := isOpen_reciprocalCoord_image hD_open hD_ne
  have hw_in : w ∈ reciprocalCoord '' D := ⟨u, hu, rfl⟩
  have hψ_cont : ContDiffOn ℝ 2 (reciprocalTransform φ) (reciprocalCoord '' D) :=
    contDiffOn_reciprocalTransform hD_ne hφ
  have hψ_at : ContDiffAt ℝ 2 (reciprocalTransform φ) w :=
    hψ_cont.contDiffAt (hopen_im.mem_nhds hw_in)
  have hφ_at : ContDiffAt ℝ 2 φ u := hφ.contDiffAt (hD_open.mem_nhds hu)
  let hfun : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ z₁ - (z₁.ofLp 0) • (y + EuclideanSpace.single 0 1)
  have hhfun_at_w : hfun w = P₁ := by
    simp only [P₁, hfun, reciprocalCongruenceMat_mulVec, w]
  have hhfun_fd : HasFDerivAt hfun (-(z₁.ofLp 0) • ContinuousLinearMap.id ℝ _) w := by
    have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        y + EuclideanSpace.single 0 1) (ContinuousLinearMap.id ℝ _) w :=
      (ContinuousLinearMap.id ℝ _).hasFDerivAt.add_const _
    have hsm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        (z₁.ofLp 0) • (y + EuclideanSpace.single 0 1))
        ((z₁.ofLp 0) • ContinuousLinearMap.id ℝ _) w := hid.const_smul (z₁.ofLp 0)
    have hsub := (hasFDerivAt_const z₁ w).sub hsm
    refine hsub.congr_fderiv ?_; ext x; simp
  have hfd_ψ1 : HasFDerivAt (fderiv ℝ (reciprocalTransform φ))
      (fderiv ℝ (fderiv ℝ (reciprocalTransform φ)) w) w :=
    ((hψ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h_lhs := hfd_ψ1.clm_apply hhfun_fd
  have hev : (fun y ↦ fderiv ℝ (reciprocalTransform φ) y (hfun y)) =ᶠ[𝓝 w]
      (fun y ↦ -(z₁.ofLp 0) * reciprocalTransform φ y + fderiv ℝ φ (reciprocalCoord y) z₁) := by
    have hnhds : {y : EuclideanSpace ℝ (Fin (n + 1)) | y.ofLp 0 ≠ 0} ∩
        reciprocalCoord ⁻¹' D ∈ 𝓝 w := by
      have hopen_nz : IsOpen {y : EuclideanSpace ℝ (Fin (n + 1)) | y.ofLp 0 ≠ 0} :=
        (isOpen_ne (x := (0 : ℝ))).preimage (EuclideanSpace.proj 0).continuous
      have hcont_rc : ContinuousOn (reciprocalCoord (n := n)) {y | y.ofLp 0 ≠ 0} :=
        contDiffOn_reciprocalCoord.continuousOn
      exact (hcont_rc.isOpen_inter_preimage hopen_nz hD_open).mem_nhds ⟨hw0, by simpa [hrec_w]⟩
    refine Filter.Eventually.mono hnhds fun y hy ↦ ?_
    have hφ_y : DifferentiableAt ℝ φ (reciprocalCoord y) :=
      ((hφ.differentiableOn two_ne_zero) _ hy.2).differentiableAt (hD_open.mem_nhds hy.2)
    exact fderiv_reciprocalTransform_apply_congruence hy.1 hφ_y z₁
  have hψ_diff : DifferentiableAt ℝ (reciprocalTransform φ) w :=
    hψ_at.differentiableAt two_ne_zero
  have hfd_φ1 : HasFDerivAt (fun x ↦ fderiv ℝ φ x z₁)
      ((fderiv ℝ (fderiv ℝ φ) u).flip z₁) u := by
    have hfd_d : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) u :=
      ((hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact (hfd_d.clm_apply (hasFDerivAt_const z₁ u)).congr_fderiv (by ext v; simp)
  have hfd_rhs_comp : HasFDerivAt (fun y ↦ fderiv ℝ φ (reciprocalCoord y) z₁)
      (((fderiv ℝ (fderiv ℝ φ) u).flip z₁).comp (reciprocalCoordFDeriv w)) w := by
    let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ fderiv ℝ φ x z₁
    have hg : HasFDerivAt g ((fderiv ℝ (fderiv ℝ φ) u).flip z₁) (reciprocalCoord w) := by
      rwa [hrec_w]
    exact hg.comp w (hasFDerivAt_reciprocalCoord hw0)
  have h_rhs := (hψ_diff.hasFDerivAt.const_mul (-(z₁.ofLp 0))).add hfd_rhs_comp
  have h_rhs' := h_rhs.congr_of_eventuallyEq hev
  have hfderiv_eq := h_lhs.unique h_rhs'
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ ↦ L P₂) hfderiv_eq
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hhfun_at_w,
    neg_mul] at hval
  have hP2_eq : reciprocalCoordFDeriv w P₂ = u.ofLp 0 • z₂ := by
    simpa [w, P₂, hrec_w] using reciprocalCoordFDeriv_mulVec_congruence hu0 z₂
  rw [hP2_eq, ContinuousLinearMap.map_smul, smul_eq_mul] at hval
  have hsymm_ψ : fderiv ℝ (fderiv ℝ (reciprocalTransform φ)) w P₂ P₁ =
      fderiv ℝ (fderiv ℝ (reciprocalTransform φ)) w P₁ P₂ :=
    hψ_at.isSymmSndFDerivAt (by norm_num) P₂ P₁
  have hsymm_φ : fderiv ℝ (fderiv ℝ φ) u z₂ z₁ = fderiv ℝ (fderiv ℝ φ) u z₁ z₂ :=
    hφ_at.isSymmSndFDerivAt (by norm_num) z₂ z₁
  have hval' : -(z₁.ofLp 0 * fderiv ℝ (reciprocalTransform φ) w P₂) +
      fderiv ℝ (fderiv ℝ (reciprocalTransform φ)) w P₁ P₂ =
      -(z₁.ofLp 0 * fderiv ℝ (reciprocalTransform φ) w P₂) +
      u.ofLp 0 * fderiv ℝ (fderiv ℝ φ) u z₁ z₂ := by
    calc -(z₁.ofLp 0 * fderiv ℝ (reciprocalTransform φ) w P₂) +
          fderiv ℝ (fderiv ℝ (reciprocalTransform φ)) w P₁ P₂
        = -z₁.ofLp 0 * fderiv ℝ (reciprocalTransform φ) w P₂ +
            fderiv ℝ (fderiv ℝ (reciprocalTransform φ)) w P₂ P₁ := by
          rw [hsymm_ψ]; ring
      _ = -(z₁.ofLp 0 * fderiv ℝ (reciprocalTransform φ) w P₂) +
            fderiv ℝ (fderiv ℝ φ) u (u.ofLp 0 • z₂) z₁ := hval
      _ = -(z₁.ofLp 0 * fderiv ℝ (reciprocalTransform φ) w P₂) +
            u.ofLp 0 * fderiv ℝ (fderiv ℝ φ) u z₁ z₂ := by
          rw [map_smul, smul_apply, smul_eq_mul, hsymm_φ]
  exact add_left_cancel hval'

private lemma congruence_quad_eq {m : ℕ} (P H : Matrix (Fin m) (Fin m) ℝ) (z₁ z₂ : Fin m → ℝ) :
    (P *ᵥ z₁) ⬝ᵥ (H *ᵥ (P *ᵥ z₂)) = z₁ ⬝ᵥ ((Pᵀ * H * P) *ᵥ z₂) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma single_dotProduct_mulVec_single {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ (H *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) =
      H i j := by
  have hi : (EuclideanSpace.single i (1 : ℝ)).ofLp = Pi.single i (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  have hj : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hi, hj, Matrix.mulVec_single, op_smul_eq_smul, one_smul, single_dotProduct]
  simp [Matrix.col_apply]

/-- Exact Gaussian-elimination matrix congruence for `reciprocalTransform`:
`(M u)ᵀ * hessianMat (reciprocalTransform φ) (reciprocalCoord u) * (M u) = u₀ • hessianMat φ u`. -/
theorem hessianMat_reciprocalTransform_congruence
    (hD_open : IsOpen D) (hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0)
    (hφ : ContDiffOn ℝ 2 φ D) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ D) :
    (reciprocalCongruenceMat u)ᵀ *
        hessianMat (reciprocalTransform φ) (reciprocalCoord u) *
        reciprocalCongruenceMat u =
      u.ofLp 0 • hessianMat φ u := by
  ext i j
  have hbil := fderiv_fderiv_reciprocalTransform_congruence hD_open hD_ne hφ hu
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  dsimp only at hbil
  rw [fderiv_fderiv_eq_dotProduct_hessianMat, fderiv_fderiv_eq_dotProduct_hessianMat,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, congruence_quad_eq,
    single_dotProduct_mulVec_single, single_dotProduct_mulVec_single] at hbil
  simpa [Matrix.smul_apply, smul_eq_mul] using hbil

private lemma posDef_congruence_iff {m : ℕ} {P H : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsUnit P.det) : (Pᵀ * H * P).PosDef ↔ H.PosDef := by
  have hP_unit : IsUnit P := P.isUnit_iff_isUnit_det.mpr hP
  have hP_inj : Function.Injective P.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hP_unit
  have hPi_inj : Function.Injective P⁻¹.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_nonsing_inv_iff.mpr hP_unit)
  refine ⟨fun hcong ↦ ?_, fun hH ↦ ?_⟩
  · have hc := hcong.conjTranspose_mul_mul_same hPi_inj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hc
    have hcancel : (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹ = H := by
      calc (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹
          = (P * P⁻¹)ᵀ * H * (P * P⁻¹) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = H := by rw [Matrix.mul_nonsing_inv P hP, Matrix.transpose_one, Matrix.one_mul,
            Matrix.mul_one]
    rwa [hcancel] at hc
  · have hc := hH.conjTranspose_mul_mul_same hP_inj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hc

private lemma posSemidef_congruence_iff {m : ℕ} {P H : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsUnit P.det) : (Pᵀ * H * P).PosSemidef ↔ H.PosSemidef := by
  refine ⟨fun hcong ↦ ?_, fun hH ↦ ?_⟩
  · have hc := hcong.conjTranspose_mul_mul_same P⁻¹
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hc
    have hcancel : (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹ = H := by
      calc (P⁻¹)ᵀ * (Pᵀ * H * P) * P⁻¹
          = (P * P⁻¹)ᵀ * H * (P * P⁻¹) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = H := by rw [Matrix.mul_nonsing_inv P hP, Matrix.transpose_one, Matrix.one_mul,
            Matrix.mul_one]
    rwa [hcancel] at hc
  · have hc := hH.conjTranspose_mul_mul_same P
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hc

private lemma smul_posDef {m : ℕ} {c : ℝ} (hc : 0 < c) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) : (c • H).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.isHermitian.eq])
    fun x hx ↦ ?_
  simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (by simpa [star_trivial] using hH.dotProduct_mulVec_pos hx)

private lemma smul_posSemidef {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosSemidef) : (c • H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hH.isHermitian.eq])
    fun x ↦ ?_
  simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (by simpa [star_trivial] using hH.dotProduct_mulVec_nonneg x)

/-- Positive convexity equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem isPosConvexOn_reciprocalTransform_iff (hD_open : IsOpen D)
    (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsPosConvexOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔ IsPosConvexOn D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_pos u hu).ne'
  rw [isPosConvexOn_iff, isPosConvexOn_iff]
  refine ⟨fun hψ u hu ↦ ?_, fun hphi ↦ ?_⟩
  · have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    have hpd : (u.ofLp 0 • hessianMat φ u).PosDef := by
      rw [← hcong]
      exact (posDef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu))).mpr
        (hψ _ ⟨u, hu, rfl⟩)
    simpa [inv_smul_smul₀ (hD_ne u hu)] using smul_posDef (inv_pos.mpr (hD_pos u hu)) hpd
  · rintro _ ⟨u, hu, rfl⟩
    have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    rw [← posDef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu)), hcong]
    exact smul_posDef (hD_pos u hu) (hphi u hu)

/-- Negative concavity equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem isNegConcaveOn_reciprocalTransform_iff (hD_open : IsOpen D)
    (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsNegConcaveOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔ IsNegConcaveOn D φ := by
  rw [isNegConcaveOn_iff_isPosConvexOn_neg, isNegConcaveOn_iff_isPosConvexOn_neg,
    ← reciprocalTransform_neg]
  exact isPosConvexOn_reciprocalTransform_iff hD_open hD_pos hφ.neg

/-- Positive semidefinite Hessian equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem isPosSemidefHessianOn_reciprocalTransform_iff (hD_open : IsOpen D)
    (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsPosSemidefHessianOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔
      IsPosSemidefHessianOn D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_pos u hu).ne'
  rw [isPosSemidefHessianOn_iff, isPosSemidefHessianOn_iff]
  refine ⟨fun hψ u hu ↦ ?_, fun hphi ↦ ?_⟩
  · have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    have hpsd : (u.ofLp 0 • hessianMat φ u).PosSemidef := by
      rw [← hcong]
      exact (posSemidef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu))).mpr
        (hψ _ ⟨u, hu, rfl⟩)
    simpa [inv_smul_smul₀ (hD_ne u hu)] using
      smul_posSemidef (inv_pos.mpr (hD_pos u hu)).le hpsd
  · rintro _ ⟨u, hu, rfl⟩
    have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    rw [← posSemidef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu)), hcong]
    exact smul_posSemidef (hD_pos u hu).le (hphi u hu)

/-- Negative semidefinite Hessian equivalence under `reciprocalTransform` when `0 < u₀` on `D`. -/
theorem isNegSemidefHessianOn_reciprocalTransform_iff (hD_open : IsOpen D)
    (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsNegSemidefHessianOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔
      IsNegSemidefHessianOn D φ := by
  rw [isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg,
    isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg, ← reciprocalTransform_neg]
  exact isPosSemidefHessianOn_reciprocalTransform_iff hD_open hD_pos hφ.neg

/-- When `u₀ < 0` on `D`, `IsPosConvexOn` swaps with `IsNegConcaveOn`. -/
theorem isPosConvexOn_reciprocalTransform_iff_neg (hD_open : IsOpen D)
    (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsPosConvexOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔ IsNegConcaveOn D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_neg u hu).ne
  rw [isPosConvexOn_iff, isNegConcaveOn_iff]
  refine ⟨fun hψ u hu ↦ ?_, fun hphi ↦ ?_⟩
  · have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    have hpd : (u.ofLp 0 • hessianMat φ u).PosDef := by
      rw [← hcong]
      exact (posDef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu))).mpr
        (hψ _ ⟨u, hu, rfl⟩)
    have hscaled := smul_posDef (inv_pos.mpr (neg_pos.mpr (hD_neg u hu))) hpd
    have heq : (-u.ofLp 0)⁻¹ • (u.ofLp 0 • hessianMat φ u) = -hessianMat φ u := by
      rw [smul_smul, show (-u.ofLp 0)⁻¹ * u.ofLp 0 = -1 by field_simp [hD_ne u hu],
        neg_one_smul]
    rwa [heq] at hscaled
  · rintro _ ⟨u, hu, rfl⟩
    have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    have heq : u.ofLp 0 • hessianMat φ u = (-u.ofLp 0) • (-hessianMat φ u) := by
      simp [smul_neg, neg_smul]
    rw [← posDef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu)), hcong, heq]
    exact smul_posDef (neg_pos.mpr (hD_neg u hu)) (hphi u hu)

/-- When `u₀ < 0` on `D`, `IsNegConcaveOn` swaps with `IsPosConvexOn`. -/
theorem isNegConcaveOn_reciprocalTransform_iff_neg (hD_open : IsOpen D)
    (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsNegConcaveOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔ IsPosConvexOn D φ := by
  have hiff := isPosConvexOn_reciprocalTransform_iff_neg (φ := -φ) hD_open hD_neg hφ.neg
  rwa [reciprocalTransform_neg, isPosConvexOn_neg_iff, isNegConcaveOn_neg_iff] at hiff

/-- When `u₀ < 0` on `D`, `IsPosSemidefHessianOn` swaps with `IsNegSemidefHessianOn`. -/
theorem isPosSemidefHessianOn_reciprocalTransform_iff_neg (hD_open : IsOpen D)
    (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsPosSemidefHessianOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔
      IsNegSemidefHessianOn D φ := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_neg u hu).ne
  rw [isPosSemidefHessianOn_iff, isNegSemidefHessianOn_iff]
  refine ⟨fun hψ u hu ↦ ?_, fun hphi ↦ ?_⟩
  · have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    have hpsd : (u.ofLp 0 • hessianMat φ u).PosSemidef := by
      rw [← hcong]
      exact (posSemidef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu))).mpr
        (hψ _ ⟨u, hu, rfl⟩)
    have hscaled := smul_posSemidef (inv_pos.mpr (neg_pos.mpr (hD_neg u hu))).le hpsd
    have heq : (-u.ofLp 0)⁻¹ • (u.ofLp 0 • hessianMat φ u) = -hessianMat φ u := by
      rw [smul_smul, show (-u.ofLp 0)⁻¹ * u.ofLp 0 = -1 by field_simp [hD_ne u hu],
        neg_one_smul]
    rwa [heq] at hscaled
  · rintro _ ⟨u, hu, rfl⟩
    have hcong := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    have heq : u.ofLp 0 • hessianMat φ u = (-u.ofLp 0) • (-hessianMat φ u) := by
      simp [smul_neg, neg_smul]
    rw [← posSemidef_congruence_iff (isUnit_det_reciprocalCongruenceMat (hD_ne u hu)), hcong, heq]
    exact smul_posSemidef (neg_pos.mpr (hD_neg u hu)).le (hphi u hu)

/-- When `u₀ < 0` on `D`, `IsNegSemidefHessianOn` swaps with `IsPosSemidefHessianOn`. -/
theorem isNegSemidefHessianOn_reciprocalTransform_iff_neg (hD_open : IsOpen D)
    (hD_neg : ∀ u ∈ D, u.ofLp 0 < 0) (hφ : ContDiffOn ℝ 2 φ D) :
    IsNegSemidefHessianOn (reciprocalCoord '' D) (reciprocalTransform φ) ↔
      IsPosSemidefHessianOn D φ := by
  have hiff := isPosSemidefHessianOn_reciprocalTransform_iff_neg (φ := -φ) hD_open hD_neg hφ.neg
  rwa [reciprocalTransform_neg, isPosSemidefHessianOn_neg_iff,
    isNegSemidefHessianOn_neg_iff] at hiff

end CongruenceAndSecondOrder

section UniformCoercivitySharpnessAndRepair

/-- Compact-subset repair for uniform positive convexity under `reciprocalTransform`. -/
theorem isUnifPosConvexOn_reciprocalTransform_on_compact {n : ℕ}
    {D K : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ)
    (hK : IsCompact K) (hKD : K ⊆ reciprocalCoord '' D) :
    IsUnifPosConvexOn K (reciprocalTransform φ) := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_pos u hu).ne'
  exact isUnifPosConvexOn_on_compact_of_contDiffOn
    (isOpen_reciprocalCoord_image hD_open hD_ne)
    (contDiffOn_reciprocalTransform hD_ne hφ)
    ((isPosConvexOn_reciprocalTransform_iff hD_open hD_pos hφ).mpr hpos)
    hK hKD

/-- Quantitative Hessian coercivity bound under `reciprocalTransform`: if `hessianMat φ` is
coercive with constant `c > 0` on `D` (where `u₀ > 0`) and `‖w‖ ≤ R` on `reciprocalCoord '' D`
(`R > 0`), then `hessianMat (reciprocalTransform φ)` is coercive on `reciprocalCoord '' D` with
constant `c / (R * (2 + R) ^ 2)`. -/
theorem hessianMat_reciprocalTransform_coercive_of_bounded {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0) (hφ : ContDiffOn ℝ 2 φ D)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ u ∈ D, ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      c * ‖z‖ ^ 2 ≤ z.ofLp ⬝ᵥ (hessianMat φ u *ᵥ z.ofLp))
    {R : ℝ} (hR : 0 < R) (hbd : ∀ w ∈ reciprocalCoord '' D, ‖w‖ ≤ R) :
    ∀ w ∈ reciprocalCoord '' D, ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      (c / (R * (2 + R) ^ 2)) * ‖x‖ ^ 2 ≤
        x.ofLp ⬝ᵥ (hessianMat (reciprocalTransform φ) w *ᵥ x.ofLp) := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_pos u hu).ne'
  rintro _ ⟨u, hu, rfl⟩ x
  let w := reciprocalCoord u
  have hu0 : 0 < u.ofLp 0 := hD_pos u hu
  have hw_norm : ‖w‖ ≤ R := hbd w ⟨u, hu, rfl⟩
  have hw0_le : w.ofLp 0 ≤ R :=
    (le_abs_self (w.ofLp 0)).trans ((PiLp.norm_apply_le (p := (2 : ENNReal)) w 0).trans hw_norm)
  have hu0_ge : R⁻¹ ≤ u.ofLp 0 := by
    have hpos_w0 : 0 < w.ofLp 0 := by simpa [w] using inv_pos.mpr hu0
    simpa [w, reciprocalCoord_fst, inv_inv] using (inv_anti₀ hpos_w0 hw0_le)
  let z : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (reciprocalCongruenceInvMat u *ᵥ x.ofLp)
  have hMz : WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z.ofLp) = x := by
    ext k
    change (reciprocalCongruenceMat u *ᵥ (reciprocalCongruenceInvMat u *ᵥ x.ofLp)) k = x.ofLp k
    rw [Matrix.mulVec_mulVec, reciprocalCongruenceMat_mul_invMat hu0.ne', Matrix.one_mulVec]
  have hx_bound : ‖x‖ ≤ (2 + R) * ‖z‖ := by
    have hx_eq : x = z - (z.ofLp 0) • (w + EuclideanSpace.single 0 1) := by
      rw [← hMz, reciprocalCongruenceMat_mulVec]
    have hs1 : ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))‖ = 1 := by
      simp [PiLp.norm_single]
    have h1 : ‖x‖ ≤ ‖z‖ + |z.ofLp 0| * (‖w‖ + 1) := by
      calc ‖x‖ = ‖z - (z.ofLp 0) • (w + EuclideanSpace.single 0 1)‖ := by rw [hx_eq]
        _ ≤ ‖z‖ + ‖(z.ofLp 0) • (w + EuclideanSpace.single 0 1)‖ := norm_sub_le _ _
        _ = ‖z‖ + |z.ofLp 0| * ‖w + EuclideanSpace.single 0 1‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖z‖ + |z.ofLp 0| * (‖w‖ + 1) := by
          gcongr; exact (norm_add_le _ _).trans_eq (by rw [hs1])
    have hz0 : |z.ofLp 0| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le (p := (2 : ENNReal)) z 0
    have hmul : |z.ofLp 0| * (‖w‖ + 1) ≤ ‖z‖ * (R + 1) :=
      mul_le_mul hz0 (add_le_add_left hw_norm 1) (by positivity) (norm_nonneg z)
    linarith [norm_nonneg z]
  have hquad_cong : x.ofLp ⬝ᵥ (hessianMat (reciprocalTransform φ) w *ᵥ x.ofLp) =
      u.ofLp 0 * (z.ofLp ⬝ᵥ (hessianMat φ u *ᵥ z.ofLp)) := by
    have hmat := hessianMat_reciprocalTransform_congruence hD_open hD_ne hφ hu
    have hz_mul : x.ofLp = reciprocalCongruenceMat u *ᵥ z.ofLp := by
      have := congrArg WithLp.ofLp hMz; simpa using this.symm
    rw [hz_mul, congruence_quad_eq, hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hx2_le : ‖x‖ ^ 2 ≤ (2 + R) ^ 2 * ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg x, norm_nonneg z, hx_bound, hR]
  have hdiv : c / (R * (2 + R) ^ 2) * ((2 + R) ^ 2 * ‖z‖ ^ 2) = R⁻¹ * (c * ‖z‖ ^ 2) := by
    field_simp [hR.ne', (by linarith : (2 + R) ≠ 0)]
  rw [hquad_cong]
  calc (c / (R * (2 + R) ^ 2)) * ‖x‖ ^ 2
      ≤ c / (R * (2 + R) ^ 2) * ((2 + R) ^ 2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hx2_le (by positivity)
    _ = R⁻¹ * (c * ‖z‖ ^ 2) := hdiv
    _ ≤ u.ofLp 0 * (c * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hu0_ge (mul_nonneg hc.le (sq_nonneg _))
    _ ≤ u.ofLp 0 * (z.ofLp ⬝ᵥ (hessianMat φ u *ᵥ z.ofLp)) :=
        mul_le_mul_of_nonneg_left (hcoerc u hu z) hu0.le

/-- Bounded-image repair for uniform positive convexity under `reciprocalTransform`. -/
theorem isUnifPosConvexOn_reciprocalTransform_of_bounded {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hD_open : IsOpen D) (hD_pos : ∀ u ∈ D, 0 < u.ofLp 0)
    (hφ : ContDiffOn ℝ 2 φ D) (hunif : IsUnifPosConvexOn D φ)
    {R : ℝ} (hR : 0 < R) (hbd : ∀ w ∈ reciprocalCoord '' D, ‖w‖ ≤ R) :
    IsUnifPosConvexOn (reciprocalCoord '' D) (reciprocalTransform φ) := by
  have hD_ne : ∀ u ∈ D, u.ofLp 0 ≠ 0 := fun u hu ↦ (hD_pos u hu).ne'
  obtain ⟨_, c, hc, hcoerc⟩ := isUnifPosConvexOn_iff.mp hunif
  rw [isUnifPosConvexOn_iff]
  refine ⟨fun w hw ↦ hessianMat_isSymm ((contDiffOn_reciprocalTransform hD_ne hφ).contDiffAt
      ((isOpen_reciprocalCoord_image hD_open hD_ne).mem_nhds hw)),
    c / (R * (2 + R) ^ 2), by positivity,
    hessianMat_reciprocalTransform_coercive_of_bounded hD_open hD_pos hφ hc hcoerc hR hbd⟩

/-- Counterexample for uniform positive convexity under the reciprocal transform: `φ(u) = u₀²` on
`D = (0, 1) ⊆ ℝ¹` is uniformly positive convex on `D`, yet `reciprocalTransform φ w = w₀⁻¹`
is not uniformly positive convex on `(1, ∞)`. -/
theorem not_isUnifPosConvexOn_reciprocalTransform_unitInterval :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {u | 0 < u.ofLp 0 ∧ u.ofLp 0 < 1}
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (u.ofLp 0) ^ 2
    IsOpen D ∧ Convex ℝ D ∧ (∀ u ∈ D, 0 < u.ofLp 0) ∧ ContDiff ℝ ⊤ φ ∧
      IsUnifPosConvexOn D φ ∧
        ¬ IsUnifPosConvexOn (reciprocalCoord '' D) (reciprocalTransform φ) := by
  intro D φ
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hD_open : IsOpen D :=
    (isOpen_lt continuous_const p0.continuous).inter (isOpen_lt p0.continuous continuous_const)
  have hD_conv : Convex ℝ D := by
    intro u hu v hv a b ha hb hab
    change 0 < (a • u + b • v).ofLp 0 ∧ (a • u + b • v).ofLp 0 < 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hu1 : 0 < u.ofLp 0 := hu.1
    have hu2 : u.ofLp 0 < 1 := hu.2
    have hv1 : 0 < v.ofLp 0 := hv.1
    have hv2 : v.ofLp 0 < 1 := hv.2
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu1) (mul_nonneg hb hv1.le)
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have h1 : a * u.ofLp 0 < a * 1 := mul_lt_mul_of_pos_left hu2 ha'
        have h2 : b * v.ofLp 0 ≤ b * 1 := mul_le_mul_of_nonneg_left hv2.le hb
        linarith
  have hsmooth : ContDiff ℝ ⊤ φ := p0.contDiff.pow 2
  have hfd2 : ∀ u v x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fderiv ℝ φ) u v x = 2 * v.ofLp 0 * x.ofLp 0 := fun u v x ↦ by
    have hfd1 : ∀ z : EuclideanSpace ℝ (Fin 1), fderiv ℝ φ z = (2 * p0 z) • p0 := fun z ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * p0 z) (p0 z) := by
        simpa using hasDerivAt_pow 2 (p0 z)
      exact (hp.comp_hasFDerivAt z p0.hasFDerivAt).fderiv
    have hfd2' : fderiv ℝ (fderiv ℝ φ) u = (2 : ℝ) • (p0.smulRight p0) := by
      rw [funext hfd1]
      have h : HasFDerivAt (fun z ↦ (2 * p0 z) • p0) ((2 : ℝ) • (p0.smulRight p0)) u := by
        have hp0 : HasFDerivAt (fun z ↦ 2 * p0 z) ((2 : ℝ) • p0) u :=
          p0.hasFDerivAt.const_mul 2
        have hsm := hp0.smul_const p0
        convert hsm using 1
        ext a b; simp [ContinuousLinearMap.smulRight_apply]; ring
      exact h.fderiv
    rw [hfd2']
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    change 2 * (v.ofLp 0 * x.ofLp 0) = 2 * v.ofLp 0 * x.ofLp 0; ring
  have hunif : IsUnifPosConvexOn D φ := by
    rw [isUnifPosConvexOn_iff]
    refine ⟨fun u _ ↦ hessianMat_isSymm (hsmooth.contDiffAt.of_le (by norm_num)), 2, by norm_num,
      fun u _ x ↦ ?_⟩
    rw [← fderiv_fderiv_eq_dotProduct_hessianMat, hfd2]
    have hnorm : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]; ring_nf; rfl
  refine ⟨hD_open, hD_conv, fun _ hu ↦ hu.1, hsmooth, hunif, fun hbad ↦ ?_⟩
  obtain ⟨_, c, hc, hcoerc⟩ := isUnifPosConvexOn_iff.mp hbad
  let u0 : ℝ := min (1 / 2) ((c / 4) ^ ((1 : ℝ) / 3))
  have hu0_pos : 0 < u0 := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hu0_lt1 : u0 < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![u0]
  have hu : u ∈ D := ⟨hu0_pos, hu0_lt1⟩
  have hcong := hessianMat_reciprocalTransform_congruence hD_open (fun _ h ↦ h.1.ne')
    (hsmooth.contDiffOn.of_le le_top) hu
  have hc_le := hcoerc (reciprocalCoord u) ⟨u, hu, rfl⟩ (EuclideanSpace.single 0 1)
  have hnorm_e0 : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
    simp [PiLp.norm_single]
  rw [hnorm_e0, one_pow, mul_one] at hc_le
  have hval : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⬝ᵥ
      (hessianMat (reciprocalTransform φ) (reciprocalCoord u) *ᵥ
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp) =
      2 * u0 ^ 3 := by
    have hM00 : (reciprocalCongruenceMat u *ᵥ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp) =
        (-(u.ofLp 0)⁻¹) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp := by
      ext k; fin_cases k
      simp [reciprocalCongruenceMat_def, Matrix.mulVec, dotProduct, EuclideanSpace.single]
    have hlhs : ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⬝ᵥ
        (((reciprocalCongruenceMat u)ᵀ *
          hessianMat (reciprocalTransform φ) (reciprocalCoord u) *
          reciprocalCongruenceMat u) *ᵥ
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp)) =
        (u.ofLp 0)⁻¹ ^ 2 *
          ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⬝ᵥ
            (hessianMat (reciprocalTransform φ) (reciprocalCoord u) *ᵥ
              (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp)) := by
      rw [← congruence_quad_eq, hM00, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    rw [hcong] at hlhs
    have hrhs : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⬝ᵥ
        ((u.ofLp 0 • hessianMat φ u) *ᵥ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp) =
        2 * u0 := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ← fderiv_fderiv_eq_dotProduct_hessianMat, hfd2]
      simp [u, EuclideanSpace.single]; ring
    rw [hrhs] at hlhs
    have hu_eq : u.ofLp 0 = u0 := rfl
    rw [hu_eq] at hlhs
    have hmul : (u0⁻¹ ^ 2)⁻¹ * (u0⁻¹ ^ 2 *
        ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⬝ᵥ
          (hessianMat (reciprocalTransform φ) (reciprocalCoord u) *ᵥ
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp))) =
        (u0⁻¹ ^ 2)⁻¹ * (2 * u0) := congrArg (fun t ↦ (u0⁻¹ ^ 2)⁻¹ * t) hlhs.symm
    have hinv : ((u0⁻¹ ^ 2)⁻¹ * (u0⁻¹ ^ 2)) = 1 := by field_simp [hu0_pos.ne']
    calc (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⬝ᵥ
          (hessianMat (reciprocalTransform φ) (reciprocalCoord u) *ᵥ
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp)
        = (u0⁻¹ ^ 2)⁻¹ * (u0⁻¹ ^ 2 *
            ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp ⬝ᵥ
              (hessianMat (reciprocalTransform φ) (reciprocalCoord u) *ᵥ
                (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp))) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = (u0⁻¹ ^ 2)⁻¹ * (2 * u0) := hmul
      _ = 2 * u0 ^ 3 := by field_simp [hu0_pos.ne']
  rw [hval] at hc_le
  have hu0_le : u0 ≤ (c / 4) ^ ((1 : ℝ) / 3) := min_le_right _ _
  have hpow3 : u0 ^ 3 ≤ c / 4 := by
    calc u0 ^ 3 ≤ ((c / 4) ^ ((1 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ hu0_pos.le hu0_le 3
      _ = c / 4 := by
          rw [← Real.rpow_natCast ((c / 4) ^ ((1 : ℝ) / 3)) 3,
            ← Real.rpow_mul (by positivity)]
          norm_num
  linarith

/-- Counterexample for uniform positive convexity on a half-space under the reciprocal transform:
`φ(u) = ½ ‖u‖²` on `D = {u ∈ ℝ² | 1 < u₀}` is uniformly positive convex (`c = 1`), yet
`reciprocalTransform φ` fails uniform positive convexity on `reciprocalCoord '' D`. -/
theorem not_isUnifPosConvexOn_reciprocalTransform_strip_finTwo :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {u | 1 < u.ofLp 0}
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    IsOpen D ∧ Convex ℝ D ∧ (∀ u ∈ D, 0 < u.ofLp 0) ∧ ContDiff ℝ ⊤ φ ∧
      IsUnifPosConvexOn D φ ∧
        ¬ IsUnifPosConvexOn (reciprocalCoord '' D) (reciprocalTransform φ) := by
  intro D φ
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hD_open : IsOpen D := isOpen_lt continuous_const p0.continuous
  have hD_conv : Convex ℝ D := by
    intro u hu v hv a b ha hb hab
    change 1 < (a • u + b • v).ofLp 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hu1 : 1 < u.ofLp 0 := hu
    have hv1 : 1 < v.ofLp 0 := hv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · have h1 : a * 1 < a * u.ofLp 0 := mul_lt_mul_of_pos_left hu1 ha'
      have h2 : b * 1 ≤ b * v.ofLp 0 := mul_le_mul_of_nonneg_left hv1.le hb
      linarith
  have hsmooth : ContDiff ℝ ⊤ φ :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hfd2 : ∀ u v x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ φ) u v x = ⟪v, x⟫_ℝ := fun u v x ↦ by
    have hfd1 : ∀ z : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ φ z = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) z :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun z ↦ by
      have hsq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)
      refine hsq.fderiv.trans ?_
      ext y
      simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      change (1 / 2 : ℝ) * (2 • (innerSL ℝ z) y) = ⟪z, y⟫_ℝ
      simp only [nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]; ring
    have hfd2' : fderiv ℝ (fderiv ℝ φ) u =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearEquiv :
          EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
            (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).toContinuousLinearEquiv := by
      rw [funext hfd1]
      let S : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).toLinearEquiv :
          EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
            (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).toContinuousLinearEquiv
      exact S.hasFDerivAt.fderiv
    rw [hfd2']
    simp [InnerProductSpace.toDual_apply_apply]
  have hunif : IsUnifPosConvexOn D φ := by
    rw [isUnifPosConvexOn_iff]
    refine ⟨fun u _ ↦ hessianMat_isSymm (hsmooth.contDiffAt.of_le (by norm_num)), 1, one_pos,
      fun u _ x ↦ ?_⟩
    rw [← fderiv_fderiv_eq_dotProduct_hessianMat, hfd2, real_inner_self_eq_norm_sq, one_mul]
  refine ⟨hD_open, hD_conv, fun _ hu ↦ zero_lt_one.trans hu, hsmooth, hunif, fun hbad ↦ ?_⟩
  obtain ⟨_, c, hc, hcoerc⟩ := isUnifPosConvexOn_iff.mp hbad
  let R : ℝ := Real.sqrt (8 / c) + 1
  have hR_pos : 0 < R := by positivity
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, R]
  have hu : u ∈ D := by simp [D, u]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (reciprocalCongruenceMat u *ᵥ z.ofLp)
  have hx0 : x.ofLp 0 = 1 := by
    change (reciprocalCongruenceMat u *ᵥ z.ofLp) 0 = 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp [reciprocalCongruenceMat_def, u, z]
  have hx1 : x.ofLp 1 = R := by
    change (reciprocalCongruenceMat u *ᵥ z.ofLp) 1 = R
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [Fin.sum_univ_one, Fin.isValue]
    change (-u.ofLp 1 / u.ofLp 0) * z.ofLp 0 + 1 * z.ofLp 1 = R
    have hu0 : u.ofLp 0 = 2 := rfl
    have hu1 : u.ofLp 1 = R := rfl
    have hz0 : z.ofLp 0 = -2 := rfl
    have hz1 : z.ofLp 1 = 0 := rfl
    rw [hu0, hu1, hz0, hz1]; ring
  have hx_norm : ‖x‖ ^ 2 = 1 + R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx0, hx1]
    simp [Real.norm_eq_abs, sq_abs]
  have hquad : x.ofLp ⬝ᵥ (hessianMat (reciprocalTransform φ) (reciprocalCoord u) *ᵥ x.ofLp) =
      8 := by
    have hmat := hessianMat_reciprocalTransform_congruence hD_open
      (fun _ h ↦ (zero_lt_one.trans h).ne') (hsmooth.contDiffOn.of_le le_top) hu
    have hxm : x.ofLp = reciprocalCongruenceMat u *ᵥ z.ofLp := rfl
    rw [hxm, congruence_quad_eq, hmat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← fderiv_fderiv_eq_dotProduct_hessianMat, hfd2, real_inner_self_eq_norm_sq]
    have hz2 : ‖z‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hz0 : z.ofLp 0 = -2 := rfl
      have hz1 : z.ofLp 1 = 0 := rfl
      rw [hz0, hz1]; norm_num
    have hu0 : u.ofLp 0 = 2 := rfl
    rw [hu0, hz2]; norm_num
  have hle := hcoerc (reciprocalCoord u) ⟨u, hu, rfl⟩ x
  rw [hquad, hx_norm] at hle
  have hR2 : 8 / c < R ^ 2 := by
    have hsq : Real.sqrt (8 / c) ^ 2 = 8 / c := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (8 / c)]
  have h8lt : 8 < c * R ^ 2 := by
    have := mul_lt_mul_of_pos_left hR2 hc
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  nlinarith

end UniformCoercivitySharpnessAndRepair

end Convex

end PaperLib
