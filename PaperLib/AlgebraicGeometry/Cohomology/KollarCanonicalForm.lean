/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Normed.Module.Alternating.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Canonical Top-Form Algebra and Smooth `(0, q) ≃ (d, q)` Unwedging

This module proves the pointwise `(0, q) ≃ (d, q)` equivalence on `ℂᵈ` via wedging with a nonzero
`(d, 0)`-form and contracting against the standard holomorphic frame, and lifts it to smooth
differential forms on any `d`-dimensional complex manifold: wedging with a nowhere-vanishing
smooth `(d, 0)`-form `η` is a smooth inverse to `unwedgeSmoothTypeForm`, satisfies the graded
`∂bar`-Leibniz rule when `∂bar η = 0`, and yields holomorphic transition ratios between
holomorphic `(d, 0)`-forms.
-/

public section

noncomputable section

open TopologicalSpace Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold Matrix TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Pointwise `(0, q) ≃ (d, q)` Equivalence on `ℂᵈ` -/

section PointwiseTopForm

private abbrev mulℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ

private lemma mulℂ_apply (a b : ℂ) : mulℂ a b = a * b := rfl

private lemma mulℂ_smul_left (c a b : ℂ) : mulℂ (c • a) b = c • mulℂ a b := mul_assoc c a b

private lemma mulℂ_smul_right (c a b : ℂ) : mulℂ a (c • b) = c • mulℂ a b := mul_left_comm a c b

private abbrev J₀ (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)

private lemma J₀_sq (d : ℕ) (v : Fin d → ℂ) : J₀ d (J₀ d v) = -v := by
  simp [smul_smul]

private abbrev stdBasis (d : ℕ) : Fin d → (Fin d → ℂ) := fun r ↦ Pi.single r 1

/-- The standard constant holomorphic `(d, 0)`-alternating form `dz₀ ∧ ⋯ ∧ dz_{d-1}` on `ℂᵈ`,
defined by `v ↦ det (Matrix.of v)`. -/
def stdTopHolAlt (d : ℕ) : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ :=
  AlternatingMap.mkContinuous
    { (Matrix.detRowAlternating (R := ℂ) (n := Fin d)).toMultilinearMap.restrictScalars ℝ with
      map_eq_zero_of_eq' := fun v r₁ r₂ hv hne ↦
        (Matrix.detRowAlternating (R := ℂ) (n := Fin d)).map_eq_zero_of_eq v hv hne }
    (Nat.factorial d) fun v ↦ by
    change ‖Matrix.det (Matrix.of v)‖ ≤ (Nat.factorial d : ℝ) * ∏ r : Fin d, ‖v r‖
    rw [Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hprod_le : ∀ (s : Finset (Fin d)) (f g : Fin d → ℝ),
        (∀ r ∈ s, 0 ≤ f r) → (∀ r ∈ s, f r ≤ g r) → ∏ r ∈ s, f r ≤ ∏ r ∈ s, g r := by
      intro s; induction s using Finset.induction_on with
      | empty => intros; simp
      | insert a s ha ih =>
        intro f g h0 hfg
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
          (ih f g (fun r hr ↦ h0 r (Finset.mem_insert_of_mem hr))
            (fun r hr ↦ hfg r (Finset.mem_insert_of_mem hr)))
          (Finset.prod_nonneg fun r hr ↦ h0 r (Finset.mem_insert_of_mem hr))
          ((h0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
    have hterm : ∀ σ : Equiv.Perm (Fin d),
        ‖(Equiv.Perm.sign σ : ℤ) • ∏ r : Fin d, v (σ r) r‖ ≤ ∏ r : Fin d, ‖v r‖ := fun σ ↦ by
      rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_prod]
      have hsig : |(Equiv.Perm.sign σ : ℤ)| = (1 : ℤ) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hsigR : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rw [← Int.cast_abs, hsig, Int.cast_one]
      rw [hsigR, one_mul]
      have hle : ∏ r : Fin d, ‖v (σ r) r‖ ≤ ∏ r : Fin d, ‖v (σ r)‖ :=
        hprod_le Finset.univ (fun r ↦ ‖v (σ r) r‖) (fun r ↦ ‖v (σ r)‖)
          (fun _ _ ↦ norm_nonneg _) (fun r _ ↦ norm_le_pi_norm (v (σ r)) r)
      exact hle.trans_eq (Equiv.Perm.prod_comp σ Finset.univ (fun r ↦ ‖v r‖) (by simp))
    refine (Finset.sum_le_sum fun σ _ ↦ hterm σ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Evaluation of `stdTopHolAlt d` on a tuple of vectors. -/
@[simp]
theorem stdTopHolAlt_apply (d : ℕ) (v : Fin d → (Fin d → ℂ)) :
    stdTopHolAlt d v = Matrix.det (Matrix.of v) := by
  rfl

/-- `stdTopHolAlt d` evaluates to `1` on the standard basis of `ℂᵈ`. -/
theorem stdTopHolAlt_stdBasis (d : ℕ) :
    stdTopHolAlt d (fun r : Fin d ↦ Pi.single r (1 : ℂ)) = 1 := by
  rw [stdTopHolAlt_apply]
  have h1 : Matrix.of (fun r : Fin d ↦ Pi.single r (1 : ℂ)) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext r c; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h1, Matrix.det_one]

/-- `stdTopHolAlt d` is nonzero. -/
theorem stdTopHolAlt_ne_zero (d : ℕ) : stdTopHolAlt d ≠ 0 := fun h ↦ by
  have h1 := congrFun (congrArg DFunLike.coe h) (fun r : Fin d ↦ Pi.single r (1 : ℂ))
  rw [stdTopHolAlt_stdBasis] at h1; exact one_ne_zero h1

/-- `stdTopHolAlt d` is `ℂ`-linear in every argument. -/
theorem stdTopHolAlt_update_smul (d : ℕ) (v : Fin d → (Fin d → ℂ)) (r : Fin d) (c : ℂ) :
    stdTopHolAlt d (Function.update v r (c • v r)) = c * stdTopHolAlt d v := by
  have h := (Matrix.detRowAlternating (R := ℂ) (n := Fin d)).map_update_smul v r c (v r)
  rw [Function.update_eq_self] at h
  exact h

/-- `stdTopHolAlt d` has bidegree `(d, 0)` with respect to multiplication by `i`. -/
theorem stdTopHolAlt_isOfType (d : ℕ) :
    (stdTopHolAlt d).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0 := by
  rw [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨by omega, ?_⟩
  ext v; rw [ContinuousLinearMap.alternatingDerivation_apply]
  simp only [smul_apply, ContinuousLinearMap.id_apply, stdTopHolAlt_update_smul,
    ContinuousAlternatingMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul]
  ring

/-- Cast a continuous alternating `m₁`-form on `ℂᵈ` to an `m₂`-form along an equality `m₁ = m₂`. -/
def altCast {d m₁ m₂ : ℕ} (h : m₁ = m₂) :
    ((Fin d → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin m₂]→L[ℝ] ℂ) :=
  h ▸ LinearMap.id

/-- Pointwise evaluation of `altCast`. -/
@[simp]
theorem altCast_apply {d m₁ m₂ : ℕ} (h : m₁ = m₂)
    (η : (Fin d → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ) (v : Fin m₂ → (Fin d → ℂ)) :
    altCast h η v = η (v ∘ finCongr h) := by
  subst h; rfl

/-- `altCast` preserves `(p, q)` bidegree. -/
theorem altCast_isOfType {d m₁ m₂ p q : ℕ} (h : m₁ = m₂)
    {η : (Fin d → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ} (hη : η.IsOfType ((Complex.I : ℂ) •
      ContinuousLinearMap.id ℝ (Fin d → ℂ)) p q) :
    (altCast h η).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) p q := by
  subst h; exact hη

private def i10 {d n : ℕ} (v : Fin d → ℂ) :
    ((Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ) where
  toFun η := (2 : ℂ)⁻¹ • (η.curryLeft v - Complex.I • η.curryLeft (Complex.I • v))
  map_add' η₁ η₂ := by
    ext w
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      smul_eq_mul]
    ring
  map_smul' c η := by
    ext w
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, RingHom.id_apply, smul_eq_mul]
    ring

private def i01 {d n : ℕ} (v : Fin d → ℂ) :
    ((Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ) where
  toFun η := (2 : ℂ)⁻¹ • (η.curryLeft v + Complex.I • η.curryLeft (Complex.I • v))
  map_add' η₁ η₂ := by
    ext w
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, smul_eq_mul]
    ring
  map_smul' c η := by
    ext w
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, RingHom.id_apply, smul_eq_mul]
    ring

private lemma i10_add_i01 {d n : ℕ} (v : Fin d → ℂ) (η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    i10 v η + i01 v η = η.curryLeft v := by
  ext w
  change (2 : ℂ)⁻¹ * (η (Matrix.vecCons v w) - Complex.I * η (Matrix.vecCons (Complex.I • v) w)) +
    (2 : ℂ)⁻¹ * (η (Matrix.vecCons v w) + Complex.I * η (Matrix.vecCons (Complex.I • v) w)) =
    η (Matrix.vecCons v w)
  ring

private lemma i10_add_vec {d n : ℕ} (u v : Fin d → ℂ) (η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    i10 (u + v) η = i10 u η + i10 v η := by
  ext w
  change (2 : ℂ)⁻¹ * (η.toAlternatingMap (Matrix.vecCons (u + v) w) -
      Complex.I * η.toAlternatingMap (Matrix.vecCons (Complex.I • (u + v)) w)) =
    (2 : ℂ)⁻¹ * (η.toAlternatingMap (Matrix.vecCons u w) -
      Complex.I * η.toAlternatingMap (Matrix.vecCons (Complex.I • u) w)) +
    (2 : ℂ)⁻¹ * (η.toAlternatingMap (Matrix.vecCons v w) -
      Complex.I * η.toAlternatingMap (Matrix.vecCons (Complex.I • v) w))
  rw [smul_add, η.toAlternatingMap.map_vecCons_add, η.toAlternatingMap.map_vecCons_add]; ring

private lemma i10_smul_vec {d n : ℕ} (c : ℂ) (v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) : i10 (c • v) η = c • i10 v η := by
  have hde : c • v = c.re • v + c.im • (Complex.I • v) := by
    funext k; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    calc c * v k = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * v k := by rw [Complex.re_add_im]
      _ = _ := by ring
  have hI : i10 (Complex.I • v) η = Complex.I • i10 v η := by
    ext w
    change (2 : ℂ)⁻¹ * (η.toAlternatingMap (Matrix.vecCons (Complex.I • v) w) -
        Complex.I * η.toAlternatingMap (Matrix.vecCons (Complex.I • (Complex.I • v)) w)) =
      Complex.I * ((2 : ℂ)⁻¹ * (η.toAlternatingMap (Matrix.vecCons v w) -
        Complex.I * η.toAlternatingMap (Matrix.vecCons (Complex.I • v) w)))
    have hneg : Complex.I • (Complex.I • v) = (-1 : ℝ) • v := by simp [smul_smul]
    rw [hneg, η.toAlternatingMap.map_vecCons_smul]
    simp only [neg_smul, one_smul]; ring_nf; simp [Complex.I_sq]; ring
  have hR : ∀ (r : ℝ) (u : Fin d → ℂ), i10 (r • u) η = (r : ℂ) • i10 u η := fun r u ↦ by
    ext w
    change (2 : ℂ)⁻¹ * (η.toAlternatingMap (Matrix.vecCons (r • u) w) -
        Complex.I * η.toAlternatingMap (Matrix.vecCons (Complex.I • (r • u)) w)) =
      (r : ℂ) * ((2 : ℂ)⁻¹ * (η.toAlternatingMap (Matrix.vecCons u w) -
        Complex.I * η.toAlternatingMap (Matrix.vecCons (Complex.I • u) w)))
    rw [smul_comm Complex.I r u, η.toAlternatingMap.map_vecCons_smul,
      η.toAlternatingMap.map_vecCons_smul]
    simp only [Complex.real_smul]; ring
  rw [hde, i10_add_vec, hR, hR, hI, smul_smul]
  ext w; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  rw [← add_mul, Complex.re_add_im]

private lemma curryLeft_curryLeft_anticomm {d n : ℕ} (u v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    (η.curryLeft v).curryLeft u = -(η.curryLeft u).curryLeft v := by
  ext w
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  have hswap := η.toAlternatingMap.map_swap (Matrix.vecCons u (Matrix.vecCons v w)) h01
  have heq : Matrix.vecCons u (Matrix.vecCons v w) ∘ Equiv.swap (0 : Fin (n + 2)) 1 =
      Matrix.vecCons v (Matrix.vecCons u w) := by
    funext k; refine Fin.cases (by simp) (fun k' ↦ Fin.cases (by simp) (fun k'' ↦ by
      have hne0 : k''.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      have hne1 : k''.succ.succ ≠ (1 : Fin (n + 2)) := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]) k') k
  change η (Matrix.vecCons v (Matrix.vecCons u w)) = -η (Matrix.vecCons u (Matrix.vecCons v w))
  rw [← heq]; exact hswap

private lemma i10_i10_anticomm {d n : ℕ} (u v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    i10 u (i10 v η) = -i10 v (i10 u η) := by
  ext w
  simp only [i10, LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  have h := fun a b ↦ congrFun (congrArg DFunLike.coe (curryLeft_curryLeft_anticomm a b η)) w
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.neg_apply] at h
  rw [h u v, h u (Complex.I • v), h (Complex.I • u) v, h (Complex.I • u) (Complex.I • v)]; ring

private lemma i10_i01_anticomm {d n : ℕ} (u v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    i10 u (i01 v η) = -i01 v (i10 u η) := by
  ext w
  simp only [i10, i01, LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  have h := fun a b ↦ congrFun (congrArg DFunLike.coe (curryLeft_curryLeft_anticomm a b η)) w
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.neg_apply] at h
  rw [h u v, h u (Complex.I • v), h (Complex.I • u) v, h (Complex.I • u) (Complex.I • v)]; ring

private lemma curryLeft_alternatingDerivation {d n : ℕ} (v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    ((J₀ d).alternatingDerivation η).curryLeft v =
      (J₀ d).alternatingDerivation (η.curryLeft v) + η.curryLeft (Complex.I • v) := by
  ext w
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousLinearMap.alternatingDerivation_apply, ContinuousAlternatingMap.add_apply,
    Fin.sum_univ_succ, smul_apply, ContinuousLinearMap.id_apply]
  have h0 : Function.update (Matrix.vecCons v w) 0 (Complex.I • Matrix.vecCons v w 0) =
      Matrix.vecCons (Complex.I • v) w := funext fun r ↦ by
    cases r using Fin.cases <;> simp
  have hs : ∀ i : Fin n, Function.update (Matrix.vecCons v w) i.succ
      (Complex.I • Matrix.vecCons v w i.succ) =
      Matrix.vecCons v (Function.update w i (Complex.I • w i)) := fun i ↦ funext fun r ↦ by
    cases r using Fin.cases with
    | zero => simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    | succ r' =>
      by_cases hr : r' = i
      · subst hr; simp
      · simp [Function.update_of_ne hr, Function.update_of_ne (Fin.succ_injective _ |>.ne hr)]
  rw [h0]; simp_rw [hs]; exact add_comm _ _

private lemma i10_alternatingDerivation {d n : ℕ} (v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    (J₀ d).alternatingDerivation (i10 v η) = i10 v ((J₀ d).alternatingDerivation η) -
      Complex.I • i10 v η := by
  have h1 := curryLeft_alternatingDerivation v η
  have h2 := curryLeft_alternatingDerivation (Complex.I • v) η
  have h3 : η.curryLeft (Complex.I • (Complex.I • v)) = -η.curryLeft v := by
    ext w; have hneg : Complex.I • (Complex.I • v) = (-1 : ℝ) • v := by simp [smul_smul]
    change η.toAlternatingMap (Matrix.vecCons (Complex.I • (Complex.I • v)) w) =
      -η.toAlternatingMap (Matrix.vecCons v w)
    rw [hneg, η.toAlternatingMap.map_vecCons_smul]; simp
  rw [h3] at h2; ext w
  have e1 := congrFun (congrArg DFunLike.coe h1) w
  have e2 := congrFun (congrArg DFunLike.coe h2) w
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply] at e1 e2
  change (J₀ d).alternatingDerivation ((2 : ℂ)⁻¹ • (η.curryLeft v -
      Complex.I • η.curryLeft (Complex.I • v))) w = _
  rw [map_smul, map_sub, map_smul]
  simp only [i10, LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, e1, e2]
  ring_nf; simp [Complex.I_sq]

private lemma i01_alternatingDerivation {d n : ℕ} (v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ) :
    (J₀ d).alternatingDerivation (i01 v η) = i01 v ((J₀ d).alternatingDerivation η) +
      Complex.I • i01 v η := by
  have h1 := curryLeft_alternatingDerivation v η
  have h2 := curryLeft_alternatingDerivation (Complex.I • v) η
  have h3 : η.curryLeft (Complex.I • (Complex.I • v)) = -η.curryLeft v := by
    ext w; have hneg : Complex.I • (Complex.I • v) = (-1 : ℝ) • v := by simp [smul_smul]
    change η.toAlternatingMap (Matrix.vecCons (Complex.I • (Complex.I • v)) w) =
      -η.toAlternatingMap (Matrix.vecCons v w)
    rw [hneg, η.toAlternatingMap.map_vecCons_smul]; simp
  rw [h3] at h2; ext w
  have e1 := congrFun (congrArg DFunLike.coe h1) w
  have e2 := congrFun (congrArg DFunLike.coe h2) w
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply] at e1 e2
  change (J₀ d).alternatingDerivation ((2 : ℂ)⁻¹ • (η.curryLeft v +
      Complex.I • η.curryLeft (Complex.I • v))) w = _
  rw [map_smul, map_add, map_smul]
  simp only [i01, LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, e1, e2]
  ring_nf; simp [Complex.I_sq]

private lemma eq_zero_of_alternatingDerivation_eigenvalue {d n : ℕ}
    {γ : (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ} {μ : ℂ} (hγ : (J₀ d).alternatingDerivation γ = μ • γ)
    (hμ : ∀ p q : ℕ, p + q = n → μ ≠ ((p : ℂ) - q) * Complex.I) : γ = 0 := by
  let D : Module.End ℂ ((Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ) := (J₀ d).alternatingDerivation
  let g : Polynomial ℂ := ∏ pq ∈ Finset.antidiagonal n,
    (Polynomial.X - Polynomial.C (((pq.1 : ℂ) - pq.2) * Complex.I))
  have hg0 : Polynomial.aeval D g = 0 :=
    (J₀ d).aeval_alternatingDerivation_eq_zero (J₀_sq d) fun p q hpq ↦ by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero
        (Finset.mem_antidiagonal.mpr (show (p, q).1 + (p, q).2 = n from hpq))
        (by simp)
  have heigen : ∀ (P : Polynomial ℂ), Polynomial.aeval D P γ = P.eval μ • γ := by
    intro P; induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add]
      ext w; simp [smul_eq_mul, add_mul]
    | monomial k a =>
      have hpow : ∀ m : ℕ, (D ^ m) γ = (μ ^ m) • γ := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hγ, smul_smul, mul_comm, ← pow_succ']
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, mul_apply_eq_comp, hpow,
        Module.algebraMap_end_apply, smul_smul]
  have h0 : g.eval μ • γ = 0 := by rw [← heigen g, hg0]; rfl
  have hne : g.eval μ ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun pq hpq ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hμ pq.1 pq.2 (Finset.mem_antidiagonal.mp hpq))
  exact (smul_eq_zero.mp h0).resolve_left hne

private lemma i10_isOfType {d n p q : ℕ} {η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (hη : η.IsOfType (J₀ d) (p + 1) q) (v : Fin d → ℂ) : (i10 v η).IsOfType (J₀ d) p q := by
  rw [ContinuousAlternatingMap.isOfType_iff] at hη ⊢
  refine ⟨by omega, ?_⟩
  rw [i10_alternatingDerivation, hη.2, map_smul]
  ext w; simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]; push_cast; ring

private lemma i10_eq_zero_of_isOfType_zero {d n q : ℕ} {η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (hη : η.IsOfType (J₀ d) 0 q) (v : Fin d → ℂ) : i10 v η = 0 := by
  rw [ContinuousAlternatingMap.isOfType_iff] at hη
  refine eq_zero_of_alternatingDerivation_eigenvalue (μ := (-((q : ℂ) + 1)) * Complex.I) ?_ ?_
  · rw [i10_alternatingDerivation, hη.2, map_smul]
    ext w; simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]; push_cast; ring
  · intro p' q' hpq heq
    have h1 := mul_right_cancel₀ Complex.I_ne_zero heq
    have h2 : ((p' : ℂ) + q' : ℂ) = (n : ℂ) := by exact_mod_cast hpq
    have h3 : (q : ℂ) = (n : ℂ) + 1 := by exact_mod_cast (by omega : q = n + 1)
    have h4 : (2 * (p' : ℂ) + 2 : ℂ) = 0 := by linear_combination -h1 + h2 - h3
    have h5 : (2 * p' + 2 : ℕ) = 0 := by exact_mod_cast h4
    omega

private lemma i01_isOfType {d n p q : ℕ} {η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (hη : η.IsOfType (J₀ d) p (q + 1)) (v : Fin d → ℂ) : (i01 v η).IsOfType (J₀ d) p q := by
  rw [ContinuousAlternatingMap.isOfType_iff] at hη ⊢
  refine ⟨by omega, ?_⟩
  rw [i01_alternatingDerivation, hη.2, map_smul]
  ext w; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]; push_cast; ring

private lemma i01_eq_zero_of_isOfType_zero {d n p : ℕ} {η : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℝ] ℂ}
    (hη : η.IsOfType (J₀ d) p 0) (v : Fin d → ℂ) : i01 v η = 0 := by
  rw [ContinuousAlternatingMap.isOfType_iff] at hη
  refine eq_zero_of_alternatingDerivation_eigenvalue (μ := ((p : ℂ) + 1) * Complex.I) ?_ ?_
  · rw [i01_alternatingDerivation, hη.2, map_smul]
    ext w; simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]; push_cast; ring
  · intro p' q' hpq heq
    have h1 := mul_right_cancel₀ Complex.I_ne_zero heq
    have h2 : ((p' : ℂ) + q' : ℂ) = (n : ℂ) := by exact_mod_cast hpq
    have h3 : (p : ℂ) = (n : ℂ) + 1 := by exact_mod_cast (by omega : p = n + 1)
    have h4 : (2 * (q' : ℂ) + 2 : ℂ) = 0 := by linear_combination h1 + h2 - h3
    have h5 : (2 * q' + 2 : ℕ) = 0 := by exact_mod_cast h4
    omega

private def contractHol {d : ℕ} (q : ℕ) :
    ∀ k : ℕ, (Fin k → (Fin d → ℂ)) →
      ((Fin d → ℂ) [⋀^Fin (k + q)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ)
  | 0, _ => altCast (Nat.zero_add q)
  | k + 1, w => (contractHol q k (Fin.tail w)).comp
      ((i10 (w 0)).comp (altCast (Nat.succ_add k q)))

private lemma contractHol_isOfType {d q : ℕ} : ∀ (k : ℕ) (w : Fin k → (Fin d → ℂ))
    {β : (Fin d → ℂ) [⋀^Fin (k + q)]→L[ℝ] ℂ}, β.IsOfType (J₀ d) k q →
    (contractHol q k w β).IsOfType (J₀ d) 0 q
  | 0, _, _, hβ => altCast_isOfType (Nat.zero_add q) hβ
  | k + 1, w, _, hβ =>
    contractHol_isOfType k (Fin.tail w) (i10_isOfType (altCast_isOfType (Nat.succ_add k q) hβ) _)

private lemma i01_altCast {d n₁ n₂ : ℕ} (h : n₁ + 1 = n₂ + 1) (v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n₁ + 1)]→L[ℝ] ℂ) :
    i01 v (altCast h η) = altCast (Nat.succ.inj h) (i01 v η) := by
  obtain rfl : n₁ = n₂ := Nat.succ.inj h; rfl

private lemma i10_altCast {d n₁ n₂ : ℕ} (h : n₁ + 1 = n₂ + 1) (v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (n₁ + 1)]→L[ℝ] ℂ) :
    i10 v (altCast h η) = altCast (Nat.succ.inj h) (i10 v η) := by
  obtain rfl : n₁ = n₂ := Nat.succ.inj h; rfl

private lemma altCast_altCast {d m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (η : (Fin d → ℂ) [⋀^Fin m₁]→L[ℝ] ℂ) :
    altCast h₂ (altCast h₁ η) = altCast (h₁.trans h₂) η := by
  subst h₁; subst h₂; rfl

private lemma contractHol_i01 {d : ℕ} : ∀ (k q : ℕ) (w : Fin k → (Fin d → ℂ)) (v : Fin d → ℂ)
    (β : (Fin d → ℂ) [⋀^Fin (k + (q + 1))]→L[ℝ] ℂ),
    contractHol q k w (i01 v β) = ((-1 : ℂ) ^ k) • i01 v (contractHol (q + 1) k w β)
  | 0, q, _, v, β => by
    change altCast (Nat.zero_add q) (i01 v β) =
      ((-1 : ℂ) ^ 0) • i01 v (altCast (Nat.zero_add (q + 1)) β)
    rw [pow_zero, one_smul, i01_altCast (Nat.zero_add (q + 1))]
  | k + 1, q, w, v, β => by
    change contractHol q k (Fin.tail w) (i10 (w 0) (altCast (Nat.succ_add k q) (i01 v β))) = _
    rw [← i01_altCast (Nat.succ_add k (q + 1)), i10_i01_anticomm, map_neg,
      contractHol_i01 k q (Fin.tail w) v (i10 (w 0) (altCast (Nat.succ_add k (q + 1)) β))]
    ext u; simp only [contractHol, LinearMap.comp_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.smul_apply, pow_succ', neg_one_mul, smul_eq_mul]; ring

private lemma eq_zero_of_forall_contractHol_eq_zero {d : ℕ} :
    ∀ (m k q : ℕ), k + q = m → ∀ (β : (Fin d → ℂ) [⋀^Fin (k + q)]→L[ℝ] ℂ),
      β.IsOfType (J₀ d) k q → (∀ w : Fin k → (Fin d → ℂ), contractHol q k w β = 0) → β = 0 := by
  intro m; induction m with
  | zero =>
    intro k q hm β _ hall
    obtain rfl : k = 0 := by omega
    have h0 := hall Fin.elim0
    ext v; have hv := congrFun (congrArg DFunLike.coe h0) (v ∘ finCongr (Nat.zero_add q).symm)
    rw [contractHol, altCast_apply] at hv
    have hcomp : (v ∘ finCongr (Nat.zero_add q).symm) ∘ finCongr (Nat.zero_add q) = v :=
      funext fun r ↦ by simp
    rwa [hcomp] at hv
  | succ m ih =>
    intro k q hm β hβ hall
    cases k with
    | zero =>
      have h0 := hall Fin.elim0
      ext v; have hv := congrFun (congrArg DFunLike.coe h0) (v ∘ finCongr (Nat.zero_add q).symm)
      rw [contractHol, altCast_apply] at hv
      have hcomp : (v ∘ finCongr (Nat.zero_add q).symm) ∘ finCongr (Nat.zero_add q) = v :=
        funext fun r ↦ by simp
      rwa [hcomp] at hv
    | succ k =>
      let β' : (Fin d → ℂ) [⋀^Fin ((k + q) + 1)]→L[ℝ] ℂ := altCast (Nat.succ_add k q) β
      have hβ' : β'.IsOfType (J₀ d) (k + 1) q := altCast_isOfType (Nat.succ_add k q) hβ
      have hcurry : ∀ v : Fin d → ℂ, β'.curryLeft v = 0 := fun v ↦ by
        rw [← i10_add_i01 v β']
        have h10 : i10 v β' = 0 := ih k q (by omega) (i10 v β') (i10_isOfType hβ' v) fun w ↦
          hall (Fin.cons v w)
        have h01 : i01 v β' = 0 := by
          cases q with
          | zero => exact i01_eq_zero_of_isOfType_zero hβ' v
          | succ q =>
            have h01' : i01 v β = 0 :=
              ih (k + 1) q (by omega) (i01 v β) (i01_isOfType hβ v) fun w ↦ by
                rw [contractHol_i01 (k + 1) q w v β, hall w, map_zero]
                ext u; simp
            change i01 v (altCast (Nat.succ_add k (q + 1)) β) = 0
            rw [i01_altCast (Nat.succ_add k (q + 1)), h01', map_zero]
        rw [h10, h01, add_zero]
      ext v
      have h1 := congrFun (congrArg DFunLike.coe (hcurry (v 0)))
        (fun r : Fin (k + q) ↦ v (finCongr (Nat.succ_add k q).symm r.succ))
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, altCast_apply] at h1
      change β v = 0
      convert h1 using 2; funext r
      have hr : r = finCongr (Nat.succ_add k q).symm (finCongr (Nat.succ_add k q) r) := by simp
      rw [hr]
      cases finCongr (Nat.succ_add k q) r using Fin.cases with
      | zero => simp
      | succ r' => simp

private lemma contractHol_eq_zero_of_stdBasis {d q : ℕ}
    (β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ)
    (h0 : contractHol q d (stdBasis d) β = 0) (w : Fin d → (Fin d → ℂ)) :
    contractHol q d w β = 0 := by
  have hadd : ∀ {k : ℕ} (u : Fin k → (Fin d → ℂ)) (r : Fin k) (x y : Fin d → ℂ)
      (γ : (Fin d → ℂ) [⋀^Fin (k + q)]→L[ℝ] ℂ),
      contractHol q k (Function.update u r (x + y)) γ =
        contractHol q k (Function.update u r x) γ + contractHol q k (Function.update u r y) γ := by
    intro k; induction k with
    | zero => intro _ r; exact Fin.elim0 r
    | succ k ih =>
      intro u r x y γ
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · change contractHol q k (Fin.tail (Function.update u 0 (x + y))) (i10 (x + y) _) =
          contractHol q k (Fin.tail (Function.update u 0 x)) (i10 x _) +
          contractHol q k (Fin.tail (Function.update u 0 y)) (i10 y _)
        have ht : ∀ z, Fin.tail (Function.update u 0 z) = Fin.tail u := fun z ↦
          funext fun j ↦ by simp [Fin.tail]
        rw [ht, ht, ht, i10_add_vec, map_add]
      · change contractHol q k (Fin.tail (Function.update u r'.succ (x + y))) (i10 _ _) =
          contractHol q k (Fin.tail (Function.update u r'.succ x)) (i10 _ _) +
          contractHol q k (Fin.tail (Function.update u r'.succ y)) (i10 _ _)
        have h0 : ∀ z, Function.update u r'.succ z 0 = u 0 := fun z ↦
          Function.update_of_ne (Fin.succ_ne_zero r').symm z u
        have ht : ∀ z, Fin.tail (Function.update u r'.succ z) = Function.update (Fin.tail u) r' z :=
          fun z ↦ funext fun j ↦ by
            by_cases hj : j = r'
            · subst hj; simp [Fin.tail]
            · simp [Fin.tail, hj, Fin.succ_injective _ |>.ne hj]
        rw [h0, h0, h0, ht, ht, ht, ih]
  have hsmul : ∀ {k : ℕ} (u : Fin k → (Fin d → ℂ)) (r : Fin k) (c : ℂ) (x : Fin d → ℂ)
      (γ : (Fin d → ℂ) [⋀^Fin (k + q)]→L[ℝ] ℂ),
      contractHol q k (Function.update u r (c • x)) γ =
        c • contractHol q k (Function.update u r x) γ := by
    intro k; induction k with
    | zero => intro _ r; exact Fin.elim0 r
    | succ k ih =>
      intro u r c x γ
      refine Fin.cases ?_ (fun r' ↦ ?_) r
      · change contractHol q k (Fin.tail (Function.update u 0 (c • x))) (i10 (c • x) _) =
          c • contractHol q k (Fin.tail (Function.update u 0 x)) (i10 x _)
        have ht : ∀ z, Fin.tail (Function.update u 0 z) = Fin.tail u := fun z ↦
          funext fun j ↦ by simp [Fin.tail]
        rw [ht, ht, i10_smul_vec, map_smul]
      · change contractHol q k (Fin.tail (Function.update u r'.succ (c • x))) (i10 _ _) =
          c • contractHol q k (Fin.tail (Function.update u r'.succ x)) (i10 _ _)
        have h0 : ∀ z, Function.update u r'.succ z 0 = u 0 := fun z ↦
          Function.update_of_ne (Fin.succ_ne_zero r').symm z u
        have ht : ∀ z, Fin.tail (Function.update u r'.succ z) = Function.update (Fin.tail u) r' z :=
          fun z ↦ funext fun j ↦ by
            by_cases hj : j = r'
            · subst hj; simp [Fin.tail]
            · simp [Fin.tail, hj, Fin.succ_injective _ |>.ne hj]
        rw [h0, h0, ht, ht, ih]
  have hswap01 : ∀ {k : ℕ} (u : Fin (k + 2) → (Fin d → ℂ))
      (γ : (Fin d → ℂ) [⋀^Fin (k + 2 + q)]→L[ℝ] ℂ),
      contractHol q (k + 2) (u ∘ Equiv.swap (0 : Fin (k + 2)) 1) γ = -contractHol q (k + 2) u γ :=
    fun {k} u γ ↦ by
    change contractHol q k (Fin.tail (Fin.tail (u ∘ Equiv.swap (0 : Fin (k + 2)) 1)))
        (i10 ((u ∘ Equiv.swap (0 : Fin (k + 2)) 1) 1)
          (altCast (Nat.succ_add k q) (i10 ((u ∘ Equiv.swap (0 : Fin (k + 2)) 1) 0)
            (altCast (Nat.succ_add (k + 1) q) γ)))) =
      -contractHol q k (Fin.tail (Fin.tail u))
        (i10 (u 1) (altCast (Nat.succ_add k q) (i10 (u 0) (altCast (Nat.succ_add (k + 1) q) γ))))
    have h0 : (u ∘ Equiv.swap (0 : Fin (k + 2)) 1) 0 = u 1 := by simp
    have h1 : (u ∘ Equiv.swap (0 : Fin (k + 2)) 1) 1 = u 0 := by simp
    have ht : Fin.tail (Fin.tail (u ∘ Equiv.swap (0 : Fin (k + 2)) 1)) =
        Fin.tail (Fin.tail u) := funext fun j ↦ by
      simp only [Fin.tail, Function.comp_apply]
      have hne1 : j.succ.succ ≠ (1 : Fin (k + 2)) := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1]
    rw [h0, h1, ht, ← i10_altCast (by omega : k + 1 + q + 1 = k + q + 1 + 1),
      ← i10_altCast (by omega : k + 1 + q + 1 = k + q + 1 + 1), altCast_altCast,
      i10_i10_anticomm, map_neg]
  have hzero : ∀ {k : ℕ} (u : Fin k → (Fin d → ℂ)) (r₁ r₂ : Fin k), u r₁ = u r₂ → r₁ ≠ r₂ →
      ∀ γ : (Fin d → ℂ) [⋀^Fin (k + q)]→L[ℝ] ℂ, contractHol q k u γ = 0 := by
    intro k; induction k with
    | zero => intro _ r₁; exact Fin.elim0 r₁
    | succ k ih =>
      intro u r₁ r₂ hu hne γ
      have h01 : ∀ (u' : Fin (k + 1) → (Fin d → ℂ)) (r : Fin k), u' 0 = u' r.succ →
          ∀ γ' : (Fin d → ℂ) [⋀^Fin (k + 1 + q)]→L[ℝ] ℂ, contractHol q (k + 1) u' γ' = 0 := by
        intro u' r hu' γ'
        cases k with
        | zero => exact Fin.elim0 r
        | succ k' =>
          cases r using Fin.cases with
          | zero =>
            have hsw : u' ∘ Equiv.swap (0 : Fin (k' + 2)) 1 = u' := funext fun s ↦ by
              cases s using Fin.cases with
              | zero => simpa using hu'.symm
              | succ s' =>
                cases s' using Fin.cases with
                | zero => simpa using hu'
                | succ s'' =>
                  have hne1 : s''.succ.succ ≠ (1 : Fin (k' + 2)) := fun h ↦ by
                    have := congrArg Fin.val h; simp at this
                  simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1]
            have hneg := hswap01 u' γ'; rw [hsw] at hneg
            ext v
            have hv := congrFun (congrArg DFunLike.coe hneg) v
            simp only [ContinuousAlternatingMap.neg_apply] at hv
            exact (mul_eq_zero.mp
              (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hv)).resolve_left
              two_ne_zero
          | succ r' =>
            have h1 := hswap01 u' γ'
            have hu'' : (u' ∘ Equiv.swap (0 : Fin (k' + 2)) 1) 1 =
                (u' ∘ Equiv.swap (0 : Fin (k' + 2)) 1) r'.succ.succ := by
              have hne1 : r'.succ.succ ≠ (1 : Fin (k' + 2)) :=
                fun h ↦ by have := congrArg Fin.val h; simp at this
              simpa [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne1] using hu'
            have h0 : contractHol q (k' + 2) (u' ∘ Equiv.swap (0 : Fin (k' + 2)) 1) γ' = 0 :=
              ih (Fin.tail (u' ∘ Equiv.swap (0 : Fin (k' + 2)) 1)) 0 r'.succ hu''
                (Fin.succ_ne_zero _).symm _
            rw [h0] at h1; exact neg_eq_zero.mp h1.symm
      refine Fin.cases (fun hu0 hne0 ↦ ?_) (fun r₁' hu1 hne1 ↦ ?_) r₁ hu hne
      · refine Fin.cases (fun _ h00 ↦ (h00 rfl).elim)
          (fun r₂' hu02 _ ↦ h01 u r₂' hu02 γ) r₂ hu0 hne0
      · refine Fin.cases (fun hu10 _ ↦ h01 u r₁' hu10.symm γ)
          (fun r₂' hu12 hne12 ↦ ih (Fin.tail u) r₁' r₂' hu12
            (fun h ↦ hne12 (congrArg Fin.succ h)) _) r₂ hu1 hne1
  ext v
  let A : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ contractHol q d u β v
      map_update_add' := fun u r x y ↦ by
        have h : contractHol q d (Function.update u r (x + y)) β =
            contractHol q d (Function.update u r x) β +
            contractHol q d (Function.update u r y) β := by convert hadd u r x y β
        exact congrFun (congrArg DFunLike.coe h) v
      map_update_smul' := fun u r c x ↦ by
        have h : contractHol q d (Function.update u r (c • x)) β =
            c • contractHol q d (Function.update u r x) β := by convert hsmul u r c x β
        exact congrFun (congrArg DFunLike.coe h) v
      map_eq_zero_of_eq' := fun u r₁ r₂ hu hne ↦ by
        rw [hzero u r₁ r₂ hu hne β]; rfl }
  have hA0 : A = 0 := (A.map_basis_eq_zero_iff (Pi.basisFun ℂ (Fin d))).mp (by
    have hb : (Pi.basisFun ℂ (Fin d) : Fin d → (Fin d → ℂ)) = stdBasis d :=
      funext fun r ↦ Pi.basisFun_apply ℂ (Fin d) r
    simp [A, hb, h0])
  exact congrFun (congrArg DFunLike.coe hA0) w

/-- Contraction of a `(d + q)`-form on `ℂᵈ` against the standard holomorphic frame. -/
def contractTopAlt (d q : ℕ) :
    ((Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) →ₗ[ℂ] ((Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :=
  contractHol q d (stdBasis d)

/-- Contracting a `(d, q)`-form against the standard holomorphic frame yields a `(0, q)`-form. -/
theorem contractTopAlt_isOfType {d q : ℕ} {β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ}
    (hβ : β.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) :
    (contractTopAlt d q β).IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 q :=
  contractHol_isOfType d (stdBasis d) hβ

/-- `contractTopAlt d q` is injective on `(d, q)`-forms on `ℂᵈ`. -/
theorem contractTopAlt_injective_of_isOfType {d q : ℕ} {β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ}
    (hβ : β.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q)
    (h0 : contractTopAlt d q β = 0) : β = 0 :=
  eq_zero_of_forall_contractHol_eq_zero (d + q) d q rfl β hβ
    (contractHol_eq_zero_of_stdBasis β h0)

private lemma pairedWedge_mul_smul_left {d k q : ℕ} (c : ℂ) (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (c • η) α =
      c • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α :=
  ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul mulℂ mulℂ.continuous₂
    (mulℂ_smul_left c) η α

private lemma pairedWedge_mul_smul_right {d k q : ℕ} (c : ℂ) (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η (c • α) =
      c • ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α :=
  ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul mulℂ mulℂ.continuous₂
    (mulℂ_smul_right c) η α

private lemma pairedWedge_sub_left {d k q : ℕ} (η₁ η₂ : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (η₁ - η₂) α =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η₁ α -
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η₂ α := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.pairedWedge_add_left,
    show -η₂ = (-1 : ℂ) • η₂ by ext; simp, pairedWedge_mul_smul_left]
  ext; simp [sub_eq_add_neg]

private lemma i10_pairedWedge {d k q : ℕ} (v : Fin d → ℂ)
    (η : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ) {α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ}
    (hα : α.IsOfType (J₀ d) 0 q) :
    i10 v (altCast (Nat.succ_add k q)
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α)) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (i10 v η) α := by
  cases q with
  | zero =>
    ext w
    simp only [i10, LinearMap.coe_mk, AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      altCast_apply, ContinuousAlternatingMap.pairedWedge_apply_zero_right, mulℂ_apply, smul_eq_mul]
    have hc : ∀ u, (Matrix.vecCons u w ∘ finCongr (Nat.succ_add k 0)) = Matrix.vecCons u w :=
      fun u ↦ funext fun r ↦ by cases r using Fin.cases <;> rfl
    rw [hc, hc]; ring
  | succ q' =>
    have hcur : ∀ u : Fin d → ℂ, (altCast (Nat.succ_add k (q' + 1))
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α)).curryLeft u =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (η.curryLeft u) α +
        ((-1 : ℝ) ^ (k + 1)) • altCast (by omega : k + 1 + q' = k + (q' + 1))
          (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η (α.curryLeft u)) := by
      intro u; ext w
      let w' : Fin (k + 1 + q') → (Fin d → ℂ) := w ∘ finCongr (by omega : k + 1 + q' = k + (q' + 1))
      have h := ContinuousAlternatingMap.curryLeft_pairedWedge mulℂ η α u w'
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.curryLeft_apply_apply, altCast_apply] at h ⊢
      have hl : Matrix.vecCons u w ∘ finCongr (Nat.succ_add k (q' + 1)) = Matrix.vecCons u w' :=
        funext fun r ↦ by cases r using Fin.cases <;> rfl
      have hr : w' ∘ Fin.cast (by omega) = w := funext fun r ↦ by simp [w']
      rw [hl, h, hr]
    have hα_rel : α.curryLeft (Complex.I • v) = (-Complex.I) • α.curryLeft v := by
      have hsub : α.curryLeft v - Complex.I • α.curryLeft (Complex.I • v) = 0 :=
        (smul_eq_zero.mp (i10_eq_zero_of_isOfType_zero hα v)).resolve_left (inv_ne_zero two_ne_zero)
      calc α.curryLeft (Complex.I • v)
          = (-Complex.I) • (Complex.I • α.curryLeft (Complex.I • v)) := by simp [smul_smul]
        _ = (-Complex.I) • α.curryLeft v := by rw [(sub_eq_zero.mp hsub).symm]
    change (2 : ℂ)⁻¹ • ((altCast (Nat.succ_add k (q' + 1)) _).curryLeft v -
      Complex.I • (altCast (Nat.succ_add k (q' + 1)) _).curryLeft (Complex.I • v)) = _
    rw [hcur v, hcur (Complex.I • v), hα_rel, pairedWedge_mul_smul_right,
      map_smul (altCast (by omega : k + 1 + q' = k + (q' + 1))),
      show i10 v η = (2 : ℂ)⁻¹ • (η.curryLeft v - Complex.I • η.curryLeft (Complex.I • v)) from rfl,
      pairedWedge_mul_smul_left, pairedWedge_sub_left, pairedWedge_mul_smul_left]
    ext w
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, Complex.real_smul, smul_eq_mul]
    ring_nf; simp [Complex.I_sq]

private lemma contractHol_pairedWedge {d q : ℕ} :
    ∀ (k : ℕ) (w : Fin k → (Fin d → ℂ)) (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
      {α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ}, α.IsOfType (J₀ d) 0 q →
      contractHol q k w (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α) =
        (contractHol 0 k w η Fin.elim0) • α
  | 0, _, η, α, _ => by
    ext v
    simp only [contractHol, altCast_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.pairedWedge_apply_zero_left, mulℂ_apply, smul_eq_mul]
    congr 1; congr 1; exact Subsingleton.elim _ _
  | k + 1, w, η, α, hα => by
    change contractHol q k (Fin.tail w) (i10 (w 0) (altCast (Nat.succ_add k q)
      (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α))) = _
    rw [i10_pairedWedge (w 0) η hα, contractHol_pairedWedge k (Fin.tail w) (i10 (w 0) η) hα]; rfl

private lemma contractTopAlt_stdTopHolAlt (d : ℕ) :
    contractTopAlt d 0 (stdTopHolAlt d) Fin.elim0 = 1 := by
  have h1 : ∀ (k : ℕ) (w : Fin k → (Fin d → ℂ)) (η : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ),
      (∀ (v : Fin k → (Fin d → ℂ)) (r : Fin k) (c : ℂ),
        η (Function.update v r (c • v r)) = c * η v) →
      contractHol 0 k w η Fin.elim0 = η w := by
    intro k; induction k with
    | zero =>
      intro w η _
      simp only [contractHol, altCast_apply]
      exact congrArg η (Subsingleton.elim _ _)
    | succ k ih =>
      intro w η hlin
      change contractHol 0 k (Fin.tail w) (i10 (w 0) (altCast (Nat.succ_add k 0) η)) Fin.elim0 = η w
      have hi10 : i10 (w 0) (altCast (Nat.succ_add k 0) η) =
          (altCast (Nat.succ_add k 0) η).curryLeft (w 0) := by
        ext v
        change (2 : ℂ)⁻¹ * (altCast (Nat.succ_add k 0) η (Matrix.vecCons (w 0) v) -
            Complex.I * altCast (Nat.succ_add k 0) η (Matrix.vecCons (Complex.I • w 0) v)) =
          altCast (Nat.succ_add k 0) η (Matrix.vecCons (w 0) v)
        rw [altCast_apply, altCast_apply]
        have hupd : Matrix.vecCons (Complex.I • w 0) v ∘ finCongr (Nat.succ_add k 0) =
            Function.update (Matrix.vecCons (w 0) v ∘ finCongr (Nat.succ_add k 0)) 0
              (Complex.I • (Matrix.vecCons (w 0) v ∘ finCongr (Nat.succ_add k 0)) 0) := by
          funext r; cases r using Fin.cases <;> simp
        rw [hupd, hlin]; ring_nf; simp [Complex.I_sq]; ring
      rw [hi10, ih (Fin.tail w) _ fun v r c ↦ by
        simp only [ContinuousAlternatingMap.curryLeft_apply_apply, altCast_apply]
        have hupd : Matrix.vecCons (w 0) (Function.update v r (c • v r)) ∘
              finCongr (Nat.succ_add k 0) =
            Function.update (Matrix.vecCons (w 0) v ∘ finCongr (Nat.succ_add k 0)) r.succ
              (c • (Matrix.vecCons (w 0) v ∘ finCongr (Nat.succ_add k 0)) r.succ) := by
          funext s; cases s using Fin.cases with
          | zero => simp [Function.update_of_ne (Fin.succ_ne_zero r).symm]
          | succ s' =>
            by_cases hs : s' = r
            · subst hs; simp
            · simp [hs]
        rw [hupd, hlin]]
      simp only [ContinuousAlternatingMap.curryLeft_apply_apply, altCast_apply]
      congr 1; funext r; cases r using Fin.cases <;> rfl
  exact (h1 d (stdBasis d) (stdTopHolAlt d) (stdTopHolAlt_update_smul d)).trans
    (stdTopHolAlt_stdBasis d)

/-- Contracting `(stdTopHolAlt d ∧ α)` recovers any `(0, q)`-form `α`. -/
theorem contractTopAlt_pairedWedge {d q : ℕ} {α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ}
    (hα : α.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 q) :
    contractTopAlt d q
      (ContinuousAlternatingMap.pairedWedge
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ).continuous₂
        (stdTopHolAlt d) α) = α := by
  change contractHol q d (stdBasis d)
    (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ (stdTopHolAlt d) α) = α
  rw [contractHol_pairedWedge d (stdBasis d) (stdTopHolAlt d) hα,
    show contractHol 0 d (stdBasis d) (stdTopHolAlt d) Fin.elim0 = 1 from
      contractTopAlt_stdTopHolAlt d, one_smul]

/-- Wedging `stdTopHolAlt d` with `(contractTopAlt d q β)` recovers any `(d, q)`-form `β`. -/
theorem pairedWedge_contractTopAlt {d q : ℕ} {β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ}
    (hβ : β.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) :
    ContinuousAlternatingMap.pairedWedge
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ).continuous₂
      (stdTopHolAlt d) (contractTopAlt d q β) = β := by
  have hc := contractTopAlt_isOfType hβ
  have hw : (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
      (stdTopHolAlt d) (contractTopAlt d q β)).IsOfType (J₀ d) d q := by
    simpa [Nat.zero_add, Nat.add_zero] using
      (stdTopHolAlt_isOfType d).pairedWedge mulℂ_smul_left mulℂ_smul_right hc
  refine sub_eq_zero.mp (contractTopAlt_injective_of_isOfType (hw.sub hβ) ?_)
  rw [map_sub, contractTopAlt_pairedWedge hc, sub_self]

private lemma compCLM_isOfType {d m p q : ℕ} {η : (Fin d → ℂ) [⋀^Fin m]→L[ℝ] ℂ}
    (hη : η.IsOfType (J₀ d) p q) (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (hT : ∀ v, T (Complex.I • v) = Complex.I • T v) :
    (η.compContinuousLinearMap T).IsOfType (J₀ d) p q := by
  rw [ContinuousAlternatingMap.isOfType_iff] at hη ⊢
  refine ⟨hη.1, ?_⟩
  ext v; rw [ContinuousLinearMap.alternatingDerivation_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply]
  have h1 := congrFun (congrArg DFunLike.coe hη.2) (T ∘ v)
  rw [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.smul_apply] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg η <| funext fun s ↦ by
    by_cases hs : s = r
    · subst hs; simpa [Function.comp_def] using hT (v s)
    · simp [Function.update_of_ne hs]

/-- Every `(d, 0)`-form `η` on `ℂᵈ` is a scalar multiple of `stdTopHolAlt d`. -/
theorem topHolAlt_eq_smul_stdTopHolAlt {d : ℕ} {η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    (hη : η.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0) :
    η = η (fun r : Fin d ↦ Pi.single r 1) • stdTopHolAlt d := by
  have hw := pairedWedge_contractTopAlt (q := 0) hη
  have hval : contractTopAlt d 0 η 0 = η (stdBasis d) := by
    have h1 := congrFun (congrArg DFunLike.coe hw) (stdBasis d)
    rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right] at h1
    change stdTopHolAlt d (stdBasis d) * contractTopAlt d 0 η 0 = η (stdBasis d) at h1
    rwa [stdTopHolAlt_stdBasis, one_mul] at h1
  ext v
  have h2 := congrFun (congrArg DFunLike.coe hw) v
  rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right] at h2
  change η v = η (stdBasis d) * stdTopHolAlt d v
  rw [← hval, mul_comm]; exact h2.symm

/-- A `(d, 0)`-form on `ℂᵈ` is nonzero if and only if its value on the standard basis is nonzero. -/
theorem topHolAlt_stdBasis_ne_zero_iff {d : ℕ} {η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    (hη : η.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0) :
    η (fun r : Fin d ↦ Pi.single r 1) ≠ 0 ↔ η ≠ 0 := by
  refine ⟨fun hne h0 ↦ hne (by rw [h0]; rfl), fun hne h0 ↦ hne ?_⟩
  rw [topHolAlt_eq_smul_stdTopHolAlt hη, h0]; ext v; simp

/-- Pointwise unwedging: divides `contractTopAlt d q β` by `η (e₀, ..., e_{d-1})`. -/
def unwedgeAlt (d q : ℕ) (η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
    (β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ :=
  (η (fun r : Fin d ↦ Pi.single r 1))⁻¹ • contractTopAlt d q β

/-- `unwedgeAlt` is additive in the `(d + q)`-form argument `β`. -/
@[simp]
theorem unwedgeAlt_add (d q : ℕ) (η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
    (β₁ β₂ : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) :
    unwedgeAlt d q η (β₁ + β₂) = unwedgeAlt d q η β₁ + unwedgeAlt d q η β₂ := by
  simp only [unwedgeAlt, map_add, smul_add]

/-- `unwedgeAlt` is `ℂ`-homogeneous in `β`. -/
@[simp]
theorem unwedgeAlt_smul (d q : ℕ) (η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) (c : ℂ)
    (β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) :
    unwedgeAlt d q η (c • β) = c • unwedgeAlt d q η β := by
  unfold unwedgeAlt; rw [map_smul, smul_comm]

/-- `unwedgeAlt` maps `0` to `0`. -/
@[simp]
theorem unwedgeAlt_zero (d q : ℕ) (η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ) :
    unwedgeAlt d q η 0 = 0 := by
  ext v; simp [unwedgeAlt]

/-- `unwedgeAlt` produces a `(0, q)`-form whenever `β` has type `(d, q)`. -/
theorem unwedgeAlt_isOfType {d q : ℕ} {η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    {β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ}
    (hβ : β.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) :
    (unwedgeAlt d q η β).IsOfType
      ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 q :=
  (contractTopAlt_isOfType hβ).smul _

/-- Wedging a nonzero `(d, 0)`-form `η` with `unwedgeAlt d q η β` recovers `β`. -/
theorem pairedWedge_unwedgeAlt {d q : ℕ} {η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    (hη : η.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0) (hη0 : η ≠ 0)
    {β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ}
    (hβ : β.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q) :
    ContinuousAlternatingMap.pairedWedge
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ).continuous₂
      η (unwedgeAlt d q η β) = β := by
  have hne := (topHolAlt_stdBasis_ne_zero_iff hη).mpr hη0
  set c : ℂ := η (stdBasis d)
  change ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
    (c⁻¹ • contractTopAlt d q β) = β
  rw [topHolAlt_eq_smul_stdTopHolAlt hη, pairedWedge_mul_smul_left, pairedWedge_mul_smul_right,
    smul_smul, mul_inv_cancel₀ hne, one_smul]
  exact pairedWedge_contractTopAlt hβ

/-- `unwedgeAlt d q η` is left inverse to wedging with a nonzero `(d, 0)`-form `η`. -/
theorem unwedgeAlt_pairedWedge {d q : ℕ} {η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    (hη : η.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0) (hη0 : η ≠ 0)
    {α : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℂ}
    (hα : α.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) 0 q) :
    unwedgeAlt d q η (ContinuousAlternatingMap.pairedWedge
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
      ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ).continuous₂ η α) = α := by
  have hne := (topHolAlt_stdBasis_ne_zero_iff hη).mpr hη0
  set c : ℂ := η (stdBasis d)
  change c⁻¹ • contractTopAlt d q
    (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η α) = α
  rw [topHolAlt_eq_smul_stdTopHolAlt hη, pairedWedge_mul_smul_left, map_smul,
    contractTopAlt_pairedWedge hα, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- `unwedgeAlt` is equivariant under pullback along any `ℂ`-linear map preserving nonvanishing
of `η`. -/
theorem unwedgeAlt_compCLM {d q : ℕ} {η : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    (hη : η.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0) (hη0 : η ≠ 0)
    {β : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ}
    (hβ : β.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d q)
    (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hT : ∀ v, T (Complex.I • v) = Complex.I • T v)
    (hηT0 : η.compContinuousLinearMap T ≠ 0) :
    (unwedgeAlt d q η β).compContinuousLinearMap T =
      unwedgeAlt d q (η.compContinuousLinearMap T) (β.compContinuousLinearMap T) := by
  have hαT := compCLM_isOfType (unwedgeAlt_isOfType (η := η) hβ) T hT
  have hηT := compCLM_isOfType hη T hT
  have hpb : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
      (η.compContinuousLinearMap T) ((unwedgeAlt d q η β).compContinuousLinearMap T) =
      β.compContinuousLinearMap T := by
    have h1 : ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂
        (η.compContinuousLinearMap T) ((unwedgeAlt d q η β).compContinuousLinearMap T) =
        (ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ η
          (unwedgeAlt d q η β)).compContinuousLinearMap T := by
      ext v; simp [ContinuousAlternatingMap.pairedWedge_apply, Function.comp_def]
    rw [h1, pairedWedge_unwedgeAlt hη hη0 hβ]
  rw [← hpb, unwedgeAlt_pairedWedge hηT hηT0 hαT]

/-- Pointwise ratio of two `(d, 0)`-forms: if `η ≠ 0`, then `β = (unwedgeAlt d 0 η β 0) • η`. -/
theorem topHolAlt_eq_unwedge_smul {d : ℕ} {η β : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ}
    (hη : η.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0) (hη0 : η ≠ 0)
    (hβ : β.IsOfType ((Complex.I : ℂ) • ContinuousLinearMap.id ℝ (Fin d → ℂ)) d 0) :
    β = unwedgeAlt d 0 η β 0 • η := by
  have hpw := pairedWedge_unwedgeAlt (q := 0) hη hη0 hβ
  ext v
  have hv := congrFun (congrArg DFunLike.coe hpw) v
  rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right] at hv
  change β v = unwedgeAlt d 0 η β 0 * η v
  rw [mul_comm]; exact hv.symm

end PointwiseTopForm

/-! ### Section 2: Smooth `(0, q) ≃ (d, q)` Wedging and Unwedging on Complex Manifolds -/

section SmoothTopFormWedge

variable {d : ℕ} {U : Type} [TopologicalSpace U] [ChartedSpace (Fin d → ℂ) U]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ U]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ U] in
private lemma contMDiffAt_mul_ℂ {x : U} {f g : U → ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ g x) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ f y * g y) x := by
  rw [contMDiffAt_iff] at hf hg ⊢
  refine ⟨hf.1.mul hg.1, ?_⟩
  simpa [Function.comp_def] using hf.2.mul hg.2

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ U] in
private lemma contMDiffAt_const_mul_ℂ {x : U} (c : ℂ) {f : U → ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f x) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ c * f y) x :=
  contMDiffAt_mul_ℂ contMDiffAt_const hf

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ U] in
private lemma contMDiffAt_inv_ℂ {x : U} {f : U → ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f x) (hx : f x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ (f y)⁻¹) x := by
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Inv.inv (f x) :=
    ((contDiffAt_inv (𝕜 := ℂ) (x := f x) hx).restrict_scalars ℝ).contMDiffAt
  exact hinv.comp x hf

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ U] in
private lemma contMDiffAt_contractHol {q : ℕ} :
    ∀ (k : ℕ) (w : Fin k → (Fin d → ℂ)) (x : U)
      (f : U → (Fin d → ℂ) [⋀^Fin (k + q)]→L[ℝ] ℂ),
      (∀ v : Fin (k + q) → (Fin d → ℂ),
        ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ f y v) x) →
      ∀ v : Fin q → (Fin d → ℂ),
      ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ contractHol q k w (f y) v) x
  | 0, w, x, f, hf, v => by
    have hfun : (fun y ↦ contractHol q 0 w (f y) v) = fun y ↦ f y (v ∘ finCongr (Nat.zero_add q)) :=
      funext fun y ↦ altCast_apply (Nat.zero_add q) (f y) v
    rw [hfun]; exact hf _
  | k + 1, w, x, f, hf, v => by
    refine contMDiffAt_contractHol k (Fin.tail w) x
      (fun y ↦ i10 (w 0) (altCast (Nat.succ_add k q) (f y))) (fun u ↦ ?_) v
    have hfun : (fun y ↦ i10 (w 0) (altCast (Nat.succ_add k q) (f y)) u) =
        fun y ↦ (2 : ℂ)⁻¹ * (f y (Matrix.vecCons (w 0) u ∘ finCongr (Nat.succ_add k q)) -
          Complex.I * f y (Matrix.vecCons (Complex.I • w 0) u ∘ finCongr (Nat.succ_add k q))) :=
      funext fun y ↦ by
        change (2 : ℂ)⁻¹ * (altCast (Nat.succ_add k q) (f y) (Matrix.vecCons (w 0) u) -
          Complex.I * altCast (Nat.succ_add k q) (f y) (Matrix.vecCons (Complex.I • w 0) u)) = _
        rw [altCast_apply, altCast_apply]
    rw [hfun]
    exact contMDiffAt_const_mul_ℂ _ ((hf _).sub (contMDiffAt_const_mul_ℂ _ (hf _)))

private def castSmoothForm {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁ ≃ₗ[ℝ] SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₂ :=
  LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k) h

private lemma castSmoothForm_apply {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁) (x : U) (v : Fin k₂ → (Fin d → ℂ)) :
    (castSmoothForm h φ).1 x v = φ.1 x (v ∘ finCongr h) := by
  subst h; rfl

private lemma castSmoothForm_isOfType {k₁ k₂ p q : ℕ} (h : k₁ = k₂)
    {φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁}
    (hφ : φ.IsOfType (ofComplexManifold (Fin d → ℂ) U) p q) :
    (castSmoothForm h φ).IsOfType (ofComplexManifold (Fin d → ℂ) U) p q := by
  subst h; exact hφ

private lemma castSmoothForm_delBar {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (φ : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ k₁) :
    castSmoothForm (congrArg (· + 1) h) ((ofComplexManifold (Fin d → ℂ) U).delBar φ) =
      (ofComplexManifold (Fin d → ℂ) U).delBar (castSmoothForm h φ) := by
  subst h; rfl

/-- Wedge a smooth `(d, 0)`-form `η` with a smooth `(0, q)`-form `α` on `U` to get a smooth
`(d, q)`-form. -/
def wedgeTopTypeForm {q : ℕ}
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0)
    (α : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) 0 q) :
    (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d q :=
  let αq : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ q := castSmoothForm (Nat.zero_add q) α.1
  ⟨SmoothForm.wedgeWith mulℂ η.1 αq,
    ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d q _).mpr <| by
      have hηT := ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d 0 _).mp η.2
      have hαT := castSmoothForm_isOfType (Nat.zero_add q)
        (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms 0 q _).mp α.2)
      simpa [Nat.add_zero, Nat.zero_add] using
        hηT.wedgeWith mulℂ_smul_left mulℂ_smul_right hαT⟩

/-- Pointwise evaluation of `wedgeTopTypeForm`. -/
@[simp]
theorem wedgeTopTypeForm_apply {q : ℕ}
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0)
    (α : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) 0 q) (x : U)
    (v : Fin (d + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (wedgeTopTypeForm η α).1.1 x v =
      ContinuousAlternatingMap.pairedWedge
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ).continuous₂
        (η.1.1 x : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ)
        (altCast (Nat.zero_add q) (α.1.1 x : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ)) v := by
  let ηx : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := η.1.1 x
  let αx : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ := α.1.1 x
  let v' : Fin (d + q) → (Fin d → ℂ) := v
  change (SmoothForm.wedgeWith mulℂ η.1 (castSmoothForm (Nat.zero_add q) α.1)).1 x v' =
    ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηx (altCast (Nat.zero_add q) αx) v'
  rw [SmoothForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ congrArg (Equiv.Perm.sign σ • ·) ?_
  congr 1
  exact (castSmoothForm_apply (Nat.zero_add q) α.1 x _).trans
    (altCast_apply (Nat.zero_add q) αx _).symm

/-- Smooth unwedging: given a nowhere-vanishing smooth `(d, 0)`-form `η` and a smooth `(d, q)`-form
`β` on `U`, produces the unique smooth `(0, q)`-form `α` with `η ∧ α = β`. -/
def unwedgeSmoothTypeForm {q : ℕ}
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0) (hη0 : ∀ x : U, η.1.1 x ≠ 0)
    (β : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d q) :
    (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) 0 q := by
  have hηT : ∀ y : U, (η.1.1 y : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ).IsOfType (J₀ d) d 0 := fun y ↦ by
    have h := (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d 0 _).mp η.2).apply y
    rwa [toEndomorphism_ofComplexManifold] at h
  have hβT : ∀ y : U, (β.1.1 y : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ).IsOfType (J₀ d) d q :=
    fun y ↦ by
      have h := (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d q _).mp β.2).apply y
      rwa [toEndomorphism_ofComplexManifold] at h
  let αRaw : RoughForm 𝓘(ℝ, Fin d → ℂ) U ℂ q := fun y ↦ unwedgeAlt d q (η.1.1 y) (β.1.1 y)
  have hsmooth : IsSmoothForm 𝓘(ℝ, Fin d → ℂ) ∞ αRaw := by
    rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
    intro x v
    let e := trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x
    have hopen : e.baseSet ∈ 𝓝 x :=
      e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
    have hη_sm : ∀ w : Fin d → (Fin d → ℂ),
        ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ η.1.1 y (e.symmL ℝ y ∘ w)) x :=
      (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp η.1.isSmoothForm) x
    have hβ_sm : ∀ w : Fin (d + q) → (Fin d → ℂ),
        ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ (fun y ↦ β.1.1 y (e.symmL ℝ y ∘ w)) x :=
      (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp β.1.isSmoothForm) x
    have hT_all : ∀ y ∈ e.baseSet, ∀ u : Fin d → ℂ,
        let Ty : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := e.symmL ℝ y
        Ty (Complex.I • u) = Complex.I • Ty u := fun y hy u ↦ by
      intro Ty
      have hsymm := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, Fin d → ℂ)) (x₀ := x)
        (x := y) (by simpa [e] using hy)
      have hmem : extChartAt 𝓘(ℝ, Fin d → ℂ) x y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target :=
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x).map_source (by simpa [e, extChartAt_source] using hy)
      let F : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
        mfderivWithin 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x).symm
          (Set.range 𝓘(ℝ, Fin d → ℂ)) (extChartAt 𝓘(ℝ, Fin d → ℂ) x y)
      have hF : Ty = F := hsymm
      have htc : F (Complex.I • u) = Complex.I • F u :=
        mfderivWithin_extChartAt_symm_smul ℝ (𝕜' := ℂ) (x := x) hmem Complex.I u
      rw [hF]; exact htc
    have hηT0_all : ∀ y ∈ e.baseSet,
        (η.1.1 y : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ).compContinuousLinearMap
          (e.symmL ℝ y : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ≠ 0 := fun y hy hz ↦ hη0 y <| by
      ext u
      have hcomp := congrFun (congrArg DFunLike.coe hz)
        (fun r ↦ e.continuousLinearMapAt ℝ y (u r))
      have hinv : (fun r ↦ e.symmL ℝ y (e.continuousLinearMapAt ℝ y (u r))) = u :=
        funext fun r ↦ e.symmL_continuousLinearMapAt hy (u r)
      change (η.1.1 y) (fun r ↦ e.symmL ℝ y (e.continuousLinearMapAt ℝ y (u r))) = 0 at hcomp
      rw [hinv] at hcomp; exact hcomp
    have heq : (fun y ↦ αRaw y (e.symmL ℝ y ∘ v)) =ᶠ[𝓝 x]
        fun y ↦ (η.1.1 y (e.symmL ℝ y ∘ stdBasis d))⁻¹ *
          contractTopAlt d q ((β.1.1 y).compContinuousLinearMap (e.symmL ℝ y)) v := by
      filter_upwards [hopen] with y hy
      have hclm := unwedgeAlt_compCLM (hηT y) (hη0 y) (hβT y)
        (e.symmL ℝ y : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hT_all y hy) (hηT0_all y hy)
      exact congrFun (congrArg DFunLike.coe hclm) v
    refine (contMDiffAt_mul_ℂ ?_ ?_).congr_of_eventuallyEq heq
    · have hxmem : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
      have hne_x : η.1.1 x (e.symmL ℝ x ∘ stdBasis d) ≠ 0 :=
        (topHolAlt_stdBasis_ne_zero_iff
          (compCLM_isOfType (hηT x) (e.symmL ℝ x) (hT_all x hxmem))).mpr (hηT0_all x hxmem)
      exact contMDiffAt_inv_ℂ (hη_sm (stdBasis d)) hne_x
    · exact contMDiffAt_contractHol d (stdBasis d) x
        (fun y ↦ (β.1.1 y).compContinuousLinearMap (e.symmL ℝ y)) hβ_sm v
  let αq : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ q := ⟨αRaw, hsmooth.mem_smoothBundleForms⟩
  have hαqT : αq.IsOfType (ofComplexManifold (Fin d → ℂ) U) 0 q :=
    SmoothForm.isOfType_iff_forall.mpr ⟨Nat.zero_add q, fun y ↦ by
      rw [toEndomorphism_ofComplexManifold]; exact unwedgeAlt_isOfType (hβT y)⟩
  exact ⟨castSmoothForm (Nat.zero_add q).symm αq,
    ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms 0 q _).mpr
      (castSmoothForm_isOfType (Nat.zero_add q).symm hαqT)⟩

/-- Pointwise evaluation of `unwedgeSmoothTypeForm`. -/
@[simp]
theorem unwedgeSmoothTypeForm_apply {q : ℕ}
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0) (hη0 : ∀ x : U, η.1.1 x ≠ 0)
    (β : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d q) (x : U)
    (v : Fin (0 + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    (unwedgeSmoothTypeForm η hη0 β).1.1 x v =
      unwedgeAlt d q (η.1.1 x) (β.1.1 x) (v ∘ finCongr (Nat.zero_add q).symm) := by
  exact castSmoothForm_apply (Nat.zero_add q).symm _ x v

/-- `unwedgeSmoothTypeForm η hη0` is left inverse to `wedgeTopTypeForm η`. -/
theorem unwedgeSmoothTypeForm_wedge {q : ℕ}
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0) (hη0 : ∀ x : U, η.1.1 x ≠ 0)
    (α : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) 0 q) :
    unwedgeSmoothTypeForm η hη0 (wedgeTopTypeForm η α) = α := by
  apply Subtype.ext; apply Subtype.ext; funext x; ext v
  let ηx : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := η.1.1 x
  let αx : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ := α.1.1 x
  rw [unwedgeSmoothTypeForm_apply]
  have hηT : ηx.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d 0 _).mp η.2).apply x
    rwa [toEndomorphism_ofComplexManifold] at h
  have hαT : αx.IsOfType (J₀ d) 0 q := by
    have h := (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms 0 q _).mp α.2).apply x
    rwa [toEndomorphism_ofComplexManifold] at h
  have hα' : (altCast (Nat.zero_add q) αx).IsOfType (J₀ d) 0 q :=
    altCast_isOfType (Nat.zero_add q) hαT
  have hw : ((wedgeTopTypeForm η α).1.1 x : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ) =
      ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηx
        (altCast (Nat.zero_add q) αx) := by
    ext u; exact wedgeTopTypeForm_apply η α x u
  change unwedgeAlt d q ηx ((wedgeTopTypeForm η α).1.1 x)
    (v ∘ finCongr (Nat.zero_add q).symm) = αx v
  rw [hw, unwedgeAlt_pairedWedge hηT (hη0 x) hα', altCast_apply]
  exact congrArg αx (funext fun r ↦ congrArg v (by simp [finCongr]))

/-- `wedgeTopTypeForm η` is right inverse to `unwedgeSmoothTypeForm η hη0`. -/
theorem wedge_unwedgeSmoothTypeForm {q : ℕ}
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0) (hη0 : ∀ x : U, η.1.1 x ≠ 0)
    (β : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d q) :
    wedgeTopTypeForm η (unwedgeSmoothTypeForm η hη0 β) = β := by
  apply Subtype.ext; apply Subtype.ext; funext x; ext v
  let ηx : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := η.1.1 x
  let βx : (Fin d → ℂ) [⋀^Fin (d + q)]→L[ℝ] ℂ := β.1.1 x
  let γx : (Fin d → ℂ) [⋀^Fin (0 + q)]→L[ℝ] ℂ := (unwedgeSmoothTypeForm η hη0 β).1.1 x
  rw [wedgeTopTypeForm_apply]
  have hηT : ηx.IsOfType (J₀ d) d 0 := by
    have h := (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d 0 _).mp η.2).apply x
    rwa [toEndomorphism_ofComplexManifold] at h
  have hβT : βx.IsOfType (J₀ d) d q := by
    have h := (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d q _).mp β.2).apply x
    rwa [toEndomorphism_ofComplexManifold] at h
  have hu : altCast (Nat.zero_add q) γx = unwedgeAlt d q ηx βx := by
    ext w
    rw [altCast_apply]
    let w' : Fin (0 + q) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x := w ∘ finCongr (Nat.zero_add q)
    have h := unwedgeSmoothTypeForm_apply η hη0 β x w'
    exact h.trans (congrArg (unwedgeAlt d q ηx βx)
      (funext fun r ↦ congrArg w (by simp [finCongr])))
  change ContinuousAlternatingMap.pairedWedge mulℂ mulℂ.continuous₂ ηx
    (altCast (Nat.zero_add q) γx) v = βx v
  rw [hu, pairedWedge_unwedgeAlt hηT (hη0 x) hβT]

/-- Graded Leibniz rule for `∂bar` on `η ∧ α` when `η` is a holomorphic `(d, 0)`-form. -/
theorem delBar_wedgeTopTypeForm {q : ℕ}
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0)
    (hη : (ofComplexManifold (Fin d → ℂ) U).delBarType d 0 η = 0)
    (α : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) 0 q) :
    (ofComplexManifold (Fin d → ℂ) U).delBarType d q (wedgeTopTypeForm η α) =
      ((-1 : ℂ) ^ d) • wedgeTopTypeForm η ((ofComplexManifold (Fin d → ℂ) U).delBarType 0 q α) := by
  let αq : SmoothForm 𝓘(ℝ, Fin d → ℂ) U ℂ q := castSmoothForm (Nat.zero_add q) α.1
  have hηT : η.1.IsOfType (ofComplexManifold (Fin d → ℂ) U) d 0 :=
    ((ofComplexManifold (Fin d → ℂ) U).mem_typeForms d 0 _).mp η.2
  have hαT : αq.IsOfType (ofComplexManifold (Fin d → ℂ) U) 0 q :=
    castSmoothForm_isOfType (Nat.zero_add q)
      (((ofComplexManifold (Fin d → ℂ) U).mem_typeForms 0 q _).mp α.2)
  have hprod : (SmoothForm.wedgeWith mulℂ η.1 αq).IsOfType
      (ofComplexManifold (Fin d → ℂ) U) d q := by
    simpa [Nat.add_zero, Nat.zero_add] using hηT.wedgeWith mulℂ_smul_left mulℂ_smul_right hαT
  have hη0 : (ofComplexManifold (Fin d → ℂ) U).delBar η.1 = 0 := by
    have h := congrArg Subtype.val hη
    simpa only [coe_delBarType, ZeroMemClass.coe_zero] using h
  have hdel_cast := castSmoothForm_delBar (Nat.zero_add q) α.1
  have hleib : (ofComplexManifold (Fin d → ℂ) U).delBar (SmoothForm.wedgeWith mulℂ η.1 αq) =
      ((-1 : ℝ) ^ d) • SmoothForm.wedgeWith mulℂ η.1
        ((ofComplexManifold (Fin d → ℂ) U).delBar αq) := by
    rw [hprod.delBar_eq, SmoothForm.mextDerivₗ_wedgeWith]
    simp only [map_add, LinearMap.map_smul_of_tower,
      (ofComplexManifold (Fin d → ℂ) U).typeProjection_cast]
    have hL : (ofComplexManifold (Fin d → ℂ) U).typeProjection d (q + 1)
          (SmoothForm.wedgeWith mulℂ (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) (d + 0) η.1) αq) =
        SmoothForm.wedgeWith mulℂ
          ((ofComplexManifold (Fin d → ℂ) U).typeProjection d 1
            (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) (d + 0) η.1)) αq := by
      have h := hαT.typeProjection_wedgeWith_left mulℂ_smul_left mulℂ_smul_right
        (p := d) (q := 1) (by omega) (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) (d + 0) η.1)
      simpa only [Nat.add_zero, Nat.add_comm 1 q] using h
    have hR := hηT.typeProjection_wedgeWith_right mulℂ_smul_left mulℂ_smul_right
      (p' := 0) (q' := q + 1) (by omega) (mextDerivₗ 𝓘(ℝ, Fin d → ℂ) q αq)
    simp only [Nat.add_zero, Nat.zero_add] at hR
    rw [hL, hR, ← hηT.delBar_eq, ← hαT.delBar_eq, hη0, map_zero, LinearMap.zero_apply, map_zero,
      zero_add]
    congr 1
  apply Subtype.ext
  simp only [coe_delBarType, Submodule.coe_smul_of_tower, wedgeTopTypeForm]
  rw [hdel_cast, hleib]
  ext x v; simp [Complex.real_smul, αq]

/-- The ratio of two holomorphic `(d, 0)`-forms (with nowhere-vanishing denominator) is a
holomorphic function on `U`. -/
theorem holomorphic_unwedge_zero
    (η : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0)
    (hη : (ofComplexManifold (Fin d → ℂ) U).delBarType d 0 η = 0) (hη0 : ∀ x : U, η.1.1 x ≠ 0)
    (β : (ofComplexManifold (Fin d → ℂ) U).typeForms (F := ℂ) d 0)
    (hβ : (ofComplexManifold (Fin d → ℂ) U).delBarType d 0 β = 0) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ∞ (fun x : U ↦ unwedgeAlt d 0 (η.1.1 x) (β.1.1 x) 0) := by
  let α := unwedgeSmoothTypeForm η hη0 β
  have hdel_w : (ofComplexManifold (Fin d → ℂ) U).delBarType d 0 (wedgeTopTypeForm η α) = 0 := by
    rw [wedge_unwedgeSmoothTypeForm η hη0 β, hβ]
  rw [delBar_wedgeTopTypeForm η hη α] at hdel_w
  have hsign : ((-1 : ℂ) ^ d) ≠ 0 := pow_ne_zero d (by norm_num)
  have hw0 : wedgeTopTypeForm η ((ofComplexManifold (Fin d → ℂ) U).delBarType 0 0 α) = 0 :=
    (smul_eq_zero.mp hdel_w).resolve_left hsign
  have hdel0 : (ofComplexManifold (Fin d → ℂ) U).delBarType 0 0 α = 0 := by
    have h1 := congrArg (unwedgeSmoothTypeForm η hη0) hw0
    rw [unwedgeSmoothTypeForm_wedge] at h1
    refine h1.trans ?_
    apply Subtype.ext; apply Subtype.ext; funext x; ext v
    rw [unwedgeSmoothTypeForm_apply]
    let ηx : (Fin d → ℂ) [⋀^Fin d]→L[ℝ] ℂ := η.1.1 x
    change unwedgeAlt d 1 ηx 0 _ = 0
    rw [unwedgeAlt_zero]; rfl
  have hker : α.1 ∈ LinearMap.ker ((ofComplexManifold (Fin d → ℂ) U).delBar (F := ℂ) (k := 0)) := by
    rw [LinearMap.mem_ker]
    have h := congrArg Subtype.val hdel0
    simpa only [coe_delBarType, ZeroMemClass.coe_zero] using h
  have hhol := (TauCeti.kerDelBarZeroEquiv (E := Fin d → ℂ) (M := U) (F := ℂ) ⟨α.1, hker⟩).contMDiff
  have hfun : (fun x : U ↦ unwedgeAlt d 0 (η.1.1 x) (β.1.1 x) 0) =
      TauCeti.kerDelBarZeroEquiv (E := Fin d → ℂ) (M := U) (F := ℂ) ⟨α.1, hker⟩ := by
    funext x
    rw [TauCeti.kerDelBarZeroEquiv_apply]
    have h0 := unwedgeSmoothTypeForm_apply η hη0 β x 0
    exact (h0.trans (congrArg (unwedgeAlt d 0 (η.1.1 x) (β.1.1 x)) (Subsingleton.elim _ _))).symm
  rw [hfun]; exact hhol

end SmoothTopFormWedge

end AlgebraicGeometry.Kollar

end
