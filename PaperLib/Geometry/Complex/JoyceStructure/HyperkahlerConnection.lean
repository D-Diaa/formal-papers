/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.JoyceStructure.CoordinateConnection

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Closedness of $\Omega_+$ and the Complex Hyperkähler Connection Equivalence

Closedness of the split-bundle fundamental two-forms `Ω_I`, `Ω_-`, and `Ω_+`, equivalence between
closedness of `Ω_+` and flat symplectic $\nu$-pencils, the predicate `IsComplexHyperkahlerOn` for
complex hyperkähler structures on open sets, and the full correspondence between flat symplectic
$\nu$-pencils (in particular $C^3$ Plebański potentials) and complex hyperkähler structures on
`(Fin n → ℂ) × (Fin n → ℂ)`.

## Main definitions

* `PaperLib.JoyceStructure.IsComplexHyperkahlerOn`: complex hyperkähler structure `(H, g, Γ)` on
  an open set `U`.

## Main results

* `PaperLib.JoyceStructure.toLinearMap₂'_isAlt_of_transpose_neg`,
  `PaperLib.JoyceStructure.toLinearMap₂'_nondegenerate_of_mul_eq_one`: alternating and
  nondegeneracy criteria for matrix-induced bilinear forms.
* `PaperLib.JoyceStructure.isClosedCoordTwoForm_formI`,
  `PaperLib.JoyceStructure.isClosedCoordTwoForm_formMinus`,
  `PaperLib.JoyceStructure.formPlus_splitHypercomplex_apply`,
  `PaperLib.JoyceStructure.splitMetric_apply_of_symm`,
  `PaperLib.JoyceStructure.partialThetaDeriv_nuPencil_symm_of_symplectic`,
  `PaperLib.JoyceStructure.isClosedCoordTwoForm_formPlus_iff`: split-bundle two-form formulas and
  closedness of `Ω_+` via flat symplectic $\nu$-pencils.
* `PaperLib.JoyceStructure.isComplexHyperkahlerOn_iff`,
  `PaperLib.JoyceStructure.IsComplexHyperkahlerOn.parallel_twistorPencilDown`,
  `PaperLib.JoyceStructure.IsComplexHyperkahlerOn.parallel_twistorPencilUp`,
  `PaperLib.JoyceStructure.IsComplexHyperkahlerOn.isClosedCoordTwoForm_formI`,
  `PaperLib.JoyceStructure.IsComplexHyperkahlerOn.isClosedCoordTwoForm_formPlus`,
  `PaperLib.JoyceStructure.IsComplexHyperkahlerOn.isClosedCoordTwoForm_formMinus`: twistor pencil
  parallelism and closedness of the fundamental two-forms for complex hyperkähler structures.
* `PaperLib.JoyceStructure.isComplexHyperkahlerOn_splitHypercomplex_iff`,
  `PaperLib.JoyceStructure.exists_complexHyperkahler_of_flat_symplectic`,
  `PaperLib.JoyceStructure.plebanskiField_isComplexHyperkahlerOn`,
  `PaperLib.JoyceStructure.existsUnique_flat_symplectic_of_complexHyperkahler`: forward and
  converse equivalences between flat symplectic $\nu$-pencils (and Plebański solutions) and
  complex hyperkähler structures.

## References

* T. Bridgeland, I. A. B. Strachan, *Complex hyperkähler structures defined by Donaldson–Thomas
  invariants*, Lett. Math. Phys. 111 (2021), doi:10.1007/s11005-021-01388-z.
* J. F. Plebański, *Some solutions of complex Einstein equations*, J. Math. Phys. 16 (1975),
  2395–2402, doi:10.1063/1.522505.
* N. J. Hitchin, A. Karlhede, U. Lindström, M. Roček, *Hyperkähler metrics and supersymmetry*,
  Comm. Math. Phys. 108 (1987), 535–589, doi:10.1007/bf01214418.
* M. Dunajski, *Solitons, Instantons, and Twistors*, Oxford University Press, 2009,
  doi:10.1093/oso/9780198570622.001.0001, ISBN 9780198570622.
* A. L. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3),
  vol. 10, Springer-Verlag, Berlin, 1987, doi:10.1007/978-3-540-74311-8, ISBN 3-540-15279-2.
-/

public section

namespace PaperLib.JoyceStructure

open scoped Topology

/-! ### Closedness of `Ω_+` and the complex hyperkähler ↔ flat symplectic `ν`-pencil equivalence -/

section ComplexHyperkahlerSplit

private lemma sum_linear {ι M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M → N) (hf0 : f 0 = 0) (hfa : ∀ a b, f (a + b) = f a + f b)
    (s : Finset ι) (g : ι → M) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert i s hi ih => rw [Finset.sum_insert hi, hfa, ih, Finset.sum_insert hi]

section SplitForms

variable {n : ℕ}
local notation "E₁" => Fin n → ℂ
local notation "E₂" => (Fin n → ℂ) × (Fin n → ℂ)

private lemma matrix_skew_entry' {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.transpose = -M)
    (a b : Fin n) : M a b = -M b a := by
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun (congr_fun hM b) a

private lemma pi_eq_sum_single (w : E₁) : w = ∑ i : Fin n, w i • Pi.single i (1 : ℂ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

/-- Skew-symmetry of `ωM` makes `Matrix.toLinearMap₂' ℂ ωM` alternating. -/
theorem toLinearMap₂'_isAlt_of_transpose_neg {ωM : Matrix (Fin n) (Fin n) ℂ}
    (hω : ωM.transpose = -ωM) :
    (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ E₁).IsAlt := fun w ↦ by
  rw [Matrix.toLinearMap₂'_apply (R := ℂ) (S₁ := ℂ) (S₂ := ℂ)]; simp only [smul_eq_mul]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, w i * (w j * ωM i j) =
      -(∑ i : Fin n, ∑ j : Fin n, w i * (w j * ωM i j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [matrix_skew_entry' hω i j]; ring
  exact (mul_eq_zero.mp (by linear_combination hsum :
    (2 : ℂ) * ∑ i : Fin n, ∑ j : Fin n, w i * (w j * ωM i j) = 0)).resolve_left two_ne_zero

/-- Skew-symmetry `ωMᵀ = -ωM` and `ωM * η = 1` imply nondegeneracy of
`Matrix.toLinearMap₂' ℂ ωM`. -/
theorem toLinearMap₂'_nondegenerate_of_mul_eq_one {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hω : ωM.transpose = -ωM) (hωη : ωM * η = 1) :
    (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ E₁).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (toLinearMap₂'_isAlt_of_transpose_neg hω).isRefl).mpr fun u hu ↦ funext fun r ↦ ?_
  have h0 := hu (fun j ↦ η j r)
  rw [Matrix.toLinearMap₂'_apply (R := ℂ) (S₁ := ℂ) (S₂ := ℂ)] at h0; simp only [smul_eq_mul] at h0
  have hrow : ∀ i : Fin n, (∑ j : Fin n, u i * (η j r * ωM i j)) =
      u i * if i = r then 1 else 0 := fun i ↦ by
    have hentry : ∑ j : Fin n, ωM i j * η j r = if i = r then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hωη i) r
    rw [← hentry, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hrow] at h0; simpa using h0

private lemma eta_mul_omega_eq_one {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hω : ωM.transpose = -ωM) (hη : η.transpose = -η) (hωη : ωM * η = 1) : η * ωM = 1 := by
  have ht := congrArg Matrix.transpose hωη
  rwa [Matrix.transpose_mul, hω, hη, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.transpose_one] at ht

/-- `formI` of `(splitHypercomplex ∘ A, splitMetric ω ∘ A)` is closed on any `U`. -/
theorem isClosedCoordTwoForm_formI (ω : LinearMap.BilinForm ℂ E₁)
    (A : E₂ → (E₁ →ₗ[ℂ] E₁)) (U : Set E₂) :
    IsClosedCoordTwoForm
      (fun y ↦ (splitHypercomplex (A y)).formI (splitMetric ω (A y))) U := by
  simp only [formI_splitHypercomplex]; exact isClosedCoordTwoForm_const (omegaI_isAlt ω) U

/-- `formMinus` of `(splitHypercomplex ∘ A, splitMetric ω ∘ A)` is closed on any `U`. -/
theorem isClosedCoordTwoForm_formMinus {ω : LinearMap.BilinForm ℂ E₁} (hAlt : ω.IsAlt)
    (A : E₂ → (E₁ →ₗ[ℂ] E₁)) (U : Set E₂) :
    IsClosedCoordTwoForm
      (fun y ↦ (splitHypercomplex (A y)).formMinus (splitMetric ω (A y))) U := by
  let ωPi : LinearMap.BilinForm ℂ E₂ := ω.comp (splitProj E₁) (splitProj E₁)
  rw [show (fun y ↦ (splitHypercomplex (A y)).formMinus (splitMetric ω (A y))) = fun _ ↦ ωPi from
    funext fun y ↦ LinearMap.BilinForm.ext fun u v ↦ by
      simp only [ωPi, LinearMap.BilinForm.comp_apply, splitProj_apply]
      exact formMinus_splitHypercomplex_apply hAlt (A y) u v]
  exact isClosedCoordTwoForm_const (fun u ↦ by
    simp only [ωPi, LinearMap.BilinForm.comp_apply, splitProj_apply]; exact hAlt u.1) U

/-- Explicit split-bundle formula for `formPlus`: `Ω_+(u, v) = ω (u.2 - A u.1) (v.2 - A v.1)`. -/
theorem formPlus_splitHypercomplex_apply {ω : LinearMap.BilinForm ℂ E₁} (hAlt : ω.IsAlt)
    {A : E₁ →ₗ[ℂ] E₁} (hSymm : ∀ w₁ w₂ : E₁, ω (A w₁) w₂ = ω (A w₂) w₁) (u v : E₂) :
    (splitHypercomplex A).formPlus (splitMetric ω A) u v = ω (u.2 - A u.1) (v.2 - A v.1) := by
  rw [LinearComplexHypercomplex.formPlus_apply]
  have hNh : ((splitHypercomplex A).structJ + Complex.I • (splitHypercomplex A).structK)
      (splitHorizontal A u.1) = 0 := LinearMap.mem_ker.mp (by
    rw [LinearComplexHypercomplex.ker_J_add_I_smul_K, splitHypercomplex_eigenspace_neg_I]
    exact ⟨u.1, rfl⟩)
  have hNv : ((splitHypercomplex A).structJ + Complex.I • (splitHypercomplex A).structK)
      (splitVertical E₁ (u.2 - A u.1)) = (2 : ℂ) • splitHorizontal A (u.2 - A u.1) := by
    have hKv : (splitHypercomplex A).structK (splitVertical E₁ (u.2 - A u.1)) =
        (-Complex.I) • splitHorizontal A (u.2 - A u.1) := by
      rw [← neg_neg ((splitHypercomplex A).structK _),
        ← LinearComplexHypercomplex.structJ_apply_structI,
        splitHypercomplex_structI_splitVertical, map_smul,
        splitHypercomplex_structJ_splitVertical]
      simp [neg_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, splitHypercomplex_structJ_splitVertical,
      hKv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, two_smul]
  have hLag : splitMetric ω A (splitHorizontal A (u.2 - A u.1)) (splitHorizontal A v.1) = 0 := by
    have h2 := two_mul_splitMetric_splitHorizontal_splitHorizontal ω A (u.2 - A u.1) v.1
    rw [← hAlt.neg_eq (A v.1) (u.2 - A u.1), ← hAlt.neg_eq (A (u.2 - A u.1)) v.1,
      hSymm (u.2 - A u.1) v.1, sub_self] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  conv_lhs => rw [prod_eq_splitHorizontal_add_splitVertical A u, map_add, hNh, hNv, zero_add,
    prod_eq_splitHorizontal_add_splitVertical A v]
  simp only [LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left, hLag, mul_zero, zero_add]
  exact two_mul_splitMetric_splitHorizontal_splitVertical ω A (u.2 - A u.1) (v.2 - A v.1)

/-- Explicit split-bundle formula for `splitMetric`:
`g(u, v) = (1/2) * (ω u.1 v.2 + ω v.1 u.2) + ω (A u.1) v.1`. -/
theorem splitMetric_apply_of_symm {ω : LinearMap.BilinForm ℂ E₁} (hAlt : ω.IsAlt)
    {A : E₁ →ₗ[ℂ] E₁} (hSymm : ∀ w₁ w₂ : E₁, ω (A w₁) w₂ = ω (A w₂) w₁) (u v : E₂) :
    splitMetric ω A u v = (2 : ℂ)⁻¹ * (ω u.1 v.2 + ω v.1 u.2) + ω (A u.1) v.1 := by
  have h2 : 2 * splitMetric ω A u v = ω u.1 v.2 + ω v.1 u.2 + 2 * ω (A u.1) v.1 := by
    have hLag : splitMetric ω A (splitHorizontal A u.1) (splitHorizontal A v.1) = 0 := by
      have hh := two_mul_splitMetric_splitHorizontal_splitHorizontal ω A u.1 v.1
      rw [← hAlt.neg_eq (A v.1) u.1, ← hAlt.neg_eq (A u.1) v.1, hSymm u.1 v.1, sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
    conv_lhs => rw [prod_eq_splitHorizontal_add_splitVertical A u,
      prod_eq_splitHorizontal_add_splitVertical A v]
    simp only [map_add, LinearMap.add_apply, hLag, splitMetric_splitVertical_splitVertical,
      add_zero, zero_add, mul_add]
    rw [two_mul_splitMetric_splitHorizontal_splitVertical,
      two_mul_splitMetric_splitVertical_splitHorizontal, ω.sub_right, ω.sub_right,
      ← hAlt.neg_eq (A v.1) u.1, hSymm v.1 u.1, ← hAlt.neg_eq (A u.1) v.1]; ring
  have h2c : (2 : ℂ) ≠ 0 := two_ne_zero
  calc splitMetric ω A u v = (2 : ℂ)⁻¹ * (2 * splitMetric ω A u v) := by field_simp [h2c]
    _ = (2 : ℂ)⁻¹ * (ω u.1 v.2 + ω v.1 u.2) + ω (A u.1) v.1 := by rw [h2]; ring

private lemma differentiableAt_endo_fin {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x) (w : E₁) :
    DifferentiableAt ℂ (fun y ↦ A y w) x := by
  have hw : ∀ y : E₂, A y w = fun k ↦ ∑ m : Fin n, w m * A y (Pi.single m 1) k := fun y ↦ by
    conv_lhs => rw [pi_eq_sum_single w]; simp only [map_sum, map_smul]
    ext k; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [funext hw]
  exact differentiableAt_pi.2 fun k ↦ DifferentiableAt.fun_sum fun m _ ↦
    (differentiableAt_const _).fun_mul (hA m k)

private lemma differentiableAt_splitMetric_apply {ω : LinearMap.BilinForm ℂ E₁} {U : Set E₂}
    {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ y ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun z ↦ A z (Pi.single m 1) k) y)
    {x : E₂} (hx : x ∈ U) (u v : E₂) :
    DifferentiableAt ℂ (fun y ↦ splitMetric ω (A y) u v) x := by
  have hd : DifferentiableAt ℂ (fun y ↦ -((splitHypercomplex (A y)).structI u)) x := by
    simp_rw [fun y ↦ splitHypercomplex_structI_apply (A y) u]
    exact ((differentiableAt_const _).prodMk ((differentiableAt_const _).fun_sub
      ((differentiableAt_endo_fin (hA_diff x hx) u.1).const_smul (2 * Complex.I)))).neg
  rw [show (fun y ↦ splitMetric ω (A y) u v) =
      fun y ↦ omegaI ω (-((splitHypercomplex (A y)).structI u)) v from
    funext fun y ↦ splitMetric_apply ω (A y) u v]
  exact differentiableAt_bilin_apply (g := fun _ ↦ omegaI ω) (fun _ _ ↦ differentiableAt_const _) hd
    (differentiableAt_const v)

private lemma differentiableAt_splitHypercomplex_IJK {U : Set E₂} {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ y ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun z ↦ A z (Pi.single m 1) k) y)
    {x : E₂} (hx : x ∈ U) :
    (∀ v : E₂, DifferentiableAt ℂ (fun y ↦ (splitHypercomplex (A y)).structI v) x) ∧
    (∀ v : E₂, DifferentiableAt ℂ (fun y ↦ (splitHypercomplex (A y)).structJ v) x) ∧
    (∀ v : E₂, DifferentiableAt ℂ (fun y ↦ (splitHypercomplex (A y)).structK v) x) := by
  have hdA := differentiableAt_endo_fin (hA_diff x hx)
  have hdI : ∀ v : E₂, DifferentiableAt ℂ (fun y ↦ (splitHypercomplex (A y)).structI v) x :=
    fun v ↦ by
      simp_rw [splitHypercomplex_structI_apply]
      exact (differentiableAt_const _).prodMk
        ((differentiableAt_const _).fun_sub ((hdA v.1).const_smul (2 * Complex.I)))
  have hdJ : ∀ v : E₂, DifferentiableAt ℂ (fun y ↦ (splitHypercomplex (A y)).structJ v) x :=
    fun v ↦ by
      simp_rw [splitHypercomplex_structJ_apply]
      refine ((differentiableAt_const _).fun_sub (hdA v.1)).prodMk ?_
      have hcomp : (fun y ↦ A y (v.2 - A y v.1) - v.1) =
          fun y r ↦ A y v.2 r - (∑ m : Fin n, A y v.1 m * A y (Pi.single m 1) r) - v.1 r :=
        funext fun y ↦ by
          rw [map_sub]; ext r; conv_lhs => rw [congrArg (A y) (pi_eq_sum_single (A y v.1))]
          simp [map_sum, map_smul]
      rw [hcomp]
      exact differentiableAt_pi.2 fun r ↦ (((differentiableAt_pi.1 (hdA v.2) r).sub
        (DifferentiableAt.fun_sum fun m _ ↦ (differentiableAt_pi.1 (hdA v.1) m).mul
          (hA_diff x hx m r))).sub (differentiableAt_const _))
  refine ⟨hdI, hdJ, fun v ↦ ?_⟩
  rw [show (fun y ↦ (splitHypercomplex (A y)).structK v) =
      fun y ↦ (splitHypercomplex (A y)).structI ((splitHypercomplex (A y)).structJ v) from
    funext fun y ↦ ((splitHypercomplex (A y)).structI_apply_structJ v).symm]
  exact differentiableAt_endo_apply hdI (hdJ v)

private lemma nuPencilLift_eq_pair (A : E₂ → (E₁ →ₗ[ℂ] E₁)) (c : ℂ) (m : Fin n) :
    nuPencilLift A c m = fun y ↦ ((Pi.single m (1 : ℂ) : E₁),
      c • Pi.single m (1 : ℂ) + fun r ↦ A y (Pi.single m 1) r) :=
  funext fun y ↦ by ext r <;> simp [nuPencilLift_apply]

private lemma differentiableAt_nuPencilLift {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (c : ℂ) (m : Fin n) : DifferentiableAt ℂ (nuPencilLift A c m) x := by
  rw [nuPencilLift_eq_pair]
  exact (differentiableAt_const _).prodMk
    ((differentiableAt_const _).fun_add (differentiableAt_pi.2 fun r ↦ hA m r))

private lemma fderiv_nuPencilLift_fst {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (c : ℂ) (m : Fin n) (v : E₂) : (fderiv ℂ (nuPencilLift A c m) x v).1 = 0 := by
  have hsnd := (differentiableAt_const (c • Pi.single m (1 : ℂ))).fun_add
    (differentiableAt_pi.2 fun r ↦ hA m r)
  rw [nuPencilLift_eq_pair, (differentiableAt_const _).fderiv_prodMk hsnd]; simp

private lemma fderiv_nuPencilLift_snd {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (c : ℂ) (m : Fin n) (v : E₂) (k : Fin n) :
    (fderiv ℂ (nuPencilLift A c m) x v).2 k = fderiv ℂ (fun y ↦ A y (Pi.single m 1) k) x v := by
  have hsnd := (differentiableAt_const (c • Pi.single m (1 : ℂ))).fun_add
    (differentiableAt_pi.2 fun r ↦ hA m r)
  rw [nuPencilLift_eq_pair, (differentiableAt_const _).fderiv_prodMk hsnd,
    ContinuousLinearMap.prod_apply]
  dsimp only; rw [fderiv_const_add, fderiv_pi (fun r ↦ hA m r)]; simp

private lemma split_basis_span (A : E₁ →ₗ[ℂ] E₁) (c : ℂ) (z : E₂) :
    z = ∑ i : Fin n, z.1 i • ((Pi.single i (1 : ℂ) : E₁), c • Pi.single i 1 + A (Pi.single i 1)) +
      ∑ p : Fin n, (z.2 p - c * z.1 p - A z.1 p) • splitVertical E₁ (Pi.single p 1) := by
  have hA_exp : ∑ i : Fin n, z.1 i • A (Pi.single i 1) = A z.1 := by
    conv_rhs => rw [pi_eq_sum_single z.1]; simp only [map_sum, map_smul]
  ext r
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp only [splitVertical_apply, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero]
    have hSr : (∑ i : Fin n, z.1 i * A (Pi.single i 1) r) = A z.1 r := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hA_exp r
    rw [hSr]; simp [Finset.sum_ite_eq]; ring

private lemma matrix_omega_single {ωM : Matrix (Fin n) (Fin n) ℂ} (v : E₁) (r : Fin n) :
    (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ E₁) v (Pi.single r (1 : ℂ)) =
      ∑ k : Fin n, v k * ωM k r := by
  rw [Matrix.toLinearMap₂'_apply (R := ℂ) (S₁ := ℂ) (S₂ := ℂ)]; simp [smul_eq_mul, Pi.single_apply]

/-- Symplectic cross-symmetry for `ω`-symmetric `ν`-pencils: `∂_{θ_i} A_{jk} = ∂_{θ_j} A_{ik}`. -/
theorem partialThetaDeriv_nuPencil_symm_of_symplectic {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {U : Set E₂} (hU : IsOpen U) {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (hA_symm : ∀ x ∈ U, ∀ w₁ w₂ : E₁,
      Matrix.toLinearMap₂' ℂ ωM (A x w₁) w₂ = Matrix.toLinearMap₂' ℂ ωM (A x w₂) w₁)
    (hSymp : IsSymplecticNuPencil ωM A 0 U) {x : E₂} (hx : x ∈ U) (i j k : Fin n) :
    partialThetaDeriv (fun y ↦ A y (Pi.single j 1) k) i x =
      partialThetaDeriv (fun y ↦ A y (Pi.single i 1) k) j x := by
  let ω : LinearMap.BilinForm ℂ E₁ := Matrix.toLinearMap₂' ℂ ωM
  let S : Fin n → Fin n → E₂ → ℂ := fun m r y ↦ ω (A y (Pi.single m 1)) (Pi.single r 1)
  have hS_diff : ∀ m r, DifferentiableAt ℂ (S m r) x := fun m r ↦ by
    rw [show S m r = fun y ↦ ∑ a : Fin n, A y (Pi.single m 1) a * ωM a r from
      funext fun y ↦ matrix_omega_single (A y (Pi.single m 1)) r]
    exact DifferentiableAt.fun_sum fun a _ ↦ (hA_diff x hx m a).mul (differentiableAt_const _)
  have hS_symp : ∀ m p q, partialThetaDeriv (S m p) q x = partialThetaDeriv (S m q) p x :=
    fun m p q ↦ by
      have hs := (isSymplecticNuPencil_iff ωM A 0 U).mp hSymp x hx m p q
      simpa only [S, ω, zero_smul, zero_add] using hs
  have hS_comm : ∀ a b, S a b =ᶠ[𝓝 x] S b a := fun a b ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy; exact hA_symm y hy (Pi.single a 1) (Pi.single b 1)
  have hS_tri : ∀ p, partialThetaDeriv (S j p) i x = partialThetaDeriv (S i p) j x := fun p ↦ by
    rw [hS_symp j p i, partialThetaDeriv_def, (hS_comm j i).fderiv_eq, ← partialThetaDeriv_def]
    exact hS_symp i j p
  have hinv : ∀ m y, A y (Pi.single m 1) k = ∑ p : Fin n, (-η k p) * S m p y := fun m y ↦ by
    have hηω := eta_mul_omega_eq_one hω hη hωη
    have hS_exp : ∀ p, S m p y = ∑ a : Fin n, A y (Pi.single m 1) a * ωM a p := fun p ↦
      matrix_omega_single (A y (Pi.single m 1)) p
    simp_rw [hS_exp, Finset.mul_sum]; rw [Finset.sum_comm]
    have hrow : ∀ a : Fin n, (∑ p : Fin n, -η k p * (A y (Pi.single m 1) a * ωM a p)) =
        A y (Pi.single m 1) a * if k = a then 1 else 0 := fun a ↦ by
      have hentry : ∑ p : Fin n, η k p * ωM p a = if k = a then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hηω k) a
      rw [← hentry, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [matrix_skew_entry' hω a p]; ring
    simp_rw [hrow]; simp
  have hA_eq : ∀ m a, partialThetaDeriv (fun y ↦ A y (Pi.single m 1) k) a x =
      ∑ p : Fin n, (-η k p) * partialThetaDeriv (S m p) a x := fun m a ↦ by
    rw [show (fun y ↦ A y (Pi.single m 1) k) = fun y ↦ ∑ p : Fin n, (-η k p) * S m p y from
        funext (hinv m),
      partialThetaDeriv_def,
      fderiv_fun_sum fun p _ ↦ (differentiableAt_const _).fun_mul (hS_diff m p)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [partialThetaDeriv_def, fderiv_const_mul (hS_diff m p), smul_apply, smul_eq_mul]
  rw [hA_eq j i, hA_eq i j]; exact Finset.sum_congr rfl fun p _ ↦ by rw [hS_tri p]

private lemma nuPencil_bracket_eq_base_of_symm {A : E₂ → (E₁ →ₗ[ℂ] E₁)} {x : E₂}
    (hA_diff : ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (hSymm : ∀ i j k : Fin n,
      partialThetaDeriv (fun y ↦ A y (Pi.single j 1) k) i x =
        partialThetaDeriv (fun y ↦ A y (Pi.single i 1) k) j x)
    (ε : ℂ) (i j : Fin n) :
    coordLieBracket (nuPencilLift A ε i) (nuPencilLift A ε j) x =
      coordLieBracket (nuPencilLift A 0 i) (nuPencilLift A 0 j) x := by
  ext k
  · simp only [coordLieBracket_apply, Prod.fst_sub, Pi.sub_apply]
    rw [fderiv_nuPencilLift_fst hA_diff, fderiv_nuPencilLift_fst hA_diff,
      fderiv_nuPencilLift_fst hA_diff, fderiv_nuPencilLift_fst hA_diff]
  · simp only [coordLieBracket_apply, Prod.snd_sub, Pi.sub_apply]
    rw [fderiv_nuPencilLift_snd hA_diff, fderiv_nuPencilLift_snd hA_diff,
      fderiv_nuPencilLift_snd hA_diff, fderiv_nuPencilLift_snd hA_diff]
    have hexp : ∀ (ε' : ℂ) (m a : Fin n),
        fderiv ℂ (fun y ↦ A y (Pi.single m 1) k) x (nuPencilLift A ε' a x) =
          partialZDeriv (fun y ↦ A y (Pi.single m 1) k) a x +
            ε' * partialThetaDeriv (fun y ↦ A y (Pi.single m 1) k) a x +
            ∑ q : Fin n, A x (Pi.single a 1) q *
              partialThetaDeriv (fun y ↦ A y (Pi.single m 1) k) q x := fun ε' m a ↦ by
      rw [nuPencilLift_apply, fderiv_apply_prod_eq_sum]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_ite, mul_zero]; ring
    rw [hexp ε j i, hexp ε i j, hexp 0 j i, hexp 0 i j, zero_mul, add_zero, zero_mul, add_zero]
    linear_combination ε * hSymm i j k

private lemma coordExteriorDeriv_eq_zero_of_split_basis {Ω : E₂ → LinearMap.BilinForm ℂ E₂}
    {U : Set E₂} (hU : IsOpen U) (hAlt : ∀ y ∈ U, (Ω y).IsAlt) {x : E₂} (hx : x ∈ U)
    (hDiff : ∀ a b : E₂, DifferentiableAt ℂ (fun y ↦ Ω y a b) x) (G₁ G₂ : Fin n → E₂)
    (hSpan : ∀ z : E₂, ∃ c₁ c₂ : Fin n → ℂ, z = ∑ i, c₁ i • G₁ i + ∑ p, c₂ p • G₂ p)
    (h222 : ∀ i j p, coordExteriorDeriv Ω x (G₂ i) (G₂ j) (G₂ p) = 0)
    (h122 : ∀ i j p, coordExteriorDeriv Ω x (G₁ i) (G₂ j) (G₂ p) = 0)
    (h112 : ∀ i j p, coordExteriorDeriv Ω x (G₁ i) (G₁ j) (G₂ p) = 0)
    (h111 : ∀ i j p, coordExteriorDeriv Ω x (G₁ i) (G₁ j) (G₁ p) = 0) (u v w : E₂) :
    coordExteriorDeriv Ω x u v w = 0 := by
  have hStep : ∀ (F : E₂ → ℂ), F 0 = 0 → (∀ a b, F (a + b) = F a + F b) →
      (∀ c a, F (c • a) = c * F a) → (∀ i, F (G₁ i) = 0) → (∀ p, F (G₂ p) = 0) →
      ∀ z, F z = 0 := fun F h0 hadd hsm hF1 hF2 z ↦ by
    obtain ⟨c₁, c₂, rfl⟩ := hSpan z
    rw [hadd, sum_linear F h0 hadd, sum_linear F h0 hadd]
    simp only [hsm, hF1, hF2, mul_zero, Finset.sum_const_zero, add_zero]
  have hGen : ∀ a b c : E₂, (∀ p, coordExteriorDeriv Ω x a b (G₂ p) = 0) →
      (∀ k, coordExteriorDeriv Ω x a b (G₁ k) = 0) → coordExteriorDeriv Ω x a b c = 0 :=
    fun a b c hp hk ↦ hStep (coordExteriorDeriv Ω x a b) (by simp [coordExteriorDeriv_apply])
      (coordExteriorDeriv_add_thd hDiff a b) (fun s m ↦ coordExteriorDeriv_smul_thd hDiff s a b m)
      hk hp c
  have h_ab : ∀ (g₁ : Fin n → E₂), (∀ i j p,
      coordExteriorDeriv Ω x (g₁ i) (G₂ j) (G₂ p) = 0 ∧
      coordExteriorDeriv Ω x (g₁ i) (G₂ j) (G₁ p) = 0 ∧
      coordExteriorDeriv Ω x (g₁ i) (G₁ j) (G₂ p) = 0 ∧
      coordExteriorDeriv Ω x (g₁ i) (G₁ j) (G₁ p) = 0) → ∀ (i : Fin n) (b c : E₂),
      coordExteriorDeriv Ω x (g₁ i) b c = 0 := fun g₁ hg1 i b c ↦
    hStep (fun m ↦ coordExteriorDeriv Ω x (g₁ i) m c) (by simp [coordExteriorDeriv_apply])
      (fun _ _ ↦ coordExteriorDeriv_add_snd hDiff _ _ _ _)
      (fun s m ↦ coordExteriorDeriv_smul_snd hDiff s _ m c)
      (fun j ↦ hGen _ (G₁ j) c (fun p ↦ (hg1 i j p).2.2.1) (fun p ↦ (hg1 i j p).2.2.2))
      (fun p ↦ hGen _ (G₂ p) c (fun q ↦ (hg1 i p q).1) (fun q ↦ (hg1 i p q).2.1)) b
  have h1 := h_ab G₁ fun i j p ↦
    ⟨h122 i j p,
     by rw [coordExteriorDeriv_swap_snd_thd hU hAlt hx, neg_eq_zero]; exact h112 i p j,
     h112 i j p, h111 i j p⟩
  have h2 := h_ab G₂ fun i j p ↦
    ⟨h222 i j p,
     by rw [coordExteriorDeriv_cycle, coordExteriorDeriv_cycle]; exact h122 p i j,
     by rw [coordExteriorDeriv_swap_fst_snd hU hAlt hx, neg_eq_zero]; exact h122 j i p,
     by rw [coordExteriorDeriv_cycle]; exact h112 j p i⟩
  exact hStep (fun m ↦ coordExteriorDeriv Ω x m v w) (by simp [coordExteriorDeriv_apply])
    (fun _ _ ↦ coordExteriorDeriv_add_fst hDiff _ _ _ _)
    (fun s m ↦ coordExteriorDeriv_smul_fst hDiff s m v w)
    (fun i ↦ h1 i v w) (fun p ↦ h2 p v w) u

/-- **Closedness of `Ω_+` equivalence**: for a `C¹`, `ω`-symmetric `A` on an open set `U`,
`Ω_+` is closed on `U` iff `nuPencilLift A ε` is symplectic and flat for all `ε : ℂ`. -/
theorem isClosedCoordTwoForm_formPlus_iff {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {U : Set E₂} (hU : IsOpen U) {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (hA_symm : ∀ x ∈ U, ∀ w₁ w₂ : E₁,
      Matrix.toLinearMap₂' ℂ ωM (A x w₁) w₂ = Matrix.toLinearMap₂' ℂ ωM (A x w₂) w₁) :
    IsClosedCoordTwoForm
        (fun y ↦ (splitHypercomplex (A y)).formPlus
          (splitMetric (Matrix.toLinearMap₂' ℂ ωM) (A y))) U ↔
      (∀ ε : ℂ, IsSymplecticNuPencil ωM A ε U) ∧
        (∀ ε : ℂ, ∀ x ∈ U, ∀ i j : Fin n,
          coordLieBracket (nuPencilLift A ε i) (nuPencilLift A ε j) x = 0) := by
  let ω := (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ E₁)
  let Ω := fun y : E₂ ↦ (splitHypercomplex (A y)).formPlus (splitMetric ω (A y))
  have hAlt : ω.IsAlt := toLinearMap₂'_isAlt_of_transpose_neg hω
  have hNondeg : ω.Nondegenerate := toLinearMap₂'_nondegenerate_of_mul_eq_one hω hωη
  have hOmegaAlt : ∀ y ∈ U, (Ω y).IsAlt := fun y hy ↦
    (splitHypercomplex_isComplexHyperhermitian hAlt hNondeg (hA_symm y hy)).formPlus_isAlt
  have hOmegaEq : ∀ {x} (_ : x ∈ U) (a b : E₂),
      (fun y ↦ Ω y a b) =ᶠ[𝓝 x] fun y ↦ ω (a.2 - A y a.1) (b.2 - A y b.1) := fun hx a b ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact formPlus_splitHypercomplex_apply hAlt (hA_symm y hy) a b
  have hOmegaDiff : ∀ {x} (_ : x ∈ U) (a b : E₂), DifferentiableAt ℂ (fun y ↦ Ω y a b) x :=
    fun hx a b ↦ (differentiableAt_bilin_apply (g := fun _ ↦ ω) (fun _ _ ↦ differentiableAt_const _)
      ((differentiableAt_const _).fun_sub (differentiableAt_endo_fin (hA_diff _ hx) a.1))
      ((differentiableAt_const _).fun_sub
        (differentiableAt_endo_fin (hA_diff _ hx) b.1))).congr_of_eventuallyEq (hOmegaEq hx a b)
  let H : E₂ → Fin n → E₂ := fun x i ↦ (Pi.single i (1 : ℂ), A x (Pi.single i 1))
  let Θ : Fin n → E₂ := fun p ↦ (0, Pi.single p 1)
  have hd_Theta : ∀ {x} (_ : x ∈ U) (p q : Fin n) (c : E₂),
      fderiv ℂ (fun y ↦ Ω y (Θ p) (Θ q)) x c = 0 := by
    intro x hx p q c
    have heq : (fun y ↦ Ω y (Θ p) (Θ q)) =ᶠ[𝓝 x] fun _ ↦ ω (Pi.single p 1) (Pi.single q 1) := by
      filter_upwards [hOmegaEq hx (Θ p) (Θ q)] with y hy; simpa [Θ] using hy
    rw [heq.fderiv_eq]; simp
  have hd_HH : ∀ {x} (_ : x ∈ U) (i j : Fin n) (c : E₂),
      fderiv ℂ (fun y ↦ Ω y (H x i) (H x j)) x c = 0 := by
    intro x hx i j c
    let f : Fin n → E₂ → E₁ := fun m y ↦ A x (Pi.single m 1) - A y (Pi.single m 1)
    have hfd : ∀ m, DifferentiableAt ℂ (f m) x := fun m ↦
      (differentiableAt_const _).fun_sub (differentiableAt_endo_fin (hA_diff _ hx) _)
    have heq : (fun y ↦ Ω y (H x i) (H x j)) =ᶠ[𝓝 x] fun y ↦ ω (f i y) (f j y) := by
      filter_upwards [hOmegaEq hx (H x i) (H x j)] with y hy; simpa [H, f] using hy
    rw [heq.fderiv_eq,
      fderiv_bilin_apply_coordinate_connection (g := fun _ ↦ ω) (fun _ _ ↦ differentiableAt_const _)
        (hfd i) (hfd j) c,
      show f i x = 0 from sub_self _, show f j x = 0 from sub_self _]
    simp
  have hd_HTheta : ∀ {x} (_ : x ∈ U) (i p : Fin n) (c : E₂),
      fderiv ℂ (fun y ↦ Ω y (H x i) (Θ p)) x c =
        -fderiv ℂ (fun y ↦ ω (A y (Pi.single i 1)) (Pi.single p 1)) x c := by
    intro x hx i p c
    have heq : (fun y ↦ Ω y (H x i) (Θ p)) =ᶠ[𝓝 x]
        fun y ↦ ω (A x (Pi.single i 1)) (Pi.single p 1) - ω (A y (Pi.single i 1)) (Pi.single p 1) :=
      by filter_upwards [hOmegaEq hx (H x i) (Θ p)] with y hy; simpa [H, Θ, map_sub] using hy
    have hd_w : DifferentiableAt ℂ (fun y ↦ ω (A y (Pi.single i 1)) (Pi.single p 1)) x :=
      differentiableAt_bilin_apply (g := fun _ ↦ ω) (fun _ _ ↦ differentiableAt_const _)
        (differentiableAt_endo_fin (hA_diff _ hx) _) (differentiableAt_const _)
    rw [heq.fderiv_eq, fderiv_fun_sub (differentiableAt_const _) hd_w, fderiv_const_apply]
    simp
  have hd_ThetaH : ∀ {x} (_ : x ∈ U) (p i : Fin n) (c : E₂),
      fderiv ℂ (fun y ↦ Ω y (Θ p) (H x i)) x c =
        fderiv ℂ (fun y ↦ ω (A y (Pi.single i 1)) (Pi.single p 1)) x c := by
    intro x hx p i c
    have heq : (fun y ↦ Ω y (Θ p) (H x i)) =ᶠ[𝓝 x] fun y ↦ -Ω y (H x i) (Θ p) := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact ((hOmegaAlt y hy).neg_eq _ _).symm
    rw [heq.fderiv_eq, fderiv_fun_neg, neg_apply, hd_HTheta hx i p c, neg_neg]
  have hSymp_iff : ∀ {x} (_ : x ∈ U) (i p q : Fin n),
      coordExteriorDeriv Ω x (H x i) (Θ p) (Θ q) = 0 ↔
        partialThetaDeriv (fun y ↦ ω (A y (Pi.single i 1)) (Pi.single p 1)) q x =
          partialThetaDeriv (fun y ↦ ω (A y (Pi.single i 1)) (Pi.single q 1)) p x := by
    intro x hx i p q
    rw [coordExteriorDeriv_apply, hd_Theta hx p q (H x i), hd_ThetaH hx q i (Θ p),
      hd_HTheta hx i p (Θ q), zero_add]
    simp only [Θ, ← partialThetaDeriv_def]
    rw [add_neg_eq_zero, eq_comm]
  have hFlat_eq : ∀ {x} (_ : x ∈ U) (i j p : Fin n),
      coordExteriorDeriv Ω x (H x i) (H x j) (Θ p) =
        -ω (coordLieBracket (nuPencilLift A 0 i) (nuPencilLift A 0 j) x).2 (Pi.single p 1) := by
    intro x hx i j p
    rw [coordExteriorDeriv_apply, hd_HTheta hx j p (H x i), hd_ThetaH hx p i (H x j),
      hd_HH hx i j (Θ p), add_zero]
    have hfd_w : ∀ m (v : E₂),
        fderiv ℂ (fun y ↦ ω (A y (Pi.single m 1)) (Pi.single p 1)) x v =
          ∑ k : Fin n, fderiv ℂ (fun y ↦ A y (Pi.single m 1) k) x v * ωM k p := fun m v ↦ by
      rw [show (fun y ↦ ω (A y (Pi.single m 1)) (Pi.single p 1)) =
          fun y ↦ ∑ k : Fin n, A y (Pi.single m 1) k * ωM k p from
          funext fun y ↦ matrix_omega_single (A y (Pi.single m 1)) p,
        (HasFDerivAt.fun_sum (u := Finset.univ)
          fun k _ ↦ (hA_diff _ hx m k).hasFDerivAt.mul_const (ωM k p)).fderiv]; simp [mul_comm]
    have hHi : nuPencilLift A 0 i x = H x i := by simp [H, nuPencilLift_apply]
    have hHj : nuPencilLift A 0 j x = H x j := by simp [H, nuPencilLift_apply]
    have hbr : ω (coordLieBracket (nuPencilLift A 0 i) (nuPencilLift A 0 j) x).2 (Pi.single p 1) =
        fderiv ℂ (fun y ↦ ω (A y (Pi.single j 1)) (Pi.single p 1)) x (H x i) -
          fderiv ℂ (fun y ↦ ω (A y (Pi.single i 1)) (Pi.single p 1)) x (H x j) := by
      simp only [coordLieBracket_apply, Prod.snd_sub, map_sub]
      rw [show (fderiv ℂ (nuPencilLift A 0 j) x (nuPencilLift A 0 i x)).2 =
          fun k ↦ fderiv ℂ (fun y ↦ A y (Pi.single j 1) k) x (H x i) from funext fun k ↦ by
            rw [hHi]; exact fderiv_nuPencilLift_snd (hA_diff _ hx) 0 j _ k,
        show (fderiv ℂ (nuPencilLift A 0 i) x (nuPencilLift A 0 j x)).2 =
          fun k ↦ fderiv ℂ (fun y ↦ A y (Pi.single i 1) k) x (H x j) from funext fun k ↦ by
            rw [hHj]; exact fderiv_nuPencilLift_snd (hA_diff _ hx) 0 i _ k,
        hfd_w j (H x i), hfd_w i (H x j)]
      dsimp only [ω]
      rw [LinearMap.sub_apply, matrix_omega_single, matrix_omega_single]
    rw [hbr]; ring
  constructor
  · intro hClosed
    have hClosed' := (isClosedCoordTwoForm_iff Ω U).mp hClosed
    have hSymp0 : IsSymplecticNuPencil ωM A 0 U := by
      rw [isSymplecticNuPencil_iff]; intro x hx i p q
      simpa only [zero_smul, zero_add] using (hSymp_iff hx i p q).mp ((hClosed' x hx).2.2 _ _ _)
    refine ⟨fun ε ↦ (isSymplecticNuPencil_iff_base ωM A ε U).mpr hSymp0, fun ε x hx i j ↦ ?_⟩
    rw [nuPencil_bracket_eq_base_of_symm (hA_diff x hx)
      (partialThetaDeriv_nuPencil_symm_of_symplectic hωη hω hη hU hA_diff hA_symm hSymp0 hx) ε i j]
    ext k
    · simp only [coordLieBracket_apply, Prod.fst_sub, Pi.sub_apply, Prod.fst_zero, Pi.zero_apply]
      rw [fderiv_nuPencilLift_fst (hA_diff x hx), fderiv_nuPencilLift_fst (hA_diff x hx),
        Pi.zero_apply, sub_self]
    · suffices h2 : (coordLieBracket (nuPencilLift A 0 i) (nuPencilLift A 0 j) x).2 = 0 by
        rw [h2]; rfl
      refine hNondeg.1 _ fun w ↦ ?_
      rw [pi_eq_sum_single w, map_sum]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have h0 := (hClosed' x hx).2.2 (H x i) (H x j) (Θ p)
      rw [hFlat_eq hx i j p, neg_eq_zero] at h0; rw [h0, mul_zero]
  · rintro ⟨hSympAll, hFlat⟩
    rw [isClosedCoordTwoForm_iff]
    intro x hx
    refine ⟨hOmegaAlt x hx, fun a b ↦ hOmegaDiff hx a b, ?_⟩
    have hSymp0 : IsSymplecticNuPencil ωM A 0 U :=
      (isSymplecticNuPencil_iff_base ωM A 0 U).mp (hSympAll 0)
    refine coordExteriorDeriv_eq_zero_of_split_basis hU hOmegaAlt hx (hOmegaDiff hx) (H x) Θ
      (fun z ↦ ⟨z.1, fun p ↦ z.2 p - A x z.1 p, by
        simpa [H, Θ, splitVertical_apply] using split_basis_span (A x) 0 z⟩)
      (fun i j p ↦ by rw [coordExteriorDeriv_apply, hd_Theta hx, hd_Theta hx, hd_Theta hx]; ring)
      (fun i j p ↦ (hSymp_iff hx i j p).mpr
        (by simpa only [zero_smul, zero_add] using
          (isSymplecticNuPencil_iff ωM A 0 U).mp hSymp0 x hx i j p))
      (fun i j p ↦ by rw [hFlat_eq hx i j p, hFlat 0 x hx i j]; simp)
      (fun i j p ↦ by rw [coordExteriorDeriv_apply, hd_HH hx, hd_HH hx, hd_HH hx]; ring)

end SplitForms

section TwistorNijenhuis

variable {n : ℕ}
local notation "E₁" => Fin n → ℂ
local notation "E₂" => (Fin n → ℂ) × (Fin n → ℂ)

private lemma nijenhuis_zero_of_split_generators {T : E₂ → Module.End ℂ E₂} {x : E₂}
    (hT : ∀ v : E₂, DifferentiableAt ℂ (fun y ↦ T y v) x) (G₁ G₂ : Fin n → E₂)
    (hSpan : ∀ u : E₂, ∃ c₁ c₂ : Fin n → ℂ, u = ∑ i, c₁ i • G₁ i + ∑ p, c₂ p • G₂ p)
    (h11 : ∀ i j, nijenhuis T x (G₁ i) (G₁ j) = 0)
    (h12 : ∀ i p, nijenhuis T x (G₁ i) (G₂ p) = 0)
    (h22 : ∀ p q, nijenhuis T x (G₂ p) (G₂ q) = 0) (u v : E₂) : nijenhuis T x u v = 0 := by
  have hG : ∀ (A : Fin n → E₂), (∀ i j, nijenhuis T x (A i) (G₁ j) = 0) →
      (∀ i p, nijenhuis T x (A i) (G₂ p) = 0) → ∀ (i : Fin n) (w : E₂),
      nijenhuis T x (A i) w = 0 := fun A hA1 hA2 i w ↦ by
    obtain ⟨d₁, d₂, rfl⟩ := hSpan w
    rw [nijenhuis_add_right hT,
      sum_linear (fun m ↦ nijenhuis T x (A i) m) (by simp [nijenhuis_apply])
        (fun _ _ ↦ nijenhuis_add_right hT _ _ _),
      sum_linear (fun m ↦ nijenhuis T x (A i) m) (by simp [nijenhuis_apply])
        (fun _ _ ↦ nijenhuis_add_right hT _ _ _)]
    simp only [nijenhuis_smul_right hT, hA1, hA2, smul_zero, Finset.sum_const_zero, add_zero]
  have hG1 := hG G₁ h11 h12
  have hG2 := hG G₂ (fun p i ↦ by rw [nijenhuis_swap, h12 i p, neg_zero]) h22
  obtain ⟨c₁, c₂, rfl⟩ := hSpan u
  rw [nijenhuis_add_left hT,
    sum_linear (fun m ↦ nijenhuis T x m v) (by simp [nijenhuis_apply])
      (fun _ _ ↦ nijenhuis_add_left hT _ _ _),
    sum_linear (fun m ↦ nijenhuis T x m v) (by simp [nijenhuis_apply])
      (fun _ _ ↦ nijenhuis_add_left hT _ _ _)]
  simp only [nijenhuis_smul_left hT, hG1, hG2, smul_zero, Finset.sum_const_zero, add_zero]

private lemma coordLieBracket_eq_lieBracket (X Y : E₂ → E₂) (x : E₂) :
    coordLieBracket X Y x = VectorField.lieBracket ℂ X Y x := by
  rw [coordLieBracket_apply]; rfl

private lemma twistorPencilDown_differentiable {U : Set E₂} {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (c : ℂ) {x : E₂} (hx : x ∈ U) (v : E₂) :
    DifferentiableAt ℂ (fun y ↦ (splitHypercomplex (A y)).twistorPencilDown c v) x := by
  obtain ⟨hI, hJ, hK⟩ := differentiableAt_splitHypercomplex_IJK hA_diff hx
  simp_rw [LinearComplexHypercomplex.twistorPencilDown_apply]
  exact (hI v).add (((hJ v).sub ((hK v).const_smul Complex.I)).const_smul (c * Complex.I))

private lemma twistorPencilUp_differentiable {U : Set E₂} {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (d : ℂ) {x : E₂} (hx : x ∈ U) (v : E₂) :
    DifferentiableAt ℂ (fun y ↦ (splitHypercomplex (A y)).twistorPencilUp d v) x := by
  obtain ⟨hI, hJ, hK⟩ := differentiableAt_splitHypercomplex_IJK hA_diff hx
  simp_rw [LinearComplexHypercomplex.twistorPencilUp_apply]
  exact (hI v).add (((hJ v).add ((hK v).const_smul Complex.I)).const_smul (d * Complex.I))

private lemma twistorPencilDown_nuPencilLift_eig (A : E₂ → (E₁ →ₗ[ℂ] E₁)) (c : ℂ) (i : Fin n)
    (y : E₂) :
    (splitHypercomplex (A y)).twistorPencilDown c (nuPencilLift A c i y) =
      (-Complex.I) • nuPencilLift A c i y := by
  have hJK : (splitHypercomplex (A y)).structJ (nuPencilLift A c i y) -
      Complex.I • (splitHypercomplex (A y)).structK (nuPencilLift A c i y) =
      ((0 : E₁), (-2 : ℂ) • (Pi.single i (1 : ℂ) : E₁)) := by
    simp only [nuPencilLift_apply, splitHypercomplex_structJ_apply,
      splitHypercomplex_structK_apply, add_sub_cancel_right, map_smul]
    ext r
    · simp only [Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]; ring_nf; simp [Complex.I_sq]
    · simp only [Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]; ring
  rw [LinearComplexHypercomplex.twistorPencilDown_apply, hJK]
  ext r
  · simp [nuPencilLift_apply, splitHypercomplex_structI_apply]
  · simp only [nuPencilLift_apply, splitHypercomplex_structI_apply, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma twistorPencilUp_nuPencilLift_eig (A : E₂ → (E₁ →ₗ[ℂ] E₁)) (i : Fin n) (y : E₂) :
    (splitHypercomplex (A y)).twistorPencilUp 1 (nuPencilLift A 1 i y) =
      Complex.I • nuPencilLift A 1 i y := by
  have hJK : (splitHypercomplex (A y)).structJ (nuPencilLift A 1 i y) +
      Complex.I • (splitHypercomplex (A y)).structK (nuPencilLift A 1 i y) =
      ((2 : ℂ) • (Pi.single i (1 : ℂ) : E₁), (2 : ℂ) • A y (Pi.single i 1)) := by
    simp only [nuPencilLift_apply, splitHypercomplex_structJ_apply,
      splitHypercomplex_structK_apply, one_smul, add_sub_cancel_right]
    ext r
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring_nf; simp [Complex.I_sq]; ring
  rw [LinearComplexHypercomplex.twistorPencilUp_apply, hJK]
  ext r
  · simp only [nuPencilLift_apply, splitHypercomplex_structI_apply, one_smul, Prod.fst_add,
      Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [nuPencilLift_apply, splitHypercomplex_structI_apply, one_smul, Prod.snd_add,
      Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma nijenhuis_twistorPencilDown_iff {U : Set E₂} {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (c : ℂ) :
    (∀ x ∈ U, ∀ u v : E₂,
        nijenhuis (fun y ↦ (splitHypercomplex (A y)).twistorPencilDown c) x u v = 0) ↔
      (∀ x ∈ U, ∀ i j : Fin n, coordLieBracket (nuPencilLift A c i) (nuPencilLift A c j) x = 0) :=
  by
  let T : E₂ → Module.End ℂ E₂ := fun y ↦ (splitHypercomplex (A y)).twistorPencilDown c
  let Vgen : Fin n → E₂ := fun p ↦ splitVertical E₁ (Pi.single p 1)
  have hV_eig : ∀ y p, T y (Vgen p) = Complex.I • Vgen p := fun y p ↦ by
    rw [← Module.End.mem_eigenspace_iff,
      (splitHypercomplex (A y)).eigenspace_twistorPencilDown_I c, splitHypercomplex_eigenspace_I]
    exact ⟨Pi.single p 1, rfl⟩
  have hSq : ∀ x u, T x (T x u) = -u := fun x u ↦ by
    simpa [T, sq, mul_apply_eq_comp] using
      congrFun (congrArg DFunLike.coe ((splitHypercomplex (A x)).sq_twistorPencilDown c)) u
  have hN_main : ∀ {x} (_ : x ∈ U) (i j : Fin n),
      nijenhuis T x (nuPencilLift A c i x) (nuPencilLift A c j x) =
        (-4 : ℂ) • coordLieBracket (nuPencilLift A c i) (nuPencilLift A c j) x := by
    intro x hx i j
    have hbr1 : (coordLieBracket (nuPencilLift A c i) (nuPencilLift A c j) x).1 = 0 := by
      simp only [coordLieBracket_apply, Prod.fst_sub]
      rw [fderiv_nuPencilLift_fst (hA_diff x hx), fderiv_nuPencilLift_fst (hA_diff x hx), sub_self]
    have hbr_mem : coordLieBracket (nuPencilLift A c i) (nuPencilLift A c j) x ∈
        Module.End.eigenspace (T x) Complex.I := by
      rw [(splitHypercomplex (A x)).eigenspace_twistorPencilDown_I c,
        splitHypercomplex_eigenspace_I]
      exact ⟨(coordLieBracket (nuPencilLift A c i) (nuPencilLift A c j) x).2, by
        rw [splitVertical_apply]; exact Prod.ext hbr1.symm rfl⟩
    have hTbr : T x (coordLieBracket (nuPencilLift A c i) (nuPencilLift A c j) x) =
        Complex.I • coordLieBracket (nuPencilLift A c i) (nuPencilLift A c j) x :=
      Module.End.mem_eigenspace_iff.mp hbr_mem
    have hN := nijenhuis_of_eigenfields (twistorPencilDown_differentiable hA_diff c hx)
      (differentiableAt_nuPencilLift (hA_diff x hx) c i)
      (differentiableAt_nuPencilLift (hA_diff x hx) c j)
      (Filter.Eventually.of_forall fun y ↦ twistorPencilDown_nuPencilLift_eig A c i y)
      (Filter.Eventually.of_forall fun y ↦ twistorPencilDown_nuPencilLift_eig A c j y) (hSq x _)
    rw [hN, ← coordLieBracket_eq_lieBracket, hTbr, smul_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [show (-Complex.I * -Complex.I - 1 : ℂ) = -2 by linear_combination hI2,
      show (-Complex.I + -Complex.I) * Complex.I = (2 : ℂ) by linear_combination -2 * hI2]
    module
  constructor
  · intro hN x hx i j
    have h0 := hN x hx (nuPencilLift A c i x) (nuPencilLift A c j x)
    rw [hN_main hx i j] at h0; exact (smul_eq_zero.mp h0).resolve_left (by norm_num)
  · intro hFlat x hx u v
    refine nijenhuis_zero_of_split_generators (twistorPencilDown_differentiable hA_diff c hx)
      (fun m ↦ nuPencilLift A c m x) Vgen
      (fun w ↦ ⟨w.1, fun p ↦ w.2 p - c * w.1 p - A x w.1 p, by
        simpa [nuPencilLift_apply, Vgen] using split_basis_span (A x) c w⟩)
      (fun i j ↦ by rw [hN_main hx i j, hFlat x hx i j, smul_zero])
      (fun i p ↦ by
        rw [nijenhuis_of_eigenfields (twistorPencilDown_differentiable hA_diff c hx)
          (differentiableAt_nuPencilLift (hA_diff x hx) c i) (differentiableAt_const _)
          (Filter.Eventually.of_forall fun y ↦ twistorPencilDown_nuPencilLift_eig A c i y)
          (Filter.Eventually.of_forall fun y ↦ hV_eig y p) (hSq x _)]
        simp only [neg_mul, Complex.I_mul_I, neg_neg, sub_self, zero_smul,
          neg_add_cancel, sub_self])
      (fun p q ↦ by
        have hbr0 : VectorField.lieBracket ℂ (fun _ ↦ Vgen p) (fun _ ↦ Vgen q) x = 0 := by
          change fderiv ℂ (fun _ ↦ Vgen q) x _ - fderiv ℂ (fun _ ↦ Vgen p) x _ = 0; simp
        rw [nijenhuis_of_eigenfields (twistorPencilDown_differentiable hA_diff c hx)
          (differentiableAt_const _) (differentiableAt_const _)
          (Filter.Eventually.of_forall fun y ↦ hV_eig y p)
          (Filter.Eventually.of_forall fun y ↦ hV_eig y q) (hSq x _), hbr0]; simp) u v

private lemma nijenhuis_twistorPencilUp_one_eq_zero {U : Set E₂} {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (hFlat : ∀ ε : ℂ, ∀ x ∈ U, ∀ i j : Fin n,
      coordLieBracket (nuPencilLift A ε i) (nuPencilLift A ε j) x = 0)
    {x : E₂} (hx : x ∈ U) (u v : E₂) :
    nijenhuis (fun y ↦ (splitHypercomplex (A y)).twistorPencilUp 1) x u v = 0 := by
  let T : E₂ → Module.End ℂ E₂ := fun y ↦ (splitHypercomplex (A y)).twistorPencilUp 1
  have h0_eig : ∀ y i, T y (nuPencilLift A 0 i y) = (-Complex.I) • nuPencilLift A 0 i y :=
    fun y i ↦ by
      rw [← Module.End.mem_eigenspace_iff,
        (splitHypercomplex (A y)).eigenspace_twistorPencilUp_neg_I 1,
        splitHypercomplex_eigenspace_neg_I, nuPencilLift_zero_eq_splitHorizontal]
      exact ⟨Pi.single i 1, rfl⟩
  have hSpan : ∀ w : E₂, ∃ c₁ c₂ : Fin n → ℂ,
      w = ∑ p, c₁ p • nuPencilLift A 1 p x + ∑ i, c₂ i • nuPencilLift A 0 i x := fun w ↦ by
    refine ⟨fun p ↦ w.2 p - A x w.1 p, fun i ↦ w.1 i - (w.2 i - A x w.1 i), ?_⟩
    have hAx : A x w.1 = ∑ i, w.1 i • A x (Pi.single i 1) := by
      have hw : w.1 = ∑ i, w.1 i • (Pi.single i (1 : ℂ) : E₁) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw, map_sum]
      simp [map_smul]
    ext r
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
        nuPencilLift_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
        nuPencilLift_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply, one_smul, zero_smul,
        zero_add, mul_ite, mul_one, mul_zero, mul_add, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hAxr : A x w.1 r = ∑ i, w.1 i * A x (Pi.single i 1) r := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hAx r
      have hS : ∑ i, (w.2 i - A x w.1 i) * A x (Pi.single i 1) r +
          ∑ i, (w.1 i - (w.2 i - A x w.1 i)) * A x (Pi.single i 1) r = A x w.1 r := by
        rw [← Finset.sum_add_distrib, hAxr]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linear_combination -hS
  have hSq : ∀ z, T x (T x z) = -z := fun z ↦ by
    simpa [T, sq, mul_apply_eq_comp] using
      congrFun (congrArg DFunLike.coe ((splitHypercomplex (A x)).sq_twistorPencilUp 1)) z
  refine nijenhuis_zero_of_split_generators (twistorPencilUp_differentiable hA_diff 1 hx)
    (fun p ↦ nuPencilLift A 1 p x) (fun i ↦ nuPencilLift A 0 i x) hSpan
    (fun p q ↦ by
      rw [nijenhuis_of_eigenfields (twistorPencilUp_differentiable hA_diff 1 hx)
        (differentiableAt_nuPencilLift (hA_diff x hx) 1 p)
        (differentiableAt_nuPencilLift (hA_diff x hx) 1 q)
        (Filter.Eventually.of_forall fun y ↦ twistorPencilUp_nuPencilLift_eig A p y)
        (Filter.Eventually.of_forall fun y ↦ twistorPencilUp_nuPencilLift_eig A q y) (hSq _),
        ← coordLieBracket_eq_lieBracket, hFlat 1 x hx p q]; simp)
    (fun p i ↦ by
      rw [nijenhuis_of_eigenfields (twistorPencilUp_differentiable hA_diff 1 hx)
        (differentiableAt_nuPencilLift (hA_diff x hx) 1 p)
        (differentiableAt_nuPencilLift (hA_diff x hx) 0 i)
        (Filter.Eventually.of_forall fun y ↦ twistorPencilUp_nuPencilLift_eig A p y)
        (Filter.Eventually.of_forall fun y ↦ h0_eig y i) (hSq _)]
      simp only [mul_neg, Complex.I_mul_I, neg_neg, sub_self, zero_smul, add_neg_cancel, sub_self])
    (fun i j ↦ by
      rw [nijenhuis_of_eigenfields (twistorPencilUp_differentiable hA_diff 1 hx)
        (differentiableAt_nuPencilLift (hA_diff x hx) 0 i)
        (differentiableAt_nuPencilLift (hA_diff x hx) 0 j)
        (Filter.Eventually.of_forall fun y ↦ h0_eig y i)
        (Filter.Eventually.of_forall fun y ↦ h0_eig y j) (hSq _),
        ← coordLieBracket_eq_lieBracket, hFlat 0 x hx i j]; simp) u v

end TwistorNijenhuis

end ComplexHyperkahlerSplit

section ComplexHyperkahlerDef

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A complex hyperkähler structure `(H, g, Γ)` on an open set `U`. -/
structure IsComplexHyperkahlerOn (H : V → LinearComplexHypercomplex V)
    (g : V → LinearMap.BilinForm ℂ V) (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (U : Set V) : Prop where
  hyperhermitian : ∀ x ∈ U, IsComplexHyperhermitian (H x) (g x)
  torsionFree : IsTorsionFreeCoordConn Γ U
  metricCompatible : IsMetricCompatibleCoordConn g Γ U
  parallelI : IsParallelEndo Γ (fun y ↦ (H y).structI) U
  parallelJ : IsParallelEndo Γ (fun y ↦ (H y).structJ) U
  parallelK : IsParallelEndo Γ (fun y ↦ (H y).structK) U

/-- Defining equivalence for `IsComplexHyperkahlerOn`. -/
theorem isComplexHyperkahlerOn_iff (H : V → LinearComplexHypercomplex V)
    (g : V → LinearMap.BilinForm ℂ V) (Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V) (U : Set V) :
    IsComplexHyperkahlerOn H g Γ U ↔
      (∀ x ∈ U, IsComplexHyperhermitian (H x) (g x)) ∧
        IsTorsionFreeCoordConn Γ U ∧ IsMetricCompatibleCoordConn g Γ U ∧
        IsParallelEndo Γ (fun y ↦ (H y).structI) U ∧
        IsParallelEndo Γ (fun y ↦ (H y).structJ) U ∧
        IsParallelEndo Γ (fun y ↦ (H y).structK) U :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Parallelism of `twistorPencilDown c` for any complex hyperkähler structure. -/
theorem IsComplexHyperkahlerOn.parallel_twistorPencilDown {H : V → LinearComplexHypercomplex V}
    {g : V → LinearMap.BilinForm ℂ V} {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V}
    (hCH : IsComplexHyperkahlerOn H g Γ U) (c : ℂ) :
    IsParallelEndo Γ (fun y ↦ (H y).twistorPencilDown c) U := by
  rw [show (fun y ↦ (H y).twistorPencilDown c) =
      fun y ↦ (H y).structI + (c * Complex.I) • ((H y).structJ + (-Complex.I) • (H y).structK) from
    funext fun y ↦ LinearMap.ext fun v ↦ by
      simp [LinearComplexHypercomplex.twistorPencilDown_apply, sub_eq_add_neg]]
  exact hCH.parallelI.add ((hCH.parallelJ.add (hCH.parallelK.smul (-Complex.I))).smul _)

/-- Parallelism of `twistorPencilUp d` for any complex hyperkähler structure. -/
theorem IsComplexHyperkahlerOn.parallel_twistorPencilUp {H : V → LinearComplexHypercomplex V}
    {g : V → LinearMap.BilinForm ℂ V} {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V}
    (hCH : IsComplexHyperkahlerOn H g Γ U) (d : ℂ) :
    IsParallelEndo Γ (fun y ↦ (H y).twistorPencilUp d) U := by
  rw [show (fun y ↦ (H y).twistorPencilUp d) =
      fun y ↦ (H y).structI + (d * Complex.I) • ((H y).structJ + Complex.I • (H y).structK) from
    funext fun y ↦ LinearMap.ext fun v ↦ by simp [LinearComplexHypercomplex.twistorPencilUp_apply]]
  exact hCH.parallelI.add ((hCH.parallelJ.add (hCH.parallelK.smul Complex.I)).smul _)

private lemma twistorPencilDown_sq_apply (H : LinearComplexHypercomplex V) (c : ℂ) (v : V) :
    H.twistorPencilDown c (H.twistorPencilDown c v) = -v := by
  simpa [sq, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe (H.sq_twistorPencilDown c)) v

private lemma twistorPencilUp_sq_apply (H : LinearComplexHypercomplex V) (d : ℂ) (v : V) :
    H.twistorPencilUp d (H.twistorPencilUp d v) = -v := by
  simpa [sq, mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe (H.sq_twistorPencilUp d)) v

private lemma preserves_twistorPencilDown {H : LinearComplexHypercomplex V}
    {g : LinearMap.BilinForm ℂ V} (hH : IsComplexHyperhermitian H g) (c : ℂ) (u v : V) :
    g (H.twistorPencilDown c u) (H.twistorPencilDown c v) = g u v := by
  have hskew : ∀ a b, g (H.twistorPencilDown c a) b = -g a (H.twistorPencilDown c b) := fun a b ↦ by
    simp only [LinearComplexHypercomplex.twistorPencilDown_apply, map_add, map_smul, map_sub,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      hH.apply_I_left, hH.apply_J_left, hH.apply_K_left]; ring
  rw [hskew u _, twistorPencilDown_sq_apply H c v, map_neg, neg_neg]

private lemma preserves_twistorPencilUp {H : LinearComplexHypercomplex V}
    {g : LinearMap.BilinForm ℂ V} (hH : IsComplexHyperhermitian H g) (d : ℂ) (u v : V) :
    g (H.twistorPencilUp d u) (H.twistorPencilUp d v) = g u v := by
  have hskew : ∀ a b, g (H.twistorPencilUp d a) b = -g a (H.twistorPencilUp d b) := fun a b ↦ by
    simp only [LinearComplexHypercomplex.twistorPencilUp_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hH.apply_I_left, hH.apply_J_left, hH.apply_K_left]; ring
  rw [hskew u _, twistorPencilUp_sq_apply H d v, map_neg, neg_neg]

section FiniteDimCHK

variable [FiniteDimensional ℂ V]

private lemma isClosedCoordTwoForm_compLeft_of_parallel {H : V → LinearComplexHypercomplex V}
    {g : V → LinearMap.BilinForm ℂ V} {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V} (hU : IsOpen U)
    (hCH : IsComplexHyperkahlerOn H g Γ U) {T : V → Module.End ℂ V} (hPar : IsParallelEndo Γ T U)
    (hSq : ∀ y, ∀ v, T y (T y v) = -v)
    (hPres : ∀ y ∈ U, ∀ u v, g y (T y u) (T y v) = g y u v) :
    IsClosedCoordTwoForm (fun y ↦ (g y).compLeft (T y)) U :=
  ((isParallelEndo_leviCivita_iff hU (fun y hy ↦ (hCH.hyperhermitian y hy).isSymm)
    (fun y hy ↦ (hCH.hyperhermitian y hy).nondegenerate) hCH.torsionFree hCH.metricCompatible
    (fun y hy ↦ ((isParallelEndo_iff Γ T U).mp hPar y hy).1)
    (fun y _ ↦ hSq y) hPres).mp hPar).1

/-- Closedness of `formI` on an open set `U` for any complex hyperkähler structure. -/
theorem IsComplexHyperkahlerOn.isClosedCoordTwoForm_formI {H : V → LinearComplexHypercomplex V}
    {g : V → LinearMap.BilinForm ℂ V} {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V} (hU : IsOpen U)
    (hCH : IsComplexHyperkahlerOn H g Γ U) :
    IsClosedCoordTwoForm (fun y ↦ (H y).formI (g y)) U := by
  rw [show (fun y ↦ (H y).formI (g y)) = fun y ↦ (g y).compLeft (H y).structI from
    funext fun y ↦ LinearMap.BilinForm.ext fun u v ↦ LinearComplexHypercomplex.formI_apply _ _ _ _]
  exact isClosedCoordTwoForm_compLeft_of_parallel hU hCH hCH.parallelI
    (fun y ↦ (H y).structI_apply_structI) (fun y hy ↦ (hCH.hyperhermitian y hy).preserves_I)

/-- Closedness of `formPlus` on an open set `U` for any complex hyperkähler structure. -/
theorem IsComplexHyperkahlerOn.isClosedCoordTwoForm_formPlus {H : V → LinearComplexHypercomplex V}
    {g : V → LinearMap.BilinForm ℂ V} {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V} (hU : IsOpen U)
    (hCH : IsComplexHyperkahlerOn H g Γ U) :
    IsClosedCoordTwoForm (fun y ↦ (H y).formPlus (g y)) U := by
  have hClosed := isClosedCoordTwoForm_compLeft_of_parallel hU hCH (hCH.parallel_twistorPencilUp 1)
    (fun y ↦ twistorPencilUp_sq_apply (H y) 1)
    (fun y hy ↦ preserves_twistorPencilUp (hCH.hyperhermitian y hy) 1)
  rw [show (fun y ↦ (g y).compLeft ((H y).twistorPencilUp 1)) =
      fun y ↦ (H y).formI (g y) + Complex.I • (H y).formPlus (g y) from
    funext fun y ↦ by rw [(H y).compLeft_twistorPencilUp (g y) 1, one_mul]] at hClosed
  exact (isClosedCoordTwoForm_add_smul_iff (hCH.isClosedCoordTwoForm_formI hU)
    Complex.I_ne_zero).mp hClosed

/-- Closedness of `formMinus` on an open set `U` for any complex hyperkähler structure. -/
theorem IsComplexHyperkahlerOn.isClosedCoordTwoForm_formMinus {H : V → LinearComplexHypercomplex V}
    {g : V → LinearMap.BilinForm ℂ V} {Γ : V → V →ₗ[ℂ] V →ₗ[ℂ] V} {U : Set V} (hU : IsOpen U)
    (hCH : IsComplexHyperkahlerOn H g Γ U) :
    IsClosedCoordTwoForm (fun y ↦ (H y).formMinus (g y)) U := by
  have hClosed :=
    isClosedCoordTwoForm_compLeft_of_parallel hU hCH (hCH.parallel_twistorPencilDown 1)
      (fun y ↦ twistorPencilDown_sq_apply (H y) 1)
      (fun y hy ↦ preserves_twistorPencilDown (hCH.hyperhermitian y hy) 1)
  rw [show (fun y ↦ (g y).compLeft ((H y).twistorPencilDown 1)) =
      fun y ↦ (H y).formI (g y) + Complex.I • (H y).formMinus (g y) from
    funext fun y ↦ by rw [(H y).compLeft_twistorPencilDown (g y) 1, one_mul]] at hClosed
  exact (isClosedCoordTwoForm_add_smul_iff (hCH.isClosedCoordTwoForm_formI hU)
    Complex.I_ne_zero).mp hClosed

end FiniteDimCHK

end ComplexHyperkahlerDef

section ComplexHyperkahlerEquiv

variable {n : ℕ}
local notation "E₁" => Fin n → ℂ
local notation "E₂" => (Fin n → ℂ) × (Fin n → ℂ)

/-- **Split-bundle complex hyperkähler equivalence**:
`(splitHypercomplex ∘ A, splitMetric ω ∘ A, Γ)` is complex hyperkähler on `U` iff `Γ` is
torsion-free and metric-compatible and `nuPencilLift A ε` is symplectic and flat for all
`ε : ℂ`. -/
theorem isComplexHyperkahlerOn_splitHypercomplex_iff {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {U : Set E₂} (hU : IsOpen U) {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (hA_symm : ∀ x ∈ U, ∀ w₁ w₂ : E₁,
      Matrix.toLinearMap₂' ℂ ωM (A x w₁) w₂ = Matrix.toLinearMap₂' ℂ ωM (A x w₂) w₁)
    (Γ : E₂ → E₂ →ₗ[ℂ] E₂ →ₗ[ℂ] E₂) :
    IsComplexHyperkahlerOn (fun y ↦ splitHypercomplex (A y))
        (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ ωM) (A y)) Γ U ↔
      IsTorsionFreeCoordConn Γ U ∧
        IsMetricCompatibleCoordConn (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ ωM) (A y)) Γ U ∧
        (∀ ε : ℂ, IsSymplecticNuPencil ωM A ε U) ∧
        (∀ ε : ℂ, ∀ x ∈ U, ∀ i j : Fin n,
          coordLieBracket (nuPencilLift A ε i) (nuPencilLift A ε j) x = 0) := by
  let ω := (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ E₁)
  let H := fun y ↦ splitHypercomplex (A y)
  let g := fun y ↦ splitMetric ω (A y)
  have hAlt : ω.IsAlt := toLinearMap₂'_isAlt_of_transpose_neg hω
  have hHerm : ∀ y ∈ U, IsComplexHyperhermitian (H y) (g y) := fun y hy ↦
    splitHypercomplex_isComplexHyperhermitian hAlt
      (toLinearMap₂'_nondegenerate_of_mul_eq_one hω hωη) (hA_symm y hy)
  constructor
  · intro hCH
    obtain ⟨hSymp, hFlat⟩ := (isClosedCoordTwoForm_formPlus_iff hωη hω hη hU hA_diff hA_symm).mp
      (hCH.isClosedCoordTwoForm_formPlus hU)
    exact ⟨hCH.torsionFree, hCH.metricCompatible, hSymp, hFlat⟩
  · rintro ⟨hTF, hMC, hSymp, hFlat⟩
    have hParDown : ∀ c : ℂ, IsParallelEndo Γ (fun y ↦ (H y).twistorPencilDown c) U := fun c ↦ by
      refine (isParallelEndo_leviCivita_iff hU (fun y hy ↦ (hHerm y hy).isSymm)
        (fun y hy ↦ (hHerm y hy).nondegenerate) hTF hMC
        (fun y hy ↦ twistorPencilDown_differentiable hA_diff c hy)
        (fun y _ ↦ twistorPencilDown_sq_apply (H y) c)
        (fun y hy ↦ preserves_twistorPencilDown (hHerm y hy) c)).mpr ⟨?_, ?_⟩
      · rw [show (fun y ↦ (g y).compLeft ((H y).twistorPencilDown c)) =
            fun y ↦ (H y).formI (g y) + (c * Complex.I) • (H y).formMinus (g y) from
          funext fun y ↦ (H y).compLeft_twistorPencilDown (g y) c]
        exact (isClosedCoordTwoForm_formI ω A U).add
          ((isClosedCoordTwoForm_formMinus hAlt A U).smul _)
      · exact (nijenhuis_twistorPencilDown_iff hA_diff c).mpr (hFlat c)
    have hParI : IsParallelEndo Γ (fun y ↦ (H y).structI) U := by
      rw [show (fun y ↦ (H y).structI) = fun y ↦ (H y).twistorPencilDown 0 from
        funext fun y ↦ LinearMap.ext fun v ↦ by simp]
      exact hParDown 0
    have hParUp1 : IsParallelEndo Γ (fun y ↦ (H y).twistorPencilUp 1) U := by
      refine (isParallelEndo_leviCivita_iff hU (fun y hy ↦ (hHerm y hy).isSymm)
        (fun y hy ↦ (hHerm y hy).nondegenerate) hTF hMC
        (fun y hy ↦ twistorPencilUp_differentiable hA_diff 1 hy)
        (fun y _ ↦ twistorPencilUp_sq_apply (H y) 1)
        (fun y hy ↦ preserves_twistorPencilUp (hHerm y hy) 1)).mpr ⟨?_, ?_⟩
      · rw [show (fun y ↦ (g y).compLeft ((H y).twistorPencilUp 1)) =
            fun y ↦ (H y).formI (g y) + Complex.I • (H y).formPlus (g y) from
          funext fun y ↦ by rw [(H y).compLeft_twistorPencilUp (g y) 1, one_mul]]
        exact (isClosedCoordTwoForm_formI ω A U).add
          (((isClosedCoordTwoForm_formPlus_iff hωη hω hη hU hA_diff hA_symm).mpr
            ⟨hSymp, hFlat⟩).smul Complex.I)
      · exact fun x hx u v ↦ nijenhuis_twistorPencilUp_one_eq_zero hA_diff hFlat hx u v
    have hParJ : IsParallelEndo Γ (fun y ↦ (H y).structJ) U := by
      rw [show (fun y ↦ (H y).structJ) = fun y ↦ (2 * Complex.I)⁻¹ •
          (((H y).twistorPencilDown 1 + (H y).twistorPencilUp 1) + (-2 : ℂ) • (H y).structI) from
        funext fun y ↦ LinearMap.ext fun v ↦ by
          simp only [LinearMap.smul_apply, LinearMap.add_apply,
            LinearComplexHypercomplex.twistorPencilDown_apply,
            LinearComplexHypercomplex.twistorPencilUp_apply, one_mul]
          have hsum : (H y).structI v +
              Complex.I • ((H y).structJ v - Complex.I • (H y).structK v) +
              ((H y).structI v + Complex.I • ((H y).structJ v + Complex.I • (H y).structK v)) +
              (-2 : ℂ) • (H y).structI v = (2 * Complex.I) • (H y).structJ v := by module
          rw [hsum, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
            one_smul]]
      exact (((hParDown 1).add hParUp1).add (hParI.smul (-2))).smul _
    have hParK : IsParallelEndo Γ (fun y ↦ (H y).structK) U := by
      rw [show (fun y ↦ (H y).structK) = fun y ↦ (2 : ℂ)⁻¹ •
          ((H y).twistorPencilDown 1 + (-1 : ℂ) • (H y).twistorPencilUp 1) from
        funext fun y ↦ LinearMap.ext fun v ↦ by
          simp only [LinearMap.smul_apply, LinearMap.add_apply,
            LinearComplexHypercomplex.twistorPencilDown_apply,
            LinearComplexHypercomplex.twistorPencilUp_apply, one_mul]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          have hsum : (H y).structI v +
              Complex.I • ((H y).structJ v - Complex.I • (H y).structK v) +
              (-1 : ℂ) • ((H y).structI v +
                Complex.I • ((H y).structJ v + Complex.I • (H y).structK v)) =
              (2 : ℂ) • (H y).structK v := by
            rw [show Complex.I • ((H y).structJ v - Complex.I • (H y).structK v) =
                Complex.I • (H y).structJ v + (H y).structK v by
              rw [smul_sub, smul_smul, hI2, neg_one_smul, sub_neg_eq_add],
              show Complex.I • ((H y).structJ v + Complex.I • (H y).structK v) =
                Complex.I • (H y).structJ v + (-1 : ℂ) • (H y).structK v by
              rw [smul_add, smul_smul, hI2]]; module
          rw [hsum, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]]
      exact ((hParDown 1).add (hParUp1.smul (-1))).smul _
    exact ⟨hHerm, hTF, hMC, hParI, hParJ, hParK⟩

/-- **Forward existence and uniqueness**: every `C¹`, `ω`-symmetric, symplectic, and flat
`ν`-pencil `A` on an open set `U` induces a complex hyperkähler structure with unique `Γ`. -/
theorem exists_complexHyperkahler_of_flat_symplectic {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {U : Set E₂} (hU : IsOpen U) {A : E₂ → (E₁ →ₗ[ℂ] E₁)}
    (hA_diff : ∀ x ∈ U, ∀ m k : Fin n, DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x)
    (hA_symm : ∀ x ∈ U, ∀ w₁ w₂ : E₁,
      Matrix.toLinearMap₂' ℂ ωM (A x w₁) w₂ = Matrix.toLinearMap₂' ℂ ωM (A x w₂) w₁)
    (hSymp : ∀ ε : ℂ, IsSymplecticNuPencil ωM A ε U)
    (hFlat : ∀ ε : ℂ, ∀ x ∈ U, ∀ i j : Fin n,
      coordLieBracket (nuPencilLift A ε i) (nuPencilLift A ε j) x = 0) :
    ∃ Γ : E₂ → E₂ →ₗ[ℂ] E₂ →ₗ[ℂ] E₂,
      IsComplexHyperkahlerOn (fun y ↦ splitHypercomplex (A y))
          (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ ωM) (A y)) Γ U ∧
        ∀ Γ' : E₂ → E₂ →ₗ[ℂ] E₂ →ₗ[ℂ] E₂,
          IsComplexHyperkahlerOn (fun y ↦ splitHypercomplex (A y))
            (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ ωM) (A y)) Γ' U →
          ∀ x ∈ U, Γ' x = Γ x := by
  let ω := (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ E₁)
  have hHerm : ∀ x ∈ U, IsComplexHyperhermitian (splitHypercomplex (A x)) (splitMetric ω (A x)) :=
    fun x hx ↦ splitHypercomplex_isComplexHyperhermitian (toLinearMap₂'_isAlt_of_transpose_neg hω)
      (toLinearMap₂'_nondegenerate_of_mul_eq_one hω hωη) (hA_symm x hx)
  obtain ⟨Γ, hTF, hMC, hUniq⟩ := existsUnique_leviCivitaGamma hU
    (fun x hx ↦ (hHerm x hx).isSymm) (fun x hx ↦ (hHerm x hx).nondegenerate)
    (fun x hx a b ↦ differentiableAt_splitMetric_apply hA_diff hx a b)
  exact ⟨Γ, (isComplexHyperkahlerOn_splitHypercomplex_iff hωη hω hη hU hA_diff hA_symm Γ).mpr
      ⟨hTF, hMC, hSymp, hFlat⟩,
    fun Γ' hCH' x hx ↦ hUniq Γ' hCH'.torsionFree hCH'.metricCompatible x hx⟩

/-- **Plebański potential to complex hyperkähler structure**: every `C³` solution `W` of
Plebański's second heavenly equation on `U` induces a complex hyperkähler structure with unique
`Γ`. -/
theorem plebanskiField_isComplexHyperkahlerOn {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {W : E₂ → ℂ} {U : Set E₂} (hU : IsOpen U) (hW : ∀ x ∈ U, ContDiffAt ℂ 3 W x)
    (hsol : IsPlebanskiSolution η W U) :
    ∃ Γ : E₂ → E₂ →ₗ[ℂ] E₂ →ₗ[ℂ] E₂,
      IsComplexHyperkahlerOn (fun y ↦ splitHypercomplex (plebanskiField η W y))
          (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ ωM) (plebanskiField η W y)) Γ U ∧
        ∀ Γ' : E₂ → E₂ →ₗ[ℂ] E₂ →ₗ[ℂ] E₂,
          IsComplexHyperkahlerOn (fun y ↦ splitHypercomplex (plebanskiField η W y))
            (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ ωM) (plebanskiField η W y)) Γ' U →
          ∀ x ∈ U, Γ' x = Γ x := by
  have hDiff : ∀ x ∈ U, ∀ m k : Fin n,
      DifferentiableAt ℂ (fun y ↦ plebanskiField η W y (Pi.single m 1) k) x := fun x hx m k ↦ by
    have hcd1 : ∀ p : Fin n, ContDiffAt ℂ 1 (partialThetaDeriv (partialThetaDeriv W m) p) x :=
      fun p ↦ by
        have hW2 : ContDiffAt ℂ 2 (partialThetaDeriv W m) x := by
          rw [show partialThetaDeriv W m = fun y ↦ fderiv ℂ W y (0, Pi.single m 1) from
            funext (partialThetaDeriv_def W m)]
          exact ((hW x hx).fderiv_right (by norm_num)).clm_apply contDiffAt_const
        rw [show partialThetaDeriv (partialThetaDeriv W m) p =
            fun y ↦ fderiv ℂ (partialThetaDeriv W m) y (0, Pi.single p 1) from
          funext (partialThetaDeriv_def (partialThetaDeriv W m) p)]
        exact (hW2.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    simp_rw [plebanskiField_apply_single]
    exact DifferentiableAt.fun_sum fun p _ ↦
      (differentiableAt_const _).mul ((hcd1 p).differentiableAt one_ne_zero)
  exact exists_complexHyperkahler_of_flat_symplectic hωη hω hη hU hDiff
    (fun x hx ↦ toLinearMap₂'_plebanskiField_comm hωη hω hη ((hW x hx).of_le (by norm_num)))
    (isSymplecticNuPencil_plebanskiField hωη hω hη hW)
    (fun ε x hx i j ↦ by
      have hL : ∀ m, plebanskiLift η W ε m = nuPencilLift (plebanskiField η W) ε m := fun m ↦
        funext (plebanskiLift_def η W ε m)
      simpa only [hL] using coordLieBracket_plebanskiLift_eq_zero hη hU hW hsol hx ε i j)

/-- **Converse equivalence**: every complex hyperkähler structure `(H, g, Γ)` on `U` with
`formI = omegaI ω`, `formMinus = π^* ω`, and `eigenspace I i = range splitVertical` arises from a
unique `C¹`, `ω`-symmetric, symplectic, and flat `ν`-pencil `A` on `U`. -/
theorem existsUnique_flat_symplectic_of_complexHyperkahler {ωM η : Matrix (Fin n) (Fin n) ℂ}
    (hωη : ωM * η = 1) (hω : ωM.transpose = -ωM) (hη : η.transpose = -η)
    {H : E₂ → LinearComplexHypercomplex E₂} {g : E₂ → LinearMap.BilinForm ℂ E₂}
    {Γ : E₂ → E₂ →ₗ[ℂ] E₂ →ₗ[ℂ] E₂} {U : Set E₂} (hU : IsOpen U)
    (hCH : IsComplexHyperkahlerOn H g Γ U)
    (hI : ∀ x ∈ U, (H x).formI (g x) = omegaI (Matrix.toLinearMap₂' ℂ ωM))
    (hMinus : ∀ x ∈ U, ∀ u v : E₂,
      (H x).formMinus (g x) u v = Matrix.toLinearMap₂' ℂ ωM u.1 v.1)
    (hEig : ∀ x ∈ U,
      Module.End.eigenspace (H x).structI Complex.I = LinearMap.range (splitVertical E₁)) :
    ∃ A : E₂ → (E₁ →ₗ[ℂ] E₁),
      (∀ x ∈ U, H x = splitHypercomplex (A x) ∧
        g x = splitMetric (Matrix.toLinearMap₂' ℂ ωM) (A x) ∧
        (∀ w₁ w₂ : E₁, Matrix.toLinearMap₂' ℂ ωM (A x w₁) w₂ =
          Matrix.toLinearMap₂' ℂ ωM (A x w₂) w₁)) ∧
      (∀ ε : ℂ, IsSymplecticNuPencil ωM A ε U) ∧
      (∀ ε : ℂ, ∀ x ∈ U, ∀ i j : Fin n,
        coordLieBracket (nuPencilLift A ε i) (nuPencilLift A ε j) x = 0) ∧
      (∀ A' : E₂ → (E₁ →ₗ[ℂ] E₁), (∀ x ∈ U, H x = splitHypercomplex (A' x)) →
        ∀ x ∈ U, A' x = A x) := by
  let ω := (Matrix.toLinearMap₂' ℂ ωM : LinearMap.BilinForm ℂ E₁)
  let A : E₂ → (E₁ →ₗ[ℂ] E₁) := fun x ↦
    -(2 * Complex.I)⁻¹ • (LinearMap.snd ℂ E₁ E₁).comp ((H x).structI.comp (LinearMap.inl ℂ E₁ E₁))
  have hPoint : ∀ x ∈ U, H x = splitHypercomplex (A x) ∧ g x = splitMetric ω (A x) ∧
      (∀ w₁ w₂ : E₁, ω (A x w₁) w₂ = ω (A x w₂) w₁) := fun x hx ↦ by
    obtain ⟨Ax, ⟨-, hSymm, hHx, hgx⟩, -⟩ := existsUnique_splitHorizontal_of_formI_formMinus
      (toLinearMap₂'_isAlt_of_transpose_neg hω) (toLinearMap₂'_nondegenerate_of_mul_eq_one hω hωη)
      (hCH.hyperhermitian x hx) (hI x hx) (hMinus x hx) (hEig x hx)
    have hA_eq : A x = Ax := LinearMap.ext fun w ↦ by
      have hsnd := congrArg Prod.snd <|
        congrFun (congrArg DFunLike.coe (congrArg LinearComplexHypercomplex.structI hHx)) (w, 0)
      simp only [splitHypercomplex_structI_apply, smul_zero, zero_sub] at hsnd
      dsimp only [A]
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.inl_apply, LinearMap.snd_apply, hsnd, neg_smul_neg, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
    rw [hA_eq]; exact ⟨hHx, hgx, hSymm⟩
  have hA_diff : ∀ x ∈ U, ∀ m k : Fin n,
      DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x := fun x hx m k ↦ by
    have hI_diff := ((isParallelEndo_iff Γ (fun y ↦ (H y).structI) U).mp hCH.parallelI x hx).1
      (Pi.single m 1, (0 : E₁))
    change DifferentiableAt ℂ
      (fun y ↦ -(2 * Complex.I)⁻¹ * ((H y).structI (Pi.single m 1, (0 : E₁))).2 k) x
    exact (differentiableAt_pi.1 (differentiableAt_snd.comp x hI_diff) k).const_mul _
  have hNH : ∀ x ∈ U, (fun y ↦ H y) =ᶠ[𝓝 x] fun y ↦ splitHypercomplex (A y) := fun x hx ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy; exact (hPoint y hy).1
  have hNg : ∀ x ∈ U, (fun y ↦ g y) =ᶠ[𝓝 x] fun y ↦ splitMetric ω (A y) := fun x hx ↦ by
    filter_upwards [hU.mem_nhds hx] with y hy; exact (hPoint y hy).2.1
  have hParTr : ∀ (T₁ T₂ : E₂ → Module.End ℂ E₂), (∀ x ∈ U, T₁ x = T₂ x) →
      (∀ x ∈ U, (fun y ↦ T₁ y) =ᶠ[𝓝 x] T₂) → IsParallelEndo Γ T₂ U → IsParallelEndo Γ T₁ U := by
    intro T₁ T₂ hpt hnh hP
    rw [isParallelEndo_iff] at hP ⊢
    intro x hx
    refine ⟨fun v ↦ ((hP x hx).1 v).congr_of_eventuallyEq
        (by filter_upwards [hnh x hx] with y hy; simp [hy]), fun u v ↦ ?_⟩
    have hp := (hP x hx).2 u v
    simp only [covDerivEndo_apply] at hp ⊢
    rwa [(by filter_upwards [hnh x hx] with y hy; simp [hy] :
      (fun y ↦ T₁ y v) =ᶠ[𝓝 x] fun y ↦ T₂ y v).fderiv_eq, hpt x hx]
  have hCH_split : IsComplexHyperkahlerOn (fun y ↦ splitHypercomplex (A y))
      (fun y ↦ splitMetric ω (A y)) Γ U := by
    refine ⟨fun x hx ↦ ?_, hCH.torsionFree, ?_,
      hParTr _ _ (fun x hx ↦ congrArg LinearComplexHypercomplex.structI (hPoint x hx).1.symm)
        (fun x hx ↦ (hNH x hx).mono fun y hy ↦ congrArg LinearComplexHypercomplex.structI hy.symm)
        hCH.parallelI,
      hParTr _ _ (fun x hx ↦ congrArg LinearComplexHypercomplex.structJ (hPoint x hx).1.symm)
        (fun x hx ↦ (hNH x hx).mono fun y hy ↦ congrArg LinearComplexHypercomplex.structJ hy.symm)
        hCH.parallelJ,
      hParTr _ _ (fun x hx ↦ congrArg LinearComplexHypercomplex.structK (hPoint x hx).1.symm)
        (fun x hx ↦ (hNH x hx).mono fun y hy ↦ congrArg LinearComplexHypercomplex.structK hy.symm)
        hCH.parallelK⟩
    · rw [← (hPoint x hx).1, ← (hPoint x hx).2.1]; exact hCH.hyperhermitian x hx
    · rw [isMetricCompatibleCoordConn_iff]
      intro x hx
      have hMCx := (isMetricCompatibleCoordConn_iff g Γ U).mp hCH.metricCompatible x hx
      refine ⟨fun v w ↦ (hMCx.1 v w).congr_of_eventuallyEq
        (by filter_upwards [hNg x hx] with y hy; simp [hy]), fun u v w ↦ ?_⟩
      have heq : (fun y ↦ splitMetric ω (A y) v w) =ᶠ[𝓝 x] fun y ↦ g y v w := by
        filter_upwards [hNg x hx] with y hy; simp [hy]
      rw [heq.fderiv_eq, ← (hPoint x hx).2.1]
      exact hMCx.2 u v w
  obtain ⟨-, -, hSymp, hFlat⟩ :=
    (isComplexHyperkahlerOn_splitHypercomplex_iff hωη hω hη hU hA_diff
      (fun x hx ↦ (hPoint x hx).2.2) Γ).mp hCH_split
  refine ⟨A, hPoint, hSymp, hFlat, fun A' hA' x hx ↦ LinearMap.ext fun w ↦ ?_⟩
  have hsnd := congrArg Prod.snd <|
    congrFun (congrArg DFunLike.coe
      (congrArg LinearComplexHypercomplex.structI ((hPoint x hx).1.symm.trans (hA' x hx)))) (w, 0)
  simp only [splitHypercomplex_structI_apply, smul_zero, zero_sub, neg_inj] at hsnd
  exact (smul_right_injective E₁ (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsnd).symm

end ComplexHyperkahlerEquiv

/-! ### `[Nontrivial]` Positive and Negative Sharpness Witnesses on `Fin 2 → ℂ` -/

section Witnesses

local notation "E2₁" => Fin 2 → ℂ
local notation "E2₂" => (Fin 2 → ℂ) × (Fin 2 → ℂ)

private lemma isOpen_z0_ne_zero' : IsOpen {y : E2₂ | y.1 0 ≠ 0} :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_fst)

-- Positive witness: `cubicPlebanskiPotential` generates a non-constant complex hyperkähler
-- structure on `{x : E2₂ | x.1 0 ≠ 0}` with closed `Ω_+`.
example :
    ∃ Γ : E2₂ → E2₂ →ₗ[ℂ] E2₂ →ₗ[ℂ] E2₂,
      IsComplexHyperkahlerOn
          (fun y ↦ splitHypercomplex (plebanskiField stdEtaMatrix cubicPlebanskiPotential y))
          (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ stdOmegaMatrix)
            (plebanskiField stdEtaMatrix cubicPlebanskiPotential y))
          Γ {x : E2₂ | x.1 0 ≠ 0} ∧
        IsClosedCoordTwoForm
          (fun y ↦
            (splitHypercomplex (plebanskiField stdEtaMatrix cubicPlebanskiPotential y)).formPlus
              (splitMetric (Matrix.toLinearMap₂' ℂ stdOmegaMatrix)
                (plebanskiField stdEtaMatrix cubicPlebanskiPotential y)))
          {x : E2₂ | x.1 0 ≠ 0} := by
  have hW : ∀ x ∈ ({y : E2₂ | y.1 0 ≠ 0} : Set E2₂), ContDiffAt ℂ 3 cubicPlebanskiPotential x :=
    fun x hx ↦ by
      have h0 : ContDiffAt ℂ 3 (fun y : E2₂ ↦ y.2 0) x :=
        ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) 0).comp
          (ContinuousLinearMap.snd ℂ E2₁ E2₁)).contDiff.contDiffAt
      have h1 : ContDiffAt ℂ 3 (fun y : E2₂ ↦ (6 : ℂ) * y.1 0) x :=
        (contDiffAt_const (c := (6 : ℂ))).mul
          ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) 0).comp
            (ContinuousLinearMap.fst ℂ E2₁ E2₁)).contDiff.contDiffAt
      rw [show cubicPlebanskiPotential = fun y : E2₂ ↦ (y.2 0) ^ 3 / ((6 : ℂ) * y.1 0) from
        funext cubicPlebanskiPotential_def]
      exact (h0.pow 3).div h1 (mul_ne_zero (by norm_num) hx)
  obtain ⟨Γ, hCH, -⟩ := plebanskiField_isComplexHyperkahlerOn stdOmegaMatrix_mul_stdEtaMatrix
    stdOmegaMatrix_transpose stdEtaMatrix_transpose isOpen_z0_ne_zero' hW
    isPlebanskiSolution_cubicPlebanskiPotential
  exact ⟨Γ, hCH, hCH.isClosedCoordTwoForm_formPlus isOpen_z0_ne_zero'⟩

-- Sharpness counterexample: `W(z, θ) = (1/2) z₀ θ₁²` gives an `ω`-symmetric `A` and symplectic
-- `ν`-pencil for all `ε` on `Set.univ`, yet fails flatness so `Ω_+` is not closed and no connection
-- makes it complex hyperkähler.
private noncomputable def nonFlatSymplecticPotential (x : E2₂) : ℂ :=
  (1 / 2 : ℂ) * x.1 0 * (x.2 1) ^ 2

private noncomputable def coordProjCLM (fstSide : Bool) (i : Fin 2) : E2₂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) i).comp
    (if fstSide then ContinuousLinearMap.fst ℂ _ _ else ContinuousLinearMap.snd ℂ _ _)

private lemma nonFlatSymplecticPotential_contDiffAt (x : E2₂) :
    ContDiffAt ℂ 3 nonFlatSymplecticPotential x :=
  ((contDiffAt_const (c := (1 / 2 : ℂ))).mul (coordProjCLM true 0).contDiff.contDiffAt).mul
    ((coordProjCLM false 1).contDiff.contDiffAt.pow 2)

-- `nonFlatSymplecticPotential` generates a complex hyperhermitian structure and symplectic
-- `ν`-pencil for all `ε`, yet `Ω_+` is not closed and no connection makes it complex hyperkähler.
example :
    (∀ x : E2₂, IsComplexHyperhermitian
        (splitHypercomplex (plebanskiField stdEtaMatrix nonFlatSymplecticPotential x))
        (splitMetric (Matrix.toLinearMap₂' ℂ stdOmegaMatrix)
          (plebanskiField stdEtaMatrix nonFlatSymplecticPotential x))) ∧
      (∀ ε : ℂ, IsSymplecticNuPencil stdOmegaMatrix
        (plebanskiField stdEtaMatrix nonFlatSymplecticPotential) ε Set.univ) ∧
      (¬ IsClosedCoordTwoForm
        (fun y ↦
          (splitHypercomplex (plebanskiField stdEtaMatrix nonFlatSymplecticPotential y)).formPlus
            (splitMetric (Matrix.toLinearMap₂' ℂ stdOmegaMatrix)
              (plebanskiField stdEtaMatrix nonFlatSymplecticPotential y))) Set.univ) ∧
      (∀ Γ : E2₂ → E2₂ →ₗ[ℂ] E2₂ →ₗ[ℂ] E2₂,
        ¬ IsComplexHyperkahlerOn
          (fun y ↦ splitHypercomplex (plebanskiField stdEtaMatrix nonFlatSymplecticPotential y))
          (fun y ↦ splitMetric (Matrix.toLinearMap₂' ℂ stdOmegaMatrix)
            (plebanskiField stdEtaMatrix nonFlatSymplecticPotential y)) Γ Set.univ) := by
  let W := nonFlatSymplecticPotential
  let A := plebanskiField stdEtaMatrix W
  have hSymm : ∀ x : E2₂, ∀ w₁ w₂ : E2₁,
      Matrix.toLinearMap₂' ℂ stdOmegaMatrix (A x w₁) w₂ =
        Matrix.toLinearMap₂' ℂ stdOmegaMatrix (A x w₂) w₁ := fun x ↦
    toLinearMap₂'_plebanskiField_comm stdOmegaMatrix_mul_stdEtaMatrix stdOmegaMatrix_transpose
      stdEtaMatrix_transpose ((nonFlatSymplecticPotential_contDiffAt x).of_le (by norm_num))
  have hW_fd : ∀ y v : E2₂,
      fderiv ℂ W y v = (1 / 2 : ℂ) * (v.1 0 * (y.2 1) ^ 2 + y.1 0 * (2 * y.2 1 * v.2 1)) :=
    fun y v ↦ by
      have hW_eq : W = fun z ↦
          (1 / 2 : ℂ) * coordProjCLM true 0 z * (coordProjCLM false 1 z * coordProjCLM false 1 z) :=
        funext fun z ↦ by simp [W, nonFlatSymplecticPotential, coordProjCLM, sq]
      have hfd := (((coordProjCLM true 0).hasFDerivAt (x := y)).const_mul (1 / 2 : ℂ) |>.fun_mul
        (((coordProjCLM false 1).hasFDerivAt (x := y)).fun_mul
          ((coordProjCLM false 1).hasFDerivAt (x := y)))).fderiv
      rw [hW_eq, hfd]; simp [coordProjCLM]; ring
  have hT0 : partialThetaDeriv W 0 = 0 := funext fun y ↦ by rw [partialThetaDeriv_def, hW_fd]; simp
  have hT1 : partialThetaDeriv W 1 = fun y ↦ coordProjCLM true 0 y * coordProjCLM false 1 y :=
    funext fun y ↦ by rw [partialThetaDeriv_def, hW_fd]; simp [coordProjCLM]; ring
  have hTT0 : ∀ p, partialThetaDeriv (partialThetaDeriv W 0) p = 0 := fun p ↦ by
    rw [hT0]; funext y; rw [partialThetaDeriv_def]; simp
  have hTT1 : ∀ p y, partialThetaDeriv (partialThetaDeriv W 1) p y =
      if p = 1 then y.1 0 else 0 := fun p y ↦ by
    rw [hT1, partialThetaDeriv_def,
      ((coordProjCLM true 0).hasFDerivAt.fun_mul (coordProjCLM false 1).hasFDerivAt).fderiv]
    fin_cases p <;> simp [coordProjCLM]
  have hA0 : ∀ y : E2₂, A y (Pi.single 0 1) = 0 := fun y ↦ funext fun k ↦ by
    simp only [A, plebanskiField_apply_single, hTT0, mul_zero, Finset.sum_const_zero, Pi.zero_apply]
  have hA1 : ∀ y : E2₂, A y (Pi.single 1 1) = fun k ↦ if k = 0 then y.1 0 else 0 :=
    fun y ↦ funext fun k ↦ by
      simp only [A, plebanskiField_apply_single, Fin.sum_univ_two, hTT1, zero_ne_one, ↓reduceIte,
        mul_zero, zero_add]
      fin_cases k <;> simp [stdEtaMatrix_apply]
  have hA_diff0 : ∀ x : E2₂, ∀ k : Fin 2, DifferentiableAt ℂ (fun y ↦ A y (Pi.single 0 1) k) x :=
    fun x k ↦ by
      rw [show (fun y ↦ A y (Pi.single 0 1) k) = fun _ ↦ 0 from
        funext fun y ↦ congrFun (hA0 y) k]
      exact differentiableAt_const _
  have hA_diff1 : ∀ x : E2₂, ∀ k : Fin 2, DifferentiableAt ℂ (fun y ↦ A y (Pi.single 1 1) k) x :=
    fun x k ↦ by
      rw [show (fun y ↦ A y (Pi.single 1 1) k) = fun y ↦ if k = 0 then y.1 0 else 0 from
        funext fun y ↦ congrFun (hA1 y) k]
      fin_cases k
      · exact (coordProjCLM true 0).differentiableAt
      · exact differentiableAt_const _
  have hA_diff : ∀ x ∈ (Set.univ : Set E2₂), ∀ m k : Fin 2,
      DifferentiableAt ℂ (fun y ↦ A y (Pi.single m 1) k) x := fun x _ m k ↦ by
    fin_cases m
    · exact hA_diff0 x k
    · exact hA_diff1 x k
  have hNonFlat : coordLieBracket (nuPencilLift A 0 0) (nuPencilLift A 0 1) (0, 0) ≠ 0 := by
    have hL0 : nuPencilLift A 0 0 = fun _ ↦ (Pi.single 0 (1 : ℂ), (0 : E2₁)) := funext fun y ↦ by
      ext r <;> simp [nuPencilLift_apply, hA0]
    let L : E2₂ →L[ℂ] E2₂ :=
      { toFun := fun v ↦ (0, fun k ↦ if k = 0 then v.1 0 else 0)
        map_add' := fun u v ↦ by ext k <;> simp; split_ifs <;> simp
        map_smul' := fun c v ↦ by ext k <;> simp
        cont := continuous_const.prodMk (continuous_pi fun k ↦ by
          fin_cases k
          · exact (continuous_apply 0).comp continuous_fst
          · exact continuous_const) }
    have hL1 : nuPencilLift A 0 1 = fun y ↦ (Pi.single 1 (1 : ℂ), (0 : E2₁)) + L y :=
      funext fun y ↦ by ext r <;> simp [nuPencilLift_apply, hA1, L]
    have hfd0 : fderiv ℂ (nuPencilLift A 0 0) (0, 0) = 0 := by rw [hL0]; ext v <;> simp
    have hfd1 : fderiv ℂ (nuPencilLift A 0 1) (0, 0) = L := by
      rw [hL1]; exact (L.hasFDerivAt.const_add _).fderiv
    intro h0
    have hcomp := congrFun (congrArg Prod.snd h0) 0
    rw [coordLieBracket_apply, hfd0, hfd1] at hcomp; simp [L] at hcomp
  refine ⟨fun x ↦ splitHypercomplex_isComplexHyperhermitian
      (toLinearMap₂'_isAlt_of_transpose_neg stdOmegaMatrix_transpose)
      (toLinearMap₂'_nondegenerate_of_mul_eq_one stdOmegaMatrix_transpose
        stdOmegaMatrix_mul_stdEtaMatrix) (hSymm x),
    isSymplecticNuPencil_plebanskiField stdOmegaMatrix_mul_stdEtaMatrix stdOmegaMatrix_transpose
      stdEtaMatrix_transpose fun x _ ↦ nonFlatSymplecticPotential_contDiffAt x,
    fun hCl ↦ hNonFlat (((isClosedCoordTwoForm_formPlus_iff stdOmegaMatrix_mul_stdEtaMatrix
      stdOmegaMatrix_transpose stdEtaMatrix_transpose isOpen_univ hA_diff
      (fun x _ ↦ hSymm x)).mp hCl).2 0 (0, 0) (Set.mem_univ _) 0 1),
    fun Γ hCH ↦ hNonFlat (((isComplexHyperkahlerOn_splitHypercomplex_iff
      stdOmegaMatrix_mul_stdEtaMatrix stdOmegaMatrix_transpose stdEtaMatrix_transpose
      isOpen_univ hA_diff (fun x _ ↦ hSymm x) Γ).mp hCH).2.2.2 0 (0, 0) (Set.mem_univ _) 0 1)⟩

end Witnesses

end PaperLib.JoyceStructure
