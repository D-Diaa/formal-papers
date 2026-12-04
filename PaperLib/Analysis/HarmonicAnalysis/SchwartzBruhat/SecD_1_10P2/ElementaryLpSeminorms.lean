/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.ElementaryModel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# `L^q` Seminorm Equivalence and Haar-Measure Invariance on Elementary Abelian Lie Groups

This module defines the monomial-weighted `L^q` seminorms (`1 ≤ q < ∞`) on `ElemSchwartz m n r F`
for both the canonical product Haar measure `modelHaarMeasure m n r F` (`elemLpSeminorm`) and any
additive Haar measure `ν` (`elemHaarLpSeminorm`), and proves that they generate the same Hausdorff
locally convex topology as the supremum seminorms `elemSupSeminorm`.

## Main declarations

* Supremum seminorms and canonical locally convex topology: `SchwartzBruhat.elemSupSeminorm`,
  `SchwartzBruhat.withSeminorms_elemSupSeminorm`, `SchwartzBruhat.ElemSchwartz.instUniformSpace`,
  `SchwartzBruhat.ElemSchwartz.instLocallyConvexSpace`, `SchwartzBruhat.ElemSchwartz.instT2Space`.
* `SchwartzBruhat.ElemSchwartz.memLp_elemMonomialOp`: every monomial-weighted mixed partial
  derivative of an `ElemSchwartz m n r F` function lies in `L^q(modelHaarMeasure m n r F)`.
* `SchwartzBruhat.elemLpSeminorm`, `SchwartzBruhat.elemLpSeminorm_apply`,
  `SchwartzBruhat.ofReal_elemLpSeminorm_rpow`: `L^q` seminorms with respect to `modelHaarMeasure`.
* `SchwartzBruhat.exists_elemLpSeminorm_le_finset_sup`: domination of each `L^q` seminorm by
  finitely many supremum seminorms.
* `SchwartzBruhat.exists_elemSupSeminorm_le_finset_sup_lp`: domination of each supremum seminorm
  by finitely many `L^q` seminorms, combining Euclidean, torus, discrete, and finite-group bounds.
* `SchwartzBruhat.withSeminorms_elemLpSeminorm`: equivalence of the `L^q` and supremum seminorm
  families on `ElemSchwartz m n r F`.
* `SchwartzBruhat.elemLpSeminorm_smul_measure`, `SchwartzBruhat.withSeminorms_smul_elemLpSeminorm`,
  `SchwartzBruhat.elemHaarLpSeminorm`, `SchwartzBruhat.elemHaarLpSeminorm_apply`,
  `SchwartzBruhat.withSeminorms_elemHaarLpSeminorm`: Haar-measure scaling invariance for every
  additive Haar measure `ν`.

## Source correspondence

* Equivalence of monomial-weighted supremum seminorms and monomial-weighted `L^q` seminorms
  (`1 ≤ q < ∞`) on $\mathcal{S}(\mathbb{R}^m \times \mathbb{T}^n \times \mathbb{Z}^r \times F)$
  for every additive Haar measure.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal SchwartzMap

namespace SchwartzBruhat

/-! ### 0. Supremum seminorms and canonical locally convex topology -/

section SupSeminorm

private lemma bddAbove_elem_weighted {m n r : ℕ} {F : Type*} (γ β : Fin m → ℕ)
    (δ : Fin r → ℕ) (μ : Fin n → ℕ) (f : ElemSchwartz m n r F) :
    BddAbove (Set.range fun p : ModelGroup m n r F ↦
      realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖) :=
  let ⟨C, hC⟩ := f.decay' γ β δ μ; ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p⟩

/-- The monomial-weighted supremum seminorm
`f ↦ ⨆ p, realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖`
on `ElemSchwartz m n r F`. -/
noncomputable def elemSupSeminorm (m n r : ℕ) (F : Type*)
    (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ) :
    Seminorm ℂ (ElemSchwartz m n r F) :=
  Seminorm.ofSMulLE
    (fun f : ElemSchwartz m n r F ↦
      ⨆ p : ModelGroup m n r F,
        realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖)
    (by
      change ⨆ p : ModelGroup m n r F,
        realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
          ‖elemPartialDeriv β μ (0 : ModelGroup m n r F → ℂ) p‖ = 0; simp)
    (fun f g ↦ Real.iSup_le (fun p ↦ by
      have hw := mul_nonneg (realMonomialNorm_nonneg γ p.1) (intMonomialNorm_nonneg δ p.2.2.1)
      have hadd : elemPartialDeriv β μ (f + g : ElemSchwartz m n r F) p =
          elemPartialDeriv β μ f p + elemPartialDeriv β μ g p :=
        congrFun (elemPartialDeriv_add f.smooth g.smooth β μ) p
      rw [hadd]
      exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans_eq (mul_add _ _ _)).trans
        (add_le_add (le_ciSup (bddAbove_elem_weighted γ β δ μ f) p)
          (le_ciSup (bddAbove_elem_weighted γ β δ μ g) p)))
      (add_nonneg
        (Real.iSup_nonneg fun _ ↦ mul_nonneg (mul_nonneg (realMonomialNorm_nonneg _ _)
          (intMonomialNorm_nonneg _ _)) (norm_nonneg _))
        (Real.iSup_nonneg fun _ ↦ mul_nonneg (mul_nonneg (realMonomialNorm_nonneg _ _)
          (intMonomialNorm_nonneg _ _)) (norm_nonneg _))))
    (fun c f ↦ Real.iSup_le (fun p ↦ by
      have hsmul : elemPartialDeriv β μ (c • f : ElemSchwartz m n r F) p =
          c • elemPartialDeriv β μ f p :=
        congrFun (elemPartialDeriv_smul f.smooth c β μ) p
      rw [hsmul, norm_smul]
      exact (by ring : realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 *
          (‖c‖ * ‖elemPartialDeriv β μ f p‖) = ‖c‖ * (realMonomialNorm γ p.1 *
          intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖)).symm ▸
        mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_elem_weighted γ β δ μ f) p) (norm_nonneg c))
      (mul_nonneg (norm_nonneg c)
        (Real.iSup_nonneg fun _ ↦ mul_nonneg (mul_nonneg (realMonomialNorm_nonneg _ _)
          (intMonomialNorm_nonneg _ _)) (norm_nonneg _))))

/-- Explicit evaluation formula for `elemSupSeminorm`. -/
@[simp, grind =]
theorem elemSupSeminorm_apply (m n r : ℕ) (F : Type*) (γ β : Fin m → ℕ)
    (δ : Fin r → ℕ) (μ : Fin n → ℕ) (f : ElemSchwartz m n r F) :
    elemSupSeminorm m n r F γ β δ μ f =
      ⨆ p : ModelGroup m n r F,
        realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖ := rfl

/-- Pointwise monomial-weighted derivative bound by `elemSupSeminorm`. -/
theorem le_elemSupSeminorm (m n r : ℕ) (F : Type*) (γ β : Fin m → ℕ)
    (δ : Fin r → ℕ) (μ : Fin n → ℕ) (f : ElemSchwartz m n r F) (p : ModelGroup m n r F) :
    realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖ ≤
      elemSupSeminorm m n r F γ β δ μ f :=
  le_ciSup (bddAbove_elem_weighted γ β δ μ f) p

/-- Upper bound criterion for `elemSupSeminorm`. -/
theorem elemSupSeminorm_le_bound (m n r : ℕ) (F : Type*) (γ β : Fin m → ℕ)
    (δ : Fin r → ℕ) (μ : Fin n → ℕ) (f : ElemSchwartz m n r F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p : ModelGroup m n r F,
      realMonomialNorm γ p.1 * intMonomialNorm δ p.2.2.1 * ‖elemPartialDeriv β μ f p‖ ≤ M) :
    elemSupSeminorm m n r F γ β δ μ f ≤ M :=
  Real.iSup_le hM hM0

namespace ElemSchwartz

/-- Canonical uniform structure on `ElemSchwartz m n r F` generated by `elemSupSeminorm`. -/
noncomputable instance instUniformSpace {m n r : ℕ} {F : Type*} :
    UniformSpace (ElemSchwartz m n r F) :=
  (SeminormFamily.moduleFilterBasis
    (fun idx : (Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ) ↦
      elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1
        idx.2.2.2)).toAddGroupFilterBasis.uniformSpace

/-- `ElemSchwartz m n r F` is a uniform additive group. -/
instance instIsUniformAddGroup {m n r : ℕ} {F : Type*} :
    IsUniformAddGroup (ElemSchwartz m n r F) :=
  (SeminormFamily.moduleFilterBasis
    (fun idx : (Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ) ↦
      elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1
        idx.2.2.2)).toAddGroupFilterBasis.isUniformAddGroup

/-- `ElemSchwartz m n r F` is a topological additive group. -/
instance instIsTopologicalAddGroup {m n r : ℕ} {F : Type*} :
    IsTopologicalAddGroup (ElemSchwartz m n r F) :=
  (SeminormFamily.moduleFilterBasis
    (fun idx : (Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ) ↦
      elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1
        idx.2.2.2)).toAddGroupFilterBasis.isTopologicalAddGroup

end ElemSchwartz

/-- The canonical locally convex topology on `ElemSchwartz m n r F` is generated by the family
of supremum seminorms `elemSupSeminorm`. -/
theorem withSeminorms_elemSupSeminorm (m n r : ℕ) (F : Type*) :
    WithSeminorms
      (fun idx : (Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ) ↦
        elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) :=
  ⟨rfl⟩

namespace ElemSchwartz

/-- Complex scalar multiplication is continuous on `ElemSchwartz m n r F`. -/
instance instContinuousSMul {m n r : ℕ} {F : Type*} :
    ContinuousSMul ℂ (ElemSchwartz m n r F) :=
  (withSeminorms_elemSupSeminorm m n r F).continuousSMul

/-- Real scalar multiplication is continuous on `ElemSchwartz m n r F`. -/
instance instContinuousSMulReal {m n r : ℕ} {F : Type*} :
    ContinuousSMul ℝ (ElemSchwartz m n r F) := IsScalarTower.continuousSMul ℂ

/-- `ElemSchwartz m n r F` is a locally convex topological vector space over `ℝ`. -/
instance instLocallyConvexSpace {m n r : ℕ} {F : Type*} :
    LocallyConvexSpace ℝ (ElemSchwartz m n r F) :=
  (withSeminorms_elemSupSeminorm m n r F).toLocallyConvexSpace

/-- `ElemSchwartz m n r F` is Hausdorff (`T2Space`). -/
instance instT2Space {m n r : ℕ} {F : Type*} : T2Space (ElemSchwartz m n r F) := by
  have _ : T1Space (ElemSchwartz m n r F) :=
    (withSeminorms_elemSupSeminorm m n r F).T1_of_separating fun f hf ↦ by
      by_contra! hzero
      refine hf (ext fun p ↦ ?_)
      have hle := le_elemSupSeminorm m n r F 0 0 0 0 f p
      rw [hzero (0, 0, 0, 0), realMonomialNorm_zero, intMonomialNorm_zero, one_mul, one_mul,
        elemPartialDeriv_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  infer_instance

end ElemSchwartz

end SupSeminorm

/-! ### 1. Pointwise weight bounds and `L^q` membership -/

section LpSeminorm

private lemma prod_one_add_sq_eq_sum {m : ℕ} (x : Fin m → ℝ) :
    ∏ i : Fin m, (1 + x i ^ 2) =
      ∑ T : Finset (Fin m), realMonomialNorm (fun i ↦ if i ∈ T then 2 else 0) x := by
  classical
  rw [Finset.prod_one_add]; refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [realMonomialNorm_def]
  have h1 : Finset.univ.filter (fun i : Fin m ↦ i ∈ T) = T := by ext i; simp
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ T),
      |x i| ^ (if i ∈ T then 2 else 0) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hsplit : (∏ i : Fin m, |x i| ^ (if i ∈ T then 2 else 0)) = ∏ i ∈ T, |x i| ^ 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ T), h1, h2, mul_one]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  rw [hsplit]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [sq_abs]

private lemma lintegral_inv_one_add_sq_rpow_le (m : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x : Fin m → ℝ, ENNReal.ofReal ((∏ i : Fin m, (1 + x i ^ 2)⁻¹) ^ q) ≤
      ENNReal.ofReal (Real.pi ^ m) := by
  let w : (Fin m → ℝ) → ℝ := fun x ↦ ∏ i : Fin m, (1 + x i ^ 2)⁻¹
  have hw_pos (x : Fin m → ℝ) : 0 < w x := Finset.prod_pos fun _ _ ↦ by positivity
  have hw_le_one (x : Fin m → ℝ) : w x ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦
      inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x i)])
  have hw_int : Integrable w volume := by
    rw [MeasureTheory.volume_pi]
    simpa [w] using Integrable.fintype_prod
      (f := fun (_ : Fin m) (t : ℝ) ↦ (1 + t ^ 2)⁻¹)
      (fun _ ↦ integrable_inv_one_add_sq)
  have hw_val : ∫ x : Fin m → ℝ, w x = Real.pi ^ m := by
    have hprod := MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (_ : Fin m) (t : ℝ) ↦ (1 + t ^ 2)⁻¹)
    simp only [integral_univ_inv_one_add_sq, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hprod
    exact hprod
  calc ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (w x ^ q)
      ≤ ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (w x) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_self_of_le_one (hw_pos x).le (hw_le_one x) hq)
    _ = ENNReal.ofReal (∫ x : Fin m → ℝ, w x) :=
        (ofReal_integral_eq_lintegral_ofReal hw_int (.of_forall fun x ↦ (hw_pos x).le)).symm
    _ = ENNReal.ofReal (Real.pi ^ m) := by rw [hw_val]

private lemma elem_weight_mul_bound {m r : ℕ} {x : Fin m → ℝ} {a : Fin r → ℤ} {val M : ℝ}
    (hval_nn : 0 ≤ val)
    (hM0 : ∀ T : Finset (Fin m), realMonomialNorm (fun i ↦ if i ∈ T then 2 else 0) x * val ≤ M)
    (hM1 : ∀ (T : Finset (Fin m)) (k : Fin r),
      realMonomialNorm (fun i ↦ if i ∈ T then 2 else 0) x *
        intMonomialNorm (Pi.single k (2 * r)) a * val ≤ M) :
    (∏ i : Fin m, (1 + x i ^ 2)) * (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ r * val ≤
      ((2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1)) * M := by
  let γT : Finset (Fin m) → Fin m → ℕ := fun T i ↦ if i ∈ T then 2 else 0
  let sumA : ℝ := 1 + ∑ k : Fin r, intMonomialNorm (Pi.single k (2 * r)) a
  have hprod_nn : 0 ≤ ∏ i : Fin m, (1 + x i ^ 2) := Finset.prod_nonneg fun _ _ ↦ by positivity
  have ha_bound : (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ r ≤ (r + 1 : ℝ) ^ r * sumA :=
    one_add_sum_sq_pow_le r a
  have h1 : (∏ i : Fin m, (1 + x i ^ 2)) * (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ r * val ≤
      (r + 1 : ℝ) ^ r * ((∏ i : Fin m, (1 + x i ^ 2)) * sumA * val) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha_bound hprod_nn) hval_nn
    exact this.trans_eq (by ring)
  have h2 : (∑ T : Finset (Fin m), realMonomialNorm (γT T) x) * sumA * val =
      ∑ T : Finset (Fin m), realMonomialNorm (γT T) x * sumA * val := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have hterm (T : Finset (Fin m)) :
      realMonomialNorm (γT T) x * sumA * val ≤ (r + 1 : ℝ) * M := by
    set gT : ℝ := realMonomialNorm (γT T) x
    have hsum : (∑ k : Fin r, gT * intMonomialNorm (Pi.single k (2 * r)) a * val) ≤ (r : ℝ) * M :=
      (Finset.sum_le_sum fun k _ ↦ hM1 T k).trans_eq (by simp)
    have hexp : gT * sumA * val =
        gT * val + ∑ k : Fin r, gT * intMonomialNorm (Pi.single k (2 * r)) a * val := by
      rw [show sumA = 1 + ∑ k : Fin r, intMonomialNorm (Pi.single k (2 * r)) a from rfl,
        mul_add, mul_one, add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [hexp]; exact (add_le_add (hM0 T) hsum).trans_eq (by ring)
  have h3 : (r + 1 : ℝ) ^ r * ∑ T : Finset (Fin m), realMonomialNorm (γT T) x * sumA * val ≤
      (r + 1 : ℝ) ^ r * ((2 ^ m : ℝ) * ((r + 1 : ℝ) * M)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ T : Finset (Fin m), realMonomialNorm (γT T) x * sumA * val
        ≤ ∑ _T : Finset (Fin m), ((r + 1 : ℝ) * M) := Finset.sum_le_sum fun T _ ↦ hterm T
      _ = (2 ^ m : ℝ) * ((r + 1 : ℝ) * M) := by simp
  have h4 : (r + 1 : ℝ) ^ r * ((2 ^ m : ℝ) * ((r + 1 : ℝ) * M)) =
      ((2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1)) * M := by rw [pow_succ]; ring
  calc (∏ i : Fin m, (1 + x i ^ 2)) * (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ r * val
      ≤ (r + 1 : ℝ) ^ r * ((∏ i : Fin m, (1 + x i ^ 2)) * sumA * val) := h1
    _ = (r + 1 : ℝ) ^ r * ((∑ T : Finset (Fin m), realMonomialNorm (γT T) x) * sumA * val) := by
        rw [prod_one_add_sq_eq_sum]
    _ = (r + 1 : ℝ) ^ r * ∑ T : Finset (Fin m), realMonomialNorm (γT T) x * sumA * val := by
        rw [h2]
    _ ≤ ((2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1)) * M := h3.trans_eq h4

private lemma elemMonomialOp_ptwise_weight_bound {m n r : ℕ} {F : Type*}
    (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ) {M : ℝ} (f : ElemSchwartz m n r F)
    (hM0 : ∀ T : Finset (Fin m),
      elemSupSeminorm m n r F (γ + fun i ↦ if i ∈ T then 2 else 0) β δ μ f ≤ M)
    (hM1 : ∀ (T : Finset (Fin m)) (k : Fin r),
      elemSupSeminorm m n r F (γ + fun i ↦ if i ∈ T then 2 else 0) β
        (δ + Pi.single k (2 * r)) μ f ≤ M)
    (p : ModelGroup m n r F) :
    ‖elemMonomialOp γ δ β μ f p‖ ≤
      ((2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1) * M) *
      ((∏ i : Fin m, (1 + p.1 i ^ 2)⁻¹) *
        (1 + ∑ k : Fin r, (p.2.2.1 k : ℝ) ^ 2) ^ (-(r : ℝ))) := by
  rcases p with ⟨x, z, a, b⟩
  let wx : ℝ := ∏ i : Fin m, (1 + x i ^ 2)⁻¹
  let wa : ℝ := (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ (-(r : ℝ))
  have hwx_pos : 0 < wx := Finset.prod_pos fun _ _ ↦ by positivity
  have hwa_base : 0 < 1 + ∑ k : Fin r, (a k : ℝ) ^ 2 := by
    have hsq : 0 ≤ ∑ k : Fin r, (a k : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hwa_pos : 0 < wa := Real.rpow_pos_of_pos hwa_base _
  let dval : ℝ := ‖elemPartialDeriv β μ f (x, z, a, b)‖
  let val : ℝ := realMonomialNorm γ x * intMonomialNorm δ a * dval
  have hval_nn : 0 ≤ val := mul_nonneg (mul_nonneg (realMonomialNorm_nonneg γ x)
    (intMonomialNorm_nonneg δ a)) (norm_nonneg _)
  have h0 (T : Finset (Fin m)) :
      realMonomialNorm (fun i ↦ if i ∈ T then 2 else 0) x * val ≤ M := by
    let γ' : Fin m → ℕ := γ + fun i ↦ if i ∈ T then 2 else 0
    have hpt : realMonomialNorm γ' x * intMonomialNorm δ a * dval ≤
        elemSupSeminorm m n r F γ' β δ μ f :=
      le_elemSupSeminorm m n r F γ' β δ μ f (x, z, a, b)
    have hle : realMonomialNorm γ' x * intMonomialNorm δ a * dval ≤ M := hpt.trans (hM0 T)
    have heq : realMonomialNorm (fun i ↦ if i ∈ T then 2 else 0) x * val =
        realMonomialNorm γ' x * intMonomialNorm δ a * dval := by
      simp only [γ', val, realMonomialNorm_add]; ring
    exact heq.trans_le hle
  have h1 (T : Finset (Fin m)) (k : Fin r) :
      realMonomialNorm (fun i ↦ if i ∈ T then 2 else 0) x *
        intMonomialNorm (Pi.single k (2 * r)) a * val ≤ M := by
    let γ' : Fin m → ℕ := γ + fun i ↦ if i ∈ T then 2 else 0
    let δ' : Fin r → ℕ := δ + Pi.single k (2 * r)
    have hpt : realMonomialNorm γ' x * intMonomialNorm δ' a * dval ≤
        elemSupSeminorm m n r F γ' β δ' μ f :=
      le_elemSupSeminorm m n r F γ' β δ' μ f (x, z, a, b)
    have hle : realMonomialNorm γ' x * intMonomialNorm δ' a * dval ≤ M := hpt.trans (hM1 T k)
    have heq : realMonomialNorm (fun i ↦ if i ∈ T then 2 else 0) x *
          intMonomialNorm (Pi.single k (2 * r)) a * val =
        realMonomialNorm γ' x * intMonomialNorm δ' a * dval := by
      simp only [γ', δ', val, realMonomialNorm_add, intMonomialNorm_add]; ring
    exact heq.trans_le hle
  have hnorm_val : ‖elemMonomialOp γ δ β μ f (x, z, a, b)‖ = val := by
    rw [elemMonomialOp_apply, norm_mul, norm_mul, norm_realMonomial, norm_intMonomial]
  have hwx_inv : wx⁻¹ = ∏ i : Fin m, (1 + x i ^ 2) := by
    simp [wx, Finset.prod_inv_distrib]
  have hwa_inv : wa⁻¹ = (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ r := by
    simp only [wa]; rw [Real.rpow_neg hwa_base.le, inv_inv, Real.rpow_natCast]
  have hmul : wx⁻¹ * wa⁻¹ * ‖elemMonomialOp γ δ β μ f (x, z, a, b)‖ ≤
      ((2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1)) * M := by
    rw [hwx_inv, hwa_inv, hnorm_val]
    exact elem_weight_mul_bound hval_nn h0 h1
  have hdiv : ‖elemMonomialOp γ δ β μ f (x, z, a, b)‖ ≤
      (((2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1)) * M) * (wx * wa) := by
    rw [← div_le_iff₀ (mul_pos hwx_pos hwa_pos), div_eq_mul_inv, mul_inv, mul_comm]; exact hmul
  exact hdiv.trans_eq (by ring)

private lemma le_finset_sup_seminorm_apply {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (fam : SeminormFamily ℂ E ι) {S : Finset ι} {i : ι} (hi : i ∈ S) (f : E) :
    fam i f ≤ (S.sup fam) f := by
  have hle : fam i ≤ S.sup fam := Finset.le_sup hi
  exact hle f

private lemma exists_eLpNorm_elemMonomialOp_le_of_bound (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    (K KZ : ℝ) (hKZ : ∑' a : Fin r → ℤ,
      ENNReal.ofReal (((1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ (-(r : ℝ))) ^ q) = ENNReal.ofReal KZ)
    (hK_def : K = Real.pi ^ m * KZ * (Fintype.card F : ℝ)) (hKZ0 : 0 ≤ KZ)
    (f : ElemSchwartz m n r F) {M : ℝ} (hM0 : 0 ≤ M)
    (hS0 : ∀ T : Finset (Fin m),
      elemSupSeminorm m n r F (γ + fun i ↦ if i ∈ T then 2 else 0) β δ μ f ≤ M)
    (hS1 : ∀ (T : Finset (Fin m)) (k : Fin r),
      elemSupSeminorm m n r F (γ + fun i ↦ if i ∈ T then 2 else 0) β
        (δ + Pi.single k (2 * r)) μ f ≤ M) :
    eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) (modelHaarMeasure m n r F) ≤
      ENNReal.ofReal ((K ^ q⁻¹ * ((2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1))) * M) := by
  have hq_pos : 0 < q := by linarith
  let wa : (Fin r → ℤ) → ℝ := fun a ↦ (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ (-(r : ℝ))
  let wx : (Fin m → ℝ) → ℝ := fun x ↦ ∏ i : Fin m, (1 + x i ^ 2)⁻¹
  have hwa_nn (a : Fin r → ℤ) : 0 ≤ wa a := by
    have : 0 ≤ ∑ k : Fin r, (a k : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact Real.rpow_nonneg (by linarith) _
  let A : ℝ := (2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1)
  have hK0 : 0 ≤ K := by rw [hK_def]; positivity
  have hA0 : 0 ≤ A := by positivity
  have hpt := elemMonomialOp_ptwise_weight_bound γ β δ μ f hS0 hS1
  have hmeas := (elemMonomialOp γ δ β μ f).measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
    ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le, one_div]
  have hpt_enorm (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
      ‖elemMonomialOp γ δ β μ f (x, z, a, b)‖ₑ ^ q ≤
        ENNReal.ofReal ((A * M) ^ q) * ENNReal.ofReal (wx x ^ q) * ENNReal.ofReal (wa a ^ q) := by
    have hwx_nn : 0 ≤ wx x := Finset.prod_nonneg fun _ _ ↦ by positivity
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖elemMonomialOp γ δ β μ f (x, z, a, b)‖ ^ q
        ≤ ((A * M) * (wx x * wa a)) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) (hpt (x, z, a, b)) hq_pos.le
      _ = (A * M) ^ q * (wx x ^ q * wa a ^ q) := by
          rw [Real.mul_rpow (mul_nonneg hA0 hM0) (mul_nonneg hwx_nn (hwa_nn a)),
            Real.mul_rpow hwx_nn (hwa_nn a)]
      _ = (A * M) ^ q * wx x ^ q * wa a ^ q := (mul_assoc _ _ _).symm
  have hlint_le : ∫⁻ p, ‖elemMonomialOp γ δ β μ f p‖ₑ ^ q ∂modelHaarMeasure m n r F ≤
      ENNReal.ofReal (K * (A * M) ^ q) := by
    rw [lintegral_modelHaarMeasure (hmeas.eNorm.pow_const q)]
    calc ∫⁻ x : Fin m → ℝ, ∫⁻ z : UnitAddTorus (Fin n),
            ∑' a : Fin r → ℤ, ∑ b : F, ‖elemMonomialOp γ δ β μ f (x, z, a, b)‖ₑ ^ q
        ≤ ∫⁻ x : Fin m → ℝ, ∫⁻ _z : UnitAddTorus (Fin n), ∑' a : Fin r → ℤ, ∑ _b : F,
            ENNReal.ofReal ((A * M) ^ q) * ENNReal.ofReal (wx x ^ q) * ENNReal.ofReal (wa a ^ q) :=
          lintegral_mono fun x ↦ lintegral_mono fun z ↦
            tsum_le_tsum fun a ↦ Finset.sum_le_sum fun b _ ↦ hpt_enorm x z a b
      _ = ENNReal.ofReal ((A * M) ^ q) * (Fintype.card F : ℝ≥0∞) * ENNReal.ofReal KZ *
            (∫⁻ x : Fin m → ℝ, ENNReal.ofReal (wx x ^ q)) := by
          have hinner (x : Fin m → ℝ) :
              ∫⁻ _z : UnitAddTorus (Fin n), ∑' a : Fin r → ℤ, ∑ _b : F,
                ENNReal.ofReal ((A * M) ^ q) * ENNReal.ofReal (wx x ^ q) *
                  ENNReal.ofReal (wa a ^ q) =
              (ENNReal.ofReal ((A * M) ^ q) * (Fintype.card F : ℝ≥0∞) * ENNReal.ofReal KZ) *
                ENNReal.ofReal (wx x ^ q) := by
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              show ∀ a : Fin r → ℤ, (Fintype.card F : ℝ≥0∞) * (ENNReal.ofReal ((A * M) ^ q) *
                  ENNReal.ofReal (wx x ^ q) * ENNReal.ofReal (wa a ^ q)) =
                (ENNReal.ofReal ((A * M) ^ q) * (Fintype.card F : ℝ≥0∞) *
                  ENNReal.ofReal (wx x ^ q)) * ENNReal.ofReal (wa a ^ q) from fun _ ↦ by ring,
              ENNReal.tsum_mul_left,
              show ∑' a : Fin r → ℤ, ENNReal.ofReal (wa a ^ q) = ENNReal.ofReal KZ from hKZ,
              lintegral_const, measure_univ, mul_one]; ring
          simp_rw [hinner]
          exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))
            ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((A * M) ^ q) * ENNReal.ofReal (Fintype.card F : ℝ) *
            ENNReal.ofReal KZ * ENNReal.ofReal (Real.pi ^ m) := by
          rw [← ENNReal.ofReal_natCast]; gcongr; exact lintegral_inv_one_add_sq_rpow_le m hq
      _ = ENNReal.ofReal (K * (A * M) ^ q) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [hK_def]; ring
  calc (∫⁻ p, ‖elemMonomialOp γ δ β μ f p‖ₑ ^ q ∂modelHaarMeasure m n r F) ^ q⁻¹
      ≤ (ENNReal.ofReal (K * (A * M) ^ q)) ^ q⁻¹ :=
        ENNReal.rpow_le_rpow hlint_le (inv_nonneg.mpr hq_pos.le)
    _ = ENNReal.ofReal ((K * (A * M) ^ q) ^ q⁻¹) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.mpr hq_pos.le)
    _ = ENNReal.ofReal ((K ^ q⁻¹ * A) * M) := by
        congr 1; rw [Real.mul_rpow hK0 (Real.rpow_nonneg (mul_nonneg hA0 hM0) _),
          Real.rpow_rpow_inv (mul_nonneg hA0 hM0) hq_pos.ne']; ring

private lemma exists_eLpNorm_elemMonomialOp_le (m n r : ℕ) (F : Type*)
    [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ) :
    ∃ (S : Finset ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ))) (C : ℝ≥0),
      ∀ f : ElemSchwartz m n r F,
        eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) (modelHaarMeasure m n r F) ≤
          ENNReal.ofReal
            ((C : ℝ) *
              S.sup (fun idx ↦ elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) f) := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  let γT : Finset (Fin m) → Fin m → ℕ := fun T i ↦ if i ∈ T then 2 else 0
  let S : Finset ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
    (Finset.univ : Finset (Finset (Fin m))).biUnion fun T ↦
      insert (γ + γT T, β, δ, μ)
        (Finset.univ.image fun k : Fin r ↦ (γ + γT T, β, δ + Pi.single k (2 * r), μ))
  let wa : (Fin r → ℤ) → ℝ := fun a ↦ (1 + ∑ k : Fin r, (a k : ℝ) ^ 2) ^ (-(r : ℝ))
  have hwa_nn (a : Fin r → ℤ) : 0 ≤ wa a := by
    have : 0 ≤ ∑ k : Fin r, (a k : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact Real.rpow_nonneg (by linarith) _
  let KZ : ℝ := ∑' a : Fin r → ℤ, wa a ^ q
  let K : ℝ := Real.pi ^ m * KZ * (Fintype.card F : ℝ)
  let A : ℝ := (2 ^ m : ℝ) * (r + 1 : ℝ) ^ (r + 1)
  have hKZ0 : 0 ≤ KZ := tsum_nonneg fun a ↦ Real.rpow_nonneg (hwa_nn a) _
  have hK0 : 0 ≤ K := by positivity
  let C : ℝ≥0 := ⟨K ^ q⁻¹ * A, by positivity⟩
  have hKZ : ∑' a : Fin r → ℤ, ENNReal.ofReal (wa a ^ q) = ENNReal.ofReal KZ :=
    (ENNReal.ofReal_tsum_of_nonneg (fun a ↦ Real.rpow_nonneg (hwa_nn a) _)
      (summable_inv_one_add_sq_pow_rpow r hq)).symm
  let supFam : SeminormFamily ℂ (ElemSchwartz m n r F)
      ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
    fun idx ↦ elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  refine ⟨S, C, fun f ↦ exists_eLpNorm_elemMonomialOp_le_of_bound m n r F hq γ β δ μ K KZ hKZ rfl
    hKZ0 f (apply_nonneg (S.sup supFam) f) (fun T ↦ ?_) (fun T k ↦ ?_)⟩
  · have hmem : (γ + γT T, β, δ, μ) ∈ S :=
      Finset.mem_biUnion.mpr ⟨T, Finset.mem_univ T, Finset.mem_insert_self _ _⟩
    exact le_finset_sup_seminorm_apply supFam hmem f
  · have hmem : (γ + γT T, β, δ + Pi.single k (2 * r), μ) ∈ S :=
      Finset.mem_biUnion.mpr ⟨T, Finset.mem_univ T,
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
    exact le_finset_sup_seminorm_apply supFam hmem f

/-- Every monomial-weighted mixed partial derivative of an `ElemSchwartz m n r F` function lies
in `L^q(modelHaarMeasure m n r F)` for all `1 ≤ q`. -/
theorem ElemSchwartz.memLp_elemMonomialOp {m n r : ℕ} {F : Type*}
    [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F]
    (f : ElemSchwartz m n r F) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    {q : ℝ} (hq : 1 ≤ q) :
    MemLp (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) (modelHaarMeasure m n r F) :=
  let ⟨_, _, hle⟩ := exists_eLpNorm_elemMonomialOp_le m n r F hq γ β δ μ
  lt_of_le_of_lt (hle f) ENNReal.ofReal_lt_top

/-! ### 2. `L^q` seminorms and domination in both directions -/

/-- The monomial-weighted `L^q` seminorm (`1 ≤ q`) on `ElemSchwartz m n r F` with respect to
`modelHaarMeasure m n r F`. -/
noncomputable def elemLpSeminorm (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ) :
    Seminorm ℂ (ElemSchwartz m n r F) :=
  Seminorm.ofSMulLE
    (fun f : ElemSchwartz m n r F ↦
      ENNReal.toReal
        (eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) (modelHaarMeasure m n r F)))
    (by
      have h0 : (elemMonomialOp γ δ β μ (0 : ElemSchwartz m n r F) : ModelGroup m n r F → ℂ) = 0 :=
        funext fun _ ↦ by simp
      rw [h0, eLpNorm_zero, ENNReal.toReal_zero])
    (fun f g ↦ by
      have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
      have hadd : (elemMonomialOp γ δ β μ (f + g) : ModelGroup m n r F → ℂ) =
          (elemMonomialOp γ δ β μ f : ModelGroup m n r F → ℂ) +
            (elemMonomialOp γ δ β μ g : ModelGroup m n r F → ℂ) :=
        funext fun _ ↦ by simp [map_add]
      rw [hadd]
      have hf_ne := (f.memLp_elemMonomialOp γ β δ μ hq).eLpNorm_ne_top
      have hg_ne := (g.memLp_elemMonomialOp γ β δ μ hq).eLpNorm_ne_top
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_ne, hg_ne⟩)
        (eLpNorm_add_le (f := (elemMonomialOp γ δ β μ f : ModelGroup m n r F → ℂ))
          (g := (elemMonomialOp γ δ β μ g : ModelGroup m n r F → ℂ))
          (p := ENNReal.ofReal q) (μ := modelHaarMeasure m n r F) hq1)).trans_eq
        (ENNReal.toReal_add hf_ne hg_ne))
    (fun c f ↦ by
      have hsmul : (elemMonomialOp γ δ β μ (c • f) : ModelGroup m n r F → ℂ) =
          c • (elemMonomialOp γ δ β μ f : ModelGroup m n r F → ℂ) :=
        funext fun _ ↦ by simp [map_smul]
      rw [hsmul, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm])

/-- Explicit evaluation formula for `elemLpSeminorm`. -/
@[simp, grind =]
theorem elemLpSeminorm_apply (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    (f : ElemSchwartz m n r F) :
    elemLpSeminorm m n r F hq γ β δ μ f =
      ENNReal.toReal
        (eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) (modelHaarMeasure m n r F)) := rfl

/-- Lebesgue-integral formula for the `q`-th power of `elemLpSeminorm`. -/
theorem ofReal_elemLpSeminorm_rpow (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    (f : ElemSchwartz m n r F) :
    ENNReal.ofReal ((elemLpSeminorm m n r F hq γ β δ μ f) ^ q) =
      ∫⁻ p, ‖elemMonomialOp γ δ β μ f p‖ₑ ^ q ∂modelHaarMeasure m n r F := by
  have hq_pos : 0 < q := by linarith
  rw [elemLpSeminorm_apply, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le,
    ENNReal.ofReal_toReal (f.memLp_elemMonomialOp γ β δ μ hq).eLpNorm_ne_top,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top (elemMonomialOp γ δ β μ f).measurable.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq_pos.ne',
    ENNReal.rpow_one]

/-- Every `L^q` seminorm (`1 ≤ q`) on `ElemSchwartz m n r F` is bounded by a multiple of a finite
supremum of supremum seminorms. -/
theorem exists_elemLpSeminorm_le_finset_sup (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ) :
    ∃ (S : Finset ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ))) (C : ℝ≥0),
      elemLpSeminorm m n r F hq γ β δ μ ≤
        C • S.sup (fun idx ↦ elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) := by
  obtain ⟨S, C, hle⟩ := exists_eLpNorm_elemMonomialOp_le m n r F hq γ β δ μ
  refine ⟨S, C, fun f ↦ ?_⟩
  change ENNReal.toReal
      (eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) (modelHaarMeasure m n r F)) ≤
    (C : ℝ) * S.sup (fun idx ↦ elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) f
  have hnn := mul_nonneg C.coe_nonneg (apply_nonneg
    (S.sup (fun idx ↦ elemSupSeminorm m n r F idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)) f)
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle f)

private lemma elem_slice_integral_rpow_le (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ' β' : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    {S_T : Finset (Fin n → ℕ)} {C_T : (Fin n → ℕ) → ℝ} (hC_T : ∀ μ' ∈ S_T, 0 < C_T μ')
    (hT : ∀ g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n),
      (⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ g z‖) ^ q ≤
        ∑ μ' ∈ S_T, C_T μ' * ∫ w : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' g w‖ ^ q)
    (f : ElemSchwartz m n r F) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    ∫ y : Fin m → ℝ,
        (realMonomialNorm γ' y * intMonomialNorm δ a *
          ‖elemPartialDeriv β' μ f (y, z, a, b)‖) ^ q ≤
      ∑ μ' ∈ S_T, C_T μ' * (elemLpSeminorm m n r F hq γ' β' δ μ' f) ^ q := by
  have hq_pos : 0 < q := by linarith
  let fμ : ElemSchwartz m n r F := elemPartialDerivLM 0 μ f
  have hfμ_deriv (y : Fin m → ℝ) :
      euclidPartialDeriv β' (fμ.realSlice z a b) y = elemPartialDeriv β' μ f (y, z, a, b) := by
    rw [ElemSchwartz.euclidPartialDeriv_realSlice]
    change elemRealPartialDeriv β' (elemPartialDeriv 0 μ f) (y, z, a, b) = _
    simp [elemPartialDeriv]
  have hy_int : Integrable (fun y : Fin m → ℝ ↦
      (realMonomialNorm γ' y * intMonomialNorm δ a *
        ‖elemPartialDeriv β' μ f (y, z, a, b)‖) ^ q) volume := by
    let ψ : 𝓢(Fin m → ℝ, ℂ) := euclidMonomialOp γ' β' (fμ.realSlice z a b)
    have hmem : MemLp ψ (ENNReal.ofReal q) volume :=
      ψ.memLp (ENNReal.ofReal q) volume
    have hnorm_int : Integrable (fun y : Fin m → ℝ ↦ ‖ψ y‖ ^ q) volume := by
      have hi := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hq_pos.le] at hi
    have hfun : (fun y : Fin m → ℝ ↦
        (realMonomialNorm γ' y * intMonomialNorm δ a *
          ‖elemPartialDeriv β' μ f (y, z, a, b)‖) ^ q) =
        fun y ↦ (intMonomialNorm δ a) ^ q * ‖ψ y‖ ^ q := by
      funext y
      have hψy : ‖ψ y‖ = realMonomialNorm γ' y * ‖elemPartialDeriv β' μ f (y, z, a, b)‖ := by
        simp [ψ, euclidMonomialOp_apply, hfμ_deriv y]
      rw [hψy, ← Real.mul_rpow (intMonomialNorm_nonneg _ _)
        (mul_nonneg (realMonomialNorm_nonneg _ _) (norm_nonneg _))]
      congr 1; ring
    rw [hfun]; exact hnorm_int.const_mul _
  have hpt_y (y : Fin m → ℝ) :
      ENNReal.ofReal ((realMonomialNorm γ' y * intMonomialNorm δ a *
          ‖elemPartialDeriv β' μ f (y, z, a, b)‖) ^ q) ≤
        ∑ μ' ∈ S_T, ENNReal.ofReal (C_T μ') * ∫⁻ w : UnitAddTorus (Fin n),
          ∑' a' : Fin r → ℤ, ∑ b' : F, ‖elemMonomialOp γ' δ β' μ' f (y, w, a', b')‖ₑ ^ q := by
    let fβ : ElemSchwartz m n r F := elemPartialDerivLM β' 0 f
    let gy : TorusSchwartz n := fβ.torusSlice y a b
    have hgy_deriv (μ' : Fin n → ℕ) (w : UnitAddTorus (Fin n)) :
        torusPartialDeriv μ' gy w = elemPartialDeriv β' μ' f (y, w, a, b) := by
      rw [ElemSchwartz.torusPartialDeriv_torusSlice]
      change elemTorusPartialDeriv μ' (elemPartialDeriv β' 0 f) (y, w, a, b) = _
      simp only [elemPartialDeriv, elemTorusPartialDeriv_zero]
      exact (congrFun (elemRealPartialDeriv_comm_elemTorusPartialDeriv f.smooth β' μ')
        (y, w, a, b)).symm
    have hsup : ‖elemPartialDeriv β' μ f (y, z, a, b)‖ ^ q ≤
        (⨆ w : UnitAddTorus (Fin n), ‖torusPartialDeriv μ gy w‖) ^ q := by
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
      rw [← hgy_deriv μ z, ← torusSupSeminorm_apply n μ gy]
      exact norm_torusPartialDeriv_le_torusSupSeminorm n μ gy z
    have hw0 := mul_nonneg (realMonomialNorm_nonneg γ' y) (intMonomialNorm_nonneg δ a)
    have htorus_real :
        (realMonomialNorm γ' y * intMonomialNorm δ a *
          ‖elemPartialDeriv β' μ f (y, z, a, b)‖) ^ q ≤
        ∑ μ' ∈ S_T, C_T μ' * ∫ w : UnitAddTorus (Fin n),
          (realMonomialNorm γ' y * intMonomialNorm δ a *
            ‖elemPartialDeriv β' μ' f (y, w, a, b)‖) ^ q := by
      calc (realMonomialNorm γ' y * intMonomialNorm δ a *
              ‖elemPartialDeriv β' μ f (y, z, a, b)‖) ^ q
          = (realMonomialNorm γ' y * intMonomialNorm δ a) ^ q *
              ‖elemPartialDeriv β' μ f (y, z, a, b)‖ ^ q := Real.mul_rpow hw0 (norm_nonneg _)
        _ ≤ (realMonomialNorm γ' y * intMonomialNorm δ a) ^ q *
              ∑ μ' ∈ S_T, C_T μ' * ∫ w : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' gy w‖ ^ q :=
            mul_le_mul_of_nonneg_left (hsup.trans (hT gy gy.smooth')) (Real.rpow_nonneg hw0 _)
        _ = ∑ μ' ∈ S_T, C_T μ' * ∫ w : UnitAddTorus (Fin n),
              (realMonomialNorm γ' y * intMonomialNorm δ a *
                ‖elemPartialDeriv β' μ' f (y, w, a, b)‖) ^ q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ' _ ↦ ?_
            rw [mul_left_comm, ← integral_const_mul]
            exact congrArg _ (integral_congr_ae (.of_forall fun w ↦ by
              dsimp only; rw [← Real.mul_rpow hw0 (norm_nonneg _), hgy_deriv μ' w]))
    refine (ENNReal.ofReal_le_ofReal htorus_real).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun μ' hμ' ↦ mul_nonneg (hC_T μ' hμ').le
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (mul_nonneg hw0 (norm_nonneg _)) _))]
    refine Finset.sum_le_sum fun μ' hμ' ↦ ?_
    rw [ENNReal.ofReal_mul (hC_T μ' hμ').le]; gcongr
    have hint_w : Integrable (fun w : UnitAddTorus (Fin n) ↦
        (realMonomialNorm γ' y * intMonomialNorm δ a *
          ‖elemPartialDeriv β' μ' f (y, w, a, b)‖) ^ q) volume :=
      ((continuous_const.mul ((elemPartialDerivLM β' μ' f).torusSlice y a b).continuous.norm
        |>.rpow_const fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (.of_compactSpace _))
    rw [ofReal_integral_eq_lintegral_ofReal hint_w
      (.of_forall fun _ ↦ Real.rpow_nonneg (mul_nonneg hw0 (norm_nonneg _)) _)]
    refine lintegral_mono fun w ↦ ?_
    rw [show ENNReal.ofReal ((realMonomialNorm γ' y * intMonomialNorm δ a *
          ‖elemPartialDeriv β' μ' f (y, w, a, b)‖) ^ q) =
        ‖elemMonomialOp γ' δ β' μ' f (y, w, a, b)‖ₑ ^ q by
      rw [← ofReal_norm, elemMonomialOp_apply, norm_mul, norm_mul, norm_realMonomial,
        norm_intMonomial,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hw0 (norm_nonneg _)) hq_pos.le]]
    exact (Finset.single_le_sum (f := fun b' : F ↦ ‖elemMonomialOp γ' δ β' μ' f (y, w, a, b')‖ₑ ^ q)
      (fun _ _ ↦ bot_le) (Finset.mem_univ b)).trans
        (le_tsum
          (f := fun a' : Fin r → ℤ ↦ ∑ b' : F, ‖elemMonomialOp γ' δ β' μ' f (y, w, a', b')‖ₑ ^ q)
          a)
  have hmeas_term (μ' : Fin n → ℕ) :
      Measurable fun y : Fin m → ℝ ↦
        ENNReal.ofReal (C_T μ') * ∫⁻ w : UnitAddTorus (Fin n), ∑' a' : Fin r → ℤ, ∑ b' : F,
          ‖elemMonomialOp γ' δ β' μ' f (y, w, a', b')‖ₑ ^ q :=
    measurable_const.mul (Measurable.tsum fun a' ↦ Finset.measurable_sum Finset.univ fun b' _ ↦
      ((elemMonomialOp γ' δ β' μ' f).smooth.continuous_slice a'
        b').measurable.eNorm.pow_const q).lintegral_prod_right'
  have hrhs_nn : 0 ≤ ∑ μ' ∈ S_T, C_T μ' * (elemLpSeminorm m n r F hq γ' β' δ μ' f) ^ q :=
    Finset.sum_nonneg fun μ' hμ' ↦ mul_nonneg (hC_T μ' hμ').le
      (Real.rpow_nonneg (apply_nonneg _ _) _)
  refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hy_int (.of_forall fun _ ↦ Real.rpow_nonneg
    (mul_nonneg (mul_nonneg (realMonomialNorm_nonneg _ _) (intMonomialNorm_nonneg _ _))
      (norm_nonneg _)) _)]
  calc ∫⁻ y : Fin m → ℝ, ENNReal.ofReal ((realMonomialNorm γ' y * intMonomialNorm δ a *
          ‖elemPartialDeriv β' μ f (y, z, a, b)‖) ^ q)
      ≤ ∫⁻ y : Fin m → ℝ, ∑ μ' ∈ S_T, ENNReal.ofReal (C_T μ') * ∫⁻ w : UnitAddTorus (Fin n),
          ∑' a' : Fin r → ℤ, ∑ b' : F, ‖elemMonomialOp γ' δ β' μ' f (y, w, a', b')‖ₑ ^ q :=
        lintegral_mono hpt_y
    _ = ∑ μ' ∈ S_T, ENNReal.ofReal (C_T μ') * ∫⁻ y : Fin m → ℝ, ∫⁻ w : UnitAddTorus (Fin n),
          ∑' a' : Fin r → ℤ, ∑ b' : F, ‖elemMonomialOp γ' δ β' μ' f (y, w, a', b')‖ₑ ^ q := by
        rw [lintegral_finsetSum _ fun μ' _ ↦ hmeas_term μ']
        exact Finset.sum_congr rfl fun μ' _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∑ μ' ∈ S_T, ENNReal.ofReal (C_T μ') *
          ENNReal.ofReal ((elemLpSeminorm m n r F hq γ' β' δ μ' f) ^ q) :=
        Finset.sum_congr rfl fun μ' _ ↦ by
          rw [← lintegral_modelHaarMeasure
            ((elemMonomialOp γ' δ β' μ' f).measurable.eNorm.pow_const q),
            ofReal_elemLpSeminorm_rpow]
    _ = ENNReal.ofReal (∑ μ' ∈ S_T, C_T μ' * (elemLpSeminorm m n r F hq γ' β' δ μ' f) ^ q) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun μ' hμ' ↦
          mul_nonneg (hC_T μ' hμ').le (Real.rpow_nonneg (apply_nonneg _ _) _))]
        exact Finset.sum_congr rfl fun μ' hμ' ↦ (ENNReal.ofReal_mul (hC_T μ' hμ').le).symm

private lemma elemSupSeminorm_le_of_lp_bound (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    {S_E : Finset ((Fin m → ℕ) × (Fin m → ℕ))} {C_E : (Fin m → ℕ) × (Fin m → ℕ) → ℝ}
    (hC_E : ∀ p ∈ S_E, 0 < C_E p)
    (hE : ∀ (g : 𝓢(Fin m → ℝ, ℂ)) (x : Fin m → ℝ),
      realMonomialNorm γ x * ‖euclidPartialDeriv β g x‖ ≤
        ∑ p ∈ S_E, C_E p *
          (∫ y : Fin m → ℝ, (realMonomialNorm p.1 y * ‖euclidPartialDeriv p.2 g y‖) ^ q) ^ q⁻¹)
    {S_T : Finset (Fin n → ℕ)} {C_T : (Fin n → ℕ) → ℝ} (hC_T : ∀ μ' ∈ S_T, 0 < C_T μ')
    (hT : ∀ g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n),
      (⨆ z : UnitAddTorus (Fin n), ‖torusPartialDeriv μ g z‖) ^ q ≤
        ∑ μ' ∈ S_T, C_T μ' * ∫ w : UnitAddTorus (Fin n), ‖torusPartialDeriv μ' g w‖ ^ q)
    (f : ElemSchwartz m n r F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM_lp : ∀ p ∈ S_E, ∀ μ' ∈ S_T, elemLpSeminorm m n r F hq p.1 p.2 δ μ' f ≤ M) :
    elemSupSeminorm m n r F γ β δ μ f ≤
      ((∑ p ∈ S_E, C_E p) * (∑ μ' ∈ S_T, C_T μ') ^ q⁻¹) * M := by
  have hq_pos : 0 < q := by linarith
  let K_T_pow : ℝ := ∑ μ' ∈ S_T, C_T μ'
  have hKT_nn : 0 ≤ K_T_pow := Finset.sum_nonneg fun μ' hμ' ↦ (hC_T μ' hμ').le
  let K_T : ℝ := K_T_pow ^ q⁻¹
  let K_E : ℝ := ∑ p ∈ S_E, C_E p
  have hKE_nn : 0 ≤ K_E := Finset.sum_nonneg fun p hp ↦ (hC_E p hp).le
  refine elemSupSeminorm_le_bound m n r F γ β δ μ f
    (mul_nonneg (mul_nonneg hKE_nn (Real.rpow_nonneg hKT_nn _)) hM0) ?_
  rintro ⟨x, z, a, b⟩
  let fμ : ElemSchwartz m n r F := elemPartialDerivLM 0 μ f
  have hfμ_deriv (β' : Fin m → ℕ) (y : Fin m → ℝ) :
      euclidPartialDeriv β' (fμ.realSlice z a b) y = elemPartialDeriv β' μ f (y, z, a, b) := by
    rw [ElemSchwartz.euclidPartialDeriv_realSlice]
    change elemRealPartialDeriv β' (elemPartialDeriv 0 μ f) (y, z, a, b) = _
    simp [elemPartialDeriv]
  have hE' := hE (fμ.realSlice z a b) x; rw [hfμ_deriv β x] at hE'
  have hterm_le (p : (Fin m → ℕ) × (Fin m → ℕ)) (hp : p ∈ S_E) :
      (∫ y : Fin m → ℝ, (realMonomialNorm p.1 y * intMonomialNorm δ a *
          ‖elemPartialDeriv p.2 μ f (y, z, a, b)‖) ^ q) ^ q⁻¹ ≤ K_T * M := by
    have hint_nn : 0 ≤ ∫ y : Fin m → ℝ,
        (realMonomialNorm p.1 y * intMonomialNorm δ a *
          ‖elemPartialDeriv p.2 μ f (y, z, a, b)‖) ^ q :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (mul_nonneg (mul_nonneg
        (realMonomialNorm_nonneg _ _) (intMonomialNorm_nonneg _ _)) (norm_nonneg _)) _
    have hle2 : ∑ μ' ∈ S_T, C_T μ' * (elemLpSeminorm m n r F hq p.1 p.2 δ μ' f) ^ q ≤
        K_T_pow * M ^ q :=
      (Finset.sum_le_sum fun μ' hμ' ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (apply_nonneg _ _) (hM_lp p hp μ' hμ') hq_pos.le) (hC_T μ' hμ').le).trans_eq
        (Finset.sum_mul _ _ _).symm
    calc (∫ y : Fin m → ℝ, (realMonomialNorm p.1 y * intMonomialNorm δ a *
            ‖elemPartialDeriv p.2 μ f (y, z, a, b)‖) ^ q) ^ q⁻¹
        ≤ (K_T_pow * M ^ q) ^ q⁻¹ := Real.rpow_le_rpow hint_nn
          ((elem_slice_integral_rpow_le m n r F hq p.1 p.2 δ μ hC_T hT f z a b).trans hle2)
          (inv_nonneg.mpr hq_pos.le)
      _ = K_T * M := by
          rw [Real.mul_rpow hKT_nn (Real.rpow_nonneg hM0 _), Real.rpow_rpow_inv hM0 hq_pos.ne']
  have hpull (p : (Fin m → ℕ) × (Fin m → ℕ)) :
      intMonomialNorm δ a *
        (∫ y : Fin m → ℝ,
          (realMonomialNorm p.1 y * ‖euclidPartialDeriv p.2 (fμ.realSlice z a b) y‖) ^ q) ^ q⁻¹ =
      (∫ y : Fin m → ℝ,
        (realMonomialNorm p.1 y * intMonomialNorm δ a *
          ‖elemPartialDeriv p.2 μ f (y, z, a, b)‖) ^ q) ^ q⁻¹ := by
    have hda := intMonomialNorm_nonneg δ a
    have hint_nn : 0 ≤ ∫ y : Fin m → ℝ,
        (realMonomialNorm p.1 y * ‖euclidPartialDeriv p.2 (fμ.realSlice z a b) y‖) ^ q :=
      integral_nonneg fun _ ↦
        Real.rpow_nonneg (mul_nonneg (realMonomialNorm_nonneg _ _) (norm_nonneg _)) _
    conv_lhs => rw [← Real.rpow_rpow_inv hda hq_pos.ne']
    rw [← Real.mul_rpow (Real.rpow_nonneg hda _) hint_nn, ← integral_const_mul]
    exact congrArg (· ^ q⁻¹) (integral_congr_ae (.of_forall fun y ↦ by
      dsimp only
      rw [← Real.mul_rpow hda (mul_nonneg (realMonomialNorm_nonneg _ _) (norm_nonneg _)),
        hfμ_deriv p.2 y]; congr 1; ring))
  calc realMonomialNorm γ x * intMonomialNorm δ a * ‖elemPartialDeriv β μ f (x, z, a, b)‖
      = intMonomialNorm δ a * (realMonomialNorm γ x * ‖elemPartialDeriv β μ f (x, z, a, b)‖) := by
        ring
    _ ≤ intMonomialNorm δ a * ∑ p ∈ S_E, C_E p *
          (∫ y : Fin m → ℝ,
            (realMonomialNorm p.1 y * ‖euclidPartialDeriv p.2 (fμ.realSlice z a b) y‖) ^ q) ^ q⁻¹ :=
        mul_le_mul_of_nonneg_left hE' (intMonomialNorm_nonneg δ a)
    _ = ∑ p ∈ S_E, C_E p *
          (∫ y : Fin m → ℝ,
            (realMonomialNorm p.1 y * intMonomialNorm δ a *
              ‖elemPartialDeriv p.2 μ f (y, z, a, b)‖) ^ q) ^ q⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← hpull p]; ring
    _ ≤ ∑ p ∈ S_E, C_E p * (K_T * M) :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hterm_le p hp) (hC_E p hp).le
    _ = (K_E * K_T) * M := by rw [← Finset.sum_mul, mul_assoc]

/-- **Forward `L^∞`-by-`L^q` domination on `ElemSchwartz m n r F`:** every monomial-weighted
supremum seminorm is bounded by a multiple of a finite supremum of `L^q` seminorms (`1 ≤ q`). -/
theorem exists_elemSupSeminorm_le_finset_sup_lp (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ) :
    ∃ (S : Finset ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ))) (C : ℝ≥0),
      elemSupSeminorm m n r F γ β δ μ ≤
        C • S.sup (fun idx ↦ elemLpSeminorm m n r F hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) := by
  classical
  obtain ⟨S_E, C_E, hC_E, hE⟩ :=
    exists_norm_monomial_euclidPartialDeriv_le_sum_integral_rpow m hq γ β
  obtain ⟨S_T, C_T, hC_T, hT⟩ :=
    exists_rpow_iSup_torusPartialDeriv_le_sum_integral n hq μ
  let S : Finset ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
    (S_E ×ˢ S_T).image fun pμ ↦ (pμ.1.1, pμ.1.2, δ, pμ.2)
  let lpFam : SeminormFamily ℂ (ElemSchwartz m n r F)
      ((Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ)) :=
    fun idx ↦ elemLpSeminorm m n r F hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  have hKT_nn : 0 ≤ ∑ μ' ∈ S_T, C_T μ' := Finset.sum_nonneg fun μ' hμ' ↦ (hC_T μ' hμ').le
  have hKE_nn : 0 ≤ ∑ p ∈ S_E, C_E p := Finset.sum_nonneg fun p hp ↦ (hC_E p hp).le
  refine ⟨S, ⟨(∑ p ∈ S_E, C_E p) * (∑ μ' ∈ S_T, C_T μ') ^ q⁻¹,
      mul_nonneg hKE_nn (Real.rpow_nonneg hKT_nn _)⟩, fun f ↦
    elemSupSeminorm_le_of_lp_bound m n r F hq γ β δ μ hC_E hE hC_T hT f
      (apply_nonneg (S.sup lpFam) f) fun p hp μ' hμ' ↦ ?_⟩
  have hmem : (p.1, p.2, δ, μ') ∈ S :=
    Finset.mem_image.mpr ⟨(p, μ'), Finset.mem_product.mpr ⟨hp, hμ'⟩, rfl⟩
  exact le_finset_sup_seminorm_apply lpFam hmem f

/-- **Equivalence of `L^q` and supremum seminorms on `ElemSchwartz m n r F`:** for every `1 ≤ q`,
the family of `L^q` seminorms `elemLpSeminorm` generates the canonical locally convex topology on
`ElemSchwartz m n r F`. -/
theorem withSeminorms_elemLpSeminorm (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) :
    WithSeminorms
      (fun idx : (Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ) ↦
        elemLpSeminorm m n r F hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) :=
  (withSeminorms_elemSupSeminorm m n r F).congr
    (fun idx ↦ exists_elemLpSeminorm_le_finset_sup m n r F hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
    (fun idx ↦
      exists_elemSupSeminorm_le_finset_sup_lp m n r F hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)

/-! ### 3. Haar-measure scaling invariance -/

/-- Scaling `modelHaarMeasure m n r F` by a nonzero `c : ℝ≥0` scales the `L^q` norm of
`elemMonomialOp γ δ β μ f` by `(c : ℝ) ^ q⁻¹`. -/
theorem elemLpSeminorm_smul_measure (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    {c : ℝ≥0} (hc : c ≠ 0) (f : ElemSchwartz m n r F) :
    ENNReal.toReal
      (eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) (c • modelHaarMeasure m n r F)) =
    (c : ℝ) ^ q⁻¹ * elemLpSeminorm m n r F hq γ β δ μ f := by
  have hq_pos : 0 < q := by linarith
  rw [eLpNorm_smul_measure_of_ne_zero' hc, ENNReal.toReal_ofReal hq_pos.le, ENNReal.smul_def,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_rpow, elemLpSeminorm_apply]

/-- For any positive scaling `c : ℝ≥0` (`c ≠ 0`), the `L^q` seminorms with respect to
`c • modelHaarMeasure m n r F` generate the canonical locally convex topology on
`ElemSchwartz m n r F`. -/
theorem withSeminorms_smul_elemLpSeminorm (m n r : ℕ) (F : Type*)
    [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {q : ℝ} (hq : 1 ≤ q) {c : ℝ≥0} (hc : c ≠ 0) :
    WithSeminorms
      (fun idx : (Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ) ↦
        (c ^ q⁻¹) • elemLpSeminorm m n r F hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) := by
  have hcr : c ^ q⁻¹ ≠ 0 := fun h0 ↦
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)) _).ne'
      (by exact_mod_cast h0)
  refine (withSeminorms_elemLpSeminorm m n r F hq).congr
    (fun idx ↦ ⟨{idx}, c ^ q⁻¹, fun _ ↦ by simp⟩)
    fun idx ↦ ⟨{idx}, (c ^ q⁻¹)⁻¹, fun f ↦ ?_⟩
  simp only [Seminorm.comp_apply, LinearMap.id_apply, Finset.sup_singleton, smul_apply,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv]
  rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hcr)).ne', one_mul]

/-- The monomial-weighted `L^q` seminorm (`1 ≤ q`) on `ElemSchwartz m n r F` with respect to an
arbitrary additive Haar measure `ν` on `ModelGroup m n r F`. -/
noncomputable def elemHaarLpSeminorm (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ) :
    Seminorm ℂ (ElemSchwartz m n r F) :=
  let _ : BorelSpace (ModelGroup m n r F) := borelSpace_modelGroup m n r F
  let _ : Measure.IsAddHaarMeasure (modelHaarMeasure m n r F) :=
    isAddHaarMeasure_modelHaarMeasure m n r F
  let c : ℝ≥0 := Measure.addHaarScalarFactor ν (modelHaarMeasure m n r F)
  (c ^ q⁻¹) • elemLpSeminorm m n r F hq γ β δ μ

/-- For any additive Haar measure `ν` on `ModelGroup m n r F`, `elemHaarLpSeminorm` evaluates to
`ENNReal.toReal (eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) ν)`. -/
@[simp, grind =]
theorem elemHaarLpSeminorm_apply (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q) (γ β : Fin m → ℕ) (δ : Fin r → ℕ) (μ : Fin n → ℕ)
    (f : ElemSchwartz m n r F) :
    elemHaarLpSeminorm m n r F ν hq γ β δ μ f =
      ENNReal.toReal (eLpNorm (elemMonomialOp γ δ β μ f) (ENNReal.ofReal q) ν) := by
  have _ : BorelSpace (ModelGroup m n r F) := borelSpace_modelGroup m n r F
  have _ : Measure.IsAddHaarMeasure (modelHaarMeasure m n r F) :=
    isAddHaarMeasure_modelHaarMeasure m n r F
  set c : ℝ≥0 := Measure.addHaarScalarFactor ν (modelHaarMeasure m n r F)
  have hc : c ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν (modelHaarMeasure m n r F)).ne'
  conv_rhs => rw [Measure.isAddLeftInvariant_eq_smul ν (modelHaarMeasure m n r F)]
  rw [elemLpSeminorm_smul_measure m n r F hq γ β δ μ hc f]
  simp [elemHaarLpSeminorm, c, NNReal.smul_def, smul_eq_mul, NNReal.coe_rpow]

/-- **Haar-measure invariance of the `L^q` topology on `ElemSchwartz m n r F`:** for every
additive Haar measure `ν` on `ModelGroup m n r F` and every `1 ≤ q`, the `L^q(ν)` seminorm family
generates the canonical locally convex topology on `ElemSchwartz m n r F`. -/
theorem withSeminorms_elemHaarLpSeminorm (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure (ModelGroup m n r F)) [Measure.IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 ≤ q) :
    WithSeminorms
      (fun idx : (Fin m → ℕ) × (Fin m → ℕ) × (Fin r → ℕ) × (Fin n → ℕ) ↦
        elemHaarLpSeminorm m n r F ν hq idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) := by
  have _ : BorelSpace (ModelGroup m n r F) := borelSpace_modelGroup m n r F
  have _ : Measure.IsAddHaarMeasure (modelHaarMeasure m n r F) :=
    isAddHaarMeasure_modelHaarMeasure m n r F
  exact withSeminorms_smul_elemLpSeminorm m n r F hq
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν (modelHaarMeasure m n r F)).ne'

end LpSeminorm

end SchwartzBruhat
