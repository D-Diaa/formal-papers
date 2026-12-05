/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PolyLaplacian.Basic
public import PaperLib.Geometry.Riemannian.SphereMoments
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import Mathlib.Algebra.Polynomial.Eval.Defs
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Spherical Poly-Laplacian Commutator Identities and Height Multipliers

Establishes under standard Lean axioms the higher-order commutator of the iterated nonnegative
Laplace–Beltrami operator `(-Δ)^k` on the round unit sphere `Sⁿ = Metric.sphere (0 : E) 1`
(`Module.finrank ℝ E = n + 1`) with linear height functions `h_a(q) = ⟪a, q⟫_ℝ`, together with
bounded height-multiplication operators on `SobolevHp0`:

1. **Recursive commutator polynomials** (`sphereCommP`, `sphereCommR`, `evalNegLaplaceSphere`):
   `P_0 = 1`, `R_0 = 0`, `P_{k+1} = (X + n) P_k + 2 X R_k`, `R_{k+1} = 2 P_k + (X - n + 2) R_k`,
   with `natDegree (P_k) = k`, `degree (R_k) < k`, and `(P_k).coeff k = 1`.
2. **Polarized Bochner and spherical commutator** (`sphereHeight`,
   `laplaceBeltrami_inner_mgradient_sphereHeight`, `iteratedNegLaplaceBeltrami_sphereHeight_mul`,
   `sum_sphereHeight_mul_iteratedNegLaplaceBeltrami`): `(-Δ)^k (h_a w) = h_a P_k(-Δ) w -
   ⟪∇h_a, ∇(R_k(-Δ) w)⟫` and `∑_i h_{b_i} (-Δ)^k(h_{b_i} w) = P_k(-Δ) w`.
3. **Bounded height multipliers on `SmoothCompactSupport` and `SobolevHp0`** (`smoothHeightMul`,
   `SobolevHp0.heightMul`, `sum_polyDirichletForm_heightMul_eq`, `sum_massForm_heightMul_eq`).
-/

public section

open Bundle CovariantDerivative MeasureTheory Metric Module Polynomial Set TauCeti
  TauCeti.Manifold TopologicalSpace
open PaperLib.Geometry.Riemannian (hessian_inner_coe_sphere inner_mgradient_inner_coe_sphere
  laplaceBeltrami_inner_coe_sphere)
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section
namespace Manifold

/-! ### Section 1: Recursive Commutator Polynomials -/
section CommutatorPolynomials
private def sphereCommPair (n : ℕ) : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let (p, r) := sphereCommPair n k
    ((Polynomial.X + Polynomial.C (n : ℝ)) * p + (2 : Polynomial ℝ) * Polynomial.X * r,
      (2 : Polynomial ℝ) * p + (Polynomial.X - Polynomial.C (n : ℝ) + (2 : Polynomial ℝ)) * r)

/-- Recursive polynomial `P_k(X)` in `(-Δ)^k (h_a w) = h_a P_k(-Δ) w - ⟪∇h_a, ∇(R_k(-Δ) w)⟫`. -/
def sphereCommP (n k : ℕ) : Polynomial ℝ := (sphereCommPair n k).1

/-- Recursive polynomial `R_k(X)` in `(-Δ)^k (h_a w) = h_a P_k(-Δ) w - ⟪∇h_a, ∇(R_k(-Δ) w)⟫`. -/
def sphereCommR (n k : ℕ) : Polynomial ℝ := (sphereCommPair n k).2

@[simp, grind =] lemma sphereCommP_zero (n : ℕ) : sphereCommP n 0 = 1 := (rfl)

@[simp, grind =] lemma sphereCommR_zero (n : ℕ) : sphereCommR n 0 = 0 := (rfl)

@[simp, grind =] lemma sphereCommP_succ (n k : ℕ) :
    sphereCommP n (k + 1) = (Polynomial.X + Polynomial.C (n : ℝ)) * sphereCommP n k +
      (2 : Polynomial ℝ) * Polynomial.X * sphereCommR n k := (rfl)

@[simp, grind =] lemma sphereCommR_succ (n k : ℕ) :
    sphereCommR n (k + 1) = (2 : Polynomial ℝ) * sphereCommP n k +
      (Polynomial.X - Polynomial.C (n : ℝ) + (2 : Polynomial ℝ)) * sphereCommR n k := (rfl)

lemma sphereCommP_one (n : ℕ) : sphereCommP n 1 = Polynomial.X + Polynomial.C (n : ℝ) := by
  simp [sphereCommP_succ]

lemma sphereCommR_one (n : ℕ) : sphereCommR n 1 = 2 := by simp [sphereCommR_succ]

lemma sphereCommP_two (n : ℕ) : sphereCommP n 2 =
    (Polynomial.X + Polynomial.C (n : ℝ)) ^ 2 + (4 : Polynomial ℝ) * Polynomial.X := by
  rw [sphereCommP_succ, sphereCommP_one, sphereCommR_one,
    show (4 : Polynomial ℝ) = 2 * 2 by norm_num]; ring

lemma sphereCommR_two (n : ℕ) : sphereCommR n 2 = (4 : Polynomial ℝ) * (Polynomial.X + 1) := by
  rw [sphereCommR_succ, sphereCommP_one, sphereCommR_one,
    show (4 : Polynomial ℝ) = 2 * 2 by norm_num]; ring

private lemma degree_X_add_C_le (c : ℝ) :
    (Polynomial.X + Polynomial.C c).degree ≤ (1 : WithBot ℕ) :=
  (Polynomial.degree_add_le _ _).trans
    (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))

private lemma degree_two_mul_X_le :
    ((2 : Polynomial ℝ) * Polynomial.X).degree ≤ (1 : WithBot ℕ) := by
  rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]
  exact (Polynomial.degree_mul_le _ _).trans
    ((add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans (by simp))

private lemma degree_sphereComm_bounds (n : ℕ) :
    ∀ k : ℕ, (sphereCommP n k).degree ≤ (k : WithBot ℕ) ∧
      (∀ m : ℕ, k = m + 1 → (sphereCommR n k).degree ≤ (m : WithBot ℕ))
  | 0 => ⟨by simp, fun _ hm ↦ by omega⟩
  | k + 1 => by
    obtain ⟨ihP, ihR⟩ := degree_sphereComm_bounds n k
    have hXR_le : ∀ q : Polynomial ℝ, q.degree ≤ (1 : WithBot ℕ) →
        (q * sphereCommR n k).degree ≤ (k : WithBot ℕ) := fun q hq ↦ by
      rcases k with _ | m
      · simp
      · exact (Polynomial.degree_mul_le _ _).trans
          ((add_le_add hq (ihR m rfl)).trans_eq (by push_cast; ring))
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [sphereCommP_succ]
      exact (Polynomial.degree_add_le _ _).trans (max_le
        ((Polynomial.degree_mul_le _ _).trans
          ((add_le_add (degree_X_add_C_le _) ihP).trans_eq (by push_cast; ring)))
        ((hXR_le _ degree_two_mul_X_le).trans (WithBot.coe_le_coe.mpr (Nat.le_succ k))))
    · obtain rfl : m = k := by omega
      rw [sphereCommR_succ]
      refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
      · rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]
        exact (Polynomial.degree_mul_le _ _).trans
          ((add_le_add Polynomial.degree_C_le ihP).trans_eq (zero_add _))
      · rw [show Polynomial.X - Polynomial.C (n : ℝ) + (2 : Polynomial ℝ) =
            Polynomial.X + Polynomial.C (2 - (n : ℝ)) by
          rw [show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, sub_eq_add_neg,
            ← Polynomial.C_neg, add_assoc, ← Polynomial.C_add]; congr 2; ring]
        exact hXR_le _ (degree_X_add_C_le _)

theorem degree_sphereCommP_le (n k : ℕ) : (sphereCommP n k).degree ≤ (k : WithBot ℕ) :=
  (degree_sphereComm_bounds n k).1

theorem natDegree_sphereCommP_le (n k : ℕ) : (sphereCommP n k).natDegree ≤ k :=
  Polynomial.natDegree_le_of_degree_le (degree_sphereCommP_le n k)

theorem degree_sphereCommR_succ_le (n k : ℕ) :
    (sphereCommR n (k + 1)).degree ≤ (k : WithBot ℕ) :=
  (degree_sphereComm_bounds n (k + 1)).2 k rfl

theorem degree_sphereCommR_lt (n k : ℕ) : (sphereCommR n k).degree < (k : WithBot ℕ) := by
  rcases k with _ | m
  · simp
  · exact (degree_sphereCommR_succ_le n m).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))

theorem degree_sphereCommR_le (n k : ℕ) : (sphereCommR n k).degree ≤ (k : WithBot ℕ) :=
  (degree_sphereCommR_lt n k).le

theorem natDegree_sphereCommR_succ_le (n k : ℕ) : (sphereCommR n (k + 1)).natDegree ≤ k :=
  Polynomial.natDegree_le_of_degree_le (degree_sphereCommR_succ_le n k)

theorem natDegree_sphereCommR_le (n k : ℕ) : (sphereCommR n k).natDegree ≤ k - 1 := by
  rcases k with _ | m
  · simp
  · simpa using natDegree_sphereCommR_succ_le n m

/-- The top coefficient `(sphereCommP n k).coeff k` equals `1` for all `n, k : ℕ`. -/
@[simp] theorem coeff_sphereCommP_self (n k : ℕ) : (sphereCommP n k).coeff k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP0 : (sphereCommP n k).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((degree_sphereCommP_le n k).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k)))
    have hR0 : (sphereCommR n k).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (degree_sphereCommR_lt n k)
    rw [sphereCommP_succ, add_mul, show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl, mul_assoc,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih, hP0, hR0]; ring

/-- The polynomial `sphereCommP n k` has exact `natDegree` equal to `k`. -/
@[simp] theorem natDegree_sphereCommP (n k : ℕ) : (sphereCommP n k).natDegree = k :=
  le_antisymm (natDegree_sphereCommP_le n k)
    (Polynomial.le_natDegree_of_ne_zero (by rw [coeff_sphereCommP_self]; exact one_ne_zero))

end CommutatorPolynomials

/-! ### Section 2: Polynomial Evaluation in `-Δ`, Polarized Bochner, and Spherical Commutator -/

section PointwiseCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear height function `h_a(q) = ⟪a, q⟫_ℝ` on the unit sphere `Sⁿ ⊆ E`. -/
def sphereHeight (a : E) (q : Metric.sphere (0 : E) 1) : ℝ := ⟪a, (q : E)⟫_ℝ

theorem sphereHeight_def (a : E) :
    sphereHeight a = fun q : Metric.sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ := (rfl)

@[simp, grind =] lemma sphereHeight_apply (a : E) (q : Metric.sphere (0 : E) 1) :
    sphereHeight a q = ⟪a, (q : E)⟫_ℝ := (rfl)

lemma sphereHeight_zero (q : Metric.sphere (0 : E) 1) : sphereHeight (0 : E) q = 0 := by simp

lemma sphereHeight_add (a b : E) (q : Metric.sphere (0 : E) 1) :
    sphereHeight (a + b) q = sphereHeight a q + sphereHeight b q := inner_add_left a b (q : E)

lemma sphereHeight_smul (c : ℝ) (a : E) (q : Metric.sphere (0 : E) 1) :
    sphereHeight (c • a) q = c * sphereHeight a q := real_inner_smul_left a (q : E) c

lemma continuous_sphereHeight (a : E) : Continuous (sphereHeight a) :=
  (innerSL ℝ a).continuous.comp continuous_subtype_val

lemma abs_sphereHeight_le_norm (a : E) (q : Metric.sphere (0 : E) 1) :
    |sphereHeight a q| ≤ ‖a‖ :=
  (abs_real_inner_le_norm a (q : E)).trans_eq (by rw [norm_eq_of_mem_sphere q, mul_one])

/-- Pointwise evaluation of a polynomial `P(-Δ)` in the nonnegative spherical Laplacian on `Sⁿ`. -/
def evalNegLaplaceSphere (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] (P : Polynomial ℝ)
    (w : Metric.sphere (0 : E) 1 → ℝ) (q : Metric.sphere (0 : E) 1) : ℝ :=
  P.sum fun m c ↦ c * iteratedNegLaplaceBeltrami (𝓡 n) m w q

variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

lemma contMDiff_sphereHeight (a : E) : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (sphereHeight a) :=
  ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

lemma inner_mgradient_sphereHeight (a b : E) (q : Metric.sphere (0 : E) 1) :
    ⟪mgradient (𝓡 n) (sphereHeight a) q, mgradient (𝓡 n) (sphereHeight b) q⟫_ℝ =
      ⟪a, b⟫_ℝ - sphereHeight a q * sphereHeight b q := inner_mgradient_inner_coe_sphere a b q

lemma norm_mgradient_sphereHeight_sq (a : E) (q : Metric.sphere (0 : E) 1) :
    ‖mgradient (𝓡 n) (sphereHeight a) q‖ ^ 2 = ‖a‖ ^ 2 - sphereHeight a q ^ 2 :=
  norm_mgradient_inner_coe_sphere_sq a q

lemma hessian_sphereHeight (a : E) (q : Metric.sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) q) :
    hessian (𝓡 n) (sphereHeight a) q u v = -sphereHeight a q * ⟪u, v⟫_ℝ :=
  hessian_inner_coe_sphere a q u v

@[simp] lemma laplaceBeltrami_sphereHeight (a : E) (q : Metric.sphere (0 : E) 1) :
    laplaceBeltrami (𝓡 n) (sphereHeight a) q = -(n : ℝ) * sphereHeight a q :=
  laplaceBeltrami_inner_coe_sphere a q

theorem evalNegLaplaceSphere_def (P : Polynomial ℝ) (w : Metric.sphere (0 : E) 1 → ℝ) :
    evalNegLaplaceSphere n P w =
      fun q ↦ P.sum fun m c ↦ c * iteratedNegLaplaceBeltrami (𝓡 n) m w q := (rfl)

@[simp] lemma evalNegLaplaceSphere_zero (w : Metric.sphere (0 : E) 1 → ℝ)
    (q : Metric.sphere (0 : E) 1) : evalNegLaplaceSphere n 0 w q = 0 := by
  simp [evalNegLaplaceSphere]

@[simp] lemma evalNegLaplaceSphere_C (c : ℝ) (w : Metric.sphere (0 : E) 1 → ℝ)
    (q : Metric.sphere (0 : E) 1) :
    evalNegLaplaceSphere n (Polynomial.C c) w q = c * w q := by simp [evalNegLaplaceSphere]

@[simp] lemma evalNegLaplaceSphere_one (w : Metric.sphere (0 : E) 1 → ℝ)
    (q : Metric.sphere (0 : E) 1) : evalNegLaplaceSphere n 1 w q = w q := by
  rw [← Polynomial.C_1, evalNegLaplaceSphere_C, one_mul]

lemma evalNegLaplaceSphere_add (P Q : Polynomial ℝ) (w : Metric.sphere (0 : E) 1 → ℝ)
    (q : Metric.sphere (0 : E) 1) :
    evalNegLaplaceSphere n (P + Q) w q =
      evalNegLaplaceSphere n P w q + evalNegLaplaceSphere n Q w q :=
  Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

lemma evalNegLaplaceSphere_eq_sum_range (P : Polynomial ℝ) {r : ℕ} (hr : P.natDegree ≤ r)
    (w : Metric.sphere (0 : E) 1 → ℝ) (q : Metric.sphere (0 : E) 1) :
    evalNegLaplaceSphere n P w q =
      ∑ m ∈ Finset.range (r + 1), P.coeff m * iteratedNegLaplaceBeltrami (𝓡 n) m w q :=
  Polynomial.sum_over_range' P (f := fun m c ↦ c * iteratedNegLaplaceBeltrami (𝓡 n) m w q)
    (fun _ ↦ zero_mul _) (r + 1) (Nat.lt_succ_of_le hr)

lemma evalNegLaplaceSphere_C_mul (c : ℝ) (P : Polynomial ℝ) (w : Metric.sphere (0 : E) 1 → ℝ)
    (q : Metric.sphere (0 : E) 1) :
    evalNegLaplaceSphere n (Polynomial.C c * P) w q = c * evalNegLaplaceSphere n P w q := by
  rw [evalNegLaplaceSphere_eq_sum_range (Polynomial.C c * P)
      (Polynomial.natDegree_C_mul_le c P) w q,
    evalNegLaplaceSphere_eq_sum_range P le_rfl w q, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Polynomial.coeff_C_mul, mul_assoc]

lemma contMDiff_evalNegLaplaceSphere {w : Metric.sphere (0 : E) 1 → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w) (P : Polynomial ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (evalNegLaplaceSphere n P w) := by
  rw [show evalNegLaplaceSphere n P w =
      fun q ↦ ∑ m ∈ P.support, P.coeff m * iteratedNegLaplaceBeltrami (𝓡 n) m w q by
    ext q; simp [evalNegLaplaceSphere, Polynomial.sum_def]]
  exact ContMDiff.sum fun m _ ↦ contMDiff_const.mul (contMDiff_iteratedNegLaplaceBeltrami hw m)

lemma hasCompactSupport_evalNegLaplaceSphere {w : Metric.sphere (0 : E) 1 → ℝ}
    (hw : HasCompactSupport w) (P : Polynomial ℝ) :
    HasCompactSupport (evalNegLaplaceSphere n P w) := by
  convert HasCompactSupport.finset_sum (s := P.support) (fun m _ ↦
    (hasCompactSupport_iteratedNegLaplaceBeltrami (I := 𝓡 n) hw m).mul_left
      (f := fun _ ↦ P.coeff m)) using 1
  ext q; simp [evalNegLaplaceSphere, Polynomial.sum_def, Finset.sum_apply]

private lemma laplaceBeltrami_finsetSum_sphere {ι : Type*} (s : Finset ι)
    (f : ι → Metric.sphere (0 : E) 1 → ℝ) (hf : ∀ i ∈ s, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f i))
    (q : Metric.sphere (0 : E) 1) :
    laplaceBeltrami (𝓡 n) (fun y ↦ ∑ i ∈ s, f i y) q =
      ∑ i ∈ s, laplaceBeltrami (𝓡 n) (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laplaceBeltrami_const]
  | insert a s ha ih =>
    have hfs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun y ↦ ∑ i ∈ s, f i y) :=
      ContMDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y from
        funext fun _ ↦ Finset.sum_insert ha,
      laplaceBeltrami_add (𝓡 n) ((hf a (Finset.mem_insert_self a s)).of_le (by simp))
        (hfs.of_le (by simp)) q,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

lemma evalNegLaplaceSphere_X_mul {w : Metric.sphere (0 : E) 1 → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w) (P : Polynomial ℝ) (q : Metric.sphere (0 : E) 1) :
    evalNegLaplaceSphere n (Polynomial.X * P) w q =
      -laplaceBeltrami (𝓡 n) (evalNegLaplaceSphere n P w) q := by
  let d := P.natDegree
  have hdX : (Polynomial.X * P).natDegree ≤ d + 1 :=
    Polynomial.natDegree_mul_le.trans_eq (by rw [Polynomial.natDegree_X, add_comm])
  rw [evalNegLaplaceSphere_eq_sum_range (Polynomial.X * P) hdX w q, Finset.sum_range_succ']
  simp only [Polynomial.coeff_X_mul_zero, zero_mul, add_zero, Polynomial.coeff_X_mul]
  rw [show evalNegLaplaceSphere n P w =
      fun y ↦ ∑ m ∈ Finset.range (d + 1), P.coeff m * iteratedNegLaplaceBeltrami (𝓡 n) m w y from
        funext fun y ↦ evalNegLaplaceSphere_eq_sum_range P le_rfl w y,
    laplaceBeltrami_finsetSum_sphere (Finset.range (d + 1))
      (fun m y ↦ P.coeff m * iteratedNegLaplaceBeltrami (𝓡 n) m w y)
      (fun m _ ↦ contMDiff_const.mul (contMDiff_iteratedNegLaplaceBeltrami hw m)) q,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (fun y ↦ P.coeff m * iteratedNegLaplaceBeltrami (𝓡 n) m w y) =
      P.coeff m • iteratedNegLaplaceBeltrami (𝓡 n) m w from rfl,
    laplaceBeltrami_smul (𝓡 n) (P.coeff m)
      ((contMDiff_iteratedNegLaplaceBeltrami hw m).of_le (by simp)) q,
    iteratedNegLaplaceBeltrami_succ]; ring

/-- **Polarized Bochner formula for height gradients on the round sphere**:
`Δ ⟪∇h_a, ∇g⟫ = -2 h_a Δg + ⟪∇h_a, ∇(Δg)⟫ + (n - 2) ⟪∇h_a, ∇g⟫`. -/
theorem laplaceBeltrami_inner_mgradient_sphereHeight {g : Metric.sphere (0 : E) 1 → ℝ}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ g) (a : E) (q : Metric.sphere (0 : E) 1) :
    laplaceBeltrami (𝓡 n)
        (fun y ↦ ⟪mgradient (𝓡 n) (sphereHeight a) y, mgradient (𝓡 n) g y⟫_ℝ) q =
      -2 * sphereHeight a q * laplaceBeltrami (𝓡 n) g q +
        ⟪mgradient (𝓡 n) (sphereHeight a) q, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) g) q⟫_ℝ +
        ((n : ℝ) - 2) * ⟪mgradient (𝓡 n) (sphereHeight a) q, mgradient (𝓡 n) g q⟫_ℝ := by
  set h := sphereHeight a
  have hh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ h := contMDiff_sphereHeight a
  have hhg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (h + g) := hh.add hg
  set F_in : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ⟪mgradient (𝓡 n) h y, mgradient (𝓡 n) g y⟫_ℝ
  set F_hg : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ‖mgradient (𝓡 n) (h + g) y‖ ^ 2
  set F_h : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ‖mgradient (𝓡 n) h y‖ ^ 2
  set F_g : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ‖mgradient (𝓡 n) g y‖ ^ 2
  have hpol_fun : (2 : ℝ) • F_in = F_hg - F_h - F_g := by
    ext y; simp only [F_in, F_hg, F_h, F_g, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      mgradient_add (hh.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)),
      Pi.add_apply, norm_add_sq_real]; ring
  have hs_in : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F_in :=
    contMDiff_inner_mgradient (n := ∞) (by simpa using hh) (by simpa using hg)
  have hs_hg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F_hg :=
    contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hhg)
  have hs_h : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F_h :=
    contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hh)
  have hs_g : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F_g :=
    contMDiff_norm_sq_mgradient (n := ∞) (by simpa using hg)
  have hs_sub : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (F_hg - F_h) := hs_hg.sub hs_h
  have hlhs : 2 * laplaceBeltrami (𝓡 n) F_in q =
      laplaceBeltrami (𝓡 n) F_hg q - laplaceBeltrami (𝓡 n) F_h q - laplaceBeltrami (𝓡 n) F_g q := by
    rw [← laplaceBeltrami_smul (𝓡 n) 2 (hs_in.of_le (by simp)) q, hpol_fun,
      laplaceBeltrami_sub (𝓡 n) (hs_sub.of_le (by simp)) (hs_g.of_le (by simp)) q,
      laplaceBeltrami_sub (𝓡 n) (hs_hg.of_le (by simp)) (hs_h.of_le (by simp)) q]
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) q)
  rw [show F_hg = fun y ↦ ‖mgradient (𝓡 n) (h + g) y‖ ^ 2 from rfl,
    show F_h = fun y ↦ ‖mgradient (𝓡 n) h y‖ ^ 2 from rfl,
    show F_g = fun y ↦ ‖mgradient (𝓡 n) g y‖ ^ 2 from rfl,
    laplaceBeltrami_norm_sq_mgradient hhg q b, laplaceBeltrami_norm_sq_mgradient hh q b,
    laplaceBeltrami_norm_sq_mgradient hg q b] at hlhs
  have hhess : ∑ i, ∑ j, hessian (𝓡 n) (h + g) q (b i) (b j) ^ 2 -
        ∑ i, ∑ j, hessian (𝓡 n) h q (b i) (b j) ^ 2 -
        ∑ i, ∑ j, hessian (𝓡 n) g q (b i) (b j) ^ 2 =
      -2 * h q * laplaceBeltrami (𝓡 n) g q := by
    rw [show ∑ i, ∑ j, hessian (𝓡 n) (h + g) q (b i) (b j) ^ 2 -
          ∑ i, ∑ j, hessian (𝓡 n) h q (b i) (b j) ^ 2 -
          ∑ i, ∑ j, hessian (𝓡 n) g q (b i) (b j) ^ 2 =
        2 * ∑ i, ∑ j, hessian (𝓡 n) h q (b i) (b j) * hessian (𝓡 n) g q (b i) (b j) by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum,
        hessian_add (𝓡 n) (hh.of_le (by simp)) (hg.of_le (by simp)) q]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      laplaceBeltrami_eq_sum_hessian (𝓡 n) g q b,
      show ∑ i, ∑ j, hessian (𝓡 n) h q (b i) (b j) * hessian (𝓡 n) g q (b i) (b j) =
          -h q * ∑ i, hessian (𝓡 n) g q (b i) (b i) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrow : ∀ j, hessian (𝓡 n) h q (b i) (b j) * hessian (𝓡 n) g q (b i) (b j) =
            if i = j then -h q * hessian (𝓡 n) g q (b i) (b i) else 0 := fun j ↦ by
          rw [hessian_sphereHeight a q (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]
          split_ifs with hij <;> [subst hij; skip] <;> ring
        simp [hrow]]; ring
  have hdh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡 n) h) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) le_rfl hh
  have hdg : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡 n) g) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) le_rfl hg
  have hmv : mvfderiv (𝓡 n) (laplaceBeltrami (𝓡 n) (h + g)) q (mgradient (𝓡 n) (h + g) q) -
        mvfderiv (𝓡 n) (laplaceBeltrami (𝓡 n) h) q (mgradient (𝓡 n) h q) -
        mvfderiv (𝓡 n) (laplaceBeltrami (𝓡 n) g) q (mgradient (𝓡 n) g q) =
      -(n : ℝ) * ⟪mgradient (𝓡 n) h q, mgradient (𝓡 n) g q⟫_ℝ +
        ⟪mgradient (𝓡 n) h q, mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) g) q⟫_ℝ := by
    rw [← inner_mgradient, ← inner_mgradient, ← inner_mgradient,
      show laplaceBeltrami (𝓡 n) (h + g) = laplaceBeltrami (𝓡 n) h + laplaceBeltrami (𝓡 n) g from
        funext fun y ↦ laplaceBeltrami_add (𝓡 n) (hh.of_le (by simp)) (hg.of_le (by simp)) y,
      mgradient_add (hdh.mdifferentiable (by simp)) (hdg.mdifferentiable (by simp)),
      mgradient_add (hh.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)),
      show laplaceBeltrami (𝓡 n) h = (-(n : ℝ)) • h from funext (laplaceBeltrami_sphereHeight a),
      mgradient_smul]
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_comm (mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) g) q) (mgradient (𝓡 n) h q)]; ring
  have hric : (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).ricciTensor q
          (mgradient (𝓡 n) (h + g) q) (mgradient (𝓡 n) (h + g) q) -
        (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).ricciTensor q
          (mgradient (𝓡 n) h q) (mgradient (𝓡 n) h q) -
        (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).ricciTensor q
          (mgradient (𝓡 n) g q) (mgradient (𝓡 n) g q) =
      2 * ((n : ℝ) - 1) * ⟪mgradient (𝓡 n) h q, mgradient (𝓡 n) g q⟫_ℝ := by
    rw [ricciTensor_sphere, ricciTensor_sphere, ricciTensor_sphere,
      mgradient_add (hh.mdifferentiable (by simp)) (hg.mdifferentiable (by simp))]
    simp only [Pi.add_apply, inner_add_left, inner_add_right,
      real_inner_comm (mgradient (𝓡 n) g q) (mgradient (𝓡 n) h q)]; ring
  linarith

/-- **Iterated spherical poly-Laplacian commutator identity**: for every smooth `w : Sⁿ → ℝ`,
`(-Δ)^k (h_a w) = h_a P_k(-Δ) w - ⟪∇h_a, ∇(R_k(-Δ) w)⟫`. -/
theorem iteratedNegLaplaceBeltrami_sphereHeight_mul {w : Metric.sphere (0 : E) 1 → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w) (a : E) (k : ℕ) (q : Metric.sphere (0 : E) 1) :
    iteratedNegLaplaceBeltrami (𝓡 n) k (fun y ↦ sphereHeight a y * w y) q =
      sphereHeight a q * evalNegLaplaceSphere n (sphereCommP n k) w q -
        ⟪mgradient (𝓡 n) (sphereHeight a) q,
          mgradient (𝓡 n) (evalNegLaplaceSphere n (sphereCommR n k) w) q⟫_ℝ := by
  induction k generalizing q with
  | zero =>
    rw [show evalNegLaplaceSphere n (sphereCommR n 0) w = fun _ ↦ 0 from funext fun _ ↦ by simp,
      mgradient_const]; simp
  | succ k ih =>
    set Pw := evalNegLaplaceSphere n (sphereCommP n k) w
    set Rw := evalNegLaplaceSphere n (sphereCommR n k) w
    have hPw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ Pw := contMDiff_evalNegLaplaceSphere hw (sphereCommP n k)
    have hRw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ Rw := contMDiff_evalNegLaplaceSphere hw (sphereCommR n k)
    have hh : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (sphereHeight a) := contMDiff_sphereHeight a
    set G : Metric.sphere (0 : E) 1 → ℝ :=
      fun y ↦ ⟪mgradient (𝓡 n) (sphereHeight a) y, mgradient (𝓡 n) Rw y⟫_ℝ
    have hgrad_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ G :=
      contMDiff_inner_mgradient (n := ∞) (by simpa using hh) (by simpa using hRw)
    have hmul_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (sphereHeight a * Pw) := hh.mul hPw
    rw [iteratedNegLaplaceBeltrami_succ,
      show iteratedNegLaplaceBeltrami (𝓡 n) k (fun y ↦ sphereHeight a y * w y) =
          sphereHeight a * Pw - G from funext ih]
    dsimp only
    rw [laplaceBeltrami_sub (𝓡 n) (hmul_smooth.of_le (by simp)) (hgrad_smooth.of_le (by simp)) q,
      laplaceBeltrami_mul (𝓡 n) (hh.of_le (by simp)) (hPw.of_le (by simp)) q,
      laplaceBeltrami_sphereHeight a q,
      show G = fun y ↦ ⟪mgradient (𝓡 n) (sphereHeight a) y, mgradient (𝓡 n) Rw y⟫_ℝ from rfl,
      laplaceBeltrami_inner_mgradient_sphereHeight hRw a q]
    have h2 : (2 : Polynomial ℝ) = Polynomial.C 2 := rfl
    have hP_succ : evalNegLaplaceSphere n (sphereCommP n (k + 1)) w q =
        -laplaceBeltrami (𝓡 n) Pw q + (n : ℝ) * Pw q - 2 * laplaceBeltrami (𝓡 n) Rw q := by
      rw [sphereCommP_succ, add_mul, h2, mul_assoc, evalNegLaplaceSphere_add,
        evalNegLaplaceSphere_add, evalNegLaplaceSphere_X_mul hw, evalNegLaplaceSphere_C_mul,
        evalNegLaplaceSphere_C_mul, evalNegLaplaceSphere_X_mul hw]; ring
    have hR_succ : evalNegLaplaceSphere n (sphereCommR n (k + 1)) w =
        (2 : ℝ) • Pw + (-laplaceBeltrami (𝓡 n) Rw) + (2 - (n : ℝ)) • Rw := by
      ext y
      rw [sphereCommR_succ, show Polynomial.X - Polynomial.C (n : ℝ) + (2 : Polynomial ℝ) =
            Polynomial.X + Polynomial.C (2 - (n : ℝ)) by
          rw [h2, sub_eq_add_neg, ← Polynomial.C_neg, add_assoc, ← Polynomial.C_add]; congr 2; ring,
        add_mul, h2, evalNegLaplaceSphere_add, evalNegLaplaceSphere_add, evalNegLaplaceSphere_C_mul,
        evalNegLaplaceSphere_X_mul hw, evalNegLaplaceSphere_C_mul]
      dsimp only [Pw, Rw, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    have hdRw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (laplaceBeltrami (𝓡 n) Rw) :=
      contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) le_rfl hRw
    have h2Pw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ((2 : ℝ) • Pw) := contMDiff_const.mul hPw
    have hndRw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (-laplaceBeltrami (𝓡 n) Rw) := hdRw.neg
    have h12 : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ((2 : ℝ) • Pw + (-laplaceBeltrami (𝓡 n) Rw)) :=
      h2Pw.add hndRw
    have h3 : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ((2 - (n : ℝ)) • Rw) := contMDiff_const.mul hRw
    have hgrad_R : mgradient (𝓡 n) (evalNegLaplaceSphere n (sphereCommR n (k + 1)) w) q =
        (2 : ℝ) • mgradient (𝓡 n) Pw q - mgradient (𝓡 n) (laplaceBeltrami (𝓡 n) Rw) q +
          (2 - (n : ℝ)) • mgradient (𝓡 n) Rw q := by
      rw [hR_succ, mgradient_add (h12.mdifferentiable (by simp)) (h3.mdifferentiable (by simp)),
        mgradient_add (h2Pw.mdifferentiable (by simp)) (hndRw.mdifferentiable (by simp))]
      simp only [Pi.add_apply, mgradient_smul, Pi.smul_apply, mgradient_neg, sub_eq_add_neg]
    rw [hP_succ, hgrad_R]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring

section OrthonormalBasisPointwise

variable {ι : Type*} [Fintype ι]

omit [Fact (Module.finrank ℝ E = n + 1)] in
/-- Partition of unity `∑ i, h_{b_i}(q)² = 1` on `Sⁿ` for any orthonormal basis `b` of `E`. -/
theorem sum_sphereHeight_sq (b : OrthonormalBasis ι ℝ E) (q : Metric.sphere (0 : E) 1) :
    ∑ i : ι, sphereHeight (b i) q ^ 2 = 1 := by
  rw [show ∑ i : ι, sphereHeight (b i) q ^ 2 = ∑ i : ι, ⟪(q : E), b i⟫_ℝ * ⟪b i, (q : E)⟫_ℝ from
      Finset.sum_congr rfl fun i _ ↦ by rw [sphereHeight_apply, real_inner_comm (b i) (q : E), sq],
    b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow]

/-- Pointwise cancellation `∑ i, h_{b_i}(q) • ∇h_{b_i}(q) = 0` on `Sⁿ` for an ONB `b` of `E`. -/
theorem sum_sphereHeight_smul_mgradient_sphereHeight (b : OrthonormalBasis ι ℝ E)
    (q : Metric.sphere (0 : E) 1) :
    ∑ i : ι, sphereHeight (b i) q • mgradient (𝓡 n) (sphereHeight (b i)) q = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [sum_inner, inner_zero_left, show ∑ i : ι,
      ⟪sphereHeight (b i) q • mgradient (𝓡 n) (sphereHeight (b i)) q, v⟫_ℝ =
      ∑ i : ι, ⟪(q : E), b i⟫_ℝ *
        ⟪b i, mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q v⟫_ℝ from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_left, inner_mgradient, sphereHeight_def, mvfderiv_inner_coe_sphere]
      dsimp only; rw [real_inner_comm (b i) (q : E)],
    b.sum_inner_mul_inner, inner_coe_mvfderiv_subtypeVal_sphere]

/-- Parseval identity `∑ i, ⟪∇h_{b_i}(q), v⟫² = ‖v‖²` on `T_q Sⁿ` for an ONB `b` of `E`. -/
theorem sum_inner_mgradient_sphereHeight_sq (b : OrthonormalBasis ι ℝ E)
    (q : Metric.sphere (0 : E) 1) (v : TangentSpace (𝓡 n) q) :
    ∑ i : ι, ⟪mgradient (𝓡 n) (sphereHeight (b i)) q, v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  set w : E := mvfderiv (𝓡 n) ((↑) : Metric.sphere (0 : E) 1 → E) q v
  rw [show ∑ i : ι, ⟪mgradient (𝓡 n) (sphereHeight (b i)) q, v⟫_ℝ ^ 2 =
      ∑ i : ι, ⟪w, b i⟫_ℝ * ⟪b i, w⟫_ℝ from Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_mgradient, sphereHeight_def, mvfderiv_inner_coe_sphere,
          real_inner_comm w (b i), sq],
    b.sum_inner_mul_inner, real_inner_self_eq_norm_sq, norm_tangentSpace_sphere]

/-- Pointwise trace `∑ i, ‖∇h_{b_i}(q)‖² = n` on `Sⁿ` for any orthonormal basis `b` of `E`. -/
theorem sum_norm_mgradient_sphereHeight_sq (b : OrthonormalBasis ι ℝ E)
    (q : Metric.sphere (0 : E) 1) :
    ∑ i : ι, ‖mgradient (𝓡 n) (sphereHeight (b i)) q‖ ^ 2 = (n : ℝ) := by
  have hfr : Module.finrank ℝ E = n + 1 := Fact.out
  have _ : FiniteDimensional ℝ E :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; exact Nat.succ_pos n)
  have hcard : Fintype.card ι = n + 1 := (Module.finrank_eq_card_basis b.toBasis).symm.trans hfr
  rw [show ∑ i : ι, ‖mgradient (𝓡 n) (sphereHeight (b i)) q‖ ^ 2 =
      ∑ i : ι, ((1 : ℝ) - sphereHeight (b i) q ^ 2) from Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_mgradient_sphereHeight_sq, b.orthonormal.1 i, one_pow],
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
    sum_sphereHeight_sq]; push_cast; ring

/-- Pointwise ONB commutator trace `∑ i, h_{b_i}(q) (-Δ)^k(h_{b_i} w)(q) = (P_k(-Δ) w)(q)`. -/
theorem sum_sphereHeight_mul_iteratedNegLaplaceBeltrami (b : OrthonormalBasis ι ℝ E)
    {w : Metric.sphere (0 : E) 1 → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w) (k : ℕ)
    (q : Metric.sphere (0 : E) 1) :
    ∑ i : ι, sphereHeight (b i) q *
        iteratedNegLaplaceBeltrami (𝓡 n) k (fun y ↦ sphereHeight (b i) y * w y) q =
      evalNegLaplaceSphere n (sphereCommP n k) w q := by
  have hterm : ∀ i : ι, sphereHeight (b i) q *
        iteratedNegLaplaceBeltrami (𝓡 n) k (fun y ↦ sphereHeight (b i) y * w y) q =
      sphereHeight (b i) q ^ 2 * evalNegLaplaceSphere n (sphereCommP n k) w q -
        ⟪sphereHeight (b i) q • mgradient (𝓡 n) (sphereHeight (b i)) q,
          mgradient (𝓡 n) (evalNegLaplaceSphere n (sphereCommR n k) w) q⟫_ℝ := fun i ↦ by
    rw [iteratedNegLaplaceBeltrami_sphereHeight_mul hw (b i) k q, mul_sub, ← mul_assoc, ← sq,
      real_inner_smul_left]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← sum_inner,
    sum_sphereHeight_sq, sum_sphereHeight_smul_mgradient_sphereHeight, one_mul, inner_zero_left,
    sub_zero]

end OrthonormalBasisPointwise
end PointwiseCommutator

/-! ### Section 3: Bounded Height Multipliers on `SmoothCompactSupport` and `SobolevHp0` -/

private lemma memLp_bdd_mul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {φ : X → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hbdd : ∀ x, |φ x| ≤ B) (f : Lp ℝ 2 μ) : MemLp (fun x ↦ φ x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hbdd x) (norm_nonneg _))

private def bddContinuousMulLp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) {φ : X → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ x, |φ x| ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_bdd_mul hφ hbdd f).toLp (fun x ↦ φ x * f x)
      map_add' f g := Lp.ext <| by
        filter_upwards [(memLp_bdd_mul hφ hbdd (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_bdd_mul hφ hbdd f).toLp _) ((memLp_bdd_mul hφ hbdd g).toLp _),
          (memLp_bdd_mul hφ hbdd f).coeFn_toLp, (memLp_bdd_mul hφ hbdd g).coeFn_toLp,
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' c f := Lp.ext <| by
        filter_upwards [(memLp_bdd_mul hφ hbdd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bdd_mul hφ hbdd f).toLp _),
          (memLp_bdd_mul hφ hbdd f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    B fun f ↦ by
      set g := (memLp_bdd_mul hφ hbdd f).toLp (fun x ↦ φ x * f x)
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        ← sq_le_sq₀ (norm_nonneg g) (mul_nonneg hB (norm_nonneg f)), mul_pow,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      have h1 : ∫ x, ⟪g x, g x⟫_ℝ ∂μ = ∫ x, (φ x * f x) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_bdd_mul hφ hbdd f).coeFn_toLp] with x hx
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
      have h2 : ∫ x, ⟪f x, f x⟫_ℝ ∂μ = ∫ x, f x ^ 2 ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      rw [h1, h2, ← integral_const_mul]
      refine integral_mono (memLp_bdd_mul hφ hbdd f).integrable_sq
        ((Lp.memLp f).integrable_sq.const_mul (B ^ 2)) fun x ↦ ?_
      dsimp only; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((hbdd x).trans_eq (abs_of_nonneg hB).symm)) (sq_nonneg (f x))

private lemma bddContinuousMulLp_coeFn {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) {φ : X → ℝ} (hφ : Continuous φ) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ x, |φ x| ≤ B) (f : Lp ℝ 2 μ) :
    bddContinuousMulLp μ hφ hB hbdd f =ᵐ[μ] fun x ↦ φ x * f x :=
  (memLp_bdd_mul hφ hbdd f).coeFn_toLp

section HeightMultipliers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- Bilinear multiplication map `(a, u) ↦ h_a · u` on `SmoothCompactSupport (𝓡 n) Ω`. -/
def smoothHeightMul (Ω : Opens (Metric.sphere (0 : E) 1)) :
    E →ₗ[ℝ] SmoothCompactSupport (𝓡 n) Ω →ₗ[ℝ] SmoothCompactSupport (𝓡 n) Ω where
  toFun a :=
    { toFun u := ⟨⟨fun q ↦ sphereHeight a q * u q, (contMDiff_sphereHeight a).mul u.contMDiff⟩,
        mem_smoothCompactSupport_iff.mpr
          ⟨u.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans u.tsupport_subset⟩⟩
      map_add' u v := SmoothCompactSupport.ext fun q ↦ mul_add (sphereHeight a q) (u q) (v q)
      map_smul' c u := SmoothCompactSupport.ext fun q ↦ mul_left_comm (sphereHeight a q) c (u q) }
  map_add' a b := LinearMap.ext fun u ↦ SmoothCompactSupport.ext fun q ↦ by
    change sphereHeight (a + b) q * u q = sphereHeight a q * u q + sphereHeight b q * u q
    rw [sphereHeight_add, add_mul]
  map_smul' c a := LinearMap.ext fun u ↦ SmoothCompactSupport.ext fun q ↦ by
    change sphereHeight (c • a) q * u q = c * (sphereHeight a q * u q)
    rw [sphereHeight_smul, mul_assoc]

@[simp, grind =] lemma smoothHeightMul_apply (Ω : Opens (Metric.sphere (0 : E) 1)) (a : E)
    (u : SmoothCompactSupport (𝓡 n) Ω) (q : Metric.sphere (0 : E) 1) :
    smoothHeightMul Ω a u q = sphereHeight a q * u q := (rfl)

lemma smoothHeightMul_coe (Ω : Opens (Metric.sphere (0 : E) 1)) (a : E)
    (u : SmoothCompactSupport (𝓡 n) Ω) :
    ((smoothHeightMul Ω a u : SmoothCompactSupport (𝓡 n) Ω) : Metric.sphere (0 : E) 1 → ℝ) =
      fun q ↦ sphereHeight a q * u q := (rfl)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- ONB order-`r` energy trace `∑ i, E_r(h_{b_i} u, h_{b_i} u) = ∑_{m=0}^r (P_r).coeff m E_m`. -/
theorem sum_orderEnergyBilinForm_smoothHeightMul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (Ω : Opens (Metric.sphere (0 : E) 1)) (r : ℕ)
    (u : SmoothCompactSupport (𝓡 n) Ω) :
    ∑ i : ι, orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω (b i) u)
        (smoothHeightMul Ω (b i) u) =
      ∑ m ∈ Finset.range (r + 1),
        (sphereCommP n r).coeff m * orderEnergyBilinForm (𝓡 n) Ω m u u := by
  let μ := riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1)
  have hint_i : ∀ i : ι, Integrable
      (fun q ↦ u q * (sphereHeight (b i) q *
        iteratedNegLaplaceBeltrami (𝓡 n) r
          (smoothHeightMul (n := n) Ω (b i) u : Metric.sphere (0 : E) 1 → ℝ) q)) μ := fun i ↦
    (u.continuous.mul ((continuous_sphereHeight (b i)).mul
      (contMDiff_iteratedNegLaplaceBeltrami (smoothHeightMul (n := n) Ω (b i) u).contMDiff r
        ).continuous)).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
  have hlhs : ∑ i : ι, orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω (b i) u)
        (smoothHeightMul Ω (b i) u) =
      ∫ q, u q * evalNegLaplaceSphere n (sphereCommP n r) (u : _ → ℝ) q ∂μ := by
    trans ∑ i : ι, ∫ q, u q * (sphereHeight (b i) q *
        iteratedNegLaplaceBeltrami (𝓡 n) r
          (smoothHeightMul (n := n) Ω (b i) u : Metric.sphere (0 : E) 1 → ℝ) q) ∂μ
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [orderEnergyBilinForm_eq_integral_mul_iteratedNegLaplace]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only; rw [smoothHeightMul_apply]; ring
    · rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
      simp only [← Finset.mul_sum, smoothHeightMul_coe,
        sum_sphereHeight_mul_iteratedNegLaplaceBeltrami b u.contMDiff r q]
  have hexp : (fun q ↦ u q * evalNegLaplaceSphere n (sphereCommP n r) (u : _ → ℝ) q) =
      fun q ↦ ∑ m ∈ Finset.range (r + 1),
        (sphereCommP n r).coeff m * (u q * iteratedNegLaplaceBeltrami (𝓡 n) m (u : _ → ℝ) q) := by
    ext q; rw [evalNegLaplaceSphere_eq_sum_range (sphereCommP n r) (natDegree_sphereCommP_le n r),
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_m : ∀ m ∈ Finset.range (r + 1), Integrable
      (fun q ↦ (sphereCommP n r).coeff m *
        (u q * iteratedNegLaplaceBeltrami (𝓡 n) m (u : _ → ℝ) q)) μ := fun m _ ↦
    (continuous_const.mul (u.continuous.mul
      (contMDiff_iteratedNegLaplaceBeltrami u.contMDiff m).continuous
      )).integrable_of_hasCompactSupport (u.hasCompactSupport.mul_right.mul_left)
  rw [hlhs, hexp, integral_finsetSum _ hint_m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, ← orderEnergyBilinForm_eq_integral_mul_iteratedNegLaplace]

private def sphereHeightOrderConst (n r : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (r + 1), |(sphereCommP n r).coeff m|

private lemma sphereHeightOrderConst_nonneg (n r : ℕ) : 0 ≤ sphereHeightOrderConst n r :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Single-vector smooth order-`r` energy bound obtained via orthonormal basis extension. -/
theorem orderEnergyBilinForm_smoothHeightMul_le (Ω : Opens (Metric.sphere (0 : E) 1))
    (r : ℕ) (a : E) (u : SmoothCompactSupport (𝓡 n) Ω) :
    orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω a u) (smoothHeightMul Ω a u) ≤
      ‖a‖ ^ 2 * (∑ m ∈ Finset.range (r + 1), |(sphereCommP n r).coeff m|) *
        ∑ m ∈ Finset.range (r + 1), orderEnergyBilinForm (𝓡 n) Ω m u u := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · have hnorm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let a₀ : E := ‖a‖⁻¹ • a
    have ha₀_norm : ‖a₀‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
    have ha_eq : a = ‖a‖ • a₀ := by rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    have horth : Orthonormal ℝ ((↑) : ({a₀} : Set E) → E) :=
      ⟨fun x ↦ by rw [Set.mem_singleton_iff.mp x.2]; exact ha₀_norm,
       fun x y hxy ↦ absurd (Subtype.ext (x.2.trans y.2.symm)) hxy⟩
    obtain ⟨s, b, hsub, hb⟩ := horth.exists_orthonormalBasis_extension
    let i₀ : s := ⟨a₀, hsub (Set.mem_singleton a₀)⟩
    let f : s → ℝ := fun i ↦
      orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω (b i) u) (smoothHeightMul Ω (b i) u)
    have hunit : orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω a₀ u)
          (smoothHeightMul Ω a₀ u) ≤
        (∑ m ∈ Finset.range (r + 1), |(sphereCommP n r).coeff m|) *
          ∑ m ∈ Finset.range (r + 1), orderEnergyBilinForm (𝓡 n) Ω m u u := by
      calc orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω a₀ u) (smoothHeightMul Ω a₀ u)
          = f i₀ := by dsimp only [f]; rw [congrFun hb i₀]
        _ ≤ ∑ i : s, f i := Finset.single_le_sum
            (fun i _ ↦ orderEnergyBilinForm_self_nonneg Ω r (smoothHeightMul (n := n) Ω (b i) u))
            (Finset.mem_univ i₀)
        _ = ∑ m ∈ Finset.range (r + 1),
              (sphereCommP n r).coeff m * orderEnergyBilinForm (𝓡 n) Ω m u u :=
            sum_orderEnergyBilinForm_smoothHeightMul b Ω r u
        _ ≤ ∑ m ∈ Finset.range (r + 1), |(sphereCommP n r).coeff m| *
              ∑ j ∈ Finset.range (r + 1), orderEnergyBilinForm (𝓡 n) Ω j u u :=
            Finset.sum_le_sum fun m hm ↦
              (mul_le_mul_of_nonneg_right (le_abs_self _)
                (orderEnergyBilinForm_self_nonneg Ω m u)).trans
                (mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun j _ ↦ orderEnergyBilinForm_self_nonneg Ω j u) hm)
                  (abs_nonneg _))
        _ = (∑ m ∈ Finset.range (r + 1), |(sphereCommP n r).coeff m|) *
              ∑ j ∈ Finset.range (r + 1), orderEnergyBilinForm (𝓡 n) Ω j u u := by
            rw [← Finset.sum_mul]
    rw [show orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω a u) (smoothHeightMul Ω a u) =
        ‖a‖ ^ 2 * orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω a₀ u)
          (smoothHeightMul Ω a₀ u) by
      conv_lhs => rw [ha_eq]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖a‖)

private def preHeightMulHp0 (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (a : E) :
    PreSobolevHp0 (𝓡 n) Ω p →L[ℝ] PreSobolevHp0 (𝓡 n) Ω p :=
  let C : ℝ := ‖a‖ * Real.sqrt (∑ r ∈ Finset.range (p + 1), sphereHeightOrderConst n r)
  LinearMap.mkContinuous
    (PreSobolevHp0.toPre.toLinearMap ∘ₗ smoothHeightMul Ω a ∘ₗ PreSobolevHp0.ofPre.toLinearMap) C
    fun u ↦ by
      obtain ⟨u, rfl⟩ := PreSobolevHp0.toPre.surjective u
      have hsum_pos : 0 ≤ ∑ r ∈ Finset.range (p + 1), sphereHeightOrderConst n r :=
        Finset.sum_nonneg fun r _ ↦ sphereHeightOrderConst_nonneg n r
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg a) (Real.sqrt_nonneg _))
          (norm_nonneg _)), mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [PreSobolevHp0.ofPre_toPre, PreSobolevHp0.inner_toPre, PreSobolevHp0.inner_toPre,
        show C ^ 2 = ‖a‖ ^ 2 * ∑ r ∈ Finset.range (p + 1), sphereHeightOrderConst n r by
          dsimp only [C]; rw [mul_pow, Real.sq_sqrt hsum_pos]]
      calc ∑ r ∈ Finset.range (p + 1),
            orderEnergyBilinForm (𝓡 n) Ω r (smoothHeightMul Ω a u) (smoothHeightMul Ω a u)
          ≤ ∑ r ∈ Finset.range (p + 1),
              ‖a‖ ^ 2 * sphereHeightOrderConst n r *
                ∑ m ∈ Finset.range (p + 1), orderEnergyBilinForm (𝓡 n) Ω m u u :=
            Finset.sum_le_sum fun r hr ↦
              (orderEnergyBilinForm_smoothHeightMul_le Ω r a u).trans
                (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.range_mono (by simp only [Finset.mem_range] at hr; omega))
                    fun m _ _ ↦ orderEnergyBilinForm_self_nonneg Ω m u)
                  (mul_nonneg (sq_nonneg ‖a‖) (sphereHeightOrderConst_nonneg n r)))
        _ = (‖a‖ ^ 2 * ∑ r ∈ Finset.range (p + 1), sphereHeightOrderConst n r) *
              ∑ m ∈ Finset.range (p + 1), orderEnergyBilinForm (𝓡 n) Ω m u u := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]

private def preHeightMulH10 (Ω : Opens (Metric.sphere (0 : E) 1)) (a : E) :
    PreSobolevH10 (𝓡 n) Ω →L[ℝ] PreSobolevH10 (𝓡 n) Ω :=
  let C : ℝ := ‖a‖ * Real.sqrt (sphereHeightOrderConst n 0 + sphereHeightOrderConst n 1)
  LinearMap.mkContinuous
    (PreSobolevH10.toPre.toLinearMap ∘ₗ smoothHeightMul Ω a ∘ₗ PreSobolevH10.ofPre.toLinearMap) C
    fun u ↦ by
      obtain ⟨u, rfl⟩ := PreSobolevH10.toPre.surjective u
      have h01 : 0 ≤ sphereHeightOrderConst n 0 + sphereHeightOrderConst n 1 :=
        add_nonneg (sphereHeightOrderConst_nonneg n 0) (sphereHeightOrderConst_nonneg n 1)
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (norm_nonneg a) (Real.sqrt_nonneg _))
          (norm_nonneg _)), mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [PreSobolevH10.ofPre_toPre, PreSobolevH10.inner_toPre, PreSobolevH10.inner_toPre,
        show C ^ 2 = ‖a‖ ^ 2 * (sphereHeightOrderConst n 0 + sphereHeightOrderConst n 1) by
          dsimp only [C]; rw [mul_pow, Real.sq_sqrt h01],
        ← orderEnergyBilinForm_zero_eq_mass, ← orderEnergyBilinForm_one_eq_dirichlet]
      have hb0 := orderEnergyBilinForm_smoothHeightMul_le Ω 0 a u
      have hb1 := orderEnergyBilinForm_smoothHeightMul_le Ω 1 a u
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hb0 hb1
      have hE1 : 0 ≤ orderEnergyBilinForm (𝓡 n) Ω 1 u u := orderEnergyBilinForm_self_nonneg Ω 1 u
      have hc0 : 0 ≤ ‖a‖ ^ 2 * |(sphereCommP n 0).coeff 0| := by positivity
      dsimp only [sphereHeightOrderConst]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; nlinarith

/-- Continuous height-multiplication operator `w ↦ h_a · w` on `SobolevH10 (𝓡 n) Ω`. -/
def sphereHeightMulH10 (Ω : Opens (Metric.sphere (0 : E) 1)) (a : E) :
    SobolevH10 (𝓡 n) Ω →L[ℝ] SobolevH10 (𝓡 n) Ω :=
  (UniformSpace.Completion.toComplL.comp (preHeightMulH10 Ω a)).fromCompletion

@[simp] theorem sphereHeightMulH10_ofSmoothCompact (Ω : Opens (Metric.sphere (0 : E) 1)) (a : E)
    (u : SmoothCompactSupport (𝓡 n) Ω) :
    sphereHeightMulH10 Ω a (SobolevH10.ofSmoothCompact u) =
      SobolevH10.ofSmoothCompact (smoothHeightMul Ω a u) := by
  rw [sphereHeightMulH10, SobolevH10.ofSmoothCompact_apply, SobolevH10.ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.comp_apply]
  change (((preHeightMulH10 Ω a) (PreSobolevH10.toPre u) : PreSobolevH10 (𝓡 n) Ω) :
    SobolevH10 (𝓡 n) Ω) = _
  congr 1; rw [preHeightMulH10, LinearMap.mkContinuous_apply]; simp

namespace SobolevHp0
/-- Continuous linear height-multiplication operator `w ↦ h_a · w` on `SobolevHp0 (𝓡 n) Ω p`. -/
def heightMul (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (a : E) :
    SobolevHp0 (𝓡 n) Ω p →L[ℝ] SobolevHp0 (𝓡 n) Ω p :=
  (UniformSpace.Completion.toComplL.comp (preHeightMulHp0 Ω p a)).fromCompletion

@[simp] theorem heightMul_ofSmoothCompact (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (a : E)
    (u : SmoothCompactSupport (𝓡 n) Ω) :
    heightMul Ω p a (ofSmoothCompact u) = ofSmoothCompact (smoothHeightMul Ω a u) := by
  rw [heightMul, ofSmoothCompact_apply, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, ContinuousLinearMap.comp_apply]
  change (((preHeightMulHp0 Ω p a) (PreSobolevHp0.toPre u) : PreSobolevHp0 (𝓡 n) Ω p) :
    SobolevHp0 (𝓡 n) Ω p) = _
  congr 1; rw [preHeightMulHp0, LinearMap.mkContinuous_apply]; simp

@[simp] theorem heightMul_zero (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) :
    heightMul (n := n) Ω p (0 : E) = 0 := by
  ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ by simp

theorem heightMul_zero_apply (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ)
    (w : SobolevHp0 (𝓡 n) Ω p) : heightMul Ω p (0 : E) w = 0 := by rw [heightMul_zero, zero_apply]

theorem heightMul_add (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (a b : E) :
    heightMul (n := n) Ω p (a + b) = heightMul (n := n) Ω p a + heightMul (n := n) Ω p b := by
  ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ by simp [map_add]

theorem heightMul_add_apply (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (a b : E)
    (w : SobolevHp0 (𝓡 n) Ω p) :
    heightMul Ω p (a + b) w = heightMul Ω p a w + heightMul Ω p b w := by
  rw [heightMul_add, add_apply]

theorem heightMul_smul (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (c : ℝ) (a : E) :
    heightMul (n := n) Ω p (c • a) = c • heightMul (n := n) Ω p a := by
  ext w; refine induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ by simp [map_smul]

theorem heightMul_smul_apply (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (c : ℝ) (a : E)
    (w : SobolevHp0 (𝓡 n) Ω p) : heightMul Ω p (c • a) w = c • heightMul Ω p a w := by
  rw [heightMul_smul, smul_apply]

theorem heightMul_sum {ι : Type*} (s : Finset ι) (f : ι → E)
    (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) :
    heightMul (n := n) Ω p (∑ i ∈ s, f i) = ∑ i ∈ s, heightMul (n := n) Ω p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, heightMul_add, ih, Finset.sum_insert hi]

theorem heightMul_sum_apply {ι : Type*} (s : Finset ι) (f : ι → E)
    (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (w : SobolevHp0 (𝓡 n) Ω p) :
    heightMul Ω p (∑ i ∈ s, f i) w = ∑ i ∈ s, heightMul Ω p (f i) w := by
  rw [heightMul_sum, FunLike.coe_sum, Finset.sum_apply]

/-- `SobolevHp0.heightMul` intertwines `SobolevHp0.toLp` as a.e. multiplication by `h_a`. -/
theorem toLp_heightMul_ae_eq (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ) (a : E)
    (w : SobolevHp0 (𝓡 n) Ω p) :
    toLp (heightMul Ω p a w) =ᵐ[riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1)]
      fun q ↦ sphereHeight a q * toLp w q := by
  let μ := riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1)
  let T := bddContinuousMulLp μ (continuous_sphereHeight a) (norm_nonneg a)
    (abs_sphereHeight_le_norm a)
  have hT : ∀ f : Lp ℝ 2 μ, T f =ᵐ[μ] fun q ↦ sphereHeight a q * f q :=
    bddContinuousMulLp_coeFn μ (continuous_sphereHeight a) (norm_nonneg a)
      (abs_sphereHeight_le_norm a)
  have heq : toLp (heightMul Ω p a w) = T (toLp w) := by
    induction w using induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h u =>
      rw [heightMul_ofSmoothCompact]; apply Lp.ext
      filter_upwards [toLp_ofSmoothCompact_ae_eq (p := p) (smoothHeightMul Ω a u),
        hT (toLp (p := p) (ofSmoothCompact u)),
        toLp_ofSmoothCompact_ae_eq (p := p) u] with q h1 h2 h3
      rw [h1, smoothHeightMul_apply, h2, h3]
  rw [heq]; exact hT (toLp w)

@[simp] theorem toH10_heightMul (Ω : Opens (Metric.sphere (0 : E) 1)) {p : ℕ} (hp : 1 ≤ p) (a : E)
    (w : SobolevHp0 (𝓡 n) Ω p) :
    toH10 hp (heightMul Ω p a w) = sphereHeightMulH10 Ω a (toH10 hp w) := by
  induction w using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u => rw [heightMul_ofSmoothCompact, toH10_ofSmoothCompact, toH10_ofSmoothCompact,
      sphereHeightMulH10_ofSmoothCompact]
end SobolevHp0

/-- Orthonormal-basis order-`r` energy trace on `SobolevHp0 (𝓡 n) Ω p` (`r ≤ p`). -/
theorem sum_orderEnergyForm_heightMul_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (Ω : Opens (Metric.sphere (0 : E) 1)) {r p : ℕ} (hr : r ≤ p)
    (w : SobolevHp0 (𝓡 n) Ω p) :
    ∑ i : ι, SobolevHp0.orderEnergyForm r hr (SobolevHp0.heightMul Ω p (b i) w)
        (SobolevHp0.heightMul Ω p (b i) w) =
      ∑ m : Fin (r + 1), (sphereCommP n r).coeff m *
        SobolevHp0.orderEnergyForm m (Nat.le_trans (Nat.le_of_lt_succ m.2) hr) w w := by
  induction w using SobolevHp0.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    simp only [SobolevHp0.heightMul_ofSmoothCompact, SobolevHp0.orderEnergyForm_ofSmoothCompact]
    rw [sum_orderEnergyBilinForm_smoothHeightMul b Ω r u,
      Fin.sum_univ_eq_sum_range
        (fun m ↦ (sphereCommP n r).coeff m * orderEnergyBilinForm (𝓡 n) Ω m u u)]

/-- Orthonormal-basis poly-Dirichlet energy trace on `SobolevHp0 (𝓡 n) Ω p`. -/
theorem sum_polyDirichletForm_heightMul_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ)
    (w : SobolevHp0 (𝓡 n) Ω p) :
    ∑ i : ι, SobolevHp0.polyDirichletForm (SobolevHp0.heightMul Ω p (b i) w)
        (SobolevHp0.heightMul Ω p (b i) w) =
      ∑ m : Fin (p + 1), (sphereCommP n p).coeff m *
        SobolevHp0.orderEnergyForm m (Nat.le_of_lt_succ m.2) w w := by
  induction w using SobolevHp0.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    simp only [SobolevHp0.heightMul_ofSmoothCompact, SobolevHp0.polyDirichletForm_ofSmoothCompact,
      SobolevHp0.orderEnergyForm_ofSmoothCompact]
    rw [sum_orderEnergyBilinForm_smoothHeightMul b Ω p u,
      Fin.sum_univ_eq_sum_range
        (fun m ↦ (sphereCommP n p).coeff m * orderEnergyBilinForm (𝓡 n) Ω m u u)]

/-- Orthonormal-basis mass trace `∑ i, M(h_{b_i} w, h_{b_i} w) = M(w, w)` on `SobolevHp0`. -/
theorem sum_massForm_heightMul_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (Ω : Opens (Metric.sphere (0 : E) 1)) (p : ℕ)
    (w : SobolevHp0 (𝓡 n) Ω p) :
    ∑ i : ι, SobolevHp0.massForm (SobolevHp0.heightMul Ω p (b i) w)
        (SobolevHp0.heightMul Ω p (b i) w) =
      SobolevHp0.massForm w w := by
  induction w using SobolevHp0.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    simp only [SobolevHp0.heightMul_ofSmoothCompact, SobolevHp0.massForm_ofSmoothCompact,
      ← orderEnergyBilinForm_zero_eq_mass]
    simpa using sum_orderEnergyBilinForm_smoothHeightMul b Ω 0 u

end HeightMultipliers
end Manifold
end
