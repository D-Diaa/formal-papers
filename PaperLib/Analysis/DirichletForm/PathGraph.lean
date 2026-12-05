/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Polynomial.Roots

/-!
# Path-Graph Dirichlet Energy, 3-Edge Harmonic Subdivision, and Spectral Decimation

Discrete Dirichlet energy, summation-by-parts Green identity, 3-edge harmonic subdivision with
exact ramification factor `1 / 3`, complete Dirichlet spectrum of the finite path-graph Laplacian,
and 3-step cubic spectral decimation with its Zhukovsky conjugacy on `(4, ∞)`.

## Main declarations

* `Analysis.pathGraphEnergy`, `Analysis.pathGraphEnergyBilin`,
  `Analysis.pathGraphEnergy_self_eq_zero_iff`,
  `Analysis.isKigamiFiniteDirichletForm_pathGraphEnergy`, `Analysis.pathGraphInteriorLaplacian`,
  `Analysis.pathGraphLaplacian`, `Analysis.pathGraphEnergy_green`,
  `Analysis.pathGraphEnergy_eq_neg_sum_pathGraphLaplacian`: path-graph Dirichlet energy, Kigami
  finite Dirichlet form verification, discrete Laplacian, and Green identities.
* `Analysis.threeEdgeEnergy`, `Analysis.harmonicLeftVal`, `Analysis.harmonicRightVal`,
  `Analysis.threeEdgeEnergy_eq_completion`, `Analysis.threeEdgeEnergy_harmonic`,
  `Analysis.threeEdgeEnergy_ge`, `Analysis.threeEdgeEnergy_eq_min_iff`, `Analysis.subdividePath3`,
  `Analysis.pathGraphEnergy_subdividePath3_left`, `Analysis.pathGraphEnergy_subdividePath3`,
  `Analysis.pathGraphEnergy_subdividePath3_le`, `Analysis.pathGraphEnergy_eq_subdividePath3_iff`,
  `Analysis.pathGraphLaplacian_subdividePath3_of_not_dvd`: 3-edge harmonic subdivision, exact
  `1 / 3` scaling, global variational minimization, and interior harmonicity.
* `Analysis.IsPathDirichletEigenpair`, `Analysis.pathDirichletEigenvec`,
  `Analysis.pathDirichletEigenval`, `Analysis.chebyshevPathSeq`,
  `Analysis.isPathDirichletEigenpair_sine`, `Analysis.strictMonoOn_pathDirichletEigenval`,
  `Analysis.pathDirichlet_recurrence_eq_chebyshevPathSeq`,
  `Analysis.isPathDirichletEigenpair_unique_smul`, `Analysis.exists_isPathDirichletEigenpair_iff`,
  `Analysis.not_exists_isPathDirichletEigenpair_two_of_odd`,
  `Analysis.exists_isPathDirichletEigenpair_one_of_three_dvd`,
  `Analysis.exists_isPathDirichletEigenpair_three_of_three_dvd`: exact path Dirichlet spectrum.
* `Analysis.cubicDecimationPoly`, `Analysis.cubicDecimationPoly_two_sub_two_cos`,
  `Analysis.cubicDecimationPoly_pathDirichletEigenval`,
  `Analysis.pathGraphLaplacian_coarse_of_eigen`, `Analysis.isPathDirichletEigenpair_coarse`,
  `Analysis.zhukovskyDiscriminant`, `Analysis.zhukovskyNegRoot`, `Analysis.zhukovskyPosMap`,
  `Analysis.zhukovskyInvMap`, `Analysis.zhukovskyEquiv`, `Analysis.zhukovskyInvMap_pow_three`,
  `Analysis.zhukovskyInvMap_zhukovskyPosMap_pow_three`,
  `Analysis.zhukovskyPosMap_cubicDecimationPoly`: 3-step decimation and Zhukovsky bijection.
* `Analysis.isPathDirichletEigenpair_two_witness`,
  `Analysis.not_isPathDirichletEigenpair_two_zero`,
  `Analysis.not_isPathDirichletEigenpair_three_two`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open Finset Real Set

namespace Analysis

section PathGraphEnergy

/-- Bilinear Dirichlet energy of `u, v` on the `n`-edge path graph with vertices `Fin (n + 1)`. -/
def pathGraphEnergy (n : ℕ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, (u i.succ - u i.castSucc) * (v i.succ - v i.castSucc)

lemma pathGraphEnergy_def (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    pathGraphEnergy n u v =
      ∑ i : Fin n, (u i.succ - u i.castSucc) * (v i.succ - v i.castSucc) := rfl

@[simp, grind =] lemma pathGraphEnergy_zero (u v : Fin 1 → ℝ) : pathGraphEnergy 0 u v = 0 := by
  simp [pathGraphEnergy_def]

lemma pathGraphEnergy_comm (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    pathGraphEnergy n u v = pathGraphEnergy n v u := by
  simp only [pathGraphEnergy_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma pathGraphEnergy_self (n : ℕ) (u : Fin (n + 1) → ℝ) :
    pathGraphEnergy n u u = ∑ i : Fin n, (u i.succ - u i.castSucc) ^ 2 := by
  simp only [pathGraphEnergy_def, sq]

lemma pathGraphEnergy_self_nonneg (n : ℕ) (u : Fin (n + 1) → ℝ) :
    0 ≤ pathGraphEnergy n u u := by
  rw [pathGraphEnergy_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A function on the `n`-edge path graph has zero Dirichlet energy iff it is constant. -/
theorem pathGraphEnergy_self_eq_zero_iff (n : ℕ) (u : Fin (n + 1) → ℝ) :
    pathGraphEnergy n u u = 0 ↔ ∃ c : ℝ, u = Function.const (Fin (n + 1)) c := by
  constructor
  · intro h0
    rw [pathGraphEnergy_self, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0
    have hstep : ∀ i : Fin n, u i.succ = u i.castSucc := fun i ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)))
    exact ⟨u 0, funext fun k ↦ Fin.induction rfl (fun i ih ↦ (hstep i).trans ih) k⟩
  · rintro ⟨c, rfl⟩; simp [pathGraphEnergy_def]

/-- Path-graph Dirichlet energy bundled as a symmetric bilinear form on `Fin (n + 1) → ℝ`. -/
def pathGraphEnergyBilin (n : ℕ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pathGraphEnergy n)
    (fun _ _ _ ↦ by
      simp only [pathGraphEnergy_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [pathGraphEnergy_def, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [pathGraphEnergy_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [pathGraphEnergy_def, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma pathGraphEnergyBilin_def (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    pathGraphEnergyBilin n u v = pathGraphEnergy n u v := rfl

@[simp, grind =] lemma pathGraphEnergyBilin_apply (n : ℕ) (u v : Fin (n + 1) → ℝ) :
    pathGraphEnergyBilin n u v = pathGraphEnergy n u v := rfl

/-- The path-graph Dirichlet energy `pathGraphEnergyBilin n` is a Kigami finite Dirichlet form. -/
theorem isKigamiFiniteDirichletForm_pathGraphEnergy (n : ℕ) :
    IsKigamiFiniteDirichletForm (pathGraphEnergyBilin n) :=
  ⟨pathGraphEnergy_comm n, pathGraphEnergy_self_nonneg n, pathGraphEnergy_self_eq_zero_iff n,
    fun u ↦ by
      simp only [pathGraphEnergyBilin_apply, pathGraphEnergy_self, Function.comp_apply]
      exact Finset.sum_le_sum fun i _ ↦ sq_unitCutoff_sub_le (u i.succ) (u i.castSucc)⟩

/-- Discrete interior Laplacian `(Δ u)(k) = u(k - 1) + u(k + 1) - 2 u(k)` at `1 ≤ k < n`. -/
def pathGraphInteriorLaplacian {n : ℕ} (u : Fin (n + 1) → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k < n) : ℝ :=
  u ⟨k - 1, by omega⟩ + u ⟨k + 1, by omega⟩ - 2 * u ⟨k, by omega⟩

lemma pathGraphInteriorLaplacian_def {n : ℕ} (u : Fin (n + 1) → ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k < n) :
    pathGraphInteriorLaplacian u k hk1 hkn =
      u ⟨k - 1, by omega⟩ + u ⟨k + 1, by omega⟩ - 2 * u ⟨k, by omega⟩ := rfl

/-- Totalized discrete path-graph Laplacian on `Fin (n + 1)`: interior stencil for `1 ≤ k < n`
and `0` at endpoints `0` and `n`. -/
def pathGraphLaplacian {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : ℝ :=
  if h : 1 ≤ k.val ∧ k.val < n then
    u ⟨k.val - 1, by omega⟩ + u ⟨k.val + 1, by omega⟩ - 2 * u k
  else 0

lemma pathGraphLaplacian_def {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    pathGraphLaplacian u k =
      if h : 1 ≤ k.val ∧ k.val < n then
        u ⟨k.val - 1, by omega⟩ + u ⟨k.val + 1, by omega⟩ - 2 * u k
      else 0 := rfl

lemma pathGraphLaplacian_of_interior {n : ℕ} (u : Fin (n + 1) → ℝ) {k : Fin (n + 1)}
    (hk1 : 1 ≤ k.val) (hkn : k.val < n) :
    pathGraphLaplacian u k =
      u ⟨k.val - 1, by omega⟩ + u ⟨k.val + 1, by omega⟩ - 2 * u k := by
  rw [pathGraphLaplacian_def]; simp [hk1, hkn]

lemma pathGraphLaplacian_eq_interior {n : ℕ} (u : Fin (n + 1) → ℝ) {k : Fin (n + 1)}
    (hk1 : 1 ≤ k.val) (hkn : k.val < n) :
    pathGraphLaplacian u k = pathGraphInteriorLaplacian u k.val hk1 hkn := by
  rw [pathGraphLaplacian_of_interior u hk1 hkn, pathGraphInteriorLaplacian_def]

@[simp, grind =] lemma pathGraphLaplacian_zero {n : ℕ} (u : Fin (n + 1) → ℝ) :
    pathGraphLaplacian u 0 = 0 := by rw [pathGraphLaplacian_def]; simp

@[simp, grind =] lemma pathGraphLaplacian_last {n : ℕ} (u : Fin (n + 1) → ℝ) :
    pathGraphLaplacian u (Fin.last n) = 0 := by rw [pathGraphLaplacian_def]; simp

/-- General discrete Green (summation-by-parts) identity on the `(m + 1)`-edge path graph,
exhibiting both endpoint boundary terms explicitly. -/
theorem pathGraphEnergy_green {m : ℕ} (u v : Fin (m + 2) → ℝ) :
    pathGraphEnergy (m + 1) u v =
      (u (Fin.last (m + 1)) - u (Fin.last m).castSucc) * v (Fin.last (m + 1)) -
        (u (0 : Fin (m + 1)).succ - u 0) * v 0 -
        ∑ k : Fin (m + 2), pathGraphLaplacian u k * v k := by
  let d : Fin (m + 1) → ℝ := fun i ↦ u i.succ - u i.castSucc
  have hE : pathGraphEnergy (m + 1) u v =
      (∑ i : Fin (m + 1), d i * v i.succ) - ∑ i : Fin (m + 1), d i * v i.castSucc := by
    rw [pathGraphEnergy_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [d]; ring
  have h1 : ∑ i : Fin (m + 1), d i * v i.succ =
      (∑ j : Fin m, d j.castSucc * v j.castSucc.succ) +
        d (Fin.last m) * v (Fin.last (m + 1)) := by rw [Fin.sum_univ_castSucc]; rfl
  have h2 : ∑ i : Fin (m + 1), d i * v i.castSucc =
      d 0 * v 0 + ∑ j : Fin m, d j.succ * v j.castSucc.succ := by rw [Fin.sum_univ_succ]; rfl
  have hlap : ∑ k : Fin (m + 2), pathGraphLaplacian u k * v k =
      ∑ j : Fin m, (d j.succ - d j.castSucc) * v j.castSucc.succ := by
    rw [Fin.sum_univ_succ, pathGraphLaplacian_zero, zero_mul, zero_add,
      Fin.sum_univ_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext rfl,
      pathGraphLaplacian_last, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pathGraphLaplacian_of_interior u (k := j.castSucc.succ) (by simp) (by simp),
      show (⟨(j.castSucc.succ : Fin (m + 2)).val - 1, by simp; omega⟩ : Fin (m + 2)) =
        j.castSucc.castSucc from Fin.ext (by simp),
      show (⟨(j.castSucc.succ : Fin (m + 2)).val + 1, by simp⟩ : Fin (m + 2)) =
        j.succ.succ from Fin.ext (by simp)]
    dsimp only [d]; rw [show j.succ.castSucc = j.castSucc.succ from rfl]; ring
  have hdiff : (∑ j : Fin m, d j.castSucc * v j.castSucc.succ) -
      ∑ j : Fin m, d j.succ * v j.castSucc.succ =
      -(∑ j : Fin m, (d j.succ - d j.castSucc) * v j.castSucc.succ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hE, h1, h2, hlap]; dsimp only [d] at hdiff ⊢
  rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl,
    show (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) from rfl]; linarith

/-- Discrete Green identity for test functions vanishing at both endpoints of the path graph. -/
theorem pathGraphEnergy_eq_neg_sum_pathGraphLaplacian {n : ℕ} (u v : Fin (n + 1) → ℝ)
    (hv0 : v 0 = 0) (hvn : v (Fin.last n) = 0) :
    pathGraphEnergy n u v = -∑ k : Fin (n + 1), pathGraphLaplacian u k * v k := by
  cases n with | zero => simp | succ m => rw [pathGraphEnergy_green, hv0, hvn]; ring

end PathGraphEnergy

section ThreeEdgeHarmonicSubdivision

/-- Dirichlet energy `(x - a)^2 + (y - x)^2 + (b - y)^2` of a 3-edge path. -/
def threeEdgeEnergy (a x y b : ℝ) : ℝ := (x - a) ^ 2 + (y - x) ^ 2 + (b - y) ^ 2

lemma threeEdgeEnergy_def (a x y b : ℝ) :
    threeEdgeEnergy a x y b = (x - a) ^ 2 + (y - x) ^ 2 + (b - y) ^ 2 := rfl

/-- Left interior harmonic value `(2a + b) / 3` on a 3-edge path with endpoints `a, b`. -/
noncomputable def harmonicLeftVal (a b : ℝ) : ℝ := (2 * a + b) / 3

lemma harmonicLeftVal_def (a b : ℝ) : harmonicLeftVal a b = (2 * a + b) / 3 := rfl

/-- Right interior harmonic value `(a + 2b) / 3` on a 3-edge path with endpoints `a, b`. -/
noncomputable def harmonicRightVal (a b : ℝ) : ℝ := (a + 2 * b) / 3

lemma harmonicRightVal_def (a b : ℝ) : harmonicRightVal a b = (a + 2 * b) / 3 := rfl

/-- Exact completion-of-squares decomposition of `threeEdgeEnergy` around the harmonic values. -/
theorem threeEdgeEnergy_eq_completion (a x y b : ℝ) :
    threeEdgeEnergy a x y b =
      (1 / 3 : ℝ) * (b - a) ^ 2 + (3 / 2 : ℝ) * (x - harmonicLeftVal a b) ^ 2 +
        (1 / 2 : ℝ) * (2 * (y - harmonicRightVal a b) - (x - harmonicLeftVal a b)) ^ 2 := by
  rw [threeEdgeEnergy_def, harmonicLeftVal_def, harmonicRightVal_def]; ring

/-- The harmonic 3-edge extension achieves the exact energy `(1 / 3) * (b - a)^2`. -/
theorem threeEdgeEnergy_harmonic (a b : ℝ) :
    threeEdgeEnergy a (harmonicLeftVal a b) (harmonicRightVal a b) b =
      (1 / 3 : ℝ) * (b - a) ^ 2 := by rw [threeEdgeEnergy_eq_completion]; ring

/-- Every 3-edge path with endpoints `a, b` has energy at least `(1 / 3) * (b - a)^2`. -/
theorem threeEdgeEnergy_ge (a x y b : ℝ) :
    (1 / 3 : ℝ) * (b - a) ^ 2 ≤ threeEdgeEnergy a x y b := by
  rw [threeEdgeEnergy_eq_completion]
  nlinarith [sq_nonneg (x - harmonicLeftVal a b),
    sq_nonneg (2 * (y - harmonicRightVal a b) - (x - harmonicLeftVal a b))]

/-- The 3-edge energy achieves `(1 / 3) * (b - a)^2` iff interior values are harmonic. -/
theorem threeEdgeEnergy_eq_min_iff (a x y b : ℝ) :
    threeEdgeEnergy a x y b = (1 / 3 : ℝ) * (b - a) ^ 2 ↔
      x = harmonicLeftVal a b ∧ y = harmonicRightVal a b := by
  rw [threeEdgeEnergy_eq_completion]
  constructor
  · intro h
    have h1 := sq_nonneg (x - harmonicLeftVal a b)
    have h2 := sq_nonneg (2 * (y - harmonicRightVal a b) - (x - harmonicLeftVal a b))
    have hx : x - harmonicLeftVal a b = 0 := by nlinarith
    have hy : 2 * (y - harmonicRightVal a b) - (x - harmonicLeftVal a b) = 0 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- Harmonic 3-fold subdivision of `u : Fin (n + 1) → ℝ` onto `Fin (3 * n + 1)`. -/
noncomputable def subdividePath3 {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (3 * n + 1)) : ℝ :=
  if h0 : k.val % 3 = 0 then u ⟨k.val / 3, by omega⟩
  else if h1 : k.val % 3 = 1 then
    harmonicLeftVal (u ⟨k.val / 3, by omega⟩) (u ⟨k.val / 3 + 1, by omega⟩)
  else harmonicRightVal (u ⟨k.val / 3, by omega⟩) (u ⟨k.val / 3 + 1, by omega⟩)

lemma subdividePath3_def {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (3 * n + 1)) :
    subdividePath3 u k =
      if h0 : k.val % 3 = 0 then u ⟨k.val / 3, by omega⟩
      else if h1 : k.val % 3 = 1 then
        harmonicLeftVal (u ⟨k.val / 3, by omega⟩) (u ⟨k.val / 3 + 1, by omega⟩)
      else harmonicRightVal (u ⟨k.val / 3, by omega⟩) (u ⟨k.val / 3 + 1, by omega⟩) := rfl

@[simp, grind =]
lemma subdividePath3_three_mul {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    subdividePath3 u ⟨3 * k.val, by omega⟩ = u k := by
  rw [subdividePath3_def]
  have h0 : (⟨3 * k.val, by omega⟩ : Fin (3 * n + 1)).val % 3 = 0 := by simp
  simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)

@[simp, grind =]
lemma subdividePath3_three_mul_add_one {n : ℕ} (u : Fin (n + 1) → ℝ) (q : Fin n) :
    subdividePath3 u ⟨3 * q.val + 1, by omega⟩ =
      harmonicLeftVal (u q.castSucc) (u q.succ) := by
  rw [subdividePath3_def]
  have h1 : (⟨3 * q.val + 1, by omega⟩ : Fin (3 * n + 1)).val % 3 = 1 := by dsimp; omega
  simp only [h1, one_ne_zero, ↓reduceDIte]
  congr 1 <;> congr 1 <;> exact Fin.ext (by dsimp; omega)

@[simp, grind =]
lemma subdividePath3_three_mul_add_two {n : ℕ} (u : Fin (n + 1) → ℝ) (q : Fin n) :
    subdividePath3 u ⟨3 * q.val + 2, by omega⟩ =
      harmonicRightVal (u q.castSucc) (u q.succ) := by
  rw [subdividePath3_def]
  have h0 : (⟨3 * q.val + 2, by omega⟩ : Fin (3 * n + 1)).val % 3 ≠ 0 := by dsimp; omega
  have h1 : (⟨3 * q.val + 2, by omega⟩ : Fin (3 * n + 1)).val % 3 ≠ 1 := by dsimp; omega
  simp only [h0, h1, ↓reduceDIte]; congr 1 <;> congr 1 <;> exact Fin.ext (by dsimp; omega)

private lemma sum_fin_three_mul (n : ℕ) (f : Fin (3 * n) → ℝ) :
    ∑ i : Fin (3 * n), f i = ∑ q : Fin n,
      (f ⟨3 * q.val, by omega⟩ + f ⟨3 * q.val + 1, by omega⟩ +
        f ⟨3 * q.val + 2, by omega⟩) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ i : Fin (3 * (m + 1)), f i = (∑ i : Fin (3 * m), f ⟨i.val, by omega⟩) +
        (f ⟨3 * m, by omega⟩ + f ⟨3 * m + 1, by omega⟩ + f ⟨3 * m + 2, by omega⟩) := by
      change ∑ i : Fin (3 * m + 3), f i = _
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hs : ∑ i : Fin (3 * m), f i.castSucc.castSucc.castSucc =
          ∑ i : Fin (3 * m), f ⟨i.val, by omega⟩ := Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hs, show (Fin.last (3 * m)).castSucc.castSucc =
          (⟨3 * m, by omega⟩ : Fin (3 * (m + 1))) from Fin.ext (by simp),
        show (Fin.last (3 * m + 1)).castSucc =
          (⟨3 * m + 1, by omega⟩ : Fin (3 * (m + 1))) from Fin.ext (by simp),
        show Fin.last (3 * m + 2) =
          (⟨3 * m + 2, by omega⟩ : Fin (3 * (m + 1))) from Fin.ext (by simp)]; ring
    rw [hsplit, ih (fun i ↦ f ⟨i.val, by omega⟩), Fin.sum_univ_castSucc]; rfl

private lemma pathGraphEnergy_three_mul_block {n : ℕ} (f g : Fin (3 * n + 1) → ℝ) :
    pathGraphEnergy (3 * n) f g = ∑ q : Fin n,
      ((f ⟨3 * q.val + 1, by omega⟩ - f ⟨3 * q.castSucc.val, by omega⟩) *
          (g ⟨3 * q.val + 1, by omega⟩ - g ⟨3 * q.castSucc.val, by omega⟩) +
        (f ⟨3 * q.val + 2, by omega⟩ - f ⟨3 * q.val + 1, by omega⟩) *
          (g ⟨3 * q.val + 2, by omega⟩ - g ⟨3 * q.val + 1, by omega⟩) +
        (f ⟨3 * q.succ.val, by omega⟩ - f ⟨3 * q.val + 2, by omega⟩) *
          (g ⟨3 * q.succ.val, by omega⟩ - g ⟨3 * q.val + 2, by omega⟩)) := by
  rw [pathGraphEnergy_def, sum_fin_three_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [show (⟨3 * q.val, by omega⟩ : Fin (3 * n)).castSucc =
      ⟨3 * q.castSucc.val, by omega⟩ from Fin.ext (by simp),
    show (⟨3 * q.val + 2, by omega⟩ : Fin (3 * n)).succ =
      ⟨3 * q.succ.val, by omega⟩ from Fin.ext (by simp; omega)]; rfl

/-- Exact bilinear pairing for 3-fold harmonic subdivision with any fine function `w`. -/
theorem pathGraphEnergy_subdividePath3_left {n : ℕ} (u : Fin (n + 1) → ℝ)
    (w : Fin (3 * n + 1) → ℝ) :
    pathGraphEnergy (3 * n) (subdividePath3 u) w =
      (1 / 3 : ℝ) * pathGraphEnergy n u (fun k ↦ w ⟨3 * k.val, by omega⟩) := by
  rw [pathGraphEnergy_three_mul_block, pathGraphEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [subdividePath3_three_mul, subdividePath3_three_mul, subdividePath3_three_mul_add_one,
    subdividePath3_three_mul_add_two, harmonicLeftVal_def, harmonicRightVal_def]; ring

/-- Exact resistance scaling `1 / 3` under 3-fold harmonic subdivision of both arguments. -/
theorem pathGraphEnergy_subdividePath3 {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    pathGraphEnergy (3 * n) (subdividePath3 u) (subdividePath3 v) =
      (1 / 3 : ℝ) * pathGraphEnergy n u v := by
  rw [pathGraphEnergy_subdividePath3_left]; congr 2; ext k; exact subdividePath3_three_mul v k

private lemma pathGraphEnergy_three_mul_eq_sum_threeEdgeEnergy {n : ℕ}
    (w : Fin (3 * n + 1) → ℝ) :
    pathGraphEnergy (3 * n) w w =
      ∑ q : Fin n, threeEdgeEnergy (w ⟨3 * q.castSucc.val, by omega⟩)
        (w ⟨3 * q.val + 1, by omega⟩) (w ⟨3 * q.val + 2, by omega⟩)
        (w ⟨3 * q.succ.val, by omega⟩) := by
  rw [pathGraphEnergy_three_mul_block]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [threeEdgeEnergy_def]; ring

/-- Global variational lower bound for 3-fold subdivision extensions of `u`. -/
theorem pathGraphEnergy_subdividePath3_le {n : ℕ} {u : Fin (n + 1) → ℝ}
    {w : Fin (3 * n + 1) → ℝ} (hw : ∀ k : Fin (n + 1), w ⟨3 * k.val, by omega⟩ = u k) :
    (1 / 3 : ℝ) * pathGraphEnergy n u u ≤ pathGraphEnergy (3 * n) w w := by
  rw [pathGraphEnergy_three_mul_eq_sum_threeEdgeEnergy, pathGraphEnergy_self, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ ↦ by
    rw [hw q.castSucc, hw q.succ]; exact threeEdgeEnergy_ge _ _ _ _

/-- Equality characterization for the 3-fold harmonic subdivision energy minimum. -/
theorem pathGraphEnergy_eq_subdividePath3_iff {n : ℕ} {u : Fin (n + 1) → ℝ}
    {w : Fin (3 * n + 1) → ℝ} (hw : ∀ k : Fin (n + 1), w ⟨3 * k.val, by omega⟩ = u k) :
    pathGraphEnergy (3 * n) w w = (1 / 3 : ℝ) * pathGraphEnergy n u u ↔
      w = subdividePath3 u := by
  constructor
  · intro heq
    have hdiff : ∑ q : Fin n,
        (threeEdgeEnergy (u q.castSucc) (w ⟨3 * q.val + 1, by omega⟩)
          (w ⟨3 * q.val + 2, by omega⟩) (u q.succ) -
          (1 / 3 : ℝ) * (u q.succ - u q.castSucc) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← pathGraphEnergy_self,
        show ∑ q : Fin n, threeEdgeEnergy (u q.castSucc) (w ⟨3 * q.val + 1, by omega⟩)
            (w ⟨3 * q.val + 2, by omega⟩) (u q.succ) = pathGraphEnergy (3 * n) w w by
          rw [pathGraphEnergy_three_mul_eq_sum_threeEdgeEnergy]
          exact Finset.sum_congr rfl fun q _ ↦ by rw [hw q.castSucc, hw q.succ],
        heq, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sub_nonneg.mpr (threeEdgeEnergy_ge _ _ _ _)).mp hdiff
    have hblock : ∀ q : Fin n,
        w ⟨3 * q.val + 1, by omega⟩ = harmonicLeftVal (u q.castSucc) (u q.succ) ∧
        w ⟨3 * q.val + 2, by omega⟩ = harmonicRightVal (u q.castSucc) (u q.succ) := fun q ↦
      (threeEdgeEnergy_eq_min_iff _ _ _ _).mp (sub_eq_zero.mp (hterm q (Finset.mem_univ q)))
    ext k
    by_cases h0 : k.val % 3 = 0
    · let q : Fin (n + 1) := ⟨k.val / 3, by omega⟩
      rw [show k = ⟨3 * q.val, by omega⟩ from Fin.ext (by dsimp only [q]; omega), hw q,
        subdividePath3_three_mul]
    · let q : Fin n := ⟨k.val / 3, by omega⟩
      by_cases h1 : k.val % 3 = 1
      · rw [show k = ⟨3 * q.val + 1, by omega⟩ from Fin.ext (by dsimp only [q]; omega),
          subdividePath3_three_mul_add_one, (hblock q).1]
      · rw [show k = ⟨3 * q.val + 2, by omega⟩ from Fin.ext (by dsimp only [q]; omega),
          subdividePath3_three_mul_add_two, (hblock q).2]
  · rintro rfl; exact pathGraphEnergy_subdividePath3 u u

/-- Interior harmonicity of `subdividePath3 u` at left subdivided vertices `3q + 1`. -/
theorem pathGraphLaplacian_subdividePath3_mod_one {n : ℕ} (u : Fin (n + 1) → ℝ) (q : Fin n) :
    pathGraphLaplacian (subdividePath3 u) ⟨3 * q.val + 1, by omega⟩ = 0 := by
  rw [pathGraphLaplacian_of_interior _ (by dsimp; omega) (by dsimp; omega),
    show (⟨(3 * q.val + 1) - 1, by omega⟩ : Fin (3 * n + 1)) =
      ⟨3 * q.castSucc.val, by omega⟩ from Fin.ext (by simp),
    show (⟨(3 * q.val + 1) + 1, by omega⟩ : Fin (3 * n + 1)) =
      ⟨3 * q.val + 2, by omega⟩ from rfl, subdividePath3_three_mul,
    subdividePath3_three_mul_add_one, subdividePath3_three_mul_add_two,
    harmonicLeftVal_def, harmonicRightVal_def]; ring

/-- Interior harmonicity of `subdividePath3 u` at right subdivided vertices `3q + 2`. -/
theorem pathGraphLaplacian_subdividePath3_mod_two {n : ℕ} (u : Fin (n + 1) → ℝ) (q : Fin n) :
    pathGraphLaplacian (subdividePath3 u) ⟨3 * q.val + 2, by omega⟩ = 0 := by
  rw [pathGraphLaplacian_of_interior _ (by dsimp; omega) (by dsimp; omega),
    show (⟨(3 * q.val + 2) - 1, by omega⟩ : Fin (3 * n + 1)) =
      ⟨3 * q.val + 1, by omega⟩ from rfl,
    show (⟨(3 * q.val + 2) + 1, by omega⟩ : Fin (3 * n + 1)) =
      ⟨3 * q.succ.val, by omega⟩ from Fin.ext (by simp; omega), subdividePath3_three_mul,
    subdividePath3_three_mul_add_one, subdividePath3_three_mul_add_two,
    harmonicLeftVal_def, harmonicRightVal_def]; ring

/-- `subdividePath3 u` is discrete-harmonic at every non-coarse vertex `k` with `k % 3 ≠ 0`. -/
theorem pathGraphLaplacian_subdividePath3_of_not_dvd {n : ℕ} (u : Fin (n + 1) → ℝ)
    {k : Fin (3 * n + 1)} (hk : k.val % 3 ≠ 0) :
    pathGraphLaplacian (subdividePath3 u) k = 0 := by
  let q : Fin n := ⟨k.val / 3, by omega⟩
  by_cases h1 : k.val % 3 = 1
  · rw [show k = ⟨3 * q.val + 1, by omega⟩ from Fin.ext (by dsimp only [q]; omega)]
    exact pathGraphLaplacian_subdividePath3_mod_one u q
  · rw [show k = ⟨3 * q.val + 2, by omega⟩ from Fin.ext (by dsimp only [q]; omega)]
    exact pathGraphLaplacian_subdividePath3_mod_two u q

end ThreeEdgeHarmonicSubdivision

section PathDirichletSpectrum

/-- Predicate stating that `(lam, u)` is a Dirichlet eigenpair of `-Δ` on `Fin (n + 1)`. -/
def IsPathDirichletEigenpair (n : ℕ) (lam : ℝ) (u : Fin (n + 1) → ℝ) : Prop :=
  u ≠ 0 ∧ u 0 = 0 ∧ u (Fin.last n) = 0 ∧
    ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < n → -pathGraphLaplacian u k = lam * u k

lemma isPathDirichletEigenpair_def (n : ℕ) (lam : ℝ) (u : Fin (n + 1) → ℝ) :
    IsPathDirichletEigenpair n lam u = (u ≠ 0 ∧ u 0 = 0 ∧ u (Fin.last n) = 0 ∧
      ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < n → -pathGraphLaplacian u k = lam * u k) := rfl

@[simp, grind =]
lemma isPathDirichletEigenpair_iff {n : ℕ} {lam : ℝ} {u : Fin (n + 1) → ℝ} :
    IsPathDirichletEigenpair n lam u ↔ u ≠ 0 ∧ u 0 = 0 ∧ u (Fin.last n) = 0 ∧
      ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < n →
        -pathGraphLaplacian u k = lam * u k := Iff.rfl

private lemma isPathDirichletEigenpair_one_le {n : ℕ} {lam : ℝ} {u : Fin (n + 1) → ℝ}
    (hu : IsPathDirichletEigenpair n lam u) : 1 ≤ n := by
  cases n with
  | zero => exact False.elim (hu.1 (funext fun k ↦ by fin_cases k; exact hu.2.1))
  | succ _ => omega

/-- The `j`-th discrete Dirichlet sine mode `k ↦ sin(j π k / n)` on the `n`-edge path graph. -/
noncomputable def pathDirichletEigenvec (n : ℕ) (j : ℕ) (k : Fin (n + 1)) : ℝ :=
  Real.sin ((j : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ))

lemma pathDirichletEigenvec_def (n : ℕ) (j : ℕ) (k : Fin (n + 1)) :
    pathDirichletEigenvec n j k = Real.sin ((j : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ)) := rfl

@[simp, grind =] lemma pathDirichletEigenvec_zero (n j : ℕ) :
    pathDirichletEigenvec n j 0 = 0 := by simp [pathDirichletEigenvec_def]

lemma pathDirichletEigenvec_last {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    pathDirichletEigenvec n j (Fin.last n) = 0 := by
  rw [pathDirichletEigenvec_def, Fin.val_last,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn), Real.sin_nat_mul_pi]

/-- The `j`-th Dirichlet eigenvalue `2 - 2 cos(j π / n)` of `-Δ` on the `n`-edge path graph. -/
noncomputable def pathDirichletEigenval (n : ℕ) (j : ℕ) : ℝ :=
  2 - 2 * Real.cos ((j : ℝ) * Real.pi / (n : ℝ))

lemma pathDirichletEigenval_def (n : ℕ) (j : ℕ) :
    pathDirichletEigenval n j = 2 - 2 * Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) := rfl

/-- For `1 ≤ j < n`, `pathDirichletEigenvec n j` is a Dirichlet eigenfunction with eigenvalue
`pathDirichletEigenval n j`. -/
theorem isPathDirichletEigenpair_sine {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    IsPathDirichletEigenpair n (pathDirichletEigenval n j) (pathDirichletEigenvec n j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < (j : ℝ) * Real.pi / (n : ℝ) := by positivity
  have hθ_lt : (j : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos, (Nat.cast_lt (α := ℝ)).mpr hjn]
  refine ⟨fun hz ↦ (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne' <| by
      simpa [pathDirichletEigenvec_def] using congr_fun hz ⟨1, by omega⟩,
    pathDirichletEigenvec_zero n j, pathDirichletEigenvec_last (by omega) j, fun k hk1 hkn ↦ ?_⟩
  rw [pathGraphLaplacian_of_interior _ hk1 hkn, pathDirichletEigenvec_def,
    pathDirichletEigenvec_def, pathDirichletEigenvec_def, pathDirichletEigenval_def]
  set θ : ℝ := (j : ℝ) * Real.pi / (n : ℝ)
  rw [show (j : ℝ) * Real.pi * ((k.val - 1 : ℕ) : ℝ) / (n : ℝ) = (k.val : ℝ) * θ - θ by
      rw [Nat.cast_sub hk1, Nat.cast_one]; dsimp only [θ]; ring,
    show (j : ℝ) * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) = (k.val : ℝ) * θ + θ by
      rw [Nat.cast_add, Nat.cast_one]; dsimp only [θ]; ring,
    show (j : ℝ) * Real.pi * (k.val : ℝ) / (n : ℝ) = (k.val : ℝ) * θ by
      dsimp only [θ]; ring,
    Real.sin_sub, Real.sin_add]; ring

/-- The eigenvalues `pathDirichletEigenval n j` are strictly increasing on `1 ≤ j < n` and lie
strictly inside `(0, 4)`. -/
theorem strictMonoOn_pathDirichletEigenval {n i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j < n) :
    0 < pathDirichletEigenval n i ∧
      pathDirichletEigenval n i < pathDirichletEigenval n j ∧
      pathDirichletEigenval n j < 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθi_pos : 0 < (i : ℝ) * Real.pi / (n : ℝ) := by positivity
  have hθij : (i : ℝ) * Real.pi / (n : ℝ) < (j : ℝ) * Real.pi / (n : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hn_pos
  have hθj_lt : (j : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos, (Nat.cast_lt (α := ℝ)).mpr hjn]
  have h1 : Real.cos ((i : ℝ) * Real.pi / (n : ℝ)) < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos
      ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθi_pos.le, (hθij.trans hθj_lt).le⟩ hθi_pos
  have h2 := Real.strictAntiOn_cos ⟨hθi_pos.le, (hθij.trans hθj_lt).le⟩
    ⟨(hθi_pos.trans hθij).le, hθj_lt.le⟩ hθij
  have h3 : -1 < Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) := by
    simpa [Real.cos_pi] using Real.strictAntiOn_cos
      ⟨(hθi_pos.trans hθij).le, hθj_lt.le⟩ ⟨Real.pi_pos.le, le_refl Real.pi⟩ hθj_lt
  rw [pathDirichletEigenval_def, pathDirichletEigenval_def]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Recurrence sequence solving `s(0) = 0`, `s(1) = 1`, `s(k + 2) = (2 - lam) * s(k + 1) - s(k)`. -/
def chebyshevPathSeq (lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => (2 - lam) * chebyshevPathSeq lam (k + 1) - chebyshevPathSeq lam k

lemma chebyshevPathSeq_def (lam : ℝ) (k : ℕ) :
    chebyshevPathSeq lam k = match k with
      | 0 => 0 | 1 => 1
      | m + 2 => (2 - lam) * chebyshevPathSeq lam (m + 1) - chebyshevPathSeq lam m := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =] lemma chebyshevPathSeq_zero (lam : ℝ) : chebyshevPathSeq lam 0 = 0 := rfl

@[simp, grind =] lemma chebyshevPathSeq_one (lam : ℝ) : chebyshevPathSeq lam 1 = 1 := rfl

@[simp, grind =] lemma chebyshevPathSeq_succ_succ (lam : ℝ) (k : ℕ) :
    chebyshevPathSeq lam (k + 2) =
      (2 - lam) * chebyshevPathSeq lam (k + 1) - chebyshevPathSeq lam k := rfl

/-- Any function `u` (`n ≥ 1`) with `u 0 = 0` and `-Δ u = lam • u` on interior vertices equals
`u 1 • (fun k ↦ chebyshevPathSeq lam k.val)`. -/
theorem pathDirichlet_recurrence_eq_chebyshevPathSeq {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    {u : Fin (n + 1) → ℝ} (hu0 : u 0 = 0)
    (heig : ∀ k : Fin (n + 1), 1 ≤ k.val → k.val < n →
      -pathGraphLaplacian u k = lam * u k) :
    u = u ⟨1, by omega⟩ • (fun k : Fin (n + 1) ↦ chebyshevPathSeq lam k.val) := by
  have hval : ∀ m : ℕ, (hm : m < n + 1) →
      u ⟨m, hm⟩ = u ⟨1, by omega⟩ * chebyshevPathSeq lam m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; match m with
      | 0 => simp [hu0]
      | 1 => simp
      | r + 2 =>
        have hr1 : 1 ≤ r + 1 := by omega
        have hrn : r + 1 < n := by omega
        have heq := heig ⟨r + 1, by omega⟩ hr1 hrn
        rw [pathGraphLaplacian_of_interior u hr1 hrn,
          show (⟨(r + 1) - 1, by omega⟩ : Fin (n + 1)) = ⟨r, by omega⟩ from rfl,
          show (⟨(r + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨r + 2, hm⟩ from rfl,
          ih r (by omega) (by omega), ih (r + 1) (by omega) (by omega)] at heq
        rw [chebyshevPathSeq_succ_succ]; linarith
  ext k; simpa [Pi.smul_apply, smul_eq_mul] using hval k.val k.isLt

/-- Geometric multiplicity one: any two Dirichlet eigenfunctions for the same eigenvalue `lam`
are nonzero scalar multiples of each other. -/
theorem isPathDirichletEigenpair_unique_smul {n : ℕ} {lam : ℝ} {u v : Fin (n + 1) → ℝ}
    (hu : IsPathDirichletEigenpair n lam u) (hv : IsPathDirichletEigenpair n lam v) :
    ∃ c : ℝ, c ≠ 0 ∧ v = c • u := by
  have hn := isPathDirichletEigenpair_one_le hu
  have hu_eq := pathDirichlet_recurrence_eq_chebyshevPathSeq hn hu.2.1 hu.2.2.2
  have hv_eq := pathDirichlet_recurrence_eq_chebyshevPathSeq hn hv.2.1 hv.2.2.2
  have hu1 : u ⟨1, by omega⟩ ≠ 0 := fun h0 ↦ hu.1 (by rw [hu_eq, h0, zero_smul])
  have hv1 : v ⟨1, by omega⟩ ≠ 0 := fun h0 ↦ hv.1 (by rw [hv_eq, h0, zero_smul])
  refine ⟨v ⟨1, by omega⟩ / u ⟨1, by omega⟩, div_ne_zero hv1 hu1, funext fun k ↦ ?_⟩
  have hvk := congr_fun hv_eq k
  have huk := congr_fun hu_eq k
  simp only [Pi.smul_apply, smul_eq_mul] at hvk huk ⊢; rw [hvk, huk]; field_simp

private noncomputable def chebyshevPathPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => (Polynomial.C 2 - Polynomial.X) * chebyshevPathPoly (k + 1) - chebyshevPathPoly k

private lemma chebyshevPathPoly_eval (k : ℕ) (lam : ℝ) :
    (chebyshevPathPoly k).eval lam = chebyshevPathSeq lam k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => simp [chebyshevPathPoly]
    | m + 2 =>
      simp only [chebyshevPathPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, chebyshevPathSeq_succ_succ, ih (m + 1) (by omega), ih m (by omega)]

private lemma chebyshevPathPoly_natDegree_and_leadingCoeff (k : ℕ) (hk : 1 ≤ k) :
    (chebyshevPathPoly k).natDegree = k - 1 ∧
      (chebyshevPathPoly k).leadingCoeff = (-1 : ℝ) ^ (k - 1) := by
  set p : Polynomial ℝ := Polynomial.C 2 - Polynomial.X
  have hp_eq : p = -Polynomial.X + Polynomial.C 2 := by dsimp only [p]; ring
  have hp_deg : p.natDegree = 1 := by
    rw [hp_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hp_lc : p.leadingCoeff = -1 := by rw [Polynomial.leadingCoeff, hp_deg, hp_eq]; simp
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.leadingCoeff_zero] at hp_lc; norm_num at hp_lc
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp [chebyshevPathPoly]
    | 2 =>
      rw [show chebyshevPathPoly 2 = p by simp [chebyshevPathPoly, p]]
      exact ⟨hp_deg, by simpa using hp_lc⟩
    | m + 3 =>
      have ⟨hd2, hl2⟩ := ih (m + 2) (by omega) (by omega)
      have ⟨hd1, _⟩ := ih (m + 1) (by omega) (by omega)
      have hp2_ne : chebyshevPathPoly (m + 2) ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.leadingCoeff_zero] at hl2; exact pow_ne_zero _ (by norm_num) hl2.symm
      have hmul_deg : (p * chebyshevPathPoly (m + 2)).natDegree = m + 2 := by
        rw [Polynomial.natDegree_mul hp_ne hp2_ne, hp_deg, hd2]; omega
      have hlt : (chebyshevPathPoly (m + 1)).natDegree <
          (p * chebyshevPathPoly (m + 2)).natDegree := by omega
      change (p * chebyshevPathPoly (m + 2) - chebyshevPathPoly (m + 1)).natDegree = m + 2 ∧
        (p * chebyshevPathPoly (m + 2) - chebyshevPathPoly (m + 1)).leadingCoeff =
          (-1 : ℝ) ^ (m + 2)
      refine ⟨by rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by simpa [Polynomial.natDegree_neg] using hlt), hmul_deg], ?_⟩
      rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
        (Polynomial.degree_lt_degree (by simpa [Polynomial.natDegree_neg] using hlt)),
        Polynomial.leadingCoeff_mul, hp_lc, hl2, show m + 2 - 1 = m + 1 by omega, ← pow_succ']

/-- Complete Dirichlet spectrum of `-Δ` on `Fin (n + 1)`: `lam` is an eigenvalue iff
`lam = 2 - 2 cos(j π / n)` for some `1 ≤ j < n`. -/
theorem exists_isPathDirichletEigenpair_iff (n : ℕ) (lam : ℝ) :
    (∃ u, IsPathDirichletEigenpair n lam u) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ lam = pathDirichletEigenval n j := by
  constructor
  · rintro ⟨u, hu⟩
    have hn := isPathDirichletEigenpair_one_le hu
    have hroot : ∀ {μ v}, IsPathDirichletEigenpair n μ v → chebyshevPathSeq μ n = 0 := by
      intro μ v hv
      have hseq := pathDirichlet_recurrence_eq_chebyshevPathSeq hn hv.2.1 hv.2.2.2
      have hv1 : v ⟨1, by omega⟩ ≠ 0 := fun h0 ↦ hv.1 (by rw [hseq, h0, zero_smul])
      have hlast := congr_fun hseq (Fin.last n)
      simp only [hv.2.2.1, Pi.smul_apply, smul_eq_mul, Fin.val_last] at hlast
      exact (mul_eq_zero.mp hlast.symm).resolve_left hv1
    have ⟨hdeg, hlc⟩ := chebyshevPathPoly_natDegree_and_leadingCoeff n hn
    have hp_ne : chebyshevPathPoly n ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.leadingCoeff_zero] at hlc; exact pow_ne_zero _ (by norm_num) hlc.symm
    let S : Finset ℝ := (Finset.Ico 1 n).image (pathDirichletEigenval n)
    have hS_sub : S ⊆ (chebyshevPathPoly n).roots.toFinset := by
      intro μ hμ; rcases Finset.mem_image.mp hμ with ⟨j, hj, rfl⟩; rw [Finset.mem_Ico] at hj
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
        chebyshevPathPoly_eval]
      exact hroot (isPathDirichletEigenpair_sine hj.1 hj.2)
    have hinj : Set.InjOn (pathDirichletEigenval n) (Finset.Ico 1 n : Set ℕ) := by
      intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (strictMonoOn_pathDirichletEigenval ha.1 hlt hb.2).2.1.ne
      · rfl
      · exact absurd hab.symm (strictMonoOn_pathDirichletEigenval hb.1 hgt ha.2).2.1.ne
    have hS_card : S.card = n - 1 := by rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    have hroots_card : (chebyshevPathPoly n).roots.toFinset.card ≤ n - 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg.le)
    have hlam_mem : lam ∈ S := by
      rw [Finset.eq_of_subset_of_card_le hS_sub (by omega), Multiset.mem_toFinset,
        Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, chebyshevPathPoly_eval]
      exact hroot hu
    rcases Finset.mem_image.mp hlam_mem with ⟨j, hj, rfl⟩
    rw [Finset.mem_Ico] at hj; exact ⟨j, hj.1, hj.2, rfl⟩
  · rintro ⟨j, hj1, hjn, rfl⟩
    exact ⟨pathDirichletEigenvec n j, isPathDirichletEigenpair_sine hj1 hjn⟩

/-- On an odd-length path graph, `2` is never a Dirichlet eigenvalue of `-Δ`. -/
theorem not_exists_isPathDirichletEigenpair_two_of_odd {n : ℕ} (hn : Odd n) :
    ¬ ∃ u, IsPathDirichletEigenpair n 2 u := by
  rw [exists_isPathDirichletEigenpair_iff]
  rintro ⟨j, hj1, hjn, heq⟩; rw [pathDirichletEigenval_def] at heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_mem : (j : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hn_pos).mpr <| by
      nlinarith [Real.pi_pos, (Nat.cast_le (α := ℝ)).mpr hjn.le]⟩
  have hθ_eq : (j : ℝ) * Real.pi / (n : ℝ) = Real.pi / 2 :=
    Real.strictAntiOn_cos.injOn hθ_mem ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by rw [Real.cos_pi_div_two]; linarith)
  have h2j : (2 * j : ℝ) = (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp at hθ_eq; nlinarith [Real.pi_pos]
  have h2j_nat : 2 * j = n := by exact_mod_cast h2j
  rcases hn with ⟨m, rfl⟩; omega

/-- Whenever `3 ∣ n` and `3 ≤ n`, `1` is a Dirichlet eigenvalue of `-Δ` on `Fin (n + 1)`. -/
theorem exists_isPathDirichletEigenpair_one_of_three_dvd {n : ℕ} (h3 : 3 ∣ n) (hn : 3 ≤ n) :
    ∃ u, IsPathDirichletEigenpair n 1 u := by
  rcases h3 with ⟨m, rfl⟩; rw [exists_isPathDirichletEigenpair_iff]
  refine ⟨m, by omega, by omega, ?_⟩; rw [pathDirichletEigenval_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (m : ℝ) * Real.pi / ((3 * m : ℕ) : ℝ) = Real.pi / 3 by push_cast; field_simp,
    Real.cos_pi_div_three]; ring

/-- Whenever `3 ∣ n` and `3 ≤ n`, `3` is a Dirichlet eigenvalue of `-Δ` on `Fin (n + 1)`. -/
theorem exists_isPathDirichletEigenpair_three_of_three_dvd {n : ℕ} (h3 : 3 ∣ n) (hn : 3 ≤ n) :
    ∃ u, IsPathDirichletEigenpair n 3 u := by
  rcases h3 with ⟨m, rfl⟩; rw [exists_isPathDirichletEigenpair_iff]
  refine ⟨2 * m, by omega, by omega, ?_⟩; rw [pathDirichletEigenval_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((2 * m : ℕ) : ℝ) * Real.pi / ((3 * m : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      push_cast; field_simp; ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

end PathDirichletSpectrum

section SpectralDecimationAndZhukovsky

/-- The 3-step cubic spectral decimation polynomial `R(lam) = lam * (3 - lam)^2`. -/
def cubicDecimationPoly (lam : ℝ) : ℝ := lam * (3 - lam) ^ 2

lemma cubicDecimationPoly_def (lam : ℝ) : cubicDecimationPoly lam = lam * (3 - lam) ^ 2 := rfl

/-- Trigonometric triple-angle decimation: `R(2 - 2 cos θ) = 2 - 2 cos (3 θ)`. -/
theorem cubicDecimationPoly_two_sub_two_cos (θ : ℝ) :
    cubicDecimationPoly (2 - 2 * Real.cos θ) = 2 - 2 * Real.cos (3 * θ) := by
  rw [cubicDecimationPoly_def, Real.cos_three_mul]; ring

/-- Exact 3-step decimation of path-graph Dirichlet eigenvalues. -/
theorem cubicDecimationPoly_pathDirichletEigenval {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    cubicDecimationPoly (pathDirichletEigenval (3 * n) j) = pathDirichletEigenval n j := by
  rw [pathDirichletEigenval_def, pathDirichletEigenval_def, cubicDecimationPoly_two_sub_two_cos]
  congr 2; have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; push_cast; field_simp

/-- Unconditional 3-step interior Laplacian decimation: restricting `-Δ u = lam • u` on
`Fin (3 * n + 1)` to multiples of `3` yields eigenvalue `cubicDecimationPoly lam`. -/
theorem pathGraphLaplacian_coarse_of_eigen {n : ℕ} {lam : ℝ} {u : Fin (3 * n + 1) → ℝ}
    (heig : ∀ k : Fin (3 * n + 1), 1 ≤ k.val → k.val < 3 * n →
      -pathGraphLaplacian u k = lam * u k)
    (q : Fin (n + 1)) (hq1 : 1 ≤ q.val) (hqn : q.val < n) :
    -pathGraphLaplacian (fun k : Fin (n + 1) ↦ u ⟨3 * k.val, by omega⟩) q =
      cubicDecimationPoly lam * u ⟨3 * q.val, by omega⟩ := by
  let f : ℕ → ℝ := fun j ↦ if h : j < 3 * n + 1 then u ⟨j, h⟩ else 0
  have hf : ∀ (j : ℕ) (hj : j < 3 * n + 1), f j = u ⟨j, hj⟩ := fun j hj ↦ by
    dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hj)]
  have heq : ∀ j : ℕ, j + 1 < 3 * n → f j + f (j + 2) - (2 - lam) * f (j + 1) = 0 := by
    intro j hj
    have h1 : 1 ≤ (⟨j + 1, by omega⟩ : Fin (3 * n + 1)).val := by dsimp; omega
    have h := heig ⟨j + 1, by omega⟩ h1 hj
    rw [pathGraphLaplacian_of_interior u h1 hj] at h
    rw [show (⟨(⟨j + 1, by omega⟩ : Fin (3 * n + 1)).val - 1, by omega⟩ : Fin (3 * n + 1)) =
        ⟨j, by omega⟩ from rfl,
      show (⟨(⟨j + 1, by omega⟩ : Fin (3 * n + 1)).val + 1, by dsimp; omega⟩ : Fin (3 * n + 1)) =
        ⟨j + 2, by omega⟩ from rfl] at h
    rw [hf j (by omega), hf (j + 2) (by omega), hf (j + 1) (by omega)]; linarith
  set r : ℕ := 3 * (q.val - 1)
  have hm2 := heq r (by omega)
  have hm1 := heq (r + 1) (by omega)
  have h0 := heq (r + 2) (by omega)
  have hp1 := heq (r + 3) (by omega)
  have hp2 := heq (r + 4) (by omega)
  rw [pathGraphLaplacian_of_interior _ hq1 hqn, cubicDecimationPoly_def,
    ← hf (3 * (q.val - 1)) (by omega), ← hf (3 * (q.val + 1)) (by omega),
    ← hf (3 * q.val) (by omega), show 3 * (q.val - 1) = r by rfl,
    show 3 * q.val = r + 3 by omega, show 3 * (q.val + 1) = r + 6 by omega]
  set α : ℝ := 2 - lam
  linear_combination -hm2 - α * hm1 - (α ^ 2 - 1) * h0 - α * hp1 - hp2

/-- Restricting a Dirichlet eigenpair `(lam, u)` on `Fin (3 * n + 1)` with `lam ≠ 1, 3` to
coarse indices yields a Dirichlet eigenpair on `Fin (n + 1)` with eigenvalue `R(lam)`. -/
theorem isPathDirichletEigenpair_coarse {n : ℕ} {lam : ℝ} {u : Fin (3 * n + 1) → ℝ}
    (hu : IsPathDirichletEigenpair (3 * n) lam u) (hlam1 : lam ≠ 1) (hlam3 : lam ≠ 3) :
    IsPathDirichletEigenpair n (cubicDecimationPoly lam)
      (fun k : Fin (n + 1) ↦ u ⟨3 * k.val, by omega⟩) := by
  refine ⟨?_, by simpa using hu.2.1, ?_,
    fun q hq1 hqn ↦ pathGraphLaplacian_coarse_of_eigen hu.2.2.2 q hq1 hqn⟩
  · intro hzero
    have hn : 1 ≤ n := by have := isPathDirichletEigenpair_one_le hu; omega
    have h0 : u ⟨0, by omega⟩ = 0 := hu.2.1
    have h3 : u ⟨3, by omega⟩ = 0 := by simpa using congr_fun hzero ⟨1, by omega⟩
    have he1 := hu.2.2.2 ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have he2 := hu.2.2.2 ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [pathGraphLaplacian_of_interior u (by dsimp; omega) (by dsimp; omega)] at he1 he2
    rw [show (⟨1 - 1, by omega⟩ : Fin (3 * n + 1)) = ⟨0, by omega⟩ from rfl,
      show (⟨1 + 1, by omega⟩ : Fin (3 * n + 1)) = ⟨2, by omega⟩ from rfl, h0] at he1
    rw [show (⟨2 - 1, by omega⟩ : Fin (3 * n + 1)) = ⟨1, by omega⟩ from rfl,
      show (⟨2 + 1, by omega⟩ : Fin (3 * n + 1)) = ⟨3, by omega⟩ from rfl, h3] at he2
    have hprod : (1 - lam) * (3 - lam) * u ⟨1, by omega⟩ = 0 := by
      linear_combination (2 - lam) * he1 + he2
    have hu1 : u ⟨1, by omega⟩ = 0 := (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hlam1.symm) (sub_ne_zero.mpr hlam3.symm))
    exact hu.1 (by rw [pathDirichlet_recurrence_eq_chebyshevPathSeq (by omega) hu.2.1 hu.2.2.2,
      hu1, zero_smul])
  · dsimp only
    rw [show (⟨3 * (Fin.last n).val, by simp⟩ : Fin (3 * n + 1)) = Fin.last (3 * n) from
      Fin.ext (by simp)]; exact hu.2.2.1

/-- Discriminant `(lam - 2)^2 - 4 = lam * (lam - 4)` of `r^2 + (lam - 2) * r + 1 = 0`. -/
def zhukovskyDiscriminant (lam : ℝ) : ℝ := (lam - 2) ^ 2 - 4

lemma zhukovskyDiscriminant_def (lam : ℝ) : zhukovskyDiscriminant lam = (lam - 2) ^ 2 - 4 := rfl

lemma zhukovskyDiscriminant_eq_mul (lam : ℝ) :
    zhukovskyDiscriminant lam = lam * (lam - 4) := by rw [zhukovskyDiscriminant_def]; ring

lemma zhukovskyDiscriminant_pos {lam : ℝ} (hlam : 4 < lam) :
    0 < zhukovskyDiscriminant lam := by rw [zhukovskyDiscriminant_eq_mul]; nlinarith

/-- Root `(2 - lam + √((lam - 2)^2 - 4)) / 2 ∈ (-1, 0)` of `r^2 + (lam - 2) * r + 1 = 0`. -/
noncomputable def zhukovskyNegRoot (lam : ℝ) : ℝ :=
  (2 - lam + Real.sqrt (zhukovskyDiscriminant lam)) / 2

lemma zhukovskyNegRoot_def (lam : ℝ) :
    zhukovskyNegRoot lam = (2 - lam + Real.sqrt (zhukovskyDiscriminant lam)) / 2 := rfl

/-- Positive Zhukovsky map `-zhukovskyNegRoot lam`, mapping `(4, ∞)` bijectively onto `(0, 1)`. -/
noncomputable def zhukovskyPosMap (lam : ℝ) : ℝ := -zhukovskyNegRoot lam

lemma zhukovskyPosMap_def (lam : ℝ) : zhukovskyPosMap lam = -zhukovskyNegRoot lam := rfl

lemma zhukovskyPosMap_eq (lam : ℝ) :
    zhukovskyPosMap lam = (lam - 2 - Real.sqrt (zhukovskyDiscriminant lam)) / 2 := by
  rw [zhukovskyPosMap_def, zhukovskyNegRoot_def]; ring

/-- Inverse Zhukovsky map `x ↦ 2 + x + 1 / x`, mapping `(0, 1)` bijectively onto `(4, ∞)`. -/
noncomputable def zhukovskyInvMap (x : ℝ) : ℝ := 2 + x + 1 / x

lemma zhukovskyInvMap_def (x : ℝ) : zhukovskyInvMap x = 2 + x + 1 / x := rfl

lemma zhukovskyNegRoot_mem_Ioo {lam : ℝ} (hlam : 4 < lam) :
    zhukovskyNegRoot lam ∈ Set.Ioo (-1 : ℝ) 0 := by
  rw [zhukovskyNegRoot_def]
  have hsq : Real.sqrt (zhukovskyDiscriminant lam) ^ 2 = (lam - 2) ^ 2 - 4 := by
    rw [Real.sq_sqrt (zhukovskyDiscriminant_pos hlam).le, zhukovskyDiscriminant_def]
  exact ⟨by nlinarith [Real.sqrt_nonneg (zhukovskyDiscriminant lam)],
    by nlinarith [Real.sqrt_nonneg (zhukovskyDiscriminant lam)]⟩

lemma zhukovskyPosMap_mem_Ioo {lam : ℝ} (hlam : 4 < lam) :
    zhukovskyPosMap lam ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := zhukovskyNegRoot_mem_Ioo hlam
  rw [zhukovskyPosMap_def]; exact ⟨by linarith [h.2], by linarith [h.1]⟩

lemma zhukovskyInvMap_mem_Ioi {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    zhukovskyInvMap x ∈ Set.Ioi (4 : ℝ) := by
  rw [Set.mem_Ioi, zhukovskyInvMap_def]
  have hx0 : 0 < x := hx.1
  have hdiff : 2 + x + 1 / x - 4 = (1 - x) ^ 2 / x := by field_simp; ring
  have hpos : 0 < (1 - x) ^ 2 / x := div_pos (sq_pos_of_pos (by linarith [hx.2])) hx0
  linarith

lemma zhukovskyInvMap_zhukovskyPosMap {lam : ℝ} (hlam : 4 < lam) :
    zhukovskyInvMap (zhukovskyPosMap lam) = lam := by
  have hx_ne : zhukovskyPosMap lam ≠ 0 := (zhukovskyPosMap_mem_Ioo hlam).1.ne'
  have hquad : zhukovskyPosMap lam ^ 2 - (lam - 2) * zhukovskyPosMap lam + 1 = 0 := by
    rw [zhukovskyPosMap_eq]
    have hsq : Real.sqrt (zhukovskyDiscriminant lam) ^ 2 = (lam - 2) ^ 2 - 4 := by
      rw [Real.sq_sqrt (zhukovskyDiscriminant_pos hlam).le, zhukovskyDiscriminant_def]
    nlinarith
  rw [zhukovskyInvMap_def]; field_simp; linarith

lemma zhukovskyPosMap_zhukovskyInvMap {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    zhukovskyPosMap (zhukovskyInvMap x) = x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hdisc : zhukovskyDiscriminant (zhukovskyInvMap x) = (1 / x - x) ^ 2 := by
    rw [zhukovskyDiscriminant_def, zhukovskyInvMap_def]; field_simp; ring
  have hnonneg : 0 ≤ 1 / x - x := by
    rw [show 1 / x - x = (1 - x ^ 2) / x by field_simp]
    exact div_nonneg (by nlinarith [hx.1, hx.2]) hx.1.le
  rw [zhukovskyPosMap_eq, hdisc, Real.sqrt_sq hnonneg, zhukovskyInvMap_def]; ring

/-- Zhukovsky bijection between `(4, ∞)` and `(0, 1)`. -/
noncomputable def zhukovskyEquiv : Set.Ioi (4 : ℝ) ≃ Set.Ioo (0 : ℝ) 1 where
  toFun lam := ⟨zhukovskyPosMap lam.1, zhukovskyPosMap_mem_Ioo lam.2⟩
  invFun x := ⟨zhukovskyInvMap x.1, zhukovskyInvMap_mem_Ioi x.2⟩
  left_inv lam := Subtype.ext (zhukovskyInvMap_zhukovskyPosMap lam.2)
  right_inv x := Subtype.ext (zhukovskyPosMap_zhukovskyInvMap x.2)

lemma zhukovskyEquiv_def (lam : Set.Ioi (4 : ℝ)) :
    zhukovskyEquiv lam = ⟨zhukovskyPosMap lam.1, zhukovskyPosMap_mem_Ioo lam.2⟩ := rfl

@[simp, grind =] lemma zhukovskyEquiv_apply (lam : Set.Ioi (4 : ℝ)) :
    (zhukovskyEquiv lam : ℝ) = zhukovskyPosMap lam.1 := rfl

@[simp, grind =] lemma zhukovskyEquiv_symm_apply (x : Set.Ioo (0 : ℝ) 1) :
    (zhukovskyEquiv.symm x : ℝ) = zhukovskyInvMap x.1 := rfl

/-- Algebraic 3-step Zhukovsky conjugacy: `zhukovskyInvMap (x ^ 3) = R(zhukovskyInvMap x)`. -/
theorem zhukovskyInvMap_pow_three {x : ℝ} (hx : x ≠ 0) :
    zhukovskyInvMap (x ^ 3) = cubicDecimationPoly (zhukovskyInvMap x) := by
  rw [zhukovskyInvMap_def, zhukovskyInvMap_def, cubicDecimationPoly_def]; field_simp; ring

/-- For `lam > 4`, `zhukovskyInvMap (zhukovskyPosMap lam ^ 3) = cubicDecimationPoly lam`. -/
theorem zhukovskyInvMap_zhukovskyPosMap_pow_three {lam : ℝ} (hlam : 4 < lam) :
    zhukovskyInvMap (zhukovskyPosMap lam ^ 3) = cubicDecimationPoly lam := by
  rw [zhukovskyInvMap_pow_three (zhukovskyPosMap_mem_Ioo hlam).1.ne',
    zhukovskyInvMap_zhukovskyPosMap hlam]

/-- Forward 3-step Zhukovsky conjugacy on `(4, ∞)`. -/
theorem zhukovskyPosMap_cubicDecimationPoly {lam : ℝ} (hlam : 4 < lam) :
    zhukovskyPosMap (cubicDecimationPoly lam) = zhukovskyPosMap lam ^ 3 := by
  have hx := zhukovskyPosMap_mem_Ioo hlam
  have hx3 : zhukovskyPosMap lam ^ 3 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hx.1 3, by nlinarith [hx.1, hx.2, sq_nonneg (zhukovskyPosMap lam)]⟩
  rw [← zhukovskyInvMap_zhukovskyPosMap_pow_three hlam, zhukovskyPosMap_zhukovskyInvMap hx3]

end SpectralDecimationAndZhukovsky

section Witnesses

/-- Positive `[Nontrivial]` witness for `IsPathDirichletEigenpair` on `Fin 3` (`n = 2`). -/
theorem isPathDirichletEigenpair_two_witness :
    IsPathDirichletEigenpair 2 2 ![0, 1, 0] := by
  refine ⟨fun h ↦ by simpa using congr_fun h 1, by simp, by simp [Fin.last],
    fun k hk1 hkn ↦ ?_⟩
  have hk : k = 1 := Fin.ext (by simp; omega)
  subst hk; rw [pathGraphLaplacian_of_interior _ (by simp) (by simp)]; norm_num

/-- Negative `[Nontrivial]` witness for `IsPathDirichletEigenpair` on `Fin 3` (`n = 2`). -/
theorem not_isPathDirichletEigenpair_two_zero :
    ¬ IsPathDirichletEigenpair 2 0 ![0, 1, 0] := by
  intro h; have h1 := h.2.2.2 1 (by simp) (by simp)
  rw [pathGraphLaplacian_of_interior _ (by simp) (by simp)] at h1; norm_num at h1

/-- Negative `[Nontrivial]` witness for `IsPathDirichletEigenpair` on `Fin 4` (`n = 3`). -/
theorem not_isPathDirichletEigenpair_three_two :
    ¬ ∃ u : Fin 4 → ℝ, IsPathDirichletEigenpair 3 2 u :=
  not_exists_isPathDirichletEigenpair_two_of_odd ⟨1, rfl⟩

end Witnesses

end Analysis
