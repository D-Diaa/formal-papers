/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Approximation.ExponentialSumChebyshev.DiffOp
public import PaperLib.Analysis.Approximation.HaarSubspace

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Haar Tangent Perturbations for Real Exponential Sums

This module proves linear independence of exponential-polynomial tangent functions
`(α_u + β_u t) e^{ν_u t}` with strictly increasing exponents, constructs the sign-alternating
Haar tangent perturbation `exists_haar_perturbation` used in the necessity direction of the
Braess–Rice–Kammler Chebyshev alternation theorem, and bridges the tangent basis to
`ContinuousMap.IsHaarSubspace` and `NormedSpace.IsChebyshev` on `C(Set.Icc a₀ b₀, ℝ)`.

## Main declarations

* `ExponentialSumApprox.eq_zero_of_sum_poly_exp`: linear independence of
  `{(α_u + β_u t) exp(ν_u t)}` for strictly increasing `ν`.
* `ExponentialSumApprox.expTangentBasis`, `ExponentialSumApprox.expTangentBasisCM`,
  `ExponentialSumApprox.expTangentSubspace`: the `(n + k)`-element exponential-polynomial tangent
  basis on `ℝ` and in `C(Set.Icc a₀ b₀, ℝ)` together with its span.
* `ExponentialSumApprox.isHaarSubspace_expTangentSubspace`,
  `ExponentialSumApprox.isChebyshev_expTangentSubspace`: the tangent subspace is an
  `(n + k)`-dimensional Haar subspace and hence a Chebyshev subspace of `C(Set.Icc a₀ b₀, ℝ)`.
* `ExponentialSumApprox.exists_haar_perturbation`: given `1 ≤ k ≤ n`, nondegenerate parameters
  `(a, lam)`, and `r ≤ n + k - 1` interior sign-change nodes in `(0, b)`, constructs a tangent
  perturbation `w` alternating with prescribed signs across the partition intervals.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace ExponentialSumApprox

private lemma strictMono_snoc {n : ℕ} {f : Fin n → ℝ} {x : ℝ} (hf : StrictMono f)
    (hx : ∀ i : Fin n, f i < x) : StrictMono (Fin.snoc f x) := by
  intro i j hij; revert hij
  refine Fin.lastCases (Fin.lastCases (fun h ↦ (lt_irrefl _ h).elim)
    (fun i₀ _ ↦ by simp [hx i₀]) i)
    (fun j₀ ↦ Fin.lastCases (fun h ↦ (not_lt_of_ge (Fin.le_last _) h).elim)
      (fun i₀ h ↦ by simpa [Fin.snoc_castSucc] using hf (Fin.castSucc_lt_castSucc_iff.mp h)) i) j

/-- Linear independence of exponential-polynomial functions `(α_u + β_u t) exp(ν_u t)` with
strictly increasing real frequencies `ν`. -/
theorem eq_zero_of_sum_poly_exp (m : ℕ) (ν : Fin m → ℝ) (hν : StrictMono ν)
    (α β : Fin m → ℝ)
    (hsum : ∀ t : ℝ, ∑ u : Fin m, (α u + β u * t) * Real.exp (ν u * t) = 0) :
    ∀ u : Fin m, α u = 0 ∧ β u = 0 := by
  induction m with
  | zero => intro u; exact Fin.elim0 u
  | succ m ih =>
    let νL := ν (Fin.last m); let αL := α (Fin.last m); let βL := β (Fin.last m)
    have hrel : ∀ t : ℝ, αL + βL * t =
        - ∑ u : Fin m, (α u.castSucc + β u.castSucc * t) *
          Real.exp ((ν u.castSucc - νL) * t) := fun t ↦ by
      have ht := hsum t; rw [Fin.sum_univ_castSucc] at ht
      have hmul : ((∑ u : Fin m, (α u.castSucc + β u.castSucc * t) *
          Real.exp (ν u.castSucc * t)) +
          (αL + βL * t) * Real.exp (νL * t)) * Real.exp (-νL * t) = 0 := by rw [ht, zero_mul]
      rw [add_mul, Finset.sum_mul] at hmul
      have hlast : (αL + βL * t) * Real.exp (νL * t) * Real.exp (-νL * t) = αL + βL * t := by
        rw [mul_assoc, ← Real.exp_add, show νL * t + -νL * t = 0 by ring, Real.exp_zero, mul_one]
      have hterm : ∀ u : Fin m, (α u.castSucc + β u.castSucc * t) *
          Real.exp (ν u.castSucc * t) * Real.exp (-νL * t) =
          (α u.castSucc + β u.castSucc * t) * Real.exp ((ν u.castSucc - νL) * t) := fun u ↦ by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp_rw [hterm] at hmul; rw [hlast] at hmul; linarith
    have htend : Tendsto (fun t ↦ αL + βL * t) atTop (𝓝 0) := by
      rw [show (fun t ↦ αL + βL * t) = fun t ↦ - ∑ u : Fin m, (α u.castSucc + β u.castSucc * t) *
          Real.exp ((ν u.castSucc - νL) * t) from funext hrel, ← neg_zero]
      refine Tendsto.neg ?_
      have hterm0 : ∀ u : Fin m, Tendsto
          (fun t ↦ (α u.castSucc + β u.castSucc * t) * Real.exp ((ν u.castSucc - νL) * t))
          atTop (𝓝 0) := fun u ↦ by
        have hγ : 0 < νL - ν u.castSucc := sub_pos.mpr (hν (Fin.castSucc_lt_last u))
        have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp ((ν u.castSucc - νL) * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr (hν (Fin.castSucc_lt_last u))))
        have htexp0 : Tendsto (fun t : ℝ ↦ t * Real.exp ((ν u.castSucc - νL) * t))
            atTop (𝓝 0) := by
          have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_id.const_mul_atTop hγ)).const_mul (νL - ν u.castSucc)⁻¹
          rw [mul_zero] at h2
          refine h2.congr fun t ↦ ?_
          dsimp only [Function.comp_apply, id_eq]
          rw [pow_one, show -((νL - ν u.castSucc) * t) = (ν u.castSucc - νL) * t by ring]
          field_simp [hγ.ne']
        rw [show (fun t : ℝ ↦ (α u.castSucc + β u.castSucc * t) *
            Real.exp ((ν u.castSucc - νL) * t)) = fun t ↦ α u.castSucc *
            Real.exp ((ν u.castSucc - νL) * t) + β u.castSucc *
            (t * Real.exp ((ν u.castSucc - νL) * t)) from funext fun t ↦ by ring]
        simpa using (hexp0.const_mul (α u.castSucc)).add (htexp0.const_mul (β u.castSucc))
      classical
      have hind : ∀ S : Finset (Fin m), Tendsto (fun t ↦ ∑ u ∈ S,
          (α u.castSucc + β u.castSucc * t) * Real.exp ((ν u.castSucc - νL) * t))
          atTop (𝓝 0) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert u S hnot ih =>
          rw [show (fun t ↦ ∑ v ∈ insert u S, (α v.castSucc + β v.castSucc * t) *
              Real.exp ((ν v.castSucc - νL) * t)) = fun t ↦ (α u.castSucc + β u.castSucc * t) *
              Real.exp ((ν u.castSucc - νL) * t) + ∑ v ∈ S, (α v.castSucc + β v.castSucc * t) *
              Real.exp ((ν v.castSucc - νL) * t) from
                funext fun t ↦ by simp [Finset.sum_insert hnot]]
          simpa using (hterm0 u).add ih
      exact hind Finset.univ
    have hβL : βL = 0 := by
      have hdiv0 : Tendsto (fun t : ℝ ↦ (αL + βL * t) * t⁻¹) atTop (𝓝 0) := by
        simpa using htend.mul tendsto_inv_atTop_zero
      have hdivβ : Tendsto (fun t : ℝ ↦ (αL + βL * t) * t⁻¹) atTop (𝓝 βL) := by
        refine (by simpa using (tendsto_inv_atTop_zero.const_mul αL).add tendsto_const_nhds :
          Tendsto (fun t : ℝ ↦ αL * t⁻¹ + βL) atTop (𝓝 βL)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']
      exact tendsto_nhds_unique hdivβ hdiv0
    have hαL : αL = 0 := by simpa [hβL] using htend
    have hprev := ih (fun u ↦ ν u.castSucc)
      (fun i j hij ↦ hν (Fin.castSucc_lt_castSucc_iff.mpr hij))
      (fun u ↦ α u.castSucc) (fun u ↦ β u.castSucc) fun t ↦ by
        have ht := hsum t; rw [Fin.sum_univ_castSucc] at ht
        have hlast0 : (α (Fin.last m) + β (Fin.last m) * t) *
            Real.exp (ν (Fin.last m) * t) = 0 := by
          change (αL + βL * t) * Real.exp (νL * t) = 0; simp [hαL, hβL]
        linarith
    exact Fin.lastCases ⟨hαL, hβL⟩ hprev

private noncomputable def haarAuxFreq {k n : ℕ} (hk : 1 ≤ k) (lam : Fin k → ℝ) :
    Fin (n - k) → ℝ :=
  fun j ↦ lam ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ + (j : ℝ) + 1

private noncomputable def haarTangentBasis {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a lam : Fin k → ℝ) : Fin (n + k) → ℝ → ℝ :=
  (Fin.append (fun i : Fin k ↦ fun t ↦ Real.exp (lam i * t))
    (Fin.append (fun i : Fin k ↦ fun t ↦ a i * t * Real.exp (lam i * t))
      (fun j : Fin (n - k) ↦ fun t ↦ Real.exp (haarAuxFreq hk lam j * t)))) ∘
    finCongr (by omega : n + k = k + (k + (n - k)))

private lemma haarTangentBasis_contDiff_infty {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a lam : Fin k → ℝ) (ℓ : Fin (n + k)) : ContDiff ℝ ∞ (haarTangentBasis hk hkn a lam ℓ) := by
  dsimp only [haarTangentBasis, Function.comp_apply]
  refine Fin.addCases
    (fun _ ↦ by simp only [Fin.append_left]; exact (contDiff_const.mul contDiff_id).exp)
    (Fin.addCases
      (fun _ ↦ by
        simp only [Fin.append_right, Fin.append_left]
        exact (contDiff_const.mul contDiff_id).mul ((contDiff_const.mul contDiff_id).exp))
      (fun _ ↦ by simp only [Fin.append_right]; exact (contDiff_const.mul contDiff_id).exp))
    (finCongr (by omega : n + k = k + (k + (n - k))) ℓ)

private lemma haarTangentBasis_ode {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a lam : Fin k → ℝ) :
    let L_lam : List ℝ := List.ofFn fun i : Fin k ↦ -lam i
    let Λ : List ℝ := (L_lam ++ L_lam) ++ List.ofFn fun j : Fin (n - k) ↦ -haarAuxFreq hk lam j
    Λ.length = n + k ∧
      ∀ ℓ : Fin (n + k), applyDiffPoly Λ (haarTangentBasis hk hkn a lam ℓ) = 0 := by
  let L_lam : List ℝ := List.ofFn fun i : Fin k ↦ -lam i
  let L_mu : List ℝ := List.ofFn fun j : Fin (n - k) ↦ -haarAuxFreq hk lam j
  let Λ : List ℝ := (L_lam ++ L_lam) ++ L_mu
  refine ⟨by simp; omega, fun ℓ ↦ ?_⟩
  dsimp only [haarTangentBasis, Function.comp_apply]
  refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_))
    (finCongr (by omega : n + k = k + (k + (n - k))) ℓ)
  · simp only [Fin.append_left]
    refine applyDiffPoly_eq_zero_of_mem (α := -lam i)
      (contDiff_const.mul contDiff_id).exp ?_ ?_
    · change -lam i ∈ (L_lam ++ L_lam) ++ L_mu
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · ext t; simp only [applyDiffFactor_apply, Pi.zero_apply]
      rw [(((hasDerivAt_id' t).const_mul (lam i)).exp).deriv]; ring
  · simp only [Fin.append_right, Fin.append_left]
    have hmem : -lam i ∈ L_lam := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hstep1 : applyDiffFactor (-lam i) (fun t ↦ a i * t * Real.exp (lam i * t)) =
        fun t ↦ a i * Real.exp (lam i * t) := by
      ext t; simp only [applyDiffFactor_apply]
      rw [(((hasDerivAt_id' t).const_mul (a i)).fun_mul
        (((hasDerivAt_id' t).const_mul (lam i)).exp)).deriv]; ring
    have hstep2 : applyDiffFactor (-lam i) (fun t ↦ a i * Real.exp (lam i * t)) = 0 := by
      ext t; simp only [applyDiffFactor_apply, Pi.zero_apply]
      rw [((((hasDerivAt_id' t).const_mul (lam i)).exp).const_mul (a i)).deriv]; ring
    have hf1 : ContDiff ℝ ∞ (fun t ↦ a i * t * Real.exp (lam i * t)) :=
      (contDiff_const.mul contDiff_id).mul ((contDiff_const.mul contDiff_id).exp)
    have hf2 : ContDiff ℝ ∞ (fun t ↦ a i * Real.exp (lam i * t)) :=
      contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)
    rcases List.mem_iff_append.mp hmem with ⟨l₁, l₂, hl_eq⟩
    change applyDiffPoly ((L_lam ++ L_lam) ++ L_mu) _ = 0
    rw [List.append_assoc, applyDiffPoly_append, applyDiffPoly_append,
      show applyDiffPoly L_lam (fun t ↦ a i * t * Real.exp (lam i * t)) =
        applyDiffPoly (l₁ ++ l₂) (fun t ↦ a i * Real.exp (lam i * t)) from by
      rw [hl_eq, applyDiffPoly_perm List.perm_middle hf1, applyDiffPoly_cons, hstep1],
      ← applyDiffPoly_append (l₁ ++ l₂) L_lam,
      applyDiffPoly_perm (List.perm_append_comm (l₁ := l₁ ++ l₂) (l₂ := L_lam)) hf2,
      applyDiffPoly_append L_lam (l₁ ++ l₂), applyDiffPoly_eq_zero_of_mem hf2 hmem hstep2,
      applyDiffPoly_zero, applyDiffPoly_zero]
  · simp only [Fin.append_right]
    refine applyDiffPoly_eq_zero_of_mem (α := -haarAuxFreq hk lam j)
      (contDiff_const.mul contDiff_id).exp ?_ ?_
    · change -haarAuxFreq hk lam j ∈ (L_lam ++ L_lam) ++ L_mu
      exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    · ext t; simp only [applyDiffFactor_apply, Pi.zero_apply]
      rw [(((hasDerivAt_id' t).const_mul (haarAuxFreq hk lam j)).exp).deriv]; ring

private lemma haarTangentBasis_linear_indep {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0)
    (v : Fin (n + k) → ℝ)
    (hv : ∀ t : ℝ, ∑ ℓ : Fin (n + k), v ℓ * haarTangentBasis hk hkn a lam ℓ t = 0) :
    v = 0 := by
  let hn_cong := finCongr (by omega : n = k + (n - k))
  let ν : Fin n → ℝ := (Fin.append lam (haarAuxFreq hk lam)) ∘ hn_cong
  have hν_mono : StrictMono ν := fun i j hij ↦ by
    have hij' : hn_cong i < hn_cong j := hij
    dsimp only [ν, Function.comp_apply]; revert hij'
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ _ ↦ ?_) (hn_cong j))
      (fun i₂ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ hij' ↦ ?_) (hn_cong j)) (hn_cong i)
    · simp only [Fin.append_left]; exact hlam (show (i₁ : ℕ) < j₁ from hij')
    · simp only [Fin.append_left, Fin.append_right, haarAuxFreq]
      have hle : lam i₁ ≤ lam ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ :=
        hlam.monotone (Fin.mk_le_mk.mpr (by have := i₁.2; omega))
      have hnn : (0 : ℝ) ≤ (j₂ : ℕ) := Nat.cast_nonneg _; linarith
    · exfalso; have h1 : (Fin.natAdd k i₂ : ℕ) < (Fin.castAdd (n - k) j₁ : ℕ) := hij'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
    · simp only [Fin.append_right, haarAuxFreq]
      have hcast : ((i₂ : ℕ) : ℝ) < ((j₂ : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (by simpa using (show (Fin.natAdd k i₂ : ℕ) < Fin.natAdd k j₂ from hij'))
      linarith
  let e_cong := finCongr (by omega : n + k = k + (k + (n - k)))
  let v1 : Fin k → ℝ := fun i ↦ v (e_cong.symm (Fin.castAdd (k + (n - k)) i))
  let v2 : Fin k → ℝ := fun i ↦ v (e_cong.symm (Fin.natAdd k (Fin.castAdd (n - k) i)))
  let v3 : Fin (n - k) → ℝ := fun j ↦ v (e_cong.symm (Fin.natAdd k (Fin.natAdd k j)))
  let α : Fin n → ℝ := (Fin.append v1 v3) ∘ hn_cong
  let β : Fin n → ℝ := (Fin.append (fun i ↦ v2 i * a i) (0 : Fin (n - k) → ℝ)) ∘ hn_cong
  have hrewrite : ∀ t : ℝ, ∑ u : Fin n, (α u + β u * t) * Real.exp (ν u * t) =
      ∑ ℓ : Fin (n + k), v ℓ * haarTangentBasis hk hkn a lam ℓ t := fun t ↦ by
    rw [← Equiv.sum_comp hn_cong.symm, Fin.sum_univ_add, ← Equiv.sum_comp e_cong.symm,
      Fin.sum_univ_add, Fin.sum_univ_add, ← add_assoc]
    simp only [α, β, ν, haarTangentBasis, Function.comp_apply, Equiv.apply_symm_apply,
      Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, add_zero, v1, v2, v3,
      hn_cong, e_cong]
    rw [← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hab0 := eq_zero_of_sum_poly_exp n ν hν_mono α β fun t ↦ by rw [hrewrite t, hv t]
  ext ℓ; rw [← Equiv.symm_apply_apply e_cong ℓ]
  refine Fin.addCases (fun i ↦ ?_) (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)) (e_cong ℓ)
  · simpa [α, v1, Equiv.apply_symm_apply, Fin.append_left] using
      (hab0 (hn_cong.symm (Fin.castAdd (n - k) i))).1
  · have hβ0 := (hab0 (hn_cong.symm (Fin.castAdd (n - k) i))).2
    simp only [β, Function.comp_apply, Equiv.apply_symm_apply, Fin.append_left,
      mul_eq_zero] at hβ0
    exact hβ0.resolve_right (ha i)
  · simpa [α, v3, Equiv.apply_symm_apply, Fin.append_right] using
      (hab0 (hn_cong.symm (Fin.natAdd k j))).1

private lemma haar_eval_det_const_sign {N : ℕ} {Λ : List ℝ} (hΛ : Λ.length = N)
    {φ : Fin N → ℝ → ℝ} (hφ_infty : ∀ ℓ, ContDiff ℝ ∞ (φ ℓ))
    (hφ_ode : ∀ ℓ, applyDiffPoly Λ (φ ℓ) = 0)
    (hφ_indep : ∀ v : Fin N → ℝ, (∀ t, ∑ ℓ, v ℓ * φ ℓ t = 0) → v = 0) :
    ∃ τ₀ : ℝ, (τ₀ = 1 ∨ τ₀ = -1) ∧
      ∀ {z : Fin N → ℝ}, StrictMono z → 0 < τ₀ * (Matrix.of fun j ℓ ↦ φ ℓ (z j)).det := by
  let Δ : (Fin N → ℝ) → ℝ := fun z ↦ (Matrix.of fun j ℓ ↦ φ ℓ (z j)).det
  have hΔ_ne : ∀ {z : Fin N → ℝ}, StrictMono z → Δ z ≠ 0 := by
    intro z hz hdet
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv_mul⟩
    apply hv_ne; refine hφ_indep v fun t ↦ ?_
    cases N with
    | zero => simp
    | succ N' =>
      let wv : ℝ → ℝ := fun s ↦ ∑ ℓ : Fin (N' + 1), v ℓ * φ ℓ s
      have hwv_infty : ContDiff ℝ ∞ wv := ContDiff.sum fun ℓ _ ↦ contDiff_const.mul (hφ_infty ℓ)
      have hwv_ode : applyDiffPoly Λ wv = 0 := by
        have hind : ∀ S : Finset (Fin (N' + 1)),
            applyDiffPoly Λ (fun s ↦ ∑ ℓ ∈ S, v ℓ * φ ℓ s) = 0 := fun S ↦ by
          classical
          induction S using Finset.induction_on with
          | empty => exact applyDiffPoly_zero Λ
          | @insert ℓ S hnot ih =>
            rw [show (fun s ↦ ∑ u ∈ insert ℓ S, v u * φ u s) =
                (fun s ↦ v ℓ * φ ℓ s) + (fun s ↦ ∑ u ∈ S, v u * φ u s) from
                funext fun s ↦ by simp [Finset.sum_insert hnot],
              applyDiffPoly_add (contDiff_const.mul (hφ_infty ℓ))
                (ContDiff.sum fun u _ ↦ contDiff_const.mul (hφ_infty u)), ih, add_zero,
              show (fun s ↦ v ℓ * φ ℓ s) = v ℓ • φ ℓ from rfl,
              applyDiffPoly_smul (hφ_infty ℓ), hφ_ode ℓ, smul_zero]
        exact hind Finset.univ
      let z_ext : Fin (N' + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) z (z (Fin.last N') + 1)
      let σw : ℝ := if 0 ≤ ((-1 : ℝ) ^ (N' + 1)) * wv (z (Fin.last N') + 1) then 1 else -1
      have hσw : σw = 1 ∨ σw = -1 := by dsimp only [σw]; split_ifs <;> simp
      have hwv_zero : ∀ j : Fin (Λ.length + 1),
          0 ≤ σw * ((-1 : ℝ) ^ (j : ℕ)) *
            wv (z_ext (Fin.cast (congrArg (· + 1) hΛ) j)) := fun j ↦ by
        let j' : Fin (N' + 2) := Fin.cast (congrArg (· + 1) hΛ) j
        change 0 ≤ σw * ((-1 : ℝ) ^ (j' : ℕ)) * wv (z_ext j')
        refine Fin.lastCases ?_ ?_ j'
        · dsimp only [z_ext]
          rw [Fin.snoc_last (α := fun _ ↦ ℝ) (z (Fin.last N') + 1) z, Fin.val_last]
          dsimp only [σw]; split_ifs with hnn
          · simpa using hnn
          · push Not at hnn; linarith
        · intro i; have hrow := congrFun hv_mul i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
          have hwvi : wv (z i) = 0 := by dsimp only [wv]; simpa [mul_comm] using hrow
          dsimp only [z_ext]
          rw [Fin.snoc_castSucc (α := fun _ ↦ ℝ) (z (Fin.last N') + 1) z i, hwvi, mul_zero]
      exact eq_zero_of_weakAlternation_realRootedODE
        (hwv_infty.of_le (WithTop.coe_le_coe.mpr le_top)) hwv_ode
        ((strictMono_snoc hz fun i ↦ lt_of_le_of_lt (hz.monotone (Fin.le_last i))
          (lt_add_one _)).comp (Fin.cast_strictMono (congrArg (· + 1) hΛ))) hσw hwv_zero t
  let z_ref : Fin N → ℝ := fun j ↦ (j : ℝ)
  have hz_ref_mono : StrictMono z_ref := fun i j hij ↦ Nat.cast_lt.mpr hij
  let τ₀ : ℝ := if 0 < Δ z_ref then 1 else -1
  have hτ₀_sign : τ₀ = 1 ∨ τ₀ = -1 := by dsimp only [τ₀]; split_ifs <;> simp
  have hτ₀_ref : 0 < τ₀ * Δ z_ref := by
    dsimp only [τ₀]; split_ifs with hpos
    · simpa using hpos
    · push Not at hpos; linarith [lt_of_le_of_ne hpos (hΔ_ne hz_ref_mono)]
  refine ⟨τ₀, hτ₀_sign, fun {z} hz ↦ ?_⟩
  by_contra hle; push Not at hle
  let γ : ℝ → Fin N → ℝ := fun s j ↦ (1 - s) * z_ref j + s * z j
  have hγ_mono : ∀ s ∈ Set.Icc (0 : ℝ) 1, StrictMono (γ s) := fun s hs i j hij ↦ by
    dsimp only [γ]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simpa using hz_ref_mono hij
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · simpa using hz hij
      · exact add_lt_add (mul_lt_mul_of_pos_left (hz_ref_mono hij) (sub_pos.mpr hs1))
          (mul_lt_mul_of_pos_left (hz hij) hs0)
  let ψ : ℝ → ℝ := fun s ↦ τ₀ * Δ (γ s)
  have hψ_cont : Continuous ψ := continuous_const.mul (Continuous.matrix_det (continuous_matrix
    fun j ℓ ↦ ((hφ_infty ℓ).continuous).comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))))
  have h0_mem : (0 : ℝ) ∈ Set.Icc (ψ 1) (ψ 0) := ⟨by simpa [ψ, γ] using hle, by
    simpa [ψ, γ] using hτ₀_ref.le⟩
  rcases intermediate_value_Icc' zero_le_one hψ_cont.continuousOn h0_mem with ⟨s, hs, hs0⟩
  exact hΔ_ne (hγ_mono s hs) ((mul_eq_zero.mp hs0).resolve_left
    (by rcases hτ₀_sign with h | h <;> simp [h]))

/-! ### Haar and Chebyshev property of the tangent subspace -/

/-- The `(n + k)`-element exponential-polynomial tangent basis on `ℝ`, consisting of
`t ↦ exp (lam i * t)`, `t ↦ a i * t * exp (lam i * t)`, and `n - k` auxiliary exponentials
`t ↦ exp ((lam (k - 1) + j + 1) * t)`. -/
noncomputable def expTangentBasis {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a lam : Fin k → ℝ) : Fin (n + k) → ℝ → ℝ :=
  haarTangentBasis hk hkn a lam

private lemma expTangentBasis_eq {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a lam : Fin k → ℝ) :
    expTangentBasis hk hkn a lam = haarTangentBasis hk hkn a lam :=
  rfl

/-- The `(n + k)`-element exponential-polynomial tangent basis restricted to
`C(Set.Icc a₀ b₀, ℝ)`. -/
noncomputable def expTangentBasisCM {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a lam : Fin k → ℝ)
    (a₀ b₀ : ℝ) : Fin (n + k) → C(Set.Icc a₀ b₀, ℝ) :=
  fun ℓ ↦ ⟨(Set.Icc a₀ b₀).domRestrict (expTangentBasis hk hkn a lam ℓ),
    (haarTangentBasis_contDiff_infty hk hkn a lam ℓ).continuous.continuousOn.domRestrict⟩

@[simp]
theorem expTangentBasisCM_apply {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a lam : Fin k → ℝ)
    (a₀ b₀ : ℝ) (ℓ : Fin (n + k)) (t : Set.Icc a₀ b₀) :
    expTangentBasisCM hk hkn a lam a₀ b₀ ℓ t = expTangentBasis hk hkn a lam ℓ t.1 := by
  rfl

/-- The `(n + k)`-dimensional tangent subspace of `C(Set.Icc a₀ b₀, ℝ)` spanned by
`expTangentBasisCM`. -/
noncomputable def expTangentSubspace {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a lam : Fin k → ℝ)
    (a₀ b₀ : ℝ) : Submodule ℝ C(Set.Icc a₀ b₀, ℝ) :=
  Submodule.span ℝ (Set.range (expTangentBasisCM hk hkn a lam a₀ b₀))

theorem expTangentSubspace_def {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a lam : Fin k → ℝ)
    (a₀ b₀ : ℝ) :
    expTangentSubspace hk hkn a lam a₀ b₀ =
      Submodule.span ℝ (Set.range (expTangentBasisCM hk hkn a lam a₀ b₀)) := by
  rfl

/-- For `1 ≤ k ≤ n`, strictly increasing exponents `lam`, nonzero coefficients `a`, and
`a₀ < b₀`, the tangent subspace `expTangentSubspace` is an `(n + k)`-dimensional Haar subspace
of `C(Set.Icc a₀ b₀, ℝ)`. -/
theorem isHaarSubspace_expTangentSubspace {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    ContinuousMap.IsHaarSubspace (expTangentSubspace hk hkn a lam a₀ b₀) (n + k) := by
  let φ := haarTangentBasis hk hkn a lam
  rcases haarTangentBasis_ode hk hkn a lam with ⟨hΛ_len, hφ_ode⟩
  rcases haar_eval_det_const_sign hΛ_len (haarTangentBasis_contDiff_infty hk hkn a lam) hφ_ode
    (haarTangentBasis_linear_indep hk hkn hlam ha) with ⟨τ₀, _, hΔ_pos⟩
  have hli : LinearIndependent ℝ (expTangentBasisCM hk hkn a lam a₀ b₀) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv_sum ℓ
    let x₀ : Fin (n + k) → ℝ := fun j ↦
      a₀ + (((j : ℕ) : ℝ) + 1) / (((n + k : ℕ) : ℝ) + 1) * (b₀ - a₀)
    have hden : (0 : ℝ) < ((n + k : ℕ) : ℝ) + 1 := by positivity
    have hba : 0 < b₀ - a₀ := sub_pos.mpr hab
    have hx₀_mono : StrictMono x₀ := fun i j hij ↦ by
      dsimp only [x₀]
      have hcast : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
      nlinarith [div_lt_div_of_pos_right (by linarith : ((i : ℕ) : ℝ) + 1 < ((j : ℕ) : ℝ) + 1)
        hden]
    have hx₀_mem : ∀ j : Fin (n + k), x₀ j ∈ Set.Icc a₀ b₀ := fun j ↦ by
      dsimp only [x₀]
      have hj_nn : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 := by positivity
      have hnum : ((j : ℕ) : ℝ) + 1 ≤ ((n + k : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.succ_le_succ j.2.le)
      have hfrac_nn : 0 ≤ (((j : ℕ) : ℝ) + 1) / (((n + k : ℕ) : ℝ) + 1) :=
        div_nonneg hj_nn hden.le
      have hfrac_le : (((j : ℕ) : ℝ) + 1) / (((n + k : ℕ) : ℝ) + 1) ≤ 1 :=
        (div_le_one hden).mpr hnum
      exact ⟨le_add_of_nonneg_right (mul_nonneg hfrac_nn hba.le), by nlinarith⟩
    let M₀ : Matrix (Fin (n + k)) (Fin (n + k)) ℝ := Matrix.of fun j ℓ ↦ φ ℓ (x₀ j)
    have hM₀_det : M₀.det ≠ 0 := by
      have hpos := hΔ_pos hx₀_mono
      intro hzero
      rw [show (Matrix.of fun j ℓ ↦ φ ℓ (x₀ j)) = M₀ from rfl, hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hv_mul : M₀.mulVec v = 0 := by
      ext j
      simp only [M₀, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      have hj := congrArg (fun f : C(Set.Icc a₀ b₀, ℝ) ↦ f ⟨x₀ j, hx₀_mem j⟩) hv_sum
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.coe_zero,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, expTangentBasisCM_apply,
        expTangentBasis_eq] at hj
      simpa only [φ, mul_comm] using hj
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hM₀_det hv_mul
    exact congrFun hv0 ℓ
  let b : Module.Basis (Fin (n + k)) ℝ (expTangentSubspace hk hkn a lam a₀ b₀) :=
    Module.Basis.span hli
  rw [ContinuousMap.isHaarSubspace_iff_det_haarMatrix_ne_zero b]
  intro y hy_inj
  let yval : Fin (n + k) → ℝ := fun j ↦ (y j).1
  have hyval_inj : Function.Injective yval := fun i j hij ↦ hy_inj (Subtype.ext hij)
  let σ : Equiv.Perm (Fin (n + k)) := Tuple.sort yval
  have hy_mono : StrictMono (yval ∘ σ) :=
    (Tuple.monotone_sort yval).strictMono_of_injective (hyval_inj.comp σ.injective)
  have hmat_eq :
      (ContinuousMap.haarMatrix (fun ℓ ↦ (b ℓ : C(Set.Icc a₀ b₀, ℝ))) y).submatrix σ id =
        Matrix.of fun j ℓ ↦ φ ℓ ((yval ∘ σ) j) := by
    ext j ℓ
    simp only [Matrix.submatrix_apply, ContinuousMap.haarMatrix_apply, id_eq, Matrix.of_apply,
      Function.comp_apply, yval]
    have hb_eq : (b ℓ : C(Set.Icc a₀ b₀, ℝ)) = expTangentBasisCM hk hkn a lam a₀ b₀ ℓ :=
      congrArg Subtype.val (Module.Basis.span_apply hli ℓ)
    rw [hb_eq, expTangentBasisCM_apply, expTangentBasis_eq]
  have hdet_sort :
      (ContinuousMap.haarMatrix (fun ℓ ↦ (b ℓ : C(Set.Icc a₀ b₀, ℝ))) y).det ≠ 0 := by
    have hpos := hΔ_pos hy_mono
    have hdet_perm :
        ((ContinuousMap.haarMatrix (fun ℓ ↦ (b ℓ : C(Set.Icc a₀ b₀, ℝ))) y).submatrix
          σ id).det =
          (Equiv.Perm.sign σ : ℝ) *
            (ContinuousMap.haarMatrix (fun ℓ ↦ (b ℓ : C(Set.Icc a₀ b₀, ℝ))) y).det := by
      simpa using (Matrix.det_permute (R := ℝ) σ
        (ContinuousMap.haarMatrix (fun ℓ ↦ (b ℓ : C(Set.Icc a₀ b₀, ℝ))) y))
    intro hzero
    rw [hmat_eq] at hdet_perm
    rw [hzero, mul_zero] at hdet_perm
    rw [hdet_perm, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact hdet_sort

/-- For `1 ≤ k ≤ n`, strictly increasing exponents `lam`, nonzero coefficients `a`, and
`a₀ < b₀`, the tangent subspace `expTangentSubspace` is a Chebyshev subspace of
`C(Set.Icc a₀ b₀, ℝ)`. -/
theorem isChebyshev_expTangentSubspace {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) :
    NormedSpace.IsChebyshev (expTangentSubspace hk hkn a lam a₀ b₀ : Set C(Set.Icc a₀ b₀, ℝ)) := by
  have : CompactSpace (Set.Icc a₀ b₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hHaar := isHaarSubspace_expTangentSubspace hk hkn hlam ha hab
  have : FiniteDimensional ℝ (expTangentSubspace hk hkn a lam a₀ b₀) := hHaar.finiteDimensional
  exact (ContinuousMap.isChebyshev_iff_exists_isHaarSubspace _).mpr ⟨n + k, hHaar⟩

/-! ### Existence of alternating Haar tangent perturbations -/

/-- Existence of a tangent-space exponential-polynomial perturbation alternating in sign across a
sub-Chebyshev partition of `[0, b]`. -/
theorem exists_haar_perturbation {b : ℝ}
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {a lam : Fin k → ℝ} (hlam : StrictMono lam) (ha : ∀ i, a i ≠ 0)
    {r : ℕ} (hr : r ≤ n + k - 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : Fin (r + 2) → ℝ} (hp : StrictMono p) (hpL : p (Fin.last (r + 1)) = b) :
    ∃ (c d : Fin k → ℝ) (e : Fin (n - k) → ℝ) (μ : Fin (n - k) → ℝ),
      let w : ℝ → ℝ := fun t ↦
        (∑ i : Fin k, c i * Real.exp (lam i * t)) +
          (∑ i : Fin k, d i * a i * t * Real.exp (lam i * t)) +
          (∑ j : Fin (n - k), e j * Real.exp (μ j * t))
      (∀ m : Fin r, w (p m.succ.castSucc) = 0) ∧
        (∀ (m : Fin (r + 1)) (t : ℝ), t ∈ Set.Icc (p m.castSucc) (p m.succ) →
          (∀ q : Fin r, t ≠ p q.succ.castSucc) →
          0 < σ * ((-1 : ℝ) ^ (m : ℕ)) * w t) := by
  let N : ℕ := n + k; let φ : Fin N → ℝ → ℝ := haarTangentBasis hk hkn a lam
  rcases haarTangentBasis_ode hk hkn a lam with ⟨hΛ_len, hφ_ode⟩
  rcases haar_eval_det_const_sign hΛ_len (haarTangentBasis_contDiff_infty hk hkn a lam) hφ_ode
    (haarTangentBasis_linear_indep hk hkn hlam ha) with ⟨τ₀, _, hΔ_pos⟩
  have hN_eq : N = k + (k + (n - k)) := by omega
  have hN_succ : N = (N - 1) + 1 := by omega
  have hN1_eq : N - 1 = r + (N - 1 - r) := by omega
  let e_cong := finCongr hN_eq; let e_r := finCongr hN1_eq
  let ξ : Fin (N - 1) → ℝ := (Fin.append (fun q : Fin r ↦ p q.succ.castSucc)
      (fun q : Fin (N - 1 - r) ↦ b + ((q : ℕ) + 1 : ℝ))) ∘ e_r
  have hξ_mono : StrictMono ξ := fun i j hij ↦ by
    have hij' : e_r i < e_r j := hij
    dsimp only [ξ, Function.comp_apply]; revert hij'
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ _ ↦ ?_) (e_r j))
      (fun i₂ ↦ Fin.addCases (fun j₁ hij' ↦ ?_) (fun j₂ hij' ↦ ?_) (e_r j)) (e_r i)
    · simp only [Fin.append_left]
      exact hp (Fin.castSucc_lt_castSucc_iff.mpr
        (Fin.succ_lt_succ_iff.mpr (show (i₁ : ℕ) < j₁ from hij')))
    · simp only [Fin.append_left, Fin.append_right]
      have hle : p i₁.succ.castSucc ≤ p (Fin.last (r + 1)) := hp.monotone (Fin.le_last _)
      rw [hpL] at hle
      have hpos : (0 : ℝ) < ((j₂ : ℕ) + 1 : ℝ) := by positivity
      linarith
    · exfalso; have h1 : (Fin.natAdd r i₂ : ℕ) < (Fin.castAdd (N - 1 - r) j₁ : ℕ) := hij'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega
    · simp only [Fin.append_right]
      have hlt : (i₂ : ℕ) < (j₂ : ℕ) := by
        have h1 : (Fin.natAdd r i₂ : ℕ) < (Fin.natAdd r j₂ : ℕ) := hij'; simpa using h1
      have hcast : ((i₂ : ℕ) : ℝ) < ((j₂ : ℕ) : ℝ) := Nat.cast_lt.mpr hlt; linarith
  let rowMat : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t ↦ Matrix.of fun j ℓ ↦
    if hj : (j : ℕ) = 0 then φ ℓ t else φ ℓ (ξ ⟨(j : ℕ) - 1, by have := j.2; omega⟩)
  let w₀ : ℝ → ℝ := fun t ↦ (rowMat t).det
  let ins : (m : ℕ) → (hm : m < N) → ℝ → Fin N → ℝ := fun m hm t j ↦
    if hj1 : (j : ℕ) < m then ξ ⟨j, by omega⟩
    else if hj2 : (j : ℕ) = m then t else ξ ⟨(j : ℕ) - 1, by have := j.2; omega⟩
  have hw₀_ins : ∀ (m : ℕ) (hm : m < N) (t : ℝ),
      w₀ t = ((-1 : ℝ) ^ m) * (Matrix.of fun j ℓ ↦ φ ℓ (ins m hm t j)).det := by
    intro m hm t; induction m with
    | zero =>
      simp only [pow_zero, one_mul]; dsimp only [w₀, rowMat]; congr 1; ext j ℓ
      simp only [Matrix.of_apply, ins]
      by_cases hj : (j : ℕ) = 0
      · simp [hj]
      · have hnot : ¬ ((j : ℕ) < 0) := Nat.not_lt_zero _; simp [hj, hnot]
    | succ m ih =>
      rw [ih (Nat.lt_of_succ_lt hm)]
      let i₁ : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩; let i₂ : Fin N := ⟨m + 1, hm⟩
      have hi12 : i₁ ≠ i₂ := by rw [ne_eq, Fin.ext_iff]; dsimp only [i₁, i₂]; omega
      let M₁ : Matrix (Fin N) (Fin N) ℝ :=
        Matrix.of fun j ℓ ↦ φ ℓ (ins m (Nat.lt_of_succ_lt hm) t j)
      let M₂ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j ℓ ↦ φ ℓ (ins (m + 1) hm t j)
      have hsub : M₁ = M₂.submatrix (Equiv.swap i₁ i₂) id := by
        ext j ℓ; simp only [M₁, M₂, Matrix.submatrix_apply, Matrix.of_apply, id_eq]; congr 1
        dsimp only [ins]
        have hi1_val : (i₁ : ℕ) = m := rfl
        have hi2_val : (i₂ : ℕ) = m + 1 := rfl
        by_cases hj1 : j = i₁
        · subst hj1; rw [Equiv.swap_apply_left]
          rw [dite_eq_right (by rw [hi1_val]; exact Nat.lt_irrefl m), dite_eq_left hi1_val,
            dite_eq_right (by rw [hi2_val]; exact Nat.lt_irrefl (m + 1)), dite_eq_left hi2_val]
        · by_cases hj2 : j = i₂
          · subst hj2; rw [Equiv.swap_apply_right]
            rw [dite_eq_right (by rw [hi2_val]; omega), dite_eq_right (by rw [hi2_val]; omega),
              dite_eq_left (by rw [hi1_val]; exact Nat.lt_succ_self m)]
            exact congrArg ξ (Fin.ext (by simp [hi2_val, hi1_val]))
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
            have hj1' : (j : ℕ) ≠ m := fun h ↦ hj1 (Fin.ext h)
            have hj2' : (j : ℕ) ≠ m + 1 := fun h ↦ hj2 (Fin.ext h)
            rcases Nat.lt_or_gt_of_ne hj1' with hlt | hgt
            · rw [dite_eq_left hlt, dite_eq_left (Nat.lt_succ_of_lt hlt)]
            · have hlt1 : ¬ ((j : ℕ) < m) := Nat.not_lt.mpr hgt.le
              have hgt2 : m + 1 < (j : ℕ) := lt_of_le_of_ne hgt (Ne.symm hj2')
              have hlt2 : ¬ ((j : ℕ) < m + 1) := Nat.not_lt.mpr hgt2.le
              rw [dite_eq_right hlt1, dite_eq_right hj1', dite_eq_right hlt2, dite_eq_right hj2']
      have hdet_swap : M₁.det = - M₂.det := by
        rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hi12]; simp
      change ((-1 : ℝ) ^ m) * M₁.det = _; rw [hdet_swap, pow_succ]; ring
  let M_cof : Matrix (Fin ((N - 1) + 1)) (Fin ((N - 1) + 1)) ℝ :=
    (rowMat 0).submatrix (finCongr hN_succ.symm) (finCongr hN_succ.symm)
  let c₀ : Fin N → ℝ := fun ℓ ↦ let ℓ' : Fin ((N - 1) + 1) := finCongr hN_succ ℓ
    (σ * τ₀) * ((-1 : ℝ) ^ (ℓ' : ℕ) * (M_cof.submatrix Fin.succ ℓ'.succAbove).det)
  let c : Fin k → ℝ := fun i ↦ c₀ (e_cong.symm (Fin.castAdd (k + (n - k)) i))
  let d : Fin k → ℝ := fun i ↦ c₀ (e_cong.symm (Fin.natAdd k (Fin.castAdd (n - k) i)))
  let e : Fin (n - k) → ℝ := fun j ↦ c₀ (e_cong.symm (Fin.natAdd k (Fin.natAdd k j)))
  have hw_eq_w₀ : ∀ t : ℝ, (∑ i : Fin k, c i * Real.exp (lam i * t)) +
      (∑ i : Fin k, d i * a i * t * Real.exp (lam i * t)) +
      (∑ j : Fin (n - k), e j * Real.exp (haarAuxFreq hk lam j * t)) =
      (σ * τ₀) * w₀ t := fun t ↦ by
    have hw₀_exp : w₀ t = ∑ ℓ : Fin N, (let ℓ' : Fin ((N - 1) + 1) := finCongr hN_succ ℓ
        (-1 : ℝ) ^ (ℓ' : ℕ) * (M_cof.submatrix Fin.succ ℓ'.succAbove).det) * φ ℓ t := by
      dsimp only [w₀]
      rw [← Matrix.det_submatrix_equiv_self (finCongr hN_succ.symm) (rowMat t),
        Matrix.det_succ_row_zero, ← Equiv.sum_comp (finCongr hN_succ)]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      let ℓ' : Fin ((N - 1) + 1) := finCongr hN_succ ℓ
      have h0_entry : ((rowMat t).submatrix
          (finCongr hN_succ.symm) (finCongr hN_succ.symm)) 0 ℓ' = φ ℓ t := by
        have hcast : Fin.cast hN_succ.symm ℓ' = ℓ := Equiv.symm_apply_apply (finCongr hN_succ) ℓ
        simp only [Matrix.submatrix_apply, rowMat, Matrix.of_apply, finCongr_apply,
          Fin.val_cast, Fin.val_zero, ↓reduceDIte, hcast]
      have hsub_eq :
          ((rowMat t).submatrix (finCongr hN_succ.symm) (finCongr hN_succ.symm)).submatrix
            Fin.succ ℓ'.succAbove = M_cof.submatrix Fin.succ ℓ'.succAbove := by
        ext q u; simp only [M_cof, Matrix.submatrix_apply, rowMat, Matrix.of_apply,
          finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceDIte]
      rw [h0_entry, hsub_eq]; ring
    rw [hw₀_exp, Finset.mul_sum, ← Equiv.sum_comp e_cong.symm, Fin.sum_univ_add,
      Fin.sum_univ_add, ← add_assoc]
    simp only [c, d, e, c₀, φ, haarTangentBasis, Function.comp_apply, Equiv.apply_symm_apply,
      Fin.append_left, Fin.append_right, e_cong]
    congr 1; · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨c, d, e, haarAuxFreq hk lam, fun m ↦ ?_, fun m t ht hne_cuts ↦ ?_⟩
  · have hm2 := m.2; dsimp only; rw [hw_eq_w₀]
    let j₁ : Fin N := ⟨0, by omega⟩; let j₂ : Fin N := ⟨(m : ℕ) + 1, by omega⟩
    have hj12 : j₁ ≠ j₂ := by rw [ne_eq, Fin.ext_iff]; dsimp only [j₁, j₂]; omega
    have hξq : ξ ⟨(m : ℕ), by omega⟩ = p m.succ.castSucc := by
      have hidx : e_r ⟨(m : ℕ), by omega⟩ = Fin.castAdd (N - 1 - r) m := rfl
      dsimp only [ξ, Function.comp_apply]; rw [hidx, Fin.append_left]
    rw [show w₀ (p m.succ.castSucc) = 0 from Matrix.det_zero_of_row_eq hj12 (by
      ext ℓ; simp only [rowMat, Matrix.of_apply, j₁, j₂, ↓reduceDIte, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel, hξq]), mul_zero]
  · have hm2 := m.2; dsimp only; have hmN : (m : ℕ) < N := by omega
    rw [hw_eq_w₀, hw₀_ins (m : ℕ) hmN t]
    have hins_mono : StrictMono (ins (m : ℕ) hmN t) := fun i j hij ↦ by
      have hi2' := i.2; have hj2' := j.2
      have hmid_lt : ∀ {q : ℕ} (_ : q < (m : ℕ)), ξ ⟨q, by omega⟩ < t := fun {q} _ ↦ by
        have hqr : q < r := by omega
        have hidx : e_r ⟨q, by omega⟩ = Fin.castAdd (N - 1 - r) ⟨q, hqr⟩ := rfl
        have hξq' : ξ ⟨q, by omega⟩ = p (⟨q, hqr⟩ : Fin r).succ.castSucc := by
          dsimp only [ξ, Function.comp_apply]; rw [hidx, Fin.append_left]
        rw [hξq']
        exact lt_of_le_of_ne ((hp.monotone (Fin.mk_le_mk.mpr (by simp; omega))).trans ht.1)
          fun heq ↦ hne_cuts ⟨q, hqr⟩ heq.symm
      have ht_lt : ∀ {q : ℕ} (_ : (m : ℕ) ≤ q) (hq2 : q < N - 1), t < ξ ⟨q, hq2⟩ :=
        fun {q} _ hq2 ↦ by
        by_cases hqr : q < r
        · have hidx : e_r ⟨q, hq2⟩ = Fin.castAdd (N - 1 - r) ⟨q, hqr⟩ := rfl
          have hξq' : ξ ⟨q, hq2⟩ = p (⟨q, hqr⟩ : Fin r).succ.castSucc := by
            dsimp only [ξ, Function.comp_apply]; rw [hidx, Fin.append_left]
          rw [hξq']
          exact lt_of_le_of_ne (ht.2.trans (hp.monotone (Fin.mk_le_mk.mpr (by simp; omega))))
            fun heq ↦ hne_cuts ⟨q, hqr⟩ heq
        · have hidx : e_r ⟨q, hq2⟩ = Fin.natAdd r ⟨q - r, by omega⟩ := by
            ext; simp only [e_r, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega
          have hξq' : ξ ⟨q, hq2⟩ = b + ((q - r : ℕ) + 1 : ℝ) := by
            dsimp only [ξ, Function.comp_apply]; rw [hidx, Fin.append_right]
          rw [hξq']; have htb : t ≤ b := ht.2.trans (hpL ▸ hp.monotone (Fin.le_last _))
          have hpos : (0 : ℝ) < ((q - r : ℕ) + 1 : ℝ) := by positivity
          linarith
      dsimp only [ins]; split_ifs with hi1 hi2 hj1 hj2 hj1' hj2' hj1'' hj2''
      · exact hξ_mono (Fin.mk_lt_mk.mpr hij)
      · exact hmid_lt hi1
      · exact hξ_mono (Fin.mk_lt_mk.mpr (by omega))
      · omega
      · omega
      · exact ht_lt (by omega) (by omega)
      · omega
      · omega
      · exact hξ_mono (Fin.mk_lt_mk.mpr (by omega))
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hm2_pow : ((-1 : ℝ) ^ (m : ℕ)) * ((-1 : ℝ) ^ (m : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have h1 : σ * (-1 : ℝ) ^ (m : ℕ) * (σ * τ₀ * ((-1 : ℝ) ^ (m : ℕ) *
        (Matrix.of fun j ℓ ↦ φ ℓ (ins (m : ℕ) hmN t j)).det)) = (σ * σ) *
        ((-1 : ℝ) ^ (m : ℕ) * (-1 : ℝ) ^ (m : ℕ)) *
        (τ₀ * (Matrix.of fun j ℓ ↦ φ ℓ (ins (m : ℕ) hmN t j)).det) := by ring
    rw [h1, hσ2, hm2_pow, one_mul, one_mul]; exact hΔ_pos hins_mono

end ExponentialSumApprox
