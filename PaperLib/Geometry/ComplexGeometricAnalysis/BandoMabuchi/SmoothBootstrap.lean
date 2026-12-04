/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.MongeAmpereOp
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.PDE.Schauder.Bootstrap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Smooth (`C^{2,α} → C^∞`) Bootstrap for the Kähler Monge–Ampère Equation

This file proves the full `C^{2,α} → C^∞` elliptic regularity bootstrap for the Kähler
Monge–Ampère equation on a compact complex manifold `(M, σ)`:

* `TauCeti.BandoMabuchi.exists_smooth_of_volRatioSqOp_eq_exp`: if `u ∈ ManifoldC2Alpha A α`
  (`0 < α < 1`) has positive-definite chart perturbed Gram matrices `G_σ + δG_u > 0` and solves
  `volRatioSqOp σ u = exp(a u + g)` for smooth `g`, then `u` arises from a smooth Kähler
  potential `φ ∈ C^∞(M, ℝ)` with `σ + i∂∂̄ φ` Kähler and
  `volumeRatioFun σ (σ_φ) = exp((a φ + g) / 2)`.
-/

@[expose] public section
noncomputable section

open Bundle Filter Metric Set Topology PaperLib.Analysis.PDE.Schauder
open scoped ContDiff Manifold Matrix NNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti.BandoMabuchi

/-! ### Part 1: Matrix Coercivity, Resolvent Lipschitz Bounds, and Jacobi Calculus -/

section MatrixHelpers

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private noncomputable abbrev eVec {m : ℕ} (p : Fin (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single p (1 : ℝ)

private theorem norm_eVec (p : Fin (m + 1)) : ‖eVec p‖ = 1 := by
  simpa only [norm_one] using PiLp.norm_single (2 : ENNReal) (fun _ : Fin (m + 1) ↦ ℝ) p (1 : ℝ)

private theorem continuousOn_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {S : Set X} {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from
    funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
  exact Finset.sum_induction (p := fun g : X → ℝ ↦ ContinuousOn g S) _
    (fun _ _ ha hb ↦ ha.add hb) continuousOn_const hf

private theorem intervalIntegrable_sum {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i from
    funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
  exact IntervalIntegrable.sum s hf

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem sum_abs_J_prod_le (J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (r s : Fin (m + 1)) :
    ∑ a, |J r a| * ∑ c, |J s c| ≤ (∑ a, ∑ b, |J b a|) ^ 2 := by
  rw [← Finset.sum_mul, sq]
  exact mul_le_mul (Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (f := fun b ↦ |J b a|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r))
    (Finset.sum_le_sum fun c _ ↦
      Finset.single_le_sum (f := fun b ↦ |J b c|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private noncomputable def leviMat (J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : E → ℝ) (z : E) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r s ↦ (2⁻¹ : ℝ) * (fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s) +
    ∑ p, ∑ q, J p r * J q s * fderiv ℝ (fderiv ℝ v) z (eVec p) (eVec q))

private noncomputable def symLeviCoeff (J A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r s ↦ (2⁻¹ : ℝ) * (A s r + ∑ a, ∑ c, A c a * J r a * J s c)

private theorem sum_mul_leviMat_eq_sum_symLeviCoeff
    (J A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : E → ℝ) (z : E) :
    ∑ a, ∑ c, A c a * leviMat J v z a c =
      ∑ r, ∑ s, symLeviCoeff J A r s • fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s) := by
  simp only [leviMat, symLeviCoeff, Matrix.of_apply, smul_eq_mul]
  have hL (a c : Fin (m + 1)) :
      A c a * (2⁻¹ * (fderiv ℝ (fderiv ℝ v) z (eVec a) (eVec c) +
        ∑ p, ∑ q, J p a * J q c * fderiv ℝ (fderiv ℝ v) z (eVec p) (eVec q))) =
      2⁻¹ * (A c a * fderiv ℝ (fderiv ℝ v) z (eVec a) (eVec c)) +
        ∑ p, ∑ q, 2⁻¹ * (A c a * J p a * J q c *
          fderiv ℝ (fderiv ℝ v) z (eVec p) (eVec q)) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hR (r s : Fin (m + 1)) :
      2⁻¹ * (A s r + ∑ a, ∑ c, A c a * J r a * J s c) *
        fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s) =
      2⁻¹ * (A s r * fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s)) +
        ∑ a, ∑ c, 2⁻¹ * (A c a * J r a * J s c *
          fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s)) := by
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  simp_rw [hL, hR, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) rfl ?_
  calc _ = ∑ a, ∑ p, ∑ c, ∑ q, 2⁻¹ * (A c a * J p a * J q c *
            fderiv ℝ (fderiv ℝ v) z (eVec p) (eVec q)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p, ∑ a, ∑ c, ∑ q, _ := Finset.sum_comm
    _ = ∑ p, ∑ a, ∑ q, ∑ c, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem real_isHermitian_transpose {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  ext i j; simpa [Matrix.conjTranspose] using congrFun (congrFun hA.eq i) j

private theorem posDef_convex_comb {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ((1 - s) • A + s • B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · change ((1 - s) • A + s • B).conjTranspose = (1 - s) • A + s • B
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      star_trivial, star_trivial, hA.isHermitian.eq, hB.isHermitian.eq]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have ha := hA.dotProduct_mulVec_pos hx; have hb := hB.dotProduct_mulVec_pos hx
    rcases eq_or_lt_of_le hs0 with rfl | hs0'
    · linarith
    · nlinarith

private def matOfVec {d : ℕ} (v : Fin (d * d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))

private theorem contDiff_matOfVec_det {d : ℕ} :
    ContDiff ℝ ∞ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) := by
  rw [show (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) = fun v ↦ ∑ p : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ a : Fin d, v (finProdFinEquiv (p a, a)) from
    funext fun v ↦ by
      rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]; rfl]
  exact ContDiff.sum fun p _ ↦ contDiff_const.mul <| contDiff_prod fun a _ ↦
    contDiff_apply ℝ (fun _ : Fin (d * d) ↦ ℝ) (finProdFinEquiv (p a, a))

private theorem contDiff_matOfVec_adjugate {d : ℕ} (a c : Fin d) :
    ContDiff ℝ ∞ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).adjugate a c) := by
  rw [show (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).adjugate a c) =
      fun v ↦ ∑ p : Equiv.Perm (Fin d), ((Equiv.Perm.sign p : ℤ) : ℝ) *
        ∏ k : Fin d, ((matOfVec v).updateRow c (Pi.single a 1) (p k) k) from funext fun v ↦ by
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
  refine ContDiff.sum fun p _ ↦ contDiff_const.mul <| contDiff_prod fun k _ ↦ ?_
  by_cases hk : p k = c
  · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact contDiff_const
  · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
    exact contDiff_apply ℝ (fun _ : Fin (d * d) ↦ ℝ) (finProdFinEquiv (p k, k))

private theorem contDiffOn_matInv_entry {d : ℕ} (a c : Fin d) :
    ContDiffOn ℝ ∞ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v)⁻¹ a c)
      {v | (matOfVec v).det ≠ 0} := by
  refine ((contDiff_matOfVec_det.contDiffOn.inv fun _ hv ↦ hv).mul
    (contDiff_matOfVec_adjugate a c).contDiffOn).congr fun v _ ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']; rfl

private theorem contDiffOn_mat_det {G : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {U : Set E}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ G z i j) U) :
    ContDiffOn ℝ ∞ (fun z ↦ (G z).det) U := by
  let Φ : E → (Fin ((m + 1) * (m + 1)) → ℝ) := fun z k ↦
    G z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  rw [show (fun z ↦ (G z).det) = (fun v ↦ (matOfVec v).det) ∘ Φ from funext fun z ↦
    congrArg Matrix.det <| by
      ext i j; simp only [matOfVec, Matrix.of_apply, Φ, Equiv.symm_apply_apply]]
  exact contDiff_matOfVec_det.comp_contDiffOn (contDiffOn_pi.2 fun _ ↦ hG _ _)

private theorem continuousOn_convex_inv_entry
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (c a : Fin (m + 1)) :
    ContinuousOn (fun s : ℝ ↦ ((1 - s) • A + s • B)⁻¹ c a) (Icc 0 1) := by
  let Φ : ℝ → (Fin ((m + 1) * (m + 1)) → ℝ) := fun s k ↦
    (1 - s) * A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 +
      s * B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hΦ : Continuous Φ := continuous_pi fun _ ↦
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hmat (s : ℝ) : matOfVec (Φ s) = (1 - s) • A + s • B := by
    ext i j
    simp only [matOfVec, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Φ,
      Equiv.symm_apply_apply]
  rw [show (fun s : ℝ ↦ ((1 - s) • A + s • B)⁻¹ c a) = (fun v ↦ (matOfVec v)⁻¹ c a) ∘ Φ from
    funext fun s ↦ by simp [hmat s]]
  exact (contDiffOn_matInv_entry c a).continuousOn.comp hΦ.continuousOn fun s hs ↦ by
    change (matOfVec (Φ s)).det ≠ 0; rw [hmat s]
    exact (posDef_convex_comb hA hB hs.1 hs.2).det_pos.ne'

private theorem exists_posDef_bounds_of_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {H : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH_cont : ∀ i j, ContinuousOn (fun z ↦ H z i j) K) (hH_pos : ∀ z ∈ K, (H z).PosDef) :
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      (∀ z ∈ K, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ (H z).toQuadraticForm' ξ.ofLp) ∧
      (∀ z ∈ K, ∀ η ξ : E, |η.ofLp ⬝ᵥ (H z).mulVec ξ.ofLp| ≤ Lam * ‖η‖ * ‖ξ‖) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, zero_lt_one, le_rfl, by simp, by simp⟩
  let S : Set E := sphere (0 : E) 1
  let q : X × E → ℝ := fun p ↦ p.2.ofLp ⬝ᵥ (H p.1).mulVec p.2.ofLp
  have hq_cont : ContinuousOn q (K ×ˢ S) := by
    rw [show q = fun p ↦ ∑ i, ∑ j, p.2.ofLp i * (H p.1 i j * p.2.ofLp j) from funext fun p ↦ by
      simp [q, dotProduct, Matrix.mulVec, Finset.mul_sum]]
    refine continuousOn_sum _ fun i _ ↦ continuousOn_sum _ fun j _ ↦ ?_
    exact (((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp continuous_snd).continuousOn
      ).mul (((hH_cont i j).comp continuousOn_fst fun p (hp : p ∈ K ×ˢ S) ↦ hp.1).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) j).comp continuous_snd).continuousOn)
  obtain ⟨⟨z₀, ξ₀⟩, ⟨hz₀, hξ₀⟩, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    (hKne.prod ⟨eVec 0, by simp⟩) hq_cont
  have hξ₀_ne : ξ₀.ofLp ≠ 0 := fun h0 ↦ by
    have h1 : ‖ξ₀‖ = 1 := by simpa [S] using hξ₀
    rw [show ξ₀ = 0 from by ext i; exact congrFun h0 i, norm_zero] at h1; norm_num at h1
  let lam : ℝ := q (z₀, ξ₀)
  have hlam : 0 < lam := by simpa [lam, q] using (hH_pos z₀ hz₀).dotProduct_mulVec_pos hξ₀_ne
  choose zi _ hmax using fun (ij : Fin (m + 1) × Fin (m + 1)) ↦
    hK.exists_isMaxOn hKne (hH_cont ij.1 ij.2).norm
  let M : ℝ := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), |H (zi (i, j)) i j|
  refine ⟨lam, max lam M, hlam, le_max_left _ _, fun z hz ξ ↦ ?_, fun z hz η ξ ↦ ?_⟩
  · rw [Matrix.toQuadraticForm'_apply]
    by_cases hξ : ξ = 0
    · simp [hξ]
    · have hnp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      let u : E := ‖ξ‖⁻¹ • ξ
      have hu : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hnp.ne']
      rw [show ξ.ofLp ⬝ᵥ (H z).mulVec ξ.ofLp = ‖ξ‖ ^ 2 * q (z, u) by
        rw [show ξ.ofLp = ‖ξ‖ • u.ofLp from by ext i; simp [u, mul_inv_cancel_left₀ hnp.ne'],
          smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring,
        mul_comm lam]
      exact mul_le_mul_of_nonneg_left (hmin ⟨hz, hu⟩) (sq_nonneg _)
  · have hsum : |η.ofLp ⬝ᵥ (H z).mulVec ξ.ofLp| ≤ ∑ i, ∑ j, |H z i j| * ‖η‖ * ‖ξ‖ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |η.ofLp i|]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i) (abs_nonneg _))
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j) (abs_nonneg _) (by positivity)
    refine hsum.trans ((?_ : _ ≤ M * ‖η‖ * ‖ξ‖).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _)))
    simp only [M, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hmax (i, j) hz)
        (norm_nonneg _)) (norm_nonneg _)

private theorem abs_dotProduct_le_norm_mul_norm (u v : E) : |u.ofLp ⬝ᵥ v.ofLp| ≤ ‖u‖ * ‖v‖ := by
  rw [show u.ofLp ⬝ᵥ v.ofLp = inner ℝ v u from by rw [PiLp.inner_apply]; simp [dotProduct],
    ← Real.norm_eq_abs, mul_comm]; exact norm_inner_le_norm v u

private theorem dotProduct_self_eq_norm_sq (u : E) : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [show u.ofLp ⬝ᵥ u.ofLp = inner ℝ u u from by rw [PiLp.inner_apply]; simp [dotProduct, sq],
    real_inner_self_eq_norm_sq]

private theorem posDef_inv_bounds {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosDef) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hlo : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ.ofLp)
    (hhi : ∀ η ξ : E, |η.ofLp ⬝ᵥ A.mulVec ξ.ofLp| ≤ Lam * ‖η‖ * ‖ξ‖) :
    (∀ ξ : E, (lam / Lam ^ 2) * ‖ξ‖ ^ 2 ≤ A⁻¹.toQuadraticForm' ξ.ofLp) ∧
    (∀ i j : Fin (m + 1), |A⁻¹ i j| ≤ lam⁻¹) := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne')
  have hAv (ξ : E) : A.mulVec (WithLp.toLp 2 (A⁻¹.mulVec ξ.ofLp)).ofLp = ξ.ofLp := by
    change A.mulVec (A⁻¹.mulVec ξ.ofLp) = ξ.ofLp; rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hnorm_v (ξ : E) : ‖WithLp.toLp 2 (A⁻¹.mulVec ξ.ofLp)‖ ≤ lam⁻¹ * ‖ξ‖ := by
    set v : E := WithLp.toLp 2 (A⁻¹.mulVec ξ.ofLp)
    have h1 : lam * ‖v‖ ^ 2 ≤ ‖v‖ * ‖ξ‖ := by
      have hq := hlo v; rw [Matrix.toQuadraticForm'_apply, hAv ξ] at hq
      exact hq.trans ((le_abs_self _).trans (abs_dotProduct_le_norm_mul_norm v ξ))
    by_cases hv : ‖v‖ = 0
    · rw [hv]; positivity
    · have : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      rw [← div_eq_inv_mul, le_div_iff₀' hlam]; nlinarith
  refine ⟨fun ξ ↦ ?_, fun i j ↦ ?_⟩
  · set v : E := WithLp.toLp 2 (A⁻¹.mulVec ξ.ofLp)
    have hξ_le : ‖ξ‖ ≤ Lam * ‖v‖ := by
      have h1 : ‖ξ‖ ^ 2 ≤ Lam * ‖ξ‖ * ‖v‖ := by
        rw [← dotProduct_self_eq_norm_sq ξ]; conv_lhs => rhs; rw [← hAv ξ]
        exact (le_abs_self _).trans (hhi ξ v)
      by_cases hξ : ‖ξ‖ = 0
      · rw [hξ]; positivity
      · have : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ); nlinarith
    rw [show A⁻¹.toQuadraticForm' ξ.ofLp = A.toQuadraticForm' v.ofLp by
        rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, hAv ξ]
        exact dotProduct_comm _ _,
      show lam / Lam ^ 2 * ‖ξ‖ ^ 2 = lam * (‖ξ‖ ^ 2 / Lam ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hLam)).2
      (by nlinarith [norm_nonneg ξ, norm_nonneg v])) hlam.le).trans (hlo v)
  · set v : E := WithLp.toLp 2 (A⁻¹.mulVec (eVec j).ofLp)
    rw [show A⁻¹ i j = (eVec i).ofLp ⬝ᵥ v.ofLp by
      change A⁻¹ i j = (PiLp.single 2 i (1 : ℝ)).ofLp ⬝ᵥ A⁻¹.mulVec (PiLp.single 2 j (1 : ℝ)).ofLp
      simp [dotProduct, Matrix.mulVec, PiLp.single_apply]]
    refine (abs_dotProduct_le_norm_mul_norm (eVec i) v).trans ?_
    rw [norm_eVec, one_mul]; simpa only [norm_eVec, mul_one] using hnorm_v (eVec j)

private theorem posDef_inv_sub_entry_le {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {M : ℝ} (hM : 0 ≤ M)
    (hA_bd : ∀ i j, |A⁻¹ i j| ≤ M) (hB_bd : ∀ i j, |B⁻¹ i j| ≤ M) (i j : Fin (m + 1)) :
    |A⁻¹ i j - B⁻¹ i j| ≤ M ^ 2 * ∑ r, ∑ s, |A r s - B r s| := by
  have hent : A⁻¹ i j - B⁻¹ i j = ∑ r, ∑ s, A⁻¹ i r * (B r s - A r s) * B⁻¹ s j := by
    have h1 := congrFun (congrFun (show A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 hB.det_pos.ne'), Matrix.mul_one,
        Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA.det_pos.ne'), Matrix.one_mul]) i) j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul] at h1; rw [h1, Finset.sum_comm]
  rw [hent, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_sub_comm (B r s), mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_mul (hA_bd i r) (hB_bd s j) (abs_nonneg _) hM) (abs_nonneg _)

private theorem symLeviCoeff_elliptic_pointwise
    (J A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hAsym : Aᵀ = A)
    {cLo cHi : ℝ} (hcLo : 0 ≤ cLo) (hcHi : 0 ≤ cHi)
    (hlo : ∀ ξ : E, cLo * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ.ofLp)
    (hhi : ∀ i j, |A i j| ≤ cHi) :
    (∀ ξ : E, (2⁻¹ * cLo) * ‖ξ‖ ^ 2 ≤ (symLeviCoeff J A).toQuadraticForm' ξ.ofLp) ∧
    (∀ η ξ : E, |η.ofLp ⬝ᵥ (symLeviCoeff J A).mulVec ξ.ofLp| ≤
      ((2⁻¹ : ℝ) * (((m : ℝ) + 1) ^ 2 * cHi *
        (1 + (∑ a, ∑ r, |J r a|) ^ 2))) * ‖η‖ * ‖ξ‖) := by
  have hA_eq (a c : Fin (m + 1)) : A c a = A a c := congrFun (congrFun hAsym a) c
  refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
  · let ζ : E := WithLp.toLp 2 (Jᵀ.mulVec ξ.ofLp)
    have hq_eq : (symLeviCoeff J A).toQuadraticForm' ξ.ofLp =
        2⁻¹ * (A.toQuadraticForm' ξ.ofLp + A.toQuadraticForm' ζ.ofLp) := by
      simp only [Matrix.toQuadraticForm'_apply, symLeviCoeff, Matrix.of_apply, dotProduct,
        Matrix.mulVec, ζ, Matrix.transpose_apply]
      have hterm (r : Fin (m + 1)) :
          ξ.ofLp r * ∑ s, 2⁻¹ * (A s r + ∑ a, ∑ c, A c a * J r a * J s c) * ξ.ofLp s =
          2⁻¹ * (∑ s, ξ.ofLp r * (A r s * ξ.ofLp s)) +
            ∑ s, ∑ a, ∑ c, 2⁻¹ * (J r a * ξ.ofLp r * (A a c * (J s c * ξ.ofLp s))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mul_add, add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine congrArg₂ (· + ·) (by rw [hA_eq r s]; ring) (Finset.sum_congr rfl fun a _ ↦ ?_)
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [hA_eq a c]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [mul_add]; refine congrArg₂ (· + ·) rfl ?_
      have h2 : ∑ a, (∑ r, J r a * ξ.ofLp r) * ∑ c, A a c * ∑ s, J s c * ξ.ofLp s =
          ∑ a, ∑ c, ∑ r, ∑ s, J r a * ξ.ofLp r * (A a c * (J s c * ξ.ofLp s)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
      rw [h2]; simp_rw [Finset.mul_sum]
      calc _ = ∑ s, ∑ r, ∑ a, ∑ c, 2⁻¹ * (J r a * ξ.ofLp r * (A a c * (J s c * ξ.ofLp s))) :=
              Finset.sum_comm
        _ = ∑ s, ∑ a, ∑ r, ∑ c, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ s, ∑ r, ∑ c, _ := Finset.sum_comm
        _ = ∑ a, ∑ s, ∑ c, ∑ r, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a, ∑ c, ∑ s, ∑ r, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hq_eq]
    have hζ_nonneg : 0 ≤ A.toQuadraticForm' ζ.ofLp :=
      (by positivity : 0 ≤ cLo * ‖ζ‖ ^ 2).trans (hlo ζ)
    linarith [hlo ξ]
  · let SJ : ℝ := ∑ a, ∑ r, |J r a|
    have hent_bd (r s : Fin (m + 1)) : |symLeviCoeff J A r s| ≤ 2⁻¹ * (cHi * (1 + SJ ^ 2)) := by
      simp only [symLeviCoeff, Matrix.of_apply]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
      have h2 : |∑ a, ∑ c, A c a * J r a * J s c| ≤ cHi * SJ ^ 2 := by
        have h2a : |∑ a, ∑ c, A c a * J r a * J s c| ≤ ∑ a, ∑ c, cHi * (|J r a| * |J s c|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
              rw [abs_mul, abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_right (hhi c a) (by positivity)))
        refine h2a.trans ?_; simp_rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_abs_J_prod_le J r s) hcHi
      linarith [hhi s r]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsum : |∑ r, ∑ s, η.ofLp r * (symLeviCoeff J A r s * ξ.ofLp s)| ≤
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1), (2⁻¹ * (cHi * (1 + SJ ^ 2))) * ‖η‖ * ‖ξ‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ by
          rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |η.ofLp r|]
          exact mul_le_mul (mul_le_mul (hent_bd r s)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η r) (abs_nonneg _)
              (by positivity))
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ s) (abs_nonneg _)
            (by positivity)))
    refine hsum.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

private theorem log_det_sub_log_det_eq_integral
    {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det =
      ∑ a, ∑ c, (∫ s in (0 : ℝ)..1, ((1 - s) • A + s • B)⁻¹ c a) * (B a c - A a c) := by
  let γ : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun s ↦ (1 - s) • A + s • B
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.log (γ t).det) (((γ s)⁻¹ * (B - A)).trace) s := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs
    have hdet_pos : 0 < (γ s).det := (posDef_convex_comb hA hB hs.1 hs.2).det_pos
    have hdet_d : HasDerivAt (fun t ↦ (γ t).det) ((γ s).det * ((γ s)⁻¹ * (B - A)).trace) s := by
      rw [show (fun t ↦ (γ t).det) = (fun u ↦ (γ s + u • (B - A)).det) ∘ (fun t ↦ t + (-s)) from
        funext fun t ↦ by simp only [Function.comp_apply, γ]; congr 1; ext i j; simp; ring]
      have h1 : HasDerivAt (fun u ↦ (γ s + u • (B - A)).det)
          ((γ s).det * ((γ s)⁻¹ * (B - A)).trace) (s + (-s)) := by
        simpa only [add_neg_cancel] using
          hasDerivAt_det_add_smul (γ s) (B - A) (isUnit_iff_ne_zero.2 hdet_pos.ne')
      simpa only [mul_one] using h1.comp s ((hasDerivAt_id' s).add_const (-s))
    exact (hdet_d.log hdet_pos.ne').congr_deriv (by field_simp [hdet_pos.ne'])
  have hint_term (a c : Fin (m + 1)) :
      IntervalIntegrable (fun s ↦ (γ s)⁻¹ c a * (B a c - A a c)) MeasureTheory.volume 0 1 :=
    ((continuousOn_convex_inv_entry hA hB c a).mul continuousOn_const).intervalIntegrable_of_Icc
      zero_le_one
  have htrace_eq (s : ℝ) :
      ((γ s)⁻¹ * (B - A)).trace = ∑ a, ∑ c, (γ s)⁻¹ c a * (B a c - A a c) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    rw [Finset.sum_comm]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    simp_rw [htrace_eq]
    exact intervalIntegrable_sum _ fun a _ ↦ intervalIntegrable_sum _ fun c _ ↦ hint_term a c)
  rw [show γ 0 = A by simp [γ], show γ 1 = B by simp [γ]] at hftc
  rw [← hftc]; simp_rw [htrace_eq]
  rw [intervalIntegral_finset_sum _ _ fun a _ ↦ intervalIntegrable_sum _ fun c _ ↦ hint_term a c]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral_finset_sum _ _ fun c _ ↦ hint_term a c]
  exact Finset.sum_congr rfl fun c _ ↦ intervalIntegral.integral_mul_const _ _

private theorem fderiv_log_det_apply {H : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {y : E}
    (hH_diff : ∀ a c, DifferentiableAt ℝ (fun z ↦ H z a c) y) (hH_pos : (H y).PosDef)
    (p : Fin (m + 1)) :
    fderiv ℝ (fun z ↦ Real.log (H z).det) y (eVec p) =
      ∑ a, ∑ c, (H y)⁻¹ c a * fderiv ℝ (fun z ↦ H z a c) y (eVec p) := by
  let d := m + 1
  let Φ : E → (Fin (d * d) → ℝ) := fun z k ↦
    H z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hmatΦ (z : E) : matOfVec (Φ z) = H z := by
    ext a c; simp only [matOfVec, Matrix.of_apply, Φ, Equiv.symm_apply_apply]
  have hdet_at : HasFDerivAt (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det)
      (fderiv ℝ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) (Φ y)) (Φ y) :=
    (contDiff_matOfVec_det.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcomp_det : HasFDerivAt (fun z ↦ (H z).det)
      ((fderiv ℝ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) (Φ y)).comp
        (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun z ↦ Φ z k) y)) y := by
    rw [show (fun z ↦ (H z).det) = (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) ∘ Φ from
      funext fun z ↦ by simp [hmatΦ]]
    exact hdet_at.comp y (hasFDerivAt_pi.2 fun k ↦ (hH_diff _ _).hasFDerivAt)
  rw [(hcomp_det.log hH_pos.det_pos.ne').fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  let W : Fin (d * d) → ℝ := fun k ↦ fderiv ℝ (fun z ↦ Φ z k) y (eVec p)
  have hW_dir : fderiv ℝ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) (Φ y) W =
      (H y).det * ((H y)⁻¹ * matOfVec W).trace := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (matOfVec (Φ y + s • W)).det)
        (fderiv ℝ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) (Φ y) W) 0 := by
      have hdet_at' : HasFDerivAt (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det)
          (fderiv ℝ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) (Φ y)) (Φ y + (0 : ℝ) • W) := by
        simpa only [zero_smul, add_zero] using hdet_at
      exact hdet_at'.comp_hasDerivAt (0 : ℝ) (by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const W).const_add (Φ y))
    have h2 : HasDerivAt (fun s : ℝ ↦ (matOfVec (Φ y + s • W)).det)
        ((H y).det * ((H y)⁻¹ * matOfVec W).trace) 0 := by
      rw [show (fun s : ℝ ↦ (matOfVec (Φ y + s • W)).det) = fun s ↦ (H y + s • matOfVec W).det from
        funext fun s ↦ congrArg Matrix.det <| by
          ext a c; simp only [matOfVec, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
            Matrix.add_apply, Matrix.smul_apply, Φ, Equiv.symm_apply_apply]]
      exact hasDerivAt_det_add_smul (H y) (matOfVec W) (isUnit_iff_ne_zero.2 hH_pos.det_pos.ne')
    exact h1.unique h2
  change (H y).det⁻¹ * fderiv ℝ (fun v : Fin (d * d) → ℝ ↦ (matOfVec v).det) (Φ y) W = _
  rw [hW_dir, inv_mul_cancel_left₀ hH_pos.det_pos.ne']
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matOfVec, Matrix.of_apply, W, Φ]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    rw [show (fun z ↦ H z (finProdFinEquiv.symm (finProdFinEquiv (a, c))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a, c))).2) = fun z ↦ H z a c from
        funext fun z ↦ by simp]

end MatrixHelpers

/-! ### Part 2: Pure Euclidean `C^{2,α} → C^∞` Bootstrap for `log det (G₀ + leviMat J v)` -/

section EuclideanBootstrap

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (m + 1))

private theorem shift_mem_closedBall {z₀ y : E} {R δ t : ℝ} (hy : y ∈ ball z₀ R)
    (ht : |t| < δ) (p : Fin (m + 1)) : y + t • eVec p ∈ closedBall z₀ (R + δ) := by
  rw [mem_closedBall, dist_eq_norm, show y + t • eVec p - z₀ = (y - z₀) + t • eVec p by abel]
  refine (norm_add_le _ _).trans ?_
  rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, norm_eVec, mul_one]; linarith [mem_ball.1 hy]

private theorem abs_diffQuot_le_of_norm_fderiv_le {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {z₀ : E} {R δ : ℝ} (hsub : closedBall z₀ (R + δ) ⊆ U) {M : ℝ}
    (hM : ∀ y ∈ closedBall z₀ (R + δ), ‖fderiv ℝ g y‖ ≤ M) (p : Fin (m + 1))
    {h : ℝ} (hh0 : 0 < |h|) (hhδ : |h| < δ) {y : E} (hy : y ∈ ball z₀ R) :
    |h⁻¹ * (g (y + h • eVec p) - g y)| ≤ M := by
  have hseg : ∀ t ∈ segment ℝ (0 : ℝ) h, y + t • eVec p ∈ closedBall z₀ (R + δ) := fun t ht ↦
    shift_mem_closedBall hy ((by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero, zero_sub, abs_neg] using
        segment_subset_closedBall_left (0 : ℝ) h ht : |t| ≤ |h|).trans_lt hhδ) p
  have hmvt := (convex_segment (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ ((((hg.contDiffAt (hU.mem_nhds (hsub (hseg t ht)))).differentiableAt
      one_ne_zero).hasFDerivAt).comp_hasDerivAt t (by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (eVec p)).const_add y)
    ).hasDerivWithinAt)
    (fun t ht ↦ (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [norm_eVec, mul_one]; exact hM _ (hseg t ht)))
    (left_mem_segment ℝ 0 h) (right_mem_segment ℝ 0 h)
  simp only [Function.comp_apply, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmvt
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ hh0, mul_comm]; exact hmvt

private theorem holderOnWith_diffQuot_of_holderOnWith_fderiv {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {z₀ : E} {R δ : ℝ} (hsub : closedBall z₀ (R + δ) ⊆ U)
    {H α : ℝ≥0} (hH : HolderOnWith H α (fderiv ℝ g) (closedBall z₀ (R + δ)))
    (p : Fin (m + 1)) {h : ℝ} (hh0 : 0 < |h|) (hhδ : |h| < δ) :
    HolderOnWith H α (fun y ↦ h⁻¹ * (g (y + h • eVec p) - g y)) (ball z₀ R) := by
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  have hseg (w : E) (hw : w ∈ ball z₀ R) : ∀ t ∈ segment ℝ (0 : ℝ) h,
      w + t • eVec p ∈ closedBall z₀ (R + δ) := fun t ht ↦
    shift_mem_closedBall hw ((by
      simpa only [mem_closedBall, Real.dist_eq, sub_zero, zero_sub, abs_neg] using
        segment_subset_closedBall_left (0 : ℝ) h ht : |t| ≤ |h|).trans_lt hhδ) p
  let φ : ℝ → ℝ := fun t ↦ g (y + t • eVec p) - g (z + t • eVec p)
  have hmvt := (convex_segment (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (C := H * dist y z ^ (α : ℝ))
    (fun t ht ↦ by
      have hd (w : E) (hw : w ∈ ball z₀ R) : HasDerivAt (fun s : ℝ ↦ g (w + s • eVec p))
          (fderiv ℝ g (w + t • eVec p) (eVec p)) t :=
        (((hg.contDiffAt (hU.mem_nhds (hsub (hseg w hw t ht)))).differentiableAt
          one_ne_zero).hasFDerivAt).comp_hasDerivAt t (by
            simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (eVec p)).const_add w)
      exact ((hd y hy).sub (hd z hz)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [← sub_apply]; refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_eVec, mul_one, ← dist_eq_norm]
      simpa only [dist_add_right] using hH.dist_le (hseg y hy t ht) (hseg z hz t ht))
    (left_mem_segment ℝ 0 h) (right_mem_segment ℝ 0 h)
  rw [Real.dist_eq, show h⁻¹ * (g (y + h • eVec p) - g y) - h⁻¹ * (g (z + h • eVec p) - g z) =
      h⁻¹ * (φ h - φ 0) by simp only [φ, zero_smul, add_zero]; ring,
    abs_mul, abs_inv, inv_mul_le_iff₀ hh0]
  simpa only [sub_zero, Real.norm_eq_abs, mul_comm (|h|)] using hmvt

private theorem fderiv_fderiv_diffQuot_apply {v : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 2 v U) (p : Fin (m + 1)) (h : ℝ) {y : E}
    (hy : y ∈ U) (hyh : y + h • eVec p ∈ U) (a c : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z))) y (eVec a) (eVec c) =
      h⁻¹ * (fderiv ℝ (fderiv ℝ v) (y + h • eVec p) (eVec a) (eVec c) -
        fderiv ℝ (fderiv ℝ v) y (eVec a) (eVec c)) := by
  let f1 : E → ℝ := fun t ↦ v (t + h • eVec p); let f2 : E → ℝ := fun t ↦ -v t
  have h1 : ContDiffAt ℝ 2 f1 y :=
    (hv.contDiffAt (hU.mem_nhds hyh)).comp y (contDiffAt_id.add contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 f2 y := (hv.contDiffAt (hU.mem_nhds hy)).neg
  have hiter : iteratedFDeriv ℝ 2 (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)) y =
      h⁻¹ • (iteratedFDeriv ℝ 2 v (y + h • eVec p) - iteratedFDeriv ℝ 2 v y) := by
    change iteratedFDeriv ℝ 2 (h⁻¹ • fun x ↦ f1 x + f2 x) y = _
    rw [iteratedFDeriv_const_smul_apply (h1.add h2)]
    change h⁻¹ • iteratedFDeriv ℝ 2 (f1 + f2) y = _
    rw [iteratedFDeriv_add_apply h1 h2, iteratedFDeriv_comp_add_right]
    change h⁻¹ • (iteratedFDeriv ℝ 2 v (y + h • eVec p) + iteratedFDeriv ℝ 2 (-v) y) = _
    rw [iteratedFDeriv_neg_apply, sub_eq_add_neg]
  simpa only [iteratedFDeriv_two_apply, smul_apply, sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul] using
      congrArg (fun M : E [×2]→L[ℝ] ℝ ↦ M ![eVec a, eVec c]) hiter

private theorem holderOnWith_of_hasFDerivAt_closedBall {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {z₀ : E} {R : ℝ} (hR : 0 < R) {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : E → F} {f' : E → E →L[ℝ] F} (hf : ∀ t ∈ closedBall z₀ R, HasFDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (closedBall z₀ R)) :
    ∃ H : ℝ≥0, HolderOnWith H α f (closedBall z₀ R) := by
  obtain ⟨y₁, _, hy₁⟩ :=
    (isCompact_closedBall z₀ R).exists_isMaxOn ⟨z₀, mem_closedBall_self hR.le⟩ hf'_cont.norm
  let L : ℝ≥0 := ‖f' y₁‖₊; let D : ℝ≥0 := (2 * R).toNNReal
  refine ⟨L * D ^ (1 - (α : ℝ)), HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have hLip : dist (f y) (f z) ≤ L * dist y z := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall z₀ R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t ht ↦ (hf t ht).hasFDerivWithinAt) (fun t ht ↦ hy₁ ht) hz hy
  have hdist_le : dist y z ≤ D := by
    rw [Real.coe_toNNReal _ (by positivity)]
    linarith [dist_triangle_right y z z₀, mem_closedBall.1 hy, mem_closedBall.1 hz]
  have h1 : dist y z ≤ (D : ℝ) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
    by_cases h0 : dist y z = 0
    · rw [h0]; positivity
    · have hp : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      conv_lhs => rw [show dist y z = dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) by
        rw [← Real.rpow_add hp]; simp]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow dist_nonneg hdist_le (sub_nonneg.2 hα1)) (Real.rpow_nonneg dist_nonneg _)
  refine (hLip.trans (mul_le_mul_of_nonneg_left h1 L.coe_nonneg)).trans_eq ?_; push_cast; ring

private theorem holderOnWith_of_contDiffOn_one {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {z₀ : E} {R : ℝ} (hR : 0 < R) (hsub : closedBall z₀ R ⊆ U)
    {α : ℝ≥0} (hα1 : α ≤ 1) : ∃ H : ℝ≥0, HolderOnWith H α g (closedBall z₀ R) :=
  holderOnWith_of_hasFDerivAt_closedBall hR hα1
    (fun _ ht ↦ ((hg.contDiffAt (hU.mem_nhds (hsub ht))).differentiableAt one_ne_zero).hasFDerivAt)
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)

private theorem holderOnWith_fderiv_of_contDiffOn_two {g : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) {z₀ : E} {R : ℝ} (hR : 0 < R) (hsub : closedBall z₀ R ⊆ U)
    {α : ℝ≥0} (hα1 : α ≤ 1) : ∃ H : ℝ≥0, HolderOnWith H α (fderiv ℝ g) (closedBall z₀ R) :=
  holderOnWith_of_hasFDerivAt_closedBall hR hα1
    (fun _ ht ↦ (hg.contDiffAt (hU.mem_nhds (hsub ht))).hasFDerivAt_fderiv le_rfl)
    (((hg.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl).mono hsub)

private theorem holderOnWith_mul_real {X : Type*} [PseudoMetricSpace X] {α Hf Hg Mf Mg : ℝ≥0}
    {f g : X → ℝ} {s : Set X} (hf : HolderOnWith Hf α f s) (hg : HolderOnWith Hg α g s)
    (hMf : ∀ x ∈ s, |f x| ≤ Mf) (hMg : ∀ x ∈ s, |g x| ≤ Mg) :
    HolderOnWith (Hf * Mg + Mf * Hg) α (fun x ↦ f x * g x) s := by
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_; rw [Real.dist_eq]
  have h1 : |f y * g y - f z * g z| ≤ dist (f y) (f z) * |g z| + |f y| * dist (g y) (g z) := by
    rw [show f y * g y - f z * g z = (f y - f z) * g z + f y * (g y - g z) by ring]
    refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, Real.dist_eq, Real.dist_eq]
  refine (h1.trans (add_le_add
    (mul_le_mul (hf.dist_le hy hz) (hMg z hz) (abs_nonneg _) (by positivity))
    (mul_le_mul (hMf y hy) (hg.dist_le hy hz) (abs_nonneg _) Mf.coe_nonneg))).trans_eq ?_
  push_cast; ring

private theorem holderOnWith_symLeviCoeff {J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {A : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {s : Set E} {KA α : ℝ≥0}
    (hA : ∀ c a, HolderOnWith KA α (fun y ↦ A y c a) s) (i j : Fin (m + 1)) :
    HolderOnWith ((2⁻¹ * ((KA : ℝ) + KA * (∑ a, ∑ b, |J b a|) ^ 2)).toNNReal) α
      (fun y ↦ symLeviCoeff J (A y) i j) s := by
  let SJ : ℝ := ∑ a, ∑ b, |J b a|
  refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  simp only [symLeviCoeff, Matrix.of_apply]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [show A y j i + (∑ a, ∑ c, A y c a * J i a * J j c) -
      (A z j i + ∑ a, ∑ c, A z c a * J i a * J j c) =
      (A y j i - A z j i) + ∑ a, ∑ c, (A y c a - A z c a) * (J i a * J j c) by
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    refine congrArg ((A y j i - A z j i) + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring]
  refine (abs_add_le _ _).trans ?_
  have h1 : |A y j i - A z j i| ≤ KA * dist y z ^ (α : ℝ) := by
    simpa [Real.dist_eq] using (hA j i).dist_le hy hz
  have h2 : |∑ a, ∑ c, (A y c a - A z c a) * (J i a * J j c)| ≤
      KA * SJ ^ 2 * dist y z ^ (α : ℝ) := by
    have h2a : |∑ a, ∑ c, (A y c a - A z c a) * (J i a * J j c)| ≤
        ∑ a, ∑ c, (KA * dist y z ^ (α : ℝ)) * (|J i a| * |J j c|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hA c a).dist_le hy hz)
            (by positivity)))
    refine h2a.trans ?_
    rw [show ∑ a, ∑ c, (KA * dist y z ^ (α : ℝ)) * (|J i a| * |J j c|) =
      (KA * dist y z ^ (α : ℝ)) * ∑ a, |J i a| * ∑ c, |J j c| by simp_rw [← Finset.mul_sum]]
    exact (mul_le_mul_of_nonneg_left (sum_abs_J_prod_le J i j) (by positivity)).trans_eq (by ring)
  linarith

/-- **Step `2 → 3` for the Euclidean Monge–Ampère equation**. -/
private theorem isLocalCkAlpha_three_of_log_det_eq {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {U : Set E} (hU : IsOpen U) {J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {G₀ : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {v g : E → ℝ} {a : ℝ}
    (hG₀_cd : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ G₀ z i j) U)
    (hG₀_pos : ∀ z ∈ U, 0 < (G₀ z).det) (hg_cd : ContDiffOn ℝ ∞ g U)
    (hv : IsLocalCkAlpha 2 α v U) (hH_pos : ∀ z ∈ U, (G₀ z + leviMat J v z).PosDef)
    (hlog : ∀ z ∈ U, Real.log (G₀ z + leviMat J v z).det =
      Real.log (G₀ z).det + a * v z + g z) :
    IsLocalCkAlpha 3 α v U := by
  let H : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun z ↦ G₀ z + leviMat J v z
  let F : E → ℝ := fun z ↦ Real.log (G₀ z).det + a * v z + g z
  have hF_cd2 : ContDiffOn ℝ 2 F U :=
    (((contDiffOn_mat_det hG₀_cd).log fun z hz ↦ (hG₀_pos z hz).ne').of_le (by simp)).add
      (contDiffOn_const.mul hv.1) |>.add (hg_cd.of_le (by simp))
  refine IsLocalCkAlpha.of_forall_fderiv_single hU (hv.1.of_le (by norm_num)) fun p ↦ ?_
  have hloc : ∀ z₀ ∈ U, ∃ ρ > 0, closedBall z₀ ρ ⊆ U ∧
      ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ v z (eVec p)) (ball z₀ ρ) ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 (fun z ↦ fderiv ℝ v z (eVec p)))
        (closedBall z₀ ρ) := by
    intro z₀ hz₀; obtain ⟨rv, hrv, hrvU, Hv, hHv⟩ := hv.2 z₀ hz₀
    let r : ℝ := rv / 4; have hr : 0 < r := by positivity
    let K : Set E := closedBall z₀ (3 * r)
    have hK_sub_rv : K ⊆ closedBall z₀ rv := closedBall_subset_closedBall (by simp [r]; linarith)
    have hKU : K ⊆ U := hK_sub_rv.trans hrvU
    choose LG hLG using fun (ij : Fin (m + 1) × Fin (m + 1)) ↦
      holderOnWith_of_contDiffOn_one hU ((hG₀_cd ij.1 ij.2).of_le (by simp)) (by positivity) hKU
        hα1.le
    let Cj (i j : Fin (m + 1)) : ℝ≥0 :=
      LG (i, j) + ((2⁻¹ : ℝ) * (1 + ∑ a, ∑ c, |J a i| * |J c j|)).toNNReal * Hv
    have hH_hol_entry (i j : Fin (m + 1)) : HolderOnWith (Cj i j) α (fun z ↦ H z i j) K := by
      refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
      have hD2 (a c : Fin (m + 1)) :
          |fderiv ℝ (fderiv ℝ v) y (eVec a) (eVec c) -
            fderiv ℝ (fderiv ℝ v) z (eVec a) (eVec c)| ≤ Hv * dist y z ^ (α : ℝ) := by
        rw [← Real.norm_eq_abs]
        refine (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) :
          ‖(fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) z) (eVec a) (eVec c)‖ ≤ _)).trans ?_
        rw [norm_eVec, norm_eVec, mul_one, mul_one, TauCeti.norm_fderiv_fderiv_sub, ← dist_eq_norm]
        exact hHv.dist_le (hK_sub_rv hy) (hK_sub_rv hz)
      have h2 : dist (leviMat J v y i j) (leviMat J v z i j) ≤
          (2⁻¹ * (1 + ∑ a, ∑ c, |J a i| * |J c j|)) * (Hv * dist y z ^ (α : ℝ)) := by
        simp only [leviMat, Matrix.of_apply, Real.dist_eq]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]; refine (abs_add_le _ _).trans ?_
        have hsum_le : |∑ a, (∑ c, J a i * J c j * fderiv ℝ (fderiv ℝ v) y (eVec a) (eVec c) -
              ∑ c, J a i * J c j * fderiv ℝ (fderiv ℝ v) z (eVec a) (eVec c))| ≤
            (∑ a, ∑ c, |J a i| * |J c j|) * (Hv * dist y z ^ (α : ℝ)) := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
          rw [← mul_sub, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hD2 a c) (by positivity)
        linarith [hD2 i j]
      change dist (G₀ y i j + leviMat J v y i j) (G₀ z i j + leviMat J v z i j) ≤ _
      rw [show (Cj i j : ℝ) = LG (i, j) + 2⁻¹ * (1 + ∑ a, ∑ c, |J a i| * |J c j|) * Hv by
        simp only [Cj, NNReal.coe_add, NNReal.coe_mul]
        rw [Real.coe_toNNReal _ (by positivity)], add_mul, mul_assoc]
      exact (dist_add_add_le _ _ _ _).trans (add_le_add ((hLG (i, j)).dist_le hy hz) h2)
    obtain ⟨lam₀, Lam₀, hlam₀, hlam₀_le, hH_lo, hH_hi⟩ := exists_posDef_bounds_of_compact
      (isCompact_closedBall z₀ (3 * r)) (fun i j ↦ (hH_hol_entry i j).continuousOn hα0)
      fun z hz ↦ hH_pos z (hKU hz)
    have hLam₀ : 0 < Lam₀ := hlam₀.trans_le hlam₀_le
    let KH : ℝ≥0 := ∑ i, ∑ j, Cj i j
    have hKH_le (i j : Fin (m + 1)) : HolderOnWith KH α (fun z ↦ H z i j) K :=
      (hH_hol_entry i j).mono_const <|
        (Finset.single_le_sum (f := fun j' ↦ Cj i j') (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i' ↦ ∑ j', Cj i' j') (fun _ _ ↦ bot_le)
            (Finset.mem_univ i))
    let KA : ℝ≥0 := ((lam₀⁻¹) ^ 2 * (((m : ℝ) + 1) ^ 2 * KH)).toNNReal
    let SJ : ℝ := ∑ a, ∑ b, |J b a|; let Ka : ℝ≥0 := (2⁻¹ * ((KA : ℝ) + KA * SJ ^ 2)).toNNReal
    obtain ⟨HF, hHF⟩ := holderOnWith_fderiv_of_contDiffOn_two hU hF_cd2 (by positivity) hKU hα1.le
    choose HG hHG using fun (ij : Fin (m + 1) × Fin (m + 1)) ↦
      holderOnWith_fderiv_of_contDiffOn_two hU ((hG₀_cd ij.1 ij.2).of_le (by simp))
        (by positivity) hKU hα1.le
    choose yG _ hyG using fun (ij : Fin (m + 1) × Fin (m + 1)) ↦
      (isCompact_closedBall z₀ (3 * r)).exists_isMaxOn ⟨z₀, mem_closedBall_self (by positivity)⟩
        ((((hG₀_cd ij.1 ij.2).of_le (by simp) |>.continuousOn_fderiv_of_isOpen hU le_rfl).mono
          hKU).norm)
    let MG (i j : Fin (m + 1)) : ℝ≥0 := ‖fderiv ℝ (fun z ↦ G₀ z i j) (yG (i, j))‖₊
    let MA : ℝ≥0 := lam₀⁻¹.toNNReal; let Kf : ℝ≥0 := HF + ∑ a, ∑ c, (KA * MG a c + MA * HG (a, c))
    let lamE : ℝ := 2⁻¹ * (lam₀ / Lam₀ ^ 2)
    let LamE : ℝ := max lamE (2⁻¹ * (((m : ℝ) + 1) ^ 2 * lam₀⁻¹ * (1 + SJ ^ 2)))
    have hdiff : ∀ h : ℝ, 0 < |h| → |h| < r →
        ∃ B : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
          TauCeti.PDE.UniformlyEllipticOn (ball z₀ (2 * r)) B lamE LamE ∧
          (∀ i j, HolderOnWith Ka α (fun y ↦ B y i j) (ball z₀ (2 * r))) ∧
          HolderOnWith Kf α (fun y ↦ ∑ i, ∑ j, B y i j •
            fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z))) y (eVec i) (eVec j))
            (ball z₀ (2 * r)) := by
      intro h hh0 hhδ
      have hmemK (y : E) (hy : y ∈ ball z₀ (2 * r)) : y ∈ K ∧ y + h • eVec p ∈ K :=
        ⟨closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy),
          by simpa only [show 2 * r + r = 3 * r by ring] using shift_mem_closedBall hy hhδ p⟩
      let Hs (y : E) (s : ℝ) := (1 - s) • H y + s • H (y + h • eVec p)
      let Ah (y : E) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun c a ↦ ∫ s in (0 : ℝ)..1, (Hs y s)⁻¹ c a
      let B : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun y ↦ symLeviCoeff J (Ah y)
      have hHs_pos (y : E) (hy : y ∈ ball z₀ (2 * r)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          (Hs y s).PosDef :=
        posDef_convex_comb (hH_pos y (hKU (hmemK y hy).1)) (hH_pos _ (hKU (hmemK y hy).2)) hs.1 hs.2
      have hHs_inv_bds (y : E) (hy : y ∈ ball z₀ (2 * r)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          (∀ ξ : E, (lam₀ / Lam₀ ^ 2) * ‖ξ‖ ^ 2 ≤ (Hs y s)⁻¹.toQuadraticForm' ξ.ofLp) ∧
          (∀ i j, |(Hs y s)⁻¹ i j| ≤ lam₀⁻¹) := by
        refine posDef_inv_bounds (hHs_pos y hy s hs) hlam₀ hLam₀ (fun ξ ↦ ?_) (fun η ξ ↦ ?_)
        · have h1 := hH_lo y (hmemK y hy).1 ξ; have h2 := hH_lo _ (hmemK y hy).2 ξ
          simp only [Hs, Matrix.toQuadraticForm'_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢; nlinarith [hs.1, hs.2]
        · have h1 := hH_hi y (hmemK y hy).1 η ξ; have h2 := hH_hi _ (hmemK y hy).2 η ξ
          simp only [Hs, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
            smul_eq_mul]
          refine ((abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1])).trans ?_
          nlinarith [hs.1, hs.2]
      have hHs_inv_cont (y : E) (hy : y ∈ ball z₀ (2 * r)) (c a : Fin (m + 1)) :
          ContinuousOn (fun s ↦ (Hs y s)⁻¹ c a) (Icc 0 1) :=
        continuousOn_convex_inv_entry (hH_pos y (hKU (hmemK y hy).1))
          (hH_pos _ (hKU (hmemK y hy).2)) c a
      have hAh_bd (y : E) (hy : y ∈ ball z₀ (2 * r)) (c a : Fin (m + 1)) : |Ah y c a| ≤ lam₀⁻¹ := by
        simp only [Ah, Matrix.of_apply]
        simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (C := lam₀⁻¹) (f := fun s ↦ (Hs y s)⁻¹ c a) fun s hs ↦ by
              rw [uIoc_of_le zero_le_one] at hs; rw [Real.norm_eq_abs]
              exact (hHs_inv_bds y hy s ⟨hs.1.le, hs.2⟩).2 c a
      have hAh_hol (c a : Fin (m + 1)) :
          HolderOnWith KA α (fun y ↦ Ah y c a) (ball z₀ (2 * r)) := by
        refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
        rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]; simp only [Ah, Matrix.of_apply]
        rw [← intervalIntegral.integral_sub
          ((hHs_inv_cont y hy c a).intervalIntegrable_of_Icc zero_le_one)
          ((hHs_inv_cont z hz c a).intervalIntegrable_of_Icc zero_le_one)]
        simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
          intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (C := lam₀⁻¹ ^ 2 * (((m : ℝ) + 1) ^ 2 * KH) * dist y z ^ (α : ℝ))
            (f := fun s ↦ (Hs y s)⁻¹ c a - (Hs z s)⁻¹ c a) fun s hs ↦ by
              rw [uIoc_of_le zero_le_one] at hs; have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
              rw [Real.norm_eq_abs, mul_assoc]
              refine (posDef_inv_sub_entry_le (hHs_pos y hy s hs') (hHs_pos z hz s hs')
                (by positivity) (hHs_inv_bds y hy s hs').2 (hHs_inv_bds z hz s hs').2 c a).trans
                (mul_le_mul_of_nonneg_left ?_ (by positivity))
              have hent (i j : Fin (m + 1)) :
                  |Hs y s i j - Hs z s i j| ≤ KH * dist y z ^ (α : ℝ) := by
                rw [show Hs y s i j - Hs z s i j = (1 - s) * (H y i j - H z i j) +
                    s * (H (y + h • eVec p) i j - H (z + h • eVec p) i j) by
                  simp only [Hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs'.2]), abs_of_nonneg hs'.1]
                have h1 : |H y i j - H z i j| ≤ KH * dist y z ^ (α : ℝ) := by
                  simpa [Real.dist_eq] using (hKH_le i j).dist_le (hmemK y hy).1 (hmemK z hz).1
                have h2 : |H (y + h • eVec p) i j - H (z + h • eVec p) i j| ≤
                    KH * dist y z ^ (α : ℝ) := by
                  simpa [dist_add_right, Real.dist_eq] using
                    (hKH_le i j).dist_le (hmemK y hy).2 (hmemK z hz).2
                nlinarith [hs'.1, hs'.2]
              refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hent i j).trans_eq ?_
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      refine ⟨B, ?_, fun i j ↦ holderOnWith_symLeviCoeff hAh_hol i j, ?_⟩
      · rw [TauCeti.PDE.uniformlyEllipticOn_iff]
        refine ⟨by positivity, le_max_left _ _, fun y hy ↦ ?_⟩
        have hAh_sym : (Ah y)ᵀ = Ah y := by
          ext c a; simp only [Matrix.transpose_apply, Ah, Matrix.of_apply]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [uIcc_of_le zero_le_one] at hs
          exact congrFun (congrFun
            (real_isHermitian_transpose (hHs_pos y hy s hs).inv.isHermitian) c) a
        have hAh_lo (ξ : E) : (lam₀ / Lam₀ ^ 2) * ‖ξ‖ ^ 2 ≤ (Ah y).toQuadraticForm' ξ.ofLp := by
          have hint_ij (i j : Fin (m + 1)) : IntervalIntegrable
              (fun s ↦ ξ.ofLp i * ((Hs y s)⁻¹ i j * ξ.ofLp j)) MeasureTheory.volume 0 1 :=
            (continuousOn_const.mul ((hHs_inv_cont y hy i j).mul
              continuousOn_const)).intervalIntegrable_of_Icc zero_le_one
          have hq_eq (s : ℝ) : (Hs y s)⁻¹.toQuadraticForm' ξ.ofLp =
              ∑ i, ∑ j, ξ.ofLp i * ((Hs y s)⁻¹ i j * ξ.ofLp j) := by
            simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [show (Ah y).toQuadraticForm' ξ.ofLp =
              ∫ s in (0 : ℝ)..1, (Hs y s)⁻¹.toQuadraticForm' ξ.ofLp by
            rw [Matrix.toQuadraticForm'_apply]
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hq_eq]
            rw [intervalIntegral_finset_sum _ _ fun i _ ↦
              intervalIntegrable_sum _ fun j _ ↦ hint_ij i j]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [intervalIntegral_finset_sum _ _ fun j _ ↦ hint_ij i j]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]; rfl]
          have hint_q : IntervalIntegrable (fun s ↦ (Hs y s)⁻¹.toQuadraticForm' ξ.ofLp)
              MeasureTheory.volume 0 1 := by
            simp_rw [hq_eq]
            exact intervalIntegrable_sum _ fun i _ ↦ intervalIntegrable_sum _ fun j _ ↦ hint_ij i j
          simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using
            intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_q
              fun s hs ↦ (hHs_inv_bds y hy s hs).1 ξ
        obtain ⟨hB_lo, hB_hi⟩ := symLeviCoeff_elliptic_pointwise J (Ah y) hAh_sym
          (by positivity) (by positivity) hAh_lo (hAh_bd y hy)
        exact ⟨hB_lo, fun η ξ ↦ (hB_hi η ξ).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))⟩
      · have hpde_wh (y : E) (hy : y ∈ ball z₀ (2 * r)) :
            ∑ i, ∑ j, B y i j •
              fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z))) y (eVec i) (eVec j) =
            h⁻¹ * (F (y + h • eVec p) - F y) -
              ∑ a, ∑ c, Ah y c a * (h⁻¹ * (G₀ (y + h • eVec p) a c - G₀ y a c)) := by
          have hftc := log_det_sub_log_det_eq_integral
            (hH_pos y (hKU (hmemK y hy).1)) (hH_pos _ (hKU (hmemK y hy).2))
          rw [hlog _ (hKU (hmemK y hy).2), hlog y (hKU (hmemK y hy).1)] at hftc
          have hftc' := congrArg (h⁻¹ * ·) hftc
          change h⁻¹ * (F (y + h • eVec p) - F y) =
            h⁻¹ * ∑ a, ∑ c, Ah y c a * (H (y + h • eVec p) a c - H y a c) at hftc'
          rw [Finset.mul_sum] at hftc'
          have hlin (a c : Fin (m + 1)) :
              h⁻¹ * (H (y + h • eVec p) a c - H y a c) =
              h⁻¹ * (G₀ (y + h • eVec p) a c - G₀ y a c) +
                leviMat J (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)) y a c := by
            have hlevi_dq : leviMat J (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)) y a c =
                h⁻¹ * (leviMat J v (y + h • eVec p) a c - leviMat J v y a c) := by
              simp only [leviMat, Matrix.of_apply]
              rw [fderiv_fderiv_diffQuot_apply hU hv.1 p h (hKU (hmemK y hy).1)
                (hKU (hmemK y hy).2) a c, show ∑ q1, ∑ q2, J q1 a * J q2 c *
                  fderiv ℝ (fderiv ℝ (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z))) y
                    (eVec q1) (eVec q2) = h⁻¹ * (∑ q1, ∑ q2, J q1 a * J q2 c *
                      fderiv ℝ (fderiv ℝ v) (y + h • eVec p) (eVec q1) (eVec q2) -
                    ∑ q1, ∑ q2, J q1 a * J q2 c *
                      fderiv ℝ (fderiv ℝ v) y (eVec q1) (eVec q2)) by
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q1 _ ↦ ?_
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                exact Finset.sum_congr rfl fun q2 _ ↦ by
                  rw [fderiv_fderiv_diffQuot_apply hU hv.1 p h (hKU (hmemK y hy).1)
                    (hKU (hmemK y hy).2) q1 q2]; ring]; ring
            simp only [H, Matrix.add_apply, hlevi_dq]; ring
          rw [show ∑ a, h⁻¹ * ∑ c, Ah y c a * (H (y + h • eVec p) a c - H y a c) =
              ∑ a, ∑ c, Ah y c a * (h⁻¹ * (G₀ (y + h • eVec p) a c - G₀ y a c)) +
              ∑ a, ∑ c, Ah y c a * leviMat J (fun z ↦ h⁻¹ * (v (z + h • eVec p) - v z)) y a c by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ ↦ by
              rw [← mul_assoc, mul_comm h⁻¹, mul_assoc, hlin a c]; ring,
            sum_mul_leviMat_eq_sum_symLeviCoeff J (Ah y)] at hftc'; linarith
        have h3r : 2 * r + r = 3 * r := by ring
        have hKU' : closedBall z₀ (2 * r + r) ⊆ U := by simpa only [h3r] using hKU
        have hF_dq := holderOnWith_diffQuot_of_holderOnWith_fderiv hU (hF_cd2.of_le (by norm_num))
          hKU' (by simpa only [h3r] using hHF) p hh0 hhδ
        have hterm (a c : Fin (m + 1)) :
            HolderOnWith (KA * MG a c + MA * HG (a, c)) α
              (fun y ↦ Ah y c a * (h⁻¹ * (G₀ (y + h • eVec p) a c - G₀ y a c)))
              (ball z₀ (2 * r)) :=
          holderOnWith_mul_real (hAh_hol c a)
            (holderOnWith_diffQuot_of_holderOnWith_fderiv hU ((hG₀_cd a c).of_le (by simp))
              hKU' (by simpa only [h3r] using hHG (a, c)) p hh0 hhδ)
            (fun y hy ↦ by rw [Real.coe_toNNReal _ (by positivity)]; exact hAh_bd y hy c a)
            (fun y hy ↦ abs_diffQuot_le_of_norm_fderiv_le hU ((hG₀_cd a c).of_le (by simp))
              hKU' (fun w hw ↦ hyG (a, c) (by simpa only [K, ← h3r] using hw)) p hh0 hhδ hy)
        refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
        rw [hpde_wh y hy, hpde_wh z hz]; refine (dist_sub_sub_le _ _ _ _).trans ?_
        have hsum_le :
            dist (∑ a, ∑ c, Ah y c a * (h⁻¹ * (G₀ (y + h • eVec p) a c - G₀ y a c)))
              (∑ a, ∑ c, Ah z c a * (h⁻¹ * (G₀ (z + h • eVec p) a c - G₀ z a c))) ≤
            ((∑ a, ∑ c, (KA * MG a c + MA * HG (a, c)) : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by
          rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by
            simpa only [dist_eq_norm] using (hterm a c).dist_le hy hz)
        have hFle := hF_dq.dist_le hy hz; simp only [Kf, NNReal.coe_add, add_mul]; linarith
    obtain ⟨hcd2, K', hK'⟩ := exists_holderOnWith_iteratedFDeriv_two_fderiv_single_of_diffQuot
      hα0 hα1 hU hv hr hr (by simpa only [show 2 * r + r = 3 * r by ring] using hKU) p hdiff
    exact ⟨r / 2, half_pos hr, (closedBall_subset_closedBall (by simp [r]; linarith)).trans hrvU,
      hcd2, K', hK'⟩
  exact ⟨fun z₀ hz₀ ↦ let ⟨_, hρ, _, hcd, _⟩ := hloc z₀ hz₀
      (hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))).contDiffWithinAt,
    fun z₀ hz₀ ↦ let ⟨ρ, hρ, hsub, _, K, hK⟩ := hloc z₀ hz₀; ⟨ρ, hρ, hsub, K, hK⟩⟩

/-- **Higher-order induction (`C^{j+3,α} → C^{j+4,α}`)** and smoothness on `U`. -/
private theorem contDiffOn_infty_of_log_det_eq {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {U : Set E} (hU : IsOpen U) {J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {G₀ : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {v g : E → ℝ} {a : ℝ}
    (hG₀_cd : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ G₀ z i j) U)
    (hG₀_pos : ∀ z ∈ U, 0 < (G₀ z).det) (hg_cd : ContDiffOn ℝ ∞ g U)
    (hv : IsLocalCkAlpha 2 α v U) (hH_pos : ∀ z ∈ U, (G₀ z + leviMat J v z).PosDef)
    (hlog : ∀ z ∈ U, Real.log (G₀ z + leviMat J v z).det =
      Real.log (G₀ z).det + a * v z + g z) :
    ContDiffOn ℝ ∞ v U := by
  let H : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun z ↦ G₀ z + leviMat J v z
  let B : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun z ↦ symLeviCoeff J (H z)⁻¹
  have hlogG₀_cd : ContDiffOn ℝ ∞ (fun z ↦ Real.log (G₀ z).det) U :=
    (contDiffOn_mat_det hG₀_cd).log fun z hz ↦ (hG₀_pos z hz).ne'
  have hB_ellip : ∀ z₀ ∈ U, ∃ r > 0, ball z₀ r ⊆ U ∧
      ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn (ball z₀ r) B lam Lam := by
    intro z₀ hz₀; obtain ⟨r₀, hr₀, hballU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀; let r := r₀ / 2
    have hsub : closedBall z₀ r ⊆ U := (closedBall_subset_ball (half_lt_self hr₀)).trans hballU
    have hH_cont (i j : Fin (m + 1)) : ContinuousOn (fun z ↦ H z i j) (closedBall z₀ r) := by
      have hD2_cont (a c : Fin (m + 1)) :
          ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ v) z (eVec a) (eVec c)) (closedBall z₀ r) :=
        (((hv.1.fderiv_of_isOpen hU (by norm_num)).continuousOn_fderiv_of_isOpen hU le_rfl
          ).clm_apply continuousOn_const |>.clm_apply continuousOn_const).mono hsub
      exact ((hG₀_cd i j).continuousOn.mono hsub).add <| continuousOn_const.mul <|
        (hD2_cont i j).add <| continuousOn_sum _ fun q1 _ ↦ continuousOn_sum _ fun q2 _ ↦
          continuousOn_const.mul (hD2_cont q1 q2)
    obtain ⟨lam₀, Lam₀, hlam₀, hlam₀_le, hH_lo, hH_hi⟩ := exists_posDef_bounds_of_compact
      (isCompact_closedBall z₀ r) hH_cont fun z hz ↦ hH_pos z (hsub hz)
    have hLam₀ : 0 < Lam₀ := hlam₀.trans_le hlam₀_le; let lamE : ℝ := 2⁻¹ * (lam₀ / Lam₀ ^ 2)
    let LamE : ℝ := max lamE (2⁻¹ * (((m : ℝ) + 1) ^ 2 * lam₀⁻¹ * (1 + (∑ a, ∑ b, |J b a|) ^ 2)))
    refine ⟨r, half_pos hr₀, ball_subset_closedBall.trans hsub, lamE, LamE,
      TauCeti.PDE.uniformlyEllipticOn_iff.2 ⟨by positivity, le_max_left _ _, fun z hz ↦ ?_⟩⟩
    obtain ⟨hi_lo, hi_bd⟩ := posDef_inv_bounds (hH_pos z (hsub (ball_subset_closedBall hz))) hlam₀
      hLam₀ (hH_lo z (ball_subset_closedBall hz)) (hH_hi z (ball_subset_closedBall hz))
    obtain ⟨hBlo, hBhi⟩ := symLeviCoeff_elliptic_pointwise J (H z)⁻¹
      (real_isHermitian_transpose (hH_pos z (hsub (ball_subset_closedBall hz))).inv.isHermitian)
      (by positivity) (by positivity) hi_lo hi_bd
    exact ⟨hBlo, fun η ξ ↦ (hBhi η ξ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (norm_nonneg _))⟩
  have hstep : ∀ j : ℕ, IsLocalCkAlpha (j + 3) α v U := fun j ↦ by
    induction j with
    | zero =>
      exact isLocalCkAlpha_three_of_log_det_eq hα0 hα1 hU hG₀_cd hG₀_pos hg_cd hv hH_pos hlog
    | succ j ih =>
      refine IsLocalCkAlpha.of_forall_fderiv_single hU (hv.1.of_le (by norm_num)) fun p ↦ ?_
      have hD2v_ck (r s : Fin (m + 1)) :
          IsLocalCkAlpha (j + 1) α (fun z ↦ fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s)) U :=
        ((ih.fderiv_single hU s).fderiv_single hU r).congr hU fun y hy ↦
          congrArg (fun L : E →L[ℝ] ℝ ↦ L (eVec r)) (((ih.1.contDiffAt (hU.mem_nhds hy)).of_le
            (by exact_mod_cast (by omega : 2 ≤ j + 3))).hasFDerivAt_fderiv_apply le_rfl _).fderiv
      have hH_ck (i k : Fin (m + 1)) : IsLocalCkAlpha (j + 1) α (fun z ↦ H z i k) U :=
        (IsLocalCkAlpha.of_contDiffOn_infty hU hα1.le (hG₀_cd i k) (j + 1)).add
          (((hD2v_ck i k).add (IsLocalCkAlpha.finset_sum Finset.univ hU fun q1 _ ↦
            IsLocalCkAlpha.finset_sum Finset.univ hU fun q2 _ ↦
              (hD2v_ck q1 q2).smul hU (J q1 i * J q2 k)) hU).smul hU (2⁻¹ : ℝ)) hU
      have hHinv_ck (a c : Fin (m + 1)) : IsLocalCkAlpha (j + 1) α (fun z ↦ (H z)⁻¹ a c) U := by
        let Gvec : Fin ((m + 1) * (m + 1)) → E → ℝ := fun k z ↦
          H z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        have hm (z : E) : matOfVec (fun k ↦ Gvec k z) = H z := by
          ext i l; simp only [matOfVec, Matrix.of_apply, Gvec, Equiv.symm_apply_apply]
        exact (IsLocalCkAlpha.comp_contDiffOn (isOpen_ne.preimage contDiff_matOfVec_det.continuous)
          (contDiffOn_matInv_entry a c) hα1.le hU (fun k ↦ hH_ck _ _) fun z hz ↦ by
            change (matOfVec (fun k ↦ Gvec k z)).det ≠ 0
            rw [hm z]; exact (hH_pos z hz).det_pos.ne').congr hU fun z _ ↦ by
              change (matOfVec (fun k ↦ Gvec k z))⁻¹ a c = _; rw [hm z]
      have hB_ck (r s : Fin (m + 1)) : IsLocalCkAlpha (j + 1) α (fun z ↦ B z r s) U :=
        ((hHinv_ck s r).add (IsLocalCkAlpha.finset_sum Finset.univ hU fun a' _ ↦
          IsLocalCkAlpha.finset_sum Finset.univ hU fun c' _ ↦
            ((hHinv_ck c' a').smul hU (J r a' * J s c')).congr hU fun _ _ ↦ by
              simp only [Pi.smul_apply, smul_eq_mul]; ring) hU).smul hU (2⁻¹ : ℝ)
      let rhs : E → ℝ := fun z ↦
        fderiv ℝ (fun w ↦ Real.log (G₀ w).det + a * v w + g w) z (eVec p) -
          ∑ a', ∑ c', (H z)⁻¹ c' a' * fderiv ℝ (fun w ↦ G₀ w a' c') z (eVec p)
      have hrhs_ck : IsLocalCkAlpha (j + 1) α rhs U :=
        ((((IsLocalCkAlpha.of_contDiffOn_infty hU hα1.le hlogG₀_cd (j + 2)).add
          ((ih.of_le hU hα1.le (by omega)).smul hU a) hU).add
          (IsLocalCkAlpha.of_contDiffOn_infty hU hα1.le hg_cd (j + 2)) hU).fderiv_single hU p).sub
          (IsLocalCkAlpha.finset_sum Finset.univ hU fun a' _ ↦
            IsLocalCkAlpha.finset_sum Finset.univ hU fun c' _ ↦
              (hHinv_ck c' a').mul ((IsLocalCkAlpha.of_contDiffOn_infty hU hα1.le (hG₀_cd a' c')
                (j + 2)).fderiv_single hU p) hU hα1.le) hU
      have hpde : ∀ y ∈ U, ∑ r, ∑ s, B y r s •
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ v z (eVec p))) y (eVec r) (eVec s) = rhs y := by
        intro y hy
        have hcd3 : ContDiffAt ℝ 3 v y :=
          (ih.1.contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast (by omega : 3 ≤ j + 3))
        have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ v)) y :=
          ((hcd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
            (by norm_num)).differentiableAt one_ne_zero
        have hD3_comm (r s : Fin (m + 1)) :
            fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s)) y (eVec p) =
            fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ v z (eVec p))) y (eVec r) (eVec s) := by
          have h1 : fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s)) y (eVec p) =
              fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y (eVec p) (eVec r) (eVec s) := by
            rw [((hD2_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (eVec r) y)).clm_apply
              (hasFDerivAt_const (eVec s) y)).fderiv]
            simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
              zero_apply, map_zero, zero_add]
          rw [h1, TauCeti.fderiv_fderiv_fderiv_apply hcd3,
            congrArg (fun L : E →L[ℝ] ℝ ↦ L (eVec s)) ((hcd3.fderiv_right (m := 2)
              (by norm_num)).isSymmSndFDerivAt (by norm_num) (eVec p) (eVec r))]
          exact TauCeti.fderiv_fderiv_fderiv_apply_comm hcd3 (by norm_num)
            (eVec r) (eVec p) (eVec s)
        have hH_diff (a' c' : Fin (m + 1)) : DifferentiableAt ℝ (fun z ↦ H z a' c') y :=
          ((hH_ck a' c').1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by positivity)
        have hfd_eq : fderiv ℝ (fun z ↦ Real.log (H z).det) y (eVec p) =
            fderiv ℝ (fun z ↦ Real.log (G₀ z).det + a * v z + g z) y (eVec p) := by
          rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦
            hlog z hz)]
        rw [fderiv_log_det_apply hH_diff (hH_pos y hy) p] at hfd_eq
        have hfd_H (a' c' : Fin (m + 1)) :
            fderiv ℝ (fun z ↦ H z a' c') y (eVec p) = fderiv ℝ (fun z ↦ G₀ z a' c') y (eVec p) +
              leviMat J (fun z ↦ fderiv ℝ v z (eVec p)) y a' c' := by
          have hG_at := (((hG₀_cd a' c').contDiffAt (hU.mem_nhds hy)).differentiableAt
            (by simp)).hasFDerivAt
          have hD2_at (r s : Fin (m + 1)) :
              DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s)) y :=
            (((hcd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
              (by norm_num)).clm_apply contDiffAt_const |>.clm_apply
                contDiffAt_const).differentiableAt one_ne_zero
          have hlevi_at : HasFDerivAt (fun z ↦ leviMat J v z a' c')
              ((2⁻¹ : ℝ) • (fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ v) z (eVec a') (eVec c')) y +
                ∑ q1, ∑ q2, (J q1 a' * J q2 c') •
                  fderiv ℝ (fun z ↦ fderiv ℝ (fderiv ℝ v) z (eVec q1) (eVec q2)) y)) y :=
            ((hD2_at a' c').hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun q1 _ ↦
              HasFDerivAt.fun_sum fun q2 _ ↦
                (hD2_at q1 q2).hasFDerivAt.const_mul (J q1 a' * J q2 c'))).const_mul (2⁻¹ : ℝ)
          change fderiv ℝ (fun z ↦ G₀ z a' c' + leviMat J v z a' c') y (eVec p) = _
          rw [(hG_at.fun_add hlevi_at).fderiv]
          simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, leviMat,
            Matrix.of_apply, hD3_comm]
        rw [show ∑ a', ∑ c', (H y)⁻¹ c' a' * fderiv ℝ (fun z ↦ H z a' c') y (eVec p) =
            (∑ a', ∑ c', (H y)⁻¹ c' a' * fderiv ℝ (fun z ↦ G₀ z a' c') y (eVec p)) +
            ∑ r, ∑ s, B y r s •
              fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ v z (eVec p))) y (eVec r) (eVec s) by
          rw [← sum_mul_leviMat_eq_sum_symLeviCoeff J (H y)⁻¹]
          simp_rw [hfd_H, mul_add, Finset.sum_add_distrib]] at hfd_eq
        dsimp only [rhs]; linarith
      exact isLocalCkAlpha_add_two_of_linear_pde hα0 hα1 hU hB_ellip
        ((ih.fderiv_single hU p).of_le hU hα1.le (by omega)) hpde (j + 1) hB_ck hrhs_ck
  exact IsLocalCkAlpha.contDiffOn_infty_of_forall fun k ↦ (hstep k).of_le hU hα1.le (by omega)

end EuclideanBootstrap

/-! ### Part 3: Manifold Transport and Smooth Monge–Ampère Bootstrap -/

section ManifoldBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem fderiv_fderiv_comp_clm {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : G →L[ℝ] F) {f : F → ℝ} {w : G}
    (hf : ContDiffAt ℝ 2 f (L w)) :
    fderiv ℝ (fderiv ℝ (f ∘ L)) w =
      ((ContinuousLinearMap.compL ℝ G F ℝ).flip L).comp ((fderiv ℝ (fderiv ℝ f) (L w)).comp L) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVu, hV, hLw⟩ := _root_.mem_nhds_iff.1 hu; have hfV := hfu.mono hVu
  have hev : fderiv ℝ (f ∘ L) =ᶠ[𝓝 w] fun z ↦ (fderiv ℝ f (L z)).comp L := by
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hLw)] with z hz
    exact (((hfV.contDiffAt (hV.mem_nhds hz)).differentiableAt
      (by norm_num)).hasFDerivAt.comp z L.hasFDerivAt).fderiv
  have hcomp : HasFDerivAt (fun z ↦ (fderiv ℝ f (L z)).comp L)
      (((ContinuousLinearMap.compL ℝ G F ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ f) (L w)).comp L)) w :=
    ((ContinuousLinearMap.compL ℝ G F ℝ).flip L).hasFDerivAt.comp w
      (((hfV.contDiffAt (hV.mem_nhds hLw)).hasFDerivAt_fderiv le_rfl).comp w L.hasFDerivAt)
  rw [hev.fderiv_eq, hcomp.fderiv]

private theorem chartPerturbedGramAt_entry {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1) (i : Fin A.N)
    (u : ManifoldC2Alpha A α) (y : ↥(A.innerClosedBall i))
    (a c : Fin (Module.finrank ℝ E)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    chartPerturbedGramAt hσ A hα1 i u y a c =
      Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i) ((A.chart i).symm y) a c +
        chartLeviEntryCLM A α i a c u y := by
  intro _ _
  change (chartKahlerGramHolder hσ A hα1 i a c + chartLeviEntryCLM A α i a c u) y = _
  rw [HolderSpace.add_apply, chartKahlerGramHolder_apply]

private theorem contMDiff_infty_of_volRatioSqOp_eq_exp
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (u : ManifoldC2Alpha A α)
    (hpos : ∀ (i : Fin A.N) (y : ↥(A.innerClosedBall i)),
      (chartPerturbedGramAt hσ A hα1.le i u y).PosDef)
    (a : ℝ) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (heq : volRatioSqOp hσ A hα1.le u =
      ManifoldC0Alpha.exp (a • ManifoldC2Alpha.toC0Alpha A α hα1.le u +
        ManifoldC0Alpha.ofSmooth A α hα1.le g)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (u : M → ℝ) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  cases n with
  | zero =>
    have hsub : Subsingleton E := Module.finrank_zero_iff.1 hn
    intro x₀; rw [contMDiffAt_iff]; refine ⟨u.continuous.continuousAt, ?_⟩
    rw [show (extChartAt 𝓘(ℝ) (u x₀) ∘ (u : M → ℝ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) =
        fun _ ↦ (u : M → ℝ) ((extChartAt 𝓘(ℝ, E) x₀).symm 0) from funext fun y ↦ by
      simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      rw [Subsingleton.elim y 0]]
    exact contDiffWithinAt_const
  | succ k =>
    have hfinR : Module.finrank ℝ E = (2 * k + 1) + 1 := by
      have hmul := Module.finrank_mul_finrank ℝ ℂ E
      rw [Complex.finrank_real_complex, hn] at hmul; omega
    set m : ℕ := 2 * k + 1
    let b0 := Module.finBasis ℝ E; let b := b0.reindex (finCongr hfinR)
    let eE : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] E :=
      ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).trans b.equivFun.symm).toContinuousLinearEquiv
    have heE_single (p : Fin (m + 1)) : eE (eVec p) = b p := by
      change b.equivFun.symm (WithLp.linearEquiv 2 ℝ _ (PiLp.single 2 p (1 : ℝ))) = b p
      rw [Module.Basis.equivFun_symm_apply]; simp [PiLp.single_apply]
    let Jmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun r s ↦ b.repr (Complex.I • b s) r
    have hI_b (s : Fin (m + 1)) : Complex.I • b s = ∑ r, Jmat r s • b r :=
      (b.sum_repr (Complex.I • b s)).symm
    intro x₀; let i := A.chartIndex x₀
    let U : Set (EuclideanSpace ℝ (Fin (m + 1))) := eE ⁻¹' A.innerBall i
    have hU : IsOpen U := isOpen_ball.preimage eE.continuous
    let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ (u : M → ℝ) ((A.chart i).symm (eE z))
    let gC : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ g ((A.chart i).symm (eE z))
    let _ := kahlerRiemannianBundle hσ; let _ := kahlerContMDiffRiemannianBundle hσ
    let G₀ : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun z ↦
      Matrix.of fun r s ↦ Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
        ((A.chart i).symm (eE z)) ((finCongr hfinR).symm r) ((finCongr hfinR).symm s)
    have hU_tgt : ∀ z ∈ U, eE z ∈ (A.chart i).target := fun z hz ↦ A.innerBall_subset_target i hz
    have hG₀_cd (r s : Fin (m + 1)) : ContDiffOn ℝ ∞ (fun z ↦ G₀ z r s) U :=
      (contMDiffOn_iff_contDiffOn.mp ((Riemannian.Tensor.contMDiffOn_chartGramMatrix_entry
        (I := 𝓘(ℝ, E)) (n := ∞) (A.pt i) _ _).comp (contMDiffOn_extChartAt_symm (A.pt i))
        fun _ hy ↦ map_target_mem_baseSet (A.pt i) hy)).comp eE.contDiff.contDiffOn hU_tgt
    have hgC_cd : ContDiffOn ℝ ∞ gC U :=
      (contMDiffOn_iff_contDiffOn.mp (g.contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (A.pt i)))).comp eE.contDiff.contDiffOn hU_tgt
    let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E := eE
    have hD2v_clm (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : z ∈ U) :
        fderiv ℝ (fderiv ℝ v) z =
          ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1))) E ℝ).flip L).comp
            ((fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (eE z)).comp L) :=
      fderiv_fderiv_comp_clm L ((u.contDiffOn_chart i).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (A.pt i)).mem_nhds (hU_tgt z hz)))
    have hD2v_eq (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : z ∈ U) (r s : Fin (m + 1)) :
        fderiv ℝ (fderiv ℝ v) z (eVec r) (eVec s) =
          fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (eE z) (b r) (b s) := by
      rw [hD2v_clm z hz]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, L, ContinuousLinearEquiv.coe_coe, heE_single]
    have hv_ck : IsLocalCkAlpha 2 α v U := by
      refine ⟨(u.contDiffOn_chart i).comp eE.contDiff.contDiffOn hU_tgt, fun z₀ hz₀ ↦ ?_⟩
      obtain ⟨ρ, hρ, hballU⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
      have hsub : closedBall z₀ (ρ / 2) ⊆ U :=
        (closedBall_subset_ball (half_lt_self hρ)).trans hballU
      have hH_chart := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).2
        (u.holderOnWith_iteratedFDeriv_two_chart i)
      let K0 := nnHolderNorm α (u.chartSecondFDeriv i : ↥(A.innerClosedBall i) → _)
      refine ⟨ρ / 2, half_pos hρ, hsub, K0 * (‖L‖₊ ^ 2 * ‖L‖₊ ^ (α : ℝ)), ?_⟩
      rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
      refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_; rw [dist_eq_norm]
      have hnorm_sub : ‖fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) z‖ ≤
          ‖fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (eE y) -
            fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (eE z)‖ * ‖L‖ ^ 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_
        rw [show (fderiv ℝ (fderiv ℝ v) y - fderiv ℝ (fderiv ℝ v) z) w₁ w₂ =
            (fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (eE y) -
              fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm)) (eE z)) (L w₁) (L w₂) by
          simp only [sub_apply, hD2v_clm y (hsub hy), hD2v_clm z (hsub hz),
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.compL_apply]]
        refine (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (L.le_opNorm w₁) (norm_nonneg _))
              (L.le_opNorm w₂) (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have h1 := hH_chart.dist_le (ball_subset_closedBall (hsub hy))
        (ball_subset_closedBall (hsub hz))
      rw [dist_eq_norm] at h1
      have h2 : dist (eE y) (eE z) ^ (α : ℝ) ≤ ‖L‖ ^ (α : ℝ) * dist y z ^ (α : ℝ) := by
        rw [← Real.mul_rpow (norm_nonneg _) dist_nonneg]
        refine Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact L.le_opNorm _
      refine (hnorm_sub.trans (mul_le_mul_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left h2 K0.coe_nonneg)) (sq_nonneg _))).trans_eq ?_
      push_cast; ring
    have hH_reindex (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : z ∈ U) :
        G₀ z + leviMat Jmat v z =
          (chartPerturbedGramAt hσ A hα1.le i u ⟨eE z, ball_subset_closedBall hz⟩).submatrix
            (finCongr hfinR).symm (finCongr hfinR).symm := by
      ext r s; let y : ↥(A.innerClosedBall i) := ⟨eE z, ball_subset_closedBall hz⟩
      simp only [Matrix.add_apply, Matrix.submatrix_apply, G₀, leviMat, Matrix.of_apply]
      rw [chartPerturbedGramAt_entry, chartLeviEntryCLM_apply, u.chartSecondFDeriv_apply i y]
      congr 1
      rw [← (by simp [b] : b r = b0 ((finCongr hfinR).symm r)),
        ← (by simp [b] : b s = b0 ((finCongr hfinR).symm s)), hD2v_eq z hz r s, hI_b r, hI_b s]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
      congr 1; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hD2v_eq z hz q p]; ring
    have hG₀_reindex (z : EuclideanSpace ℝ (Fin (m + 1))) :
        G₀ z = (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm (eE z))).submatrix (finCongr hfinR).symm (finCongr hfinR).symm := by
      ext r s; simp [G₀]
    have hG₀_pos (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : z ∈ U) : 0 < (G₀ z).det := by
      rw [hG₀_reindex z, Matrix.det_submatrix_equiv_self]
      exact Riemannian.Tensor.chartGramMatrix_det_pos (I := 𝓘(ℝ, E)) (A.pt i)
        (map_target_mem_baseSet (A.pt i) (hU_tgt z hz))
    have hH_pos (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : z ∈ U) :
        (G₀ z + leviMat Jmat v z).PosDef := by
      rw [hH_reindex z hz]
      exact (hpos i ⟨eE z, ball_subset_closedBall hz⟩).submatrix (finCongr hfinR).symm.injective
    have hlog (z : EuclideanSpace ℝ (Fin (m + 1))) (hz : z ∈ U) :
        Real.log (G₀ z + leviMat Jmat v z).det = Real.log (G₀ z).det + a * v z + gC z := by
      let y : ↥(A.innerClosedBall i) := ⟨eE z, ball_subset_closedBall hz⟩
      have hx_eq := congrArg (fun f : ManifoldC0Alpha A α ↦ f.chartVal i y) heq
      rw [volRatioSqOp_chartVal, chartVolRatioSq_apply, ManifoldC0Alpha.chartVal_apply,
        ManifoldC0Alpha.exp_apply, ManifoldC0Alpha.add_apply, ManifoldC0Alpha.smul_apply,
        ManifoldC2Alpha.toC0Alpha_apply, ManifoldC0Alpha.ofSmooth_apply,
        show (chartPerturbedGramAt hσ A hα1.le i u y).det = (G₀ z + leviMat Jmat v z).det by
          rw [hH_reindex z hz, Matrix.det_submatrix_equiv_self],
        show (Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) (A.pt i)
          ((A.chart i).symm y)).det = (G₀ z).det by
          rw [hG₀_reindex z, Matrix.det_submatrix_equiv_self]] at hx_eq
      rw [show (G₀ z + leviMat Jmat v z).det = (G₀ z).det * Real.exp (a * v z + gC z) by
        simpa only [mul_inv_cancel_left₀ (hG₀_pos z hz).ne'] using congrArg ((G₀ z).det * ·) hx_eq,
        Real.log_mul (hG₀_pos z hz).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hu_chart_inf : ContDiffOn ℝ ∞ ((u : M → ℝ) ∘ (A.chart i).symm) (A.innerBall i) := by
      rw [show ((u : M → ℝ) ∘ (A.chart i).symm) = v ∘ eE.symm from funext fun w ↦ by
        simp only [Function.comp_apply, v]; rw [eE.apply_symm_apply]]
      exact (contDiffOn_infty_of_log_det_eq hα0 hα1 hU hG₀_cd hG₀_pos hgC_cd hv_ck hH_pos hlog
        ).comp eE.symm.contDiff.contDiffOn fun w hw ↦ by
          simpa only [U, mem_preimage, eE.apply_symm_apply] using hw
    have hx₀_src : x₀ ∈ (chartAt E (A.pt i)).source := by
      simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using A.mem_source_chartIndex x₀
    rw [contMDiffAt_iff_of_mem_source hx₀_src (mem_chart_source ℝ (u x₀))]
    refine ⟨u.continuous.continuousAt, ?_⟩
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using
      hu_chart_inf.contDiffAt (isOpen_ball.mem_nhds (A.mem_innerBall_chartIndex x₀))

omit [FiniteDimensional ℂ E] in
private theorem eval₂_finset_sum_left {φ : SmoothTwoForm 𝓘(ℝ, E) M} {x : M} {ι : Type*}
    (s : Finset ι) (v : ι → TangentSpace 𝓘(ℝ, E) x) (w : TangentSpace 𝓘(ℝ, E) x) :
    φ.eval₂ x (∑ k ∈ s, v k) w = ∑ k ∈ s, φ.eval₂ x (v k) w :=
  map_sum (⟨⟨fun u ↦ φ.eval₂ x u w, SmoothBundleForm.eval₂_zero_left φ x w⟩,
    fun u₁ u₂ ↦ SmoothBundleForm.eval₂_add_left φ x u₁ u₂ w⟩ : TangentSpace 𝓘(ℝ, E) x →+ ℝ) v s

omit [FiniteDimensional ℂ E] in
private theorem eval₂_finset_sum_right {φ : SmoothTwoForm 𝓘(ℝ, E) M} {x : M} {ι : Type*}
    (s : Finset ι) (v : TangentSpace 𝓘(ℝ, E) x) (w : ι → TangentSpace 𝓘(ℝ, E) x) :
    φ.eval₂ x v (∑ k ∈ s, w k) = ∑ k ∈ s, φ.eval₂ x v (w k) :=
  map_sum (⟨⟨fun u ↦ φ.eval₂ x v u, SmoothBundleForm.eval₂_zero_right φ x v⟩,
    fun u₁ u₂ ↦ SmoothBundleForm.eval₂_add_right φ x v u₁ u₂⟩ : TangentSpace 𝓘(ℝ, E) x →+ ℝ) w s

private theorem isKahler_perturbedForm_of_posDef {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα1 : α ≤ 1)
    {u : ManifoldC2Alpha A α} {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : ManifoldC2Alpha.ofSmooth A α hα1 φ = u)
    (hpos : ∀ (i : Fin A.N) (y : ↥(A.innerClosedBall i)),
      (chartPerturbedGramAt hσ A hα1 i u y).PosDef) : (σ.perturbedForm φ).IsKahler E := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  rw [hσ.isKahler_perturbedForm_iff, SmoothTwoForm.mem_kahlerPotentials_iff,
    SmoothTwoForm.tames_iff]
  intro x v hv
  let i := A.chartIndex x; let b := Module.finBasis ℝ E
  let y : ↥(A.innerClosedBall i) := ⟨A.chart i x, A.mem_innerClosedBall_chartIndex x⟩
  let tr := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (A.pt i)
  have hx_src : x ∈ (chartAt E (A.pt i)).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using A.mem_source_chartIndex x
  have hx_base : x ∈ tr.baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  have hx_symm : (A.chart i).symm y = x := (A.chart i).left_inv (A.mem_source_chartIndex x)
  let ξ : Fin (Module.finrank ℝ E) → ℝ := b.repr (tr.linearEquivAt ℝ x hx_base v)
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hv ((tr.linearEquivAt ℝ x hx_base).injective
    ((b.repr.injective (by simpa [ξ] using h0)).trans (map_zero _).symm))
  let X (k : Fin (Module.finrank ℝ E)) : TangentSpace 𝓘(ℝ, E) x :=
    Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) (A.pt i) k x
  have hv_exp : v = ∑ k, ξ k • X k := by
    apply (tr.linearEquivAt ℝ x hx_base).injective
    rw [(b.sum_repr (tr.linearEquivAt ℝ x hx_base v)).symm, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul]; congr 1
    rw [show X k = (tr.linearEquivAt ℝ x hx_base).symm (b k) by
      dsimp only [X]
      rw [Riemannian.Tensor.chartLocalFrame_eq_symmL, tr.symmL_apply (R := ℝ) hx_base]; rfl,
      LinearEquiv.apply_symm_apply]
  let JM := SmoothAlmostComplexStructure.ofComplexManifold E M
  have heval_entry (a c : Fin (Module.finrank ℝ E)) :
      (σ.perturbedForm φ).eval₂ x (X a) (JM.toEndomorphism x (X c)) =
        chartPerturbedGramAt hσ A hα1 i u y a c := by
    rw [← hφ, chartPerturbedGramAt_entry, chartLeviEntryCLM_apply,
      (ManifoldC2Alpha.ofSmooth A α hα1 φ).chartSecondFDeriv_apply i y,
      show ((ManifoldC2Alpha.ofSmooth A α hα1 φ : M → ℝ) ∘ (A.chart i).symm) =
        (φ ∘ (A.chart i).symm) from funext fun _ ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1 φ _,
      hx_symm]
    have hLevi := realIDelDelBar_eval₂_chartLocalFrame_J (A.pt i) φ hx_src a c
    dsimp only at hLevi
    rw [show extChartAt 𝓘(ℝ, E) (A.pt i) = A.chart i from rfl] at hLevi
    have hGσ : (@Riemannian.Tensor.chartGramMatrix E _ _ _ E _ 𝓘(ℝ, E) M _ _ _
        (kahlerRiemannianBundle hσ) (A.pt i) x) a c =
        σ.eval₂ x (X a) (JM.toEndomorphism x (X c)) := by
      let _ := kahlerRiemannianBundle hσ
      rw [Riemannian.Tensor.chartGramMatrix_apply]
      exact hσ.toContMDiffRiemannianMetric_inner x (X a) (X c)
    rw [hGσ, ← hLevi, SmoothTwoForm.perturbedForm_eval₂]
  change 0 < (σ.perturbedForm φ).eval₂ x v (JM.toEndomorphism x v)
  rw [show (σ.perturbedForm φ).eval₂ x v (JM.toEndomorphism x v) =
      star ξ ⬝ᵥ (chartPerturbedGramAt hσ A hα1 i u y).mulVec ξ by
    conv_lhs => rw [hv_exp]
    rw [map_sum, eval₂_finset_sum_left]
    simp only [eval₂_finset_sum_right, SmoothBundleForm.eval₂_smul_left, map_smul,
      SmoothBundleForm.eval₂_smul_right, heval_entry, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Pi.star_apply, star_trivial, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring]
  exact (hpos i y).dotProduct_mulVec_pos hξ_ne

/-- **Smooth (`C^{2,α} → C^∞`) Bootstrap for the Kähler Monge–Ampère Equation**:
if `u ∈ ManifoldC2Alpha A α` (`0 < α < 1`) has positive-definite perturbed Gram matrices
`G_σ + δG_u > 0` in every chart of `A` and solves `volRatioSqOp σ u = exp(a u + g)` for smooth
`g`, then `u` arises from a smooth Kähler potential `φ ∈ C^∞(M, ℝ)` with `(σ.perturbedForm φ)`
Kähler and `volumeRatioFun σ (σ.perturbedForm φ) = exp((a φ + g) / 2)`. -/
theorem exists_smooth_of_volRatioSqOp_eq_exp
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    (A : PrecompactAtlas E M) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (u : ManifoldC2Alpha A α)
    (hpos : ∀ (i : Fin A.N) (y : ↥(A.innerClosedBall i)),
      (chartPerturbedGramAt hσ A hα1.le i u y).PosDef)
    (a : ℝ) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (heq : volRatioSqOp hσ A hα1.le u =
      ManifoldC0Alpha.exp (a • ManifoldC2Alpha.toC0Alpha A α hα1.le u +
        ManifoldC0Alpha.ofSmooth A α hα1.le g)) :
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ManifoldC2Alpha.ofSmooth A α hα1.le φ = u ∧
      (σ.perturbedForm φ).IsKahler E ∧
      ∀ x : M, volumeRatioFun σ (σ.perturbedForm φ) hn x =
        Real.exp ((2⁻¹ : ℝ) * (a * φ x + g x)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨u, contMDiff_infty_of_volRatioSqOp_eq_exp hσ hn A hα0 hα1 u hpos a g heq⟩
  have hof : ManifoldC2Alpha.ofSmooth A α hα1.le φ = u :=
    ManifoldC2Alpha.ext fun x ↦ ManifoldC2Alpha.ofSmooth_apply A α hα1.le φ x
  have hτ : (σ.perturbedForm φ).IsKahler E :=
    isKahler_perturbedForm_of_posDef hσ A hα1.le hof hpos
  refine ⟨φ, hof, hτ, fun x ↦ (sq_eq_sq₀ (volumeRatioFun_pos hσ hτ hn x).le
    (Real.exp_pos _).le).1 ?_⟩
  rw [← volRatioSqOp_ofSmooth_apply hσ hn A hα1.le hτ x, hof, heq, ManifoldC0Alpha.exp_apply,
    ManifoldC0Alpha.add_apply, ManifoldC0Alpha.smul_apply, ManifoldC2Alpha.toC0Alpha_apply,
    ManifoldC0Alpha.ofSmooth_apply, ← Real.exp_nat_mul]
  congr 1; change a * u x + g x = (2 : ℕ) * (2⁻¹ * (a * u x + g x)); push_cast; ring

end ManifoldBootstrap

end TauCeti.BandoMabuchi

end
