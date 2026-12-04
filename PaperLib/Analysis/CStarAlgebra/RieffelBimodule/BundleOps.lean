/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.RieffelBimodule.BundleSmooth

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.Algebra.Monoid

/-!
# Rieffel–Li Heisenberg Bimodules: Bundle Smooth Inner Products and Actions

Part 8 of the Rieffel–Li Heisenberg bimodule construction: defines the bundle smooth inner products
`bundleRightSmoothInner` / `bundleLeftSmoothInner` and smooth left/right actions
`bundleRightSmoothAct` / `bundleLeftSmoothAct` on `BundleSpace X p q` over a compact base `X`,
establishing continuity in `r ∈ X` and uniform rapid decay across `X`.
-/

@[expose] public section

open Complex MeasureTheory MulOpposite
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Real SchwartzMap Topology

namespace CStarAlgebra

namespace RieffelHeisenberg

/-! ### Section 1: Bundle Smooth Inner Products -/

section BundleInnerProducts

lemma continuous_matMul_real {X : Type*} [TopologicalSpace X] {a b c : Type}
    [Fintype b]
    {A : X → Matrix a b ℝ} {B : X → Matrix b c ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous fun x ↦ A x * B x := by
  refine continuous_matrix fun i j ↦ ?_
  have hmul : (fun x ↦ (A x * B x) i j) = fun x ↦ ∑ k, A x i k * B x k j :=
    funext fun x ↦ Matrix.mul_apply ..
  rw [hmul]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    ((continuous_apply k).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hB))

/-- Continuity of `r ↦ M r *ᵥ v` for a continuous matrix family `M` and fixed vector `v`. -/
lemma continuous_mulVec_const_real {X : Type*} [TopologicalSpace X] {a b : Type} [Fintype b]
    {M : X → Matrix a b ℝ} (hM : Continuous M) (v : b → ℝ) :
    Continuous fun r ↦ M r *ᵥ v := by
  refine continuous_pi fun i ↦ ?_
  have hmul : (fun r ↦ (M r *ᵥ v) i) = fun r ↦ ∑ c, M r i c * v c :=
    funext fun r ↦ rfl
  rw [hmul]
  exact continuous_finsetSum Finset.univ fun c _ ↦
    ((continuous_apply c).comp ((continuous_apply i).comp hM)).mul continuous_const

/-- Continuity of `r ↦ dotProduct (w r) (J *ᵥ w r)` for a continuous vector family `w` and fixed
matrix `J`. -/
lemma continuous_quadForm_real {X : Type*} [TopologicalSpace X] {a : Type} [Fintype a]
    {w : X → a → ℝ} (hw : Continuous w) (J : Matrix a a ℝ) :
    Continuous fun r ↦ dotProduct (w r) (J *ᵥ w r) := by
  have heq : (fun r ↦ dotProduct (w r) (J *ᵥ w r)) =
      fun r ↦ ∑ i, w r i * ∑ j, J i j * w r j := funext fun r ↦ rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_apply i).comp hw).mul
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp hw))

lemma continuous_projReal {X : Type*} [TopologicalSpace X] {p q : ℕ}
    {v : X → Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ} (hv : Continuous v) :
    Continuous fun r ↦ projReal (v r) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
    (continuous_pi fun i ↦
      (continuous_apply (Sum.inl ⟨i.1, by omega⟩ : Fin (2 * p) ⊕ Fin q ⊕ Fin q)).comp hv)

lemma continuous_projDualReal {X : Type*} [TopologicalSpace X] {p q : ℕ}
    {v : X → Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ} (hv : Continuous v) :
    Continuous fun r ↦ projDualReal (v r) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
    (continuous_pi fun i ↦
      (continuous_apply (Sum.inl ⟨p + i.1, by omega⟩ : Fin (2 * p) ⊕ Fin q ⊕ Fin q)).comp hv)

lemma continuous_projDualDisc {X : Type*} [TopologicalSpace X] {p q : ℕ}
    {v : X → Fin (2 * p) ⊕ Fin q ⊕ Fin q → ℝ} (hv : Continuous v) :
    Continuous fun r ↦ projDualDisc (v r) :=
  continuous_pi fun j ↦
    (continuous_apply (Sum.inr (Sum.inr j) : Fin (2 * p) ⊕ Fin q ⊕ Fin q)).comp hv

/-- Continuity of `r ↦ l2Inner (f.fiber r) (heisenbergOp (a r) (ξ r) m (η r) (g.fiber r))` over a
compact first-countable space `X`. -/
private lemma continuous_l2Inner_heisenbergOp {X : Type} [TopologicalSpace X]
    [CompactSpace X] [FirstCountableTopology X] {p q : ℕ} (f g : BundleSpace X p q)
    {a ξ : X → RealSpace p} (ha : Continuous a) (hξ : Continuous ξ)
    (m : DiscSpace q) {η : X → Fin q → ℝ} (hη : Continuous η) :
    Continuous fun r : X ↦
      l2Inner (f.fiber r) (heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)) := by
  obtain ⟨Cf0, hCf0⟩ := f.rapid_unif (2 * q) 0 0
  obtain ⟨Cfp, hCfp⟩ := f.rapid_unif (2 * q) (p + 1) 0
  obtain ⟨Cg0, hCg0⟩ := g.rapid_unif 0 0 0
  have hMf : ∀ (r : X) (k : DiscSpace q) (x : RealSpace p),
      ‖(f.fiber r).eval x k‖ ≤
        ((max 0 Cf0 + max 0 Cfp) * (2 : ℝ) ^ (p + 1)) *
          ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹ := fun r k x ↦ by
    have h1 := one_add_norm_pow_mul_norm_le (p + 1) ((f.fiber r).slice k) x
    have hpos_k : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * q) := by positivity
    have hpos_x : (0 : ℝ) < (1 + ‖x‖) ^ (p + 1) := by positivity
    have h2 : (1 + (latLen k : ℝ)) ^ (2 * q) * ((1 + ‖x‖) ^ (p + 1) * ‖(f.fiber r).eval x k‖) ≤
        (max 0 Cf0 + max 0 Cfp) * (2 : ℝ) ^ (p + 1) := by
      calc (1 + (latLen k : ℝ)) ^ (2 * q) * ((1 + ‖x‖) ^ (p + 1) * ‖(f.fiber r).eval x k‖)
          ≤ (1 + (latLen k : ℝ)) ^ (2 * q) * ((2 : ℝ) ^ (p + 1) *
              (SchwartzMap.seminorm ℝ 0 0 ((f.fiber r).slice k) +
                SchwartzMap.seminorm ℝ (p + 1) 0 ((f.fiber r).slice k))) :=
            mul_le_mul_of_nonneg_left h1 hpos_k.le
        _ = (2 : ℝ) ^ (p + 1) *
              ((1 + (latLen k : ℝ)) ^ (2 * q) *
                  SchwartzMap.seminorm ℝ 0 0 ((f.fiber r).slice k) +
                (1 + (latLen k : ℝ)) ^ (2 * q) *
                  SchwartzMap.seminorm ℝ (p + 1) 0 ((f.fiber r).slice k)) := by ring
        _ ≤ (2 : ℝ) ^ (p + 1) * (max 0 Cf0 + max 0 Cfp) :=
            mul_le_mul_of_nonneg_left
              (add_le_add ((hCf0 r k).trans (le_max_right 0 Cf0))
                ((hCfp r k).trans (le_max_right 0 Cfp))) (by positivity)
        _ = _ := mul_comm ..
    rw [mul_assoc _ ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹, ← mul_inv, ← div_eq_mul_inv,
      le_div_iff₀ (mul_pos hpos_k hpos_x)]
    linarith
  have hMg : ∀ (r : X) (k : DiscSpace q) (x : RealSpace p),
      ‖(g.fiber r).eval x k‖ ≤ max 0 Cg0 := fun r k x ↦ by
    have h1 : ‖(g.fiber r).eval x k‖ ≤ SchwartzMap.seminorm ℝ 0 0 ((g.fiber r).slice k) := by
      change ‖((g.fiber r).slice k) x‖ ≤ _
      simpa [norm_iteratedFDeriv_zero] using
        SchwartzMap.le_seminorm ℝ 0 0 ((g.fiber r).slice k) x
    have h2 := hCg0 r k; simp only [pow_zero, one_mul] at h2
    exact h1.trans (h2.trans (le_max_right 0 Cg0))
  set Kf : ℝ := (max 0 Cf0 + max 0 Cfp) * (2 : ℝ) ^ (p + 1) * max 0 Cg0
  let term : DiscSpace q → X → ℂ := fun k r ↦
    ∫ x : RealSpace p,
      star ((f.fiber r).slice k x) * ((heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).slice k x)
  have hterm_cont : ∀ k : DiscSpace q, Continuous (term k) := fun k ↦ by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun x : RealSpace p ↦
        Kf * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹) ?_ ?_ ?_ ?_
    · intro r
      exact ((((f.fiber r).slice k).smooth ⊤).continuous.star.mul
        (((heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).slice k).smooth ⊤).continuous
        ).aestronglyMeasurable
    · intro r
      refine Filter.Eventually.of_forall fun x ↦ ?_
      change ‖star ((f.fiber r).eval x k) *
        (heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).eval x k‖ ≤ _
      rw [heisenbergOp_eval, norm_mul, norm_star, norm_mul, norm_ePhase, one_mul]
      calc ‖(f.fiber r).eval x k‖ * ‖(g.fiber r).eval (x - a r) (k - m)‖
          ≤ (((max 0 Cf0 + max 0 Cfp) * (2 : ℝ) ^ (p + 1)) *
              ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹) * max 0 Cg0 :=
            mul_le_mul (hMf r k x) (hMg r (k - m) (x - a r)) (norm_nonneg _) (by positivity)
        _ = Kf * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹ := by
            simp only [Kf]; ring
    · exact (integrable_inv_one_add_norm_pow p).const_mul _
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hheis_cont : Continuous fun r : X ↦
          (heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).eval x k := by
        have heq : (fun r : X ↦ (heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).eval x k) =
            fun r : X ↦
              Complex.exp (2 * Real.pi * Complex.I *
                  ((⟪x, ξ r⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η r j : ℝ) : ℂ)) *
                (g.fiber r).eval (x - a r) (k - m) := funext fun r ↦ by
          rw [heisenbergOp_eval, ePhase_eq_exp]
        rw [heq]
        have hph : Continuous fun r : X ↦
            Complex.exp (2 * Real.pi * Complex.I *
              ((⟪x, ξ r⟫_ℝ + ∑ j : Fin q, (k j : ℝ) * η r j : ℝ) : ℂ)) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.inner hξ).add (continuous_finsetSum _ fun j _ ↦
              continuous_const.mul ((continuous_apply j).comp hη)))))
        have hg_joint : Continuous fun r : X ↦ (g.fiber r).eval (x - a r) (k - m) :=
          (g.joint_continuous_eval (k - m)).comp (continuous_id.prodMk (continuous_const.sub ha))
        exact hph.mul hg_joint
      exact (continuous_star.comp (f.eval_continuous k x)).mul hheis_cont
  set I_p : ℝ := ∫ x : RealSpace p, ((1 + ‖x‖) ^ (p + 1))⁻¹
  have hterm_bd : ∀ (k : DiscSpace q) (r : X),
      ‖term k r‖ ≤ (Kf * I_p) * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ := fun k r ↦ by
    have hdom : ∀ x : RealSpace p,
        ‖star ((f.fiber r).slice k x) *
          ((heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).slice k x)‖ ≤
          Kf * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹ := fun x ↦ by
      change ‖star ((f.fiber r).eval x k) *
        (heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).eval x k‖ ≤ _
      rw [heisenbergOp_eval, norm_mul, norm_star, norm_mul, norm_ePhase, one_mul]
      calc ‖(f.fiber r).eval x k‖ * ‖(g.fiber r).eval (x - a r) (k - m)‖
          ≤ (((max 0 Cf0 + max 0 Cfp) * (2 : ℝ) ^ (p + 1)) *
              ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹) * max 0 Cg0 :=
            mul_le_mul (hMf r k x) (hMg r (k - m) (x - a r)) (norm_nonneg _) (by positivity)
        _ = Kf * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹ := by
            simp only [Kf]; ring
    calc ‖term k r‖
        ≤ ∫ x : RealSpace p,
            ‖star ((f.fiber r).slice k x) *
              ((heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).slice k x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : RealSpace p,
            Kf * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ * ((1 + ‖x‖) ^ (p + 1))⁻¹ := by
          refine integral_mono ?_ ((integrable_inv_one_add_norm_pow p).const_mul _) hdom
          have hm : (fun x : RealSpace p ↦
              ‖star ((f.fiber r).slice k x) *
                ((heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).slice k x)‖) =
              fun x ↦ ‖(mulSchwartz (conjSchwartz ((f.fiber r).slice k))
                ((heisenbergOp (a r) (ξ r) m (η r) (g.fiber r)).slice k)) x‖ := funext fun x ↦ by
            simp [mulSchwartz_apply, conjSchwartz_apply]
          rw [hm]; exact (mulSchwartz _ _).integrable.norm
      _ = (Kf * I_p) * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ := by
          rw [integral_const_mul]; ring
  have heq : (fun r : X ↦ l2Inner (f.fiber r) (heisenbergOp (a r) (ξ r) m (η r) (g.fiber r))) =
      fun r : X ↦ ∑' k : DiscSpace q, term k r := funext fun r ↦ l2Inner_def _ _
  rw [heq]
  exact continuous_tsum hterm_cont ((summable_inv_one_add_latLen_pow q).mul_left (Kf * I_p))
    hterm_bd

/-- Uniform rapid-decay bound on `l2Inner (f.fiber r) (heisenbergOp a ξ m η (g.fiber r))` over all
`r ∈ X` and `(a, ξ, m, η)`. -/
private lemma exists_unif_bound_l2Inner_heisenbergOp {X : Type} [TopologicalSpace X]
    [CompactSpace X] {p q : ℕ} (d : ℕ) (f g : BundleSpace X p q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (r : X) (a ξ : RealSpace p) (m : DiscSpace q) (η : Fin q → ℝ),
        (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d *
            ‖l2Inner (f.fiber r) (heisenbergOp a ξ m η (g.fiber r))‖ ≤ C := by
  obtain ⟨N, K, hK, hmat⟩ := exists_joint_matrixCoeff_bound (p := p) d
  let S : 𝓢(RealSpace p, ℂ) → ℝ := fun φ ↦
    ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j φ
  have hS_nn : ∀ φ, 0 ≤ S φ := fun φ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have hrapid_S : ∀ (u : BundleSpace X p q) (w : ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ (r : X) (k : DiscSpace q),
      (1 + (latLen k : ℝ)) ^ w * S ((u.fiber r).slice k) ≤ M := fun u w ↦ by
    choose C_ij hC_ij using fun i j : ℕ ↦ u.rapid_unif w i j
    let M : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), max 0 (C_ij i j)
    refine ⟨M, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _,
      fun r k ↦ ?_⟩
    simp only [S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (hC_ij i j r k).trans (le_max_right 0 _)
  obtain ⟨Mf, hMf, hf_bd⟩ := hrapid_S f (d + 2 * q)
  obtain ⟨Mg, hMg, hg_bd⟩ := hrapid_S g d
  have hsum_q : Summable fun k : DiscSpace q ↦ ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ :=
    summable_inv_one_add_latLen_pow q
  let Z : ℝ := ∑' k : DiscSpace q, ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹
  have hZ : 0 ≤ Z := tsum_nonneg fun _ ↦ by positivity
  refine ⟨K * Mf * Mg * Z, by positivity, fun r a ξ m η ↦ ?_⟩
  let term : DiscSpace q → ℂ := fun k ↦
    ∫ x : RealSpace p,
      star (((f.fiber r).slice k) x) * ((heisenbergOp a ξ m η (g.fiber r)).slice k x)
  have hpt_term : ∀ k : DiscSpace q,
      (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ‖term k‖ ≤
        K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ := fun k ↦ by
    have hnorm_eq : ‖term k‖ =
        ‖∫ x : RealSpace p,
          star (((f.fiber r).slice k) x) *
            (ePhase ⟪x, ξ⟫_ℝ * ((g.fiber r).slice (k - m)) (x - a))‖ := by
      have hfactor : term k =
          ePhase (∑ j : Fin q, (k j : ℝ) * η j) *
            ∫ x : RealSpace p,
              star (((f.fiber r).slice k) x) *
                (ePhase ⟪x, ξ⟫_ℝ * ((g.fiber r).slice (k - m)) (x - a)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change star (((f.fiber r).slice k) x) * (heisenbergOp a ξ m η (g.fiber r)).eval x k = _
        rw [heisenbergOp_eval, ePhase_add]
        change star (((f.fiber r).slice k) x) *
          ((ePhase ⟪x, ξ⟫_ℝ * ePhase (∑ j : Fin q, (k j : ℝ) * η j)) *
            ((g.fiber r).slice (k - m)) (x - a)) = _
        ring
      rw [hfactor, norm_mul, norm_ePhase, one_mul]
    rw [hnorm_eq]
    have htri : 1 + (latLen m : ℝ) ≤ (1 + (latLen k : ℝ)) * (1 + (latLen (k - m) : ℝ)) := by
      have hm : m = k + (-(k - m)) := by ext j; simp
      have h1 := one_add_latLen_add_le k (-(k - m))
      rw [← hm, latLen_neg] at h1; exact h1
    have hpow : (1 + (latLen m : ℝ)) ^ d ≤
        (1 + (latLen k : ℝ)) ^ d * (1 + (latLen (k - m) : ℝ)) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri d
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ (2 * q) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hsplit : (1 + (latLen k : ℝ)) ^ (d + 2 * q) =
        (1 + (latLen k : ℝ)) ^ d * (1 + (latLen k : ℝ)) ^ (2 * q) := pow_add ..
    have hmat_k := hmat a ξ ((f.fiber r).slice k) ((g.fiber r).slice (k - m))
    calc (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d *
            ‖∫ x : RealSpace p, star (((f.fiber r).slice k) x) *
              (ePhase ⟪x, ξ⟫_ℝ * ((g.fiber r).slice (k - m)) (x - a))‖ *
            (1 + (latLen k : ℝ)) ^ (2 * q)
        = (1 + (latLen m : ℝ)) ^ d * (1 + (latLen k : ℝ)) ^ (2 * q) *
            ((1 + ‖a‖ + ‖ξ‖) ^ d * ‖∫ x : RealSpace p, star (((f.fiber r).slice k) x) *
              (ePhase ⟪x, ξ⟫_ℝ * ((g.fiber r).slice (k - m)) (x - a))‖) := by ring
      _ ≤ (1 + (latLen m : ℝ)) ^ d * (1 + (latLen k : ℝ)) ^ (2 * q) *
            (K * S ((f.fiber r).slice k) * S ((g.fiber r).slice (k - m))) :=
          mul_le_mul_of_nonneg_left hmat_k (by positivity)
      _ ≤ ((1 + (latLen k : ℝ)) ^ d * (1 + (latLen (k - m) : ℝ)) ^ d) *
            (1 + (latLen k : ℝ)) ^ (2 * q) *
            (K * S ((f.fiber r).slice k) * S ((g.fiber r).slice (k - m))) := by
          have := hS_nn ((f.fiber r).slice k); have := hS_nn ((g.fiber r).slice (k - m))
          gcongr
      _ = K * ((1 + (latLen k : ℝ)) ^ (d + 2 * q) * S ((f.fiber r).slice k)) *
            ((1 + (latLen (k - m) : ℝ)) ^ d * S ((g.fiber r).slice (k - m))) := by
          rw [hsplit]; ring
      _ ≤ K * Mf * Mg := by
          have := hS_nn ((f.fiber r).slice k); have := hS_nn ((g.fiber r).slice (k - m))
          gcongr
          · exact hf_bd r k
          · exact hg_bd r (k - m)
  have hwt_pos : (0 : ℝ) < (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d := by positivity
  have hterm_summable : Summable fun k : DiscSpace q ↦ ‖term k‖ := by
    refine (hsum_q.mul_left ((K * Mf * Mg) *
      ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d)⁻¹)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have h1 := hpt_term k
    have h2 : ‖term k‖ ≤ (K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹) *
        ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hwt_pos]; linarith
    calc ‖term k‖ ≤ _ := h2
      _ = K * Mf * Mg * ((1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d)⁻¹ *
            ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ := by ring
  rw [l2Inner_def]
  calc (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ‖∑' k : DiscSpace q, term k‖
      ≤ (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ∑' k : DiscSpace q, ‖term k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_summable) hwt_pos.le
    _ = ∑' k : DiscSpace q, (1 + ‖a‖ + ‖ξ‖) ^ d * (1 + (latLen m : ℝ)) ^ d * ‖term k‖ :=
        tsum_mul_left.symm
    _ ≤ ∑' k : DiscSpace q, K * Mf * Mg * ((1 + (latLen k : ℝ)) ^ (2 * q))⁻¹ :=
        (hterm_summable.mul_left _).tsum_le_tsum hpt_term (hsum_q.mul_left _)
    _ = K * Mf * Mg * Z := tsum_mul_left

private lemma exists_unif_blockLatLen_le_embedT {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q : ℕ} {D : X → SymplecticFrame p q} (hT : Continuous fun r ↦ (D r).T₁₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : X) (l : Fin (2 * p) ⊕ Fin q → ℤ),
      1 + (blockLatLen l : ℝ) ≤
        C * (1 + ‖projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖ +
              ‖projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖) *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) := by
  have hTinv : Continuous fun r : X ↦ ((D r).T₁₁)⁻¹ :=
    continuous_matrix_inv_of_det_ne_zero hT fun r ↦ (D r).det_ne_zero
  let cFun : X → ℝ := fun r ↦
    1 + ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |((D r).T₁₁)⁻¹ i j|
  have hc_cont : Continuous cFun :=
    continuous_const.add (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        continuous_abs.comp ((continuous_apply j).comp ((continuous_apply i).comp hTinv)))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc_cont.continuousOn
  refine ⟨max 1 M, le_max_left 1 M, fun r l ↦ ?_⟩
  let x : Fin (2 * p) → ℝ := fun i ↦ (l (Sum.inl i) : ℝ)
  have hinv : ((D r).T₁₁)⁻¹ * (D r).T₁₁ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D r).det_ne_zero)
  have hx_eq : x = ((D r).T₁₁)⁻¹ *ᵥ ((D r).T₁₁ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  set a := projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)
  set ξ := projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)
  have hy_le : ∀ j : Fin (2 * p), |((D r).T₁₁ *ᵥ x) j| ≤ ‖a‖ + ‖ξ‖ := fun j ↦ by
    have htop : ((D r).embedT *ᵥ SymplecticFrame.castLat l) (Sum.inl j) = ((D r).T₁₁ *ᵥ x) j := by
      simp [SymplecticFrame.embedT_def, PaperLib.Matrix.symplecticPrimalEmbed_def,
        Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, SymplecticFrame.castLat_apply, x]
    by_cases hj : j.1 < p
    · have ha_eq : ((D r).T₁₁ *ᵥ x) j = a ⟨j.1, hj⟩ := htop.symm
      rw [ha_eq]
      exact (PiLp.norm_apply_le a ⟨j.1, hj⟩).trans (le_add_of_nonneg_right (norm_nonneg ξ))
    · have hxi_eq : ((D r).T₁₁ *ᵥ x) j = ξ ⟨j.1 - p, by omega⟩ := by
        rw [← htop]
        change ((D r).embedT *ᵥ SymplecticFrame.castLat l) (Sum.inl j) =
          ((D r).embedT *ᵥ SymplecticFrame.castLat l) (Sum.inl ⟨p + (j.1 - p), by omega⟩)
        congr 2; ext; dsimp only; omega
      rw [hxi_eq]
      exact (PiLp.norm_apply_le ξ ⟨j.1 - p, by omega⟩).trans
        (le_add_of_nonneg_left (norm_nonneg a))
  have hx_sum : ∑ i : Fin (2 * p), |x i| ≤ cFun r * (‖a‖ + ‖ξ‖) := by
    calc ∑ i : Fin (2 * p), |x i|
        = ∑ i : Fin (2 * p), |(((D r).T₁₁)⁻¹ *ᵥ ((D r).T₁₁ *ᵥ x)) i| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← hx_eq]
      _ ≤ ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |((D r).T₁₁)⁻¹ i j| * |((D r).T₁₁ *ᵥ x) j| :=
          Finset.sum_le_sum fun i _ ↦ by
            change |∑ j, ((D r).T₁₁)⁻¹ i j * ((D r).T₁₁ *ᵥ x) j| ≤ _
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
      _ ≤ ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |((D r).T₁₁)⁻¹ i j| * (‖a‖ + ‖ξ‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hy_le j) (abs_nonneg _)
      _ = (∑ i, ∑ j, |((D r).T₁₁)⁻¹ i j|) * (‖a‖ + ‖ξ‖) := by simp_rw [← Finset.sum_mul]
      _ ≤ cFun r * (‖a‖ + ‖ξ‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          simp only [cFun]; linarith
  have hc_le : cFun r ≤ max 1 M :=
    (le_abs_self _).trans ((hM r (Set.mem_univ r)).trans (le_max_right 1 M))
  have hc_ge1 : 1 ≤ max 1 M := le_max_left 1 M
  set B := (latLen (fun j ↦ l (Sum.inr j)) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hA : 0 ≤ ‖a‖ + ‖ξ‖ := by positivity
  have hblk : (blockLatLen l : ℝ) = (∑ i : Fin (2 * p), |x i|) + B := by
    simp only [blockLatLen, Nat.cast_add, Nat.cast_sum, B, latLen_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [x, Int.cast_abs]
  rw [hblk]
  have hx_sum' : ∑ i : Fin (2 * p), |x i| ≤ max 1 M * (‖a‖ + ‖ξ‖) :=
    hx_sum.trans (mul_le_mul_of_nonneg_right hc_le hA)
  have h1 : 1 + ((∑ i : Fin (2 * p), |x i|) + B) ≤ max 1 M * (1 + (‖a‖ + ‖ξ‖) + B) := by nlinarith
  have h2 : 1 + (‖a‖ + ‖ξ‖) + B ≤ (1 + (‖a‖ + ‖ξ‖)) * (1 + B) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ max 1 M by positivity)
  change 1 + ((∑ i : Fin (2 * p), |x i|) + B) ≤ max 1 M * (1 + ‖a‖ + ‖ξ‖) * (1 + B)
  linarith

private lemma exists_unif_blockLatLen_le_embedS {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : X) (l : Fin (2 * p) ⊕ Fin q → ℤ),
      1 + (blockLatLen l : ℝ) ≤
        C * (1 + ‖projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖ +
              ‖projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖) *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) := by
  have hγB := continuous_γ_of_γFin h hγ
  have h21 : Continuous fun r : X ↦ (D r).γ.toBlocks₂₁ :=
    continuous_matrix fun i j ↦ (continuous_apply (Sum.inl j)).comp
      ((continuous_apply (Sum.inr i)).comp hγB)
  have hTinv : Continuous fun r : X ↦ ((D r).T₁₁ᵀ)⁻¹ :=
    continuous_matrix_inv_of_det_ne_zero hT.matrix_transpose fun r ↦ by
      rw [Matrix.det_transpose]; exact (D r).det_ne_zero
  let S₁₁ : X → Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := fun r ↦
    -(PaperLib.Matrix.symplecticSplit ℝ p * ((D r).T₁₁ᵀ)⁻¹)
  let S₁₂ : X → Matrix (Fin (2 * p)) (Fin q) ℝ := fun r ↦
    -(PaperLib.Matrix.symplecticSplit ℝ p * ((D r).T₁₁ᵀ)⁻¹) * (D r).γ.toBlocks₂₁ᵀ
  have hS11_cont : Continuous S₁₁ := (continuous_const.mul hTinv).neg
  have hS12_cont : Continuous S₁₂ := continuous_matMul_real hS11_cont h21.matrix_transpose
  have hS11_det : ∀ r : X, (S₁₁ r).det ≠ 0 := fun r ↦ by
    simp only [S₁₁, Matrix.det_neg, Matrix.det_mul, PaperLib.Matrix.det_symplecticSplit, one_mul,
      Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv']
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero (D r).det_ne_zero)
  have hS11inv_cont : Continuous fun r : X ↦ (S₁₁ r)⁻¹ :=
    continuous_matrix_inv_of_det_ne_zero hS11_cont hS11_det
  let cFun : X → ℝ := fun r ↦
    1 + (∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |(S₁₁ r)⁻¹ i j|) +
      (∑ i : Fin (2 * p), ∑ k : Fin q, |((S₁₁ r)⁻¹ * S₁₂ r) i k|)
  have hc_cont : Continuous cFun :=
    (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦
        continuous_abs.comp
          ((continuous_apply j).comp ((continuous_apply i).comp hS11inv_cont)))).add
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
        continuous_abs.comp ((continuous_apply k).comp ((continuous_apply i).comp
          (continuous_matMul_real hS11inv_cont hS12_cont))))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc_cont.continuousOn
  refine ⟨max 1 M, le_max_left 1 M, fun r l ↦ ?_⟩
  let x₁ : Fin (2 * p) → ℝ := fun i ↦ (l (Sum.inl i) : ℝ)
  let x₂ : Fin q → ℝ := fun j ↦ (l (Sum.inr j) : ℝ)
  set y := fun i : Fin (2 * p) ↦ ((D r).embedS *ᵥ SymplecticFrame.castLat l) (Sum.inl i)
  have hy_eq : y = S₁₁ r *ᵥ x₁ + S₁₂ r *ᵥ x₂ := by
    ext i
    simp only [y, SymplecticFrame.embedS_def, PaperLib.Matrix.symplecticDualEmbed_def, S₁₁, S₁₂,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, SymplecticFrame.castLat_apply, x₁, x₂, Pi.add_apply,
      Matrix.neg_mul]
  have hinv : (S₁₁ r)⁻¹ * S₁₁ r = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hS11_det r))
  have hx₁ : x₁ = (S₁₁ r)⁻¹ *ᵥ y - ((S₁₁ r)⁻¹ * S₁₂ r) *ᵥ x₂ := by
    rw [hy_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, add_sub_cancel_right]
  set a := projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)
  set ξ := projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)
  have hy_le : ∀ j : Fin (2 * p), |y j| ≤ ‖a‖ + ‖ξ‖ := fun j ↦ by
    by_cases hj : j.1 < p
    · exact (PiLp.norm_apply_le a ⟨j.1, hj⟩).trans (le_add_of_nonneg_right (norm_nonneg ξ))
    · have hEq : y j = ξ ⟨j.1 - p, by omega⟩ := by
        change ((D r).embedS *ᵥ SymplecticFrame.castLat l) (Sum.inl j) =
          ((D r).embedS *ᵥ SymplecticFrame.castLat l) (Sum.inl ⟨p + (j.1 - p), by omega⟩)
        congr 2; ext; dsimp only; omega
      rw [hEq]
      exact (PiLp.norm_apply_le ξ ⟨j.1 - p, by omega⟩).trans
        (le_add_of_nonneg_left (norm_nonneg a))
  set B := (latLen (fun j ↦ l (Sum.inr j)) : ℝ)
  have hx₂_le : ∀ k : Fin q, |x₂ k| ≤ B := fun k ↦ by
    have : |x₂ k| = ((l (Sum.inr k)).natAbs : ℝ) := by simp [x₂, Int.cast_abs]
    rw [this]; exact Nat.cast_le.mpr (natAbs_le_latLen (fun j ↦ l (Sum.inr j)) k)
  let K₁ := ∑ i : Fin (2 * p), ∑ j : Fin (2 * p), |(S₁₁ r)⁻¹ i j|
  let K₂ := ∑ i : Fin (2 * p), ∑ k : Fin q, |((S₁₁ r)⁻¹ * S₁₂ r) i k|
  have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx₁_sum : ∑ i : Fin (2 * p), |x₁ i| ≤ K₁ * (‖a‖ + ‖ξ‖) + K₂ * B := by
    calc ∑ i : Fin (2 * p), |x₁ i|
        = ∑ i : Fin (2 * p), |((S₁₁ r)⁻¹ *ᵥ y) i - (((S₁₁ r)⁻¹ * S₁₂ r) *ᵥ x₂) i| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hx₁]; rfl
      _ ≤ (∑ i, |((S₁₁ r)⁻¹ *ᵥ y) i|) + ∑ i, |(((S₁₁ r)⁻¹ * S₁₂ r) *ᵥ x₂) i| := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ abs_sub _ _
      _ ≤ K₁ * (‖a‖ + ‖ξ‖) + K₂ * B := by
          refine add_le_add ?_ ?_
          · calc ∑ i, |((S₁₁ r)⁻¹ *ᵥ y) i|
                ≤ ∑ i, ∑ j, |(S₁₁ r)⁻¹ i j| * |y j| := Finset.sum_le_sum fun i _ ↦ by
                  change |∑ j, (S₁₁ r)⁻¹ i j * y j| ≤ _
                  exact (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
              _ ≤ ∑ i, ∑ j, |(S₁₁ r)⁻¹ i j| * (‖a‖ + ‖ξ‖) :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                    mul_le_mul_of_nonneg_left (hy_le j) (abs_nonneg _)
              _ = K₁ * (‖a‖ + ‖ξ‖) := by simp_rw [← Finset.sum_mul, K₁]
          · calc ∑ i, |(((S₁₁ r)⁻¹ * S₁₂ r) *ᵥ x₂) i|
                ≤ ∑ i, ∑ k, |((S₁₁ r)⁻¹ * S₁₂ r) i k| * |x₂ k| := Finset.sum_le_sum fun i _ ↦ by
                  change |∑ k, ((S₁₁ r)⁻¹ * S₁₂ r) i k * x₂ k| ≤ _
                  exact (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])
              _ ≤ ∑ i, ∑ k, |((S₁₁ r)⁻¹ * S₁₂ r) i k| * B :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_left (hx₂_le k) (abs_nonneg _)
              _ = K₂ * B := by simp_rw [← Finset.sum_mul, K₂]
  have hc_le : 1 + K₁ + K₂ ≤ max 1 M :=
    (le_abs_self (cFun r)).trans ((hM r (Set.mem_univ r)).trans (le_max_right 1 M))
  have hblk : (blockLatLen l : ℝ) = (∑ i : Fin (2 * p), |x₁ i|) + B := by
    simp only [blockLatLen, Nat.cast_add, Nat.cast_sum, B, latLen_def]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [x₁, Int.cast_abs]
  rw [hblk]
  have hA : 0 ≤ ‖a‖ + ‖ξ‖ := by positivity
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have h1 : 1 + (∑ i : Fin (2 * p), |x₁ i|) + B ≤
      max 1 M * (1 + (‖a‖ + ‖ξ‖) + B) := by nlinarith
  have h2 : 1 + (‖a‖ + ‖ξ‖) + B ≤ (1 + (‖a‖ + ‖ξ‖)) * (1 + B) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ max 1 M by positivity)
  change 1 + ((∑ i : Fin (2 * p), |x₁ i|) + B) ≤ max 1 M * (1 + ‖a‖ + ‖ξ‖) * (1 + B)
  linarith

/-- Right smooth inner product `bundleRightSmoothInner` on `BundleSpace X p q` with values in
`BundleSmoothTorus hγ`. -/
noncomputable def bundleRightSmoothInner {X : Type} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (f g : BundleSpace X p q) : BundleSmoothTorus hγ where
  coeff k :=
    ⟨fun r ↦ rightInnerCoeff (D r) (f.fiber r) (g.fiber r) (ofFinLat h k),
      by
        set l := ofFinLat h k
        have hv_cont : Continuous fun r : X ↦ (D r).embedT *ᵥ SymplecticFrame.castLat (-l) :=
          continuous_mulVec_const_real (continuous_embedT h hγ hT) _
        have hph : Continuous fun r : X ↦
            ePhase (-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))
              (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))) / 2) := by
          have hdot := continuous_quadForm_real hv_cont (PaperLib.Matrix.blockSymplecticJPos ℝ p q)
          have hexp : (fun r : X ↦
              ePhase (-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))
                (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                  ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))) / 2)) =
              fun r : X ↦ Complex.exp (2 * Real.pi * Complex.I *
                ((-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))
                  (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                    ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))) / 2 : ℝ) : ℂ)) :=
            funext fun _ ↦ ePhase_eq_exp _
          rw [hexp]
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (hdot.neg.div_const 2)))
        have hl2 := continuous_l2Inner_heisenbergOp f g
          (continuous_projReal hv_cont) (continuous_projDualReal hv_cont)
          (fun j ↦ (-l) (Sum.inr j)) (continuous_projDualDisc hv_cont)
        have heq : (fun r : X ↦ rightInnerCoeff (D r) (f.fiber r) (g.fiber r) l) =
            fun r : X ↦ ePhase (-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))
              (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))) / 2) *
              l2Inner (f.fiber r)
                (heisenbergOp (projReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l)))
                  (projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l)))
                  (fun j ↦ (-l) (Sum.inr j))
                  (projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))) (g.fiber r)) :=
          funext fun r ↦ by rw [rightInnerCoeff_def, rightWeyl_def, l2Inner_smul_right]
        rw [heq]; exact hph.mul hl2⟩
  rapid d := by
    obtain ⟨C₁, hC₁, hlat⟩ := exists_unif_blockLatLen_le_embedT hT
    obtain ⟨C₂, hC₂, hbd⟩ := exists_unif_bound_l2Inner_heisenbergOp d f g
    refine ⟨C₁ ^ d * C₂, fun k ↦ ?_⟩
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ d := by positivity
    rw [← le_div_iff₀' hpos]
    refine (ContinuousMap.norm_le _ (div_nonneg (by positivity) hpos.le)).mpr fun r ↦ ?_
    rw [le_div_iff₀' hpos]
    set l := ofFinLat h k
    have hkl : (latLen k : ℝ) = (blockLatLen l : ℝ) := by
      exact_mod_cast (blockLatLen_ofFinLat h k).symm
    rw [hkl]
    change (1 + (blockLatLen l : ℝ)) ^ d * ‖rightInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖ ≤ _
    have hpow : (1 + (blockLatLen l : ℝ)) ^ d ≤
        C₁ ^ d * ((1 + ‖projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖ +
            ‖projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖) ^ d *
          (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) := by
      calc (1 + (blockLatLen l : ℝ)) ^ d
          ≤ (C₁ * (1 + ‖projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖ +
                ‖projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖) *
              (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) (hlat r l) d
        _ = _ := by rw [mul_pow, mul_pow, mul_assoc]
    have hnorm : ‖rightInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖ =
        ‖l2Inner (f.fiber r) (heisenbergOp
          (projReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l)))
          (projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l)))
          (fun j ↦ (-l) (Sum.inr j))
          (projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))) (g.fiber r))‖ := by
      rw [rightInnerCoeff_def, rightWeyl_def, l2Inner_smul_right, norm_mul, norm_ePhase, one_mul]
    have hcast_neg : SymplecticFrame.castLat (-l) = -SymplecticFrame.castLat l :=
      SymplecticFrame.castLat_neg l
    have hneg_r : ‖projReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))‖ =
        ‖projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖ := by
      rw [hcast_neg, Matrix.mulVec_neg, projReal_neg, norm_neg]
    have hneg_dr : ‖projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))‖ =
        ‖projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖ := by
      rw [hcast_neg, Matrix.mulVec_neg, projDualReal_neg, norm_neg]
    have hneg_d : latLen (fun j ↦ (-l) (Sum.inr j)) = latLen (fun j ↦ l (Sum.inr j)) :=
      latLen_neg _
    calc (1 + (blockLatLen l : ℝ)) ^ d * ‖rightInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖
        ≤ C₁ ^ d * ((1 + ‖projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖ +
            ‖projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l)‖) ^ d *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) *
            ‖rightInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = C₁ ^ d * ((1 + ‖projReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))‖ +
            ‖projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))‖) ^ d *
            (1 + (latLen (fun j ↦ (-l) (Sum.inr j)) : ℝ)) ^ d *
            ‖l2Inner (f.fiber r) (heisenbergOp
              (projReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l)))
              (projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat (-l)))
              (fun j ↦ (-l) (Sum.inr j))
              (projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat (-l))) (g.fiber r))‖) := by
          rw [hnorm, hneg_r, hneg_dr, hneg_d]; ring
      _ ≤ C₁ ^ d * C₂ := mul_le_mul_of_nonneg_left (hbd r _ _ _ _) (by positivity)

@[simp] lemma eval_bundleRightSmoothInner {X : Type} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (f g : BundleSpace X p q) (r : X) :
    (bundleRightSmoothInner h hγ hT f g).eval r =
      rightSmoothInner h (D r) (f.fiber r) (g.fiber r) := rfl

/-- Left smooth inner product `bundleLeftSmoothInner` on `BundleSpace X p q` with values in
`BundleSmoothTorus (continuous_γDualFin h hγ)`. -/
noncomputable def bundleLeftSmoothInner {X : Type} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (f g : BundleSpace X p q) : BundleSmoothTorus (continuous_γDualFin h hγ) where
  coeff k :=
    ⟨fun r ↦ leftInnerCoeff (D r) (f.fiber r) (g.fiber r) (ofFinLat h k),
      by
        set l := ofFinLat h k
        have hw_cont : Continuous fun r : X ↦ (D r).embedS *ᵥ SymplecticFrame.castLat (-l) :=
          continuous_mulVec_const_real (continuous_embedS h hγ hT) _
        have hdet_cont : Continuous fun r : X ↦ ((|(D r).T₁₁.det|⁻¹ : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp
            ((continuous_abs.comp hT.matrix_det).inv₀ fun r ↦ abs_ne_zero.mpr (D r).det_ne_zero)
        have hph : Continuous fun r : X ↦
            ePhase (-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))
              (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))) / 2) := by
          have hdot := continuous_quadForm_real hw_cont (PaperLib.Matrix.blockSymplecticJPos ℝ p q)
          have hexp : (fun r : X ↦
              ePhase (-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))
                (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                  ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))) / 2)) =
              fun r : X ↦ Complex.exp (2 * Real.pi * Complex.I *
                ((-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))
                  (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                    ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))) / 2 : ℝ) : ℂ)) :=
            funext fun _ ↦ ePhase_eq_exp _
          rw [hexp]
          exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (hdot.neg.div_const 2)))
        have hl2 := continuous_l2Inner_heisenbergOp g f
          (continuous_projReal hw_cont).neg (continuous_projDualReal hw_cont).neg
          (fun j ↦ -(-l) (Sum.inr j)) (continuous_projDualDisc hw_cont).neg
        have heq : (fun r : X ↦ leftInnerCoeff (D r) (f.fiber r) (g.fiber r) l) =
            fun r : X ↦ ((|(D r).T₁₁.det|⁻¹ : ℝ) : ℂ) *
              (ePhase (-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))
                (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                  ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))) / 2) *
              l2Inner (g.fiber r)
                (heisenbergOp (-projReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l)))
                  (-projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l)))
                  (fun j ↦ -(-l) (Sum.inr j))
                  (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))) (f.fiber r))) :=
          funext fun r ↦ by
            rw [leftInnerCoeff_def, leftWeyl_def, l2Inner_smul_right, Complex.real_smul]
        rw [heq]; exact hdet_cont.mul (hph.mul hl2)⟩
  rapid d := by
    obtain ⟨C₁, hC₁, hlat⟩ := exists_unif_blockLatLen_le_embedS h hγ hT
    obtain ⟨C₂, hC₂, hbd⟩ := exists_unif_bound_l2Inner_heisenbergOp d g f
    have hdet_inv : Continuous fun r : X ↦ |(D r).T₁₁.det|⁻¹ :=
      (continuous_abs.comp hT.matrix_det).inv₀ fun r ↦ abs_ne_zero.mpr (D r).det_ne_zero
    obtain ⟨Md, hMd⟩ := isCompact_univ.exists_bound_of_continuousOn hdet_inv.continuousOn
    refine ⟨max 0 Md * (C₁ ^ d * C₂), fun k ↦ ?_⟩
    have hpos : (0 : ℝ) < (1 + (latLen k : ℝ)) ^ d := by positivity
    rw [← le_div_iff₀' hpos]
    refine (ContinuousMap.norm_le _ (div_nonneg (by positivity) hpos.le)).mpr fun r ↦ ?_
    rw [le_div_iff₀' hpos]
    set l := ofFinLat h k
    have hkl : (latLen k : ℝ) = (blockLatLen l : ℝ) := by
      exact_mod_cast (blockLatLen_ofFinLat h k).symm
    rw [hkl]
    change (1 + (blockLatLen l : ℝ)) ^ d * ‖leftInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖ ≤ _
    have hpow : (1 + (blockLatLen l : ℝ)) ^ d ≤
        C₁ ^ d * ((1 + ‖projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖ +
            ‖projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖) ^ d *
          (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) := by
      calc (1 + (blockLatLen l : ℝ)) ^ d
          ≤ (C₁ * (1 + ‖projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖ +
                ‖projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖) *
              (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) (hlat r l) d
        _ = _ := by rw [mul_pow, mul_pow, mul_assoc]
    have hnorm : ‖leftInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖ =
        |(D r).T₁₁.det|⁻¹ *
          ‖l2Inner (g.fiber r) (heisenbergOp
            (-projReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l)))
            (-projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l)))
            (fun j ↦ -(-l) (Sum.inr j))
            (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))) (f.fiber r))‖ := by
      rw [leftInnerCoeff_def, leftWeyl_def, norm_smul, Real.norm_of_nonneg (by positivity),
        l2Inner_smul_right, norm_mul, norm_ePhase, one_mul]
    have hcast_neg : SymplecticFrame.castLat (-l) = -SymplecticFrame.castLat l :=
      SymplecticFrame.castLat_neg l
    have hneg_r : ‖-projReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))‖ =
        ‖projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖ := by
      rw [hcast_neg, Matrix.mulVec_neg, projReal_neg, neg_neg]
    have hneg_dr : ‖-projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))‖ =
        ‖projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖ := by
      rw [hcast_neg, Matrix.mulVec_neg, projDualReal_neg, neg_neg]
    have hneg_d : latLen (fun j ↦ -(-l) (Sum.inr j)) = latLen (fun j ↦ l (Sum.inr j)) := by
      congr 1; ext j; simp
    have hdet_le : |(D r).T₁₁.det|⁻¹ ≤ max 0 Md :=
      (le_abs_self _).trans ((hMd r (Set.mem_univ r)).trans (le_max_right 0 Md))
    calc (1 + (blockLatLen l : ℝ)) ^ d * ‖leftInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖
        ≤ C₁ ^ d * ((1 + ‖projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖ +
            ‖projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l)‖) ^ d *
            (1 + (latLen (fun j ↦ l (Sum.inr j)) : ℝ)) ^ d) *
            ‖leftInnerCoeff (D r) (f.fiber r) (g.fiber r) l‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = |(D r).T₁₁.det|⁻¹ * (C₁ ^ d *
            ((1 + ‖-projReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))‖ +
              ‖-projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))‖) ^ d *
            (1 + (latLen (fun j ↦ -(-l) (Sum.inr j)) : ℝ)) ^ d *
            ‖l2Inner (g.fiber r) (heisenbergOp
              (-projReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l)))
              (-projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat (-l)))
              (fun j ↦ -(-l) (Sum.inr j))
              (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat (-l))) (f.fiber r))‖)) := by
          rw [hnorm, hneg_r, hneg_dr, hneg_d]; ring
      _ ≤ max 0 Md * (C₁ ^ d * C₂) :=
          mul_le_mul hdet_le (mul_le_mul_of_nonneg_left (hbd r _ _ _ _) (by positivity))
            (by positivity) (by positivity)

@[simp] lemma eval_bundleLeftSmoothInner {X : Type} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (f g : BundleSpace X p q) (r : X) :
    (bundleLeftSmoothInner h hγ hT f g).eval r =
      leftSmoothInner h (D r) (f.fiber r) (g.fiber r) := rfl

end BundleInnerProducts

/-! ### Section 2: Bundle Smooth Actions and Algebraic Laws -/

section BundleActions

/-- Uniform seminorm bound for a `Space p q` given by a pointwise rapidly convergent lattice sum
`F.eval x m = ∑' l, c l * (φ l).eval x m`. -/
private lemma seminorm_le_of_tsum_eval {p q n : ℕ} {c : (Fin n → ℤ) → ℂ}
    {φ : (Fin n → ℤ) → Space p q} {F : Space p q}
    (hF : ∀ (x : RealSpace p) (m : DiscSpace q), F.eval x m = ∑' l, c l * (φ l).eval x m)
    {d a₀ b₀ w : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hc : ∀ d' : ℕ, Summable fun l : Fin n → ℤ ↦ (1 + (latLen l : ℝ)) ^ d' * ‖c l‖)
    (hφ : ∀ (l : Fin n → ℤ) (m : DiscSpace q),
      (1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a₀ b₀ ((φ l).slice m) ≤
        K * (1 + (latLen l : ℝ)) ^ w)
    (hφ0 : ∀ (b' : ℕ), ∃ (w' : ℕ) (K' : ℝ), 0 ≤ K' ∧ ∀ (l : Fin n → ℤ) (m : DiscSpace q),
      SchwartzMap.seminorm ℝ 0 b' ((φ l).slice m) ≤ K' * (1 + (latLen l : ℝ)) ^ w')
    (m : DiscSpace q) :
    (1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a₀ b₀ (F.slice m) ≤
      K * ∑' l : Fin n → ℤ, (1 + (latLen l : ℝ)) ^ w * ‖c l‖ := by
  have hderiv_smul : ∀ (b' : ℕ) (l : Fin n → ℤ) (x : RealSpace p),
      iteratedFDeriv ℝ b' (fun y ↦ c l * (φ l).slice m y) x =
        c l • iteratedFDeriv ℝ b' (⇑((φ l).slice m)) x := fun b' l x ↦ by
    change iteratedFDeriv ℝ b' (c l • ⇑((φ l).slice m)) x = _
    exact iteratedFDeriv_const_smul_apply (R := ℂ)
      ((((φ l).slice m).smooth ⊤).of_le (by simp)).contDiffAt
  have hderiv_bd : ∀ b' : ℕ, ∃ v : (Fin n → ℤ) → ℝ, Summable v ∧
      ∀ (l : Fin n → ℤ) (x : RealSpace p),
        ‖iteratedFDeriv ℝ b' (fun y ↦ c l * (φ l).slice m y) x‖ ≤ v l := fun b' ↦ by
    obtain ⟨w', K', hK', hbd'⟩ := hφ0 b'
    refine ⟨fun l ↦ K' * ((1 + (latLen l : ℝ)) ^ w' * ‖c l‖), (hc w').mul_left K', fun l x ↦ ?_⟩
    rw [hderiv_smul b' l x, norm_smul]
    have h1 : ‖iteratedFDeriv ℝ b' (⇑((φ l).slice m)) x‖ ≤
        SchwartzMap.seminorm ℝ 0 b' ((φ l).slice m) := by
      simpa using SchwartzMap.le_seminorm ℝ 0 b' ((φ l).slice m) x
    calc ‖c l‖ * ‖iteratedFDeriv ℝ b' (⇑((φ l).slice m)) x‖
        ≤ ‖c l‖ * (K' * (1 + (latLen l : ℝ)) ^ w') :=
          mul_le_mul_of_nonneg_left (h1.trans (hbd' l m)) (norm_nonneg _)
      _ = K' * ((1 + (latLen l : ℝ)) ^ w' * ‖c l‖) := by ring
  choose v hv_sum hv_bd using hderiv_bd
  have hFun : (⇑(F.slice m) : RealSpace p → ℂ) =
      fun x ↦ ∑' l : Fin n → ℤ, c l * (φ l).slice m x :=
    funext fun x ↦ hF x m
  have hpos : (0 : ℝ) < (1 + (latLen m : ℝ)) ^ d := by positivity
  set W : ℝ := ∑' l : Fin n → ℤ, (1 + (latLen l : ℝ)) ^ w * ‖c l‖
  have hW : 0 ≤ W := tsum_nonneg fun _ ↦ by positivity
  have hsem : SchwartzMap.seminorm ℝ a₀ b₀ (F.slice m) ≤ K * W / (1 + (latLen m : ℝ)) ^ d := by
    refine SchwartzMap.seminorm_le_bound ℝ a₀ b₀ (F.slice m) (by positivity) fun x ↦ ?_
    rw [le_div_iff₀ hpos, mul_comm, hFun]
    rw [iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞))
      (f := fun (l : Fin n → ℤ) y ↦ c l * (φ l).slice m y) (v := v)
      (fun l ↦ (((φ l).slice m).smooth ⊤).const_smul (c l))
      (fun b' _ ↦ hv_sum b') (fun b' l y _ ↦ hv_bd b' l y) le_top x]
    have hsumm : Summable fun l : Fin n → ℤ ↦
        ‖iteratedFDeriv ℝ b₀ (fun y ↦ c l * (φ l).slice m y) x‖ :=
      (hv_sum b₀).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ hv_bd b₀ l x)
    have hpt : ∀ l : Fin n → ℤ,
        (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a₀ *
          ‖iteratedFDeriv ℝ b₀ (fun y ↦ c l * (φ l).slice m y) x‖) ≤
        K * ((1 + (latLen l : ℝ)) ^ w * ‖c l‖) := fun l ↦ by
      rw [hderiv_smul b₀ l x, norm_smul]
      calc (1 + (latLen m : ℝ)) ^ d *
            (‖x‖ ^ a₀ * (‖c l‖ * ‖iteratedFDeriv ℝ b₀ (⇑((φ l).slice m)) x‖))
          = ‖c l‖ * ((1 + (latLen m : ℝ)) ^ d *
              (‖x‖ ^ a₀ * ‖iteratedFDeriv ℝ b₀ (⇑((φ l).slice m)) x‖)) := by ring
        _ ≤ ‖c l‖ * ((1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a₀ b₀ ((φ l).slice m)) := by
            gcongr; exact SchwartzMap.le_seminorm ℝ a₀ b₀ ((φ l).slice m) x
        _ ≤ ‖c l‖ * (K * (1 + (latLen l : ℝ)) ^ w) :=
            mul_le_mul_of_nonneg_left (hφ l m) (norm_nonneg _)
        _ = K * ((1 + (latLen l : ℝ)) ^ w * ‖c l‖) := by ring
    calc (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a₀ *
            ‖∑' l : Fin n → ℤ, iteratedFDeriv ℝ b₀ (fun y ↦ c l * (φ l).slice m y) x‖)
        ≤ (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a₀ *
            ∑' l : Fin n → ℤ, ‖iteratedFDeriv ℝ b₀ (fun y ↦ c l * (φ l).slice m y) x‖) := by
          gcongr; exact norm_tsum_le_tsum_norm hsumm
      _ = ∑' l : Fin n → ℤ, (1 + (latLen m : ℝ)) ^ d * (‖x‖ ^ a₀ *
            ‖iteratedFDeriv ℝ b₀ (fun y ↦ c l * (φ l).slice m y) x‖) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
      _ ≤ ∑' l : Fin n → ℤ, K * ((1 + (latLen l : ℝ)) ^ w * ‖c l‖) :=
          ((hsumm.mul_left (‖x‖ ^ a₀)).mul_left ((1 + (latLen m : ℝ)) ^ d)).tsum_le_tsum hpt
            ((hc w).mul_left K)
      _ = K * W := tsum_mul_left
  calc (1 + (latLen m : ℝ)) ^ d * SchwartzMap.seminorm ℝ a₀ b₀ (F.slice m)
      ≤ (1 + (latLen m : ℝ)) ^ d * (K * W / (1 + (latLen m : ℝ)) ^ d) :=
        mul_le_mul_of_nonneg_left hsem hpos.le
    _ = K * W := mul_div_cancel₀ _ hpos.ne'

/-- Uniform polynomial seminorm growth of `rightWeyl` and `leftWeyl` over compact `X`. -/
private lemma unif_weyl_seminorm_poly_growth {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q n : ℕ} (h : 2 * p + q = n)
    (E : X → Matrix (Fin (2 * p) ⊕ Fin q ⊕ Fin q) (Fin (2 * p) ⊕ Fin q) ℝ)
    (hE : Continuous E)
    (weylOp : X → (Fin (2 * p) ⊕ Fin q → ℤ) → Space p q → Space p q)
    (hweyl_sem : ∀ (r : X) (l' : Fin (2 * p) ⊕ Fin q → ℤ) (g : Space p q) (a₀ b₀ : ℕ)
      (m : DiscSpace q),
      ∃ sgn : ℝ, |sgn| = 1 ∧
        SchwartzMap.seminorm ℝ a₀ b₀ ((weylOp r l' g).slice m) ≤
          SchwartzMap.seminorm ℝ a₀ b₀
            ((heisenbergOp (sgn • projReal (E r *ᵥ SymplecticFrame.castLat l'))
              (sgn • projDualReal (E r *ᵥ SymplecticFrame.castLat l'))
              (fun j ↦ if sgn = 1 then l' (Sum.inr j) else -l' (Sum.inr j))
              (sgn • projDualDisc (E r *ᵥ SymplecticFrame.castLat l')) g).slice m))
    (f : BundleSpace X p q) (d a₀ b₀ : ℕ) :
    ∃ (w : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (r : X) (l : Fin n → ℤ) (m : DiscSpace q),
      (1 + (latLen m : ℝ)) ^ d *
          SchwartzMap.seminorm ℝ a₀ b₀ ((weylOp r (ofFinLat h l) (f.fiber r)).slice m) ≤
        K * (1 + (latLen l : ℝ)) ^ w := by
  obtain ⟨C, hC, hheis⟩ := exists_seminorm_heisenbergOp_bound (p := p) (q := q) a₀ b₀
  let mFun : X → ℝ := fun r ↦ 1 + ∑ i, ∑ c, |E r i c|
  have hm_cont : Continuous mFun :=
    continuous_const.add (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun c _ ↦
        continuous_abs.comp ((continuous_apply c).comp ((continuous_apply i).comp hE)))
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hm_cont.continuousOn
  let MT := max 1 M₀
  choose C_a hCa using fun j : ℕ ↦ f.rapid_unif d a₀ j
  choose C_0 hC0 using fun j : ℕ ↦ f.rapid_unif d 0 j
  let Mf : ℝ := ∑ j ∈ Finset.range (b₀ + 1), (max 0 (C_a j) + max 0 (C_0 j))
  have hMf : 0 ≤ Mf := Finset.sum_nonneg fun _ _ ↦ by positivity
  let Kbase : ℝ := 1 + (p : ℝ) * MT
  refine ⟨d + a₀ + b₀, C * Kbase ^ (a₀ + b₀) * Mf, by positivity, fun r l m ↦ ?_⟩
  set l' := ofFinLat h l
  obtain ⟨sgn, hsgn, hrw⟩ := hweyl_sem r l' (f.fiber r) a₀ b₀ m
  set ml : DiscSpace q := fun j ↦ if sgn = 1 then l' (Sum.inr j) else -l' (Sum.inr j)
  have hml_le : (latLen ml : ℝ) ≤ (latLen l : ℝ) := by
    have h1 : latLen ml = latLen (fun j ↦ l' (Sum.inr j)) := by
      by_cases hs : sgn = 1
      · simp [ml, hs]
      · have : ml = -(fun j ↦ l' (Sum.inr j)) := funext fun j ↦ by simp [ml, hs]
        rw [this, latLen_neg]
    rw [h1]
    have h2 : latLen (fun j ↦ l' (Sum.inr j)) ≤ blockLatLen l' := by
      simp [blockLatLen_def, latLen_def]
    rw [blockLatLen_ofFinLat] at h2
    exact_mod_cast h2
  have htri : (1 + (latLen m : ℝ)) ^ d ≤
      (1 + (latLen (m - ml) : ℝ)) ^ d * (1 + (latLen l : ℝ)) ^ d := by
    have h1 : m = (m - ml) + ml := (sub_add_cancel m ml).symm
    have h2 := one_add_latLen_pow_add_le d (m - ml) ml
    rw [← h1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity))
  have hm_le : mFun r ≤ MT :=
    (le_abs_self _).trans ((hM₀ r (Set.mem_univ r)).trans (le_max_right 1 M₀))
  have hv_coord : ∀ i, |(E r *ᵥ SymplecticFrame.castLat l') i| ≤ MT * (latLen l : ℝ) := fun i ↦ by
    have h1 : |(E r *ᵥ SymplecticFrame.castLat l') i| ≤
        ∑ c, |E r i c| * |SymplecticFrame.castLat l' c| := by
      change |∑ c, E r i c * SymplecticFrame.castLat l' c| ≤ _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by rw [abs_mul])
    have h2 : ∀ c, |SymplecticFrame.castLat l' c| ≤ (latLen l : ℝ) := fun c ↦ by
      have : |SymplecticFrame.castLat l' c| = ((l (blockFinEquiv h c)).natAbs : ℝ) := by
        simp [SymplecticFrame.castLat_apply, l', Int.cast_abs]
      rw [this]; exact Nat.cast_le.mpr (natAbs_le_latLen l (blockFinEquiv h c))
    calc |(E r *ᵥ SymplecticFrame.castLat l') i|
        ≤ ∑ c, |E r i c| * (latLen l : ℝ) :=
          h1.trans (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (h2 c) (abs_nonneg _))
      _ = (∑ c, |E r i c|) * (latLen l : ℝ) := (Finset.sum_mul ..).symm
      _ ≤ mFun r * (latLen l : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hle : ∑ c, |E r i c| ≤ ∑ i', ∑ c, |E r i' c| :=
            Finset.single_le_sum (f := fun i' ↦ ∑ c, |E r i' c|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          simp only [mFun]; linarith
      _ ≤ MT * (latLen l : ℝ) := mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _)
  have hpr_le : 1 + ‖sgn • projReal (E r *ᵥ SymplecticFrame.castLat l')‖ ≤
      Kbase * (1 + (latLen l : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul]
    have h1 : ‖projReal (E r *ᵥ SymplecticFrame.castLat l')‖ ≤ (p : ℝ) * MT * (latLen l : ℝ) := by
      refine (realSpace_norm_le_sum _).trans ?_
      calc ∑ i : Fin p, |projReal (E r *ᵥ SymplecticFrame.castLat l') i|
          ≤ ∑ _i : Fin p, MT * (latLen l : ℝ) := Finset.sum_le_sum fun i _ ↦ hv_coord _
        _ = (p : ℝ) * MT * (latLen l : ℝ) := by simp [mul_assoc]
    have hMT : (0 : ℝ) ≤ MT := by positivity
    have hnn : (0 : ℝ) ≤ (latLen l : ℝ) := Nat.cast_nonneg _
    simp only [Kbase]; nlinarith
  have hpdr_le : 1 + ‖sgn • projDualReal (E r *ᵥ SymplecticFrame.castLat l')‖ ≤
      Kbase * (1 + (latLen l : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul]
    have h1 : ‖projDualReal (E r *ᵥ SymplecticFrame.castLat l')‖ ≤
        (p : ℝ) * MT * (latLen l : ℝ) := by
      refine (realSpace_norm_le_sum _).trans ?_
      calc ∑ i : Fin p, |projDualReal (E r *ᵥ SymplecticFrame.castLat l') i|
          ≤ ∑ _i : Fin p, MT * (latLen l : ℝ) := Finset.sum_le_sum fun i _ ↦ hv_coord _
        _ = (p : ℝ) * MT * (latLen l : ℝ) := by simp [mul_assoc]
    have hMT : (0 : ℝ) ≤ MT := by positivity
    have hnn : (0 : ℝ) ≤ (latLen l : ℝ) := Nat.cast_nonneg _
    simp only [Kbase]; nlinarith
  have hsum_f : (1 + (latLen (m - ml) : ℝ)) ^ d *
      ∑ j ∈ Finset.range (b₀ + 1),
        (SchwartzMap.seminorm ℝ a₀ j ((f.fiber r).slice (m - ml)) +
          SchwartzMap.seminorm ℝ 0 j ((f.fiber r).slice (m - ml))) ≤ Mf := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_add]
    exact add_le_add ((hCa j r (m - ml)).trans (le_max_right 0 _))
      ((hC0 j r (m - ml)).trans (le_max_right 0 _))
  calc (1 + (latLen m : ℝ)) ^ d *
          SchwartzMap.seminorm ℝ a₀ b₀ ((weylOp r l' (f.fiber r)).slice m)
      ≤ (1 + (latLen m : ℝ)) ^ d *
          (C * (1 + ‖sgn • projReal (E r *ᵥ SymplecticFrame.castLat l')‖) ^ a₀ *
            (1 + ‖sgn • projDualReal (E r *ᵥ SymplecticFrame.castLat l')‖) ^ b₀ *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j ((f.fiber r).slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j ((f.fiber r).slice (m - ml)))) :=
        mul_le_mul_of_nonneg_left (hrw.trans (hheis _ _ _ _ _ (f.fiber r))) (by positivity)
    _ ≤ (1 + (latLen (m - ml) : ℝ)) ^ d * (1 + (latLen l : ℝ)) ^ d *
          (C * (Kbase * (1 + (latLen l : ℝ))) ^ a₀ * (Kbase * (1 + (latLen l : ℝ))) ^ b₀ *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j ((f.fiber r).slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j ((f.fiber r).slice (m - ml)))) := by gcongr
    _ = C * Kbase ^ (a₀ + b₀) *
          ((1 + (latLen (m - ml) : ℝ)) ^ d *
            ∑ j ∈ Finset.range (b₀ + 1),
              (SchwartzMap.seminorm ℝ a₀ j ((f.fiber r).slice (m - ml)) +
                SchwartzMap.seminorm ℝ 0 j ((f.fiber r).slice (m - ml)))) *
          (1 + (latLen l : ℝ)) ^ (d + a₀ + b₀) := by
        rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]; ring
    _ ≤ C * Kbase ^ (a₀ + b₀) * Mf * (1 + (latLen l : ℝ)) ^ (d + a₀ + b₀) := by gcongr

/-- Right smooth action `bundleRightSmoothAct` of `BundleSmoothTorus hγ` on `BundleSpace X p q`. -/
noncomputable def bundleRightSmoothAct {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (f : BundleSpace X p q) (a : BundleSmoothTorus hγ) : BundleSpace X p q where
  fiber r := rightSmoothAct h (D r) (f.fiber r) (a.eval r)
  eval_continuous m x := by
    obtain ⟨Cf0, hCf0⟩ := f.rapid_unif 0 0 0
    have hf_bd : ∀ (r : X) (y : RealSpace p) (k : DiscSpace q),
        ‖(f.fiber r).eval y k‖ ≤ max 0 Cf0 := fun r y k ↦ by
      have h1 : ‖(f.fiber r).eval y k‖ ≤ SchwartzMap.seminorm ℝ 0 0 ((f.fiber r).slice k) := by
        change ‖((f.fiber r).slice k) y‖ ≤ _
        simpa [norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 ((f.fiber r).slice k) y
      have h2 := hCf0 r k; simp only [pow_zero, one_mul] at h2
      exact h1.trans (h2.trans (le_max_right 0 Cf0))
    have heq : (fun r : X ↦ (rightSmoothAct h (D r) (f.fiber r) (a.eval r)).eval x m) =
        fun r : X ↦ ∑' l : Fin n → ℤ,
          a.coeff l r * (rightWeyl (D r) (ofFinLat h l) (f.fiber r)).eval x m :=
      funext fun r ↦ rightSmoothAct_eval h (D r) (f.fiber r) (a.eval r) x m
    rw [heq]
    refine continuous_tsum (fun l ↦ (a.coeff l).continuous.mul ?_)
      (a.summable_norm.mul_right (max 0 Cf0)) fun l r ↦ ?_
    · set l' := ofFinLat h l
      have hv_cont : Continuous fun r : X ↦ (D r).embedT *ᵥ SymplecticFrame.castLat l' :=
        continuous_mulVec_const_real (continuous_embedT h hγ hT) _
      have hph1 : Continuous fun r : X ↦
          ePhase (-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat l')
            (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
              ((D r).embedT *ᵥ SymplecticFrame.castLat l')) / 2) := by
        have hdot := continuous_quadForm_real hv_cont (PaperLib.Matrix.blockSymplecticJPos ℝ p q)
        have hexp : (fun r : X ↦ ePhase (-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat l')
            (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
              ((D r).embedT *ᵥ SymplecticFrame.castLat l')) / 2)) =
            fun r : X ↦ Complex.exp (2 * Real.pi * Complex.I *
              ((-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat l')
                (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                  ((D r).embedT *ᵥ SymplecticFrame.castLat l')) / 2 : ℝ) : ℂ)) :=
          funext fun _ ↦ ePhase_eq_exp _
        rw [hexp]
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (hdot.neg.div_const 2)))
      have ha_c := continuous_projReal hv_cont
      have hξ_c := continuous_projDualReal hv_cont
      have hη_c := continuous_projDualDisc hv_cont
      have hph2 : Continuous fun r : X ↦
          ePhase (⟪x, projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
            ∑ j : Fin q, (m j : ℝ) *
              projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat l') j) := by
        have hexp : (fun r : X ↦
            ePhase (⟪x, projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
              ∑ j : Fin q, (m j : ℝ) *
                projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat l') j)) =
            fun r : X ↦ Complex.exp (2 * Real.pi * Complex.I *
              ((⟪x, projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
                ∑ j : Fin q, (m j : ℝ) *
                  projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat l') j : ℝ) : ℂ)) :=
          funext fun _ ↦ ePhase_eq_exp _
        rw [hexp]
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.inner hξ_c).add (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hη_c)))))
      have hval : (fun r : X ↦ (rightWeyl (D r) l' (f.fiber r)).eval x m) =
          fun r : X ↦
            ePhase (-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat l')
              (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                ((D r).embedT *ᵥ SymplecticFrame.castLat l')) / 2) *
              (ePhase (⟪x, projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
                ∑ j : Fin q, (m j : ℝ) *
                  projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat l') j) *
                (f.fiber r).eval (x - projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l'))
                  (m - fun j ↦ l' (Sum.inr j))) :=
        funext fun r ↦ by
          rw [rightWeyl_def]
          change ePhase _ * (heisenbergOp _ _ _ _ (f.fiber r)).eval x m = _
          rw [heisenbergOp_eval]
      rw [hval]
      exact hph1.mul (hph2.mul ((f.joint_continuous_eval _).comp
        (continuous_id.prodMk (continuous_const.sub ha_c))))
    · rw [norm_mul, rightWeyl_def]
      change ‖a.coeff l r‖ * ‖ePhase _ * (heisenbergOp _ _ _ _ (f.fiber r)).eval x m‖ ≤ _
      rw [heisenbergOp_eval, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, one_mul]
      exact mul_le_mul ((a.coeff l).norm_coe_le_norm r) (hf_bd r _ _) (norm_nonneg _)
        (norm_nonneg _)
  rapid_unif d a₀ b₀ := by
    have hsem_rw : ∀ (r : X) (l' : Fin (2 * p) ⊕ Fin q → ℤ) (g : Space p q) (a' b' : ℕ)
        (m : DiscSpace q),
        ∃ sgn : ℝ, |sgn| = 1 ∧
          SchwartzMap.seminorm ℝ a' b' ((rightWeyl (D r) l' g).slice m) ≤
            SchwartzMap.seminorm ℝ a' b'
              ((heisenbergOp (sgn • projReal ((D r).embedT *ᵥ SymplecticFrame.castLat l'))
                (sgn • projDualReal ((D r).embedT *ᵥ SymplecticFrame.castLat l'))
                (fun j ↦ if sgn = 1 then l' (Sum.inr j) else -l' (Sum.inr j))
                (sgn • projDualDisc ((D r).embedT *ᵥ SymplecticFrame.castLat l')) g).slice m) :=
      fun r l' g a' b' m ↦ ⟨1, by norm_num, by
        simpa [rightWeyl_def, norm_ePhase] using seminorm_const_smul_le a' b'
          (ePhase (-dotProduct ((D r).embedT *ᵥ SymplecticFrame.castLat l')
            (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
              ((D r).embedT *ᵥ SymplecticFrame.castLat l')) / 2)) _⟩
    obtain ⟨w, K, hK, hbd⟩ := unif_weyl_seminorm_poly_growth h (fun r ↦ (D r).embedT)
      (continuous_embedT h hγ hT) (fun r ↦ rightWeyl (D r)) hsem_rw f d a₀ b₀
    refine ⟨K * ∑' l : Fin n → ℤ, (1 + (latLen l : ℝ)) ^ w * ‖a.coeff l‖, fun r m ↦ ?_⟩
    have hbd_r := seminorm_le_of_tsum_eval
      (c := (a.eval r).coeff) (φ := fun l ↦ rightWeyl (D r) (ofFinLat h l) (f.fiber r))
      (F := rightSmoothAct h (D r) (f.fiber r) (a.eval r))
      (rightSmoothAct_eval h (D r) (f.fiber r) (a.eval r))
      (d := d) (a₀ := a₀) (b₀ := b₀) (w := w) hK (a.eval r).summable_weight
      (fun l' m' ↦ hbd r l' m')
      (fun b' ↦ by
        obtain ⟨w', K', hK', hbd'⟩ := unif_weyl_seminorm_poly_growth h (fun r ↦ (D r).embedT)
          (continuous_embedT h hγ hT) (fun r ↦ rightWeyl (D r)) hsem_rw f 0 0 b'
        exact ⟨w', K', hK', fun l' m' ↦ by simpa using hbd' r l' m'⟩)
      m
    refine hbd_r.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact ((a.eval r).summable_weight w).tsum_le_tsum
      (fun l ↦ mul_le_mul_of_nonneg_left ((a.coeff l).norm_coe_le_norm r) (by positivity))
      (a.summable_weighted_norm w)

@[simp] lemma fiber_bundleRightSmoothAct {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (f : BundleSpace X p q) (a : BundleSmoothTorus hγ) (r : X) :
    (bundleRightSmoothAct h hγ hT f a).fiber r = rightSmoothAct h (D r) (f.fiber r) (a.eval r) :=
  rfl

/-- Left smooth action `bundleLeftSmoothAct` of `BundleSmoothTorus (continuous_γDualFin h hγ)` on
`BundleSpace X p q`. -/
noncomputable def bundleLeftSmoothAct {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (b : BundleSmoothTorus (continuous_γDualFin h hγ)) (f : BundleSpace X p q) :
    BundleSpace X p q where
  fiber r := leftSmoothAct h (D r) (b.eval r) (f.fiber r)
  eval_continuous m x := by
    obtain ⟨Cf0, hCf0⟩ := f.rapid_unif 0 0 0
    have hf_bd : ∀ (r : X) (y : RealSpace p) (k : DiscSpace q),
        ‖(f.fiber r).eval y k‖ ≤ max 0 Cf0 := fun r y k ↦ by
      have h1 : ‖(f.fiber r).eval y k‖ ≤ SchwartzMap.seminorm ℝ 0 0 ((f.fiber r).slice k) := by
        change ‖((f.fiber r).slice k) y‖ ≤ _
        simpa [norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℝ 0 0 ((f.fiber r).slice k) y
      have h2 := hCf0 r k; simp only [pow_zero, one_mul] at h2
      exact h1.trans (h2.trans (le_max_right 0 Cf0))
    have heq : (fun r : X ↦ (leftSmoothAct h (D r) (b.eval r) (f.fiber r)).eval x m) =
        fun r : X ↦ ∑' l : Fin n → ℤ,
          b.coeff l r * (leftWeyl (D r) (ofFinLat h l) (f.fiber r)).eval x m :=
      funext fun r ↦ leftSmoothAct_eval h (D r) (b.eval r) (f.fiber r) x m
    rw [heq]
    refine continuous_tsum (fun l ↦ (b.coeff l).continuous.mul ?_)
      (b.summable_norm.mul_right (max 0 Cf0)) fun l r ↦ ?_
    · set l' := ofFinLat h l
      have hw_cont : Continuous fun r : X ↦ (D r).embedS *ᵥ SymplecticFrame.castLat l' :=
        continuous_mulVec_const_real (continuous_embedS h hγ hT) _
      have hph1 : Continuous fun r : X ↦
          ePhase (-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat l')
            (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
              ((D r).embedS *ᵥ SymplecticFrame.castLat l')) / 2) := by
        have hdot := continuous_quadForm_real hw_cont (PaperLib.Matrix.blockSymplecticJPos ℝ p q)
        have hexp : (fun r : X ↦ ePhase (-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat l')
            (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
              ((D r).embedS *ᵥ SymplecticFrame.castLat l')) / 2)) =
            fun r : X ↦ Complex.exp (2 * Real.pi * Complex.I *
              ((-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat l')
                (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                  ((D r).embedS *ᵥ SymplecticFrame.castLat l')) / 2 : ℝ) : ℂ)) :=
          funext fun _ ↦ ePhase_eq_exp _
        rw [hexp]
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (hdot.neg.div_const 2)))
      have ha_c := (continuous_projReal hw_cont).neg
      have hξ_c := (continuous_projDualReal hw_cont).neg
      have hη_c := (continuous_projDualDisc hw_cont).neg
      have hph2 : Continuous fun r : X ↦
          ePhase (⟪x, -projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
            ∑ j : Fin q, (m j : ℝ) *
              (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat l')) j) := by
        have hexp : (fun r : X ↦
            ePhase (⟪x, -projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
              ∑ j : Fin q, (m j : ℝ) *
                (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat l')) j)) =
            fun r : X ↦ Complex.exp (2 * Real.pi * Complex.I *
              ((⟪x, -projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
                ∑ j : Fin q, (m j : ℝ) *
                  (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat l')) j : ℝ) : ℂ)) :=
          funext fun _ ↦ ePhase_eq_exp _
        rw [hexp]
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.inner hξ_c).add (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul ((continuous_apply j).comp hη_c)))))
      have hval : (fun r : X ↦ (leftWeyl (D r) l' (f.fiber r)).eval x m) =
          fun r : X ↦
            ePhase (-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat l')
              (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
                ((D r).embedS *ᵥ SymplecticFrame.castLat l')) / 2) *
              (ePhase (⟪x, -projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l')⟫_ℝ +
                ∑ j : Fin q, (m j : ℝ) *
                  (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat l')) j) *
                (f.fiber r).eval (x - (-projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l')))
                  (m - fun j ↦ -l' (Sum.inr j))) :=
        funext fun r ↦ by
          rw [leftWeyl_def]
          change ePhase _ * (heisenbergOp _ _ _ _ (f.fiber r)).eval x m = _
          rw [heisenbergOp_eval]
      rw [hval]
      exact hph1.mul (hph2.mul ((f.joint_continuous_eval _).comp
        (continuous_id.prodMk (continuous_const.sub ha_c))))
    · rw [norm_mul, leftWeyl_def]
      change ‖b.coeff l r‖ * ‖ePhase _ * (heisenbergOp _ _ _ _ (f.fiber r)).eval x m‖ ≤ _
      rw [heisenbergOp_eval, norm_mul, norm_mul, norm_ePhase, norm_ePhase, one_mul, one_mul]
      exact mul_le_mul ((b.coeff l).norm_coe_le_norm r) (hf_bd r _ _) (norm_nonneg _)
        (norm_nonneg _)
  rapid_unif d a₀ b₀ := by
    have hsem_lw : ∀ (r : X) (l' : Fin (2 * p) ⊕ Fin q → ℤ) (g : Space p q) (a' b' : ℕ)
        (m : DiscSpace q),
        ∃ sgn : ℝ, |sgn| = 1 ∧
          SchwartzMap.seminorm ℝ a' b' ((leftWeyl (D r) l' g).slice m) ≤
            SchwartzMap.seminorm ℝ a' b'
              ((heisenbergOp (sgn • projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l'))
                (sgn • projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l'))
                (fun j ↦ if sgn = 1 then l' (Sum.inr j) else -l' (Sum.inr j))
                (sgn • projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat l')) g).slice m) :=
      fun r l' g a' b' m ↦ ⟨-1, by norm_num, by
        rw [leftWeyl_def]
        have hc := seminorm_const_smul_le a' b'
          (ePhase (-dotProduct ((D r).embedS *ᵥ SymplecticFrame.castLat l')
            (PaperLib.Matrix.blockSymplecticJPos ℝ p q *ᵥ
              ((D r).embedS *ᵥ SymplecticFrame.castLat l')) / 2))
          ((heisenbergOp (-projReal ((D r).embedS *ᵥ SymplecticFrame.castLat l'))
            (-projDualReal ((D r).embedS *ᵥ SymplecticFrame.castLat l'))
            (fun j ↦ -l' (Sum.inr j))
            (-projDualDisc ((D r).embedS *ᵥ SymplecticFrame.castLat l')) g).slice m)
        rw [norm_ePhase, one_mul] at hc
        have hif : (fun j ↦ if (-1 : ℝ) = 1 then l' (Sum.inr j) else -l' (Sum.inr j)) =
            fun j ↦ -l' (Sum.inr j) := funext fun j ↦ ite_eq_right (by norm_num)
        rw [neg_one_smul, neg_one_smul, neg_one_smul, hif]
        exact hc⟩
    obtain ⟨w, K, hK, hbd⟩ := unif_weyl_seminorm_poly_growth h (fun r ↦ (D r).embedS)
      (continuous_embedS h hγ hT) (fun r ↦ leftWeyl (D r)) hsem_lw f d a₀ b₀
    refine ⟨K * ∑' l : Fin n → ℤ, (1 + (latLen l : ℝ)) ^ w * ‖b.coeff l‖, fun r m ↦ ?_⟩
    have hbd_r := seminorm_le_of_tsum_eval
      (c := (b.eval r).coeff) (φ := fun l ↦ leftWeyl (D r) (ofFinLat h l) (f.fiber r))
      (F := leftSmoothAct h (D r) (b.eval r) (f.fiber r))
      (leftSmoothAct_eval h (D r) (b.eval r) (f.fiber r))
      (d := d) (a₀ := a₀) (b₀ := b₀) (w := w) hK (b.eval r).summable_weight
      (fun l' m' ↦ hbd r l' m')
      (fun b' ↦ by
        obtain ⟨w', K', hK', hbd'⟩ := unif_weyl_seminorm_poly_growth h (fun r ↦ (D r).embedS)
          (continuous_embedS h hγ hT) (fun r ↦ leftWeyl (D r)) hsem_lw f 0 0 b'
        exact ⟨w', K', hK', fun l' m' ↦ by simpa using hbd' r l' m'⟩)
      m
    refine hbd_r.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact ((b.eval r).summable_weight w).tsum_le_tsum
      (fun l ↦ mul_le_mul_of_nonneg_left ((b.coeff l).norm_coe_le_norm r) (by positivity))
      (b.summable_weighted_norm w)

@[simp] lemma fiber_bundleLeftSmoothAct {X : Type} [TopologicalSpace X] [CompactSpace X]
    {p q n : ℕ} (h : 2 * p + q = n) {D : X → SymplecticFrame p q}
    (hγ : Continuous fun r ↦ (D r).γFin h) (hT : Continuous fun r ↦ (D r).T₁₁)
    (b : BundleSmoothTorus (continuous_γDualFin h hγ)) (f : BundleSpace X p q) (r : X) :
    (bundleLeftSmoothAct h hγ hT b f).fiber r = leftSmoothAct h (D r) (b.eval r) (f.fiber r) :=
  rfl

end BundleActions

end RieffelHeisenberg

end CStarAlgebra
