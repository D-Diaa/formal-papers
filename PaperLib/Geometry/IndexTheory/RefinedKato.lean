/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Carleman
public import PaperLib.Geometry.IndexTheory.DiracBochner

import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Metric Clifford Actions, Twistor Projections, and the Refined Kato Inequality

Formalizes metric Clifford actions, exact and quantitative refined Kato inequalities via twistor
projections, their Riemannian bundle realizations for Dirac operators, and the algebraic
Clifford--Ricci contraction identity for spin curvature.

## Main declarations

* `TauCeti.IsMetricCliffordAction`, `TauCeti.isMetricCliffordAction_iff`,
  `TauCeti.IsMetricCliffordAction.comp_add_comp`, `TauCeti.IsMetricCliffordAction.norm_map`,
  `TauCeti.IsMetricCliffordAction.orthonormal`, `TauCeti.euclideanMetricCliffordAction`,
  `TauCeti.isMetricCliffordAction_euclideanMetricCliffordAction`,
  `TauCeti.not_isMetricCliffordAction_zero`, `TauCeti.not_isMetricCliffordAction_euclidean_zero`.
* `TauCeti.lemma_kato_mul`, `TauCeti.lemma_kato_div`, `TauCeti.lemma_kato`.
* `TauCeti.twistorProj`, `TauCeti.sum_clifford_twistorProj`, `TauCeti.sum_norm_sq_twistorProj`,
  `TauCeti.algebraic_refined_kato_sqrt`, `TauCeti.algebraic_refined_kato_eps`,
  `TauCeti.exists_algebraic_refined_kato_eps`.
* `TauCeti.bundleDirac`, `TauCeti.covNormSq`, `TauCeti.mdifferentiableAt_norm_section`,
  `TauCeti.norm_sq_mgradient_norm_section_mul_norm_sq`, `TauCeti.refined_kato_harmonic`,
  `TauCeti.refined_kato_sqrt`, `TauCeti.exists_refined_kato_sqrt`, `TauCeti.refined_kato_eps`,
  `TauCeti.exists_refined_kato_eps`, `TauCeti.sum_inner_cov_sq_le_sqrt`,
  `TauCeti.sum_inner_cov_sq_le_eps`.
* `TauCeti.spinCurvatureOp`, `TauCeti.ricciEnd`, `TauCeti.inner_ricciEnd`,
  `TauCeti.sum_clifford_spinCurvatureOp`, `TauCeti.sum_clifford_spinCurvatureOp_curvatureTensor`,
  `TauCeti.sum_clifford_spinCurvatureOp_leviCivita`.
-/

public section

noncomputable section

open Bundle FiberBundle
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### 1. Metric Clifford actions and Euclidean hypercube realization -/

section MetricClifford

variable {V W : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
  [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A real linear map `c : V →ₗ[ℝ] (W →ₗ[ℝ] W)` between real inner product spaces is a
**metric Clifford action** if every `c v` is skew-symmetric and satisfies `(c v)² = -‖v‖² • id`. -/
def IsMetricCliffordAction (c : V →ₗ[ℝ] (W →ₗ[ℝ] W)) : Prop :=
  (∀ v : V, (c v).IsSkewSymmetric) ∧ (∀ v : V, (c v).comp (c v) = -(‖v‖ ^ 2) • LinearMap.id)

theorem isMetricCliffordAction_def (c : V →ₗ[ℝ] (W →ₗ[ℝ] W)) :
    IsMetricCliffordAction c = ((∀ v : V, (c v).IsSkewSymmetric) ∧
      (∀ v : V, (c v).comp (c v) = -(‖v‖ ^ 2) • LinearMap.id)) := by rfl

@[simp, grind =]
theorem isMetricCliffordAction_iff (c : V →ₗ[ℝ] (W →ₗ[ℝ] W)) :
    IsMetricCliffordAction c ↔ (∀ v : V, (c v).IsSkewSymmetric) ∧
      (∀ v : V, (c v).comp (c v) = -(‖v‖ ^ 2) • LinearMap.id) := by rfl

variable {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}

/-- Applied quadratic Clifford identity `c v (c v ξ) = -‖v‖² • ξ`. -/
theorem IsMetricCliffordAction.apply_self (hc : IsMetricCliffordAction c) (v : V) (ξ : W) :
    c v (c v ξ) = -(‖v‖ ^ 2) • ξ := by
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (hc.2 v) ξ

/-- Skew-symmetry on the left: `⟪c v ξ, η⟫_ℝ = -⟪ξ, c v η⟫_ℝ`. -/
theorem IsMetricCliffordAction.inner_left (hc : IsMetricCliffordAction c) (v : V) (ξ η : W) :
    ⟪c v ξ, η⟫_ℝ = -⟪ξ, c v η⟫_ℝ := (hc.1 v).inner_left ξ η

/-- Skew-symmetry on the right: `⟪ξ, c v η⟫_ℝ = -⟪c v ξ, η⟫_ℝ`. -/
theorem IsMetricCliffordAction.inner_right (hc : IsMetricCliffordAction c) (v : V) (ξ η : W) :
    ⟪ξ, c v η⟫_ℝ = -⟪c v ξ, η⟫_ℝ := by rw [hc.inner_left v ξ η, neg_neg]

/-- Polarized Clifford anticommutation: `c u (c v ξ) + c v (c u ξ) = -(2 * ⟪u, v⟫_ℝ) • ξ`. -/
theorem IsMetricCliffordAction.apply_add_apply (hc : IsMetricCliffordAction c) (u v : V) (ξ : W) :
    c u (c v ξ) + c v (c u ξ) = -(2 * ⟪u, v⟫_ℝ) • ξ := by
  have hsum := hc.apply_self (u + v) ξ
  simp only [map_add, LinearMap.add_apply, hc.apply_self u ξ, hc.apply_self v ξ,
    norm_add_sq_real, neg_smul, add_smul, neg_add] at hsum
  have hcancel : (-(‖u‖ ^ 2 • ξ) + c v (c u ξ) + (c u (c v ξ) + -(‖v‖ ^ 2 • ξ))) +
      (‖u‖ ^ 2 • ξ + ‖v‖ ^ 2 • ξ) = c u (c v ξ) + c v (c u ξ) := by module
  rw [← hcancel, hsum]; module

/-- Operator Clifford anticommutation: `(c u) ∘ (c v) + (c v) ∘ (c u) = -(2 * ⟪u, v⟫_ℝ) • id`. -/
theorem IsMetricCliffordAction.comp_add_comp (hc : IsMetricCliffordAction c) (u v : V) :
    (c u).comp (c v) + (c v).comp (c u) = -(2 * ⟪u, v⟫_ℝ) • LinearMap.id :=
  LinearMap.ext fun ξ ↦ hc.apply_add_apply u v ξ

/-- Clifford multiplication scales inner products: `⟪c v ξ, c v η⟫_ℝ = ‖v‖ ^ 2 * ⟪ξ, η⟫_ℝ`. -/
theorem IsMetricCliffordAction.inner_map (hc : IsMetricCliffordAction c) (v : V) (ξ η : W) :
    ⟪c v ξ, c v η⟫_ℝ = ‖v‖ ^ 2 * ⟪ξ, η⟫_ℝ := by
  rw [hc.inner_left v ξ (c v η), hc.apply_self v η, real_inner_smul_right, neg_mul, neg_neg]

/-- Squared-norm multiplicativity `‖c v ξ‖ ^ 2 = ‖v‖ ^ 2 * ‖ξ‖ ^ 2`. -/
theorem IsMetricCliffordAction.norm_sq_map (hc : IsMetricCliffordAction c) (v : V) (ξ : W) :
    ‖c v ξ‖ ^ 2 = ‖v‖ ^ 2 * ‖ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hc.inner_map, real_inner_self_eq_norm_sq]

/-- Norm multiplicativity `‖c v ξ‖ = ‖v‖ * ‖ξ‖`. -/
theorem IsMetricCliffordAction.norm_map (hc : IsMetricCliffordAction c) (v : V) (ξ : W) :
    ‖c v ξ‖ = ‖v‖ * ‖ξ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
    (by rw [mul_pow, hc.norm_sq_map])

/-- Polarization of norm multiplicativity: `⟪c u ξ, c v ξ⟫_ℝ = ⟪u, v⟫_ℝ * ‖ξ‖ ^ 2`. -/
theorem IsMetricCliffordAction.inner_map_same (hc : IsMetricCliffordAction c) (u v : V) (ξ : W) :
    ⟪c u ξ, c v ξ⟫_ℝ = ⟪u, v⟫_ℝ * ‖ξ‖ ^ 2 := by
  have h1 := hc.inner_left u ξ (c v ξ)
  have h2 : ⟪c u ξ, c v ξ⟫_ℝ = -⟪ξ, c v (c u ξ)⟫_ℝ := by
    rw [real_inner_comm, hc.inner_left v ξ (c u ξ)]
  have h3 : ⟪ξ, c u (c v ξ) + c v (c u ξ)⟫_ℝ = -(2 * ⟪u, v⟫_ℝ) * ‖ξ‖ ^ 2 := by
    rw [hc.apply_add_apply u v ξ, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [inner_add_right] at h3; linarith

/-- Acting by an orthonormal family on a unit spinor produces an orthonormal family. -/
theorem IsMetricCliffordAction.orthonormal (hc : IsMetricCliffordAction c) {ι : Type*}
    {e : ι → V} (he : Orthonormal ℝ e) {ξ : W} (hξ : ‖ξ‖ = 1) :
    Orthonormal ℝ (fun i ↦ c (e i) ξ) := by
  classical
  rw [orthonormal_iff_ite] at he ⊢; intro i j; rw [hc.inner_map_same, hξ, one_pow, mul_one, he i j]

end MetricClifford

section MetricCliffordWitness

/-- Concrete Euclidean metric Clifford action of `ℝ^n` on `PiLp 2 (fun _ : Fin n → Bool ↦ ℂ)`
(as a real inner product space): `(c_k ψ) x = i * η_k(x) * ψ(flipBit k x)`. -/
def euclideanMetricCliffordAction (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      (PiLp 2 (fun _ : Fin n → Bool ↦ ℂ) →ₗ[ℝ] PiLp 2 (fun _ : Fin n → Bool ↦ ℂ)) :=
  LinearMap.mk₂ ℝ (fun v ψ ↦ WithLp.toLp 2 fun x : Fin n → Bool ↦
      ∑ k : Fin n, (v k : ℂ) * (Complex.I * ((koszulPrefixSign k x : ℝ) : ℂ) * ψ (flipBit k x)))
    (fun _ _ _ ↦ by ext x; simp [Complex.ofReal_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      ext x; simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by ext x; simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      ext x; simp only [PiLp.smul_apply, Complex.real_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem euclideanMetricCliffordAction_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (ψ : PiLp 2 (fun _ : Fin n → Bool ↦ ℂ)) :
    euclideanMetricCliffordAction n v ψ = WithLp.toLp 2 fun x : Fin n → Bool ↦ ∑ k : Fin n,
      (v k : ℂ) * (Complex.I * ((koszulPrefixSign k x : ℝ) : ℂ) * ψ (flipBit k x)) := by rfl

@[simp, grind =]
theorem euclideanMetricCliffordAction_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (ψ : PiLp 2 (fun _ : Fin n → Bool ↦ ℂ)) (x : Fin n → Bool) :
    euclideanMetricCliffordAction n v ψ x = ∑ k : Fin n,
      (v k : ℂ) * (Complex.I * ((koszulPrefixSign k x : ℝ) : ℂ) * ψ (flipBit k x)) := by rfl

/-- Positive `[Nontrivial]` witness: `TauCeti.euclideanMetricCliffordAction n` is a metric
Clifford action on `PiLp 2 (fun _ : Fin n → Bool ↦ ℂ)` for every `n : ℕ`. -/
theorem isMetricCliffordAction_euclideanMetricCliffordAction (n : ℕ) :
    IsMetricCliffordAction (euclideanMetricCliffordAction n) := by
  refine ⟨fun v ↦ LinearMap.isSkewSymmetric_iff.2 fun φ ψ ↦ ?_, fun v ↦ ?_⟩
  · simp only [PiLp.inner_apply, euclideanMetricCliffordAction_apply, sum_inner, inner_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (⟨flipBit k, flipBit k, flipBit_flipBit k, flipBit_flipBit k⟩ :
      (Fin n → Bool) ≃ (Fin n → Bool)) _ _ fun x ↦ ?_
    simp only [Equiv.coe_fn_mk, flipBit_flipBit, koszulPrefixSign_flipBit_of_le (le_refl k),
      Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  · ext ψ x
    simp only [LinearMap.comp_apply, neg_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.id_apply, euclideanMetricCliffordAction_apply, PiLp.neg_apply, PiLp.smul_apply,
      Complex.real_smul, Finset.mul_sum]
    let f (j k : Fin n) : ℂ := -(v j : ℂ) * (v k : ℂ) *
      ((koszulPrefixSign j x * koszulPrefixSign k (flipBit j x) : ℤ) : ℂ) *
      ψ (flipBit k (flipBit j x))
    have hterm (j k : Fin n) : (v j : ℂ) * (Complex.I * ((koszulPrefixSign j x : ℝ) : ℂ) *
        ((v k : ℂ) * (Complex.I * ((koszulPrefixSign k (flipBit j x) : ℝ) : ℂ) *
          ψ (flipBit k (flipBit j x))))) = f j k := by
      calc _ = (v j : ℂ) * (v k : ℂ) * (Complex.I * Complex.I) * ((koszulPrefixSign j x *
            koszulPrefixSign k (flipBit j x) : ℤ) : ℂ) * ψ (flipBit k (flipBit j x)) := by
            push_cast; ring
        _ = f j k := by dsimp only [f]; rw [Complex.I_mul_I]; ring
    simp_rw [hterm]
    have hdiag (j : Fin n) : f j j = -(v j : ℂ) ^ 2 * ψ x := by
      have hs : ((koszulPrefixSign j x * koszulPrefixSign j x : ℤ) : ℂ) = 1 := by
        exact_mod_cast koszulPrefixSign_mul_self j x
      simp only [f, koszulPrefixSign_flipBit_of_le (le_refl j), flipBit_flipBit, hs]; ring
    have hanti {j k : Fin n} (hjk : j ≠ k) : f j k + f k j = 0 := by
      have hc : ((koszulPrefixSign j x * koszulPrefixSign k (flipBit j x) : ℤ) : ℂ) +
          ((koszulPrefixSign k x * koszulPrefixSign j (flipBit k x) : ℤ) : ℂ) = 0 := by
        exact_mod_cast koszulPrefixSign_anticomm hjk x
      simp only [f, flipBit_comm hjk.symm x]
      linear_combination -(v j : ℂ) * (v k : ℂ) * ψ (flipBit j (flipBit k x)) * hc
    have hdouble : (∑ j : Fin n, ∑ k : Fin n, f j k) + (∑ j : Fin n, ∑ k : Fin n, f j k) =
        (∑ j : Fin n, -(v j : ℂ) ^ 2 * ψ x) + (∑ j : Fin n, -(v j : ℂ) ^ 2 * ψ x) := by
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_zero fun k hk ↦
        hanti (Finset.ne_of_mem_erase hk).symm, add_zero, hdiag j]
    have h2 : (2 : ℂ) * ((∑ j : Fin n, ∑ k : Fin n, f j k) -
        ∑ j : Fin n, -(v j : ℂ) ^ 2 * ψ x) = 0 := by linear_combination hdouble
    have hnorm : ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin n, (v j : ℂ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by norm_cast; rw [Real.norm_eq_abs, sq_abs]
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero), hnorm, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negative witness: on nontrivial inner product spaces, `0` is not a metric Clifford action. -/
theorem not_isMetricCliffordAction_zero {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Nontrivial W] :
    ¬ IsMetricCliffordAction (0 : V →ₗ[ℝ] (W →ₗ[ℝ] W)) := by
  intro hc; obtain ⟨v, hv⟩ := exists_ne (0 : V); obtain ⟨ξ, hξ⟩ := exists_ne (0 : W)
  have h := hc.apply_self v ξ; simp only [LinearMap.zero_apply] at h
  exact hξ ((smul_eq_zero.1 h.symm).resolve_left
    (neg_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))))

/-- Concrete negative witness on `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
theorem not_isMetricCliffordAction_euclidean_zero {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsMetricCliffordAction (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      (PiLp 2 (fun _ : Fin n → Bool ↦ ℂ) →ₗ[ℝ] PiLp 2 (fun _ : Fin n → Bool ↦ ℂ))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  have : Nontrivial (PiLp 2 (fun _ : Fin n → Bool ↦ ℂ)) := inferInstance
  exact not_isMetricCliffordAction_zero

end MetricCliffordWitness

/-! ### 2. Exact algebraic Kato inequality -/

section AlgebraicKato

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma sum_inner_sq_scale {ι : Type*} [Fintype ι] (f : W → ι → ℝ)
    (hf : ∀ (r : ℝ) (u : W) (i : ι), f (r • u) i = r * f u i) {ξ : W} (hξ : 0 < ‖ξ‖) :
    ∑ i : ι, f ξ i ^ 2 = (∑ i : ι, f (‖ξ‖⁻¹ • ξ) i ^ 2) * ‖ξ‖ ^ 2 := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [show ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) by rw [smul_smul, mul_inv_cancel₀ hξ.ne', one_smul]]
  rw [hf, mul_pow, mul_comm]

/-- **Exact algebraic Kato inequality (division-free form).** For `∑ i, c (e i) (s i) = 0`,
`n * ∑ i, ⟪s i, ξ⟫_ℝ ^ 2 ≤ (n - 1) * (∑ i, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2`. -/
theorem lemma_kato_mul {n : ℕ} {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)} (hc : IsMetricCliffordAction c)
    (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W)
    (hs : ∑ i : Fin n, c (e i) (s i) = 0) (ξ : W) :
    (n : ℝ) * ∑ i : Fin n, ⟪s i, ξ⟫_ℝ ^ 2 ≤
      ((n : ℝ) - 1) * (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξpos
  · have hz (i : Fin n) : ⟪s i, ξ⟫_ℝ = 0 := by
      simpa [← hξ0] using abs_real_inner_le_norm (s i) ξ
    simp [← hξ0, hz]
  let u : W := ‖ξ‖⁻¹ • ξ
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hξpos, inv_mul_cancel₀ hξpos.ne']
  let uVec (i : Fin n) : W := c (e i) u; let w (i : Fin n) : W := c (e i) (s i)
  have hu_orth : Orthonormal ℝ uVec := hc.orthonormal e.orthonormal hu
  have hw_in (i : Fin n) : ⟪w i, uVec i⟫_ℝ = ⟪s i, u⟫_ℝ := by
    rw [hc.inner_map, e.orthonormal.1 i, one_pow, one_mul]
  have hstep (i : Fin n) : ⟪s i, u⟫_ℝ ^ 2 ≤
      ((n : ℝ) - 1) * ((∑ j : Fin n, ⟪w j, uVec i⟫_ℝ ^ 2) - ⟪s i, u⟫_ℝ ^ 2) := by
    have hwi : w i = -∑ j ∈ Finset.univ.erase i, w j :=
      eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)).trans hs)
    have hin : ⟪s i, u⟫_ℝ = -∑ j ∈ Finset.univ.erase i, ⟪w j, uVec i⟫_ℝ := by
      rw [← hw_in i, hwi, inner_neg_left, sum_inner]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i) (fun _ ↦ (1 : ℝ))
      (fun j ↦ ⟪w j, uVec i⟫_ℝ)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hn, Nat.cast_one] at hcs
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ ⟪w j, uVec i⟫_ℝ ^ 2) (Finset.mem_univ i)
    rw [hw_in i] at hadd; conv_lhs => rw [hin, neg_sq]
    exact le_trans hcs (by rw [← hadd]; ring_nf; rfl)
  have hsum_step : ∑ i : Fin n, ⟪s i, u⟫_ℝ ^ 2 ≤ ((n : ℝ) - 1) *
      ((∑ j : Fin n, ∑ i : Fin n, ⟪w j, uVec i⟫_ℝ ^ 2) - ∑ i : Fin n, ⟪s i, u⟫_ℝ ^ 2) :=
    le_trans (Finset.sum_le_sum fun i _ ↦ hstep i)
      (by rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm])
  have hbessel (j : Fin n) : ∑ i : Fin n, ⟪w j, uVec i⟫_ℝ ^ 2 ≤ ‖s j‖ ^ 2 := by
    have hwn : ‖w j‖ ^ 2 = ‖s j‖ ^ 2 := by rw [hc.norm_sq_map, e.orthonormal.1 j, one_pow, one_mul]
    rw [← hwn]; exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_comm, Real.norm_eq_abs, sq_abs])) (hu_orth.sum_inner_products_le (w j))
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn; linarith
  have hu_bd : (n : ℝ) * ∑ i : Fin n, ⟪s i, u⟫_ℝ ^ 2 ≤ ((n : ℝ) - 1) * ∑ i : Fin n, ‖s i‖ ^ 2 := by
    have hsum_b := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hbessel j; nlinarith
  rw [sum_inner_sq_scale (fun z i ↦ ⟪s i, z⟫_ℝ) (fun _ _ _ ↦ real_inner_smul_right _ _ _) hξpos,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu_bd (sq_nonneg ‖ξ‖)

/-- **Exact algebraic Kato inequality (division form).** For `1 ≤ n` and arbitrary `ξ : W`,
`∑ i, ⟪s i, ξ⟫_ℝ ^ 2 ≤ ((n - 1) / n) * (∑ i, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2`. -/
theorem lemma_kato_div {n : ℕ} (hn : 1 ≤ n) {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W)
    (hs : ∑ i : Fin n, c (e i) (s i) = 0) (ξ : W) :
    ∑ i : Fin n, ⟪s i, ξ⟫_ℝ ^ 2 ≤
      (((n : ℝ) - 1) / (n : ℝ)) * (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2 := by
  have hmul := lemma_kato_mul hc e s hs ξ
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 hn)]; linarith

/-- **Exact algebraic Kato inequality (unit-spinor form).** For `1 ≤ n` and `‖ξ‖ = 1`,
`∑ i, ⟪s i, ξ⟫_ℝ ^ 2 ≤ ((n - 1) / n) * ∑ i, ‖s i‖ ^ 2`. -/
theorem lemma_kato {n : ℕ} (hn : 1 ≤ n) {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W)
    (hs : ∑ i : Fin n, c (e i) (s i) = 0) {ξ : W} (hξ : ‖ξ‖ = 1) :
    ∑ i : Fin n, ⟪s i, ξ⟫_ℝ ^ 2 ≤ (((n : ℝ) - 1) / (n : ℝ)) * ∑ i : Fin n, ‖s i‖ ^ 2 := by
  simpa only [hξ, one_pow, mul_one] using lemma_kato_div hn hc e s hs ξ

end AlgebraicKato

/-! ### 3. Twistor projection and quantitative algebraic refined Kato inequalities -/

section TwistorProjection

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The **twistor projection** `twistorProj c e s i = s i + (1 / n) • c (e i) (∑ j, c (e j) (s j))`
onto the algebraic Dirac kernel. -/
def twistorProj {n : ℕ} (c : V →ₗ[ℝ] (W →ₗ[ℝ] W)) (e : OrthonormalBasis (Fin n) ℝ V)
    (s : Fin n → W) (i : Fin n) : W :=
  s i + (1 / (n : ℝ)) • c (e i) (∑ j : Fin n, c (e j) (s j))

theorem twistorProj_def {n : ℕ} (c : V →ₗ[ℝ] (W →ₗ[ℝ] W)) (e : OrthonormalBasis (Fin n) ℝ V)
    (s : Fin n → W) (i : Fin n) :
    twistorProj c e s i = s i + (1 / (n : ℝ)) • c (e i) (∑ j : Fin n, c (e j) (s j)) := by rfl

/-- The twistor projection `twistorProj c e s` lies in the algebraic Dirac kernel when `1 ≤ n`. -/
theorem sum_clifford_twistorProj {n : ℕ} (hn : 1 ≤ n) {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W) :
    ∑ i : Fin n, c (e i) (twistorProj c e s i) = 0 := by
  set η : W := ∑ j : Fin n, c (e j) (s j)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
  have hterm (i : Fin n) : c (e i) (twistorProj c e s i) = c (e i) (s i) - (1 / (n : ℝ)) • η := by
    rw [twistorProj_def, map_add, map_smul, hc.apply_self, e.orthonormal.1 i, one_pow,
      neg_one_smul, smul_neg, sub_eq_add_neg]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hn_ne, one_smul]
  exact sub_self η

/-- Pythagorean identity for the twistor projection:
`∑ i, ‖twistorProj c e s i‖ ^ 2 = (∑ i, ‖s i‖ ^ 2) - (1 / n) * ‖∑ j, c (e j) (s j)‖ ^ 2`. -/
theorem sum_norm_sq_twistorProj {n : ℕ} (hn : 1 ≤ n) {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W) :
    ∑ i : Fin n, ‖twistorProj c e s i‖ ^ 2 =
      (∑ i : Fin n, ‖s i‖ ^ 2) - (1 / (n : ℝ)) * ‖∑ j : Fin n, c (e j) (s j)‖ ^ 2 := by
  set η : W := ∑ j : Fin n, c (e j) (s j)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
  have hterm (i : Fin n) : ‖twistorProj c e s i‖ ^ 2 =
      ‖s i‖ ^ 2 - (2 / (n : ℝ)) * ⟪c (e i) (s i), η⟫_ℝ + (1 / (n : ℝ) ^ 2) * ‖η‖ ^ 2 := by
    rw [twistorProj_def, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)), mul_pow, hc.norm_sq_map,
      e.orthonormal.1 i, one_pow, one_mul, real_inner_smul_right, hc.inner_right (e i) (s i) η]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [real_inner_self_eq_norm_sq η]; field_simp [hn_ne]; ring

private lemma sum_inner_clifford_sq_le {n : ℕ} {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V) (η ξ : W) :
    ∑ i : Fin n, ⟪η, c (e i) ξ⟫_ℝ ^ 2 ≤ ‖η‖ ^ 2 * ‖ξ‖ ^ 2 := by
  rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξpos
  · have hz (i : Fin n) : ⟪η, c (e i) ξ⟫_ℝ = 0 := by
      simpa [hc.norm_map, ← hξ0] using abs_real_inner_le_norm η (c (e i) ξ)
    simp [← hξ0, hz]
  have hu : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hξpos, inv_mul_cancel₀ hξpos.ne']
  have hsum : ∑ i : Fin n, ⟪η, c (e i) (‖ξ‖⁻¹ • ξ)⟫_ℝ ^ 2 ≤ ‖η‖ ^ 2 :=
    le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_comm, Real.norm_eq_abs, sq_abs]))
      ((hc.orthonormal e.orthonormal hu).sum_inner_products_le η)
  rw [sum_inner_sq_scale (fun z i ↦ ⟪η, c (e i) z⟫_ℝ)
    (fun _ _ _ ↦ by rw [map_smul, real_inner_smul_right]) hξpos]
  exact mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖ξ‖)

private lemma inner_eq_twistorProj_add {n : ℕ} {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V)
    (s : Fin n → W) (ξ : W) (i : Fin n) :
    ⟪s i, ξ⟫_ℝ =
      ⟪twistorProj c e s i, ξ⟫_ℝ + (1 / (n : ℝ)) * ⟪∑ j : Fin n, c (e j) (s j), c (e i) ξ⟫_ℝ := by
  rw [twistorProj_def, inner_add_left, real_inner_smul_left, hc.inner_left (e i)]; ring

private lemma sum_inner_twistorProj_sq_le {n : ℕ} (hn : 1 ≤ n) {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W) (ξ : W) :
    ∑ i : Fin n, ⟪twistorProj c e s i, ξ⟫_ℝ ^ 2 ≤
      (((n : ℝ) - 1) / (n : ℝ)) * (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hcoeff : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) :=
    div_nonneg (by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn; linarith) hn_pos.le
  have hsT : ∑ i : Fin n, ‖twistorProj c e s i‖ ^ 2 ≤ ∑ i : Fin n, ‖s i‖ ^ 2 := by
    rw [sum_norm_sq_twistorProj hn hc e s]
    linarith [(by positivity : 0 ≤ (1 / (n : ℝ)) * ‖∑ j : Fin n, c (e j) (s j)‖ ^ 2)]
  exact le_trans (lemma_kato_div hn hc e _ (sum_clifford_twistorProj hn hc e s) ξ)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsT hcoeff) (sq_nonneg ‖ξ‖))

/-- **Quantitative algebraic refined Kato inequality (explicit square-root form).** -/
theorem algebraic_refined_kato_sqrt {n : ℕ} (hn : 1 ≤ n) {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W) (ξ : W) :
    ∑ i : Fin n, ⟪s i, ξ⟫_ℝ ^ 2 ≤
      ((((n : ℝ) - 1) / (n : ℝ)) * (∑ i : Fin n, ‖s i‖ ^ 2) +
        (2 / (n : ℝ)) * ‖∑ j : Fin n, c (e j) (s j)‖ ^ 2 +
        (2 / (n : ℝ)) * ‖∑ j : Fin n, c (e j) (s j)‖ * Real.sqrt (∑ i : Fin n, ‖s i‖ ^ 2)) *
        ‖ξ‖ ^ 2 := by
  set η : W := ∑ j : Fin n, c (e j) (s j); set sT : Fin n → W := twistorProj c e s
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hS : 0 ≤ ∑ i : Fin n, ‖s i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hkato := sum_inner_twistorProj_sq_le hn hc e s ξ
  have hkato_le : ∑ i : Fin n, ⟪sT i, ξ⟫_ℝ ^ 2 ≤ (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2 := by
    have hfrac : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
    have := mul_le_mul_of_nonneg_right hfrac hS; nlinarith [sq_nonneg ‖ξ‖]
  have hbessel := sum_inner_clifford_sq_le hc e η ξ
  have hcross : ∑ i : Fin n, ⟪sT i, ξ⟫_ℝ * ⟪η, c (e i) ξ⟫_ℝ ≤
      ‖η‖ * Real.sqrt (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2 := by
    have hprod : (∑ i : Fin n, ⟪sT i, ξ⟫_ℝ ^ 2) * (∑ i : Fin n, ⟪η, c (e i) ξ⟫_ℝ ^ 2) ≤
        (‖η‖ * Real.sqrt (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2) ^ 2 :=
      le_trans (mul_le_mul hkato_le hbessel (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)) (by rw [mul_pow, mul_pow, Real.sq_sqrt hS]; ring_nf; rfl)
    nlinarith [le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ⟪sT i, ξ⟫_ℝ)
      (fun i ↦ ⟪η, c (e i) ξ⟫_ℝ)) hprod,
      (by positivity : 0 ≤ ‖η‖ * Real.sqrt (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2)]
  have hterm (i : Fin n) : ⟪s i, ξ⟫_ℝ ^ 2 = ⟪sT i, ξ⟫_ℝ ^ 2 +
      (2 / (n : ℝ)) * (⟪sT i, ξ⟫_ℝ * ⟪η, c (e i) ξ⟫_ℝ) +
      (1 / (n : ℝ) ^ 2) * ⟪η, c (e i) ξ⟫_ℝ ^ 2 := by
    rw [inner_eq_twistorProj_add hc e s ξ i]; ring
  have hinv_le : (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hcross (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))
  have h2 := le_trans
    (mul_le_mul_of_nonneg_left hbessel (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2))
    (mul_le_mul_of_nonneg_right hinv_le (by positivity : (0 : ℝ) ≤ ‖η‖ ^ 2 * ‖ξ‖ ^ 2))
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

/-- **Quantitative algebraic refined Kato inequality (explicit Young epsilon-form).** -/
theorem algebraic_refined_kato_eps {n : ℕ} (hn : 1 ≤ n) {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)}
    (hc : IsMetricCliffordAction c) (e : OrthonormalBasis (Fin n) ℝ V)
    {ε : ℝ} (hε : 0 < ε) (s : Fin n → W) (ξ : W) :
    ∑ i : Fin n, ⟪s i, ξ⟫_ℝ ^ 2 ≤
      ((1 + ε) * (((n : ℝ) - 1) / (n : ℝ)) * (∑ i : Fin n, ‖s i‖ ^ 2) +
        ((1 + 1 / ε) / (n : ℝ) ^ 2) * ‖∑ j : Fin n, c (e j) (s j)‖ ^ 2) * ‖ξ‖ ^ 2 := by
  set η : W := ∑ j : Fin n, c (e j) (s j); set sT : Fin n → W := twistorProj c e s
  have hyoung (a b : ℝ) : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
    have hid : (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 - (a + b) ^ 2 = (ε * a - b) ^ 2 / ε := by
      field_simp [hε.ne']; ring
    linarith [div_nonneg (sq_nonneg (ε * a - b)) hε.le]
  calc ∑ i : Fin n, ⟪s i, ξ⟫_ℝ ^ 2
      ≤ ∑ i : Fin n, ((1 + ε) * ⟪sT i, ξ⟫_ℝ ^ 2 +
          (1 + 1 / ε) * ((1 / (n : ℝ)) * ⟪η, c (e i) ξ⟫_ℝ) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [inner_eq_twistorProj_add hc e s ξ i]
          exact hyoung _ _
    _ = (1 + ε) * (∑ i : Fin n, ⟪sT i, ξ⟫_ℝ ^ 2) +
          ((1 + 1 / ε) / (n : ℝ) ^ 2) * (∑ i : Fin n, ⟪η, c (e i) ξ⟫_ℝ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow, div_eq_mul_inv, inv_pow]
        ring
    _ ≤ (1 + ε) * ((((n : ℝ) - 1) / (n : ℝ)) * (∑ i : Fin n, ‖s i‖ ^ 2) * ‖ξ‖ ^ 2) +
          ((1 + 1 / ε) / (n : ℝ) ^ 2) * (‖η‖ ^ 2 * ‖ξ‖ ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sum_inner_twistorProj_sq_le hn hc e s ξ) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_inner_clifford_sq_le hc e η ξ) (by positivity))
    _ = ((1 + ε) * (((n : ℝ) - 1) / (n : ℝ)) * (∑ i : Fin n, ‖s i‖ ^ 2) +
          ((1 + 1 / ε) / (n : ℝ) ^ 2) * ‖η‖ ^ 2) * ‖ξ‖ ^ 2 := by ring

/-- Existential epsilon-form of the quantitative algebraic refined Kato inequality, with `c_nε > 0`
depending only on `n` and `ε`. -/
theorem exists_algebraic_refined_kato_eps {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_nε > 0, ∀ {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [SeminormedAddCommGroup W] [InnerProductSpace ℝ W] {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)},
      IsMetricCliffordAction c → ∀ (e : OrthonormalBasis (Fin n) ℝ V) (s : Fin n → W) (ξ : W),
      ∑ i : Fin n, ⟪s i, ξ⟫_ℝ ^ 2 ≤ ((1 + ε) * (((n : ℝ) - 1) / (n : ℝ)) *
        (∑ i : Fin n, ‖s i‖ ^ 2) + c_nε * ‖∑ j : Fin n, c (e j) (s j)‖ ^ 2) * ‖ξ‖ ^ 2 :=
  ⟨(1 + 1 / ε) / (n : ℝ) ^ 2, by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; positivity,
    fun hc e s ξ ↦ algebraic_refined_kato_eps hn hc e hε s ξ⟩

end TwistorProjection

/-! ### 4. Bundle Dirac operator, gradient identity, and Riemannian refined Kato inequalities -/

section BundleDirac

private lemma sum_orthonormalBasis_bilin_eq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ V) (b₂ : OrthonormalBasis ι₂ ℝ V)
    (B : V → V → W) (haddL : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmulL : ∀ (r : ℝ) u v, B (r • u) v = r • B u v)
    (haddR : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmulR : ∀ (r : ℝ) u v, B u (r • v) = r • B u v) :
    ∑ i : ι₁, B (b₁ i) (b₁ i) = ∑ j : ι₂, B (b₂ j) (b₂ j) := by
  simpa only [map_sum, TensorProduct.lift.equiv_apply, LinearMap.mk₂_apply] using
    congrArg (TensorProduct.lift.equiv (.id ℝ) V V W
      (LinearMap.mk₂ ℝ B haddL hsmulL haddR hsmulR))
      ((InnerProductSpace.canonicalCovariantTensor_eq_sum V b₁).symm.trans
        (InnerProductSpace.canonicalCovariantTensor_eq_sum V b₂))

/-- On a `C¹` Riemannian vector bundle, if `σ` is differentiable at `x` and `σ x ≠ 0`, then
`y ↦ ‖σ y‖` is differentiable at `x`. -/
theorem mdifferentiableAt_norm_section {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
    [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)]
    [FiberBundle F S] [VectorBundle ℝ F S] [IsContMDiffRiemannianBundle I 1 F S]
    {σ : Π x : M, S x} {x : M} (hσ : MDiffAt (T% σ) x) (hσx : σ x ≠ 0) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖σ y‖) x := by
  have hne : ⟪σ x, σ x⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hσx)
  have hcomp : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Real.sqrt ⟪σ y, σ y⟫_ℝ) x :=
    (Real.hasDerivAt_sqrt hne).differentiableAt.mdifferentiableAt.comp x (hσ.inner_bundle hσ)
  rwa [show (fun y ↦ Real.sqrt ⟪σ y, σ y⟫_ℝ) = (fun y ↦ ‖σ y‖) from
    funext fun y ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg (σ y))]] at hcomp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)]
  [∀ x, NormedAddCommGroup (S x)] [∀ x, InnerProductSpace ℝ (S x)] [FiberBundle F S]

/-- The **bundle Dirac operator** `(D σ) x = ∑ i, c x (e i) (∇_{e i} σ)` in
`stdOrthonormalBasis ℝ (TangentSpace I x)`. -/
def bundleDirac (cov : CovariantDerivative I F S)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) (σ : Π x : M, S x) (x : M) : S x :=
  ∑ i, c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
    (cov σ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))

theorem bundleDirac_def (cov : CovariantDerivative I F S)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) (σ : Π x : M, S x) (x : M) :
    bundleDirac cov c σ x = ∑ i, c x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (cov σ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) := by rfl

/-- Orthonormal-basis invariance of `TauCeti.bundleDirac`. -/
theorem bundleDirac_eq_sum (cov : CovariantDerivative I F S)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) (σ : Π x : M, S x) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    bundleDirac cov c σ x = ∑ i : ι, c x (b i) (cov σ x (b i)) :=
  sum_orthonormalBasis_bilin_eq (stdOrthonormalBasis ℝ (TangentSpace I x)) b
    (fun u v ↦ c x u (cov σ x v))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The pointwise squared Hilbert--Schmidt norm `|∇σ(x)|² = ∑ i, ‖∇_{e i} σ‖²`. -/
def covNormSq (cov : CovariantDerivative I F S) (σ : Π x : M, S x) (x : M) : ℝ :=
  ∑ i, ‖cov σ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2

theorem covNormSq_def (cov : CovariantDerivative I F S) (σ : Π x : M, S x) (x : M) :
    covNormSq cov σ x = ∑ i, ‖cov σ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)‖ ^ 2 := by rfl

/-- Orthonormal-basis invariance of `TauCeti.covNormSq` (which is everywhere nonnegative). -/
theorem covNormSq_eq_sum (cov : CovariantDerivative I F S) (σ : Π x : M, S x) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covNormSq cov σ x = ∑ i : ι, ‖cov σ x (b i)‖ ^ 2 := by
  simpa only [covNormSq_def, real_inner_self_eq_norm_sq] using
    sum_orthonormalBasis_bilin_eq (stdOrthonormalBasis ℝ (TangentSpace I x)) b
      (fun u v ↦ ⟪cov σ x u, cov σ x v⟫_ℝ)
      (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
      (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])

private def finTangentBasis (x : M) :
    OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (TauCeti.finrank_tangentSpace (I := I) (x := x)))

private lemma sum_inner_cov_sq_eq (cov : CovariantDerivative I F S) (σ : Π x : M, S x) (x : M)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ (TangentSpace I x))
    (b₂ : OrthonormalBasis ι₂ ℝ (TangentSpace I x)) :
    ∑ i : ι₁, ⟪cov σ x (b₁ i), σ x⟫_ℝ ^ 2 = ∑ j : ι₂, ⟪cov σ x (b₂ j), σ x⟫_ℝ ^ 2 := by
  simpa only [sq] using sum_orthonormalBasis_bilin_eq b₁ b₂
    (fun u v ↦ ⟪cov σ x u, σ x⟫_ℝ * ⟪cov σ x v, σ x⟫_ℝ)
    (fun _ _ _ ↦ by simp [inner_add_left, add_mul])
    (fun _ _ _ ↦ by simp [real_inner_smul_left, mul_assoc])
    (fun _ _ _ ↦ by simp [inner_add_left, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left]; ring)

/-- Global radial refined Kato inequality for harmonic sections (`D σ x = 0`), valid for all `x`. -/
theorem sum_inner_cov_sq_le_of_bundleDirac_eq_zero (cov : CovariantDerivative I F S)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) {σ : Π x : M, S x} {x : M}
    (hdim : 1 ≤ Module.finrank ℝ E) (hc : IsMetricCliffordAction (c x))
    (hD : bundleDirac cov c σ x = 0) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i : ι, ⟪cov σ x (b i), σ x⟫_ℝ ^ 2 ≤
      (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
        covNormSq cov σ x * ‖σ x‖ ^ 2 := by
  let e := finTangentBasis (I := I) x
  have hs : ∑ i, c x (e i) (cov σ x (e i)) = 0 := by rw [← bundleDirac_eq_sum cov c σ x e, hD]
  rw [sum_inner_cov_sq_eq cov σ x b e, covNormSq_eq_sum cov σ x e]
  exact lemma_kato_div hdim hc e (fun i ↦ cov σ x (e i)) hs (σ x)

/-- Global quantitative refined Kato inequality (square-root form), valid for all `x : M`. -/
theorem sum_inner_cov_sq_le_sqrt (cov : CovariantDerivative I F S)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) (σ : Π x : M, S x) (x : M)
    (hdim : 1 ≤ Module.finrank ℝ E) (hc : IsMetricCliffordAction (c x))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i : ι, ⟪cov σ x (b i), σ x⟫_ℝ ^ 2 ≤
      ((((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * covNormSq cov σ x +
        (2 / (Module.finrank ℝ E : ℝ)) * ‖bundleDirac cov c σ x‖ ^ 2 +
        (2 / (Module.finrank ℝ E : ℝ)) * ‖bundleDirac cov c σ x‖ *
          Real.sqrt (covNormSq cov σ x)) * ‖σ x‖ ^ 2 := by
  let e := finTangentBasis (I := I) x
  rw [sum_inner_cov_sq_eq cov σ x b e, covNormSq_eq_sum cov σ x e, bundleDirac_eq_sum cov c σ x e]
  exact algebraic_refined_kato_sqrt hdim hc e (fun i ↦ cov σ x (e i)) (σ x)

/-- Global quantitative refined Kato inequality (epsilon-form), valid for all `x : M`. -/
theorem sum_inner_cov_sq_le_eps (cov : CovariantDerivative I F S)
    (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) (σ : Π x : M, S x) (x : M)
    (hdim : 1 ≤ Module.finrank ℝ E) (hc : IsMetricCliffordAction (c x)) {ε : ℝ} (hε : 0 < ε)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i : ι, ⟪cov σ x (b i), σ x⟫_ℝ ^ 2 ≤
      ((1 + ε) * (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * covNormSq cov σ x +
        ((1 + 1 / ε) / (Module.finrank ℝ E : ℝ) ^ 2) * ‖bundleDirac cov c σ x‖ ^ 2) *
        ‖σ x‖ ^ 2 := by
  let e := finTangentBasis (I := I) x
  rw [sum_inner_cov_sq_eq cov σ x b e, covNormSq_eq_sum cov σ x e, bundleDirac_eq_sum cov c σ x e]
  exact algebraic_refined_kato_eps hdim hc e hε (fun i ↦ cov σ x (e i)) (σ x)

section MetricCompatible

variable [VectorBundle ℝ F S] [IsManifold I 1 M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle 1 F S I] [IsContMDiffRiemannianBundle I 1 F S]

/-- Gradient identity `‖σ x‖ * ⟪grad ‖σ‖ x, v⟫_ℝ = ⟪∇_v σ, σ x⟫_ℝ` for all `x : M`. -/
theorem inner_mgradient_norm_section_mul {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) {σ : Π x : M, S x} {x : M}
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    ‖σ x‖ * ⟪TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x, v⟫_ℝ = ⟪cov σ x v, σ x⟫_ℝ := by
  by_cases hσx : σ x = 0; · rw [hσx, norm_zero, zero_mul, inner_zero_right]
  have hpos : 0 < ‖σ x‖ := norm_pos_iff.2 hσx
  have hne : ⟪σ x, σ x⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hpos.ne'
  have hgrad : TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x =
      (2 * ‖σ x‖)⁻¹ • TauCeti.Manifold.mgradient I (fun y ↦ ⟪σ y, σ y⟫_ℝ) x := by
    rw [show (fun y ↦ ‖σ y‖) = Real.sqrt ∘ (fun y ↦ ⟪σ y, σ y⟫_ℝ) from funext fun _ ↦ by simp,
      TauCeti.Manifold.mgradient_comp_hasDerivAt (f := fun y ↦ ⟪σ y, σ y⟫_ℝ)
      (g := Real.sqrt) (Real.hasDerivAt_sqrt hne) (hσ.inner_bundle hσ),
      real_inner_self_eq_norm_sq, Real.sqrt_sq hpos.le, one_div]
  have hm := hcov.mvfderiv_inner_eq (fun _ ↦ v) hσ hσ; beta_reduce at hm
  rw [hgrad, real_inner_smul_left, TauCeti.Manifold.inner_mgradient, hm,
    real_inner_comm (σ x) (cov σ x v)]
  field_simp [hpos.ne']; ring

/-- Global Parseval identity `‖grad ‖σ‖ x‖ ^ 2 * ‖σ x‖ ^ 2 = ∑ i, ⟪∇_{b i} σ, σ x⟫_ℝ ^ 2`. -/
theorem norm_sq_mgradient_norm_section_mul_norm_sq {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) {σ : Π x : M, S x} {x : M}
    (hσ : MDiffAt (T% σ) x) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 * ‖σ x‖ ^ 2 =
      ∑ i : ι, ⟪cov σ x (b i), σ x⟫_ℝ ^ 2 := by
  have hparseval : ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 =
      ∑ i : ι, ⟪TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x, b i⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i), sq]
  rw [hparseval, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm, ← mul_pow, inner_mgradient_norm_section_mul hcov hσ (b i)]

private lemma norm_sq_mgradient_le_of_mul_le {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) {σ : Π x : M, S x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hσx : σ x ≠ 0) {B : ℝ}
    (hB : ∑ i, ⟪cov σ x (stdOrthonormalBasis ℝ (TangentSpace I x) i), σ x⟫_ℝ ^ 2 ≤ B * ‖σ x‖ ^ 2) :
    ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 ≤ B := by
  rw [← norm_sq_mgradient_norm_section_mul_norm_sq hcov hσ
    (stdOrthonormalBasis ℝ (TangentSpace I x))] at hB
  exact le_of_mul_le_mul_right hB (pow_pos (norm_pos_iff.2 hσx) 2)

/-- **Refined Kato inequality for harmonic sections** (`bundleDirac cov c σ x = 0`, `σ x ≠ 0`). -/
theorem refined_kato_harmonic {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x))
    {σ : Π x : M, S x} {x : M} (hdim : 1 ≤ Module.finrank ℝ E)
    (hc : IsMetricCliffordAction (c x)) (hσ : MDiffAt (T% σ) x)
    (hD : bundleDirac cov c σ x = 0) (hσx : σ x ≠ 0) :
    ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 ≤
      (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * covNormSq cov σ x :=
  norm_sq_mgradient_le_of_mul_le hcov hσ hσx
    (sum_inner_cov_sq_le_of_bundleDirac_eq_zero cov c hdim hc hD _)

/-- **Quantitative refined Kato inequality on a Riemannian vector bundle (square-root form).** -/
theorem refined_kato_sqrt {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x))
    {σ : Π x : M, S x} {x : M} (hdim : 1 ≤ Module.finrank ℝ E)
    (hc : IsMetricCliffordAction (c x)) (hσ : MDiffAt (T% σ) x) (hσx : σ x ≠ 0) :
    ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 ≤
      (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * covNormSq cov σ x +
        (2 / (Module.finrank ℝ E : ℝ)) * ‖bundleDirac cov c σ x‖ ^ 2 +
        (2 / (Module.finrank ℝ E : ℝ)) * ‖bundleDirac cov c σ x‖ *
          Real.sqrt (covNormSq cov σ x) :=
  norm_sq_mgradient_le_of_mul_le hcov hσ hσx (sum_inner_cov_sq_le_sqrt cov c σ x hdim hc _)

/-- Existential square-root form of the quantitative refined Kato inequality, with `c_n > 0`
depending only on `Module.finrank ℝ E`. -/
theorem exists_refined_kato_sqrt (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ c_n > 0, ∀ (cov : CovariantDerivative I F S), cov.IsMetricCompatible →
      ∀ (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) (σ : Π x : M, S x) (x : M),
      IsMetricCliffordAction (c x) → MDiffAt (T% σ) x → σ x ≠ 0 →
      ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 ≤
        (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * covNormSq cov σ x +
          c_n * ‖bundleDirac cov c σ x‖ ^ 2 +
          c_n * ‖bundleDirac cov c σ x‖ * Real.sqrt (covNormSq cov σ x) :=
  ⟨2 / (Module.finrank ℝ E : ℝ),
    by have : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 hdim; positivity,
    fun _ hcov c _ _ hc hσ hσx ↦ refined_kato_sqrt hcov c hdim hc hσ hσx⟩

/-- **Quantitative refined Kato inequality on a Riemannian vector bundle (epsilon-form).** -/
theorem refined_kato_eps {cov : CovariantDerivative I F S}
    (hcov : cov.IsMetricCompatible) (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x))
    {σ : Π x : M, S x} {x : M} (hdim : 1 ≤ Module.finrank ℝ E)
    (hc : IsMetricCliffordAction (c x)) (hσ : MDiffAt (T% σ) x) (hσx : σ x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 ≤
      (1 + ε) * (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) * covNormSq cov σ x +
        ((1 + 1 / ε) / (Module.finrank ℝ E : ℝ) ^ 2) * ‖bundleDirac cov c σ x‖ ^ 2 :=
  norm_sq_mgradient_le_of_mul_le hcov hσ hσx (sum_inner_cov_sq_le_eps cov c σ x hdim hc hε _)

/-- Existential epsilon-form of the quantitative refined Kato inequality, with `c_nε > 0`
depending only on `Module.finrank ℝ E` and `ε`. -/
theorem exists_refined_kato_eps (hdim : 1 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_nε > 0, ∀ (cov : CovariantDerivative I F S), cov.IsMetricCompatible →
      ∀ (c : ∀ x : M, TangentSpace I x →ₗ[ℝ] (S x →ₗ[ℝ] S x)) (σ : Π x : M, S x) (x : M),
      IsMetricCliffordAction (c x) → MDiffAt (T% σ) x → σ x ≠ 0 →
      ‖TauCeti.Manifold.mgradient I (fun y ↦ ‖σ y‖) x‖ ^ 2 ≤
        (1 + ε) * (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
          covNormSq cov σ x + c_nε * ‖bundleDirac cov c σ x‖ ^ 2 :=
  ⟨(1 + 1 / ε) / (Module.finrank ℝ E : ℝ) ^ 2,
    by have : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 hdim; positivity,
    fun _ hcov c _ _ hc hσ hσx ↦ refined_kato_eps hcov c hdim hc hσ hσx hε⟩

end MetricCompatible

end BundleDirac

/-! ### 5. Spin curvature operator and the Clifford--Ricci contraction identity -/

section SpinCurvatureRicci

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The **spin curvature operator**
`R^S(u, v) = (1 / 4) • ∑ a, ∑ b, ⟪R u v (e a), e b⟫_ℝ • (c (e a) ∘ c (e b))`. -/
def spinCurvatureOp {ι : Type*} [Fintype ι] (c : V →ₗ[ℝ] (W →ₗ[ℝ] W))
    (e : OrthonormalBasis ι ℝ V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (u v : V) : W →ₗ[ℝ] W :=
  (1 / 4 : ℝ) • ∑ a : ι, ∑ b : ι, ⟪R u v (e a), e b⟫_ℝ • (c (e a)).comp (c (e b))

theorem spinCurvatureOp_def {ι : Type*} [Fintype ι] (c : V →ₗ[ℝ] (W →ₗ[ℝ] W))
    (e : OrthonormalBasis ι ℝ V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (u v : V) :
    spinCurvatureOp c e R u v =
      (1 / 4 : ℝ) • ∑ a : ι, ∑ b : ι, ⟪R u v (e a), e b⟫_ℝ • (c (e a)).comp (c (e b)) := by rfl

@[simp, grind =]
theorem spinCurvatureOp_apply {ι : Type*} [Fintype ι] (c : V →ₗ[ℝ] (W →ₗ[ℝ] W))
    (e : OrthonormalBasis ι ℝ V) (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (u v : V) (s : W) :
    spinCurvatureOp c e R u v s =
      (1 / 4 : ℝ) • ∑ a : ι, ∑ b : ι, ⟪R u v (e a), e b⟫_ℝ • c (e a) (c (e b) s) := by
  simp [spinCurvatureOp_def]

private lemma sum_inner_smul_comp_clifford {ι : Type*} [Fintype ι] (c : V →ₗ[ℝ] (W →ₗ[ℝ] W))
    (e : OrthonormalBasis ι ℝ V) (x w : V) :
    ∑ b : ι, ⟪w, e b⟫_ℝ • (c x).comp (c (e b)) = (c x).comp (c w) := by
  ext s; conv_rhs => rw [LinearMap.comp_apply, ← e.sum_repr' w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm]

/-- Orthonormal-basis invariance of `TauCeti.spinCurvatureOp`. -/
theorem spinCurvatureOp_eq_of_orthonormalBasis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (c : V →ₗ[ℝ] (W →ₗ[ℝ] W)) (e₁ : OrthonormalBasis ι₁ ℝ V) (e₂ : OrthonormalBasis ι₂ ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (u v : V) :
    spinCurvatureOp c e₁ R u v = spinCurvatureOp c e₂ R u v := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e₁.toBasis
  rw [spinCurvatureOp_def, spinCurvatureOp_def]; congr 1
  simp_rw [sum_inner_smul_comp_clifford c]
  exact sum_orthonormalBasis_bilin_eq e₁ e₂ (fun x y ↦ (c x).comp (c (R u v y)))
    (fun _ _ _ ↦ by simp [LinearMap.add_comp]) (fun _ _ _ ↦ by simp [LinearMap.smul_comp])
    (fun _ _ _ ↦ by simp [LinearMap.comp_add]) (fun _ _ _ ↦ by ext s; simp)

/-- The **Ricci endomorphism** `ricciEnd e R : V →ₗ[ℝ] V` matching
`CovariantDerivative.ricciTensor`: `⟪ricciEnd e R u, v⟫_ℝ = ∑ j, ⟪R (e j) u v, e j⟫_ℝ`. -/
def ricciEnd {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) : V →ₗ[ℝ] V where
  toFun u := ∑ k : ι, (∑ j : ι, ⟪R (e j) u (e k), e j⟫_ℝ) • e k
  map_add' _ _ := by simp [inner_add_left, Finset.sum_add_distrib, add_smul]
  map_smul' _ _ := by
    simp [real_inner_smul_left, ← Finset.mul_sum, mul_smul, ← Finset.smul_sum]

theorem ricciEnd_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (u : V) :
    ricciEnd e R u = ∑ k : ι, (∑ j : ι, ⟪R (e j) u (e k), e j⟫_ℝ) • e k := by rfl

/-- Inner-product characterization: `⟪ricciEnd e R u, v⟫_ℝ = ∑ j, ⟪R (e j) u v, e j⟫_ℝ`. -/
@[simp, grind =]
theorem inner_ricciEnd {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (u v : V) :
    ⟪ricciEnd e R u, v⟫_ℝ = ∑ j : ι, ⟪R (e j) u v, e j⟫_ℝ := by
  rw [ricciEnd_def, sum_inner]; simp only [real_inner_smul_left, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← e.sum_repr' v]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, real_inner_comm]

/-- Orthonormal-basis invariance of `TauCeti.ricciEnd`. -/
theorem ricciEnd_eq_of_orthonormalBasis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e₁ : OrthonormalBasis ι₁ ℝ V) (e₂ : OrthonormalBasis ι₂ ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) : ricciEnd e₁ R = ricciEnd e₂ R := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis e₁.toBasis
  ext u; apply ext_inner_right ℝ; intro v; rw [inner_ricciEnd, inner_ricciEnd]
  exact sum_orthonormalBasis_bilin_eq e₁ e₂ (fun x y ↦ ⟪R x u v, y⟫_ℝ)
    (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
    (fun _ _ _ ↦ by simp [inner_add_right]) (fun _ _ _ ↦ by simp [real_inner_smul_right])

/-- **Algebraic Clifford--Ricci contraction identity.** For any metric Clifford action `c`,
orthonormal basis `e`, and algebraic curvature tensor `R` (antisymmetric in both pairs and
satisfying the first Bianchi identity),
`∑ j, c (e j) (spinCurvatureOp c e R (e i) (e j) s) = -(1 / 2) • c (ricciEnd e R (e i)) s`. -/
theorem sum_clifford_spinCurvatureOp {ι : Type*} [Fintype ι]
    {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)} (hc : IsMetricCliffordAction c)
    (e : OrthonormalBasis ι ℝ V) {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hfirst : ∀ u v, R u v = -R v u) (hlast : ∀ u v w z, ⟪R u v w, z⟫_ℝ = -⟪R u v z, w⟫_ℝ)
    (hbianchi : ∀ u v w, R u v w + R v w u + R w u v = 0) (i : ι) (s : W) :
    ∑ j : ι, c (e j) (spinCurvatureOp c e R (e i) (e j) s) =
      -(1 / 2 : ℝ) • c (ricciEnd e R (e i)) s := by
  have hB (a b p q : V) : ⟪R a b p, q⟫_ℝ + ⟪R b p a, q⟫_ℝ + ⟪R p a b, q⟫_ℝ = 0 := by
    simpa only [inner_add_left, inner_zero_left] using congrArg (fun r ↦ ⟪r, q⟫_ℝ) (hbianchi a b p)
  have hF (a b p q : V) : ⟪R a b p, q⟫_ℝ = -⟪R b a p, q⟫_ℝ := by
    rw [hfirst a b, LinearMap.neg_apply, inner_neg_left]
  have hswap (u v w z : V) : ⟪R u v w, z⟫_ℝ = ⟪R w z u, v⟫_ℝ := by
    have h₁ := hB u v w z; have h₂ := hB v u z w; have h₃ := hB w z u v; have h₄ := hB v w z u
    rw [hF v u z w, hlast u v z w] at h₂
    rw [hlast z u w v, hF z u v w, hlast u w z v, hF u w v z] at h₃
    rw [hlast v w z u, hlast w z v u, hlast z v w u] at h₄; linarith
  have hw3 (j a b : ι) : (3 : ℝ) • c (e j) (c (e a) (c (e b) s)) =
      (c (e j) (c (e a) (c (e b) s)) + c (e b) (c (e j) (c (e a) s)) +
          c (e a) (c (e b) (c (e j) s))) +
        ((4 * ⟪e j, e b⟫_ℝ) • c (e a) s - (2 * ⟪e a, e b⟫_ℝ) • c (e j) s -
          (2 * ⟪e j, e a⟫_ℝ) • c (e b) s) := by
    have h1 := congrArg (c (e j)) (hc.apply_add_apply (e a) (e b) s)
    have h2 := hc.apply_add_apply (e j) (e b) (c (e a) s)
    have h3 := congrArg (c (e a)) (hc.apply_add_apply (e j) (e b) s)
    have h4 := hc.apply_add_apply (e j) (e a) (c (e b) s)
    rw [map_add, map_smul] at h1 h3
    calc (3 : ℝ) • c (e j) (c (e a) (c (e b) s))
        = c (e j) (c (e a) (c (e b) s)) +
            (c (e j) (c (e a) (c (e b) s)) + c (e j) (c (e b) (c (e a) s))) -
            (c (e j) (c (e b) (c (e a) s)) + c (e b) (c (e j) (c (e a) s))) +
            c (e b) (c (e j) (c (e a) s)) +
            (c (e j) (c (e a) (c (e b) s)) + c (e a) (c (e j) (c (e b) s))) -
            (c (e a) (c (e j) (c (e b) s)) + c (e a) (c (e b) (c (e j) s))) +
            c (e a) (c (e b) (c (e j) s)) := by module
      _ = _ := by rw [h1, h2, h4, h3]; module
  set S₀ : W := ∑ j : ι, ∑ a : ι, ∑ b : ι,
    ⟪R (e i) (e j) (e a), e b⟫_ℝ • c (e j) (c (e a) (c (e b) s))
  have hrot (g : ι → ι → ι → W) :
      ∑ j : ι, ∑ a : ι, ∑ b : ι, g j a b = ∑ j : ι, ∑ a : ι, ∑ b : ι, g a b j :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hcyc : ∑ j : ι, ∑ a : ι, ∑ b : ι, ⟪R (e i) (e j) (e a), e b⟫_ℝ •
      (c (e j) (c (e a) (c (e b) s)) + c (e b) (c (e j) (c (e a) s)) +
        c (e a) (c (e b) (c (e j) s))) = 0 := by
    simp only [smul_add, Finset.sum_add_distrib]
    have hr1 := hrot fun j a b ↦ ⟪R (e i) (e b) (e j), e a⟫_ℝ • c (e j) (c (e a) (c (e b) s))
    have hr2 := (hrot fun j a b ↦
      ⟪R (e i) (e a) (e b), e j⟫_ℝ • c (e j) (c (e a) (c (e b) s))).trans
      (hrot fun j a b ↦ ⟪R (e i) (e b) (e j), e a⟫_ℝ • c (e a) (c (e b) (c (e j) s)))
    rw [← hr1, ← hr2]; simp only [← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have h0 : ⟪R (e i) (e j) (e a), e b⟫_ℝ + ⟪R (e i) (e a) (e b), e j⟫_ℝ +
        ⟪R (e i) (e b) (e j), e a⟫_ℝ = 0 := by
      rw [hswap (e i) (e j), hswap (e i) (e a), hswap (e i) (e b),
        hlast (e a) (e b), hlast (e b) (e j), hlast (e j) (e a)]
      linarith [hB (e a) (e b) (e j) (e i)]
    rw [h0, zero_smul]
  have htr_in (u v : V) (r : ℝ) : ∑ k : ι, ⟪u, e k⟫_ℝ * (r * ⟪v, e k⟫_ℝ) = r * ⟪u, v⟫_ℝ := by
    have : ∑ k : ι, ⟪u, e k⟫_ℝ * (r * ⟪v, e k⟫_ℝ) = r * ∑ k : ι, ⟪u, e k⟫_ℝ * ⟪e k, v⟫_ℝ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm v (e k)]; ring
    rw [this, e.sum_inner_mul_inner]
  have htr : ∑ j : ι, ∑ a : ι, ∑ b : ι, ⟪R (e i) (e j) (e a), e b⟫_ℝ •
      ((4 * ⟪e j, e b⟫_ℝ) • c (e a) s - (2 * ⟪e a, e b⟫_ℝ) • c (e j) s -
        (2 * ⟪e j, e a⟫_ℝ) • c (e b) s) = (-6 : ℝ) • c (ricciEnd e R (e i)) s := by
    have ht1 : ∑ j : ι, ∑ a : ι, ∑ b : ι,
        ⟪R (e i) (e j) (e a), e b⟫_ℝ • (4 * ⟪e j, e b⟫_ℝ) • c (e a) s =
        (-4 : ℝ) • c (ricciEnd e R (e i)) s := by
      rw [Finset.sum_comm, ricciEnd_def, map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [smul_smul, ← Finset.sum_smul, map_smul, LinearMap.smul_apply]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [htr_in, hF (e i) (e j)]; ring
    have ht2 : ∑ j : ι, ∑ a : ι, ∑ b : ι,
        ⟪R (e i) (e j) (e a), e b⟫_ℝ • (2 * ⟪e a, e b⟫_ℝ) • c (e j) s = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        simp only [smul_smul, ← Finset.sum_smul, htr_in]
        have h0 : ⟪R (e i) (e j) (e a), e a⟫_ℝ = 0 := by linarith [hlast (e i) (e j) (e a) (e a)]
        rw [h0, mul_zero, zero_smul]
    have ht3 : ∑ j : ι, ∑ a : ι, ∑ b : ι,
        ⟪R (e i) (e j) (e a), e b⟫_ℝ • (2 * ⟪e j, e a⟫_ℝ) • c (e b) s =
        (2 : ℝ) • c (ricciEnd e R (e i)) s := by
      rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_comm : _ = _), Finset.sum_comm,
        ricciEnd_def, map_sum, LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [smul_smul, ← Finset.sum_smul, map_smul, LinearMap.smul_apply]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : ∑ a : ι, ⟪R (e i) (e j) (e a), e b⟫_ℝ * (2 * ⟪e j, e a⟫_ℝ) =
          ∑ a : ι, ⟪R (e i) (e j) (e b), e a⟫_ℝ * (-2 * ⟪e j, e a⟫_ℝ) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [hlast (e i) (e j) (e a) (e b)]; ring
      rw [this, htr_in, hF (e i) (e j), hlast (e j) (e i) (e b) (e j)]; ring
    simp only [smul_sub, Finset.sum_sub_distrib, ht1, ht2, ht3, sub_zero]; module
  have h3S : (3 : ℝ) • S₀ = (-6 : ℝ) • c (ricciEnd e R (e i)) s := by
    have hstep : (3 : ℝ) • S₀ =
        (∑ j : ι, ∑ a : ι, ∑ b : ι, ⟪R (e i) (e j) (e a), e b⟫_ℝ •
          (c (e j) (c (e a) (c (e b) s)) + c (e b) (c (e j) (c (e a) s)) +
            c (e a) (c (e b) (c (e j) s)))) +
        (∑ j : ι, ∑ a : ι, ∑ b : ι, ⟪R (e i) (e j) (e a), e b⟫_ℝ •
          ((4 * ⟪e j, e b⟫_ℝ) • c (e a) s - (2 * ⟪e a, e b⟫_ℝ) • c (e j) s -
            (2 * ⟪e j, e a⟫_ℝ) • c (e b) s)) := by
      simp only [S₀, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [smul_comm, hw3, smul_add]
    rw [hstep, hcyc, htr, zero_add]
  have hS : S₀ = (-2 : ℝ) • c (ricciEnd e R (e i)) s := by
    calc S₀ = (1 / 3 : ℝ) • ((3 : ℝ) • S₀) := by rw [smul_smul]; norm_num
      _ = _ := by rw [h3S, smul_smul]; norm_num
  have hlhs : ∑ j : ι, c (e j) (spinCurvatureOp c e R (e i) (e j) s) = (1 / 4 : ℝ) • S₀ := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [spinCurvatureOp_apply, map_smul, map_sum]
  rw [hlhs, hS, smul_smul]; norm_num

/-- Norm-square pairing corollary of the Clifford--Ricci contraction identity:
`⟪∑ j, c (e j) (R^S(e i, e j) s), -(1 / 2) • c (Ric(e i)) s⟫_ℝ = (1 / 4) * ‖Ric(e i)‖² * ‖s‖²`. -/
theorem inner_sum_clifford_spinCurvatureOp {ι : Type*} [Fintype ι]
    {c : V →ₗ[ℝ] (W →ₗ[ℝ] W)} (hc : IsMetricCliffordAction c)
    (e : OrthonormalBasis ι ℝ V) {R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V}
    (hfirst : ∀ u v, R u v = -R v u) (hlast : ∀ u v w z, ⟪R u v w, z⟫_ℝ = -⟪R u v z, w⟫_ℝ)
    (hbianchi : ∀ u v w, R u v w + R v w u + R w u v = 0) (i : ι) (s : W) :
    ⟪∑ j : ι, c (e j) (spinCurvatureOp c e R (e i) (e j) s),
        -(1 / 2 : ℝ) • c (ricciEnd e R (e i)) s⟫_ℝ =
      (1 / 4 : ℝ) * ‖ricciEnd e R (e i)‖ ^ 2 * ‖s‖ ^ 2 := by
  rw [sum_clifford_spinCurvatureOp hc e hfirst hlast hbianchi i s,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, hc.norm_sq_map]
  norm_num; ring

end SpinCurvatureRicci

section ManifoldSpinCurvatureRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- `TauCeti.ricciEnd` applied to `cov.curvatureTensor x` agrees with `cov.ricciTensor x`. -/
theorem inner_ricciEnd_curvatureTensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ⟪ricciEnd b (cov.curvatureTensor x) u, v⟫_ℝ = cov.ricciTensor x u v := by
  rw [inner_ricciEnd, cov.ricciTensor_eq_sum_inner x b u v]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

variable [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- Manifold specialization of the Clifford--Ricci contraction identity to any metric-compatible,
torsion-free smooth connection on the tangent bundle. -/
theorem sum_clifford_spinCurvatureOp_curvatureTensor
    {W : Type*} [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M)
    {c : TangentSpace I x →ₗ[ℝ] (W →ₗ[ℝ] W)} (hc : IsMetricCliffordAction c)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i : ι) (s : W) :
    ∑ j : ι, c (b j) (spinCurvatureOp c b (cov.curvatureTensor x) (b i) (b j) s) =
      -(1 / 2 : ℝ) • c (ricciEnd b (cov.curvatureTensor x) (b i)) s :=
  sum_clifford_spinCurvatureOp hc b (cov.curvatureTensor_antisymm x)
    (fun u v w z ↦ by
      simpa only [real_inner_comm] using hcov.inner_curvatureTensor_eq_neg x u v w z)
    (cov.curvatureTensor_cyclic_eq_zero ht x) i s

/-- Specialization of the Clifford--Ricci contraction identity to `leviCivitaConnection I M`. -/
theorem sum_clifford_spinCurvatureOp_leviCivita
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    {W : Type*} [SeminormedAddCommGroup W] [InnerProductSpace ℝ W]
    (x : M) {c : TangentSpace I x →ₗ[ℝ] (W →ₗ[ℝ] W)} (hc : IsMetricCliffordAction c)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (i : ι) (s : W) :
    ∑ j : ι, c (b j)
      (spinCurvatureOp c b ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x)
        (b i) (b j) s) =
      -(1 / 2 : ℝ) • c
        (ricciEnd b ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x) (b i)) s :=
  sum_clifford_spinCurvatureOp_curvatureTensor (CovariantDerivative.leviCivitaConnection I M)
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).1
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).2 x hc b i s

end ManifoldSpinCurvatureRicci

end TauCeti
