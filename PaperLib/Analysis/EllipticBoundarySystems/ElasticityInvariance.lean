/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Householder Reflections and Orthogonal Invariance of Linear Elasticity

Constructs explicit orthogonal Householder reflections `TauCeti.PDE.householderToLast` mapping
any unit vector in `ℝ^d` to `e_{d-1}`, the covariant affine-isometry pullback
`TauCeti.PDE.pullVecAffineL` on `SobolevH1Vec`, and proves exact `O(d)`-invariance of
`sobolevGradL` and `isotropicElasticBilin`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Section 3: Householder Reflection and `O(d)`-Invariance of Elasticity -/

section OrthogonalInvariance

/-- Explicit orthogonal Householder reflection in `ℝ^d` mapping a unit vector `u` (`‖u‖ = 1`)
to the last standard basis vector `e_{d-1}`. -/
def householderToLast {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d)) (_hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let eLast : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  if h : u = eLast then LinearIsometryEquiv.refl ℝ _
  else
    let w : EuclideanSpace ℝ (Fin d) := u - eLast
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ x - ((2 / ‖w‖ ^ 2) * ⟪x, w⟫_ℝ) • w
    have hinv : ∀ x, f (f x) = x := fun x ↦ by
      dsimp only [f]
      have hxw : ⟪x - ((2 / ‖w‖ ^ 2) * ⟪x, w⟫_ℝ) • w, w⟫_ℝ = -⟪x, w⟫_ℝ := by
        rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hw2]; ring
      rw [hxw]
      have hc : (2 / ‖w‖ ^ 2) * -⟪x, w⟫_ℝ =
          -((2 / ‖w‖ ^ 2) * ⟪x, w⟫_ℝ) := by ring
      rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by
      refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg x))
        (le_of_sq_le_sq ?_ (norm_nonneg (f x))) <;>
      · dsimp only [f]
        have hsq : ‖x - ((2 / ‖w‖ ^ 2) * ⟪x, w⟫_ℝ) • w‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          field_simp [hw2]; ring
        linarith
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' := fun x y ↦ by
        dsimp only [f]
        rw [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        dsimp only [f]
        rw [inner_smul_left, conj_trivial, RingHom.id_apply, smul_sub c x, smul_smul]
        congr 2; ring
      norm_map' := hnorm }

@[simp]
theorem householderToLast_apply_self {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d))
    (hu : ‖u‖ = 1) :
    householderToLast hd u hu u =
      EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ) := by
  let eLast : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  unfold householderToLast
  dsimp only
  split_ifs with h
  · exact h
  · dsimp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have heLast : ‖eLast‖ = 1 := by simp [eLast]
    have hw : u - eLast ≠ 0 := sub_ne_zero.mpr h
    have hw2 : ‖u - eLast‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hdot : 2 * ⟪u, u - eLast⟫_ℝ = ‖u - eLast‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hu, heLast]
      ring
    have hcoeff : (2 / ‖u - eLast‖ ^ 2) * ⟪u, u - eLast⟫_ℝ = 1 := by
      have : (2 / ‖u - eLast‖ ^ 2) * ⟪u, u - eLast⟫_ℝ =
          (2 * ⟪u, u - eLast⟫_ℝ) / ‖u - eLast‖ ^ 2 := by ring
      rw [this, hdot, div_self hw2]
    rw [hcoeff, one_smul, sub_sub_cancel]

/-- Covariant orthogonal vector pullback `u ↦ Q⁻¹ (u ∘ g)` on `SobolevH1Vec` for an affine
isometry `g : ℝ^d ≃ᵃⁱ ℝ^d` with `Q = g.linearIsometryEquiv` and `U = g⁻¹(V)`. -/
def pullVecAffineL {d : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V) :
    SobolevH1Vec V →L[ℝ] SobolevH1Vec U :=
  let Q := g.linearIsometryEquiv
  let compS : W1p volume V 2 →L[ℝ] W1p volume U 2 := W1p.compAffineIsometryEquivL g hUV
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun a : Fin d ↦
        ∑ b : Fin d, (Q (EuclideanSpace.single a (1 : ℝ)) b) • compS (u b)
      map_add' := fun u v ↦ PiLp.ext fun a ↦ by
        simp only [PiLp.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ PiLp.ext fun a ↦ by
        simp only [PiLp.smul_apply, RingHom.id_apply, map_smul,
          Finset.smul_sum, smul_comm c] }
    (d : ℝ) fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
      have hterm (a : Fin d) :
          ‖∑ b : Fin d, (Q (EuclideanSpace.single a (1 : ℝ)) b) • compS (u b)‖ ^ 2 ≤
            (d : ℝ) * ∑ b : Fin d, ‖u b‖ ^ 2 := by
        have h1 : ‖∑ b : Fin d, (Q (EuclideanSpace.single a (1 : ℝ)) b) • compS (u b)‖ ≤
            ∑ b : Fin d, ‖u b‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs]
          have hQb : |Q (EuclideanSpace.single a (1 : ℝ)) b| ≤ 1 := by
            have hle := PiLp.norm_apply_le (Q (EuclideanSpace.single a (1 : ℝ))) b
            rw [Q.norm_map] at hle
            simpa [Real.norm_eq_abs] using hle
          calc |Q (EuclideanSpace.single a (1 : ℝ)) b| * ‖compS (u b)‖
              ≤ 1 * ‖u b‖ := mul_le_mul hQb (W1p.norm_compAffineIsometryEquivL_le g hUV (u b))
                (norm_nonneg _) zero_le_one
            _ = ‖u b‖ := one_mul _
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by
          simpa only [Finset.card_univ, Fintype.card_fin] using
            sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun b : Fin d ↦ ‖u b‖))
      calc (∑ a : Fin d,
              ‖∑ b : Fin d, (Q (EuclideanSpace.single a (1 : ℝ)) b) • compS (u b)‖ ^ 2)
          ≤ ∑ _a : Fin d, (d : ℝ) * ∑ b : Fin d, ‖u b‖ ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ hterm a
        _ = (d : ℝ) ^ 2 * ∑ b : Fin d, ‖u b‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

@[simp]
theorem pullVecAffineL_apply {d : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (u : SobolevH1Vec V) (a : Fin d) :
    pullVecAffineL g hUV u a =
      ∑ b : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
        W1p.compAffineIsometryEquivL g hUV (u b) := by rfl

private theorem ortho_sum_row {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (a a' : Fin d) :
    ∑ b : Fin d, Q (EuclideanSpace.single a (1 : ℝ)) b *
        Q (EuclideanSpace.single a' (1 : ℝ)) b =
      if a = a' then 1 else 0 := by
  have h := Q.inner_map_map (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single a' (1 : ℝ))
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul, PiLp.single_apply] at h
  simpa only [mul_comm, eq_comm] using h

private theorem ortho_sum_col {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (b c : Fin d) :
    ∑ a : Fin d, Q (EuclideanSpace.single a (1 : ℝ)) b *
        Q (EuclideanSpace.single a (1 : ℝ)) c =
      if b = c then 1 else 0 := by
  have hcoord (a k : Fin d) :
      Q (EuclideanSpace.single a (1 : ℝ)) k = Q.symm (EuclideanSpace.single k (1 : ℝ)) a := by
    have h1 : Q (EuclideanSpace.single a (1 : ℝ)) k =
        ⟪Q (EuclideanSpace.single a (1 : ℝ)), EuclideanSpace.single k (1 : ℝ)⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    have h2 : Q.symm (EuclideanSpace.single k (1 : ℝ)) a =
        ⟪EuclideanSpace.single a (1 : ℝ),
          Q.symm (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := by
      simp [EuclideanSpace.inner_single_left]
    rw [h1, h2]
    have h3 := Q.inner_map_map (EuclideanSpace.single a (1 : ℝ))
      (Q.symm (EuclideanSpace.single k (1 : ℝ)))
    rw [Q.apply_symm_apply] at h3
    exact h3
  simp_rw [hcoord]
  exact ortho_sum_row Q.symm b c

private theorem frobenius_inner_ortho_conj {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (A B : Fin d → Fin d → ℝ) :
    (∑ a : Fin d, ∑ j : Fin d,
      (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
        Q (EuclideanSpace.single j 1) c * A b c) *
      (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
        Q (EuclideanSpace.single j 1) c * B b c)) =
    ∑ b : Fin d, ∑ c : Fin d, A b c * B b c := by
  have hQ_inner (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
      ⟪Q (EuclideanSpace.single k 1), x⟫_ℝ = (Q.symm x) k := by
    have h := Q.inner_map_map (EuclideanSpace.single k 1) (Q.symm x)
    rw [Q.apply_symm_apply, EuclideanSpace.inner_single_left, map_one, one_mul] at h
    exact h
  have hstep1 (a : Fin d) :
      (∑ j : Fin d,
        (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
          Q (EuclideanSpace.single j 1) c * A b c) *
        (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
          Q (EuclideanSpace.single j 1) c * B b c)) =
      ∑ c : Fin d,
        (∑ b : Fin d, Q (EuclideanSpace.single a 1) b * A b c) *
        (∑ b' : Fin d, Q (EuclideanSpace.single a 1) b' * B b' c) := by
    let ua : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun c ↦ ∑ b, Q (EuclideanSpace.single a 1) b * A b c
    let va : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun c ↦ ∑ b, Q (EuclideanSpace.single a 1) b * B b c
    have htu (j : Fin d) :
        (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
          Q (EuclideanSpace.single j 1) c * A b c) =
        ⟪Q (EuclideanSpace.single j 1), ua⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [ua, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have htv (j : Fin d) :
        (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
          Q (EuclideanSpace.single j 1) c * B b c) =
        ⟪Q (EuclideanSpace.single j 1), va⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [va, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [htu, htv, hQ_inner]
    have hdot : (∑ j : Fin d, (Q.symm ua) j * (Q.symm va) j) =
        ⟪Q.symm ua, Q.symm va⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hdot, Q.symm.inner_map_map, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [ua, va, RCLike.inner_apply, mul_comm]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans Finset.sum_comm
  let uc : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun b ↦ A b c
  let vc : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun b ↦ B b c
  have htu (a : Fin d) :
      (∑ b : Fin d, Q (EuclideanSpace.single a 1) b * A b c) =
        ⟪Q (EuclideanSpace.single a 1), uc⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [uc, RCLike.inner_apply, mul_comm]
  have htv (a : Fin d) :
      (∑ b : Fin d, Q (EuclideanSpace.single a 1) b * B b c) =
        ⟪Q (EuclideanSpace.single a 1), vc⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [vc, RCLike.inner_apply, mul_comm]
  simp_rw [htu, htv, hQ_inner]
  have hdot : (∑ a : Fin d, (Q.symm uc) a * (Q.symm vc) a) = ⟪Q.symm uc, Q.symm vc⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hdot, Q.symm.inner_map_map, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [uc, vc, RCLike.inner_apply, mul_comm]

private theorem lp_linear_comb_ae {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} (c : ι → ℝ) (f : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i : ι, c i • f i : Lp ℝ 2 μ) x = ∑ i : ι, c i * f i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : ι ↦ c i • f i),
    ae_all_iff.2 fun i : ι ↦ Lp.coeFn_smul (c i) (f i)] with x h1 h2
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [h2 i, Pi.smul_apply, smul_eq_mul]

private lemma measurePreserving_affine_restrict {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V) :
    MeasurePreserving g (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h := g.measurePreserving.restrict_preimage V.isOpen.measurableSet
  rwa [← hUV] at h

private theorem w1pPartialDerivL_pullVecAffineL_ae {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (u : SobolevH1Vec V) (a j : Fin d) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL j (pullVecAffineL g hUV u a) x =
        ∑ b : Fin d, ∑ c : Fin d,
          g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
            g.linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ)) c *
            w1pPartialDerivL c (u b) (g x) := by
  let Q := g.linearIsometryEquiv
  have hmp := measurePreserving_affine_restrict g hUV
  have hsum : w1pPartialDerivL j (pullVecAffineL g hUV u a) =
      ∑ b : Fin d, (Q (EuclideanSpace.single a (1 : ℝ)) b) •
        w1pPartialDerivL j (W1p.compAffineIsometryEquivL g hUV (u b)) := by
    rw [pullVecAffineL_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ map_smul _ _ _
  have hsum_ae : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL j (pullVecAffineL g hUV u a) x =
        ∑ b : Fin d, Q (EuclideanSpace.single a (1 : ℝ)) b *
          w1pPartialDerivL j (W1p.compAffineIsometryEquivL g hUV (u b)) x := by
    rw [hsum]
    exact lp_linear_comb_ae (fun b ↦ Q (EuclideanSpace.single a (1 : ℝ)) b)
      (fun b ↦ w1pPartialDerivL j (W1p.compAffineIsometryEquivL g hUV (u b)))
  have hcomp_ae (b : Fin d) : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL j (W1p.compAffineIsometryEquivL g hUV (u b)) x =
        ∑ c : Fin d, Q (EuclideanSpace.single j (1 : ℝ)) c *
          w1pPartialDerivL c (u b) (g x) := by
    filter_upwards [w1pPartialDerivL_apply_ae j (W1p.compAffineIsometryEquivL g hUV (u b)),
      W1p.gradient_compAffineIsometryEquivL_ae g hUV (u b),
      ae_all_iff.2 fun c : Fin d ↦
        hmp.quasiMeasurePreserving.ae (w1pPartialDerivL_apply_ae c (u b))] with x h1 h2 h3
    rw [h1, h2]
    have hinner : ⟪Q.symm (W1p.gradient (u b) (g x)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        ⟪W1p.gradient (u b) (g x), Q (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
      simpa [Q.apply_symm_apply] using
        (Q.inner_map_map (Q.symm (W1p.gradient (u b) (g x)))
          (EuclideanSpace.single j (1 : ℝ))).symm
    rw [hinner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc : w1pPartialDerivL c (u b) (g x) = W1p.gradient (u b) (g x) c := by
      simpa [EuclideanSpace.inner_single_right] using h3 c
    rw [hc, RCLike.inner_apply, conj_trivial]
  filter_upwards [hsum_ae, ae_all_iff.2 hcomp_ae] with x h1 h2
  rw [h1]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h2 b, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private theorem norm_sobolevGradL_sq_eq_integral {d : ℕ}
    (W : Opens (EuclideanSpace ℝ (Fin d))) (w : SobolevH1Vec W) :
    ‖sobolevGradL w‖ ^ 2 =
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ j : Fin d, (w1pPartialDerivL j (w a) x) ^ 2 := by
  have hint (a j : Fin d) : Integrable (fun x ↦ (w1pPartialDerivL j (w a) x) ^ 2)
      (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (w1pPartialDerivL j (w a))).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint a j]
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint a j, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sobolevGradL_apply, ← Lp.integral_norm_sq_eq_norm_sq (w1pPartialDerivL j (w a))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp [Real.norm_eq_abs, sq_abs])

/-- Covariant orthogonal pullback preserves the squared Frobenius `L²` gradient norm. -/
theorem norm_sobolevGradL_pullVecAffineL_sq {d : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V) (u : SobolevH1Vec V) :
    ‖sobolevGradL (pullVecAffineL g hUV u)‖ ^ 2 = ‖sobolevGradL u‖ ^ 2 := by
  let Q := g.linearIsometryEquiv
  have hmp := measurePreserving_affine_restrict g hUV
  rw [norm_sobolevGradL_sq_eq_integral U (pullVecAffineL g hUV u),
    norm_sobolevGradL_sq_eq_integral V u]
  have hpt : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      (∑ a : Fin d, ∑ j : Fin d, (w1pPartialDerivL j (pullVecAffineL g hUV u a) x) ^ 2) =
        ∑ b : Fin d, ∑ c : Fin d, (w1pPartialDerivL c (u b) (g x)) ^ 2 := by
    filter_upwards [ae_all_iff.2 fun a : Fin d ↦ ae_all_iff.2 fun j : Fin d ↦
      w1pPartialDerivL_pullVecAffineL_ae g hUV u a j] with x hx
    let M : Fin d → Fin d → ℝ := fun b c ↦ w1pPartialDerivL c (u b) (g x)
    have hL : (∑ a : Fin d, ∑ j : Fin d,
          (w1pPartialDerivL j (pullVecAffineL g hUV u a) x) ^ 2) =
        ∑ a : Fin d, ∑ j : Fin d,
          (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
            Q (EuclideanSpace.single j 1) c * M b c) *
          (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
            Q (EuclideanSpace.single j 1) c * M b c) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx a j, sq]
    rw [hL, frobenius_inner_ortho_conj Q M M]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [sq]
  rw [integral_congr_ae hpt]
  exact hmp.integral_comp g.toHomeomorph.measurableEmbedding
    (fun y ↦ ∑ b : Fin d, ∑ c : Fin d, (w1pPartialDerivL c (u b) y) ^ 2)

private theorem inner_sobolevSymmStrainL_eq_integral {d : ℕ}
    (W : Opens (EuclideanSpace ℝ (Fin d))) (w₁ w₂ : SobolevH1Vec W) :
    ⟪sobolevSymmStrainL w₁, sobolevSymmStrainL w₂⟫_ℝ =
      ∫ x in (W : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ j : Fin d,
          sobolevSymmStrainL w₁ a j x * sobolevSymmStrainL w₂ a j x := by
  have hint (a j : Fin d) : Integrable (fun x ↦ sobolevSymmStrainL w₁ a j x *
      sobolevSymmStrainL w₂ a j x) (volume.restrict (W : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp (sobolevSymmStrainL w₁ a j)).integrable_mul
      (Lp.memLp (sobolevSymmStrainL w₂ a j))
  rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint a j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint a j, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm])

private theorem sobolevSymmStrainL_apply_ae {d : ℕ}
    (W : Opens (EuclideanSpace ℝ (Fin d))) (w : SobolevH1Vec W) (b c : Fin d) :
    ∀ᵐ y ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))),
      sobolevSymmStrainL w b c y =
        (1 / 2 : ℝ) * (w1pPartialDerivL c (w b) y + w1pPartialDerivL b (w c) y) := by
  rw [sobolevSymmStrainL_apply]
  let f1 := w1pPartialDerivL c (w b)
  let f2 := w1pPartialDerivL b (w c)
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (f1 + f2), Lp.coeFn_add f1 f2] with y h1 h2
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, smul_eq_mul]

private theorem sobolevSymmStrainL_pullVecAffineL_ae {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (w : SobolevH1Vec V) (a j : Fin d) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      sobolevSymmStrainL (pullVecAffineL g hUV w) a j x =
        ∑ b : Fin d, ∑ c : Fin d,
          g.linearIsometryEquiv (EuclideanSpace.single a 1) b *
            g.linearIsometryEquiv (EuclideanSpace.single j 1) c *
            sobolevSymmStrainL w b c (g x) := by
  let Q := g.linearIsometryEquiv
  have hmp := measurePreserving_affine_restrict g hUV
  filter_upwards [sobolevSymmStrainL_apply_ae U (pullVecAffineL g hUV w) a j,
    w1pPartialDerivL_pullVecAffineL_ae g hUV w a j,
    w1pPartialDerivL_pullVecAffineL_ae g hUV w j a,
    ae_all_iff.2 fun b : Fin d ↦ ae_all_iff.2 fun c : Fin d ↦
      hmp.quasiMeasurePreserving.ae (sobolevSymmStrainL_apply_ae V w b c)] with x hU h1 h2 hw
  rw [hU, h1, h2]
  have hswap :
      (∑ b : Fin d, ∑ c : Fin d,
        Q (EuclideanSpace.single j 1) b * Q (EuclideanSpace.single a 1) c *
          w1pPartialDerivL c (w b) (g x)) =
      ∑ b : Fin d, ∑ c : Fin d,
        Q (EuclideanSpace.single a 1) b * Q (EuclideanSpace.single j 1) c *
          w1pPartialDerivL b (w c) (g x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hw b c]; ring

private theorem sobolevDivL_pullVecAffineL_ae {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (w : SobolevH1Vec V) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (pullVecAffineL g hUV w) x = sobolevDivL w (g x) := by
  let Q := g.linearIsometryEquiv
  have hmp := measurePreserving_affine_restrict g hUV
  have hsum_ae (W : Opens (EuclideanSpace ℝ (Fin d))) (w' : SobolevH1Vec W) :
      ∀ᵐ x ∂volume.restrict (W : Set (EuclideanSpace ℝ (Fin d))),
        sobolevDivL w' x = ∑ a : Fin d, w1pPartialDerivL a (w' a) x := by
    rw [sobolevDivL_apply]
    exact Lp.coeFn_fun_finsetSum Finset.univ (fun a : Fin d ↦ w1pPartialDerivL a (w' a))
  filter_upwards [hsum_ae U (pullVecAffineL g hUV w),
    hmp.quasiMeasurePreserving.ae (hsum_ae V w),
    ae_all_iff.2 fun a : Fin d ↦ w1pPartialDerivL_pullVecAffineL_ae g hUV w a a] with x h1 h2 h3
  rw [h1, h2]
  have h4 : (∑ a : Fin d, w1pPartialDerivL a (pullVecAffineL g hUV w a) x) =
      ∑ b : Fin d, ∑ c : Fin d,
        (∑ a : Fin d, Q (EuclideanSpace.single a 1) b * Q (EuclideanSpace.single a 1) c) *
          w1pPartialDerivL c (w b) (g x) := by
    calc (∑ a : Fin d, w1pPartialDerivL a (pullVecAffineL g hUV w a) x)
        = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            Q (EuclideanSpace.single a 1) b * Q (EuclideanSpace.single a 1) c *
              w1pPartialDerivL c (w b) (g x) := Finset.sum_congr rfl fun a _ ↦ h3 a
      _ = ∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d,
            Q (EuclideanSpace.single a 1) b * Q (EuclideanSpace.single a 1) c *
              w1pPartialDerivL c (w b) (g x) := Finset.sum_comm
      _ = ∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
            Q (EuclideanSpace.single a 1) b * Q (EuclideanSpace.single a 1) c *
              w1pPartialDerivL c (w b) (g x) :=
          Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by
          rw [Finset.sum_mul]
  rw [h4]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [ortho_sum_col Q]
  simp

private theorem inner_sobolevSymmStrainL_pullVecAffineL {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V) (u v : SobolevH1Vec V) :
    ⟪sobolevSymmStrainL (pullVecAffineL g hUV u),
      sobolevSymmStrainL (pullVecAffineL g hUV v)⟫_ℝ =
    ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ := by
  let Q := g.linearIsometryEquiv
  have hmp := measurePreserving_affine_restrict g hUV
  rw [inner_sobolevSymmStrainL_eq_integral U, inner_sobolevSymmStrainL_eq_integral V]
  have hpt : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      (∑ a : Fin d, ∑ j : Fin d,
        sobolevSymmStrainL (pullVecAffineL g hUV u) a j x *
          sobolevSymmStrainL (pullVecAffineL g hUV v) a j x) =
      ∑ b : Fin d, ∑ c : Fin d,
        sobolevSymmStrainL u b c (g x) * sobolevSymmStrainL v b c (g x) := by
    filter_upwards [ae_all_iff.2 fun a : Fin d ↦ ae_all_iff.2 fun j : Fin d ↦
        sobolevSymmStrainL_pullVecAffineL_ae g hUV u a j,
      ae_all_iff.2 fun a : Fin d ↦ ae_all_iff.2 fun j : Fin d ↦
        sobolevSymmStrainL_pullVecAffineL_ae g hUV v a j] with x hu hv
    let A : Fin d → Fin d → ℝ := fun b c ↦ sobolevSymmStrainL u b c (g x)
    let B : Fin d → Fin d → ℝ := fun b c ↦ sobolevSymmStrainL v b c (g x)
    have hL : (∑ a : Fin d, ∑ j : Fin d,
          sobolevSymmStrainL (pullVecAffineL g hUV u) a j x *
            sobolevSymmStrainL (pullVecAffineL g hUV v) a j x) =
        ∑ a : Fin d, ∑ j : Fin d,
          (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
            Q (EuclideanSpace.single j 1) c * A b c) *
          (∑ b : Fin d, ∑ c : Fin d, Q (EuclideanSpace.single a 1) b *
            Q (EuclideanSpace.single j 1) c * B b c) :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hu a j, hv a j]
    rw [hL, frobenius_inner_ortho_conj Q A B]
  rw [integral_congr_ae hpt]
  exact hmp.integral_comp g.toHomeomorph.measurableEmbedding
    (fun y ↦ ∑ b : Fin d, ∑ c : Fin d,
      sobolevSymmStrainL u b c y * sobolevSymmStrainL v b c y)

private theorem inner_sobolevDivL_pullVecAffineL {d : ℕ}
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V) (u v : SobolevH1Vec V) :
    ⟪sobolevDivL (pullVecAffineL g hUV u), sobolevDivL (pullVecAffineL g hUV v)⟫_ℝ =
      ⟪sobolevDivL u, sobolevDivL v⟫_ℝ := by
  have hmp := measurePreserving_affine_restrict g hUV
  rw [L2.inner_def, L2.inner_def]
  have hpt : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))),
      ⟪sobolevDivL (pullVecAffineL g hUV u) x, sobolevDivL (pullVecAffineL g hUV v) x⟫_ℝ =
        ⟪sobolevDivL u (g x), sobolevDivL v (g x)⟫_ℝ := by
    filter_upwards [sobolevDivL_pullVecAffineL_ae g hUV u,
      sobolevDivL_pullVecAffineL_ae g hUV v] with x h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hpt]
  exact hmp.integral_comp g.toHomeomorph.measurableEmbedding
    (fun y ↦ ⟪sobolevDivL u y, sobolevDivL v y⟫_ℝ)

/-- Covariant orthogonal pullback preserves `isotropicElasticBilin`. -/
theorem isotropicElasticBilin_pullVecAffineL {d : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (μ lam : ℝ) (u v : SobolevH1Vec V) :
    isotropicElasticBilin μ lam (pullVecAffineL g hUV u) (pullVecAffineL g hUV v) =
      isotropicElasticBilin μ lam u v := by
  have hL := isotropicElasticBilin_apply (Ω := U) μ lam
    (pullVecAffineL g hUV u) (pullVecAffineL g hUV v)
  have hR := isotropicElasticBilin_apply (Ω := V) μ lam u v
  rw [hL, hR, inner_sobolevSymmStrainL_pullVecAffineL g hUV u v,
    inner_sobolevDivL_pullVecAffineL g hUV u v]

end OrthogonalInvariance

end TauCeti.PDE
