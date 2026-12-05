/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HodgeStructure.MixedHodgeMonodromy
public import TauCeti.Geometry.Hodge.HodgeForm
public import TauCeti.Geometry.Hodge.WeightOne.Standard
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Nilpotent.Exp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schmid Nilpotent Orbits, Metric Asymptotics, and Hodge Determinant Bundles

Multivariable nilpotent orbits `ψ(z) = exp(∑ j, z j • N j) F^•` over `(Δ*)^r`, exact `sl₂`-orbit
scaling, Schmid's `(-log |q|)^a` asymptotics, Hodge determinant exponents, and ground models.
-/
public section
namespace PaperLib.AlgebraicGeometry.HodgeStructure
open LinearMap TauCeti.Hodge
open scoped DirectSum ComplexOrder Matrix

/-! ### 1. Punctured Polydiscs and Universal Covering Coordinates -/
/-- The punctured open unit disc `Δ* = {q ∈ ℂ | 0 < ‖q‖ < 1}`. -/
@[expose] def puncturedUnitDisc : Set ℂ := {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}

/-- The punctured polydisc `(Δ*)^r ⊆ ℂ^r`. -/
@[expose] def puncturedPolydisc (r : ℕ) : Set (Fin r → ℂ) := {q | ∀ j, q j ∈ puncturedUnitDisc}

/-- The product of upper half-planes `ℍ^r = {z ∈ ℂ^r | ∀ j, 0 < (z j).im}`. -/
@[expose] def upperHalfPolydisc (r : ℕ) : Set (Fin r → ℂ) := {z | ∀ j, 0 < (z j).im}

/-- The universal covering map `ℍ^r → (Δ*)^r`, `z ↦ (exp (2πi z_j))_j`. -/
@[expose] noncomputable def polydiscCover (r : ℕ) (z : Fin r → ℂ) (j : Fin r) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z j)

/-- Norm of a covering coordinate: `‖exp (2πi z_j)‖ = exp (-2π Im(z_j))`. -/
theorem norm_polydiscCover (r : ℕ) (z : Fin r → ℂ) (j : Fin r) : ‖polydiscCover r z j‖ =
    Real.exp (-2 * Real.pi * (z j).im) := by
  rw [polydiscCover, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- Logarithmic norm of a covering coordinate: `-log ‖exp (2πi z_j)‖ = 2π Im(z_j)`. -/
theorem neg_log_norm_polydiscCover (r : ℕ) (z : Fin r → ℂ) (j : Fin r) :
    -Real.log ‖polydiscCover r z j‖ = 2 * Real.pi * (z j).im := by
  rw [norm_polydiscCover, Real.log_exp]; ring

/-- Recovering `Im(z_j)` from `q_j = exp (2πi z_j)`. -/
theorem im_eq_neg_log_norm_polydiscCover_div (r : ℕ) (z : Fin r → ℂ) (j : Fin r) :
    (z j).im = -Real.log ‖polydiscCover r z j‖ / (2 * Real.pi) := by
  rw [neg_log_norm_polydiscCover, mul_div_cancel_left₀ _ (by positivity)]

/-- For any `q ∈ Δ*`, `-log ‖q‖ > 0`. -/
theorem neg_log_norm_pos_of_mem_puncturedUnitDisc {q : ℂ} (hq : q ∈ puncturedUnitDisc) :
    0 < -Real.log ‖q‖ := neg_pos.mpr (Real.log_neg hq.1 hq.2)

/-- The universal cover sends `ℍ^r` into `(Δ*)^r`. -/
theorem polydiscCover_mem {r : ℕ} {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r) :
    polydiscCover r z ∈ puncturedPolydisc r := fun j ↦ by
  rw [puncturedUnitDisc, Set.mem_ofPred_eq, norm_polydiscCover]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hz j])⟩

/-- `ℤ^r`-periodicity of `polydiscCover`. -/
theorem polydiscCover_add_int (r : ℕ) (z : Fin r → ℂ) (m : Fin r → ℤ) :
    polydiscCover r (fun j ↦ z j + (m j : ℂ)) = polydiscCover r z := by
  ext j; simp only [polydiscCover, mul_add, Complex.exp_add]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m j : ℂ) = (m j : ℂ) * (2 * Real.pi * Complex.I) by
    ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Surjectivity of `polydiscCover` from `ℍ^r` onto `(Δ*)^r`. -/
theorem exists_polydiscCover_eq {r : ℕ} {q : Fin r → ℂ} (hq : q ∈ puncturedPolydisc r) :
    ∃ z ∈ upperHalfPolydisc r, polydiscCover r z = q := by
  refine ⟨fun j ↦ Complex.log (q j) / (2 * Real.pi * Complex.I), fun j ↦ ?_, funext fun j ↦ ?_⟩
  · dsimp only; rw [show Complex.log (q j) / (2 * (Real.pi : ℂ) * Complex.I) =
        Complex.log (q j) * ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) * Complex.I) by
      rw [div_eq_mul_inv, mul_inv, Complex.inv_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_inv]; ring, Complex.mul_im, Complex.log_re]
    simpa [Complex.mul_re, Complex.mul_im, div_eq_mul_inv] using
      div_pos (neg_log_norm_pos_of_mem_puncturedUnitDisc (hq j)) (by positivity : 0 < 2 * Real.pi)
  · rw [polydiscCover, mul_div_cancel₀ _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]),
      Complex.exp_log (norm_pos_iff.mp (hq j).1)]

private theorem sqrt_zpow_sq_eq {r : ℕ} {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (a : Fin r → ℤ) : (∏ j : Fin r, (Real.sqrt (z j).im) ^ (a j)) ^ 2 =
      ∏ j : Fin r, (-Real.log ‖polydiscCover r z j‖ / (2 * Real.pi)) ^ (a j) :=
  (Finset.prod_pow ..).symm.trans <| Finset.prod_congr rfl fun j _ ↦ by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      Real.sq_sqrt (le_of_lt (hz j)), im_eq_neg_log_norm_polydiscCover_div]
section OrbitTheory
universe u v
variable {V : Type u} {Vℂ : Type v} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {r : ℕ}

/-! ### 2. Nilpotent Orbits and Real `Q`-Isometry Transport of Polarizations -/
private theorem isNilpotent_sum_smul {N : Fin r → Module.End ℂ Vℂ} (hN : ∀ j, IsNilpotent (N j))
    (hcomm : ∀ j k, Commute (N j) (N k)) (z : Fin r → ℂ) : IsNilpotent (∑ j : Fin r, z j • N j) :=
  Commute.isNilpotent_sum (fun j _ ↦ (hN j).smul (z j))
    (fun j k _ _ ↦ (hcomm j k).smul_left (z j) |>.smul_right (z k))
section NilpotentExp
variable [Module ℚ Vℂ]
/-- The exponential operator `exp(∑ j, z_j N_j)` of a multivariable nilpotent orbit. -/
@[expose] noncomputable def nilpotentOrbitExp (N : Fin r → Module.End ℂ Vℂ) (z : Fin r → ℂ) :
    Module.End ℂ Vℂ := IsNilpotent.exp (∑ j : Fin r, z j • N j)

/-- The nilpotent orbit filtration `ψ(z)^p = exp(∑ j, z_j N_j) (F^p)`. -/
@[expose] noncomputable def nilpotentOrbitFiltration (F : ℤ → Submodule ℂ Vℂ)
    (N : Fin r → Module.End ℂ Vℂ) (z : Fin r → ℂ) (p : ℤ) : Submodule ℂ Vℂ :=
  (F p).map (nilpotentOrbitExp N z)

/-- The Deligne canonical-extension section `ṽ(z) = exp(∑ j, z_j N_j) v` of a flat vector `v`. -/
@[expose] noncomputable def canonicalSection (N : Fin r → Module.End ℂ Vℂ) (z : Fin r → ℂ)
    (v : Vℂ) : Vℂ := nilpotentOrbitExp N z v

/-- `nilpotentOrbitExp N 0 = 1`. -/
@[simp] theorem nilpotentOrbitExp_zero (N : Fin r → Module.End ℂ Vℂ) :
    nilpotentOrbitExp N 0 = 1 := by simp [nilpotentOrbitExp]

/-- Multiplicativity `exp(∑ (z + w)_j N_j) = exp(∑ z_j N_j) * exp(∑ w_j N_j)`. -/
theorem nilpotentOrbitExp_add {N : Fin r → Module.End ℂ Vℂ} (hN : ∀ j, IsNilpotent (N j))
    (hcomm : ∀ j k, Commute (N j) (N k)) (z w : Fin r → ℂ) :
    nilpotentOrbitExp N (z + w) = nilpotentOrbitExp N z * nilpotentOrbitExp N w := by
  rw [nilpotentOrbitExp, show (∑ j, (z + w) j • N j) = (∑ j, z j • N j) + ∑ j, w j • N j by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp [add_smul],
    IsNilpotent.exp_add_of_commute (Commute.sum_left _ _ _ fun j _ ↦
      Commute.sum_right _ _ _ fun k _ ↦ (hcomm j k).smul_left (z j) |>.smul_right (w k))
      (isNilpotent_sum_smul hN hcomm z) (isNilpotent_sum_smul hN hcomm w)]; rfl

/-- `nilpotentOrbitExp N z` bundled as a `ℂ`-linear automorphism with inverse `exp(-∑ z_j N_j)`. -/
@[expose] noncomputable def nilpotentOrbitExpEquiv {N : Fin r → Module.End ℂ Vℂ}
    (hN : ∀ j, IsNilpotent (N j)) (hcomm : ∀ j k, Commute (N j) (N k)) (z : Fin r → ℂ) :
    Vℂ ≃ₗ[ℂ] Vℂ := LinearEquiv.ofLinearMap (nilpotentOrbitExp N z) (nilpotentOrbitExp N (-z))
  (by rw [← Module.End.mul_eq_comp, ← nilpotentOrbitExp_add hN hcomm, add_neg_cancel,
        nilpotentOrbitExp_zero]; rfl)
  (by rw [← Module.End.mul_eq_comp, ← nilpotentOrbitExp_add hN hcomm, neg_add_cancel,
        nilpotentOrbitExp_zero]; rfl)

/-- Monodromy transformation of a nilpotent orbit: `ψ(z + e_j) = exp(N_j) · ψ(z)`. -/
theorem nilpotentOrbitFiltration_monodromy (F : ℤ → Submodule ℂ Vℂ) {N : Fin r → Module.End ℂ Vℂ}
    (hN : ∀ j, IsNilpotent (N j)) (hcomm : ∀ j k, Commute (N j) (N k)) (z : Fin r → ℂ)
    (j : Fin r) (p : ℤ) : nilpotentOrbitFiltration F N (z + Pi.single j 1) p =
      (nilpotentOrbitFiltration F N z p).map (IsNilpotent.exp (N j)) := by
  rw [nilpotentOrbitFiltration, nilpotentOrbitFiltration, add_comm z,
    nilpotentOrbitExp_add hN hcomm, show nilpotentOrbitExp N (Pi.single j 1) = IsNilpotent.exp (N j)
      by simp [nilpotentOrbitExp, Pi.single_apply], Module.End.mul_eq_comp, Submodule.map_comp]
variable [IsScalarTower ℚ ℂ Vℂ]
private theorem qinv_smul_eq (k : ℕ) (u : Vℂ) :
    (k.factorial : ℚ)⁻¹ • u = (algebraMap ℚ ℂ (k.factorial : ℚ)⁻¹) • u := (algebraMap_smul ..).symm

/-- If each `N_j` commutes with `latticeConj hℂ`, then `exp(∑ x_j N_j)` is real for `x : ℝ^r`. -/
theorem commute_nilpotentOrbitExp_latticeConj_of_real {N : Fin r → Module.End ℂ Vℂ}
    (hN : ∀ j, IsNilpotent (N j)) (hcomm : ∀ j k, Commute (N j) (N k))
    (hreal : ∀ j v, N j (latticeConj hℂ v) = latticeConj hℂ (N j v)) (x : Fin r → ℝ) (v : Vℂ) :
    nilpotentOrbitExp N (fun j ↦ (x j : ℂ)) (latticeConj hℂ v) =
      latticeConj hℂ (nilpotentOrbitExp N (fun j ↦ (x j : ℂ)) v) := by
  let M : Module.End ℂ Vℂ := ∑ j, (x j : ℂ) • N j
  have hpow : ∀ k : ℕ, ∀ u, (M ^ k) (latticeConj hℂ u) = latticeConj hℂ ((M ^ k) u) :=
    Nat.rec (fun _ ↦ rfl) fun _ ih u ↦ by
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp only [M, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smulₛₗ,
        Complex.conj_ofReal, hreal]
  obtain ⟨d, hd⟩ := isNilpotent_sum_smul hN hcomm (fun j ↦ (x j : ℂ))
  rw [show nilpotentOrbitExp N (fun j ↦ (x j : ℂ)) =
    ∑ k ∈ Finset.range d, (k.factorial : ℚ)⁻¹ • (M ^ k) from IsNilpotent.exp_eq_sum hd]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, hpow]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [qinv_smul_eq, qinv_smul_eq, map_smulₛₗ, show starRingEnd ℂ (algebraMap ℚ ℂ
      (k.factorial : ℚ)⁻¹) = algebraMap ℚ ℂ (k.factorial : ℚ)⁻¹ by simp]

/-- If each `N_j` is `B`-skew-adjoint, then `nilpotentOrbitExp N z` preserves `B` for all `z`. -/
theorem bilinForm_nilpotentOrbitExp {B : LinearMap.BilinForm ℂ Vℂ} {N : Fin r → Module.End ℂ Vℂ}
    (hN : ∀ j, IsNilpotent (N j)) (hcomm : ∀ j k, Commute (N j) (N k))
    (hskew : ∀ j, IsSkewAdjoint B (N j)) (z : Fin r → ℂ) (u v : Vℂ) :
    B (nilpotentOrbitExp N z u) (nilpotentOrbitExp N z v) = B u v := by
  let M : Module.End ℂ Vℂ := ∑ j, z j • N j; have hMskew : IsSkewAdjoint B M := fun x y ↦ by
    simp only [M, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [smul_eq_mul, smul_eq_mul, ← mul_add, hskew j, mul_zero]
  obtain ⟨d, hd⟩ := isNilpotent_sum_smul hN hcomm z; let w := IsNilpotent.exp M v
  have hnp : ∀ m : ℕ, ((-M) ^ m) w = ((-1 : ℂ) ^ m) • (M ^ m) w := Nat.rec (by simp) fun _ ih ↦ by
    rw [pow_succ' (-M), pow_succ' M, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.neg_apply,
      ih, map_smul, ← neg_smul, pow_succ', neg_one_mul]
  change B (IsNilpotent.exp M u) w = B u v
  rw [show B (IsNilpotent.exp M u) w = B u (IsNilpotent.exp (-M) w) by
      rw [IsNilpotent.exp_eq_sum hd, IsNilpotent.exp_eq_sum (by rw [neg_pow, hd, mul_zero])]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [qinv_smul_eq, qinv_smul_eq, hnp k, map_smul, map_smul, LinearMap.smul_apply, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, bilinForm_pow_left hMskew k u w],
    show IsNilpotent.exp (-M) w = v by
      rw [← mul_apply_eq_comp, IsNilpotent.exp_neg_mul_exp_self ⟨d, hd⟩, one_apply_eq_self]]
end NilpotentExp
section Pushforward
variable {n : ℤ} {hs : HodgeStructure hℂ n}
/-- Pushforward of a Hodge structure along a real complex-linear automorphism `g`. -/
@[expose] noncomputable def hodgeStructurePushforward (hs : HodgeStructure hℂ n) (g : Vℂ ≃ₗ[ℂ] Vℂ)
    (hg : ∀ x, g (latticeConj hℂ x) = latticeConj hℂ (g x)) : HodgeStructure hℂ n :=
  hs.comap g.symm fun x ↦ g.injective <| by simpa using (hg (g.symm x)).symm

/-- The Hodge filtration of `hodgeStructurePushforward hs g hg` is `p ↦ (hs.F p).map g`. -/
theorem hodgeStructurePushforward_F (hs : HodgeStructure hℂ n) (g : Vℂ ≃ₗ[ℂ] Vℂ)
    (hg : ∀ x, g (latticeConj hℂ x) = latticeConj hℂ (g x)) (p : ℤ) :
    (hodgeStructurePushforward hs g hg).F p = (hs.F p).map g.toLinearMap := by
  ext x; simp only [hodgeStructurePushforward, HodgeStructureOn.comap_F, Submodule.mem_comap,
    Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun hx ↦ ⟨g.symm x, hx, g.apply_symm_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, g.symm_apply_apply]⟩
variable (P : Polarization hℂ hs) (g : Vℂ ≃ₗ[ℂ] Vℂ)
variable (hg : ∀ x, g (latticeConj hℂ x) = latticeConj hℂ (g x))
variable (hQ : ∀ x y, P.Q (g x) (g y) = P.Q x y)
/-- Pushforward of a `TauCeti.Hodge.Polarization` along a real `Q`-isometry `g`. -/
@[expose] noncomputable def polarizationPushforward :
    Polarization hℂ (hodgeStructurePushforward hs g hg) := ⟨P.Qint, by
    have hgc : ∀ x, g.symm (latticeConj hℂ x) = latticeConj hℂ (g.symm x) := fun x ↦
      g.injective <| by simpa using (hg (g.symm x)).symm
    have hQs : ∀ x y, IsBaseChange.bilinForm hℂ P.Qint (g.symm x) (g.symm y) =
        IsBaseChange.bilinForm hℂ P.Qint x y := fun x y ↦ by
      rw [← Polarization.Q_def]; simpa using (hQ (g.symm x) (g.symm y)).symm
    exact ⟨P.isPolarization.symm_weight, P.isPolarization.nondegenerate, fun p x hx y hy ↦ by
        rw [hodgeStructurePushforward, HodgeStructureOn.comap_F] at hx hy
        rw [← hQs]; exact P.isPolarization.orthogonal p _ hx _ hy, fun p x hx hx0 ↦ by
      rw [hodgeStructurePushforward, HodgeStructureOn.comap_piece] at hx
      simpa [← hgc, hQs] using P.isPolarization.positive p (g.symm x) hx (by simpa using hx0)⟩⟩

/-- Exact transport of the Hodge Hermitian form under a real `Q`-isometry. -/
theorem polarizationPushforward_hodgeForm (u v : Vℂ) :
    (polarizationPushforward P g hg hQ).hodgeForm u v = P.hodgeForm (g.symm u) (g.symm v) := by
  have hgc : ∀ x, g.symm (latticeConj hℂ x) = latticeConj hℂ (g.symm x) := fun x ↦
    g.injective <| by simpa using (hg (g.symm x)).symm
  rw [Polarization.hodgeForm_apply, Polarization.hodgeForm_apply, Polarization.Q_def,
    Polarization.Q_def, show (polarizationPushforward P g hg hQ).Qint = P.Qint from rfl,
    ← Polarization.Q_def, hodgeStructurePushforward, HodgeStructureOn.weilOperator_comap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_symm, hgc]
  simpa [g.apply_symm_apply] using hQ (hs.weilOperator (latticeConj hℂ (g.symm u))) (g.symm v)

/-- The real-valued squared Hodge norm `‖v‖_P² = Re(h_P(v, v))`. -/
@[expose] noncomputable def hodgeNormSq (v : Vℂ) : ℝ := (P.hodgeForm v v).re

/-- `hodgeNormSq P v ≥ 0`. -/
theorem hodgeNormSq_nonneg (v : Vℂ) : 0 ≤ hodgeNormSq P v :=
  (Complex.le_def.mp (P.hodgeForm_self_nonneg v)).1

/-- `hodgeNormSq P v > 0` for every nonzero `v`. -/
theorem hodgeNormSq_pos {v : Vℂ} (hv : v ≠ 0) : 0 < hodgeNormSq P v :=
  (Complex.lt_def.mp (P.hodgeForm_self_pos hv)).1

/-- Scaling law: `‖c • v‖_P² = ‖c‖² * ‖v‖_P²`. -/
theorem hodgeNormSq_smul (c : ℂ) (v : Vℂ) : hodgeNormSq P (c • v) = ‖c‖ ^ 2 * hodgeNormSq P v := by
  rw [hodgeNormSq, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, show c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq], Complex.re_ofReal_mul]; rfl

/-- Exact transport of the squared Hodge norm under a real `Q`-isometry. -/
theorem polarizationPushforward_hodgeNormSq (v : Vℂ) :
    hodgeNormSq (polarizationPushforward P g hg hQ) v = hodgeNormSq P (g.symm v) :=
  congrArg Complex.re (polarizationPushforward_hodgeForm P g hg hQ v v)
end Pushforward

/-! ### 3. Multivariable `sl₂`-Orbit Scaling Semigroup -/
/-- Joint integer multi-weight eigenspace `V_a = ⋂_j ker(Y_j - a_j · id)` for `a : Fin r → ℤ`. -/
@[expose] def jointWeightEigenspace (Y : Fin r → Module.End ℂ Vℂ) (a : Fin r → ℤ) :
    Submodule ℂ Vℂ := ⨅ j : Fin r, Module.End.eigenspace (Y j) (a j : ℂ)

/-- Membership criterion for `jointWeightEigenspace`. -/
theorem mem_jointWeightEigenspace_iff {Y : Fin r → Module.End ℂ Vℂ} {a : Fin r → ℤ} {v : Vℂ} :
    v ∈ jointWeightEigenspace Y a ↔ ∀ j, Y j v = (a j : ℂ) • v := by simp [jointWeightEigenspace]

/-- Predicate that `Vℂ` is spanned by the joint integer weight eigenspaces of `Y`. -/
@[expose] def IsJointWeightSplit (Y : Fin r → Module.End ℂ Vℂ) : Prop :=
  ⨆ a : Fin r → ℤ, jointWeightEigenspace Y a = ⊤

private theorem eq_of_jointWeightSplit {Y : Fin r → Module.End ℂ Vℂ} (hsplit : IsJointWeightSplit Y)
    {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : ℂ →+* ℂ} {f g : Vℂ →ₛₗ[σ] W}
    (h : ∀ a u, u ∈ jointWeightEigenspace Y a → f u = g u) : f = g := by
  rw [← sub_eq_zero, ← LinearMap.ker_eq_top, eq_top_iff, ← hsplit]
  exact iSup_le fun a u hu ↦ LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h a u hu))

private theorem jointWeight_mem_of_sum_mem {Y : Fin r → Module.End ℂ Vℂ} {U : Submodule ℂ Vℂ}
    (hU : ∀ j, U.map (Y j) ≤ U) : ∀ (t : Finset (Fin r → ℤ)) (f : (Fin r → ℤ) → Vℂ),
      (∀ c ∈ t, f c ∈ jointWeightEigenspace Y c) → (∑ c ∈ t, f c) ∈ U → ∀ a ∈ t, f a ∈ U := by
  classical
  exact fun t ↦ Finset.induction_on t (fun _ _ _ _ h ↦ by simp at h) fun b t hb ih f hf hmem a ha ↦
    let ht : ∀ d ∈ t, f d ∈ U := fun d hd ↦ by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp (show d ≠ b from fun h ↦ hb (h ▸ hd))
      let f' : (Fin r → ℤ) → Vℂ := fun c ↦ (((c j - b j : ℤ) : ℂ)) • f c
      have hsum' : ∑ c ∈ t, f' c = (Y j - (b j : ℂ) • 1) (∑ c ∈ insert b t, f c) := by
        rw [Finset.sum_insert hb, map_add, map_sum, show (Y j - (b j : ℂ) • 1) (f b) = 0 by
          simp [mem_jointWeightEigenspace_iff.mp (hf b (Finset.mem_insert_self _ _)) j], zero_add]
        exact Finset.sum_congr rfl fun c hc ↦ by
          simp [f', mem_jointWeightEigenspace_iff.mp (hf c (Finset.mem_insert_of_mem hc)) j,
            ← sub_smul]
      have hsm := U.smul_mem (((d j - b j : ℤ) : ℂ))⁻¹ <| ih f'
        (fun c hc ↦ Submodule.smul_mem _ _ (hf c (Finset.mem_insert_of_mem hc)))
        (hsum' ▸ Submodule.sub_mem U (hU j ⟨_, hmem, rfl⟩) (U.smul_mem _ hmem)) d hd
      rwa [show f' d = (((d j - b j : ℤ) : ℂ)) • f d from rfl, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast sub_ne_zero.mpr hj), one_smul] at hsm
    (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ by
      rw [Finset.sum_insert hb] at hmem; simpa using U.sub_mem hmem (Submodule.sum_mem U ht)) (ht a)

/-- Independence of joint integer weight eigenspaces over `ℂ`. -/
theorem iSupIndep_jointWeightEigenspace (Y : Fin r → Module.End ℂ Vℂ) :
    iSupIndep (jointWeightEigenspace Y) := by
  classical
  rw [iSupIndep_def]; intro a; rw [disjoint_iff, eq_bot_iff]; rintro v ⟨hva, hv_rest⟩
  rw [SetLike.mem_coe, show (⨆ (b : Fin r → ℤ) (_ : b ≠ a), jointWeightEigenspace Y b) =
      ⨆ b : {b : Fin r → ℤ // b ≠ a}, jointWeightEigenspace Y b.1 from iSup_subtype',
    Submodule.mem_iSup_iff_exists_dfinsupp] at hv_rest
  obtain ⟨g, hgv⟩ := hv_rest; let t : Finset (Fin r → ℤ) := g.support.image Subtype.val
  have hat : a ∉ t := by simp [t]
  let f : (Fin r → ℤ) → Vℂ := fun c ↦ if h : c = a then -v else (g ⟨c, h⟩ : Vℂ)
  have hsum : ∑ c ∈ t, f c = v := by
    rw [← hgv, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, Finset.sum_image (by simp)]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [f, b.2]
  have hneg : -v ∈ (⊥ : Submodule ℂ Vℂ) := by
    simpa [f] using jointWeight_mem_of_sum_mem (U := ⊥) (fun _ ↦ by simp) (insert a t) f
      (fun c hc ↦ by rcases Finset.mem_insert.mp hc with rfl | hct
                     · simpa [f] using Submodule.neg_mem _ hva
                     · simp [f, show c ≠ a from fun h ↦ hat (h ▸ hct)])
      (by rw [Finset.sum_insert hat, hsum]; simp [f]) a (Finset.mem_insert_self _ _)
  exact (Submodule.mem_bot ℂ).mpr (neg_eq_zero.mp ((Submodule.mem_bot ℂ).mp hneg))

/-- Internal direct sum `Vℂ = ⨁ a, V_a` for a jointly weight-split family `Y`. -/
theorem isInternal_jointWeightEigenspace {Y : Fin r → Module.End ℂ Vℂ}
    (hsplit : IsJointWeightSplit Y) : DirectSum.IsInternal (jointWeightEigenspace Y) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_jointWeightEigenspace _) hsplit
section SplitOps
variable (Y : Fin r → Module.End ℂ Vℂ) (hsplit : IsJointWeightSplit Y)
private noncomputable abbrev jointWeightEquiv := LinearEquiv.ofBijective
  (DirectSum.coeLinearMap (jointWeightEigenspace Y)) (isInternal_jointWeightEigenspace hsplit)

private theorem jointWeightEquiv_symm_of_mem {a : Fin r → ℤ} {v : Vℂ}
    (hv : v ∈ jointWeightEigenspace Y a) : (LinearEquiv.ofBijective (DirectSum.coeLinearMap
      (jointWeightEigenspace Y)) (isInternal_jointWeightEigenspace hsplit)).symm v =
      DirectSum.lof ℂ (Fin r → ℤ) (fun c ↦ ↥(jointWeightEigenspace Y c)) a ⟨v, hv⟩ :=
  (jointWeightEquiv Y hsplit).injective <| by
    rw [(jointWeightEquiv Y hsplit).apply_symm_apply]; symm
    change DirectSum.coeLinearMap _ (DirectSum.of _ a ⟨v, hv⟩) = v; simp [DirectSum.coeLinearMap_of]

/-- The canonical projection `π_a : Vℂ →ₗ[ℂ] Vℂ` onto `V_a`. -/
@[expose] noncomputable def jointWeightProj (a : Fin r → ℤ) : Module.End ℂ Vℂ :=
  (jointWeightEigenspace Y a).subtype ∘ₗ DirectSum.component ℂ (Fin r → ℤ)
    (fun b ↦ ↥(jointWeightEigenspace Y b)) a ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap
      (jointWeightEigenspace Y)) (isInternal_jointWeightEigenspace hsplit)).symm.toLinearMap

/-- `jointWeightProj Y hsplit a v` lies in `jointWeightEigenspace Y a`. -/
theorem jointWeightProj_mem (a : Fin r → ℤ) (v : Vℂ) :
    jointWeightProj Y hsplit a v ∈ jointWeightEigenspace Y a :=
  (DirectSum.component ℂ (Fin r → ℤ) (fun b ↦ ↥(jointWeightEigenspace Y b)) a _).2

/-- On `v ∈ V_b`, `jointWeightProj` acts as `v` if `b = a` and `0` otherwise. -/
theorem jointWeightProj_apply_of_mem (a b : Fin r → ℤ) {v : Vℂ} (hv : v ∈ jointWeightEigenspace Y b)
    : jointWeightProj Y hsplit a v = if b = a then v else 0 := by
  simp only [jointWeightProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.coe_subtype, jointWeightEquiv_symm_of_mem Y hsplit hv]
  change (DirectSum.component ℂ (Fin r → ℤ) (fun c ↦ ↥(jointWeightEigenspace Y c)) a
    (DirectSum.lof ℂ (Fin r → ℤ) (fun c ↦ ↥(jointWeightEigenspace Y c)) b ⟨v, hv⟩)).1 = _
  rw [DirectSum.component.of]; split_ifs with h <;> [subst h; skip] <;> rfl

/-- The multivariable scaling operator `g(y)` acting on `V_a` by `∏_j (√(y_j))^(-a_j)`. -/
@[expose] noncomputable def multiWeightScale (y : Fin r → ℝ) : Module.End ℂ Vℂ :=
  DirectSum.toModule ℂ (Fin r → ℤ) Vℂ (fun a ↦ (((∏ j : Fin r, (Real.sqrt (y j)) ^ (-a j) : ℝ) : ℂ)
    • (jointWeightEigenspace Y a).subtype)) ∘ₗ (LinearEquiv.ofBijective (DirectSum.coeLinearMap
      (jointWeightEigenspace Y)) (isInternal_jointWeightEigenspace hsplit)).symm.toLinearMap

/-- Action of `multiWeightScale` on a joint eigenvector `v ∈ V_a`. -/
theorem multiWeightScale_apply_of_mem (y : Fin r → ℝ) {a : Fin r → ℤ} {v : Vℂ}
    (hv : v ∈ jointWeightEigenspace Y a) : multiWeightScale Y hsplit y v =
      ((∏ j : Fin r, (Real.sqrt (y j)) ^ (-a j) : ℝ) : ℂ) • v := by
  simp only [multiWeightScale, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    jointWeightEquiv_symm_of_mem Y hsplit hv]; rw [DirectSum.toModule_lof]; rfl

/-- Inverse scaling `g(y⁻¹)` on `y ∈ ℝ_{>0}^r` acts on `V_a` by `∏_j (√(y_j))^(a_j)`. -/
theorem multiWeightScale_inv_apply_of_mem {y : Fin r → ℝ} (hy : ∀ j, 0 < y j) {a : Fin r → ℤ}
    {v : Vℂ} (hv : v ∈ jointWeightEigenspace Y a) : multiWeightScale Y hsplit (fun j ↦ (y j)⁻¹) v =
      ((∏ j : Fin r, (Real.sqrt (y j)) ^ (a j) : ℝ) : ℂ) • v := by
  rw [multiWeightScale_apply_of_mem Y hsplit _ hv]; congr 2; exact Finset.prod_congr rfl fun j _ ↦
    let _ := hy j; by rw [Real.sqrt_inv, inv_zpow, zpow_neg, inv_inv]

private theorem multiWeightScale_comp_id {y₁ y₂ : Fin r → ℝ}
    (h12 : ∀ j, Real.sqrt (y₁ j) * Real.sqrt (y₂ j) = 1) :
    multiWeightScale Y hsplit y₁ ∘ₗ multiWeightScale Y hsplit y₂ = LinearMap.id :=
  eq_of_jointWeightSplit hsplit fun a u hu ↦ by
    change multiWeightScale Y hsplit y₁ (multiWeightScale Y hsplit y₂ u) = u
    rw [multiWeightScale_apply_of_mem Y hsplit y₂ hu, map_smul,
      multiWeightScale_apply_of_mem Y hsplit y₁ hu, smul_smul, ← Complex.ofReal_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ ↦ by
        rw [← mul_zpow, mul_comm, h12 j, one_zpow], Complex.ofReal_one, one_smul]

/-- `multiWeightScale` bundled as a `ℂ`-linear automorphism for `y ∈ ℝ_{>0}^r`. -/
@[expose] noncomputable def multiWeightScaleEquiv {y : Fin r → ℝ} (hy : ∀ j, 0 < y j) :
    Vℂ ≃ₗ[ℂ] Vℂ := LinearEquiv.ofLinearMap (multiWeightScale Y hsplit y)
  (multiWeightScale Y hsplit fun j ↦ (y j)⁻¹)
  (by exact multiWeightScale_comp_id Y hsplit fun j ↦ by rw [Real.sqrt_inv, mul_inv_cancel₀
        (Real.sqrt_ne_zero'.mpr (hy j))])
  (by exact multiWeightScale_comp_id Y hsplit fun j ↦ by rw [Real.sqrt_inv, inv_mul_cancel₀
        (Real.sqrt_ne_zero'.mpr (hy j))])
end SplitOps
/-- If each `Y_j` is real, then `multiWeightScale` commutes with `latticeConj hℂ`. -/
theorem commute_multiWeightScale_latticeConj {Y : Fin r → Module.End ℂ Vℂ}
    (hsplit : IsJointWeightSplit Y)
    (hYreal : ∀ j v, Y j (latticeConj hℂ v) = latticeConj hℂ (Y j v))
    {y : Fin r → ℝ} (hy : ∀ j, 0 < y j) (v : Vℂ) : multiWeightScale Y hsplit y (latticeConj hℂ v) =
      latticeConj hℂ (multiWeightScale Y hsplit y v) := let _ := hy
  DFunLike.congr_fun (eq_of_jointWeightSplit hsplit (f := (multiWeightScale Y hsplit y).comp
      (latticeConj hℂ)) (g := (latticeConj hℂ).comp (multiWeightScale Y hsplit y)) fun a u hu ↦ by
    change multiWeightScale Y hsplit y (latticeConj hℂ u) =
      latticeConj hℂ (multiWeightScale Y hsplit y u)
    rw [multiWeightScale_apply_of_mem Y hsplit y (mem_jointWeightEigenspace_iff.mpr fun j ↦ by
        rw [hYreal j u, mem_jointWeightEigenspace_iff.mp hu j, map_smulₛₗ, map_intCast]),
      multiWeightScale_apply_of_mem Y hsplit y hu, map_smulₛₗ, Complex.conj_ofReal]) v

/-- If each `Y_j` is `B`-skew-adjoint, then `multiWeightScale Y hsplit y` preserves `B`. -/
theorem bilinForm_multiWeightScale {B : LinearMap.BilinForm ℂ Vℂ} {Y : Fin r → Module.End ℂ Vℂ}
    (hsplit : IsJointWeightSplit Y) (hYskew : ∀ j, IsSkewAdjoint B (Y j))
    {y : Fin r → ℝ} (hy : ∀ j, 0 < y j) (u v : Vℂ) :
    B (multiWeightScale Y hsplit y u) (multiWeightScale Y hsplit y v) = B u v :=
  DFunLike.congr_fun (DFunLike.congr_fun (eq_of_jointWeightSplit hsplit
    (f := B.compl₁₂ (multiWeightScale Y hsplit y) (multiWeightScale Y hsplit y)) (g := B)
    fun a x hx ↦ eq_of_jointWeightSplit hsplit fun b w hw ↦ by
      change B (multiWeightScale Y hsplit y x) (multiWeightScale Y hsplit y w) = B x w
      rw [multiWeightScale_apply_of_mem Y hsplit y hx, multiWeightScale_apply_of_mem Y hsplit y hw,
        map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      by_cases hab : ∀ j, a j + b j = 0
      · rw [← mul_assoc, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Finset.prod_eq_one
          fun j _ ↦ by rw [← zpow_add₀ (Real.sqrt_ne_zero'.mpr (hy j)),
            show -b j + -a j = -(a j + b j) by ring, hab j, neg_zero, zpow_zero],
          Complex.ofReal_one, one_mul]
      · push Not at hab; obtain ⟨j, hj⟩ := hab; have hsk := hYskew j x w
        rw [mem_jointWeightEigenspace_iff.mp hx j, mem_jointWeightEigenspace_iff.mp hw j, map_smul,
          LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← add_mul] at hsk
        rw [(mul_eq_zero.mp hsk).resolve_left (by exact_mod_cast hj), mul_zero, mul_zero]) u) v

/-- Conjugation law `g(y) ∘ N_k = y_k · N_k ∘ g(y)` for commuting `sl₂`-triples. -/
theorem multiWeightScale_comp_N {t : Fin r → EndTriple ℂ Vℂ} (ht : ∀ j, IsSl2Triple (t j))
    (hcomm : ∀ j k, j ≠ k → CommuteTriples (t j) (t k))
    (hsplit : IsJointWeightSplit (fun j ↦ (t j).Y)) {y : Fin r → ℝ} (hy : ∀ j, 0 < y j)
    (k : Fin r) : multiWeightScale (fun j ↦ (t j).Y) hsplit y ∘ₗ (t k).N =
      ((y k : ℂ) • (t k).N) ∘ₗ multiWeightScale (fun j ↦ (t j).Y) hsplit y :=
  eq_of_jointWeightSplit hsplit fun a u hu ↦ by
    let Y := fun j ↦ (t j).Y; change multiWeightScale Y hsplit y ((t k).N u) =
      (y k : ℂ) • (t k).N (multiWeightScale Y hsplit y u)
    rw [multiWeightScale_apply_of_mem Y hsplit y (mem_jointWeightEigenspace_iff.mpr fun j ↦ by
          split_ifs with hjk
          · subst hjk; simpa [mem_weightEigenspace_iff] using (ht j).N_mem_weightEigenspace (w := 0)
              (mem_weightEigenspace_iff.mpr <| by simpa using mem_jointWeightEigenspace_iff.mp hu j)
          · rw [← mul_apply_eq_comp, (hcomm j k hjk).2.2.2.1.eq, mul_apply_eq_comp,
              mem_jointWeightEigenspace_iff.mp hu j, map_smul] :
          (t k).N u ∈ jointWeightEigenspace Y (fun j ↦ if j = k then a k - 2 else a j)),
      multiWeightScale_apply_of_mem Y hsplit y hu, map_smul, smul_smul, ← Complex.ofReal_mul]
    congr 2; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), ← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun _ h ↦ by simp [Finset.ne_of_mem_erase h])
    simp only [↓reduceIte]; rw [show -(a k - 2) = (2 : ℤ) + (-a k) by ring,
      zpow_add₀ (Real.sqrt_ne_zero'.mpr (hy k)), show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      zpow_natCast, Real.sq_sqrt (le_of_lt (hy k))]

/-- Exponential conjugation `g(y) ∘ exp(i ∑ N_k) = exp(i ∑ y_k N_k) ∘ g(y)`. -/
theorem multiWeightScale_comp_exp_I [Module ℚ Vℂ] {t : Fin r → EndTriple ℂ Vℂ}
    (ht : ∀ j, IsSl2Triple (t j)) (hcomm : ∀ j k, j ≠ k → CommuteTriples (t j) (t k))
    (hN : ∀ j, IsNilpotent (t j).N) (hsplit : IsJointWeightSplit (fun j ↦ (t j).Y))
    {y : Fin r → ℝ} (hy : ∀ j, 0 < y j) :
    multiWeightScale (fun j ↦ (t j).Y) hsplit y ∘ₗ
        nilpotentOrbitExp (fun j ↦ (t j).N) (fun _ ↦ Complex.I) =
      nilpotentOrbitExp (fun j ↦ (t j).N) (fun j ↦ (y j : ℂ) * Complex.I) ∘ₗ
        multiWeightScale (fun j ↦ (t j).Y) hsplit y := (Module.End.commute_exp_left_of_commute
    (isNilpotent_sum_smul hN (fun j k ↦ if h : j = k then h ▸ .refl _ else (hcomm j k h).1) _)
    (isNilpotent_sum_smul hN (fun j k ↦ if h : j = k then h ▸ .refl _ else (hcomm j k h).1) _)
    (LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        have hk := DFunLike.congr_fun (multiWeightScale_comp_N ht hcomm hsplit hy k) v
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hk
        rw [hk, smul_smul, mul_comm])).symm

/-- Any subspace `U` stabilized by every `Y_j` is preserved by `multiWeightScale Y hsplit y`. -/
theorem map_multiWeightScale_eq_self {Y : Fin r → Module.End ℂ Vℂ}
    (hsplit : IsJointWeightSplit Y) {U : Submodule ℂ Vℂ} (hU : ∀ j, U.map (Y j) ≤ U)
    {y : Fin r → ℝ} (hy : ∀ j, 0 < y j) : U.map (multiWeightScale Y hsplit y) = U := by
  classical
  have hle : ∀ y' : Fin r → ℝ, U.map (multiWeightScale Y hsplit y') ≤ U := fun y' _ ⟨u, hu, h⟩ ↦ by
    subst h; let e := jointWeightEquiv Y hsplit
    have h1 : u = ∑ a ∈ (e.symm u).support, jointWeightProj Y hsplit a u := by
      conv_lhs => rw [← e.apply_symm_apply u, ← DirectSum.sum_support_of (e.symm u)]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        change DirectSum.coeLinearMap _ _ = _; rw [DirectSum.coeLinearMap_of]; rfl
    rw [h1, map_sum]; exact Submodule.sum_mem U fun a ha ↦ by
      rw [multiWeightScale_apply_of_mem Y hsplit y' (jointWeightProj_mem Y hsplit a u)]
      exact U.smul_mem _ (jointWeight_mem_of_sum_mem hU _ (fun c ↦ jointWeightProj Y hsplit c u)
        (fun c _ ↦ jointWeightProj_mem Y hsplit c u) (h1 ▸ hu) a ha)
  exact le_antisymm (hle y) fun u hu ↦ ⟨multiWeightScale Y hsplit (fun j ↦ (y j)⁻¹) u,
    hle _ ⟨u, hu, rfl⟩, by simpa [multiWeightScaleEquiv] using
      (multiWeightScaleEquiv Y hsplit hy).apply_symm_apply u⟩

/-! ### 4. Schmid's Nilpotent Orbit Polarization and Metric Asymptotics -/

/-- Explicit predicate for a polarized `sl₂`-orbit datum `(P₀, (N_j, Y_j, N_j⁺)_j)`. -/
@[expose] def IsPolarizedSl2Orbit {n : ℤ} {hs₀ : HodgeStructure hℂ n}
    (P₀ : Polarization hℂ hs₀) (t : Fin r → EndTriple ℂ Vℂ) : Prop :=
  (∀ j, IsSl2Triple (t j)) ∧ (∀ j, IsNilpotent (t j).N) ∧
  (∀ j k, j ≠ k → CommuteTriples (t j) (t k)) ∧ IsJointWeightSplit (fun j ↦ (t j).Y) ∧
  (∀ j x, (t j).N (latticeConj hℂ x) = latticeConj hℂ ((t j).N x)) ∧
  (∀ j x, (t j).Y (latticeConj hℂ x) = latticeConj hℂ ((t j).Y x)) ∧
  (∀ j, IsSkewAdjoint P₀.Q (t j).N) ∧ (∀ j, IsSkewAdjoint P₀.Q (t j).Y)

/-- A 1-variable weight-split endomorphism `Y` yields a `Fin 1`-indexed joint weight splitting. -/
theorem isJointWeightSplit_of_isWeightSplit {Y : Module.End ℂ Vℂ} {w : ℤ}
    (hsplit : IsWeightSplit Y w) : IsJointWeightSplit (fun _ : Fin 1 ↦ Y) := by
  rw [IsJointWeightSplit, eq_top_iff, ← hsplit]
  exact iSup_le fun k ↦ le_iSup_of_le (fun _ ↦ k - w) fun v hv ↦
    mem_jointWeightEigenspace_iff.mpr fun _ ↦ mem_weightEigenspace_iff.mp hv

/-- Any single real `Q`-skew-adjoint weight-split `sl₂`-triple yields a 1-variable orbit datum. -/
theorem isPolarizedSl2Orbit_one [FiniteDimensional ℂ Vℂ] {n w : ℤ} {hs₀ : HodgeStructure hℂ n}
    (P₀ : Polarization hℂ hs₀) {t : EndTriple ℂ Vℂ} (ht : IsSl2Triple t)
    (hsplit : IsWeightSplit t.Y w) (hNreal : ∀ x, t.N (latticeConj hℂ x) = latticeConj hℂ (t.N x))
    (hYreal : ∀ x, t.Y (latticeConj hℂ x) = latticeConj hℂ (t.Y x))
    (hNskew : IsSkewAdjoint P₀.Q t.N) (hYskew : IsSkewAdjoint P₀.Q t.Y) :
    IsPolarizedSl2Orbit P₀ (fun _ : Fin 1 ↦ t) :=
  ⟨fun _ ↦ ht, fun _ ↦ ht.isNilpotent_N hsplit, fun j k h ↦ (h (Subsingleton.elim j k)).elim,
    isJointWeightSplit_of_isWeightSplit hsplit, fun _ ↦ hNreal, fun _ ↦ hYreal,
    fun _ ↦ hNskew, fun _ ↦ hYskew⟩

private theorem exists_active_jointWeights [FiniteDimensional ℂ Vℂ]
    (Y : Fin r → Module.End ℂ Vℂ) (hsplit : IsJointWeightSplit Y) :
    ∃ S : Finset (Fin r → ℤ), ∀ v : Vℂ, v = ∑ a ∈ S, jointWeightProj Y hsplit a v := by
  classical
  let b := Module.finBasis ℂ Vℂ; let e := jointWeightEquiv Y hsplit
  refine ⟨Finset.univ.biUnion fun i ↦ (e.symm (b i)).support, fun v ↦ ?_⟩
  simpa [LinearMap.sum_apply] using DFunLike.congr_fun (b.ext fun i ↦ by
    simp only [LinearMap.id_apply, LinearMap.sum_apply]
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))]
    · conv_lhs => rw [← e.apply_symm_apply (b i), ← DirectSum.sum_support_of (e.symm (b i))]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        change DirectSum.coeLinearMap _ _ = _; rw [DirectSum.coeLinearMap_of]; rfl
    · intro a _ ha; change ((e.symm (b i) a : ↥(jointWeightEigenspace Y a)) : Vℂ) = 0
      rw [DFinsupp.notMem_support_iff.mp ha]; rfl : (LinearMap.id : Vℂ →ₗ[ℂ] Vℂ) =
      ∑ a ∈ (Finset.univ.biUnion fun i ↦ (e.symm (b i)).support), jointWeightProj Y hsplit a) v

/-- Characterization of `W(N, w)_{w + a}` via joint weight projections `π_b` of an `sl₂`-triple. -/
theorem mem_monodromyWeightFiltration_iff_jointWeightProj [FiniteDimensional ℂ Vℂ]
    {t : EndTriple ℂ Vℂ} (ht : IsSl2Triple t) {w : ℤ} (hsplit : IsWeightSplit t.Y w)
    (hN : IsNilpotent t.N := ht.isNilpotent_N hsplit) (a : ℤ) (v : Vℂ) :
    v ∈ monodromyWeightFiltration t.N hN w (w + a) ↔ ∀ b : ℤ, a < b →
      jointWeightProj (fun _ : Fin 1 ↦ t.Y) (isJointWeightSplit_of_isWeightSplit hsplit)
        (fun _ ↦ b) v = 0 := by
  let hj := isJointWeightSplit_of_isWeightSplit hsplit
  rw [← sl2WeightFiltration_eq_monodromyWeightFiltration ht hsplit hN]
  refine ⟨fun hv b hab ↦ LinearMap.mem_ker.mp ((iSup₂_le fun k hk u hu ↦ LinearMap.mem_ker.mpr <| by
    rw [jointWeightProj_apply_of_mem _ hj _ _ (mem_jointWeightEigenspace_iff.mpr fun _ ↦
      mem_weightEigenspace_iff.mp hu)]
    simp [show (fun _ : Fin 1 ↦ k - w) ≠ (fun _ ↦ b) from fun h ↦ by
      have := congrFun h 0; omega] : sl2WeightFiltration t.Y w (w + a) ≤
      LinearMap.ker (jointWeightProj (fun _ : Fin 1 ↦ t.Y) hj (fun _ ↦ b))) hv), fun hvan ↦ ?_⟩
  obtain ⟨S, hS⟩ := exists_active_jointWeights (fun _ : Fin 1 ↦ t.Y) hj
  rw [hS v]; exact Submodule.sum_mem _ fun c _ ↦ by
    by_cases hca : c 0 ≤ a
    · exact (le_iSup_of_le (w + c 0) (le_iSup_of_le (by omega) le_rfl) :
        weightEigenspace t.Y w (w + c 0) ≤ sl2WeightFiltration t.Y w (w + a)) <|
        mem_weightEigenspace_iff.mpr (by simpa [add_sub_cancel_left] using
          mem_jointWeightEigenspace_iff.mp (jointWeightProj_mem _ hj c v) 0)
    · rw [show c = fun _ ↦ c 0 from funext fun j ↦ by rw [Fin.eq_zero j], hvan (c 0) (by omega)]
      exact Submodule.zero_mem _

private theorem hodgeNormSq_sum_le {ι : Type*} {n : ℤ} {hs₀ : HodgeStructure hℂ n}
    (P₀ : Polarization hℂ hs₀) (s : Finset ι) (f : ι → Vℂ) :
    hodgeNormSq P₀ (∑ k ∈ s, f k) ≤ (2 ^ s.card : ℝ) * ∑ k ∈ s, hodgeNormSq P₀ (f k) := by
  classical
  exact Finset.induction_on s (by simp [hodgeNormSq]) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hpar : hodgeNormSq P₀ (f a + ∑ k ∈ s, f k) + hodgeNormSq P₀ (f a - ∑ k ∈ s, f k) =
        2 * hodgeNormSq P₀ (f a) + 2 * hodgeNormSq P₀ (∑ k ∈ s, f k) := by
      simp only [hodgeNormSq, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        Complex.add_re, Complex.sub_re]; ring
    nlinarith [hodgeNormSq_nonneg P₀ (f a - ∑ k ∈ s, f k), hodgeNormSq_nonneg P₀ (f a),
      (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ s.card)]

private theorem exists_hermitian_weight_equiv [FiniteDimensional ℂ Vℂ] {n : ℤ}
    {hs₀ : HodgeStructure hℂ n} (P₀ : Polarization hℂ hs₀) {Y : Fin r → Module.End ℂ Vℂ}
    (hsplit : IsJointWeightSplit Y) {S : Finset (Fin r → ℤ)}
    (hS : ∀ v : Vℂ, v = ∑ a ∈ S, jointWeightProj Y hsplit a v) (L : Vℂ ≃ₗ[ℂ] Vℂ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ u : Vℂ,
      c * (∑ a ∈ S, hodgeNormSq P₀ (L (jointWeightProj Y hsplit a u))) ≤ hodgeNormSq P₀ (L u) ∧
      hodgeNormSq P₀ (L u) ≤ C * (∑ a ∈ S, hodgeNormSq P₀ (L (jointWeightProj Y hsplit a u))) := by
  let d := Module.finrank ℂ Vℂ; by_cases hd : d = 0
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun u ↦ by
      rw [@Subsingleton.elim _ (Module.finrank_zero_iff.mp hd) u 0]; simp [hodgeNormSq]⟩
  · let b : Module.Basis (Fin d) ℂ Vℂ := Module.finBasis ℂ Vℂ
    have hcont : ∀ T : Vℂ →ₗ[ℂ] Vℂ,
        Continuous (fun x : Fin d → ℂ ↦ hodgeNormSq P₀ (T (b.equivFun.symm x))) := fun T ↦ by
      rw [show (fun x : Fin d → ℂ ↦ hodgeNormSq P₀ (T (b.equivFun.symm x))) = fun x ↦
          ∑ k : Fin d, ∑ i : Fin d, (star (x i) * x k * P₀.hodgeForm (T (b i)) (T (b k))).re from
        funext fun x ↦ by
          rw [hodgeNormSq, show T (b.equivFun.symm x) = ∑ i : Fin d, x i • T (b i) by
            rw [b.equivFun_symm_apply, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul ..,
            map_sum, Complex.re_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [map_sum, LinearMap.sum_apply, Complex.re_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
                ← mul_assoc, mul_comm (x k)]; rfl]; fun_prop
    let q₁ : (Fin d → ℂ) → ℝ := fun x ↦ hodgeNormSq P₀ (L (b.equivFun.symm x))
    let q₂ : (Fin d → ℂ) → ℝ := fun x ↦
      ∑ a ∈ S, hodgeNormSq P₀ (L (jointWeightProj Y hsplit a (b.equivFun.symm x)))
    have hq₂ : ∀ {x}, x ≠ 0 → 0 < q₂ x := fun {x} hx ↦
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ hodgeNormSq_nonneg P₀ _) fun h0 ↦ hx <| by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hodgeNormSq_nonneg P₀ _).mp h0.symm
        exact b.equivFun.symm.injective <| (by
          rw [hS (b.equivFun.symm x)]; refine Finset.sum_eq_zero fun a ha ↦ by_contra fun hne ↦ ?_
          have hp := hodgeNormSq_pos P₀ (show L (jointWeightProj Y hsplit a _) ≠ 0 from
            fun hL ↦ hne (L.injective (hL.trans (map_zero L).symm))); linarith [hall a ha] :
          b.equivFun.symm x = 0).trans (map_zero _).symm
    have hfc : ContinuousOn (fun x ↦ q₁ x / q₂ x) (Metric.sphere 0 1) :=
      (hcont L.toLinearMap).continuousOn.div (by
        have : ∀ a ∈ S, Continuous (fun x ↦ hodgeNormSq P₀ ((L.toLinearMap ∘ₗ
          jointWeightProj Y hsplit a) (b.equivFun.symm x))) := fun a _ ↦ hcont _
        exact (by change Continuous (fun x ↦ ∑ a ∈ S, _); fun_prop : Continuous q₂).continuousOn)
        fun x hx ↦ ne_of_gt (hq₂ fun h0 ↦ by simp [h0] at hx)
    have hne : (Metric.sphere (0 : Fin d → ℂ) 1).Nonempty :=
      ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hd⟩ (1 : ℂ), by simp [Pi.norm_single]⟩
    obtain ⟨xm, hxmK, hmin⟩ := (isCompact_sphere (0 : Fin d → ℂ) 1).exists_isMinOn hne hfc
    obtain ⟨xM, hxMK, hmax⟩ := (isCompact_sphere (0 : Fin d → ℂ) 1).exists_isMaxOn hne hfc
    have hxm : xm ≠ 0 := fun h0 ↦ by simp [h0] at hxmK
    refine ⟨q₁ xm / q₂ xm, q₁ xM / q₂ xM, div_pos (hodgeNormSq_pos P₀ fun h0 ↦ hxm <|
      b.equivFun.symm.injective ((L.injective (h0.trans (map_zero L).symm)).trans
        (map_zero _).symm)) (hq₂ hxm), hmin hxMK, fun u ↦ ?_⟩; by_cases hu : u = 0
    · subst hu; simp [hodgeNormSq]
    · let x := b.equivFun u; have hnx : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦
        hu (b.equivFun.injective (h0.trans (map_zero _).symm))
      let y : Fin d → ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hyK : y ∈ Metric.sphere (0 : Fin d → ℂ) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ (ne_of_gt hnx)]
      have hrat : q₁ y / q₂ y = q₁ x / q₂ x := by
        simp only [q₁, q₂, y, map_smul, hodgeNormSq_smul, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, ← Finset.mul_sum]; exact mul_div_mul_left _ _ (ne_of_gt (by positivity))
      have hx : x ≠ 0 := norm_pos_iff.mp hnx
      rw [show hodgeNormSq P₀ (L u) = q₁ x by simp only [q₁, x, LinearEquiv.symm_apply_apply],
        show ∑ a ∈ S, hodgeNormSq P₀ (L (jointWeightProj Y hsplit a u)) = q₂ x by
          simp only [q₂, x, LinearEquiv.symm_apply_apply]]
      exact ⟨(le_div_iff₀ (hq₂ hx)).mp (hrat ▸ hmin hyK),
        (div_le_iff₀ (hq₂ hx)).mp (hrat ▸ hmax hyK)⟩

private theorem sum_hodgeNormSq_multiWeightScale_inv {n : ℤ} {hs₀ : HodgeStructure hℂ n}
    (P₀ : Polarization hℂ hs₀) {Y : Fin r → Module.End ℂ Vℂ} (hsplit : IsJointWeightSplit Y)
    (L : Vℂ ≃ₗ[ℂ] Vℂ) (S : Finset (Fin r → ℤ)) {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (v : Vℂ) : (∑ a ∈ S, hodgeNormSq P₀ (L (jointWeightProj Y hsplit a
        (multiWeightScale Y hsplit (fun j ↦ ((z j).im)⁻¹) v)))) =
      ∑ a ∈ S, (∏ j : Fin r, (-Real.log ‖polydiscCover r z j‖ / (2 * Real.pi)) ^ (a j)) *
        hodgeNormSq P₀ (L (jointWeightProj Y hsplit a v)) := Finset.sum_congr rfl fun a _ ↦ by
  rw [show jointWeightProj Y hsplit a (multiWeightScale Y hsplit (fun j ↦ ((z j).im)⁻¹) v) =
      ((∏ j : Fin r, (Real.sqrt (z j).im) ^ (a j) : ℝ) : ℂ) • jointWeightProj Y hsplit a v from
    DFunLike.congr_fun (eq_of_jointWeightSplit hsplit
      (f := jointWeightProj Y hsplit a ∘ₗ multiWeightScale Y hsplit (fun j ↦ ((z j).im)⁻¹))
      (g := ((∏ j : Fin r, (Real.sqrt (z j).im) ^ (a j) : ℝ) : ℂ) • jointWeightProj Y hsplit a)
      fun b u hu ↦ by
        change jointWeightProj Y hsplit a (multiWeightScale Y hsplit (fun j ↦ ((z j).im)⁻¹) u) =
          ((∏ j : Fin r, (Real.sqrt (z j).im) ^ (a j) : ℝ) : ℂ) • jointWeightProj Y hsplit a u
        rw [multiWeightScale_inv_apply_of_mem Y hsplit hz hu, map_smul,
          jointWeightProj_apply_of_mem Y hsplit a b hu]; split_ifs with hba <;>
          [subst hba; simp]; rfl) v,
    map_smul, hodgeNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, sqrt_zpow_sq_eq hz]

private theorem commute_N_of_orbit {n : ℤ} {hs₀ : HodgeStructure hℂ n}
    {P₀ : Polarization hℂ hs₀} {t : Fin r → EndTriple ℂ Vℂ} (horb : IsPolarizedSl2Orbit P₀ t)
    (j k : Fin r) : Commute (t j).N (t k).N :=
  if h : j = k then h ▸ .refl _ else (horb.2.2.1 j k h).1

private theorem one_var_weight_extract [FiniteDimensional ℂ Vℂ] {w : ℤ} {t : EndTriple ℂ Vℂ}
    (ht : IsSl2Triple t) (hsplit : IsWeightSplit t.Y w) {S : Finset (Fin 1 → ℤ)}
    (hS : ∀ u, u = ∑ c ∈ S, jointWeightProj (fun _ : Fin 1 ↦ t.Y)
      (isJointWeightSplit_of_isWeightSplit hsplit) c u) {a : ℤ} {v : Vℂ}
    (hv_mem : v ∈ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a))
    (hv_not : v ∉ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a - 1)) :
    let hj := isJointWeightSplit_of_isWeightSplit hsplit
    (∀ b : ℤ, a < b → jointWeightProj (fun _ : Fin 1 ↦ t.Y) hj (fun _ ↦ b) v = 0) ∧
    jointWeightProj (fun _ : Fin 1 ↦ t.Y) hj (fun _ ↦ a) v ≠ 0 ∧ (fun _ : Fin 1 ↦ a) ∈ S := by
  let hN := ht.isNilpotent_N hsplit; let hj := isJointWeightSplit_of_isWeightSplit hsplit
  have hvan := (mem_monodromyWeightFiltration_iff_jointWeightProj ht hsplit hN a v).mp hv_mem
  have hne : jointWeightProj (fun _ : Fin 1 ↦ t.Y) hj (fun _ ↦ a) v ≠ 0 := fun h0 ↦ hv_not <| by
    rw [show w + a - 1 = w + (a - 1) by ring,
      mem_monodromyWeightFiltration_iff_jointWeightProj ht hsplit hN (a - 1) v]
    exact fun b hb ↦ if hba : b = a then hba ▸ h0 else hvan b (by omega)
  refine ⟨hvan, hne, by_contra fun hnot ↦ hne ?_⟩
  have h0 := congrArg (jointWeightProj (fun _ : Fin 1 ↦ t.Y) hj (fun _ ↦ a)) (hS v)
  rw [map_sum] at h0; exact h0.trans <| Finset.sum_eq_zero fun c hc ↦ by
    rw [jointWeightProj_apply_of_mem _ hj _ _ (jointWeightProj_mem _ hj c v)]
    simp [show c ≠ (fun _ : Fin 1 ↦ a) from fun h ↦ hnot (h ▸ hc)]

private theorem one_var_zpow_sum_bounds {S : Finset (Fin 1 → ℤ)} {g : (Fin 1 → ℤ) → ℝ}
    (hg : ∀ b, 0 ≤ g b) {a : ℤ} (ha : (fun _ : Fin 1 ↦ a) ∈ S)
    (hvan : ∀ b : ℤ, a < b → g (fun _ ↦ b) = 0) {z : Fin 1 → ℂ} (hz : 1 ≤ (z 0).im) :
    let y : ℝ := -Real.log ‖polydiscCover 1 z 0‖ / (2 * Real.pi); let κ : ℝ := (2 * Real.pi)⁻¹ ^ a
    g (fun _ ↦ a) * κ * (-Real.log ‖polydiscCover 1 z 0‖) ^ a ≤ ∑ b ∈ S, y ^ (b 0) * g b ∧
    (∑ b ∈ S, y ^ (b 0) * g b) ≤ (∑ b ∈ S, g b) * κ * (-Real.log ‖polydiscCover 1 z 0‖) ^ a := by
  intro y κ; have hy : 1 ≤ y := by
    rwa [show y = (z 0).im from (im_eq_neg_log_norm_polydiscCover_div _ _ _).symm]
  have hpi : y ^ a = κ * (-Real.log ‖polydiscCover 1 z 0‖) ^ a := by
    rw [show y = (-Real.log ‖polydiscCover 1 z 0‖) * (2 * Real.pi)⁻¹ from div_eq_mul_inv ..,
      mul_zpow, mul_comm]
  refine ⟨?_, ?_⟩
  · have h := Finset.single_le_sum (f := fun b : Fin 1 → ℤ ↦ y ^ (b 0) * g b)
      (fun b _ ↦ mul_nonneg (zpow_nonneg (by linarith) _) (hg b)) ha
    rw [hpi] at h; convert h using 1; ring
  · have h1 : (∑ b ∈ S, y ^ (b 0) * g b) ≤ y ^ a * ∑ b ∈ S, g b := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ ↦ by
        by_cases hba : b 0 ≤ a
        · exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ hy hba) (hg b)
        · rw [show b = fun _ ↦ b 0 from funext fun j ↦ by rw [Fin.eq_zero j],
            hvan (b 0) (by omega), mul_zero, mul_zero]
    rw [hpi] at h1; convert h1 using 1; ring
section OrbitExp
variable [Module ℚ Vℂ]
section MultiOrbit
variable {n : ℤ} {hs₀ : HodgeStructure hℂ n}
variable (P₀ : Polarization hℂ hs₀) (t : Fin r → EndTriple ℂ Vℂ) (horb : IsPolarizedSl2Orbit P₀ t)
/-- The real `Q`-isometry `g_z = exp(∑ x_j N_j) ∘ g(y)` transporting `(i,…,i)` to `z ∈ ℍ^r`. -/
@[expose] noncomputable def orbitRealIsometry (z : Fin r → ℂ) (hz : z ∈ upperHalfPolydisc r) :
    Vℂ ≃ₗ[ℂ] Vℂ := (multiWeightScaleEquiv (fun j ↦ (t j).Y) horb.2.2.2.1 hz).trans
  (nilpotentOrbitExpEquiv horb.2.1 (fun j k ↦ if h : j = k then h ▸ .refl _ else
    (horb.2.2.1 j k h).1) (fun j ↦ ((z j).re : ℂ)))

/-- Exact pullback of `canonicalSection N z v` under `(orbitRealIsometry z)⁻¹`. -/
theorem orbitRealIsometry_symm_canonicalSection {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (v : Vℂ) : (orbitRealIsometry P₀ t horb z hz).symm (canonicalSection (fun j ↦ (t j).N) z v) =
      canonicalSection (fun j ↦ (t j).N) (fun _ ↦ Complex.I)
        (multiWeightScale (fun j ↦ (t j).Y) horb.2.2.2.1 (fun j ↦ ((z j).im)⁻¹) v) := by
  let g := multiWeightScaleEquiv (fun j ↦ (t j).Y) horb.2.2.2.1 hz
  change g.symm (nilpotentOrbitExp (fun j ↦ (t j).N) (fun j ↦ -((z j).re : ℂ)) _) = _
  rw [show nilpotentOrbitExp (fun j ↦ (t j).N) (fun j ↦ -((z j).re : ℂ))
        (canonicalSection (fun j ↦ (t j).N) z v) =
      nilpotentOrbitExp (fun j ↦ (t j).N) (fun j ↦ ((z j).im : ℂ) * Complex.I) v by
    rw [canonicalSection, ← mul_apply_eq_comp, ← nilpotentOrbitExp_add horb.2.1
      (commute_N_of_orbit horb)]
    congr 2; ext j; simp only [Pi.add_apply]; linear_combination -Complex.re_add_im (z j)]
  refine g.injective ?_; rw [g.apply_symm_apply]; change _ = (multiWeightScale (fun j ↦ (t j).Y)
    horb.2.2.2.1 (fun j ↦ (z j).im) ∘ₗ nilpotentOrbitExp (fun j ↦ (t j).N) (fun _ ↦ Complex.I)) _
  rw [multiWeightScale_comp_exp_I horb.1 horb.2.2.1 horb.2.1 horb.2.2.2.1 hz, LinearMap.comp_apply]
  exact congrArg _ (g.apply_symm_apply v).symm
variable [IsScalarTower ℚ ℂ Vℂ]
private theorem orbitRealIsometry_conj {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r) (x : Vℂ) :
    orbitRealIsometry P₀ t horb z hz (latticeConj hℂ x) =
      latticeConj hℂ (orbitRealIsometry P₀ t horb z hz x) := by
  change nilpotentOrbitExp (fun j ↦ (t j).N) (fun j ↦ ((z j).re : ℂ))
      (multiWeightScale (fun j ↦ (t j).Y) horb.2.2.2.1 (fun j ↦ (z j).im) (latticeConj hℂ x)) = _
  rw [commute_multiWeightScale_latticeConj horb.2.2.2.1 horb.2.2.2.2.2.1 hz,
    commute_nilpotentOrbitExp_latticeConj_of_real horb.2.1 (commute_N_of_orbit horb)
      horb.2.2.2.2.1]; rfl

/-- The pure Hodge structure `ψ(z)` along a polarized `sl₂`-orbit for `z ∈ ℍ^r`. -/
@[expose] noncomputable def nilpotentOrbitHodgeStructure (z : Fin r → ℂ)
    (hz : z ∈ upperHalfPolydisc r) : HodgeStructure hℂ n :=
  hodgeStructurePushforward hs₀ (orbitRealIsometry P₀ t horb z hz)
    (by exact orbitRealIsometry_conj P₀ t horb hz)

/-- The filtration of `nilpotentOrbitHodgeStructure` equals `exp(∑ z_j N_j) Flim^p`. -/
theorem nilpotentOrbitHodgeStructure_F (Flim : ℤ → Submodule ℂ Vℂ)
    (hF₀ : ∀ p, hs₀.F p = nilpotentOrbitFiltration Flim (fun j ↦ (t j).N) (fun _ ↦ Complex.I) p)
    (hFlimY : ∀ p j, (Flim p).map (t j).Y ≤ Flim p) {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (p : ℤ) : (nilpotentOrbitHodgeStructure P₀ t horb z hz).F p =
      nilpotentOrbitFiltration Flim (fun j ↦ (t j).N) z p := by
  rw [nilpotentOrbitHodgeStructure, hodgeStructurePushforward_F, hF₀ p, nilpotentOrbitFiltration,
    nilpotentOrbitFiltration, ← Submodule.map_comp,
    show (orbitRealIsometry P₀ t horb z hz).toLinearMap ∘ₗ
        nilpotentOrbitExp (fun j ↦ (t j).N) (fun _ ↦ Complex.I) =
      nilpotentOrbitExp (fun j ↦ (t j).N) z ∘ₗ
        multiWeightScale (fun j ↦ (t j).Y) horb.2.2.2.1 (fun j ↦ (z j).im) by
      change (nilpotentOrbitExp (fun j ↦ (t j).N) (fun j ↦ ((z j).re : ℂ)) ∘ₗ
        multiWeightScale (fun j ↦ (t j).Y) horb.2.2.2.1 (fun j ↦ (z j).im)) ∘ₗ _ = _
      rw [LinearMap.comp_assoc, multiWeightScale_comp_exp_I horb.1 horb.2.2.1 horb.2.1 horb.2.2.2.1
        hz, ← LinearMap.comp_assoc]; congr 1
      rw [← Module.End.mul_eq_comp, ← nilpotentOrbitExp_add horb.2.1 (commute_N_of_orbit horb)]
      exact congrArg _ (funext fun j ↦ by simp [Complex.re_add_im]),
    Submodule.map_comp, map_multiWeightScale_eq_self horb.2.2.2.1 (hFlimY p) hz]

private theorem orbitRealIsometry_Q {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r) (x y : Vℂ) :
    P₀.Q (orbitRealIsometry P₀ t horb z hz x) (orbitRealIsometry P₀ t horb z hz y) = P₀.Q x y :=
  (bilinForm_nilpotentOrbitExp horb.2.1 (commute_N_of_orbit horb) horb.2.2.2.2.2.2.1
    (fun j ↦ ((z j).re : ℂ)) _ _).trans
    (bilinForm_multiWeightScale horb.2.2.2.1 horb.2.2.2.2.2.2.2 hz x y)

/-- The transported polarization `P(z)` along a polarized `sl₂`-orbit for `z ∈ ℍ^r`. -/
@[expose] noncomputable def nilpotentOrbitPolarization (z : Fin r → ℂ)
    (hz : z ∈ upperHalfPolydisc r) :
    Polarization hℂ (nilpotentOrbitHodgeStructure P₀ t horb z hz) :=
  polarizationPushforward P₀ (orbitRealIsometry P₀ t horb z hz)
    (by exact orbitRealIsometry_conj P₀ t horb hz) (by exact orbitRealIsometry_Q P₀ t horb hz)

/-- Flat-section Hodge norm formula: `‖v‖_{P(z)}² = ‖g(y)⁻¹ exp(-∑ x_j N_j) v‖_{P₀}²`. -/
theorem nilpotentOrbitPolarization_hodgeNormSq_flat {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (v : Vℂ) : hodgeNormSq (nilpotentOrbitPolarization P₀ t horb z hz) v =
      hodgeNormSq P₀ (multiWeightScale (fun j ↦ (t j).Y) horb.2.2.2.1 (fun j ↦ ((z j).im)⁻¹)
        (nilpotentOrbitExp (fun j ↦ (t j).N) (fun j ↦ -((z j).re : ℂ)) v)) := by
  dsimp only [nilpotentOrbitPolarization, nilpotentOrbitHodgeStructure]
  rw [polarizationPushforward_hodgeNormSq]; rfl

/-- Canonical-section Hodge norm formula (independent of `Re(z)`). -/
theorem nilpotentOrbitPolarization_hodgeNormSq_canonical {z : Fin r → ℂ}
    (hz : z ∈ upperHalfPolydisc r) (v : Vℂ) :
    hodgeNormSq (nilpotentOrbitPolarization P₀ t horb z hz)
        (canonicalSection (fun j ↦ (t j).N) z v) =
      hodgeNormSq P₀ (canonicalSection (fun j ↦ (t j).N) (fun _ ↦ Complex.I)
        (multiWeightScale (fun j ↦ (t j).Y) horb.2.2.2.1 (fun j ↦ ((z j).im)⁻¹) v)) := by
  dsimp only [nilpotentOrbitPolarization, nilpotentOrbitHodgeStructure]
  rw [polarizationPushforward_hodgeNormSq, orbitRealIsometry_symm_canonicalSection P₀ t horb hz v]

/-- Exact logarithmic norm formula on a pure joint weight eigenvector `v ∈ V_a`. -/
theorem hodgeNormSq_canonicalSection_of_mem_jointWeight {z : Fin r → ℂ}
    (hz : z ∈ upperHalfPolydisc r) {a : Fin r → ℤ} {v : Vℂ}
    (hv : v ∈ jointWeightEigenspace (fun j ↦ (t j).Y) a) :
    hodgeNormSq (nilpotentOrbitPolarization P₀ t horb z hz)
        (canonicalSection (fun j ↦ (t j).N) z v) =
      (∏ j : Fin r, (-Real.log ‖polydiscCover r z j‖ / (2 * Real.pi)) ^ (a j)) *
        hodgeNormSq P₀ (canonicalSection (fun j ↦ (t j).N) (fun _ ↦ Complex.I) v) := by
  rw [nilpotentOrbitPolarization_hodgeNormSq_canonical P₀ t horb hz v,
    multiWeightScale_inv_apply_of_mem _ horb.2.2.2.1 hz hv, canonicalSection, map_smul,
    ← canonicalSection, hodgeNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sqrt_zpow_sq_eq hz]

/-- **Multivariable Schmid Nilpotent Orbit Metric Asymptotics** on `(Δ*)^r`. -/
theorem schmid_canonicalSection_normSq_bounds_polydisc [FiniteDimensional ℂ Vℂ] :
    ∃ (S : Finset (Fin r → ℤ)) (c C : ℝ), 0 < c ∧ c ≤ C ∧
      ∀ (v : Vℂ) (z : Fin r → ℂ) (hz : z ∈ upperHalfPolydisc r),
        c * (∑ a ∈ S, (∏ j : Fin r, (-Real.log ‖polydiscCover r z j‖ / (2 * Real.pi)) ^ (a j)) *
            hodgeNormSq P₀ (canonicalSection (fun j ↦ (t j).N) (fun _ ↦ Complex.I)
              (jointWeightProj (fun j ↦ (t j).Y) horb.2.2.2.1 a v))) ≤
          hodgeNormSq (nilpotentOrbitPolarization P₀ t horb z hz)
            (canonicalSection (fun j ↦ (t j).N) z v) ∧
        hodgeNormSq (nilpotentOrbitPolarization P₀ t horb z hz)
            (canonicalSection (fun j ↦ (t j).N) z v) ≤
          C * (∑ a ∈ S, (∏ j : Fin r, (-Real.log ‖polydiscCover r z j‖ / (2 * Real.pi)) ^ (a j)) *
            hodgeNormSq P₀ (canonicalSection (fun j ↦ (t j).N) (fun _ ↦ Complex.I)
              (jointWeightProj (fun j ↦ (t j).Y) horb.2.2.2.1 a v))) := by
  obtain ⟨S, hS⟩ := exists_active_jointWeights (fun j ↦ (t j).Y) horb.2.2.2.1
  let L := nilpotentOrbitExpEquiv horb.2.1 (commute_N_of_orbit horb) (fun _ ↦ Complex.I)
  obtain ⟨c, C, hc, hle, hbd⟩ := exists_hermitian_weight_equiv P₀ horb.2.2.2.1 hS L
  refine ⟨S, c, C, hc, hle, fun v z hz ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd (multiWeightScale (fun j ↦ (t j).Y) horb.2.2.2.1
    (fun j ↦ ((z j).im)⁻¹) v)
  rw [sum_hodgeNormSq_multiWeightScale_inv P₀ horb.2.2.2.1 L S hz v] at hlo hhi
  rw [nilpotentOrbitPolarization_hodgeNormSq_canonical P₀ t horb hz v]; exact ⟨hlo, hhi⟩
end MultiOrbit
section OneVarAsymptotics
variable [FiniteDimensional ℂ Vℂ] {n w : ℤ} {hs₀ : HodgeStructure hℂ n}
variable (P₀ : Polarization hℂ hs₀) {t : EndTriple ℂ Vℂ} (ht : IsSl2Triple t)
variable (hsplit : IsWeightSplit t.Y w) (horb : IsPolarizedSl2Orbit P₀ (fun _ : Fin 1 ↦ t))
/-- **1-Variable Schmid Nilpotent Orbit Metric Asymptotics (Canonical-Extension Section)**. -/
theorem schmid_canonicalSection_normSq_asymptotics {a : ℤ} {v : Vℂ}
    (hv_mem : v ∈ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a))
    (hv_not : v ∉ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a - 1)) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (z : Fin 1 → ℂ) (hz : 1 ≤ (z 0).im),
      let hz' : z ∈ upperHalfPolydisc 1 := fun j ↦ by
        rw [Fin.eq_zero j]; exact lt_of_lt_of_le zero_lt_one hz
      c * (-Real.log ‖polydiscCover 1 z 0‖) ^ a ≤
        hodgeNormSq (nilpotentOrbitPolarization P₀ (fun _ : Fin 1 ↦ t) horb z hz')
          (canonicalSection (fun _ : Fin 1 ↦ t.N) z v) ∧
      hodgeNormSq (nilpotentOrbitPolarization P₀ (fun _ : Fin 1 ↦ t) horb z hz')
          (canonicalSection (fun _ : Fin 1 ↦ t.N) z v) ≤
        C * (-Real.log ‖polydiscCover 1 z 0‖) ^ a := by
  let hj := isJointWeightSplit_of_isWeightSplit hsplit
  obtain ⟨S, hS⟩ := exists_active_jointWeights (fun _ : Fin 1 ↦ t.Y) hj
  obtain ⟨hvan, hne, ha⟩ := one_var_weight_extract ht hsplit hS hv_mem hv_not
  let L := nilpotentOrbitExpEquiv horb.2.1 (commute_N_of_orbit horb) (fun _ ↦ Complex.I)
  obtain ⟨c₀, C₀, hc₀, hle₀, hbd⟩ := exists_hermitian_weight_equiv P₀ hj hS L
  let f : (Fin 1 → ℤ) → ℝ := fun b ↦
    hodgeNormSq P₀ (L (jointWeightProj (fun _ : Fin 1 ↦ t.Y) hj b v))
  have hwp : 0 < f (fun _ ↦ a) :=
    hodgeNormSq_pos P₀ fun h0 ↦ hne (L.injective (h0.trans (map_zero _).symm))
  have hwl : f (fun _ ↦ a) ≤ ∑ b ∈ S, f b :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ hodgeNormSq_nonneg P₀ _) ha
  let κ : ℝ := (2 * Real.pi)⁻¹ ^ a; have hκ : 0 < κ := zpow_pos (inv_pos.mpr (by positivity)) a
  refine ⟨c₀ * f (fun _ ↦ a) * κ, C₀ * (∑ b ∈ S, f b) * κ, by positivity,
    mul_le_mul_of_nonneg_right (mul_le_mul hle₀ hwl (le_of_lt hwp) (by linarith)) (le_of_lt hκ),
    fun z hz ↦ ?_⟩; intro hz'
  rw [nilpotentOrbitPolarization_hodgeNormSq_canonical P₀ (fun _ : Fin 1 ↦ t) horb hz' v]
  obtain ⟨hlo, hhi⟩ := hbd (multiWeightScale (fun _ : Fin 1 ↦ t.Y) hj (fun j ↦ ((z j).im)⁻¹) v)
  rw [sum_hodgeNormSq_multiWeightScale_inv P₀ hj L S hz' v] at hlo hhi
  simp only [Fin.prod_univ_one] at hlo hhi
  obtain ⟨slo, shi⟩ := one_var_zpow_sum_bounds (g := f) (fun _ ↦ hodgeNormSq_nonneg P₀ _) ha
    (fun b hb ↦ by simp [f, hvan b hb, hodgeNormSq]) hz
  exact ⟨le_trans (le_of_eq (by dsimp only [κ]; ring))
      (le_trans (mul_le_mul_of_nonneg_left slo (le_of_lt hc₀)) hlo),
    le_trans (le_trans hhi (mul_le_mul_of_nonneg_left shi (by linarith)))
      (le_of_eq (by dsimp only [κ]; ring))⟩

/-- **1-Variable Schmid Nilpotent Orbit Metric Asymptotics (Flat Section in a Vertical Strip)**. -/
theorem schmid_flatSection_normSq_asymptotics {a : ℤ} {v : Vℂ}
    (hv_mem : v ∈ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a))
    (hv_not : v ∉ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a - 1))
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (z : Fin 1 → ℂ) (_ : |(z 0).re| ≤ M) (hz : 1 ≤ (z 0).im),
      let hz' : z ∈ upperHalfPolydisc 1 := fun j ↦ by
        rw [Fin.eq_zero j]; exact lt_of_lt_of_le zero_lt_one hz
      c * (-Real.log ‖polydiscCover 1 z 0‖) ^ a ≤
        hodgeNormSq (nilpotentOrbitPolarization P₀ (fun _ : Fin 1 ↦ t) horb z hz') v ∧
      hodgeNormSq (nilpotentOrbitPolarization P₀ (fun _ : Fin 1 ↦ t) horb z hz') v ≤
        C * (-Real.log ‖polydiscCover 1 z 0‖) ^ a := by
  let hN := ht.isNilpotent_N hsplit; let hj := isJointWeightSplit_of_isWeightSplit hsplit
  let P := jointWeightProj (fun _ : Fin 1 ↦ t.Y) hj
  obtain ⟨S, hS⟩ := exists_active_jointWeights (fun _ : Fin 1 ↦ t.Y) hj
  obtain ⟨_, hne, ha⟩ := one_var_weight_extract ht hsplit hS hv_mem hv_not
  obtain ⟨c₀, C₀, hc₀, hle₀, hbd⟩ := exists_hermitian_weight_equiv P₀ hj hS (LinearEquiv.refl ℂ Vℂ)
  have hmwf := isMonodromyWeightFiltration_monodromyWeightFiltration t.N hN w
  have hNdrop : ∀ k : ℕ, (t.N ^ k) v ∈ monodromyWeightFiltration t.N hN w (w + a - 2 * k) :=
    Nat.rec (by simpa using hv_mem) fun m ih ↦ by
      rw [pow_succ', mul_apply_eq_comp, show w + a - 2 * ((m + 1 : ℕ) : ℤ) =
        w + a - 2 * (m : ℤ) - 2 by push_cast; ring]; exact hmwf.map_mem _ _ ih
  let u : ℝ → Vℂ := fun x ↦ nilpotentOrbitExp (fun _ : Fin 1 ↦ t.N) (fun _ ↦ (-x : ℂ)) v
  let cf : ℕ → ℝ → ℂ := fun k x ↦ algebraMap ℚ ℂ (k.factorial : ℚ)⁻¹ * (-(x : ℂ)) ^ k
  obtain ⟨m, hm⟩ := ht.isNilpotent_N hsplit
  have hu_sum : ∀ x : ℝ, u x = ∑ k ∈ Finset.range (m + 1), cf k x • (t.N ^ k) v := fun x ↦ by
    rw [show u x = IsNilpotent.exp (∑ _ : Fin 1, (-(x : ℂ)) • t.N) v from rfl,
      IsNilpotent.exp_eq_sum (by rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        smul_pow, pow_succ t.N, hm, zero_mul, smul_zero] :
        (∑ _ : Fin 1, (-(x : ℂ)) • t.N) ^ (m + 1) = 0), LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        LinearMap.smul_apply, smul_pow, cf, mul_smul]; rw [← algebraMap_smul ℂ]
  have hu_mem : ∀ x : ℝ, u x ∈ monodromyWeightFiltration t.N hN w (w + a) ∧
      P (fun _ ↦ a) (u x) = P (fun _ ↦ a) v := fun x ↦ by
    have hrest : (∑ k ∈ Finset.range m, cf (k + 1) x • (t.N ^ (k + 1)) v) ∈
        monodromyWeightFiltration t.N hN w (w + (a - 2)) :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hmwf.1 (by omega) (hNdrop (k + 1)))
    rw [show u x = v + ∑ k ∈ Finset.range m, cf (k + 1) x • (t.N ^ (k + 1)) v by
      rw [hu_sum x, Finset.sum_range_succ']; simp [cf, add_comm]]
    exact ⟨Submodule.add_mem _ hv_mem (hmwf.1 (by omega) hrest), by
      rw [map_add, (mem_monodromyWeightFiltration_iff_jointWeightProj ht hsplit hN (a - 2) _).mp
        hrest a (by omega), add_zero]⟩
  let B : ℝ := ∑ b ∈ S, (2 ^ (m + 1) : ℝ) * ∑ k ∈ Finset.range (m + 1),
      ((k.factorial : ℝ)⁻¹ * M ^ k) ^ 2 * hodgeNormSq P₀ (P b ((t.N ^ k) v))
  have hB : ∀ x : ℝ, |x| ≤ M → (∑ b ∈ S, hodgeNormSq P₀ (P b (u x))) ≤ B := fun x hx ↦
    Finset.sum_le_sum fun b _ ↦ by
      rw [hu_sum x, map_sum]; refine le_trans (hodgeNormSq_sum_le P₀ _ _) ?_; rw [Finset.card_range]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
      rw [map_smul, hodgeNormSq_smul]; refine mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hodgeNormSq_nonneg P₀ _)
      rw [show cf k x = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * (-(x : ℂ)) ^ k by simp [cf], norm_mul,
        norm_pow, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx k) (by positivity)
  have hwp : 0 < hodgeNormSq P₀ (P (fun _ ↦ a) v) := hodgeNormSq_pos P₀ hne
  have hle_B : hodgeNormSq P₀ (P (fun _ ↦ a) v) ≤ B := le_trans (by
    rw [← (hu_mem 0).2]; exact Finset.single_le_sum (f := fun b ↦ hodgeNormSq P₀ (P b (u 0)))
      (fun _ _ ↦ hodgeNormSq_nonneg P₀ _) ha) (hB 0 (by simpa using hM))
  let κ : ℝ := (2 * Real.pi)⁻¹ ^ a; have hκ : 0 < κ := zpow_pos (inv_pos.mpr (by positivity)) a
  refine ⟨c₀ * hodgeNormSq P₀ (P (fun _ ↦ a) v) * κ, C₀ * B * κ, by positivity,
    mul_le_mul_of_nonneg_right (mul_le_mul hle₀ hle_B (le_of_lt hwp) (by linarith)) (le_of_lt hκ),
    fun z hre hz ↦ ?_⟩; intro hz'
  rw [nilpotentOrbitPolarization_hodgeNormSq_flat, show (fun j : Fin 1 ↦ -((z j).re : ℂ)) =
    (fun _ ↦ -((z 0).re : ℂ)) by ext j; rw [Fin.eq_zero j]]
  obtain ⟨hlo, hhi⟩ := hbd (multiWeightScale (fun _ : Fin 1 ↦ t.Y) hj (fun j ↦ ((z j).im)⁻¹)
    (u (z 0).re))
  rw [sum_hodgeNormSq_multiWeightScale_inv P₀ hj (.refl ℂ Vℂ) S hz' (u (z 0).re)] at hlo hhi
  simp only [Fin.prod_univ_one, LinearEquiv.refl_apply] at hlo hhi
  obtain ⟨slo, shi⟩ := one_var_zpow_sum_bounds (g := fun b ↦ hodgeNormSq P₀ (P b (u (z 0).re)))
    (fun _ ↦ hodgeNormSq_nonneg P₀ _) ha (fun b hb ↦ by
      rw [(mem_monodromyWeightFiltration_iff_jointWeightProj ht hsplit hN a _).mp
        (hu_mem (z 0).re).1 b hb]; simp [hodgeNormSq]) hz
  rw [(hu_mem (z 0).re).2] at slo
  exact ⟨le_trans (le_of_eq (by dsimp only [κ]; ring))
      (le_trans (mul_le_mul_of_nonneg_left slo (le_of_lt hc₀)) hlo),
    le_trans (le_trans (le_trans hhi (mul_le_mul_of_nonneg_left shi (by linarith)))
      (le_of_eq (by dsimp only [κ]; ring))) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _ hre) (by linarith))
          (le_of_lt hκ)) (zpow_nonneg (by rw [neg_log_norm_polydiscCover]; positivity) _))⟩

/-- **PVHS Quasi-Isometric Metric Transfer**: quasi-isometric metrics inherit `(-log ‖q‖)^a`. -/
theorem pvhs_metric_asymptotics_of_quasiIsometric (h : (Fin 1 → ℂ) → Vℂ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hqi : ∀ (z : Fin 1 → ℂ) (hz : 1 ≤ (z 0).im) (u : Vℂ),
      let hz' : z ∈ upperHalfPolydisc 1 := fun j ↦ by
        rw [Fin.eq_zero j]; exact lt_of_lt_of_le zero_lt_one hz
      c₁ * hodgeNormSq (nilpotentOrbitPolarization P₀ (fun _ : Fin 1 ↦ t) horb z hz') u ≤ h z u ∧
      h z u ≤ c₂ * hodgeNormSq (nilpotentOrbitPolarization P₀ (fun _ : Fin 1 ↦ t) horb z hz') u)
    {a : ℤ} {v : Vℂ}
    (hv_mem : v ∈ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a))
    (hv_not : v ∉ monodromyWeightFiltration t.N (ht.isNilpotent_N hsplit) w (w + a - 1))
    {M : ℝ} (hM : 0 ≤ M) : (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : Fin 1 → ℂ, 1 ≤ (z 0).im →
      c * (-Real.log ‖polydiscCover 1 z 0‖) ^ a ≤
        h z (canonicalSection (fun _ : Fin 1 ↦ t.N) z v) ∧
      h z (canonicalSection (fun _ : Fin 1 ↦ t.N) z v) ≤
        C * (-Real.log ‖polydiscCover 1 z 0‖) ^ a) ∧
    (∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z : Fin 1 → ℂ, |(z 0).re| ≤ M → 1 ≤ (z 0).im →
      c * (-Real.log ‖polydiscCover 1 z 0‖) ^ a ≤ h z v ∧
      h z v ≤ C * (-Real.log ‖polydiscCover 1 z 0‖) ^ a) := by
  have hc₁₂ : c₁ ≤ c₂ := by
    obtain ⟨q1, q2⟩ := hqi (fun _ ↦ Complex.I) (by simp) v
    have hp := hodgeNormSq_pos (nilpotentOrbitPolarization P₀ (fun _ : Fin 1 ↦ t) horb
      (fun _ ↦ Complex.I) (fun j ↦ by rw [Fin.eq_zero j]; exact zero_lt_one))
      (show v ≠ 0 from fun h0 ↦ hv_not (h0 ▸ Submodule.zero_mem _)); nlinarith
  obtain ⟨cA, CA, hcA, hleA, hA⟩ :=
    schmid_canonicalSection_normSq_asymptotics P₀ ht hsplit horb hv_mem hv_not
  obtain ⟨cB, CB, hcB, hleB, hB⟩ :=
    schmid_flatSection_normSq_asymptotics P₀ ht hsplit horb hv_mem hv_not hM
  exact ⟨⟨c₁ * cA, c₂ * CA, by positivity, by nlinarith, fun z hz ↦
      let ⟨qlo, qhi⟩ := hqi z hz (canonicalSection (fun _ : Fin 1 ↦ t.N) z v)
      let ⟨alo, ahi⟩ := hA z hz; ⟨by nlinarith, by nlinarith⟩⟩,
    ⟨c₁ * cB, c₂ * CB, by positivity, by nlinarith, fun z hre hz ↦
      let ⟨qlo, qhi⟩ := hqi z hz v; let ⟨blo, bhi⟩ := hB z hre hz; ⟨by nlinarith, by nlinarith⟩⟩⟩
end OneVarAsymptotics
end OrbitExp
/-! ### 5. Hodge Determinant Bundles and Logarithmic Growth Exponents -/
/-- The logarithmic growth exponent `∑_i a_{i,j}` of a weight-adapted Hodge determinant frame. -/
@[expose] def hodgeDetLogExponent {d : ℕ} (a : Fin d → Fin r → ℤ) (j : Fin r) : ℤ := ∑ i, a i j

/-- On a `Y`-invariant subspace `U` with weight-adapted basis `b`, `hodgeDetLogExponent = tr`. -/
theorem hodgeDetLogExponent_eq_trace {d : ℕ} {Y : Fin r → Module.End ℂ Vℂ} {U : Submodule ℂ Vℂ}
    (hU : ∀ j, U.map (Y j) ≤ U) (b : Module.Basis (Fin d) ℂ U) (a : Fin d → Fin r → ℤ)
    (hb : ∀ i, (b i : Vℂ) ∈ jointWeightEigenspace Y (a i)) (j : Fin r) :
    ((hodgeDetLogExponent a j : ℤ) : ℂ) =
      LinearMap.trace ℂ U ((Y j).restrict (fun x hx ↦ hU j ⟨x, hx, rfl⟩)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, hodgeDetLogExponent]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply,
      show (Y j).restrict (fun x hx ↦ hU j ⟨x, hx, rfl⟩) (b i) = (a i j : ℂ) • b i from
        Subtype.ext (mem_jointWeightEigenspace_iff.mp (hb i) j),
      map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- On a weight-adapted basis of `Vℂ`, any `sl₂`-triple has total determinant exponent `0`. -/
theorem totalDet_logExponent_eq_zero {d : ℕ} {t : Fin r → EndTriple ℂ Vℂ}
    (ht : ∀ j, IsSl2Triple (t j)) (b : Module.Basis (Fin d) ℂ Vℂ) (a : Fin d → Fin r → ℤ)
    (hb : ∀ i, b i ∈ jointWeightEigenspace (fun j ↦ (t j).Y) (a i)) (j : Fin r) :
    hodgeDetLogExponent a j = 0 := by
  have htr : ((hodgeDetLogExponent a j : ℤ) : ℂ) = LinearMap.trace ℂ Vℂ (t j).Y := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, hodgeDetLogExponent]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mem_jointWeightEigenspace_iff.mp (hb i) j,
        map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact_mod_cast htr.trans (ht j).trace_Y_eq_zero

private theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {x : ℝ} (hx : x ≠ 0)
    (f : ι → ℤ) : (∏ i ∈ s, x ^ (f i)) = x ^ (∑ i ∈ s, f i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]
section DeterminantExp
variable [Module ℚ Vℂ] {d : ℕ} {w : ℤ} {hs : HodgeStructure hℂ w}
/-- The Hermitian Gram matrix `G(z)_{i,k} = h_P(ẽ_i(z), ẽ_k(z))` of a canonical frame. -/
@[expose] noncomputable def canonicalGramMatrix (P : Polarization hℂ hs)
    (N : Fin r → Module.End ℂ Vℂ) (z : Fin r → ℂ) (e : Fin d → Vℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i k ↦ P.hodgeForm (canonicalSection N z (e i)) (canonicalSection N z (e k))

/-- `canonicalGramMatrix P N z e` is Hermitian. -/
theorem canonicalGramMatrix_isHermitian (P : Polarization hℂ hs) (N : Fin r → Module.End ℂ Vℂ)
    (z : Fin r → ℂ) (e : Fin d → Vℂ) : (canonicalGramMatrix P N z e).IsHermitian := by
  ext i k; simpa [canonicalGramMatrix, Matrix.conjTranspose_apply] using
    P.isSymm_hodgeForm.eq (canonicalSection N z (e k)) (canonicalSection N z (e i))

/-- For a `ℂ`-linearly independent frame `e`, `canonicalGramMatrix` is positive definite. -/
theorem canonicalGramMatrix_posDef (P : Polarization hℂ hs) {N : Fin r → Module.End ℂ Vℂ}
    (hN : ∀ j, IsNilpotent (N j)) (hcomm : ∀ j k, Commute (N j) (N k)) (z : Fin r → ℂ)
    {e : Fin d → Vℂ} (he : LinearIndependent ℂ e) : (canonicalGramMatrix P N z e).PosDef := by
  refine ⟨canonicalGramMatrix_isHermitian P N z e, fun x hx ↦ ?_⟩
  let v : Vℂ := ∑ i : Fin d, x i • canonicalSection N z (e i)
  rw [show (x.sum fun i xi ↦ x.sum fun k xk ↦ star xi * canonicalGramMatrix P N z e i k * xk) =
      P.hodgeForm v v by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), show P.hodgeForm v v =
        ∑ i, ∑ k, star (x i) * canonicalGramMatrix P N z e i k * x k by
      simp only [v, map_sum, LinearMap.sum_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply,
        smul_eq_mul, canonicalGramMatrix]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).trans <| Finset.sum_congr rfl
        fun i _ ↦ by change x k * (star (x i) * _) = _; ring]
    exact Finset.sum_congr rfl fun i _ ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine P.hodgeForm_self_pos fun hv0 ↦ hx <| Finsupp.ext <|
    Fintype.linearIndependent_iff.mp he (fun j ↦ x j) <| (nilpotentOrbitExpEquiv hN hcomm z)
      |>.injective (by simpa [v, canonicalSection, nilpotentOrbitExpEquiv, map_sum, map_smul]
        using hv0)
variable [IsScalarTower ℚ ℂ Vℂ] {hs₀ : HodgeStructure hℂ w}
variable (P₀ : Polarization hℂ hs₀) (t : Fin r → EndTriple ℂ Vℂ) (horb : IsPolarizedSl2Orbit P₀ t)
/-- Diagonal congruence of the canonical Gram matrix for a weight-adapted frame `e_i ∈ V_{a_i}`. -/
theorem canonicalGramMatrix_eq_diagonal_mul {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (e : Fin d → Vℂ) (a : Fin d → Fin r → ℤ)
    (he : ∀ i, e i ∈ jointWeightEigenspace (fun j ↦ (t j).Y) (a i)) :
    canonicalGramMatrix (nilpotentOrbitPolarization P₀ t horb z hz) (fun j ↦ (t j).N) z e =
      Matrix.diagonal (fun i ↦ ((∏ j : Fin r, (Real.sqrt (z j).im) ^ (a i j) : ℝ) : ℂ)) *
        canonicalGramMatrix P₀ (fun j ↦ (t j).N) (fun _ ↦ Complex.I) e *
        Matrix.diagonal (fun i ↦ ((∏ j : Fin r, (Real.sqrt (z j).im) ^ (a i j) : ℝ) : ℂ)) := by
  ext i k; simp only [canonicalGramMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp only [nilpotentOrbitPolarization, nilpotentOrbitHodgeStructure]
  rw [polarizationPushforward_hodgeForm, orbitRealIsometry_symm_canonicalSection P₀ t horb hz,
    orbitRealIsometry_symm_canonicalSection P₀ t horb hz,
    multiWeightScale_inv_apply_of_mem _ horb.2.2.2.1 hz (he i),
    multiWeightScale_inv_apply_of_mem _ horb.2.2.2.1 hz (he k)]
  simp only [canonicalSection, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_ofReal]; ring

/-- **Exact Logarithmic Determinant Formula**: `det G(z) = det G₀ ∏(-log ‖q_j‖ / 2π)^{∑ a_{ij}}`. -/
theorem det_canonicalGramMatrix_eq {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r) (e : Fin d → Vℂ)
    (a : Fin d → Fin r → ℤ) (he : ∀ i, e i ∈ jointWeightEigenspace (fun j ↦ (t j).Y) (a i)) :
    (canonicalGramMatrix (nilpotentOrbitPolarization P₀ t horb z hz) (fun j ↦ (t j).N) z e).det =
      (canonicalGramMatrix P₀ (fun j ↦ (t j).N) (fun _ ↦ Complex.I) e).det *
        ∏ j : Fin r, (((-Real.log ‖polydiscCover r z j‖ / (2 * Real.pi)) ^
          (hodgeDetLogExponent a j) : ℝ) : ℂ) := by
  rw [canonicalGramMatrix_eq_diagonal_mul P₀ t horb hz e a he, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, mul_comm (∏ _ : Fin d, _), mul_assoc]; congr 1
  rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, ← sq, ← Finset.prod_pow,
    Finset.prod_congr rfl fun i _ ↦ sqrt_zpow_sq_eq hz (a i), Finset.prod_comm, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ congrArg Complex.ofReal <| prod_zpow_eq_zpow_sum Finset.univ
    (by rw [← im_eq_neg_log_norm_polydiscCover_div]; exact ne_of_gt (hz j)) _

/-- **Total Hodge Volume Constancy**: on a weight-adapted basis of `Vℂ`, `det G(z)` is constant. -/
theorem det_canonicalGramMatrix_total_const {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (b : Module.Basis (Fin d) ℂ Vℂ) (a : Fin d → Fin r → ℤ)
    (hb : ∀ i, b i ∈ jointWeightEigenspace (fun j ↦ (t j).Y) (a i)) :
    (canonicalGramMatrix (nilpotentOrbitPolarization P₀ t horb z hz) (fun j ↦ (t j).N) z b).det =
      (canonicalGramMatrix P₀ (fun j ↦ (t j).N) (fun _ ↦ Complex.I) b).det := by
  rw [det_canonicalGramMatrix_eq P₀ t horb hz b a hb, Finset.prod_eq_one fun j _ ↦ by
    rw [totalDet_logExponent_eq_zero horb.1 b a hb j, zpow_zero, Complex.ofReal_one], mul_one]

/-- **Griffiths Determinant Bundle Growth Formula**: product of level determinants over `p ∈ S`. -/
theorem det_griffiths_product_eq {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r) (S : Finset ℤ)
    (d : ℤ → ℕ) (e : ∀ p : ℤ, Fin (d p) → Vℂ) (a : ∀ p : ℤ, Fin (d p) → Fin r → ℤ)
    (he : ∀ p ∈ S, ∀ i, e p i ∈ jointWeightEigenspace (fun j ↦ (t j).Y) (a p i)) :
    (∏ p ∈ S, (canonicalGramMatrix (nilpotentOrbitPolarization P₀ t horb z hz)
        (fun j ↦ (t j).N) z (e p)).det) =
      (∏ p ∈ S, (canonicalGramMatrix P₀ (fun j ↦ (t j).N) (fun _ ↦ Complex.I) (e p)).det) *
        ∏ j : Fin r, (((-Real.log ‖polydiscCover r z j‖ / (2 * Real.pi)) ^
          (∑ p ∈ S, hodgeDetLogExponent (a p) j) : ℝ) : ℂ) := by
  rw [Finset.prod_congr rfl fun p hp ↦ det_canonicalGramMatrix_eq P₀ t horb hz (e p) (a p)
    (he p hp), Finset.prod_mul_distrib, Finset.prod_comm]
  exact congrArg _ <| Finset.prod_congr rfl fun j _ ↦ (Complex.ofReal_prod ..).symm.trans <|
    congrArg Complex.ofReal <| prod_zpow_eq_zpow_sum S
      (by rw [← im_eq_neg_log_norm_polydiscCover_div]; exact ne_of_gt (hz j)) _
end DeterminantExp
end OrbitTheory

/-! ### 6. Concrete Ground Realizations and Sharpness Counterexamples -/
/-- Standard weight-`1` `sl₂`-triple family `(N_j, Y_j, N_j⁺)` on `ComplexSpace (Fin r)`. -/
@[expose] def standardWeightOneSl2Triple (r : ℕ) (j : Fin r) :
    EndTriple ℂ (StandardWeightOne.ComplexSpace (Fin r)) :=
  ⟨⟨⟨fun x ↦ fun | Sum.inl i => if i = j then x (Sum.inr j) else 0 | Sum.inr _ => 0,
      fun _ _ ↦ by ext i; rcases i with i | i <;> simp [ite_add_zero]⟩,
    fun _ _ ↦ by ext i; rcases i with i | i <;> simp⟩,
   ⟨⟨fun x ↦ fun | .inl i => if i = j then -x (.inl j) else 0
                 | .inr i => if i = j then x (.inr j) else 0,
      fun _ _ ↦ by ext i; rcases i with i | i <;> (simp only [Pi.add_apply]; split_ifs <;> ring)⟩,
    fun _ _ ↦ by ext i; rcases i with i | i <;> simp⟩,
   ⟨⟨fun x ↦ fun | Sum.inl _ => 0 | Sum.inr i => if i = j then x (Sum.inl j) else 0,
      fun _ _ ↦ by ext i; rcases i with i | i <;> simp [ite_add_zero]⟩,
    fun _ _ ↦ by ext i; rcases i with i | i <;> simp⟩⟩

/-- Limiting Hodge filtration `F_∞` (`F_∞^1 = {x | ∀ j, x (inl j) = 0}`) of weight `1`. -/
@[expose] def standardWeightOneLimitFiltration (r : ℕ) (p : ℤ) :
    Submodule ℂ (StandardWeightOne.ComplexSpace (Fin r)) := if p ≤ 0 then ⊤ else if p = 1 then
  { carrier := {x | ∀ j, x (Sum.inl j) = 0}, add_mem' := fun hx hy j ↦ by simp [hx j, hy j],
    zero_mem' := fun _ ↦ rfl, smul_mem' := fun _ _ hx j ↦ by simp [hx j] } else ⊥

private theorem standardWeightOneJ_mulVec (r : ℕ) (x : StandardWeightOne.ComplexSpace (Fin r)) :
    (Matrix.J (Fin r) ℂ) *ᵥ x = fun | Sum.inl i => -x (Sum.inr i) | Sum.inr i => x (Sum.inl i) := by
  ext i; rcases i with i | i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.J,
    Matrix.one_apply]

private theorem standardWeightOneQ_apply (r : ℕ) (x y : StandardWeightOne.ComplexSpace (Fin r)) :
    (StandardWeightOne.polarization (Fin r)).Q x y =
      ∑ j : Fin r, (x (Sum.inr j) * y (Sum.inl j) - x (Sum.inl j) * y (Sum.inr j)) := by
  rw [StandardWeightOne.polarization_Q, Matrix.toBilin'_apply', standardWeightOneJ_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]

private theorem standardWeightOneHodgeForm (r : ℕ) (u v : StandardWeightOne.ComplexSpace (Fin r)) :
    (StandardWeightOne.polarization (Fin r)).hodgeForm u v = ∑ j : Fin r,
      (star (u (Sum.inl j)) * v (Sum.inl j) + star (u (Sum.inr j)) * v (Sum.inr j)) := by
  rw [Polarization.hodgeForm_apply, standardWeightOneQ_apply,
    StandardWeightOne.hodgeStructure_weilOperator, StandardWeightOne.latticeConj_apply,
    Matrix.toLin'_apply, standardWeightOneJ_mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [sub_neg_eq_add]

private theorem standardWeightOneExp_apply (r : ℕ) (z : Fin r → ℂ)
    (x : StandardWeightOne.ComplexSpace (Fin r)) :
    nilpotentOrbitExp (fun j ↦ (standardWeightOneSl2Triple r j).N) z x =
      fun | Sum.inl i => x (Sum.inl i) + z i * x (Sum.inr i) | Sum.inr i => x (Sum.inr i) := by
  rw [nilpotentOrbitExp, IsNilpotent.exp_eq_sum (LinearMap.ext fun v ↦ funext fun i ↦ by
      rw [pow_two, mul_apply_eq_comp]; rcases i with i | i <;>
        simp [standardWeightOneSl2Triple, LinearMap.sum_apply, LinearMap.smul_apply] :
      (∑ j : Fin r, z j • (standardWeightOneSl2Triple r j).N) ^ 2 = 0),
    LinearMap.sum_apply, Finset.sum_range_succ, Finset.sum_range_one]
  ext i; rcases i with i | i <;> simp [standardWeightOneSl2Triple, pow_zero, pow_one,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_ite_eq]

private theorem standardWeightOne_eL_mem (r : ℕ) (k : Fin r) : Pi.single (Sum.inl k) (1 : ℂ) ∈
    jointWeightEigenspace (fun j ↦ (standardWeightOneSl2Triple r j).Y) (Pi.single k (-1)) :=
  mem_jointWeightEigenspace_iff.mpr fun j ↦ funext fun i ↦ by
    rcases i with i | i
    · simp only [standardWeightOneSl2Triple, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Sum.inl.injEq, Int.cast_ite, Int.cast_neg, Int.cast_one,
        Int.cast_zero]; split_ifs <;> simp_all
    · simp [standardWeightOneSl2Triple, Pi.single_apply]

private theorem standardWeightOne_eR_mem (r : ℕ) (k : Fin r) : Pi.single (Sum.inr k) (1 : ℂ) ∈
    jointWeightEigenspace (fun j ↦ (standardWeightOneSl2Triple r j).Y) (Pi.single k 1) :=
  mem_jointWeightEigenspace_iff.mpr fun j ↦ funext fun i ↦ by
    rcases i with i | i
    · simp [standardWeightOneSl2Triple, Pi.single_apply]
    · simp only [standardWeightOneSl2Triple, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, Sum.inr.injEq, Int.cast_ite, Int.cast_one, Int.cast_zero]
      split_ifs <;> simp_all

/-- `standardWeightOneSl2Triple r` is a valid multivariable `IsPolarizedSl2Orbit` datum. -/
theorem standardWeightOneSl2Orbit_valid (r : ℕ) : IsPolarizedSl2Orbit
    (StandardWeightOne.polarization (Fin r)) (standardWeightOneSl2Triple r) := by
  refine ⟨fun j ↦ ⟨?_, ?_, ?_⟩, fun j ↦ ⟨2, ?_⟩, fun j k hjk ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, ?_, fun j x ↦ ?_, fun j x ↦ ?_, fun j x y ↦ ?_, fun j x y ↦ ?_⟩
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_; rcases i with i | i <;>
      (simp only [Ring.lie_def, standardWeightOneSl2Triple, LinearMap.sub_apply, mul_apply_eq_comp,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, Pi.sub_apply];
       split_ifs) <;> ring
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_; rcases i with i | i <;>
      (simp only [Ring.lie_def, standardWeightOneSl2Triple, LinearMap.sub_apply, mul_apply_eq_comp,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, Pi.sub_apply, two_smul];
       split_ifs) <;> ring
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_; rcases i with i | i <;>
      (simp only [Ring.lie_def, standardWeightOneSl2Triple, LinearMap.sub_apply, mul_apply_eq_comp,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]; split_ifs <;> ring)
  · refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
    rcases i with i | i <;> simp [standardWeightOneSl2Triple, pow_succ]
  all_goals first
  | (refine LinearMap.ext fun x ↦ funext fun i ↦ ?_; rcases i with i | i <;>
      simp [mul_apply_eq_comp, standardWeightOneSl2Triple, hjk, hjk.symm])
  | (rw [IsJointWeightSplit, eq_top_iff]; intro x _
     rw [show x = ∑ j, (x (.inl j) • Pi.single (.inl j) 1 + x (.inr j) • Pi.single (.inr j) 1) by
       ext i; rcases i with i | i <;> simp [Pi.single_apply]]
     let E := jointWeightEigenspace fun k ↦ (standardWeightOneSl2Triple r k).Y
     exact Submodule.sum_mem _ fun j _ ↦ Submodule.add_mem _
       (Submodule.smul_mem _ _ (le_iSup E _ (standardWeightOne_eL_mem r j)))
       (Submodule.smul_mem _ _ (le_iSup E _ (standardWeightOne_eR_mem r j))))
  | (rw [StandardWeightOne.latticeConj_apply, StandardWeightOne.latticeConj_apply]
     ext i; rcases i with i | i <;> simp [standardWeightOneSl2Triple, apply_ite star])
  | (rw [standardWeightOneQ_apply, standardWeightOneQ_apply, ← Finset.sum_add_distrib]
     exact Finset.sum_eq_zero fun k _ ↦ by
       simp only [standardWeightOneSl2Triple, LinearMap.coe_mk, AddHom.coe_mk]
       split_ifs with h <;> (try subst h) <;> ring)

private theorem standardWeightOne_F_eq (r : ℕ) {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (p : ℤ) : (nilpotentOrbitHodgeStructure (StandardWeightOne.polarization (Fin r))
        (standardWeightOneSl2Triple r) (standardWeightOneSl2Orbit_valid r) z hz).F p =
      nilpotentOrbitFiltration (standardWeightOneLimitFiltration r)
        (fun j ↦ (standardWeightOneSl2Triple r j).N) z p :=
  nilpotentOrbitHodgeStructure_F _ _ (standardWeightOneSl2Orbit_valid r) _ (fun q ↦ by
    have horb := standardWeightOneSl2Orbit_valid r
    simp only [StandardWeightOne.hodgeStructure_F, standardWeightOneLimitFiltration,
      nilpotentOrbitFiltration]; split_ifs with hq0 hq1
    · exact le_antisymm (fun x _ ↦ ⟨nilpotentOrbitExp _ (fun _ ↦ -Complex.I) x, Submodule.mem_top,
        by rw [← mul_apply_eq_comp, ← nilpotentOrbitExp_add horb.2.1 (commute_N_of_orbit horb),
          show (fun _ : Fin r ↦ Complex.I) + (fun _ ↦ -Complex.I) = 0 by ext _; simp,
          nilpotentOrbitExp_zero, one_apply_eq_self]⟩) le_top
    · ext x; simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply,
        standardWeightOneJ_mulVec, Submodule.mem_map, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ ⟨fun | .inl _ => 0 | .inr j => x (.inr j), fun _ ↦ rfl, by
        rw [standardWeightOneExp_apply]; ext i; rcases i with i | i
        · have hL : -x (.inr i) = Complex.I * x (.inl i) := by simpa using congrFun hx (.inl i)
          dsimp only; rw [zero_add]; linear_combination -Complex.I * hL - x (.inl i) * Complex.I_sq
        · rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by
        subst hyx; rw [standardWeightOneExp_apply]; ext i; rcases i with i | i <;>
          simp only [Pi.smul_apply, smul_eq_mul, hy i, zero_add]
        linear_combination -y (.inr i) * Complex.I_sq⟩
    · simp) (fun q j ↦ by
    simp only [standardWeightOneLimitFiltration]; split_ifs with hq0 hq1
    · exact le_top
    · rintro _ ⟨x, hx, rfl⟩ k; have hx' : ∀ m, x (.inl m) = 0 := hx
      simp only [standardWeightOneSl2Triple, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> [rw [hx' j, neg_zero]; rfl]
    · simp) hz p

private theorem standardWeightOne_canNorm_eR (r : ℕ) {z : Fin r → ℂ} (hz : z ∈ upperHalfPolydisc r)
    (k : Fin r) : hodgeNormSq (nilpotentOrbitPolarization (StandardWeightOne.polarization (Fin r))
        (standardWeightOneSl2Triple r) (standardWeightOneSl2Orbit_valid r) z hz)
      (canonicalSection (fun j ↦ (standardWeightOneSl2Triple r j).N) z (Pi.single (Sum.inr k) 1)) =
      2 * (z k).im := by
  rw [hodgeNormSq_canonicalSection_of_mem_jointWeight _ _ (standardWeightOneSl2Orbit_valid r) hz
    (standardWeightOne_eR_mem r k), show hodgeNormSq (StandardWeightOne.polarization (Fin r))
        (canonicalSection (fun j ↦ (standardWeightOneSl2Triple r j).N) (fun _ ↦ Complex.I)
          (Pi.single (.inr k) 1)) = 2 by
      rw [hodgeNormSq, standardWeightOneHodgeForm, canonicalSection, standardWeightOneExp_apply]
      simp [Pi.single_apply, Finset.sum_add_distrib]; norm_num,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Finset.prod_eq_one fun j hj ↦ by
      simp [Finset.ne_of_mem_erase hj], mul_one, Pi.single_eq_same, zpow_one,
    ← im_eq_neg_log_norm_polydiscCover_div]; ring

/-- **Ground Realization 1 (Elliptic Curve over `Δ*`, `r = 1`, `w = 1`, rank `2`)**. -/
theorem ellipticNilpotentOrbit_exact : ∀ (z : ℂ) (hz : 0 < z.im),
    let t := standardWeightOneSl2Triple 1; let horb := standardWeightOneSl2Orbit_valid 1
    let hz' : (fun _ : Fin 1 ↦ z) ∈ upperHalfPolydisc 1 := fun _ ↦ hz
    let Pz := nilpotentOrbitPolarization (StandardWeightOne.polarization (Fin 1)) t horb
      (fun _ ↦ z) hz'
    let eL : StandardWeightOne.ComplexSpace (Fin 1) := Pi.single (Sum.inl 0) 1
    let eR : StandardWeightOne.ComplexSpace (Fin 1) := Pi.single (Sum.inr 0) 1
    (∀ p : ℤ, (nilpotentOrbitHodgeStructure (StandardWeightOne.polarization (Fin 1)) t horb
        (fun _ ↦ z) hz').F p = nilpotentOrbitFiltration (standardWeightOneLimitFiltration 1)
      (fun j ↦ (t j).N) (fun _ ↦ z) p) ∧ hodgeNormSq Pz eL = (z.im)⁻¹ ∧
    hodgeNormSq Pz eL = 2 * Real.pi * (-Real.log ‖polydiscCover 1 (fun _ ↦ z) 0‖)⁻¹ ∧
    hodgeNormSq Pz eR = (z.re ^ 2 + z.im ^ 2) / z.im ∧
    hodgeNormSq Pz (canonicalSection (fun j ↦ (t j).N) (fun _ ↦ z) eR) = 2 * z.im ∧
    hodgeNormSq Pz (canonicalSection (fun j ↦ (t j).N) (fun _ ↦ z) eR) =
      -Real.log ‖polydiscCover 1 (fun _ ↦ z) 0‖ / Real.pi ∧
    (canonicalGramMatrix Pz (fun j ↦ (t j).N) (fun _ ↦ z) ![eL, eR]).det = 1 := by
  intro z hz t horb hz' Pz eL eR
  have heL := standardWeightOne_eL_mem 1 0; have heR := standardWeightOne_eR_mem 1 0
  have hnL : hodgeNormSq Pz eL = (z.im)⁻¹ := by
    rw [show eL = canonicalSection (fun j ↦ (t j).N) (fun _ ↦ z) eL by
      rw [canonicalSection, standardWeightOneExp_apply]; ext i; rcases i with i | i <;> simp [eL],
      hodgeNormSq_canonicalSection_of_mem_jointWeight _ _ horb hz' heL,
      show hodgeNormSq (StandardWeightOne.polarization (Fin 1))
          (canonicalSection (fun j ↦ (t j).N) (fun _ ↦ Complex.I) eL) = 1 by
        rw [hodgeNormSq, standardWeightOneHodgeForm, canonicalSection, standardWeightOneExp_apply]
        simp [eL], mul_one, Fin.prod_univ_one, Pi.single_eq_same,
      ← im_eq_neg_log_norm_polydiscCover_div, zpow_neg_one]
  have hnR_flat : hodgeNormSq Pz eR = (z.re ^ 2 + z.im ^ 2) / z.im := by
    rw [nilpotentOrbitPolarization_hodgeNormSq_flat, show nilpotentOrbitExp (fun j ↦ (t j).N)
          (fun j ↦ -(((fun _ : Fin 1 ↦ z) j).re : ℂ)) eR = (-z.re : ℂ) • eL + eR by
        dsimp only [t]; rw [standardWeightOneExp_apply]; ext i; rcases i with i | i <;>
          simp [eL, eR, Fin.eq_zero i],
      map_add, map_smul, multiWeightScale_inv_apply_of_mem _ horb.2.2.2.1 hz' heL,
      multiWeightScale_inv_apply_of_mem _ horb.2.2.2.1 hz' heR, hodgeNormSq,
      standardWeightOneHodgeForm]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.prod_singleton,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, eL, eR, Pi.single_eq_same,
      show eR (Sum.inl 0) = 0 by simp [eR], show eL (Sum.inr 0) = 0 by simp [eL],
      zpow_neg_one, zpow_one, mul_zero, mul_one, add_zero, zero_add]
    rw [show (-(z.re : ℂ)) * ((Real.sqrt z.im)⁻¹ : ℝ) = (((-z.re) * (Real.sqrt z.im)⁻¹ : ℝ) : ℂ) by
        push_cast; ring, Complex.add_re, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
      Real.mul_self_sqrt (le_of_lt hz)]
    field_simp [ne_of_gt hz]; rw [Real.sq_sqrt (le_of_lt hz)]; ring
  exact ⟨standardWeightOne_F_eq 1 hz', hnL,
    by rw [hnL, im_eq_neg_log_norm_polydiscCover_div 1 (fun _ ↦ z) 0, inv_div, div_eq_mul_inv],
    hnR_flat, standardWeightOne_canNorm_eR 1 hz' 0,
    by rw [standardWeightOne_canNorm_eR 1 hz' 0, im_eq_neg_log_norm_polydiscCover_div 1 (fun _ ↦ z)]
       field_simp [Real.pi_ne_zero],
    by let a : Fin 2 → Fin 1 → ℤ := ![Pi.single 0 (-1), Pi.single 0 1]
       rw [det_canonicalGramMatrix_eq _ _ horb hz' ![eL, eR] a (fun | 0 => heL | 1 => heR),
         Fin.prod_univ_one, show hodgeDetLogExponent a 0 = 0 by simp [hodgeDetLogExponent, a],
         zpow_zero, Complex.ofReal_one, mul_one, Matrix.det_fin_two]
       simp [canonicalGramMatrix, eL, eR, standardWeightOneHodgeForm, canonicalSection,
         standardWeightOneExp_apply]⟩

/-- **Ground Realization 2 (Abelian Surface over `(Δ*)²`, `r = 2`, `w = 1`, rank `4`)**. -/
theorem abelianSurfaceNilpotentOrbit_exact :
    let t := standardWeightOneSl2Triple 2; CommuteTriples (t 0) (t 1) ∧
    ∀ (z : Fin 2 → ℂ) (hz : z ∈ upperHalfPolydisc 2),
      let horb := standardWeightOneSl2Orbit_valid 2
      let Pz := nilpotentOrbitPolarization (StandardWeightOne.polarization (Fin 2)) t horb z hz
      (∀ p : ℤ, (nilpotentOrbitHodgeStructure (StandardWeightOne.polarization (Fin 2))
          t horb z hz).F p = nilpotentOrbitFiltration (standardWeightOneLimitFiltration 2)
        (fun j ↦ (t j).N) z p) ∧ (∀ j : Fin 2, hodgeNormSq Pz (canonicalSection
          (fun k ↦ (t k).N) z (Pi.single (Sum.inr j) 1)) = 2 * (z j).im) ∧
      (canonicalGramMatrix Pz (fun j ↦ (t j).N) z ![Pi.single (Sum.inr 0) 1,
        Pi.single (Sum.inr 1) 1]).det = (((-Real.log ‖polydiscCover 2 z 0‖) *
          (-Real.log ‖polydiscCover 2 z 1‖) / Real.pi ^ 2 : ℝ) : ℂ) ∧
      (canonicalGramMatrix Pz (fun j ↦ (t j).N) z ![Pi.single (Sum.inl 0) 1,
        Pi.single (Sum.inr 0) 1, Pi.single (Sum.inl 1) 1, Pi.single (Sum.inr 1) 1]).det = 1 := by
  intro t; have horb := standardWeightOneSl2Orbit_valid 2
  refine ⟨horb.2.2.1 0 1 (by decide), fun z hz ↦ ?_⟩; intro _ Pz
  let e : Fin 2 → StandardWeightOne.ComplexSpace (Fin 2) := ![Pi.single (.inr 0) 1,
    Pi.single (.inr 1) 1]
  have hdetF1 : (canonicalGramMatrix Pz (fun j ↦ (t j).N) z e).det =
      (((-Real.log ‖polydiscCover 2 z 0‖) * (-Real.log ‖polydiscCover 2 z 1‖) /
        Real.pi ^ 2 : ℝ) : ℂ) := by
    let a : Fin 2 → Fin 2 → ℤ := ![Pi.single 0 1, Pi.single 1 1]
    rw [det_canonicalGramMatrix_eq _ _ horb hz e a
      (fun | 0 => standardWeightOne_eR_mem 2 0 | 1 => standardWeightOne_eR_mem 2 1),
      Fin.prod_univ_two, show hodgeDetLogExponent a 0 = 1 by simp [hodgeDetLogExponent, a],
      show hodgeDetLogExponent a 1 = 1 by simp [hodgeDetLogExponent, a], zpow_one, zpow_one,
      Matrix.det_fin_two]
    let G₀ := canonicalGramMatrix (StandardWeightOne.polarization (Fin 2)) (fun j ↦ (t j).N)
      (fun _ ↦ Complex.I) e
    rw [show G₀ 0 0 * G₀ 1 1 - G₀ 0 1 * G₀ 1 0 = 4 by
      simp [G₀, canonicalGramMatrix, e, t, standardWeightOneHodgeForm, canonicalSection,
        standardWeightOneExp_apply, Fin.sum_univ_two]; norm_num]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  let e4 : Fin 4 → StandardWeightOne.ComplexSpace (Fin 2) := ![Pi.single (.inl 0) 1,
    Pi.single (.inr 0) 1, Pi.single (.inl 1) 1, Pi.single (.inr 1) 1]
  have hdetTot : (canonicalGramMatrix Pz (fun j ↦ (t j).N) z e4).det = 1 := by
    let a : Fin 4 → Fin 2 → ℤ := ![Pi.single 0 (-1), Pi.single 0 1, Pi.single 1 (-1), Pi.single 1 1]
    rw [det_canonicalGramMatrix_eq _ _ horb hz e4 a
      (fun | 0 => standardWeightOne_eL_mem 2 0 | 1 => standardWeightOne_eR_mem 2 0
           | 2 => standardWeightOne_eL_mem 2 1 | 3 => standardWeightOne_eR_mem 2 1),
      Finset.prod_eq_one fun j _ ↦ by
        rw [show hodgeDetLogExponent a j = 0 by fin_cases j <;> simp [hodgeDetLogExponent,
          Fin.sum_univ_four, a], zpow_zero, Complex.ofReal_one], mul_one]
    let σ : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, Complex.I], ![-Complex.I, 2]]
    rw [← Matrix.det_submatrix_equiv_self σ, show (canonicalGramMatrix
        (StandardWeightOne.polarization (Fin 2)) (fun j ↦ (t j).N) (fun _ ↦ Complex.I) e4).submatrix
        σ σ = Matrix.fromBlocks A 0 0 A by
      ext i k; rcases i with i | i <;> rcases k with k | k <;> fin_cases i <;> fin_cases k <;>
        simp [Matrix.fromBlocks, σ, canonicalGramMatrix, e4, t, A, standardWeightOneHodgeForm,
          canonicalSection, standardWeightOneExp_apply, Fin.sum_univ_two, finSumFinEquiv]
      all_goals norm_num, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]; simp [A]; norm_num
  exact ⟨standardWeightOne_F_eq 2 hz, standardWeightOne_canNorm_eR 2 hz, hdetF1, hdetTot⟩

/-- **Sharpness 1**: weight-`0` flat section `e_L` has no positive lower bound on `Im(z) ≥ 1`. -/
theorem not_lower_bounded_elliptic_weightZero_flat : ∀ c : ℝ, 0 < c → ∃ (z : ℂ) (hz : 1 ≤ z.im),
    hodgeNormSq (nilpotentOrbitPolarization (StandardWeightOne.polarization (Fin 1))
      (standardWeightOneSl2Triple 1) (standardWeightOneSl2Orbit_valid 1) (fun _ ↦ z)
      (fun _ ↦ lt_of_lt_of_le zero_lt_one hz)) (Pi.single (Sum.inl 0) 1) < c := by
  intro c hc; let y : ℝ := max 1 (c⁻¹ + 1); have hy1 : 1 ≤ y := le_max_left _ _
  refine ⟨(y : ℂ) * Complex.I, by simpa using hy1, ?_⟩
  rw [(ellipticNilpotentOrbit_exact _ (by simpa using lt_of_lt_of_le zero_lt_one hy1)).2.1]
  simpa using (inv_lt_comm₀ (lt_of_lt_of_le zero_lt_one hy1) hc).mpr
    (lt_of_lt_of_le (by linarith) (le_max_right _ _))

/-- **Sharpness 2**: without `|Re(z)| ≤ M`, flat `‖e_R‖²` blows up while `‖ẽ_R(z)‖² = 2`. -/
theorem not_upper_bounded_elliptic_flat_unrestricted_re : ∀ C : ℝ, 0 < C →
    ∃ (z : ℂ) (hz : z.im = 1), C * (-Real.log ‖polydiscCover 1 (fun _ ↦ z) 0‖) <
      hodgeNormSq (nilpotentOrbitPolarization (StandardWeightOne.polarization (Fin 1))
        (standardWeightOneSl2Triple 1) (standardWeightOneSl2Orbit_valid 1) (fun _ ↦ z)
        (fun _ ↦ hz.symm ▸ zero_lt_one)) (Pi.single (Sum.inr 0) 1) ∧
    hodgeNormSq (nilpotentOrbitPolarization (StandardWeightOne.polarization (Fin 1))
      (standardWeightOneSl2Triple 1) (standardWeightOneSl2Orbit_valid 1) (fun _ ↦ z)
      (fun _ ↦ hz.symm ▸ zero_lt_one))
      (canonicalSection (fun j ↦ (standardWeightOneSl2Triple 1 j).N)
        (fun _ ↦ z) (Pi.single (Sum.inr 0) 1)) = 2 := by
  intro C hC; let x : ℝ := C * (2 * Real.pi) + 1; let z : ℂ := (x : ℂ) + Complex.I
  have ⟨hzim, hzre⟩ : z.im = 1 ∧ z.re = x := by simp [z]
  refine ⟨z, hzim, ?_, by rw [(ellipticNilpotentOrbit_exact z (hzim.symm ▸ zero_lt_one)).2.2.2.2.1,
    hzim, mul_one]⟩
  rw [(ellipticNilpotentOrbit_exact z (hzim.symm ▸ zero_lt_one)).2.2.2.1, hzim, hzre, div_one,
    neg_log_norm_polydiscCover, hzim, mul_one]
  nlinarith [Real.pi_pos, show (0 : ℝ) < x by dsimp [x]; positivity,
    show C * (2 * Real.pi) < x ^ 2 by nlinarith [Real.pi_pos]]

/-- **Sharpness 3**: for `y ≤ 0`, `v = exp(i y N) e_R` violates Hodge–Riemann positivity. -/
theorem not_hodgeRiemann_pos_elliptic_nonpos_im : ∀ y : ℝ, y ≤ 0 →
    let v := canonicalSection (fun j ↦ (standardWeightOneSl2Triple 1 j).N)
      (fun _ ↦ (y : ℂ) * Complex.I) (Pi.single (Sum.inr 0) 1)
    (Complex.I * (StandardWeightOne.polarization (Fin 1)).Q v (star v)).re ≤ 0 := by
  intro y hy v; rw [standardWeightOneQ_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.star_apply,
    show v (.inl 0) = (y : ℂ) * Complex.I by simp [v, canonicalSection, standardWeightOneExp_apply],
    show v (.inr 0) = 1 by simp [v, canonicalSection, standardWeightOneExp_apply],
    Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I, map_one, one_mul, mul_one]
  rw [show Complex.I * ((y : ℂ) * -Complex.I - (y : ℂ) * Complex.I) = ((2 * y : ℝ) : ℂ) by
    push_cast; linear_combination -2 * (y : ℂ) * Complex.I_sq, Complex.ofReal_re]; linarith
end PaperLib.AlgebraicGeometry.HodgeStructure
