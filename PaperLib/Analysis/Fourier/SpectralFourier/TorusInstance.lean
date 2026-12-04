/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SpectralFourier.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries

/-!
# Circle Realization of `EllipticSpectrum` and Plancherel Equivalence

This module constructs the canonical closed-manifold realization
`PaperLib.SpectralFourier.circleSpectralData` of `PaperLib.SpectralFourier.EllipticSpectrum` for
the Laplacian $-\Delta_{S^1}$ on the circle $S^1 = \mathbb{R} / 2\pi \mathbb{Z}$
(`AddCircle (2 * Real.pi)`):
- dimension `dim = 1`, elliptic order `order = 2`,
- distinct eigenvalues `eigval k = (k : ℝ) ^ 2` for $k \in \mathbb{N}$,
- multiplicities `mult 0 = 1` (spanned by the constant mode $e^{0}$) and `mult (k + 1) = 2`
  (spanned by $e^{\pm i (k+1) x}$).

Using Mathlib's orthonormal Fourier Hilbert basis `fourierBasis` on
`Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))`, we construct the canonical linear
isometry equivalence `PaperLib.SpectralFourier.circleL2Equiv` between $L^2(S^1)$ and the
$L^2$-sequence space `lp circleSpectralData.Mode 2`, proving Plancherel's identity
$\|f\|_{L^2}^2 = \sum_{k=0}^\infty \|c_k(f)\|^2$ and $H^0$-norm equality under standard Lean
axioms.

## Main declarations

- `PaperLib.SpectralFourier.circleSpectralData`: the `EllipticSpectrum` of $-\Delta_{S^1}$ on
  $S^1 = \mathbb{R} / 2\pi \mathbb{Z}$.
- `PaperLib.SpectralFourier.circleL2Coeff`: the modewise Fourier-coefficient sequence in
  `circleSpectralData.CoeffSeq` associated to $f \in L^2(S^1)$.
- `PaperLib.SpectralFourier.intEquivCircleSigma`: canonical bijection
  `ℤ ≃ Σ k : ℕ, Fin (circleSpectralData.mult k)` regrouping integer frequencies by eigenspace.
- `PaperLib.SpectralFourier.circleL2Equiv`: canonical linear isometry equivalence
  `Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≃ₗᵢ[ℂ] lp circleSpectralData.Mode 2`.
- `PaperLib.SpectralFourier.circleL2_plancherel`: Plancherel identity
  $\|f\|_{L^2}^2 = \sum_{k=0}^\infty \|c_k(f)\|^2$ and `circleSpectralData.sobolevNorm 0` equality.

## References

- L. Hörmander, *Estimates for translation invariant operators in $L^p$ spaces*, Acta Math. 104
  (1960), 93–140, DOI `10.1007/bf02547187`.
- E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  Mathematical Series 32, Princeton University Press, Princeton, NJ, 1971,
  DOI `10.1515/9781400883899`.
- H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, Berlin, 2011,
  DOI `10.1007/978-3-642-16830-7`.
- P. Kurlberg and Z. Rudnick, *On Quantum Ergodicity for Linear Maps of the Torus*, Comm. Math.
  Phys. (2001), DOI `10.1007/s002200100501`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

namespace PaperLib.SpectralFourier

/-- Positivity fact `0 < 2 * Real.pi` for `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The canonical `EllipticSpectrum` of the Laplacian $-\Delta_{S^1}$ on the circle
$S^1 = \mathbb{R} / 2\pi \mathbb{Z}$, with `dim = 1`, `order = 2`, eigenvalues
$\lambda_k = k^2$, and multiplicities $d_0 = 1$, $d_{k+1} = 2$. -/
@[expose] noncomputable def circleSpectralData : EllipticSpectrum where
  dim := 1
  order := 2
  order_pos := by norm_num
  eigval k := (k : ℝ) ^ 2
  eigval_zero := by norm_num
  strictMono_eigval := fun a b hab ↦ by
    have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    nlinarith
  tendsto_eigval := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact hpow.comp tendsto_natCast_atTop_atTop
  mult
    | 0 => 1
    | _ + 1 => 2
  mult_pos k := by cases k <;> norm_num
  summable_weyl q hq := by
    have h2q : 1 < 2 * q := by
      simp only [Nat.cast_one] at hq
      linarith
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 * q))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr h2q
    refine (summable_nat_add_iff 1).mp ?_
    refine ((summable_nat_add_iff 1).mpr (hp.mul_left 2)).of_nonneg_of_le (fun k ↦ ?_) fun k ↦ ?_
    · positivity
    · have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hmult : ((match k + 1 with | 0 => 1 | _ + 1 => 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hmult]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hbase : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((k + 1 : ℕ) : ℝ) ^ 2 := by linarith
      calc (1 + ((k + 1 : ℕ) : ℝ) ^ 2) ^ (-q)
          ≤ (((k + 1 : ℕ) : ℝ) ^ 2) ^ (-q) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith)
        _ = ((k + 1 : ℕ) : ℝ) ^ (-(2 * q)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
            congr 1; push_cast; ring
        _ = (((k + 1 : ℕ) : ℝ) ^ (2 * q))⁻¹ := Real.rpow_neg hk_pos.le (2 * q)
  exists_mult_le := by
    refine ⟨2, by norm_num, fun k ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ (1 + (k : ℝ) ^ 2) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by nlinarith) (by norm_num)
    cases k with
    | zero => norm_num
    | succ k =>
      have hmult : ((match k + 1 with | 0 => 1 | _ + 1 => 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hmult]
      simp only [Nat.cast_one]
      linarith

@[simp, grind =]
theorem circleSpectralData_dim : circleSpectralData.dim = 1 := rfl

@[simp, grind =]
theorem circleSpectralData_order : circleSpectralData.order = 2 := rfl

@[simp, grind =]
theorem circleSpectralData_eigval (k : ℕ) : circleSpectralData.eigval k = (k : ℝ) ^ 2 := rfl

@[simp, grind =]
theorem circleSpectralData_mult_zero : circleSpectralData.mult 0 = 1 := rfl

@[simp, grind =]
theorem circleSpectralData_mult_succ (k : ℕ) : circleSpectralData.mult (k + 1) = 2 := rfl

/-- The `circleSpectralData`-mode Fourier-coefficient sequence of an $L^2(S^1)$ function:
- mode `0` carries the 0-th Fourier coefficient $\hat f(0) \in \mathbb{C}^1$;
- mode `k + 1` carries the pair $(\hat f(k + 1), \hat f(-(k + 1))) \in \mathbb{C}^2$. -/
@[expose] noncomputable def circleL2Coeff
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    circleSpectralData.CoeffSeq
  | 0 => (WithLp.equiv 2 (Fin 1 → ℂ)).symm fun _ ↦ fourierBasis.repr f 0
  | k + 1 =>
      (WithLp.equiv 2 (Fin 2 → ℂ)).symm
        ![fourierBasis.repr f ((k + 1 : ℕ) : ℤ), fourierBasis.repr f (-((k + 1 : ℕ) : ℤ))]

/-- Squared Euclidean norm of mode `0` of `circleL2Coeff f`. -/
theorem norm_sq_circleL2Coeff_zero
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    ‖circleL2Coeff f 0‖ ^ 2 = ‖fourierBasis.repr f 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ _ : Fin 1, ‖fourierBasis.repr f 0‖ ^ 2 = _
  simp

/-- Squared Euclidean norm of mode `k + 1` of `circleL2Coeff f`. -/
theorem norm_sq_circleL2Coeff_succ
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) (k : ℕ) :
    ‖circleL2Coeff f (k + 1)‖ ^ 2 =
      ‖fourierBasis.repr f ((k + 1 : ℕ) : ℤ)‖ ^ 2 +
        ‖fourierBasis.repr f (-((k + 1 : ℕ) : ℤ))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i : Fin 2, ‖![fourierBasis.repr f ((k + 1 : ℕ) : ℤ),
    fourierBasis.repr f (-((k + 1 : ℕ) : ℤ))] i‖ ^ 2 = _
  rw [Fin.sum_univ_two]
  simp

/-- Equivalence between `ℤ` and the disjoint union `Σ k : ℕ, Fin (circleSpectralData.mult k)`
pairing `0` with `⟨0, 0⟩` and `±(k + 1)` with `⟨k + 1, 0⟩` / `⟨k + 1, 1⟩`. -/
@[expose] def intEquivCircleSigma :
    ℤ ≃ Σ k : ℕ, Fin (circleSpectralData.mult k) where
  toFun
    | Int.ofNat 0 => ⟨0, ⟨0, by norm_num⟩⟩
    | Int.ofNat (k + 1) => ⟨k + 1, ⟨0, by norm_num⟩⟩
    | Int.negSucc k => ⟨k + 1, ⟨1, by norm_num⟩⟩
  invFun
    | ⟨0, _⟩ => 0
    | ⟨k + 1, ⟨0, _⟩⟩ => ((k + 1 : ℕ) : ℤ)
    | ⟨k + 1, ⟨1, _⟩⟩ => -((k + 1 : ℕ) : ℤ)
  left_inv z := by
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc k => rfl
  right_inv p := by
    rcases p with ⟨k, ⟨j, hj⟩⟩
    cases k with
    | zero =>
      have hj0 : j = 0 := by
        change j < 1 at hj; omega
      subst hj0; rfl
    | succ k =>
      change j < 2 at hj
      interval_cases j <;> rfl

/-- Auxiliary summability & sum equality relating a `ℤ`-indexed nonnegative series to its
`ℕ`-grouped mode sum. -/
private lemma hasSum_circle_grouping {g : ℤ → ℝ} {S : ℝ} (hg : HasSum g S) :
    HasSum (fun k : ℕ ↦ match k with
      | 0 => g 0
      | k + 1 => g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ))) S := by
  have hsig : HasSum (fun p : Σ k : ℕ, Fin (circleSpectralData.mult k) ↦
      g (intEquivCircleSigma.symm p)) S :=
    intEquivCircleSigma.symm.hasSum_iff.mpr hg
  have hfiber : ∀ k : ℕ,
      ∑ j : Fin (circleSpectralData.mult k), g (intEquivCircleSigma.symm ⟨k, j⟩) =
        match k with
        | 0 => g 0
        | k + 1 => g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ)) := fun k ↦ by
    cases k with
    | zero =>
      change ∑ j : Fin 1, g (intEquivCircleSigma.symm ⟨0, j⟩) = g 0
      simp [intEquivCircleSigma]
    | succ k =>
      change ∑ j : Fin 2, g (intEquivCircleSigma.symm ⟨k + 1, j⟩) = _
      simp [Fin.sum_univ_two, intEquivCircleSigma]
  have hprod := hsig.sigma (fun k ↦ hasSum_fintype (fun j : Fin (circleSpectralData.mult k) ↦
    g (intEquivCircleSigma.symm ⟨k, j⟩)))
  simpa only [hfiber] using hprod

/-- **Plancherel identity** for `circleL2Coeff`: the squared mode norms sum to `‖f‖ ^ 2`, and
`circleSpectralData.sobolevNorm 0 (circleL2Coeff f) = ‖f‖`. -/
theorem circleL2_plancherel
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    HasSum (fun k : ℕ ↦ ‖circleL2Coeff f k‖ ^ 2) (‖f‖ ^ 2) ∧
      circleSpectralData.MemSobolev 0 (circleL2Coeff f) ∧
      circleSpectralData.sobolevNorm 0 (circleL2Coeff f) = ‖f‖ := by
  have hlp : HasSum (fun z : ℤ ↦ ‖fourierBasis.repr f z‖ ^ 2) (‖fourierBasis.repr f‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (fourierBasis.repr f)
    simpa [ENNReal.toReal_ofNat] using h
  have hnorm_eq : ‖fourierBasis.repr f‖ ^ 2 = ‖f‖ ^ 2 := by simp
  rw [hnorm_eq] at hlp
  have hgroup := hasSum_circle_grouping hlp
  have hmatch : (fun k : ℕ ↦ ‖circleL2Coeff f k‖ ^ 2) = fun k : ℕ ↦
      match k with
      | 0 => ‖fourierBasis.repr f 0‖ ^ 2
      | k + 1 => ‖fourierBasis.repr f ((k + 1 : ℕ) : ℤ)‖ ^ 2 +
          ‖fourierBasis.repr f (-((k + 1 : ℕ) : ℤ))‖ ^ 2 := by
    funext k
    cases k with
    | zero => exact norm_sq_circleL2Coeff_zero f
    | succ k => exact norm_sq_circleL2Coeff_succ f k
  have hhas : HasSum (fun k : ℕ ↦ ‖circleL2Coeff f k‖ ^ 2) (‖f‖ ^ 2) := by
    rwa [hmatch]
  have hmem : circleSpectralData.MemSobolev 0 (circleL2Coeff f) := by
    rw [EllipticSpectrum.memSobolev_def]
    simpa using hhas.summable
  have hsob : circleSpectralData.sobolevNorm 0 (circleL2Coeff f) = ‖f‖ := by
    rw [EllipticSpectrum.sobolevNorm_def]
    have hts : ∑' k : ℕ, (1 + circleSpectralData.eigval k) ^
        (2 * (0 : ℝ) / circleSpectralData.order) * ‖circleL2Coeff f k‖ ^ 2 = ‖f‖ ^ 2 := by
      simpa using hhas.tsum_eq
    rw [hts, Real.sqrt_sq (norm_nonneg f)]
  exact ⟨hhas, hmem, hsob⟩

/-- The modewise Fourier-coefficient sequence of an $L^2(S^1)$ function lies in `ℓ²`. -/
theorem memℓp_circleL2Coeff
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) :
    Memℓp (circleL2Coeff f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simpa [ENNReal.toReal_ofNat] using (circleL2_plancherel f).1.summable

/-- Regrouping an element of `lp circleSpectralData.Mode 2` into a `ℤ`-indexed sequence preserves
`ℓ²`-membership. -/
theorem memℓp_circleLpToIntLp (u : lp circleSpectralData.Mode 2) :
    Memℓp (fun z : ℤ ↦
      let p := intEquivCircleSigma z
      u p.1 p.2) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hu : Summable (fun k : ℕ ↦ ‖u k‖ ^ 2) := by
    have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp u)
    simpa [ENNReal.toReal_ofNat] using h
  have hsig : Summable (fun p : Σ k : ℕ, Fin (circleSpectralData.mult k) ↦ ‖u p.1 p.2‖ ^ 2) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
    refine hu.congr fun k ↦ ?_
    rw [tsum_fintype, ← EuclideanSpace.norm_sq_eq (u k)]
  exact intEquivCircleSigma.summable_iff.mpr hsig

/-- Canonical complex-linear isometry equivalence between $L^2(S^1)$ (with normalized Haar measure
on `AddCircle (2 * Real.pi)`) and `lp circleSpectralData.Mode 2`. -/
@[expose] noncomputable def circleL2Equiv :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≃ₗᵢ[ℂ] lp circleSpectralData.Mode 2 where
  toFun f := ⟨circleL2Coeff f, memℓp_circleL2Coeff f⟩
  invFun u := fourierBasis.repr.symm ⟨fun z ↦
    let p := intEquivCircleSigma z
    u p.1 p.2, memℓp_circleLpToIntLp u⟩
  map_add' f g := by
    ext k j
    cases k with
    | zero =>
      change fourierBasis.repr (f + g) 0 = fourierBasis.repr f 0 + fourierBasis.repr g 0
      simp
    | succ k =>
      fin_cases j
      · change fourierBasis.repr (f + g) ((k + 1 : ℕ) : ℤ) =
          fourierBasis.repr f ((k + 1 : ℕ) : ℤ) + fourierBasis.repr g ((k + 1 : ℕ) : ℤ)
        rw [map_add, lp.coeFn_add, Pi.add_apply]
      · change fourierBasis.repr (f + g) (-((k + 1 : ℕ) : ℤ)) =
          fourierBasis.repr f (-((k + 1 : ℕ) : ℤ)) + fourierBasis.repr g (-((k + 1 : ℕ) : ℤ))
        rw [map_add, lp.coeFn_add, Pi.add_apply]
  map_smul' c f := by
    ext k j
    cases k with
    | zero =>
      change fourierBasis.repr (c • f) 0 = c * fourierBasis.repr f 0
      simp
    | succ k =>
      fin_cases j
      · change fourierBasis.repr (c • f) ((k + 1 : ℕ) : ℤ) =
          c * fourierBasis.repr f ((k + 1 : ℕ) : ℤ)
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      · change fourierBasis.repr (c • f) (-((k + 1 : ℕ) : ℤ)) =
          c * fourierBasis.repr f (-((k + 1 : ℕ) : ℤ))
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  left_inv f := by
    apply fourierBasis.repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext z
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ k => rfl
    | negSucc k => rfl
  right_inv u := by
    ext k j
    rcases j with ⟨j, hj⟩
    cases k with
    | zero =>
      change j < 1 at hj
      have hj0 : j = 0 := by omega
      subst hj0
      change fourierBasis.repr (fourierBasis.repr.symm ⟨_, memℓp_circleLpToIntLp u⟩) 0 =
        (u 0).ofLp ⟨0, hj⟩
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    | succ k =>
      change j < 2 at hj
      interval_cases j
      · change fourierBasis.repr (fourierBasis.repr.symm ⟨_, memℓp_circleLpToIntLp u⟩)
            ((k + 1 : ℕ) : ℤ) = (u (k + 1)).ofLp ⟨0, hj⟩
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      · change fourierBasis.repr (fourierBasis.repr.symm ⟨_, memℓp_circleLpToIntLp u⟩)
            (-((k + 1 : ℕ) : ℤ)) = (u (k + 1)).ofLp ⟨1, hj⟩
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.sqrt_eq_rpow]
    change Real.sqrt (∑' k : ℕ, ‖circleL2Coeff f k‖ ^ 2) = ‖f‖
    rw [(circleL2_plancherel f).1.tsum_eq, Real.sqrt_sq (norm_nonneg f)]

@[simp, grind =]
theorem circleL2Equiv_apply_coeff
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))) (k : ℕ) :
    circleL2Equiv f k = circleL2Coeff f k := rfl

end PaperLib.SpectralFourier
