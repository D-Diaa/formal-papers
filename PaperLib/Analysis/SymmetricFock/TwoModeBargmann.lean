/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FockSpace.ProductFock
public import PaperLib.Analysis.SymmetricFock.TwoModeSchwartz

import PaperLib.Analysis.FockSpace.MultiPartialDeriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Two-Mode Segal–Bargmann Equivalence and Schwartz Characterization

Constructs the unitary Segal–Bargmann equivalence `SymmetricFock.twoModeBargmannEquiv` between
the two-mode bosonic Fock space `SymmetricFock.SymFock SymmetricFock.TwoModeOneParticle` and the
two-variable Bargmann–Fock Hilbert space `Complex.MultiBargmannFockSpace 1 2`, proves the Gaussian
$L^2$-integrability estimate for quadratic-exponential monomial weights, establishes the reproducing
kernel formula on `Complex.MultiBargmannFockSpace 1 2`, and gives the Bargmann-space polynomial
moment criterion for membership in `SymmetricFock.SchwartzFock SymmetricFock.TwoModeOneParticle`.

## Main declarations

* `SymmetricFock.memLp_monomial_mul_exp_quad_gaussianPiMeasure`,
  `SymmetricFock.integral_exp_conj_mul_exp_gaussianPlanarMeasure`
* `SymmetricFock.bargmannExpVec`, `SymmetricFock.bargmannExpVec_def`,
  `SymmetricFock.bargmannExpVec_apply`, `SymmetricFock.inner_bargmannExpVec`,
  `SymmetricFock.inner_multiFockMonomial_bargmannExpVec`
* `SymmetricFock.twoModeBargmannEquiv`, `SymmetricFock.twoModeBargmannEquiv_twoModeKet`,
  `SymmetricFock.twoModeBargmannEquiv_symm_multiFockMonomial`,
  `SymmetricFock.twoModeBargmannEquiv_expVec`,
  `SymmetricFock.twoModeBargmannEquiv_symm_bargmannExpVec`,
  `SymmetricFock.twoModeBargmannEquiv_vacuum`,
  `SymmetricFock.multiBargmannFockSpace_apply_eq_inner`,
  `SymmetricFock.continuous_multiBargmannFockSpace_eval`,
  `SymmetricFock.dense_span_range_bargmannExpVec`
* `SymmetricFock.schwartzFock_of_mul_monomial_memLp`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

section SegalBargmann

/-- Monomials times complex linear-quadratic exponentials $\exp(a_0 w_0 + a_1 w_1 - t w_0 w_1)$
with $\|t\| < 1$ are square-integrable with respect to the two-mode Bargmann Gaussian measure
`Complex.gaussianPiMeasure 1 2`. -/
theorem memLp_monomial_mul_exp_quad_gaussianPiMeasure
    {t : ℂ} (ht : ‖t‖ < 1) (a : Fin 2 → ℂ) (m₁ m₂ : ℕ) :
    MemLp (fun w : Fin 2 → ℂ ↦
      w 0 ^ m₁ * w 1 ^ m₂ * Complex.exp (a 0 * w 0 + a 1 * w 1 - t * w 0 * w 1))
      2 (Complex.gaussianPiMeasure 1 2) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  let δ : ℝ := (1 - ‖t‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let g : Fin 2 → ℂ → ℝ := fun j u ↦
    ‖u‖ ^ (2 * (if j = 0 then m₁ else m₂)) * Real.exp ((1 - δ) * ‖u‖ ^ 2)
  have hg_int : ∀ j : Fin 2, Integrable (g j) (Complex.gaussianPlanarMeasure 1) := fun j ↦ by
    rw [Complex.integrable_gaussianPlanarMeasure_iff zero_le_one]
    have hbase := (Complex.integrable_gaussianPlanarMeasure_iff hδ.le).mp
      (Complex.integrable_norm_pow_gaussianPlanarMeasure hδ (2 * (if j = 0 then m₁ else m₂)))
    simp only [smul_eq_mul] at hbase ⊢
    refine (hbase.const_mul (δ⁻¹)).congr (ae_of_all _ fun u ↦ ?_)
    dsimp [g]
    have hδ1 : -(1 : ℝ) * ‖u‖ ^ 2 + (1 - δ) * ‖u‖ ^ 2 = -δ * ‖u‖ ^ 2 := by ring
    calc δ⁻¹ * (δ / π * Real.exp (-δ * ‖u‖ ^ 2) * ‖u‖ ^ (2 * if j = 0 then m₁ else m₂))
        = (1 / π * (Real.exp (-1 * ‖u‖ ^ 2) * Real.exp ((1 - δ) * ‖u‖ ^ 2))) *
            ‖u‖ ^ (2 * if j = 0 then m₁ else m₂) := by
          rw [← Real.exp_add, hδ1]; field_simp [hδ.ne']
      _ = 1 / π * Real.exp (-1 * ‖u‖ ^ 2) *
            (‖u‖ ^ (2 * if j = 0 then m₁ else m₂) * Real.exp ((1 - δ) * ‖u‖ ^ 2)) := by ring
  have hprod : Integrable (fun w : Fin 2 → ℂ ↦ ∏ j : Fin 2, g j (w j))
      (Complex.gaussianPiMeasure 1 2) := by
    rw [Complex.gaussianPiMeasure_def]; exact MeasureTheory.Integrable.fintype_prod hg_int
  refine (hprod.const_mul (Real.exp ((‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) / δ))).mono'
    ((by fun_prop : Continuous fun w : Fin 2 → ℂ ↦ ‖w 0 ^ m₁ * w 1 ^ m₂ *
      Complex.exp (a 0 * w 0 + a 1 * w 1 - t * w 0 * w 1)‖ ^ 2).aestronglyMeasurable)
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Fin.prod_univ_two]; dsimp [g]
  have hsq : ∀ b x : ℝ, 2 * b * x ≤ δ * x ^ 2 + b ^ 2 / δ := fun b x ↦ by
    have hmul : δ * (2 * b * x) ≤ δ * (δ * x ^ 2 + b ^ 2 / δ) := by
      calc δ * (2 * b * x) ≤ δ * (2 * b * x) + (δ * x - b) ^ 2 :=
            by linarith [sq_nonneg (δ * x - b)]
        _ = δ * (δ * x ^ 2 + b ^ 2 / δ) := by field_simp [hδ.ne']; ring
    exact le_of_mul_le_mul_left hmul hδ
  have hexp_re : 2 * (a 0 * w 0 + a 1 * w 1 - t * w 0 * w 1).re ≤
      (‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) / δ + (1 - δ) * ‖w 0‖ ^ 2 + (1 - δ) * ‖w 1‖ ^ 2 := by
    have hre : (a 0 * w 0 + a 1 * w 1 - t * w 0 * w 1).re ≤
        ‖a 0‖ * ‖w 0‖ + ‖a 1‖ * ‖w 1‖ + ‖t‖ * ‖w 0‖ * ‖w 1‖ :=
      (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (by
        have hadd := norm_add_le (a 0 * w 0) (a 1 * w 1)
        simp only [norm_mul] at hadd ⊢; linarith))
    have hs0 := hsq ‖a 0‖ ‖w 0‖
    have hs1 := hsq ‖a 1‖ ‖w 1‖
    have h12 : (0 : ℝ) ≤ 1 - 2 * δ := by dsimp [δ]; linarith [norm_nonneg t]
    have h3 : 2 * (‖t‖ * ‖w 0‖ * ‖w 1‖) ≤
        (1 - 2 * δ) * ‖w 0‖ ^ 2 + (1 - 2 * δ) * ‖w 1‖ ^ 2 := by
      rw [show ‖t‖ = 1 - 2 * δ by dsimp [δ]; ring]
      nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖), h12]
    rw [add_div]; linarith
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_exp, mul_pow, mul_pow,
    ← Real.exp_nat_mul, Nat.cast_ofNat]
  have hexp_le : Real.exp (2 * (a 0 * w 0 + a 1 * w 1 - t * w 0 * w 1).re) ≤
      Real.exp ((‖a 0‖ ^ 2 + ‖a 1‖ ^ 2) / δ) *
        (Real.exp ((1 - δ) * ‖w 0‖ ^ 2) * Real.exp ((1 - δ) * ‖w 1‖ ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  rw [← pow_mul, ← pow_mul, mul_comm m₁ 2, mul_comm m₂ 2]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)

/-- Gaussian reproducing-kernel integral on `Complex.gaussianPlanarMeasure α` (`0 < α`). -/
theorem integral_exp_conj_mul_exp_gaussianPlanarMeasure {α : ℝ} (hα : 0 < α) (u v : ℂ) :
    (∫ w : ℂ, Complex.exp (u * conj w) * Complex.exp (v * w) ∂Complex.gaussianPlanarMeasure α) =
      Complex.exp (u * v / (α : ℂ)) := by
  have : Fact (0 < α) := ⟨hα⟩
  have h1 : ∀ w : ℂ, Complex.exp (u * conj w) =
      conj (Complex.fockKernel α (u / (α : ℂ)) w) := fun w ↦ by
    rw [Complex.fockKernel_apply, ← Complex.exp_conj]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_conj,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα.ne')]
  have h2 : ∀ w : ℂ, Complex.exp (v * w) =
      Complex.fockKernel α (conj v / (α : ℂ)) w := fun w ↦ by
    rw [Complex.fockKernel_apply, map_div₀, Complex.conj_ofReal, Complex.conj_conj,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα.ne')]
  simp_rw [h1, h2]
  rw [← Complex.BargmannFockSpace.inner_eq_integral, Complex.inner_fockKernel, map_div₀,
    Complex.conj_ofReal, Complex.conj_conj]
  congr 1; field_simp [Complex.ofReal_ne_zero.mpr hα.ne']

/-- Bargmann-space coherent vector `bargmannExpVec f (z) = exp (f 0 * z 0 + f 1 * z 1)` in
`Complex.MultiBargmannFockSpace 1 2`. -/
@[expose] def bargmannExpVec (f : TwoModeOneParticle) : Complex.MultiBargmannFockSpace 1 2 :=
  Complex.MultiBargmannFockSpace.ofEntire
    (f := fun z : Fin 2 → ℂ ↦ Complex.exp (f 0 * z 0 + f 1 * z 1))
    (by fun_prop)
    (by simpa using memLp_monomial_mul_exp_quad_gaussianPiMeasure (t := 0) (by norm_num) f 0 0)

/-- Unfolding lemma for `bargmannExpVec`. -/
theorem bargmannExpVec_def (f : TwoModeOneParticle) :
    bargmannExpVec f = Complex.MultiBargmannFockSpace.ofEntire
      (f := fun z : Fin 2 → ℂ ↦ Complex.exp (f 0 * z 0 + f 1 * z 1))
      (by fun_prop)
      (by simpa using memLp_monomial_mul_exp_quad_gaussianPiMeasure (t := 0) (by norm_num) f 0 0) :=
  rfl

/-- Pointwise evaluation of `bargmannExpVec`. -/
@[simp, grind =] theorem bargmannExpVec_apply (f : TwoModeOneParticle) (z : Fin 2 → ℂ) :
    bargmannExpVec f z = Complex.exp (f 0 * z 0 + f 1 * z 1) := by
  rw [bargmannExpVec_def, Complex.MultiBargmannFockSpace.ofEntire_apply]

/-- Reproducing-kernel inner product of Bargmann coherent vectors:
`⟪bargmannExpVec f, bargmannExpVec g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ`. -/
@[simp, grind =] theorem inner_bargmannExpVec (f g : TwoModeOneParticle) :
    ⟪bargmannExpVec f, bargmannExpVec g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ := by
  rw [Complex.MultiBargmannFockSpace.inner_eq_integral, Complex.gaussianPiMeasure_def]
  have heq : (fun z : Fin 2 → ℂ ↦ conj (bargmannExpVec f z) * bargmannExpVec g z) =
      fun z : Fin 2 → ℂ ↦ ∏ j : Fin 2, Complex.exp (conj (f j) * conj (z j)) *
        Complex.exp (g j * z j) := by
    ext z; simp only [Fin.prod_univ_two, bargmannExpVec_apply, ← Complex.exp_conj, map_add,
      map_mul, ← Complex.exp_add]; congr 1; ring
  rw [heq, MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (w : ℂ) ↦
      Complex.exp (conj (f j) * conj w) * Complex.exp (g j * w)), Fin.prod_univ_two,
    integral_exp_conj_mul_exp_gaussianPlanarMeasure zero_lt_one,
    integral_exp_conj_mul_exp_gaussianPlanarMeasure zero_lt_one, ← Complex.exp_add]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]; dsimp [dotProduct]; rw [Fin.sum_univ_two]
  simp [mul_comm]

/-- Overlap of `Complex.multiFockMonomial 1 2 ![n₁, n₂]` with `bargmannExpVec f`. -/
@[simp, grind =] theorem inner_multiFockMonomial_bargmannExpVec (n₁ n₂ : ℕ)
    (f : TwoModeOneParticle) :
    ⟪Complex.multiFockMonomial 1 2 ![n₁, n₂], bargmannExpVec f⟫_ℂ =
      (f 0 ^ n₁ * f 1 ^ n₂) /
        ((Real.sqrt ((n₁.factorial * n₂.factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [Complex.MultiBargmannFockSpace.inner_eq_integral, Complex.gaussianPiMeasure_def]
  have heq : (fun z : Fin 2 → ℂ ↦
      conj (Complex.multiFockMonomial 1 2 ![n₁, n₂] z) * bargmannExpVec f z) =
      fun z : Fin 2 → ℂ ↦ ∏ j : Fin 2,
        conj (Complex.fockMonomial 1 (![n₁, n₂] j) (z j)) *
          Complex.fockKernel 1 (conj (f j)) (z j) := by
    ext z
    rw [Fin.prod_univ_two, Complex.multiFockMonomial_apply, bargmannExpVec_apply,
      Complex.fockMonomial_apply, Complex.fockMonomial_apply, Complex.fockKernel_apply,
      Complex.fockKernel_apply, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
      one_div, map_mul, Complex.conj_ofReal, map_pow, Complex.conj_conj, Complex.ofReal_one,
      one_mul]
    rw [mul_inv, Real.sqrt_mul (by positivity), Complex.exp_add]; push_cast; ring
  rw [heq, MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (w : ℂ) ↦
      conj (Complex.fockMonomial 1 (![n₁, n₂] j) w) *
        Complex.fockKernel 1 (conj (f j)) w), Fin.prod_univ_two]
  have h1 : ∀ (n : ℕ) (c : ℂ),
      (∫ w : ℂ, conj (Complex.fockMonomial 1 n w) * Complex.fockKernel 1 (conj c) w
        ∂Complex.gaussianPlanarMeasure 1) =
        c ^ n / ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) := fun n c ↦ by
    rw [← Complex.BargmannFockSpace.inner_eq_integral, ← inner_conj_symm,
      Complex.inner_fockKernel_left, Complex.fockMonomial_apply]
    simp [div_eq_inv_mul, mul_comm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h1]
  rw [div_mul_div_comm, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]

private theorem orthonormal_twoModeFin2 :
    Orthonormal ℂ (fun β : Fin 2 → ℕ ↦ twoModeKet (β 0) (β 1)) := by
  rw [orthonormal_iff_ite]; intro β γ; rw [inner_twoModeKet]
  by_cases h : β = γ
  · subst h; simp
  · have hp : (β 0, β 1) ≠ (γ 0, γ 1) := fun h0 ↦
      h (by ext j; fin_cases j <;> simp [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2])
    simp [h, hp]

private theorem orthogonal_span_twoModeFin2_eq_bot :
    (Submodule.span ℂ (Set.range (fun β : Fin 2 → ℕ ↦ twoModeKet (β 0) (β 1))))ᗮ = ⊥ := by
  have hr : Set.range (fun β : Fin 2 → ℕ ↦ twoModeKet (β 0) (β 1)) =
      Set.range (fun p : ℕ × ℕ ↦ twoModeKet p.1 p.2) := by
    ext x; constructor
    · rintro ⟨β, rfl⟩; exact ⟨(β 0, β 1), rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨![p.1, p.2], rfl⟩
  rw [hr]; exact orthogonal_span_twoModeKet_eq_bot

private def twoModeFin2Basis : HilbertBasis (Fin 2 → ℕ) ℂ (SymFock TwoModeOneParticle) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_twoModeFin2 orthogonal_span_twoModeFin2_eq_bot

private theorem twoModeFin2Basis_apply (β : Fin 2 → ℕ) :
    twoModeFin2Basis β = twoModeKet (β 0) (β 1) := by
  rw [twoModeFin2Basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Unitary Segal–Bargmann equivalence between `SymFock TwoModeOneParticle` and
`Complex.MultiBargmannFockSpace 1 2`, mapping `twoModeKet n₁ n₂` to
`multiFockMonomial 1 2 ![n₁, n₂]` and `expVec f` to `bargmannExpVec f`. -/
def twoModeBargmannEquiv :
    SymFock TwoModeOneParticle ≃ₗᵢ[ℂ] Complex.MultiBargmannFockSpace 1 2 :=
  twoModeFin2Basis.repr.trans (Complex.multiFockMonomialBasis 1 2).repr.symm

/-- `twoModeBargmannEquiv` maps `twoModeKet n₁ n₂` to `multiFockMonomial 1 2 ![n₁, n₂]`. -/
@[simp, grind =] theorem twoModeBargmannEquiv_twoModeKet (n₁ n₂ : ℕ) :
    twoModeBargmannEquiv (twoModeKet n₁ n₂) = Complex.multiFockMonomial 1 2 ![n₁, n₂] := by
  have h1 : twoModeKet n₁ n₂ = twoModeFin2Basis ![n₁, n₂] := (twoModeFin2Basis_apply ![n₁, n₂]).symm
  rw [twoModeBargmannEquiv, LinearIsometryEquiv.trans_apply, h1, twoModeFin2Basis.repr_self,
    (Complex.multiFockMonomialBasis 1 2).repr_symm_single, Complex.coe_multiFockMonomialBasis]

/-- `twoModeBargmannEquiv.symm` maps `multiFockMonomial 1 2 β` to `twoModeKet (β 0) (β 1)`. -/
@[simp, grind =] theorem twoModeBargmannEquiv_symm_multiFockMonomial (β : Fin 2 → ℕ) :
    twoModeBargmannEquiv.symm (Complex.multiFockMonomial 1 2 β) = twoModeKet (β 0) (β 1) := by
  have h1 : Complex.multiFockMonomial 1 2 β = Complex.multiFockMonomialBasis 1 2 β := by
    rw [Complex.coe_multiFockMonomialBasis]
  rw [twoModeBargmannEquiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply, h1, (Complex.multiFockMonomialBasis 1 2).repr_self,
    twoModeFin2Basis.repr_symm_single, twoModeFin2Basis_apply]

/-- `twoModeBargmannEquiv` maps `expVec f` to `bargmannExpVec f`. -/
@[simp, grind =] theorem twoModeBargmannEquiv_expVec (f : TwoModeOneParticle) :
    twoModeBargmannEquiv (expVec f) = bargmannExpVec f := by
  refine (Complex.multiFockMonomialBasis 1 2).repr.injective (lp.ext (funext fun β ↦ ?_))
  rw [(Complex.multiFockMonomialBasis 1 2).repr_apply_apply,
    (Complex.multiFockMonomialBasis 1 2).repr_apply_apply, Complex.coe_multiFockMonomialBasis]
  have hβ : β = ![β 0, β 1] := by ext j; fin_cases j <;> rfl
  rw [hβ, inner_multiFockMonomial_bargmannExpVec, ← twoModeBargmannEquiv_twoModeKet (β 0) (β 1),
    twoModeBargmannEquiv.inner_map_map, inner_twoModeKet_expVec]

/-- `twoModeBargmannEquiv.symm` maps `bargmannExpVec f` to `expVec f`. -/
@[simp, grind =] theorem twoModeBargmannEquiv_symm_bargmannExpVec (f : TwoModeOneParticle) :
    twoModeBargmannEquiv.symm (bargmannExpVec f) = expVec f := by
  rw [← twoModeBargmannEquiv_expVec, twoModeBargmannEquiv.symm_apply_apply]

/-- `twoModeBargmannEquiv` maps `vacuum` to `multiFockMonomial 1 2 0`. -/
@[simp] theorem twoModeBargmannEquiv_vacuum :
    twoModeBargmannEquiv vacuum = Complex.multiFockMonomial 1 2 0 := by
  rw [← twoModeKet_zero_zero, twoModeBargmannEquiv_twoModeKet]
  congr 1; ext j; fin_cases j <;> rfl

/-- Reproducing-kernel point evaluation on `Complex.MultiBargmannFockSpace 1 2`:
`F z = ⟪bargmannExpVec (WithLp.toLp 2 (fun j ↦ conj (z j))), F⟫_ℂ`. -/
theorem multiBargmannFockSpace_apply_eq_inner (F : Complex.MultiBargmannFockSpace 1 2)
    (z : Fin 2 → ℂ) :
    F z = ⟪bargmannExpVec (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (z j))), F⟫_ℂ := by
  have hsum : HasSum (fun β : Fin 2 → ℕ ↦
      (∏ j : Fin 2, z j ^ β j) • Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 β)
      (F z) :=
    Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
      Complex.isCompleteReinhardt_univ F.differentiable.differentiableOn (mem_univ z)
  have hparseval := (Complex.multiFockMonomialBasis 1 2).hasSum_inner_mul_inner
    (bargmannExpVec (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (z j)))) F
  refine hsum.unique (hparseval.congr_fun fun β ↦ ?_)
  have hβ : β = ![β 0, β 1] := by ext j; fin_cases j <;> rfl
  rw [Complex.coe_multiFockMonomialBasis, hβ,
    ← inner_conj_symm _ (Complex.multiFockMonomial 1 2 ![β 0, β 1]),
    inner_multiFockMonomial_bargmannExpVec, F.inner_multiFockMonomial_left ![β 0, β 1]]
  simp only [map_div₀, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal, one_pow,
    one_mul, smul_eq_mul, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  change (z 0 ^ (β 0) * z 1 ^ (β 1)) *
      Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![β 0, β 1] =
    (z 0 ^ (β 0) * z 1 ^ (β 1)) /
      ((Real.sqrt (((β 0).factorial * (β 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
      ((((β 0).factorial : ℂ) * ((β 1).factorial : ℂ)) *
        Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![β 0, β 1] /
        ((Real.sqrt (((β 0).factorial : ℝ) * ((β 1).factorial : ℝ)) : ℝ) : ℂ))
  have hpos2 : (0 : ℝ) < ((β 0).factorial : ℝ) * ((β 1).factorial : ℝ) := by positivity
  have hsq : ((Real.sqrt (((β 0).factorial : ℝ) * ((β 1).factorial : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (((β 0).factorial : ℝ) * ((β 1).factorial : ℝ)) : ℝ) : ℂ) =
      ((β 0).factorial : ℂ) * ((β 1).factorial : ℂ) := by
    have hc : ((Real.sqrt (((β 0).factorial : ℝ) * ((β 1).factorial : ℝ)) : ℝ) : ℂ) *
        ((Real.sqrt (((β 0).factorial : ℝ) * ((β 1).factorial : ℝ)) : ℝ) : ℂ) =
        ((((β 0).factorial : ℝ) * ((β 1).factorial : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpos2.le
    rw [hc]; push_cast; rfl
  have hne2 : ((β 0).factorial : ℂ) * ((β 1).factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [Nat.cast_mul, div_mul_div_comm, hsq, mul_div_assoc (z 0 ^ (β 0) * z 1 ^ (β 1)),
    mul_div_cancel_left₀ _ hne2]

/-- Point evaluation on `Complex.MultiBargmannFockSpace 1 2` is continuous. -/
theorem continuous_multiBargmannFockSpace_eval (z : Fin 2 → ℂ) :
    Continuous fun F : Complex.MultiBargmannFockSpace 1 2 ↦ F z :=
  (innerSL ℂ (bargmannExpVec (WithLp.toLp 2 (fun j : Fin 2 ↦ conj (z j))))).continuous.congr
    fun F ↦ (multiBargmannFockSpace_apply_eq_inner F z).symm

/-- The span of `bargmannExpVec` is dense in `Complex.MultiBargmannFockSpace 1 2`. -/
theorem dense_span_range_bargmannExpVec :
    Dense (Submodule.span ℂ (Set.range bargmannExpVec) :
      Set (Complex.MultiBargmannFockSpace 1 2)) := by
  have himg : (Submodule.span ℂ (Set.range (expVec (H := TwoModeOneParticle)))).map
      (twoModeBargmannEquiv :
        SymFock TwoModeOneParticle →ₗ[ℂ] Complex.MultiBargmannFockSpace 1 2) =
      Submodule.span ℂ (Set.range bargmannExpVec) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1; ext F; constructor
    · rintro ⟨f, rfl⟩; exact ⟨f, (twoModeBargmannEquiv_expVec f).symm⟩
    · rintro ⟨f, rfl⟩; exact ⟨f, twoModeBargmannEquiv_expVec f⟩
  refine dense_iff_inter_open.mpr fun U hUo ⟨F, hF⟩ ↦ ?_
  have hpre : ((twoModeBargmannEquiv ⁻¹' U) ∩
      (Submodule.span ℂ (Set.range (expVec (H := TwoModeOneParticle))) :
        Set (SymFock TwoModeOneParticle))).Nonempty :=
    dense_span_range_expVec.inter_open_nonempty (twoModeBargmannEquiv ⁻¹' U)
      (hUo.preimage twoModeBargmannEquiv.continuous)
      ⟨twoModeBargmannEquiv.symm F, by simpa using hF⟩
  obtain ⟨Ψ, hΨU, hΨspan⟩ := hpre
  refine ⟨twoModeBargmannEquiv Ψ, hΨU, ?_⟩
  rw [← himg]
  exact ⟨Ψ, hΨspan, rfl⟩

private lemma pow_mul_factorial_le_add_factorial (n m : ℕ) :
    (n : ℝ) ^ m * (n.factorial : ℝ) ≤ ((n + m).factorial : ℝ) := by
  exact_mod_cast (by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      have hle : n ≤ n + m := Nat.le_add_right n m
      calc n ^ m * n * n.factorial
          = (n ^ m * n.factorial) * n := by ring
        _ ≤ (n + m).factorial * (n + m + 1) :=
            Nat.mul_le_mul ih (hle.trans (Nat.le_succ _))
        _ = (n + m + 1) * (n + m).factorial := mul_comm _ _ :
    n ^ m * n.factorial ≤ (n + m).factorial)

private lemma holomorphicTaylorCoeff_mul_monomial (F : Complex.MultiBargmannFockSpace 1 2)
    (n₁ n₂ m₁ m₂ : ℕ) :
    Complex.holomorphicTaylorCoeff
      (fun w : Fin 2 → ℂ ↦ w 0 ^ m₁ * w 1 ^ m₂ * F w) 0 ![n₁ + m₁, n₂ + m₂] =
      Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![n₁, n₂] := by
  let U : (Fin 2 → ℂ) → ℂ := fun w ↦ ∏ j : Fin 2, w j ^ ![m₁, m₂] j
  have hU_diff : Differentiable ℂ U := by fun_prop
  have hUF_eq : (fun w : Fin 2 → ℂ ↦ w 0 ^ m₁ * w 1 ^ m₂ * F w) = U * F := by
    ext w; simp [U, Fin.prod_univ_two]
  rw [hUF_eq]
  have hprod_ne : (∏ j : Fin 2, ((![n₁ + m₁, n₂ + m₂] j).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine mul_left_cancel₀ hprod_ne ?_
  rw [← Complex.multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff
    (hU_diff.mul F.differentiable) ![n₁ + m₁, n₂ + m₂],
    Complex.multiPartialDeriv_mul ![n₁ + m₁, n₂ + m₂] hU_diff F.differentiable]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  have hm_mem : (![m₁, m₂] : Fin 2 → ℕ) ∈ Complex.multiIndexIic ![n₁ + m₁, n₂ + m₂] := by
    rw [Complex.mem_multiIndexIic, Pi.le_def]
    intro j; fin_cases j <;> simp
  have hterm_zero : ∀ β ∈ Complex.multiIndexIic ![n₁ + m₁, n₂ + m₂],
      β ≠ ![m₁, m₂] →
      ((∏ j : Fin 2, (![n₁ + m₁, n₂ + m₂] j).choose (β j) : ℕ) : ℂ) *
        (Complex.multiPartialDeriv β U 0 *
          Complex.multiPartialDeriv (![n₁ + m₁, n₂ + m₂] - β) F 0) = 0 := by
    intro β _ hne
    rw [Complex.multiPartialDeriv_monomial_zero β ![m₁, m₂]]
    simp [hne]
  rw [Finset.sum_eq_single_of_mem ![m₁, m₂] hm_mem hterm_zero,
    Complex.multiPartialDeriv_monomial_zero ![m₁, m₂] ![m₁, m₂]]
  simp only [↓reduceIte]
  have hsub : ![n₁ + m₁, n₂ + m₂] - ![m₁, m₂] = ![n₁, n₂] := by
    ext j; fin_cases j <;> simp
  rw [hsub, Complex.multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff F.differentiable]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_mul]
  have hc1 : (((n₁ + m₁).choose m₁ : ℕ) : ℂ) * (m₁.factorial : ℂ) * (n₁.factorial : ℂ) =
      ((n₁ + m₁).factorial : ℂ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m₁ n₁)
      simpa only [Nat.add_sub_cancel, ← mul_assoc] using h)
  have hc2 : (((n₂ + m₂).choose m₂ : ℕ) : ℂ) * (m₂.factorial : ℂ) * (n₂.factorial : ℂ) =
      ((n₂ + m₂).factorial : ℂ) := by
    exact_mod_cast (by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m₂ n₂)
      simpa only [Nat.add_sub_cancel, ← mul_assoc] using h)
  calc (((n₁ + m₁).choose m₁ : ℕ) : ℂ) * (((n₂ + m₂).choose m₂ : ℕ) : ℂ) *
        ((m₁.factorial : ℂ) * (m₂.factorial : ℂ) *
          ((n₁.factorial : ℂ) * (n₂.factorial : ℂ) *
            Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![n₁, n₂]))
      = ((((n₁ + m₁).choose m₁ : ℕ) : ℂ) * (m₁.factorial : ℂ) * (n₁.factorial : ℂ)) *
          ((((n₂ + m₂).choose m₂ : ℕ) : ℂ) * (m₂.factorial : ℂ) * (n₂.factorial : ℂ)) *
          Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![n₁, n₂] := by ring
    _ = ((n₁ + m₁).factorial : ℂ) * ((n₂ + m₂).factorial : ℂ) *
          Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![n₁, n₂] := by rw [hc1, hc2]

private lemma norm_sq_inner_multiFockMonomial (F : Complex.MultiBargmannFockSpace 1 2)
    (n₁ n₂ : ℕ) :
    ‖⟪Complex.multiFockMonomial 1 2 ![n₁, n₂], F⟫_ℂ‖ ^ 2 =
      ((n₁.factorial * n₂.factorial : ℕ) : ℝ) *
        ‖Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![n₁, n₂]‖ ^ 2 := by
  rw [F.inner_multiFockMonomial_left ![n₁, n₂]]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, one_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow]
  have hfac : (n₁.factorial : ℝ) * (n₂.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  push_cast
  rw [Real.sq_sqrt (by positivity)]
  field_simp [hfac]

/-- Bargmann criterion for membership in `SchwartzFock TwoModeOneParticle`: if all monomial
multiples `w 0 ^ m₁ * w 1 ^ m₂ * F w` lie in $L^2(\mu)$, then `twoModeBargmannEquiv.symm F` lies
in `SchwartzFock TwoModeOneParticle`. -/
theorem schwartzFock_of_mul_monomial_memLp
    (F : Complex.MultiBargmannFockSpace 1 2)
    (hmem : ∀ m₁ m₂ : ℕ, MemLp (fun w : Fin 2 → ℂ ↦ w 0 ^ m₁ * w 1 ^ m₂ * F w) 2
      (Complex.gaussianPiMeasure 1 2)) :
    twoModeBargmannEquiv.symm F ∈ SchwartzFock TwoModeOneParticle := by
  rw [mem_schwartzFock_twoMode_iff]
  have hcoord : ∀ m₁ m₂ : ℕ, Summable fun p : ℕ × ℕ ↦
      (p.1 : ℝ) ^ m₁ * (p.2 : ℝ) ^ m₂ *
        ‖⟪twoModeKet p.1 p.2, twoModeBargmannEquiv.symm F⟫_ℂ‖ ^ 2 := by
    intro m₁ m₂
    let Fm : Complex.MultiBargmannFockSpace 1 2 :=
      Complex.MultiBargmannFockSpace.ofEntire (by fun_prop) (hmem m₁ m₂)
    have hFm_sum : Summable fun p : ℕ × ℕ ↦
        ‖⟪Complex.multiFockMonomial 1 2 ![p.1 + m₁, p.2 + m₂], Fm⟫_ℂ‖ ^ 2 := by
      have hlp := lp.memℓp ((Complex.multiFockMonomialBasis 1 2).repr Fm)
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hlp
      simp only [ENNReal.toReal_ofNat, Real.rpow_two,
        (Complex.multiFockMonomialBasis 1 2).repr_apply_apply,
        Complex.coe_multiFockMonomialBasis] at hlp
      let φ : ℕ × ℕ → (Fin 2 → ℕ) := fun p ↦ ![p.1 + m₁, p.2 + m₂]
      have hinj : Function.Injective φ := fun p q hpq ↦ by
        have h0 : p.1 + m₁ = q.1 + m₁ := by simpa [φ] using congr_fun hpq 0
        have h1 : p.2 + m₂ = q.2 + m₂ := by simpa [φ] using congr_fun hpq 1
        ext <;> omega
      exact hlp.comp_injective hinj
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hFm_sum
    have hsym := twoModeBargmannEquiv_symm_multiFockMonomial ![p.1, p.2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsym
    rw [← hsym, twoModeBargmannEquiv.symm.inner_map_map,
      norm_sq_inner_multiFockMonomial, norm_sq_inner_multiFockMonomial]
    have hcoe : (Fm : (Fin 2 → ℂ) → ℂ) = fun w : Fin 2 → ℂ ↦ w 0 ^ m₁ * w 1 ^ m₂ * F w :=
      Complex.MultiBargmannFockSpace.coe_ofEntire _ _
    rw [hcoe, holomorphicTaylorCoeff_mul_monomial]
    simp only [Nat.cast_mul]
    have h1 := pow_mul_factorial_le_add_factorial p.1 m₁
    have h2 := pow_mul_factorial_le_add_factorial p.2 m₂
    calc (p.1 : ℝ) ^ m₁ * (p.2 : ℝ) ^ m₂ *
          ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) *
            ‖Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![p.1, p.2]‖ ^ 2)
        = ((p.1 : ℝ) ^ m₁ * (p.1.factorial : ℝ)) * ((p.2 : ℝ) ^ m₂ * (p.2.factorial : ℝ)) *
            ‖Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![p.1, p.2]‖ ^ 2 := by ring
      _ ≤ ((p.1 + m₁).factorial : ℝ) * ((p.2 + m₂).factorial : ℝ) *
            ‖Complex.holomorphicTaylorCoeff (F : (Fin 2 → ℂ) → ℂ) 0 ![p.1, p.2]‖ ^ 2 := by gcongr
  intro m
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
    (((hcoord m 0).add (hcoord 0 m)).mul_left (2 ^ m))
  have hpow : ((p.1 + p.2 : ℕ) : ℝ) ^ m ≤ 2 ^ m * ((p.1 : ℝ) ^ m + (p.2 : ℝ) ^ m) := by
    have hle : ((p.1 + p.2 : ℕ) : ℝ) ≤ 2 * max (p.1 : ℝ) (p.2 : ℝ) := by
      push_cast
      linarith [le_max_left (p.1 : ℝ) (p.2 : ℝ), le_max_right (p.1 : ℝ) (p.2 : ℝ)]
    calc ((p.1 + p.2 : ℕ) : ℝ) ^ m
        ≤ (2 * max (p.1 : ℝ) (p.2 : ℝ)) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hle m
      _ = 2 ^ m * (max (p.1 : ℝ) (p.2 : ℝ)) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * ((p.1 : ℝ) ^ m + (p.2 : ℝ) ^ m) := by
          gcongr
          rcases le_total (p.1 : ℝ) (p.2 : ℝ) with hp | hp
          · rw [max_eq_right hp]; linarith [pow_nonneg (Nat.cast_nonneg p.1 : (0 : ℝ) ≤ p.1) m]
          · rw [max_eq_left hp]; linarith [pow_nonneg (Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2) m]
  simp only [pow_zero, mul_one, one_mul]
  calc ((p.1 + p.2 : ℕ) : ℝ) ^ m * ‖⟪twoModeKet p.1 p.2, twoModeBargmannEquiv.symm F⟫_ℂ‖ ^ 2
      ≤ (2 ^ m * ((p.1 : ℝ) ^ m + (p.2 : ℝ) ^ m)) *
          ‖⟪twoModeKet p.1 p.2, twoModeBargmannEquiv.symm F⟫_ℂ‖ ^ 2 := by gcongr
    _ = 2 ^ m * ((p.1 : ℝ) ^ m * ‖⟪twoModeKet p.1 p.2, twoModeBargmannEquiv.symm F⟫_ℂ‖ ^ 2 +
          (p.2 : ℝ) ^ m * ‖⟪twoModeKet p.1 p.2, twoModeBargmannEquiv.symm F⟫_ℂ‖ ^ 2) := by ring

end SegalBargmann

end SymmetricFock

end
