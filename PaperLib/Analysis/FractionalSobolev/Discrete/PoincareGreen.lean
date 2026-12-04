module

public import PaperLib.Analysis.FractionalSobolev.Discrete.Sobolev

import PaperLib.Analysis.FractionalSobolev.Discrete.CutoffKernel

/-!
# Discrete `H^θ_h` Spaces, Green's Formula, and Poincaré–Sobolev Inequalities on `hℤ`

This module develops the kernel-weighted `L²` fractional Sobolev theory on the uniform grid `hℤ`
(`h > 0`) for symmetric summable nonnegative weights `w : ℤ → ℝ`.

## Main definitions

* `PaperLib.DiscreteSobolev.discreteL2Inner`, `PaperLib.DiscreteSobolev.discreteEnergyForm`,
  `PaperLib.DiscreteSobolev.discreteHthetaSeminorm`,
  `PaperLib.DiscreteSobolev.discreteHthetaInner`, `PaperLib.DiscreteSobolev.discreteHthetaNorm`:
  bilinear energy form `(1/2) ∑_{i,j} h w_j (f_i - f_{i-j}) (g_i - g_{i-j})` and `H^θ_h`
  inner product, seminorm, and norm.
* `PaperLib.DiscreteSobolev.discreteFracOp`: symmetric nonlocal difference operator
  `(L_{h,w} f)_i = ∑_j w_j (f_i - f_{i-j})`.
* `PaperLib.DiscreteSobolev.discreteDirichletSpace`,
  `PaperLib.DiscreteSobolev.discreteDirichletNorm`: Dirichlet subspace `X^θ_h(M)` and norm.

## Main results

* `PaperLib.DiscreteSobolev.discreteWsp_equiv_Htheta`: equivalence between `W^{θ,2}_h` and
  `H^θ_{h,w}` under two-sided kernel bounds.
* `PaperLib.DiscreteSobolev.discreteGreen_formula`: discrete nonlocal Green's formula
  `⟨L_{h,w} f, g⟩_{ℓ²_h} = E_{h,w}(f, g)` for symmetric summable `w` and `f, g ∈ X^θ_h(M)`.
* `PaperLib.DiscreteSobolev.discretePoincare`,
  `PaperLib.DiscreteSobolev.discretePoincareSobolev`: uniform-in-`h > 0` Poincaré and
  Poincaré–Sobolev inequalities on `X^θ_h(M)` with `(M + 1) h ≤ L`.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*,
  Bull. Sci. Math. 136 (2012), 521–573, DOI `10.1016/j.bulsci.2011.12.004`.
* Ó. Ciaurri, L. Roncal, P. R. Stinga, J. L. Torrea, J. L. Varona, *Nonlocal discrete diffusion
  equations and the fractional discrete Laplacian, regularity and applications*, Adv. Math. 330
  (2018), 688–738, DOI `10.1016/j.aim.2018.03.023`.
-/

public section

noncomputable section

open Finset
open scoped Topology

namespace PaperLib.DiscreteSobolev

/-! ### 1. Bilinear Energy Form, Fractional Operator, and Dirichlet Subspace -/

/-- Discrete `ℓ²_h` inner product `⟨f, g⟩_{ℓ²_h} = ∑' i : ℤ, h * f i * g i`. -/
def discreteL2Inner (h : ℝ) (f g : ℤ → ℝ) : ℝ :=
  ∑' i : ℤ, h * f i * g i

@[grind =]
theorem discreteL2Inner_def (h : ℝ) (f g : ℤ → ℝ) :
    discreteL2Inner h f g = ∑' i : ℤ, h * f i * g i := by
  rfl

/-- Discrete symmetric bilinear energy form
`E_{h,w}(f, g) = (1 / 2) * ∑' i : ℤ, ∑' j : ℤ, h * w j * (f i - f (i - j)) * (g i - g (i - j))`. -/
def discreteEnergyForm (h : ℝ) (w f g : ℤ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' i : ℤ, ∑' j : ℤ, h * w j * (f i - f (i - j)) * (g i - g (i - j))

@[grind =]
theorem discreteEnergyForm_def (h : ℝ) (w f g : ℤ → ℝ) :
    discreteEnergyForm h w f g =
      (1 / 2 : ℝ) * ∑' i : ℤ, ∑' j : ℤ, h * w j * (f i - f (i - j)) * (g i - g (i - j)) := by
  rfl

/-- Kernel-weighted discrete `H^θ_h` seminorm `[f]_{H^θ_{h,w}} = √(E_{h,w}(f, f))`. -/
def discreteHthetaSeminorm (h : ℝ) (w f : ℤ → ℝ) : ℝ :=
  Real.sqrt (discreteEnergyForm h w f f)

@[grind =]
theorem discreteHthetaSeminorm_def (h : ℝ) (w f : ℤ → ℝ) :
    discreteHthetaSeminorm h w f = Real.sqrt (discreteEnergyForm h w f f) := by
  rfl

/-- Kernel-weighted discrete `H^θ_h` inner product
`(f, g)_{H^θ_{h,w}} = ⟨f, g⟩_{ℓ²_h} + E_{h,w}(f, g)`. -/
def discreteHthetaInner (h : ℝ) (w f g : ℤ → ℝ) : ℝ :=
  discreteL2Inner h f g + discreteEnergyForm h w f g

@[grind =]
theorem discreteHthetaInner_def (h : ℝ) (w f g : ℤ → ℝ) :
    discreteHthetaInner h w f g = discreteL2Inner h f g + discreteEnergyForm h w f g := by
  rfl

/-- Discrete symmetric nonlocal difference operator
`(L_{h,w} f) i = ∑' j : ℤ, w j * (f i - f (i - j))`. -/
def discreteFracOp (w f : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' j : ℤ, w j * (f i - f (i - j))

@[grind =]
theorem discreteFracOp_apply (w f : ℤ → ℝ) (i : ℤ) :
    discreteFracOp w f i = ∑' j : ℤ, w j * (f i - f (i - j)) := by
  rfl

/-- Discrete Dirichlet subspace `X^θ_h(M)` of sequences `ℤ → ℝ` vanishing for `|i| > M`. -/
def discreteDirichletSpace (M : ℕ) : Submodule ℝ (ℤ → ℝ) where
  carrier := {f : ℤ → ℝ | ∀ i : ℤ, (M : ℤ) < |i| → f i = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg i hi := by simp [hf i hi, hg i hi]
  smul_mem' c f hf i hi := by simp [hf i hi]

@[simp, grind =]
theorem mem_discreteDirichletSpace (M : ℕ) (f : ℤ → ℝ) :
    f ∈ discreteDirichletSpace M ↔ ∀ i : ℤ, (M : ℤ) < |i| → f i = 0 := by
  rfl

/-- Dirichlet norm `‖f‖_{X^θ_{h,w}} = [f]_{H^θ_{h,w}}`. -/
def discreteDirichletNorm (h : ℝ) (w f : ℤ → ℝ) : ℝ :=
  discreteHthetaSeminorm h w f

@[grind =]
theorem discreteDirichletNorm_def (h : ℝ) (w f : ℤ → ℝ) :
    discreteDirichletNorm h w f = discreteHthetaSeminorm h w f := by
  rfl

/-- Kernel-weighted discrete `H^θ_h` norm `‖f‖_{H^θ_{h,w}} = ‖f‖_{ℓ²_h} + [f]_{H^θ_{h,w}}`. -/
def discreteHthetaNorm (h : ℝ) (w f : ℤ → ℝ) : ℝ :=
  discreteLpNorm h 2 f + discreteHthetaSeminorm h w f

@[grind =]
theorem discreteHthetaNorm_def (h : ℝ) (w f : ℤ → ℝ) :
    discreteHthetaNorm h w f = discreteLpNorm h 2 f + discreteHthetaSeminorm h w f := by
  rfl

theorem discreteEnergyForm_nonneg {h : ℝ} (hh : 0 ≤ h) {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (f : ℤ → ℝ) : 0 ≤ discreteEnergyForm h w f f := by
  rw [discreteEnergyForm_def]
  refine mul_nonneg (by norm_num) (tsum_nonneg fun i ↦ tsum_nonneg fun j ↦ ?_)
  have hsq : 0 ≤ (f i - f (i - j)) * (f i - f (i - j)) := mul_self_nonneg _
  calc 0 ≤ (h * w j) * ((f i - f (i - j)) * (f i - f (i - j))) :=
        mul_nonneg (mul_nonneg hh (hw j)) hsq
    _ = h * w j * (f i - f (i - j)) * (f i - f (i - j)) := by ring

theorem discreteHthetaSeminorm_nonneg (h : ℝ) (w f : ℤ → ℝ) :
    0 ≤ discreteHthetaSeminorm h w f := by
  rw [discreteHthetaSeminorm_def]
  exact Real.sqrt_nonneg _

theorem discreteHthetaNorm_nonneg {h : ℝ} (hh : 0 ≤ h) (w f : ℤ → ℝ) :
    0 ≤ discreteHthetaNorm h w f :=
  add_nonneg (discreteLpNorm_nonneg hh 2 f) (discreteHthetaSeminorm_nonneg h w f)

theorem discreteHthetaSeminorm_sq {h : ℝ} (hh : 0 ≤ h) {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j)
    (f : ℤ → ℝ) :
    discreteHthetaSeminorm h w f ^ 2 = discreteEnergyForm h w f f := by
  rw [discreteHthetaSeminorm_def, Real.sq_sqrt (discreteEnergyForm_nonneg hh hw f)]

theorem discreteEnergyForm_symm (h : ℝ) (w f g : ℤ → ℝ) :
    discreteEnergyForm h w f g = discreteEnergyForm h w g f := by
  rw [discreteEnergyForm_def, discreteEnergyForm_def]
  congr 1
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  ring

theorem discreteL2Inner_symm (h : ℝ) (f g : ℤ → ℝ) :
    discreteL2Inner h f g = discreteL2Inner h g f := by
  rw [discreteL2Inner_def, discreteL2Inner_def]
  refine tsum_congr fun i ↦ ?_
  ring

theorem discreteHthetaInner_symm (h : ℝ) (w f g : ℤ → ℝ) :
    discreteHthetaInner h w f g = discreteHthetaInner h w g f := by
  rw [discreteHthetaInner_def, discreteHthetaInner_def, discreteL2Inner_symm,
    discreteEnergyForm_symm]

/-! ### 2. Equivalence of `W^{θ,2}_h` and `H^θ_{h,w}` under Two-Sided Kernel Bounds -/

/-- **Equivalence of `W^{θ,2}_h` and `H^θ_{h,w}`**: if `w : ℤ → ℝ` satisfies
`b * h / |j * h| ^ (1 + 2 * θ) ≤ w j ≤ B * h / |j * h| ^ (1 + 2 * θ)` for all `j ≠ 0`
(with `0 < b`, `w 0 ≥ 0`, which implies `b ≤ B`), then `f ∈ W^{θ,2}_h(ℤ)` iff `f ∈ ℓ²_h(ℤ)` and the
energy series is summable, and
`√(b / 2) * [f]_{W^{θ,2}_h} ≤ [f]_{H^θ_{h,w}} ≤ √(B / 2) * [f]_{W^{θ,2}_h}`. -/
theorem discreteWsp_equiv_Htheta {θ h b B : ℝ} (hh : 0 < h) (hb : 0 < b)
    {w : ℤ → ℝ} (hw0 : 0 ≤ w 0)
    (hw_bounds : ∀ j : ℤ, j ≠ 0 →
      b * h / |h * (j : ℝ)| ^ (1 + 2 * θ) ≤ w j ∧
        w j ≤ B * h / |h * (j : ℝ)| ^ (1 + 2 * θ)) (f : ℤ → ℝ) :
    (MemDiscreteWsp θ h 2 f ↔
        MemDiscreteLp h 2 f ∧
          Summable fun z : ℤ × ℤ ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2) ∧
      (MemDiscreteWsp θ h 2 f →
        Real.sqrt (b / 2) * discreteWspSeminorm θ h 2 f ≤ discreteHthetaSeminorm h w f ∧
          discreteHthetaSeminorm h w f ≤ Real.sqrt (B / 2) * discreteWspSeminorm θ h 2 f) := by
  have hw_nn : ∀ j : ℤ, 0 ≤ w j := fun j ↦ by
    by_cases hj : j = 0
    · exact hj ▸ hw0
    · exact le_trans (div_nonneg (mul_nonneg hb.le hh.le) (by positivity)) (hw_bounds j hj).1
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (z.1, z.1 - z.2)
      invFun := fun z ↦ (z.1, z.1 - z.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring) }
  let termW : ℤ × ℤ → ℝ := fun z ↦
    if z.2 = z.1 then 0
    else h ^ 2 * |f z.1 - f z.2| ^ (2 : ℝ) / |h * ((z.1 : ℝ) - z.2)| ^ (1 + 2 * θ)
  let termH : ℤ × ℤ → ℝ := fun z ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2
  have hW_nn : ∀ z : ℤ × ℤ, 0 ≤ termW z := fun z ↦ by
    dsimp [termW]
    split_ifs
    · exact le_rfl
    · positivity
  have hH_nn : ∀ z : ℤ × ℤ, 0 ≤ termH z := fun z ↦
    mul_nonneg (mul_nonneg hh.le (hw_nn z.2)) (sq_nonneg _)
  have h_ptwise : ∀ z : ℤ × ℤ,
      b * termW (e.symm z) ≤ termH z ∧ termH z ≤ B * termW (e.symm z) := fun z ↦ by
    dsimp [e, termW, termH]
    by_cases hz : z.2 = 0
    · simp [hz, sub_self]
    · have hne : z.1 - z.2 ≠ z.1 := by omega
      have hcast : ((z.1 : ℝ) - ((z.1 - z.2 : ℤ) : ℝ)) = (z.2 : ℝ) := by push_cast; ring
      simp only [hne, ↓reduceIte, hcast, Real.rpow_two, sq_abs]
      obtain ⟨hlo, hhi⟩ := hw_bounds z.2 hz
      have hsq_nn : 0 ≤ h * (f z.1 - f (z.1 - z.2)) ^ 2 := mul_nonneg hh.le (sq_nonneg _)
      constructor
      · calc b * (h ^ 2 * (f z.1 - f (z.1 - z.2)) ^ 2 / |h * (z.2 : ℝ)| ^ (1 + 2 * θ))
            = (b * h / |h * (z.2 : ℝ)| ^ (1 + 2 * θ)) * (h * (f z.1 - f (z.1 - z.2)) ^ 2) := by
              ring
          _ ≤ w z.2 * (h * (f z.1 - f (z.1 - z.2)) ^ 2) := mul_le_mul_of_nonneg_right hlo hsq_nn
          _ = h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2 := by ring
      · calc h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2
            = w z.2 * (h * (f z.1 - f (z.1 - z.2)) ^ 2) := by ring
          _ ≤ (B * h / |h * (z.2 : ℝ)| ^ (1 + 2 * θ)) * (h * (f z.1 - f (z.1 - z.2)) ^ 2) :=
              mul_le_mul_of_nonneg_right hhi hsq_nn
          _ = B * (h ^ 2 * (f z.1 - f (z.1 - z.2)) ^ 2 / |h * (z.2 : ℝ)| ^ (1 + 2 * θ)) := by
              ring
  have hBpos : 0 < B := by
    obtain ⟨h1_lo, h1_hi⟩ := hw_bounds 1 one_ne_zero
    simp only [Int.cast_one] at h1_lo h1_hi
    have hd : 0 < |h * (1 : ℝ)| ^ (1 + 2 * θ) := by positivity
    have h1 : b * h ≤ B * h := by
      have h2 := mul_le_mul_of_nonneg_right (h1_lo.trans h1_hi) hd.le
      rwa [div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne'] at h2
    exact lt_of_lt_of_le hb (le_of_mul_le_mul_right h1 hh)
  have h_sum_iff : Summable termW ↔ Summable termH := by
    rw [← e.symm.summable_iff]
    constructor
    · intro hW
      exact Summable.of_nonneg_of_le hH_nn (fun z ↦ (h_ptwise z).2) (hW.mul_left B)
    · intro hH
      have hW_le : ∀ z : ℤ × ℤ, termW (e.symm z) ≤ b⁻¹ * termH z := fun z ↦ by
        have h1 := mul_le_mul_of_nonneg_left (h_ptwise z).1 (inv_nonneg.mpr hb.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at h1
      exact Summable.of_nonneg_of_le (fun z ↦ hW_nn (e.symm z)) hW_le (hH.mul_left b⁻¹)
  have hmem_iff : MemDiscreteWsp θ h 2 f ↔ MemDiscreteLp h 2 f ∧ Summable termH := by
    rw [memDiscreteWsp_def]
    exact and_congr_right fun _ ↦ h_sum_iff
  refine ⟨hmem_iff, fun hf ↦ ?_⟩
  have hW_sum : Summable termW := ((memDiscreteWsp_def θ h 2 f).mp hf).2
  have hH_sum : Summable termH := h_sum_iff.mp hW_sum
  have hW_symm_sum : Summable (fun z : ℤ × ℤ ↦ termW (e.symm z)) := e.symm.summable_iff.mpr hW_sum
  have hW_tsum : discreteWspSeminorm θ h 2 f ^ 2 = ∑' z : ℤ × ℤ, termW (e.symm z) := by
    have hr := discreteWspSeminorm_rpow_eq_tsum_prod (θ := θ) (h := h) zero_lt_two hf
    rw [Real.rpow_two] at hr
    calc discreteWspSeminorm θ h 2 f ^ 2
        = ∑' z : ℤ × ℤ, termW z := by
            refine hr.trans (tsum_congr fun z ↦ ?_)
            by_cases hz : z.2 = z.1
            · simp only [termW, hz, ↓reduceIte]
            · simp only [termW, hz, ↓reduceIte, Real.rpow_two]
      _ = ∑' z : ℤ × ℤ, termW (e.symm z) := (e.symm.tsum_eq termW).symm
  have hH_tsum : discreteHthetaSeminorm h w f ^ 2 = (1 / 2 : ℝ) * ∑' z : ℤ × ℤ, termH z := by
    rw [discreteHthetaSeminorm_sq hh.le hw_nn f, discreteEnergyForm_def]
    congr 1
    have hH_prod : Summable fun z : ℤ × ℤ ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) *
        (f z.1 - f (z.1 - z.2)) := hH_sum.congr fun z ↦ by dsimp [termH]; ring
    rw [← hH_prod.tsum_prod]
    refine tsum_congr fun z ↦ ?_
    dsimp [termH]; ring
  have h_tsum_lo : b * discreteWspSeminorm θ h 2 f ^ 2 ≤ ∑' z : ℤ × ℤ, termH z := by
    rw [hW_tsum, ← tsum_mul_left]
    exact (hW_symm_sum.mul_left b).tsum_le_tsum (fun z ↦ (h_ptwise z).1) hH_sum
  have h_tsum_hi : ∑' z : ℤ × ℤ, termH z ≤ B * discreteWspSeminorm θ h 2 f ^ 2 := by
    rw [hW_tsum, ← tsum_mul_left]
    exact hH_sum.tsum_le_tsum (fun z ↦ (h_ptwise z).2) (hW_symm_sum.mul_left B)
  have hsq_lo : (Real.sqrt (b / 2) * discreteWspSeminorm θ h 2 f) ^ 2 ≤
      discreteHthetaSeminorm h w f ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hH_tsum]
    linarith
  have hsq_hi : discreteHthetaSeminorm h w f ^ 2 ≤
      (Real.sqrt (B / 2) * discreteWspSeminorm θ h 2 f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hH_tsum]
    linarith
  exact ⟨(abs_le_of_sq_le_sq' hsq_lo (discreteHthetaSeminorm_nonneg h w f)).2,
    (abs_le_of_sq_le_sq' hsq_hi (mul_nonneg (Real.sqrt_nonneg _)
      (discreteWspSeminorm_nonneg θ h 2 f))).2⟩

/-! ### 3. Discrete Green Formula on `X^θ_h(M)` -/

private lemma summable_fracOp_of_mem_dirichlet {M : ℕ} {w : ℤ → ℝ}
    (hw_sum : Summable fun j : ℤ ↦ |w j|) {f : ℤ → ℝ} (hf : f ∈ discreteDirichletSpace M)
    (i : ℤ) : Summable fun j : ℤ ↦ w j * (f i - f (i - j)) := by
  let S_box : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  let K : ℝ := ∑ k ∈ S_box, |f k|
  have hK : ∀ k : ℤ, |f k| ≤ K := fun k ↦ by
    by_cases hk : k ∈ S_box
    · exact Finset.single_le_sum (fun m _ ↦ abs_nonneg (f m)) hk
    · have hgt : (M : ℤ) < |k| := by
        simp only [S_box, Finset.mem_Icc, not_and, not_le] at hk
        by_cases hk0 : 0 ≤ k
        · rw [abs_of_nonneg hk0]; exact hk (by omega)
        · rw [abs_of_neg (not_le.mp hk0)]; omega
      rw [(mem_discreteDirichletSpace M f).mp hf k hgt, abs_zero]
      exact Finset.sum_nonneg fun m _ ↦ abs_nonneg (f m)
  refine Summable.of_norm_bounded (hw_sum.mul_left (2 * K)) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hdiff : |f i - f (i - j)| ≤ 2 * K := by
    calc |f i - f (i - j)| ≤ |f i| + |f (i - j)| := abs_sub _ _
      _ ≤ K + K := add_le_add (hK i) (hK (i - j))
      _ = 2 * K := by ring
  calc |w j| * |f i - f (i - j)| ≤ |w j| * (2 * K) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = 2 * K * |w j| := by ring

private lemma summable_prod_of_finite_first_int {g : ℤ × ℤ → ℝ} (M : ℕ)
    (hsupp : ∀ i j : ℤ, (M : ℤ) < |i| → g (i, j) = 0)
    (hrow : ∀ i : ℤ, Summable fun j : ℤ ↦ g (i, j)) :
    Summable g := by
  have hsingle : ∀ k : ℤ, Summable (fun p : ℤ × ℤ ↦ if p.1 = k then g (k, p.2) else 0) := by
    intro k
    have hinj : Function.Injective (Prod.mk k : ℤ → ℤ × ℤ) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← hinj.summable_iff (f := fun p : ℤ × ℤ ↦ if p.1 = k then g (k, p.2) else 0) ?_]
    · exact (hrow k).congr fun j ↦ by simp
    · intro p hp
      simp only [Set.mem_range, not_exists] at hp
      have hne : p.1 ≠ k := fun hpk ↦ hp p.2 (Prod.ext hpk.symm rfl)
      simp [hne]
  have hsum : Summable (fun p : ℤ × ℤ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      if p.1 = k then g (k, p.2) else 0) :=
    summable_sum fun k _ ↦ hsingle k
  refine hsum.congr fun p ↦ ?_
  by_cases hp : p.1 ∈ Finset.Icc (-(M : ℤ)) M
  · simp [hp]
  · have hgt : (M : ℤ) < |p.1| := by
      simp only [Finset.mem_Icc, not_and, not_le] at hp
      by_cases hp0 : 0 ≤ p.1
      · rw [abs_of_nonneg hp0]; exact hp (by omega)
      · rw [abs_of_neg (not_le.mp hp0)]; omega
    simp [hp, hsupp p.1 p.2 hgt]

/-- **Discrete Green integration-by-parts formula**: for any symmetric summable weight `w : ℤ → ℝ`
(`w (-j) = w j`, `Summable (fun j ↦ |w j|)`) and any `f, g ∈ X^θ_h(M)`,
`⟨L_{h,w} f, g⟩_{ℓ²_h} = E_{h,w}(f, g)`. -/
theorem discreteGreen_formula {h : ℝ} {M : ℕ} {w : ℤ → ℝ}
    (hw_sym : ∀ j : ℤ, w (-j) = w j) (hw_sum : Summable fun j : ℤ ↦ |w j|)
    {f g : ℤ → ℝ} (hf : f ∈ discreteDirichletSpace M) (hg : g ∈ discreteDirichletSpace M) :
    discreteL2Inner h (discreteFracOp w f) g = discreteEnergyForm h w f g := by
  let A : ℤ × ℤ → ℝ := fun z ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) * g z.1
  let B : ℤ × ℤ → ℝ := fun z ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) * g (z.1 - z.2)
  have hA_row_sum : ∀ i : ℤ, Summable fun j : ℤ ↦ A (i, j) := fun i ↦ by
    have hrow := (summable_fracOp_of_mem_dirichlet hw_sum hf i).mul_left (h * g i)
    refine hrow.congr fun j ↦ ?_
    dsimp [A]; ring
  have hA_sum : Summable A := by
    refine summable_prod_of_finite_first_int M (fun i j hi ↦ ?_) hA_row_sum
    have hg0 : g i = 0 := (mem_discreteDirichletSpace M g).mp hg i hi
    simp [A, hg0]
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (z.1 - z.2, -z.2)
      invFun := fun z ↦ (z.1 - z.2, -z.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring) }
  have hA_comp_σ : ∀ z : ℤ × ℤ, A (σ z) = -B z := fun z ↦ by
    dsimp [σ, A, B]
    rw [hw_sym z.2]
    have hsub : z.1 - z.2 - -z.2 = z.1 := by ring
    rw [hsub]
    ring
  have hB_sum : Summable B := by
    have h1 : Summable fun z : ℤ × ℤ ↦ -(A (σ z)) := ((σ.summable_iff).mpr hA_sum).neg
    refine h1.congr fun z ↦ ?_
    rw [hA_comp_σ z, neg_neg]
  have hB_tsum : ∑' z : ℤ × ℤ, B z = -(∑' z : ℤ × ℤ, A z) := by
    have h1 : (∑' z : ℤ × ℤ, B z) = ∑' z : ℤ × ℤ, -(A (σ z)) :=
      tsum_congr fun z ↦ by rw [hA_comp_σ z, neg_neg]
    rw [h1, tsum_neg, σ.tsum_eq]
  have h_l2_eq_A : discreteL2Inner h (discreteFracOp w f) g = ∑' z : ℤ × ℤ, A z := by
    rw [discreteL2Inner_def, hA_sum.tsum_prod]
    refine tsum_congr fun i ↦ ?_
    rw [discreteFracOp_apply, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    dsimp [A]; ring
  have h_energy_eq :
      discreteEnergyForm h w f g = (1 / 2 : ℝ) * ∑' z : ℤ × ℤ, (A z - B z) := by
    have hAB_sum : Summable fun z : ℤ × ℤ ↦ A z - B z := hA_sum.sub hB_sum
    rw [discreteEnergyForm_def]
    congr 1
    have hAB_eq : (∑' z : ℤ × ℤ, (A z - B z)) =
        ∑' i : ℤ, ∑' j : ℤ, h * w j * (f i - f (i - j)) * (g i - g (i - j)) := by
      rw [hAB_sum.tsum_prod]
      refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
      dsimp [A, B]; ring
    exact hAB_eq.symm
  rw [h_l2_eq_A, h_energy_eq, hA_sum.tsum_sub hB_sum, hB_tsum]
  ring

/-! ### 4. Discrete Poincaré and Poincaré–Sobolev Inequalities on `X^θ_h(M)` -/

private lemma summable_htheta_energy_of_mem_dirichlet {h : ℝ} (hh : 0 ≤ h) {M : ℕ}
    {w : ℤ → ℝ} (hw_nn : ∀ j : ℤ, 0 ≤ w j) (hw_sum : Summable w)
    {f : ℤ → ℝ} (hf : f ∈ discreteDirichletSpace M) :
    Summable fun z : ℤ × ℤ ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2 := by
  let S_box : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hf_out : ∀ k ∉ S_box, f k = 0 := fun k hk ↦ by
    apply (mem_discreteDirichletSpace M f).mp hf
    simp only [S_box, Finset.mem_Icc, not_and, not_le] at hk
    by_cases hk0 : 0 ≤ k
    · rw [abs_of_nonneg hk0]; exact hk (by omega)
    · rw [abs_of_neg (not_le.mp hk0)]; omega
  let K : ℝ := ∑ k ∈ S_box, |f k|
  have hK : ∀ k : ℤ, |f k| ≤ K := fun k ↦ by
    by_cases hk : k ∈ S_box
    · exact Finset.single_le_sum (fun m _ ↦ abs_nonneg (f m)) hk
    · rw [hf_out k hk, abs_zero]
      exact Finset.sum_nonneg fun m _ ↦ abs_nonneg (f m)
  let T : ℤ × ℤ → ℝ := fun z ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2
  have hT_nn : ∀ z : ℤ × ℤ, 0 ≤ T z := fun z ↦
    mul_nonneg (mul_nonneg hh (hw_nn z.2)) (sq_nonneg _)
  let T₁ : ℤ × ℤ → ℝ := fun z ↦ if |z.1| ≤ (M : ℤ) then T z else 0
  let T₂ : ℤ × ℤ → ℝ := fun z ↦ if (M : ℤ) < |z.1| then T z else 0
  have hT₁ : Summable T₁ := by
    refine summable_prod_of_finite_first_int M (fun i j hi ↦ by simp [T₁, not_le.mpr hi])
      fun i ↦ ?_
    by_cases hi : |i| ≤ (M : ℤ)
    · refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) (hw_sum.mul_left (h * (2 * K) ^ 2))
      · dsimp [T₁, T]; simp only [hi, ↓reduceIte]
        exact mul_nonneg (mul_nonneg hh (hw_nn j)) (sq_nonneg _)
      · dsimp [T₁, T]
        simp only [hi, ↓reduceIte]
        have hdiff : |f i - f (i - j)| ≤ 2 * K := by
          calc |f i - f (i - j)| ≤ |f i| + |f (i - j)| := abs_sub _ _
            _ ≤ K + K := add_le_add (hK i) (hK (i - j))
            _ = 2 * K := by ring
        have hsq : (f i - f (i - j)) ^ 2 ≤ (2 * K) ^ 2 := by
          rw [← sq_abs (f i - f (i - j))]
          exact sq_le_sq' (by linarith [abs_nonneg (f i - f (i - j))]) hdiff
        calc h * w j * (f i - f (i - j)) ^ 2
            ≤ h * w j * (2 * K) ^ 2 := mul_le_mul_of_nonneg_left hsq (mul_nonneg hh (hw_nn j))
          _ = h * (2 * K) ^ 2 * w j := by ring
    · simp [T₁, hi]
  have hT₂ : Summable T₂ := by
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun z ↦ (z.1 - z.2, -z.2)
        invFun := fun z ↦ (z.1 - z.2, -z.2)
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring)
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) (by ring) }
    let T₂' : ℤ × ℤ → ℝ := fun z ↦
      if |z.1| ≤ (M : ℤ) then h * w (-z.2) * (f (z.1 - z.2) - f z.1) ^ 2 else 0
    have hT₂'_sum : Summable T₂' := by
      refine summable_prod_of_finite_first_int M
        (fun i j hi ↦ by simp [T₂', not_le.mpr hi]) fun i ↦ ?_
      by_cases hi : |i| ≤ (M : ℤ)
      · have hw_neg : Summable fun j : ℤ ↦ w (-j) := (Equiv.neg ℤ).summable_iff.mpr hw_sum
        refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
          (hw_neg.mul_left (h * (2 * K) ^ 2))
        · dsimp [T₂']; simp only [hi, ↓reduceIte]
          exact mul_nonneg (mul_nonneg hh (hw_nn (-j))) (sq_nonneg _)
        · dsimp [T₂']
          simp only [hi, ↓reduceIte]
          have hdiff : |f (i - j) - f i| ≤ 2 * K := by
            calc |f (i - j) - f i| ≤ |f (i - j)| + |f i| := abs_sub _ _
              _ ≤ K + K := add_le_add (hK (i - j)) (hK i)
              _ = 2 * K := by ring
          have hsq : (f (i - j) - f i) ^ 2 ≤ (2 * K) ^ 2 := by
            rw [← sq_abs (f (i - j) - f i)]
            exact sq_le_sq' (by linarith [abs_nonneg (f (i - j) - f i)]) hdiff
          calc h * w (-j) * (f (i - j) - f i) ^ 2
              ≤ h * w (-j) * (2 * K) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (mul_nonneg hh (hw_nn (-j)))
            _ = h * (2 * K) ^ 2 * w (-j) := by ring
      · simp [T₂', hi]
    have hT₂_le : ∀ z : ℤ × ℤ, T₂ z ≤ T₂' (e z) := fun z ↦ by
      dsimp [T₂, T₂', e, T]
      by_cases hz1 : (M : ℤ) < |z.1| <;> by_cases hz2 : |z.1 - z.2| ≤ (M : ℤ)
      · simp only [hz1, hz2, ↓reduceIte, neg_neg, show z.1 - z.2 - -z.2 = z.1 by ring]
        rw [sub_sq_comm]
      · have hf1 : f z.1 = 0 := (mem_discreteDirichletSpace M f).mp hf z.1 hz1
        have hf2 : f (z.1 - z.2) = 0 :=
          (mem_discreteDirichletSpace M f).mp hf (z.1 - z.2) (not_le.mp hz2)
        simp [hz1, hz2, hf1, hf2]
      · simp only [hz1, hz2, ↓reduceIte]
        exact mul_nonneg (mul_nonneg hh (hw_nn (- -z.2))) (sq_nonneg _)
      · simp [hz1, hz2]
    have hT₂_nn : ∀ z : ℤ × ℤ, 0 ≤ T₂ z := fun z ↦ by
      dsimp [T₂]; split_ifs
      · exact hT_nn z
      · exact le_rfl
    exact Summable.of_nonneg_of_le hT₂_nn hT₂_le (e.summable_iff.mpr hT₂'_sum)
  refine (hT₁.add hT₂).congr fun z ↦ ?_
  dsimp [T₁, T₂]
  by_cases hz : |z.1| ≤ (M : ℤ)
  · simp [hz, not_lt.mpr hz]; rfl
  · simp [hz, not_le.mp hz]; rfl

/-- **Discrete Poincaré inequality on `X^θ_h(M)`**: for `θ > 0`, `h > 0`, `M : ℕ`,
`L = (M + 1) * h`, and any nonnegative summable weight `w : ℤ → ℝ` satisfying
`w j ≥ b * h / |h * j| ^ (1 + 2θ)` for `j ≠ 0` (`b > 0`), every `f ∈ X^θ_h(M)` satisfies
`‖f‖_{ℓ²_h} ≤ cP ^ (-1 / 2) * [f]_{H^θ_{h,w}}` uniformly in `h` (here
`cP = (1 / (2θ)) * (3 / 2)^(-2θ) * b * (2L)^(-2θ)`). -/
theorem discretePoincare {θ h b : ℝ} {M : ℕ} (hθ0 : 0 < θ) (hh : 0 < h) (hb : 0 < b)
    {w : ℤ → ℝ} (hw0 : 0 ≤ w 0) (hw_sum : Summable w)
    (hw_lo : ∀ j : ℤ, j ≠ 0 → b * h / |h * (j : ℝ)| ^ (1 + 2 * θ) ≤ w j)
    {f : ℤ → ℝ} (hf : f ∈ discreteDirichletSpace M) :
    discreteLpNorm h 2 f ≤
      (((1 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * b *
        (2 * (((M + 1 : ℕ) : ℝ) * h)) ^ (-2 * θ)) ^ (-(1 / 2 : ℝ))) *
          discreteHthetaSeminorm h w f := by
  let L : ℝ := ((M + 1 : ℕ) : ℝ) * h
  let cP : ℝ := (1 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * b * (2 * L) ^ (-2 * θ)
  have hcP_pos : 0 < cP := by dsimp [cP, L]; positivity
  have hw_nn : ∀ j : ℤ, 0 ≤ w j := fun j ↦ by
    by_cases hj : j = 0
    · exact hj ▸ hw0
    · exact le_trans (div_nonneg (mul_nonneg hb.le hh.le) (by positivity)) (hw_lo j hj)
  let S_box : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hS_ne : S_box.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hS_card : S_box.card = 2 * M + 1 := by
    dsimp [S_box]; simp only [Int.card_Icc]; omega
  have hS_meas_le : (S_box.card : ℝ) * h ≤ 2 * L := by
    rw [hS_card]
    dsimp [L]
    push_cast
    nlinarith [hh]
  have hS_meas_pos : 0 < (S_box.card : ℝ) * h :=
    mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)) hh
  have hf_out : ∀ k ∉ S_box, f k = 0 := fun k hk ↦ by
    apply (mem_discreteDirichletSpace M f).mp hf
    simp only [S_box, Finset.mem_Icc, not_and, not_le] at hk
    by_cases hk0 : 0 ≤ k
    · rw [abs_of_nonneg hk0]; exact hk (by omega)
    · rw [abs_of_neg (not_le.mp hk0)]; omega
  have hsum_T : Summable fun z : ℤ × ℤ ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2 :=
    summable_htheta_energy_of_mem_dirichlet hh.le hw_nn hw_sum hf
  let T : ℤ × ℤ → ℝ := fun z ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2
  have hT_nn : ∀ z : ℤ × ℤ, 0 ≤ T z := fun z ↦
    mul_nonneg (mul_nonneg hh.le (hw_nn z.2)) (sq_nonneg _)
  let P : ℤ × ℤ → Prop := fun z ↦ z.1 ∈ S_box ∧ z.1 - z.2 ∉ S_box
  let TP : ℤ × ℤ → ℝ := fun z ↦ if P z then T z else 0
  have hTP_sum : Summable TP :=
    Summable.of_nonneg_of_le
      (fun z ↦ by
        dsimp [TP]; split_ifs
        · exact hT_nn z
        · exact le_rfl)
      (fun z ↦ by
        dsimp [TP]; split_ifs
        · exact le_rfl
        · exact hT_nn z)
      hsum_T
  have hTP_row : ∀ i : ℤ, Summable fun j : ℤ ↦ TP (i, j) := fun i ↦
    hTP_sum.comp_injective (fun _ _ hab ↦ (Prod.mk.inj hab).2)
  have h_energy_ge :
      (1 / 2 : ℝ) * ∑ i ∈ S_box, ∑' j : ℤ, TP (i, j) ≤
        discreteHthetaSeminorm h w f ^ 2 := by
    rw [discreteHthetaSeminorm_sq hh.le hw_nn f, discreteEnergyForm_def]
    have hT_prod : Summable fun z : ℤ × ℤ ↦
        h * w z.2 * (f z.1 - f (z.1 - z.2)) * (f z.1 - f (z.1 - z.2)) :=
      hsum_T.congr fun z ↦ by ring
    rw [← hT_prod.tsum_prod]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hsum_eq : (∑ i ∈ S_box, ∑' j : ℤ, TP (i, j)) = ∑' z : ℤ × ℤ, TP z := by
      rw [hTP_sum.tsum_prod' hTP_row, tsum_eq_sum]
      intro i hi
      have h0 : ∀ j : ℤ, TP (i, j) = 0 := fun j ↦ by simp [TP, P, hi]
      simp [h0]
    rw [hsum_eq]
    have hT_eq : (∑' z : ℤ × ℤ, h * w z.2 * (f z.1 - f (z.1 - z.2)) * (f z.1 - f (z.1 - z.2))) =
        ∑' z : ℤ × ℤ, T z := tsum_congr fun z ↦ by dsimp [T]; ring
    rw [hT_eq]
    refine hTP_sum.tsum_le_tsum (fun z ↦ ?_) hsum_T
    dsimp [TP]
    split_ifs
    · exact le_rfl
    · exact hT_nn z
  have h_each_i : ∀ i ∈ S_box, 2 * cP * (h * |f i| ^ 2) ≤ ∑' j : ℤ, TP (i, j) := by
    intro i hiS
    have hker := discreteKernel_lower_bound zero_lt_two hθ0 hh S_box hS_ne hiS
    have hpow_mono : (2 * L) ^ (-2 * θ) ≤ ((S_box.card : ℝ) * h) ^ (-2 * θ) :=
      Real.rpow_le_rpow_of_nonpos hS_meas_pos hS_meas_le (by linarith)
    have hker_L : (2 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * (2 * L) ^ (-2 * θ) ≤
        ∑' k : ℤ, if k ∈ S_box then (0 : ℝ) else h / |h * ((i : ℝ) - k)| ^ (1 + 2 * θ) := by
      have h1 : (2 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * (2 * L) ^ (-2 * θ) ≤
          (2 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * ((S_box.card : ℝ) * h) ^ (-2 * θ) :=
        mul_le_mul_of_nonneg_left hpow_mono (by positivity)
      have hker' : (2 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * ((S_box.card : ℝ) * h) ^ (-2 * θ) ≤
          ∑' k : ℤ, if k ∈ S_box then (0 : ℝ) else h / |h * ((i : ℝ) - k)| ^ (1 + 2 * θ) := by
        simpa [neg_mul] using hker
      exact h1.trans hker'
    let e_i : ℤ ≃ ℤ := Equiv.subLeft i
    have hker_eq_j :
        (∑' k : ℤ, if k ∈ S_box then (0 : ℝ) else h / |h * ((i : ℝ) - k)| ^ (1 + 2 * θ)) =
          ∑' j : ℤ, if i - j ∈ S_box then (0 : ℝ) else h / |h * (j : ℝ)| ^ (1 + 2 * θ) := by
      rw [← e_i.tsum_eq]
      refine tsum_congr fun j ↦ ?_
      change (if i - j ∈ S_box then (0 : ℝ)
        else h / |h * ((i : ℝ) - ((i - j : ℤ) : ℝ))| ^ (1 + 2 * θ)) =
        if i - j ∈ S_box then (0 : ℝ) else h / |h * (j : ℝ)| ^ (1 + 2 * θ)
      have hcast : ((i : ℝ) - ((i - j : ℤ) : ℝ)) = (j : ℝ) := by push_cast; ring
      rw [hcast]
    have h_pt_j : ∀ j : ℤ,
        (b * (h * |f i| ^ 2)) *
          (if i - j ∈ S_box then (0 : ℝ) else h / |h * (j : ℝ)| ^ (1 + 2 * θ)) ≤ TP (i, j) := by
      intro j
      by_cases hjS : i - j ∈ S_box
      · simp only [hjS, ↓reduceIte, mul_zero]
        dsimp [TP]; split_ifs
        · exact hT_nn (i, j)
        · exact le_rfl
      · have hj0 : j ≠ 0 := by
          intro hEq; subst hEq; rw [sub_zero] at hjS; exact hjS hiS
        have hlo := hw_lo j hj0
        have hf0 : f (i - j) = 0 := hf_out (i - j) hjS
        simp only [hjS, ↓reduceIte, TP, P, hiS, true_and, T, hf0, sub_zero, sq_abs]
        have hsq_nn : 0 ≤ h * f i ^ 2 := by positivity
        calc (b * (h * f i ^ 2)) * (h / |h * (j : ℝ)| ^ (1 + 2 * θ))
            = (b * h / |h * (j : ℝ)| ^ (1 + 2 * θ)) * (h * f i ^ 2) := by ring
          _ ≤ w j * (h * f i ^ 2) := mul_le_mul_of_nonneg_right hlo hsq_nn
          _ = h * w j * f i ^ 2 := by ring
    have hker_j_sum : Summable fun j : ℤ ↦
        if i - j ∈ S_box then (0 : ℝ) else h / |h * (j : ℝ)| ^ (1 + 2 * θ) := by
      have hsum_k := summable_int_kernel hh (by linarith : 1 < 1 + 2 * θ)
      refine Summable.of_nonneg_of_le
        (fun j ↦ by
          split_ifs
          · exact le_rfl
          · positivity)
        (fun j ↦ ?_) hsum_k
      by_cases hjS : i - j ∈ S_box <;> by_cases hj0 : j = 0
      · simp [hj0, hiS]
      · simp only [hjS, hj0, ↓reduceIte]; positivity
      · exfalso; subst hj0; rw [sub_zero] at hjS; exact hjS hiS
      · simp [hjS, hj0]
    calc 2 * cP * (h * |f i| ^ 2)
        = (b * (h * |f i| ^ 2)) *
            ((2 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * (2 * L) ^ (-2 * θ)) := by
          dsimp [cP]; ring
      _ ≤ (b * (h * |f i| ^ 2)) *
            ∑' j : ℤ, (if i - j ∈ S_box then (0 : ℝ) else h / |h * (j : ℝ)| ^ (1 + 2 * θ)) := by
          rw [← hker_eq_j]
          exact mul_le_mul_of_nonneg_left hker_L (by positivity)
      _ = ∑' j : ℤ, (b * (h * |f i| ^ 2)) *
            (if i - j ∈ S_box then (0 : ℝ) else h / |h * (j : ℝ)| ^ (1 + 2 * θ)) :=
          tsum_mul_left.symm
      _ ≤ ∑' j : ℤ, TP (i, j) := (hker_j_sum.mul_left _).tsum_le_tsum h_pt_j (hTP_row i)
  have hsum_lp : discreteLpSum h 2 f = ∑ i ∈ S_box, h * |f i| ^ (2 : ℝ) := by
    rw [discreteLpSum_def, ← tsum_mul_left]
    exact tsum_eq_sum fun i hi ↦ by simp [hf_out i hi, Real.zero_rpow two_ne_zero]
  have h_cP_lp : cP * discreteLpNorm h 2 f ^ 2 ≤ discreteHthetaSeminorm h w f ^ 2 := by
    rw [discreteLpNorm_eq_discreteLpSum_rpow,
      ← Real.rpow_natCast (discreteLpSum h 2 f ^ (1 / (2 : ℝ))) 2,
      ← Real.rpow_mul (discreteLpSum_nonneg hh.le 2 f),
      show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, hsum_lp]
    have h1 := Finset.sum_le_sum h_each_i
    rw [← Finset.mul_sum] at h1
    have h_sq : ∑ i ∈ S_box, h * |f i| ^ (2 : ℝ) = ∑ i ∈ S_box, h * |f i| ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.rpow_two]
    rw [h_sq]
    have h2 : cP * ∑ i ∈ S_box, h * |f i| ^ 2 ≤
        (1 / 2 : ℝ) * ∑ i ∈ S_box, ∑' j : ℤ, TP (i, j) := by linarith
    exact h2.trans h_energy_ge
  have h_div : discreteLpNorm h 2 f ^ 2 ≤ cP⁻¹ * discreteHthetaSeminorm h w f ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h_cP_lp (inv_nonneg.mpr hcP_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hcP_pos.ne', one_mul] at h1
  have h_sqrt := Real.sqrt_le_sqrt h_div
  rw [Real.sqrt_sq (discreteLpNorm_nonneg hh.le 2 f),
    Real.sqrt_mul (inv_nonneg.mpr hcP_pos.le),
    Real.sqrt_sq (discreteHthetaSeminorm_nonneg h w f),
    Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hcP_pos.le,
    show (-1 : ℝ) * (1 / 2) = -(1 / 2 : ℝ) by norm_num] at h_sqrt
  exact h_sqrt

theorem discreteWspSeminorm_le_of_Htheta {θ h b : ℝ} {M : ℕ} (hθ0 : 0 < θ) (hh : 0 < h)
    (hb : 0 < b) {w : ℤ → ℝ} (hw0 : 0 ≤ w 0) (hw_sum : Summable w)
    (hw_lo : ∀ j : ℤ, j ≠ 0 → b * h / |h * (j : ℝ)| ^ (1 + 2 * θ) ≤ w j)
    {f : ℤ → ℝ} (hf : f ∈ discreteDirichletSpace M) :
    discreteWspSeminorm θ h 2 f ≤ Real.sqrt (2 / b) * discreteHthetaSeminorm h w f := by
  have hw_nn : ∀ j : ℤ, 0 ≤ w j := fun j ↦ by
    by_cases hj : j = 0
    · exact hj ▸ hw0
    · exact le_trans (div_nonneg (mul_nonneg hb.le hh.le) (by positivity)) (hw_lo j hj)
  have hf_wsp : MemDiscreteWsp θ h 2 f :=
    memDiscreteWsp_of_finite_support hθ0 hh zero_lt_two M ((mem_discreteDirichletSpace M f).mp hf)
  have hH_sum : Summable fun z : ℤ × ℤ ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2 :=
    summable_htheta_energy_of_mem_dirichlet hh.le hw_nn hw_sum hf
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (z.1, z.1 - z.2)
      invFun := fun z ↦ (z.1, z.1 - z.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring) }
  let termW : ℤ × ℤ → ℝ := fun z ↦
    if z.2 = z.1 then 0
    else h ^ 2 * |f z.1 - f z.2| ^ (2 : ℝ) / |h * ((z.1 : ℝ) - z.2)| ^ (1 + 2 * θ)
  let termH : ℤ × ℤ → ℝ := fun z ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2
  have hW_sum : Summable termW := ((memDiscreteWsp_def θ h 2 f).mp hf_wsp).2
  have hW_symm_sum : Summable fun z : ℤ × ℤ ↦ termW (e.symm z) := e.symm.summable_iff.mpr hW_sum
  have h_pt : ∀ z : ℤ × ℤ, b * termW (e.symm z) ≤ termH z := fun z ↦ by
    dsimp [e, termW, termH]
    by_cases hz : z.2 = 0
    · simp [hz, sub_self]
    · have hne : z.1 - z.2 ≠ z.1 := by omega
      have hcast : ((z.1 : ℝ) - ((z.1 - z.2 : ℤ) : ℝ)) = (z.2 : ℝ) := by push_cast; ring
      simp only [hne, ↓reduceIte, hcast, Real.rpow_two, sq_abs]
      have hlo := hw_lo z.2 hz
      have hsq_nn : 0 ≤ h * (f z.1 - f (z.1 - z.2)) ^ 2 := mul_nonneg hh.le (sq_nonneg _)
      calc b * (h ^ 2 * (f z.1 - f (z.1 - z.2)) ^ 2 / |h * (z.2 : ℝ)| ^ (1 + 2 * θ))
          = (b * h / |h * (z.2 : ℝ)| ^ (1 + 2 * θ)) * (h * (f z.1 - f (z.1 - z.2)) ^ 2) := by ring
        _ ≤ w z.2 * (h * (f z.1 - f (z.1 - z.2)) ^ 2) := mul_le_mul_of_nonneg_right hlo hsq_nn
        _ = h * w z.2 * (f z.1 - f (z.1 - z.2)) ^ 2 := by ring
  have hW_tsum : discreteWspSeminorm θ h 2 f ^ 2 = ∑' z : ℤ × ℤ, termW (e.symm z) := by
    have hr := discreteWspSeminorm_rpow_eq_tsum_prod (θ := θ) (h := h) zero_lt_two hf_wsp
    rw [Real.rpow_two] at hr
    calc discreteWspSeminorm θ h 2 f ^ 2
        = ∑' z : ℤ × ℤ, termW z := by
            refine hr.trans (tsum_congr fun z ↦ ?_)
            by_cases hz : z.2 = z.1
            · simp only [termW, hz, ↓reduceIte]
            · simp only [termW, hz, ↓reduceIte, Real.rpow_two]
      _ = ∑' z : ℤ × ℤ, termW (e.symm z) := (e.symm.tsum_eq termW).symm
  have hH_tsum : discreteHthetaSeminorm h w f ^ 2 = (1 / 2 : ℝ) * ∑' z : ℤ × ℤ, termH z := by
    rw [discreteHthetaSeminorm_sq hh.le hw_nn f, discreteEnergyForm_def]
    congr 1
    have hH_prod : Summable fun z : ℤ × ℤ ↦ h * w z.2 * (f z.1 - f (z.1 - z.2)) *
        (f z.1 - f (z.1 - z.2)) := hH_sum.congr fun z ↦ by ring
    rw [← hH_prod.tsum_prod]
    refine tsum_congr fun z ↦ ?_
    dsimp [termH]; ring
  have h_tsum_lo : b * discreteWspSeminorm θ h 2 f ^ 2 ≤ ∑' z : ℤ × ℤ, termH z := by
    rw [hW_tsum, ← tsum_mul_left]
    exact (hW_symm_sum.mul_left b).tsum_le_tsum h_pt hH_sum
  have hsq : discreteWspSeminorm θ h 2 f ^ 2 ≤
      (Real.sqrt (2 / b) * discreteHthetaSeminorm h w f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hH_tsum]
    have hmul : (2 / b) * ((1 / 2 : ℝ) * ∑' z : ℤ × ℤ, termH z) =
        b⁻¹ * ∑' z : ℤ × ℤ, termH z := by field_simp [hb.ne']
    rw [hmul, le_inv_mul_iff₀ hb]
    linarith
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _)
    (discreteHthetaSeminorm_nonneg h w f))).2

/-- **Discrete Poincaré–Sobolev inequality on `X^θ_h(M)`**: for `θ > 0`, `b > 0`, `L > 0`,
and every `q > 1` with `q ≤ 2_θ^*` when `2 * θ < 1` (or arbitrary `q > 1` when `1 ≤ 2 * θ`),
there exists `C > 0` depending only on `(L, θ, b, q)` (independent of `h > 0` satisfying
`(M + 1) * h ≤ L` and `f`) such that every `f ∈ X^θ_h(M)` satisfies
`‖f‖_{ℓ^q_h} ≤ C * [f]_{H^θ_{h,w}}`. -/
theorem discretePoincareSobolev {θ b q L : ℝ} (hθ0 : 0 < θ)
    (hb : 0 < b) (hq1 : 1 < q) (hL : 0 < L)
    (hq_cap : 2 * θ < 1 → q ≤ discreteFractionalExp 2 θ) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ {M : ℕ}, (((M + 1 : ℕ) : ℝ) * h) ≤ L →
      ∀ {w : ℤ → ℝ}, 0 ≤ w 0 → Summable w →
        (∀ j : ℤ, j ≠ 0 → b * h / |h * (j : ℝ)| ^ (1 + 2 * θ) ≤ w j) →
        ∀ {f : ℤ → ℝ}, f ∈ discreteDirichletSpace M →
          discreteLpNorm h q f ≤ C * discreteHthetaSeminorm h w f := by
  have hq0 : 0 < q := by linarith [hq1]
  let cP_L : ℝ :=
    ((1 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * b * (2 * L) ^ (-2 * θ)) ^ (-(1 / 2 : ℝ))
  have hcP_L_pos : 0 < cP_L := by dsimp [cP_L]; positivity
  have hcP_mono : ∀ {h : ℝ} {M : ℕ}, 0 < h → (((M + 1 : ℕ) : ℝ) * h) ≤ L →
      ((1 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * b *
        (2 * (((M + 1 : ℕ) : ℝ) * h)) ^ (-2 * θ)) ^ (-(1 / 2 : ℝ)) ≤ cP_L := by
    intro h M hh hML
    have hL_pos_M : 0 < ((M + 1 : ℕ) : ℝ) * h := by positivity
    have h1 : (2 * L) ^ (-2 * θ) ≤ (2 * (((M + 1 : ℕ) : ℝ) * h)) ^ (-2 * θ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have h2 : (1 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * b * (2 * L) ^ (-2 * θ) ≤
        (1 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * b * (2 * (((M + 1 : ℕ) : ℝ) * h)) ^ (-2 * θ) := by
      gcongr
    have hpos_L : 0 < (1 / (2 * θ)) * (3 / 2 : ℝ) ^ (-2 * θ) * b * (2 * L) ^ (-2 * θ) := by
      positivity
    exact Real.rpow_le_rpow_of_nonpos hpos_L h2 (by norm_num)
  by_cases hq2 : q ≤ 2
  · let C : ℝ := (2 * L) ^ (1 / q - 1 / 2 : ℝ) * cP_L
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun {h} hh {M} hML {w} hw0 hw_sum hw_lo {f} hf ↦ ?_⟩
    have hsupp_le := discreteLpNorm_le_of_finite_support hh.le hq0 hq2
      ((mem_discreteDirichletSpace M f).mp hf)
    have hbox_le : (((2 * M + 1 : ℕ) : ℝ) * h) ≤ 2 * L := by
      have : ((M + 1 : ℕ) : ℝ) * h ≤ L := hML
      push_cast at this ⊢
      nlinarith [hh]
    have hpow_box : (((2 * M + 1 : ℕ) : ℝ) * h) ^ (1 / q - 1 / 2 : ℝ) ≤
        (2 * L) ^ (1 / q - 1 / 2 : ℝ) := by
      have hexp_nn : 0 ≤ 1 / q - 1 / 2 := by
        have : 1 / 2 ≤ 1 / q := one_div_le_one_div_of_le hq0 hq2
        linarith
      exact Real.rpow_le_rpow (by positivity) hbox_le hexp_nn
    have hpoinc := discretePoincare hθ0 hh hb hw0 hw_sum hw_lo hf
    have hpoinc_L : discreteLpNorm h 2 f ≤ cP_L * discreteHthetaSeminorm h w f :=
      hpoinc.trans (mul_le_mul_of_nonneg_right (hcP_mono hh hML)
        (discreteHthetaSeminorm_nonneg h w f))
    calc discreteLpNorm h q f
        ≤ (((2 * M + 1 : ℕ) : ℝ) * h) ^ (1 / q - 1 / 2 : ℝ) * discreteLpNorm h 2 f := hsupp_le
      _ ≤ (2 * L) ^ (1 / q - 1 / 2 : ℝ) * (cP_L * discreteHthetaSeminorm h w f) :=
          mul_le_mul hpow_box hpoinc_L (discreteLpNorm_nonneg hh.le 2 f) (by positivity)
      _ = C * discreteHthetaSeminorm h w f := by dsimp [C]; ring
  · have h2q : 2 ≤ q := le_of_not_ge hq2
    by_cases hsub : 2 * θ < 1
    · obtain ⟨C_sob, hCsob_pos, hsob⟩ := discreteSobolev_subcritical one_le_two hθ0 hsub
      set qStar : ℝ := discreteFractionalExp 2 θ
      have hq_le_star : q ≤ qStar := hq_cap hsub
      have h_2_lt_star : 2 < qStar := by
        dsimp [qStar]
        rw [discreteFractionalExp_eq_div hsub]
        have h1 : 0 < 1 - 2 * θ := sub_pos.mpr hsub
        rw [lt_div_iff₀ h1]
        nlinarith [hθ0]
      let C_sob_H : ℝ := C_sob * Real.sqrt (2 / b)
      let C : ℝ := max cP_L C_sob_H
      have hC_pos : 0 < C := lt_of_lt_of_le hcP_L_pos (le_max_left _ _)
      refine ⟨C, hC_pos, fun {h} hh {M} hML {w} hw0 hw_sum hw_lo {f} hf ↦ ?_⟩
      have hf_lp2 : MemDiscreteLp h 2 f :=
        memDiscreteLp_of_finite_support h two_ne_zero M ((mem_discreteDirichletSpace M f).mp hf)
      have hf_wsp : MemDiscreteWsp θ h 2 f :=
        memDiscreteWsp_of_finite_support hθ0 hh zero_lt_two M
          ((mem_discreteDirichletSpace M f).mp hf)
      have hsob_f := hsob hh hf_wsp
      have h_interp := (memDiscreteLp_and_norm_le_interp hh.le zero_lt_two h2q hq_le_star
        h_2_lt_star hf_lp2 hsob_f.1).2
      have hpoinc_L : discreteLpNorm h 2 f ≤ C * discreteHthetaSeminorm h w f := by
        calc discreteLpNorm h 2 f
            ≤ cP_L * discreteHthetaSeminorm h w f :=
              (discretePoincare hθ0 hh hb hw0 hw_sum hw_lo hf).trans
                (mul_le_mul_of_nonneg_right (hcP_mono hh hML) (discreteHthetaSeminorm_nonneg h w f))
          _ ≤ C * discreteHthetaSeminorm h w f :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (discreteHthetaSeminorm_nonneg h w f)
      have hstar_L : discreteLpNorm h qStar f ≤ C * discreteHthetaSeminorm h w f := by
        have hwsp_le := discreteWspSeminorm_le_of_Htheta hθ0 hh hb hw0 hw_sum hw_lo hf
        calc discreteLpNorm h qStar f
            ≤ C_sob * discreteWspSeminorm θ h 2 f := hsob_f.2
          _ ≤ C_sob * (Real.sqrt (2 / b) * discreteHthetaSeminorm h w f) :=
              mul_le_mul_of_nonneg_left hwsp_le hCsob_pos.le
          _ = C_sob_H * discreteHthetaSeminorm h w f := by dsimp [C_sob_H]; ring
          _ ≤ C * discreteHthetaSeminorm h w f :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (discreteHthetaSeminorm_nonneg h w f)
      exact h_interp.trans (max_le hpoinc_L hstar_L)
    · have hsup : 1 ≤ 2 * θ := not_lt.mp hsub
      obtain ⟨C_sob, hCsob_pos, hsob⟩ :=
        discreteSobolev_critical_or_super one_le_two hsup h2q
      let C : ℝ := C_sob * (cP_L + Real.sqrt (2 / b))
      have hC_pos : 0 < C := by dsimp [C]; positivity
      refine ⟨C, hC_pos, fun {h} hh {M} hML {w} hw0 hw_sum hw_lo {f} hf ↦ ?_⟩
      have hf_wsp : MemDiscreteWsp θ h 2 f :=
        memDiscreteWsp_of_finite_support hθ0 hh zero_lt_two M
          ((mem_discreteDirichletSpace M f).mp hf)
      have hsob_f := hsob hh hf_wsp
      have hpoinc_L : discreteLpNorm h 2 f ≤ cP_L * discreteHthetaSeminorm h w f :=
        (discretePoincare hθ0 hh hb hw0 hw_sum hw_lo hf).trans
          (mul_le_mul_of_nonneg_right (hcP_mono hh hML) (discreteHthetaSeminorm_nonneg h w f))
      have hwsp_le := discreteWspSeminorm_le_of_Htheta hθ0 hh hb hw0 hw_sum hw_lo hf
      calc discreteLpNorm h q f
          ≤ C_sob * discreteWspNorm θ h 2 f := hsob_f.2
        _ = C_sob * (discreteLpNorm h 2 f + discreteWspSeminorm θ h 2 f) := by
            rw [discreteWspNorm_def]
        _ ≤ C_sob * (cP_L * discreteHthetaSeminorm h w f +
              Real.sqrt (2 / b) * discreteHthetaSeminorm h w f) :=
            mul_le_mul_of_nonneg_left (add_le_add hpoinc_L hwsp_le) hCsob_pos.le
        _ = C * discreteHthetaSeminorm h w f := by dsimp [C]; ring

end PaperLib.DiscreteSobolev
