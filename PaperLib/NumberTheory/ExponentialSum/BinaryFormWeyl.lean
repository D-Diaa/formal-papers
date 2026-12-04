module

public import PaperLib.NumberTheory.ExponentialSum.PlanarWeyl
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.NumberTheory.ExponentialSum.BinaryFormShift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binary Quadratic Form Exponential Sums via 2D Weyl Differencing

This module combines two-dimensional Fejér-weighted Weyl differencing (`PlanarWeyl`) with the
smoothed two-dimensional second-derivative test (`PlanarSecondDeriv`) to bound smoothly weighted
logarithmic-phase exponential sums over positive-definite binary quadratic forms
$\lVert m \omega_1 + n \omega_2 + z_0 \rVert^2$.

## Main results

* `PaperLib.ExponentialSum.norm_binaryQuadForm_smooth_log_expSum_le`: uniform smoothed bound
  $C_0 M_\varphi (R^{1/2} \lvert t \rvert^{1/3} + R^{3/4} + R / \lvert t \rvert^{1/3})$ for any
  $C^4$ radial weight $\varphi$ supported in $[1/2, 2]$.
* `PaperLib.ExponentialSum.norm_binaryQuadForm_dyadicShell_rpow_log_expSum_le`: specialization to
  the dyadic power weight $\psi_{\mathrm{dyad}}(u) u^{-\sigma}$ ($\sigma \in [0, 2]$) yielding
  $C R^{1/2} \lvert t \rvert^{1/3}$ for $1 \le R \le 2 \lvert t \rvert^{4/3}$.

## References

* E. C. Titchmarsh, *On Epstein's Zeta-Function (I)*, Proc. London Math. Soc. (2) **36** (1934),
  485–500.
* S.-H. Min, *On the order of $\zeta(1/2 + it)$*, Trans. Amer. Math. Soc. **65** (1949), 448–472.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, LMS Lecture Note
  Series **126**, Cambridge Univ. Press (1991), Ch. 6.
-/

public section
noncomputable section

open scoped BigOperators Real ComplexConjugate Topology
open Complex MeasureTheory Set

namespace PaperLib.ExponentialSum

private lemma norm_binaryQuadForm_triv_le {ω₁ ω₂ z₀ : ℂ} {κ : ℝ} (hκ : 0 < κ) {p_c : ℝ × ℝ}
    (hlb_trans : ∀ p : ℝ × ℝ,
      κ * ((p.1 - p_c.1) ^ 2 + (p.2 - p_c.2) ^ 2) ≤ ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2)
    {φ : ℝ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ)
    (hsupp : ∀ u : ℝ, u ≤ 1 / 2 ∨ 2 ≤ u → φ u = 0)
    (hφ0 : ∀ u : ℝ, |φ u| ≤ M_φ) {t R : ℝ} (hR : 1 ≤ R) (M₁ M₂ N₁ N₂ : ℤ) :
    ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤
      (2 * Real.sqrt (2 / κ) + 1) ^ 2 * M_φ * R := by
  have hR_pos : 0 < R := by linarith
  have hsqrtR : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr hR
  let L : ℝ := Real.sqrt (2 * R / κ)
  let S_m : Finset ℤ := Finset.Icc ⌈p_c.1 - L⌉ ⌊p_c.1 + L⌋
  let S_n : Finset ℤ := Finset.Icc ⌈p_c.2 - L⌉ ⌊p_c.2 + L⌋
  let term : ℤ × ℤ → ℂ := fun p ↦
    (φ (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) *
      cexp (-I * (t : ℂ) * (Real.log (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))
  let S_flt := (Finset.Icc M₁ M₂ ×ˢ Finset.Icc N₁ N₂).filter
    fun p ↦ ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 < 2 * R
  have hsum_flt : ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, term (m, n) =
      ∑ p ∈ S_flt, term p := by
    rw [← Finset.sum_product']
    refine (Finset.sum_filter_of_ne fun p _ hp ↦ ?_).symm
    contrapose! hp
    have h2 : 2 ≤ ‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 / R :=
      (le_div_iff₀ hR_pos).mpr (by linarith)
    have hφ0' : (φ (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) = 0 := by
      rw [hsupp _ (Or.inr h2), Complex.ofReal_zero]
    simp only [term, hφ0', zero_mul]
  have hflt_sub : S_flt ⊆ S_m ×ˢ S_n := fun p hp ↦ by
    have hq := (Finset.mem_filter.mp hp).2
    have hxy : ((p.1 : ℝ) - p_c.1) ^ 2 + ((p.2 : ℝ) - p_c.2) ^ 2 ≤ 2 * R / κ :=
      (le_div_iff₀ hκ).mpr (by linarith [hlb_trans (p.1, p.2)])
    have hx : |(p.1 : ℝ) - p_c.1| ≤ L := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((p.2 : ℝ) -
        p_c.2)])
    have hy : |(p.2 : ℝ) - p_c.2| ≤ L := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((p.1 : ℝ) -
        p_c.1)])
    rcases abs_le.mp hx with ⟨hx1, hx2⟩; rcases abs_le.mp hy with ⟨hy1, hy2⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩,
       Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩⟩
  have hterm_bd : ∀ p : ℤ × ℤ, ‖term p‖ ≤ M_φ := fun p ↦ by
    have hexp : ‖cexp (-I * (t : ℂ) *
        (Real.log (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ = 1 := by
      rw [show -I * (t : ℂ) * (Real.log (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ) =
        ((-t * Real.log (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one]; exact hφ0 _
  have hcard : ∀ z : ℝ, ((Finset.Icc ⌈z - L⌉ ⌊z + L⌋).card : ℝ) ≤ 2 * L + 1 := fun z ↦ by
    rw [Int.card_Icc, ← Int.cast_natCast]
    have hL0 : 0 ≤ 2 * L + 1 := by positivity
    have hle : ((⌊z + L⌋ + 1 - ⌈z - L⌉ : ℤ) : ℝ) ≤ 2 * L + 1 := by
      push_cast; linarith [Int.floor_le (z + L), Int.le_ceil (z - L)]
    by_cases h0 : 0 ≤ ⌊z + L⌋ + 1 - ⌈z - L⌉
    · rw [Int.toNat_of_nonneg h0]; exact hle
    · rw [Int.toNat_of_nonpos (by omega)]; simpa using hL0
  have hL_eq : L = Real.sqrt (2 / κ) * Real.sqrt R := by
    dsimp [L]; rw [show 2 * R / κ = 2 / κ * R by ring, Real.sqrt_mul (by positivity)]
  have hcard_mul : (S_m.card : ℝ) * (S_n.card : ℝ) ≤ (2 * Real.sqrt (2 / κ) + 1) ^ 2 * R := by
    have h1 : (S_m.card : ℝ) ≤ (2 * Real.sqrt (2 / κ) + 1) * Real.sqrt R := by
      calc (S_m.card : ℝ) ≤ 2 * L + 1 := hcard p_c.1
        _ = 2 * Real.sqrt (2 / κ) * Real.sqrt R + 1 := by rw [hL_eq]; ring
        _ ≤ 2 * Real.sqrt (2 / κ) * Real.sqrt R + Real.sqrt R := by linarith [hsqrtR]
        _ = (2 * Real.sqrt (2 / κ) + 1) * Real.sqrt R := by ring
    have h2 : (S_n.card : ℝ) ≤ (2 * Real.sqrt (2 / κ) + 1) * Real.sqrt R := by
      calc (S_n.card : ℝ) ≤ 2 * L + 1 := hcard p_c.2
        _ = 2 * Real.sqrt (2 / κ) * Real.sqrt R + 1 := by rw [hL_eq]; ring
        _ ≤ 2 * Real.sqrt (2 / κ) * Real.sqrt R + Real.sqrt R := by linarith [hsqrtR]
        _ = (2 * Real.sqrt (2 / κ) + 1) * Real.sqrt R := by ring
    calc (S_m.card : ℝ) * (S_n.card : ℝ)
        ≤ ((2 * Real.sqrt (2 / κ) + 1) * Real.sqrt R) *
            ((2 * Real.sqrt (2 / κ) + 1) * Real.sqrt R) := by gcongr
      _ = (2 * Real.sqrt (2 / κ) + 1) ^ 2 * (Real.sqrt R) ^ 2 := by ring
      _ = (2 * Real.sqrt (2 / κ) + 1) ^ 2 * R := by rw [Real.sq_sqrt hR_pos.le]
  calc ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, term (m, n)‖
      = ‖∑ p ∈ S_flt, term p‖ := by rw [hsum_flt]
    _ ≤ ∑ p ∈ S_flt, ‖term p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S_flt, M_φ := Finset.sum_le_sum fun p _ ↦ hterm_bd p
    _ = (S_flt.card : ℝ) * M_φ := by simp [nsmul_eq_mul]
    _ ≤ ((S_m.card : ℝ) * (S_n.card : ℝ)) * M_φ := by
        gcongr; exact_mod_cast (Finset.card_le_card hflt_sub).trans_eq (Finset.card_product S_m S_n)
    _ ≤ ((2 * Real.sqrt (2 / κ) + 1) ^ 2 * R) * M_φ := by gcongr
    _ = (2 * Real.sqrt (2 / κ) + 1) ^ 2 * M_φ * R := by ring

private lemma box_weight_deriv_bounds {ω₁ ω₂ z₀ : ℂ} {A B C_q κ R δ_box u₀ v₀ M_φ : ℝ}
    {p_c : ℝ × ℝ} (hκ : 0 < κ)
    (hQ₀_eq : ∀ u : ℝ × ℝ, ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 =
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2)
    (hlb : ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ ‖x • ω₁ + y • ω₂‖ ^ 2)
    (hQ_trans : ∀ p : ℝ × ℝ, ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 =
      A * (p - p_c).1 ^ 2 + 2 * B * (p - p_c).1 * (p - p_c).2 + C_q * (p - p_c).2 ^ 2)
    (hR_pos : 0 < R) (hδ_pos : 0 < δ_box) (h2δ_le_half : 2 * δ_box ≤ 1 / 2)
    {φ : ℝ → ℝ} (hM : 0 ≤ M_φ) (hφ : ContDiff ℝ 4 φ)
    (hsupp : ∀ u : ℝ, u ≤ 1 / 2 ∨ 2 ≤ u → φ u = 0)
    (hφ_bd : ∀ j ≤ 4, ∀ u : ℝ, |iteratedDeriv j φ u| ≤ M_φ) :
    let r₀ : ℝ := δ_box * Real.sqrt R
    let a : ℝ := (u₀ - 1) * r₀
    let c_y : ℝ := (v₀ - 1) * r₀
    let r : ℝ := 2 * r₀
    let D₁ : ℝ := 2 * (|A| + |B| + |C_q|) * Real.sqrt (2 / κ)
    let D₂ : ℝ := 2 * (|A| + |C_q|)
    let C_φ : ℝ := 1 + D₁ + D₁ ^ 2 + D₂ + D₁ ^ 3 + 3 * D₁ * D₂
    let B_w : ℝ := 8 * C_φ * 241920 * M_φ
    let w : ℝ × ℝ → ℝ := fun p ↦ φ (‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 / R) *
      smoothBump (p.1 / r₀ - u₀) * smoothBump (p.2 / r₀ - v₀)
    ContDiff ℝ 3 w ∧
    (∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c_y (c_y + r)) → w (x, y) = 0) ∧
    (∀ j ≤ 3, ∀ x y : ℝ,
      |iteratedDeriv j (fun s ↦ w (s, y)) x| ≤ B_w / r ^ j ∧
      |iteratedDeriv j (fun s ↦ w (x, s)) y| ≤ B_w / r ^ j) := by
  intro r₀ a c_y r D₁ D₂ C_φ B_w w
  let Q : ℝ × ℝ → ℝ := fun p ↦ ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hr₀_pos : 0 < r₀ := mul_pos hδ_pos hsqrtR_pos
  have hw_cd : ContDiff ℝ 3 w := by
    have hQ_cd : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ Q p / R) := by
      have hq : (fun p : ℝ × ℝ ↦ Q p / R) =
          fun p ↦ (A * (p - p_c).1 ^ 2 + 2 * B * (p - p_c).1 * (p - p_c).2 +
            C_q * (p - p_c).2 ^ 2) / R := funext fun p ↦ congrArg (· / R) (hQ_trans p)
      rw [hq]; fun_prop
    have hw4 : ContDiff ℝ 4 w := ((hφ.comp hQ_cd).mul
      ((contDiff_smoothBump.comp ((contDiff_fst.div_const r₀).sub contDiff_const)))).mul
      (contDiff_smoothBump.comp ((contDiff_snd.div_const r₀).sub contDiff_const))
    exact hw4.of_le (by norm_num)
  have hw_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c_y (c_y + r)) → w (x, y) = 0 := by
    intro x y hxy
    rcases hxy with hx | hy
    · have hzero : smoothBump (x / r₀ - u₀) = 0 := by
        rcases not_and_or.mp (mt mem_Icc.mpr hx) with h1 | h2
        · exact smoothBump_eq_zero_of_le (by
            rw [sub_le_iff_le_add, div_le_iff₀ hr₀_pos]; linarith [not_le.mp h1])
        · exact smoothBump_eq_zero_of_ge (by
            rw [le_sub_iff_add_le, le_div_iff₀ hr₀_pos]; linarith [not_le.mp h2])
      simp [w, hzero]
    · have hzero : smoothBump (y / r₀ - v₀) = 0 := by
        rcases not_and_or.mp (mt mem_Icc.mpr hy) with h1 | h2
        · exact smoothBump_eq_zero_of_le (by
            rw [sub_le_iff_le_add, div_le_iff₀ hr₀_pos]; linarith [not_le.mp h1])
        · exact smoothBump_eq_zero_of_ge (by
            rw [le_sub_iff_add_le, le_div_iff₀ hr₀_pos]; linarith [not_le.mp h2])
      simp [w, hzero]
  have hQ₀_sym : ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ C_q * x ^ 2 + 2 * B * x * y + A * y ^ 2 := by
    intro x y
    have h := hlb y x
    rw [hQ₀_eq (y, x)] at h
    linarith [h]
  have hCD_eq : C_φ = 1 + (2 * (|C_q| + |B| + |A|) * Real.sqrt (2 / κ)) +
      (2 * (|C_q| + |B| + |A|) * Real.sqrt (2 / κ)) ^ 2 + (2 * (|C_q| + |A|)) +
      (2 * (|C_q| + |B| + |A|) * Real.sqrt (2 / κ)) ^ 3 +
      3 * (2 * (|C_q| + |B| + |A|) * Real.sqrt (2 / κ)) * (2 * (|C_q| + |A|)) := by
    dsimp [C_φ, D₁, D₂]; ring
  refine ⟨hw_cd, hw_supp, fun j hj x y ↦ ?_⟩
  have h2r_le : r ≤ Real.sqrt R := by dsimp [r, r₀]; nlinarith [hsqrtR_pos.le]
  have hinv_le : ∀ k ≤ j, ((Real.sqrt R)⁻¹) ^ k ≤ 1 / (2 * r₀) ^ k := fun k _ ↦ by
    rw [inv_pow, one_div]; exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) h2r_le k)
  have hj4 : (j : WithTop ℕ∞) ≤ 4 :=
    WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega : j ≤ 4))
  refine ⟨?_, ?_⟩
  · let f_y : ℝ → ℝ := fun s ↦ φ (Q (s, y) / R)
    let G_y : ℝ → ℝ := fun u ↦ φ (A * u ^ 2 + 2 * B * u * ((y - p_c.2) / Real.sqrt R) +
      C_q * ((y - p_c.2) / Real.sqrt R) ^ 2)
    have hG_cd : ContDiff ℝ 4 G_y := hφ.comp (by fun_prop)
    have hqy_cd : ContDiff ℝ j (fun s ↦ Q (s, y) / R) := by
      have hq : (fun s ↦ Q (s, y) / R) = fun s ↦ (A * (s - p_c.1) ^ 2 +
          2 * B * (s - p_c.1) * (y - p_c.2) + C_q * (y - p_c.2) ^ 2) / R :=
        funext fun s ↦ congrArg (· / R) (hQ_trans (s, y))
      rw [hq]; fun_prop
    have hf_cd : ContDiff ℝ j f_y := (hφ.of_le hj4).comp hqy_cd
    have hf_bd : ∀ k ≤ j, |iteratedDeriv k f_y x| ≤ (C_φ * M_φ) / (2 * r₀) ^ k := fun k hk ↦ by
      have hk4 : (k : WithTop ℕ∞) ≤ 4 :=
        WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega : k ≤ 4))
      have hfeq : f_y = fun s ↦ (fun z ↦ G_y (z + (-(p_c.1 / Real.sqrt R))))
          ((Real.sqrt R)⁻¹ * s) := funext fun s ↦ by
        dsimp [f_y, G_y]; congr 1
        rw [show Q (s, y) = A * ((s, y) - p_c).1 ^ 2 + 2 * B * ((s, y) - p_c).1 *
          ((s, y) - p_c).2 + C_q * ((s, y) - p_c).2 ^ 2 from hQ_trans (s, y)]
        dsimp
        conv_lhs => rw [← Real.sq_sqrt hR_pos.le]
        field_simp [hsqrtR_pos.ne']; ring
      have hg : ContDiff ℝ k (fun z : ℝ ↦ G_y (z + (-(p_c.1 / Real.sqrt R)))) :=
        (hG_cd.of_le hk4).comp (contDiff_id.add contDiff_const)
      rw [hfeq, iteratedDeriv_comp_const_mul hg (Real.sqrt R)⁻¹]
      dsimp only
      rw [congr_fun (iteratedDeriv_comp_add_const k G_y _) _, abs_mul, abs_pow,
        abs_of_pos (inv_pos.mpr hsqrtR_pos)]
      have hG := abs_iteratedDeriv_phi_quad_one hκ (fun a b ↦ by
        rw [← hQ₀_eq (a, b)]; exact hlb a b) hM hφ hsupp hφ_bd (by omega : k ≤ 3)
        ((Real.sqrt R)⁻¹ * x - p_c.1 / Real.sqrt R) ((y - p_c.2) / Real.sqrt R)
      have hG' : |iteratedDeriv k G_y ((Real.sqrt R)⁻¹ * x + -(p_c.1 / Real.sqrt R))| ≤
          C_φ * M_φ := by rw [← sub_eq_add_neg]; exact hG
      calc ((Real.sqrt R)⁻¹) ^ k * |iteratedDeriv k G_y _|
          ≤ (1 / (2 * r₀) ^ k) * (C_φ * M_φ) := mul_le_mul (hinv_le k hk) hG'
            (abs_nonneg _) (by positivity)
        _ = (C_φ * M_φ) / (2 * r₀) ^ k := by ring
    have hm := abs_iteratedDeriv_mul_smoothBump_le (u₀ := u₀) (by positivity : 0 ≤ C_φ * M_φ)
      hr₀_pos hj hf_cd hf_bd
    have hsb_cd : ContDiff ℝ j (fun s ↦ f_y s * smoothBump (s / r₀ - u₀)) :=
      hf_cd.mul ((contDiff_smoothBump.of_le hj4).comp
        ((contDiff_id.div_const r₀).sub contDiff_const))
    have hweq : (fun s ↦ w (s, y)) =
        fun s ↦ smoothBump (y / r₀ - v₀) * (f_y s * smoothBump (s / r₀ - u₀)) :=
      funext fun s ↦ by dsimp [w, f_y, Q]; ring
    rw [hweq, iteratedDeriv_const_mul _ hsb_cd.contDiffAt, abs_mul]
    have hsb_bd : |smoothBump (y / r₀ - v₀)| ≤ 1 := abs_le.mpr
      ⟨by linarith [smoothBump_nonneg (y / r₀ - v₀)], smoothBump_le_one _⟩
    calc |smoothBump (y / r₀ - v₀)| *
          |iteratedDeriv j (fun s ↦ f_y s * smoothBump (s / r₀ - u₀)) x|
        ≤ 1 * (8 * (C_φ * M_φ) * 241920 / (2 * r₀) ^ j) :=
          mul_le_mul hsb_bd hm (abs_nonneg _) zero_le_one
      _ = B_w / r ^ j := by dsimp [B_w, r]; ring
  · let f_x : ℝ → ℝ := fun s ↦ φ (Q (x, s) / R)
    let H_x : ℝ → ℝ := fun v ↦ φ (C_q * v ^ 2 + 2 * B * v * ((x - p_c.1) / Real.sqrt R) +
      A * ((x - p_c.1) / Real.sqrt R) ^ 2)
    have hH_cd : ContDiff ℝ 4 H_x := hφ.comp (by fun_prop)
    have hqx_cd : ContDiff ℝ j (fun s ↦ Q (x, s) / R) := by
      have hq : (fun s ↦ Q (x, s) / R) = fun s ↦ (A * (x - p_c.1) ^ 2 +
          2 * B * (x - p_c.1) * (s - p_c.2) + C_q * (s - p_c.2) ^ 2) / R :=
        funext fun s ↦ congrArg (· / R) (hQ_trans (x, s))
      rw [hq]; fun_prop
    have hf_cd : ContDiff ℝ j f_x := (hφ.of_le hj4).comp hqx_cd
    have hf_bd : ∀ k ≤ j, |iteratedDeriv k f_x y| ≤ (C_φ * M_φ) / (2 * r₀) ^ k := fun k hk ↦ by
      have hk4 : (k : WithTop ℕ∞) ≤ 4 :=
        WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega : k ≤ 4))
      have hfeq : f_x = fun s ↦ (fun z ↦ H_x (z + (-(p_c.2 / Real.sqrt R))))
          ((Real.sqrt R)⁻¹ * s) := funext fun s ↦ by
        dsimp [f_x, H_x]; congr 1
        rw [show Q (x, s) = A * ((x, s) - p_c).1 ^ 2 + 2 * B * ((x, s) - p_c).1 *
          ((x, s) - p_c).2 + C_q * ((x, s) - p_c).2 ^ 2 from hQ_trans (x, s)]
        dsimp
        conv_lhs => rw [← Real.sq_sqrt hR_pos.le]
        field_simp [hsqrtR_pos.ne']; ring
      have hg : ContDiff ℝ k (fun z : ℝ ↦ H_x (z + (-(p_c.2 / Real.sqrt R)))) :=
        (hH_cd.of_le hk4).comp (contDiff_id.add contDiff_const)
      rw [hfeq, iteratedDeriv_comp_const_mul hg (Real.sqrt R)⁻¹]
      dsimp only
      rw [congr_fun (iteratedDeriv_comp_add_const k H_x _) _, abs_mul, abs_pow,
        abs_of_pos (inv_pos.mpr hsqrtR_pos)]
      have hH := abs_iteratedDeriv_phi_quad_one hκ hQ₀_sym hM hφ hsupp hφ_bd (by omega : k ≤ 3)
        ((Real.sqrt R)⁻¹ * y - p_c.2 / Real.sqrt R) ((x - p_c.1) / Real.sqrt R)
      have hH' : |iteratedDeriv k H_x ((Real.sqrt R)⁻¹ * y + -(p_c.2 / Real.sqrt R))| ≤
          C_φ * M_φ := by dsimp only at hH; rw [← hCD_eq] at hH; rw [← sub_eq_add_neg]; exact hH
      calc ((Real.sqrt R)⁻¹) ^ k * |iteratedDeriv k H_x _|
          ≤ (1 / (2 * r₀) ^ k) * (C_φ * M_φ) := mul_le_mul (hinv_le k hk) hH'
            (abs_nonneg _) (by positivity)
        _ = (C_φ * M_φ) / (2 * r₀) ^ k := by ring
    have hm := abs_iteratedDeriv_mul_smoothBump_le (u₀ := v₀) (by positivity : 0 ≤ C_φ * M_φ)
      hr₀_pos hj hf_cd hf_bd
    have hsb_cd : ContDiff ℝ j (fun s ↦ f_x s * smoothBump (s / r₀ - v₀)) :=
      hf_cd.mul ((contDiff_smoothBump.of_le hj4).comp
        ((contDiff_id.div_const r₀).sub contDiff_const))
    have hweq : (fun s ↦ w (x, s)) =
        fun s ↦ smoothBump (x / r₀ - u₀) * (f_x s * smoothBump (s / r₀ - v₀)) :=
      funext fun s ↦ by dsimp [w, f_x, Q]; ring
    rw [hweq, iteratedDeriv_const_mul _ hsb_cd.contDiffAt, abs_mul]
    have hsb_bd : |smoothBump (x / r₀ - u₀)| ≤ 1 := abs_le.mpr
      ⟨by linarith [smoothBump_nonneg (x / r₀ - u₀)], smoothBump_le_one _⟩
    calc |smoothBump (x / r₀ - u₀)| *
          |iteratedDeriv j (fun s ↦ f_x s * smoothBump (s / r₀ - v₀)) y|
        ≤ 1 * (8 * (C_φ * M_φ) * 241920 / (2 * r₀) ^ j) :=
          mul_le_mul hsb_bd hm (abs_nonneg _) zero_le_one
      _ = B_w / r ^ j := by dsimp [B_w, r]; ring

private lemma box_weyl_offdiag_sum_le {ω₁ ω₂ z₀ : ℂ}
    {Δ κ M_log C_bd t R δ_box a c_y B_w : ℝ} {H : ℕ}
    (hsh_bd : ∀ {t R a c_y r B_w : ℝ},
      0 < |t| → 0 < R → 1 ≤ r → 0 ≤ B_w →
      r ≤ min (1 / 2) ((Δ ^ 2 * κ / (1152 * π ^ 2)) / (2 * (M_log / (2 * π))) /
        (24 * (M_log / (2 * π)))) * Real.sqrt R →
      ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ 3 w →
      (∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c_y (c_y + r)) → w (x, y) = 0) →
      (∀ j ≤ 3, ∀ x y, |iteratedDeriv j (fun s ↦ w (s, y)) x| ≤ B_w / r ^ j ∧
        |iteratedDeriv j (fun s ↦ w (x, s)) y| ≤ B_w / r ^ j) →
      (∀ q ∈ Ioo (a - 2 * r) (a + 3 * r) ×ˢ Ioo (c_y - 2 * r) (c_y + 3 * r),
        R / 8 ≤ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ∧ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ≤ 8 * R) →
      ∀ {A₁ B₁ A₂ B₂ : ℤ}, (A₁ : ℝ) ≤ a → a + r ≤ (B₁ : ℝ) →
      (A₂ : ℝ) ≤ c_y → c_y + r ≤ (B₂ : ℝ) →
      ∀ {h : ℤ × ℤ}, h ≠ (0, 0) → ‖((h.1 : ℝ), (h.2 : ℝ))‖ ≤ r →
      |t| * ‖((h.1 : ℝ), (h.2 : ℝ))‖ / (R * Real.sqrt R) ≤ 1 →
      ‖((h.1 : ℝ) / Real.sqrt R) • ω₁ + ((h.2 : ℝ) / Real.sqrt R) • ω₂‖ ^ 2 ≤ 1 / 32 →
      let g : ℝ × ℝ → ℝ := fun p ↦ -(t / (2 * π)) * Real.log (‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2)
      let F : ℤ × ℤ → ℂ := fun p ↦ (w (p.1, p.2) : ℂ) * cexp (2 * π * I * (g (p.1, p.2) : ℂ))
      let lam_h : ℝ := |t| * ‖((h.1 : ℝ), (h.2 : ℝ))‖ / (R * Real.sqrt R)
      ‖∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, F (p + h) * star (F p)‖ ≤
        C_bd * (8 * B_w ^ 2) * (r ^ 2 * lam_h + r + 1 / lam_h))
    (hCbd_pos : 0 < C_bd) (ht_ge1 : 1 ≤ |t|) (hR_pos : 0 < R) (hδ_pos : 0 < δ_box)
    (hδ_norm : δ_box ≤ 1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1)))
    (hδ_cbox : 2 * δ_box ≤ min (1 / 2) ((Δ ^ 2 * κ / (1152 * π ^ 2)) / (2 * (M_log / (2 * π))) /
      (24 * (M_log / (2 * π)))))
    (hR_large : 1 ≤ δ_box * Real.sqrt R / |t| ^ ((1 : ℝ) / 3))
    (hH1 : 1 ≤ H) (hH_le : (H : ℝ) ≤ δ_box * Real.sqrt R / |t| ^ ((1 : ℝ) / 3))
    (hBw : 0 ≤ B_w) {w : ℝ × ℝ → ℝ} (hw_cd : ContDiff ℝ 3 w)
    (hw_supp : ∀ x y, (x ∉ Icc a (a + 2 * (δ_box * Real.sqrt R)) ∨
      y ∉ Icc c_y (c_y + 2 * (δ_box * Real.sqrt R))) → w (x, y) = 0)
    (hw_bd : ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun s ↦ w (s, y)) x| ≤ B_w / (2 * (δ_box * Real.sqrt R)) ^ j ∧
      |iteratedDeriv j (fun s ↦ w (x, s)) y| ≤ B_w / (2 * (δ_box * Real.sqrt R)) ^ j)
    (hU_big_ann : ∀ q ∈ Ioo (a - 2 * (2 * (δ_box * Real.sqrt R)))
        (a + 3 * (2 * (δ_box * Real.sqrt R))) ×ˢ
      Ioo (c_y - 2 * (2 * (δ_box * Real.sqrt R))) (c_y + 3 * (2 * (δ_box * Real.sqrt R))),
      R / 8 ≤ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ∧ ‖q.1 • ω₁ + q.2 • ω₂ + z₀‖ ^ 2 ≤ 8 * R)
    {A₁ B₁ A₂ B₂ : ℤ} (hA₁ : (A₁ : ℝ) ≤ a) (hB₁ : a + 2 * (δ_box * Real.sqrt R) ≤ (B₁ : ℝ))
    (hA₂ : (A₂ : ℝ) ≤ c_y) (hB₂ : c_y + 2 * (δ_box * Real.sqrt R) ≤ (B₂ : ℝ)) :
    let r : ℝ := 2 * (δ_box * Real.sqrt R)
    let u_t : ℝ := |t| ^ ((1 : ℝ) / 3)
    let g : ℝ × ℝ → ℝ := fun p ↦ -(t / (2 * π)) * Real.log (‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2)
    let F : ℤ × ℤ → ℂ := fun p ↦ (w (p.1, p.2) : ℂ) * cexp (2 * π * I * (g (p.1, p.2) : ℂ))
    ∑ h ∈ (Finset.Icc (-(2 * (H : ℤ))) (2 * (H : ℤ)) ×ˢ
        Finset.Icc (-(2 * (H : ℤ))) (2 * (H : ℤ))) \ {(0, 0)},
      ‖∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, F (p + h) * star (F p)‖ ≤
        C_bd * (8 * B_w ^ 2) * (96 * (H : ℝ) ^ 3 * r ^ 2 * u_t ^ 3 / (R * Real.sqrt R) +
          48 * (H : ℝ) ^ 2 * r + 24 * (H : ℝ) * (R * Real.sqrt R) / u_t ^ 3) := by
  intro r u_t g F
  let r₀ : ℝ := δ_box * Real.sqrt R
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hr₀_pos : 0 < r₀ := mul_pos hδ_pos hsqrtR_pos
  have hu_ge1 : 1 ≤ u_t := Real.one_le_rpow ht_ge1 (by norm_num)
  have hu_ne : u_t ≠ 0 := by positivity
  have hu_cube : u_t ^ 3 = |t| := by
    dsimp [u_t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]; norm_num
  have hr₀_ge1 : 1 ≤ r₀ := by
    have := (le_div_iff₀ (by positivity : 0 < u_t)).mp hR_large; nlinarith
  have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith
  have h2δ_le_half : 2 * δ_box ≤ 1 / 2 := hδ_cbox.trans (min_le_left _ _)
  have h2H_le_r : 2 * (H : ℝ) ≤ r := by
    have : r₀ / u_t ≤ r₀ := div_le_self hr₀_pos.le hu_ge1
    dsimp [r, r₀] at *; linarith
  let S_box := Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂
  let H_set := (Finset.Icc (-(2 * (H : ℤ))) (2 * (H : ℤ)) ×ˢ
    Finset.Icc (-(2 * (H : ℤ))) (2 * (H : ℤ))) \ {(0, 0)}
  have hoff_term : ∀ h ∈ H_set,
      let m : ℕ := max h.1.natAbs h.2.natAbs
      ‖∑ p ∈ S_box, F (p + h) * star (F p)‖ ≤
        C_bd * (8 * B_w ^ 2) * (r ^ 2 * (u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R)) +
          r + (R * Real.sqrt R) / (u_t ^ 3 * (m : ℝ))) := by
    intro h hh m
    have hh_mem : h ∈ Finset.Icc (-(2 * (H : ℤ))) (2 * (H : ℤ)) ×ˢ
        Finset.Icc (-(2 * (H : ℤ))) (2 * (H : ℤ)) := (Finset.mem_sdiff.mp hh).1
    have hh_ne : h ≠ (0, 0) := by
      simpa [Finset.mem_singleton] using (Finset.mem_sdiff.mp hh).2
    have hm_le : m ≤ 2 * H := by
      simp only [Finset.mem_product, Finset.mem_Icc] at hh_mem
      dsimp [m]; omega
    have hnorm_h : ‖((h.1 : ℝ), (h.2 : ℝ))‖ = (m : ℝ) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      dsimp [m]; rw [Nat.cast_max]
      congr 1 <;> rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hh_le_r : ‖((h.1 : ℝ), (h.2 : ℝ))‖ ≤ r := by
      rw [hnorm_h]; exact (Nat.cast_le.mpr hm_le).trans (by push_cast; exact h2H_le_r)
    have hh_lam : |t| * ‖((h.1 : ℝ), (h.2 : ℝ))‖ / (R * Real.sqrt R) ≤ 1 := by
      rw [hnorm_h, ← hu_cube]
      have hm_bd : (m : ℝ) ≤ 2 * r₀ / u_t := by
        have hm2H : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hm_le
        have h2H : 2 * (H : ℝ) ≤ 2 * r₀ / u_t := by
          dsimp [r₀, u_t]; linarith [hH_le, show 2 * (δ_box * Real.sqrt R / |t| ^ ((1 : ℝ) / 3)) =
            2 * (δ_box * Real.sqrt R) / |t| ^ ((1 : ℝ) / 3) by ring]
        linarith
      have hu_le_r₀ : u_t ≤ r₀ := by
        have := (le_div_iff₀ (by positivity : 0 < u_t)).mp hR_large; linarith
      have hu2_le : u_t ^ 2 ≤ δ_box ^ 2 * R := by
        have := pow_le_pow_left₀ (by positivity) hu_le_r₀ 2
        rwa [show r₀ ^ 2 =
          δ_box ^ 2 * R by dsimp [r₀]; rw [mul_pow, Real.sq_sqrt hR_pos.le]] at this
      calc u_t ^ 3 * (m : ℝ) / (R * Real.sqrt R)
          ≤ u_t ^ 3 * (2 * r₀ / u_t) / (R * Real.sqrt R) := by gcongr
        _ = 2 * δ_box * u_t ^ 2 / R := by
            dsimp [r₀]; field_simp [hsqrtR_pos.ne', hu_ne]
        _ ≤ 2 * δ_box * (δ_box ^ 2 * R) / R := by gcongr
        _ = 2 * δ_box ^ 3 := by field_simp [hR_pos.ne']
        _ ≤ 1 := by nlinarith [h2δ_le_half, sq_nonneg δ_box]
    have hh_vsmall :
        ‖((h.1 : ℝ) / Real.sqrt R) • ω₁ + ((h.2 : ℝ) / Real.sqrt R) • ω₂‖ ^ 2 ≤ 1 / 32 := by
      have hmax_eq : ‖((h.1 : ℝ), (h.2 : ℝ))‖ = max |(h.1 : ℝ)| |(h.2 : ℝ)| := by
        simp [Prod.norm_def, Real.norm_eq_abs]
      have h1_le : |(h.1 : ℝ)| ≤ r := (le_max_left _ _).trans (hmax_eq ▸ hh_le_r)
      have h2_le : |(h.2 : ℝ)| ≤ r := (le_max_right _ _).trans (hmax_eq ▸ hh_le_r)
      have hnorm1 : ‖((h.1 : ℝ) / Real.sqrt R) • ω₁ + ((h.2 : ℝ) / Real.sqrt R) • ω₂‖ ≤
          1 / 64 := by
        have hle : 2 * δ_box * (‖ω₁‖ + ‖ω₂‖) ≤ 1 / 64 := by
          have := mul_le_mul_of_nonneg_right hδ_norm (by positivity : 0 ≤ 2 * (‖ω₁‖ + ‖ω₂‖))
          have hle2 : 1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1)) * (2 * (‖ω₁‖ + ‖ω₂‖)) ≤ 1 / 64 := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [norm_nonneg ω₁, norm_nonneg ω₂]
          linarith
        calc _ ≤ ‖((h.1 : ℝ) / Real.sqrt R) • ω₁‖ + ‖((h.2 : ℝ) / Real.sqrt R) • ω₂‖ :=
              norm_add_le _ _
          _ = (|(h.1 : ℝ)| / Real.sqrt R) * ‖ω₁‖ + (|(h.2 : ℝ)| / Real.sqrt R) * ‖ω₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_div, abs_div, abs_of_pos hsqrtR_pos]
          _ ≤ (r / Real.sqrt R) * ‖ω₁‖ + (r / Real.sqrt R) * ‖ω₂‖ := by gcongr
          _ = 2 * δ_box * (‖ω₁‖ + ‖ω₂‖) := by
              dsimp [r, r₀]; field_simp [hsqrtR_pos.ne']
          _ ≤ 1 / 64 := hle
      calc _ ≤ (1 / 64 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
        _ ≤ 1 / 32 := by norm_num
    have hr_cbox : r ≤ min (1 / 2) ((Δ ^ 2 * κ / (1152 * π ^ 2)) / (2 * (M_log / (2 * π))) /
        (24 * (M_log / (2 * π)))) * Real.sqrt R := by
      dsimp [r]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hδ_cbox hsqrtR_pos.le
    have hsh := hsh_bd (by positivity : 0 < |t|) hR_pos hr_ge1 hBw hr_cbox hw_cd hw_supp hw_bd
      hU_big_ann hA₁ hB₁ hA₂ hB₂ hh_ne hh_le_r hh_lam hh_vsmall
    refine hsh.trans ?_
    rw [hnorm_h, ← hu_cube, one_div_div]
    have hm_leR : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hm_le
    gcongr
  let key : ℤ × ℤ → ℕ := fun h ↦ max h.1.natAbs h.2.natAbs
  have hmaps : ∀ h ∈ H_set, key h ∈ Finset.Icc 1 (2 * H) := fun h hh ↦ by
    have hh_mem := (Finset.mem_sdiff.mp hh).1
    have hh_ne : h ≠ (0, 0) := by
      simpa [Finset.mem_singleton] using (Finset.mem_sdiff.mp hh).2
    simp only [Finset.mem_product, Finset.mem_Icc] at hh_mem
    refine Finset.mem_Icc.mpr ⟨?_, by dsimp [key]; omega⟩
    by_contra h0
    exact hh_ne (Prod.ext (Int.natAbs_eq_zero.mp (by dsimp [key] at h0; omega))
      (Int.natAbs_eq_zero.mp (by dsimp [key] at h0; omega)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ m ∈ Finset.Icc 1 (2 * H),
      ∑ h ∈ H_set with key h = m, ‖∑ p ∈ S_box, F (p + h) * star (F p)‖ ≤
        C_bd * (8 * B_w ^ 2) *
          (24 * (H : ℝ) * r ^ 2 * u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R) +
            24 * (H : ℝ) * r + 12 * (R * Real.sqrt R) / u_t ^ 3) := fun m hm ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ 2 * H := (Finset.mem_Icc.mp hm).2
    have hsub : (H_set.filter fun h ↦ key h = m) ⊆
        (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
          fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m := fun h hh ↦ by
      rw [Finset.mem_filter] at hh ⊢
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [key] at hh; omega,
        by dsimp [key] at hh; omega⟩, Finset.mem_Icc.mpr ⟨by dsimp [key] at hh; omega,
        by dsimp [key] at hh; omega⟩⟩, hh.2⟩
    have hcard_fib : ((H_set.filter fun h ↦ key h = m).card : ℝ) ≤ 12 * (m : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_max_abs_eq_le m hm1)
    have hterm_m : ∀ h ∈ H_set.filter (fun h ↦ key h = m),
        ‖∑ p ∈ S_box, F (p + h) * star (F p)‖ ≤
          C_bd * (8 * B_w ^ 2) * (r ^ 2 * (u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R)) +
            r + (R * Real.sqrt R) / (u_t ^ 3 * (m : ℝ))) := fun h hh ↦ by
      have hh' := (Finset.mem_filter.mp hh).1
      have hk := (Finset.mem_filter.mp hh).2
      simpa [key, hk] using hoff_term h hh'
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm_leR : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hm2
    calc ∑ h ∈ H_set.filter (fun h ↦ key h = m), ‖∑ p ∈ S_box, F (p + h) * star (F p)‖
        ≤ ∑ _h ∈ H_set.filter (fun h ↦ key h = m), C_bd * (8 * B_w ^ 2) *
            (r ^ 2 * (u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R)) +
              r + (R * Real.sqrt R) / (u_t ^ 3 * (m : ℝ))) := Finset.sum_le_sum hterm_m
      _ = ((H_set.filter fun h ↦ key h = m).card : ℝ) * (C_bd * (8 * B_w ^ 2) *
            (r ^ 2 * (u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R)) +
              r + (R * Real.sqrt R) / (u_t ^ 3 * (m : ℝ)))) := by simp [nsmul_eq_mul]
      _ ≤ (12 * (m : ℝ)) * (C_bd * (8 * B_w ^ 2) *
            (r ^ 2 * (u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R)) +
              r + (R * Real.sqrt R) / (u_t ^ 3 * (m : ℝ)))) := by gcongr
      _ = C_bd * (8 * B_w ^ 2) *
            (12 * (m : ℝ) * r ^ 2 * u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R) +
              12 * (m : ℝ) * r + 12 * (R * Real.sqrt R) / u_t ^ 3) := by
            field_simp [hm_pos.ne', hsqrtR_pos.ne', hR_pos.ne', hu_ne]
      _ ≤ C_bd * (8 * B_w ^ 2) *
            (12 * (2 * (H : ℝ)) * r ^ 2 * u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R) +
              12 * (2 * (H : ℝ)) * r + 12 * (R * Real.sqrt R) / u_t ^ 3) := by gcongr
      _ = _ := by ring
  calc ∑ m ∈ Finset.Icc 1 (2 * H), ∑ h ∈ H_set with key h = m,
          ‖∑ p ∈ S_box, F (p + h) * star (F p)‖
      ≤ ∑ _m ∈ Finset.Icc 1 (2 * H), C_bd * (8 * B_w ^ 2) *
          (24 * (H : ℝ) * r ^ 2 * u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R) +
            24 * (H : ℝ) * r + 12 * (R * Real.sqrt R) / u_t ^ 3) := Finset.sum_le_sum hfib
    _ = (2 * (H : ℝ)) * (C_bd * (8 * B_w ^ 2) *
          (24 * (H : ℝ) * r ^ 2 * u_t ^ 3 * (2 * (H : ℝ)) / (R * Real.sqrt R) +
            24 * (H : ℝ) * r + 12 * (R * Real.sqrt R) / u_t ^ 3)) := by
          rw [Finset.sum_const, Nat.card_Icc, show 2 * H + 1 - 1 = 2 * H by omega, nsmul_eq_mul]
          push_cast; rfl
    _ = _ := by ring

private lemma box_weyl_combine_sq {S_norm L r r₀ u_t R δ_box B_w C_bd K_sq : ℝ} {H : ℕ}
    (hCbd : 0 < C_bd) (hR_pos : 0 < R) (hδ_pos : 0 < δ_box) (h2δ : 2 * δ_box ≤ 1 / 2)
    (hu_ge1 : 1 ≤ u_t) (hr₀_eq : r₀ = δ_box * Real.sqrt R) (hr_eq : r = 2 * r₀)
    (hH1 : 1 ≤ H) (hH_le : (H : ℝ) ≤ r₀ / u_t) (hH_lo : r₀ / (2 * u_t) ≤ (H : ℝ))
    (hL_le : L ≤ 2 * r) (hL_nn : 0 ≤ L) (hBw : 0 ≤ B_w)
    (hK1 : 36 + 8 * C_bd * 1536 * δ_box ^ 5 ≤ K_sq)
    (hK2 : 8 * C_bd * 384 * δ_box ^ 3 ≤ K_sq)
    (hK3 : 8 * C_bd * 192 * δ_box ≤ K_sq) (hK_pos : 0 < K_sq)
    (hfw_comb : S_norm ^ 2 ≤ 9 * (L ^ 2 / (H : ℝ) ^ 2) *
      (9 * r ^ 2 * B_w ^ 2 + C_bd * (8 * B_w ^ 2) *
        (96 * (H : ℝ) ^ 3 * r ^ 2 * u_t ^ 3 / (R * Real.sqrt R) +
          48 * (H : ℝ) ^ 2 * r + 24 * (H : ℝ) * (R * Real.sqrt R) / u_t ^ 3)))
    (hS_nn : 0 ≤ S_norm) :
    S_norm ≤ 6 * Real.sqrt K_sq * B_w *
      (Real.sqrt R * u_t + R ^ ((3 : ℝ) / 4) + R / u_t) := by
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hu_ne : u_t ≠ 0 := by positivity
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; positivity
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_div_H : r / (H : ℝ) ≤ 4 * u_t := by
    rw [div_le_iff₀ hH_pos]
    calc r = 4 * u_t * (r₀ / (2 * u_t)) := by rw [hr_eq]; field_simp [hu_ne]; ring
      _ ≤ 4 * u_t * (H : ℝ) := by gcongr
  have h1 : 9 * (L ^ 2 / (H : ℝ) ^ 2) ≤ 36 * (r ^ 2 / (H : ℝ) ^ 2) := by
    calc 9 * (L ^ 2 / (H : ℝ) ^ 2) ≤ 9 * ((2 * r) ^ 2 / (H : ℝ) ^ 2) := by gcongr
      _ = 36 * (r ^ 2 / (H : ℝ) ^ 2) := by ring
  have ht1 : 36 * (r ^ 2 / (H : ℝ) ^ 2) * (9 * r ^ 2 * B_w ^ 2) ≤
      36 * B_w ^ 2 * (36 * (R * u_t ^ 2)) := by
    have h576 : 576 * δ_box ^ 2 ≤ 36 := by nlinarith
    calc 36 * (r ^ 2 / (H : ℝ) ^ 2) * (9 * r ^ 2 * B_w ^ 2)
        = 36 * B_w ^ 2 * (9 * (r / (H : ℝ)) ^ 2 * r ^ 2) := by ring
      _ ≤ 36 * B_w ^ 2 * (9 * (4 * u_t) ^ 2 * r ^ 2) := by gcongr
      _ = 36 * B_w ^ 2 * (576 * δ_box ^ 2 * (R * u_t ^ 2)) := by
          rw [hr_eq, hr₀_eq, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hR_pos.le]; ring
      _ ≤ 36 * B_w ^ 2 * (36 * (R * u_t ^ 2)) := by gcongr
  have ht2 : 36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) *
        (96 * (H : ℝ) ^ 3 * r ^ 2 * u_t ^ 3 / (R * Real.sqrt R))) ≤
      36 * B_w ^ 2 * ((8 * C_bd * 1536 * δ_box ^ 5) * (R * u_t ^ 2)) := by
    calc 36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) *
          (96 * (H : ℝ) ^ 3 * r ^ 2 * u_t ^ 3 / (R * Real.sqrt R)))
        = 36 * B_w ^ 2 * (8 * C_bd) *
            (96 * (H : ℝ) * r ^ 4 * u_t ^ 3 / (R * Real.sqrt R)) := by
            field_simp [hH_pos.ne']
      _ ≤ 36 * B_w ^ 2 * (8 * C_bd) *
            (96 * (r₀ / u_t) * r ^ 4 * u_t ^ 3 / (R * Real.sqrt R)) := by gcongr
      _ = 36 * B_w ^ 2 * ((8 * C_bd * 1536 * δ_box ^ 5) * (R * u_t ^ 2)) := by
            rw [hr_eq, hr₀_eq, mul_pow, mul_pow, show (Real.sqrt R) ^ 4 = R ^ 2 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hR_pos.le]]
            field_simp [hsqrtR_pos.ne', hR_pos.ne', hu_ne]; ring
  have ht3 : 36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) * (48 * (H : ℝ) ^ 2 * r)) ≤
      36 * B_w ^ 2 * ((8 * C_bd * 384 * δ_box ^ 3) * (R * Real.sqrt R)) := by
    refine le_of_eq ?_
    calc 36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) * (48 * (H : ℝ) ^ 2 * r))
        = 36 * B_w ^ 2 * (8 * C_bd) * (48 * r ^ 3) := by field_simp [hH_pos.ne']
      _ = 36 * B_w ^ 2 * ((8 * C_bd * 384 * δ_box ^ 3) * (R * Real.sqrt R)) := by
            rw [hr_eq, hr₀_eq, mul_pow, mul_pow, show (Real.sqrt R) ^ 3 = R * Real.sqrt R by
              rw [pow_succ, Real.sq_sqrt hR_pos.le]]; ring
  have ht4 : 36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) *
        (24 * (H : ℝ) * (R * Real.sqrt R) / u_t ^ 3)) ≤
      36 * B_w ^ 2 * ((8 * C_bd * 192 * δ_box) * (R ^ 2 / u_t ^ 2)) := by
    calc 36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) *
          (24 * (H : ℝ) * (R * Real.sqrt R) / u_t ^ 3))
        = 36 * B_w ^ 2 * (8 * C_bd) *
            (24 * r * (r / (H : ℝ)) * (R * Real.sqrt R) / u_t ^ 3) := by
            field_simp [hH_pos.ne']
      _ ≤ 36 * B_w ^ 2 * (8 * C_bd) *
            (24 * r * (4 * u_t) * (R * Real.sqrt R) / u_t ^ 3) := by gcongr
      _ = 36 * B_w ^ 2 * ((8 * C_bd * 192 * δ_box) * (R ^ 2 / u_t ^ 2)) := by
            rw [hr_eq, hr₀_eq]; field_simp [hu_ne]; rw [Real.sq_sqrt hR_pos.le]; ring
  have hr34 : R * Real.sqrt R = (R ^ ((3 : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_natCast (R ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hR_pos.le,
      show (3 : ℝ) / 4 * ((2 : ℕ) : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hRu : R * u_t ^ 2 = (Real.sqrt R * u_t) ^ 2 := by rw [mul_pow, Real.sq_sqrt hR_pos.le]
  have hsq_sum : (Real.sqrt R * u_t) ^ 2 + (R ^ ((3 : ℝ) / 4)) ^ 2 + (R / u_t) ^ 2 ≤
      (Real.sqrt R * u_t + R ^ ((3 : ℝ) / 4) + R / u_t) ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg R) (by positivity : 0 ≤ u_t),
      Real.rpow_nonneg hR_pos.le ((3 : ℝ) / 4), div_nonneg hR_pos.le (by positivity : 0 ≤ u_t)]
  have hsum_sq : S_norm ^ 2 ≤
      (6 * Real.sqrt K_sq * B_w * (Real.sqrt R * u_t + R ^ ((3 : ℝ) / 4) + R / u_t)) ^ 2 := by
    refine hfw_comb.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_)
    calc 36 * (r ^ 2 / (H : ℝ) ^ 2) * (9 * r ^ 2 * B_w ^ 2 +
          C_bd * (8 * B_w ^ 2) * (96 * (H : ℝ) ^ 3 * r ^ 2 * u_t ^ 3 / (R * Real.sqrt R) +
            48 * (H : ℝ) ^ 2 * r + 24 * (H : ℝ) * (R * Real.sqrt R) / u_t ^ 3))
        = 36 * (r ^ 2 / (H : ℝ) ^ 2) * (9 * r ^ 2 * B_w ^ 2) +
            36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) *
              (96 * (H : ℝ) ^ 3 * r ^ 2 * u_t ^ 3 / (R * Real.sqrt R))) +
            36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) * (48 * (H : ℝ) ^ 2 * r)) +
            36 * (r ^ 2 / (H : ℝ) ^ 2) * (C_bd * (8 * B_w ^ 2) *
              (24 * (H : ℝ) * (R * Real.sqrt R) / u_t ^ 3)) := by ring
      _ ≤ 36 * B_w ^ 2 * (36 * (R * u_t ^ 2)) +
            36 * B_w ^ 2 * ((8 * C_bd * 1536 * δ_box ^ 5) * (R * u_t ^ 2)) +
            36 * B_w ^ 2 * ((8 * C_bd * 384 * δ_box ^ 3) * (R * Real.sqrt R)) +
            36 * B_w ^ 2 * ((8 * C_bd * 192 * δ_box) * (R ^ 2 / u_t ^ 2)) := by
              linarith [ht1, ht2, ht3, ht4]
      _ = 36 * B_w ^ 2 * ((36 + 8 * C_bd * 1536 * δ_box ^ 5) * (Real.sqrt R * u_t) ^ 2 +
            (8 * C_bd * 384 * δ_box ^ 3) * (R ^ ((3 : ℝ) / 4)) ^ 2 +
            (8 * C_bd * 192 * δ_box) * (R / u_t) ^ 2) := by rw [← hRu, ← hr34]; ring
      _ ≤ 36 * B_w ^ 2 * (K_sq * ((Real.sqrt R * u_t) ^ 2 + (R ^ ((3 : ℝ) / 4)) ^ 2 +
            (R / u_t) ^ 2)) := by
            gcongr
            rw [mul_add, mul_add]
            gcongr
      _ ≤ 36 * B_w ^ 2 * (K_sq * (Real.sqrt R * u_t + R ^ ((3 : ℝ) / 4) + R / u_t) ^ 2) := by
            gcongr
      _ = (6 * Real.sqrt K_sq * B_w * (Real.sqrt R * u_t + R ^ ((3 : ℝ) / 4) + R / u_t)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK_pos.le]; ring
  have hrhs_nn : 0 ≤ 6 * Real.sqrt K_sq * B_w *
      (Real.sqrt R * u_t + R ^ ((3 : ℝ) / 4) + R / u_t) := by
    have : 0 ≤ R ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hR_pos.le _
    positivity
  rw [← Real.sqrt_sq hS_nn, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsum_sq

private lemma box_expSum_sq_le {ω₁ ω₂ z₀ : ℂ} {A B C_q Δ κ M_log δ_box : ℝ}
    {p_c : ℝ × ℝ} (hκ : 0 < κ) (hΔ_ne : Δ ≠ 0) (hM_log : 0 < M_log)
    (hQ₀_eq : ∀ u : ℝ × ℝ, ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 =
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2)
    (hlb : ∀ x y : ℝ, κ * (x ^ 2 + y ^ 2) ≤ ‖x • ω₁ + y • ω₂‖ ^ 2)
    (hQ_trans : ∀ p : ℝ × ℝ, ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 =
      A * (p - p_c).1 ^ 2 + 2 * B * (p - p_c).1 * (p - p_c).2 + C_q * (p - p_c).2 ^ 2)
    (hΔ_def : Δ = ω₁.re * ω₂.im - ω₁.im * ω₂.re)
    (hlog_bd : ∀ j, 3 ≤ j → j ≤ 6 → ∀ u : ℝ × ℝ,
      1 / 8 ≤ A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 →
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 ≤ 8 →
      ‖iteratedFDeriv ℝ j (fun v ↦ Real.log (A * v.1 ^ 2 + 2 * B * v.1 * v.2 + C_q * v.2 ^ 2))
        u‖ ≤ M_log)
    (hδ_pos : 0 < δ_box)
    (hδ_norm : δ_box ≤ 1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1)))
    (hδ_cbox : 2 * δ_box ≤ min (1 / 2) ((Δ ^ 2 * κ / (1152 * π ^ 2)) / (2 * (M_log / (2 * π))) /
      (24 * (M_log / (2 * π))))) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (u₀ v₀ : ℝ) {φ : ℝ → ℝ} {M_φ : ℝ}, 0 ≤ M_φ → ContDiff ℝ 4 φ →
        (∀ u : ℝ, u ≤ 1 / 2 ∨ 2 ≤ u → φ u = 0) →
        (∀ j ≤ 4, ∀ u : ℝ, |iteratedDeriv j φ u| ≤ M_φ) →
        ∀ {t R : ℝ}, 1 ≤ |t| → 0 < R → 1 ≤ δ_box * Real.sqrt R / |t| ^ ((1 : ℝ) / 3) →
        ∀ M₁ M₂ N₁ N₂ : ℤ,
          (∀ m n : ℤ, ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 ≤ 2 * R →
            m ∈ Finset.Icc M₁ M₂ ∧ n ∈ Finset.Icc N₁ N₂) →
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
                smoothBump ((m : ℝ) / (δ_box * Real.sqrt R) - u₀) *
                smoothBump ((n : ℝ) / (δ_box * Real.sqrt R) - v₀) : ℂ) *
                cexp (-I * (t : ℂ) *
                  (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤
            C_box * M_φ *
              (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) + R ^ ((3 : ℝ) / 4) +
                R / |t| ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C_bd, hCbd_pos, hsh_bd⟩ := norm_binaryQuadForm_smooth_shift_le hκ hΔ_ne hM_log
    hQ₀_eq hlb hQ_trans hΔ_def hlog_bd
  let D₁ : ℝ := 2 * (|A| + |B| + |C_q|) * Real.sqrt (2 / κ)
  let D₂ : ℝ := 2 * (|A| + |C_q|)
  let C_φ : ℝ := 1 + D₁ + D₁ ^ 2 + D₂ + D₁ ^ 3 + 3 * D₁ * D₂
  let B_coef : ℝ := 8 * C_φ * 241920
  let K_sq : ℝ := max (36 + 8 * C_bd * 1536 * δ_box ^ 5)
    (max (8 * C_bd * 384 * δ_box ^ 3) (8 * C_bd * 192 * δ_box))
  have hK_pos : 0 < K_sq := by positivity
  refine ⟨6 * Real.sqrt K_sq * B_coef, by positivity,
    fun u₀ v₀ φ M_φ hM hφ hsupp hφ_bd t R ht_ge1 hR_pos hR_large M₁ M₂ N₁ N₂ hcover ↦ ?_⟩
  let r₀ : ℝ := δ_box * Real.sqrt R
  let w : ℝ × ℝ → ℝ := fun p ↦ φ (‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 / R) *
    smoothBump (p.1 / r₀ - u₀) * smoothBump (p.2 / r₀ - v₀)
  let Q : ℝ × ℝ → ℝ := fun p ↦ ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2
  let a : ℝ := (u₀ - 1) * r₀; let c_y : ℝ := (v₀ - 1) * r₀; let r : ℝ := 2 * r₀
  let u_t : ℝ := |t| ^ ((1 : ℝ) / 3)
  have hu_ge1 : 1 ≤ u_t := Real.one_le_rpow ht_ge1 (by norm_num)
  have hu_ne : u_t ≠ 0 := by positivity
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  have hr₀_pos : 0 < r₀ := mul_pos hδ_pos hsqrtR_pos
  have hr₀_ge1 : 1 ≤ r₀ := by
    have := (le_div_iff₀ (by positivity : 0 < u_t)).mp hR_large; nlinarith
  have hr_ge2 : 2 ≤ r := by dsimp [r]; linarith
  have h2δ_le_half : 2 * δ_box ≤ 1 / 2 := hδ_cbox.trans (min_le_left _ _)
  by_cases hact : ∃ p_star ∈ Icc a (a + r) ×ˢ Icc c_y (c_y + r), R / 2 < Q p_star ∧ Q p_star < 2 * R
  · rcases hact with ⟨p_star, hp_box, hp_lo, hp_hi⟩
    have hp_box' : p_star ∈ Icc a (a + 2 * (δ_box * Real.sqrt R)) ×ˢ
        Icc c_y (c_y + 2 * (δ_box * Real.sqrt R)) := by simpa [a, c_y, r, r₀] using hp_box
    have hU_big_ann := annulus_of_active_box hR_pos hδ_norm hp_box' hp_lo hp_hi
    let B_w : ℝ := B_coef * M_φ
    obtain ⟨hw_cd, hw_supp, hw_bd⟩ := box_weight_deriv_bounds (u₀ := u₀) (v₀ := v₀) hκ hQ₀_eq hlb
      hQ_trans hR_pos hδ_pos h2δ_le_half hM hφ hsupp hφ_bd
    let H : ℕ := Nat.floor (r₀ / u_t)
    have hH1 : 1 ≤ H := Nat.succ_le_of_lt (Nat.floor_pos.mpr hR_large)
    have hH_le : (H : ℝ) ≤ r₀ / u_t := Nat.floor_le (by positivity)
    have h2H_le_r : 2 * (H : ℝ) ≤ r := by
      have : r₀ / u_t ≤ r₀ := div_le_self hr₀_pos.le hu_ge1
      dsimp [r]; linarith
    have hH_lo : r₀ / (2 * u_t) ≤ (H : ℝ) := by
      have hdiv2 : r₀ / (2 * u_t) = (r₀ / u_t) / 2 := by ring
      by_cases h2 : r₀ / u_t < 2
      · have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
        linarith
      · have hlt := Nat.lt_floor_add_one (r₀ / u_t)
        linarith [not_lt.mp h2]
    let A₁ : ℤ := ⌊a⌋; let B₁ : ℤ := ⌈a + r⌉
    let A₂ : ℤ := ⌊c_y⌋; let B₂ : ℤ := ⌈c_y + r⌉
    let L : ℝ := r + 2
    have hA₁ : (A₁ : ℝ) ≤ a := Int.floor_le a
    have hB₁ : a + r ≤ (B₁ : ℝ) := Int.le_ceil (a + r)
    have hA₂ : (A₂ : ℝ) ≤ c_y := Int.floor_le c_y
    have hB₂ : c_y + r ≤ (B₂ : ℝ) := Int.le_ceil (c_y + r)
    have hAB₁ : A₁ ≤ B₁ := by exact_mod_cast (by linarith [hA₁, hB₁, hr_ge2] : (A₁ : ℝ) ≤ B₁)
    have hAB₂ : A₂ ≤ B₂ := by exact_mod_cast (by linarith [hA₂, hB₂, hr_ge2] : (A₂ : ℝ) ≤ B₂)
    have hL₁ : (B₁ - A₁ : ℝ) ≤ L := by
      dsimp [L]; linarith [Int.ceil_lt_add_one (a + r), Int.lt_floor_add_one a]
    have hL₂ : (B₂ - A₂ : ℝ) ≤ L := by
      dsimp [L]; linarith [Int.ceil_lt_add_one (c_y + r), Int.lt_floor_add_one c_y]
    have hKL : (H : ℝ) ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) H]
    let g : ℝ × ℝ → ℝ := fun p ↦ -(t / (2 * π)) * Real.log (Q p)
    let F : ℤ × ℤ → ℂ := fun p ↦ (w (p.1, p.2) : ℂ) * cexp (2 * π * I * (g (p.1, p.2) : ℂ))
    let S_box := Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂
    have hF_eq : ∀ p : ℤ × ℤ, F p = (w (p.1, p.2) : ℂ) *
        cexp (-I * (t : ℂ) * (Real.log (Q (p.1, p.2)) : ℂ)) := fun p ↦ by
      dsimp [F, g]; congr 1; congr 1; push_cast; field_simp [Real.pi_ne_zero]
    have hF_supp : ∀ p : ℤ × ℤ, p ∉ S_box → F p = 0 := fun p hp ↦ by
      have hw0 : w (p.1, p.2) = 0 := by
        apply hw_supp p.1 p.2
        by_contra hmem; push Not at hmem
        exact hp (Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith [hmem.1.1]),
            Int.le_ceil_iff.mpr (by linarith [hmem.1.2])⟩,
           Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith [hmem.2.1]),
            Int.le_ceil_iff.mpr (by linarith [hmem.2.2])⟩⟩)
      simp [F, hw0]
    have hsum_box_eq :
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
              smoothBump ((m : ℝ) / (δ_box * Real.sqrt R) - u₀) *
              smoothBump ((n : ℝ) / (δ_box * Real.sqrt R) - v₀) : ℂ) *
              cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ)) =
          ∑ p ∈ S_box, F p := by
      rw [← Finset.sum_product']
      have hsub1 : (Finset.Icc M₁ M₂ ×ˢ Finset.Icc N₁ N₂).filter (fun p ↦ F p ≠ 0) =
          S_box.filter (fun p ↦ F p ≠ 0) := by
        ext p; simp only [Finset.mem_filter]
        refine ⟨fun ⟨_, hp⟩ ↦ ⟨not_not.mp (not_imp_not.mpr (hF_supp p) hp), hp⟩,
          fun ⟨_, hp⟩ ↦ ⟨?_, hp⟩⟩
        by_contra hmn
        apply hp; rw [hF_eq]
        have hQgt : 2 * R < Q (p.1, p.2) := by
          by_contra hle; exact hmn (Finset.mem_product.mpr (hcover p.1 p.2 (not_lt.mp hle)))
        have h2 : 2 ≤ Q (p.1, p.2) / R := (le_div_iff₀ hR_pos).mpr hQgt.le
        have hφ0' : φ (Q (p.1, p.2) / R) = 0 := hsupp _ (Or.inr h2)
        have hw0' : w (p.1, p.2) = 0 := by
          change φ (Q (p.1, p.2) / R) * _ * _ = 0; rw [hφ0', zero_mul, zero_mul]
        rw [hw0', Complex.ofReal_zero, zero_mul]
      calc _ = ∑ p ∈ Finset.Icc M₁ M₂ ×ˢ Finset.Icc N₁ N₂, F p :=
              Finset.sum_congr rfl fun p _ ↦ by
                rw [hF_eq p]; dsimp [w, Q, r₀]; push_cast; rfl
        _ = ∑ p ∈ (Finset.Icc M₁ M₂ ×ˢ Finset.Icc N₁ N₂).filter (fun p ↦ F p ≠ 0), F p :=
              (Finset.sum_filter_of_ne fun _ _ h ↦ h).symm
        _ = ∑ p ∈ S_box.filter (fun p ↦ F p ≠ 0), F p := by rw [hsub1]
        _ = ∑ p ∈ S_box, F p := Finset.sum_filter_of_ne fun _ _ h ↦ h
    have hfw := norm_sum_sq_le_fejer_weyl_twoDim hAB₁ hAB₂ hH1 hL₁ hL₂ hKL F hF_supp
    have hdiag_bd : ∑ p ∈ S_box, ‖F p‖ ^ 2 ≤ 9 * r ^ 2 * B_w ^ 2 := by
      have hterm : ∀ p : ℤ × ℤ, ‖F p‖ ^ 2 ≤ B_w ^ 2 := fun p ↦ by
        have hFp : ‖F p‖ = |w (p.1, p.2)| := by
          have hexp : ‖cexp (2 * π * I * (g (p.1, p.2) : ℂ))‖ = 1 := by
            rw [show (2 : ℂ) * π * I * (g (p.1, p.2) : ℂ) =
              ((2 * π * g (p.1, p.2) : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one]
        rw [hFp]
        have h0 := (hw_bd 0 (by omega) p.1 p.2).1
        rw [iteratedDeriv_zero, pow_zero, div_one] at h0
        exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hcardS : (S_box.card : ℝ) ≤ 9 * r ^ 2 := by
        have hc₁ : ((Finset.Icc A₁ B₁).card : ℝ) ≤ 3 * r := by
          rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; linarith
        have hc₂ : ((Finset.Icc A₂ B₂).card : ℝ) ≤ 3 * r := by
          rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; linarith
        calc (S_box.card : ℝ) = ((Finset.Icc A₁ B₁).card : ℝ) * ((Finset.Icc A₂ B₂).card : ℝ) := by
              rw [Finset.card_product, Nat.cast_mul]
          _ ≤ (3 * r) * (3 * r) := by gcongr
          _ = 9 * r ^ 2 := by ring
      calc ∑ p ∈ S_box, ‖F p‖ ^ 2 ≤ ∑ _p ∈ S_box, B_w ^ 2 := Finset.sum_le_sum fun p _ ↦ hterm p
        _ = (S_box.card : ℝ) * B_w ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ (9 * r ^ 2) * B_w ^ 2 := by gcongr
        _ = 9 * r ^ 2 * B_w ^ 2 := by ring
    have hoff_bd := box_weyl_offdiag_sum_le hsh_bd hCbd_pos
      ht_ge1 hR_pos hδ_pos hδ_norm hδ_cbox hR_large hH1 hH_le (by positivity : 0 ≤ B_w) hw_cd
      hw_supp hw_bd hU_big_ann hA₁ hB₁ hA₂ hB₂
    have hfw_comb : ‖∑ p ∈ S_box, F p‖ ^ 2 ≤ 9 * (L ^ 2 / (H : ℝ) ^ 2) *
        (9 * r ^ 2 * B_w ^ 2 + C_bd * (8 * B_w ^ 2) *
          (96 * (H : ℝ) ^ 3 * r ^ 2 * u_t ^ 3 / (R * Real.sqrt R) +
            48 * (H : ℝ) ^ 2 * r + 24 * (H : ℝ) * (R * Real.sqrt R) / u_t ^ 3)) :=
      hfw.trans (mul_le_mul_of_nonneg_left (add_le_add hdiag_bd hoff_bd) (by positivity))
    rw [hsum_box_eq]
    have hcomb := box_weyl_combine_sq hCbd_pos hR_pos hδ_pos h2δ_le_half hu_ge1 rfl rfl hH1 hH_le
      hH_lo (by dsimp [L]; linarith) (by dsimp [L]; positivity) (by positivity : 0 ≤ B_w)
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hK_pos hfw_comb (norm_nonneg _)
    exact hcomb.trans_eq (by dsimp [B_w, u_t]; ring)
  · push Not at hact
    have hzero : ∀ m n : ℤ,
        (φ (Q (m, n) / R) : ℂ) * (smoothBump ((m : ℝ) / r₀ - u₀) : ℂ) *
          (smoothBump ((n : ℝ) / r₀ - v₀) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ)) = 0 := fun m n ↦ by
      by_cases hm : (m : ℝ) ∈ Icc a (a + r) ∧ (n : ℝ) ∈ Icc c_y (c_y + r)
      · have hQ := hact (m, n) (Set.mk_mem_prod hm.1 hm.2)
        have hdisj : Q (m, n) / R ≤ 1 / 2 ∨ 2 ≤ Q (m, n) / R := by
          by_cases hlt : Q (m, n) ≤ R / 2
          · left; exact (div_le_iff₀ hR_pos).mpr (by linarith)
          · right; exact (le_div_iff₀ hR_pos).mpr (hQ (not_le.mp hlt))
        rw [hsupp _ hdisj, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
      · rcases not_and_or.mp hm with hmx | hny
        · have hz : smoothBump ((m : ℝ) / r₀ - u₀) = 0 := by
            rcases not_and_or.mp (mt mem_Icc.mpr hmx) with h1 | h2
            · exact smoothBump_eq_zero_of_le (by
                rw [sub_le_iff_le_add, div_le_iff₀ hr₀_pos]; linarith [not_le.mp h1])
            · exact smoothBump_eq_zero_of_ge (by
                rw [le_sub_iff_add_le, le_div_iff₀ hr₀_pos]; linarith [not_le.mp h2])
          rw [hz, Complex.ofReal_zero, mul_zero, zero_mul, zero_mul]
        · have hz : smoothBump ((n : ℝ) / r₀ - v₀) = 0 := by
            rcases not_and_or.mp (mt mem_Icc.mpr hny) with h1 | h2
            · exact smoothBump_eq_zero_of_le (by
                rw [sub_le_iff_le_add, div_le_iff₀ hr₀_pos]; linarith [not_le.mp h1])
            · exact smoothBump_eq_zero_of_ge (by
                rw [le_sub_iff_add_le, le_div_iff₀ hr₀_pos]; linarith [not_le.mp h2])
          rw [hz, Complex.ofReal_zero, mul_zero, zero_mul]
    have hsum0 : ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        (φ (Q (m, n) / R) : ℂ) * (smoothBump ((m : ℝ) / r₀ - u₀) : ℂ) *
          (smoothBump ((n : ℝ) / r₀ - v₀) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (Q (m, n)) : ℂ)) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ hzero m n
    have hgoal_eq : ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
          smoothBump ((m : ℝ) / r₀ - u₀) * smoothBump ((n : ℝ) / r₀ - v₀) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ)) = 0 := by
      simpa only [Complex.ofReal_mul] using hsum0
    change ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
          smoothBump ((m : ℝ) / r₀ - u₀) * smoothBump ((n : ℝ) / r₀ - v₀) : ℂ) *
          cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤ _
    rw [hgoal_eq, norm_zero]
    have : 0 ≤ R ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hR_pos.le _
    positivity

/-- Smoothed 2D Weyl-differencing bound for binary quadratic forms (Titchmarsh 1934, Min 1949,
Graham–Kolesnik 1991 Ch. 6). For linearly independent `ω₁, ω₂ : ℂ` over `ℝ` and `z₀ : ℂ`, any
`C⁴` radial weight `φ` supported in `[1/2, 2]` with derivatives up to order `4` bounded by `M_φ`
satisfies `‖∑ m, ∑ n, φ(‖m ω₁ + n ω₂ + z₀‖² / R) exp(-it log ‖...‖²)‖ ≤
  C₀ M_φ (R^{1/2} |t|^{1/3} + R^{3/4} + R / |t|^{1/3})`. -/
theorem norm_binaryQuadForm_smooth_log_expSum_le {ω₁ ω₂ z₀ : ℂ}
    (hlin : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ C₀ T₀ : ℝ, 0 < C₀ ∧ 1 ≤ T₀ ∧
      ∀ (φ : ℝ → ℝ) (M_φ : ℝ), 0 ≤ M_φ → ContDiff ℝ 4 φ →
        (∀ u : ℝ, u ≤ 1 / 2 ∨ 2 ≤ u → φ u = 0) →
        (∀ j ≤ 4, ∀ u : ℝ, |iteratedDeriv j φ u| ≤ M_φ) →
        ∀ (t R : ℝ), T₀ ≤ |t| → 1 ≤ R →
        ∀ M₁ M₂ N₁ N₂ : ℤ,
          (∀ m n : ℤ, ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 ≤ 2 * R →
            m ∈ Finset.Icc M₁ M₂ ∧ n ∈ Finset.Icc N₁ N₂) →
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) *
                cexp (-I * (t : ℂ) *
                  (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤
            C₀ * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) + R ^ ((3 : ℝ) / 4) +
              R / |t| ^ ((1 : ℝ) / 3)) := by
  let Δ : ℝ := ω₁.re * ω₂.im - ω₁.im * ω₂.re
  have hΔ : Δ ≠ 0 := det_ne_zero_of_linearIndependent hlin
  obtain ⟨κ, hκ, hlb⟩ := exists_lower_bound_binaryQuadForm_linear hlin
  let A : ℝ := ‖ω₁‖ ^ 2
  let B : ℝ := ω₁.re * ω₂.re + ω₁.im * ω₂.im
  let C_q : ℝ := ‖ω₂‖ ^ 2
  have hQ₀_eq : ∀ u : ℝ × ℝ, ‖u.1 • ω₁ + u.2 • ω₂‖ ^ 2 =
      A * u.1 ^ 2 + 2 * B * u.1 * u.2 + C_q * u.2 ^ 2 := fun u ↦ by
    dsimp [A, B, C_q]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  let p_c : ℝ × ℝ := (-(z₀.re * ω₂.im - z₀.im * ω₂.re) / Δ,
    -(ω₁.re * z₀.im - ω₁.im * z₀.re) / Δ)
  have hp_c_eq : p_c.1 • ω₁ + p_c.2 • ω₂ = -z₀ := by
    apply Complex.ext <;>
      simp only [p_c, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        zero_mul, sub_zero, add_zero] <;> field_simp [hΔ] <;> ring
  have hQ_trans : ∀ p : ℝ × ℝ, ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 =
      A * (p - p_c).1 ^ 2 + 2 * B * (p - p_c).1 * (p - p_c).2 + C_q * (p - p_c).2 ^ 2 := fun p ↦ by
    rw [← hQ₀_eq (p - p_c)]
    congr 2; apply Complex.ext <;>
      simp only [Prod.fst_sub, Prod.snd_sub, sub_smul, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
    · have := congrArg Complex.re hp_c_eq; simp only [Complex.add_re,
      Complex.neg_re] at this; linarith
    · have := congrArg Complex.im hp_c_eq; simp only [Complex.add_im,
      Complex.neg_im] at this; linarith
  have hlb_trans : ∀ p : ℝ × ℝ,
      κ * ((p.1 - p_c.1) ^ 2 + (p.2 - p_c.2) ^ 2) ≤ ‖p.1 • ω₁ + p.2 • ω₂ + z₀‖ ^ 2 := fun p ↦ by
    rw [hQ_trans p, ← hQ₀_eq (p - p_c)]; exact hlb (p.1 - p_c.1) (p.2 - p_c.2)
  obtain ⟨M_log, hM_log_pos, hlog_bd⟩ := norm_iteratedFDeriv_log_quad_le_six hκ
    (fun u ↦ by rw [← hQ₀_eq u]; exact hlb u.1 u.2)
  let c_box : ℝ := min (1 / 2) ((Δ ^ 2 * κ / (1152 * π ^ 2)) / (2 * (M_log / (2 * π))) /
    (24 * (M_log / (2 * π))))
  let δ_box : ℝ := min (1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1))) (c_box / 2)
  have hδ_pos : 0 < δ_box := by positivity
  have hδ_norm : δ_box ≤ 1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1)) := min_le_left _ _
  have hδ_cbox : 2 * δ_box ≤ c_box := by
    linarith [min_le_right (1 / (128 * (‖ω₁‖ + ‖ω₂‖ + 1))) (c_box / 2)]
  obtain ⟨C_box, _, hbox_bound⟩ := box_expSum_sq_le hκ hΔ hM_log_pos hQ₀_eq hlb hQ_trans rfl
    hlog_bd hδ_pos hδ_norm hδ_cbox
  let K_box : ℤ := ⌈Real.sqrt (2 / κ) / δ_box⌉ + 1
  have hK_box_pos : (0 : ℤ) ≤ K_box := by
    have h1 : (0 : ℝ) ≤ K_box := by
      dsimp [K_box]; push_cast
      linarith [show (0 : ℝ) ≤ Real.sqrt (2 / κ) / δ_box by positivity,
        Int.le_ceil (Real.sqrt (2 / κ) / δ_box)]
    exact_mod_cast h1
  let C_triv : ℝ := (2 * Real.sqrt (2 / κ) + 1) ^ 2
  let C₀ : ℝ := max (C_triv / δ_box) (((2 * (K_box : ℝ) + 1) ^ 2) * C_box)
  refine ⟨C₀, 1, by positivity, le_rfl,
    fun φ M_φ hM hφ hsupp hφ_bd t R ht hR M₁ M₂ N₁ N₂ hcover ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hR34_nn : 0 ≤ R ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hR_pos.le _
  have hu_pos : 0 < |t| ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
  by_cases hR_small : δ_box * Real.sqrt R / |t| ^ ((1 : ℝ) / 3) < 1
  · have htriv := norm_binaryQuadForm_triv_le hκ hlb_trans hM hsupp (fun u ↦ by
      simpa [iteratedDeriv_zero] using hφ_bd 0 (by omega) u) (t := t) hR M₁ M₂ N₁ N₂
    have hsqrtR_le : Real.sqrt R ≤ |t| ^ ((1 : ℝ) / 3) / δ_box := by
      rw [le_div_iff₀ hδ_pos]; linarith [(div_lt_one hu_pos).mp hR_small]
    have hR_le : R ≤ Real.sqrt R * |t| ^ ((1 : ℝ) / 3) / δ_box := by
      calc R = Real.sqrt R * Real.sqrt R := (Real.mul_self_sqrt hR_pos.le).symm
        _ ≤ Real.sqrt R * (|t| ^ ((1 : ℝ) / 3) / δ_box) := by gcongr
        _ = _ := by ring
    calc _ ≤ C_triv * M_φ * R := htriv
      _ ≤ C_triv * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) / δ_box) := by gcongr
      _ = (C_triv / δ_box) * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ C₀ * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3)) := by
          gcongr; exact le_max_left _ _
      _ ≤ C₀ * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) + R ^ ((3 : ℝ) / 4) +
            R / |t| ^ ((1 : ℝ) / 3)) := by
          gcongr; linarith [div_nonneg hR_pos.le hu_pos.le]
  · have hR_large : 1 ≤ δ_box * Real.sqrt R / |t| ^ ((1 : ℝ) / 3) := not_lt.mp hR_small
    let r₀ : ℝ := δ_box * Real.sqrt R
    have hr₀_pos : 0 < r₀ := mul_pos hδ_pos (Real.sqrt_pos.mpr hR_pos)
    let term : ℤ × ℤ → ℂ := fun p ↦
      (φ (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) *
        cexp (-I * (t : ℂ) * (Real.log (‖(p.1 : ℝ) • ω₁ + (p.2 : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))
    let I_box : Finset ℤ := Finset.Icc (-K_box) K_box
    have hK_le : Real.sqrt (2 * R / κ) / r₀ ≤ (K_box : ℝ) := by
      have heq : Real.sqrt (2 * R / κ) / r₀ = Real.sqrt (2 / κ) / δ_box := by
        rw [show 2 * R / κ = (2 / κ) * R by ring, Real.sqrt_mul (by positivity)]
        dsimp [r₀]; field_simp [hδ_pos.ne', (Real.sqrt_pos.mpr hR_pos).ne']
      rw [heq]; dsimp [K_box]; push_cast; linarith [Int.le_ceil (Real.sqrt (2 / κ) / δ_box)]
    have hsplit : ∀ m n : ℤ,
        term (m, n) = ∑ k ∈ I_box, ∑ l ∈ I_box,
          (smoothBump ((m : ℝ) / r₀ - (p_c.1 / r₀ + k)) *
            smoothBump ((n : ℝ) / r₀ - (p_c.2 / r₀ + l)) : ℂ) * term (m, n) := fun m n ↦ by
      by_cases hQ : 2 * R ≤ ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2
      · have h2 : 2 ≤ ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R := (le_div_iff₀ hR_pos).mpr hQ
        have hφ0' : (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) = 0 := by
          rw [hsupp _ (Or.inr h2), Complex.ofReal_zero]
        have ht0 : term (m, n) = 0 := by simp only [term, hφ0', zero_mul]
        simp [ht0]
      · have hxy : ((m : ℝ) - p_c.1) ^ 2 + ((n : ℝ) - p_c.2) ^ 2 ≤ 2 * R / κ :=
          (le_div_iff₀ hκ).mpr (by linarith [hlb_trans (m, n), not_le.mp hQ])
        have hx : |((m : ℝ) - p_c.1) / r₀| ≤ (K_box : ℝ) := by
          rw [abs_div, abs_of_pos hr₀_pos, div_le_iff₀ hr₀_pos]
          have ha : |(m : ℝ) - p_c.1| ≤ Real.sqrt (2 * R / κ) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((n : ℝ) -
              p_c.2)])
          exact ha.trans ((div_le_iff₀ hr₀_pos).mp hK_le)
        have hy : |((n : ℝ) - p_c.2) / r₀| ≤ (K_box : ℝ) := by
          rw [abs_div, abs_of_pos hr₀_pos, div_le_iff₀ hr₀_pos]
          have hb : |(n : ℝ) - p_c.2| ≤ Real.sqrt (2 * R / κ) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((m : ℝ) -
              p_c.1)])
          exact hb.trans ((div_le_iff₀ hr₀_pos).mp hK_le)
        have hsx := sum_smoothBump_Icc (-K_box) K_box (by omega) (((m : ℝ) - p_c.1) / r₀)
          (by push_cast; linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
        have hsy := sum_smoothBump_Icc (-K_box) K_box (by omega) (((n : ℝ) - p_c.2) / r₀)
          (by push_cast; linarith [(abs_le.mp hy).1]) (by linarith [(abs_le.mp hy).2])
        have hsum1 : ∑ k ∈ I_box, ∑ l ∈ I_box,
            smoothBump ((m : ℝ) / r₀ - (p_c.1 / r₀ + k)) *
              smoothBump ((n : ℝ) / r₀ - (p_c.2 / r₀ + l)) = 1 := by
          have h1 : ∀ k : ℤ, (m : ℝ) / r₀ - (p_c.1 / r₀ + k) = ((m : ℝ) - p_c.1) / r₀ - k :=
            fun k ↦ by ring
          have h2 : ∀ l : ℤ, (n : ℝ) / r₀ - (p_c.2 / r₀ + l) = ((n : ℝ) - p_c.2) / r₀ - l :=
            fun l ↦ by ring
          dsimp only [I_box]
          simp_rw [h1, h2, ← Finset.mul_sum, hsy, mul_one]; exact hsx
        calc term (m, n) = (1 : ℂ) * term (m, n) := (one_mul _).symm
          _ = ((∑ k ∈ I_box, ∑ l ∈ I_box, smoothBump ((m : ℝ) / r₀ - (p_c.1 / r₀ + k)) *
                smoothBump ((n : ℝ) / r₀ - (p_c.2 / r₀ + l)) : ℝ) : ℂ) * term (m, n) := by
              rw [hsum1, Complex.ofReal_one]
          _ = ∑ k ∈ I_box, ∑ l ∈ I_box,
                (smoothBump ((m : ℝ) / r₀ - (p_c.1 / r₀ + k)) *
                  smoothBump ((n : ℝ) / r₀ - (p_c.2 / r₀ + l)) : ℂ) * term (m, n) := by
              push_cast; simp_rw [Finset.sum_mul]
    have hsum_swap :
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, term (m, n) =
          ∑ k ∈ I_box, ∑ l ∈ I_box, ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
              smoothBump ((m : ℝ) / r₀ - (p_c.1 / r₀ + k)) *
              smoothBump ((n : ℝ) / r₀ - (p_c.2 / r₀ + l)) : ℂ) *
              cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ)) := by
      conv_lhs =>
        arg 2; ext m; arg 2; ext n; rw [hsplit m n]
      simp_rw [Finset.sum_comm (s := Finset.Icc N₁ N₂) (t := I_box)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [Finset.sum_comm (s := Finset.Icc M₁ M₂) (t := I_box)]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [term]; ring
    have hbox_le : ∀ k l : ℤ,
        ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            (φ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
              smoothBump ((m : ℝ) / r₀ - (p_c.1 / r₀ + k)) *
              smoothBump ((n : ℝ) / r₀ - (p_c.2 / r₀ + l)) : ℂ) *
              cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤
          C_box * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) + R ^ ((3 : ℝ) / 4) +
            R / |t| ^ ((1 : ℝ) / 3)) := fun k l ↦
      hbox_bound (p_c.1 / r₀ + k) (p_c.2 / r₀ + l) hM hφ hsupp hφ_bd ht hR_pos hR_large
        M₁ M₂ N₁ N₂ hcover
    have hI_card : (I_box.card : ℝ) = 2 * (K_box : ℝ) + 1 := by
      exact_mod_cast (show (I_box.card : ℤ) = 2 * K_box + 1 by
        rw [show I_box = Finset.Icc (-K_box) K_box from rfl, Int.card_Icc,
          Int.toNat_of_nonneg (by omega)]; omega)
    rw [hsum_swap]
    calc ‖∑ k ∈ I_box, ∑ l ∈ I_box, _‖
        ≤ ∑ k ∈ I_box, ‖∑ l ∈ I_box, _‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ I_box, ∑ l ∈ I_box, ‖_‖ := Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _
      _ ≤ ∑ _k ∈ I_box, ∑ _l ∈ I_box,
            C_box * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) + R ^ ((3 : ℝ) / 4) +
              R / |t| ^ ((1 : ℝ) / 3)) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hbox_le k l
      _ = ((2 * (K_box : ℝ) + 1) ^ 2 * C_box) * M_φ *
            (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) + R ^ ((3 : ℝ) / 4) + R / |t| ^ ((1 : ℝ) / 3)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hI_card]; ring
      _ ≤ C₀ * M_φ * (Real.sqrt R * |t| ^ ((1 : ℝ) / 3) + R ^ ((3 : ℝ) / 4) +
            R / |t| ^ ((1 : ℝ) / 3)) := by
          gcongr; exact le_max_right _ _

private lemma rpow_neg_iteratedDeriv_bound {σ u : ℝ} (hσ0 : 0 ≤ σ) (hσ2 : σ ≤ 2)
    (hu_lo : 1 / 2 ≤ u) :
    ∀ k ≤ 4, |iteratedDeriv k (fun v : ℝ ↦ v ^ (-σ)) u| ≤ 7680 := by
  have hu_pos : 0 < u := by linarith
  have hinv_le : u⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hu_pos]; linarith
  have hpow_bd : ∀ k : ℕ, k ≤ 4 → u ^ (-σ - (k : ℝ)) ≤ 64 := fun k hk ↦ by
    have heq : u ^ (-σ - (k : ℝ)) = (u⁻¹) ^ (σ + (k : ℝ)) := by
      rw [show -σ - (k : ℝ) =
        -(σ + (k : ℝ)) by ring, Real.rpow_neg hu_pos.le, Real.inv_rpow hu_pos.le]
    rw [heq]
    have hk_r : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    calc (u⁻¹) ^ (σ + (k : ℝ)) ≤ (2 : ℝ) ^ (σ + (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
      _ ≤ (2 : ℝ) ^ (6 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 64 := by norm_num
  have hder : ∀ c : ℝ, ∀ x : ℝ, 0 < x →
      HasDerivAt (fun v : ℝ ↦ v ^ c) (c * x ^ (c - 1)) x := fun c x hx ↦ by
    simpa [mul_comm] using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd1 : ∀ x : ℝ, 0 < x →
      iteratedDeriv 1 (fun v : ℝ ↦ v ^ (-σ)) x = (-σ) * x ^ (-σ - 1) := fun x hx ↦ by
    rw [iteratedDeriv_one]; exact (hder (-σ) x hx).deriv
  have hd2 : ∀ x : ℝ, 0 < x →
      iteratedDeriv 2 (fun v : ℝ ↦ v ^ (-σ)) x = (-σ) * (-σ - 1) * x ^ (-σ - 2) := fun x hx ↦ by
    have hev : iteratedDeriv 1 (fun v : ℝ ↦ v ^ (-σ)) =ᶠ[𝓝 x] fun v ↦ (-σ) * v ^ (-σ - 1) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun v hv ↦ hd1 v hv
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev,
      ((hder (-σ - 1) x hx).const_mul (-σ)).deriv]; ring_nf
  have hd3 : ∀ x : ℝ, 0 < x →
      iteratedDeriv 3 (fun v : ℝ ↦ v ^ (-σ)) x =
        (-σ) * (-σ - 1) * (-σ - 2) * x ^ (-σ - 3) := fun x hx ↦ by
    have hev : iteratedDeriv 2 (fun v : ℝ ↦ v ^ (-σ)) =ᶠ[𝓝 x]
        fun v ↦ (-σ) * (-σ - 1) * v ^ (-σ - 2) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun v hv ↦ hd2 v hv
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev,
      ((hder (-σ - 2) x hx).const_mul ((-σ) * (-σ - 1))).deriv]; ring_nf
  have hd4 : iteratedDeriv 4 (fun v : ℝ ↦ v ^ (-σ)) u =
      (-σ) * (-σ - 1) * (-σ - 2) * (-σ - 3) * u ^ (-σ - 4) := by
    have hev : iteratedDeriv 3 (fun v : ℝ ↦ v ^ (-σ)) =ᶠ[𝓝 u]
        fun v ↦ (-σ) * (-σ - 1) * (-σ - 2) * v ^ (-σ - 3) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu_pos) fun v hv ↦ hd3 v hv
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev,
      ((hder (-σ - 3) u hu_pos).const_mul ((-σ) * (-σ - 1) * (-σ - 2))).deriv]; ring_nf
  intro k hk
  interval_cases k
  · rw [iteratedDeriv_zero, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact le_trans (by simpa using hpow_bd 0 (by omega)) (by norm_num)
  · rw [hd1 u hu_pos, abs_mul, abs_neg, abs_of_nonneg hσ0,
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    exact (mul_le_mul hσ2 (by simpa using hpow_bd 1 (by omega))
      (Real.rpow_nonneg hu_pos.le _) (by norm_num)).trans (by norm_num)
  · rw [hd2 u hu_pos, abs_mul, abs_mul, abs_neg, abs_of_nonneg hσ0,
      abs_of_nonpos (by linarith : -σ - 1 ≤ 0), abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have h2 : u ^ (-σ - 2) ≤ 64 := by simpa using hpow_bd 2 (by omega)
    calc σ * -(-σ - 1) * u ^ (-σ - 2) ≤ 2 * 3 * 64 := by gcongr <;> linarith
      _ ≤ 7680 := by norm_num
  · rw [hd3 u hu_pos, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hσ0,
      abs_of_nonpos (by linarith : -σ - 1 ≤ 0), abs_of_nonpos (by linarith : -σ - 2 ≤ 0),
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have h3 : u ^ (-σ - 3) ≤ 64 := by simpa using hpow_bd 3 (by omega)
    calc σ * -(-σ - 1) * -(-σ - 2) * u ^ (-σ - 3) ≤ 2 * 3 * 4 * 64 := by gcongr <;> linarith
      _ ≤ 7680 := by norm_num
  · rw [hd4, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hσ0,
      abs_of_nonpos (by linarith : -σ - 1 ≤ 0), abs_of_nonpos (by linarith : -σ - 2 ≤ 0),
      abs_of_nonpos (by linarith : -σ - 3 ≤ 0), abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have h4 : u ^ (-σ - 4) ≤ 64 := by simpa using hpow_bd 4 (by omega)
    calc σ * -(-σ - 1) * -(-σ - 2) * -(-σ - 3) * u ^ (-σ - 4) ≤ 2 * 3 * 4 * 5 * 64 := by
          gcongr <;> linarith
      _ = 7680 := by norm_num

/-- Dyadic shell power-weighted 2D Weyl bound (Titchmarsh 1934, Min 1949, Graham–Kolesnik 1991
Ch. 6). Specializes `norm_binaryQuadForm_smooth_log_expSum_le` to the dyadic power weight
`dyadicShell (u) * u ^ (-σ)` uniformly for `σ ∈ [0, 2]` and `1 ≤ R ≤ 2 * |t| ^ (4 / 3)`. -/
theorem norm_binaryQuadForm_dyadicShell_rpow_log_expSum_le {ω₁ ω₂ z₀ : ℂ}
    (hlin : LinearIndependent ℝ ![ω₁, ω₂]) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (σ : ℝ), 0 ≤ σ → σ ≤ 2 → ∀ (t R : ℝ), T₀ ≤ |t| → 1 ≤ R →
        R ≤ 2 * |t| ^ ((4 : ℝ) / 3) →
        ∀ M₁ M₂ N₁ N₂ : ℤ,
          (∀ m n : ℤ, ‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 ≤ 2 * R →
            m ∈ Finset.Icc M₁ M₂ ∧ n ∈ Finset.Icc N₁ N₂) →
          ‖∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
              ((dyadicShell (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
                (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) ^ (-σ) : ℝ) : ℂ) *
                cexp (-I * (t : ℂ) *
                  (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ))‖ ≤
            C * Real.sqrt R * |t| ^ ((1 : ℝ) / 3) := by
  obtain ⟨C₀, T₀, hC₀, hT₀, hmain⟩ := norm_binaryQuadForm_smooth_log_expSum_le hlin
  let M_dyad : ℝ := 16 * 257040 * 7680
  refine ⟨5 * C₀ * M_dyad, T₀, by positivity, hT₀,
    fun σ hσ0 hσ2 t R ht hR hR_ub M₁ M₂ N₁ N₂ hcover ↦ ?_⟩
  let φ_σ : ℝ → ℝ := fun u ↦ if u ≤ 1 / 4 then 0 else dyadicShell u * u ^ (-σ)
  have hφ_eq : ∀ u : ℝ, φ_σ u = dyadicShell u * u ^ (-σ) := fun u ↦ by
    dsimp [φ_σ]; split_ifs with h
    · rw [dyadicShell_eq_zero_of_le_half (by linarith), zero_mul]
    · rfl
  have hφ_cd : ContDiff ℝ 4 φ_σ := contDiff_iff_contDiffAt.mpr fun u ↦ by
    by_cases hu : u < 1 / 2
    · have hev : φ_σ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu) fun v hv ↦ by
          rw [hφ_eq v, dyadicShell_eq_zero_of_le_half hv.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hu4 : 1 / 4 < u := by linarith [not_lt.mp hu]
      have hev : φ_σ =ᶠ[𝓝 u] fun v ↦ dyadicShell v * v ^ (-σ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu4) fun v hv ↦ by
          dsimp [φ_σ]; exact ite_eq_right_iff.mpr fun h ↦ absurd hv h.not_gt
      exact (contDiff_dyadicShell.contDiffAt.mul
        (Real.contDiffAt_rpow_const_of_ne (by linarith : u ≠ 0))).congr_of_eventuallyEq hev
  have hφ_supp : ∀ u : ℝ, u ≤ 1 / 2 ∨ 2 ≤ u → φ_σ u = 0 := fun u hu ↦ by
    rw [hφ_eq u]
    rcases hu with h1 | h2
    · rw [dyadicShell_eq_zero_of_le_half h1, zero_mul]
    · rw [dyadicShell_eq_zero_of_two_le h2, zero_mul]
  have hφ_bd : ∀ j ≤ 4, ∀ u : ℝ, |iteratedDeriv j φ_σ u| ≤ M_dyad := fun j hj u ↦ by
    by_cases hu_lo : u < 1 / 2
    · have hev : φ_σ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu_lo) fun v hv ↦ by
          rw [hφ_eq v, dyadicShell_eq_zero_of_le_half hv.le, zero_mul]
      rw [(Filter.EventuallyEq.iteratedDeriv hev j).eq_of_nhds, iteratedDeriv_fun_const_zero,
        abs_zero]; positivity
    · by_cases hu_hi : 2 < u
      · have hev : φ_σ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu_hi) fun v hv ↦ by
            rw [hφ_eq v, dyadicShell_eq_zero_of_two_le hv.le, zero_mul]
        rw [(Filter.EventuallyEq.iteratedDeriv hev j).eq_of_nhds, iteratedDeriv_fun_const_zero,
          abs_zero]; positivity
      · have hu1 : 1 / 2 ≤ u := not_lt.mp hu_lo
        have hev : φ_σ =ᶠ[𝓝 u] fun v ↦ dyadicShell v * v ^ (-σ) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : 1 / 4 < u)) fun v hv ↦ by
            dsimp [φ_σ]; exact ite_eq_right_iff.mpr fun h ↦ absurd hv h.not_gt
        rw [(Filter.EventuallyEq.iteratedDeriv hev j).eq_of_nhds]
        have hj4 : (j : WithTop ℕ∞) ≤ 4 :=
          WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hj)
        have hm := abs_iteratedDeriv_mul_le (by positivity : 0 ≤ (257040 : ℝ)) one_pos
          (contDiff_dyadicShell.of_le hj4).contDiffAt
          (Real.contDiffAt_rpow_const_of_ne (by linarith : u ≠ 0))
          (fun i hi ↦ by simpa using abs_iteratedDeriv_dyadicShell_le i (by omega) u)
          (fun i hi ↦ by simpa using rpow_neg_iteratedDeriv_bound hσ0 hσ2 hu1 i (by omega))
        have h2j : (2 : ℝ) ^ j ≤ 16 :=
          (pow_le_pow_right₀ (by norm_num) (by omega : j ≤ 4)).trans (by norm_num)
        calc _ ≤ (2 : ℝ) ^ j * (257040 * 7680) / 1 ^ j := hm
          _ ≤ 16 * (257040 * 7680) / 1 := by
              rw [one_pow, div_one, div_one]; exact mul_le_mul_of_nonneg_right h2j (by positivity)
          _ = M_dyad := by dsimp [M_dyad]; ring
  have hsum_eq :
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
          ((dyadicShell (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) *
            (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) ^ (-σ) : ℝ) : ℂ) *
            cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ)) =
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
          (φ_σ (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2 / R) : ℂ) *
            cexp (-I * (t : ℂ) * (Real.log (‖(m : ℝ) • ω₁ + (n : ℝ) • ω₂ + z₀‖ ^ 2) : ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hφ_eq]
  have hbound := hmain φ_σ M_dyad (by positivity) hφ_cd hφ_supp hφ_bd t R ht hR M₁ M₂ N₁ N₂ hcover
  have hR_pos : 0 < R := by linarith
  let u_t : ℝ := |t| ^ ((1 : ℝ) / 3)
  have hu_ge1 : 1 ≤ u_t := Real.one_le_rpow (by linarith) (by norm_num)
  have hu_ne : u_t ≠ 0 := by positivity
  have hu4 : |t| ^ ((4 : ℝ) / 3) = u_t ^ 4 := by
    dsimp [u_t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]; norm_num
  have hR_le_u4 : R ≤ 2 * u_t ^ 4 := hu4 ▸ hR_ub
  have hR34_le : R ^ ((3 : ℝ) / 4) ≤ 2 * Real.sqrt R * u_t := by
    have h4 : (R ^ ((3 : ℝ) / 4)) ^ 4 ≤ (2 * Real.sqrt R * u_t) ^ 4 := by
      have hl : (R ^ ((3 : ℝ) / 4)) ^ 4 = R ^ 3 := by
        rw [← Real.rpow_natCast (R ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hR_pos.le,
          show (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hr : (2 * Real.sqrt R * u_t) ^ 4 = 16 * R ^ 2 * u_t ^ 4 := by
        rw [mul_pow, mul_pow, show (Real.sqrt R) ^ 4 = R ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hR_pos.le]]; ring
      rw [hl, hr]; nlinarith [sq_nonneg R, hR_le_u4]
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) h4
  have hR_div_le : R / u_t ≤ 2 * Real.sqrt R * u_t := by
    have hsqrtR_le : Real.sqrt R ≤ 2 * u_t ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * u_t ^ 2)]
      exact Real.sqrt_le_sqrt (by nlinarith [hR_le_u4])
    calc R / u_t = Real.sqrt R * (Real.sqrt R / u_t) := by
          rw [mul_div_assoc', Real.mul_self_sqrt hR_pos.le]
      _ ≤ Real.sqrt R * (2 * u_t ^ 2 / u_t) := by gcongr
      _ = 2 * Real.sqrt R * u_t := by field_simp [hu_ne]
  rw [hsum_eq]
  calc _ ≤ C₀ * M_dyad * (Real.sqrt R * u_t + R ^ ((3 : ℝ) / 4) + R / u_t) := hbound
    _ ≤ C₀ * M_dyad * (Real.sqrt R * u_t + 2 * Real.sqrt R * u_t + 2 * Real.sqrt R * u_t) := by
      gcongr
    _ = 5 * C₀ * M_dyad * Real.sqrt R * u_t := by ring

end PaperLib.ExponentialSum
