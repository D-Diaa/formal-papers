module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.FrequencyRemainder

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor

/-!
# Fefferman–Phong Phase-Space Scale Function and Trichotomy

This module builds the local analysis core of the Fefferman–Phong (1978) lower bound for a
nonnegative semiclassical symbol `a : CoordinateSpace (n + n) → ℝ` in `S(R⁴, R⁻² |dz|²)`:

* **Glaeser inequality & multilinear polarization** (`glaeser_ball_ineq`,
  `norm_symm_bilinear_le_two_diag`, `norm_symm_trilinear_le_nine_diag`)
* **Globally `1`-Lipschitz Fefferman–Phong scale function** `fpScale a M_sc z` satisfying
  `1 ≤ ρ z ≤ R`, `‖D^j a z‖ ≤ M_sc * ρ z ^ (4 - j)` (`j ≤ 3`), `|ρ z - ρ w| ≤ ‖z - w‖`,
  and slow variation on `B(z₀, ρ z₀ / 2)`
* **Fefferman–Phong trichotomy** (`fpScale_trichotomy`) and positive-Hessian alignment direction
  (`exists_unit_hessian_pos_of_small_val`)
-/

public section

noncomputable section

open MeasureTheory Real Finset Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Nat

namespace TauCeti.Symbol

/-! ### Glaeser inequality, directional Taylor bounds, and multilinear polarization -/

section GlaeserAndPolarization

/-- Higher 1D derivative along an affine line `s ↦ w + s • d` equals the `k`-th Fréchet
derivative evaluated on the constant direction tuple `fun _ ↦ d`. -/
theorem iteratedDeriv_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {F : E → ℝ} (hF : ContDiff ℝ (k : ℕ) F) (w d : E) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ F (w + s • d)) t =
      iteratedFDeriv ℝ k F (w + t • d) (fun _ ↦ d) := by
  induction k generalizing t with
  | zero =>
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ ↦ F (w + s • d)) =
        fun s ↦ iteratedFDeriv ℝ k F (w + s • d) (fun _ ↦ d) :=
      funext fun s ↦ ih (hF.of_le (by norm_cast; omega)) s
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ w + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add w
    have hfd_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ k F) :=
      hF.iteratedFDeriv_right (m := 1) (by norm_cast; omega)
    have h2 : HasFDerivAt (fun y : E ↦ iteratedFDeriv ℝ k F y (fun _ ↦ d))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ (fun _ ↦ d)).comp
          (fderiv ℝ (iteratedFDeriv ℝ k F) (w + t • d))) (w + t • d) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ E) ℝ (fun _ ↦ d)).hasFDerivAt.comp
        (w + t • d) (hfd_cd.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
    have h3 := (h2.comp_hasDerivAt t h1).deriv
    change deriv ((fun y : E ↦ iteratedFDeriv ℝ k F y (fun _ ↦ d)) ∘
      (fun s : ℝ ↦ w + s • d)) t = _
    rw [h3, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_apply_left]
    rfl

/-- Scalar directional Taylor remainder bound along `t ↦ F (w + t • d)` on `[0, 1]`. -/
theorem taylor_line_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {F : E → ℝ} (hF : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) F) (w d : E)
    {C_rem : ℝ}
    (hrem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedFDeriv ℝ (m + 1) F (w + t • d) (fun _ ↦ d)| ≤ C_rem) :
    |F (w + d) - ∑ k ∈ Finset.range (m + 1),
        (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k F w (fun _ ↦ d)| ≤
      C_rem / ((m + 1)! : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ F (w + t • d)
  have hg_cd : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g)
    (x₀ := 0) (x := 1) (n := m) zero_ne_one (by exact_mod_cast hg_cd.contDiffOn)
  have hIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hu : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc zero_ne_one
  have htaylor : ∀ r : ℕ, r ≤ m →
      taylorWithinEval g r (Set.uIcc (0 : ℝ) 1) 0 1 =
        ∑ k ∈ Finset.range (r + 1),
          (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k F w (fun _ ↦ d) := by
    intro r hr
    induction r with
    | zero =>
      simp [g, iteratedFDeriv_zero_apply]
    | succ r ih =>
      rw [taylorWithinEval_succ, ih (by omega)]
      rw [Finset.sum_range_succ _ (r + 1)]
      congr 1
      have hdw : iteratedDerivWithin (r + 1) g (Set.uIcc (0 : ℝ) 1) 0 =
          iteratedDeriv (r + 1) g 0 :=
        iteratedDerivWithin_eq_iteratedDeriv hu
          (hg_cd.contDiffAt.of_le (by norm_cast; omega)) (Set.left_mem_uIcc)
      rw [hdw, iteratedDeriv_comp_line (hF.of_le (by norm_cast; omega)) w d 0, zero_smul,
        add_zero, sub_zero, one_pow, mul_one, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
  have hg1 : g 1 = F (w + d) := by simp [g]
  rw [hg1, htaylor m le_rfl, sub_zero, one_pow, mul_one] at hlag
  rw [hlag, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1)! : ℝ))]
  have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le zero_le_one] at hξ
    exact ⟨hξ.1.le, hξ.2.le⟩
  have hdm := iteratedDeriv_comp_line (by exact_mod_cast hF : ContDiff ℝ (m + 1 : ℕ) F) w d ξ
  rw [hdm]
  exact div_le_div_of_nonneg_right (hrem ξ hξ_Icc) (by positivity)

/-- Symmetry of the 2nd Fréchet derivative of a `C²` real function. -/
theorem iteratedFDeriv_two_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} (ha : ContDiff ℝ 2 a) (z u v : E) :
    iteratedFDeriv ℝ 2 a z ![u, v] = iteratedFDeriv ℝ 2 a z ![v, u] :=
  (ha.contDiffAt.isSymmSndFDerivAt (by simp)).iteratedFDeriv_cons

/-- Symmetry of the 3rd Fréchet derivative in its first two arguments. -/
theorem iteratedFDeriv_three_swap01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} (ha : ContDiff ℝ 3 a) (z u v w : E) :
    iteratedFDeriv ℝ 3 a z ![u, v, w] = iteratedFDeriv ℝ 3 a z ![v, u, w] := by
  let g : E → ℝ := fun y ↦ fderiv ℝ a y w
  have hg : ContDiff ℝ 2 g :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.comp (ha.fderiv_right (m := 2) (by norm_num))
  have hfd1_cd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ a)) :=
    (ha.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hstep : ∀ x₁ x₂ : E, iteratedFDeriv ℝ 3 a z ![x₁, x₂, w] =
      iteratedFDeriv ℝ 2 g z ![x₁, x₂] := fun x₁ x₂ ↦ by
    have hfd_eq : fderiv ℝ g = fun y ↦
        (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ a) y) := by
      funext y
      exact ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y
        ((ha.fderiv_right (m := 2) (by norm_num)).contDiffAt.differentiableAt
          two_ne_zero).hasFDerivAt).fderiv
    have hfd2_eq : fderiv ℝ (fderiv ℝ g) z x₁ x₂ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ a)) z x₁ x₂ w := by
      let L := ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ w)
      have hcompL : fderiv ℝ g = L ∘ fderiv ℝ (fderiv ℝ a) := by
        funext y; simp [hfd_eq, L]
      have hfd := (L.hasFDerivAt.comp z
        (hfd1_cd.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).fderiv
      rw [hcompL, hfd]
      rfl
    have h3 : iteratedFDeriv ℝ 3 a z ![x₁, x₂, w] =
        fderiv ℝ (fderiv ℝ (fderiv ℝ a)) z x₁ x₂ w := by
      have h2_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 a) :=
        ha.iteratedFDeriv_right (m := 1) (by norm_num)
      have h3a : iteratedFDeriv ℝ 3 a z ![x₁, x₂, w] =
          fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 a y ![x₂, w]) z x₁ := by
        have hfd := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
          ![x₂, w]).hasFDerivAt.comp z
          (h2_cd.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).fderiv
        change _ = (fderiv ℝ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
          ![x₂, w]) ∘ iteratedFDeriv ℝ 2 a) z) x₁
        rw [hfd, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          iteratedFDeriv_succ_apply_left]
        rfl
      have h2eq : (fun y ↦ iteratedFDeriv ℝ 2 a y ![x₂, w]) =
          ((ContinuousLinearMap.apply ℝ ℝ w).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) x₂)) ∘
            fderiv ℝ (fderiv ℝ a) := by
        funext y
        simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfd' := (((ContinuousLinearMap.apply ℝ ℝ w).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) x₂)).hasFDerivAt.comp z
        (hfd1_cd.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).fderiv
      rw [h3a, h2eq, hfd']
      rfl
    rw [h3, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hfd2_eq.symm
  rw [hstep u v, hstep v u]
  exact iteratedFDeriv_two_symm hg z u v

/-- Symmetry of the 3rd Fréchet derivative in its last two arguments. -/
theorem iteratedFDeriv_three_swap12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} (ha : ContDiff ℝ 3 a) (z u v w : E) :
    iteratedFDeriv ℝ 3 a z ![u, v, w] = iteratedFDeriv ℝ 3 a z ![u, w, v] := by
  have hstep : ∀ x₁ x₂ : E, iteratedFDeriv ℝ 3 a z ![u, x₁, x₂] =
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ 2 a y ![x₁, x₂]) z u := fun x₁ x₂ ↦ by
    have h2_cd : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 a) :=
      ha.iteratedFDeriv_right (m := 1) (by norm_num)
    have hfd := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![x₁, x₂]).hasFDerivAt.comp
      z (h2_cd.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    change _ = (fderiv ℝ ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ
      ![x₁, x₂]) ∘ iteratedFDeriv ℝ 2 a) z) u
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_apply_left]
    rfl
  rw [hstep v w, hstep w v]
  have hfun : (fun y ↦ iteratedFDeriv ℝ 2 a y ![v, w]) =
      (fun y ↦ iteratedFDeriv ℝ 2 a y ![w, v]) :=
    funext fun y ↦ iteratedFDeriv_two_symm (ha.of_le (by norm_num)) y v w
  rw [hfun]

/-- Polarization bound for a symmetric bilinear map: if `|B(v, v)| ≤ M` on the unit sphere,
then `‖B‖ ≤ 2 * M`. -/
theorem norm_symm_bilinear_le_two_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (hsymm : ∀ u v, B ![u, v] = B ![v, u]) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ v : E, ‖v‖ = 1 → |B ![v, v]| ≤ M) :
    ‖B‖ ≤ 2 * M := by
  have hdiag_all : ∀ x : E, |B ![x, x]| ≤ M * ‖x‖ ^ 2 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      have h0 : B ![0, 0] = 0 := by
        simpa using B.map_coord_zero (0 : Fin 2) (m := ![0, 0]) rfl
      simp [h0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      let v : E := ‖x‖⁻¹ • x
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnx.ne']
      have hsc : B ![x, x] = (‖x‖ ^ 2) * B ![v, v] := by
        have hx_eq : ![x, x] = fun i : Fin 2 ↦ ‖x‖ • (![v, v] i) := by
          funext i; fin_cases i <;> simp [v, smul_smul, mul_inv_cancel₀ hnx.ne']
        rw [hx_eq, B.map_smul_univ]
        simp [sq, smul_eq_mul]
      rw [hsc, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiag v hv) (sq_nonneg _)
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  have hm_eq : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
  rw [hm_eq, Fin.prod_univ_two, Real.norm_eq_abs]
  by_cases h0 : m 0 = 0
  · have hbz : B ![m 0, m 1] = 0 := B.map_coord_zero (0 : Fin 2) h0
    rw [hbz, h0]; simp
  by_cases h1 : m 1 = 0
  · have hbz : B ![m 0, m 1] = 0 := B.map_coord_zero (1 : Fin 2) h1
    rw [hbz, h1]; simp
  have hn0 : 0 < ‖m 0‖ := norm_pos_iff.2 h0
  have hn1 : 0 < ‖m 1‖ := norm_pos_iff.2 h1
  let u : E := ‖m 0‖⁻¹ • m 0
  let v : E := ‖m 1‖⁻¹ • m 1
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn0.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn1.ne']
  have hpol : 4 * B ![u, v] = B ![u + v, u + v] - B ![u - v, u - v] := by
    have hadd : ∀ a b c : E, B ![a + b, c] = B ![a, c] + B ![b, c] := fun a b c ↦ by
      have h := B.map_update_add ![a, c] (0 : Fin 2) a b
      have h0 : Function.update ![a, c] 0 (a + b) = ![a + b, c] := by
        funext i; fin_cases i <;> simp
      have h1 : Function.update ![a, c] 0 a = ![a, c] := by
        funext i; fin_cases i <;> simp
      have h2 : Function.update ![a, c] 0 b = ![b, c] := by
        funext i; fin_cases i <;> simp
      rwa [h0, h1, h2] at h
    have hadd2 : ∀ a b c : E, B ![a, b + c] = B ![a, b] + B ![a, c] := fun a b c ↦ by
      rw [hsymm a (b + c), hadd, hsymm b a, hsymm c a]
    have hneg1 : ∀ a b : E, B ![-a, b] = -B ![a, b] := fun a b ↦ by
      have h := B.map_update_smul ![a, b] (0 : Fin 2) (-1 : ℝ) a
      have h0 : Function.update ![a, b] 0 ((-1 : ℝ) • a) = ![-a, b] := by
        funext i; fin_cases i <;> simp
      have h1 : Function.update ![a, b] 0 a = ![a, b] := by
        funext i; fin_cases i <;> simp
      rw [h0, h1, neg_smul, one_smul] at h
      exact h
    have hneg2 : ∀ a b : E, B ![a, -b] = -B ![a, b] := fun a b ↦ by
      rw [hsymm a (-b), hneg1, hsymm b a]
    have hsub1 : ∀ a b c : E, B ![a - b, c] = B ![a, c] - B ![b, c] := fun a b c ↦ by
      rw [sub_eq_add_neg, hadd, hneg1, ← sub_eq_add_neg]
    have hsub2 : ∀ a b c : E, B ![a, b - c] = B ![a, b] - B ![a, c] := fun a b c ↦ by
      rw [sub_eq_add_neg, hadd2, hneg2, ← sub_eq_add_neg]
    rw [hadd, hadd2, hadd2, hsub1, hsub2, hsub2, hsymm v u]
    ring
  have huv_bd : |B ![u, v]| ≤ 2 * M := by
    have hplus : ‖u + v‖ ≤ 2 := (norm_add_le u v).trans (by linarith)
    have hminus : ‖u - v‖ ≤ 2 := (norm_sub_le u v).trans (by linarith)
    have h1 : |B ![u + v, u + v]| ≤ M * 4 :=
      (hdiag_all (u + v)).trans (mul_le_mul_of_nonneg_left
        (show ‖u + v‖ ^ 2 ≤ 4 by nlinarith [norm_nonneg (u + v)]) hM)
    have h2 : |B ![u - v, u - v]| ≤ M * 4 :=
      (hdiag_all (u - v)).trans (mul_le_mul_of_nonneg_left
        (show ‖u - v‖ ^ 2 ≤ 4 by nlinarith [norm_nonneg (u - v)]) hM)
    have h4 : 4 * |B ![u, v]| ≤ 8 * M := by
      calc 4 * |B ![u, v]| = |4 * B ![u, v]| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |B ![u + v, u + v] - B ![u - v, u - v]| := by rw [hpol]
        _ ≤ |B ![u + v, u + v]| + |B ![u - v, u - v]| := abs_sub _ _
        _ ≤ M * 4 + M * 4 := by linarith
        _ = 8 * M := by ring
    linarith
  have hsc : B ![m 0, m 1] = (‖m 0‖ * ‖m 1‖) * B ![u, v] := by
    have h1eq : ![m 0, m 1] = fun i : Fin 2 ↦ (![‖m 0‖, ‖m 1‖] i) • (![u, v] i) := by
      funext i; fin_cases i <;> simp [u, v, smul_smul, mul_inv_cancel₀ hn0.ne',
        mul_inv_cancel₀ hn1.ne']
    rw [h1eq, B.map_smul_univ]
    simp [Fin.prod_univ_two, smul_eq_mul]
  rw [hsc, abs_mul, abs_of_nonneg (mul_nonneg hn0.le hn1.le)]
  calc ‖m 0‖ * ‖m 1‖ * |B ![u, v]| ≤ ‖m 0‖ * ‖m 1‖ * (2 * M) :=
        mul_le_mul_of_nonneg_left huv_bd (mul_nonneg hn0.le hn1.le)
    _ = 2 * M * (‖m 0‖ * ‖m 1‖) := by ring

/-- 7-term polarization bound for a totally symmetric trilinear map: if `|T(v, v, v)| ≤ M`
on the unit sphere, then `‖T‖ ≤ 9 * M`. -/
theorem norm_symm_trilinear_le_nine_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) ℝ)
    (hsym01 : ∀ u v w, T ![u, v, w] = T ![v, u, w])
    (hsym12 : ∀ u v w, T ![u, v, w] = T ![u, w, v])
    {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ v : E, ‖v‖ = 1 → |T ![v, v, v]| ≤ M) :
    ‖T‖ ≤ 9 * M := by
  have hdiag_all : ∀ x : E, |T ![x, x, x]| ≤ M * ‖x‖ ^ 3 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      have h0 : T ![0, 0, 0] = 0 := T.map_coord_zero (0 : Fin 3) rfl
      simp [h0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      let v : E := ‖x‖⁻¹ • x
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnx.ne']
      have hsc : T ![x, x, x] = (‖x‖ ^ 3) * T ![v, v, v] := by
        have hx_eq : ![x, x, x] = fun i : Fin 3 ↦ ‖x‖ • (![v, v, v] i) := by
          funext i; fin_cases i <;> simp [v, smul_smul, mul_inv_cancel₀ hnx.ne']
        rw [hx_eq, T.map_smul_univ]
        simp [smul_eq_mul]
      rw [hsc, abs_mul, abs_of_nonneg (pow_nonneg hnx.le 3), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiag v hv) (pow_nonneg hnx.le 3)
  have hadd0 : ∀ a b c d : E, T ![a + b, c, d] = T ![a, c, d] + T ![b, c, d] := fun a b c d ↦ by
    have h := T.map_update_add ![a, c, d] (0 : Fin 3) a b
    have h0 : Function.update ![a, c, d] 0 (a + b) = ![a + b, c, d] := by
      funext i; fin_cases i <;> simp
    have h1 : Function.update ![a, c, d] 0 a = ![a, c, d] := by
      funext i; fin_cases i <;> simp
    have h2 : Function.update ![a, c, d] 0 b = ![b, c, d] := by
      funext i; fin_cases i <;> simp
    rwa [h0, h1, h2] at h
  have hadd1 : ∀ a b c d : E, T ![a, b + c, d] = T ![a, b, d] + T ![a, c, d] := fun a b c d ↦ by
    rw [hsym01 a (b + c) d, hadd0, hsym01 b a d, hsym01 c a d]
  have hadd2 : ∀ a b c d : E, T ![a, b, c + d] = T ![a, b, c] + T ![a, b, d] := fun a b c d ↦ by
    rw [hsym12 a b (c + d), hadd1, hsym12 a c b, hsym12 a d b]
  have hpol : ∀ u v w : E,
      6 * T ![u, v, w] = T ![u + v + w, u + v + w, u + v + w]
        - T ![u + v, u + v, u + v] - T ![u + w, u + w, u + w] - T ![v + w, v + w, v + w]
        + T ![u, u, u] + T ![v, v, v] + T ![w, w, w] := fun u v w ↦ by
    have hsym02 : ∀ a b c : E, T ![a, b, c] = T ![c, b, a] := fun a b c ↦ by
      rw [hsym01, hsym12, hsym01]
    simp only [hadd0, hadd1, hadd2]
    have h1 : T ![u, w, v] = T ![u, v, w] := hsym12 u w v
    have h2 : T ![v, u, w] = T ![u, v, w] := hsym01 v u w
    have h3 : T ![v, w, u] = T ![u, v, w] := by rw [hsym12, hsym01]
    have h4 : T ![w, u, v] = T ![u, v, w] := by rw [hsym01, hsym12]
    have h5 : T ![w, v, u] = T ![u, v, w] := hsym02 w v u
    have h11 : T ![v, u, u] = T ![u, u, v] := hsym02 v u u
    have h12 : T ![u, v, u] = T ![u, u, v] := hsym12 u v u
    have h13 : T ![w, u, u] = T ![u, u, w] := hsym02 w u u
    have h14 : T ![u, w, u] = T ![u, u, w] := hsym12 u w u
    have h15 : T ![v, v, u] = T ![u, v, v] := hsym02 v v u
    have h16 : T ![v, u, v] = T ![u, v, v] := hsym01 v u v
    have h17 : T ![w, v, v] = T ![v, v, w] := hsym02 w v v
    have h18 : T ![v, w, v] = T ![v, v, w] := hsym12 v w v
    have h19 : T ![w, w, u] = T ![u, w, w] := hsym02 w w u
    have h20 : T ![w, u, w] = T ![u, w, w] := hsym01 w u w
    have h21 : T ![w, w, v] = T ![v, w, w] := hsym02 w w v
    have h22 : T ![w, v, w] = T ![v, w, w] := hsym01 w v w
    linarith
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  have hm_eq : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
  rw [hm_eq, Fin.prod_univ_three, Real.norm_eq_abs]
  by_cases h0 : m 0 = 0
  · have htz : T ![m 0, m 1, m 2] = 0 := T.map_coord_zero (0 : Fin 3) h0
    rw [htz, h0]; simp
  by_cases h1 : m 1 = 0
  · have htz : T ![m 0, m 1, m 2] = 0 := T.map_coord_zero (1 : Fin 3) h1
    rw [htz, h1]; simp
  by_cases h2 : m 2 = 0
  · have htz : T ![m 0, m 1, m 2] = 0 := T.map_coord_zero (2 : Fin 3) h2
    rw [htz, h2]; simp
  have hn0 : 0 < ‖m 0‖ := norm_pos_iff.2 h0
  have hn1 : 0 < ‖m 1‖ := norm_pos_iff.2 h1
  have hn2 : 0 < ‖m 2‖ := norm_pos_iff.2 h2
  let u : E := ‖m 0‖⁻¹ • m 0
  let v : E := ‖m 1‖⁻¹ • m 1
  let w : E := ‖m 2‖⁻¹ • m 2
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn0.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn1.ne']
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn2.ne']
  have huvw_bd : |T ![u, v, w]| ≤ 9 * M := by
    have hbd3 : ∀ x : E, ‖x‖ ≤ 3 → |T ![x, x, x]| ≤ 27 * M := fun x hx ↦
      (hdiag_all x).trans (by
        have h3 : ‖x‖ ^ 3 ≤ 27 := by
          calc ‖x‖ ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (norm_nonneg x) hx 3
            _ = 27 := by norm_num
        nlinarith)
    have hbd2 : ∀ x : E, ‖x‖ ≤ 2 → |T ![x, x, x]| ≤ 8 * M := fun x hx ↦
      (hdiag_all x).trans (by
        have h3 : ‖x‖ ^ 3 ≤ 8 := by
          calc ‖x‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg x) hx 3
            _ = 8 := by norm_num
        nlinarith)
    have h123 : ‖u + v + w‖ ≤ 3 :=
      (norm_add_le _ _).trans (by linarith [norm_add_le u v])
    have h12 : ‖u + v‖ ≤ 2 := (norm_add_le u v).trans (by linarith)
    have h13 : ‖u + w‖ ≤ 2 := (norm_add_le u w).trans (by linarith)
    have h23 : ‖v + w‖ ≤ 2 := (norm_add_le v w).trans (by linarith)
    have h6 : 6 * |T ![u, v, w]| ≤ 54 * M := by
      calc 6 * |T ![u, v, w]| = |6 * T ![u, v, w]| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        _ = |T ![u + v + w, u + v + w, u + v + w]
              - T ![u + v, u + v, u + v] - T ![u + w, u + w, u + w] - T ![v + w, v + w, v + w]
              + T ![u, u, u] + T ![v, v, v] + T ![w, w, w]| := by rw [hpol u v w]
        _ ≤ |T ![u + v + w, u + v + w, u + v + w]|
              + |T ![u + v, u + v, u + v]| + |T ![u + w, u + w, u + w]|
              + |T ![v + w, v + w, v + w]|
              + |T ![u, u, u]| + |T ![v, v, v]| + |T ![w, w, w]| := by
            have ha1 := abs_add_le (T ![u + v + w, u + v + w, u + v + w]
              - T ![u + v, u + v, u + v] - T ![u + w, u + w, u + w] - T ![v + w, v + w, v + w]
              + T ![u, u, u] + T ![v, v, v]) (T ![w, w, w])
            have ha2 := abs_add_le (T ![u + v + w, u + v + w, u + v + w]
              - T ![u + v, u + v, u + v] - T ![u + w, u + w, u + w] - T ![v + w, v + w, v + w]
              + T ![u, u, u]) (T ![v, v, v])
            have ha3 := abs_add_le (T ![u + v + w, u + v + w, u + v + w]
              - T ![u + v, u + v, u + v] - T ![u + w, u + w, u + w] - T ![v + w, v + w, v + w])
              (T ![u, u, u])
            have ha4 := abs_sub (T ![u + v + w, u + v + w, u + v + w]
              - T ![u + v, u + v, u + v] - T ![u + w, u + w, u + w]) (T ![v + w, v + w, v + w])
            have ha5 := abs_sub (T ![u + v + w, u + v + w, u + v + w]
              - T ![u + v, u + v, u + v]) (T ![u + w, u + w, u + w])
            have ha6 := abs_sub (T ![u + v + w, u + v + w, u + v + w])
              (T ![u + v, u + v, u + v])
            linarith
        _ ≤ 27 * M + 8 * M + 8 * M + 8 * M + M + M + M := by
            linarith [hbd3 _ h123, hbd2 _ h12, hbd2 _ h13, hbd2 _ h23,
              hdiag u hu, hdiag v hv, hdiag w hw]
        _ = 54 * M := by ring
    linarith
  have hsc : T ![m 0, m 1, m 2] = (‖m 0‖ * ‖m 1‖ * ‖m 2‖) * T ![u, v, w] := by
    have h1eq : ![m 0, m 1, m 2] =
        fun i : Fin 3 ↦ (![‖m 0‖, ‖m 1‖, ‖m 2‖] i) • (![u, v, w] i) := by
      funext i; fin_cases i <;> simp [u, v, w, smul_smul, mul_inv_cancel₀ hn0.ne',
        mul_inv_cancel₀ hn1.ne', mul_inv_cancel₀ hn2.ne']
    rw [h1eq, T.map_smul_univ]
    simp [Fin.prod_univ_three, smul_eq_mul]
  rw [hsc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖m 0‖ * ‖m 1‖ * ‖m 2‖)]
  calc ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * |T ![u, v, w]|
      ≤ ‖m 0‖ * ‖m 1‖ * ‖m 2‖ * (9 * M) :=
        mul_le_mul_of_nonneg_left huvw_bd (by positivity)
    _ = 9 * M * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring

/-- **Local Glaeser inequality** on a ball: if `a ≥ 0` is `C²` and `‖D² a y‖ ≤ B` on
`closedBall z₀ r`, then for every `t ∈ [0, r]`,
`‖D a z₀‖ * t ≤ a z₀ + (B / 2) * t²`. -/
theorem glaeser_ball_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} (ha : ContDiff ℝ 2 a) (hnn : ∀ y, 0 ≤ a y)
    {z₀ : E} {r B : ℝ} (hB : 0 ≤ B)
    (hD2 : ∀ y ∈ closedBall z₀ r, ‖iteratedFDeriv ℝ 2 a y‖ ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) :
    ‖fderiv ℝ a z₀‖ * t ≤ a z₀ + (B / 2) * t ^ 2 := by
  by_cases ht : t = 0
  · subst ht; simp [hnn z₀]
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  suffices h : ‖fderiv ℝ a z₀‖ ≤ (a z₀ + (B / 2) * t ^ 2) / t by
    exact (le_div_iff₀ ht_pos).1 h
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (by nlinarith [hnn z₀]) ht0) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnv.ne']
  have hdir : ∀ w : E, ‖w‖ = 1 → fderiv ℝ a z₀ w * t ≤ a z₀ + (B / 2) * t ^ 2 := by
    intro w hw
    have htb := taylor_line_bound (m := 1) (F := a) (by exact_mod_cast ha) z₀ ((-t) • w)
      (C_rem := B * t ^ 2) fun s hs ↦ by
        have hmem : z₀ + s • ((-t) • w) ∈ closedBall z₀ r := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, hw,
            mul_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1, abs_neg,
            abs_of_nonneg ht0]
          nlinarith [hs.2]
        have hle :=
          (iteratedFDeriv ℝ 2 a (z₀ + s • ((-t) • w))).le_opNorm (fun _ ↦ (-t) • w)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, hw, mul_one,
          Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (hD2 _ hmem) (sq_nonneg t))
    have hsum : ∑ k ∈ Finset.range 2,
        (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k a z₀ (fun _ ↦ (-t) • w) =
        a z₀ - t * fderiv ℝ a z₀ w := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
        iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, map_smul, smul_eq_mul]
      ring
    rw [hsum] at htb
    have habs : a (z₀ + (-t) • w) - (a z₀ - t * fderiv ℝ a z₀ w) ≤ B * t ^ 2 / 2 := by
      have h2f : ((1 + 1)! : ℝ) = 2 := by norm_num
      rw [h2f] at htb
      exact (le_abs_self _).trans htb
    linarith [hnn (z₀ + (-t) • w)]
  have h1 := hdir u hu
  have h2 := hdir (-u) (by simpa using hu)
  rw [map_neg] at h2
  have habs : |fderiv ℝ a z₀ u| * t ≤ a z₀ + (B / 2) * t ^ 2 := by
    rcases abs_cases (fderiv ℝ a z₀ u) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact h1
    · rw [heq]; linarith
  have hvu : fderiv ℝ a z₀ v = ‖v‖ * fderiv ℝ a z₀ u := by
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
    conv_lhs => rw [hv_eq]
    rw [map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hvu, abs_mul, abs_of_pos hnv, mul_comm ‖v‖ _,
    mul_le_mul_iff_left₀ hnv, le_div_iff₀ ht_pos]
  exact habs

end GlaeserAndPolarization

/-! ### Globally `1`-Lipschitz Fefferman–Phong scale function and trichotomy -/

section FeffermanPhongScale

/-- Universal Hessian threshold `δ₂ = 10⁻¹⁰` in the Fefferman–Phong trichotomy. -/
def fpDelta2 : ℝ := (10 : ℝ) ^ (-10 : ℤ)

/-- Universal elliptic threshold `δ₀ = 10⁻⁶⁰` in the Fefferman–Phong trichotomy. -/
def fpDelta0 : ℝ := (10 : ℝ) ^ (-60 : ℤ)

@[simp]
theorem fpDelta2_eq : fpDelta2 = (10 : ℝ) ^ (-10 : ℤ) := by rfl

@[simp]
theorem fpDelta0_eq : fpDelta0 = (10 : ℝ) ^ (-60 : ℤ) := by rfl

theorem fpDelta2_pos : 0 < fpDelta2 := by rw [fpDelta2_eq]; positivity

theorem fpDelta0_pos : 0 < fpDelta0 := by rw [fpDelta0_eq]; positivity

/-- The 4-term Fefferman–Phong scale function
`ρ(z) = max(1, (a(z)/M)^{1/4}, (‖Da(z)‖/M)^{1/3}, (‖D²a(z)‖/M)^{1/2},`
`‖D³a(z)‖/M)`. -/
def fpScale {n : ℕ} (a : CoordinateSpace (n + n) → ℝ) (M_sc : ℝ)
    (z : CoordinateSpace (n + n)) : ℝ :=
  max 1 (max ((a z / M_sc) ^ (1 / 4 : ℝ))
    (max ((‖fderiv ℝ a z‖ / M_sc) ^ (1 / 3 : ℝ))
      (max ((‖iteratedFDeriv ℝ 2 a z‖ / M_sc) ^ (1 / 2 : ℝ))
        (‖iteratedFDeriv ℝ 3 a z‖ / M_sc))))

@[simp]
theorem fpScale_apply {n : ℕ} (a : CoordinateSpace (n + n) → ℝ) (M_sc : ℝ)
    (z : CoordinateSpace (n + n)) :
    fpScale a M_sc z =
      max 1 (max ((a z / M_sc) ^ (1 / 4 : ℝ))
        (max ((‖fderiv ℝ a z‖ / M_sc) ^ (1 / 3 : ℝ))
          (max ((‖iteratedFDeriv ℝ 2 a z‖ / M_sc) ^ (1 / 2 : ℝ))
            (‖iteratedFDeriv ℝ 3 a z‖ / M_sc)))) := by rfl

theorem one_le_fpScale {n : ℕ} (a : CoordinateSpace (n + n) → ℝ) (M_sc : ℝ)
    (z : CoordinateSpace (n + n)) : 1 ≤ fpScale a M_sc z :=
  le_max_left _ _

theorem fpScale_pos {n : ℕ} (a : CoordinateSpace (n + n) → ℝ) (M_sc : ℝ)
    (z : CoordinateSpace (n + n)) : 0 < fpScale a M_sc z :=
  lt_of_lt_of_le zero_lt_one (one_le_fpScale a M_sc z)

private lemma le_mul_pow_of_rpow_le {x M ρ : ℝ} {k : ℕ} (hx : 0 ≤ x) (hM : 0 < M)
    (_hρ : 0 ≤ ρ) (hk : k ≠ 0) (h : (x / M) ^ (1 / (k : ℝ)) ≤ ρ) : x ≤ M * ρ ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have h1 : ((x / M) ^ (1 / (k : ℝ))) ^ k ≤ ρ ^ k :=
    pow_le_pow_left₀ (Real.rpow_nonneg (div_nonneg hx hM.le) _) h k
  rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (div_nonneg hx hM.le),
    one_div_mul_cancel hk_pos.ne', Real.rpow_one, div_le_iff₀ hM, mul_comm] at h1
  exact h1

private lemma rpow_le_of_le_mul_pow {x M R : ℝ} {k : ℕ} (hx : 0 ≤ x) (hM : 0 < M)
    (hR : 0 ≤ R) (hk : k ≠ 0) (h : x ≤ M * R ^ k) : (x / M) ^ (1 / (k : ℝ)) ≤ R := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hdiv : x / M ≤ R ^ k := by rw [div_le_iff₀ hM, mul_comm]; exact h
  calc (x / M) ^ (1 / (k : ℝ)) ≤ (R ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg hx hM.le) hdiv (by positivity)
    _ = R := by
        rw [← Real.rpow_natCast R k, ← Real.rpow_mul hR, mul_one_div_cancel hk_pos.ne',
          Real.rpow_one]

theorem val_le_fpScale {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc : ℝ} (hM : 0 < M_sc)
    (hnn : ∀ z, 0 ≤ a z) (z : CoordinateSpace (n + n)) :
    a z ≤ M_sc * (fpScale a M_sc z) ^ 4 := by
  refine le_mul_pow_of_rpow_le (hnn z) hM (fpScale_pos a M_sc z).le (by norm_num) ?_
  have h : (a z / M_sc) ^ (1 / (4 : ℝ)) ≤ fpScale a M_sc z :=
    (le_max_left _ _).trans (le_max_right 1 _)
  exact_mod_cast h

theorem norm_fderiv_le_fpScale {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc : ℝ}
    (hM : 0 < M_sc) (z : CoordinateSpace (n + n)) :
    ‖fderiv ℝ a z‖ ≤ M_sc * (fpScale a M_sc z) ^ 3 := by
  refine le_mul_pow_of_rpow_le (norm_nonneg _) hM (fpScale_pos a M_sc z).le (by norm_num) ?_
  have h : (‖fderiv ℝ a z‖ / M_sc) ^ (1 / (3 : ℝ)) ≤ fpScale a M_sc z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))
  exact_mod_cast h

theorem norm_iteratedFDeriv_two_le_fpScale {n : ℕ} {a : CoordinateSpace (n + n) → ℝ}
    {M_sc : ℝ} (hM : 0 < M_sc) (z : CoordinateSpace (n + n)) :
    ‖iteratedFDeriv ℝ 2 a z‖ ≤ M_sc * (fpScale a M_sc z) ^ 2 := by
  refine le_mul_pow_of_rpow_le (norm_nonneg _) hM (fpScale_pos a M_sc z).le (by norm_num) ?_
  have h : (‖iteratedFDeriv ℝ 2 a z‖ / M_sc) ^ (1 / (2 : ℝ)) ≤ fpScale a M_sc z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
  exact_mod_cast h

theorem norm_iteratedFDeriv_three_le_fpScale {n : ℕ} {a : CoordinateSpace (n + n) → ℝ}
    {M_sc : ℝ} (hM : 0 < M_sc) (z : CoordinateSpace (n + n)) :
    ‖iteratedFDeriv ℝ 3 a z‖ ≤ M_sc * fpScale a M_sc z := by
  have h : ‖iteratedFDeriv ℝ 3 a z‖ / M_sc ≤ fpScale a M_sc z :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
  rw [div_le_iff₀ hM, mul_comm] at h
  exact h

theorem norm_iteratedFDeriv_le_fpScale {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc : ℝ}
    (hM : 0 < M_sc) (hnn : ∀ z, 0 ≤ a z) {j : ℕ} (hj : j ≤ 3)
    (z : CoordinateSpace (n + n)) :
    ‖iteratedFDeriv ℝ j a z‖ ≤ M_sc * (fpScale a M_sc z) ^ (4 - j) := by
  interval_cases j
  · simpa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hnn z)] using val_le_fpScale hM hnn z
  · simpa [norm_iteratedFDeriv_one] using norm_fderiv_le_fpScale hM z
  · exact norm_iteratedFDeriv_two_le_fpScale hM z
  · simpa using norm_iteratedFDeriv_three_le_fpScale hM z

theorem fpScale_le_of_bounds {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc R : ℝ}
    (hM : 0 < M_sc) (hR : 1 ≤ R) (hnn : ∀ z, 0 ≤ a z) (z : CoordinateSpace (n + n))
    (hbd : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j a z‖ ≤ M_sc * R ^ (4 - j)) :
    fpScale a M_sc z ≤ R := by
  have hR0 : 0 ≤ R := by linarith
  rw [fpScale_apply]
  refine max_le hR (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · have h0 := hbd 0 (by omega)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hnn z)] at h0
    simpa using rpow_le_of_le_mul_pow (hnn z) hM hR0 (by norm_num) h0
  · have h1 := hbd 1 (by omega)
    rw [norm_iteratedFDeriv_one] at h1
    simpa using rpow_le_of_le_mul_pow (norm_nonneg _) hM hR0 (by norm_num) h1
  · have h2 := hbd 2 (by omega)
    simpa using rpow_le_of_le_mul_pow (norm_nonneg _) hM hR0 (by norm_num) h2
  · have h3 := hbd 3 (by omega)
    rw [div_le_iff₀ hM, mul_comm]; simpa using h3

/-- **Global `1`-Lipschitz property** of the Fefferman–Phong scale function:
`|fpScale a M_sc z - fpScale a M_sc w| ≤ ‖z - w‖`. -/
theorem fpScale_lipschitz {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc : ℝ}
    (ha : ContDiff ℝ 4 a) (hnn : ∀ z, 0 ≤ a z) (hM : 0 < M_sc)
    (hD4 : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc) (z w : CoordinateSpace (n + n)) :
    |fpScale a M_sc z - fpScale a M_sc w| ≤ ‖z - w‖ := by
  have hone : ∀ u v : CoordinateSpace (n + n),
      fpScale a M_sc u ≤ fpScale a M_sc v + ‖u - v‖ := fun u v ↦ by
    set ρ := fpScale a M_sc v
    set d := u - v
    have hρ1 : 1 ≤ ρ := one_le_fpScale a M_sc v
    refine fpScale_le_of_bounds hM (by linarith [norm_nonneg d]) hnn u fun j hj ↦ ?_
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    let F : CoordinateSpace (n + n) → ℝ := fun y ↦ iteratedFDeriv ℝ j a y m
    have hF_cd : ContDiff ℝ (((3 - j) + 1 : ℕ) : ℕ∞) F := by
      have hj_eq : ((3 - j) + 1 : ℕ) = 4 - j := by omega
      rw [hj_eq]
      exact (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin j ↦ CoordinateSpace (n + n)) ℝ m).contDiff.comp
        (ha.iteratedFDeriv_right (m := (4 - j : ℕ)) (by norm_cast; omega))
    have hF_bd : ∀ k ≤ 4 - j, ∀ y,
        ‖iteratedFDeriv ℝ k F y‖ ≤
          ‖iteratedFDeriv ℝ (k + j) a y‖ * ∏ i : Fin j, ‖m i‖ := fun k hk y ↦ by
      let L : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ CoordinateSpace (n + n)) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ CoordinateSpace (n + n)) ℝ m
      have hL : ‖L‖ ≤ ∏ i : Fin j, ‖m i‖ := by
        refine L.opNorm_le_bound (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) fun M ↦ ?_
        simpa [L, mul_comm] using M.le_opNorm m
      have hdm : ContDiff ℝ (k : ℕ∞) (iteratedFDeriv ℝ j a) := by
        have hkj4 : k + j ≤ 4 := by omega
        exact ha.iteratedFDeriv_right (m := (k : ℕ)) (by exact_mod_cast hkj4)
      have hcomp : F = L ∘ iteratedFDeriv ℝ j a := rfl
      rw [hcomp]
      calc ‖iteratedFDeriv ℝ k (L ∘ iteratedFDeriv ℝ j a) y‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ j a) y‖ :=
            L.norm_iteratedFDeriv_comp_left hdm.contDiffAt le_rfl
        _ = ‖L‖ * ‖iteratedFDeriv ℝ (k + j) a y‖ := by rw [norm_iteratedFDeriv_iteratedFDeriv]
        _ ≤ (∏ i : Fin j, ‖m i‖) * ‖iteratedFDeriv ℝ (k + j) a y‖ :=
            mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (k + j) a y‖ * ∏ i : Fin j, ‖m i‖ := mul_comm _ _
    have htb := taylor_line_bound (m := 3 - j) (F := F) hF_cd v d
      (C_rem := M_sc * (∏ i : Fin j, ‖m i‖) * ‖d‖ ^ (4 - j)) fun t _ ↦ by
        have hle := (iteratedFDeriv ℝ ((3 - j) + 1) F (v + t • d)).le_opNorm (fun _ ↦ d)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hle
        have h4 : (3 - j) + 1 = 4 - j := by omega
        have h4j : 4 - j + j = 4 := by omega
        calc |iteratedFDeriv ℝ ((3 - j) + 1) F (v + t • d) (fun _ ↦ d)|
            ≤ ‖iteratedFDeriv ℝ ((3 - j) + 1) F (v + t • d)‖ *
                ‖d‖ ^ ((3 - j) + 1) := hle
          _ ≤ (‖iteratedFDeriv ℝ ((3 - j) + 1 + j) a (v + t • d)‖ *
                ∏ i : Fin j, ‖m i‖) *
                ‖d‖ ^ ((3 - j) + 1) :=
              mul_le_mul_of_nonneg_right (hF_bd _ (by omega) _) (pow_nonneg (norm_nonneg d) _)
          _ ≤ (M_sc * ∏ i : Fin j, ‖m i‖) * ‖d‖ ^ (4 - j) := by
              rw [h4, h4j]
              gcongr
              exact hD4 (v + t • d)
    have hFu : F (v + d) = iteratedFDeriv ℝ j a u m := by simp [F, d]
    rw [hFu] at htb
    have h4_eq : (3 - j) + 1 = 4 - j := by omega
    have htri : |iteratedFDeriv ℝ j a u m| ≤
        (∑ k ∈ Finset.range (4 - j),
          (k ! : ℝ)⁻¹ * |iteratedFDeriv ℝ k F v (fun _ ↦ d)|) +
        M_sc * (∏ i : Fin j, ‖m i‖) * ‖d‖ ^ (4 - j) / ((4 - j)! : ℝ) := by
      set S_t := ∑ k ∈ Finset.range ((3 - j) + 1),
        (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k F v (fun _ ↦ d)
      have h1 : |iteratedFDeriv ℝ j a u m| ≤
          |S_t| + |iteratedFDeriv ℝ j a u m - S_t| := by
        simpa using abs_add_le S_t (iteratedFDeriv ℝ j a u m - S_t)
      have h2 : |∑ k ∈ Finset.range (4 - j),
            (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k F v (fun _ ↦ d)| ≤
          ∑ k ∈ Finset.range (4 - j),
            (k ! : ℝ)⁻¹ * |iteratedFDeriv ℝ k F v (fun _ ↦ d)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_of_pos (by positivity)]
      dsimp only [S_t] at h1 htb
      rw [h4_eq] at h1 htb
      linarith
    have hprod_nn : 0 ≤ ∏ i : Fin j, ‖m i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    have hterm_le : ∀ k ∈ Finset.range (4 - j),
        (k ! : ℝ)⁻¹ * |iteratedFDeriv ℝ k F v (fun _ ↦ d)| ≤
          (M_sc * ∏ i : Fin j, ‖m i‖) *
            (((4 - j).choose k : ℝ) * ρ ^ (4 - j - k) * ‖d‖ ^ k) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hle := (iteratedFDeriv ℝ k F v).le_opNorm (fun _ ↦ d)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at hle
      have hkj : k + j ≤ 3 := by omega
      have hfac : (k ! : ℝ)⁻¹ ≤ ((4 - j).choose k : ℝ) := by
        have h1 : (k ! : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
        have h2 : (1 : ℝ) ≤ ((4 - j).choose k : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k ≤ 4 - j)
        exact h1.trans h2
      have hkj_sub : 4 - (k + j) = 4 - j - k := by omega
      calc (k ! : ℝ)⁻¹ * |iteratedFDeriv ℝ k F v (fun _ ↦ d)|
          ≤ (k ! : ℝ)⁻¹ * (‖iteratedFDeriv ℝ k F v‖ * ‖d‖ ^ k) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ (k ! : ℝ)⁻¹ *
              ((‖iteratedFDeriv ℝ (k + j) a v‖ * ∏ i : Fin j, ‖m i‖) * ‖d‖ ^ k) := by
            gcongr; exact hF_bd k (by omega) v
        _ ≤ (k ! : ℝ)⁻¹ *
              ((M_sc * ρ ^ (4 - j - k) * ∏ i : Fin j, ‖m i‖) * ‖d‖ ^ k) := by
            gcongr
            rw [← hkj_sub]
            exact norm_iteratedFDeriv_le_fpScale (a := a) hM hnn hkj v
        _ = (M_sc * ∏ i : Fin j, ‖m i‖) *
              ((k ! : ℝ)⁻¹ * ρ ^ (4 - j - k) * ‖d‖ ^ k) := by ring
        _ ≤ (M_sc * ∏ i : Fin j, ‖m i‖) *
              (((4 - j).choose k : ℝ) * ρ ^ (4 - j - k) * ‖d‖ ^ k) := by
            gcongr
    have hrem_le : M_sc * (∏ i : Fin j, ‖m i‖) * ‖d‖ ^ (4 - j) / ((4 - j)! : ℝ) ≤
        (M_sc * ∏ i : Fin j, ‖m i‖) *
          (((4 - j).choose (4 - j) : ℝ) * ρ ^ (4 - j - (4 - j)) * ‖d‖ ^ (4 - j)) := by
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
      rw [div_le_iff₀ (by positivity)]
      have hf1 : (1 : ℝ) ≤ ((4 - j)! : ℝ) := by exact_mod_cast Nat.factorial_pos (4 - j)
      have hnn_term : 0 ≤ M_sc * (∏ i : Fin j, ‖m i‖) * ‖d‖ ^ (4 - j) := by positivity
      nlinarith
    have hbinom : (∑ k ∈ Finset.range (4 - j + 1),
        ((4 - j).choose k : ℝ) * ρ ^ (4 - j - k) * ‖d‖ ^ k) = (ρ + ‖d‖) ^ (4 - j) := by
      rw [add_comm ρ ‖d‖, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Real.norm_eq_abs]
    calc |iteratedFDeriv ℝ j a u m|
        ≤ (∑ k ∈ Finset.range (4 - j),
            (M_sc * ∏ i : Fin j, ‖m i‖) *
              (((4 - j).choose k : ℝ) * ρ ^ (4 - j - k) * ‖d‖ ^ k)) +
          (M_sc * ∏ i : Fin j, ‖m i‖) *
            (((4 - j).choose (4 - j) : ℝ) * ρ ^ (4 - j - (4 - j)) * ‖d‖ ^ (4 - j)) := by
          linarith [Finset.sum_le_sum hterm_le]
      _ = (M_sc * ∏ i : Fin j, ‖m i‖) *
            (∑ k ∈ Finset.range (4 - j + 1),
              ((4 - j).choose k : ℝ) * ρ ^ (4 - j - k) * ‖d‖ ^ k) := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
      _ = M_sc * (ρ + ‖d‖) ^ (4 - j) * ∏ i : Fin j, ‖m i‖ := by rw [hbinom]; ring
  rw [abs_le]
  constructor
  · have h := hone w z
    rw [norm_sub_rev] at h
    linarith
  · linarith [hone z w]

/-- Slow variation of `fpScale` on `B(z₀, ρ₀ / 2)`. -/
theorem fpScale_slow_variation {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc : ℝ}
    (ha : ContDiff ℝ 4 a) (hnn : ∀ z, 0 ≤ a z) (hM : 0 < M_sc)
    (hD4 : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc) {z₀ z : CoordinateSpace (n + n)}
    (hz : ‖z - z₀‖ ≤ (1 / 2 : ℝ) * fpScale a M_sc z₀) :
    (1 / 2 : ℝ) * fpScale a M_sc z₀ ≤ fpScale a M_sc z ∧
      fpScale a M_sc z ≤ (3 / 2 : ℝ) * fpScale a M_sc z₀ := by
  have hlip := fpScale_lipschitz ha hnn hM hD4 z z₀
  rw [abs_le] at hlip
  constructor <;> linarith

/-- Tight Glaeser gradient bound when `a z₀ < fpDelta0 * M_sc * ρ₀⁴`. -/
theorem norm_fderiv_small_of_val_lt {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc : ℝ}
    (ha : ContDiff ℝ 4 a) (hnn : ∀ z, 0 ≤ a z) (hM : 0 < M_sc)
    (hD4 : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc) {z₀ : CoordinateSpace (n + n)}
    (hval : a z₀ < fpDelta0 * M_sc * (fpScale a M_sc z₀) ^ 4) :
    ‖fderiv ℝ a z₀‖ ≤
      3 * (10 : ℝ) ^ (-30 : ℤ) * M_sc * (fpScale a M_sc z₀) ^ 3 := by
  set ρ₀ := fpScale a M_sc z₀
  have hρ₀ : 0 < ρ₀ := fpScale_pos a M_sc z₀
  have hD2_ball : ∀ y ∈ closedBall z₀ ρ₀,
      ‖iteratedFDeriv ℝ 2 a y‖ ≤ 4 * M_sc * ρ₀ ^ 2 := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm] at hy
    have hρy : fpScale a M_sc y ≤ 2 * ρ₀ := by
      have hlip := fpScale_lipschitz ha hnn hM hD4 y z₀
      rw [abs_le] at hlip
      linarith
    calc ‖iteratedFDeriv ℝ 2 a y‖ ≤ M_sc * (fpScale a M_sc y) ^ 2 :=
          norm_iteratedFDeriv_two_le_fpScale hM y
      _ ≤ M_sc * (2 * ρ₀) ^ 2 := by
          gcongr
          exact (fpScale_pos a M_sc y).le
      _ = 4 * M_sc * ρ₀ ^ 2 := by ring
  let t : ℝ := ‖fderiv ℝ a z₀‖ / (4 * M_sc * ρ₀ ^ 2)
  have ht0 : 0 ≤ t := by positivity
  have htr : t ≤ ρ₀ := by
    rw [div_le_iff₀ (by positivity)]
    calc ‖fderiv ℝ a z₀‖ ≤ M_sc * ρ₀ ^ 3 := norm_fderiv_le_fpScale hM z₀
      _ ≤ ρ₀ * (4 * M_sc * ρ₀ ^ 2) := by nlinarith [hM, pow_pos hρ₀ 3]
  have hgl := glaeser_ball_ineq (ha.of_le (by norm_num)) hnn (by positivity) hD2_ball ht0 htr
  have hsq : ‖fderiv ℝ a z₀‖ ^ 2 ≤ 8 * M_sc * ρ₀ ^ 2 * a z₀ := by
    have hpos : 0 < 4 * M_sc * ρ₀ ^ 2 := by positivity
    have hsimp : ‖fderiv ℝ a z₀‖ * t - (4 * M_sc * ρ₀ ^ 2 / 2) * t ^ 2 =
        ‖fderiv ℝ a z₀‖ ^ 2 / (8 * M_sc * ρ₀ ^ 2) := by
      dsimp only [t]; field_simp [hpos.ne']; ring
    have hdiv : ‖fderiv ℝ a z₀‖ ^ 2 / (8 * M_sc * ρ₀ ^ 2) ≤ a z₀ := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at hdiv
  have hsq2 : ‖fderiv ℝ a z₀‖ ^ 2 ≤
      (3 * (10 : ℝ) ^ (-30 : ℤ) * M_sc * ρ₀ ^ 3) ^ 2 := by
    have hnum : 8 * fpDelta0 ≤ (3 * (10 : ℝ) ^ (-30 : ℤ)) ^ 2 := by
      rw [fpDelta0_eq]; norm_num
    calc ‖fderiv ℝ a z₀‖ ^ 2 ≤ 8 * M_sc * ρ₀ ^ 2 * (fpDelta0 * M_sc * ρ₀ ^ 4) :=
          hsq.trans (mul_le_mul_of_nonneg_left hval.le (by positivity))
      _ = (8 * fpDelta0) * (M_sc * ρ₀ ^ 3) ^ 2 := by ring
      _ ≤ (3 * (10 : ℝ) ^ (-30 : ℤ)) ^ 2 * (M_sc * ρ₀ ^ 3) ^ 2 := by
          exact mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
      _ = (3 * (10 : ℝ) ^ (-30 : ℤ) * M_sc * ρ₀ ^ 3) ^ 2 := by ring
  nlinarith [norm_nonneg (fderiv ℝ a z₀),
    show 0 ≤ 3 * (10 : ℝ) ^ (-30 : ℤ) * M_sc * ρ₀ ^ 3 by positivity]

/-- **Fefferman–Phong trichotomy**: whenever `fpScale a M_sc z₀ > 1`, either the symbol is
elliptic (`a z₀ ≥ fpDelta0 * M_sc * ρ₀⁴`) or the Hessian is nondegenerate
(`‖D² a z₀‖ ≥ fpDelta2 * M_sc * ρ₀²`). -/
theorem fpScale_trichotomy {n : ℕ} {a : CoordinateSpace (n + n) → ℝ} {M_sc : ℝ}
    (ha : ContDiff ℝ 4 a) (hnn : ∀ z, 0 ≤ a z) (hM : 0 < M_sc)
    (hD4 : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc) {z₀ : CoordinateSpace (n + n)}
    (hgt : 1 < fpScale a M_sc z₀) :
    fpDelta0 * M_sc * (fpScale a M_sc z₀) ^ 4 ≤ a z₀ ∨
      fpDelta2 * M_sc * (fpScale a M_sc z₀) ^ 2 ≤ ‖iteratedFDeriv ℝ 2 a z₀‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hval, hD2⟩ := hcon
  set ρ₀ := fpScale a M_sc z₀
  have hρ₀ : 0 < ρ₀ := fpScale_pos a M_sc z₀
  have hD1 : ‖fderiv ℝ a z₀‖ ≤ 3 * (10 : ℝ) ^ (-30 : ℤ) * M_sc * ρ₀ ^ 3 :=
    norm_fderiv_small_of_val_lt ha hnn hM hD4 hval
  -- Show the 4-term max in `fpScale` must be achieved by the 3rd derivative term.
  have hD3_eq : ‖iteratedFDeriv ℝ 3 a z₀‖ = M_sc * ρ₀ := by
    have hle := norm_iteratedFDeriv_three_le_fpScale (a := a) hM z₀
    have h0lt : (a z₀ / M_sc) ^ (1 / 4 : ℝ) < ρ₀ := by
      have hdiv : a z₀ / M_sc < ρ₀ ^ 4 := by
        rw [div_lt_iff₀ hM]
        have hd : fpDelta0 < 1 := by rw [fpDelta0_eq]; norm_num
        nlinarith [mul_pos hM (pow_pos hρ₀ 4)]
      calc (a z₀ / M_sc) ^ (1 / 4 : ℝ) < (ρ₀ ^ 4) ^ (1 / 4 : ℝ) :=
            Real.rpow_lt_rpow (div_nonneg (hnn z₀) hM.le) hdiv (by norm_num)
        _ = ρ₀ := by
            rw [← Real.rpow_natCast ρ₀ 4, ← Real.rpow_mul hρ₀.le]; norm_num
    have h1lt : (‖fderiv ℝ a z₀‖ / M_sc) ^ (1 / 3 : ℝ) < ρ₀ := by
      have hdiv : ‖fderiv ℝ a z₀‖ / M_sc < ρ₀ ^ 3 := by
        rw [div_lt_iff₀ hM]
        have hd : 3 * (10 : ℝ) ^ (-30 : ℤ) < 1 := by norm_num
        nlinarith [mul_pos hM (pow_pos hρ₀ 3)]
      calc (‖fderiv ℝ a z₀‖ / M_sc) ^ (1 / 3 : ℝ) < (ρ₀ ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow (div_nonneg (norm_nonneg _) hM.le) hdiv (by norm_num)
        _ = ρ₀ := by
            rw [← Real.rpow_natCast ρ₀ 3, ← Real.rpow_mul hρ₀.le]; norm_num
    have h2lt : (‖iteratedFDeriv ℝ 2 a z₀‖ / M_sc) ^ (1 / 2 : ℝ) < ρ₀ := by
      have hdiv : ‖iteratedFDeriv ℝ 2 a z₀‖ / M_sc < ρ₀ ^ 2 := by
        rw [div_lt_iff₀ hM]
        have hd : fpDelta2 < 1 := by rw [fpDelta2_eq]; norm_num
        nlinarith [mul_pos hM (pow_pos hρ₀ 2)]
      calc (‖iteratedFDeriv ℝ 2 a z₀‖ / M_sc) ^ (1 / 2 : ℝ)
          < (ρ₀ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow (div_nonneg (norm_nonneg _) hM.le) hdiv (by norm_num)
        _ = ρ₀ := by
            rw [← Real.rpow_natCast ρ₀ 2, ← Real.rpow_mul hρ₀.le]; norm_num
    have hge : M_sc * ρ₀ ≤ ‖iteratedFDeriv ℝ 3 a z₀‖ := by
      by_contra hlt
      push Not at hlt
      have h3lt : ‖iteratedFDeriv ℝ 3 a z₀‖ / M_sc < ρ₀ := by
        rw [div_lt_iff₀ hM, mul_comm]; exact hlt
      have hmax : fpScale a M_sc z₀ < ρ₀ := by
        rw [fpScale_apply]
        exact max_lt hgt (max_lt h0lt (max_lt h1lt (max_lt h2lt h3lt)))
      exact lt_irrefl ρ₀ hmax
    linarith
  -- By 7-term polarization, pick unit `v` with `D³ a z₀ ![v, v, v] ≤ -(1/10) M_sc ρ₀`.
  have hex_v : ∃ v : CoordinateSpace (n + n), ‖v‖ = 1 ∧
      iteratedFDeriv ℝ 3 a z₀ ![v, v, v] ≤ -(1 / 10 : ℝ) * M_sc * ρ₀ := by
    have hex_abs : ∃ v : CoordinateSpace (n + n), ‖v‖ = 1 ∧
        (1 / 10 : ℝ) * M_sc * ρ₀ < |iteratedFDeriv ℝ 3 a z₀ ![v, v, v]| := by
      by_contra hall
      push Not at hall
      have hbd := norm_symm_trilinear_le_nine_diag (iteratedFDeriv ℝ 3 a z₀)
        (fun u v w ↦ iteratedFDeriv_three_swap01 (ha.of_le (by norm_num)) z₀ u v w)
        (fun u v w ↦ iteratedFDeriv_three_swap12 (ha.of_le (by norm_num)) z₀ u v w)
        (by positivity) hall
      rw [hD3_eq] at hbd
      nlinarith [mul_pos hM hρ₀]
    obtain ⟨v, hv, hgt_v⟩ := hex_abs
    rcases le_or_gt (iteratedFDeriv ℝ 3 a z₀ ![v, v, v]) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at hgt_v
      exact ⟨v, hv, by linarith⟩
    · rw [abs_of_pos hpos] at hgt_v
      refine ⟨-v, by simpa using hv, ?_⟩
      have hneg_v : iteratedFDeriv ℝ 3 a z₀ ![-v, -v, -v] =
          -iteratedFDeriv ℝ 3 a z₀ ![v, v, v] := by
        have hsm : ![-v, -v, -v] = fun i : Fin 3 ↦ (-1 : ℝ) • (![v, v, v] i) := by
          funext i; fin_cases i <;> simp
        rw [hsm, (iteratedFDeriv ℝ 3 a z₀).map_smul_univ]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      rw [hneg_v]; linarith
  obtain ⟨v, hv, hD3v⟩ := hex_v
  -- Evaluate 4th-order Taylor at `z₀ + (ρ₀ / 5) • v` to contradict `a ≥ 0`.
  set η : ℝ := ρ₀ / 5
  have hη : 0 < η := by positivity
  have htb := taylor_line_bound (m := 3) (F := a) (by exact_mod_cast ha) z₀ (η • v)
    (C_rem := M_sc * η ^ 4) fun t _ ↦ by
      have hle := (iteratedFDeriv ℝ 4 a (z₀ + t • (η • v))).le_opNorm (fun _ ↦ η • v)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, hv, mul_one,
        Real.norm_eq_abs, abs_of_pos hη] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (hD4 _) (by positivity))
  have hsum : ∑ k ∈ Finset.range 4,
        (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k a z₀ (fun _ ↦ η • v) =
      a z₀ + η * fderiv ℝ a z₀ v + (η ^ 2 / 2) * iteratedFDeriv ℝ 2 a z₀ ![v, v] +
      (η ^ 3 / 6) * iteratedFDeriv ℝ 3 a z₀ ![v, v, v] := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : iteratedFDeriv ℝ 0 a z₀ (fun _ ↦ η • v) = a z₀ :=
      iteratedFDeriv_zero_apply _
    have h1 : iteratedFDeriv ℝ 1 a z₀ (fun _ ↦ η • v) = η * fderiv ℝ a z₀ v := by
      rw [iteratedFDeriv_one_apply, map_smul, smul_eq_mul]
    have h2 : iteratedFDeriv ℝ 2 a z₀ (fun _ ↦ η • v) =
        η ^ 2 * iteratedFDeriv ℝ 2 a z₀ ![v, v] := by
      have heq : (fun _ : Fin 2 ↦ η • v) = fun i : Fin 2 ↦ η • (![v, v] i) := by
        funext i; fin_cases i <;> rfl
      rw [heq, (iteratedFDeriv ℝ 2 a z₀).map_smul_univ]; simp [smul_eq_mul]
    have h3 : iteratedFDeriv ℝ 3 a z₀ (fun _ ↦ η • v) =
        η ^ 3 * iteratedFDeriv ℝ 3 a z₀ ![v, v, v] := by
      have heq : (fun _ : Fin 3 ↦ η • v) = fun i : Fin 3 ↦ η • (![v, v, v] i) := by
        funext i; fin_cases i <;> rfl
      rw [heq, (iteratedFDeriv ℝ 3 a z₀).map_smul_univ]; simp [smul_eq_mul]
    rw [h0, h1, h2, h3]
    norm_num [Nat.factorial]
    ring
  rw [hsum] at htb
  have h4f : ((3 + 1)! : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4f] at htb
  have h1_bd : fderiv ℝ a z₀ v ≤ 3 * (10 : ℝ) ^ (-30 : ℤ) * M_sc * ρ₀ ^ 3 := by
    have h := (fderiv ℝ a z₀).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans hD1)
  have h2_bd : iteratedFDeriv ℝ 2 a z₀ ![v, v] ≤ fpDelta2 * M_sc * ρ₀ ^ 2 := by
    have h := (iteratedFDeriv ℝ 2 a z₀).le_opNorm ![v, v]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hv, mul_one,
      Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans hD2.le)
  have hupper : a (z₀ + η • v) ≤
      (fpDelta0 + (1 / 5 : ℝ) * (3 * (10 : ℝ) ^ (-30 : ℤ)) + (1 / 50 : ℝ) * fpDelta2 -
        (1 / 7500 : ℝ) + (1 / 15000 : ℝ)) * (M_sc * ρ₀ ^ 4) := by
    have hrem := (le_abs_self _).trans htb
    have h1m : η * fderiv ℝ a z₀ v ≤
        (1 / 5 : ℝ) * (3 * (10 : ℝ) ^ (-30 : ℤ)) * (M_sc * ρ₀ ^ 4) := by
      have h1eq : η * (3 * (10 : ℝ) ^ (-30 : ℤ) * M_sc * ρ₀ ^ 3) =
          (1 / 5 : ℝ) * (3 * (10 : ℝ) ^ (-30 : ℤ)) * (M_sc * ρ₀ ^ 4) := by dsimp [η]; ring
      exact (mul_le_mul_of_nonneg_left h1_bd hη.le).trans_eq h1eq
    have h2m : (η ^ 2 / 2) * iteratedFDeriv ℝ 2 a z₀ ![v, v] ≤
        (1 / 50 : ℝ) * fpDelta2 * (M_sc * ρ₀ ^ 4) := by
      have h2eq : (η ^ 2 / 2) * (fpDelta2 * M_sc * ρ₀ ^ 2) =
          (1 / 50 : ℝ) * fpDelta2 * (M_sc * ρ₀ ^ 4) := by dsimp [η]; ring
      exact (mul_le_mul_of_nonneg_left h2_bd (by positivity : 0 ≤ η ^ 2 / 2)).trans_eq h2eq
    have h3m : (η ^ 3 / 6) * iteratedFDeriv ℝ 3 a z₀ ![v, v, v] ≤
        -(1 / 7500 : ℝ) * (M_sc * ρ₀ ^ 4) := by
      have h3eq : (η ^ 3 / 6) * (-(1 / 10 : ℝ) * M_sc * ρ₀) =
          -(1 / 7500 : ℝ) * (M_sc * ρ₀ ^ 4) := by dsimp [η]; ring
      exact (mul_le_mul_of_nonneg_left hD3v (by positivity : 0 ≤ η ^ 3 / 6)).trans_eq h3eq
    have h4m : M_sc * η ^ 4 / 24 = (1 / 15000 : ℝ) * (M_sc * ρ₀ ^ 4) := by
      dsimp [η]; ring
    linarith
  have hneg_coeff : fpDelta0 + (1 / 5 : ℝ) * (3 * (10 : ℝ) ^ (-30 : ℤ)) +
      (1 / 50 : ℝ) * fpDelta2 - (1 / 7500 : ℝ) + (1 / 15000 : ℝ) < 0 := by
    rw [fpDelta0_eq, fpDelta2_eq]; norm_num
  have hlt0 : a (z₀ + η • v) < 0 :=
    hupper.trans_lt (mul_neg_of_neg_of_pos hneg_coeff (mul_pos hM (pow_pos hρ₀ 4)))
  linarith [hnn (z₀ + η • v)]

/-- **Positive Hessian direction** in Case 2 of the Fefferman–Phong trichotomy:
if `a z₀ < fpDelta0 * M_sc * ρ₀⁴` and `‖D² a z₀‖ ≥ fpDelta2 * M_sc * ρ₀²`, then there is
a unit vector `v` with `D² a z₀ ![v, v] ≥ (1 / 3) * fpDelta2 * M_sc * ρ₀²`. -/
theorem exists_unit_hessian_pos_of_small_val {n : ℕ} {a : CoordinateSpace (n + n) → ℝ}
    {M_sc : ℝ} (ha : ContDiff ℝ 4 a) (hnn : ∀ z, 0 ≤ a z) (hM : 0 < M_sc)
    (hD4 : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc) {z₀ : CoordinateSpace (n + n)}
    (hval : a z₀ < fpDelta0 * M_sc * (fpScale a M_sc z₀) ^ 4)
    (hD2 : fpDelta2 * M_sc * (fpScale a M_sc z₀) ^ 2 ≤ ‖iteratedFDeriv ℝ 2 a z₀‖) :
    ∃ v : CoordinateSpace (n + n), ‖v‖ = 1 ∧
      (1 / 3 : ℝ) * fpDelta2 * M_sc * (fpScale a M_sc z₀) ^ 2 ≤
        iteratedFDeriv ℝ 2 a z₀ ![v, v] := by
  set ρ₀ := fpScale a M_sc z₀
  have hρ₀ : 0 < ρ₀ := fpScale_pos a M_sc z₀
  -- First show `D² a z₀ ![v, v] ≥ -(1 / 10) * fpDelta2 * M_sc * ρ₀²` for EVERY unit `v`
  -- by averaging 4th-order Taylor at `z₀ ± t • v` (`t = 10⁻⁵ * ρ₀`).
  have hlower : ∀ v : CoordinateSpace (n + n), ‖v‖ = 1 →
      -(1 / 10 : ℝ) * fpDelta2 * M_sc * ρ₀ ^ 2 ≤
        iteratedFDeriv ℝ 2 a z₀ ![v, v] := fun v hv ↦ by
    set t : ℝ := (10 : ℝ) ^ (-5 : ℤ) * ρ₀
    have ht : 0 < t := by positivity
    have htail : ∀ s : ℝ, |s| = t →
        a (z₀ + s • v) ≤ a z₀ + s * fderiv ℝ a z₀ v +
          (s ^ 2 / 2) * iteratedFDeriv ℝ 2 a z₀ ![v, v] +
          (s ^ 3 / 6) * iteratedFDeriv ℝ 3 a z₀ ![v, v, v] +
          M_sc * t ^ 4 / 24 := fun s hs ↦ by
      have htb := taylor_line_bound (m := 3) (F := a) (by exact_mod_cast ha) z₀ (s • v)
        (C_rem := M_sc * t ^ 4) fun τ _ ↦ by
          have hle :=
            (iteratedFDeriv ℝ 4 a (z₀ + τ • (s • v))).le_opNorm (fun _ ↦ s • v)
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul, hv, mul_one,
            Real.norm_eq_abs, hs] at hle
          exact hle.trans (mul_le_mul_of_nonneg_right (hD4 _) (by positivity))
      have hsum : ∑ k ∈ Finset.range 4,
            (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k a z₀ (fun _ ↦ s • v) =
          a z₀ + s * fderiv ℝ a z₀ v + (s ^ 2 / 2) * iteratedFDeriv ℝ 2 a z₀ ![v, v] +
          (s ^ 3 / 6) * iteratedFDeriv ℝ 3 a z₀ ![v, v, v] := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        have h0 : iteratedFDeriv ℝ 0 a z₀ (fun _ ↦ s • v) = a z₀ :=
          iteratedFDeriv_zero_apply _
        have h1 : iteratedFDeriv ℝ 1 a z₀ (fun _ ↦ s • v) = s * fderiv ℝ a z₀ v := by
          rw [iteratedFDeriv_one_apply, map_smul, smul_eq_mul]
        have h2 : iteratedFDeriv ℝ 2 a z₀ (fun _ ↦ s • v) =
            s ^ 2 * iteratedFDeriv ℝ 2 a z₀ ![v, v] := by
          have heq : (fun _ : Fin 2 ↦ s • v) = fun i : Fin 2 ↦ s • (![v, v] i) := by
            funext i; fin_cases i <;> rfl
          rw [heq, (iteratedFDeriv ℝ 2 a z₀).map_smul_univ]; simp [smul_eq_mul]
        have h3 : iteratedFDeriv ℝ 3 a z₀ (fun _ ↦ s • v) =
            s ^ 3 * iteratedFDeriv ℝ 3 a z₀ ![v, v, v] := by
          have heq : (fun _ : Fin 3 ↦ s • v) = fun i : Fin 3 ↦ s • (![v, v, v] i) := by
            funext i; fin_cases i <;> rfl
          rw [heq, (iteratedFDeriv ℝ 3 a z₀).map_smul_univ]; simp [smul_eq_mul]
        rw [h0, h1, h2, h3]
        norm_num [Nat.factorial]
        ring
      have h4f : ((3 + 1)! : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hsum, h4f] at htb
      linarith [(le_abs_self _).trans htb]
    have hp := htail t (abs_of_pos ht)
    have hm := htail (-t) (by rw [abs_neg, abs_of_pos ht])
    have havg : 0 ≤ 2 * a z₀ + t ^ 2 * iteratedFDeriv ℝ 2 a z₀ ![v, v] +
        M_sc * t ^ 4 / 12 := by
      have h1 : 0 ≤ a (z₀ + t • v) + a (z₀ + (-t) • v) := add_nonneg (hnn _) (hnn _)
      linarith
    have hnum : 2 * fpDelta0 + ((10 : ℝ) ^ (-5 : ℤ)) ^ 4 / 12 ≤
        (1 / 10 : ℝ) * fpDelta2 * ((10 : ℝ) ^ (-5 : ℤ)) ^ 2 := by
      rw [fpDelta0_eq, fpDelta2_eq]; norm_num
    have hmul : 2 * a z₀ + M_sc * t ^ 4 / 12 ≤
        (1 / 10 : ℝ) * fpDelta2 * M_sc * ρ₀ ^ 2 * t ^ 2 := by
      have h1 : 2 * a z₀ + M_sc * t ^ 4 / 12 ≤
          (2 * fpDelta0 + ((10 : ℝ) ^ (-5 : ℤ)) ^ 4 / 12) * (M_sc * ρ₀ ^ 4) := by
        have ht4 : M_sc * t ^ 4 / 12 =
            (((10 : ℝ) ^ (-5 : ℤ)) ^ 4 / 12) * (M_sc * ρ₀ ^ 4) := by
          dsimp [t]; ring
        linarith
      have h2 : ((1 / 10 : ℝ) * fpDelta2 * ((10 : ℝ) ^ (-5 : ℤ)) ^ 2) * (M_sc * ρ₀ ^ 4) =
          (1 / 10 : ℝ) * fpDelta2 * M_sc * ρ₀ ^ 2 * t ^ 2 := by
        dsimp [t]; ring
      nlinarith [mul_le_mul_of_nonneg_right hnum (mul_pos hM (pow_pos hρ₀ 4)).le]
    nlinarith [sq_pos_of_pos ht]
  -- By bilinear polarization, pick `v` with `|D² a z₀ ![v, v]| > (1 / 3) * fpDelta2 * M_sc * ρ₀²`.
  have hex_abs : ∃ v : CoordinateSpace (n + n), ‖v‖ = 1 ∧
      (1 / 3 : ℝ) * fpDelta2 * M_sc * ρ₀ ^ 2 < |iteratedFDeriv ℝ 2 a z₀ ![v, v]| := by
    by_contra hall
    push Not at hall
    have hbd := norm_symm_bilinear_le_two_diag (iteratedFDeriv ℝ 2 a z₀)
      (fun u v ↦ iteratedFDeriv_two_symm (ha.of_le (by norm_num)) z₀ u v)
      (by have := fpDelta2_pos; positivity) hall
    have hpos : 0 < fpDelta2 * M_sc * ρ₀ ^ 2 :=
      mul_pos (mul_pos fpDelta2_pos hM) (sq_pos_of_pos hρ₀)
    linarith
  obtain ⟨v, hv, hgt_v⟩ := hex_abs
  refine ⟨v, hv, ?_⟩
  have hlo := hlower v hv
  rcases le_or_gt 0 (iteratedFDeriv ℝ 2 a z₀ ![v, v]) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hgt_v; exact hgt_v.le
  · rw [abs_of_neg hneg] at hgt_v
    have hpos : 0 < fpDelta2 * M_sc * ρ₀ ^ 2 :=
      mul_pos (mul_pos fpDelta2_pos hM) (sq_pos_of_pos hρ₀)
    linarith

end FeffermanPhongScale

end TauCeti.Symbol
