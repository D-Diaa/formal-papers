/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.RoughBootstrap

/-!
# Local Contraction and Global Lipschitz Estimate for Smooth RDE Solutions

This file proves the two-path local contraction estimate and global local Lipschitz continuity
of the Itô–Lyons map on $C^1$ classical RDE solutions driven by $\mathrm{Lip}^\gamma$ vector fields
($1 \le p < \gamma$).

## Main results
- `ProbabilityTheory.twoPath_local_contraction`: local linear contraction for the difference of two
  augmented classical $C^1$ RDE solutions on a small shared-control subinterval.
- `ProbabilityTheory.dist_smoothGeometricPRoughPath_rde_le`: uniform local Lipschitz estimate on
  closed $p$-variation balls in `GeometricPRoughPath`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology Nat

namespace ProbabilityTheory

/-! ### Two-path local contraction and global Lipschitz bound -/

section TwoPathLipschitz
variable {d e : ℕ}

/-- Uniform bound on `tensorRangeProd (taylorFormApprox V x y N)` on a small subinterval
$[s_0, T]$, derived from single-path multiplicative coarsening. -/
private lemma norm_tensorRangeProd_taylorFormApprox_le
    {V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)} {p γ M a b s₀ T S₁ : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hNp : (N : ℝ) ≤ p) (hpN1 : p < (N : ℝ) + 1)
    (hV : IsLipGamma γ M V) (hord : lipGammaOrder γ = N)
    (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1)
    (hS₁0 : 0 ≤ S₁)
    (hS₁ : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ (((N + 1 : ℕ) : ℝ) / p) ≤ S₁)
    {x : ℝ → Fin d → ℝ} {y : ℝ → Fin e → ℝ} (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    {ω : ℝ → ℝ → ℝ} (hω : IsControlOn ω a b)
    (has₀ : a ≤ s₀) (_hs₀T : s₀ ≤ T) (hTb : T ≤ b)
    (hω1 : ω s₀ T ≤ 1)
    (hZ : ∀ u v, s₀ ≤ u → u ≤ v → v ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x y) u v l‖ ≤ (ω u v) ^ ((l.1 : ℝ) / p))
    (hsmall : ((N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * (((N + 1 : ℕ) : ℝ) * termConst d e N M)) ^ 2 *
        defectSingleConst d e N M * S₁ * (ω s₀ T) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) ≤
      ((N + 1 : ℕ) : ℝ) * termConst d e N M)
    (m : ℕ) (z : ℕ → ℝ) (hz_mono : MonotoneOn z (Set.Iic m))
    (hz_mem : ∀ i ≤ m, z i ∈ Set.Icc s₀ T) (k : Fin (N + 1)) :
    ‖tensorRangeProd (taylorFormApprox V x y N) z m k‖ ≤
      2 * (((N + 1 : ℕ) : ℝ) * termConst d e N M) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hθ1 : 1 < ((N + 1 : ℕ) : ℝ) / p := by
    rw [one_lt_div hp0]; exact_mod_cast hpN1
  set C₀ := ((N + 1 : ℕ) : ℝ) * termConst d e N M
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_pos N) (one_le_termConst d e N M)
  by_cases hm0 : m = 0
  · subst hm0
    rw [tensorRangeProd_zero]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun w ↦ ?_
    simp only [tensorOne_apply]; split_ifs <;> simp <;> linarith
  by_cases hk : 1 ≤ k.1
  · have hω_res : IsControlOn ω s₀ T := hω.restrict has₀ hTb
    have hA_bound : ∀ r s, s₀ ≤ r → r ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
        ‖taylorFormApprox V x y N r s l‖ ≤ C₀ * (ω r s) ^ ((l.1 : ℝ) / p) := by
      intro r s hr hrs hs l hl
      exact norm_taylorFormApprox_le_uniform hp hV hord hx hy (hω_res.nonneg hr hrs hs)
        ((hω_res.mono_Icc le_rfl hr hrs hs le_rfl).trans hω1) (hZ r s hr hrs hs) l hl
    have hA_defect : ∀ r q s, s₀ ≤ r → r ≤ q → q ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
        ‖(tensorMul (taylorFormApprox V x y N r q) (taylorFormApprox V x y N q s) -
          taylorFormApprox V x y N r s) l‖ ≤
          defectSingleConst d e N M * (ω r s) ^ (((N + 1 : ℕ) : ℝ) / p) := by
      intro r q s hr hrq hqs hs l _
      have hωrs0 := hω_res.nonneg hr (hrq.trans hqs) hs
      have hωrs1 := (hω_res.mono_Icc le_rfl hr (hrq.trans hqs) hs le_rfl).trans hω1
      have hZrq : ∀ j : Fin (N + 1), 1 ≤ j.1 →
          ‖smoothSignature N (augPath x y) r q j‖ ≤ (ω r s) ^ ((j.1 : ℝ) / p) := fun j hj ↦
        (hZ r q hr hrq (hqs.trans hs) j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg hr hrq (hqs.trans hs))
            (hω_res.mono_Icc hr le_rfl hrq hqs hs) (by positivity))
      have hZqs : ∀ j : Fin (N + 1), 1 ≤ j.1 →
          ‖smoothSignature N (augPath x y) q s j‖ ≤ (ω r s) ^ ((j.1 : ℝ) / p) := fun j hj ↦
        (hZ q s (hr.trans hrq) hqs hs j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg (hr.trans hrq) hqs hs)
            (hω_res.mono_Icc hr hrq hqs le_rfl hs) (by positivity))
      exact norm_taylorFormApprox_defect_le hp hN hV hord hγN hγ1 hx hy hωrs0 hωrs1 hZrq hZqs l
    have hco := multiplicative_coarsening_single hp hNp hθ1 hC₀
      (defectSingleConst_nonneg d e N M) hS₁0 hS₁ hω_res hω1
      (fun r s ↦ taylorFormApprox_zero V x y N r s) hA_bound hA_defect hsmall
      m (Nat.pos_of_ne_zero hm0) z hz_mono hz_mem k hk
    have hz0m : z 0 ≤ z m :=
      hz_mono (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr le_rfl) (Nat.zero_le m)
    have hω0m0 : 0 ≤ ω (z 0) (z m) :=
      hω_res.nonneg (hz_mem 0 (Nat.zero_le m)).1 hz0m (hz_mem m le_rfl).2
    have hω0m_le : ω (z 0) (z m) ≤ ω s₀ T :=
      hω_res.mono_Icc le_rfl (hz_mem 0 (Nat.zero_le m)).1 hz0m (hz_mem m le_rfl).2 le_rfl
    have hω0m1 : ω (z 0) (z m) ≤ 1 := hω0m_le.trans hω1
    have hA0m : ‖taylorFormApprox V x y N (z 0) (z m) k‖ ≤ C₀ :=
      (hA_bound _ _ (hz_mem 0 (Nat.zero_le m)).1 hz0m (hz_mem m le_rfl).2 k hk).trans
        (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one hω0m0 hω0m1 (by positivity)))
    have hdiff : ‖(tensorRangeProd (taylorFormApprox V x y N) z m -
        taylorFormApprox V x y N (z 0) (z m)) k‖ ≤ C₀ := by
      refine hco.trans ?_
      have hpow : (ω (z 0) (z m)) ^ (((N + 1 : ℕ) : ℝ) / p) ≤
          (ω s₀ T) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) := by
        have hstep1 : (ω (z 0) (z m)) ^ (((N + 1 : ℕ) : ℝ) / p) ≤
            (ω (z 0) (z m)) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) := by
          rcases hω0m0.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
          · exact Real.rpow_le_rpow_of_exponent_ge hpos hω0m1 (by linarith)
        exact hstep1.trans (Real.rpow_le_rpow hω0m0 hω0m_le (by linarith))
      have hK0 := defectSingleConst_nonneg d e N M
      calc ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M *
              (ω (z 0) (z m)) ^ (((N + 1 : ℕ) : ℝ) / p) *
              ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ (((N + 1 : ℕ) : ℝ) / p)
          ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M *
              (ω s₀ T) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) * S₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) (hS₁ (m - 1))
              (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (mul_nonneg (by positivity) (Real.rpow_nonneg (hω0m0.trans hω0m_le) _))
        _ = ((N + 1 : ℕ) : ℝ) ^ 2 * (2 * C₀) ^ 2 * defectSingleConst d e N M * S₁ *
              (ω s₀ T) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) := by ring
        _ ≤ C₀ := hsmall
    have htri := norm_add_le
      ((tensorRangeProd (taylorFormApprox V x y N) z m -
        taylorFormApprox V x y N (z 0) (z m)) k)
      (taylorFormApprox V x y N (z 0) (z m) k)
    have hsub : (tensorRangeProd (taylorFormApprox V x y N) z m -
          taylorFormApprox V x y N (z 0) (z m)) k +
        taylorFormApprox V x y N (z 0) (z m) k =
        tensorRangeProd (taylorFormApprox V x y N) z m k := by
      change tensorRangeProd (taylorFormApprox V x y N) z m k -
        taylorFormApprox V x y N (z 0) (z m) k +
        taylorFormApprox V x y N (z 0) (z m) k = _; abel
    rw [hsub] at htri
    linarith
  · have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    subst hk0
    rw [tensorRangeProd_zero_level (fun r s ↦ taylorFormApprox_zero V x y N r s) z m]
    exact ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp).trans (by linarith)

/-- **Two-path local contraction**: there exist universal constants $\delta_2 \in (0, 1]$ and
$C_{\mathrm{base}} \ge 0$ depending only on $(d, e, p, \gamma, M, N)$ such that on any subinterval
$[s_0, T]$ with shared control $\omega(s_0, T) \le \delta_2$, the difference of two augmented
classical $C^1$ RDE solutions is bounded linearly in $\|y_1(s_0) - y_2(s_0)\| + \varepsilon$. -/
theorem twoPath_local_contraction
    {p γ M : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 1 ≤ N) (hNp : (N : ℝ) ≤ p) (hpN1 : p < (N : ℝ) + 1)
    (hγp : p < γ) (hord : lipGammaOrder γ = N) (hγN : (N : ℝ) < γ) (hγ1 : γ ≤ (N : ℝ) + 1) :
    ∃ δ₂ C_base : ℝ, 0 < δ₂ ∧ δ₂ ≤ 1 ∧ 0 ≤ C_base ∧
      ∀ (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (_hV : IsLipGamma γ M V)
        {a b s₀ T ε : ℝ} {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
        (_hx₁ : ContDiff ℝ 1 x₁) (_hy₁ : ContDiff ℝ 1 y₁)
        (_hx₂ : ContDiff ℝ 1 x₂) (_hy₂ : ContDiff ℝ 1 y₂)
        (_hode₁ : ∀ r ∈ Set.Icc a b, deriv y₁ r = V (y₁ r) (deriv x₁ r))
        (_hode₂ : ∀ r ∈ Set.Icc a b, deriv y₂ r = V (y₂ r) (deriv x₂ r))
        {ω : ℝ → ℝ → ℝ} (_hω : IsControlOn ω a b),
        a ≤ s₀ → s₀ ≤ T → T ≤ b → 0 ≤ ε → ω s₀ T ≤ δ₂ →
        (∀ u v, s₀ ≤ u → u ≤ v → v ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
          ‖smoothSignature N x₁ u v l‖ ≤ (ω u v) ^ ((l.1 : ℝ) / p)) →
        (∀ u v, s₀ ≤ u → u ≤ v → v ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
          ‖smoothSignature N (augPath x₁ y₁) u v l‖ ≤ (ω u v) ^ ((l.1 : ℝ) / p)) →
        (∀ u v, s₀ ≤ u → u ≤ v → v ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
          ‖smoothSignature N (augPath x₂ y₂) u v l‖ ≤ (ω u v) ^ ((l.1 : ℝ) / p)) →
        (∀ u v, s₀ ≤ u → u ≤ v → v ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
          ‖smoothSignature N x₁ u v l - smoothSignature N x₂ u v l‖ ≤
            ε * (ω u v) ^ ((l.1 : ℝ) / p)) →
        (∀ k : Fin (N + 1), 1 ≤ k.1 →
          pVarOn (p / (k.1 : ℝ))
            (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v k -
              smoothSignature N (augPath x₂ y₂) u v k) s₀ T ≤
            2 * C_base * (‖y₁ s₀ - y₂ s₀‖ + ε)) ∧
        ‖y₁ T - y₂ T‖ ≤ (1 + 2 * C_base) * (‖y₁ s₀ - y₂ s₀‖ + ε) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hθ1 : 1 < ((N + 1 : ℕ) : ℝ) / p := by
    rw [one_lt_div hp0]; exact_mod_cast hpN1
  have hθ2 : 1 < γ / p := (one_lt_div hp0).mpr hγp
  have hθ2_le_θ1 : γ / p ≤ ((N + 1 : ℕ) : ℝ) / p := by
    apply div_le_div_of_nonneg_right _ hp0.le
    exact_mod_cast hγ1
  obtain ⟨S₁, hS₁0, hS₁⟩ := pSeries_two_div_bound hθ1
  obtain ⟨S₂, hS₂0, hS₂⟩ := pSeries_two_div_bound hθ2
  set T_c := termConst d e N M
  have hTc1 : 1 ≤ T_c := one_le_termConst d e N M
  have hTc0 : 0 ≤ T_c := zero_le_one.trans hTc1
  set C₀ := ((N + 1 : ℕ) : ℝ) * T_c
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos N) hTc1
  set B₀ := 2 * C₀
  have hB₀0 : 0 ≤ B₀ := by linarith
  set K₀ := defectSingleConst d e N M
  have hK₀0 : 0 ≤ K₀ := defectSingleConst_nonneg d e N M
  set K_d := defectDiffConst d e N M
  have hKd0 : 0 ≤ K_d := defectDiffConst_nonneg d e N M
  set M_c1 := ((N + 1 : ℕ) : ℝ) ^ 2 * B₀ ^ 2 * K₀ * S₁
  have hMc10 : 0 ≤ M_c1 := by positivity
  set M_lin := max (((N + 1 : ℕ) : ℝ) ^ 2 * T_c) K_d
  have hMlin0 : 0 ≤ M_lin := le_trans (by positivity) (le_max_left _ _)
  set C_small := ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 + 4 * B₀ * K₀) * S₂
  have hCsmall0 : 0 ≤ C_small := by positivity
  set C_coars := C_small * M_lin
  have hCcoars0 : 0 ≤ C_coars := by positivity
  set C_base := T_c * ((N : ℝ) + 1) + (N : ℝ) * (N : ℝ) * T_c + C_coars
  have hCbase0 : 0 ≤ C_base := by positivity
  obtain ⟨δa, hδa0, hδa1, hδa⟩ := exists_pos_le_one_mul_rpow_le hMc10 (by linarith : 0 < C₀)
    (by linarith : 0 < ((N + 1 : ℕ) : ℝ) / p - 1)
  obtain ⟨δb, hδb0, _hδb1, hδb⟩ := exists_pos_le_one_mul_rpow_le hCsmall0 one_pos
    (by linarith : 0 < γ / p)
  obtain ⟨δc, hδc0, _hδc1, hδc⟩ := exists_pos_le_one_mul_rpow_le
    (show 0 ≤ (N : ℝ) * ((N : ℝ) + 2) * T_c by positivity)
    (show (0 : ℝ) < 1 / 4 by norm_num) (show 0 < (1 : ℝ) / p by positivity)
  obtain ⟨δd, hδd0, _hδd1, hδd⟩ := exists_pos_le_one_mul_rpow_le
    (show 0 ≤ 2 * C_coars by positivity)
    (show (0 : ℝ) < 1 / 4 by norm_num) (by linarith : 0 < γ / p - 1)
  set δ₂ := min (min δa δb) (min δc δd)
  have hδ₂0 : 0 < δ₂ := lt_min (lt_min hδa0 hδb0) (lt_min hδc0 hδd0)
  have hδ₂1 : δ₂ ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hδa1
  have hsmall_single : M_c1 * δ₂ ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) ≤ C₀ :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ₂0.le ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))
      hMc10).trans hδa
  have hsmall_diff : C_small * δ₂ ^ (γ / p) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ₂0.le ((min_le_left _ _).trans (min_le_right _ _)) (by linarith))
      hCsmall0).trans hδb
  have hcontr1 : (N : ℝ) * ((N : ℝ) + 2) * T_c * δ₂ ^ ((1 : ℝ) / p) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ₂0.le ((min_le_right _ _).trans (min_le_left _ _)) (by positivity))
      (by positivity)).trans hδc
  have hcontr2 : 2 * C_coars * δ₂ ^ (γ / p - 1) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ₂0.le ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
      (by positivity)).trans hδd
  refine ⟨δ₂, C_base, hδ₂0, hδ₂1, hCbase0, ?_⟩
  intro V hV a b s₀ T ε x₁ x₂ y₁ y₂ hx₁ hy₁ hx₂ hy₂ hode₁ hode₂ ω hω
    has₀ hs₀T hTb hε hω_le hX₁ hZ₁ hZ₂ hXd
  have hω_res : IsControlOn ω s₀ T := hω.restrict has₀ hTb
  have hω0 : 0 ≤ ω s₀ T := hω_res.nonneg le_rfl hs₀T le_rfl
  have hω1 : ω s₀ T ≤ 1 := hω_le.trans hδ₂1
  have hsmall_s : M_c1 * (ω s₀ T) ^ ((((N + 1 : ℕ) : ℝ) / p) - 1) ≤ C₀ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hω0 hω_le (by linarith)) hMc10).trans
      hsmall_single
  have hP₁ : ∀ (m : ℕ) (z : ℕ → ℝ), MonotoneOn z (Set.Iic m) →
      (∀ i ≤ m, z i ∈ Set.Icc s₀ T) → ∀ k : Fin (N + 1),
        ‖tensorRangeProd (taylorFormApprox V x₁ y₁ N) z m k‖ ≤ B₀ :=
    fun m z hzm hzmem k ↦ norm_tensorRangeProd_taylorFormApprox_le hp hN hNp hpN1 hV hord hγN hγ1
      hS₁0 hS₁ hx₁ hy₁ hω has₀ hs₀T hTb hω1 hZ₁ hsmall_s m z hzm hzmem k
  have hP₂ : ∀ (m : ℕ) (z : ℕ → ℝ), MonotoneOn z (Set.Iic m) →
      (∀ i ≤ m, z i ∈ Set.Icc s₀ T) → ∀ k : Fin (N + 1),
        ‖tensorRangeProd (taylorFormApprox V x₂ y₂ N) z m k‖ ≤ B₀ :=
    fun m z hzm hzmem k ↦ norm_tensorRangeProd_taylorFormApprox_le hp hN hNp hpN1 hV hord hγN hγ1
      hS₁0 hS₁ hx₂ hy₂ hω has₀ hs₀T hTb hω1 hZ₂ hsmall_s m z hzm hzmem k
  set Δ₀ := ‖y₁ s₀ - y₂ s₀‖
  have hΔ₀0 : 0 ≤ Δ₀ := norm_nonneg _
  let S_Λ : Set ℝ := { Λ : ℝ | 0 ≤ Λ ∧ ∀ u v, s₀ ≤ u → u ≤ v → v ≤ T →
    ∀ k : Fin (N + 1), 1 ≤ k.1 →
      ‖smoothSignature N (augPath x₁ y₁) u v k - smoothSignature N (augPath x₂ y₂) u v k‖ ≤
        Λ * (ω u v) ^ ((k.1 : ℝ) / p) }
  have h2_mem : (2 : ℝ) ∈ S_Λ := by
    refine ⟨by norm_num, fun u v hu huv hv k hk ↦ ?_⟩
    have h1 := hZ₁ u v hu huv hv k hk
    have h2 := hZ₂ u v hu huv hv k hk
    calc ‖smoothSignature N (augPath x₁ y₁) u v k - smoothSignature N (augPath x₂ y₂) u v k‖
        ≤ ‖smoothSignature N (augPath x₁ y₁) u v k‖ +
          ‖smoothSignature N (augPath x₂ y₂) u v k‖ := norm_sub_le _ _
      _ ≤ 2 * (ω u v) ^ ((k.1 : ℝ) / p) := by linarith
  have hne : S_Λ.Nonempty := ⟨2, h2_mem⟩
  have hbdd : BddBelow S_Λ := ⟨0, fun _ h ↦ h.1⟩
  set Λstar := sInf S_Λ
  have hΛstar_mem : Λstar ∈ S_Λ := by
    refine ⟨le_csInf hne fun _ h ↦ h.1, fun u v hu huv hv k hk ↦ ?_⟩
    have hωuv0 : 0 ≤ ω u v := hω_res.nonneg hu huv hv
    rcases hωuv0.eq_or_lt with h0 | hpos
    · have h0' := h2_mem.2 u v hu huv hv k hk
      rw [← h0, Real.zero_rpow (by positivity), mul_zero] at h0' ⊢
      exact h0'
    · have hpow_pos : 0 < (ω u v) ^ ((k.1 : ℝ) / p) := Real.rpow_pos_of_pos hpos _
      rw [← div_le_iff₀ hpow_pos]
      exact le_csInf hne fun Λ hΛ ↦ (div_le_iff₀ hpow_pos).mpr (hΛ.2 u v hu huv hv k hk)
  have hΛstar0 : 0 ≤ Λstar := hΛstar_mem.1
  have hcontr_mem : C_base * (Δ₀ + ε) + (1 / 2) * Λstar ∈ S_Λ := by
    refine ⟨by positivity, fun u v hu huv hv k hk ↦ ?_⟩
    set Δ := Δ₀ + Λstar * δ₂ ^ ((1 : ℝ) / p)
    have hΔ0 : 0 ≤ Δ := by positivity
    have hy_bd : ∀ r, s₀ ≤ r → r ≤ T → ‖y₁ r - y₂ r‖ ≤ Δ := fun r hr1 hr2 ↦ by
      have hinc : ‖(y₁ r - y₁ s₀) - (y₂ r - y₂ s₀)‖ ≤ Λstar * δ₂ ^ ((1 : ℝ) / p) := by
        have h1 := norm_sub_sub_le_smoothSignature_augPath_one hN hx₁ hy₁ hx₂ hy₂ s₀ r
        have h2 := hΛstar_mem.2 s₀ r le_rfl hr1 hr2 ⟨1, Nat.lt_succ_of_le hN⟩ le_rfl
        simp only [Nat.cast_one] at h2
        have hωsr_le : ω s₀ r ≤ δ₂ :=
          (hω_res.mono_Icc le_rfl le_rfl hr1 hr2 le_rfl).trans hω_le
        have h3 : (ω s₀ r) ^ ((1 : ℝ) / p) ≤ δ₂ ^ ((1 : ℝ) / p) :=
          Real.rpow_le_rpow (hω_res.nonneg le_rfl hr1 hr2) hωsr_le (by positivity)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hΛstar0))
      have heq : y₁ r - y₂ r = (y₁ s₀ - y₂ s₀) + ((y₁ r - y₁ s₀) - (y₂ r - y₂ s₀)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hinc)
    set KΔ := K_d * (Δ + Λstar)
    set CΔ := M_lin * (Δ + ε + Λstar)
    have hKΔ0 : 0 ≤ KΔ := by positivity
    have hCΔ0 : 0 ≤ CΔ := by positivity
    have hKΔ_le_CΔ : KΔ ≤ CΔ :=
      mul_le_mul (le_max_right _ _) (by linarith) (by positivity) hMlin0
    have hA_diff : ∀ r s, s₀ ≤ r → r ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
        ‖(taylorFormApprox V x₁ y₁ N r s - taylorFormApprox V x₂ y₂ N r s) l‖ ≤ CΔ := by
      intro r s hr hrs hs l hl
      have hωrs0 := hω_res.nonneg hr hrs hs
      have hωrs1 := (hω_res.mono_Icc le_rfl hr hrs hs le_rfl).trans hω1
      have h1 := norm_taylorFormApprox_sub_le hp hV hord hx₁ hy₁ hx₂ hy₂ hωrs0 hωrs1 hΔ0 hε hΛstar0
        (hy_bd r hr (hrs.trans hs)) (hX₁ r s hr hrs hs) (hZ₁ r s hr hrs hs)
        (hXd r s hr hrs hs) (hΛstar_mem.2 r s hr hrs hs) l hl
      have hp1 : (ω r s) ^ ((l.1 : ℝ) / p) ≤ 1 := Real.rpow_le_one hωrs0 hωrs1 (by positivity)
      have hp2 : (ω r s) ^ (((l.1 + 1 : ℕ) : ℝ) / p) ≤ 1 :=
        Real.rpow_le_one hωrs0 hωrs1 (by positivity)
      have hstep1 : ‖(taylorFormApprox V x₁ y₁ N r s - taylorFormApprox V x₂ y₂ N r s) l‖ ≤
          T_c * ((N : ℝ) * Δ + ε) + (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) := by
        change ‖taylorFormApprox V x₁ y₁ N r s l - taylorFormApprox V x₂ y₂ N r s l‖ ≤ _
        refine h1.trans (add_le_add ?_ ?_)
        · exact mul_le_of_le_one_right (by positivity) hp1
        · exact mul_le_of_le_one_right (by positivity) hp2
      have hpoly : T_c * ((N : ℝ) * Δ + ε) + (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) ≤
          ((N + 1 : ℕ) : ℝ) ^ 2 * T_c * (Δ + ε + Λstar) := by
        have hdiff : ((N + 1 : ℕ) : ℝ) ^ 2 * T_c * (Δ + ε + Λstar) -
            (T_c * ((N : ℝ) * Δ + ε) + (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar)) =
            T_c * (((N : ℝ) + 1) * Δ + ((N : ℝ) ^ 2 + 2 * (N : ℝ)) * ε +
              ((N : ℝ) ^ 2 + (N : ℝ) + 1) * Λstar) := by push_cast; ring
        have hnn : 0 ≤ T_c * (((N : ℝ) + 1) * Δ + ((N : ℝ) ^ 2 + 2 * (N : ℝ)) * ε +
            ((N : ℝ) ^ 2 + (N : ℝ) + 1) * Λstar) := by positivity
        linarith
      exact hstep1.trans
        (hpoly.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    have hE₁ : ∀ r q s, s₀ ≤ r → r ≤ q → q ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
        ‖(tensorMul (taylorFormApprox V x₁ y₁ N r q) (taylorFormApprox V x₁ y₁ N q s) -
          taylorFormApprox V x₁ y₁ N r s) l‖ ≤ K₀ * (ω r s) ^ (γ / p) := by
      intro r q s hr hrq hqs hs l _
      have hωrs0 := hω_res.nonneg hr (hrq.trans hqs) hs
      have hωrs1 := (hω_res.mono_Icc le_rfl hr (hrq.trans hqs) hs le_rfl).trans hω1
      have h1 := norm_taylorFormApprox_defect_le hp hN hV hord hγN hγ1 hx₁ hy₁ hωrs0 hωrs1
        (fun j hj ↦ (hZ₁ r q hr hrq (hqs.trans hs) j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg hr hrq (hqs.trans hs))
            (hω_res.mono_Icc hr le_rfl hrq hqs hs) (by positivity)))
        (fun j hj ↦ (hZ₁ q s (hr.trans hrq) hqs hs j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg (hr.trans hrq) hqs hs)
            (hω_res.mono_Icc hr hrq hqs le_rfl hs) (by positivity))) l
      have hexp : (ω r s) ^ (((N + 1 : ℕ) : ℝ) / p) ≤ (ω r s) ^ (γ / p) := by
        rcases hωrs0.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hωrs1 hθ2_le_θ1
      exact h1.trans (mul_le_mul_of_nonneg_left hexp hK₀0)
    have hE₂ : ∀ r q s, s₀ ≤ r → r ≤ q → q ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
        ‖(tensorMul (taylorFormApprox V x₂ y₂ N r q) (taylorFormApprox V x₂ y₂ N q s) -
          taylorFormApprox V x₂ y₂ N r s) l‖ ≤ K₀ * (ω r s) ^ (γ / p) := by
      intro r q s hr hrq hqs hs l _
      have hωrs0 := hω_res.nonneg hr (hrq.trans hqs) hs
      have hωrs1 := (hω_res.mono_Icc le_rfl hr (hrq.trans hqs) hs le_rfl).trans hω1
      have h1 := norm_taylorFormApprox_defect_le hp hN hV hord hγN hγ1 hx₂ hy₂ hωrs0 hωrs1
        (fun j hj ↦ (hZ₂ r q hr hrq (hqs.trans hs) j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg hr hrq (hqs.trans hs))
            (hω_res.mono_Icc hr le_rfl hrq hqs hs) (by positivity)))
        (fun j hj ↦ (hZ₂ q s (hr.trans hrq) hqs hs j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg (hr.trans hrq) hqs hs)
            (hω_res.mono_Icc hr hrq hqs le_rfl hs) (by positivity))) l
      have hexp : (ω r s) ^ (((N + 1 : ℕ) : ℝ) / p) ≤ (ω r s) ^ (γ / p) := by
        rcases hωrs0.eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_ge hpos hωrs1 hθ2_le_θ1
      exact h1.trans (mul_le_mul_of_nonneg_left hexp hK₀0)
    have hE_diff : ∀ r q s, s₀ ≤ r → r ≤ q → q ≤ s → s ≤ T → ∀ l : Fin (N + 1), 1 ≤ l.1 →
        ‖((tensorMul (taylorFormApprox V x₁ y₁ N r q) (taylorFormApprox V x₁ y₁ N q s) -
            taylorFormApprox V x₁ y₁ N r s) -
          (tensorMul (taylorFormApprox V x₂ y₂ N r q) (taylorFormApprox V x₂ y₂ N q s) -
            taylorFormApprox V x₂ y₂ N r s)) l‖ ≤ KΔ * (ω r s) ^ (γ / p) := by
      intro r q s hr hrq hqs hs l _
      have hωrs0 := hω_res.nonneg hr (hrq.trans hqs) hs
      have hωrs1 := (hω_res.mono_Icc le_rfl hr (hrq.trans hqs) hs le_rfl).trans hω1
      exact norm_taylorFormApprox_defect_sub_le hp hN hV hord hγN hγ1 hx₁ hy₁ hx₂ hy₂
        hωrs0 hωrs1 hΔ0 hΛstar0 (hy_bd r hr ((hrq.trans hqs).trans hs))
        (hy_bd q (hr.trans hrq) (hqs.trans hs))
        (fun j hj ↦ (hZ₁ r q hr hrq (hqs.trans hs) j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg hr hrq (hqs.trans hs))
            (hω_res.mono_Icc hr le_rfl hrq hqs hs) (by positivity)))
        (fun j hj ↦ (hZ₁ q s (hr.trans hrq) hqs hs j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg (hr.trans hrq) hqs hs)
            (hω_res.mono_Icc hr hrq hqs le_rfl hs) (by positivity)))
        (fun j hj ↦ (hZ₂ r q hr hrq (hqs.trans hs) j hj).trans
          (Real.rpow_le_rpow (hω_res.nonneg hr hrq (hqs.trans hs))
            (hω_res.mono_Icc hr le_rfl hrq hqs hs) (by positivity)))
        (fun j hj ↦ (hΛstar_mem.2 r q hr hrq (hqs.trans hs) j hj).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hω_res.nonneg hr hrq (hqs.trans hs))
              (hω_res.mono_Icc hr le_rfl hrq hqs hs) (by positivity)) hΛstar0))
        (fun j hj ↦ (hΛstar_mem.2 q s (hr.trans hrq) hqs hs j hj).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hω_res.nonneg (hr.trans hrq) hqs hs)
              (hω_res.mono_Icc hr hrq hqs le_rfl hs) (by positivity)) hΛstar0)) l
    have hMΔ_le : ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * S₂ ≤
        C_small * CΔ := by
      have h1 : B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀ ≤ (B₀ ^ 2 + 4 * B₀ * K₀) * CΔ := by
        have hmul := mul_le_mul_of_nonneg_left hKΔ_le_CΔ (sq_nonneg B₀)
        linarith
      calc ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * S₂
          ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * ((B₀ ^ 2 + 4 * B₀ * K₀) * CΔ) * S₂ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hS₂0
        _ = C_small * CΔ := by dsimp only [C_small]; ring
    have hsmall_d : ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * S₂ *
        (ω s₀ T) ^ (γ / p) ≤ CΔ := by
      calc ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * S₂ * (ω s₀ T) ^ (γ / p)
          ≤ (C_small * CΔ) * δ₂ ^ (γ / p) :=
            mul_le_mul hMΔ_le (Real.rpow_le_rpow hω0 hω_le (by linarith))
              (Real.rpow_nonneg hω0 _) (by positivity)
        _ = (C_small * δ₂ ^ (γ / p)) * CΔ := by ring
        _ ≤ 1 * CΔ := mul_le_mul_of_nonneg_right hsmall_diff hCΔ0
        _ = CΔ := one_mul CΔ
    have hcoars := multiplicative_coarsening_diff hθ2 hB₀0 hK₀0 hCΔ0 hKΔ0 hS₂0 hS₂ hω_res
      (fun r s ↦ taylorFormApprox_zero V x₁ y₁ N r s)
      (fun r s ↦ taylorFormApprox_zero V x₂ y₂ N r s)
      hP₁ hP₂ hA_diff hE₁ hE₂ hE_diff hsmall_d
    have hlim_bd : ‖(smoothSignature N (augPath x₁ y₁) u v k - taylorFormApprox V x₁ y₁ N u v k) -
        (smoothSignature N (augPath x₂ y₂) u v k - taylorFormApprox V x₂ y₂ N u v k)‖ ≤
        C_coars * (Δ + ε + Λstar) * (ω u v) ^ (γ / p) := by
      have ht1 := (tendsto_tensorRangeProd_taylorFormApprox hN hV hord hx₁ hy₁ hode₁
        (has₀.trans hu) huv (hv.trans hTb) k).sub
        (tendsto_const_nhds (x := taylorFormApprox V x₁ y₁ N u v k))
      have ht2 := (tendsto_tensorRangeProd_taylorFormApprox hN hV hord hx₂ hy₂ hode₂
        (has₀.trans hu) huv (hv.trans hTb) k).sub
        (tendsto_const_nhds (x := taylorFormApprox V x₂ y₂ N u v k))
      have htend := (ht1.sub ht2).norm
      have hev : ∀ᶠ m : ℕ in atTop,
          ‖(tensorRangeProd (taylorFormApprox V x₁ y₁ N) (uniformNodes u v m) m k -
              taylorFormApprox V x₁ y₁ N u v k) -
           (tensorRangeProd (taylorFormApprox V x₂ y₂ N) (uniformNodes u v m) m k -
              taylorFormApprox V x₂ y₂ N u v k)‖ ≤
          C_coars * (Δ + ε + Λstar) * (ω u v) ^ (γ / p) := by
        refine Filter.eventually_atTop.mpr ⟨1, fun m hm1 ↦ ?_⟩
        have hm0 : m ≠ 0 := by omega
        have hmono : MonotoneOn (uniformNodes u v m) (Set.Iic m) :=
          fun i _ j _ hij ↦ uniformNodes_mono huv m hij
        have hmem : ∀ i ≤ m, uniformNodes u v m i ∈ Set.Icc s₀ T := fun i hi ↦ by
          have hm := uniformNodes_mem_Icc huv hm0 hi
          exact ⟨hu.trans hm.1, hm.2.trans hv⟩
        have h1 := hcoars m hm1 (uniformNodes u v m) hmono hmem k hk
        rw [uniformNodes_zero, uniformNodes_self u v hm0] at h1
        have hωuv0 : 0 ≤ ω u v := hω_res.nonneg hu huv hv
        calc ‖(tensorRangeProd (taylorFormApprox V x₁ y₁ N) (uniformNodes u v m) m k -
                taylorFormApprox V x₁ y₁ N u v k) -
             (tensorRangeProd (taylorFormApprox V x₂ y₂ N) (uniformNodes u v m) m k -
                taylorFormApprox V x₂ y₂ N u v k)‖
            ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * (ω u v) ^ (γ / p) *
                ∑ r ∈ Finset.Icc 1 (m - 1), (2 / (r : ℝ)) ^ (γ / p) := h1
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * (ω u v) ^ (γ / p) *
                S₂ :=
              mul_le_mul_of_nonneg_left (hS₂ (m - 1)) (by positivity)
          _ = (((N + 1 : ℕ) : ℝ) ^ 2 * (B₀ ^ 2 * KΔ + 4 * B₀ * CΔ * K₀) * S₂) *
                (ω u v) ^ (γ / p) := by ring
          _ ≤ (C_small * CΔ) * (ω u v) ^ (γ / p) :=
              mul_le_mul_of_nonneg_right hMΔ_le (Real.rpow_nonneg hωuv0 _)
          _ = C_coars * (Δ + ε + Λstar) * (ω u v) ^ (γ / p) := by
              dsimp only [C_coars, CΔ]; ring
      exact le_of_tendsto htend hev
    have hωuv0 : 0 ≤ ω u v := hω_res.nonneg hu huv hv
    have hωuv_le : ω u v ≤ δ₂ := (hω_res.mono_Icc le_rfl hu huv hv le_rfl).trans hω_le
    have hωuv1 : ω u v ≤ 1 := hωuv_le.trans hδ₂1
    have hta := norm_taylorFormApprox_sub_le hp hV hord hx₁ hy₁ hx₂ hy₂ hωuv0 hωuv1 hΔ0 hε hΛstar0
      (hy_bd u hu (huv.trans hv)) (hX₁ u v hu huv hv) (hZ₁ u v hu huv hv)
      (hXd u v hu huv hv) (hΛstar_mem.2 u v hu huv hv) k hk
    have htri : ‖smoothSignature N (augPath x₁ y₁) u v k -
          smoothSignature N (augPath x₂ y₂) u v k‖ ≤
        ‖(smoothSignature N (augPath x₁ y₁) u v k - taylorFormApprox V x₁ y₁ N u v k) -
          (smoothSignature N (augPath x₂ y₂) u v k - taylorFormApprox V x₂ y₂ N u v k)‖ +
        ‖taylorFormApprox V x₁ y₁ N u v k - taylorFormApprox V x₂ y₂ N u v k‖ := by
      have heq : smoothSignature N (augPath x₁ y₁) u v k -
            smoothSignature N (augPath x₂ y₂) u v k =
          ((smoothSignature N (augPath x₁ y₁) u v k - taylorFormApprox V x₁ y₁ N u v k) -
            (smoothSignature N (augPath x₂ y₂) u v k - taylorFormApprox V x₂ y₂ N u v k)) +
          (taylorFormApprox V x₁ y₁ N u v k - taylorFormApprox V x₂ y₂ N u v k) := by abel
      rw [heq]; exact norm_add_le _ _
    have hpow_step1 : (ω u v) ^ (((k.1 + 1 : ℕ) : ℝ) / p) ≤
        δ₂ ^ ((1 : ℝ) / p) * (ω u v) ^ ((k.1 : ℝ) / p) := by
      rcases hωuv0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
      · rw [show (((k.1 + 1 : ℕ) : ℝ) / p) = (1 : ℝ) / p + (k.1 : ℝ) / p by push_cast; ring,
          Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hωuv_le (by positivity))
          (Real.rpow_nonneg hpos.le _)
    have hkp1 : (k.1 : ℝ) / p ≤ 1 :=
      (div_le_one hp0).mpr ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp)
    have hpow_step2 : (ω u v) ^ (γ / p) ≤ δ₂ ^ (γ / p - 1) * (ω u v) ^ ((k.1 : ℝ) / p) := by
      rcases hωuv0.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by positivity), mul_zero]
      · conv_lhs => rw [show γ / p = (γ / p - (k.1 : ℝ) / p) + (k.1 : ℝ) / p by ring,
          Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_ge hpos hωuv1 (by linarith)).trans
            (Real.rpow_le_rpow hpos.le hωuv_le (sub_nonneg.mpr hθ2.le)))
          (Real.rpow_nonneg hpos.le _)
    have hδp1 : δ₂ ^ ((1 : ℝ) / p) ≤ 1 := Real.rpow_le_one hδ₂0.le hδ₂1 (by positivity)
    have hδθ1 : δ₂ ^ (γ / p - 1) ≤ 1 := Real.rpow_le_one hδ₂0.le hδ₂1 (by linarith)
    have hcoeff :
        T_c * ((N : ℝ) * Δ + ε) +
        (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) * δ₂ ^ ((1 : ℝ) / p) +
        C_coars * (Δ + ε + Λstar) * δ₂ ^ (γ / p - 1) ≤
        C_base * (Δ₀ + ε) + (1 / 2) * Λstar := by
      have hΔ_le : Δ ≤ Δ₀ + Λstar := by
        have hmul : Λstar * δ₂ ^ ((1 : ℝ) / p) ≤ Λstar := mul_le_of_le_one_right hΛstar0 hδp1
        dsimp only [Δ]; linarith
      have h1 : T_c * ((N : ℝ) * Δ + ε) ≤
          T_c * ((N : ℝ) + 1) * (Δ₀ + ε) + (N : ℝ) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar := by
        have hdiff : T_c * ((N : ℝ) + 1) * (Δ₀ + ε) + (N : ℝ) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar -
            T_c * ((N : ℝ) * Δ + ε) = T_c * (Δ₀ + (N : ℝ) * ε) := by dsimp only [Δ]; ring
        have hnn : 0 ≤ T_c * (Δ₀ + (N : ℝ) * ε) := by positivity
        linarith
      have h2 : (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) * δ₂ ^ ((1 : ℝ) / p) ≤
          (N : ℝ) * (N : ℝ) * T_c * (Δ₀ + ε) +
          (N : ℝ) * ((N : ℝ) + 1) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar := by
        have hNΔ : (N : ℝ) * Δ ≤ (N : ℝ) * (Δ₀ + Λstar) :=
          mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg N)
        have hNε : 0 ≤ (N : ℝ) * ε := by positivity
        have hstep : (N : ℝ) * Δ + Λstar ≤ (N : ℝ) * (Δ₀ + ε) + ((N : ℝ) + 1) * Λstar := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (N : ℝ) * T_c by positivity)
        have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hδ₂0.le ((1 : ℝ) / p))
        have hterm1 : (N : ℝ) * T_c * ((N : ℝ) * (Δ₀ + ε)) * δ₂ ^ ((1 : ℝ) / p) ≤
            (N : ℝ) * (N : ℝ) * T_c * (Δ₀ + ε) := by
          calc _ = ((N : ℝ) * (N : ℝ) * T_c * (Δ₀ + ε)) * δ₂ ^ ((1 : ℝ) / p) := by ring
            _ ≤ (N : ℝ) * (N : ℝ) * T_c * (Δ₀ + ε) := mul_le_of_le_one_right (by positivity) hδp1
        have hexp2 : (N : ℝ) * T_c * ((N : ℝ) * (Δ₀ + ε) + ((N : ℝ) + 1) * Λstar) *
              δ₂ ^ ((1 : ℝ) / p) =
            (N : ℝ) * T_c * ((N : ℝ) * (Δ₀ + ε)) * δ₂ ^ ((1 : ℝ) / p) +
              (N : ℝ) * ((N : ℝ) + 1) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar := by ring
        linarith
      have h3 : C_coars * (Δ + ε + Λstar) * δ₂ ^ (γ / p - 1) ≤
          C_coars * (Δ₀ + ε) + 2 * C_coars * δ₂ ^ (γ / p - 1) * Λstar := by
        have hsum : Δ + ε + Λstar ≤ (Δ₀ + ε) + 2 * Λstar := by linarith
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum hCcoars0) (Real.rpow_nonneg hδ₂0.le (γ / p - 1))
        have hterm1 : C_coars * (Δ₀ + ε) * δ₂ ^ (γ / p - 1) ≤ C_coars * (Δ₀ + ε) :=
          mul_le_of_le_one_right (by positivity) hδθ1
        have hexp3 : C_coars * (Δ₀ + ε + 2 * Λstar) * δ₂ ^ (γ / p - 1) =
            C_coars * (Δ₀ + ε) * δ₂ ^ (γ / p - 1) + 2 * C_coars * δ₂ ^ (γ / p - 1) * Λstar := by
          ring
        linarith
      have hΛ_coeff :
          (N : ℝ) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar +
          (N : ℝ) * ((N : ℝ) + 1) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar +
          2 * C_coars * δ₂ ^ (γ / p - 1) * Λstar ≤ (1 / 2) * Λstar := by
        have heq : (N : ℝ) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar +
            (N : ℝ) * ((N : ℝ) + 1) * T_c * δ₂ ^ ((1 : ℝ) / p) * Λstar +
            2 * C_coars * δ₂ ^ (γ / p - 1) * Λstar =
            ((N : ℝ) * ((N : ℝ) + 2) * T_c * δ₂ ^ ((1 : ℝ) / p) +
              2 * C_coars * δ₂ ^ (γ / p - 1)) * Λstar := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (by linarith) hΛstar0
      dsimp only [C_base]; linarith
    have ht1 : (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) * (ω u v) ^ (((k.1 + 1 : ℕ) : ℝ) / p) ≤
        (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) * δ₂ ^ ((1 : ℝ) / p) *
          (ω u v) ^ ((k.1 : ℝ) / p) := by
      calc _ ≤ (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) *
              (δ₂ ^ ((1 : ℝ) / p) * (ω u v) ^ ((k.1 : ℝ) / p)) :=
            mul_le_mul_of_nonneg_left hpow_step1 (by positivity)
        _ = _ := by ring
    have ht2 : C_coars * (Δ + ε + Λstar) * (ω u v) ^ (γ / p) ≤
        C_coars * (Δ + ε + Λstar) * δ₂ ^ (γ / p - 1) * (ω u v) ^ ((k.1 : ℝ) / p) := by
      calc _ ≤ C_coars * (Δ + ε + Λstar) *
              (δ₂ ^ (γ / p - 1) * (ω u v) ^ ((k.1 : ℝ) / p)) :=
            mul_le_mul_of_nonneg_left hpow_step2 (by positivity)
        _ = _ := by ring
    calc ‖smoothSignature N (augPath x₁ y₁) u v k - smoothSignature N (augPath x₂ y₂) u v k‖
        ≤ (T_c * ((N : ℝ) * Δ + ε) +
            (N : ℝ) * T_c * ((N : ℝ) * Δ + Λstar) * δ₂ ^ ((1 : ℝ) / p) +
            C_coars * (Δ + ε + Λstar) * δ₂ ^ (γ / p - 1)) *
            (ω u v) ^ ((k.1 : ℝ) / p) := by linarith
      _ ≤ (C_base * (Δ₀ + ε) + (1 / 2) * Λstar) * (ω u v) ^ ((k.1 : ℝ) / p) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hωuv0 _)
  have hΛ_le : Λstar ≤ 2 * C_base * (Δ₀ + ε) := by
    have hcs : Λstar ≤ C_base * (Δ₀ + ε) + (1 / 2) * Λstar := csInf_le hbdd hcontr_mem
    linarith
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hq0 : 0 < p / (k.1 : ℝ) := div_pos hp0 (Nat.cast_pos.mpr (by omega))
    have hpvar := pVarOn_le_of_control hq0 hΛstar0 hω_res le_rfl hs₀T le_rfl
      (fun u v hu huv hv ↦ by
        simpa only [show (p / (k.1 : ℝ))⁻¹ = (k.1 : ℝ) / p by field_simp] using
          hΛstar_mem.2 u v hu huv hv k hk)
    rw [show (p / (k.1 : ℝ))⁻¹ = (k.1 : ℝ) / p by field_simp] at hpvar
    exact hpvar.trans ((mul_le_of_le_one_right hΛstar0
      (Real.rpow_le_one hω0 hω1 (by positivity))).trans hΛ_le)
  · have hinc : ‖(y₁ T - y₁ s₀) - (y₂ T - y₂ s₀)‖ ≤ 2 * C_base * (Δ₀ + ε) := by
      have h1 := norm_sub_sub_le_smoothSignature_augPath_one hN hx₁ hy₁ hx₂ hy₂ s₀ T
      have h2 := hΛstar_mem.2 s₀ T le_rfl hs₀T le_rfl ⟨1, Nat.lt_succ_of_le hN⟩ le_rfl
      simp only [Nat.cast_one] at h2
      have h3 : (ω s₀ T) ^ ((1 : ℝ) / p) ≤ 1 := Real.rpow_le_one hω0 hω1 (by positivity)
      exact h1.trans (h2.trans ((mul_le_of_le_one_right hΛstar0 h3).trans hΛ_le))
    have heq : y₁ T - y₂ T = (y₁ s₀ - y₂ s₀) + ((y₁ T - y₁ s₀) - (y₂ T - y₂ s₀)) := by abel
    rw [heq]
    have htri := norm_add_le (y₁ s₀ - y₂ s₀) ((y₁ T - y₁ s₀) - (y₂ T - y₂ s₀))
    dsimp only [Δ₀] at hinc ⊢
    linarith

/-- Positive-scale global Lipschitz estimate for smooth classical RDE solutions on $[a, b]$. -/
private lemma dist_smoothGeometricPRoughPath_rde_le_pos
    {p γ M R : ℝ} (hp : 1 ≤ p) (hR : 0 ≤ R)
    (hγp : p < γ) (hord : lipGammaOrder γ = ⌊p⌋₊) (hγN : (⌊p⌋₊ : ℝ) < γ)
    (hγ1 : γ ≤ (⌊p⌋₊ : ℝ) + 1) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (_hV : IsLipGamma γ M V)
        {a b ε : ℝ} (_hab : a ≤ b) (_hε : 0 < ε)
        {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
        (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
        (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
        (_hode₁ : ∀ r ∈ Set.Icc a b, deriv y₁ r = V (y₁ r) (deriv x₁ r))
        (_hode₂ : ∀ r ∈ Set.Icc a b, deriv y₂ r = V (y₂ r) (deriv x₂ r)),
        dist (smoothGeometricPRoughPath hp a b x₁ hx₁) (trivialGeometricPRoughPath d hp a b) ≤ R →
        dist (smoothGeometricPRoughPath hp a b x₂ hx₂) (trivialGeometricPRoughPath d hp a b) ≤ R →
        ‖y₁ a - y₂ a‖ ≤ ε →
        dist (smoothGeometricPRoughPath hp a b x₁ hx₁)
          (smoothGeometricPRoughPath hp a b x₂ hx₂) ≤ ε →
        dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
          (smoothGeometricPRoughPath hp a b y₂ hy₂) ≤ L * ε := by
  set N := ⌊p⌋₊
  have hN : 1 ≤ N := Nat.floor_pos.mpr hp
  have hNp : (N : ℝ) ≤ p := Nat.floor_le (zero_le_one.trans hp)
  have hpN1 : p < (N : ℝ) + 1 := Nat.lt_floor_add_one p
  obtain ⟨B_pvar, B_ω, hBpvar1, hBω0, hglob⟩ :=
    pVarOn_augPath_global_le (d := d) (e := e) (M := M) hp hR hord hγN hγ1
  obtain ⟨δ₂, C_base, hδ₂0, _hδ₂1, hCbase0, hloc⟩ :=
    twoPath_local_contraction (d := d) (e := e) (M := M) hp hN hNp hpN1 hγp hord hγN hγ1
  set W_max := 2 * B_ω + 2 * ((N : ℝ) * (max 1 R) ^ p) + (N : ℝ)
  set K_max := ⌊W_max / δ₂⌋₊ + 1
  set Q := 2 * (1 + 2 * C_base)
  have hQ1 : 1 ≤ Q := by linarith
  set M_step := 2 * (1 + (N : ℝ) * B_pvar) * Q
  have hQ_le_M : Q ≤ M_step := by
    have h1 : (1 : ℝ) ≤ 2 * (1 + (N : ℝ) * B_pvar) := by
      have : 0 ≤ (N : ℝ) * B_pvar := by positivity
      linarith
    calc Q = 1 * Q := (one_mul Q).symm
      _ ≤ 2 * (1 + (N : ℝ) * B_pvar) * Q := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hM1 : 1 ≤ M_step := hQ1.trans hQ_le_M
  set L := (N : ℝ) * (M_step ^ K_max * (4 * C_base))
  refine ⟨L, by positivity, ?_⟩
  intro V hV a b ε hab hε x₁ x₂ y₁ y₂ hx₁ hy₁ hx₂ hy₂ hode₁ hode₂ hR₁ hR₂ hy0 hXdist
  obtain ⟨hpvarZ₁, hωZ₁_ab⟩ := hglob V hV hab hx₁ hy₁ hode₁ hR₁
  obtain ⟨hpvarZ₂, hωZ₂_ab⟩ := hglob V hV hab hx₂ hy₂ hode₂ hR₂
  let ω₁ := sigControl p N (augPath x₁ y₁)
  let ω₂ := sigControl p N (augPath x₂ y₂)
  let ωX₁ := sigControl p N x₁
  let ωX₂ := sigControl p N x₂
  let ωXd := sigDiffControl p N x₁ x₂ ε
  let ωbar : ℝ → ℝ → ℝ := fun u v ↦ ω₁ u v + ω₂ u v + ωX₁ u v + ωX₂ u v + ωXd u v
  have hω₁ : IsControlOn ω₁ a b := isControlOn_sigControl hp hNp (contDiff_augPath hx₁ hy₁)
  have hω₂ : IsControlOn ω₂ a b := isControlOn_sigControl hp hNp (contDiff_augPath hx₂ hy₂)
  have hωX₁ : IsControlOn ωX₁ a b := isControlOn_sigControl hp hNp hx₁
  have hωX₂ : IsControlOn ωX₂ a b := isControlOn_sigControl hp hNp hx₂
  have hωXd : IsControlOn ωXd a b := isControlOn_sigDiffControl hp hNp hε hx₁ hx₂
  have hωbar : IsControlOn ωbar a b := (((hω₁.add hω₂).add hωX₁).add hωX₂).add hωXd
  have hωbar_cont : ∀ s ∈ Set.Icc a b, ContinuousOn (fun t ↦ ωbar s t) (Set.Icc s b) :=
    fun s hs ↦ ((((continuousOn_sigControl hp hNp (contDiff_augPath hx₁ hy₁) hs.1 hs.2).add
      (continuousOn_sigControl hp hNp (contDiff_augPath hx₂ hy₂) hs.1 hs.2)).add
      (continuousOn_sigControl hp hNp hx₁ hs.1 hs.2)).add
      (continuousOn_sigControl hp hNp hx₂ hs.1 hs.2)).add
      (continuousOn_sigDiffControl hp hNp hx₁ hx₂ hs.1 hs.2)
  have hωbar_ab : ωbar a b ≤ W_max := by
    have h1 : ωX₁ a b ≤ (N : ℝ) * (max 1 R) ^ p := sigControl_le_of_dist_trivial hp hx₁ hR₁
    have h2 : ωX₂ a b ≤ (N : ℝ) * (max 1 R) ^ p := sigControl_le_of_dist_trivial hp hx₂ hR₂
    have h3 : ωXd a b ≤ (N : ℝ) := sigDiffControl_le_floor hp hε hx₁ hx₂ hXdist
    dsimp only [ωbar, W_max]; linarith
  obtain ⟨K, t, hK_le, ht0, htl, ht_mono, ht_small⟩ :=
    exists_greedy_control_partition hωbar hab hωbar_cont hδ₂0
  have hK_max : K ≤ K_max := hK_le.trans (Nat.add_le_add_right
    (Nat.floor_mono (div_le_div_of_nonneg_right hωbar_ab hδ₂0.le)) 1)
  have ht_mem : ∀ i : Fin (K + 1), t i ∈ Set.Icc a b := fun i ↦
    ⟨ht0 ▸ ht_mono (Fin.zero_le i), htl ▸ ht_mono (Fin.le_last i)⟩
  have hdom_X₁ : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N x₁ u v l‖ ≤ (ωbar u v) ^ ((l.1 : ℝ) / p) := fun u v hu huv hv l hl ↦
    (norm_smoothSignature_le_sigControl hp hNp hx₁ hu huv hv l hl).trans
      (Real.rpow_le_rpow (hωX₁.nonneg hu huv hv) (by
        have := hω₁.nonneg hu huv hv; have := hω₂.nonneg hu huv hv
        have := hωX₂.nonneg hu huv hv; have := hωXd.nonneg hu huv hv
        dsimp only [ωbar]; linarith) (by positivity))
  have hdom_Z₁ : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₁ y₁) u v l‖ ≤ (ωbar u v) ^ ((l.1 : ℝ) / p) :=
    fun u v hu huv hv l hl ↦
      (norm_smoothSignature_le_sigControl hp hNp (contDiff_augPath hx₁ hy₁) hu huv hv l hl).trans
        (Real.rpow_le_rpow (hω₁.nonneg hu huv hv) (by
          have := hω₂.nonneg hu huv hv; have := hωX₁.nonneg hu huv hv
          have := hωX₂.nonneg hu huv hv; have := hωXd.nonneg hu huv hv
          dsimp only [ωbar]; linarith) (by positivity))
  have hdom_Z₂ : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N (augPath x₂ y₂) u v l‖ ≤ (ωbar u v) ^ ((l.1 : ℝ) / p) :=
    fun u v hu huv hv l hl ↦
      (norm_smoothSignature_le_sigControl hp hNp (contDiff_augPath hx₂ hy₂) hu huv hv l hl).trans
        (Real.rpow_le_rpow (hω₂.nonneg hu huv hv) (by
          have := hω₁.nonneg hu huv hv; have := hωX₁.nonneg hu huv hv
          have := hωX₂.nonneg hu huv hv; have := hωXd.nonneg hu huv hv
          dsimp only [ωbar]; linarith) (by positivity))
  have hdom_Xd : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∀ l : Fin (N + 1), 1 ≤ l.1 →
      ‖smoothSignature N x₁ u v l - smoothSignature N x₂ u v l‖ ≤
        ε * (ωbar u v) ^ ((l.1 : ℝ) / p) := fun u v hu huv hv l hl ↦
    (norm_smoothSignature_sub_le_sigDiffControl hp hNp hε hx₁ hx₂ hu huv hv l hl).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hωXd.nonneg hu huv hv) (by
        have := hω₁.nonneg hu huv hv; have := hω₂.nonneg hu huv hv
        have := hωX₁.nonneg hu huv hv; have := hωX₂.nonneg hu huv hv
        dsimp only [ωbar]; linarith) (by positivity)) hε.le)
  have hchen₁ : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (smoothSignature N (augPath x₁ y₁) u v)
        (smoothSignature N (augPath x₁ y₁) v w) = smoothSignature N (augPath x₁ y₁) u w :=
    fun u v w _ _ _ _ _ _ ↦ tensorMul_smoothSignature (contDiff_augPath hx₁ hy₁) u v w
  have hchen₂ : ∀ u v w, a ≤ u → u ≤ b → a ≤ v → v ≤ b → a ≤ w → w ≤ b →
      tensorMul (smoothSignature N (augPath x₂ y₂) u v)
        (smoothSignature N (augPath x₂ y₂) v w) = smoothSignature N (augPath x₂ y₂) u w :=
    fun u v w _ _ _ _ _ _ ↦ tensorMul_smoothSignature (contDiff_augPath hx₂ hy₂) u v w
  have hfin₁ : ∀ j : Fin (N + 1), 1 ≤ j.1 →
      ePVarOn (p / (j.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v j) a b ≠ ⊤ :=
    fun j hj ↦ ePVarOn_smoothSignature_ne_top hp (contDiff_augPath hx₁ hy₁) hj
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)).trans hNp)
  have hfin₂ : ∀ j : Fin (N + 1), 1 ≤ j.1 →
      ePVarOn (p / (j.1 : ℝ)) (fun u v ↦ smoothSignature N (augPath x₂ y₂) u v j) a b ≠ ⊤ :=
    fun j hj ↦ ePVarOn_smoothSignature_ne_top hp (contDiff_augPath hx₂ hy₂) hj
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)).trans hNp)
  have hind : ∀ r : ℕ, (hr : r ≤ K) →
      ‖y₁ (t ⟨r, Nat.lt_succ_of_le hr⟩) - y₂ (t ⟨r, Nat.lt_succ_of_le hr⟩)‖ ≤ Q ^ r * ε ∧
      ∀ k : Fin (N + 1), 1 ≤ k.1 →
        pVarOn (p / (k.1 : ℝ))
          (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v k -
            smoothSignature N (augPath x₂ y₂) u v k) a (t ⟨r, Nat.lt_succ_of_le hr⟩) ≤
          M_step ^ r * (4 * C_base * ε) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨?_, fun k hk ↦ ?_⟩
        · change ‖y₁ (t 0) - y₂ (t 0)‖ ≤ _
          rw [ht0, pow_zero, one_mul]; exact hy0
        · have hq0 : 0 < p / (k.1 : ℝ) :=
            div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
          have hdiag : smoothSignature N (augPath x₁ y₁) a a k -
              smoothSignature N (augPath x₂ y₂) a a k = 0 := by
            funext w; rw [Pi.sub_apply, smoothSignature_apply, smoothSignature_apply]
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
            revert w; rw [hm]; intro w
            rw [smoothSignatureLevel_self_succ, smoothSignatureLevel_self_succ, sub_self]; rfl
          change pVarOn (p / (k.1 : ℝ)) _ a (t 0) ≤ _
          rw [ht0, pVarOn_self hq0 hdiag]
          positivity
    | succ r ih =>
        intro hr
        have hrK : r ≤ K := Nat.le_of_succ_le hr
        obtain ⟨hy_r, hpvar_r⟩ := ih hrK
        let idx : Fin K := ⟨r, hr⟩
        have hy_r' : ‖y₁ (t idx.castSucc) - y₂ (t idx.castSucc)‖ ≤ Q ^ r * ε := hy_r
        have hpvar_r' : ∀ k : Fin (N + 1), 1 ≤ k.1 →
            pVarOn (p / (k.1 : ℝ))
              (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v k -
                smoothSignature N (augPath x₂ y₂) u v k) a (t idx.castSucc) ≤
              M_step ^ r * (4 * C_base * ε) := hpvar_r
        have htr_a : a ≤ t idx.castSucc := (ht_mem idx.castSucc).1
        have htr_step : t idx.castSucc ≤ t idx.succ := ht_mono (Fin.castSucc_le_succ idx)
        have htr1_b : t idx.succ ≤ b := (ht_mem idx.succ).2
        have hloc_i := hloc V hV hx₁ hy₁ hx₂ hy₂ hode₁ hode₂ hωbar htr_a htr_step htr1_b hε.le
          (ht_small idx)
          (fun u v hu huv hv ↦ hdom_X₁ u v (htr_a.trans hu) huv (hv.trans htr1_b))
          (fun u v hu huv hv ↦ hdom_Z₁ u v (htr_a.trans hu) huv (hv.trans htr1_b))
          (fun u v hu huv hv ↦ hdom_Z₂ u v (htr_a.trans hu) huv (hv.trans htr1_b))
          (fun u v hu huv hv ↦ hdom_Xd u v (htr_a.trans hu) huv (hv.trans htr1_b))
        have hQr1 : 1 ≤ Q ^ r := one_le_pow₀ hQ1
        have hsep : ‖y₁ (t idx.castSucc) - y₂ (t idx.castSucc)‖ + ε ≤ 2 * Q ^ r * ε := by
          have : ε ≤ Q ^ r * ε := le_mul_of_one_le_left hε.le hQr1
          linarith
        refine ⟨?_, fun k hk ↦ ?_⟩
        · have hy_next : ‖y₁ (t idx.succ) - y₂ (t idx.succ)‖ ≤ Q ^ (r + 1) * ε := by
            calc ‖y₁ (t idx.succ) - y₂ (t idx.succ)‖
                ≤ (1 + 2 * C_base) * (‖y₁ (t idx.castSucc) - y₂ (t idx.castSucc)‖ + ε) := hloc_i.2
              _ ≤ (1 + 2 * C_base) * (2 * Q ^ r * ε) :=
                  mul_le_mul_of_nonneg_left hsep (by linarith)
              _ = Q ^ (r + 1) * ε := by dsimp only [Q]; rw [pow_succ]; ring
          exact hy_next
        · have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
          have hpiece_j : ∀ j : Fin (N + 1), 1 ≤ j.1 →
              pVarOn (p / (j.1 : ℝ))
                (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v j -
                  smoothSignature N (augPath x₂ y₂) u v j)
                (t idx.castSucc) (t idx.succ) ≤ M_step ^ r * (4 * C_base * ε) := fun j hj ↦ by
            calc pVarOn (p / (j.1 : ℝ)) _ (t idx.castSucc) (t idx.succ)
                ≤ 2 * C_base * (‖y₁ (t idx.castSucc) - y₂ (t idx.castSucc)‖ + ε) := hloc_i.1 j hj
              _ ≤ 2 * C_base * (2 * Q ^ r * ε) :=
                  mul_le_mul_of_nonneg_left hsep (by linarith)
              _ = Q ^ r * (4 * C_base * ε) := by ring
              _ ≤ M_step ^ r * (4 * C_base * ε) :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hQ_le_M r)
                    (by positivity)
          have hpatch := pVarOn_sub_chen_patch hp (fun _ _ _ _ _ _ ↦ funext fun _ ↦ rfl)
            (fun _ _ _ _ _ _ ↦ funext fun _ ↦ rfl) hchen₁ hchen₂ hfin₁ hfin₂
            le_rfl htr_a htr_step htr1_b hk hkp
          set D_r := M_step ^ r * (4 * C_base * ε)
          have hDr0 : 0 ≤ D_r := by positivity
          have hsum_bd : ∑ j ∈ Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1),
              (pVarOn (p / (j.1 : ℝ))
                (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ -
                  smoothSignature N (augPath x₂ y₂) u v ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩)
                a (t idx.castSucc) *
               pVarOn (p / ((k.1 - j.1 : ℕ) : ℝ))
                (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v
                  ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)
                (t idx.castSucc) (t idx.succ) +
               pVarOn (p / (j.1 : ℝ))
                (fun u v ↦ smoothSignature N (augPath x₂ y₂) u v
                  ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩)
                a (t idx.castSucc) *
               pVarOn (p / ((k.1 - j.1 : ℕ) : ℝ))
                (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v
                    ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ -
                  smoothSignature N (augPath x₂ y₂) u v
                    ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)
                (t idx.castSucc) (t idx.succ)) ≤
              (N : ℝ) * (2 * D_r * B_pvar) := by
            calc ∑ j ∈ Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1), _
                ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1),
                    (2 * D_r * B_pvar) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hj' := (Finset.mem_filter.mp hj).2
                  have h1 := hpvar_r' ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ hj'.1
                  have hkj1 : 1 ≤ k.1 - j.1 := by omega
                  have h2 : pVarOn (p / ((k.1 - j.1 : ℕ) : ℝ))
                      (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v
                        ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩)
                      (t idx.castSucc) (t idx.succ) ≤ B_pvar :=
                    (pVarOn_mono_Icc
                      (div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr hkj1))
                      (hfin₁ ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ hkj1)
                      htr_a htr1_b).trans
                      (hpvarZ₁ ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ hkj1)
                  have h3 : pVarOn (p / (j.1 : ℝ))
                      (fun u v ↦ smoothSignature N (augPath x₂ y₂) u v
                        ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩)
                      a (t idx.castSucc) ≤ B_pvar :=
                    (pVarOn_mono_Icc
                      (div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr hj'.1))
                      (hfin₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ hj'.1)
                      le_rfl (htr_step.trans htr1_b)).trans
                      (hpvarZ₂ ⟨j.1, Nat.lt_of_lt_of_le j.2 k.2⟩ hj'.1)
                  have h4 := hpiece_j ⟨k.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ hkj1
                  have hm1 := mul_le_mul h1 h2 (pVarOn_nonneg ..) hDr0
                  have hm2 := mul_le_mul h3 h4 (pVarOn_nonneg ..) (by linarith)
                  linarith
              _ = ((Finset.univ.filter
                    (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1)).card : ℝ) *
                    (2 * D_r * B_pvar) := by simp
              _ ≤ (N : ℝ) * (2 * D_r * B_pvar) := by
                  have hsub : Finset.univ.filter (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1) ⊆
                      Finset.univ.erase (0 : Fin (k.1 + 1)) := by
                    intro j hj
                    have hj' := (Finset.mem_filter.mp hj).2
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                      Fin.val_zero]; omega
                  have hcard : (Finset.univ.filter
                      (fun j : Fin (k.1 + 1) ↦ 1 ≤ j.1 ∧ j.1 < k.1)).card ≤ N := by
                    have h1 := Finset.card_le_card hsub
                    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at h1
                    have := k.2; omega
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          have hstep_le : pVarOn (p / (k.1 : ℝ))
              (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v k -
                smoothSignature N (augPath x₂ y₂) u v k) a (t idx.succ) ≤
              M_step ^ (r + 1) * (4 * C_base * ε) := by
            have ha1 := hpvar_r' k hk
            have hb1 := hpiece_j k hk
            have htot : 2 * (1 + (N : ℝ) * B_pvar) * D_r ≤ M_step * D_r := by
              have h1 : 2 * (1 + (N : ℝ) * B_pvar) ≤ M_step := by
                dsimp only [M_step]
                exact le_mul_of_one_le_right (by positivity) hQ1
              exact mul_le_mul_of_nonneg_right h1 hDr0
            calc pVarOn (p / (k.1 : ℝ)) _ a (t idx.succ)
                ≤ D_r + D_r + (N : ℝ) * (2 * D_r * B_pvar) := by linarith
              _ = 2 * (1 + (N : ℝ) * B_pvar) * D_r := by ring
              _ ≤ M_step * D_r := htot
              _ = M_step ^ (r + 1) * (4 * C_base * ε) := by
                  dsimp only [D_r]; rw [pow_succ]; ring
          exact hstep_le
  have hpvar_ab : ∀ k : Fin (N + 1), 1 ≤ k.1 →
      pVarOn (p / (k.1 : ℝ))
        (fun u v ↦ smoothSignature N y₁ u v k - smoothSignature N y₂ u v k) a b ≤
      M_step ^ K_max * (4 * C_base * ε) := by
    intro k hk
    have hq0 : 0 < p / (k.1 : ℝ) := div_pos (zero_lt_one.trans_le hp) (Nat.cast_pos.mpr (by omega))
    have hkp : (k.1 : ℝ) ≤ p := (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans hNp
    have hfinZ : ePVarOn (p / (k.1 : ℝ))
        (fun u v ↦ smoothSignature N (augPath x₁ y₁) u v k -
          smoothSignature N (augPath x₂ y₂) u v k) a b ≠ ⊤ :=
      ePVarOn_smoothSignature_sub_ne_top hp (contDiff_augPath hx₁ hy₁)
        (contDiff_augPath hx₂ hy₂) hk hkp
    have hproj := pVarOn_smoothSignature_sub_le_augPath hq0 hx₁ hy₁ hx₂ hy₂ k hfinZ
    have hZ_bd := (hind K le_rfl).2 k hk
    have hlast : (⟨K, Nat.lt_succ_of_le le_rfl⟩ : Fin (K + 1)) = Fin.last K := rfl
    rw [hlast, htl] at hZ_bd
    exact hproj.trans (hZ_bd.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hM1 hK_max) (by positivity)))
  rw [dist_smoothGeometricPRoughPath_eq hp hy₁ hy₂]
  calc ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1),
        pVarOn (p / (k.1 : ℝ))
          (fun u v ↦ smoothSignature N y₁ u v k - smoothSignature N y₂ u v k) a b
      ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 1 ≤ k.1),
          M_step ^ K_max * (4 * C_base * ε) :=
        Finset.sum_le_sum fun k hk ↦ hpvar_ab k (Finset.mem_filter.mp hk).2
    _ = L * ε := by simp only [Finset.sum_const, nsmul_eq_mul, card_pos_levels, L]; ring

/-- **Global local Lipschitz estimate for smooth classical RDE solutions**: for every $1 \le p <
\gamma$, $V \in \mathrm{Lip}^\gamma(M)$, and radius $R \ge 0$, there exists $L \ge 0$ (independent
of $a \le b$ and the smooth paths) such that any two classical $C^1$ RDE solutions driven by smooth
paths in the closed $R$-ball satisfy
$$d(\mathbf{Y}_1, \mathbf{Y}_2) \le L\,(\|y_1(a) - y_2(a)\| + d(\mathbf{X}_1, \mathbf{X}_2)).$$ -/
theorem dist_smoothGeometricPRoughPath_rde_le
    {p γ M R : ℝ} (hp : 1 ≤ p) (hγ : p < γ) (hR : 0 ≤ R)
    (V : (Fin e → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin e → ℝ)) (hV : IsLipGamma γ M V) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {a b : ℝ} (_hab : a ≤ b)
        {x₁ x₂ : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin e → ℝ}
        (hx₁ : ContDiff ℝ 1 x₁) (hy₁ : ContDiff ℝ 1 y₁)
        (hx₂ : ContDiff ℝ 1 x₂) (hy₂ : ContDiff ℝ 1 y₂)
        (_hode₁ : ∀ r ∈ Set.Icc a b, deriv y₁ r = V (y₁ r) (deriv x₁ r))
        (_hode₂ : ∀ r ∈ Set.Icc a b, deriv y₂ r = V (y₂ r) (deriv x₂ r)),
        dist (smoothGeometricPRoughPath hp a b x₁ hx₁) (trivialGeometricPRoughPath d hp a b) ≤ R →
        dist (smoothGeometricPRoughPath hp a b x₂ hx₂) (trivialGeometricPRoughPath d hp a b) ≤ R →
        dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
          (smoothGeometricPRoughPath hp a b y₂ hy₂) ≤
          L * (‖y₁ a - y₂ a‖ +
            dist (smoothGeometricPRoughPath hp a b x₁ hx₁)
              (smoothGeometricPRoughPath hp a b x₂ hx₂)) := by
  obtain ⟨hγ'p, hγ'1, hord', hV'⟩ := isLipGamma_reduce_floor hp hγ hV
  have hγ'N : (⌊p⌋₊ : ℝ) < min γ ((⌊p⌋₊ : ℝ) + 1) :=
    (Nat.floor_le (zero_le_one.trans hp)).trans_lt hγ'p
  obtain ⟨L, hL0, hpos⟩ :=
    dist_smoothGeometricPRoughPath_rde_le_pos (d := d) (e := e) (M := M) hp hR hγ'p hord' hγ'N hγ'1
  refine ⟨L, hL0, ?_⟩
  intro a b hab x₁ x₂ y₁ y₂ hx₁ hy₁ hx₂ hy₂ hode₁ hode₂ hR₁ hR₂
  set s := ‖y₁ a - y₂ a‖ +
    dist (smoothGeometricPRoughPath hp a b x₁ hx₁) (smoothGeometricPRoughPath hp a b x₂ hx₂)
  have hs0 : 0 ≤ s := add_nonneg (norm_nonneg _) dist_nonneg
  rcases hs0.eq_or_lt with h0 | hgt
  · have hle_all : ∀ η : ℝ, 0 < η →
        dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
          (smoothGeometricPRoughPath hp a b y₂ hy₂) ≤ L * η := fun η hη ↦ by
      have hd0 : 0 ≤ dist (smoothGeometricPRoughPath hp a b x₁ hx₁)
          (smoothGeometricPRoughPath hp a b x₂ hx₂) := dist_nonneg
      have hn0 : 0 ≤ ‖y₁ a - y₂ a‖ := norm_nonneg _
      exact hpos V hV' hab hη hx₁ hy₁ hx₂ hy₂ hode₁ hode₂ hR₁ hR₂
        (by linarith) (by linarith)
    rw [← h0, mul_zero]
    by_contra hpos_d
    push Not at hpos_d
    let η := dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
      (smoothGeometricPRoughPath hp a b y₂ hy₂) / (2 * (L + 1))
    have hη : 0 < η := div_pos hpos_d (by linarith)
    have h1 := hle_all η hη
    have h2 : L * η < dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
        (smoothGeometricPRoughPath hp a b y₂ hy₂) := by
      dsimp only [η]
      have hL_lt : L < 2 * (L + 1) := by linarith
      calc L * (dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
              (smoothGeometricPRoughPath hp a b y₂ hy₂) / (2 * (L + 1)))
          = (L / (2 * (L + 1))) * dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
              (smoothGeometricPRoughPath hp a b y₂ hy₂) := by ring
        _ < 1 * dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
              (smoothGeometricPRoughPath hp a b y₂ hy₂) :=
            mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr hL_lt) hpos_d
        _ = dist (smoothGeometricPRoughPath hp a b y₁ hy₁)
              (smoothGeometricPRoughPath hp a b y₂ hy₂) := one_mul _
    linarith
  · exact hpos V hV' hab hgt hx₁ hy₁ hx₂ hy₂ hode₁ hode₂ hR₁ hR₂
      (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left (norm_nonneg _))

end TwoPathLipschitz

end ProbabilityTheory
