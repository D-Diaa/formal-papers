module

public import PaperLib.Dynamics.YoungTower.TiltedDifferentiability
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Nagaev–Guivarc'h Tilted Pressure Curve, Green–Kubo Variance, and Spectral Regimes

Constructs the leading eigenvalue surface and `C^2` renewal pressure curve `Λ(t)` for
`tiltedFamily` via the Banach-space implicit function theorem, proving the Green–Kubo coboundary
variance identity, supercritical contraction, and subcritical finite-truncation cone growth.

## Main declarations

- `Dynamics.exists_pow_norm_lt_one_of_upperTriangular`,
  `Dynamics.cone_growth_of_close_to_upperTriangular`
- `Dynamics.IsFullBranchGibbsMarkov.integral_generalTiltedCLM_zero_mul`,
  `Dynamics.IsFullBranchGibbsMarkov.exists_tilted_pressure_package`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace Dynamics

/-! ### Section 1: Abstract Upper-Triangular Contraction and Subcritical Cone Growth -/

section UpperTriangular

private lemma exists_pow_le_of_lt_one_press {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ n : ℕ, r ^ n ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hr1
  exact ⟨n, hn.le⟩

private lemma clm_pow_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) : ∀ n : ℕ, ‖T ^ n‖ ≤ ‖T‖ ^ n
  | 0 => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le (T ^ n) T).trans (mul_le_mul_of_nonneg_right (clm_pow_norm_le T n)
      (norm_nonneg T))

private lemma proj_pow_eq_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (u : E) (lam : ℝ)
    (hℓu : ℓ u = 1) (hAu : A u = lam • u) :
    let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ℓ.smulRight u
    let B : E →L[ℝ] E := P_op.comp (A.comp P_op)
    ∀ (m : ℕ) (x : E), P_op ((A ^ m) x) = (B ^ m) (P_op x) := by
  intro P_op B
  have hPu : P_op u = 0 := by
    dsimp only [P_op]
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hℓu,
      one_smul, sub_self]
  have hP_A : ∀ x : E, P_op (A x) = B (P_op x) := fun x ↦ by
    have hx_split : x = P_op x + (ℓ x) • u := by
      dsimp only [P_op]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_add_cancel]
    have hP_idem : P_op (P_op x) = P_op x := by
      dsimp only [P_op]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        map_sub, map_smul, hℓu, smul_eq_mul, mul_one, sub_self, zero_smul, sub_zero]
    conv_lhs => rw [hx_split, map_add, map_smul, hAu, map_add, map_smul, map_smul, hPu,
      smul_zero, smul_zero, add_zero]
    dsimp only [B]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP_idem]
  intro m; induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rw [pow_succ', clm_mul_apply, hP_A, ih, pow_succ', clm_mul_apply]

/-- Upper-triangular geometric contraction when the simple leading eigenvalue satisfies
`0 ≤ lam < 1` and the reduced block `B` has `‖B ^ M‖ < 1`. -/
theorem exists_pow_norm_lt_one_of_upperTriangular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (u : E) (lam : ℝ)
    (hℓu : ℓ u = 1) (hAu : A u = lam • u) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    {M : ℕ} (hM : 1 ≤ M)
    (hBM : ‖(ContinuousLinearMap.id ℝ E - ℓ.smulRight u).comp
      (A.comp (ContinuousLinearMap.id ℝ E - ℓ.smulRight u)) ^ M‖ < 1) :
    ∃ (C r : ℝ), 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ m : ℕ, ‖A ^ m‖ ≤ C * r ^ m := by
  let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ℓ.smulRight u
  let B : E →L[ℝ] E := P_op.comp (A.comp P_op)
  have hBM' : ‖B ^ M‖ < 1 := hBM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set qM : ℝ := max ‖B ^ M‖ (1 / 2)
  have hqM_pos : 0 < qM := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hqM_lt1 : qM < 1 := max_lt hBM' (by norm_num)
  set θB : ℝ := qM ^ (1 / (M : ℝ))
  have hθB_pos : 0 < θB := Real.rpow_pos_of_pos hqM_pos _
  have hθB_lt1 : θB < 1 := Real.rpow_lt_one hqM_pos.le hqM_lt1 (div_pos zero_lt_one hM_pos)
  have hθB_pow : ‖B ^ M‖ ≤ θB ^ M := by
    have heq : θB ^ M = qM := by
      dsimp only [θB]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqM_pos.le, one_div_mul_cancel hM_pos.ne',
        Real.rpow_one]
    rw [heq]; exact le_max_left _ _
  set CB : ℝ := 1 + ∑ i ∈ Finset.range M, ‖B ^ i‖ / θB ^ i
  have hCB_pos : 0 < CB := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _)
      (pow_nonneg hθB_pos.le i)))
  have hB_decay : ∀ m : ℕ, ‖B ^ m‖ ≤ CB * θB ^ m := fun m ↦ by
    have hdiv := (Nat.div_add_mod m M).symm
    set q := m / M
    set rem := m % M
    have hrem_lt : rem < M := Nat.mod_lt m (by omega)
    have hrem_le : ‖B ^ rem‖ / θB ^ rem ≤ CB :=
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hθB_pos.le i))
        (Finset.mem_range.mpr hrem_lt)).trans (le_add_of_nonneg_left zero_le_one)
    have hrem_b : ‖B ^ rem‖ ≤ CB * θB ^ rem :=
      (div_le_iff₀ (pow_pos hθB_pos rem)).mp hrem_le
    have hq_b : ‖(B ^ M) ^ q‖ ≤ (θB ^ M) ^ q :=
      (clm_pow_norm_le (B ^ M) q).trans (pow_le_pow_left₀ (norm_nonneg _) hθB_pow q)
    rw [hdiv, pow_add, pow_mul]
    calc ‖(B ^ M) ^ q * B ^ rem‖ ≤ ‖(B ^ M) ^ q‖ * ‖B ^ rem‖ := norm_mul_le _ _
      _ ≤ (θB ^ M) ^ q * (CB * θB ^ rem) :=
          mul_le_mul hq_b hrem_b (norm_nonneg _) (pow_nonneg (pow_nonneg hθB_pos.le M) q)
      _ = CB * θB ^ (M * q + rem) := by
          rw [← pow_mul, show θB ^ (M * q) * (CB * θB ^ rem) =
            CB * (θB ^ (M * q) * θB ^ rem) by ring, ← pow_add]
  set r : ℝ := (max lam θB + 1) / 2
  have hr_gt_lam : lam < r := by
    dsimp only [r]; linarith [le_max_left lam θB, max_lt hlam1 hθB_lt1]
  have hr_gt_θ : θB ≤ r := by
    dsimp only [r]; linarith [le_max_right lam θB, max_lt hlam1 hθB_lt1]
  have hr_pos : 0 < r := lt_of_lt_of_le hθB_pos hr_gt_θ
  have hr_lt1 : r < 1 := by dsimp only [r]; linarith [max_lt hlam1 hθB_lt1]
  set Kw : ℝ := CB * ‖P_op‖
  set Kc : ℝ := max ‖ℓ‖ ((‖ℓ‖ * ‖A‖ * Kw) / (r - lam))
  have hKw0 : 0 ≤ Kw := mul_nonneg hCB_pos.le (norm_nonneg P_op)
  set C_tot : ℝ := Kw + Kc * ‖u‖ + 1
  refine ⟨C_tot, r, by positivity, hr_pos, hr_lt1, fun m ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hw_m : ∀ k : ℕ, ‖P_op ((A ^ k) x)‖ ≤ Kw * ‖x‖ * r ^ k := fun k ↦ by
    rw [proj_pow_eq_aux A ℓ u lam hℓu hAu k x]
    calc ‖(B ^ k) (P_op x)‖ ≤ ‖B ^ k‖ * ‖P_op x‖ := (B ^ k).le_opNorm _
      _ ≤ (CB * θB ^ k) * (‖P_op‖ * ‖x‖) :=
          mul_le_mul (hB_decay k) (P_op.le_opNorm x) (norm_nonneg _)
            (mul_nonneg hCB_pos.le (pow_nonneg hθB_pos.le k))
      _ = Kw * ‖x‖ * θB ^ k := by dsimp only [Kw]; ring
      _ ≤ Kw * ‖x‖ * r ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθB_pos.le hr_gt_θ k)
            (mul_nonneg hKw0 (norm_nonneg x))
  have hc_m : ∀ k : ℕ, |ℓ ((A ^ k) x)| ≤ Kc * ‖x‖ * r ^ k := by
    intro k; induction k with
    | zero =>
      have h0 : (A ^ 0) x = x := rfl
      rw [h0, pow_zero, mul_one, ← Real.norm_eq_abs]
      exact (ℓ.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
    | succ k ih =>
      have hsplit : (A ^ k) x = P_op ((A ^ k) x) + (ℓ ((A ^ k) x)) • u := by
        dsimp only [P_op]
        rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
          sub_add_cancel]
      have hstep : ℓ ((A ^ (k + 1)) x) =
          ℓ (A (P_op ((A ^ k) x))) + lam * ℓ ((A ^ k) x) := by
        conv_lhs => rw [pow_succ', clm_mul_apply, hsplit, map_add, map_smul, hAu, smul_smul,
          map_add, map_smul, hℓu, smul_eq_mul, mul_one]
        ring
      have hterm1 : |ℓ (A (P_op ((A ^ k) x)))| ≤ (r - lam) * Kc * ‖x‖ * r ^ k := by
        have h1 : |ℓ (A (P_op ((A ^ k) x)))| ≤ ‖ℓ‖ * ‖A‖ * ‖P_op ((A ^ k) x)‖ := by
          rw [← Real.norm_eq_abs]
          exact (ℓ.le_opNorm _).trans
            ((mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg ℓ)).trans_eq
              (mul_assoc _ _ _).symm)
        have hKc_ge : ‖ℓ‖ * ‖A‖ * Kw ≤ (r - lam) * Kc := by
          have hm := (div_le_iff₀ (sub_pos.mpr hr_gt_lam)).mp
            (le_max_right ‖ℓ‖ ((‖ℓ‖ * ‖A‖ * Kw) / (r - lam)))
          linarith
        calc |ℓ (A (P_op ((A ^ k) x)))|
          _ ≤ (‖ℓ‖ * ‖A‖) * (Kw * ‖x‖ * r ^ k) :=
              h1.trans
                (mul_le_mul_of_nonneg_left (hw_m k) (mul_nonneg (norm_nonneg ℓ) (norm_nonneg A)))
          _ = (‖ℓ‖ * ‖A‖ * Kw) * (‖x‖ * r ^ k) := by ring
          _ ≤ ((r - lam) * Kc) * (‖x‖ * r ^ k) :=
              mul_le_mul_of_nonneg_right hKc_ge
                (mul_nonneg (norm_nonneg x) (pow_nonneg hr_pos.le k))
          _ = (r - lam) * Kc * ‖x‖ * r ^ k := by ring
      rw [hstep]
      calc |ℓ (A (P_op ((A ^ k) x))) + lam * ℓ ((A ^ k) x)|
        _ ≤ |ℓ (A (P_op ((A ^ k) x)))| + lam * |ℓ ((A ^ k) x)| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hlam0])
        _ ≤ (r - lam) * Kc * ‖x‖ * r ^ k + lam * (Kc * ‖x‖ * r ^ k) :=
            add_le_add hterm1 (mul_le_mul_of_nonneg_left ih hlam0)
        _ = Kc * ‖x‖ * r ^ (k + 1) := by rw [pow_succ]; ring
  have hsplit_m : (A ^ m) x = P_op ((A ^ m) x) + (ℓ ((A ^ m) x)) • u := by
    dsimp only [P_op]
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      sub_add_cancel]
  rw [hsplit_m]
  calc ‖P_op ((A ^ m) x) + (ℓ ((A ^ m) x)) • u‖
    _ ≤ ‖P_op ((A ^ m) x)‖ + |ℓ ((A ^ m) x)| * ‖u‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ Kw * ‖x‖ * r ^ m + (Kc * ‖x‖ * r ^ m) * ‖u‖ :=
        add_le_add (hw_m m) (mul_le_mul_of_nonneg_right (hc_m m) (norm_nonneg u))
    _ = (Kw + Kc * ‖u‖) * r ^ m * ‖x‖ := by ring
    _ ≤ C_tot * r ^ m * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (pow_nonneg hr_pos.le m))
          (norm_nonneg x)

/-- Subcritical cone invariance and `2 ^ k` growth for perturbations `A'` close to `A` when the
simple leading eigenvalue satisfies `1 < lam` and `‖B ^ M‖ < 1`. -/
theorem cone_growth_of_close_to_upperTriangular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (u : E) (lam : ℝ)
    (hℓu : ℓ u = 1) (hAu : A u = lam • u) (hlam1 : 1 < lam)
    {M : ℕ} (hM : 1 ≤ M)
    (hBM : ‖(ContinuousLinearMap.id ℝ E - ℓ.smulRight u).comp
      (A.comp (ContinuousLinearMap.id ℝ E - ℓ.smulRight u)) ^ M‖ < 1) :
    ∃ (m₀ : ℕ) (ε_op K_v : ℝ), 1 ≤ m₀ ∧ 0 < ε_op ∧ 0 < K_v ∧
      ∀ A' : E →L[ℝ] E, ‖A' ^ m₀ - A ^ m₀‖ ≤ ε_op →
        ∀ k : ℕ, (2 : ℝ) ^ k ≤ ℓ ((A' ^ (k * m₀)) u) ∧
          ‖(A' ^ (k * m₀)) u‖ ≤ K_v * ℓ ((A' ^ (k * m₀)) u) := by
  let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - ℓ.smulRight u
  let B : E →L[ℝ] E := P_op.comp (A.comp P_op)
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam1
  obtain ⟨q₁, hq₁⟩ := exists_pow_le_of_lt_one_press (inv_nonneg.mpr hlam_pos.le)
    (inv_lt_one_of_one_lt₀ hlam1) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨q₂, hq₂⟩ := exists_pow_le_of_lt_one_press (norm_nonneg (B ^ M)) hBM
    (by norm_num : (0 : ℝ) < 1 / 4)
  set q : ℕ := max 1 (max q₁ q₂)
  set m₀ : ℕ := M * q
  have hm₀ : 1 ≤ m₀ := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega)
      (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))
  have hlam_m₀ : 4 ≤ lam ^ m₀ := by
    have hqm : q₁ ≤ m₀ := (le_max_left q₁ q₂).trans
      ((le_max_right 1 _).trans (Nat.le_mul_of_pos_left q (by omega)))
    have hinv_le : (lam⁻¹) ^ m₀ ≤ 1 / 4 :=
      (pow_le_pow_of_le_one (inv_nonneg.mpr hlam_pos.le) (inv_lt_one_of_one_lt₀ hlam1).le
        hqm).trans hq₁
    rw [inv_pow] at hinv_le
    have hp := pow_pos hlam_pos m₀
    have hm := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hp.le)
    rw [show 4 * lam ^ m₀ * (lam ^ m₀)⁻¹ = 4 by field_simp [hp.ne']] at hm
    linarith
  have hB_m₀ : ‖B ^ m₀‖ ≤ 1 / 4 := by
    rw [pow_mul]
    exact (clm_pow_norm_le (B ^ M) q).trans
      ((pow_le_pow_of_le_one (norm_nonneg _) hBM.le
        ((le_max_right q₁ q₂).trans (le_max_right 1 _))).trans hq₂)
  have hAm₀_u : (A ^ m₀) u = (lam ^ m₀) • u := by
    clear hm₀ hlam_m₀ hB_m₀
    induction m₀ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', clm_mul_apply, ih, map_smul, hAu, smul_smul, mul_comm, ← pow_succ']
  set δ : ℝ := 1 / (4 * (‖ℓ‖ + 1) * (‖A ^ m₀‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  set K_v : ℝ := δ + ‖u‖ + 1
  have hKv_pos : 0 < K_v := by positivity
  set ε_op : ℝ := δ / (4 * (‖ℓ‖ + 1) * (‖P_op‖ + 1) * K_v)
  have hε_pos : 0 < ε_op := by positivity
  refine ⟨m₀, ε_op, K_v, hm₀, hε_pos, hKv_pos, fun A' hA' ↦ ?_⟩
  set D : E →L[ℝ] E := A' ^ m₀ - A ^ m₀
  have hA'_eq : A' ^ m₀ = A ^ m₀ + D := (add_sub_cancel _ _).symm
  have hcone_norm : ∀ v : E, 0 ≤ ℓ v → ‖P_op v‖ ≤ δ * ℓ v → ‖v‖ ≤ K_v * ℓ v := by
    intro v hℓv hPv
    have hv_split : v = P_op v + (ℓ v) • u := by
      dsimp only [P_op]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_add_cancel]
    conv_lhs => rw [hv_split]
    calc ‖P_op v + (ℓ v) • u‖ ≤ ‖P_op v‖ + |ℓ v| * ‖u‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ δ * ℓ v + ℓ v * ‖u‖ := by
          rw [abs_of_nonneg hℓv]; exact add_le_add hPv le_rfl
      _ ≤ K_v * ℓ v := by dsimp only [K_v]; nlinarith
  have hcone_step : ∀ v : E, 0 ≤ ℓ v → ‖P_op v‖ ≤ δ * ℓ v →
      2 * ℓ v ≤ ℓ ((A' ^ m₀) v) ∧ ‖P_op ((A' ^ m₀) v)‖ ≤ δ * ℓ ((A' ^ m₀) v) := by
    intro v hℓv hPv
    have hv_split : v = P_op v + (ℓ v) • u := by
      dsimp only [P_op]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        sub_add_cancel]
    have hv_norm : ‖v‖ ≤ K_v * ℓ v := hcone_norm v hℓv hPv
    have hℓ_Am₀_P : |ℓ ((A ^ m₀) (P_op v))| ≤ (1 / 4 : ℝ) * ℓ v := by
      have h1 : |ℓ ((A ^ m₀) (P_op v))| ≤ (‖ℓ‖ * ‖A ^ m₀‖ * δ) * ℓ v := by
        rw [← Real.norm_eq_abs]
        exact (ℓ.le_opNorm _).trans
          (((mul_le_mul_of_nonneg_left ((A ^ m₀).le_opNorm _) (norm_nonneg ℓ)).trans
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hPv (norm_nonneg _)) (norm_nonneg ℓ))).trans_eq
            (by ring))
      have hδ_prod : ‖ℓ‖ * ‖A ^ m₀‖ * δ ≤ 1 / 4 := by
        calc ‖ℓ‖ * ‖A ^ m₀‖ * δ
          _ ≤ (‖ℓ‖ + 1) * (‖A ^ m₀‖ + 1) * δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)) hδ_pos.le
          _ = 1 / 4 := by
            dsimp only [δ]
            field_simp [show (‖ℓ‖ + 1 : ℝ) ≠ 0 by positivity,
              show (‖A ^ m₀‖ + 1 : ℝ) ≠ 0 by positivity]
      exact h1.trans (mul_le_mul_of_nonneg_right hδ_prod hℓv)
    have hℓ_D : |ℓ (D v)| ≤ (1 / 4 : ℝ) * ℓ v := by
      have h1 : |ℓ (D v)| ≤ ‖ℓ‖ * ε_op * K_v * ℓ v := by
        rw [← Real.norm_eq_abs]
        calc ‖ℓ (D v)‖ ≤ ‖ℓ‖ * (‖D‖ * ‖v‖) :=
              (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg ℓ))
          _ ≤ ‖ℓ‖ * (ε_op * (K_v * ℓ v)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hA' hv_norm (norm_nonneg v) hε_pos.le) (norm_nonneg ℓ)
          _ = ‖ℓ‖ * ε_op * K_v * ℓ v := by ring
      have hδ_le1 : δ ≤ 1 := by
        dsimp only [δ]
        exact div_le_one_of_le₀
          (by nlinarith [norm_nonneg ℓ, norm_nonneg (A ^ m₀)]) (by positivity)
      have hε_prod : ‖ℓ‖ * ε_op * K_v ≤ 1 / 4 := by
        calc ‖ℓ‖ * ε_op * K_v
          _ = ‖ℓ‖ * 1 * (K_v * ε_op) := by ring
          _ ≤ (‖ℓ‖ + 1) * (‖P_op‖ + 1) * (K_v * ε_op) :=
              mul_le_mul
                (mul_le_mul (by linarith) (le_add_of_nonneg_left (norm_nonneg P_op))
                  zero_le_one (by positivity))
                le_rfl (by positivity) (by positivity)
          _ = δ / 4 := by
            dsimp only [ε_op]
            field_simp [show (‖ℓ‖ + 1 : ℝ) ≠ 0 by positivity,
              show (‖P_op‖ + 1 : ℝ) ≠ 0 by positivity, hKv_pos.ne']
          _ ≤ 1 / 4 := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hε_prod hℓv)
    have hℓ_Am₀ : ℓ ((A ^ m₀) v) = lam ^ m₀ * ℓ v + ℓ ((A ^ m₀) (P_op v)) := by
      conv_lhs => rw [hv_split, map_add, map_smul, hAm₀_u, smul_smul, map_add, map_smul,
        hℓu, smul_eq_mul, mul_one]
      ring
    have hℓ_next : 2 * ℓ v ≤ ℓ ((A' ^ m₀) v) := by
      rw [hA'_eq, add_apply, map_add, hℓ_Am₀]
      have hmin_lam : 4 * ℓ v ≤ lam ^ m₀ * ℓ v := mul_le_mul_of_nonneg_right hlam_m₀ hℓv
      have ha1 := neg_abs_le (ℓ ((A ^ m₀) (P_op v)))
      have ha2 := neg_abs_le (ℓ (D v))
      linarith
    refine ⟨hℓ_next, ?_⟩
    have hP_Am₀ : ‖P_op ((A ^ m₀) v)‖ ≤ (1 / 4 : ℝ) * δ * ℓ v := by
      rw [proj_pow_eq_aux A ℓ u lam hℓu hAu m₀ v]
      calc ‖(B ^ m₀) (P_op v)‖ ≤ ‖B ^ m₀‖ * ‖P_op v‖ := (B ^ m₀).le_opNorm _
        _ ≤ (1 / 4 : ℝ) * (δ * ℓ v) := mul_le_mul hB_m₀ hPv (norm_nonneg _) (by norm_num)
        _ = (1 / 4 : ℝ) * δ * ℓ v := by ring
    have hP_D : ‖P_op (D v)‖ ≤ (1 / 4 : ℝ) * δ * ℓ v := by
      calc ‖P_op (D v)‖ ≤ ‖P_op‖ * (‖D‖ * ‖v‖) :=
            (P_op.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg P_op))
        _ ≤ ‖P_op‖ * (ε_op * (K_v * ℓ v)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hA' hv_norm (norm_nonneg v) hε_pos.le) (norm_nonneg P_op)
        _ = (1 * ‖P_op‖ * (K_v * ε_op)) * ℓ v := by ring
        _ ≤ ((‖ℓ‖ + 1) * (‖P_op‖ + 1) * (K_v * ε_op)) * ℓ v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul
                (mul_le_mul (le_add_of_nonneg_left (norm_nonneg ℓ))
                  (le_add_of_nonneg_right zero_le_one)
                  (norm_nonneg P_op) (by positivity))
                le_rfl (by positivity) (by positivity))
              hℓv
        _ = (1 / 4 : ℝ) * δ * ℓ v := by
            dsimp only [ε_op]
            field_simp [show (‖ℓ‖ + 1 : ℝ) ≠ 0 by positivity,
              show (‖P_op‖ + 1 : ℝ) ≠ 0 by positivity, hKv_pos.ne']
    conv_lhs => rw [hA'_eq, add_apply, map_add]
    calc ‖P_op ((A ^ m₀) v) + P_op (D v)‖
      _ ≤ ‖P_op ((A ^ m₀) v)‖ + ‖P_op (D v)‖ := norm_add_le _ _
      _ ≤ (1 / 4 : ℝ) * δ * ℓ v + (1 / 4 : ℝ) * δ * ℓ v := add_le_add hP_Am₀ hP_D
      _ ≤ δ * (2 * ℓ v) := by nlinarith [hδ_pos.le]
      _ ≤ δ * ℓ ((A' ^ m₀) v) := mul_le_mul_of_nonneg_left hℓ_next hδ_pos.le
  suffices hind : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ℓ (((A' ^ m₀) ^ k) u) ∧
      ‖P_op (((A' ^ m₀) ^ k) u)‖ ≤ δ * ℓ (((A' ^ m₀) ^ k) u) by
    intro k
    rw [mul_comm k m₀, pow_mul]
    rcases hind k with ⟨h1, h2⟩
    exact ⟨h1, hcone_norm _ ((pow_nonneg zero_le_two k).trans h1) h2⟩
  intro k; induction k with
  | zero =>
    have h0 : ((A' ^ m₀) ^ 0) u = u := rfl
    rw [h0, pow_zero, hℓu]
    refine ⟨le_rfl, ?_⟩
    have hPu : P_op u = 0 := by
      dsimp only [P_op]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hℓu,
        one_smul, sub_self]
    rw [hPu, norm_zero, mul_one]; exact hδ_pos.le
  | succ k ih =>
    rw [pow_succ' (2 : ℝ) k, pow_succ' (A' ^ m₀) k, clm_mul_apply]
    have hℓ_nn : 0 ≤ ℓ (((A' ^ m₀) ^ k) u) := (pow_nonneg zero_le_two k).trans ih.1
    rcases hcone_step (((A' ^ m₀) ^ k) u) hℓ_nn ih.2 with ⟨h1, h2⟩
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 zero_le_two).trans h1, h2⟩

end UpperTriangular

/-! ### Section 2: `L^2`-Koopman Duality and Pressure Package via Implicit Function Theorem -/

section PressurePackage

private lemma hasDerivAt_clm_apply_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → E →L[ℝ] F} {c' : E →L[ℝ] F}
    {u : ℝ → E} {u' : E} {x : ℝ} (hc : HasDerivAt c c' x) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun s ↦ c s (u s)) (c x u' + c' (u x)) x := by
  refine (hc.hasFDerivAt.clm_apply hu.hasFDerivAt).hasDerivAt.congr_deriv ?_
  change (c x) ((1 : ℝ) • u') + ((1 : ℝ) • c') (u x) = c x u' + c' (u x)
  rw [one_smul, one_smul]

private lemma mul_three_le_cubes_aux {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  set m := max a (max b c)
  have hm0 : 0 ≤ m := le_trans ha (le_max_left _ _)
  have hprod : a * b * c ≤ m ^ 3 := by
    have h1 : a ≤ m := le_max_left _ _
    have h2 : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    calc a * b * c ≤ (m * m) * m :=
          mul_le_mul (mul_le_mul h1 h2 hb hm0) h3 hc (mul_nonneg hm0 hm0)
      _ = m ^ 3 := by ring
  refine hprod.trans ?_
  dsimp only [m]
  rcases max_choice a (max b c) with hm | hm
  · rw [hm]; linarith [pow_nonneg hb 3, pow_nonneg hc 3]
  · rw [hm]
    rcases max_choice b c with hbc | hbc
    · rw [hbc]; linarith [pow_nonneg ha 3, pow_nonneg hc 3]
    · rw [hbc]; linarith [pow_nonneg ha 3, pow_nonneg hb 3]

private lemma pow_le_const_mul_exp_aux {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∃ Ck > 0, ∀ z : ℝ, 0 ≤ z → z ^ k ≤ Ck * Real.exp (α * z) := by
  refine ⟨(Nat.factorial k : ℝ) / α ^ k + 1, by positivity, fun z hz ↦ ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (α * z) (mul_nonneg hα.le hz) k
  rw [mul_pow] at h1
  have h2 : α ^ k * z ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (α * z) := by
    have hm := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1
    linarith
  have h3 : z ^ k ≤ ((Nat.factorial k : ℝ) / α ^ k) * Real.exp (α * z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα k)]
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

/-- Zero-parameter Koopman duality for `generalTiltedCLM` against any test function `χ` growing at
most like `exp(α * V)`. -/
lemma integral_generalTiltedCLM_zero_mul (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_3w : Integrable (fun x : Q ↦ Real.exp (3 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    {μ : J → Q → ℝ} (hμm : ∀ j, Measurable (μ j))
    {d_deg : ℕ} {Aμ Lμ : ℝ} (hμ : h.IsPolyBranch Rbar Rj ρ γ μ d_deg Aμ Lμ)
    {M_fn : Q → ℝ} (hMm : Measurable M_fn) (hM_eq : ∀ j, ∀ x ∈ P j, μ j x = M_fn x)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    {χ : Q → ℝ} (hχm : Measurable χ) {Bχ : ℝ} (hBχ0 : 0 ≤ Bχ)
    (hBχ : ∀ y ∈ GoodRoofSet fbar Rbar ρ, |χ y| ≤ Bχ * Real.exp (α * roofEnvelope fbar Rbar ρ y)) :
    Integrable (fun x : Q ↦ M_fn x * v.extZero x * χ (fbar x)) νbar ∧
      ∫ y, (h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ (0, 0) v).extZero y * χ y ∂νbar =
        ∫ x, M_fn x * v.extZero x * χ (fbar x) ∂νbar := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hpt_pair : ∀ (u : WeightedHolder S V α γ) (y : Q),
      |u.extZero y * χ y| ≤ (‖u‖ * Bχ) * Real.exp (2 * α * V y) := fun u y ↦ by
    by_cases hy : y ∈ S
    · rw [u.extZero_of_mem hy, abs_mul]
      exact (mul_le_mul (u.abs_apply_le_norm ⟨y, hy⟩) (hBχ y hy) (abs_nonneg _)
        (mul_nonneg (norm_nonneg u) (Real.exp_pos _).le)).trans_eq
        (by rw [show 2 * α * V y = α * V y + α * V y by ring, Real.exp_add]; ring)
    · rw [u.extZero_of_notMem hy, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg u) hBχ0) (Real.exp_pos _).le
  have hint_pair : ∀ u : WeightedHolder S V α γ,
      Integrable (fun y : Q ↦ u.extZero y * χ y) νbar := fun u ↦
    Integrable.mono' (hInt_2w.const_mul (‖u‖ * Bχ))
      ((u.measurable_extZero hSm hVm hγ0).mul hχm).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hpt_pair u y))
  set I2 : ℝ := ∫ y, Real.exp (2 * α * V y) ∂νbar
  let ℓ_χ : WeightedHolder S V α γ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ∫ y, u.extZero y * χ y ∂νbar
        map_add' := fun u₁ u₂ ↦ by
          have heq : (fun y ↦ (u₁ + u₂).extZero y * χ y) =
              fun y ↦ u₁.extZero y * χ y + u₂.extZero y * χ y := funext fun y ↦ by
            by_cases hy : y ∈ S <;>
              simp [WeightedHolder.extZero_of_mem, WeightedHolder.extZero_of_notMem, hy, add_mul]
          rw [heq, integral_add (hint_pair u₁) (hint_pair u₂)]
        map_smul' := fun c u ↦ by
          have heq : (fun y ↦ (c • u).extZero y * χ y) =
              fun y ↦ c * (u.extZero y * χ y) := funext fun y ↦ by
            by_cases hy : y ∈ S <;>
              simp [WeightedHolder.extZero_of_mem, WeightedHolder.extZero_of_notMem, hy, mul_assoc]
          simp only [RingHom.id_apply, smul_eq_mul]; rw [heq, integral_const_mul] }
      (Bχ * I2)
      (fun u ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |∫ y, u.extZero y * χ y ∂νbar| ≤ ∫ y, |u.extZero y * χ y| ∂νbar := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun y : Q ↦ u.extZero y * χ y) :
              ‖∫ y, u.extZero y * χ y ∂νbar‖ ≤ ∫ y, ‖u.extZero y * χ y‖ ∂νbar)
        exact h1.trans ((integral_mono (hint_pair u).abs (hInt_2w.const_mul _)
          fun y ↦ hpt_pair u y).trans_eq (by rw [integral_const_mul]; dsimp only [I2]; ring)))
  obtain ⟨Cd, hCd, hpow_exp⟩ := pow_le_const_mul_exp_aux hα0 d_deg
  have hAμ0 := hμ.1
  have hint_tot : Integrable (fun x : Q ↦ M_fn x * v.extZero x * χ (fbar x)) νbar := by
    set K_ρ : ℝ := (1 + ρ⁻¹) ^ d_deg
    set K3 : ℝ := Aμ * K_ρ * Cd * ‖v‖ * Bχ
    have hK3 : 0 ≤ K3 := by positivity
    have hdom3 : Integrable
        (fun x : Q ↦ K3 * (2 * Real.exp (3 * α * V x) + Real.exp (3 * α * V (fbar x)))) νbar :=
      ((hInt_3w.const_mul 2).add
        (h.measurePreserving_inv.integrable_comp_of_integrable hInt_3w)).const_mul K3
    refine Integrable.mono' hdom3
      ((hMm.mul (v.measurable_extZero hSm hVm hγ0)).mul
        (hχm.comp h.measurable_f)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ S
    · have hfx : fbar x ∈ S := (mem_goodRoofSet_iff_fbar hρ0 x).mp hx
      rcases Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ x) with ⟨j, hxj⟩
      have hMx : |M_fn x| ≤ (Aμ * K_ρ * Cd) * Real.exp (α * V x) := by
        rw [← hM_eq j x hxj]
        have h1 := hμ.2.2.1 j ⟨fbar x, hfx⟩
        rw [h.inverseBranch_apply j hxj, ← hRj_eq j x hxj] at h1
        have hV_step : V x = (Rbar x : ℝ) + ρ * V (fbar x) := roofEnvelope_eq_add_mul hρ0 hx
        have hVf_le : V (fbar x) ≤ ρ⁻¹ * V x := by
          have hm : ρ * V (fbar x) ≤ V x := by linarith [Nat.cast_nonneg (α := ℝ) (Rbar x)]
          have hm2 := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hρ0.le)
          rwa [inv_mul_cancel_left₀ hρ0.ne'] at hm2
        have hRV : (Rbar x : ℝ) + V (fbar x) ≤ (1 + ρ⁻¹) * V x := by
          have := natCast_le_roofEnvelope hρ0 hx; linarith
        calc |μ j x| ≤ Aμ * ((Rbar x : ℝ) + V (fbar x)) ^ d_deg := h1
          _ ≤ Aμ * (((1 + ρ⁻¹) * V x) ^ d_deg) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _))
                  hRV d_deg) hAμ0
          _ = (Aμ * K_ρ) * (V x) ^ d_deg := by dsimp only [K_ρ]; rw [mul_pow]; ring
          _ ≤ (Aμ * K_ρ) * (Cd * Real.exp (α * V x)) :=
              mul_le_mul_of_nonneg_left (hpow_exp (V x) (roofEnvelope_nonneg _ _ _ _))
                (by positivity)
          _ = (Aμ * K_ρ * Cd) * Real.exp (α * V x) := by ring
      rw [v.extZero_of_mem hx, abs_mul, abs_mul]
      have hcub := mul_three_le_cubes_aux (Real.exp_pos (α * V x)).le
        (Real.exp_pos (α * V x)).le (Real.exp_pos (α * V (fbar x))).le
      have hexp3 : ∀ z : ℝ, (Real.exp (α * z)) ^ 3 = Real.exp (3 * α * z) := fun z ↦ by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp3, hexp3] at hcub
      calc |M_fn x| * |v ⟨x, hx⟩| * |χ (fbar x)|
        _ ≤ ((Aμ * K_ρ * Cd) * Real.exp (α * V x)) * (‖v‖ * Real.exp (α * V x)) *
              (Bχ * Real.exp (α * V (fbar x))) :=
          mul_le_mul
            (mul_le_mul hMx (v.abs_apply_le_norm _) (abs_nonneg _) (by positivity))
            (hBχ (fbar x) hfx) (abs_nonneg _) (by positivity)
        _ = K3 * (Real.exp (α * V x) * Real.exp (α * V x) * Real.exp (α * V (fbar x))) := by
          dsimp only [K3]; ring
        _ ≤ K3 * (2 * Real.exp (3 * α * V x) + Real.exp (3 * α * V (fbar x))) :=
          mul_le_mul_of_nonneg_left (by linarith) hK3
    · rw [v.extZero_of_notMem hx, mul_zero, zero_mul, abs_zero]
      positivity
  refine ⟨hint_tot, ?_⟩
  have ht0 : |(0 : ℝ)| * C₀ ≤ α * (1 - ρ) / 2 := by
    rw [abs_zero, zero_mul]; have := sub_pos.mpr hρ1; positivity
  obtain ⟨_, _, _, _, hbb⟩ :=
    h.hasBranchBounds_generalBranch hRj1 hRj_eq hρ0 hρ1 hα0 hΦ hμ (p := (0, 0)) ht0
  have hsum0 := h.summable_generalBranchCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
    hΦ hμ (p := (0, 0)) ht0 (by simp [hδ₀.le])
  have hm := (ℓ_χ.comp (applyCLM v)).map_tsum hsum0
  simp only [ContinuousLinearMap.comp_apply, applyCLM_apply] at hm
  rw [h.generalTiltedCLM_eq_tsum]
  change ℓ_χ ((∑' j : J, h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j (0, 0)) v) = _
  rw [hm]
  have hbranch_eq : ∀ j : J,
      ℓ_χ (h.generalBranchCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar μ j (0, 0) v) =
      ∫ x in P j, M_fn x * v.extZero x * χ (fbar x) ∂νbar := fun j ↦ by
    have hψm : Measurable (fun x : Q ↦ μ j x * Real.exp ((0 : ℝ) * Φbar x - 0 * (Rj j : ℝ))) :=
      (hμm j).mul (Real.measurable_exp.comp ((hΦm.const_mul _).sub measurable_const))
    have hcongr : ∀ x ∈ P j,
        (μ j x * Real.exp ((0 : ℝ) * Φbar x - 0 * (Rj j : ℝ))) * v.extZero x * χ (fbar x) =
          M_fn x * v.extZero x * χ (fbar x) := fun x hx ↦ by
      rw [zero_mul, zero_mul, sub_zero, Real.exp_zero, mul_one, hM_eq j x hx]
    have hint_pj : IntegrableOn
        (fun x : Q ↦ (μ j x * Real.exp ((0 : ℝ) * Φbar x - 0 * (Rj j : ℝ))) *
          v.extZero x * χ (fbar x))
        (P j) νbar :=
      hint_tot.integrableOn.congr_fun (fun x hx ↦ (hcongr x hx).symm) (h.measurableSet_piece j)
    exact (h.integral_branchOp_mul hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hψm (hbb j) v hχm
      hint_pj).trans (setIntegral_congr_fun (h.measurableSet_piece j) hcongr)
  simp_rw [hbranch_eq]
  rw [← integral_iUnion h.measurableSet_piece h.pairwise_disjoint
    (by rwa [h.iUnion_piece, IntegrableOn, Measure.restrict_univ]),
    h.iUnion_piece, Measure.restrict_univ]

private lemma exists_local_eigenvalue_surface_aux (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α) (hβM_α : β₁ ^ γ * M_α < 1)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_3w : Integrable (fun x : Q ↦ Real.exp (3 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar) :
    let S := GoodRoofSet fbar Rbar ρ
    let V := roofEnvelope fbar Rbar ρ
    let hSm := measurableSet_goodRoofSet h.measurable_f hRm ρ
    let hVm := measurable_roofEnvelope h.measurable_f hRm ρ
    let hV_nn : ∀ x : S, 0 ≤ α * V x.1 :=
      fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)
    let e1 : WeightedHolder S V α γ := WeightedHolder.one hV_nn
    let ℓ0 := WeightedHolder.intCLM hSm hVm hγ0 hInt_w
    let L := h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
    ∃ (M : ℕ) (r₂ : ℝ) (w_eig : ℝ × ℝ → WeightedHolder S V α γ) (lamEig : ℝ × ℝ → ℝ),
      1 ≤ M ∧ 0 < r₂ ∧ r₂ ≤ tiltedRadius ρ α δ₀ C₀ ∧
      w_eig (0, 0) = 0 ∧ lamEig (0, 0) = 1 ∧
      ContDiffOn ℝ 2 w_eig (Metric.ball (0, 0) r₂) ∧
      ContDiffOn ℝ 2 lamEig (Metric.ball (0, 0) r₂) ∧
      (∀ p ∈ Metric.ball (0, 0) r₂,
        L p (e1 + w_eig p) = lamEig p • (e1 + w_eig p) ∧
        ℓ0 (w_eig p) = 0 ∧
        0 ≤ lamEig p ∧
        ‖(ContinuousLinearMap.id ℝ (WeightedHolder S V α γ) - ℓ0.smulRight (e1 + w_eig p)).comp
          ((L p).comp (ContinuousLinearMap.id ℝ (WeightedHolder S V α γ) -
            ℓ0.smulRight (e1 + w_eig p))) ^ M‖ < 1 ∧
        fderiv ℝ lamEig p (0, 1) < 0) := by
  intro S V hSm hVm hV_nn e1 ℓ0 L
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  let L0 := h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  let R_op := h.reducedBaseCLM hRm hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w
  have hL_zero : L (0, 0) = L0 :=
    h.tiltedFamily_zero hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hδ₀ hSum_high hΦ
  have hL0_one : L0 e1 = e1 := h.baseTransferCLM_one hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  have hℓ0_one : ℓ0 e1 = 1 := WeightedHolder.intCLM_one hSm hSc hVm hV_nn hγ0 hInt_w
  have hℓ0_L0 : ∀ u, ℓ0 (L0 u) = ℓ0 u :=
    h.intCLM_baseTransferCLM hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w
  obtain ⟨M, hM1, hRM⟩ := h.exists_pow_norm_le_half_reducedBaseCLM hRm hInt hRj_eq hρ0 hρ1 hα0
    hγ0 hγ1 hM_α1 hβM_α hM_α hInt_w hInt_2w
  have hRM_lt1 : ‖R_op ^ M‖ < 1 := by linarith
  let Q_equiv := equivOfPowNormLtOne R_op hM1 hRM_lt1
  have hQ_apply : ∀ z : WeightedHolder S V α γ, Q_equiv z = z - L0 z + (ℓ0 z) • e1 := fun z ↦ by
    have hc : (Q_equiv : WeightedHolder S V α γ →L[ℝ] WeightedHolder S V α γ) = 1 - R_op :=
      coe_equivOfPowNormLtOne R_op hM1 hRM_lt1
    change (Q_equiv : WeightedHolder S V α γ →L[ℝ] WeightedHolder S V α γ) z = _
    rw [hc]
    change z - (L0 z - (ℓ0 z) • e1) = _
    abel
  set r_dom : ℝ := tiltedRadius ρ α δ₀ C₀
  have hr_dom : 0 < r_dom := tiltedRadius_pos hρ1 hα0 hδ₀ hΦ.1
  let Ψ : (ℝ × ℝ) × (WeightedHolder S V α γ × ℝ) → WeightedHolder S V α γ × ℝ :=
    fun pq ↦ (L pq.1 (e1 + pq.2.1) - pq.2.2 • (e1 + pq.2.1), ℓ0 pq.2.1)
  let u₀ : (ℝ × ℝ) × (WeightedHolder S V α γ × ℝ) := ((0, 0), (0, 1))
  have hΨ_u₀ : Ψ u₀ = (0, 0) := by
    dsimp only [Ψ, u₀]
    rw [hL_zero, add_zero, hL0_one, one_smul, sub_self, map_zero]
  have hΨ_C2 : ContDiffAt ℝ 2 Ψ u₀ := by
    have hL_C2 : ContDiffAt ℝ 2 (fun pq : (ℝ × ℝ) × (WeightedHolder S V α γ × ℝ) ↦ L pq.1) u₀ :=
      (h.contDiffAt_two_tiltedFamily hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
        (Metric.mem_ball_self hr_dom)).comp u₀ contDiffAt_fst
    have hq1_C2 : ContDiffAt ℝ 2
        (fun pq : (ℝ × ℝ) × (WeightedHolder S V α γ × ℝ) ↦ pq.2.1) u₀ :=
      contDiffAt_fst.comp u₀ contDiffAt_snd
    have hq2_C2 : ContDiffAt ℝ 2
        (fun pq : (ℝ × ℝ) × (WeightedHolder S V α γ × ℝ) ↦ pq.2.2) u₀ :=
      contDiffAt_snd.comp u₀ contDiffAt_snd
    have hv_C2 := (contDiffAt_const (c := e1)).add hq1_C2
    have h1_C2 := isBoundedBilinearMap_apply.contDiff.contDiffAt.comp u₀ (hL_C2.prodMk hv_C2)
    have h2_C2 := isBoundedBilinearMap_smul.contDiff.contDiffAt.comp u₀ (hq2_C2.prodMk hv_C2)
    exact (h1_C2.sub h2_C2).prodMk (ℓ0.contDiff.contDiffAt.comp u₀ hq1_C2)
  let fstW := ContinuousLinearMap.fst ℝ (WeightedHolder S V α γ) ℝ
  let sndW := ContinuousLinearMap.snd ℝ (WeightedHolder S V α γ) ℝ
  let fwdMap : (WeightedHolder S V α γ × ℝ) →L[ℝ] (WeightedHolder S V α γ × ℝ) :=
    ((L0 - ContinuousLinearMap.id ℝ (WeightedHolder S V α γ)).comp fstW -
      sndW.smulRight e1).prod (ℓ0.comp fstW)
  let invMap : (WeightedHolder S V α γ × ℝ) →L[ℝ] (WeightedHolder S V α γ × ℝ) :=
    ((Q_equiv.symm : WeightedHolder S V α γ →L[ℝ] WeightedHolder S V α γ).comp
      ((sndW + ℓ0.comp fstW).smulRight e1 - fstW)).prod (-(ℓ0.comp fstW))
  have hfg : fwdMap ∘L invMap = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun ⟨y, c⟩ ↦ ?_
    have hz_eq : Q_equiv (Q_equiv.symm ((c + ℓ0 y) • e1 - y)) = (c + ℓ0 y) • e1 - y :=
      Q_equiv.apply_symm_apply _
    set z := Q_equiv.symm ((c + ℓ0 y) • e1 - y)
    have hQz : z - L0 z + (ℓ0 z) • e1 = (c + ℓ0 y) • e1 - y := (hQ_apply z).symm.trans hz_eq
    have hℓz : ℓ0 z = c := by
      have hm := congrArg ℓ0 hQz
      rw [map_add, map_sub, hℓ0_L0, sub_self, zero_add, map_smul, hℓ0_one, smul_eq_mul, mul_one,
        map_sub, map_smul, hℓ0_one, smul_eq_mul, mul_one] at hm
      linarith
    refine Prod.ext ?_ hℓz
    change (L0 z - z) - (-ℓ0 y) • e1 = y
    have h1 : z - L0 z = (ℓ0 y) • e1 - y := by
      rw [hℓz] at hQz
      calc z - L0 z = (z - L0 z + c • e1) - c • e1 := by abel
        _ = (ℓ0 y) • e1 - y := by rw [hQz, add_smul]; abel
    rw [neg_smul, show (L0 z - z) - -(ℓ0 y • e1) = -(z - L0 z) + (ℓ0 y) • e1 by abel, h1]; abel
  have hgf : invMap ∘L fwdMap = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun ⟨dw, dlam⟩ ↦ ?_
    set y := (L0 dw - dw) - dlam • e1; set c := ℓ0 dw
    have hℓy : ℓ0 y = -dlam := by
      dsimp only [y]
      rw [map_sub, map_sub, hℓ0_L0, sub_self, zero_sub, map_smul, hℓ0_one, smul_eq_mul, mul_one]
    refine Prod.ext ?_ (by change -ℓ0 y = dlam; rw [hℓy, neg_neg])
    change Q_equiv.symm ((c + ℓ0 y) • e1 - y) = dw
    have harg : (c + ℓ0 y) • e1 - y = Q_equiv dw := by
      rw [hQ_apply dw, hℓy]; dsimp only [y, c]; rw [add_smul, neg_smul]; abel
    rw [harg, Q_equiv.symm_apply_apply]
  have hslice_fderiv : fderiv ℝ Ψ u₀ ∘L .inr ℝ (ℝ × ℝ) (WeightedHolder S V α γ × ℝ) = fwdMap := by
    have h1 : HasFDerivAt (fun q : WeightedHolder S V α γ × ℝ ↦ Ψ ((0, 0), q))
        (fderiv ℝ Ψ u₀ ∘L .inr ℝ (ℝ × ℝ) _) (0, 1) :=
      (hΨ_C2.differentiableAt two_ne_zero).hasFDerivAt.comp (0, 1)
        ((hasFDerivAt_const (0, 0) (0, 1)).prodMk (hasFDerivAt_id (0, 1)))
    have hv_fd : HasFDerivAt (fun q : WeightedHolder S V α γ × ℝ ↦ e1 + q.1) fstW (0, 1) :=
      ((hasFDerivAt_const e1 (0, 1)).add fstW.hasFDerivAt).congr_fderiv (zero_add fstW)
    have hL0v_fd := L0.hasFDerivAt.comp (0, 1) hv_fd
    have hsm_fd := sndW.hasFDerivAt.fun_smul hv_fd
    have h2 : HasFDerivAt (fun q : WeightedHolder S V α γ × ℝ ↦ Ψ ((0, 0), q)) fwdMap (0, 1) := by
      rw [show (fun q : WeightedHolder S V α γ × ℝ ↦ Ψ ((0, 0), q)) =
          fun q ↦ (L0 (e1 + q.1) - q.2 • (e1 + q.1), ℓ0 q.1) from
        funext fun q ↦ by dsimp only [Ψ]; rw [hL_zero]]
      refine ((hL0v_fd.sub hsm_fd).prodMk
        (ℓ0.hasFDerivAt.comp (0, 1) fstW.hasFDerivAt)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨dw, dlam⟩ ↦ Prod.ext ?_ rfl
      change L0 dw - ((1 : ℝ) • dw + dlam • (e1 + 0)) = (L0 dw - dw) - dlam • e1
      rw [one_smul, add_zero]; abel
    exact h1.unique h2
  have if₂ : (fderiv ℝ Ψ u₀ ∘L .inr ℝ (ℝ × ℝ) (WeightedHolder S V α γ × ℝ)).IsInvertible := by
    rw [hslice_fderiv]; exact ContinuousLinearMap.IsInvertible.of_inverse hfg hgf
  obtain ⟨eigPair, heig_0, heig_C2, hev_Ψ⟩ :
      ∃ eigPair : ℝ × ℝ → WeightedHolder S V α γ × ℝ,
        eigPair (0, 0) = (0, 1) ∧ ContDiffAt ℝ 2 eigPair (0, 0) ∧
        (∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), Ψ (p, eigPair p) = (0, 0)) :=
    ⟨hΨ_C2.implicitFunction two_ne_zero if₂,
      hΨ_C2.implicitFunction_apply_self two_ne_zero if₂,
      hΨ_C2.contDiffAt_implicitFunction two_ne_zero if₂,
      by simpa only [u₀, hΨ_u₀] using hΨ_C2.eventually_apply_implicitFunction two_ne_zero if₂⟩
  let w_eig : ℝ × ℝ → WeightedHolder S V α γ := fun p ↦ (eigPair p).1
  let lamEig : ℝ × ℝ → ℝ := fun p ↦ (eigPair p).2
  have hw_0 : w_eig (0, 0) = 0 := congrArg Prod.fst heig_0
  have hlam_0 : lamEig (0, 0) = 1 := congrArg Prod.snd heig_0
  have hw_C2 : ContDiffAt ℝ 2 w_eig (0, 0) := fstW.contDiff.contDiffAt.comp (0, 0) heig_C2
  have hlam_C2 : ContDiffAt ℝ 2 lamEig (0, 0) := sndW.contDiff.contDiffAt.comp (0, 0) heig_C2
  have hlam_s0 : fderiv ℝ lamEig (0, 0) (0, 1) < 0 := by
    have hinj_s : Continuous (fun s : ℝ ↦ ((0 : ℝ), s)) := continuous_const.prodMk continuous_id
    have hev_s : (fun s : ℝ ↦ L (0, s) (e1 + w_eig (0, s))) =ᶠ[𝓝 0]
        fun s ↦ lamEig (0, s) • (e1 + w_eig (0, s)) := by
      filter_upwards [hinj_s.continuousAt.preimage_mem_nhds hev_Ψ] with s hs
      exact sub_eq_zero.mp (congrArg Prod.fst hs)
    have hs_fd : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id 0)
    have h1_poly := h.isPolyBranch_const_one Rbar Rj ρ γ
    let L_s0 := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
      (fun j _ ↦ (1 : ℝ) * (-(Rj j : ℝ))) (0, 0)
    have hL_s_deriv : HasDerivAt (fun s : ℝ ↦ L (0, s)) L_s0 0 := by
      have hfd := (h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
        hΦ h1_poly (Metric.mem_ball_self hr_dom)).comp_hasDerivAt 0 hs_fd
      have hfn : (fun s : ℝ ↦ L (0, s)) =
          (h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ _ ↦ 1)) ∘
            (fun s : ℝ ↦ ((0 : ℝ), s)) := by
        funext s; dsimp only [L, Function.comp_apply]; rw [h.tiltedFamily_eq_generalTiltedCLM]
      rw [hfn]
      refine hfd.congr_deriv ?_
      change (0 : ℝ) • _ + (1 : ℝ) • L_s0 = L_s0
      rw [zero_smul, one_smul, zero_add]
    have hw_s_deriv : HasDerivAt (fun s : ℝ ↦ e1 + w_eig (0, s))
        (fderiv ℝ w_eig (0, 0) (0, 1)) 0 :=
      ((hasDerivAt_const (0 : ℝ) e1).add
        ((hw_C2.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hs_fd)).congr_deriv
        (zero_add _)
    have hlam_s_deriv : HasDerivAt (fun s : ℝ ↦ lamEig (0, s))
        (fderiv ℝ lamEig (0, 0) (0, 1)) 0 :=
      (hlam_C2.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hs_fd
    have hlhs_d : HasDerivAt (fun s : ℝ ↦ L (0, s) (e1 + w_eig (0, s)))
        (L0 (fderiv ℝ w_eig (0, 0) (0, 1)) + L_s0 e1) 0 :=
      (hasDerivAt_clm_apply_aux hL_s_deriv hw_s_deriv).congr_deriv (by rw [hL_zero, hw_0, add_zero])
    have hrhs_d : HasDerivAt (fun s : ℝ ↦ lamEig (0, s) • (e1 + w_eig (0, s)))
        (fderiv ℝ w_eig (0, 0) (0, 1) + (fderiv ℝ lamEig (0, 0) (0, 1)) • e1) 0 :=
      (hlam_s_deriv.smul hw_s_deriv).congr_deriv
        (by rw [hlam_0, hw_0, one_smul, add_zero, add_comm])
    have hd_eq : L0 (fderiv ℝ w_eig (0, 0) (0, 1)) + L_s0 e1 =
        fderiv ℝ w_eig (0, 0) (0, 1) + (fderiv ℝ lamEig (0, 0) (0, 1)) • e1 :=
      (hlhs_d.congr_of_eventuallyEq hev_s.symm).unique hrhs_d
    have hℓ_eq := congrArg ℓ0 hd_eq
    rw [map_add, hℓ0_L0, map_add, map_smul, hℓ0_one, smul_eq_mul, mul_one] at hℓ_eq
    have hderiv_val : fderiv ℝ lamEig (0, 0) (0, 1) = ℓ0 (L_s0 e1) := by linarith
    have hdual_s := (h.integral_generalTiltedCLM_zero_mul hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
      hδ₀ hSum_high hInt_2w hInt_3w hΦm hΦ (fun _ ↦ measurable_const)
      (h.isPolyBranch_mul_neg_roof h1_poly) (M_fn := fun x ↦ -(Rbar x : ℝ))
      (measurable_from_top.comp hRm).neg
      (fun j x hx ↦ by simp [hRj_eq j x hx]) e1 measurable_const zero_le_one
      (fun y hy ↦ by rw [one_mul, abs_one]; exact Real.one_le_exp (hV_nn ⟨y, hy⟩))).2
    have hℓ_Ls0 : ℓ0 (L_s0 e1) = -∫ x, (Rbar x : ℝ) ∂νbar := by
      change ∫ y, (L_s0 e1).extZero y ∂νbar = _
      have he1_ae : (fun x : Q ↦ -(Rbar x : ℝ) * e1.extZero x * 1) =ᵐ[νbar]
          fun x : Q ↦ -(Rbar x : ℝ) := by
        filter_upwards [ae_iff.mpr hSc] with x hx
        rw [e1.extZero_of_mem hx, WeightedHolder.one_apply, mul_one, mul_one]
      have hd1 : ∫ y, (L_s0 e1).extZero y * 1 ∂νbar = ∫ x, -(Rbar x : ℝ) ∂νbar :=
        hdual_s.trans (integral_congr_ae he1_ae)
      simpa only [mul_one, integral_neg] using hd1
    have hR_pos : 0 < ∫ x, (Rbar x : ℝ) ∂νbar := by
      have h1_le : ∀ x : Q, (1 : ℝ) ≤ (Rbar x : ℝ) := fun x ↦ by
        rcases Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ x) with ⟨j, hxj⟩
        rw [hRj_eq j x hxj]; exact_mod_cast hRj1 j
      exact lt_of_lt_of_le zero_lt_one <|
        (by simp : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂νbar).trans_le
          (integral_mono (integrable_const 1) hInt h1_le)
    rw [hderiv_val, hℓ_Ls0]; linarith
  obtain ⟨Uw, hUw_nhds, hw_on⟩ := hw_C2.contDiffOn le_rfl (by decide)
  obtain ⟨Ulam, hUlam_nhds, hlam_on⟩ := hlam_C2.contDiffOn le_rfl (by decide)
  obtain ⟨r_a, hra_pos, hra_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hUw_nhds hUlam_nhds) hev_Ψ)
  set r₁ : ℝ := min r_dom r_a
  have hr₁_pos : 0 < r₁ := lt_min hr_dom hra_pos
  have hB₁_sub : Metric.ball ((0, 0) : ℝ × ℝ) r₁ ⊆ Uw ∩ Ulam :=
    fun p hp ↦ (hra_sub (Metric.ball_subset_ball (min_le_right _ _) hp)).1
  have hlam_C1_fderiv : ContDiffOn ℝ 1 (fderiv ℝ lamEig) (Metric.ball (0, 0) r₁) := by
    have hlam_ball : ContDiffOn ℝ ((1 : ℕ) + 1) lamEig (Metric.ball (0, 0) r₁) := by
      change ContDiffOn ℝ 2 lamEig (Metric.ball (0, 0) r₁)
      exact hlam_on.mono fun p hp ↦ (hB₁_sub hp).2
    exact ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) Metric.isOpen_ball).mp hlam_ball).2.2
  have hcont_dlams : ContinuousAt (fun p : ℝ × ℝ ↦ fderiv ℝ lamEig p (0, 1)) (0, 0) := by
    simpa only [Function.comp_def, applyCLM_apply] using
      ((applyCLM (0, 1)).continuous.comp_continuousOn hlam_C1_fderiv.continuousOn).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))
  let B_fam : ℝ × ℝ → WeightedHolder S V α γ →L[ℝ] WeightedHolder S V α γ := fun p ↦
    (ContinuousLinearMap.id ℝ (WeightedHolder S V α γ) - ℓ0.smulRight (e1 + w_eig p)).comp
      ((L p).comp (ContinuousLinearMap.id ℝ (WeightedHolder S V α γ) -
        ℓ0.smulRight (e1 + w_eig p)))
  have hB_fam_0 : B_fam (0, 0) = R_op := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp only [B_fam]; rw [hL_zero, hw_0, add_zero]
    change (ContinuousLinearMap.id ℝ (WeightedHolder S V α γ) - ℓ0.smulRight e1)
      (L0 (v - (ℓ0 v) • e1)) = L0 v - (ℓ0 v) • e1
    rw [map_sub, map_smul, hL0_one, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, map_sub, hℓ0_L0, map_smul, hℓ0_one, smul_eq_mul,
      mul_one, sub_self, zero_smul, sub_zero]
  have hB_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ‖(B_fam p) ^ M‖) (0, 0) := by
    have hL_cont : ContinuousAt L (0, 0) :=
      (h.contDiffAt_two_tiltedFamily hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
        (Metric.mem_ball_self hr_dom)).continuousAt
    have h1_c : ContinuousAt (fun p : ℝ × ℝ ↦ e1 + w_eig p) (0, 0) :=
      continuousAt_const.add hw_C2.continuousAt
    have hsm_c : ContinuousAt (fun p : ℝ × ℝ ↦ ℓ0.smulRight (e1 + w_eig p)) (0, 0) := by
      simpa only [Function.comp_def, smulRightCLM_apply] using
        (smulRightCLM ℓ0).continuous.continuousAt.comp h1_c
    have hP_cont := (continuousAt_const :
      ContinuousAt (fun _ : ℝ × ℝ ↦ ContinuousLinearMap.id ℝ (WeightedHolder S V α γ)) (0, 0)).sub
      hsm_c
    have hLP_cont :=
      (isBoundedBilinearMap_comp.continuous.continuousAt).comp (hL_cont.prodMk hP_cont)
    have hBf_cont : ContinuousAt B_fam (0, 0) :=
      (isBoundedBilinearMap_comp.continuous.continuousAt).comp (hP_cont.prodMk hLP_cont)
    exact continuous_norm.continuousAt.comp ((continuous_pow M).continuousAt.comp hBf_cont)
  have hev_all : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      0 ≤ lamEig p ∧ ‖(B_fam p) ^ M‖ < 1 ∧ fderiv ℝ lamEig p (0, 1) < 0 := by
    have h1 : ∀ᶠ p in 𝓝 (0, 0), (0 : ℝ) < lamEig p :=
      hlam_C2.continuousAt.eventually (lt_mem_nhds (by rw [hlam_0]; exact zero_lt_one))
    have h2 : ∀ᶠ p in 𝓝 (0, 0), ‖(B_fam p) ^ M‖ < 1 :=
      hB_cont.eventually (gt_mem_nhds (by dsimp only; rw [hB_fam_0]; exact hRM_lt1))
    have h3 : ∀ᶠ p in 𝓝 (0, 0), fderiv ℝ lamEig p (0, 1) < 0 :=
      hcont_dlams.eventually (gt_mem_nhds hlam_s0)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3 using ⟨hp1.le, hp2, hp3⟩
  obtain ⟨r_b, hrb_pos, hrb⟩ := Metric.mem_nhds_iff.mp hev_all
  set r₂ : ℝ := min r₁ r_b
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos hrb_pos
  refine ⟨M, r₂, w_eig, lamEig, hM1, hr₂_pos,
    (min_le_left _ _).trans (min_le_left _ _), hw_0, hlam_0,
    hw_on.mono (fun p hp ↦ (hB₁_sub (Metric.ball_subset_ball (min_le_left _ _) hp)).1),
    hlam_on.mono (fun p hp ↦ (hB₁_sub (Metric.ball_subset_ball (min_le_left _ _) hp)).2),
    fun p hp ↦ ?_⟩
  have hp_Ψ : Ψ (p, eigPair p) = (0, 0) :=
    (hra_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp)).2
  rcases hrb (Metric.ball_subset_ball (min_le_right _ _) hp) with ⟨hlam_nn, hBM_p, hdlam_p⟩
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hp_Ψ), congrArg Prod.snd hp_Ψ, hlam_nn, hBM_p, hdlam_p⟩

private lemma green_kubo_variance_aux (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_3w : Integrable (fun x : Q ↦ Real.exp (3 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    (hΦ_mean : ∫ x, Φbar x ∂νbar = 0)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {Λ : ℝ → ℝ} (hΛ_C2 : ContDiffOn ℝ 2 Λ (Set.Ioo (-t₁) t₁))
    (hΛ0 : Λ 0 = 0)
    {w_P : ℝ → WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ}
    (hwP_C2 : ContDiffAt ℝ 2 w_P 0) (hwP0 : w_P 0 = 0)
    (hdom_ball : ∀ t ∈ Set.Ioo (-t₁) t₁,
      (t, Λ t) ∈ Metric.ball (0 : ℝ × ℝ) (tiltedRadius ρ α δ₀ C₀))
    (heig_curve : ∀ t ∈ Set.Ioo (-t₁) t₁,
      let e1 := WeightedHolder.one (S := GoodRoofSet fbar Rbar ρ) (V := roofEnvelope fbar Rbar ρ)
        (α := α) (γ := γ) (fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _))
      h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, Λ t) (e1 + w_P t) = e1 + w_P t) :
    let w₁ := deriv w_P 0
    deriv Λ 0 = 0 ∧
      Integrable (fun x : Q ↦ (Φbar x + w₁.extZero x - w₁.extZero (fbar x)) ^ 2) νbar ∧
      (∫ x, (Rbar x : ℝ) ∂νbar) * deriv (deriv Λ) 0 =
        ∫ x, (Φbar x + w₁.extZero x - w₁.extZero (fbar x)) ^ 2 ∂νbar := by
  intro w₁
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  have hV_nn : ∀ x : S, 0 ≤ α * V x.1 :=
    fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)
  let e1 : WeightedHolder S V α γ := WeightedHolder.one hV_nn
  let ℓ0 := WeightedHolder.intCLM hSm hVm hγ0 hInt_w
  let L := h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
  let L0 := h.baseTransferCLM hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α
  have hL_zero : L (0, 0) = L0 :=
    h.tiltedFamily_zero hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hδ₀ hSum_high hΦ
  have hℓ0_L0 : ∀ u, ℓ0 (L0 u) = ℓ0 u :=
    h.intCLM_baseTransferCLM hRm hInt hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hInt_w
  have h1_poly := h.isPolyBranch_const_one Rbar Rj ρ γ
  let L_t := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ x ↦ (1 : ℝ) * Φbar x)
  let L_s := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun j _ ↦ (1 : ℝ) * (-(Rj j : ℝ)))
  let K : ℝ → (WeightedHolder S V α γ →L[ℝ] WeightedHolder S V α γ) := fun t ↦ L (t, Λ t)
  let u : ℝ → WeightedHolder S V α γ := fun t ↦ e1 + w_P t
  let K' : ℝ → (WeightedHolder S V α γ →L[ℝ] WeightedHolder S V α γ) :=
    fun t ↦ L_t (t, Λ t) + (deriv Λ t) • L_s (t, Λ t)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-t₁) t₁ := ⟨by linarith, ht₁⟩
  have hIoo_nhds : Set.Ioo (-t₁) t₁ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0_mem
  have hΛ_C2_0 : ContDiffAt ℝ 2 Λ 0 := hΛ_C2.contDiffAt hIoo_nhds
  have hu_C2_0 : ContDiffAt ℝ 2 u 0 := (contDiffAt_const (c := e1)).add hwP_C2
  obtain ⟨Uu, hUu_nhds, hu_on⟩ := hu_C2_0.contDiffOn le_rfl (by decide)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hIoo_nhds hUu_nhds)
  have hK_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r₀, HasDerivAt K (K' t) t := fun t ht ↦ by
    have htI : t ∈ Set.Ioo (-t₁) t₁ := (hr₀_sub ht).1
    have hΛ_diff : HasDerivAt Λ (deriv Λ t) t :=
      ((hΛ_C2.contDiffAt (isOpen_Ioo.mem_nhds htI)).differentiableAt two_ne_zero).hasDerivAt
    have hcurve_d : HasDerivAt (fun s : ℝ ↦ (s, Λ s)) (1, deriv Λ t) t :=
      (hasDerivAt_id t).prodMk hΛ_diff
    have hfd := (h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
      hΦ h1_poly (hdom_ball t htI)).comp_hasDerivAt t hcurve_d
    have hK_eq : K = (h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (fun _ _ ↦ 1)) ∘
        (fun s : ℝ ↦ (s, Λ s)) := by
      funext s; dsimp only [K, L, Function.comp_apply]; rw [h.tiltedFamily_eq_generalTiltedCLM]
    rw [hK_eq]
    refine hfd.congr_deriv ?_
    change (1 : ℝ) • L_t (t, Λ t) + (deriv Λ t) • L_s (t, Λ t) = K' t
    rw [one_smul]
  have hu_deriv : ∀ t ∈ Metric.ball (0 : ℝ) r₀, HasDerivAt u (deriv u t) t := fun t ht ↦ by
    have hnhds : Uu ∈ 𝓝 t :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ht) fun s hs ↦ (hr₀_sub hs).2
    exact ((hu_on.contDiffAt hnhds).differentiableAt two_ne_zero).hasDerivAt
  have hfirst_eq : ∀ t ∈ Metric.ball (0 : ℝ) r₀, K' t (u t) + K t (deriv u t) = deriv u t :=
      fun t ht ↦ by
    have hlhs : HasDerivAt (fun s : ℝ ↦ K s (u s)) (K t (deriv u t) + K' t (u t)) t :=
      hasDerivAt_clm_apply_aux (hK_deriv t ht) (hu_deriv t ht)
    have hev : (fun s : ℝ ↦ K s (u s)) =ᶠ[𝓝 t] u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs using heig_curve s (hr₀_sub hs).1
    have hd := (hlhs.congr_of_eventuallyEq hev.symm).unique (hu_deriv t ht)
    rwa [add_comm] at hd
  have hu0 : u 0 = e1 := by dsimp only [u]; rw [hwP0, add_zero]
  have hK0 : K 0 = L0 := by dsimp only [K]; rw [hΛ0, hL_zero]
  have hdu0 : deriv u 0 = w₁ := by
    have hd : HasDerivAt u w₁ 0 :=
      ((hasDerivAt_const (0 : ℝ) e1).add
        ((hwP_C2.differentiableAt two_ne_zero).hasDerivAt)).congr_deriv (zero_add w₁)
    exact hd.deriv
  have hf0 := hfirst_eq 0 (Metric.mem_ball_self hr₀_pos)
  rw [hu0, hK0, hdu0] at hf0
  have hℓ_K'0 : ℓ0 (K' 0 e1) = 0 := by
    have hm := congrArg ℓ0 hf0
    rw [map_add, hℓ0_L0] at hm; linarith
  have he1_ae_one : ∀ᵐ x ∂νbar, e1.extZero x = 1 := by
    filter_upwards [ae_iff.mpr hSc] with x hx
    rw [e1.extZero_of_mem hx, WeightedHolder.one_apply]
  have h1_bχ : ∀ y ∈ S, |(1 : ℝ)| ≤ 1 * Real.exp (α * V y) :=
    fun y hy ↦ by rw [one_mul, abs_one]; exact Real.one_le_exp (hV_nn ⟨y, hy⟩)
  have hℓ_Lt0_e1 : ℓ0 (L_t (0, 0) e1) = 0 := by
    have hd := (h.integral_generalTiltedCLM_zero_mul hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
      hδ₀ hSum_high hInt_2w hInt_3w hΦm hΦ (fun _ ↦ hΦm.const_mul 1)
      (h.isPolyBranch_mul_obs hΦ h1_poly) (M_fn := Φbar) hΦm
      (fun _ _ _ ↦ one_mul _) e1 measurable_const zero_le_one h1_bχ).2
    change ∫ y, (L_t (0, 0) e1).extZero y ∂νbar = 0
    have hae : (fun x : Q ↦ Φbar x * e1.extZero x * 1) =ᵐ[νbar] Φbar := by
      filter_upwards [he1_ae_one] with x hx; rw [hx, mul_one, mul_one]
    have hd1 : ∫ y, (L_t (0, 0) e1).extZero y * 1 ∂νbar = 0 :=
      hd.trans ((integral_congr_ae hae).trans hΦ_mean)
    simpa only [mul_one] using hd1
  have hℓ_Ls0_e1 : ℓ0 (L_s (0, 0) e1) = -∫ x, (Rbar x : ℝ) ∂νbar := by
    have hd := (h.integral_generalTiltedCLM_zero_mul hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
      hδ₀ hSum_high hInt_2w hInt_3w hΦm hΦ (fun _ ↦ measurable_const)
      (h.isPolyBranch_mul_neg_roof h1_poly) (M_fn := fun x ↦ -(Rbar x : ℝ))
      (measurable_from_top.comp hRm).neg (fun j x hx ↦ by simp [hRj_eq j x hx])
      e1 measurable_const zero_le_one h1_bχ).2
    change ∫ y, (L_s (0, 0) e1).extZero y ∂νbar = _
    have hae : (fun x : Q ↦ -(Rbar x : ℝ) * e1.extZero x * 1) =ᵐ[νbar] fun x ↦ -(Rbar x : ℝ) := by
      filter_upwards [he1_ae_one] with x hx; rw [hx, mul_one, mul_one]
    have hd1 : ∫ y, (L_s (0, 0) e1).extZero y * 1 ∂νbar = ∫ x, -(Rbar x : ℝ) ∂νbar :=
      hd.trans (integral_congr_ae hae)
    simpa only [mul_one, integral_neg] using hd1
  have hR_pos : 0 < ∫ x, (Rbar x : ℝ) ∂νbar := by
    have h1_le : ∀ x : Q, (1 : ℝ) ≤ (Rbar x : ℝ) := fun x ↦ by
      rcases Set.mem_iUnion.mp (h.iUnion_piece ▸ Set.mem_univ x) with ⟨j, hxj⟩
      rw [hRj_eq j x hxj]; exact_mod_cast hRj1 j
    exact lt_of_lt_of_le zero_lt_one <|
      (by simp : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂νbar).trans_le
        (integral_mono (integrable_const 1) hInt h1_le)
  have hdΛ0 : deriv Λ 0 = 0 := by
    have hexp : ℓ0 (K' 0 e1) = ℓ0 (L_t (0, 0) e1) + deriv Λ 0 * ℓ0 (L_s (0, 0) e1) := by
      dsimp only [K']; rw [hΛ0, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    rw [hℓ_K'0, hℓ_Lt0_e1, hℓ_Ls0_e1, zero_add] at hexp
    nlinarith [hR_pos]
  have hK'0_eq : K' 0 = L_t (0, 0) := by
    dsimp only [K']; rw [hΛ0, hdΛ0, zero_smul, add_zero]
  let L_tt0 := h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
    (fun _ x ↦ ((1 : ℝ) * Φbar x) * Φbar x) (0, 0)
  have hK'_deriv0 : HasDerivAt K' (L_tt0 + (deriv (deriv Λ) 0) • L_s (0, 0)) 0 := by
    have hcurve0 : HasDerivAt (fun s : ℝ ↦ (s, Λ s)) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk
        ((hΛ_C2_0.differentiableAt two_ne_zero).hasDerivAt)).congr_deriv (Prod.ext rfl hdΛ0)
    have hLt_d : HasDerivAt (fun s : ℝ ↦ L_t (s, Λ s)) L_tt0 0 := by
      have hfd := (h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
        hΦ (h.isPolyBranch_mul_obs hΦ h1_poly) (hdom_ball 0 h0_mem)).comp_hasDerivAt 0 hcurve0
      refine hfd.congr_deriv ?_
      change (1 : ℝ) • h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
          (fun _ x ↦ ((1 : ℝ) * Φbar x) * Φbar x) (0, Λ 0) +
        (0 : ℝ) • h.generalTiltedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
          (fun j x ↦ ((1 : ℝ) * Φbar x) * -(Rj j : ℝ)) (0, Λ 0) = L_tt0
      rw [one_smul, zero_smul, add_zero, hΛ0]
    have hdΛ_C1 : ContDiffAt ℝ 1 (deriv Λ) 0 :=
      hΛ_C2_0.derivWithin (by decide : (1 : ℕ∞ω) + 1 ≤ 2)
    have hdΛ_d : HasDerivAt (deriv Λ) (deriv (deriv Λ) 0) 0 :=
      (hdΛ_C1.differentiableAt one_ne_zero).hasDerivAt
    have hLs_d : DifferentiableAt ℝ (fun s : ℝ ↦ L_s (s, Λ s)) 0 :=
      (h.hasFDerivAt_generalTiltedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high
        hΦ (h.isPolyBranch_mul_neg_roof h1_poly)
        (hdom_ball 0 h0_mem)).differentiableAt.comp 0 hcurve0.differentiableAt
    have hsm_d : HasDerivAt (fun s : ℝ ↦ (deriv Λ s) • L_s (s, Λ s))
        ((deriv (deriv Λ) 0) • L_s (0, 0)) 0 :=
      (hdΛ_d.smul hLs_d.hasDerivAt).congr_deriv (by rw [hdΛ0, hΛ0, zero_smul, zero_add])
    exact hLt_d.add hsm_d
  have hdu_C1 : ContDiffAt ℝ 1 (deriv u) 0 :=
    hu_C2_0.derivWithin (by decide : (1 : ℕ∞ω) + 1 ≤ 2)
  have hdu_d0 : HasDerivAt (deriv u) (deriv (deriv u) 0) 0 :=
    (hdu_C1.differentiableAt one_ne_zero).hasDerivAt
  have hsecond_eq : (L_tt0 + (deriv (deriv Λ) 0) • L_s (0, 0)) e1 +
      2 • (L_t (0, 0) w₁) + L0 (deriv (deriv u) 0) = deriv (deriv u) 0 := by
    have ht1 : HasDerivAt (fun s : ℝ ↦ K' s (u s))
        (L_t (0, 0) w₁ + (L_tt0 + (deriv (deriv Λ) 0) • L_s (0, 0)) e1) 0 :=
      (hasDerivAt_clm_apply_aux hK'_deriv0
        ((hu_deriv 0 (Metric.mem_ball_self hr₀_pos)).congr_deriv hdu0)).congr_deriv
        (by rw [hK'0_eq, hu0])
    have ht2 : HasDerivAt (fun s : ℝ ↦ K s (deriv u s))
        (L0 (deriv (deriv u) 0) + L_t (0, 0) w₁) 0 :=
      (hasDerivAt_clm_apply_aux
        ((hK_deriv 0 (Metric.mem_ball_self hr₀_pos)).congr_deriv hK'0_eq) hdu_d0).congr_deriv
        (by rw [hK0, hdu0])
    have hev : (fun s : ℝ ↦ K' s (u s) + K s (deriv u s)) =ᶠ[𝓝 0] deriv u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)] with s hs using
        hfirst_eq s hs
    have hd := ((ht1.add ht2).congr_of_eventuallyEq hev.symm).unique hdu_d0
    rw [two_smul]; abel_nf at hd ⊢; exact hd
  have hℓ_sec := congrArg ℓ0 hsecond_eq
  rw [map_add, map_add, hℓ0_L0, add_apply, smul_apply,
    map_add, map_smul, smul_eq_mul, hℓ_Ls0_e1, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hℓ_sec
  have hdual_tt := h.integral_generalTiltedCLM_zero_mul hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
    hδ₀ hSum_high hInt_2w hInt_3w hΦm hΦ (fun _ ↦ (hΦm.const_mul 1).mul hΦm)
    (h.isPolyBranch_mul_obs hΦ (h.isPolyBranch_mul_obs hΦ h1_poly))
    (M_fn := fun x ↦ Φbar x ^ 2) (hΦm.pow_const 2)
    (fun _ x _ ↦ by change (1 * Φbar x) * Φbar x = Φbar x ^ 2; ring)
    e1 measurable_const zero_le_one h1_bχ
  have hint_Φ2 : Integrable (fun x : Q ↦ Φbar x ^ 2) νbar :=
    hdual_tt.1.congr (by filter_upwards [he1_ae_one] with x hx; rw [hx, mul_one, mul_one])
  have hℓ_Ltt0 : ℓ0 (L_tt0 e1) = ∫ x, Φbar x ^ 2 ∂νbar := by
    change ∫ y, (L_tt0 e1).extZero y ∂νbar = _
    have hae : (fun x : Q ↦ Φbar x ^ 2 * e1.extZero x * 1) =ᵐ[νbar] fun x ↦ Φbar x ^ 2 := by
      filter_upwards [he1_ae_one] with x hx; rw [hx, mul_one, mul_one]
    have hd1 : ∫ y, (L_tt0 e1).extZero y * 1 ∂νbar = ∫ x, Φbar x ^ 2 ∂νbar :=
      hdual_tt.2.trans (integral_congr_ae hae)
    simpa only [mul_one] using hd1
  have hdual_tw1 := h.integral_generalTiltedCLM_zero_mul hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
    hδ₀ hSum_high hInt_2w hInt_3w hΦm hΦ (fun _ ↦ hΦm.const_mul 1)
    (h.isPolyBranch_mul_obs hΦ h1_poly) (M_fn := Φbar) hΦm
    (fun _ _ _ ↦ one_mul _) w₁ measurable_const zero_le_one h1_bχ
  have hint_Φg : Integrable (fun x : Q ↦ Φbar x * w₁.extZero x) νbar := by
    simpa only [mul_one] using hdual_tw1.1
  have hℓ_Lt_w1 : ℓ0 (L_t (0, 0) w₁) = ∫ x, Φbar x * w₁.extZero x ∂νbar := by
    change ∫ y, (L_t (0, 0) w₁).extZero y ∂νbar = _
    simpa only [mul_one] using hdual_tw1.2
  have hvar_raw : (∫ x, (Rbar x : ℝ) ∂νbar) * deriv (deriv Λ) 0 =
      ∫ x, Φbar x ^ 2 ∂νbar + 2 * ∫ x, Φbar x * w₁.extZero x ∂νbar := by
    rw [hℓ_Ltt0, hℓ_Lt_w1] at hℓ_sec; linarith
  let g : Q → ℝ := w₁.extZero
  have hgm : Measurable g := w₁.measurable_extZero hSm hVm hγ0
  have hg_bχ : ∀ y ∈ S, |g y| ≤ ‖w₁‖ * Real.exp (α * V y) := fun y hy ↦ by
    dsimp only [g]; rw [w₁.extZero_of_mem hy]; exact w₁.abs_apply_le_norm ⟨y, hy⟩
  have hdual_Φgf := h.integral_generalTiltedCLM_zero_mul hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
    hδ₀ hSum_high hInt_2w hInt_3w hΦm hΦ (fun _ ↦ hΦm.const_mul 1)
    (h.isPolyBranch_mul_obs hΦ h1_poly) (M_fn := Φbar) hΦm
    (fun _ _ _ ↦ one_mul _) e1 hgm (norm_nonneg w₁) hg_bχ
  have hint_Φgf : Integrable (fun x : Q ↦ Φbar x * g (fbar x)) νbar :=
    hdual_Φgf.1.congr (by filter_upwards [he1_ae_one] with x hx; rw [hx, mul_one])
  have hint_eq_Φgf : ∫ y, (L_t (0, 0) e1).extZero y * g y ∂νbar =
      ∫ x, Φbar x * g (fbar x) ∂νbar :=
    hdual_Φgf.2.trans
      (integral_congr_ae (by filter_upwards [he1_ae_one] with x hx; rw [hx, mul_one]))
  have hdual_ggf := h.integral_generalTiltedCLM_zero_mul hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1
    hδ₀ hSum_high hInt_2w hInt_3w hΦm hΦ (fun _ ↦ measurable_const) h1_poly
    (M_fn := fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl) w₁ hgm (norm_nonneg w₁) hg_bχ
  have hint_ggf : Integrable (fun x : Q ↦ g x * g (fbar x)) νbar := by
    simpa only [one_mul] using hdual_ggf.1
  have hint_eq_ggf : ∫ y, (L0 w₁).extZero y * g y ∂νbar = ∫ x, g x * g (fbar x) ∂νbar := by
    rw [← hL_zero]; dsimp only [L]; rw [h.tiltedFamily_eq_generalTiltedCLM]
    simpa only [one_mul] using hdual_ggf.2
  have hint_g2 : Integrable (fun x : Q ↦ g x ^ 2) νbar := by
    refine Integrable.mono' (hInt_2w.const_mul (‖w₁‖ ^ 2))
      (hgm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ S
    · have hb := hg_bχ y hy
      calc g y ^ 2 = |g y| ^ 2 := (sq_abs _).symm
        _ ≤ (‖w₁‖ * Real.exp (α * V y)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = ‖w₁‖ ^ 2 * Real.exp (2 * α * V y) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
            show α * V y + α * V y = 2 * α * V y by ring]
    · dsimp only [g]; rw [w₁.extZero_of_notMem hy, zero_pow two_ne_zero]; positivity
  have hint_gf2 : Integrable (fun x : Q ↦ g (fbar x) ^ 2) νbar :=
    h.measurePreserving_inv.integrable_comp_of_integrable hint_g2
  have hint_gf2_eq : ∫ x, g (fbar x) ^ 2 ∂νbar = ∫ x, g x ^ 2 ∂νbar := by
    have hmap := h.measurePreserving_inv.map_eq
    have h1 : ∫ z, g z ^ 2 ∂(νbar.map fbar) = ∫ x, g (fbar x) ^ 2 ∂νbar :=
      integral_map h.measurable_f.aemeasurable (hmap.symm ▸ (hgm.pow_const 2).aestronglyMeasurable)
    rw [hmap] at h1; exact h1.symm
  have hcohom_int : ∫ x, Φbar x * g (fbar x) ∂νbar + ∫ x, g x * g (fbar x) ∂νbar =
      ∫ x, g x ^ 2 ∂νbar := by
    have hpt : ∀ y : Q, (L_t (0, 0) e1).extZero y * g y + (L0 w₁).extZero y * g y = g y ^ 2 :=
        fun y ↦ by
      have hw1_eq : L_t (0, 0) e1 + L0 w₁ = w₁ := by rwa [hK'0_eq] at hf0
      by_cases hy : y ∈ S
      · dsimp only [g]
        rw [(L_t (0, 0) e1).extZero_of_mem hy, (L0 w₁).extZero_of_mem hy, w₁.extZero_of_mem hy,
          ← add_mul, ← WeightedHolder.add_apply, hw1_eq, sq]
      · dsimp only [g]
        rw [w₁.extZero_of_notMem hy, mul_zero, mul_zero, add_zero, zero_pow two_ne_zero]
    have hint1 : Integrable (fun y ↦ (L_t (0, 0) e1).extZero y * g y) νbar := by
      refine Integrable.mono' (hInt_2w.const_mul (‖L_t (0, 0) e1‖ * ‖w₁‖))
        (((L_t (0, 0) e1).measurable_extZero hSm hVm hγ0).mul hgm).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ S
      · rw [(L_t (0, 0) e1).extZero_of_mem hy, abs_mul]
        exact (mul_le_mul ((L_t (0, 0) e1).abs_apply_le_norm _) (hg_bχ y hy) (abs_nonneg _)
          (by positivity)).trans_eq
          (by rw [show 2 * α * V y = α * V y + α * V y by ring, Real.exp_add]; ring)
      · rw [(L_t (0, 0) e1).extZero_of_notMem hy, zero_mul, abs_zero]; positivity
    have hint2 : Integrable (fun y ↦ (L0 w₁).extZero y * g y) νbar := by
      refine Integrable.mono' (hInt_2w.const_mul (‖L0 w₁‖ * ‖w₁‖))
        (((L0 w₁).measurable_extZero hSm hVm hγ0).mul hgm).aestronglyMeasurable
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ S
      · rw [(L0 w₁).extZero_of_mem hy, abs_mul]
        exact (mul_le_mul ((L0 w₁).abs_apply_le_norm _) (hg_bχ y hy) (abs_nonneg _)
          (by positivity)).trans_eq
          (by rw [show 2 * α * V y = α * V y + α * V y by ring, Real.exp_add]; ring)
      · rw [(L0 w₁).extZero_of_notMem hy, zero_mul, abs_zero]; positivity
    rw [← hint_eq_Φgf, ← hint_eq_ggf, ← integral_add hint1 hint2]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hint_sq : Integrable (fun x : Q ↦ (Φbar x + g x - g (fbar x)) ^ 2) νbar := by
    have heq : (fun x : Q ↦ (Φbar x + g x - g (fbar x)) ^ 2) =
        fun x ↦ ((Φbar x ^ 2 + 2 * (Φbar x * g x)) - 2 * (Φbar x * g (fbar x))) +
          ((g x ^ 2 - 2 * (g x * g (fbar x))) + g (fbar x) ^ 2) :=
      funext fun x ↦ by ring
    rw [heq]
    exact (((hint_Φ2.add (hint_Φg.const_mul 2)).sub (hint_Φgf.const_mul 2)).add
      ((hint_g2.sub (hint_ggf.const_mul 2)).add hint_gf2))
  refine ⟨hdΛ0, hint_sq, ?_⟩
  have hsq_int : ∫ x, (Φbar x + g x - g (fbar x)) ^ 2 ∂νbar =
      ∫ x, Φbar x ^ 2 ∂νbar + 2 * ∫ x, Φbar x * g x ∂νbar -
        2 * ∫ x, Φbar x * g (fbar x) ∂νbar +
        (∫ x, g x ^ 2 ∂νbar - 2 * ∫ x, g x * g (fbar x) ∂νbar + ∫ x, g (fbar x) ^ 2 ∂νbar) := by
    have hi_a : Integrable (fun x : Q ↦ Φbar x ^ 2 + 2 * (Φbar x * g x)) νbar :=
      hint_Φ2.add (hint_Φg.const_mul 2)
    have hi_b : Integrable
        (fun x : Q ↦ (Φbar x ^ 2 + 2 * (Φbar x * g x)) - 2 * (Φbar x * g (fbar x))) νbar :=
      hi_a.sub (hint_Φgf.const_mul 2)
    have hi_c : Integrable (fun x : Q ↦ g x ^ 2 - 2 * (g x * g (fbar x))) νbar :=
      hint_g2.sub (hint_ggf.const_mul 2)
    have hi_d : Integrable
        (fun x : Q ↦ (g x ^ 2 - 2 * (g x * g (fbar x))) + g (fbar x) ^ 2) νbar :=
      hi_c.add hint_gf2
    have heq : (fun x : Q ↦ (Φbar x + g x - g (fbar x)) ^ 2) =
        fun x ↦ ((Φbar x ^ 2 + 2 * (Φbar x * g x)) - 2 * (Φbar x * g (fbar x))) +
          ((g x ^ 2 - 2 * (g x * g (fbar x))) + g (fbar x) ^ 2) :=
      funext fun x ↦ by ring
    rw [heq, integral_add hi_b hi_d, integral_sub hi_a (hint_Φgf.const_mul 2),
      integral_add hint_Φ2 (hint_Φg.const_mul 2), integral_add hi_c hint_gf2,
      integral_sub hint_g2 (hint_ggf.const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hsq_int, hint_gf2_eq]
  dsimp only [g] at hcohom_int ⊢
  linarith

/-- Full local pressure, Green–Kubo coboundary variance, supercritical norm contraction, and
subcritical finite-truncation cone growth package for `tiltedFamily` under Sinai–Bowen bounds. -/
theorem exists_tilted_pressure_package (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ M_α δ₀ C₀ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hM_α1 : 1 ≤ M_α) (hβM_α : β₁ ^ γ * M_α < 1)
    (hM_α : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α)
    (hδ₀ : 0 < δ₀)
    (hSum_high : Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))))
    (hInt_w : Integrable (fun x : Q ↦ Real.exp (α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_2w : Integrable (fun x : Q ↦ Real.exp (2 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    (hInt_3w : Integrable (fun x : Q ↦ Real.exp (3 * α * roofEnvelope fbar Rbar ρ x)) νbar)
    {Φbar : Q → ℝ} (hΦm : Measurable Φbar) (hΦ : h.IsSinaiBowenObs Rbar Rj ρ γ C₀ Φbar)
    (hΦ_mean : ∫ x, Φbar x ∂νbar = 0) :
    let S := GoodRoofSet fbar Rbar ρ
    let V := roofEnvelope fbar Rbar ρ
    let hSm := measurableSet_goodRoofSet h.measurable_f hRm ρ
    let hVm := measurable_roofEnvelope h.measurable_f hRm ρ
    let ℓ0 := WeightedHolder.intCLM hSm hVm hγ0 hInt_w
    ∃ (t₁ ε_sub : ℝ) (Λ : ℝ → ℝ) (w₁ : WeightedHolder S V α γ),
      0 < t₁ ∧ 0 < ε_sub ∧
      ContDiffOn ℝ 2 Λ (Set.Ioo (-t₁) t₁) ∧
      Λ 0 = 0 ∧
      deriv Λ 0 = 0 ∧
      (∀ t ∈ Set.Ioo (-t₁) t₁, |t| * C₀ ≤ α * (1 - ρ) / 4 ∧ |t| * C₀ - Λ t ≤ δ₀ / 2) ∧
      Integrable (fun x : Q ↦ (Φbar x + w₁.extZero x - w₁.extZero (fbar x)) ^ 2) νbar ∧
      (∫ x, (Rbar x : ℝ) ∂νbar) * deriv (deriv Λ) 0 =
        ∫ x, (Φbar x + w₁.extZero x - w₁.extZero (fbar x)) ^ 2 ∂νbar ∧
      (∀ t ∈ Set.Ioo (-t₁) t₁, ∀ ε > 0,
        ∃ (C_up r_up : ℝ), 0 < C_up ∧ 0 < r_up ∧ r_up < 1 ∧
          ∀ (u : WeightedHolder S V α γ), (∀ z : S, 0 ≤ u z) →
            ∀ (m_it : ℕ) (y : S),
              0 ≤ ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, Λ t + ε) ^ m_it) u) y ∧
                ((h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar (t, Λ t + ε) ^ m_it) u) y ≤
                  C_up * ‖u‖ * r_up ^ m_it * Real.exp (α * V y.1)) ∧
      (∀ t ∈ Set.Ioo (-t₁) t₁, ∀ ε : ℝ, 0 < ε → ε ≤ ε_sub →
        ∃ (u_sub : WeightedHolder S V α γ) (m₀ : ℕ) (K_v : ℝ) (F₀ : Finset J),
          1 ≤ m₀ ∧ 0 < K_v ∧
          (∀ F : Finset J, F₀ ⊆ F → ∀ k : ℕ,
            (2 : ℝ) ^ k ≤ ℓ0 ((h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
              F (t, Λ t - ε) ^ (k * m₀)) u_sub) ∧
            ‖(h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
              F (t, Λ t - ε) ^ (k * m₀)) u_sub‖ ≤
              K_v * ℓ0 ((h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
                F (t, Λ t - ε) ^ (k * m₀)) u_sub))) := by
  intro S V hSm hVm ℓ0
  have hV_nn : ∀ x : S, 0 ≤ α * V x.1 := fun _ ↦ mul_nonneg hα0.le (roofEnvelope_nonneg _ _ _ _)
  let e1 : WeightedHolder S V α γ := WeightedHolder.one hV_nn
  have hC₀ : 0 < C₀ := hΦ.1
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  have hℓ0_one : ℓ0 e1 = 1 := WeightedHolder.intCLM_one hSm hSc hVm hV_nn hγ0 hInt_w
  let L := h.tiltedFamily hRj_eq hρ0 hα0 hγ0 hγ1 Φbar
  obtain ⟨M, r₂, w_eig, lamEig, hM1, hr₂_pos, hr₂_le, hw_0, hlam_0, hw_on, hlam_on, hB₂⟩ :=
    h.exists_local_eigenvalue_surface_aux hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hβM_α
      hM_α hδ₀ hSum_high hInt_w hInt_2w hInt_3w hΦm hΦ
  have h0_B₂ : ((0, 0) : ℝ × ℝ) ∈ Metric.ball (0, 0) r₂ := Metric.mem_ball_self hr₂_pos
  have hlam_C2_0 : ContDiffAt ℝ 2 lamEig (0, 0) :=
    hlam_on.contDiffAt (Metric.isOpen_ball.mem_nhds h0_B₂)
  set κ₀ : ℝ := fderiv ℝ lamEig (0, 0) (0, 1)
  have hκ₀_neg : κ₀ < 0 := (hB₂ (0, 0) h0_B₂).2.2.2.2
  have if₂_lam : (fderiv ℝ lamEig (0, 0) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    let inv_lam : ℝ →L[ℝ] ℝ := κ₀⁻¹ • ContinuousLinearMap.id ℝ ℝ
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := inv_lam) ?_ ?_
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      change fderiv ℝ lamEig (0, 0) (0, κ₀⁻¹ * x) = x
      rw [show ((0 : ℝ), κ₀⁻¹ * x) = (κ₀⁻¹ * x) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]
      change (κ₀⁻¹ * x) * κ₀ = x; field_simp [hκ₀_neg.ne]
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      change κ₀⁻¹ * fderiv ℝ lamEig (0, 0) (0, x) = x
      rw [show ((0 : ℝ), x) = x • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]
      change κ₀⁻¹ * (x * κ₀) = x; field_simp [hκ₀_neg.ne]
  obtain ⟨Λ, hΛ0, hΛ_C2_0, hev_Λ⟩ :
      ∃ Λ : ℝ → ℝ, Λ 0 = 0 ∧ ContDiffAt ℝ 2 Λ 0 ∧ (∀ᶠ t : ℝ in 𝓝 0, lamEig (t, Λ t) = 1) :=
    ⟨hlam_C2_0.implicitFunction two_ne_zero if₂_lam,
      hlam_C2_0.implicitFunction_apply_self two_ne_zero if₂_lam,
      hlam_C2_0.contDiffAt_implicitFunction two_ne_zero if₂_lam,
      by simpa only [hlam_0] using
        hlam_C2_0.eventually_apply_implicitFunction two_ne_zero if₂_lam⟩
  obtain ⟨UΛ, hUΛ_nhds, hΛ_on⟩ := hΛ_C2_0.contDiffOn le_rfl (by decide)
  have hΛ_small : ∀ᶠ t : ℝ in 𝓝 0, |Λ t| < min (r₂ / 4) (δ₀ / 4) := by
    have hc : ContinuousAt (fun t : ℝ ↦ |Λ t|) 0 :=
      continuous_abs.continuousAt.comp hΛ_C2_0.continuousAt
    exact hc.eventually (gt_mem_nhds (by dsimp only; rw [hΛ0, abs_zero]; positivity))
  obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hUΛ_nhds hev_Λ) hΛ_small)
  have h1_sub_ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set t₁ : ℝ := min r_t (min (r₂ / 4) (min (δ₀ / (4 * C₀)) (α * (1 - ρ) / (4 * C₀))))
  have ht₁_pos : 0 < t₁ := by positivity
  set ε_sub : ℝ := r₂ / 4
  have hε_sub_pos : 0 < ε_sub := by positivity
  have h_in_B₂ : ∀ t ∈ Set.Ioo (-t₁) t₁, ∀ d : ℝ, |d| ≤ ε_sub →
      (t, Λ t + d) ∈ Metric.ball (0, 0) r₂ := fun t ht d hd ↦ by
    have ht_abs : |t| < t₁ := abs_lt.mpr ht
    have ht_rt : t ∈ Metric.ball (0 : ℝ) r_t := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact ht_abs.trans_le (min_le_left _ _)
    have hΛ_lt : |Λ t| < r₂ / 4 := ((hrt_sub ht_rt).2).trans_le (min_le_left _ _)
    have ht_r2 : |t| < r₂ / 4 := ht_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (ht_r2.trans (by linarith))
      ((abs_add_le (Λ t) d).trans_lt (by dsimp only [ε_sub] at hd; linarith))
  have hdom_mid : ∀ t ∈ Set.Ioo (-t₁) t₁,
      |t| * C₀ ≤ α * (1 - ρ) / 4 ∧ |t| * C₀ - Λ t ≤ δ₀ / 2 := fun t ht ↦ by
    have ht_abs : |t| < t₁ := abs_lt.mpr ht
    have ht_rt : t ∈ Metric.ball (0 : ℝ) r_t := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact ht_abs.trans_le (min_le_left _ _)
    have hΛ_lt : |Λ t| < δ₀ / 4 := ((hrt_sub ht_rt).2).trans_le (min_le_right _ _)
    have ht_α : |t| * C₀ ≤ α * (1 - ρ) / 4 := by
      have h1 : |t| ≤ α * (1 - ρ) / (4 * C₀) := ht_abs.le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      calc |t| * C₀ ≤ (α * (1 - ρ) / (4 * C₀)) * C₀ := mul_le_mul_of_nonneg_right h1 hC₀.le
        _ = α * (1 - ρ) / 4 := by field_simp [hC₀.ne']
    have ht_δ : |t| * C₀ ≤ δ₀ / 4 := by
      have h1 : |t| ≤ δ₀ / (4 * C₀) := ht_abs.le.trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc |t| * C₀ ≤ (δ₀ / (4 * C₀)) * C₀ := mul_le_mul_of_nonneg_right h1 hC₀.le
        _ = δ₀ / 4 := by field_simp [hC₀.ne']
    exact ⟨ht_α, by linarith [neg_abs_le (Λ t)]⟩
  have hlam_strict_anti : ∀ (t s₁ s₂ : ℝ), s₁ < s₂ →
      (∀ s ∈ Set.Icc s₁ s₂, (t, s) ∈ Metric.ball (0, 0) r₂) →
      lamEig (t, s₂) < lamEig (t, s₁) := fun t s₁ s₂ hlt hseg ↦ by
    have hderiv_s : ∀ s ∈ Set.Icc s₁ s₂,
        HasDerivAt (fun z : ℝ ↦ lamEig (t, z)) (fderiv ℝ lamEig (t, s) (0, 1)) s := fun s hs ↦
      ((hlam_on.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg s hs))).differentiableAt
        two_ne_zero).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ lamEig (t, z))
      (fun s ↦ fderiv ℝ lamEig (t, s) (0, 1)) hlt
      (fun s hs ↦ (hderiv_s s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv_s s (Set.Ioo_subset_Icc_self hs))
    have hc_neg := (hB₂ (t, c) (hseg c (Set.Ioo_subset_Icc_self hc_mem))).2.2.2.2
    have hdiff := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc_eq.symm
    nlinarith
  have ht_in_rt : ∀ t ∈ Set.Ioo (-t₁) t₁, t ∈ Metric.ball (0 : ℝ) r_t := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans_le (min_le_left _ _)
  let w_P : ℝ → WeightedHolder S V α γ := fun t ↦ w_eig (t, Λ t)
  have hwP0 : w_P 0 = 0 := by dsimp only [w_P]; rw [hΛ0, hw_0]
  have hwP_C2_0 : ContDiffAt ℝ 2 w_P 0 :=
    (hw_on.contDiffAt (Metric.isOpen_ball.mem_nhds
      (show (0, Λ 0) ∈ Metric.ball (0, 0) r₂ by rw [hΛ0]; exact h0_B₂))).comp 0
      (contDiffAt_id.prodMk hΛ_C2_0)
  have heig_curve : ∀ t ∈ Set.Ioo (-t₁) t₁, L (t, Λ t) (e1 + w_P t) = e1 + w_P t := fun t ht ↦ by
    have hlam1 : lamEig (t, Λ t) = 1 := (hrt_sub (ht_in_rt t ht)).1.2
    have hb := (hB₂ (t, Λ t) (by simpa using h_in_B₂ t ht 0 (by simp [hε_sub_pos.le]))).1
    dsimp only [w_P]; rw [hb, hlam1, one_smul]
  have hΛ_C2_Ioo : ContDiffOn ℝ 2 Λ (Set.Ioo (-t₁) t₁) :=
    hΛ_on.mono fun t ht ↦ (hrt_sub (ht_in_rt t ht)).1.1
  rcases h.green_kubo_variance_aux hRm hInt hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hM_α1 hM_α hδ₀
    hSum_high hInt_w hInt_2w hInt_3w hΦm hΦ hΦ_mean ht₁_pos hΛ_C2_Ioo hΛ0 hwP_C2_0 hwP0
    (fun t ht ↦ by
      have hb0 : (t, Λ t) ∈ Metric.ball (0, 0) r₂ := by
        simpa only [add_zero] using h_in_B₂ t ht 0 (by simp [hε_sub_pos.le])
      exact Metric.ball_subset_ball hr₂_le (hb0 : (t, Λ t) ∈ Metric.ball (0 : ℝ × ℝ) r₂))
    heig_curve with ⟨hdΛ0, hint_gk, hgk_eq⟩
  refine ⟨t₁, ε_sub, Λ, deriv w_P 0, ht₁_pos, hε_sub_pos, hΛ_C2_Ioo,
    hΛ0, hdΛ0, hdom_mid, hint_gk, hgk_eq, ?_, ?_⟩
  · intro t ht ε hε
    set ε₀ : ℝ := min ε ε_sub
    have hε₀_pos : 0 < ε₀ := lt_min hε hε_sub_pos
    have hp_B₂ : (t, Λ t + ε₀) ∈ Metric.ball (0, 0) r₂ :=
      h_in_B₂ t ht ε₀ (by rw [abs_of_pos hε₀_pos]; exact min_le_right _ _)
    rcases hB₂ (t, Λ t + ε₀) hp_B₂ with ⟨heig_p, hℓw_p, hlam_nn_p, hBM_p, _⟩
    have hlam_lt1 : lamEig (t, Λ t + ε₀) < 1 := by
      rw [← (hrt_sub (ht_in_rt t ht)).1.2]
      refine hlam_strict_anti t (Λ t) (Λ t + ε₀) (by linarith) fun s hs ↦ ?_
      rw [show s = Λ t + (s - Λ t) by ring]
      exact h_in_B₂ t ht (s - Λ t) (by
        rw [abs_of_nonneg (by linarith [hs.1])]
        dsimp only [ε₀] at hs; linarith [hs.2, min_le_right ε ε_sub])
    have hℓu_p : ℓ0 (e1 + w_eig (t, Λ t + ε₀)) = 1 := by rw [map_add, hℓ0_one, hℓw_p, add_zero]
    obtain ⟨C_op, r_up, hC_op, hr_pos, hr_lt1, hpow_op⟩ :=
      exists_pow_norm_lt_one_of_upperTriangular (L (t, Λ t + ε₀)) ℓ0
        (e1 + w_eig (t, Λ t + ε₀)) (lamEig (t, Λ t + ε₀)) hℓu_p heig_p hlam_nn_p hlam_lt1 hM1 hBM_p
    refine ⟨C_op, r_up, hC_op, hr_pos, hr_lt1, ?_⟩
    have ht_dom_half : |t| * C₀ ≤ α * (1 - ρ) / 2 := by
      linarith [(hdom_mid t ht).1, mul_pos hα0 h1_sub_ρ]
    have hdom_ε₀ : |t| * C₀ - (Λ t + ε₀) ≤ δ₀ := by linarith [(hdom_mid t ht).2]
    intro u hu0
    have hmono_iter : ∀ (m_it : ℕ) (y : S),
        0 ≤ ((L (t, Λ t + ε) ^ m_it) u) y ∧
          ((L (t, Λ t + ε) ^ m_it) u) y ≤ ((L (t, Λ t + ε₀) ^ m_it) u) y := by
      intro m_it; induction m_it with
      | zero => intro y; exact ⟨hu0 y, le_rfl⟩
      | succ k ih =>
        intro y
        rw [pow_succ', clm_mul_apply, pow_succ', clm_mul_apply]
        exact h.tiltedFamily_mono hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
          (by dsimp only [ε₀]; linarith [min_le_left ε ε_sub]) ht_dom_half hdom_ε₀
          (fun z ↦ (ih z).1) (fun z ↦ (ih z).2) y
    intro m_it y
    rcases hmono_iter m_it y with ⟨hnn_y, hle_y⟩
    refine ⟨hnn_y, hle_y.trans ?_⟩
    have hnorm_u : ‖(L (t, Λ t + ε₀) ^ m_it) u‖ ≤ C_op * ‖u‖ * r_up ^ m_it :=
      ((L (t, Λ t + ε₀) ^ m_it).le_opNorm u).trans
        ((mul_le_mul_of_nonneg_right (hpow_op m_it) (norm_nonneg u)).trans_eq (by ring))
    exact (le_abs_self _).trans (((L (t, Λ t + ε₀) ^ m_it) u).abs_apply_le_norm y |>.trans
      (mul_le_mul_of_nonneg_right hnorm_u (Real.exp_pos _).le))
  · intro t ht ε hε hε_le
    have hp_B₂ : (t, Λ t - ε) ∈ Metric.ball (0, 0) r₂ := by
      rw [sub_eq_add_neg]; exact h_in_B₂ t ht (-ε) (by rw [abs_neg, abs_of_pos hε]; exact hε_le)
    rcases hB₂ (t, Λ t - ε) hp_B₂ with ⟨heig_p, hℓw_p, _, hBM_p, _⟩
    have ht_rt := ht_in_rt t ht
    have hlam_gt1 : 1 < lamEig (t, Λ t - ε) := by
      rw [← (hrt_sub ht_rt).1.2]
      refine hlam_strict_anti t (Λ t - ε) (Λ t) (by linarith) fun s hs ↦ ?_
      rw [show s = Λ t + (s - Λ t) by ring]
      exact h_in_B₂ t ht (s - Λ t) (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1])
    let u_sub := e1 + w_eig (t, Λ t - ε)
    have hℓu_p : ℓ0 u_sub = 1 := by dsimp only [u_sub]; rw [map_add, hℓ0_one, hℓw_p, add_zero]
    obtain ⟨m₀, ε_op, K_v, hm₀, hε_op, hKv_pos, hcone⟩ :=
      cone_growth_of_close_to_upperTriangular (L (t, Λ t - ε)) ℓ0 u_sub (lamEig (t, Λ t - ε))
        hℓu_p heig_p hlam_gt1 hM1 hBM_p
    have hp_rad : ‖(t, Λ t - ε)‖ < tiltedRadius ρ α δ₀ C₀ := by
      have hp0 : (t, Λ t - ε) ∈ Metric.ball (0 : ℝ × ℝ) r₂ := hp_B₂
      simpa only [dist_zero_right] using Metric.mem_ball.mp (Metric.ball_subset_ball hr₂_le hp0)
    have ht_dom_sub : |t| * C₀ ≤ α * (1 - ρ) / 2 := by
      linarith [(hdom_mid t ht).1, mul_pos hα0 h1_sub_ρ]
    have hp_dom : |t| * C₀ - (Λ t - ε) ≤ δ₀ := by
      have hs_n : |Λ t - ε| < tiltedRadius ρ α δ₀ C₀ :=
        (Real.norm_eq_abs _ ▸ norm_snd_le _).trans_lt hp_rad
      have hr_δ := tiltedRadius_le_delta ρ α δ₀ C₀
      have hs_δ : |Λ t - ε| ≤ δ₀ / 4 := calc
        |Λ t - ε| ≤ (δ₀ / (4 * (C₀ + 1))) * (C₀ + 1) := by nlinarith [hs_n.le, hC₀.le]
        _ = δ₀ / 4 := by field_simp [show (C₀ + 1 : ℝ) ≠ 0 by positivity]
      have hΛ_lt : |Λ t| < δ₀ / 4 := ((hrt_sub ht_rt).2).trans_le (min_le_right _ _)
      linarith [(hdom_mid t ht).2, le_abs_self (Λ t), neg_abs_le (Λ t - ε)]
    have hhasSum : HasSum
        (fun j : J ↦ h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j (t, Λ t - ε))
        (L (t, Λ t - ε)) := by
      dsimp only [L]; rw [h.tiltedFamily_eq_tsum]
      exact (h.summable_branchTwistedCLM hRj1 hRj_eq hρ0 hρ1 hα0 hγ0 hγ1 hδ₀ hSum_high hΦ
        ht_dom_sub hp_dom).hasSum
    have htend_pow : Tendsto (fun F : Finset J ↦
        ‖(h.tiltedFinCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar F (t, Λ t - ε)) ^ m₀ -
          (L (t, Λ t - ε)) ^ m₀‖) Filter.atTop (𝓝 0) := by
      have h0 : Tendsto (fun F : Finset J ↦
          ∑ j ∈ F, h.branchTwistedCLM hRj_eq hρ0 hα0 hγ0 hγ1 Φbar j (t, Λ t - ε))
          Filter.atTop (𝓝 (L (t, Λ t - ε))) := by
        simpa only [HasSum, SummationFilter.unconditional_filter] using hhasSum
      have h2 := continuous_norm.continuousAt.tendsto.comp
        ((((continuous_pow m₀).tendsto _).comp h0).sub_const ((L (t, Λ t - ε)) ^ m₀))
      simpa only [Function.comp_def, sub_self, norm_zero, ← h.tiltedFinCLM_eq_sum] using h2
    obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp (htend_pow.eventually (gt_mem_nhds hε_op))
    exact ⟨u_sub, m₀, K_v, F₀, hm₀, hKv_pos, fun F hFF₀ k ↦ hcone _ (hF₀ F hFF₀).le k⟩

end IsFullBranchGibbsMarkov

end PressurePackage

end Dynamics

end
