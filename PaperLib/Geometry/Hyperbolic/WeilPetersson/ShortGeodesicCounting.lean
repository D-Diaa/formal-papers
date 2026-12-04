module

public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Geometry.Hyperbolic.CollarInequality
import PaperLib.Geometry.Hyperbolic.FermiQuadrilateral
import PaperLib.Geometry.Hyperbolic.WeilPetersson.FenchelNielsen
import PaperLib.Geometry.Hyperbolic.WeilPetersson.PuncturedTorusGeodesics
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjAct
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact

/-! # Standard-Axiom Proof of Buser's Non-Short Closed Geodesic Counting Bound

Provides a complete standard-Lean-axiom proof of P. Buser's upper bound on the number of
unoriented closed geodesics (including iterates) of length at most `L` whose underlying primitive
geodesic has length strictly greater than `2 * Real.arsinh 1`:

* `PaperLib.WeilPetersson.nonShortIterateCount_le_exp_add_six` (Buser 1992, Lemma 6.6.4):
  for every `X : ModuliSpace g` and `0 < L`,
  `(nonShortIterateCount X L : ℝ) ≤ ((g : ℝ) - 1) * Real.exp (L + 6)`,
  proved via thin-part collar disjointness at radius `arsinh (1 / √2)` and thick-part hyperbolic
  ball packing at radius `1 / 2`.

## References

* P. Buser, *Geometry and Spectra of Compact Riemann Surfaces*, Progress in Mathematics **106**,
  Birkhäuser, Boston, 1992, Theorem 4.1.1 and Lemma 6.6.4, DOI `10.1007/978-0-8176-4992-0`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric MulAction Set Topology UpperHalfPlane WeilPetersson
open Matrix.SpecialLinearGroup
open TauCeti.UpperHalfPlane hiding translationLength
open TauCeti (dirichletDomain freeLocus mem_freeLocus)
open scoped ENNReal MatrixGroups OnePoint Pointwise

namespace PaperLib.WeilPetersson

private def thinRad : ℝ := Real.arsinh (1 / Real.sqrt 2)

private lemma thinRad_pos : 0 < thinRad := by
  rw [thinRad, ← Real.arsinh_zero]
  exact Real.arsinh_strictMono (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)

private lemma sinh_thinRad : Real.sinh thinRad = 1 / Real.sqrt 2 :=
  Real.sinh_arsinh _

private lemma cosh_thinRad : Real.cosh thinRad = Real.sqrt (3 / 2) := by
  rw [thinRad, Real.cosh_arsinh]
  congr 1
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma thinRad_lt_arsinh_one : thinRad < Real.arsinh 1 := by
  rw [← Real.sinh_lt_sinh, sinh_thinRad, Real.sinh_arsinh]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact (div_lt_one (by positivity)).mpr h1

private lemma half_le_thinRad : (1 / 2 : ℝ) ≤ thinRad := by
  rw [← Real.sinh_le_sinh, sinh_thinRad]
  have he : Real.exp (1 / 2) < 17 / 10 := by
    have hsq : Real.exp (1 / 2) ^ 2 < (17 / 10 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hne : 10 / 17 < Real.exp (-(1 / 2)) := by
    have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-(1 / 2))]
  have hsinh : Real.sinh (1 / 2) < 189 / 340 := by
    rw [Real.sinh_eq]; linarith
  have hrt : (189 / 340 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : (189 / 340 * Real.sqrt 2) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma thinRad_lt_71_100 : thinRad < 71 / 100 := by
  rw [← Real.sinh_lt_sinh, sinh_thinRad]
  have h1 : (1 + (71 / 100 : ℝ) + (71 / 100) ^ 2 / 2 + (71 / 100) ^ 3 / 6) ≤
      Real.exp (71 / 100) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 71 / 100) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h2 : Real.exp (-(71 / 100)) ≤
      1 / (1 + (71 / 100 : ℝ) + (71 / 100) ^ 2 / 2 + (71 / 100) ^ 3 / 6) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1
  have hsinh : (71 / 100 : ℝ) < Real.sinh (71 / 100) := by
    rw [Real.sinh_eq]; linarith
  have hrt : 1 / Real.sqrt 2 < (71 / 100 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (1 : ℝ) ^ 2 < (71 / 100 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma abs_trace_eq_two_cosh_half_length {M : SL(2, ℝ)} {σ : PSL(2, ℝ)} {s : ℝ}
    (hM : (M : PSL(2, ℝ)) = σ * ↑(dilation s) * σ⁻¹) :
    |(M : Matrix (Fin 2) (Fin 2) ℝ).trace| = 2 * Real.cosh (s / 2) := by
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective σ
  have hker : M⁻¹ * (G * dilation s * G⁻¹) ∈ Subgroup.center SL(2, ℝ) := by
    refine (QuotientGroup.eq_one_iff _).mp ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hM, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_inv, hG]
    group
  have htr_conj : ((G * dilation s * G⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cosh (s / 2) := by
    rw [Matrix.SpecialLinearGroup.trace_mul_mul_inv, Matrix.SpecialLinearGroup.trace_dilation,
      Real.cosh_eq]
    ring
  have hpos : 0 < 2 * Real.cosh (s / 2) := by positivity
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hker with h1 | hneg1
  · rw [inv_mul_eq_one.mp h1, htr_conj, abs_of_pos hpos]
  · have hMeq : G * dilation s * G⁻¹ = -M := by simpa using congrArg (M * ·) hneg1
    have htr_neg : ((-M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
        -(M : Matrix (Fin 2) (Fin 2) ℝ).trace := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
    rw [← abs_neg, ← htr_neg, ← hMeq, htr_conj, abs_of_pos hpos]

private lemma pslTranslationLength_pow_of_ne_one {g : ℕ} (X : ModuliSpace g)
    {u : moduliGroup X} (hu : u ≠ 1) (m : ℕ) :
    pslTranslationLength (u.1 ^ m) = (m : ℝ) * pslTranslationLength u.1 := by
  obtain ⟨σ, s, hs, hEq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hu
  have hu_val : u.1 = σ * ↑(dilation s) * σ⁻¹ := hEq
  rw [hu_val, ← zpow_natCast, pslTranslationLength_zpow_conj_dilation, pslTranslationLength_conj,
    pslTranslationLength_dilation, abs_of_pos hs]
  simp

private lemma pslAxis_pow_of_ne_one {g : ℕ} (X : ModuliSpace g)
    {u : moduliGroup X} (hu : u ≠ 1) {m : ℕ} (hm : m ≠ 0) :
    pslAxis (u.1 ^ m) = pslAxis u.1 := by
  obtain ⟨σ, s, hs, hEq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hu
  have hu_val : u.1 = σ * ↑(dilation s) * σ⁻¹ := hEq
  have hpow : u.1 ^ m = σ * ↑(dilation ((m : ℝ) * s)) * σ⁻¹ := by
    rw [hu_val, conj_pow, ← QuotientGroup.mk_pow, ← zpow_natCast, dilation_zpow, Int.cast_natCast]
  have hms : (m : ℝ) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm) hs.ne'
  rw [hpow, pslAxis_conj_dilation σ hms, hu_val, pslAxis_conj_dilation σ hs.ne']

private lemma exists_primitive_pow_eq {g : ℕ} (X : ModuliSpace g)
    {γ : moduliGroup X} (hγ : γ ≠ 1) :
    ∃ (p : {u : moduliGroup X // IsPrimitiveIn u}) (k : ℕ), 1 ≤ k ∧ γ = p.1 ^ k := by
  have hsys_pos : 0 < systole X := systole_pos X
  suffices h : ∀ N : ℕ, ∀ u : moduliGroup X, u ≠ 1 →
      pslTranslationLength u.1 < (N : ℝ) * systole X →
      ∃ (p : {w : moduliGroup X // IsPrimitiveIn w}) (k : ℕ), 1 ≤ k ∧ u = p.1 ^ k by
    obtain ⟨N, hN⟩ := exists_nat_gt (pslTranslationLength γ.1 / systole X)
    exact h N γ hγ ((div_lt_iff₀ hsys_pos).mp hN)
  intro N
  induction N using Nat.strong_induction_on with | ind N ih =>
  intro u hu hlt
  by_cases hprim : IsPrimitiveIn u
  · exact ⟨⟨u, hprim⟩, 1, le_rfl, (pow_one u).symm⟩
  · have hnot : ¬ (∀ d : moduliGroup X, ∀ m : ℕ, 2 ≤ m → u ≠ d ^ m) := fun hall ↦
      hprim ⟨hu, hall⟩
    push Not at hnot
    obtain ⟨d, m, hm, rfl⟩ := hnot
    have hd_ne : d ≠ 1 := fun h1 ↦ hu (by rw [h1, one_pow])
    have hd_pos : 0 < pslTranslationLength d.1 :=
      (systole_pos X).trans_le (systole_le_pslTranslationLength X hd_ne)
    have hpow_len : pslTranslationLength (d ^ m : moduliGroup X).1 =
        (m : ℝ) * pslTranslationLength d.1 := by
      change pslTranslationLength (d.1 ^ m) = _
      exact pslTranslationLength_pow_of_ne_one X hd_ne m
    have hsys_d : systole X ≤ pslTranslationLength d.1 := systole_le_pslTranslationLength X hd_ne
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hN_ge2 : 2 ≤ N := by
      have h1 : 2 * systole X ≤ (m : ℝ) * pslTranslationLength d.1 := by nlinarith
      have h2 : (2 : ℝ) < (N : ℝ) := by nlinarith [hpow_len]
      have : 2 < N := by exact_mod_cast h2
      omega
    have hd_lt : pslTranslationLength d.1 < ((N - 1 : ℕ) : ℝ) * systole X := by
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
      rw [hpow_len] at hlt
      rw [hcast]
      nlinarith
    obtain ⟨p, k, hk, hpk⟩ := ih (N - 1) (by omega) d hd_ne hd_lt
    exact ⟨p, k * m, by nlinarith, by rw [hpk, pow_mul]⟩

private lemma isHyperbolic_of_isClosedFuchsianGroup {g : ℕ} (X : ModuliSpace g)
    {γ : moduliGroup X} (hγ : γ ≠ 1) : TauCeti.UpperHalfPlane.IsHyperbolic γ.1 := by
  obtain ⟨σ, s, hs, hEq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hγ
  exact (TauCeti.UpperHalfPlane.isHyperbolic_def _).mpr ⟨σ, s, hs, hEq⟩

private lemma pslAxis_eq_range_hyperbolicAxis {γ : PSL(2, ℝ)}
    (hγ : TauCeti.UpperHalfPlane.IsHyperbolic γ) :
    pslAxis γ = Set.range (geodesicLine (hyperbolicAxis hγ)) := by
  have hconj := eq_conj_dilation_translationLength hγ
  have hpos := TauCeti.UpperHalfPlane.translationLength_pos hγ
  calc pslAxis γ
      = pslAxis (hyperbolicAxis hγ * ↑(dilation (TauCeti.UpperHalfPlane.translationLength hγ)) *
          (hyperbolicAxis hγ)⁻¹) := congrArg pslAxis hconj
    _ = Set.range (geodesicLine (hyperbolicAxis hγ)) := pslAxis_conj_dilation _ hpos.ne'

private lemma pslTranslationLength_eq_psl_translationLength (γ : PSL(2, ℝ)) :
    pslTranslationLength γ = Matrix.ProjectiveSpecialLinearGroup.translationLength γ :=
  (pslTranslationLength_def γ).trans
    (Matrix.ProjectiveSpecialLinearGroup.translationLength_def γ).symm

private lemma pslTranslationLength_eq_tauCeti_translationLength {γ : PSL(2, ℝ)}
    (hγ : TauCeti.UpperHalfPlane.IsHyperbolic γ) :
    pslTranslationLength γ = TauCeti.UpperHalfPlane.translationLength hγ := by
  have hconj := eq_conj_dilation_translationLength hγ
  have hpos := TauCeti.UpperHalfPlane.translationLength_pos hγ
  calc pslTranslationLength γ
      = pslTranslationLength (hyperbolicAxis hγ *
          ↑(dilation (TauCeti.UpperHalfPlane.translationLength hγ)) * (hyperbolicAxis hγ)⁻¹) :=
        congrArg pslTranslationLength hconj
    _ = TauCeti.UpperHalfPlane.translationLength hγ := by
        rw [pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hpos]

private lemma coe_dilation_smul_eq (s : ℝ) (z : ℍ) :
    ((dilation s • z : ℍ) : ℂ) = (Real.exp s : ℂ) * (z : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have hne : (Real.exp (-(s / 2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hexp : (Real.exp (s / 2) : ℂ) / (Real.exp (-(s / 2)) : ℂ) = (Real.exp s : ℂ) := by
    rw [← Complex.ofReal_div, ← Real.exp_sub, sub_neg_eq_add, add_halves]
  rw [mul_div_right_comm, hexp]

private lemma geodesicLine_one_eq_mk_exp (s : ℝ) :
    geodesicLine (1 : PSL(2, ℝ)) s = ⟨⟨0, Real.exp s⟩, Real.exp_pos s⟩ := by
  rw [geodesicLine_one_eq_dilation_smul_I]
  apply UpperHalfPlane.ext
  rw [coe_dilation_smul_eq]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      UpperHalfPlane.coe_I, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]

private lemma dilation_smul_fermiCoord (ℓ t u : ℝ) :
    dilation ℓ • UpperHalfPlane.fermiCoord t u = UpperHalfPlane.fermiCoord (t + ℓ) u := by
  apply UpperHalfPlane.ext
  rw [coe_dilation_smul_eq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, UpperHalfPlane.fermiCoord_re, zero_mul, sub_zero, Real.exp_add]
    ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, UpperHalfPlane.fermiCoord_im, zero_mul, add_zero, Real.exp_add]
    ring

private lemma sinh_half_dist_smul_eq {γ : PSL(2, ℝ)}
    (hγ : TauCeti.UpperHalfPlane.IsHyperbolic γ) (z : ℍ) :
    ∃ p ∈ pslAxis γ,
      Real.sinh (dist z (γ • z) / 2) =
        Real.cosh (dist z p) * Real.sinh (pslTranslationLength γ / 2) ∧
      ∀ q ∈ pslAxis γ, dist z p ≤ dist z q := by
  set σ := hyperbolicAxis hγ
  set ℓ := pslTranslationLength γ
  have hℓ : ℓ = TauCeti.UpperHalfPlane.translationLength hγ :=
    pslTranslationLength_eq_tauCeti_translationLength hγ
  have hγ_eq : γ = σ * ↑(dilation ℓ) * σ⁻¹ := by
    rw [hℓ]; exact eq_conj_dilation_translationLength hγ
  have hax : pslAxis γ = Set.range (geodesicLine σ) := pslAxis_eq_range_hyperbolicAxis hγ
  set t := (UpperHalfPlane.fermiCoordInv (σ⁻¹ • z)).1
  set u := (UpperHalfPlane.fermiCoordInv (σ⁻¹ • z)).2
  have htu : UpperHalfPlane.fermiCoord t u = σ⁻¹ • z :=
    UpperHalfPlane.fermiCoord_fermiCoordInv (σ⁻¹ • z)
  let p : ℍ := geodesicLine σ t
  have hp_mem : p ∈ pslAxis γ := by rw [hax]; exact ⟨t, rfl⟩
  have hz_eq : z = σ • UpperHalfPlane.fermiCoord t u := by
    rw [htu, smul_inv_smul]
  have hγz_eq : γ • z = σ • UpperHalfPlane.fermiCoord (t + ℓ) u := by
    rw [hz_eq, hγ_eq, mul_smul, mul_smul, inv_smul_smul]
    congr 1
    rw [UpperHalfPlane.pslMk_smul, dilation_smul_fermiCoord ℓ t u]
  have hp_eq : p = σ • UpperHalfPlane.fermiCoord t 0 := by
    change geodesicLine σ t = σ • UpperHalfPlane.fermiCoord t 0
    conv_lhs => rw [← mul_one σ, ← smul_geodesicLine, geodesicLine_one_eq_mk_exp]
    rw [UpperHalfPlane.fermiCoord_zero_right]
  have hdist_zp : dist z p = |u| := by
    rw [hz_eq, hp_eq, dist_smul, UpperHalfPlane.dist_fermiCoord_same_first, sub_zero]
  have hdist_zγz : Real.cosh (dist z (γ • z)) =
      1 + 2 * Real.cosh u ^ 2 * Real.sinh (ℓ / 2) ^ 2 := by
    rw [hγz_eq, hz_eq, dist_smul, UpperHalfPlane.cosh_dist_fermiCoord]
    have hsub : t - (t + ℓ) = -ℓ := by ring
    rw [hsub, Real.cosh_neg]
    have hch : Real.cosh ℓ = 1 + 2 * Real.sinh (ℓ / 2) ^ 2 := by
      have h2 : ℓ = 2 * (ℓ / 2) := by ring
      conv_lhs => rw [h2, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (ℓ / 2)]
    rw [hch]
    have := Real.cosh_sq_sub_sinh_sq u
    nlinarith
  have hsinh_eq : Real.sinh (dist z (γ • z) / 2) =
      Real.cosh (dist z p) * Real.sinh (ℓ / 2) := by
    have hch2 : Real.cosh (dist z (γ • z)) = 1 + 2 * Real.sinh (dist z (γ • z) / 2) ^ 2 := by
      have h2 : dist z (γ • z) = 2 * (dist z (γ • z) / 2) := by ring
      conv_lhs => rw [h2, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (dist z (γ • z) / 2)]
    have hsq : Real.sinh (dist z (γ • z) / 2) ^ 2 = (Real.cosh |u| * Real.sinh (ℓ / 2)) ^ 2 := by
      rw [Real.cosh_abs]; nlinarith
    have hnn1 : 0 ≤ Real.sinh (dist z (γ • z) / 2) :=
      Real.sinh_nonneg_iff.mpr (div_nonneg dist_nonneg zero_le_two)
    have hnn2 : 0 ≤ Real.cosh |u| * Real.sinh (ℓ / 2) := by
      have hℓ_pos : 0 < ℓ := by rw [hℓ]; exact TauCeti.UpperHalfPlane.translationLength_pos hγ
      exact mul_nonneg (Real.cosh_pos _).le (Real.sinh_nonneg_iff.mpr (half_pos hℓ_pos).le)
    rw [hdist_zp]
    nlinarith [sq_nonneg (Real.sinh (dist z (γ • z) / 2) - Real.cosh |u| * Real.sinh (ℓ / 2))]
  refine ⟨p, hp_mem, hsinh_eq, fun q hq ↦ ?_⟩
  rw [hax] at hq
  obtain ⟨s, rfl⟩ := hq
  have hgs : geodesicLine σ s = σ • UpperHalfPlane.fermiCoord s 0 := by
    conv_lhs => rw [← mul_one σ, ← smul_geodesicLine, geodesicLine_one_eq_mk_exp]
    rw [UpperHalfPlane.fermiCoord_zero_right]
  rw [hdist_zp, hz_eq, hgs, dist_smul]
  have hch : Real.cosh |u| ≤ Real.cosh (dist (UpperHalfPlane.fermiCoord t u)
      (UpperHalfPlane.fermiCoord s 0)) := by
    rw [UpperHalfPlane.cosh_dist_fermiCoord, Real.cosh_abs, Real.cosh_zero, Real.sinh_zero,
      mul_zero, sub_zero, mul_one]
    have h1 : 1 ≤ Real.cosh (t - s) := Real.one_le_cosh _
    nlinarith [Real.cosh_pos u]
  have habs := Real.cosh_le_cosh.mp hch
  rwa [abs_abs, abs_of_nonneg dist_nonneg] at habs

private lemma areUltraparallel_of_disjoint_axes_closed {g : ℕ} (X : ModuliSpace g)
    {γ₁ γ₂ : moduliGroup X} (h₁ : γ₁ ≠ 1) (h₂ : γ₂ ≠ 1)
    (hdisj : Disjoint (pslAxis γ₁.1) (pslAxis γ₂.1)) :
    AreUltraparallel
      (hyperbolicAxis (isHyperbolic_of_isClosedFuchsianGroup X h₁))
      (hyperbolicAxis (isHyperbolic_of_isClosedFuchsianGroup X h₂)) := by
  have hh₁ := isHyperbolic_of_isClosedFuchsianGroup X h₁
  have hh₂ := isHyperbolic_of_isClosedFuchsianGroup X h₂
  rw [areUltraparallel_iff_disjoint]
  refine ⟨by rwa [← pslAxis_eq_range_hyperbolicAxis hh₁, ← pslAxis_eq_range_hyperbolicAxis hh₂], ?_⟩
  rw [Set.disjoint_left]
  intro ξ hξ1 hξ2
  have hg₁ξ : γ₁.1 • ξ = ξ := by
    rw [smul_eq_self_iff_of_isHyperbolic hh₁]
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hξ1
  have hg₂ξ : γ₂.1 • ξ = ξ := by
    rw [smul_eq_self_iff_of_isHyperbolic hh₂]
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hξ2
  obtain ⟨σ, hσ⟩ : ∃ σ : PSL(2, ℝ), σ • (∞ : OnePoint ℝ) = ξ := by
    rcases (smul_eq_self_iff_of_isHyperbolic hh₁ ξ).1 hg₁ξ with rfl | rfl
    · exact ⟨hyperbolicAxis hh₁ * TauCeti.pslS, by
        rw [mul_smul, TauCeti.UpperHalfPlane.pslS_smul_infty, hyperbolicAxis_smul_zero]⟩
    · exact ⟨hyperbolicAxis hh₁, hyperbolicAxis_smul_infty hh₁⟩
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (σ⁻¹ * γ₁.1 * σ)
  obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (σ⁻¹ * γ₂.1 * σ)
  have hA10 : A 1 0 = 0 := (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A).1
    (by rw [hA, mul_smul, mul_smul, hσ, hg₁ξ, ← hσ, inv_smul_smul])
  have hB10 : B 1 0 = 0 := (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff B).1
    (by rw [hB, mul_smul, mul_smul, hσ, hg₂ξ, ← hσ, inv_smul_smul])
  have hcomm_tr : ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
    have hAdet : A 0 0 * A 1 1 = 1 := by
      have hd := A.det_coe; rw [Matrix.det_fin_two, hA10, mul_zero, sub_zero] at hd; exact hd
    have hBdet : B 0 0 * B 1 1 = 1 := by
      have hd := B.det_coe; rw [Matrix.det_fin_two, hB10, mul_zero, sub_zero] at hd; exact hd
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hA10, hB10]
    linear_combination 2 * (A 0 0 * A 1 1) * hBdet + 2 * hAdet
  have hcomm_eq1 : γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹ = 1 := by
    by_contra hne
    obtain ⟨σ₃, s₃, hs₃, hEq₃⟩ :=
      exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hne
    have hC_dil : ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) =
        (σ⁻¹ * σ₃) * ↑(dilation s₃) * (σ⁻¹ * σ₃)⁻¹ := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hA, hB]
      have hval : γ₁.1 * γ₂.1 * γ₁.1⁻¹ * γ₂.1⁻¹ = σ₃ * ↑(dilation s₃) * σ₃⁻¹ := hEq₃
      calc σ⁻¹ * γ₁.1 * σ * (σ⁻¹ * γ₂.1 * σ) * (σ⁻¹ * γ₁.1 * σ)⁻¹ * (σ⁻¹ * γ₂.1 * σ)⁻¹
          = σ⁻¹ * (γ₁.1 * γ₂.1 * γ₁.1⁻¹ * γ₂.1⁻¹) * σ := by group
        _ = (σ⁻¹ * σ₃) * ↑(dilation s₃) * (σ⁻¹ * σ₃)⁻¹ := by rw [hval]; group
    have habs := abs_trace_eq_two_cosh_half_length hC_dil
    rw [hcomm_tr, abs_of_pos two_pos] at habs
    linarith [Real.one_lt_cosh.mpr (half_pos hs₃).ne']
  have hcomm_psl : γ₂.1 * γ₁.1 * γ₂.1⁻¹ = γ₁.1 := by
    have hv : γ₁.1 * γ₂.1 * γ₁.1⁻¹ * γ₂.1⁻¹ = 1 := congrArg Subtype.val hcomm_eq1
    calc γ₂.1 * γ₁.1 * γ₂.1⁻¹ = (γ₁.1 * γ₂.1 * γ₁.1⁻¹ * γ₂.1⁻¹)⁻¹ * γ₁.1 := by group
      _ = γ₁.1 := by rw [hv, inv_one, one_mul]
  have hstab : γ₂.1 • pslAxis γ₁.1 = pslAxis γ₁.1 := by
    rw [← pslAxis_conj, hcomm_psl]
  have hax_eq : pslAxis γ₁.1 = pslAxis γ₂.1 := by
    have hstab' : γ₂.1 • Set.range (geodesicLine (hyperbolicAxis hh₁)) =
        Set.range (geodesicLine (hyperbolicAxis hh₁)) := by
      rwa [← pslAxis_eq_range_hyperbolicAxis hh₁]
    rw [pslAxis_eq_range_hyperbolicAxis hh₁, pslAxis_eq_range_hyperbolicAxis hh₂]
    exact range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hh₂ hstab'
  have hz_mem : geodesicLine (hyperbolicAxis hh₁) 0 ∈ pslAxis γ₁.1 := by
    rw [pslAxis_eq_range_hyperbolicAxis hh₁]; exact ⟨0, rfl⟩
  exact Set.disjoint_left.mp hdisj hz_mem (hax_eq ▸ hz_mem)

/-- Thin-part uniqueness of axis: at radius `thinRad = arsinh (1 / √2)`, any two nontrivial
elements `γ₁, γ₂ ∈ moduliGroup X` displacing a common point `z ∈ ℍ` by `< 2 * thinRad` must share
the same hyperbolic axis. -/
private lemma pslAxis_eq_of_dist_lt_two_thinRad {g : ℕ} (X : ModuliSpace g)
    {γ₁ γ₂ : moduliGroup X} (h₁ : γ₁ ≠ 1) (h₂ : γ₂ ≠ 1) {z : ℍ}
    (hd₁ : dist z (γ₁.1 • z) < 2 * thinRad) (hd₂ : dist z (γ₂.1 • z) < 2 * thinRad) :
    pslAxis γ₁.1 = pslAxis γ₂.1 := by
  by_contra hne
  have hh₁ := isHyperbolic_of_isClosedFuchsianGroup X h₁
  have hh₂ := isHyperbolic_of_isClosedFuchsianGroup X h₂
  have hℓ₁ : pslTranslationLength γ₁.1 ≤ 2 * Real.arsinh 1 := by
    rw [dist_comm] at hd₁
    exact (pslTranslationLength_le_dist γ₁.1 z).trans
      (hd₁.le.trans (by linarith [thinRad_lt_arsinh_one]))
  have hℓ₂ : pslTranslationLength γ₂.1 ≤ 2 * Real.arsinh 1 := by
    rw [dist_comm] at hd₂
    exact (pslTranslationLength_le_dist γ₂.1 z).trans
      (hd₂.le.trans (by linarith [thinRad_lt_arsinh_one]))
  have hcomm : γ₁.1 * γ₂.1 * γ₁.1⁻¹ * γ₂.1⁻¹ = 1 ∨
      ∃ (σ₃ : PSL(2, ℝ)) (s₃ : ℝ), 0 < s₃ ∧
        γ₁.1 * γ₂.1 * γ₁.1⁻¹ * γ₂.1⁻¹ = σ₃ * ↑(dilation s₃) * σ₃⁻¹ := by
    by_cases hc : γ₁ * γ₂ * γ₁⁻¹ * γ₂⁻¹ = 1
    · exact Or.inl (congrArg Subtype.val hc)
    · exact Or.inr (exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hc)
  have hdisj : Disjoint (pslAxis γ₁.1) (pslAxis γ₂.1) :=
    disjoint_pslAxis_of_le_two_arsinh_one
      (exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) h₁)
      (exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) h₂)
      hne hℓ₁ hℓ₂ hcomm
  have hdisj_tr : Disjoint (γ₂.1 • Set.range (geodesicLine (hyperbolicAxis hh₁)))
      (Set.range (geodesicLine (hyperbolicAxis hh₁))) := by
    have hax_eq1 := pslAxis_eq_range_hyperbolicAxis hh₁
    rw [← hax_eq1]
    have hne_tr : pslAxis (γ₂.1 * γ₁.1 * γ₂.1⁻¹) ≠ pslAxis γ₁.1 := by
      rw [pslAxis_conj]
      intro hstab
      have : pslAxis γ₁.1 = pslAxis γ₂.1 := by
        rw [pslAxis_eq_range_hyperbolicAxis hh₁, pslAxis_eq_range_hyperbolicAxis hh₂]
        exact range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hh₂
          (by rwa [← pslAxis_eq_range_hyperbolicAxis hh₁])
      exact hne this
    have hγ₁'_ne : γ₂ * γ₁ * γ₂⁻¹ ≠ 1 := fun h0 ↦ h₁ (by
      have := congrArg (fun u : moduliGroup X ↦ γ₂⁻¹ * u * γ₂) h0
      simpa [mul_assoc] using this)
    have hcomm' : (γ₂.1 * γ₁.1 * γ₂.1⁻¹) * γ₁.1 * (γ₂.1 * γ₁.1 * γ₂.1⁻¹)⁻¹ * γ₁.1⁻¹ = 1 ∨
        ∃ (σ₃ : PSL(2, ℝ)) (s₃ : ℝ), 0 < s₃ ∧
          (γ₂.1 * γ₁.1 * γ₂.1⁻¹) * γ₁.1 * (γ₂.1 * γ₁.1 * γ₂.1⁻¹)⁻¹ * γ₁.1⁻¹ =
            σ₃ * ↑(dilation s₃) * σ₃⁻¹ := by
      let c' : moduliGroup X := (γ₂ * γ₁ * γ₂⁻¹) * γ₁ * (γ₂ * γ₁ * γ₂⁻¹)⁻¹ * γ₁⁻¹
      by_cases hc : c' = 1
      · exact Or.inl (congrArg Subtype.val hc)
      · exact Or.inr (exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hc)
    rw [← pslAxis_conj]
    exact disjoint_pslAxis_of_le_two_arsinh_one
      (exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) hγ₁'_ne)
      (exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) h₁)
      hne_tr (by rw [pslTranslationLength_conj]; exact hℓ₁) hℓ₁ hcomm'
  have hu_tr := areUltraparallel_of_disjoint_translate (moduliGroup X) γ₁.2 hh₁ γ₂.2 hdisj_tr
  have htf : ∀ u ∈ moduliGroup X, ∀ n : ℕ, 0 < n → u ^ n = 1 → u = 1 := by
    intro u hu n hn hpow
    by_contra hu_ne
    have hh := isHyperbolic_of_isClosedFuchsianGroup X (γ := ⟨u, hu⟩)
      (fun h0 ↦ hu_ne (congrArg Subtype.val h0))
    exact not_isOfFinOrder_of_isHyperbolic hh (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩)
  have hcollar_tr :=
    sinh_half_translationLength_mul_sinh_half_dist_ge_one (moduliGroup X) htf γ₁.2 hh₁ γ₂.2 hu_tr
  have hu12 := areUltraparallel_of_disjoint_axes_closed X h₁ h₂ hdisj
  set p₁ := orthoInter (areOrthogonal_left_commonPerpendicular hu12)
  set p₂ := orthoInter (areOrthogonal_commonPerpendicular_right hu12).symm
  have hp₁_ax : p₁ ∈ Set.range (geodesicLine (hyperbolicAxis hh₁)) :=
    orthoInter_mem_left (areOrthogonal_left_commonPerpendicular hu12)
  have hp₂_ax : p₂ ∈ Set.range (geodesicLine (hyperbolicAxis hh₂)) :=
    orthoInter_mem_left (areOrthogonal_commonPerpendicular_right hu12).symm
  have hγ₂p₁_mem : γ₂.1 • p₁ ∈ Set.range (geodesicLine (γ₂.1 * hyperbolicAxis hh₁)) := by
    rw [← smul_range_geodesicLine]; exact Set.smul_mem_smul_set hp₁_ax
  have hd_tr_le : dist (orthoInter (areOrthogonal_left_commonPerpendicular hu_tr))
      (orthoInter (areOrthogonal_commonPerpendicular_right hu_tr).symm) ≤ dist p₁ (γ₂.1 • p₁) :=
    dist_orthoInter_le_dist_of_areUltraparallel hu_tr hp₁_ax hγ₂p₁_mem
  obtain ⟨q₂, hq₂_ax, hsinh_p₁, hmin_p₁⟩ := sinh_half_dist_smul_eq hh₂ p₁
  have hdp₁_le : dist p₁ q₂ ≤ dist p₁ p₂ :=
    hmin_p₁ p₂ (by rw [pslAxis_eq_range_hyperbolicAxis hh₂]; exact hp₂_ax)
  have hs₁_pos : 0 < Real.sinh (pslTranslationLength γ₁.1 / 2) :=
    Real.sinh_pos_iff.mpr
      (half_pos ((systole_pos X).trans_le (systole_le_pslTranslationLength X h₁)))
  have hs₂_pos : 0 < Real.sinh (pslTranslationLength γ₂.1 / 2) :=
    Real.sinh_pos_iff.mpr
      (half_pos ((systole_pos X).trans_le (systole_le_pslTranslationLength X h₂)))
  have hprod_ge : 1 ≤ Real.cosh (dist p₁ p₂) *
      Real.sinh (pslTranslationLength γ₁.1 / 2) * Real.sinh (pslTranslationLength γ₂.1 / 2) := by
    have h1 : Real.sinh (dist (orthoInter (areOrthogonal_left_commonPerpendicular hu_tr))
        (orthoInter (areOrthogonal_commonPerpendicular_right hu_tr).symm) / 2) ≤
        Real.sinh (dist p₁ (γ₂.1 • p₁) / 2) :=
      Real.sinh_le_sinh.mpr (by linarith)
    have h2 : Real.cosh (dist p₁ q₂) ≤ Real.cosh (dist p₁ p₂) :=
      Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
    rw [← pslTranslationLength_eq_psl_translationLength] at hcollar_tr
    rw [hsinh_p₁] at h1
    calc (1 : ℝ)
        ≤ Real.sinh (pslTranslationLength γ₁.1 / 2) *
            Real.sinh (dist (orthoInter (areOrthogonal_left_commonPerpendicular hu_tr))
              (orthoInter (areOrthogonal_commonPerpendicular_right hu_tr).symm) / 2) := hcollar_tr
      _ ≤ Real.sinh (pslTranslationLength γ₁.1 / 2) *
            (Real.cosh (dist p₁ q₂) * Real.sinh (pslTranslationLength γ₂.1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 hs₁_pos.le
      _ ≤ Real.sinh (pslTranslationLength γ₁.1 / 2) *
            (Real.cosh (dist p₁ p₂) * Real.sinh (pslTranslationLength γ₂.1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hs₂_pos.le) hs₁_pos.le
      _ = Real.cosh (dist p₁ p₂) * Real.sinh (pslTranslationLength γ₁.1 / 2) *
            Real.sinh (pslTranslationLength γ₂.1 / 2) := by ring
  obtain ⟨r₁, hr₁_ax, hsinh_z₁, -⟩ := sinh_half_dist_smul_eq hh₁ z
  obtain ⟨r₂, hr₂_ax, hsinh_z₂, -⟩ := sinh_half_dist_smul_eq hh₂ z
  have hd12_le : dist p₁ p₂ ≤ dist z r₁ + dist z r₂ := by
    have hr₁' : r₁ ∈ Set.range (geodesicLine (hyperbolicAxis hh₁)) := by
      rwa [pslAxis_eq_range_hyperbolicAxis hh₁] at hr₁_ax
    have hr₂' : r₂ ∈ Set.range (geodesicLine (hyperbolicAxis hh₂)) := by
      rwa [pslAxis_eq_range_hyperbolicAxis hh₂] at hr₂_ax
    have hle := dist_orthoInter_le_dist_of_areUltraparallel hu12 hr₁' hr₂'
    have htri : dist r₁ r₂ ≤ dist r₁ z + dist z r₂ := dist_triangle r₁ z r₂
    rw [dist_comm r₁ z] at htri
    linarith
  have hcosh_d : Real.cosh (dist p₁ p₂) ≤ 2 * Real.cosh (dist z r₁) * Real.cosh (dist z r₂) := by
    have h1 : Real.cosh (dist p₁ p₂) ≤ Real.cosh (dist z r₁ + dist z r₂) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
        exact hd12_le)
    rw [Real.cosh_add] at h1
    have hs1 : Real.sinh (dist z r₁) ≤ Real.cosh (dist z r₁) := by
      have := Real.exp_pos (-dist z r₁); rw [Real.sinh_eq, Real.cosh_eq]; linarith
    have hs2 : Real.sinh (dist z r₂) ≤ Real.cosh (dist z r₂) := by
      have := Real.exp_pos (-dist z r₂); rw [Real.sinh_eq, Real.cosh_eq]; linarith
    have hs1_nn : 0 ≤ Real.sinh (dist z r₁) := Real.sinh_nonneg_iff.mpr dist_nonneg
    have hs2_nn : 0 ≤ Real.sinh (dist z r₂) := Real.sinh_nonneg_iff.mpr dist_nonneg
    nlinarith [Real.cosh_pos (dist z r₁), Real.cosh_pos (dist z r₂)]
  have hsz₁ : Real.cosh (dist z r₁) * Real.sinh (pslTranslationLength γ₁.1 / 2) <
      1 / Real.sqrt 2 := by
    rw [← hsinh_z₁, ← sinh_thinRad]
    exact Real.sinh_lt_sinh.mpr (by linarith)
  have hsz₂ : Real.cosh (dist z r₂) * Real.sinh (pslTranslationLength γ₂.1 / 2) <
      1 / Real.sqrt 2 := by
    rw [← hsinh_z₂, ← sinh_thinRad]
    exact Real.sinh_lt_sinh.mpr (by linarith)
  have hsz₁_nn : 0 ≤ Real.cosh (dist z r₁) * Real.sinh (pslTranslationLength γ₁.1 / 2) := by
    rw [← hsinh_z₁]; exact Real.sinh_nonneg_iff.mpr (div_nonneg dist_nonneg zero_le_two)
  have hsz₂_nn : 0 ≤ Real.cosh (dist z r₂) * Real.sinh (pslTranslationLength γ₂.1 / 2) := by
    rw [← hsinh_z₂]; exact Real.sinh_nonneg_iff.mpr (div_nonneg dist_nonneg zero_le_two)
  have hsq_half : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul_lt : 2 * (Real.cosh (dist z r₁) * Real.sinh (pslTranslationLength γ₁.1 / 2)) *
      (Real.cosh (dist z r₂) * Real.sinh (pslTranslationLength γ₂.1 / 2)) < 1 := by
    have hprod_lt : (Real.cosh (dist z r₁) * Real.sinh (pslTranslationLength γ₁.1 / 2)) *
        (Real.cosh (dist z r₂) * Real.sinh (pslTranslationLength γ₂.1 / 2)) < 1 / 2 := by
      rw [← hsq_half]
      exact mul_lt_mul'' hsz₁ hsz₂ hsz₁_nn hsz₂_nn
    linarith
  have hprod_le : Real.cosh (dist p₁ p₂) * Real.sinh (pslTranslationLength γ₁.1 / 2) *
      Real.sinh (pslTranslationLength γ₂.1 / 2) ≤
      2 * (Real.cosh (dist z r₁) * Real.sinh (pslTranslationLength γ₁.1 / 2)) *
      (Real.cosh (dist z r₂) * Real.sinh (pslTranslationLength γ₂.1 / 2)) := by
    have h := mul_le_mul_of_nonneg_right hcosh_d (mul_nonneg hs₁_pos.le hs₂_pos.le)
    linarith
  linarith

private lemma abs_re_le_sinh_mul_im_of_dist_geodesicLine_one (z : ℍ) {s M : ℝ}
    (hs : dist z (geodesicLine (1 : PSL(2, ℝ)) s) ≤ M) :
    |z.re| ≤ Real.sinh (max M 0) * z.im := by
  have hw : geodesicLine (1 : PSL(2, ℝ)) s = UpperHalfPlane.fermiCoord s 0 := by
    rw [geodesicLine_one_eq_mk_exp, UpperHalfPlane.fermiCoord_zero_right]
  have habs : |(UpperHalfPlane.fermiCoordInv z).2| ≤ dist z (geodesicLine (1 : PSL(2, ℝ)) s) := by
    conv_rhs => rw [hw, ← UpperHalfPlane.fermiCoord_fermiCoordInv z]
    exact UpperHalfPlane.abs_le_dist_fermiCoord_zero _ _ s
  have habs' : |Real.arsinh (z.re / z.im)| ≤ dist z (geodesicLine (1 : PSL(2, ℝ)) s) := by
    simpa [UpperHalfPlane.fermiCoordInv_snd] using habs
  have hle : |Real.arsinh (z.re / z.im)| ≤ max M 0 := habs'.trans (hs.trans (le_max_left M 0))
  have hsinh := Real.sinh_le_sinh.mpr hle
  have hsinh_abs : Real.sinh |Real.arsinh (z.re / z.im)| = |z.re / z.im| := by
    rcases le_total 0 (z.re / z.im) with hnn | hnp
    · have ha_nn : 0 ≤ Real.arsinh (z.re / z.im) := by
        rw [← Real.arsinh_zero]; exact Real.arsinh_le_arsinh.mpr hnn
      rw [abs_of_nonneg ha_nn, Real.sinh_arsinh, abs_of_nonneg hnn]
    · have ha_np : Real.arsinh (z.re / z.im) ≤ 0 := by
        rw [← Real.arsinh_zero]; exact Real.arsinh_le_arsinh.mpr hnp
      rw [abs_of_nonpos ha_np, Real.sinh_neg, Real.sinh_arsinh, abs_of_nonpos hnp]
  rw [hsinh_abs, abs_div, abs_of_pos z.im_pos] at hsinh
  exact (div_le_iff₀ z.im_pos).mp hsinh

/-- If two hyperbolic geodesics in `ℍ` remain at bounded distance from one another along the whole
line `geodesicLine σ`, then they coincide. -/
private lemma range_geodesicLine_eq_of_bounded_dist {σ₁ σ₂ : PSL(2, ℝ)} {M : ℝ}
    (hbdd : ∀ t : ℝ, ∃ s : ℝ, dist (geodesicLine σ₁ t) (geodesicLine σ₂ s) ≤ M) :
    Set.range (geodesicLine σ₁) = Set.range (geodesicLine σ₂) := by
  suffices h : ∀ (σ : PSL(2, ℝ)),
      (∀ t : ℝ, ∃ s : ℝ, dist (geodesicLine σ t) (geodesicLine 1 s) ≤ M) →
      Set.range (geodesicLine σ) = Set.range (geodesicLine (1 : PSL(2, ℝ))) by
    have h1 := h (σ₂⁻¹ * σ₁) (fun t ↦ by
      obtain ⟨s, hs⟩ := hbdd t
      refine ⟨s, ?_⟩
      rw [← dist_smul σ₂, smul_geodesicLine, smul_geodesicLine, mul_inv_cancel_left, mul_one]
      exact hs)
    have h2 := congrArg (σ₂ • ·) h1
    simpa only [smul_range_geodesicLine, mul_one, mul_inv_cancel_left] using h2
  intro σ hσ
  have him_bound : ∀ t : ℝ, |(geodesicLine σ t).re| ≤
      Real.sinh (max M 0) * (geodesicLine σ t).im := fun t ↦ by
    obtain ⟨s, hs⟩ := hσ t
    exact abs_re_le_sinh_mul_im_of_dist_geodesicLine_one (geodesicLine σ t) hs
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective σ
  set a := (G : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  set b := (G : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  set c := (G : Matrix (Fin 2) (Fin 2) ℝ) 1 0
  set d := (G : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := G.det_coe; rw [Matrix.det_fin_two] at hd; exact hd
  have hre_im : ∀ t : ℝ,
      (geodesicLine σ t).re =
        (a * c * Real.exp (2 * t) + b * d) / (c ^ 2 * Real.exp (2 * t) + d ^ 2) ∧
      (geodesicLine σ t).im = Real.exp t / (c ^ 2 * Real.exp (2 * t) + d ^ 2) := by
    intro t
    have hgt : geodesicLine σ t = G • (⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩ : ℍ) := by
      rw [← hG, ← mul_one (G : PSL(2, ℝ)), ← smul_geodesicLine, UpperHalfPlane.pslMk_smul,
        geodesicLine_one_eq_mk_exp]
    rw [hgt]
    set y := Real.exp t
    have hy : 0 < y := Real.exp_pos t
    have hy2 : y ^ 2 = Real.exp (2 * t) := by rw [sq, ← Real.exp_add, two_mul]
    have hden_pos : 0 < c ^ 2 * y ^ 2 + d ^ 2 := by
      have hnn : 0 ≤ c ^ 2 * y ^ 2 + d ^ 2 := by positivity
      rcases hnn.eq_or_lt with h0 | hpos
      · exfalso
        have hc0 : c = 0 := by
          have : (c * y) ^ 2 = 0 := by nlinarith [sq_nonneg d]
          exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_right hy.ne'
        have hd0 : d = 0 := by
          have : d ^ 2 = 0 := by nlinarith [sq_nonneg (c * y)]
          exact sq_eq_zero_iff.mp this
        rw [hc0, hd0] at hdet; norm_num at hdet
      · exact hpos
    have hcoe : ((G • (⟨⟨0, y⟩, hy⟩ : ℍ) : ℍ) : ℂ) =
        ((a : ℂ) * (⟨0, y⟩ : ℂ) + (b : ℂ)) / ((c : ℂ) * (⟨0, y⟩ : ℂ) + (d : ℂ)) := by
      simpa [Algebra.algebraMap_self, RingHom.id_apply, a, b, c, d] using
        UpperHalfPlane.coe_specialLinearGroup_apply G (⟨⟨0, y⟩, hy⟩ : ℍ)
    have hnsq : Complex.normSq ((c : ℂ) * (⟨0, y⟩ : ℂ) + (d : ℂ)) = c ^ 2 * y ^ 2 + d ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hre : (G • (⟨⟨0, y⟩, hy⟩ : ℍ)).re = (a * c * y ^ 2 + b * d) / (c ^ 2 * y ^ 2 + d ^ 2) := by
      change ((G • (⟨⟨0, y⟩, hy⟩ : ℍ) : ℍ) : ℂ).re = _
      rw [hcoe, Complex.div_re, hnsq]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (G • (⟨⟨0, y⟩, hy⟩ : ℍ)).im = y / (c ^ 2 * y ^ 2 + d ^ 2) := by
      change ((G • (⟨⟨0, y⟩, hy⟩ : ℍ) : ℍ) : ℂ).im = _
      rw [hcoe, Complex.div_im, hnsq]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      rw [← sub_div]
      congr 1
      linear_combination y * hdet
    exact ⟨by rwa [← hy2], by rwa [← hy2]⟩
  have hpoly : ∀ t : ℝ, |a * c * Real.exp (2 * t) + b * d| ≤ Real.sinh (max M 0) * Real.exp t := by
    intro t
    have hb := him_bound t
    obtain ⟨hr, hi⟩ := hre_im t
    rw [hr, hi] at hb
    have hden_pos : 0 < c ^ 2 * Real.exp (2 * t) + d ^ 2 := by
      have he : 0 < Real.exp (2 * t) := Real.exp_pos _
      have hnn : 0 ≤ c ^ 2 * Real.exp (2 * t) + d ^ 2 := by positivity
      rcases hnn.eq_or_lt with h0 | hpos
      · exfalso
        have hc0 : c = 0 := by
          have : c ^ 2 * Real.exp (2 * t) = 0 := by nlinarith [sq_nonneg d]
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_right he.ne')
        have hd0 : d = 0 := by
          have : d ^ 2 = 0 := by nlinarith [mul_nonneg (sq_nonneg c) he.le]
          exact sq_eq_zero_iff.mp this
        rw [hc0, hd0] at hdet; norm_num at hdet
      · exact hpos
    rw [abs_div, abs_of_pos hden_pos, mul_div_assoc', div_le_div_iff_of_pos_right hden_pos] at hb
    exact hb
  have hac : a * c = 0 := by
    by_contra hne
    set K := Real.sinh (max M 0)
    obtain ⟨n, hn⟩ := exists_nat_gt ((K + |b * d|) / |a * c| + 1)
    let t : ℝ := Real.log (max (n : ℝ) 1)
    have hgt1 : 1 ≤ max (n : ℝ) 1 := le_max_right _ _
    have hpos : 0 < max (n : ℝ) 1 := by linarith
    have het : Real.exp t = max (n : ℝ) 1 := Real.exp_log hpos
    have he2t : Real.exp (2 * t) = max (n : ℝ) 1 ^ 2 := by
      rw [two_mul, Real.exp_add, het, sq]
    have hp := hpoly t
    rw [het, he2t] at hp
    have htri : |a * c| * max (n : ℝ) 1 ^ 2 - |b * d| ≤ |a * c * max (n : ℝ) 1 ^ 2 + b * d| := by
      have h1 := abs_sub_abs_le_abs_sub (a * c * max (n : ℝ) 1 ^ 2) (-(b * d))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hpos)] at h1
      exact h1
    have hlt : K + |b * d| < max (n : ℝ) 1 * |a * c| := by
      have h1 : (K + |b * d|) / |a * c| < max (n : ℝ) 1 := by
        linarith [le_max_left (n : ℝ) 1]
      exact (div_lt_iff₀ (abs_pos.mpr hne)).mp h1
    nlinarith [abs_nonneg (b * d)]
  have hbd : b * d = 0 := by
    by_contra hne
    set K := Real.sinh (max M 0)
    obtain ⟨n, hn⟩ := exists_nat_gt (K / |b * d| + 1)
    let t : ℝ := -Real.log (max (n : ℝ) 1)
    have hpos : 0 < max (n : ℝ) 1 := by linarith [le_max_right (n : ℝ) 1]
    have het : Real.exp t = (max (n : ℝ) 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log hpos]
    have hp := hpoly t
    rw [hac, zero_mul, zero_add, het] at hp
    have h1 : K / |b * d| < max (n : ℝ) 1 := by linarith [le_max_left (n : ℝ) 1]
    have h2 : K < max (n : ℝ) 1 * |b * d| := (div_lt_iff₀ (abs_pos.mpr hne)).mp h1
    have h3 : |b * d| * max (n : ℝ) 1 ≤ K := by
      have := mul_le_mul_of_nonneg_right hp hpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    linarith
  have hsub : Set.range (geodesicLine σ) ⊆ Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
    rintro _ ⟨t, rfl⟩
    have hzre : (geodesicLine σ t).re = 0 := by
      rw [(hre_im t).1, hac, hbd, zero_mul, add_zero, zero_div]
    refine ⟨Real.log (geodesicLine σ t).im, ?_⟩
    rw [geodesicLine_one_eq_mk_exp]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simp [hzre]
    · simp [Real.exp_log (geodesicLine σ t).im_pos]
  rcases mul_eq_zero.mp hac with ha0 | hc0
  · have hbc : b * c = -1 := by rw [ha0, zero_mul, zero_sub] at hdet; linarith
    have hb_ne : b ≠ 0 := by intro hb0; rw [hb0, zero_mul] at hbc; norm_num at hbc
    have hc_ne : c ≠ 0 := by intro hc0; rw [hc0, mul_zero] at hbc; norm_num at hbc
    have hd0 : d = 0 := (mul_eq_zero.mp hbd).resolve_left hb_ne
    refine Subset.antisymm hsub ?_
    rintro _ ⟨s, rfl⟩
    have hlog : ∃ t : ℝ, Real.exp t / (c ^ 2 * Real.exp (2 * t)) = Real.exp s := by
      refine ⟨-s - 2 * Real.log |c|, ?_⟩
      have hc2 : c ^ 2 = Real.exp (2 * Real.log |c|) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (abs_pos.mpr hc_ne), Real.rpow_two, sq_abs]
      rw [hc2, ← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    obtain ⟨t, ht⟩ := hlog
    refine ⟨t, ?_⟩
    rw [geodesicLine_one_eq_mk_exp]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (geodesicLine σ t).re = 0
      rw [(hre_im t).1, hac, hbd, zero_mul, add_zero, zero_div]
    · change (geodesicLine σ t).im = Real.exp s
      rw [(hre_im t).2, hd0, zero_pow two_ne_zero, add_zero, ht]
  · have had : a * d = 1 := by rw [hc0, mul_zero, sub_zero] at hdet; exact hdet
    have hd_ne : d ≠ 0 := by intro hd0; rw [hd0, mul_zero] at had; norm_num at had
    refine Subset.antisymm hsub ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨s + 2 * Real.log |d|, ?_⟩
    rw [geodesicLine_one_eq_mk_exp]
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (geodesicLine σ _).re = 0
      rw [(hre_im _).1, hac, hbd, zero_mul, add_zero, zero_div]
    · change (geodesicLine σ _).im = Real.exp s
      have hd2 : d ^ 2 = Real.exp (2 * Real.log |d|) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (abs_pos.mpr hd_ne), Real.rpow_two, sq_abs]
      rw [(hre_im _).2, hc0, zero_pow two_ne_zero, zero_mul, zero_add, hd2, ← Real.exp_sub]
      congr 1; ring

/-- Every non-short primitive axis in `moduliGroup X` contains a point in the `thinRad`-thick
part of `ℍ`. -/
private lemma exists_thick_point_on_nonShort_axis {g : ℕ} (X : ModuliSpace g)
    {a : moduliGroup X} (ha : IsPrimitiveIn a)
    (hlong : 2 * Real.arsinh 1 < pslTranslationLength a.1) :
    ∃ z ∈ pslAxis a.1, ∀ h : moduliGroup X, h ≠ 1 → 2 * thinRad ≤ dist z (h.1 • z) := by
  by_contra hno
  push Not at hno
  let V : Set ℍ → Set ℍ := fun L ↦
    ⋃ (h : moduliGroup X) (_ : h ≠ 1 ∧ pslAxis h.1 = L), {z : ℍ | dist z (h.1 • z) < 2 * thinRad}
  have hV_open : ∀ L, IsOpen (V L) := fun L ↦
    isOpen_iUnion fun h ↦ isOpen_iUnion fun _ ↦
      isOpen_lt (continuous_id.dist (continuous_const_smul h.1)) continuous_const
  have hV_disj : ∀ L₁ L₂, L₁ ≠ L₂ → Disjoint (V L₁) (V L₂) := fun L₁ L₂ hne ↦ by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq] at hz₁ hz₂
    obtain ⟨h₁, ⟨hh₁, hL₁⟩, hd₁⟩ := hz₁
    obtain ⟨h₂, ⟨hh₂, hL₂⟩, hd₂⟩ := hz₂
    exact hne (hL₁.symm.trans ((pslAxis_eq_of_dist_lt_two_thinRad X hh₁ hh₂ hd₁ hd₂).trans hL₂))
  have ha_hyp := isHyperbolic_of_isClosedFuchsianGroup X ha.1
  have hz₀_mem : geodesicLine (hyperbolicAxis ha_hyp) 0 ∈ pslAxis a.1 := by
    rw [pslAxis_eq_range_hyperbolicAxis ha_hyp]; exact ⟨0, rfl⟩
  obtain ⟨h₀, hh₀_ne, hh₀_lt⟩ := hno _ hz₀_mem
  set L₀ : Set ℍ := pslAxis h₀.1
  have hsub_union : pslAxis a.1 ⊆ V L₀ ∪ ⋃ (L : Set ℍ) (_ : L ≠ L₀), V L := by
    intro z hz
    obtain ⟨h, hh_ne, hh_lt⟩ := hno z hz
    by_cases hL : pslAxis h.1 = L₀
    · exact Or.inl (by
        simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨h, ⟨hh_ne, hL⟩, hh_lt⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨pslAxis h.1, hL,
        by simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨h, ⟨hh_ne, rfl⟩, hh_lt⟩⟩)
  have hconn : IsPreconnected (pslAxis a.1) := by
    rw [pslAxis_eq_range_hyperbolicAxis ha_hyp, ← Set.image_univ]
    exact isPreconnected_univ.image _ (isometry_geodesicLine _).continuous.continuousOn
  have hW₂_open : IsOpen (⋃ (L : Set ℍ) (_ : L ≠ L₀), V L) :=
    isOpen_iUnion fun L ↦ isOpen_iUnion fun _ ↦ hV_open L
  have hdisj_12 : Disjoint (V L₀) (⋃ (L : Set ℍ) (_ : L ≠ L₀), V L) :=
    Set.disjoint_iUnion₂_right.mpr fun L hL ↦ hV_disj L₀ L hL.symm
  have hne1 : (pslAxis a.1 ∩ V L₀).Nonempty :=
    ⟨_, hz₀_mem, by
      simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨h₀, ⟨hh₀_ne, rfl⟩, hh₀_lt⟩⟩
  have hsub_VL₀ : pslAxis a.1 ⊆ V L₀ := by
    intro z hz
    rcases hsub_union hz with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨w, _, hw1, hw2⟩ := hconn (V L₀) _ (hV_open L₀) hW₂_open hsub_union hne1 ⟨z, hz, h2⟩
      exact Set.disjoint_left.mp hdisj_12 hw1 hw2
  have hsys_pos : 0 < systole X := systole_pos X
  set M : ℝ := Real.arcosh (Real.sinh thinRad / Real.sinh (systole X / 2) + 1)
  have hhh₀ := isHyperbolic_of_isClosedFuchsianGroup X hh₀_ne
  have hbdd : ∀ t : ℝ, ∃ s : ℝ,
      dist (geodesicLine (hyperbolicAxis ha_hyp) t) (geodesicLine (hyperbolicAxis hhh₀) s) ≤ M := by
    intro t
    have hz_mem : geodesicLine (hyperbolicAxis ha_hyp) t ∈ pslAxis a.1 := by
      rw [pslAxis_eq_range_hyperbolicAxis ha_hyp]; exact ⟨t, rfl⟩
    have hzV := hsub_VL₀ hz_mem
    simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq] at hzV
    obtain ⟨h, ⟨hh_ne, hL⟩, hdist_lt⟩ := hzV
    have hhh := isHyperbolic_of_isClosedFuchsianGroup X hh_ne
    obtain ⟨p, hp_ax, hsinh_eq, -⟩ :=
      sinh_half_dist_smul_eq hhh (geodesicLine (hyperbolicAxis ha_hyp) t)
    rw [hL, show L₀ = pslAxis h₀.1 from rfl, pslAxis_eq_range_hyperbolicAxis hhh₀] at hp_ax
    obtain ⟨s, rfl⟩ := hp_ax
    refine ⟨s, ?_⟩
    have hsys_le : systole X ≤ pslTranslationLength h.1 := systole_le_pslTranslationLength X hh_ne
    have hs_sys : 0 < Real.sinh (systole X / 2) := Real.sinh_pos_iff.mpr (half_pos hsys_pos)
    have hch_le : Real.cosh (dist (geodesicLine (hyperbolicAxis ha_hyp) t)
        (geodesicLine (hyperbolicAxis hhh₀) s)) ≤
        Real.sinh thinRad / Real.sinh (systole X / 2) + 1 := by
      have h1 : Real.cosh (dist (geodesicLine (hyperbolicAxis ha_hyp) t)
          (geodesicLine (hyperbolicAxis hhh₀) s)) * Real.sinh (systole X / 2) ≤
          Real.sinh (dist (geodesicLine (hyperbolicAxis ha_hyp) t)
            (h.1 • geodesicLine (hyperbolicAxis ha_hyp) t) / 2) := by
        rw [hsinh_eq]
        exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (by linarith)) (Real.cosh_pos _).le
      have h2 : Real.sinh (dist (geodesicLine (hyperbolicAxis ha_hyp) t)
          (h.1 • geodesicLine (hyperbolicAxis ha_hyp) t) / 2) < Real.sinh thinRad :=
        Real.sinh_lt_sinh.mpr (by linarith)
      have h3 : Real.cosh (dist (geodesicLine (hyperbolicAxis ha_hyp) t)
          (geodesicLine (hyperbolicAxis hhh₀) s)) ≤
          Real.sinh thinRad / Real.sinh (systole X / 2) :=
        (le_div_iff₀ hs_sys).mpr (by linarith)
      linarith
    have hge1 : 1 ≤ Real.sinh thinRad / Real.sinh (systole X / 2) + 1 := by
      have : 0 ≤ Real.sinh thinRad / Real.sinh (systole X / 2) :=
        div_nonneg (Real.sinh_nonneg_iff.mpr thinRad_pos.le) hs_sys.le
      linarith
    have hch_le' : Real.cosh (dist (geodesicLine (hyperbolicAxis ha_hyp) t)
        (geodesicLine (hyperbolicAxis hhh₀) s)) ≤ Real.cosh M := by
      rw [Real.cosh_arcosh hge1]
      exact hch_le
    have habs := Real.cosh_le_cosh.mp hch_le'
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg hge1)] at habs
  have hax_eq : pslAxis a.1 = pslAxis h₀.1 := by
    rw [pslAxis_eq_range_hyperbolicAxis ha_hyp, pslAxis_eq_range_hyperbolicAxis hhh₀]
    exact range_geodesicLine_eq_of_bounded_dist hbdd
  obtain ⟨p₀, k₀, hk₀, hp₀⟩ := exists_primitive_pow_eq X hh₀_ne
  have hp₀_ax : pslAxis p₀.1.1 = pslAxis a.1 := by
    have hval : h₀.1 = p₀.1.1 ^ k₀ := by simpa using congrArg Subtype.val hp₀
    have hax_pow : pslAxis h₀.1 = pslAxis p₀.1.1 := by
      rw [hval, pslAxis_pow_of_ne_one X p₀.2.1 (by omega : k₀ ≠ 0)]
    exact hax_pow.symm.trans hax_eq.symm
  have hlen_eq : pslTranslationLength p₀.1.1 = pslTranslationLength a.1 := by
    obtain ⟨σ₁, s₁, hs₁, hEq₁⟩ :=
      exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) ha.1
    obtain ⟨σ₂, s₂, hs₂, hEq₂⟩ :=
      exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) p₀.2.1
    have him : QuotientSurface.mk (moduliGroup X) '' pslAxis a.1 =
        QuotientSurface.mk (moduliGroup X) '' pslAxis p₀.1.1 := by rw [hp₀_ax]
    obtain ⟨δ', hconj | hconj⟩ :=
      (moduliIsClosed X).conj_or_conj_inv_of_quotient_pslAxis_eq
        ha.1 ha.2 p₀.2.1 p₀.2.2 hs₁ hs₂ hEq₁ hEq₂ him
    · have hv : p₀.1.1 = δ'.1 * a.1 * δ'.1⁻¹ := by simpa using congrArg Subtype.val hconj
      rw [hv, pslTranslationLength_conj]
    · have hv : p₀.1.1 = δ'.1 * a.1⁻¹ * δ'.1⁻¹ := by simpa using congrArg Subtype.val hconj
      rw [hv, pslTranslationLength_conj, pslTranslationLength_inv]
  have hlen_h₀ : pslTranslationLength a.1 ≤ pslTranslationLength h₀.1 := by
    have hval : h₀.1 = p₀.1.1 ^ k₀ := by simpa using congrArg Subtype.val hp₀
    rw [hval, pslTranslationLength_pow_of_ne_one X p₀.2.1 k₀, hlen_eq]
    have ha_pos : 0 < pslTranslationLength a.1 :=
      (systole_pos X).trans_le (systole_le_pslTranslationLength X ha.1)
    exact le_mul_of_one_le_left ha_pos.le (Nat.one_le_cast.mpr hk₀)
  have hlt_h₀ : pslTranslationLength h₀.1 < 2 * thinRad := by
    rw [dist_comm] at hh₀_lt
    exact (pslTranslationLength_le_dist h₀.1 _).trans_lt hh₀_lt
  linarith [thinRad_lt_arsinh_one]

private lemma measurableSet_ball_quotientSurface {g : ℕ} (X : ModuliSpace g)
    (p : QuotientSurface (moduliGroup X)) (r : ℝ) :
    MeasurableSet (Metric.ball p r) := by
  obtain ⟨z₀, rfl⟩ := Quotient.mk_surjective (s := orbitRel (moduliGroup X) ℍ) p
  let Γ := moduliGroup X
  have hball_eq : QuotientSurface.mk Γ '' Metric.ball z₀ r =
      Metric.ball (QuotientSurface.mk Γ z₀) r :=
    PaperLib.MulAction.image_quotientMk_ball (G := Γ) z₀ r
  have hpre : QuotientSurface.mk Γ ⁻¹' Metric.ball (QuotientSurface.mk Γ z₀) r =
      ⋃ γ : Γ, γ • Metric.ball z₀ r := by
    rw [← hball_eq]
    ext w; simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun ⟨γ, hw⟩ ↦ ?_⟩
    · obtain ⟨γ, rfl⟩ := Quotient.exact heq.symm
      exact ⟨γ, smul_mem_smul_set hu⟩
    · obtain ⟨u, hu, rfl⟩ := mem_smul_set.mp hw
      exact ⟨u, hu, Quotient.sound ⟨γ⁻¹, by simp⟩⟩
  change MeasurableSet (QuotientSurface.mk Γ ⁻¹' Metric.ball (QuotientSurface.mk Γ z₀) r)
  rw [hpre]
  refine MeasurableSet.iUnion fun γ ↦ ?_
  have hs : γ • Metric.ball z₀ r = (γ⁻¹ • ·) ⁻¹' Metric.ball z₀ r := by ext w; simp
  rw [hs]
  exact measurableSet_ball.preimage (continuous_const_smul γ.1⁻¹).measurable

/-- Local Dirichlet-domain pushforward area measure on `QuotientSurface (moduliGroup X)`. -/
private noncomputable def dirichletArea {g : ℕ} (X : ModuliSpace g) :
    Measure (QuotientSurface (moduliGroup X)) :=
  Measure.map (QuotientSurface.mk (moduliGroup X))
    (volume.restrict (dirichletDomain (moduliGroup X) UpperHalfPlane.I))

/-- Measure of an embedded metric ball around a point `z₀ ∈ ℍ` whose local injectivity radius is at
least `c₀` (i.e. `2 * c₀ ≤ dist z₀ (γ • z₀)` for all `γ ≠ 1`). -/
private lemma dirichletArea_ball_eq_of_local_injRad {g : ℕ} (X : ModuliSpace g)
    (z₀ : ℍ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hinj : ∀ γ : moduliGroup X, γ ≠ 1 → 2 * c₀ ≤ dist z₀ (γ.1 • z₀)) :
    dirichletArea X (Metric.ball (QuotientSurface.mk (moduliGroup X) z₀) c₀) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh c₀ - 1)) := by
  let Γ := moduliGroup X
  have hΓ := moduliIsClosed X
  have hmeas : Measurable (QuotientSurface.mk Γ) := fun _ hs ↦ hs
  have hball_eq : QuotientSurface.mk Γ '' Metric.ball z₀ c₀ =
      Metric.ball (QuotientSurface.mk Γ z₀) c₀ :=
    PaperLib.MulAction.image_quotientMk_ball (G := Γ) z₀ c₀
  have hfree : UpperHalfPlane.I ∈ freeLocus Γ ℍ :=
    (mem_freeLocus Γ ℍ (x := UpperHalfPlane.I)).mpr
      ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) UpperHalfPlane.I)
  have hF := Subgroup.isFundamentalDomain_dirichletDomain Γ hfree
  have hpre : QuotientSurface.mk Γ ⁻¹' Metric.ball (QuotientSurface.mk Γ z₀) c₀ =
      ⋃ γ : Γ, γ • Metric.ball z₀ c₀ := by
    rw [← hball_eq]
    ext w; simp only [mem_preimage, mem_image, mem_iUnion]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun ⟨γ, hw⟩ ↦ ?_⟩
    · obtain ⟨γ, rfl⟩ := Quotient.exact heq.symm
      exact ⟨γ, smul_mem_smul_set hu⟩
    · obtain ⟨u, hu, rfl⟩ := mem_smul_set.mp hw
      exact ⟨u, hu, Quotient.sound ⟨γ⁻¹, by simp⟩⟩
  have hball_meas : MeasurableSet (Metric.ball (QuotientSurface.mk Γ z₀) c₀) :=
    measurableSet_ball_quotientSurface X _ c₀
  have hdisj : Pairwise fun γ₁ γ₂ : Γ ↦
      Disjoint (γ₁ • Metric.ball z₀ c₀ ∩ dirichletDomain Γ UpperHalfPlane.I)
        (γ₂ • Metric.ball z₀ c₀ ∩ dirichletDomain Γ UpperHalfPlane.I) := by
    intro γ₁ γ₂ hne
    refine disjoint_left.mpr fun w ⟨hw₁, _⟩ ⟨hw₂, _⟩ ↦ ?_
    obtain ⟨u₁, hu₁, rfl⟩ := mem_smul_set.mp hw₁
    obtain ⟨u₂, hu₂, heq⟩ := mem_smul_set.mp hw₂
    have heq' : γ₂.1 • u₂ = γ₁.1 • u₁ := heq
    have hγ_ne : γ₂⁻¹ * γ₁ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1).symm
    have hdist_ge := hinj (γ₂⁻¹ * γ₁) hγ_ne
    have h1 : dist (γ₁.1 • u₁) (γ₁.1 • z₀) < c₀ := by
      rw [dist_smul]; exact mem_ball.mp hu₁
    have h2 : dist (γ₂.1 • u₂) (γ₂.1 • z₀) < c₀ := by
      rw [dist_smul]; exact mem_ball.mp hu₂
    have h3 : dist (γ₂.1 • z₀) (γ₁.1 • z₀) = dist z₀ ((γ₂⁻¹ * γ₁).1 • z₀) := by
      rw [← dist_smul γ₂.1⁻¹, inv_smul_smul]; simp [mul_smul]
    rw [heq'] at h2
    have htri := dist_triangle (γ₂.1 • z₀) (γ₁.1 • u₁) (γ₁.1 • z₀)
    rw [dist_comm (γ₂.1 • z₀) (γ₁.1 • u₁)] at htri
    linarith
  have hsmul_meas (γ : Γ) :
      MeasurableSet (γ • Metric.ball z₀ c₀ ∩ dirichletDomain Γ UpperHalfPlane.I) := by
    have hs : γ • Metric.ball z₀ c₀ = (γ⁻¹ • ·) ⁻¹' Metric.ball z₀ c₀ := by ext w; simp
    rw [hs]
    exact (measurableSet_ball.preimage (continuous_const_smul γ.1⁻¹).measurable).inter
      (TauCeti.isClosed_dirichletDomain Γ UpperHalfPlane.I).measurableSet
  rw [dirichletArea, Measure.map_apply hmeas hball_meas,
    Measure.restrict_apply (hmeas hball_meas), hpre, iUnion_inter,
    measure_iUnion hdisj hsmul_meas,
    ← hF.measure_eq_tsum (Metric.ball z₀ c₀), UpperHalfPlane.volume_ball_eq z₀ hc₀]

/-- Hyperbolic ball-packing bound on the cardinality of `{γ ∈ Γ \ {1} | dist z₀ (γ • z₀) ≤ R}`
around a `thinRad`-thick point `z₀ ∈ ℍ`. -/
private lemma ncard_orbit_le_ball_packing {g : ℕ} (X : ModuliSpace g)
    (z₀ : ℍ) (hzk : ∀ h : moduliGroup X, h ≠ 1 → 2 * thinRad ≤ dist z₀ (h.1 • z₀))
    {R : ℝ} (hR : 0 < R) :
    let S : Set (moduliGroup X) := {γ | γ ≠ 1 ∧ dist z₀ (γ.1 • z₀) ≤ R}
    S.Finite ∧
      (S.ncard : ℝ) ≤ Real.exp (R + thinRad) / (2 * (Real.cosh thinRad - 1)) := by
  intro S
  have hdisj : S.PairwiseDisjoint (fun γ ↦ Metric.ball (γ.1 • z₀) thinRad) := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have hγ_ne : γ₁⁻¹ * γ₂ ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
    have hge := hzk (γ₁⁻¹ * γ₂) hγ_ne
    have h3 : dist (γ₁.1 • z₀) (γ₂.1 • z₀) = dist z₀ ((γ₁⁻¹ * γ₂).1 • z₀) := by
      rw [← dist_smul γ₁.1⁻¹, inv_smul_smul]; simp [mul_smul]
    have htri := dist_triangle (γ₁.1 • z₀) w (γ₂.1 • z₀)
    rw [dist_comm (γ₁.1 • z₀) w] at htri
    linarith [mem_ball.mp hw₁, mem_ball.mp hw₂]
  have hsub : ∀ γ ∈ S, Metric.ball (γ.1 • z₀) thinRad ⊆ Metric.ball z₀ (R + thinRad) := by
    intro γ hγ w hw
    rw [mem_ball] at hw ⊢
    have htri := dist_triangle w (γ.1 • z₀) z₀
    rw [dist_comm (γ.1 • z₀) z₀] at htri
    linarith [hγ.2]
  have hvol_big : (volume : Measure ℍ) (Metric.ball z₀ (R + thinRad)) =
      ENNReal.ofReal (2 * Real.pi * (Real.cosh (R + thinRad) - 1)) :=
    UpperHalfPlane.volume_ball_eq z₀ (by linarith [thinRad_pos])
  have hcard_fin : ∀ F : Finset (moduliGroup X), (F : Set (moduliGroup X)) ⊆ S →
      (F.card : ℝ) * (2 * Real.pi * (Real.cosh thinRad - 1)) ≤
        2 * Real.pi * (Real.cosh (R + thinRad) - 1) := by
    intro F hF
    have hsum_le : (∑ γ ∈ F, (volume : Measure ℍ) (Metric.ball (γ.1 • z₀) thinRad)) ≤
        (volume : Measure ℍ) (Metric.ball z₀ (R + thinRad)) := by
      rw [← measure_biUnion_finset (hdisj.subset hF) (fun _ _ ↦ measurableSet_ball)]
      exact measure_mono (Set.iUnion₂_subset fun γ hγ ↦ hsub γ (hF hγ))
    have hsum_eq : (∑ γ ∈ F, (volume : Measure ℍ) (Metric.ball (γ.1 • z₀) thinRad)) =
        ENNReal.ofReal ((F.card : ℝ) * (2 * Real.pi * (Real.cosh thinRad - 1))) := by
      have hterm : ∀ γ ∈ F, (volume : Measure ℍ) (Metric.ball (γ.1 • z₀) thinRad) =
          ENNReal.ofReal (2 * Real.pi * (Real.cosh thinRad - 1)) := fun γ _ ↦
        UpperHalfPlane.volume_ball_eq (γ.1 • z₀) thinRad_pos.le
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hsum_eq, hvol_big] at hsum_le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_le_cosh _)))).mp hsum_le
  have hfin : S.Finite := by
    by_contra hinf
    have hinf' : S.Infinite := hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((Real.cosh (R + thinRad) - 1) / (Real.cosh thinRad - 1))
    obtain ⟨F, hF_sub, hF_card⟩ := hinf'.exists_subset_card_eq N
    have hle := hcard_fin F hF_sub
    rw [hF_card] at hle
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcr : 0 < Real.cosh thinRad - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr thinRad_pos.ne')
    have hle' : (N : ℝ) ≤ (Real.cosh (R + thinRad) - 1) / (Real.cosh thinRad - 1) :=
      (le_div_iff₀ hcr).mpr (by nlinarith)
    linarith
  refine ⟨hfin, ?_⟩
  have hle := hcard_fin hfin.toFinset (by simp)
  rw [Set.ncard_eq_toFinset_card S hfin]
  have hcr : 0 < Real.cosh thinRad - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr thinRad_pos.ne')
  have hcosh_le : Real.cosh (R + thinRad) - 1 ≤ Real.exp (R + thinRad) / 2 := by
    rw [Real.cosh_eq]
    have hexp_le : Real.exp (-(R + thinRad)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [thinRad_pos])
    linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- Maximal `1`-separated net inside the `thinRad`-thick part of `QuotientSurface (moduliGroup X)`:
cardinality is bounded by `2 * (g - 1) / (cosh (1 / 2) - 1)` and `1`-balls cover the thick part. -/
private lemma exists_thick_net {g : ℕ} (X : ModuliSpace g) :
    let Thick : Set (QuotientSurface (moduliGroup X)) :=
      {q | ∀ z : ℍ, QuotientSurface.mk (moduliGroup X) z = q →
        ∀ h : moduliGroup X, h ≠ 1 → 2 * thinRad ≤ dist z (h.1 • z)}
    ∃ F : Finset (QuotientSurface (moduliGroup X)),
      (∀ p ∈ F, p ∈ Thick) ∧
      (∀ q ∈ Thick, ∃ p ∈ F, dist q p < 1) ∧
      (F.card : ℝ) ≤ 2 * ((g : ℝ) - 1) / (Real.cosh (1 / 2) - 1) := by
  intro Thick
  have hcard_sep : ∀ F : Finset (QuotientSurface (moduliGroup X)),
      (∀ p ∈ F, p ∈ Thick) →
      (F : Set (QuotientSurface (moduliGroup X))).Pairwise (fun p₁ p₂ ↦ 1 ≤ dist p₁ p₂) →
      (F.card : ℝ) ≤ 2 * ((g : ℝ) - 1) / (Real.cosh (1 / 2) - 1) := by
    intro F hF_th hF_sep
    have hdisj : (F : Set (QuotientSurface (moduliGroup X))).PairwiseDisjoint
        (fun p ↦ Metric.ball p (1 / 2)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      have h1 := hF_sep hp₁ hp₂ hne
      have htri := dist_triangle p₁ w p₂
      rw [dist_comm p₁ w] at htri
      linarith [mem_ball.mp hw₁, mem_ball.mp hw₂]
    have hsum_le : (∑ p ∈ F, dirichletArea X (Metric.ball p (1 / 2))) ≤
        dirichletArea X Set.univ := by
      rw [← measure_biUnion_finset hdisj
        (fun p _ ↦ measurableSet_ball_quotientSurface X p (1 / 2))]
      exact measure_mono (Set.subset_univ _)
    have hterm : ∀ p ∈ F, dirichletArea X (Metric.ball p (1 / 2)) =
        ENNReal.ofReal (2 * Real.pi * (Real.cosh (1 / 2) - 1)) := by
      intro p hp
      obtain ⟨z₀, hz₀⟩ := Quotient.mk_surjective (s := orbitRel (moduliGroup X) ℍ) p
      have hp_eq : p = QuotientSurface.mk (moduliGroup X) z₀ := hz₀.symm
      rw [hp_eq]
      exact dirichletArea_ball_eq_of_local_injRad X z₀ (by norm_num) fun γ hγ ↦
        (by linarith [half_le_thinRad] : 2 * (1 / 2 : ℝ) ≤ 2 * thinRad).trans
          (hF_th p hp z₀ hz₀ γ hγ)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      show dirichletArea X Set.univ = quotientSurfaceMeasure X Set.univ from rfl,
      quotientSurfaceMeasure_univ_eq] at hsum_le
    have hg : (2 : ℝ) ≤ g := by exact_mod_cast nonempty_moduliSpace_iff.mp ⟨X⟩
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by nlinarith [Real.pi_pos])).mp hsum_le
    have hch : 0 < Real.cosh (1 / 2) - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr (by norm_num))
    rw [le_div_iff₀ hch]
    nlinarith [Real.pi_pos]
  let Valid : Set (Finset (QuotientSurface (moduliGroup X))) :=
    {F | (∀ p ∈ F, p ∈ Thick) ∧
      (F : Set (QuotientSurface (moduliGroup X))).Pairwise (fun p₁ p₂ ↦ 1 ≤ dist p₁ p₂)}
  let N₀ : ℕ := Nat.ceil (2 * ((g : ℝ) - 1) / (Real.cosh (1 / 2) - 1))
  have hcards_fin : (Finset.card '' Valid).Finite := by
    refine (Set.finite_Iic N₀).subset ?_
    rintro _ ⟨F, hF, rfl⟩
    exact Nat.cast_le.mp ((hcard_sep F hF.1 hF.2).trans (Nat.le_ceil _))
  have hcards_ne : (Finset.card '' Valid).Nonempty :=
    ⟨0, ∅, ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩, rfl⟩
  obtain ⟨m_max, hm_mem_fin, hm_ge_fin⟩ :=
    hcards_fin.toFinset.exists_max_image id (by simpa [Set.Finite.mem_toFinset] using hcards_ne)
  obtain ⟨F, hF_val, hF_card_eq⟩ := (Set.Finite.mem_toFinset hcards_fin).mp hm_mem_fin
  have hF_max : ∀ F' ∈ Valid, F'.card ≤ F.card := fun F' hF' ↦ by
    rw [hF_card_eq]
    exact hm_ge_fin F'.card ((Set.Finite.mem_toFinset hcards_fin).mpr ⟨F', hF', rfl⟩)
  refine ⟨F, hF_val.1, fun q hq ↦ ?_, hcard_sep F hF_val.1 hF_val.2⟩
  by_contra hfar
  push Not at hfar
  have hq_not : q ∉ F := fun hmem ↦ by linarith [hfar q hmem, dist_self q]
  let _ : DecidableEq (QuotientSurface (moduliGroup X)) := Classical.decEq _
  let F' : Finset (QuotientSurface (moduliGroup X)) := insert q F
  have hF'_val : F' ∈ Valid := by
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp hp with rfl | hpF
      · exact hq
      · exact hF_val.1 p hpF
    · rw [Finset.mem_coe, Finset.mem_insert] at hp₁ hp₂
      rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
      · exact (hne rfl).elim
      · exact hfar p₂ hp₂
      · rw [dist_comm]; exact hfar p₁ hp₁
      · exact hF_val.2 hp₁ hp₂ hne
  have hle := hF_max F' hF'_val
  have hcard' : F'.card = F.card + 1 := Finset.card_insert_of_notMem hq_not
  omega

/-- Every nontrivial element `γ ∈ moduliGroup X` uniquely determines an `UnorientedClosedGeodesic X`
(with `γ` and `γ⁻¹` mapping to the same unoriented closed geodesic). -/
private lemma unorientedClosedGeodesic_of_ne_one {g : ℕ} (X : ModuliSpace g)
    {γ : moduliGroup X} (hγ : γ ≠ 1) :
    ∃! c : UnorientedClosedGeodesic X,
      ∃ (p : {u : moduliGroup X // IsPrimitiveIn u}),
        Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ p) = c.primitive ∧
        γ = p.1 ^ c.multiplicity := by
  obtain ⟨p, k, hk, hpk⟩ := exists_primitive_pow_eq X hγ
  refine ⟨⟨Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ p), k, hk⟩,
    ⟨p, rfl, hpk⟩, ?_⟩
  rintro ⟨prim', k', hk'⟩ ⟨p', hprim', hpk'⟩
  have hax_eq : pslAxis p.1.1 = pslAxis p'.1.1 := by
    have h1 : pslAxis γ.1 = pslAxis p.1.1 := by
      rw [show γ.1 = p.1.1 ^ k by simpa using congrArg Subtype.val hpk,
        pslAxis_pow_of_ne_one X p.2.1 (by omega)]
    have h2 : pslAxis γ.1 = pslAxis p'.1.1 := by
      rw [show γ.1 = p'.1.1 ^ k' by simpa using congrArg Subtype.val hpk',
        pslAxis_pow_of_ne_one X p'.2.1 (by omega)]
    exact h1.symm.trans h2
  obtain ⟨σ₁, s₁, hs₁, hEq₁⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) p.2.1
  obtain ⟨σ₂, s₂, hs₂, hEq₂⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) p'.2.1
  have him : QuotientSurface.mk (moduliGroup X) '' pslAxis p.1.1 =
      QuotientSurface.mk (moduliGroup X) '' pslAxis p'.1.1 := by rw [hax_eq]
  obtain ⟨δ', hconj | hconj⟩ :=
    (moduliIsClosed X).conj_or_conj_inv_of_quotient_pslAxis_eq
      p.2.1 p.2.2 p'.2.1 p'.2.2 hs₁ hs₂ hEq₁ hEq₂ him
  · have hprim_eq : prim' = Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ p) :=
      hprim'.symm.trans (congrArg (Quotient.mk (unorientedPrimitiveSetoid X))
        (Quotient.sound (s := Setoid.comap Subtype.val (conjSetoid (moduliGroup X)))
          ⟨δ', hconj⟩).symm)
    have hlen_p : pslTranslationLength p'.1.1 = pslTranslationLength p.1.1 := by
      rw [show p'.1.1 = δ'.1 * p.1.1 * δ'.1⁻¹ by simpa using congrArg Subtype.val hconj,
        pslTranslationLength_conj]
    have hlen_γ1 : pslTranslationLength γ.1 = (k : ℝ) * pslTranslationLength p.1.1 := by
      rw [show γ.1 = p.1.1 ^ k by simpa using congrArg Subtype.val hpk,
        pslTranslationLength_pow_of_ne_one X p.2.1 k]
    have hlen_γ2 : pslTranslationLength γ.1 = (k' : ℝ) * pslTranslationLength p'.1.1 := by
      rw [show γ.1 = p'.1.1 ^ k' by simpa using congrArg Subtype.val hpk',
        pslTranslationLength_pow_of_ne_one X p'.2.1 k']
    have hk_eq : k' = k := by
      have hp_pos : 0 < pslTranslationLength p.1.1 :=
        (systole_pos X).trans_le (systole_le_pslTranslationLength X p.2.1)
      rw [hlen_p] at hlen_γ2
      have : (k' : ℝ) = (k : ℝ) := mul_right_cancel₀ hp_pos.ne' (hlen_γ2.symm.trans hlen_γ1)
      exact_mod_cast this
    cases hprim_eq; cases hk_eq; rfl
  · have hinv_prim : IsPrimitiveIn p.1⁻¹ :=
      ⟨inv_ne_one.mpr p.2.1, fun d m hm heq ↦
        p.2.2 d⁻¹ m hm (by rw [inv_pow, ← inv_inv p.1, heq])⟩
    have hprim_eq : prim' = Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ p) := by
      refine hprim'.symm.trans ?_
      have hrev : Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) p' =
          PrimitiveGeodesic.rev
            (Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) p) := by
        rw [PrimitiveGeodesic.rev_mk p hinv_prim]
        exact Quotient.sound (s := Setoid.comap Subtype.val (conjSetoid (moduliGroup X)))
          ⟨δ'⁻¹, by rw [hconj]; group⟩
      exact Quotient.sound (s := unorientedPrimitiveSetoid X) (Or.inr hrev)
    have hlen_p : pslTranslationLength p'.1.1 = pslTranslationLength p.1.1 := by
      rw [show p'.1.1 = δ'.1 * p.1.1⁻¹ * δ'.1⁻¹ by simpa using congrArg Subtype.val hconj,
        pslTranslationLength_conj, pslTranslationLength_inv]
    have hlen_γ1 : pslTranslationLength γ.1 = (k : ℝ) * pslTranslationLength p.1.1 := by
      rw [show γ.1 = p.1.1 ^ k by simpa using congrArg Subtype.val hpk,
        pslTranslationLength_pow_of_ne_one X p.2.1 k]
    have hlen_γ2 : pslTranslationLength γ.1 = (k' : ℝ) * pslTranslationLength p'.1.1 := by
      rw [show γ.1 = p'.1.1 ^ k' by simpa using congrArg Subtype.val hpk',
        pslTranslationLength_pow_of_ne_one X p'.2.1 k']
    have hk_eq : k' = k := by
      have hp_pos : 0 < pslTranslationLength p.1.1 :=
        (systole_pos X).trans_le (systole_le_pslTranslationLength X p.2.1)
      rw [hlen_p] at hlen_γ2
      have : (k' : ℝ) = (k : ℝ) := mul_right_cancel₀ hp_pos.ne' (hlen_γ2.symm.trans hlen_γ1)
      exact_mod_cast this
    cases hprim_eq; cases hk_eq; rfl

private lemma packing_constant_le_exp_six :
    Real.exp (2 + thinRad) / (2 * (Real.cosh (1 / 2) - 1) * (Real.cosh thinRad - 1)) ≤
      Real.exp 6 := by
  have hch_half : (1 / 8 : ℝ) ≤ Real.cosh (1 / 2) - 1 := by
    have he4 : (41 / 32 : ℝ) ≤ Real.exp (1 / 4) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hne4 : Real.exp (-(1 / 4)) ≤ 32 / 41 := by
      have hmul : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-(1 / 4))]
    have hdiff : (1 / 2 : ℝ) ≤ Real.exp (1 / 4) - Real.exp (-(1 / 4)) := by linarith
    have hsq : (1 / 4 : ℝ) ≤ (Real.exp (1 / 4) - Real.exp (-(1 / 4))) ^ 2 := by nlinarith
    have hid : (Real.exp (1 / 4) - Real.exp (-(1 / 4))) ^ 2 = 2 * (Real.cosh (1 / 2) - 1) := by
      rw [Real.cosh_eq]
      have hmul : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h1' : Real.exp (1 / 4) ^ 2 = Real.exp (1 / 2) := by
        rw [sq, ← Real.exp_add]; norm_num
      have h2' : Real.exp (-(1 / 4)) ^ 2 = Real.exp (-(1 / 2)) := by
        rw [sq, ← Real.exp_add]; norm_num
      linear_combination h1' + h2' - 2 * hmul
    linarith
  have hch_thin : (11 / 50 : ℝ) ≤ Real.cosh thinRad - 1 := by
    rw [cosh_thinRad]
    have hsq : (61 / 50 : ℝ) ^ 2 ≤ Real.sqrt (3 / 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
    nlinarith [Real.sqrt_nonneg (3 / 2)]
  have hden : (11 / 200 : ℝ) ≤ 2 * (Real.cosh (1 / 2) - 1) * (Real.cosh thinRad - 1) := by
    nlinarith
  have hexp_gap : (200 / 11 : ℝ) ≤ Real.exp (6 - (2 + thinRad)) := by
    have ht : (329 / 100 : ℝ) ≤ 6 - (2 + thinRad) := by linarith [thinRad_lt_71_100]
    have h1 : (200 / 11 : ℝ) ≤ Real.exp (329 / 100) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 329 / 100) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    exact h1.trans (Real.exp_le_exp.mpr ht)
  rw [div_le_iff₀ (by linarith)]
  have hsplit : Real.exp 6 = Real.exp (2 + thinRad) * Real.exp (6 - (2 + thinRad)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hpos := Real.exp_pos (2 + thinRad)
  have hprod : 1 ≤ Real.exp (6 - (2 + thinRad)) *
      (2 * (Real.cosh (1 / 2) - 1) * (Real.cosh thinRad - 1)) := by nlinarith
  nlinarith

/-- **Buser's Non-Short Closed Geodesic Counting Bound** (Buser 1992, Lemma 6.6.4), proved under
standard Lean axioms via thin-part collar disjointness at radius `arsinh (1 / √2)` and thick-part
hyperbolic ball packing: for every `X : ModuliSpace g` and `0 < L`,
`(nonShortIterateCount X L : ℝ) ≤ ((g : ℝ) - 1) * Real.exp (L + 6)`. -/
theorem nonShortIterateCount_le_exp_add_six (g : ℕ) (X : ModuliSpace g) (L : ℝ) (hL : 0 < L) :
    (nonShortIterateCount X L : ℝ) ≤ ((g : ℝ) - 1) * Real.exp (L + 6) := by
  set Cset : Set (UnorientedClosedGeodesic X) :=
    {c | c.length ≤ L ∧ 2 * Real.arsinh 1 < unorientedPrimitiveLength c.primitive}
  have hCfin : Cset.Finite :=
    (finite_unorientedClosedGeodesic_length_le X L).subset fun _ hc ↦ hc.1
  obtain ⟨F, hF_th, hF_cov, hF_card⟩ := exists_thick_net X
  let lift : QuotientSurface (moduliGroup X) → ℍ := fun p ↦
    Classical.choose (Quotient.mk_surjective (s := orbitRel (moduliGroup X) ℍ) p)
  have hlift : ∀ p, QuotientSurface.mk (moduliGroup X) (lift p) = p := fun p ↦
    Classical.choose_spec (Quotient.mk_surjective (s := orbitRel (moduliGroup X) ℍ) p)
  have hrep_c : ∀ c ∈ Cset, ∃ p ∈ F, ∃ γ : moduliGroup X,
      γ ≠ 1 ∧ dist (lift p) (γ.1 • lift p) ≤ L + 2 ∧
      (∃ a : {u : moduliGroup X // IsPrimitiveIn u},
        Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ a) = c.primitive ∧
        γ = a.1 ^ c.multiplicity) := by
    intro c hc
    obtain ⟨prim, hprim⟩ := Quotient.exists_rep c.primitive
    obtain ⟨a, ha⟩ := Quotient.exists_rep prim
    have ha_prim : Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ a) = c.primitive := by
      rw [ha, hprim]
    have hlong : 2 * Real.arsinh 1 < pslTranslationLength a.1.1 := by
      have h := hc.2
      rw [← ha_prim] at h
      exact h
    obtain ⟨z, hz_ax, hz_thick⟩ := exists_thick_point_on_nonShort_axis X a.2 hlong
    have hq_thick : QuotientSurface.mk (moduliGroup X) z ∈
        {q | ∀ z' : ℍ, QuotientSurface.mk (moduliGroup X) z' = q →
          ∀ h : moduliGroup X, h ≠ 1 → 2 * thinRad ≤ dist z' (h.1 • z')} := by
      intro z' hz' h hh_ne
      obtain ⟨δ, rfl⟩ := Quotient.exact (s := orbitRel (moduliGroup X) ℍ) hz'
      have hconj_ne : δ⁻¹ * h * δ ≠ 1 := fun h1 ↦ hh_ne (by
        have := congrArg (fun u : moduliGroup X ↦ δ * u * δ⁻¹) h1
        simpa [mul_assoc] using this)
      have hdist_eq : dist (δ.1 • z) (h.1 • (δ.1 • z)) = dist z ((δ⁻¹ * h * δ).1 • z) := by
        rw [← dist_smul δ.1⁻¹, inv_smul_smul]; simp [mul_smul]
      dsimp only
      rw [Subgroup.smul_def, hdist_eq]
      exact hz_thick (δ⁻¹ * h * δ) hconj_ne
    obtain ⟨p, hpF, hp_dist⟩ := hF_cov _ hq_thick
    have hball : QuotientSurface.mk (moduliGroup X) z ∈
        QuotientSurface.mk (moduliGroup X) '' Metric.ball (lift p) 1 := by
      have hball_eq : QuotientSurface.mk (moduliGroup X) '' Metric.ball (lift p) 1 =
          Metric.ball (QuotientSurface.mk (moduliGroup X) (lift p)) 1 :=
        PaperLib.MulAction.image_quotientMk_ball (G := moduliGroup X) (lift p) 1
      rw [hball_eq, hlift p]
      exact hp_dist
    obtain ⟨z', hz'_ball, hz'_eq⟩ := hball
    obtain ⟨δ, hδ⟩ := Quotient.exact (s := orbitRel (moduliGroup X) ℍ) hz'_eq
    have hδ_eq : δ.1 • z = z' := hδ
    have ha'_prim : IsPrimitiveIn (δ * a.1 * δ⁻¹) :=
      ⟨fun h1 ↦ a.2.1 (by
          have := congrArg (fun u : moduliGroup X ↦ δ⁻¹ * u * δ) h1
          simpa [mul_assoc] using this),
        fun d m hm h ↦ a.2.2 (δ⁻¹ * d * δ) m hm (by
          have h1 := congrArg (fun u : moduliGroup X ↦ δ⁻¹ * u * δ) h
          rw [show δ⁻¹ * d * δ = δ⁻¹ * d * (δ⁻¹)⁻¹ by rw [inv_inv], conj_pow, inv_inv]
          simpa [mul_assoc] using h1)⟩
    let a' : {u : moduliGroup X // IsPrimitiveIn u} := ⟨δ * a.1 * δ⁻¹, ha'_prim⟩
    let γ : moduliGroup X := a'.1 ^ c.multiplicity
    have hγ_ne : γ ≠ 1 := by
      intro h1
      have hh := isHyperbolic_of_isClosedFuchsianGroup X a'.2.1
      have hpos : 0 < c.multiplicity := by have := c.one_le_multiplicity; omega
      exact not_isOfFinOrder_of_isHyperbolic hh
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨c.multiplicity, hpos,
          by simpa [γ] using congrArg Subtype.val h1⟩)
    have hz'_ax : z' ∈ pslAxis a'.1.1 := by
      have hval : a'.1.1 = δ.1 * a.1.1 * δ.1⁻¹ := rfl
      rw [hval, pslAxis_conj, ← hδ_eq]
      exact Set.smul_mem_smul_set hz_ax
    have hdist_z' : dist (γ.1 • z') z' = c.length := by
      have hpow : γ.1 = a'.1.1 ^ c.multiplicity := rfl
      have hlen_a' : pslTranslationLength a'.1.1 = unorientedPrimitiveLength c.primitive := by
        rw [← ha_prim]
        change pslTranslationLength (δ.1 * a.1.1 * δ.1⁻¹) = pslTranslationLength a.1.1
        rw [pslTranslationLength_conj]
      have hz'_axγ : z' ∈ pslAxis γ.1 := by
        rw [hpow, pslAxis_pow_of_ne_one X a'.2.1 (by have := c.one_le_multiplicity; omega)]
        exact hz'_ax
      change dist (γ.1 • z') z' = (c.multiplicity : ℝ) * unorientedPrimitiveLength c.primitive
      rw [hz'_axγ, hpow, pslTranslationLength_pow_of_ne_one X a'.2.1 c.multiplicity, hlen_a']
    have hdist_lp : dist (lift p) (γ.1 • lift p) ≤ L + 2 := by
      have h1 : dist (lift p) z' < 1 := by rw [dist_comm]; exact mem_ball.mp hz'_ball
      have h2 : dist (γ.1 • z') (γ.1 • lift p) < 1 := by
        rw [dist_smul, dist_comm]; exact h1
      have h3 : dist z' (γ.1 • z') ≤ L := by rw [dist_comm, hdist_z']; exact hc.1
      linarith [dist_triangle (lift p) z' (γ.1 • lift p),
        dist_triangle z' (γ.1 • z') (γ.1 • lift p)]
    refine ⟨p, hpF, γ, hγ_ne, hdist_lp, a', ?_, rfl⟩
    rw [← ha_prim]
    exact congrArg (Quotient.mk (unorientedPrimitiveSetoid X))
      (Quotient.sound (s := Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) ⟨δ, rfl⟩).symm
  let B : QuotientSurface (moduliGroup X) → Set (moduliGroup X) := fun p ↦
    {γ | γ ≠ 1 ∧ dist (lift p) (γ.1 • lift p) ≤ L + 2}
  have hB_pack : ∀ p ∈ F, (B p).Finite ∧
      ((B p).ncard : ℝ) ≤ Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1)) := fun p hp ↦
    ncard_orbit_le_ball_packing X (lift p) (hF_th p hp (lift p) (hlift p)) (by linarith)
  let Target := (p : {q // q ∈ F}) × {γ // γ ∈ B p.1}
  have hTarget_fin : Finite Target := by
    let _ : Finite {q // q ∈ F} := F.finite_toSet.to_subtype
    let _ : ∀ p : {q // q ∈ F}, Finite {γ // γ ∈ B p.1} := fun p ↦ (hB_pack p.1 p.2).1.to_subtype
    exact inferInstance
  let mapFn : {c // c ∈ Cset} × Bool → Target := fun ⟨⟨c, hc⟩, b⟩ ↦
    let p := Classical.choose (hrep_c c hc)
    let hp := (Classical.choose_spec (hrep_c c hc)).1
    let γ := Classical.choose (Classical.choose_spec (hrep_c c hc)).2
    let hγ := Classical.choose_spec (Classical.choose_spec (hrep_c c hc)).2
    if b then ⟨⟨p, hp⟩, ⟨γ, hγ.1, hγ.2.1⟩⟩
    else ⟨⟨p, hp⟩, ⟨γ⁻¹, inv_ne_one.mpr hγ.1, by
      have : dist (lift p) (γ⁻¹.1 • lift p) = dist (lift p) (γ.1 • lift p) := by
        rw [← dist_smul γ.1, ← mul_smul, show γ.1 * γ⁻¹.1 = 1 by simp, one_smul, dist_comm]
      rw [this]; exact hγ.2.1⟩⟩
  have hmap_inj : Injective mapFn := by
    rintro ⟨⟨c₁, hc₁⟩, b₁⟩ ⟨⟨c₂, hc₂⟩, b₂⟩ heq
    set γ₁ := Classical.choose (Classical.choose_spec (hrep_c c₁ hc₁)).2
    have hγ₁ := Classical.choose_spec (Classical.choose_spec (hrep_c c₁ hc₁)).2
    set γ₂ := Classical.choose (Classical.choose_spec (hrep_c c₂ hc₂)).2
    have hγ₂ := Classical.choose_spec (Classical.choose_spec (hrep_c c₂ hc₂)).2
    have hval : (if b₁ then γ₁ else γ₁⁻¹) = (if b₂ then γ₂ else γ₂⁻¹) := by
      have h1 : (mapFn (⟨c₁, hc₁⟩, b₁)).2.1 = (if b₁ then γ₁ else γ₁⁻¹) := by cases b₁ <;> rfl
      have h2 : (mapFn (⟨c₂, hc₂⟩, b₂)).2.1 = (if b₂ then γ₂ else γ₂⁻¹) := by cases b₂ <;> rfl
      rw [← h1, ← h2, heq]
    have hrep_signed : ∀ (c : UnorientedClosedGeodesic X) (γ : moduliGroup X) (b : Bool),
        (∃ a : {u : moduliGroup X // IsPrimitiveIn u},
          Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ a) = c.primitive ∧
          γ = a.1 ^ c.multiplicity) →
        ∃ a : {u : moduliGroup X // IsPrimitiveIn u},
          Quotient.mk (unorientedPrimitiveSetoid X) (Quotient.mk _ a) = c.primitive ∧
          (if b then γ else γ⁻¹) = a.1 ^ c.multiplicity := by
      intro c γ b ⟨a, ha_prim, ha_pow⟩
      cases b
      · have hinv_prim : IsPrimitiveIn a.1⁻¹ :=
          ⟨inv_ne_one.mpr a.2.1, fun d m hm h ↦
            a.2.2 d⁻¹ m hm (by rw [inv_pow, ← inv_inv a.1, h])⟩
        refine ⟨⟨a.1⁻¹, hinv_prim⟩, ?_, by simp [ha_pow, inv_pow]⟩
        rw [← ha_prim]
        have hrev : Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X)))
            ⟨a.1⁻¹, hinv_prim⟩ = PrimitiveGeodesic.rev
            (Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) a) := by
          rw [PrimitiveGeodesic.rev_mk a hinv_prim]
        exact Quotient.sound (s := unorientedPrimitiveSetoid X) (Or.inr hrev)
      · exact ⟨a, ha_prim, by simpa using ha_pow⟩
    have hγ_signed_ne : (if b₁ then γ₁ else γ₁⁻¹) ≠ 1 := by
      cases b₁
      · exact inv_ne_one.mpr hγ₁.1
      · exact hγ₁.1
    have huniq := unorientedClosedGeodesic_of_ne_one X hγ_signed_ne
    have hc1_eq : c₁ = huniq.choose :=
      huniq.choose_spec.2 c₁ (hrep_signed c₁ γ₁ b₁ hγ₁.2.2)
    have hc2_eq : c₂ = huniq.choose :=
      huniq.choose_spec.2 c₂ (hval ▸ hrep_signed c₂ γ₂ b₂ hγ₂.2.2)
    have hc_eq : c₁ = c₂ := hc1_eq.trans hc2_eq.symm
    subst hc_eq
    have hγ12 : γ₁ = γ₂ := rfl
    have hb_eq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hinv : γ₁⁻¹ = γ₁ := by
          simpa [hγ12] using hval
        have hsq : γ₁ ^ 2 = 1 := by
          calc γ₁ ^ 2 = γ₁ * γ₁ := sq γ₁
            _ = γ₁ * γ₁⁻¹ := by rw [hinv]
            _ = 1 := mul_inv_cancel γ₁
        have hh := isHyperbolic_of_isClosedFuchsianGroup X hγ₁.1
        exact not_isOfFinOrder_of_isHyperbolic hh (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos,
          by simpa [γ₁] using congrArg Subtype.val hsq⟩)
      · exfalso
        have hinv : γ₁ = γ₁⁻¹ := by
          simpa [hγ12] using hval
        have hsq : γ₁ ^ 2 = 1 := by
          calc γ₁ ^ 2 = γ₁ * γ₁ := sq γ₁
            _ = γ₁ * γ₁⁻¹ := by rw [← hinv]
            _ = 1 := mul_inv_cancel γ₁
        have hh := isHyperbolic_of_isClosedFuchsianGroup X hγ₁.1
        exact not_isOfFinOrder_of_isHyperbolic hh (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos,
          by simpa [γ₁] using congrArg Subtype.val hsq⟩)
      · rfl
    subst hb_eq; rfl
  have hcard_le : 2 * Cset.ncard ≤ ∑ p ∈ F, (B p).ncard := by
    let _ : Finite {c // c ∈ Cset} := hCfin.to_subtype
    have h1 := Nat.card_le_card_of_injective mapFn hmap_inj
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm,
      Nat.card_coe_set_eq] at h1
    have h2 : Nat.card Target = ∑ p ∈ F, (B p).ncard := by
      let _ : Fintype {q // q ∈ F} := Finset.fintypeCoeSort F
      let _ : ∀ p : {q // q ∈ F}, Fintype {γ // γ ∈ B p.1} := fun p ↦ (hB_pack p.1 p.2).1.fintype
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_attach F]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  have hsum_le : (∑ p ∈ F, ((B p).ncard : ℝ)) ≤
      (F.card : ℝ) * (Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1))) := by
    calc (∑ p ∈ F, ((B p).ncard : ℝ))
        ≤ ∑ _p ∈ F, (Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1))) :=
          Finset.sum_le_sum fun p hp ↦ (hB_pack p hp).2
      _ = (F.card : ℝ) * (Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hreal_le : 2 * (Cset.ncard : ℝ) ≤
      (F.card : ℝ) * (Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1))) := by
    have hcast : (2 * Cset.ncard : ℝ) ≤ (∑ p ∈ F, (B p).ncard : ℕ) := by exact_mod_cast hcard_le
    push_cast at hcast
    exact hcast.trans hsum_le
  have hcr_pos : 0 < Real.cosh thinRad - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr thinRad_pos.ne')
  have hch_pos : 0 < Real.cosh (1 / 2) - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr (by norm_num))
  have hg_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have hg : (2 : ℝ) ≤ g := by exact_mod_cast nonempty_moduliSpace_iff.mp ⟨X⟩
    linarith
  have hexp_split : Real.exp (L + 2 + thinRad) = Real.exp L * Real.exp (2 + thinRad) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp6 : Real.exp (L + 6) = Real.exp L * Real.exp 6 := by
    rw [← Real.exp_add]
  change (Cset.ncard : ℝ) ≤ ((g : ℝ) - 1) * Real.exp (L + 6)
  calc (Cset.ncard : ℝ)
      ≤ ((F.card : ℝ) * (Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1)))) / 2 := by
        linarith
    _ ≤ ((2 * ((g : ℝ) - 1) / (Real.cosh (1 / 2) - 1)) *
          (Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1)))) / 2 := by
        have hpos : 0 ≤ Real.exp (L + 2 + thinRad) / (2 * (Real.cosh thinRad - 1)) := by positivity
        linarith [mul_le_mul_of_nonneg_right hF_card hpos]
    _ = ((g : ℝ) - 1) * Real.exp L *
          (Real.exp (2 + thinRad) / (2 * (Real.cosh (1 / 2) - 1) * (Real.cosh thinRad - 1))) := by
        rw [hexp_split]; field_simp [hch_pos.ne', hcr_pos.ne']
    _ ≤ ((g : ℝ) - 1) * Real.exp L * Real.exp 6 := by
        exact mul_le_mul_of_nonneg_left packing_constant_le_exp_six (by positivity)
    _ = ((g : ℝ) - 1) * Real.exp (L + 6) := by rw [hexp6, mul_assoc]

end PaperLib.WeilPetersson
