module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CauchyFantappie
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Bochner–Martinelli Volume Potential $L^\infty$, Hölder, and Exhaustion Estimates

Under standard Lean axioms, analytic estimates for the canonical Bochner–Martinelli volume
operator
`henkinVolumeOp S Kvol F` on bounded measurable subsets `S ⊆ Ω ⊆ ℂ^{n+1}`:

* `Complex.norm_toLp_singleOrderEmb_bm`: Euclidean norm identification between the `Fin n` vector of
  `(0, 1)`-form components and `dolbeaultPointwiseNorm`.
* `Complex.integrableOn_bmKernel_norm`: `L¹`-integrability of `‖Kvol z ·‖` on bounded subsets of
  `ℂ^{n+1}`.
* `Complex.integral_bmKernel_le`: explicit uniform `L¹` bound for `∫ ζ in S, ‖Kvol z ζ‖` on
  `S ⊆ ball 0 R`.
* `Complex.norm_henkinVolumeOp_bm_sub_le`: uniform `α`-Hölder estimate (`0 < α < 1`) for the
  Bochner–Martinelli volume potential over any measurable `S ⊆ Ω ⊆ ball 0 R`, with constant
  independent of `S` and `f`.
* `Complex.tendsto_henkinVolumeOp_exhaustion`: pointwise convergence of `henkinVolumeOp (D k)` to
  `henkinVolumeOp Ω` along an increasing open exhaustion `D k ↑ Ω` via dominated convergence.
-/

@[expose] public section

open Bornology Filter Finset MeasureTheory Metric Set TauCeti
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Complex

section BochnerMartinelliHolder

/-- Euclidean norm of the `Fin n` coordinate vector of a `(0, 1)`-form equals
`dolbeaultPointwiseNorm`. -/
theorem norm_toLp_singleOrderEmb_bm {n : ℕ} (f : DolbeaultForm n 1)
    (ζ : EuclideanSpace ℂ (Fin n)) :
    ‖WithLp.toLp 2 (fun j : Fin n ↦ f (singleOrderEmb j) ζ)‖ = dolbeaultPointwiseNorm f ζ := by
  rw [EuclideanSpace.norm_eq, dolbeaultPointwiseNorm_def]
  congr 1
  let e : Fin n ≃ (Fin 1 ↪o Fin n) :=
    { toFun := singleOrderEmb
      invFun := fun I ↦ I 0
      left_inv := fun j ↦ rfl
      right_inv := fun I ↦ singleOrderEmb_apply_zero I }
  exact Fintype.sum_equiv e _ _ fun j ↦ rfl

private lemma norm_sum_ofLp_mul_le {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    ‖∑ j : Fin n, u.ofLp j * v.ofLp j‖ ≤ ‖u‖ * ‖v‖ := by
  let u' : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ conj (u.ofLp j)
  have hinner : inner ℂ u' v = ∑ j : Fin n, u.ofLp j * v.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [u', mul_comm]
  have hnorm : ‖u'‖ = ‖u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [u']
  rw [← hinner, ← hnorm]
  exact norm_inner_le_norm u' v

private lemma norm_bochnerMartinelliSupport_eq (n : ℕ) (ζ z : EuclideanSpace ℂ (Fin n)) :
    ‖bochnerMartinelliSupport ζ z‖ = ‖ζ - z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [bochnerMartinelliSupport_ofLp, RCLike.norm_conj, PiLp.sub_apply]

private lemma norm_bochnerMartinelliSupport_sub_eq (n : ℕ)
    (ζ x y : EuclideanSpace ℂ (Fin n)) :
    ‖bochnerMartinelliSupport ζ x - bochnerMartinelliSupport ζ y‖ = ‖x - y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (ζ.ofLp j - x.ofLp j) - (ζ.ofLp j - y.ofLp j) = -(x.ofLp j - y.ofLp j) := by ring
  rw [PiLp.sub_apply, bochnerMartinelliSupport_ofLp, bochnerMartinelliSupport_ofLp,
    ← map_sub, RCLike.norm_conj, PiLp.sub_apply, hsub, norm_neg]

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)),
    Complex.finrank_real_complex, finrank_euclideanSpace, Fintype.card_fin]

private lemma norm_bmKernel_eq {n : ℕ} {c : ℝ} (hc : 0 < c)
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    (z ζ : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖Kvol z ζ‖ = c * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) := by
  rw [hKvol, norm_smul, norm_neg, Complex.norm_real, norm_bochnerMartinelliSupport_eq,
    Real.norm_of_nonneg (div_nonneg hc.le (pow_nonneg (norm_nonneg _) _))]
  rcases eq_or_ne ζ z with rfl | hne
  · simp only [sub_self, norm_zero, zero_pow (by omega : 2 * (n + 1) ≠ 0), div_zero, zero_mul]
    have hexp : (1 - 2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      linarith
    rw [Real.zero_rpow hexp, mul_zero]
  · have hpos : 0 < ‖z - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    rw [norm_sub_rev ζ z, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    calc ‖z - ζ‖ / ‖z - ζ‖ ^ (2 * (n + 1)) =
        ‖z - ζ‖ ^ (1 : ℝ) / ‖z - ζ‖ ^ ((2 * (n + 1) : ℕ) : ℝ) := by
          rw [Real.rpow_one, Real.rpow_natCast]
      _ = ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_sub hpos]; congr 1; push_cast; ring

private lemma abs_pow_sub_pow_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (N : ℕ) :
    |u ^ N - v ^ N| ≤ |u - v| * (N : ℝ) * (max u v) ^ (N - 1) := by
  cases N with
  | zero => simp
  | succ k =>
    rw [← geom_sum₂_mul, abs_mul, Nat.succ_sub_one]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)
    rw [abs_of_nonneg hsum_nn]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        u ^ i * v ^ (k - i) ≤ (max u v) ^ k := fun i hi ↦ by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      calc u ^ i * v ^ (k - i) ≤ (max u v) ^ i * (max u v) ^ (k - i) :=
            mul_le_mul (pow_le_pow_left₀ hu (le_max_left u v) i)
              (pow_le_pow_left₀ hv (le_max_right u v) (k - i))
              (pow_nonneg hv _) (pow_nonneg (hu.trans (le_max_left u v)) _)
        _ = (max u v) ^ (i + (k - i)) := (pow_add _ _ _).symm
        _ = (max u v) ^ k := by rw [Nat.add_sub_of_le hik]
    have hsum_le : ∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k - i) ≤
        ((k + 1 : ℕ) : ℝ) * (max u v) ^ k := by
      calc ∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k - i) ≤
          ∑ _i ∈ Finset.range (k + 1), (max u v) ^ k := Finset.sum_le_sum hterm
        _ = ((k + 1 : ℕ) : ℝ) * (max u v) ^ k := by simp
    calc (∑ i ∈ Finset.range (k + 1), u ^ i * v ^ (k - i)) * |u - v| ≤
        (((k + 1 : ℕ) : ℝ) * (max u v) ^ k) * |u - v| :=
          mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
      _ = |u - v| * ((k + 1 : ℕ) : ℝ) * (max u v) ^ k := by ring

private lemma norm_bmKernel_sub_le {n : ℕ} {c α : ℝ} (hc : 0 < c) (hα_lt1 : α < 1)
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    {x y ζ : EuclideanSpace ℂ (Fin (n + 1))} (hxy : x ≠ y)
    (hgt : 2 * ‖x - y‖ < ‖ζ - x‖) :
    ‖Kvol x ζ - Kvol y ζ‖ ≤
      c * (1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) * ‖x - y‖ ^ α *
        ‖x - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ) - α) := by
  set N : ℕ := 2 * (n + 1)
  set d : ℝ := ‖x - y‖
  set a : ℝ := ‖ζ - x‖
  set b : ℝ := ‖ζ - y‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have ha_pos : 0 < a := by linarith
  have hba_le : |b - a| ≤ d := by
    have h1 := abs_norm_sub_norm_le (ζ - y) (ζ - x)
    have h2 : (ζ - y) - (ζ - x) = x - y := by abel
    simpa [a, b, d, h2] using h1
  have hb_ge : a / 2 ≤ b := by
    have : -(b - a) ≤ |b - a| := neg_le_abs _
    linarith
  have hb_le : b ≤ 2 * a := by
    have : b - a ≤ |b - a| := le_abs_self _
    linarith
  have hb_pos : 0 < b := by linarith
  have hmax_le : max b a ≤ 2 * a := max_le hb_le (by linarith)
  have hN_ge1 : 1 ≤ N := by omega
  have hsplit : Kvol x ζ - Kvol y ζ =
      (-((c / a ^ N : ℝ) : ℂ)) • (bochnerMartinelliSupport ζ x - bochnerMartinelliSupport ζ y) +
      (-((c / a ^ N - c / b ^ N : ℝ) : ℂ)) • bochnerMartinelliSupport ζ y := by
    rw [hKvol x ζ, hKvol y ζ, smul_sub]
    have hcoe : (-((c / a ^ N - c / b ^ N : ℝ) : ℂ)) =
        (-((c / a ^ N : ℝ) : ℂ)) - (-((c / b ^ N : ℝ) : ℂ)) := by push_cast; ring
    rw [hcoe, sub_smul]; abel
  have hterm1 : ‖(-((c / a ^ N : ℝ) : ℂ)) •
      (bochnerMartinelliSupport ζ x - bochnerMartinelliSupport ζ y)‖ = c * d / a ^ N := by
    rw [norm_smul, norm_neg, Complex.norm_real, norm_bochnerMartinelliSupport_sub_eq,
      Real.norm_of_nonneg (div_nonneg hc.le (pow_nonneg ha_pos.le N))]
    ring
  have hterm2 : ‖(-((c / a ^ N - c / b ^ N : ℝ) : ℂ)) • bochnerMartinelliSupport ζ y‖ ≤
      c * ((N : ℝ) * (4 : ℝ) ^ (N - 1)) * d / a ^ N := by
    rw [norm_smul, norm_neg, Complex.norm_real, norm_bochnerMartinelliSupport_eq]
    have hsub_eq : c / a ^ N - c / b ^ N = c * (b ^ N - a ^ N) / (a ^ N * b ^ N) := by
      field_simp [pow_ne_zero N ha_pos.ne', pow_ne_zero N hb_pos.ne']
    rw [hsub_eq, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hc,
      abs_of_pos (mul_pos (pow_pos ha_pos N) (pow_pos hb_pos N))]
    have hpow_b : b ^ N = b * b ^ (N - 1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' hN_ge1, pow_add, pow_one]
    have hcancel : c * |b ^ N - a ^ N| / (a ^ N * b ^ N) * b =
        c * |b ^ N - a ^ N| / (a ^ N * b ^ (N - 1)) := by
      rw [hpow_b]; field_simp [ha_pos.ne', hb_pos.ne']
    rw [hcancel]
    have hnum : |b ^ N - a ^ N| ≤ d * (N : ℝ) * (2 * a) ^ (N - 1) :=
      (abs_pow_sub_pow_le hb_pos.le ha_pos.le N).trans <|
        mul_le_mul (mul_le_mul_of_nonneg_right hba_le (Nat.cast_nonneg N))
          (pow_le_pow_left₀ (le_max_of_le_right ha_pos.le) hmax_le (N - 1))
          (pow_nonneg (le_max_of_le_right ha_pos.le) _) (by positivity)
    have hden : a ^ N * (a / 2) ^ (N - 1) ≤ a ^ N * b ^ (N - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb_ge (N - 1))
        (pow_nonneg ha_pos.le N)
    calc c * |b ^ N - a ^ N| / (a ^ N * b ^ (N - 1)) ≤
        c * (d * (N : ℝ) * (2 * a) ^ (N - 1)) / (a ^ N * (a / 2) ^ (N - 1)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hc.le)
            (mul_pos (pow_pos ha_pos N) (pow_pos (by positivity) (N - 1))) hden
      _ = c * ((N : ℝ) * (4 : ℝ) ^ (N - 1)) * d / a ^ N := by
          rw [mul_pow, div_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          field_simp [pow_ne_zero N ha_pos.ne', pow_ne_zero (N - 1) ha_pos.ne']
  have hsum : ‖Kvol x ζ - Kvol y ζ‖ ≤
      c * (1 + (N : ℝ) * (4 : ℝ) ^ (N - 1)) * (d / a) * a ^ (1 - (N : ℝ)) := by
    have htri : ‖Kvol x ζ - Kvol y ζ‖ ≤
        c * d / a ^ N + c * ((N : ℝ) * (4 : ℝ) ^ (N - 1)) * d / a ^ N := by
      rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hterm1.le hterm2)
    refine htri.trans_eq ?_
    have ha_pow : a ^ (1 - (N : ℝ)) = a / a ^ N := by
      rw [Real.rpow_sub ha_pos, Real.rpow_one, Real.rpow_natCast]
    rw [ha_pow]
    have hfactor : c * d / a ^ N + c * ((N : ℝ) * (4 : ℝ) ^ (N - 1)) * d / a ^ N =
        c * (1 + (N : ℝ) * (4 : ℝ) ^ (N - 1)) * (d / a ^ N) := by ring
    rw [hfactor]
    field_simp [ha_pos.ne', pow_ne_zero N ha_pos.ne']
  have hratio_le : d / a ≤ 1 := (div_le_one ha_pos).mpr (by linarith)
  have hratio_rpow : d / a ≤ (d / a) ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hd_pos ha_pos) hratio_le hα_lt1.le
  have hN_cast : (N : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by simp [N]
  have hpow_comb : (d ^ α / a ^ α) * a ^ (1 - (N : ℝ)) = d ^ α * a ^ (1 - (N : ℝ) - α) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg ha_pos.le, mul_assoc, ← Real.rpow_add ha_pos]
    congr 2; ring
  calc ‖Kvol x ζ - Kvol y ζ‖ ≤
      c * (1 + (N : ℝ) * (4 : ℝ) ^ (N - 1)) * (d / a) ^ α * a ^ (1 - (N : ℝ)) :=
        hsum.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio_rpow (by positivity))
          (Real.rpow_nonneg ha_pos.le _))
    _ = c * (1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) * ‖x - y‖ ^ α *
        ‖x - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ) - α) := by
        rw [Real.div_rpow hd_pos.le ha_pos.le, mul_assoc (c * _), hpow_comb, ← mul_assoc,
          hN_cast, norm_sub_rev x ζ]

private lemma measurable_bmKernel {n : ℕ} {c : ℝ}
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    Measurable (fun ζ ↦ Kvol z ζ) := by
  have heq : (fun ζ ↦ Kvol z ζ) =
      fun ζ ↦ (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z :=
    funext fun ζ ↦ hKvol z ζ
  rw [heq]
  let e : EuclideanSpace ℂ (Fin (n + 1)) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
    EuclideanSpace.equiv (Fin (n + 1)) ℂ
  have hsupp_eq : (fun ζ : EuclideanSpace ℂ (Fin (n + 1)) ↦ bochnerMartinelliSupport ζ z) =
      fun ζ ↦ e.symm (fun j ↦ conj ((ζ - z).ofLp j)) := by
    funext ζ; ext j; simp [e, bochnerMartinelliSupport_ofLp]
  have hsupp_cont : Continuous (fun ζ : EuclideanSpace ℂ (Fin (n + 1)) ↦
      bochnerMartinelliSupport ζ z) := by
    rw [hsupp_eq]
    refine e.symm.continuous.comp (continuous_pi fun j ↦ ?_)
    exact Complex.continuous_conj.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp (continuous_id.sub continuous_const))
  have hscal_meas : Measurable (fun ζ : EuclideanSpace ℂ (Fin (n + 1)) ↦
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.div ((continuous_id.sub continuous_const).norm.pow _).measurable)).neg
  exact hscal_meas.smul hsupp_cont.measurable

/-- The Bochner–Martinelli kernel norm `‖Kvol z ·‖` is `L¹`-integrable on every bounded subset of
`ℂ^{n+1}`. -/
theorem integrableOn_bmKernel_norm {n : ℕ} {c : ℝ} (hc : 0 < c)
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    {S : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hS_bdd : Bornology.IsBounded S)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    IntegrableOn (fun ζ ↦ ‖Kvol z ζ‖) S volume := by
  obtain ⟨R, hSR⟩ := hS_bdd.subset_ball z
  have hs : -(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) : ℝ) <
      1 - 2 * ((n + 1 : ℕ) : ℝ) := by
    rw [finrank_real_euclideanSpace_complex]; push_cast; linarith
  have hint := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) hs z (R := R)
  have heq : (fun ζ ↦ ‖Kvol z ζ‖) =
      fun ζ ↦ c * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) :=
    funext fun ζ ↦ norm_bmKernel_eq hc hKvol z ζ
  rw [heq]
  exact IntegrableOn.mono_set (hint.const_mul c) hSR

private lemma integrableOn_bmVolume_integrand {n : ℕ} {c : ℝ} (hc : 0 < c)
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    {Ω S : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hS_sub : S ⊆ Ω) (hS_meas : MeasurableSet S)
    {f : DolbeaultForm (n + 1) 1} (hf : IsClosedDolbeaultFormOnClosure Ω f)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    IntegrableOn (fun ζ ↦ ∑ j : Fin (n + 1),
      (WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)).ofLp j * (Kvol z ζ).ofLp j) S volume := by
  let F : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)
  let M : ℝ := dolbeaultSupNormOn (closure Ω) f
  let e : EuclideanSpace ℂ (Fin (n + 1)) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
    EuclideanSpace.equiv (Fin (n + 1)) ℂ
  have hF_cont : ContinuousOn F S := by
    have hFeq : F = fun ζ ↦ e.symm (fun j ↦ f (singleOrderEmb j) ζ) := rfl
    rw [hFeq]
    exact e.symm.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun j ↦ (hf.toDomain.1 (singleOrderEmb j)).continuousOn.mono hS_sub
  have hF_meas : AEStronglyMeasurable F (volume.restrict S) :=
    hF_cont.aestronglyMeasurable hS_meas
  have hK_meas : AEStronglyMeasurable (Kvol z) (volume.restrict S) :=
    (measurable_bmKernel hKvol z).aestronglyMeasurable
  have hsum_meas : AEStronglyMeasurable
      (fun ζ ↦ ∑ j : Fin (n + 1), (F ζ).ofLp j * (Kvol z ζ).ofLp j) (volume.restrict S) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable hF_meas).mul
      ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable hK_meas)
  have hker_int : IntegrableOn (fun ζ ↦ M * ‖Kvol z ζ‖) S volume :=
    (integrableOn_bmKernel_norm hc hKvol (hΩ_bdd.subset hS_sub) z).const_mul M
  refine hker_int.mono' hsum_meas ?_
  filter_upwards [ae_restrict_mem hS_meas] with ζ hζ
  have hF_le : ‖F ζ‖ ≤ M := by
    rw [norm_toLp_singleOrderEmb_bm]
    exact dolbeaultPointwiseNorm_le_dolbeaultSupNormOn (hf.bddAbove_closure hΩ_bdd)
      (subset_closure (hS_sub hζ))
  exact (norm_sum_ofLp_mul_le (F ζ) (Kvol z ζ)).trans
    (mul_le_mul_of_nonneg_right hF_le (norm_nonneg _))

/-- Uniform `L¹` bound for the Bochner–Martinelli kernel on any subset `S ⊆ ball 0 R`. -/
theorem integral_bmKernel_le {n : ℕ} {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    {S : Set (EuclideanSpace ℂ (Fin (n + 1)))}
    (hS_sub : S ⊆ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R)
    {z : EuclideanSpace ℂ (Fin (n + 1))} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R) :
    (∫ ζ in S, ‖Kvol z ζ‖) ≤
      c * (2 * ((n + 1 : ℕ) : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) * (2 * R)) := by
  have hS_ball : S ⊆ ball z (2 * R) := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖ζ‖ < R := mem_ball_zero_iff.mp (hS_sub hζ)
    have h2 : ‖z‖ < R := mem_ball_zero_iff.mp hz
    exact (norm_sub_le ζ z).trans_lt (by linarith)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) : ℝ) =
      2 * ((n + 1 : ℕ) : ℝ) := by
    rw [finrank_real_euclideanSpace_complex]; push_cast; ring
  have hs : -(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) : ℝ) <
      1 - 2 * ((n + 1 : ℕ) : ℝ) := by rw [hfin]; linarith
  have hint_ball : IntegrableOn (fun ζ ↦ c * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)))
      (ball z (2 * R)) volume :=
    (TauCeti.integrableOn_norm_sub_rpow_ball hs z).const_mul c
  have heq : (fun ζ ↦ ‖Kvol z ζ‖) =
      fun ζ ↦ c * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) :=
    funext fun ζ ↦ norm_bmKernel_eq hc hKvol z ζ
  rw [heq]
  calc (∫ ζ in S, c * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ))) ≤
      ∫ ζ in ball z (2 * R), c * ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) :=
        setIntegral_mono_set hint_ball
          (ae_of_all _ fun _ ↦ mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _))
          (ae_of_all _ fun _ hζ ↦ hS_ball hζ)
    _ = c * ∫ ζ in ball z (2 * R), ‖z - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) :=
        integral_const_mul _ _
    _ = c * (2 * ((n + 1 : ℕ) : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) * (2 * R)) := by
        rw [TauCeti.integral_norm_sub_rpow_ball hs (by positivity) z, hfin]
        have hsum : 2 * ((n + 1 : ℕ) : ℝ) + (1 - 2 * ((n + 1 : ℕ) : ℝ)) = 1 := by ring
        rw [hsum, Real.rpow_one, div_one]

/-- Uniform `α`-Hölder estimate (`0 < α < 1`) for the Bochner–Martinelli volume potential over any
measurable subset `S ⊆ Ω ⊆ ball 0 R`, with constant independent of `S` and `f`. -/
theorem norm_henkinVolumeOp_bm_sub_le {n : ℕ} {c R α : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hα_pos : 0 < α) (hα_lt1 : α < 1)
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    {Ω S : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_sub : Ω ⊆ ball 0 R)
    (hS_sub : S ⊆ Ω) (hS_meas : MeasurableSet S)
    {f : DolbeaultForm (n + 1) 1} (hf : IsClosedDolbeaultFormOnClosure Ω f)
    {x y : EuclideanSpace ℂ (Fin (n + 1))} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖henkinVolumeOp S Kvol (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)) x -
      henkinVolumeOp S Kvol (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)) y‖ ≤
      (c * (2 * ((n + 1 : ℕ) : ℝ)) * volume.real (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) *
        (7 + (1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) / (1 - α)) *
        (2 * R) ^ (1 - α)) * dolbeaultSupNormOn (closure Ω) f * ‖x - y‖ ^ α := by
  let F : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)
  let M : ℝ := dolbeaultSupNormOn (closure Ω) f
  have hM_nn : 0 ≤ M := dolbeaultSupNormOn_nonneg (closure Ω) f
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset hΩ_sub
  have hV_nn : 0 ≤ volume.real (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    measureReal_nonneg
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  rcases eq_or_ne x y with rfl | hxy
  · simp only [sub_self, norm_zero, Real.zero_rpow hα_pos.ne', mul_zero, le_refl]
  set d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd_le_2R : d ≤ 2 * R := by
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hΩ_sub hx)
    have hyR : ‖y‖ < R := mem_ball_zero_iff.mp (hΩ_sub hy)
    exact (norm_sub_le x y).trans (by linarith)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) : ℝ) =
      2 * ((n + 1 : ℕ) : ℝ) := by
    rw [finrank_real_euclideanSpace_complex]; push_cast; ring
  have hdiff_eq : henkinVolumeOp S Kvol F x - henkinVolumeOp S Kvol F y =
      ∫ ζ in S, ∑ j : Fin (n + 1), (F ζ).ofLp j * (Kvol x ζ - Kvol y ζ).ofLp j := by
    rw [henkinVolumeOp_apply, henkinVolumeOp_apply, ← integral_sub
      (integrableOn_bmVolume_integrand hc hKvol hΩ_bdd hS_sub hS_meas hf x)
      (integrableOn_bmVolume_integrand hc hKvol hΩ_bdd hS_sub hS_meas hf y)]
    refine setIntegral_congr_fun hS_meas fun ζ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply, mul_sub]
  have hint_ker : IntegrableOn (fun ζ ↦ ‖Kvol x ζ - Kvol y ζ‖) S volume := by
    have hx_i := integrableOn_bmKernel_norm hc hKvol (hΩ_bdd.subset hS_sub) x
    have hy_i := integrableOn_bmKernel_norm hc hKvol (hΩ_bdd.subset hS_sub) y
    have hmeas : AEStronglyMeasurable (fun ζ ↦ ‖Kvol x ζ - Kvol y ζ‖) (volume.restrict S) :=
      ((measurable_bmKernel hKvol x).sub (measurable_bmKernel hKvol y)).norm.aestronglyMeasurable
    exact (hx_i.add hy_i).mono' hmeas (ae_of_all _ fun ζ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
  have hnorm_le_ker : ‖henkinVolumeOp S Kvol F x - henkinVolumeOp S Kvol F y‖ ≤
      M * ∫ ζ in S, ‖Kvol x ζ - Kvol y ζ‖ := by
    rw [hdiff_eq, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint_ker.const_mul M) ?_
    filter_upwards [ae_restrict_mem hS_meas] with ζ hζ
    have hF_le : ‖F ζ‖ ≤ M := by
      rw [norm_toLp_singleOrderEmb_bm]
      exact dolbeaultPointwiseNorm_le_dolbeaultSupNormOn (hf.bddAbove_closure hΩ_bdd)
        (subset_closure (hS_sub hζ))
    exact (norm_sum_ofLp_mul_le (F ζ) (Kvol x ζ - Kvol y ζ)).trans
      (mul_le_mul_of_nonneg_right hF_le (norm_nonneg _))
  let A : Set (EuclideanSpace ℂ (Fin (n + 1))) := S ∩ closedBall x (2 * d)
  let B : Set (EuclideanSpace ℂ (Fin (n + 1))) := S \ closedBall x (2 * d)
  have hA_meas : MeasurableSet A := hS_meas.inter measurableSet_closedBall
  have hB_meas : MeasurableSet B := hS_meas.diff measurableSet_closedBall
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hsplit : (∫ ζ in S, ‖Kvol x ζ - Kvol y ζ‖) =
      (∫ ζ in A, ‖Kvol x ζ - Kvol y ζ‖) + ∫ ζ in B, ‖Kvol x ζ - Kvol y ζ‖ := by
    rw [← inter_union_sdiff S (closedBall x (2 * d)),
      setIntegral_union hdisj hB_meas
        (hint_ker.mono_set inter_subset_left) (hint_ker.mono_set Set.sdiff_subset)]
  set V₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
  have hs1 : -(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) : ℝ) <
      1 - 2 * ((n + 1 : ℕ) : ℝ) := by rw [hfin]; linarith
  have hint_A : (∫ ζ in A, ‖Kvol x ζ - Kvol y ζ‖) ≤
      c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * 7 * (2 * R) ^ (1 - α) * d ^ α := by
    have hA_sub_x : A ⊆ ball x (3 * d) := fun ζ hζ ↦ by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖ζ - x‖ ≤ 2 * d := by simpa [mem_closedBall, dist_eq_norm] using hζ.2
      linarith
    have hA_sub_y : A ⊆ ball y (4 * d) := fun ζ hζ ↦ by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖ζ - x‖ ≤ 2 * d := by simpa [mem_closedBall, dist_eq_norm] using hζ.2
      calc ‖ζ - y‖ = ‖(ζ - x) + (x - y)‖ := by abel_nf
        _ ≤ ‖ζ - x‖ + ‖x - y‖ := norm_add_le _ _
        _ ≤ 2 * d + d := by linarith
        _ < 4 * d := by linarith
    have hix : IntegrableOn (fun ζ ↦ ‖Kvol x ζ‖) (ball x (3 * d)) volume :=
      integrableOn_bmKernel_norm hc hKvol isBounded_ball x
    have hiy : IntegrableOn (fun ζ ↦ ‖Kvol y ζ‖) (ball y (4 * d)) volume :=
      integrableOn_bmKernel_norm hc hKvol isBounded_ball y
    have hstep1 : (∫ ζ in A, ‖Kvol x ζ - Kvol y ζ‖) ≤
        (∫ ζ in A, ‖Kvol x ζ‖) + ∫ ζ in A, ‖Kvol y ζ‖ := by
      rw [← integral_add (hix.mono_set hA_sub_x) (hiy.mono_set hA_sub_y)]
      exact setIntegral_mono_on (hint_ker.mono_set inter_subset_left)
        ((hix.mono_set hA_sub_x).add (hiy.mono_set hA_sub_y)) hA_meas fun ζ _ ↦ norm_sub_le _ _
    have hball_eval : ∀ (p : EuclideanSpace ℂ (Fin (n + 1))) (r : ℝ), 0 ≤ r →
        (∫ ζ in ball p r, ‖Kvol p ζ‖) =
          c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * r := fun p r hr ↦ by
      have heq : (fun ζ ↦ ‖Kvol p ζ‖) =
          fun ζ ↦ c * ‖p - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ)) :=
        funext fun ζ ↦ norm_bmKernel_eq hc hKvol p ζ
      rw [heq, integral_const_mul, TauCeti.integral_norm_sub_rpow_ball hs1 hr p, hfin]
      have hsum : 2 * ((n + 1 : ℕ) : ℝ) + (1 - 2 * ((n + 1 : ℕ) : ℝ)) = 1 := by ring
      rw [hsum, Real.rpow_one, div_one]; ring
    have h1 : (∫ ζ in A, ‖Kvol x ζ‖) ≤ c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * (3 * d) := by
      calc (∫ ζ in A, ‖Kvol x ζ‖) ≤ ∫ ζ in ball x (3 * d), ‖Kvol x ζ‖ :=
            setIntegral_mono_set hix (ae_of_all _ fun _ ↦ norm_nonneg _) hA_sub_x.eventuallySubset
        _ = c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * (3 * d) := hball_eval x (3 * d) (by positivity)
    have h2 : (∫ ζ in A, ‖Kvol y ζ‖) ≤ c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * (4 * d) := by
      calc (∫ ζ in A, ‖Kvol y ζ‖) ≤ ∫ ζ in ball y (4 * d), ‖Kvol y ζ‖ :=
            setIntegral_mono_set hiy (ae_of_all _ fun _ ↦ norm_nonneg _) hA_sub_y.eventuallySubset
        _ = c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * (4 * d) := hball_eval y (4 * d) (by positivity)
    have hd_rpow : d ≤ (2 * R) ^ (1 - α) * d ^ α :=
      calc d = d ^ (1 - α) * d ^ α := by rw [← Real.rpow_add hd_pos]; simp
        _ ≤ (2 * R) ^ (1 - α) * d ^ α := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hd_pos.le hd_le_2R h1mα_pos.le) (Real.rpow_nonneg hd_pos.le _)
    calc (∫ ζ in A, ‖Kvol x ζ - Kvol y ζ‖) ≤
        c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * 7 * d := by linarith
      _ ≤ c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * 7 * ((2 * R) ^ (1 - α) * d ^ α) :=
          mul_le_mul_of_nonneg_left hd_rpow (by positivity)
      _ = c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * 7 * (2 * R) ^ (1 - α) * d ^ α := by ring
  have hint_B : (∫ ζ in B, ‖Kvol x ζ - Kvol y ζ‖) ≤
      c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ *
        ((1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) / (1 - α)) *
        (2 * R) ^ (1 - α) * d ^ α := by
    have hB_sub : B ⊆ ball x (2 * R) := fun ζ hζ ↦ by
      rw [mem_ball, dist_eq_norm]
      have hζR : ‖ζ‖ < R := mem_ball_zero_iff.mp (hΩ_sub (hS_sub hζ.1))
      have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hΩ_sub hx)
      exact (norm_sub_le ζ x).trans_lt (by linarith)
    have hs2 : -(Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) : ℝ) <
        1 - 2 * ((n + 1 : ℕ) : ℝ) - α := by rw [hfin]; linarith
    have hint_rpow : IntegrableOn (fun ζ ↦ ‖x - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ) - α))
        (ball x (2 * R)) volume := TauCeti.integrableOn_norm_sub_rpow_ball hs2 x
    set C_alg : ℝ := c * (1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) * d ^ α
    have hpt : ∀ ζ ∈ B, ‖Kvol x ζ - Kvol y ζ‖ ≤
        C_alg * ‖x - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ) - α) := fun ζ hζ ↦ by
      have hgt : 2 * d < ‖ζ - x‖ := by
        simpa only [mem_closedBall, dist_eq_norm, not_le] using hζ.2
      exact norm_bmKernel_sub_le hc hα_lt1 hKvol hxy hgt
    calc (∫ ζ in B, ‖Kvol x ζ - Kvol y ζ‖) ≤
        ∫ ζ in B, C_alg * ‖x - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ) - α) :=
          setIntegral_mono_on (hint_ker.mono_set Set.sdiff_subset)
            ((hint_rpow.mono_set hB_sub).const_mul C_alg) hB_meas hpt
      _ = C_alg * ∫ ζ in B, ‖x - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ) - α) := integral_const_mul _ _
      _ ≤ C_alg * ∫ ζ in ball x (2 * R), ‖x - ζ‖ ^ (1 - 2 * ((n + 1 : ℕ) : ℝ) - α) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_rpow
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hB_sub.eventuallySubset)
            (by positivity)
      _ = C_alg * (2 * ((n + 1 : ℕ) : ℝ) * V₁ * ((2 * R) ^ (1 - α) / (1 - α))) := by
          rw [TauCeti.integral_norm_sub_rpow_ball hs2 (by positivity) x, hfin]
          have hsum : 2 * ((n + 1 : ℕ) : ℝ) + (1 - 2 * ((n + 1 : ℕ) : ℝ) - α) = 1 - α := by ring
          rw [hsum]
      _ = c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ *
          ((1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) / (1 - α)) *
          (2 * R) ^ (1 - α) * d ^ α := by simp only [C_alg]; ring
  calc ‖henkinVolumeOp S Kvol F x - henkinVolumeOp S Kvol F y‖ ≤
      M * ((c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ * 7 * (2 * R) ^ (1 - α) * d ^ α) +
        (c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ *
          ((1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) / (1 - α)) *
          (2 * R) ^ (1 - α) * d ^ α)) := by
        refine hnorm_le_ker.trans ?_
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (add_le_add hint_A hint_B) hM_nn
    _ = (c * (2 * ((n + 1 : ℕ) : ℝ)) * V₁ *
        (7 + (1 + 2 * ((n + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (2 * (n + 1) - 1)) / (1 - α)) *
        (2 * R) ^ (1 - α)) * M * d ^ α := by ring

/-- Pointwise convergence of Bochner–Martinelli volume potentials along an increasing open
exhaustion `D k ↑ Ω` via dominated convergence. -/
theorem tendsto_henkinVolumeOp_exhaustion {n : ℕ} {c : ℝ} (hc : 0 < c)
    {Kvol : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) →
      EuclideanSpace ℂ (Fin (n + 1))}
    (hKvol : ∀ z ζ, Kvol z ζ =
      (-((c / ‖ζ - z‖ ^ (2 * (n + 1)) : ℝ) : ℂ)) • bochnerMartinelliSupport ζ z)
    {Ω : Set (EuclideanSpace ℂ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {D : ℕ → Set (EuclideanSpace ℂ (Fin (n + 1)))} (hD_open : ∀ k, IsOpen (D k))
    (hD_mono : Monotone D) (hD_iU : (⋃ k, D k) = Ω)
    {f : DolbeaultForm (n + 1) 1} (hf : IsClosedDolbeaultFormOnClosure Ω f)
    (z : EuclideanSpace ℂ (Fin (n + 1))) :
    Tendsto (fun k ↦ henkinVolumeOp (D k) Kvol
        (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)) z)
      atTop (𝓝 (henkinVolumeOp Ω Kvol
        (fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)) z)) := by
  let F : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun ζ ↦ WithLp.toLp 2 (fun j ↦ f (singleOrderEmb j) ζ)
  let g : EuclideanSpace ℂ (Fin (n + 1)) → ℂ :=
    fun ζ ↦ ∑ j : Fin (n + 1), (F ζ).ofLp j * (Kvol z ζ).ofLp j
  have hg_int : IntegrableOn g Ω volume :=
    integrableOn_bmVolume_integrand hc hKvol hΩ_bdd Subset.rfl hΩ_open.measurableSet hf z
  have hD_sub : ∀ k, D k ⊆ Ω := fun k ↦ hD_iU ▸ subset_iUnion D k
  have heq_k : ∀ k, henkinVolumeOp (D k) Kvol F z =
      ∫ ζ in Ω, (D k).indicator g ζ := fun k ↦ by
    rw [henkinVolumeOp_apply, ← integral_indicator (hD_open k).measurableSet,
      ← integral_indicator hΩ_open.measurableSet]
    congr 1; funext ζ
    by_cases hζ : ζ ∈ D k
    · simp only [indicator_of_mem hζ, indicator_of_mem (hD_sub k hζ)]; rfl
    · rw [indicator_of_notMem hζ]
      by_cases hζΩ : ζ ∈ Ω
      · rw [indicator_of_mem hζΩ, indicator_of_notMem hζ]
      · rw [indicator_of_notMem hζΩ]
  change Tendsto (fun k ↦ henkinVolumeOp (D k) Kvol F z) atTop (𝓝 (henkinVolumeOp Ω Kvol F z))
  simp_rw [heq_k, henkinVolumeOp_apply]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖g ζ‖)
    (fun k ↦ hg_int.aestronglyMeasurable.indicator (hD_open k).measurableSet)
    hg_int.norm
    (fun k ↦ ae_of_all _ fun ζ ↦ by
      by_cases hζ : ζ ∈ D k
      · simp [indicator_of_mem hζ]
      · simp [indicator_of_notMem hζ, norm_nonneg])
    ?_
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with ζ hζ
  rw [← hD_iU, mem_iUnion] at hζ
  obtain ⟨k₀, hk₀⟩ := hζ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with k hk
  exact (indicator_of_mem (hD_mono hk hk₀) g).symm

end BochnerMartinelliHolder

end Complex
