module

public import PaperLib.Analysis.Fourier.GelfandShilov.Basic
public import PaperLib.Analysis.Fourier.GelfandShilov.WeylShift

import PaperLib.Analysis.Fourier.GelfandShilov.TrigSublevel

/-!
# One-Sided Super-Log-Exponential Decay and Sub-Threshold Gabor Independence

This module proves the Bownik–Speegle theorem establishing finite phase-space linear independence
of Heisenberg–Weyl shifts (and asymmetric time-frequency shifts) for any nonzero window
$f \in L^2(\mathbb{R}, \mathbb{C})$ satisfying the one-sided super-log-exponential tail condition
$$\lim_{x \to +\infty} \|f(x)\| e^{c x \log x} = 0 \qquad (\forall c > 0),$$
together with its symmetric left-tail counterpart, its specialization to windows vanishing
eventually near $+\infty$, and the universal Gabor linear independence corollary for all nonzero
functions in the Roumieu Gelfand–Shilov classes $\mathcal{S}_s^\sigma(\mathbb{R})$ below the
critical $(1, 1)$ threshold ($s < 1$ or $\sigma < 1$).

## Main declarations

- One-sided super-log-exponential Gabor independence (`PaperLib.Gabor`):
  `linearIndependent_weylShiftLp_of_superlog_decay`,
  `linearIndependent_timeFreqShiftLp_of_superlog_decay`,
  `linearIndependent_weylShiftFun_of_superlog_decay`,
  `linearIndependent_timeFreqShiftFun_of_superlog_decay`,
  `linearIndependent_weylShiftLp_of_superlog_decay_neg`,
  `linearIndependent_weylShiftLp_of_eventually_eq_zero_atTop`,
  `linearIndependent_weylShiftLp_indicator_Icc_zero_one`,
  `not_linearIndependent_weylShiftFun_zero`,
  `not_linearIndependent_weylShiftFun_of_not_injective`.
- Sub-threshold Roumieu Gelfand–Shilov independence & witnesses (`PaperLib.GelfandShilov`):
  `linearIndependent_weylShiftLp_of_lt_one`,
  `linearIndependent_weylShiftFun_of_lt_one`,
  `linearIndependent_timeFreqShiftLp_of_lt_one`,
  `linearIndependent_timeFreqShiftFun_of_lt_one`,
  `linearIndependent_weylShiftLp_exp_neg_sq`,
  `linearIndependent_weylShiftFun_exp_neg_sq`,
  `linearIndependent_timeFreqShiftFun_exp_neg_sq`,
  `linearIndependent_weylShiftFun_exp_neg_sq_unit_square`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform

namespace PaperLib.Gabor

/-! ### Almost-everywhere evaluation and trigonometric-slice helpers -/

private lemma norm_exp_two_pi_I_mul_real (ξ t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ξ * t)‖ = 1 := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * ξ * t =
      ((2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma coeFn_sum_smul_weylShiftLp_toLp_ae {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (z : ι → ℝ × ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (⇑(∑ i ∈ s, c i • weylShiftLp (z i) (hf.toLp f)) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ∑ i ∈ s, c i * weylShiftFun (z i) f t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • weylShiftLp (z a) (hf.toLp f))
        (∑ i ∈ s, c i • weylShiftLp (z i) (hf.toLp f)),
      Lp.coeFn_smul (c a) (weylShiftLp (z a) (hf.toLp f)),
      coeFn_weylShiftLp_toLp (z a) hf, ih] with t hadd hsmul hw hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
    rw [hadd, hsmul, hw, hs]

private lemma ae_sum_phase_mul_shift_eq_zero {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (z : ι → ℝ × ℝ) {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hsum : ∑ i ∈ s, c i • weylShiftLp (z i) (hf.toLp f) = 0) :
    let d : ι → ℂ := fun i ↦ c i * Complex.exp (-(Real.pi * Complex.I * (z i).1 * (z i).2))
    ∀ᵐ t : ℝ ∂volume,
      ∑ i ∈ s, d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * t) * f (t - (z i).1) = 0 := by
  intro d
  have hzero : (⇑(∑ i ∈ s, c i • weylShiftLp (z i) (hf.toLp f)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hsum]
    exact Lp.coeFn_zero ℂ 2 volume
  filter_upwards [(coeFn_sum_smul_weylShiftLp_toLp_ae s c z hf).symm.trans hzero] with t ht
  rw [Pi.zero_apply] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weylShiftFun_eq_phase_mul_timeFreqShiftFun, timeFreqShiftFun_apply]
  dsimp only [d]
  ring

private lemma exists_trigPoly_eq_fiber_sum {ι : Type*}
    {z : ι → ℝ × ℝ} (hinj : Function.Injective z)
    {s : Finset ι} {d : ι → ℂ} (hd : ∀ i ∈ s, d i ≠ 0)
    {a : ℝ} (ha : ∃ i ∈ s, (z i).1 = a) (a_ref : ℝ) :
    ∃ (m : ℕ) (coeff : Fin m → ℂ) (freq : Fin m → ℝ),
      Function.Injective freq ∧ (∃ j, coeff j ≠ 0) ∧
      ∀ y : ℝ, trigPoly coeff freq y =
        ∑ i ∈ s.filter (fun i ↦ (z i).1 = a),
          d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * ((y + a_ref : ℝ) : ℂ)) := by
  let sa : Finset ι := s.filter (fun i ↦ (z i).1 = a)
  obtain ⟨i₀, hi₀s, hi₀a⟩ := ha
  have hsa_nonempty : sa.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀s, hi₀a⟩⟩
  let m : ℕ := sa.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hsa_nonempty
  let e : Fin m ≃ sa := sa.equivFin.symm
  let coeff : Fin m → ℂ := fun j ↦
    d (e j) * Complex.exp (2 * Real.pi * Complex.I * (z (e j)).2 * a_ref)
  let freq : Fin m → ℝ := fun j ↦ (z (e j)).2
  have hfreq_inj : Function.Injective freq := by
    intro j₁ j₂ hj
    have ha₁ : (z (e j₁)).1 = a := (Finset.mem_filter.mp (e j₁).2).2
    have ha₂ : (z (e j₂)).1 = a := (Finset.mem_filter.mp (e j₂).2).2
    have hz_eq : z (e j₁) = z (e j₂) := Prod.ext (ha₁.trans ha₂.symm) hj
    exact e.injective (Subtype.ext (hinj hz_eq))
  have hcoeff_ne : ∃ j, coeff j ≠ 0 := by
    refine ⟨⟨0, hm_pos⟩, mul_ne_zero ?_ (Complex.exp_ne_zero _)⟩
    exact hd _ (Finset.mem_filter.mp (e ⟨0, hm_pos⟩).2).1
  refine ⟨m, coeff, freq, hfreq_inj, hcoeff_ne, fun y ↦ ?_⟩
  rw [trigPoly_apply, ← Finset.sum_coe_sort sa]
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  dsimp only [coeff, freq]
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-! ### Positive-measure base slice and commutative multi-index shift sums -/

private lemma exists_unit_interval_norm_ge_pos {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    (hne : hf.toLp f ≠ 0) :
    ∃ (y₀ : ℝ) (η₀ : ℝ), 0 < η₀ ∧
      0 < volume.real {y ∈ Set.Icc y₀ (y₀ + 1) | η₀ ≤ ‖f y‖} := by
  have hvol_ne : volume {y : ℝ | f y ≠ 0} ≠ 0 := by
    intro hnull
    have hae : f =ᵐ[volume] 0 := ae_iff.mpr (by simpa using hnull)
    exact hne (Lp.ext (hf.coeFn_toLp.trans (hae.trans (Lp.coeFn_zero ℂ 2 volume).symm)))
  let S : ℤ × ℕ → Set ℝ := fun q ↦
    {y ∈ Set.Icc (q.1 : ℝ) ((q.1 : ℝ) + 1) | (1 : ℝ) / (q.2 + 1 : ℝ) ≤ ‖f y‖}
  have hcov : {y : ℝ | f y ≠ 0} ⊆ ⋃ q : ℤ × ℕ, S q := by
    intro y hy
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hy)
    exact Set.mem_iUnion.mpr
      ⟨(⌊y⌋, p), ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩, hp.le⟩
  have hex : ∃ q : ℤ × ℕ, volume (S q) ≠ 0 := by
    by_contra! hall
    exact hvol_ne (measure_mono_null hcov (measure_iUnion_null hall))
  obtain ⟨⟨m, p⟩, hmp_ne⟩ := hex
  have hfin : volume (S (m, p)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono fun _ hy ↦ hy.1)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact ⟨(m : ℝ), (1 : ℝ) / (p + 1 : ℝ), by positivity,
    ENNReal.toReal_pos hmp_ne hfin⟩

private def multiIndices (K r : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset fun _ : Fin K ↦ Finset.range (r + 1)).filter (fun v ↦ ∑ k, v k = r)

private lemma mem_multiIndices_iff {K r : ℕ} {v : Fin K → ℕ} :
    v ∈ multiIndices K r ↔ ∑ k, v k = r := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum k
  have hle : v k ≤ ∑ j : Fin K, v j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  omega

private lemma card_multiIndices_le (K r : ℕ) : (multiIndices K r).card ≤ (r + 1) ^ K := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Fintype.card_piFinset]

private def allMultiIndices (K n : ℕ) : Finset (Fin K → ℕ) :=
  (Finset.range n).biUnion (multiIndices K)

private lemma card_allMultiIndices_le (K n : ℕ) :
    (allMultiIndices K n).card ≤ (n + 1) ^ (K + 1) := by
  calc (allMultiIndices K n).card
      ≤ ∑ r ∈ Finset.range n, (multiIndices K r).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range n, (r + 1) ^ K := Finset.sum_le_sum fun r _ ↦ card_multiIndices_le K r
    _ ≤ ∑ _r ∈ Finset.range n, (n + 1) ^ K := by
        refine Finset.sum_le_sum fun r hr ↦ Nat.pow_le_pow_left ?_ K
        have hr' : r < n := Finset.mem_range.mp hr
        omega
    _ = n * (n + 1) ^ K := by simp
    _ ≤ (n + 1) * (n + 1) ^ K := Nat.mul_le_mul_right _ (Nat.le_succ n)
    _ = (n + 1) ^ (K + 1) := (pow_succ' (n + 1) K).symm

private def shiftVal {K : ℕ} (γ : Fin K → ℝ) (v : Fin K → ℕ) : ℝ := ∑ k : Fin K, (v k : ℝ) * γ k

private lemma shiftVal_zero {K : ℕ} (γ : Fin K → ℝ) : shiftVal γ 0 = 0 := by simp [shiftVal]

private lemma shiftVal_step {K : ℕ} (γ : Fin K → ℝ) (v : Fin K → ℕ) (k₀ : Fin K) :
    shiftVal γ (fun k ↦ v k + if k = k₀ then 1 else 0) = shiftVal γ v + γ k₀ := by
  simp only [shiftVal, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1; simp

private lemma shiftVal_ge_of_mem_multiIndices {K r : ℕ} {γ : Fin K → ℝ} {γ_min : ℝ}
    (hγ : ∀ k : Fin K, γ_min ≤ γ k) {v : Fin K → ℕ} (hv : v ∈ multiIndices K r) :
    (r : ℝ) * γ_min ≤ shiftVal γ v := by
  rw [← mem_multiIndices_iff.mp hv, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hγ k) (Nat.cast_nonneg _)

/-! ### Good base-point selection and iterative amplification -/

private lemma volume_shifted_sublevel_le {m : ℕ} {coeff : Fin m → ℂ} {freq : Fin m → ℝ}
    {C_R α y₀ u ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ (a : ℝ) {ε' : ℝ}, 0 < ε' →
      volume {t ∈ Set.Icc a (a + 1) | ‖trigPoly coeff freq t‖ ≤ ε'} ≤
        ENNReal.ofReal (C_R * ε' ^ α)) :
    volume {y ∈ Set.Icc y₀ (y₀ + 1) | ‖trigPoly coeff freq (y + u)‖ ≤ ε} ≤
      ENNReal.ofReal (C_R * ε ^ α) := by
  let S : Set ℝ := {t ∈ Set.Icc (y₀ + u) (y₀ + u + 1) | ‖trigPoly coeff freq t‖ ≤ ε}
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter
      (isClosed_le (continuous_norm.comp (continuous_trigPoly coeff freq)) continuous_const)
  have hpre : (fun y : ℝ ↦ y + u) ⁻¹' S =
      {y ∈ Set.Icc y₀ (y₀ + 1) | ‖trigPoly coeff freq (y + u)‖ ≤ ε} := by
    ext y
    simp only [S, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
  rw [← hpre, (measurePreserving_add_right volume u).measure_preimage hS_closed.nullMeasurableSet]
  exact hbound (y₀ + u) hε

private lemma exists_good_point_for_shifts {K m : ℕ} {γ : Fin K → ℝ}
    {coeff : Fin m → ℂ} {freq : Fin m → ℝ} {f : ℝ → ℂ} {N₀ : Set ℝ}
    (hN₀ : volume N₀ = 0) {y₀ η₀ C_R α : ℝ} (hC_R : 0 < C_R) (hα : 0 < α)
    (hE₀ : 0 < volume.real {y ∈ Set.Icc y₀ (y₀ + 1) | η₀ ≤ ‖f y‖})
    (hbound : ∀ (a : ℝ) {ε' : ℝ}, 0 < ε' →
      volume {t ∈ Set.Icc a (a + 1) | ‖trigPoly coeff freq t‖ ≤ ε'} ≤
        ENNReal.ofReal (C_R * ε' ^ α))
    (n : ℕ) :
    let μ₀ : ℝ := volume.real {y ∈ Set.Icc y₀ (y₀ + 1) | η₀ ≤ ‖f y‖}
    let ε_n : ℝ := (μ₀ / (2 * C_R * ((n + 1 : ℝ) ^ (K + 1)))) ^ (1 / α)
    ∃ yn : ℝ, yn ∈ Set.Icc y₀ (y₀ + 1) ∧ η₀ ≤ ‖f yn‖ ∧
      (∀ v : Fin K → ℕ, yn + shiftVal γ v ∉ N₀) ∧
      (∀ v ∈ allMultiIndices K n, ε_n < ‖trigPoly coeff freq (yn + shiftVal γ v)‖) := by
  intro μ₀ ε_n
  let E₀ : Set ℝ := {y ∈ Set.Icc y₀ (y₀ + 1) | η₀ ≤ ‖f y‖}
  have hμ₀_pos : 0 < μ₀ := hE₀
  have hε_pos : 0 < ε_n := Real.rpow_pos_of_pos (by positivity) _
  have hε_rpow : ε_n ^ α = μ₀ / (2 * C_R * ((n + 1 : ℝ) ^ (K + 1))) := by
    dsimp only [ε_n]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  let N_all : Set ℝ := ⋃ v : Fin K → ℕ, (fun y : ℝ ↦ y + shiftVal γ v) ⁻¹' N₀
  have hN_all : volume N_all = 0 :=
    measure_iUnion_null fun v ↦
      (measurePreserving_add_right volume (shiftVal γ v)).quasiMeasurePreserving.preimage_null hN₀
  let B_n : Set ℝ :=
    ⋃ v ∈ allMultiIndices K n,
      {y ∈ Set.Icc y₀ (y₀ + 1) | ‖trigPoly coeff freq (y + shiftVal γ v)‖ ≤ ε_n}
  have hvol_B : volume B_n ≤ ENNReal.ofReal (μ₀ / 2) := by
    calc volume B_n
        ≤ ∑ v ∈ allMultiIndices K n,
            volume {y ∈ Set.Icc y₀ (y₀ + 1) |
              ‖trigPoly coeff freq (y + shiftVal γ v)‖ ≤ ε_n} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _v ∈ allMultiIndices K n, ENNReal.ofReal (C_R * ε_n ^ α) :=
          Finset.sum_le_sum fun v _ ↦ volume_shifted_sublevel_le hε_pos hbound
      _ = ((allMultiIndices K n).card : ℝ≥0∞) * ENNReal.ofReal (C_R * ε_n ^ α) := by simp
      _ = ENNReal.ofReal (((allMultiIndices K n).card : ℝ) * (C_R * ε_n ^ α)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((((n + 1) ^ (K + 1) : ℕ) : ℝ) * (C_R * ε_n ^ α)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          exact_mod_cast card_allMultiIndices_le K n
      _ = ENNReal.ofReal (μ₀ / 2) := by
          congr 1
          rw [hε_rpow, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
          have hpow_ne : ((n + 1 : ℝ) ^ (K + 1)) ≠ 0 := by positivity
          field_simp [hC_R.ne', hpow_ne]
  have hnonempty : (E₀ \ (B_n ∪ N_all)).Nonempty := by
    by_contra! hempty
    have hsub : E₀ ⊆ B_n ∪ N_all := Set.sdiff_eq_empty.mp hempty
    have hvol_E : volume E₀ ≤ ENNReal.ofReal (μ₀ / 2) := by
      calc volume E₀ ≤ volume (B_n ∪ N_all) := measure_mono hsub
        _ ≤ volume B_n + volume N_all := measure_union_le _ _
        _ = volume B_n := by rw [hN_all, add_zero]
        _ ≤ ENNReal.ofReal (μ₀ / 2) := hvol_B
    have hreal : μ₀ ≤ μ₀ / 2 := by
      calc μ₀ = (volume E₀).toReal := rfl
        _ ≤ (ENNReal.ofReal (μ₀ / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_E
        _ = μ₀ / 2 := ENNReal.toReal_ofReal (by positivity)
    linarith
  obtain ⟨yn, hynE, hynBad⟩ := hnonempty
  refine ⟨yn, hynE.1, hynE.2, fun v hv ↦ hynBad (.inr (Set.mem_iUnion.mpr ⟨v, hv⟩)),
    fun v hv ↦ ?_⟩
  by_contra! hle
  exact hynBad (.inl (Set.mem_biUnion hv ⟨hynE.1, hle⟩))

private lemma exists_amplified_shift_step {K : ℕ} (hK : 0 < K) {γ : Fin K → ℝ}
    {R : ℝ → ℂ} {f : ℝ → ℂ} {N₀ : Set ℝ}
    {M : ℝ} (hM : 0 < M)
    (hrec : ∀ y : ℝ, y ∉ N₀ → ‖R y‖ * ‖f y‖ ≤ M * ∑ k : Fin K, ‖f (y + γ k)‖)
    {yn η₀ ε_n : ℝ} (hη₀ : 0 < η₀) (hε_n : 0 < ε_n) (hyn_f : η₀ ≤ ‖f yn‖)
    (hyn_N : ∀ v : Fin K → ℕ, yn + shiftVal γ v ∉ N₀)
    {n : ℕ} (hyn_R : ∀ v ∈ allMultiIndices K n, ε_n < ‖R (yn + shiftVal γ v)‖) :
    ∀ j ≤ n, ∃ v ∈ multiIndices K j,
      η₀ * (ε_n / (M * (K : ℝ))) ^ j ≤ ‖f (yn + shiftVal γ v)‖ := by
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  intro j hj
  induction j with
  | zero =>
    refine ⟨0, mem_multiIndices_iff.mpr (by simp), ?_⟩
    simpa only [pow_zero, mul_one, shiftVal_zero, add_zero] using hyn_f
  | succ j ih =>
    obtain ⟨v, hv_mem, hv_bound⟩ := ih (Nat.le_of_succ_le hj)
    have hv_all : v ∈ allMultiIndices K n :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_of_succ_le hj), hv_mem⟩
    have hR_gt : ε_n < ‖R (yn + shiftVal γ v)‖ := hyn_R v hv_all
    have hstep_rec : ‖R (yn + shiftVal γ v)‖ * ‖f (yn + shiftVal γ v)‖ ≤
        M * ∑ k : Fin K, ‖f (yn + shiftVal γ v + γ k)‖ :=
      hrec (yn + shiftVal γ v) (hyn_N v)
    have hex_k : ∃ k₀ : Fin K,
        η₀ * (ε_n / (M * (K : ℝ))) ^ (j + 1) ≤ ‖f (yn + shiftVal γ v + γ k₀)‖ := by
      by_contra! hall
      have hsum_lt : ∑ k : Fin K, ‖f (yn + shiftVal γ v + γ k)‖ <
          (K : ℝ) * (η₀ * (ε_n / (M * (K : ℝ))) ^ (j + 1)) := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
            fun k _ ↦ hall k
      have hmul_lt : M * ∑ k : Fin K, ‖f (yn + shiftVal γ v + γ k)‖ <
          ε_n * (η₀ * (ε_n / (M * (K : ℝ))) ^ j) := by
        calc M * ∑ k : Fin K, ‖f (yn + shiftVal γ v + γ k)‖
            < M * ((K : ℝ) * (η₀ * (ε_n / (M * (K : ℝ))) ^ (j + 1))) :=
              mul_lt_mul_of_pos_left hsum_lt hM
          _ = ε_n * (η₀ * (ε_n / (M * (K : ℝ))) ^ j) := by
              rw [pow_succ]
              field_simp [hM.ne', hK_real.ne']
      have hprod_le : ε_n * (η₀ * (ε_n / (M * (K : ℝ))) ^ j) ≤
          ‖R (yn + shiftVal γ v)‖ * ‖f (yn + shiftVal γ v)‖ :=
        mul_le_mul hR_gt.le hv_bound (by positivity) (norm_nonneg _)
      linarith
    obtain ⟨k₀, hk₀⟩ := hex_k
    let v' : Fin K → ℕ := fun k ↦ v k + if k = k₀ then 1 else 0
    have hv'_mem : v' ∈ multiIndices K (j + 1) := by
      rw [mem_multiIndices_iff]
      simp [v', Finset.sum_add_distrib, mem_multiIndices_iff.mp hv_mem]
    refine ⟨v', hv'_mem, ?_⟩
    simpa only [v', shiftVal_step, ← add_assoc] using hk₀

/-! ### Asymptotic contradiction between polynomial amplification and super-log-exponential decay -/

private lemma pow_mul_rpow_le_exp_mul_log {C₁ β D An xn : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hC₁ : 0 < C₁) (hβ : 0 < β) (hD1 : 1 ≤ D)
    (hAn2 : 2 ≤ An) (hAn_ge_n1 : (n + 1 : ℝ) ≤ D * An) (hxn : An ≤ xn) :
    let B₁ : ℝ := |Real.log C₁| / Real.log 2 + β + 1
    let L_D : ℝ := Real.log D / Real.log 2 + 1
    let c_star : ℝ := B₁ * D * L_D + 1
    (C₁ * (n + 1 : ℝ) ^ β) ^ n ≤ Real.exp (c_star * xn * Real.log xn) := by
  intro B₁ L_D c_star
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB₁_pos : 0 < B₁ := by positivity
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1
  have hL_D_pos : 0 < L_D :=
    add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg hD1) hlog2_pos.le) zero_lt_one
  have hc_star_pos : 0 < c_star := by positivity
  have hAn_pos : 0 < An := by linarith
  have hn1_ge_two : (2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog_n1_ge : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log zero_lt_two hn1_ge_two
  have hlog_n1_pos : 0 < Real.log (n + 1) := hlog2_pos.trans_le hlog_n1_ge
  have hlog_C1 : Real.log C₁ ≤ (|Real.log C₁| / Real.log 2) * Real.log (n + 1) := by
    have h1 : Real.log C₁ ≤ |Real.log C₁| := le_abs_self _
    have h2 : (1 : ℝ) ≤ Real.log (n + 1) / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog_n1_ge
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Real.log C₁))
    linarith [show |Real.log C₁| * (Real.log (n + 1) / Real.log 2) =
      (|Real.log C₁| / Real.log 2) * Real.log (n + 1) by ring]
  have hlog_step1 : Real.log (C₁ * (n + 1 : ℝ) ^ β) ≤ B₁ * Real.log (n + 1) := by
    rw [Real.log_mul hC₁.ne' (Real.rpow_pos_of_pos hn1_pos β).ne', Real.log_rpow hn1_pos]
    dsimp only [B₁]
    nlinarith
  have hlog_An_ge : Real.log 2 ≤ Real.log An := Real.log_le_log zero_lt_two hAn2
  have hlog_An_pos : 0 < Real.log An := hlog2_pos.trans_le hlog_An_ge
  have hlog_n1_le_An : Real.log (n + 1) ≤ L_D * Real.log An := by
    have h1 : Real.log (n + 1) ≤ Real.log (D * An) := Real.log_le_log hn1_pos hAn_ge_n1
    rw [Real.log_mul hD_pos.ne' hAn_pos.ne'] at h1
    have h2 : (1 : ℝ) ≤ Real.log An / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_An_ge
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.log_nonneg hD1)
    dsimp only [L_D]
    linarith [show Real.log D * (Real.log An / Real.log 2) =
      (Real.log D / Real.log 2) * Real.log An by ring]
  have hn_le_DAn : (n : ℝ) ≤ D * An := by
    have hn_le_n1 : (n : ℝ) ≤ (n + 1 : ℝ) := by linarith
    exact hn_le_n1.trans hAn_ge_n1
  have hexp_le_An : (n : ℝ) * Real.log (C₁ * (n + 1 : ℝ) ^ β) ≤ c_star * An * Real.log An := by
    calc (n : ℝ) * Real.log (C₁ * (n + 1 : ℝ) ^ β)
        ≤ (n : ℝ) * (B₁ * Real.log (n + 1)) :=
          mul_le_mul_of_nonneg_left hlog_step1 (Nat.cast_nonneg n)
      _ = B₁ * (n : ℝ) * Real.log (n + 1) := by ring
      _ ≤ B₁ * (D * An) * (L_D * Real.log An) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hn_le_DAn hB₁_pos.le)
            hlog_n1_le_An hlog_n1_pos.le (by positivity)
      _ = (B₁ * D * L_D) * (An * Real.log An) := by ring
      _ ≤ c_star * (An * Real.log An) :=
          mul_le_mul_of_nonneg_right (by dsimp only [c_star]; linarith)
            (mul_pos hAn_pos hlog_An_pos).le
      _ = c_star * An * Real.log An := by ring
  have hexp_An_le_xn : c_star * An * Real.log An ≤ c_star * xn * Real.log xn := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hxn hc_star_pos.le)
      (Real.log_le_log hAn_pos hxn) hlog_An_pos.le
      (mul_pos hc_star_pos (hAn_pos.trans_le hxn)).le
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
  exact Real.exp_le_exp.mpr (hexp_le_An.trans hexp_An_le_xn)

private lemma contradiction_of_recurrence_and_superlog_decay {K m : ℕ} (hK : 0 < K)
    {γ : Fin K → ℝ} (hγ_pos : ∀ k : Fin K, 0 < γ k)
    {coeff : Fin m → ℂ} {freq : Fin m → ℝ} (hfreq : Function.Injective freq)
    (hcoeff : ∃ j, coeff j ≠ 0) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hne : hf.toLp f ≠ 0)
    {M : ℝ} (hM : 0 < M)
    (hrec_ae : ∀ᵐ y : ℝ ∂volume,
      ‖trigPoly coeff freq y‖ * ‖f y‖ ≤ M * ∑ k : Fin K, ‖f (y + γ k)‖)
    (hdecay : ∀ c : ℝ, 0 < c →
      Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (c * x * Real.log x)) atTop (nhds 0)) :
    False := by
  let N₀ : Set ℝ :=
    {y : ℝ | ¬ ‖trigPoly coeff freq y‖ * ‖f y‖ ≤ M * ∑ k : Fin K, ‖f (y + γ k)‖}
  have hN₀ : volume N₀ = 0 := ae_iff.mp hrec_ae
  have hrec : ∀ y : ℝ, y ∉ N₀ →
      ‖trigPoly coeff freq y‖ * ‖f y‖ ≤ M * ∑ k : Fin K, ‖f (y + γ k)‖ :=
    fun _ hy ↦ not_not.mp hy
  obtain ⟨y₀, η₀, hη₀, hE₀⟩ := exists_unit_interval_norm_ge_pos hf hne
  let μ₀ : ℝ := volume.real {y ∈ Set.Icc y₀ (y₀ + 1) | η₀ ≤ ‖f y‖}
  have hμ₀ : 0 < μ₀ := hE₀
  obtain ⟨C_R, hC_R, α, hα, hsub⟩ := exists_sublevel_volume_bound_trigPoly coeff freq hfreq hcoeff
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have huniv_ne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  let γ_min : ℝ := Finset.univ.inf' huniv_ne γ
  have hγ_min_pos : 0 < γ_min := (Finset.lt_inf'_iff huniv_ne).mpr fun k _ ↦ hγ_pos k
  have hγ_ge : ∀ k : Fin K, γ_min ≤ γ k := fun k ↦ Finset.inf'_le γ (Finset.mem_univ k)
  let C₁ : ℝ := M * (K : ℝ) * (2 * C_R / μ₀) ^ (1 / α)
  have hC₁_pos : 0 < C₁ :=
    mul_pos (mul_pos hM hK_real) (Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hC_R) hμ₀) _)
  let β : ℝ := ((K + 1 : ℕ) : ℝ) / α
  have hβ_pos : 0 < β := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B₁ : ℝ := |Real.log C₁| / Real.log 2 + β + 1
  have hB₁_pos : 0 < B₁ := by positivity
  let D : ℝ := max 1 (2 / γ_min)
  have hD_ge_one : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge_one
  let L_D : ℝ := Real.log D / Real.log 2 + 1
  have hL_D_pos : 0 < L_D :=
    add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg hD_ge_one) hlog2_pos.le) zero_lt_one
  let c_star : ℝ := B₁ * D * L_D + 1
  have hc_star_pos : 0 < c_star :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hB₁_pos.le hD_pos.le) hL_D_pos.le) zero_lt_one
  obtain ⟨X₀, hX₀⟩ :=
    eventually_atTop.mp ((hdecay c_star hc_star_pos).eventually (Iio_mem_nhds hη₀))
  let R_thresh : ℝ := max ((2 * |y₀| + γ_min + 4) / γ_min) ((max X₀ 2 - y₀ + 1) / γ_min)
  let n : ℕ := max 1 ⌈R_thresh⌉₊
  have hn_pos : 1 ≤ n := le_max_left _ _
  have hn_ge_R : R_thresh ≤ (n : ℝ) :=
    (Nat.le_ceil R_thresh).trans (Nat.cast_le.mpr (le_max_right _ _))
  let An : ℝ := y₀ + (n : ℝ) * γ_min
  have hAn_ge_X : max X₀ 2 ≤ An := by
    have h2 := (div_le_iff₀ hγ_min_pos).mp ((le_max_right _ _).trans hn_ge_R)
    dsimp only [An]; linarith
  have hAn_ge_two : 2 ≤ An := (le_max_right _ _).trans hAn_ge_X
  have hAn_pos : 0 < An := by linarith
  have hAn_ge_n1 : (n + 1 : ℝ) ≤ D * An := by
    have h2 := (div_le_iff₀ hγ_min_pos).mp ((le_max_left _ _).trans hn_ge_R)
    have hhalf : (γ_min / 2) * (n + 1 : ℝ) ≤ An := by dsimp only [An]; linarith [neg_abs_le y₀]
    have hdiv : (n + 1 : ℝ) ≤ (2 / γ_min) * An := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hγ_min_pos]; linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hAn_pos.le)
  let ε_n : ℝ := (μ₀ / (2 * C_R * ((n + 1 : ℝ) ^ (K + 1)))) ^ (1 / α)
  have hε_n_pos : 0 < ε_n := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨yn, hyn_Icc, hyn_f, hyn_N, hyn_R⟩ :=
    exists_good_point_for_shifts (γ := γ) hN₀ hC_R hα hE₀ hsub n
  obtain ⟨vn, hvn_mem, hvn_bound⟩ :=
    exists_amplified_shift_step hK hM hrec hη₀ hε_n_pos hyn_f hyn_N hyn_R n le_rfl
  let xn : ℝ := yn + shiftVal γ vn
  have hxn_ge_An : An ≤ xn := by
    dsimp only [An, xn]
    linarith [hyn_Icc.1, shiftVal_ge_of_mem_multiIndices hγ_ge hvn_mem]
  have hfxn_lt : ‖f xn‖ * Real.exp (c_star * xn * Real.log xn) < η₀ :=
    hX₀ xn (((le_max_left _ _).trans hAn_ge_X).trans hxn_ge_An)
  have hratio_eq : M * (K : ℝ) / ε_n = C₁ * (n + 1 : ℝ) ^ β := by
    have hinv : ε_n⁻¹ = (2 * C_R / μ₀) ^ (1 / α) * (n + 1 : ℝ) ^ β := by
      dsimp only [ε_n, β]
      rw [← Real.inv_rpow (by positivity), inv_div,
        show 2 * C_R * (n + 1 : ℝ) ^ (K + 1) / μ₀ =
          (2 * C_R / μ₀) * ((n + 1 : ℝ) ^ (K + 1)) by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_one_div]
    rw [div_eq_mul_inv, hinv]; dsimp only [C₁]; ring
  have hamp_le_exp : (M * (K : ℝ) / ε_n) ^ n ≤ Real.exp (c_star * xn * Real.log xn) := by
    rw [hratio_eq]
    exact pow_mul_rpow_le_exp_mul_log hn_pos hC₁_pos hβ_pos hD_ge_one hAn_ge_two hAn_ge_n1
      hxn_ge_An
  have hη₀_le : η₀ ≤ (M * (K : ℝ) / ε_n) ^ n * ‖f xn‖ := by
    have hpow_nonneg : 0 ≤ (M * (K : ℝ) / ε_n) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hvn_bound hpow_nonneg
    have hcancel : (M * (K : ℝ) / ε_n) ^ n * (η₀ * (ε_n / (M * (K : ℝ))) ^ n) = η₀ := by
      calc (M * (K : ℝ) / ε_n) ^ n * (η₀ * (ε_n / (M * (K : ℝ))) ^ n)
          = η₀ * ((M * (K : ℝ) / ε_n) * (ε_n / (M * (K : ℝ)))) ^ n := by rw [mul_pow]; ring
        _ = η₀ := by
            rw [div_mul_div_cancel₀ hε_n_pos.ne', div_self (mul_pos hM hK_real).ne',
              one_pow, mul_one]
    rwa [hcancel] at hmul
  have hη₀_lt : (M * (K : ℝ) / ε_n) ^ n * ‖f xn‖ < η₀ :=
    (mul_le_mul_of_nonneg_right hamp_le_exp (norm_nonneg _)).trans_lt
      (by rwa [mul_comm])
  exact lt_irrefl η₀ (hη₀_le.trans_lt hη₀_lt)

/-! ### Bownik–Speegle one-sided super-log-exponential HRT theorems -/

/-- **Bownik–Speegle one-sided super-log-exponential Gabor independence theorem**:
for any nonzero window `f ∈ L²(ℝ, ℂ)` satisfying
`lim_{x → +∞} ‖f x‖ * exp (c * x * log x) = 0` for every `c > 0`, and any injective phase-space
family `z : ι → ℝ × ℝ`, the symmetric Heisenberg–Weyl shifts `weylShiftLp (z i) (hf.toLp f)` are
linearly independent over `ℂ` in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_weylShiftLp_of_superlog_decay {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hne : hf.toLp f ≠ 0)
    (hdecay : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (c * x * Real.log x)) Filter.atTop (nhds 0)) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) (hf.toLp f)) := by
  classical
  rw [linearIndependent_iff']
  by_contra! hdep
  obtain ⟨s₀, c₀, hsum₀, i₀, hi₀s₀, hc₀_ne⟩ := hdep
  let s : Finset ι := s₀.filter (fun i ↦ c₀ i ≠ 0)
  have hs_nonempty : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀s₀, hc₀_ne⟩⟩
  have hc_ne : ∀ i ∈ s, c₀ i ≠ 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hsum : ∑ i ∈ s, c₀ i • weylShiftLp (z i) (hf.toLp f) = 0 := by
    rw [← hsum₀]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i his₀ his ↦ ?_
    have hci : c₀ i = 0 := by
      by_contra hne_ci
      exact his (Finset.mem_filter.mpr ⟨his₀, hne_ci⟩)
    rw [hci, zero_smul]
  let d : ι → ℂ := fun i ↦ c₀ i * Complex.exp (-(Real.pi * Complex.I * (z i).1 * (z i).2))
  have hd_ne : ∀ i ∈ s, d i ≠ 0 :=
    fun i hi ↦ mul_ne_zero (hc_ne i hi) (Complex.exp_ne_zero _)
  have hae_zero : ∀ᵐ t : ℝ ∂volume,
      ∑ i ∈ s, d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * t) *
        f (t - (z i).1) = 0 :=
    ae_sum_phase_mul_shift_eq_zero s c₀ z hf hsum
  let A : Finset ℝ := s.image (fun i ↦ (z i).1)
  have hA_nonempty : A.Nonempty := hs_nonempty.image _
  have hfiber_sum : ∀ t : ℝ,
      ∑ i ∈ s, d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * t) * f (t - (z i).1) =
        ∑ a ∈ A, (∑ i ∈ s.filter (fun i ↦ (z i).1 = a),
          d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * t)) * f (t - a) := by
    intro t
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun i hi ↦ Finset.mem_image_of_mem (fun j ↦ (z j).1) hi)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rcases le_or_gt A.card 1 with hcard1 | hcard2
  · have hcard_eq : A.card = 1 :=
      le_antisymm hcard1 (Finset.card_pos.mpr hA_nonempty)
    obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hcard_eq
    have ha₀_mem : a₀ ∈ A := by rw [ha₀_eq]; exact Finset.mem_singleton_self a₀
    obtain ⟨m, coeff, freq, hfreq, hcoeff, hP⟩ :=
      exists_trigPoly_eq_fiber_sum hinj hd_ne (Finset.mem_image.mp ha₀_mem) a₀
    have hae_shift : ∀ᵐ y : ℝ ∂volume,
        ∑ i ∈ s, d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * ((y + a₀ : ℝ) : ℂ)) *
          f ((y + a₀) - (z i).1) = 0 :=
      (measurePreserving_add_right volume a₀).quasiMeasurePreserving.tendsto_ae.eventually hae_zero
    have hae_P_ne : ∀ᵐ y : ℝ ∂volume, trigPoly coeff freq y ≠ 0 :=
      ae_iff.mpr (by simpa using measure_trigPoly_eq_zero hfreq hcoeff)
    have hae_f_zero : f =ᵐ[volume] 0 := by
      filter_upwards [hae_shift, hae_P_ne] with y hy hPy
      rw [Pi.zero_apply]
      rw [hfiber_sum (y + a₀), ha₀_eq, Finset.sum_singleton, add_sub_cancel_right, ← hP y] at hy
      exact (mul_eq_zero.mp hy).resolve_left hPy
    exact hne (Lp.ext (hf.coeFn_toLp.trans (hae_f_zero.trans (Lp.coeFn_zero ℂ 2 volume).symm)))
  · let a_max : ℝ := A.max' hA_nonempty
    have ha_max_mem : a_max ∈ A := A.max'_mem hA_nonempty
    obtain ⟨m, coeff, freq, hfreq, hcoeff, hR⟩ :=
      exists_trigPoly_eq_fiber_sum hinj hd_ne (Finset.mem_image.mp ha_max_mem) a_max
    let A' : Finset ℝ := A.erase a_max
    let K : ℕ := A'.card
    have hK_pos : 0 < K := by
      have hcardA' : A'.card = A.card - 1 := Finset.card_erase_of_mem ha_max_mem
      omega
    let eA : Fin K ≃ A' := A'.equivFin.symm
    let γ : Fin K → ℝ := fun k ↦ a_max - (eA k : ℝ)
    have hγ_pos : ∀ k : Fin K, 0 < γ k := by
      intro k
      have hk_mem : (eA k : ℝ) ∈ A' := (eA k).2
      have hk_ne : (eA k : ℝ) ≠ a_max := (Finset.mem_erase.mp hk_mem).1
      have hk_le : (eA k : ℝ) ≤ a_max := A.le_max' _ (Finset.mem_erase.mp hk_mem).2
      have hk_lt : (eA k : ℝ) < a_max := lt_of_le_of_ne hk_le hk_ne
      dsimp only [γ]
      linarith
    let M : ℝ := 1 + ∑ i ∈ s, ‖d i‖
    have hM_pos : 0 < M :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hae_shift : ∀ᵐ y : ℝ ∂volume,
        ∑ i ∈ s, d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * ((y + a_max : ℝ) : ℂ)) *
          f ((y + a_max) - (z i).1) = 0 :=
      (measurePreserving_add_right volume a_max).quasiMeasurePreserving.tendsto_ae.eventually
        hae_zero
    have hrec_ae : ∀ᵐ y : ℝ ∂volume,
        ‖trigPoly coeff freq y‖ * ‖f y‖ ≤ M * ∑ k : Fin K, ‖f (y + γ k)‖ := by
      filter_upwards [hae_shift] with y hy
      rw [hfiber_sum (y + a_max), ← Finset.insert_erase ha_max_mem,
        Finset.sum_insert (Finset.notMem_erase a_max A), add_sub_cancel_right, ← hR y] at hy
      let Q : ℝ → ℂ := fun a ↦
        ∑ i ∈ s.filter (fun i ↦ (z i).1 = a),
          d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * ((y + a_max : ℝ) : ℂ))
      have heq_neg : trigPoly coeff freq y * f y = -∑ a ∈ A', Q a * f (y + a_max - a) :=
        eq_neg_of_add_eq_zero_left hy
      have hcoef_le : ∀ a : ℝ, ‖Q a‖ ≤ M := by
        intro a
        calc ‖Q a‖
            ≤ ∑ i ∈ s.filter (fun i ↦ (z i).1 = a),
                ‖d i * Complex.exp (2 * Real.pi * Complex.I * (z i).2 * ((y + a_max : ℝ) : ℂ))‖ :=
              norm_sum_le _ _
          _ = ∑ i ∈ s.filter (fun i ↦ (z i).1 = a), ‖d i‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_mul, norm_exp_two_pi_I_mul_real (z i).2 (y + a_max), mul_one]
          _ ≤ ∑ i ∈ s, ‖d i‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ norm_nonneg _
          _ ≤ M := by dsimp only [M]; linarith
      calc ‖trigPoly coeff freq y‖ * ‖f y‖
          = ‖trigPoly coeff freq y * f y‖ := (norm_mul _ _).symm
        _ = ‖∑ a ∈ A', Q a * f (y + a_max - a)‖ := by rw [heq_neg, norm_neg]
        _ ≤ ∑ a ∈ A', ‖Q a * f (y + a_max - a)‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ A', M * ‖f (y + a_max - a)‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hcoef_le a) (norm_nonneg _)
        _ = ∑ k : Fin K, M * ‖f (y + γ k)‖ := by
            rw [← Finset.sum_coe_sort A']
            refine Fintype.sum_equiv eA.symm _ _ fun a ↦ ?_
            simp only [Equiv.apply_symm_apply, γ]
            rw [show y + a_max - (a : ℝ) = y + (a_max - (a : ℝ)) by ring]
        _ = M * ∑ k : Fin K, ‖f (y + γ k)‖ := (Finset.mul_sum _ _ _).symm
    exact contradiction_of_recurrence_and_superlog_decay hK_pos hγ_pos hfreq hcoeff hf hne
      hM_pos hrec_ae hdecay

/-- Asymmetric time-frequency shift (`M_ω T_x`) formulation of the Bownik–Speegle one-sided
super-log-exponential Gabor independence theorem on `L²(ℝ, ℂ)`. -/
theorem linearIndependent_timeFreqShiftLp_of_superlog_decay {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hne : hf.toLp f ≠ 0)
    (hdecay : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (c * x * Real.log x)) Filter.atTop (nhds 0)) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 (hf.toLp f)) :=
  (linearIndependent_weylShiftLp_iff_timeFreqShiftLp z (hf.toLp f)).mp
    (linearIndependent_weylShiftLp_of_superlog_decay hinj hf hne hdecay)

/-- Pointwise symmetric Heisenberg–Weyl shift formulation of the Bownik–Speegle theorem for any
nonzero continuous square-integrable window `f : ℝ → ℂ` with one-sided super-log-exponential
right-tail decay. -/
theorem linearIndependent_weylShiftFun_of_superlog_decay {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) {f : ℝ → ℂ} (hcont : Continuous f)
    (hf : MemLp f 2 volume) (hne : f ≠ 0)
    (hdecay : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (c * x * Real.log x)) Filter.atTop (nhds 0)) :
    LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) f) :=
  (linearIndependent_weylShiftLp_toLp_iff z hcont hf).mp
    (linearIndependent_weylShiftLp_of_superlog_decay hinj hf
      ((toLp_ne_zero_iff_ne_zero hcont hf).mpr hne) hdecay)

/-- Pointwise asymmetric time-frequency shift formulation of the Bownik–Speegle theorem for any
nonzero continuous square-integrable window `f : ℝ → ℂ` with one-sided super-log-exponential
right-tail decay. -/
theorem linearIndependent_timeFreqShiftFun_of_superlog_decay {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) {f : ℝ → ℂ} (hcont : Continuous f)
    (hf : MemLp f 2 volume) (hne : f ≠ 0)
    (hdecay : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (c * x * Real.log x)) Filter.atTop (nhds 0)) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 f) :=
  (linearIndependent_weylShiftFun_iff_timeFreqShiftFun z f).mp
    (linearIndependent_weylShiftFun_of_superlog_decay hinj hcont hf hne hdecay)

/-- Symmetric left-tail counterpart of `linearIndependent_weylShiftLp_of_superlog_decay`: if a
nonzero `f ∈ L²(ℝ, ℂ)` satisfies `lim_{x → +∞} ‖f (-x)‖ * exp (c * x * log x) = 0` for every
`c > 0`, then `weylShiftLp (z i) (hf.toLp f)` is linearly independent for every injective
`z : ι → ℝ × ℝ`. -/
theorem linearIndependent_weylShiftLp_of_superlog_decay_neg {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hne : hf.toLp f ≠ 0)
    (hdecay : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun x : ℝ ↦ ‖f (-x)‖ * Real.exp (c * x * Real.log x))
        Filter.atTop (nhds 0)) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) (hf.toLp f)) := by
  have hc1 : (-1 : ℝ) ≠ 0 := by norm_num
  let U := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) hc1
  let f_neg : ℝ → ℂ := fun x ↦ f (-x)
  have hf_neg : MemLp f_neg 2 volume :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hU_eq : U (hf.toLp f) = hf_neg.toLp f_neg := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) hc1 (hf.toLp f),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,
      hf_neg.coeFn_toLp] with x hx1 hx2 hx3
    have hx2' : (hf.toLp f : ℝ → ℂ) (-x) = f (-x) := hx2
    rw [hx1, hx3]
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, smul_eq_mul, neg_one_mul]
    exact hx2'
  have hf_neg_ne : hf_neg.toLp f_neg ≠ 0 := by
    rw [← hU_eq]
    exact fun h0 ↦ hne (U.injective (h0.trans (map_zero U).symm))
  have hinj_neg : Function.Injective (fun i ↦ ((z i).1 / (-1), (-1) * (z i).2)) := by
    intro i j hij
    rw [Prod.mk.injEq, div_neg, div_one, div_neg, div_one, neg_one_mul, neg_one_mul,
      neg_inj, neg_inj] at hij
    exact hinj (Prod.ext hij.1 hij.2)
  have hli_neg : LinearIndependent ℂ
      (fun i ↦ weylShiftLp ((z i).1 / (-1), (-1) * (z i).2) (U (hf.toLp f))) := by
    rw [hU_eq]
    exact linearIndependent_weylShiftLp_of_superlog_decay hinj_neg hf_neg hf_neg_ne hdecay
  have heq : (fun i ↦ U (weylShiftLp (z i) (hf.toLp f))) =
      fun i ↦ weylShiftLp ((z i).1 / (-1), (-1) * (z i).2) (U (hf.toLp f)) :=
    funext fun i ↦ dilateLinearIsometryEquiv_weylShiftLp hc1 (z i) (hf.toLp f)
  rw [← heq] at hli_neg
  rw [linearIndependent_iff'] at hli_neg ⊢
  intro s g hsum i hi
  refine hli_neg s g ?_ i hi
  rw [← map_zero U, ← hsum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (map_smul U (g j) _).symm

/-- Any nonzero window `f ∈ L²(ℝ, ℂ)` vanishing eventually near `+∞` (in particular, any nonzero
square-integrable function supported in `(-∞, R]`) has linearly independent Weyl shifts for every
injective phase-space configuration `z : ι → ℝ × ℝ`. -/
theorem linearIndependent_weylShiftLp_of_eventually_eq_zero_atTop {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (hne : hf.toLp f ≠ 0)
    (hev : ∀ᶠ x : ℝ in Filter.atTop, f x = 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) (hf.toLp f)) := by
  refine linearIndependent_weylShiftLp_of_superlog_decay hinj hf hne fun c _ ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with x hx
  simp [hx]

/-- Concrete discontinuous `L²(ℝ)` benchmark witness: for every injective phase-space family
`z : ι → ℝ × ℝ`, the Weyl shifts of the unit-interval indicator `indicatorConstLp 2` on `[0, 1]`
(which has no continuous representative and lies outside every smooth Gelfand–Shilov class) are
linearly independent in `L²(ℝ, ℂ)`. -/
theorem linearIndependent_weylShiftLp_indicator_Icc_zero_one {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) :
    LinearIndependent ℂ
      (fun i ↦ weylShiftLp (z i)
        (indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℂ))) := by
  let ind : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hf : MemLp ind 2 volume :=
    memLp_indicator_const 2
      (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)).nullMeasurableSet (1 : ℂ)
      (Or.inr hfin)
  let gLp : Lp ℂ 2 volume := indicatorConstLp 2 measurableSet_Icc hfin (1 : ℂ)
  have hg_eq : gLp = hf.toLp ind :=
    Lp.ext (indicatorConstLp_coeFn.trans hf.coeFn_toLp.symm)
  have hne : hf.toLp ind ≠ 0 := by
    rw [← hg_eq]
    intro h0
    have hnorm : ‖gLp‖ = 1 := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      simp [Measure.real, Real.volume_Icc]
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  change LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) gLp)
  rw [hg_eq]
  refine linearIndependent_weylShiftLp_of_eventually_eq_zero_atTop hinj hf hne ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact Set.indicator_of_notMem (fun hmem ↦ by linarith [hmem.2]) _

/-- Sharpness of `hne : f ≠ 0`: on any nonempty index type `ι`, the pointwise Weyl shifts of `0`
are linearly dependent over `ℂ`. -/
theorem not_linearIndependent_weylShiftFun_zero {ι : Type*} [Nonempty ι] (z : ι → ℝ × ℝ) :
    ¬ LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) (0 : ℝ → ℂ)) := by
  have heq : (fun i ↦ weylShiftFun (z i) (0 : ℝ → ℂ)) = 0 := by
    funext i t; simp [weylShiftFun_apply]
  rw [heq, linearIndependent_zero_iff]
  exact not_isEmpty_of_nonempty ι

/-- Sharpness of `hinj : Function.Injective z`: if `z : ι → ℝ × ℝ` is not injective, then
`weylShiftFun (z i) g` fails linear independence for every `g : ℝ → ℂ`. -/
theorem not_linearIndependent_weylShiftFun_of_not_injective {ι : Type*} {z : ι → ℝ × ℝ}
    (hz : ¬ Function.Injective z) (g : ℝ → ℂ) :
    ¬ LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) g) :=
  fun hlin ↦ hz fun _ _ hij ↦ hlin.injective (congrArg (fun p ↦ weylShiftFun p g) hij)

end PaperLib.Gabor

namespace PaperLib.GelfandShilov

/-! ### Sub-threshold Gelfand–Shilov Gabor independence (`s < 1 ∨ σ < 1`) -/

/-- **Universal Gabor independence below the critical `(1, 1)` Roumieu Gelfand–Shilov endpoint**:
if `s < 1` or `σ < 1`, then for every nonzero `f ∈ 𝓢_s^σ(ℝ)` and every injective phase-space
family `z : ι → ℝ × ℝ`, the unitary `L²(ℝ, ℂ)` Weyl shifts `weylShiftLp (z i) (hf.memLp_two.toLp f)`
are linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftLp_of_lt_one {s σ : ℝ} (h : s < 1 ∨ σ < 1)
    {f : ℝ → ℂ} (hf : MemRoumieu s σ f) (hne : f ≠ 0)
    {ι : Type*} {z : ι → ℝ × ℝ} (hinj : Function.Injective z) :
    LinearIndependent ℂ (fun i ↦ Gabor.weylShiftLp (z i) (hf.memLp_two.toLp f)) := by
  have htoLp_ne : hf.memLp_two.toLp f ≠ 0 :=
    (Gabor.toLp_ne_zero_iff_ne_zero hf.continuous hf.memLp_two).mpr hne
  rcases h with hs | hσ
  · exact Gabor.linearIndependent_weylShiftLp_of_superlog_decay hinj hf.memLp_two htoLp_ne
      fun _ hc ↦ hf.tendsto_norm_mul_exp_mul_log_of_lt_one hs hc
  · rw [← Gabor.linearIndependent_weylShiftLp_fourierTransform_iff z (hf.memLp_two.toLp f)]
    let hF_mem : MemLp (𝓕 f) 2 volume := hf.integrable.memLp_fourier_two hf.memLp_two
    have hF_eq : Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) = hF_mem.toLp (𝓕 f) :=
      Lp.ext ((hf.integrable.coeFn_fourier_toLp hf.memLp_two).trans hF_mem.coeFn_toLp.symm)
    have hF_ne : hF_mem.toLp (𝓕 f) ≠ 0 := by
      rw [← hF_eq]
      exact fun h0 ↦ htoLp_ne ((Lp.fourierTransformₗᵢ ℝ ℂ).injective
        (h0.trans (map_zero (Lp.fourierTransformₗᵢ ℝ ℂ)).symm))
    have hinj_dual : Function.Injective (fun i ↦ ((z i).2, -(z i).1)) := by
      intro i j hij
      rw [Prod.mk.injEq, neg_inj] at hij
      exact hinj (Prod.ext hij.2 hij.1)
    rw [hF_eq]
    exact Gabor.linearIndependent_weylShiftLp_of_superlog_decay hinj_dual hF_mem hF_ne
      fun _ hc ↦ hf.tendsto_norm_fourier_mul_exp_mul_log_of_lt_one hσ hc

/-- Pointwise symmetric Weyl-shift linear independence in `ℝ → ℂ` for every nonzero
`f ∈ 𝓢_s^σ(ℝ)` when `s < 1` or `σ < 1` and every injective `z : ι → ℝ × ℝ`. -/
theorem linearIndependent_weylShiftFun_of_lt_one {s σ : ℝ} (h : s < 1 ∨ σ < 1)
    {f : ℝ → ℂ} (hf : MemRoumieu s σ f) (hne : f ≠ 0)
    {ι : Type*} {z : ι → ℝ × ℝ} (hinj : Function.Injective z) :
    LinearIndependent ℂ (fun i ↦ Gabor.weylShiftFun (z i) f) :=
  (Gabor.linearIndependent_weylShiftLp_toLp_iff z hf.continuous hf.memLp_two).mp
    (linearIndependent_weylShiftLp_of_lt_one h hf hne hinj)

/-- Unitary `L²(ℝ, ℂ)` asymmetric time-frequency shift (`M_ω T_x`) linear independence for every
nonzero `f ∈ 𝓢_s^σ(ℝ)` when `s < 1` or `σ < 1` and every injective `z : ι → ℝ × ℝ`. -/
theorem linearIndependent_timeFreqShiftLp_of_lt_one {s σ : ℝ} (h : s < 1 ∨ σ < 1)
    {f : ℝ → ℂ} (hf : MemRoumieu s σ f) (hne : f ≠ 0)
    {ι : Type*} {z : ι → ℝ × ℝ} (hinj : Function.Injective z) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 (hf.memLp_two.toLp f)) :=
  (Gabor.linearIndependent_weylShiftLp_iff_timeFreqShiftLp z (hf.memLp_two.toLp f)).mp
    (linearIndependent_weylShiftLp_of_lt_one h hf hne hinj)

/-- Pointwise asymmetric time-frequency shift (`M_ω T_x`) linear independence in `ℝ → ℂ` for every
nonzero `f ∈ 𝓢_s^σ(ℝ)` when `s < 1` or `σ < 1` and every injective `z : ι → ℝ × ℝ`. -/
theorem linearIndependent_timeFreqShiftFun_of_lt_one {s σ : ℝ} (h : s < 1 ∨ σ < 1)
    {f : ℝ → ℂ} (hf : MemRoumieu s σ f) (hne : f ≠ 0)
    {ι : Type*} {z : ι → ℝ × ℝ} (hinj : Function.Injective z) :
    LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 f) :=
  (Gabor.linearIndependent_weylShiftFun_iff_timeFreqShiftFun z f).mp
    (linearIndependent_weylShiftFun_of_lt_one h hf hne hinj)

/-! ### Gaussian benchmark witnesses -/

private lemma exp_neg_sq_ne_zero : (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) ≠ 0 := by
  intro h; have h0 := congrFun h 0; simp at h0

/-- Concrete sub-threshold Roumieu witness (`s = σ = 1 / 2 < 1`): for every injective phase-space
family `z : ι → ℝ × ℝ`, the `L²(ℝ, ℂ)` Heisenberg–Weyl shifts of the Gaussian
`x ↦ exp (-x ^ 2)` are linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftLp_exp_neg_sq {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) :
    LinearIndependent ℂ
      (fun i ↦ Gabor.weylShiftLp (z i)
        (memRoumieu_exp_neg_sq_half.memLp_two.toLp
          (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)))) :=
  linearIndependent_weylShiftLp_of_lt_one (Or.inl (by norm_num))
    memRoumieu_exp_neg_sq_half exp_neg_sq_ne_zero hinj

/-- Pointwise Gaussian Gabor linear independence: for every injective phase-space family
`z : ι → ℝ × ℝ`, the symmetric Weyl shifts `weylShiftFun (z i) (fun x ↦ exp (-x ^ 2))` are linearly
independent over `ℂ` in `ℝ → ℂ`. -/
theorem linearIndependent_weylShiftFun_exp_neg_sq {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) :
    LinearIndependent ℂ
      (fun i ↦ Gabor.weylShiftFun (z i) (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2))) :=
  linearIndependent_weylShiftFun_of_lt_one (Or.inl (by norm_num))
    memRoumieu_exp_neg_sq_half exp_neg_sq_ne_zero hinj

/-- Pointwise Gaussian time-frequency shift linear independence for every injective phase-space
family `z : ι → ℝ × ℝ`. -/
theorem linearIndependent_timeFreqShiftFun_exp_neg_sq {ι : Type*} {z : ι → ℝ × ℝ}
    (hinj : Function.Injective z) :
    LinearIndependent ℂ
      (fun i ↦ timeFreqShiftFun (z i).1 (z i).2
        (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2))) :=
  linearIndependent_timeFreqShiftFun_of_lt_one (Or.inl (by norm_num))
    memRoumieu_exp_neg_sq_half exp_neg_sq_ne_zero hinj

/-- Explicit four-point non-collinear benchmark: the Gaussian `x ↦ exp (-x ^ 2)` has linearly
independent Weyl shifts along the four vertices `(0, 0), (1, 0), (0, 1), (1, 1)` of the unit
phase-space square. -/
theorem linearIndependent_weylShiftFun_exp_neg_sq_unit_square :
    LinearIndependent ℂ
      (fun k : Fin 4 ↦
        Gabor.weylShiftFun (![(0, 0), (1, 0), (0, 1), (1, 1)] k)
          (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2))) := by
  refine linearIndependent_weylShiftFun_exp_neg_sq ?_
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

end PaperLib.GelfandShilov
