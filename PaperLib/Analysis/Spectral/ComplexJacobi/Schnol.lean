module

public import PaperLib.Analysis.Spectral.ComplexJacobi.Basic

import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Berezanskii–Schnol Theorem for Complex-Hopping Whole-Line Jacobi Operators

This module establishes the Berezanskii–Schnol theorem for arbitrary (possibly singular) bounded
complex-hopping whole-line Jacobi operators $J_{a,b}$ on $\ell^2(\mathbb{Z}; \mathbb{C})$:
every spectral value lies in the closure of the set of generalized eigenvalues admitting a
nonzero polynomially bounded formal solution of $\tau_{a,b}\psi = E\psi$.

Because the hopping sequence $a \in \ell^\infty(\mathbb{Z}; \mathbb{C})$ may vanish at arbitrary
sites (including $a = 0$), the two-site spectral measure $\mu_{\delta_0} + \mu_{\delta_1}$ does
not necessarily dominate all spectral measures. Instead, we form the universal finite dominating
spectral measure
$$\mu := \sum_{k \in \mathbb{Z}} (1 + |k|)^{-2} \, P.\mathrm{diag}(\delta_k),$$
differentiate the polarized matrix elements $\langle \delta_n, P(\cdot)\delta_k\rangle$ with
respect to $\mu$ via Radon–Nikodym derivatives, and prove via Cauchy–Schwarz and full support of
the spectral measure that $\mu$-almost every $E \in \mathbb{R}$ is a generalized eigenvalue with
a linearly bounded formal eigenfunction, yielding
$\sigma(J_{a,b}) \subseteq \overline{\mathcal{E}_g(J_{a,b})}$.

## Main declarations

- `ComplexJacobi.IsPolyBounded`, `ComplexJacobi.isPolyBounded_def`,
  `ComplexJacobi.isPolyBounded_iff`, `ComplexJacobi.isPolyBounded_of_linear_bound`:
  polynomial boundedness for whole-line complex sequences $\psi : \mathbb{Z} \to \mathbb{C}$.
- `ComplexJacobi.generalizedEigenvalues`, `ComplexJacobi.generalizedEigenvalues_def`,
  `ComplexJacobi.mem_generalizedEigenvalues_iff`:
  set of generalized eigenvalues of the formal difference expression `complexFormalDiff a b`.
- `ComplexJacobi.spectrum_complexJacobiOp_subset_closure_generalizedEigenvalues`:
  Berezanskii–Schnol inclusion
  `spectrum ℂ (complexJacobiOp a b) ⊆ closure (generalizedEigenvalues a b)` for arbitrary
  `a : lp (fun _ : ℤ ↦ ℂ) ⊤` and `b : lp (fun _ : ℤ ↦ ℝ) ⊤`.
- `ComplexJacobi.isPolyBounded_const_one`, `ComplexJacobi.not_isPolyBounded_two_pow`,
  `ComplexJacobi.zero_mem_generalizedEigenvalues_imaginary`,
  `ComplexJacobi.zero_mem_generalizedEigenvalues_zero`:
  examples for polynomial boundedness and generalized eigenvalues, including non-real
  hopping and the zero operator.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ComplexJacobi

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2

/-! ### Polynomially Bounded Sequences and Generalized Eigenvalues -/

/-- A whole-line complex sequence $\psi : \mathbb{Z} \to \mathbb{C}$ is *polynomially bounded*
if there exist $C \ge 0$ and $d \in \mathbb{N}$ such that
$\|\psi_n\| \le C (1 + |n|)^d$ for all $n \in \mathbb{Z}$. -/
def IsPolyBounded (ψ : ℤ → ℂ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℤ, ‖ψ n‖ ≤ C * (1 + |(n : ℝ)|) ^ d

/-- Definitional equality for `IsPolyBounded`. -/
lemma isPolyBounded_def (ψ : ℤ → ℂ) :
    IsPolyBounded ψ =
      (∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℤ, ‖ψ n‖ ≤ C * (1 + |(n : ℝ)|) ^ d) := by rfl

/-- Characterization of polynomial boundedness `IsPolyBounded ψ`. -/
lemma isPolyBounded_iff (ψ : ℤ → ℂ) :
    IsPolyBounded ψ ↔
      ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℤ, ‖ψ n‖ ≤ C * (1 + |(n : ℝ)|) ^ d := by rfl

/-- Any linearly bounded sequence $\psi : \mathbb{Z} \to \mathbb{C}$ is polynomially bounded. -/
lemma isPolyBounded_of_linear_bound {ψ : ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℤ, ‖ψ n‖ ≤ C * (1 + |(n : ℝ)|)) : IsPolyBounded ψ :=
  ⟨C, 1, hC, fun n ↦ by simpa only [pow_one] using h n⟩

/-- The set $\mathcal{E}_g(a, b) \subseteq \mathbb{C}$ of *generalized eigenvalues* of the formal
complex-hopping Jacobi expression $\tau_{a,b}$: scalars $E \in \mathbb{C}$ admitting a nonzero
polynomially bounded formal solution $\psi : \mathbb{Z} \to \mathbb{C}$ of
$\tau_{a,b}\psi = E\psi$. -/
def generalizedEigenvalues (a : ℤ → ℂ) (b : ℤ → ℝ) : Set ℂ :=
  {E : ℂ | ∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ IsPolyBounded ψ ∧ ∀ n : ℤ, complexFormalDiff a b ψ n = E * ψ n}

/-- Definitional equality for `generalizedEigenvalues`. -/
lemma generalizedEigenvalues_def (a : ℤ → ℂ) (b : ℤ → ℝ) :
    generalizedEigenvalues a b =
      {E : ℂ | ∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ IsPolyBounded ψ ∧
        ∀ n : ℤ, complexFormalDiff a b ψ n = E * ψ n} := by rfl

/-- Membership characterization for `generalizedEigenvalues a b`. -/
lemma mem_generalizedEigenvalues_iff {a : ℤ → ℂ} {b : ℤ → ℝ} {E : ℂ} :
    E ∈ generalizedEigenvalues a b ↔
      ∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ IsPolyBounded ψ ∧
        ∀ n : ℤ, complexFormalDiff a b ψ n = E * ψ n := by rfl

/-! ### Private Helpers for Berezanskii–Schnol -/

private abbrev basisVec (n : ℤ) : ℓ²ℤ := lp.single 2 n (1 : ℂ)

private lemma norm_basisVec (n : ℤ) : ‖basisVec n‖ = 1 := by
  simp [basisVec]

private lemma nontrivial_l2 : Nontrivial ℓ²ℤ :=
  ⟨⟨basisVec 0, 0, fun h ↦ by simpa [basisVec] using congrArg (fun v : ℓ²ℤ ↦ v 0) h⟩⟩

private lemma complexJacobiOp_basisVec (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (n : ℤ) :
    complexJacobiOp a b (basisVec n) =
      a (n - 1) • basisVec (n - 1) + star (a n) • basisVec (n + 1) +
        (b n : ℂ) • basisVec n := by
  ext k
  rw [complexJacobiOp_apply]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec,
    lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp_all <;> omega

private lemma exists_cutoff_symbol (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    let H := complexJacobiOp a b
    let hH := isSelfAdjoint_complexJacobiOp a b
    ∃ g₀ : TauCeti.BoundedBorelFunction ℝ,
      (H.realSpectralPVM hH).integral g₀ = H ∧
      ∀ E : ℝ, E ∈ Icc (-‖H‖) ‖H‖ → g₀ E = (E : ℂ) := by
  intro H hH
  have := hH.isStarNormal
  let f₀ : ℝ → ℂ := (Icc (-‖H‖) ‖H‖).indicator fun x : ℝ ↦ (x : ℂ)
  have hf₀_meas : Measurable f₀ :=
    Complex.continuous_ofReal.measurable.indicator measurableSet_Icc
  have hf₀_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖f₀ x‖ ≤ M := by
    refine ⟨‖H‖, norm_nonneg H, fun x ↦ ?_⟩
    by_cases hx : x ∈ Icc (-‖H‖) ‖H‖
    · simp only [f₀, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 hx
    · simp [f₀, indicator_of_notMem hx, norm_nonneg H]
  let g₀ : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction f₀ hf₀_meas hf₀_bound
  refine ⟨g₀, ?_, fun E hE ↦ ?_⟩
  · rw [H.integral_realSpectralPVM hH g₀]
    have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
        (fun z : spectrum ℂ H ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtype_coe) g₀ =
        TauCeti.BoundedBorelFunction.ofContinuousMap
          ((ContinuousMap.id ℂ).restrict (spectrum ℂ H)) := by
      ext z
      have hnorm : |(z : ℂ).re| ≤ ‖H‖ := by
        have := nontrivial_l2
        exact (Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2)
      have hzIcc : (z : ℂ).re ∈ Icc (-‖H‖) ‖H‖ := abs_le.1 hnorm
      rw [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
        TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
        ContinuousMap.id_apply]
      dsimp only [g₀]
      rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
      simpa only [f₀, indicator_of_mem hzIcc] using (hH.mem_spectrum_eq_re z.2).symm
    exact (congrArg H.borelCalculus hcomp).trans H.borelCalculus_restrict_id
  · dsimp only [g₀]
    rw [TauCeti.BoundedBorelFunction.ofFunction_apply]
    exact indicator_of_mem hE _

private lemma realSpectralPVM_diag_compl_norm_eq_zero (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : ℓ²ℤ) :
    ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag ψ
      (Icc (-‖complexJacobiOp a b‖) ‖complexJacobiOp a b‖)ᶜ = 0 := by
  have := nontrivial_l2
  let H := complexJacobiOp a b
  have hH : IsSelfAdjoint H := isSelfAdjoint_complexJacobiOp a b
  have := hH.isStarNormal
  have hκ : Measurable (fun z : spectrum ℂ H ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [H.realSpectralPVM_diag hH ψ, Measure.map_apply hκ measurableSet_Icc.compl]
  have hempty : ((fun z : spectrum ℂ H ↦ (z : ℂ).re) ⁻¹' (Icc (-‖H‖) ‖H‖)ᶜ) = ∅ := by
    ext z
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
    exact abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (spectrum.norm_le_norm_of_mem z.2))
  rw [hempty, measure_empty]

private lemma ae_nonneg_of_forall_setIntegral_nonneg {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf : Integrable f μ)
    (hnonneg : ∀ B : Set ℝ, MeasurableSet B → 0 ≤ ∫ E in B, f E ∂μ) :
    ∀ᵐ E ∂μ, 0 ≤ f E := by
  let g := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g μ := hf.congr hfg
  let B : Set ℝ := {E : ℝ | g E < 0}
  have hB_meas : MeasurableSet B := hg_meas measurableSet_Iio
  have hB_zero : μ B = 0 := by
    by_contra hne
    have hB_pos : 0 < μ B := pos_iff_ne_zero.mpr hne
    have hneg_ae : ∀ᵐ E ∂(μ.restrict B), 0 ≤ -g E := by
      rw [ae_restrict_iff' hB_meas]
      exact Eventually.of_forall fun E hEB ↦ by dsimp [B] at hEB; linarith
    have hsup : Function.support (fun E ↦ -g E) ∩ B = B := by
      ext E
      simp only [mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero, and_iff_right_iff_imp]
      intro hEB; exact ne_of_lt hEB
    have hpos_neg : 0 < ∫ E in B, (-g E) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg_ae hneg_ae hg_int.neg.integrableOn).mpr ?_
      rw [Measure.restrict_apply' hB_meas, hsup]
      exact hB_pos
    rw [integral_neg] at hpos_neg
    have hge : 0 ≤ ∫ E in B, g E ∂μ := by
      rw [← setIntegral_congr_ae hB_meas (hfg.mono fun E hE _ ↦ hE)]
      exact hnonneg B hB_meas
    linarith
  have hg_nonneg : ∀ᵐ E ∂μ, 0 ≤ g E := by
    rw [ae_iff]
    have hset : {E : ℝ | ¬0 ≤ g E} = B := by ext E; simp [B, not_le]
    rw [hset]; exact hB_zero
  filter_upwards [hfg, hg_nonneg] with E hE1 hE2
  linarith

private lemma norm_sq_le_of_forall_quad_nonneg {a b : ℝ} {z : ℂ} (hb : 0 ≤ b)
    (hquad : ∀ q : ℚ × ℚ,
      0 ≤ a + 2 * (((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * z).re +
        ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ 2 * b) :
    ‖z‖ ^ 2 ≤ a * b := by
  have hcont : Continuous (fun c : ℂ ↦ a + 2 * (c * z).re + ‖c‖ ^ 2 * b) := by
    fun_prop
  have hall : ∀ c : ℂ, 0 ≤ a + 2 * (c * z).re + ‖c‖ ^ 2 * b := by
    intro c
    have hdense : DenseRange (fun q : ℚ × ℚ ↦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)) := by
      rw [Metric.denseRange_iff]
      intro w r hr
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show w.re - r / 2 < w.re + r / 2 by linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show w.im - r / 2 < w.im + r / 2 by linarith)
      refine ⟨(q1, q2), ?_⟩
      rw [dist_eq_norm]
      have hre : |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).re| < r / 2 := by
        simp [abs_lt]; constructor <;> linarith
      have him : |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).im| < r / 2 := by
        simp [abs_lt]; constructor <;> linarith
      calc ‖w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)‖
          ≤ |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).re| +
            |(w - ((q1 : ℂ) + (q2 : ℂ) * Complex.I)).im| := Complex.norm_le_abs_re_add_abs_im _
        _ < r / 2 + r / 2 := add_lt_add hre him
        _ = r := by ring
    exact hdense.induction_on c (isClosed_le continuous_const hcont) hquad
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have hz0 : ‖z‖ ^ 2 = 0 := by
      by_contra hne
      have hzn_ne : ‖z‖ ≠ 0 := fun h0 ↦ hne (by simp [h0])
      let t : ℝ := (a + 1) / (2 * ‖z‖ ^ 2)
      have hct := hall (-(t : ℂ) * starRingEnd ℂ z)
      have hre : ((-(t : ℂ) * starRingEnd ℂ z) * z).re = -t * ‖z‖ ^ 2 := by
        rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hre, mul_zero, add_zero] at hct
      have ht_val : 2 * (-t * ‖z‖ ^ 2) = -(a + 1) := by
        dsimp only [t]; field_simp [hzn_ne]
      linarith
    rw [hz0, mul_zero]
  · have hct := hall (-(1 / (b : ℂ)) * starRingEnd ℂ z)
    have hre : ((-(1 / (b : ℂ)) * starRingEnd ℂ z) * z).re = -(‖z‖ ^ 2 / b) := by
      rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, one_div, ← Complex.ofReal_inv,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    have hnorm : ‖-(1 / (b : ℂ)) * starRingEnd ℂ z‖ ^ 2 = ‖z‖ ^ 2 / b ^ 2 := by
      rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hb_pos.le,
        RCLike.norm_conj, mul_pow, one_div, inv_pow, div_eq_inv_mul]
    rw [hre, hnorm] at hct
    have hsimpl : a + 2 * -(‖z‖ ^ 2 / b) + ‖z‖ ^ 2 / b ^ 2 * b = (a * b - ‖z‖ ^ 2) / b := by
      field_simp [hb_pos.ne']; ring
    rw [hsimpl] at hct
    have := mul_nonneg hct hb_pos.le
    rw [div_mul_cancel₀ _ hb_pos.ne'] at this
    linarith

private lemma summable_inv_one_add_abs_sq :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-2 : ℝ)) := by
  have hnat : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-2 : ℝ)) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr one_lt_two
    have hp_shift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hp_shift.congr fun k ↦ ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun k ↦ by simp, hnat.congr fun k ↦ by simp⟩

private lemma diag_add_le_two_mul_add {P : TauCeti.ProjValMeasure ℝ ℓ²ℤ} (u v : ℓ²ℤ) :
    P.diag (u + v) ≤ (2 : ℝ≥0∞) • (P.diag u + P.diag v) := by
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  have hu : ‖P.proj B hB u‖ ^ 2 = (P.diag u B).toReal := by
    have h := P.enorm_sq_proj_apply B hB u
    have hfin := P.diag_finite u
    rw [← ENNReal.toReal_ofReal (sq_nonneg ‖P.proj B hB u‖), ← h]
    simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hv : ‖P.proj B hB v‖ ^ 2 = (P.diag v B).toReal := by
    have h := P.enorm_sq_proj_apply B hB v
    have hfin := P.diag_finite v
    rw [← ENNReal.toReal_ofReal (sq_nonneg ‖P.proj B hB v‖), ← h]
    simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have huv : ‖P.proj B hB (u + v)‖ ^ 2 = (P.diag (u + v) B).toReal := by
    have h := P.enorm_sq_proj_apply B hB (u + v)
    have hfin := P.diag_finite (u + v)
    rw [← ENNReal.toReal_ofReal (sq_nonneg ‖P.proj B hB (u + v)‖), ← h]
    simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hpara := parallelogram_law_with_norm ℂ (P.proj B hB u) (P.proj B hB v)
  have hle_real : (P.diag (u + v) B).toReal ≤ 2 * ((P.diag u B).toReal + (P.diag v B).toReal) := by
    rw [← huv, ← hu, ← hv, map_add]
    have h0 : 0 ≤ ‖P.proj B hB u - P.proj B hB v‖ * ‖P.proj B hB u - P.proj B hB v‖ :=
      mul_self_nonneg _
    nlinarith
  have hfin_u := P.diag_finite u
  have hfin_v := P.diag_finite v
  have hfin_uv := P.diag_finite (u + v)
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal ((P.diag u B).toReal + (P.diag v B).toReal) =
      ENNReal.ofReal (2 * ((P.diag u B).toReal + (P.diag v B).toReal)) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), show ENNReal.ofReal 2 = 2 by norm_num]
  simp only [smul_apply, add_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P.diag (u + v)) B),
    ← ENNReal.ofReal_toReal (measure_ne_top (P.diag u) B),
    ← ENNReal.ofReal_toReal (measure_ne_top (P.diag v) B),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, htwo]
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma diag_smul_eq {P : TauCeti.ProjValMeasure ℝ ℓ²ℤ} (c : ℂ) (v : ℓ²ℤ) :
    P.diag (c • v) = (‖c‖ₑ ^ 2) • P.diag v := by
  ext B hB
  rw [smul_apply, smul_eq_mul, ← P.enorm_sq_proj_apply B hB (c • v),
    ← P.enorm_sq_proj_apply B hB v, map_smul, eNorm_smul, mul_pow]

private lemma eq_zero_of_forall_apply_basisVec {T : ℓ²ℤ →L[ℂ] ℓ²ℤ}
    (hT : ∀ k : ℤ, T (basisVec k) = 0) : T = 0 := by
  have hspan : Submodule.span ℂ (Set.range basisVec) ≤ T.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hT k
  have hcl : (Submodule.span ℂ (Set.range basisVec)).topologicalClosure ≤ T.ker :=
    Submodule.topologicalClosure_minimal _ hspan T.isClosed_ker
  have htop : (Submodule.span ℂ (Set.range basisVec)).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro ψ _
    refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top ψ)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun n _ ↦ ?_)
    have hsingle : lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (ψ n) = ψ n • basisVec n := by
      ext m; simp [basisVec, lp.single_apply, Pi.single_apply]
    rw [hsingle]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hmem : ψ ∈ T.ker := hcl (htop ▸ Submodule.mem_top)
  simpa using hmem

/-! ### Private Measure-Theoretic Steps for Berezanskii–Schnol -/

private def univSpectralMeasure (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    Measure ℝ :=
  Measure.sum fun k : ℤ ↦
    ENNReal.ofReal ((1 + |(k : ℝ)|) ^ (-2 : ℝ)) •
      ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag (basisVec k)

private lemma isFiniteMeasure_univSpectralMeasure (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) : IsFiniteMeasure (univSpectralMeasure a b) := by
  refine ⟨?_⟩
  dsimp only [univSpectralMeasure]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℤ,
      (ENNReal.ofReal ((1 + |(k : ℝ)|) ^ (-2 : ℝ)) •
          ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag
            (basisVec k)) Set.univ =
        ENNReal.ofReal ((1 + |(k : ℝ)|) ^ (-2 : ℝ)) := fun k ↦ by
    let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
    have hdiag_univ : P.diag (basisVec k) Set.univ = 1 := by
      rw [← P.enorm_sq_proj_apply Set.univ MeasurableSet.univ (basisVec k), P.proj_univ,
        ContinuousLinearMap.id_apply, ← ofReal_norm, norm_basisVec, ENNReal.ofReal_one, one_pow]
    change (ENNReal.ofReal ((1 + |(k : ℝ)|) ^ (-2 : ℝ)) • P.diag (basisVec k)) Set.univ = _
    rw [smul_apply, smul_eq_mul, hdiag_univ, mul_one]
  rw [tsum_congr hterm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) summable_inv_one_add_abs_sq]
  exact ENNReal.ofReal_lt_top

private lemma ac_diag_basisVec (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (k : ℤ) :
    ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag (basisVec k) ≪
      univSpectralMeasure a b := by
  let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
  let w : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((1 + |(m : ℝ)|) ^ (-2 : ℝ))
  have hw_ne : w k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
  refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
  have hle : w k * P.diag (basisVec k) s ≤ univSpectralMeasure a b s := by
    simpa [univSpectralMeasure, w, P, smul_apply, smul_eq_mul] using
      Measure.le_sum (fun m : ℤ ↦ w m • P.diag (basisVec m)) k s
  have hmul0 : w k * P.diag (basisVec k) s = 0 := le_antisymm (hμs ▸ hle) zero_le
  exact (mul_eq_zero.mp hmul0).resolve_left hw_ne

private lemma ac_diag_comb (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (k n : ℤ) (c : ℂ) :
    ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag
        (basisVec k + c • basisVec n) ≪ univSpectralMeasure a b := by
  let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
  refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
  have h1 : P.diag (basisVec k + c • basisVec n) s ≤
      (2 : ℝ≥0∞) * (P.diag (basisVec k) s + ‖c‖ₑ ^ 2 * P.diag (basisVec n) s) := by
    have hle := diag_add_le_two_mul_add (P := P) (basisVec k) (c • basisVec n) s
    rw [smul_apply, add_apply, diag_smul_eq, smul_apply, smul_eq_mul, smul_eq_mul] at hle
    exact hle
  rw [ac_diag_basisVec a b k hμs, ac_diag_basisVec a b n hμs, mul_zero, add_zero, mul_zero] at h1
  exact le_antisymm h1 zero_le

private def diagRN (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (ψ : ℓ²ℤ) (E : ℝ) : ℝ :=
  (((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag ψ
    |>.rnDeriv (univSpectralMeasure a b) E).toReal

private def polarizedRN (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (n k : ℤ) (E : ℝ) : ℂ :=
  (1 / 4 : ℂ) *
    (((diagRN a b (basisVec k + basisVec n) E : ℂ) +
        Complex.I * (diagRN a b (basisVec k + Complex.I • basisVec n) E : ℂ)) -
      (diagRN a b (basisVec k - basisVec n) E : ℂ) -
      Complex.I * (diagRN a b (basisVec k - Complex.I • basisVec n) E : ℂ))

private lemma ac_diag_sub (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (k n : ℤ) (c : ℂ) :
    ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag
        (basisVec k - c • basisVec n) ≪ univSpectralMeasure a b := by
  simpa only [sub_eq_add_neg, ← neg_smul] using ac_diag_comb a b k n (-c)

private lemma diagRN_nonneg (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (ψ : ℓ²ℤ) (E : ℝ) : 0 ≤ diagRN a b ψ E := ENNReal.toReal_nonneg

private lemma integrable_diagRN {a : lp (fun _ : ℤ ↦ ℂ) ⊤} {b : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {ψ : ℓ²ℤ}
    (hψ : ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag ψ ≪
      univSpectralMeasure a b) :
    Integrable (diagRN a b ψ) (univSpectralMeasure a b) := by
  have := isFiniteMeasure_univSpectralMeasure a b
  have := ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag_finite ψ
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ))
      (((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag ψ) :=
    integrable_const 1
  have h2 : Integrable (fun E ↦ diagRN a b ψ E * 1) (univSpectralMeasure a b) :=
    (integrable_toReal_rnDeriv_mul_iff hψ).mpr h1
  simpa only [mul_one] using h2

private lemma setIntegral_diagRN {a : lp (fun _ : ℤ ↦ ℂ) ⊤} {b : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {ψ : ℓ²ℤ}
    (hψ : ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag ψ ≪
      univSpectralMeasure a b)
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ E in B, diagRN a b ψ E ∂(univSpectralMeasure a b) =
      (((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag ψ B).toReal
    := by
  have := isFiniteMeasure_univSpectralMeasure a b
  have := ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag_finite ψ
  simpa [diagRN, measureReal_def] using
    setIntegral_toReal_rnDeriv_mul hψ (f := fun _ ↦ (1 : ℝ)) hB

private lemma setIntegral_diagRN_mul_bdd {a : lp (fun _ : ℤ ↦ ℂ) ⊤} {b : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {ψ : ℓ²ℤ}
    (hψ : ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag ψ ≪
      univSpectralMeasure a b)
    (f : TauCeti.BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ E in B, (diagRN a b ψ E : ℂ) * f E ∂(univSpectralMeasure a b) =
      ⟪ψ, (((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).integral f *
        ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).proj B hB)
          ψ⟫_ℂ := by
  let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
  have := isFiniteMeasure_univSpectralMeasure a b
  have := P.diag_finite ψ
  let hB_fun : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.indicator B hB 1
  have h1 := setIntegral_rnDeriv_smul hψ (f := fun E ↦ f E) hB
  have h2 : ∫ E in B, f E ∂(P.diag ψ) = ∫ E, (f * hB_fun) E ∂(P.diag ψ) := by
    rw [← integral_indicator hB]
    congr 1; ext E
    by_cases hEB : E ∈ B
    · simp [hB_fun, indicator_of_mem hEB]
    · simp [hB_fun, indicator_of_notMem hEB]
  have h3 : P.integral (f * hB_fun) = P.integral f * P.proj B hB := by
    rw [map_mul, P.integral_indicator hB]
  calc ∫ E in B, (diagRN a b ψ E : ℂ) * f E ∂(univSpectralMeasure a b)
      = ∫ E in B, diagRN a b ψ E • f E ∂(univSpectralMeasure a b) := by
          simp only [Complex.real_smul]
    _ = ∫ E in B, f E ∂(P.diag ψ) := h1
    _ = ∫ E, (f * hB_fun) E ∂(P.diag ψ) := h2
    _ = ⟪ψ, P.integral (f * hB_fun) ψ⟫_ℂ := P.integral_diag_eq_inner_integral (f * hB_fun) ψ
    _ = ⟪ψ, (P.integral f * P.proj B hB) ψ⟫_ℂ := by rw [h3]

private lemma integrable_polarizedRN (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (n k : ℤ) : Integrable (polarizedRN a b n k) (univSpectralMeasure a b) := by
  have hp1 : Integrable (fun E ↦ (diagRN a b (basisVec k + basisVec n) E : ℂ))
      (univSpectralMeasure a b) :=
    (integrable_diagRN (by simpa only [one_smul] using ac_diag_comb a b k n 1)).ofReal
  have hpI : Integrable (fun E ↦ (diagRN a b (basisVec k + Complex.I • basisVec n) E : ℂ))
      (univSpectralMeasure a b) :=
    (integrable_diagRN (ac_diag_comb a b k n Complex.I)).ofReal
  have hm1 : Integrable (fun E ↦ (diagRN a b (basisVec k - basisVec n) E : ℂ))
      (univSpectralMeasure a b) :=
    (integrable_diagRN (by simpa only [one_smul] using ac_diag_sub a b k n 1)).ofReal
  have hmI : Integrable (fun E ↦ (diagRN a b (basisVec k - Complex.I • basisVec n) E : ℂ))
      (univSpectralMeasure a b) :=
    (integrable_diagRN (ac_diag_sub a b k n Complex.I)).ofReal
  exact (((hp1.add (hpI.const_mul Complex.I)).sub hm1).sub
    (hmI.const_mul Complex.I)).const_mul (1 / 4 : ℂ)

private lemma setIntegral_mul_polarizedRN (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (n k : ℤ) (f : TauCeti.BoundedBorelFunction ℝ) (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ E in B, f E * polarizedRN a b n k E ∂(univSpectralMeasure a b) =
      ⟪basisVec n,
        (((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).integral f *
          ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).proj B hB)
            (basisVec k)⟫_ℂ := by
  let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
  let μ := univSpectralMeasure a b
  have h_ac_p1 : P.diag (basisVec k + basisVec n) ≪ μ := by
    simpa only [one_smul] using ac_diag_comb a b k n 1
  have h_ac_m1 : P.diag (basisVec k - basisVec n) ≪ μ := by
    simpa only [one_smul] using ac_diag_sub a b k n 1
  have hfi : ∀ {ψ : ℓ²ℤ}, P.diag ψ ≪ μ →
      IntegrableOn (fun E ↦ (diagRN a b ψ E : ℂ) * f E) B μ := fun {ψ} hψ ↦ by
    have hint : Integrable (fun E ↦ (diagRN a b ψ E : ℂ) * f E) μ := by
      refine ((integrable_diagRN hψ).norm.const_mul ‖f‖).mono' ?_ (Eventually.of_forall fun E ↦ ?_)
      · exact (integrable_diagRN hψ).ofReal.aestronglyMeasurable.mul
          f.measurable.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm E) (norm_nonneg _)
    exact hint.integrableOn
  have hsplit : ∀ E : ℝ, f E * polarizedRN a b n k E =
      (1 / 4 : ℂ) * (((diagRN a b (basisVec k + basisVec n) E : ℂ) * f E +
        Complex.I * ((diagRN a b (basisVec k + Complex.I • basisVec n) E : ℂ) * f E)) -
        (diagRN a b (basisVec k - basisVec n) E : ℂ) * f E -
        Complex.I * ((diagRN a b (basisVec k - Complex.I • basisVec n) E : ℂ) * f E)) :=
    fun E ↦ by dsimp only [polarizedRN]; ring
  simp_rw [hsplit]
  rw [integral_const_mul]
  have hf1 : IntegrableOn (fun E ↦ (diagRN a b (basisVec k + basisVec n) E : ℂ) * f E) B μ :=
    hfi h_ac_p1
  have hf2 : IntegrableOn
      (fun E ↦ Complex.I * ((diagRN a b (basisVec k + Complex.I • basisVec n) E : ℂ) * f E)) B μ :=
    (hfi (ac_diag_comb a b k n Complex.I)).const_mul Complex.I
  have hf3 : IntegrableOn (fun E ↦ (diagRN a b (basisVec k - basisVec n) E : ℂ) * f E) B μ :=
    hfi h_ac_m1
  have hf4 : IntegrableOn
      (fun E ↦ Complex.I * ((diagRN a b (basisVec k - Complex.I • basisVec n) E : ℂ) * f E)) B μ :=
    (hfi (ac_diag_sub a b k n Complex.I)).const_mul Complex.I
  have h12 : IntegrableOn (fun E ↦ (diagRN a b (basisVec k + basisVec n) E : ℂ) * f E +
      Complex.I * ((diagRN a b (basisVec k + Complex.I • basisVec n) E : ℂ) * f E)) B μ :=
    hf1.add hf2
  have h123 : IntegrableOn (fun E ↦ (diagRN a b (basisVec k + basisVec n) E : ℂ) * f E +
      Complex.I * ((diagRN a b (basisVec k + Complex.I • basisVec n) E : ℂ) * f E) -
      (diagRN a b (basisVec k - basisVec n) E : ℂ) * f E) B μ := h12.sub hf3
  rw [integral_sub h123 hf4, integral_sub h12 hf3, integral_add hf1 hf2,
    integral_const_mul, integral_const_mul,
    setIntegral_diagRN_mul_bdd h_ac_p1 f B hB,
    setIntegral_diagRN_mul_bdd (ac_diag_comb a b k n Complex.I) f B hB,
    setIntegral_diagRN_mul_bdd h_ac_m1 f B hB,
    setIntegral_diagRN_mul_bdd (ac_diag_sub a b k n Complex.I) f B hB]
  exact ContinuousLinearMap.inner_polarization (P.integral f * P.proj B hB)
    (basisVec n) (basisVec k)

private lemma setIntegral_polarizedRN (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (n k : ℤ) (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ E in B, polarizedRN a b n k E ∂(univSpectralMeasure a b) =
      ⟪basisVec n,
        ((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).proj B hB
          (basisVec k)⟫_ℂ := by
  simpa [map_one, ContinuousLinearMap.one_def] using setIntegral_mul_polarizedRN a b n k 1 B hB

private lemma ae_tsum_rnDeriv_eq_one (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∀ᵐ E ∂(univSpectralMeasure a b),
      (∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) *
        (((complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)).diag
          (basisVec n)).rnDeriv (univSpectralMeasure a b) E) = 1 := by
  let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
  let μ := univSpectralMeasure a b
  have := isFiniteMeasure_univSpectralMeasure a b
  have hmeas_sum : Measurable (fun E : ℝ ↦
      ∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) *
        (P.diag (basisVec n)).rnDeriv μ E) :=
    Measurable.tsum fun n ↦ measurable_const.mul (Measure.measurable_rnDeriv _ _)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hmeas_sum measurable_const
    fun B hB _ ↦ ?_
  rw [lintegral_tsum (f := fun (n : ℤ) (E : ℝ) ↦
      ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) * (P.diag (basisVec n)).rnDeriv μ E) fun n ↦
    (measurable_const.mul (Measure.measurable_rnDeriv _ _)).aemeasurable]
  have hterm : ∀ n : ℤ,
      ∫⁻ E in B, ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) *
          (P.diag (basisVec n)).rnDeriv μ E ∂μ =
        ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) * P.diag (basisVec n) B := fun n ↦ by
    have := P.diag_finite (basisVec n)
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
      Measure.setLIntegral_rnDeriv (ac_diag_basisVec a b n)]
  rw [tsum_congr hterm, setLIntegral_one]
  change ∑' n : ℤ, ENNReal.ofReal ((1 + |(n : ℝ)|) ^ (-2 : ℝ)) * P.diag (basisVec n) B =
    univSpectralMeasure a b B
  dsimp only [univSpectralMeasure]
  rw [Measure.sum_apply _ hB]
  simp only [smul_apply, smul_eq_mul, P]

private lemma ae_polarizedRN_sol (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (n k : ℤ) :
    ∀ᵐ E ∂(univSpectralMeasure a b),
      complexFormalDiff a b (fun m ↦ polarizedRN a b m k E) n = (E : ℂ) * polarizedRN a b n k E :=
  by
  let H := complexJacobiOp a b
  have hH : IsSelfAdjoint H := isSelfAdjoint_complexJacobiOp a b
  let P := H.realSpectralPVM hH
  let μ := univSpectralMeasure a b
  have := isFiniteMeasure_univSpectralMeasure a b
  obtain ⟨g₀, hg₀_int, hg₀_eq⟩ := exists_cutoff_symbol a b
  have hμ_supp : ∀ᵐ E ∂μ, g₀ E = (E : ℂ) := by
    have h0 : μ (Icc (-‖H‖) ‖H‖)ᶜ = 0 := by
      dsimp only [μ, univSpectralMeasure]
      rw [Measure.sum_apply _ measurableSet_Icc.compl]
      refine tsum_eq_zero_iff.mpr fun m ↦ ?_
      rw [smul_apply, smul_eq_mul, realSpectralPVM_diag_compl_norm_eq_zero, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (s := {E : ℝ | ¬g₀ E = (E : ℂ)}) (t := (Icc (-‖H‖) ‖H‖)ᶜ) ?_ h0
    intro E hE hmem
    exact hE (hg₀_eq E hmem)
  have hae_g₀ : ∀ᵐ E ∂μ,
      g₀ E * polarizedRN a b n k E =
        star (a (n - 1)) * polarizedRN a b (n - 1) k E +
          a n * polarizedRN a b (n + 1) k E + (b n : ℂ) * polarizedRN a b n k E := by
    let c1 : ℂ := star (a (n - 1))
    let c2 : ℂ := a n
    let c3 : ℂ := (b n : ℂ)
    have hlhs_int : Integrable (fun E ↦ g₀ E * polarizedRN a b n k E) μ := by
      refine ((integrable_polarizedRN a b n k).norm.const_mul ‖g₀‖).mono'
        (g₀.measurable.aestronglyMeasurable.mul
          (integrable_polarizedRN a b n k).aestronglyMeasurable)
        (Eventually.of_forall fun E ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (g₀.norm_coe_le_norm E) (norm_nonneg _)
    have hrhs_int : Integrable (fun E ↦
        c1 * polarizedRN a b (n - 1) k E + c2 * polarizedRN a b (n + 1) k E +
          c3 * polarizedRN a b n k E) μ :=
      (((integrable_polarizedRN a b (n - 1) k).const_mul c1).add
        ((integrable_polarizedRN a b (n + 1) k).const_mul c2)).add
        ((integrable_polarizedRN a b n k).const_mul c3)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hlhs_int hrhs_int fun B hB _ ↦ ?_
    rw [setIntegral_mul_polarizedRN a b n k g₀ B hB, hg₀_int]
    have hI1 : IntegrableOn (fun E ↦ c1 * polarizedRN a b (n - 1) k E) B μ :=
      ((integrable_polarizedRN a b (n - 1) k).const_mul c1).integrableOn
    have hI2 : IntegrableOn (fun E ↦ c2 * polarizedRN a b (n + 1) k E) B μ :=
      ((integrable_polarizedRN a b (n + 1) k).const_mul c2).integrableOn
    have hI3 : IntegrableOn (fun E ↦ c3 * polarizedRN a b n k E) B μ :=
      ((integrable_polarizedRN a b n k).const_mul c3).integrableOn
    have hI12 : IntegrableOn (fun E ↦
        c1 * polarizedRN a b (n - 1) k E + c2 * polarizedRN a b (n + 1) k E) B μ := hI1.add hI2
    rw [integral_add hI12 hI3, integral_add hI1 hI2,
      integral_const_mul c1 (polarizedRN a b (n - 1) k),
      integral_const_mul c2 (polarizedRN a b (n + 1) k),
      integral_const_mul c3 (polarizedRN a b n k),
      setIntegral_polarizedRN a b (n - 1) k B hB,
      setIntegral_polarizedRN a b (n + 1) k B hB,
      setIntegral_polarizedRN a b n k B hB]
    have hHadj : ⟪basisVec n, (H * P.proj B hB) (basisVec k)⟫_ℂ =
        ⟪H (basisVec n), P.proj B hB (basisVec k)⟫_ℂ := by
      change ⟪basisVec n, H (P.proj B hB (basisVec k))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hH.star_eq]
    rw [hHadj, complexJacobiOp_basisVec a b n]
    simp only [inner_add_left, inner_smul_left, c1, c2, c3, Complex.star_def,
      starRingEnd_self_apply, Complex.conj_ofReal, P, H]
  filter_upwards [hμ_supp, hae_g₀] with E hE_supp hE_sol
  rw [complexFormalDiff_apply]
  simpa only [hE_supp] using hE_sol.symm

private lemma ae_polarizedRN_cs (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (n k : ℤ) :
    ∀ᵐ E ∂(univSpectralMeasure a b),
      ‖polarizedRN a b n k E‖ ^ 2 ≤ diagRN a b (basisVec n) E * diagRN a b (basisVec k) E := by
  let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
  let μ := univSpectralMeasure a b
  have hquad_ae : ∀ q : ℚ × ℚ, ∀ᵐ E ∂μ,
      0 ≤ diagRN a b (basisVec n) E +
        2 * (((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) * polarizedRN a b n k E).re +
        ‖((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ ^ 2 * diagRN a b (basisVec k) E := by
    intro q
    let c : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
    let f : ℝ → ℝ := fun E ↦
      diagRN a b (basisVec n) E + 2 * (c * polarizedRN a b n k E).re +
        ‖c‖ ^ 2 * diagRN a b (basisVec k) E
    have hre_int : Integrable (fun E ↦ (c * polarizedRN a b n k E).re) μ :=
      Complex.reCLM.integrable_comp ((integrable_polarizedRN a b n k).const_mul c)
    have hf_int : Integrable f μ :=
      ((integrable_diagRN (ac_diag_basisVec a b n)).add (hre_int.const_mul 2)).add
        ((integrable_diagRN (ac_diag_basisVec a b k)).const_mul _)
    refine ae_nonneg_of_forall_setIntegral_nonneg hf_int fun B hB ↦ ?_
    have hint_re : ∫ E in B, (c * polarizedRN a b n k E).re ∂μ =
        (c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ).re := by
      have hcomp := Complex.reCLM.integral_comp_comm (μ := μ.restrict B)
        (((integrable_polarizedRN a b n k).const_mul c).integrableOn (s := B))
      change ∫ E in B, (c * polarizedRN a b n k E).re ∂μ =
        (∫ E in B, c * polarizedRN a b n k E ∂μ).re at hcomp
      rw [hcomp, integral_const_mul, setIntegral_polarizedRN a b n k B hB]
    have h_lhs : ∫ E in B, f E ∂μ =
        ((P.diag (basisVec n) B).toReal) +
          2 * (c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ).re +
          ‖c‖ ^ 2 * ((P.diag (basisVec k) B).toReal) := by
      dsimp only [f]
      have h1 : IntegrableOn (fun E ↦ 2 * (c * polarizedRN a b n k E).re) B μ :=
        (hre_int.const_mul 2).integrableOn
      have h2 : IntegrableOn (fun E ↦ ‖c‖ ^ 2 * diagRN a b (basisVec k) E) B μ :=
        ((integrable_diagRN (ac_diag_basisVec a b k)).const_mul _).integrableOn
      have h12 : IntegrableOn (fun E ↦
          diagRN a b (basisVec n) E + 2 * (c * polarizedRN a b n k E).re) B μ :=
        (integrable_diagRN (ac_diag_basisVec a b n)).integrableOn.add h1
      rw [integral_add h12 h2,
        integral_add (integrable_diagRN (ac_diag_basisVec a b n)).integrableOn h1,
        integral_const_mul, integral_const_mul,
        setIntegral_diagRN (ac_diag_basisVec a b n) B hB,
        setIntegral_diagRN (ac_diag_basisVec a b k) B hB, hint_re]
    rw [h_lhs]
    have hpos_vec : 0 ≤ (P.diag (basisVec n + c • basisVec k) B).toReal := ENNReal.toReal_nonneg
    have h_exp : ((P.diag (basisVec n + c • basisVec k) B).toReal : ℂ) =
        (((P.diag (basisVec n) B).toReal +
          2 * (c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ).re +
          ‖c‖ ^ 2 * (P.diag (basisVec k) B).toReal : ℝ) : ℂ) := by
      rw [← P.inner_proj B hB (basisVec n + c • basisVec k),
        map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        P.inner_proj B hB (basisVec n), P.inner_proj B hB (basisVec k)]
      have hsym : ⟪basisVec k, P.proj B hB (basisVec n)⟫_ℂ =
          starRingEnd ℂ ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ := by
        rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, (P.isSelfAdjoint_proj B hB).star_eq]
      rw [hsym]
      have hcc : c * (starRingEnd ℂ c * ((P.diag (basisVec k) B).toReal : ℂ)) =
          ((‖c‖ ^ 2 * (P.diag (basisVec k) B).toReal : ℝ) : ℂ) := by
        rw [← mul_assoc, Complex.mul_conj']; push_cast; ring
      have h2re : c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ +
          starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ =
          ((2 * (c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ).re : ℝ) : ℂ) := by
        rw [← map_mul, Complex.add_conj]
      have hrearr :
          ((P.diag (basisVec n) B).toReal : ℂ) + c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ +
            (starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ +
              c * (starRingEnd ℂ c * ((P.diag (basisVec k) B).toReal : ℂ))) =
          ((P.diag (basisVec n) B).toReal : ℂ) +
            (c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ +
              starRingEnd ℂ c * starRingEnd ℂ ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ) +
            c * (starRingEnd ℂ c * ((P.diag (basisVec k) B).toReal : ℂ)) := by ring
      rw [hrearr, h2re, hcc]
      push_cast; ring
    have h_eq : (P.diag (basisVec n + c • basisVec k) B).toReal =
        (P.diag (basisVec n) B).toReal +
          2 * (c * ⟪basisVec n, P.proj B hB (basisVec k)⟫_ℂ).re +
          ‖c‖ ^ 2 * (P.diag (basisVec k) B).toReal := Complex.ofReal_injective h_exp
    linarith
  filter_upwards [ae_all_iff.mpr hquad_ae] with E hE
  exact norm_sq_le_of_forall_quad_nonneg ENNReal.toReal_nonneg hE

private lemma ae_mem_generalizedEigenvalues_univSpectralMeasure (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ∀ᵐ E : ℝ ∂(univSpectralMeasure a b), (E : ℂ) ∈ generalizedEigenvalues a b := by
  let P := (complexJacobiOp a b).realSpectralPVM (isSelfAdjoint_complexJacobiOp a b)
  let μ := univSpectralMeasure a b
  let wR : ℤ → ℝ := fun k ↦ (1 + |(k : ℝ)|) ^ (-2 : ℝ)
  let w : ℤ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (wR k)
  have hwR_pos : ∀ k : ℤ, 0 < wR k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  have hw_ne_zero : ∀ k : ℤ, w k ≠ 0 := fun k ↦ (ENNReal.ofReal_pos.mpr (hwR_pos k)).ne'
  have hae_diag : ∀ k : ℤ, ∀ᵐ E ∂μ,
      polarizedRN a b k k E = (diagRN a b (basisVec k) E : ℂ) := fun k ↦ by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (integrable_polarizedRN a b k k)
      (integrable_diagRN (ac_diag_basisVec a b k)).ofReal fun B hB _ ↦ ?_
    rw [setIntegral_polarizedRN a b k k B hB, P.inner_proj B hB (basisVec k),
      ← setIntegral_diagRN (ac_diag_basisVec a b k) B hB]
    exact (Complex.ofRealCLM.integral_comp_comm
      ((integrable_diagRN (ac_diag_basisVec a b k)).integrableOn (s := B))).symm
  filter_upwards [ae_tsum_rnDeriv_eq_one a b, ae_all_iff.mpr hae_diag,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ ae_polarizedRN_sol a b n k,
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ ae_polarizedRN_cs a b n k]
    with E hE_sum hE_diag hE_sol hE_cs
  have hex_k : ∃ k : ℤ, 0 < diagRN a b (basisVec k) E := by
    by_contra h0
    push Not at h0
    have hterm0 : ∀ k : ℤ, w k * (P.diag (basisVec k)).rnDeriv μ E = 0 := fun k ↦ by
      have hle_one : w k * (P.diag (basisVec k)).rnDeriv μ E ≤ 1 := by
        rw [← hE_sum]
        exact le_tsum (fun m ↦ w m * (P.diag (basisVec m)).rnDeriv μ E) k
      have hne_top : (P.diag (basisVec k)).rnDeriv μ E ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top (hw_ne_zero k)] at hle_one
        exact absurd (top_le_iff.mp hle_one) ENNReal.one_ne_top
      have htoReal0 : diagRN a b (basisVec k) E = 0 := le_antisymm (h0 k) ENNReal.toReal_nonneg
      have hrd0 : (P.diag (basisVec k)).rnDeriv μ E = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right hne_top
      rw [hrd0, mul_zero]
    have hsum0 : (∑' k : ℤ, w k * (P.diag (basisVec k)).rnDeriv μ E) = 0 :=
      tsum_eq_zero_iff.mpr hterm0
    rw [hsum0] at hE_sum
    exact zero_ne_one hE_sum
  obtain ⟨k, hk_pos⟩ := hex_k
  let ψ : ℤ → ℂ := fun n ↦ polarizedRN a b n k E
  refine ⟨ψ, ?_, ?_, fun n ↦ hE_sol n k⟩
  · intro hψ0
    have hkk : ψ k = 0 := congrFun hψ0 k
    dsimp only [ψ] at hkk
    rw [hE_diag k, Complex.ofReal_eq_zero] at hkk
    linarith
  · refine isPolyBounded_of_linear_bound (Real.sqrt_nonneg (diagRN a b (basisVec k) E)) fun n ↦ ?_
    have hle_one : w n * (P.diag (basisVec n)).rnDeriv μ E ≤ 1 := by
      rw [← hE_sum]
      exact le_tsum (fun m ↦ w m * (P.diag (basisVec m)).rnDeriv μ E) n
    have htoReal : wR n * diagRN a b (basisVec n) E ≤ 1 := by
      have h1 := ENNReal.toReal_mono ENNReal.one_ne_top hle_one
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hwR_pos n).le, ENNReal.toReal_one] at h1
      exact h1
    have hpos1 : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
    have hr_bound : diagRN a b (basisVec n) E ≤ (1 + |(n : ℝ)|) ^ 2 := by
      have hwR_inv : wR n = ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
        dsimp only [wR]
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos1.le, Real.rpow_natCast]
      rw [hwR_inv, inv_mul_le_iff₀ (by positivity)] at htoReal
      linarith
    have hsq : ‖ψ n‖ ^ 2 ≤ (Real.sqrt (diagRN a b (basisVec k) E) * (1 + |(n : ℝ)|)) ^ 2 := by
      calc ‖ψ n‖ ^ 2
          ≤ diagRN a b (basisVec n) E * diagRN a b (basisVec k) E := hE_cs n k
        _ ≤ (1 + |(n : ℝ)|) ^ 2 * diagRN a b (basisVec k) E :=
            mul_le_mul_of_nonneg_right hr_bound (diagRN_nonneg a b _ E)
        _ = (Real.sqrt (diagRN a b (basisVec k) E) * (1 + |(n : ℝ)|)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (diagRN_nonneg a b _ E), mul_comm]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma univSpectralMeasure_Ioo_pos_of_mem_spectrum (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ spectrum ℂ (complexJacobiOp a b))
    {ε : ℝ} (hε : 0 < ε) :
    0 < univSpectralMeasure a b (Ioo (x₀ - ε) (x₀ + ε)) := by
  let H : ℓ²ℤ →L[ℂ] ℓ²ℤ := complexJacobiOp a b
  have hH : IsSelfAdjoint H := isSelfAdjoint_complexJacobiOp a b
  have := hH.isStarNormal
  let P : TauCeti.ProjValMeasure ℝ ℓ²ℤ := H.realSpectralPVM hH
  let U : Set ℝ := Ioo (x₀ - ε) (x₀ + ε)
  have hU_open : IsOpen U := isOpen_Ioo
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  let V : Set (spectrum ℂ H) := (fun z : spectrum ℂ H ↦ (z : ℂ).re) ⁻¹' U
  have hV_open : IsOpen V :=
    hU_open.preimage (Complex.continuous_re.comp continuous_subtype_val)
  have hV_ne : V.Nonempty := ⟨⟨(x₀ : ℂ), hx₀⟩, by simp [V, U, hε]⟩
  have hproj_ne : P.proj U hU_meas ≠ 0 := by
    rw [H.realSpectralPVM_proj hH U hU_meas]
    exact H.spectralPVM_proj_ne_zero hV_open hV_ne
  have hex_k : ∃ k : ℤ, P.proj U hU_meas (basisVec k) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hproj_ne (eq_zero_of_forall_apply_basisVec hall)
  obtain ⟨k, hk_ne⟩ := hex_k
  have hdiag_pos : 0 < P.diag (basisVec k) U := by
    rw [← P.enorm_sq_proj_apply U hU_meas (basisVec k)]
    exact pos_iff_ne_zero.mpr (pow_ne_zero 2 (eNorm_pos.mpr hk_ne).ne')
  let w : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((1 + |(m : ℝ)|) ^ (-2 : ℝ))
  have hw_ne : w k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
  have hle : w k * P.diag (basisVec k) U ≤ univSpectralMeasure a b U := by
    simpa [univSpectralMeasure, w, P, H, smul_apply, smul_eq_mul] using
      Measure.le_sum (fun m : ℤ ↦ w m • P.diag (basisVec m)) k U
  exact lt_of_lt_of_le (ENNReal.mul_pos hw_ne hdiag_pos.ne') hle

/-! ### Berezanskii–Schnol Theorem -/

/-- **Berezanskii–Schnol theorem** for arbitrary (possibly singular) bounded complex-hopping
whole-line Jacobi operators: every spectral value of `complexJacobiOp a b` lies in the closure
of `generalizedEigenvalues a b`. -/
theorem spectrum_complexJacobiOp_subset_closure_generalizedEigenvalues
    (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    spectrum ℂ (complexJacobiOp a b) ⊆ closure (generalizedEigenvalues a b) := by
  have hae_gen := ae_mem_generalizedEigenvalues_univSpectralMeasure a b
  intro E₀ hE₀
  have hE₀_im : E₀ ∈ ((↑) : ℝ → ℂ) '' spectrum ℝ (complexJacobiOp a b) := by
    simpa only [spectrum_complex_complexJacobiOp_eq_image_real] using hE₀
  obtain ⟨x₀, _, rfl⟩ := hE₀_im
  rw [Metric.mem_closure_iff]
  intro ε hε
  let U : Set ℝ := Ioo (x₀ - ε) (x₀ + ε)
  have hμU_pos : 0 < univSpectralMeasure a b U :=
    univSpectralMeasure_Ioo_pos_of_mem_spectrum a b hE₀ hε
  have hex_E : ∃ E ∈ U, (E : ℂ) ∈ generalizedEigenvalues a b := by
    by_contra hnone
    push Not at hnone
    have hsub : U ⊆ {E : ℝ | ¬((E : ℂ) ∈ generalizedEigenvalues a b)} := hnone
    have hzero : univSpectralMeasure a b U = 0 := measure_mono_null hsub (ae_iff.mp hae_gen)
    exact hμU_pos.ne' hzero
  obtain ⟨E, hEU, hE_gen⟩ := hex_E
  refine ⟨(E : ℂ), hE_gen, ?_⟩
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [hEU.2], by linarith [hEU.1]⟩

/-! ### Examples -/

/-- The constant sequence `1 : ℤ → ℂ` is polynomially bounded (with $C = 1$, $d = 0$). -/
theorem isPolyBounded_const_one : IsPolyBounded (fun _ : ℤ ↦ (1 : ℂ)) :=
  ⟨1, 0, zero_le_one, fun _ ↦ by simp⟩

/-- The exponentially growing sequence $n \mapsto 2^{|n|}$ is not polynomially bounded. -/
theorem not_isPolyBounded_two_pow : ¬ IsPolyBounded (fun n : ℤ ↦ ((2 : ℂ) ^ n.natAbs)) := by
  rintro ⟨C, d, _, hbd⟩
  have htend : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ d / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
    have hshift : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (k + 1))
        atTop (𝓝 0) := h1.comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) ^ d / (2 : ℝ) ^ (k + 1)))
        atTop (𝓝 (2 * 0)) := hshift.const_mul 2
    rw [mul_zero] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_comm (k : ℝ) 1]
    field_simp
  have hev : ∀ᶠ k : ℕ in atTop, C * ((1 + (k : ℝ)) ^ d / (2 : ℝ) ^ k) < 1 := by
    have hmul := htend.const_mul C
    rw [mul_zero] at hmul
    exact (tendsto_order.mp hmul).2 1 zero_lt_one
  obtain ⟨k, hk⟩ := hev.exists
  have hbk := hbd (k : ℤ)
  have hnorm : ‖(2 : ℂ) ^ (k : ℤ).natAbs‖ = (2 : ℝ) ^ k := by
    rw [Int.natAbs_natCast, norm_pow]
    norm_num
  have habs : |((k : ℤ) : ℝ)| = (k : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  rw [hnorm, habs] at hbk
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : 1 ≤ C * ((1 + (k : ℝ)) ^ d / (2 : ℝ) ^ k) := by
    rw [mul_div_assoc', le_div_iff₀ hpos2, one_mul]
    exact hbk
  linarith

/-- $0$ is a generalized eigenvalue of the purely imaginary constant-hopping operator
$J_{i\mathbf{1}, \mathbf{0}}$, with formal eigenfunction $\psi \equiv 1$. -/
theorem zero_mem_generalizedEigenvalues_imaginary :
    (0 : ℂ) ∈ generalizedEigenvalues imaginaryHopping 0 := by
  refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), isPolyBounded_const_one, fun n ↦ ?_⟩
  simp [complexFormalDiff_apply]

/-- $0$ is a generalized eigenvalue of the zero Jacobi operator $J_{0, 0}$, with formal
eigenfunction $\psi \equiv 1$. -/
theorem zero_mem_generalizedEigenvalues_zero :
    (0 : ℂ) ∈ generalizedEigenvalues 0 0 := by
  refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), isPolyBounded_const_one, fun n ↦ ?_⟩
  simp [complexFormalDiff_apply]

end ComplexJacobi
