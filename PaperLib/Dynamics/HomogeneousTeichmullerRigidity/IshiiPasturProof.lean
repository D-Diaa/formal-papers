module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.OseledetsDecay

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Full-Phase Ishii–Pastur–Kotani Characterization of the AC Spectrum

This module upgrades the almost-everywhere Kotani positivity theorem
(`kotani_ae_det_spectralDensityMatrix_pos`) and almost-everywhere Ishii–Pastur vanishing theorem
(`ishiiPastur_ae_rnDeriv_zero`) to **every** phase `x : ℝ`, completing the pure-proof in Lean with
standard axioms of the
Ishii–Pastur–Kotani and Last–Simon characterization of the absolutely continuous spectrum of
analytic one-frequency quasiperiodic Schrödinger operators:
$$\sigma_{\mathrm{ac}}(H_{\alpha, v, x}) =
  \overline{\{E \in \mathbb{R} : L(\alpha, E) = 0\}}^{\mathrm{ess}}.$$

## Proof architecture (Last–Simon 1999)

1. **Strong operator convergence and shift semicontinuity**: pointwise convergence of uniformly
   bounded potentials implies strong convergence of `discreteSchrodinger`, weak convergence of
   diagonal spectral measures, and vanishing of the determinant `det R_V(0; E)` wherever a right
   limit potential has zero AC density (`ae_det_spectralDensityMatrix_eq_zero_of_shift_tendsto`).
2. **Forward orbit density on `AddCircle 1`**: irrational rotation has dense forward `ℕ`-orbits
   via Kronecker–Weyl uniform equidistribution (`exists_seq_shift_tendsto_mod_one`).
3. **Kotani for every phase**: approximating any phase `x` along forward shifts of a good Kotani
   phase `y₀` proves `0 < rnDiag (qpPotential α v x) (deltaZ 0) E + rnDiag ... (deltaZ 1) E` for
   a.e. `E ∈ zeroLyapunovSet α v`.
4. **Ishii–Pastur for every phase**: gluing the right half-line of `qpPotential α v x` to a
   constant left half-line `c : ℤ` and shifting to a good Ishii–Pastur phase `y₀` forces
   `det R_{V_c}(0; E) = 0` a.e. on `(zeroLyapunovSet α v)ᶜ`. Since `Im m_-(E + iε; c) ≥ η > 0` on
   `(c - 2, c + 2)`, we get `Im m_+(E + iε; V_x) → 0` a.e. on `(zeroLyapunovSet α v)ᶜ`, and by
   frequency reflection `-α` also `Im m_-(E + iε; S_{-1} V_x) → 0`, yielding vanishing of both
   cyclic AC spectral densities at every phase `x`.

## Main declarations

- `Dynamics.ishiiPasturKotani_acSpectrum_proof`: pure-proof under standard Lean axioms of
  `Dynamics.ishiiPasturKotani_acSpectrum`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real Complex PaperLib.Dynamics
open scoped ENNReal InnerProductSpace Matrix

namespace Dynamics

local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2
local notation "ℓ²ℕ" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ∞ℤ" => lp (fun _ : ℤ ↦ ℝ) ⊤

private lemma schrodingerScalarMeasure_eq_realSpectralPVM_diag (V : ℓ∞ℤ) (ψ : ℓ²ℤ) :
    ((JacobiOperator.discreteSchrodinger V).realSpectralPVM
      (isSelfAdjoint_discreteSchrodinger V)).diag ψ =
      PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ := by
  simp only [PaperLib.JacobiOperator.schrodingerScalarMeasure_def,
    PaperLib.JacobiOperator.jacobiScalarMeasure_def,
    PaperLib.JacobiOperator.jacobiSpectralPVM_def, JacobiOperator.discreteSchrodinger_def]

local instance isFiniteMeasure_schrodingerScalarMeasure (V : ℓ∞ℤ) (ψ : ℓ²ℤ) :
    IsFiniteMeasure (PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ) :=
  ⟨by rw [← schrodingerScalarMeasure_eq_realSpectralPVM_diag]; exact measure_lt_top _ _⟩

/-! ### 1. Strong Convergence, Forward Orbit Density, and Shift Semicontinuity -/

section ShiftSemicontinuity

private lemma norm_discreteSchrodinger_le (V : ℓ∞ℤ) :
    ‖JacobiOperator.discreteSchrodinger V‖ ≤ ‖V‖ + 2 := by
  rw [JacobiOperator.discreteSchrodinger_def]
  have h1 := JacobiOperator.norm_jacobiOperator_le (1 : ℓ∞ℤ) V
  have hnorm1 : ‖(1 : ℓ∞ℤ)‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp
  linarith

private lemma strong_tendsto_discreteSchrodinger {W_seq : ℕ → ℓ∞ℤ} {W : ℓ∞ℤ}
    {B : ℝ} (hW_bdd : ∀ j, ‖W_seq j‖ ≤ B)
    (hpt : ∀ n : ℤ, Tendsto (fun j ↦ W_seq j n) atTop (𝓝 (W n))) (φ : ℓ²ℤ) :
    Tendsto (fun j ↦ JacobiOperator.discreteSchrodinger (W_seq j) φ) atTop
      (𝓝 (JacobiOperator.discreteSchrodinger W φ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hφ_summ : Summable (fun n : ℤ ↦ ‖φ n‖ ^ 2) := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hmem := (memℓp_gen_iff h2).mp (lp.memℓp φ)
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hmem
  have htsum : Tendsto (fun j : ℕ ↦ ∑' n : ℤ, (W_seq j n - W n) ^ 2 * ‖φ n‖ ^ 2)
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑' _ : ℤ, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_tsum_of_dominated_convergence (hφ_summ.mul_left ((B + ‖W‖) ^ 2))
      (fun n ↦ ?_) (Eventually.of_forall fun j n ↦ ?_)
    · simpa using (((hpt n).sub_const (W n)).pow 2).mul_const (‖φ n‖ ^ 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      have hdiff : |W_seq j n - W n| ≤ B + ‖W‖ := by
        calc |W_seq j n - W n|
            ≤ |W_seq j n| + |W n| := abs_sub _ _
          _ ≤ ‖W_seq j‖ + ‖W‖ := add_le_add
              (lp.norm_apply_le_norm ENNReal.top_ne_zero (W_seq j) n)
              (lp.norm_apply_le_norm ENNReal.top_ne_zero W n)
          _ ≤ B + ‖W‖ := by linarith [hW_bdd j]
      have hsq : (W_seq j n - W n) ^ 2 ≤ (B + ‖W‖) ^ 2 := by
        rw [← sq_abs (W_seq j n - W n)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsqrt : Tendsto (fun j : ℕ ↦
      Real.sqrt (∑' n : ℤ, (W_seq j n - W n) ^ 2 * ‖φ n‖ ^ 2)) atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp htsum
    rw [Real.sqrt_zero] at h0
    exact h0
  refine hsqrt.congr fun j ↦ ?_
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hcoord : (JacobiOperator.discreteSchrodinger (W_seq j) φ -
      JacobiOperator.discreteSchrodinger W φ) n = ((W_seq j n - W n : ℝ) : ℂ) * φ n := by
    simp only [lp.coeFn_sub, Pi.sub_apply, JacobiOperator.discreteSchrodinger_apply,
      Complex.ofReal_sub]
    ring
  rw [hcoord, Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma exists_seq_shift_tendsto_mod_one {α : ℝ} (hα : Irrational α) (x y : ℝ) :
    ∃ k : ℕ → ℕ, (∀ j, j + 1 ≤ k j) ∧
      Tendsto (fun j ↦ ((x + (k j : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))
        atTop (𝓝 (y : AddCircle (1 : ℝ))) := by
  have hfact : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hstep : ∀ (z : AddCircle (1 : ℝ)) {r : ℝ}, 0 < r →
      ∃ m : ℕ, dist (z + m • (α : AddCircle (1 : ℝ))) (y : AddCircle (1 : ℝ)) < r := by
    intro z r hr
    let g : C(AddCircle (1 : ℝ), ℝ) :=
      ⟨fun θ ↦ max 0 (r - dist θ (y : AddCircle (1 : ℝ))), by fun_prop⟩
    let f : ℝ → ℝ := fun t ↦ g (t : AddCircle (1 : ℝ))
    have hf_per : Function.Periodic f 1 := fun t ↦ by
      dsimp only [f]
      rw [AddCircle.coe_add_period]
    have hf_cont : Continuous f := g.continuous.comp continuous_quot_mk
    have hint : ∫ θ, g θ ∂(@AddCircle.haarAddCircle 1 _) = ∫ t in (0 : ℝ)..1, f t := by
      rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
        ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0 g, zero_add]
    have hint_pos : 0 < ∫ θ, g θ ∂(@AddCircle.haarAddCircle 1 _) := by
      rw [hint, ← intervalIntegral_periodic_add_eq hf_per (y - 1 / 2)]
      refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
        (hf_cont.comp (continuous_id.add continuous_const)).continuousOn
        (fun _ _ ↦ le_max_left _ _) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [f, g, ContinuousMap.coe_mk, show (1 / 2 : ℝ) + (y - 1 / 2) = y by ring,
        dist_self, sub_zero]
      exact lt_of_lt_of_le hr (le_max_right _ _)
    have hlim := (AddCircle.tendstoUniformly_cesaro_add_left
      (a := (α : AddCircle (1 : ℝ))) (addOrderOf_coe_eq_zero_of_irrational hα) g).tendsto_at z
    obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds hint_pos)).exists
    have hsum_pos : 0 < ∑ m ∈ Finset.range n, g (z + m • (α : AddCircle (1 : ℝ))) :=
      pos_of_mul_pos_right hn (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hex : ∃ m ∈ Finset.range n, 0 < g (z + m • (α : AddCircle (1 : ℝ))) := by
      by_contra h
      push Not at h
      linarith [Finset.sum_nonpos h]
    obtain ⟨m, _, hm⟩ := hex
    refine ⟨m, ?_⟩
    have hm' : 0 < r - dist (z + m • (α : AddCircle (1 : ℝ))) (y : AddCircle (1 : ℝ)) := by
      by_contra hle
      push Not at hle
      have h0 : g (z + m • (α : AddCircle (1 : ℝ))) = 0 := max_eq_left hle
      linarith
    linarith
  choose m hm using fun j : ℕ ↦
    hstep ((x + ((j + 1 : ℕ) : ℝ) * α : ℝ) : AddCircle (1 : ℝ))
      (by positivity : (0 : ℝ) < ((j : ℝ) + 1)⁻¹)
  refine ⟨fun j ↦ (j + 1) + m j, fun j ↦ Nat.le_add_right (j + 1) (m j), ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hzero : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ ?_) hzero
  have hpt : ((x + (((j + 1) + m j : ℕ) : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
      ((x + ((j + 1 : ℕ) : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) +
        (m j) • (α : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_add, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  rw [hpt]
  exact (hm j).le

private lemma tendsto_qpPotential_of_mod_one {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hv : IsAnalyticPotential δ₀ v) {x y : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun j ↦ ((x + (k j : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))
      atTop (𝓝 (y : AddCircle (1 : ℝ)))) (n : ℤ) :
    Tendsto (fun j ↦ qpPotential α v x (n + (k j : ℤ)))
      atTop (𝓝 (qpPotential α v y n)) := by
  obtain ⟨hδ₀, hdiff, hper, _⟩ := isAnalyticPotential_iff.mp hv
  let f : ℝ → ℝ := fun t ↦ (v (t : ℂ)).re
  have hf_cont : Continuous f := by
    have hcontC : Continuous (fun t : ℝ ↦ v (t : ℂ)) :=
      hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun t ↦ by simp [hδ₀]
    exact Complex.continuous_re.comp hcontC
  have hf_per : Function.Periodic f 1 := fun t ↦ by
    dsimp only [f]
    have hp := hper (t : ℂ) (by simp [hδ₀])
    simpa [Complex.ofReal_add, Complex.ofReal_one] using congrArg Complex.re hp
  have hrel : ∀ a b : ℝ,
      QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) a b → f a = f b := by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
    obtain ⟨m, hm⟩ := hab
    have hba : b = a + (m : ℝ) * 1 := by
      have : (m : ℝ) * 1 = -a + b := by simpa [zsmul_eq_mul] using hm
      linarith
    rw [hba, hf_per.int_mul m a]
  let g : AddCircle (1 : ℝ) → ℝ := Quotient.lift f hrel
  have hg_cont : Continuous g := continuous_quot_lift _ hf_cont
  have hcont_shift : Continuous (fun θ : AddCircle (1 : ℝ) ↦
      g (θ + (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))) :=
    hg_cont.comp (continuous_id.add continuous_const)
  have hlim := (hcont_shift.tendsto (y : AddCircle (1 : ℝ))).comp hk
  have htarget : g ((y : AddCircle (1 : ℝ)) + (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) =
      qpPotential α v y n := by
    rw [← QuotientAddGroup.mk_add]
    change f (y + (n : ℝ) * α) = qpPotential α v y n
    rw [qpPotential_apply hv]
  rw [htarget] at hlim
  refine hlim.congr fun j ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← QuotientAddGroup.mk_add]
  change f ((x + (k j : ℝ) * α) + (n : ℝ) * α) = qpPotential α v x (n + (k j : ℤ))
  rw [qpPotential_apply hv]
  dsimp only [f]
  congr 2
  push_cast
  ring

private lemma schrodingerScalarMeasure_univ_toReal (V : ℓ∞ℤ) (ψ : ℓ²ℤ) :
    ((PaperLib.JacobiOperator.schrodingerScalarMeasure V ψ) univ).toReal = ‖ψ‖ ^ 2 := by
  rw [← schrodingerScalarMeasure_eq_realSpectralPVM_diag]
  have hS := isSelfAdjoint_discreteSchrodinger V
  have := hS.isStarNormal
  have hκ : Measurable (fun w : spectrum ℂ (JacobiOperator.discreteSchrodinger V) ↦
      (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [(JacobiOperator.discreteSchrodinger V).realSpectralPVM_diag hS ψ,
    Measure.map_apply hκ MeasurableSet.univ, preimage_univ,
    (JacobiOperator.discreteSchrodinger V).diagMeasure_univ ψ, ENNReal.toReal_pow, toReal_eNorm]

private lemma integrableOn_sqrt_rnDeriv (μ : Measure ℝ) [IsFiniteMeasure μ]
    {A : Set ℝ} (hAfin : volume A < ∞) :
    IntegrableOn (fun E : ℝ ↦ Real.sqrt ((μ.rnDeriv volume E).toReal)) A volume := by
  have hmeas : Measurable (fun E : ℝ ↦ (μ.rnDeriv volume E).toReal) :=
    ENNReal.measurable_toReal.comp (μ.measurable_rnDeriv volume)
  have hint_rn : IntegrableOn (fun E : ℝ ↦ (μ.rnDeriv volume E).toReal) A volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    calc ∫⁻ E in A, ENNReal.ofReal ((μ.rnDeriv volume E).toReal) ∂volume
        ≤ ∫⁻ E in A, μ.rnDeriv volume E ∂volume :=
          lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le
      _ ≤ ∫⁻ E, μ.rnDeriv volume E ∂volume := setLIntegral_le_lintegral _ _
      _ = volume.withDensity (μ.rnDeriv volume) univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ μ univ := Measure.withDensity_rnDeriv_le μ volume univ
      _ < ∞ := measure_lt_top μ univ
  have hint_dom : IntegrableOn (fun E : ℝ ↦ (1 : ℝ) + (μ.rnDeriv volume E).toReal)
      A volume :=
    (integrableOn_const hAfin.ne).add hint_rn
  refine hint_dom.mono' (Real.continuous_sqrt.measurable.comp hmeas).aestronglyMeasurable
    (ae_of_all _ fun E ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hx : 0 ≤ (μ.rnDeriv volume E).toReal := ENNReal.toReal_nonneg
  calc Real.sqrt ((μ.rnDeriv volume E).toReal)
      ≤ Real.sqrt ((1 + (μ.rnDeriv volume E).toReal) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 + (μ.rnDeriv volume E).toReal := Real.sqrt_sq (by linarith)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    have h3 : 0 ≤ Real.sqrt a * Real.sqrt b :=
      mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    nlinarith
  calc Real.sqrt (a + b)
      ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a)
        (Real.sqrt_nonneg b))

/-- **Last–Simon shift semicontinuity**: if shifted potentials `shiftPotential (k j) V` converge
pointwise to `W`, and both cyclic diagonal AC densities of `W` vanish on a finite-volume measurable
set `A`, then `det R_V(0; E) = 0` for a.e. `E ∈ A`. -/
private lemma ae_det_spectralDensityMatrix_eq_zero_of_shift_tendsto (V W : ℓ∞ℤ)
    (k : ℕ → ℕ)
    (hpt : ∀ n : ℤ, Tendsto (fun j ↦ shiftPotential (k j : ℤ) V n) atTop (𝓝 (W n)))
    {A : Set ℝ} (hAm : MeasurableSet A) (hAfin : volume A < ∞)
    (hW0 : ∀ᵐ E ∂(volume.restrict A),
      rnDiag W (deltaZ 0) E = 0 ∧ rnDiag W (deltaZ 1) E = 0) :
    ∀ᵐ E ∂(volume.restrict A), (spectralDensityMatrix V 0 E).det = 0 := by
  let V_seq : ℕ → ℓ∞ℤ := fun j ↦ shiftPotential (k j : ℤ) V
  have hstrong : ∀ φ : ℓ²ℤ,
      Tendsto (fun j ↦ JacobiOperator.discreteSchrodinger (V_seq j) φ) atTop
        (𝓝 (JacobiOperator.discreteSchrodinger W φ)) :=
    strong_tendsto_discreteSchrodinger (fun j ↦ (norm_shiftPotential (k j : ℤ) V).le) hpt
  let C : ℝ := max ‖V‖ ‖W‖ + 2
  have hbn : ∀ j : ℕ, ‖JacobiOperator.discreteSchrodinger (V_seq j)‖ ≤ C := fun j ↦ by
    calc ‖JacobiOperator.discreteSchrodinger (V_seq j)‖
        ≤ ‖V_seq j‖ + 2 := norm_discreteSchrodinger_le (V_seq j)
      _ = ‖V‖ + 2 := by rw [norm_shiftPotential]
      _ ≤ C := by dsimp only [C]; linarith [le_max_left ‖V‖ ‖W‖]
  have hb : ‖JacobiOperator.discreteSchrodinger W‖ ≤ C := by
    calc ‖JacobiOperator.discreteSchrodinger W‖
        ≤ ‖W‖ + 2 := norm_discreteSchrodinger_le W
      _ ≤ C := by dsimp only [C]; linarith [le_max_right ‖V‖ ‖W‖]
  have hsqrt_lim : ∀ a : ℤ, (∀ᵐ E ∂(volume.restrict A), rnDiag W (deltaZ a) E = 0) →
      Tendsto (fun j : ℕ ↦ ∫ E in A, Real.sqrt (rnDiag (V_seq j) (deltaZ a) E))
        atTop (𝓝 0) := by
    intro a ha0
    have hweak : ∀ φ : ℝ → ℝ, Continuous φ → (∃ M, ∀ t, |φ t| ≤ M) →
        Tendsto (fun j ↦ ∫ t, φ t ∂(PaperLib.JacobiOperator.schrodingerScalarMeasure
          (V_seq j) (deltaZ a)))
          atTop (𝓝 (∫ t,
            φ t ∂(PaperLib.JacobiOperator.schrodingerScalarMeasure W (deltaZ a)))) := by
      intro φ hφ _
      simp_rw [← schrodingerScalarMeasure_eq_realSpectralPVM_diag]
      exact weak_tendsto_realSpectralPVM_diag_of_strong
        (fun j ↦ isSelfAdjoint_discreteSchrodinger (V_seq j))
        (isSelfAdjoint_discreteSchrodinger W) hbn hb hstrong (deltaZ a) φ hφ
    have hsing : ∀ᵐ E ∂(volume.restrict A),
        (PaperLib.JacobiOperator.schrodingerScalarMeasure W (deltaZ a)).rnDeriv volume E = 0 := by
      filter_upwards [ha0, ae_restrict_of_ae (s := A)
        ((PaperLib.JacobiOperator.schrodingerScalarMeasure W (deltaZ a)).rnDeriv_lt_top
          volume)] with E hE0 hElt
      have htoReal : ((PaperLib.JacobiOperator.schrodingerScalarMeasure W (deltaZ a)).rnDeriv
          volume E).toReal = 0 := hE0
      exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right hElt.ne
    have hbound : ∀ j : ℕ,
        ((PaperLib.JacobiOperator.schrodingerScalarMeasure (V_seq j) (deltaZ a))
          univ).toReal ≤ 1 :=
      fun j ↦ by
        rw [schrodingerScalarMeasure_univ_toReal, norm_deltaZ, one_pow]
    exact tendsto_integral_sqrt_rnDeriv_eq_zero_of_weak zero_le_one hbound hweak hAm hAfin hsing
  have hlim0 := hsqrt_lim 0 (hW0.mono fun _ h ↦ h.1)
  have hlim1 := hsqrt_lim 1 (hW0.mono fun _ h ↦ h.2)
  let g : ℝ → ℝ := fun E ↦ Real.sqrt (Real.sqrt (4 * (spectralDensityMatrix V 0 E).det))
  have hg_meas : Measurable g := by
    have hdet_meas : Measurable (fun E : ℝ ↦ (spectralDensityMatrix V 0 E).det) := by
      have hent : ∀ i j : Fin 2,
          Measurable (fun E : ℝ ↦ spectralDensityMatrix V 0 E i j) := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact measurable_rnDiag V (deltaZ (0 + 1))
        · exact (((measurable_rnDiag V (deltaZ (0 + 1) + deltaZ 0)).sub
            (measurable_rnDiag V (deltaZ (0 + 1)))).sub
            (measurable_rnDiag V (deltaZ 0))).div_const 2
        · exact (((measurable_rnDiag V (deltaZ (0 + 1) + deltaZ 0)).sub
            (measurable_rnDiag V (deltaZ (0 + 1)))).sub
            (measurable_rnDiag V (deltaZ 0))).div_const 2
        · exact measurable_rnDiag V (deltaZ 0)
      have hfin : (fun E : ℝ ↦ (spectralDensityMatrix V 0 E).det) =
          fun E : ℝ ↦ spectralDensityMatrix V 0 E 0 0 * spectralDensityMatrix V 0 E 1 1 -
            spectralDensityMatrix V 0 E 0 1 * spectralDensityMatrix V 0 E 1 0 := by
        ext E; exact Matrix.det_fin_two _
      rw [hfin]
      exact ((hent 0 0).mul (hent 1 1)).sub ((hent 0 1).mul (hent 1 0))
    exact Real.continuous_sqrt.measurable.comp
      (Real.continuous_sqrt.measurable.comp (hdet_meas.const_mul 4))
  have hg_le_ae : ∀ j : ℕ, ∀ᵐ E ∂(volume.restrict A),
      g E ≤ Real.sqrt (rnDiag (V_seq j) (deltaZ 0) E) +
        Real.sqrt (rnDiag (V_seq j) (deltaZ 1) E) := fun j ↦ by
    have hdet := ae_restrict_of_ae (s := A) (ae_det_spectralDensityMatrix_eq V (k j : ℤ))
    have hbdd := ae_restrict_of_ae (s := A) (ae_det_spectralDensityMatrix_bounds V (k j : ℤ))
    have hs0 := ae_restrict_of_ae (s := A) (rnDiag_shiftPotential_ae_eq V (k j : ℤ) 0)
    have hs1 := ae_restrict_of_ae (s := A) (rnDiag_shiftPotential_ae_eq V (k j : ℤ) 1)
    filter_upwards [hdet, hbdd, hs0, hs1] with E hEd hEb hE0 hE1
    have h0_eq : rnDiag V (deltaZ (k j : ℤ)) E = rnDiag (V_seq j) (deltaZ 0) E := by
      simpa only [zero_add] using hE0.symm
    have h1_eq : rnDiag V (deltaZ ((k j : ℤ) + 1)) E = rnDiag (V_seq j) (deltaZ 1) E := by
      simpa only [add_comm] using hE1.symm
    have h4le : 4 * (spectralDensityMatrix V 0 E).det ≤
        (rnDiag (V_seq j) (deltaZ 0) E + rnDiag (V_seq j) (deltaZ 1) E) ^ 2 := by
      rw [← hEd, ← h0_eq, ← h1_eq]
      exact hEb.2
    have hsqrt1 : Real.sqrt (4 * (spectralDensityMatrix V 0 E).det) ≤
        rnDiag (V_seq j) (deltaZ 0) E + rnDiag (V_seq j) (deltaZ 1) E := by
      calc Real.sqrt (4 * (spectralDensityMatrix V 0 E).det)
          ≤ Real.sqrt ((rnDiag (V_seq j) (deltaZ 0) E +
              rnDiag (V_seq j) (deltaZ 1) E) ^ 2) := Real.sqrt_le_sqrt h4le
        _ = rnDiag (V_seq j) (deltaZ 0) E + rnDiag (V_seq j) (deltaZ 1) E :=
            Real.sqrt_sq (add_nonneg (rnDiag_nonneg _ _ _) (rnDiag_nonneg _ _ _))
    calc g E
        ≤ Real.sqrt (rnDiag (V_seq j) (deltaZ 0) E + rnDiag (V_seq j) (deltaZ 1) E) :=
          Real.sqrt_le_sqrt hsqrt1
      _ ≤ Real.sqrt (rnDiag (V_seq j) (deltaZ 0) E) +
            Real.sqrt (rnDiag (V_seq j) (deltaZ 1) E) :=
          sqrt_add_le_sqrt_add_sqrt (rnDiag_nonneg _ _ _) (rnDiag_nonneg _ _ _)
  have hint_sum : ∀ j : ℕ, IntegrableOn (fun E ↦
      Real.sqrt (rnDiag (V_seq j) (deltaZ 0) E) +
        Real.sqrt (rnDiag (V_seq j) (deltaZ 1) E)) A volume := fun j ↦
    (integrableOn_sqrt_rnDeriv _ hAfin).add (integrableOn_sqrt_rnDeriv _ hAfin)
  have hg_int : IntegrableOn g A volume := by
    refine (hint_sum 0).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [hg_le_ae 0] with E hE
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hE
  have hint_le : ∀ j : ℕ, ∫ E in A, g E ≤
      (∫ E in A, Real.sqrt (rnDiag (V_seq j) (deltaZ 0) E)) +
        ∫ E in A, Real.sqrt (rnDiag (V_seq j) (deltaZ 1) E) := fun j ↦ by
    calc ∫ E in A, g E
        ≤ ∫ E in A, (Real.sqrt (rnDiag (V_seq j) (deltaZ 0) E) +
            Real.sqrt (rnDiag (V_seq j) (deltaZ 1) E)) :=
          integral_mono_ae hg_int (hint_sum j) (hg_le_ae j)
      _ = (∫ E in A, Real.sqrt (rnDiag (V_seq j) (deltaZ 0) E)) +
            ∫ E in A, Real.sqrt (rnDiag (V_seq j) (deltaZ 1) E) :=
          integral_add (integrableOn_sqrt_rnDeriv _ hAfin) (integrableOn_sqrt_rnDeriv _ hAfin)
  have hint_nonneg : 0 ≤ ∫ E in A, g E :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hint_le_zero : ∫ E in A, g E ≤ 0 :=
    ge_of_tendsto (by simpa using hlim0.add hlim1) (Eventually.of_forall hint_le)
  have hint_zero : ∫ E in A, g E = 0 := le_antisymm hint_le_zero hint_nonneg
  have hg_zero : g =ᵐ[volume.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hg_int).mp
      hint_zero
  filter_upwards [hg_zero, ae_restrict_of_ae (s := A)
    (ae_det_spectralDensityMatrix_bounds V 0)] with E hEg hEb
  have h1 : Real.sqrt (Real.sqrt (4 * (spectralDensityMatrix V 0 E).det)) = 0 := hEg
  have h2 : Real.sqrt (4 * (spectralDensityMatrix V 0 E).det) = 0 :=
    (Real.sqrt_eq_zero (Real.sqrt_nonneg _)).mp h1
  have h3 : 4 * (spectralDensityMatrix V 0 E).det = 0 :=
    (Real.sqrt_eq_zero (by linarith [hEb.1])).mp h2
  linarith

end ShiftSemicontinuity

/-! ### 2. Full-Phase Kotani Positivity and Full-Phase Ishii–Pastur Vanishing -/

section FullPhaseTransfer

/-- **Kotani positivity at every phase `x : ℝ`**: for a.e. `E ∈ zeroLyapunovSet α v`,
`0 < rnDiag (qpPotential α v x) (deltaZ 0) E + rnDiag (qpPotential α v x) (deltaZ 1) E`. -/
private lemma kotani_ae_rnDiag_pos_every_phase {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (x : ℝ) :
    ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)),
      0 < rnDiag (qpPotential α v x) (deltaZ 0) E + rnDiag (qpPotential α v x) (deltaZ 1) E := by
  have hne : NeBot (ae (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [ae_neBot]
    intro h0
    have := congrArg (fun μ : Measure ℝ ↦ μ univ) h0
    simp [Real.volume_Ioc] at this
  obtain ⟨y₀, hy₀⟩ := (kotani_ae_det_spectralDensityMatrix_pos hα hv).exists
  obtain ⟨k, _, hk_lim⟩ := exists_seq_shift_tendsto_mod_one hα y₀ x
  have hpt : ∀ n : ℤ, Tendsto (fun j ↦ shiftPotential (k j : ℤ) (qpPotential α v y₀) n)
      atTop (𝓝 (qpPotential α v x n)) := fun n ↦
    tendsto_qpPotential_of_mod_one hv hk_lim n
  let Z : Set ℝ := zeroLyapunovSet α v
  let A : ℕ → Set ℝ := fun R ↦
    Z ∩ Icc (-(R : ℝ)) (R : ℝ) ∩
      {E : ℝ | rnDiag (qpPotential α v x) (deltaZ 0) E = 0 ∧
        rnDiag (qpPotential α v x) (deltaZ 1) E = 0}
  have hA_null : ∀ R : ℕ, volume (A R) = 0 := fun R ↦ by
    have hAm : MeasurableSet (A R) :=
      ((measurableSet_zeroLyapunovSet hv α).inter measurableSet_Icc).inter
        ((measurableSet_eq_fun (measurable_rnDiag _ _) measurable_const).inter
          (measurableSet_eq_fun (measurable_rnDiag _ _) measurable_const))
    have hAfin : volume (A R) < ∞ :=
      (measure_mono (inter_subset_left.trans inter_subset_right)).trans_lt
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hW0 : ∀ᵐ E ∂(volume.restrict (A R)),
        rnDiag (qpPotential α v x) (deltaZ 0) E = 0 ∧
        rnDiag (qpPotential α v x) (deltaZ 1) E = 0 := by
      filter_upwards [ae_restrict_mem hAm] with E hE
      exact hE.2
    have hdet0 := ae_det_spectralDensityMatrix_eq_zero_of_shift_tendsto
      (qpPotential α v y₀) (qpPotential α v x) k hpt hAm hAfin hW0
    have hdet_pos : ∀ᵐ E ∂(volume.restrict (A R)),
        0 < (spectralDensityMatrix (qpPotential α v y₀) 0 E).det :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans inter_subset_left) hy₀
    have hfalse : ∀ᵐ E ∂(volume.restrict (A R)), False := by
      filter_upwards [hdet0, hdet_pos] with E h0 hpos
      linarith
    have hzero : volume.restrict (A R) = 0 := by
      rw [← ae_eq_bot]
      exact Filter.eventually_false_iff_eq_bot.mp hfalse
    have := congrArg (fun μ : Measure ℝ ↦ μ univ) hzero
    simpa [Measure.restrict_apply_univ] using this
  have hcov : {E : ℝ | E ∈ Z ∧ ¬ (0 < rnDiag (qpPotential α v x) (deltaZ 0) E +
      rnDiag (qpPotential α v x) (deltaZ 1) E)} ⊆ ⋃ R : ℕ, A R := by
    intro E ⟨hEZ, hnotpos⟩
    obtain ⟨R, hR⟩ := exists_nat_ge |E|
    refine mem_iUnion.mpr ⟨R, ⟨hEZ, abs_le.mp hR⟩, ?_⟩
    have h0 := rnDiag_nonneg (qpPotential α v x) (deltaZ 0) E
    have h1 := rnDiag_nonneg (qpPotential α v x) (deltaZ 1) E
    exact ⟨by linarith, by linarith⟩
  have hnull : volume {E : ℝ | E ∈ Z ∧ ¬ (0 < rnDiag (qpPotential α v x) (deltaZ 0) E +
      rnDiag (qpPotential α v x) (deltaZ 1) E)} = 0 :=
    measure_mono_null hcov (measure_iUnion_null hA_null)
  rw [ae_restrict_iff' (measurableSet_zeroLyapunovSet hv α), ae_iff]
  simpa only [Classical.not_imp] using hnull

/-- Potential agreeing with `V` on `{n ≥ 1}` and equal to the constant `c` on `{n ≤ 0}`. -/
private def gluedRight (V : ℓ∞ℤ) (c : ℝ) : ℓ∞ℤ :=
  ⟨fun n ↦ if 1 ≤ n then V n else c, memℓp_infty ⟨max ‖V‖ |c|, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero V n).trans (le_max_left _ _)
    · exact le_max_right _ _⟩⟩

private lemma gluedRight_apply (V : ℓ∞ℤ) (c : ℝ) (n : ℤ) :
    gluedRight V c n = if 1 ≤ n then V n else c := rfl

private lemma rightHalfLineOp_gluedRight (V : ℓ∞ℤ) (c : ℝ) :
    rightHalfLineOp (gluedRight V c) = rightHalfLineOp V := by
  ext ψ k
  cases k with
  | zero => simp [rightHalfLineOp_apply_zero, gluedRight_apply]
  | succ k =>
    have hge : (1 : ℤ) ≤ (k + 2 : ℤ) := by omega
    simp [rightHalfLineOp_apply_succ, gluedRight_apply, hge]

private lemma leftHalfLineOp_gluedRight (V : ℓ∞ℤ) (c : ℝ) :
    leftHalfLineOp (gluedRight V c) = leftHalfLineOp (constPotential c) := by
  ext ψ k
  cases k with
  | zero => simp [leftHalfLineOp_apply_zero, gluedRight_apply, constPotential_apply]
  | succ k =>
    have hlt : ¬ ((1 : ℤ) ≤ -((k : ℤ) + 1)) := by omega
    rw [leftHalfLineOp_apply_succ, leftHalfLineOp_apply_succ, gluedRight_apply,
      constPotential_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]

private lemma weylMPlus_gluedRight (V : ℓ∞ℤ) (c : ℝ) (z : ℂ) :
    weylMPlus (gluedRight V c) z = weylMPlus V z := by
  rw [weylMPlus_def, weylMPlus_def, rightHalfLineOp_gluedRight]

private lemma weylMMinus_gluedRight (V : ℓ∞ℤ) (c : ℝ) (z : ℂ) :
    weylMMinus (gluedRight V c) z = weylMMinus (constPotential c) z := by
  rw [weylMMinus_def, weylMMinus_def, leftHalfLineOp_gluedRight]

/-- **Right Weyl boundary vanishing at every phase**: for every `x : ℝ` and a.e.
`E ∈ (zeroLyapunovSet α v)ᶜ`, `Im m_+(E + iε; qpPotential α v x) → 0` as `ε ↓ 0`. -/
private lemma tendsto_im_weylMPlus_zero_every_phase {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (x : ℝ) :
    ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)ᶜ),
      Tendsto (fun ε : ℝ ↦ (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im)
        (𝓝[>] 0) (𝓝 0) := by
  have hne : NeBot (ae (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [ae_neBot]
    intro h0
    have := congrArg (fun μ : Measure ℝ ↦ μ univ) h0
    simp [Real.volume_Ioc] at this
  obtain ⟨y₀, hy₀⟩ := (ishiiPastur_ae_rnDeriv_zero hα hv).exists
  obtain ⟨k, hk_ge, hk_lim⟩ := exists_seq_shift_tendsto_mod_one hα x y₀
  let P : Set ℝ := (zeroLyapunovSet α v)ᶜ
  have hPm : MeasurableSet P := (measurableSet_zeroLyapunovSet hv α).compl
  have hpiece : ∀ c : ℤ,
      ∀ᵐ (E : ℝ) ∂(volume.restrict (P ∩ Ioo ((c : ℝ) - 2) ((c : ℝ) + 2))),
        Tendsto (fun ε : ℝ ↦ (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im)
          (𝓝[>] 0) (𝓝 0) := by
    intro c
    let Vc : ℓ∞ℤ := gluedRight (qpPotential α v x) (c : ℝ)
    let Sc : Set ℝ := P ∩ Ioo ((c : ℝ) - 2) ((c : ℝ) + 2)
    have hScm : MeasurableSet Sc := hPm.inter measurableSet_Ioo
    have hScfin : volume Sc < ∞ :=
      (measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hpt_c : ∀ n : ℤ,
        Tendsto (fun j ↦ shiftPotential (k j : ℤ) Vc n)
          atTop (𝓝 (qpPotential α v y₀ n)) := by
      intro n
      refine (tendsto_qpPotential_of_mod_one hv hk_lim n).congr' ?_
      filter_upwards [eventually_ge_atTop (Int.toNat (1 - n))] with j hj
      have hge1 : 1 ≤ n + (k j : ℤ) := by
        have h1 : 1 - n ≤ (j : ℤ) := by omega
        have h2 : (j : ℤ) + 1 ≤ (k j : ℤ) := by exact_mod_cast hk_ge j
        omega
      rw [shiftPotential_apply, gluedRight_apply, ite_eq_left_iff.mpr fun h ↦ absurd hge1 h]
    have hW0_c : ∀ᵐ E ∂(volume.restrict Sc),
        rnDiag (qpPotential α v y₀) (deltaZ 0) E = 0 ∧
        rnDiag (qpPotential α v y₀) (deltaZ 1) E = 0 :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hy₀
    have hdet0 := ae_det_spectralDensityMatrix_eq_zero_of_shift_tendsto
      Vc (qpPotential α v y₀) k hpt_c hScm hScfin hW0_c
    have hdet_lim := ae_restrict_of_ae (s := Sc) (ae_tendsto_det_im_greensMatrix_zero Vc)
    have hbdd_R := ae_restrict_of_ae (s := Sc)
      (ae_liminf_norm_inner_saResolvent_lt_top
        (isSelfAdjoint_rightHalfLineOp (qpPotential α v x)) e0Nat)
    let μR : Measure ℝ := ((rightHalfLineOp (qpPotential α v x)).realSpectralPVM
      (isSelfAdjoint_rightHalfLineOp (qpPotential α v x))).diag e0Nat
    have hpoiss := ae_restrict_of_ae (s := Sc) (ae_tendsto_poissonIntegral_rnDeriv μR)
    filter_upwards [ae_restrict_mem hScm, hdet0, hdet_lim, hbdd_R, hpoiss] with
      E hESc hEd0 hEdlim hEbdd hEpoiss
    have hP_lim : Tendsto (fun ε : ℝ ↦
        (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im)
        (𝓝[>] 0) (𝓝 (Real.pi * (μR.rnDeriv volume E).toReal)) := by
      have hmul := hEpoiss.const_mul Real.pi
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [weylMPlus_def, ← im_inner_saResolvent_eq_poisson
        (isSelfAdjoint_rightHalfLineOp (qpPotential α v x)) E (Set.mem_Ioi.mp hε) e0Nat,
        ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    suffices hL0 : Real.pi * (μR.rnDeriv volume E).toReal = 0 by
      rwa [hL0] at hP_lim
    refine le_antisymm ?_ (mul_nonneg Real.pi_pos.le ENNReal.toReal_nonneg)
    by_contra hpos
    push Not at hpos
    set L : ℝ := Real.pi * (μR.rnDeriv volume E).toReal
    obtain ⟨η, hη, hconst⟩ := constPotential_im_weylMMinus_pos (c : ℝ) E hESc.2.1 hESc.2.2
    obtain ⟨M0, hM0⟩ := hEbdd
    let M : ℝ := max M0 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have h1M_pos : 0 < 1 + M := by linarith
    obtain ⟨δ1, hδ1, hball1⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp hP_lim (L / 2) (by positivity)
    rw [hEd0] at hEdlim
    let τ : ℝ := (Real.pi ^ 2)⁻¹ * (η * (L / 2) / (1 + M) ^ 2)
    have hτ_pos : 0 < τ := by positivity
    obtain ⟨δ2, hδ2, hball2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hEdlim τ hτ_pos
    obtain ⟨ε, hε_mem, hε_norm⟩ := hM0 (min η (min δ1 δ2)) (lt_min hη (lt_min hδ1 hδ2))
    have hε_pos : 0 < ε := hε_mem.1
    have hε_η : ε ∈ Ioo (0 : ℝ) η :=
      ⟨hε_pos, lt_of_lt_of_le hε_mem.2 (min_le_left _ _)⟩
    have hε_δ1 : ε < δ1 :=
      lt_of_lt_of_le hε_mem.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hε_δ2 : ε < δ2 :=
      lt_of_lt_of_le hε_mem.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hP_close := hball1 hε_pos (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_δ1)
    have hD_close := hball2 hε_pos (by simpa [Real.dist_eq, abs_of_pos hε_pos] using hε_δ2)
    rw [Real.dist_eq] at hP_close hD_close
    have hP_lo : L / 2 < (weylMPlus (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I)).im := by
      have := (abs_lt.mp hP_close).1; linarith
    have hD_hi : (Real.pi ^ 2)⁻¹ *
        ((weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I)).im *
          (weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)).im /
          ‖1 - weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I) *
            weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ ^ 2) < τ := by
      have := (abs_lt.mp hD_close).2; linarith
    have hc_im : η ≤ (weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I)).im := by
      rw [weylMMinus_gluedRight]; exact (hconst ε hε_η).1
    have hc_norm : ‖weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I)‖ ≤ 1 := by
      rw [weylMMinus_gluedRight]; exact (hconst ε hε_η).2
    have hP_norm : ‖weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ ≤ M := by
      rw [weylMPlus_gluedRight, weylMPlus_def]
      exact hε_norm.trans (le_max_left _ _)
    have hP_im_lo : L / 2 ≤ (weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)).im := by
      rw [weylMPlus_gluedRight]; exact hP_lo.le
    have hdenom_pos : 0 < ‖1 - weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I) *
        weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ :=
      norm_pos_iff.mpr (one_sub_weylMMinus_mul_weylMPlus_ne_zero Vc (by simp [hε_pos]))
    have hdenom_le : ‖1 - weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I) *
        weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ ≤ 1 + M := by
      calc ‖1 - weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I) *
              weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖
          ≤ ‖(1 : ℂ)‖ + ‖weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I) *
              weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ := norm_sub_le _ _
        _ = 1 + ‖weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I)‖ *
              ‖weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + 1 * M := by gcongr
        _ = 1 + M := by ring
    have hD_lo : τ ≤ (Real.pi ^ 2)⁻¹ *
        ((weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I)).im *
          (weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)).im /
          ‖1 - weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I) *
            weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnum : η * (L / 2) ≤ (weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I)).im *
          (weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)).im :=
        mul_le_mul hc_im hP_im_lo (by positivity) (by linarith)
      have hsq_le : ‖1 - weylMMinus Vc ((E : ℂ) + (ε : ℂ) * I) *
          weylMPlus Vc ((E : ℂ) + (ε : ℂ) * I)‖ ^ 2 ≤ (1 + M) ^ 2 :=
        pow_le_pow_left₀ hdenom_pos.le hdenom_le 2
      exact div_le_div₀ (by linarith [mul_nonneg hη.le (half_pos hpos).le]) hnum
        (pow_pos hdenom_pos 2) hsq_le
    linarith
  have hcov : P = ⋃ c : ℤ, P ∩ Ioo ((c : ℝ) - 2) ((c : ℝ) + 2) := by
    ext E
    simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
    constructor
    · intro hEP
      refine ⟨⌊E⌋, hEP, ?_, ?_⟩
      · linarith [Int.floor_le E]
      · linarith [Int.lt_floor_add_one E]
    · rintro ⟨_, hEP, _⟩; exact hEP
  change ∀ᵐ (E : ℝ) ∂(volume.restrict P), _
  rw [hcov]
  exact (ae_restrict_iUnion_iff _ _).mpr hpiece

private lemma ishiiPastur_ae_rnDiag_zero_site0_every_phase {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (x : ℝ) :
    ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)ᶜ),
      rnDiag (qpPotential α v x) (deltaZ 0) E = 0 := by
  have hZ_neg : zeroLyapunovSet (-α) v = zeroLyapunovSet α v := by
    ext E
    simp only [mem_zeroLyapunovSet, complexifiedLyapunov_qpSchrodinger_neg_alpha hv α (E : ℂ)]
  have hplus := tendsto_im_weylMPlus_zero_every_phase hα hv x
  have hminus := tendsto_im_weylMPlus_zero_every_phase hα.neg hv x
  rw [hZ_neg] at hminus
  have hG_lim := ae_restrict_of_ae (s := (zeroLyapunovSet α v)ᶜ)
    (ae_tendsto_im_greensMatrix (qpPotential α v x) 0)
  have hG_bdd := ae_restrict_of_ae (s := (zeroLyapunovSet α v)ᶜ)
    (ae_liminf_norm_inner_saResolvent_lt_top
      (isSelfAdjoint_discreteSchrodinger (qpPotential α v x)) (deltaZ 0))
  filter_upwards [hplus, hminus, hG_lim, hG_bdd] with E hEP hEM hEG hEbdd
  have hEM' : Tendsto (fun ε : ℝ ↦
      (weylMMinus (shiftPotential (-1) (qpPotential α v x)) ((E : ℂ) + (ε : ℂ) * I)).im)
      (𝓝[>] 0) (𝓝 0) := by
    refine hEM.congr fun ε ↦ ?_
    rw [weylMMinus_eq_weylMPlus_rev]
    congr 2
    ext n
    rw [revPotential_apply, shiftPotential_apply, qpPotential_apply hv, qpPotential_apply hv]
    congr 2
    push_cast
    ring
  have hEbdd' : ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo (0 : ℝ) δ,
      ‖greensFn (qpPotential α v x) ((E : ℂ) + (ε : ℂ) * I) 0 0‖ ≤ M := by
    simpa only [greensFn_def] using hEbdd
  exact rnDiag_deltaZ_zero_eq_zero_of_tendsto_im_weyl_zero (qpPotential α v x) E hEP hEM'
    (hEG 1 1) hEbdd'

/-- **Ishii–Pastur vanishing at every phase `x : ℝ`**: for a.e. `E ∈ (zeroLyapunovSet α v)ᶜ`,
both cyclic diagonal AC densities `rnDiag (qpPotential α v x) (deltaZ 0) E` and
`rnDiag (qpPotential α v x) (deltaZ 1) E` vanish. -/
private lemma ishiiPastur_ae_rnDiag_zero_every_phase {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (x : ℝ) :
    ∀ᵐ (E : ℝ) ∂(volume.restrict (zeroLyapunovSet α v)ᶜ),
      rnDiag (qpPotential α v x) (deltaZ 0) E = 0 ∧
      rnDiag (qpPotential α v x) (deltaZ 1) E = 0 := by
  have h0 := ishiiPastur_ae_rnDiag_zero_site0_every_phase hα hv x
  have h1 := ishiiPastur_ae_rnDiag_zero_site0_every_phase hα hv (x + α)
  have hshift := ae_restrict_of_ae (s := (zeroLyapunovSet α v)ᶜ)
    (rnDiag_shiftPotential_ae_eq (qpPotential α v x) 1 0)
  filter_upwards [h0, h1, hshift] with E hE0 hE1 hEs
  refine ⟨hE0, ?_⟩
  have hpot : shiftPotential 1 (qpPotential α v x) = qpPotential α v (x + α) := by
    simpa using shiftPotential_qpPotential hv α x 1
  have hEs' : rnDiag (qpPotential α v x) (deltaZ 1) E =
      rnDiag (shiftPotential 1 (qpPotential α v x)) (deltaZ 0) E := by
    simpa only [zero_add] using hEs.symm
  rw [hEs', hpot]
  exact hE1

end FullPhaseTransfer

/-! ### 3. Main Theorem: Ishii–Pastur–Kotani Characterization of the AC Spectrum -/

section MainTheorem

/-- **Ishii–Pastur–Kotani and Last–Simon Theorem**: for every irrational `α`, analytic
`1`-periodic real potential `v`, and phase `x : ℝ`, the absolutely continuous spectrum of
`qpSchrodingerOp α v x` equals `(volume.restrict {E : ℝ | L(α, E) = 0}).support`. -/
theorem ishiiPasturKotani_acSpectrum_proof {δ₀ α : ℝ} {v : ℂ → ℂ}
    (hα : Irrational α) (hv : IsAnalyticPotential δ₀ v) (x : ℝ) :
    acSpectrum (qpSchrodingerOp α v x) (isSelfAdjoint_qpSchrodingerOp α v x) =
      (volume.restrict
        {E : ℝ | TransferCocycle.complexifiedLyapunov α
          (qpSchrodingerCocycle (E : ℂ) v) 0 = 0}).support := by
  let V : ℓ∞ℤ := qpPotential α v x
  let μ0 : Measure ℝ := PaperLib.JacobiOperator.schrodingerScalarMeasure V (deltaZ 0)
  let μ1 : Measure ℝ := PaperLib.JacobiOperator.schrodingerScalarMeasure V (deltaZ 1)
  have hac_eq : acSpectrum (qpSchrodingerOp α v x) (isSelfAdjoint_qpSchrodingerOp α v x) =
      (volume.restrict {E : ℝ | 0 < (μ0 + μ1).rnDeriv volume E}).support := by
    have h1 : acSpectrum (qpSchrodingerOp α v x) (isSelfAdjoint_qpSchrodingerOp α v x) =
        acSpectrum (JacobiOperator.discreteSchrodinger V)
          (isSelfAdjoint_discreteSchrodinger V) := by
      simp only [V, qpSchrodingerOp_def]
    rw [h1, acSpectrum_discreteSchrodinger_eq V]
    rfl
  rw [hac_eq, ← zeroLyapunovSet_def α v]
  congr 1
  refine Measure.restrict_congr_set ?_
  have hkot : ∀ᵐ E ∂volume, E ∈ zeroLyapunovSet α v →
      0 < rnDiag V (deltaZ 0) E + rnDiag V (deltaZ 1) E :=
    (ae_restrict_iff' (measurableSet_zeroLyapunovSet hv α)).mp
      (kotani_ae_rnDiag_pos_every_phase hα hv x)
  have hip : ∀ᵐ E ∂volume, E ∉ zeroLyapunovSet α v →
      rnDiag V (deltaZ 0) E = 0 ∧ rnDiag V (deltaZ 1) E = 0 :=
    (ae_restrict_iff' (measurableSet_zeroLyapunovSet hv α).compl).mp
      (ishiiPastur_ae_rnDiag_zero_every_phase hα hv x)
  have hadd : (μ0 + μ1).rnDeriv volume =ᵐ[volume] μ0.rnDeriv volume + μ1.rnDeriv volume :=
    Measure.rnDeriv_add' μ0 μ1 volume
  filter_upwards [hkot, hip, hadd, μ0.rnDeriv_lt_top volume, μ1.rnDeriv_lt_top volume] with
    E hEk hEi hEadd hE0lt hE1lt
  have hsum : (μ0 + μ1).rnDeriv volume E = μ0.rnDeriv volume E + μ1.rnDeriv volume E := hEadd
  rw [hsum]
  constructor
  · intro hpos
    by_contra hnotZ
    obtain ⟨h0, h1⟩ := hEi hnotZ
    have h0' : μ0.rnDeriv volume E = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hE0lt.ne
    have h1' : μ1.rnDeriv volume E = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp h1).resolve_right hE1lt.ne
    rw [h0', h1', add_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hZ
    have hpos := hEk hZ
    by_contra hnotpos
    push Not at hnotpos
    have h01 : μ0.rnDeriv volume E + μ1.rnDeriv volume E = 0 := le_antisymm hnotpos bot_le
    have h0 : μ0.rnDeriv volume E = 0 := (add_eq_zero.mp h01).1
    have h1 : μ1.rnDeriv volume E = 0 := (add_eq_zero.mp h01).2
    have hr0 : rnDiag V (deltaZ 0) E = 0 := by change (μ0.rnDeriv volume E).toReal = 0; simp [h0]
    have hr1 : rnDiag V (deltaZ 1) E = 0 := by change (μ1.rnDeriv volume E).toReal = 0; simp [h1]
    linarith

end MainTheorem

end Dynamics
