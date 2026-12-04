module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqSample
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Bandlimited Convolution, Polarized Plancherel, and Continuous Duality

Continuous Fourier-analytic infrastructure for the Ionescu–Wainger multi-frequency multiplier
theorem:

1. **Continuous convolution & Fourier inversion**: `conv2D` of bounded compactly supported
   measurable functions is continuous (`conv2D_properties`), yielding exact Fourier inversion
   `contFourier (contFourierInv h) = h` for multi-factor convolutions.
2. **Polarized bandlimited Plancherel and lattice-to-integral identities**:
   `integral_mul_conj_contFourierInv` and `hasSum_prod_conj_contFourierInv_lattice`.
3. **Exact bandlimited continuous duality at even exponents `2r ≥ 4`** (`contMult_dual_even_le`):
   using the bandlimited polynomial dual witness `F₀ = H^r * conj(H)^(r - 1)`.
-/

open MeasureTheory Complex
open scoped BigOperators NNReal ENNReal FourierTransform

namespace MeasureTheory.IonescuWainger

noncomputable section

private def conv2D {d : ℕ} (f g : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ η : Fin d → ℝ, f η * g (ξ - η)

private lemma norm_exp_phase_band {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    ‖Complex.exp ((c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ))‖ = 1 := by
  have harg : (c : ℂ) * Complex.I * ∑ i : Fin d, (u i : ℂ) * (v i : ℂ) =
      (((c * ∑ i : Fin d, u i * v i : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma volume_symmCube_band (d : ℕ) (R : ℝ) :
    volume (symmCube d R) = (ENNReal.ofReal (2 * R)) ^ d := by
  have hvol : (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ) :=
    rfl
  change volume (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-R) R) = _
  rw [hvol, Measure.pi_pi]
  simp [Real.volume_Icc, show R - -R = 2 * R by ring]

private lemma volume_symmCube_ne_top_band (d : ℕ) (R : ℝ) : volume (symmCube d R) ≠ ⊤ := by
  rw [volume_symmCube_band]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private lemma integrable_of_bdd_supp_band {d : ℕ} {R B : ℝ}
    {h : (Fin d → ℝ) → ℂ} (hmeas : AEStronglyMeasurable h volume)
    (hbdd : ∀ ξ, ‖h ξ‖ ≤ B) (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0) :
    Integrable h volume := by
  have hdom : Integrable (Set.indicator (symmCube d R) (fun _ : Fin d → ℝ ↦ max B 0)) volume :=
    (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
      (integrableOn_const (volume_symmCube_ne_top_band d R))
  refine hdom.mono' hmeas (ae_of_all _ fun ξ ↦ ?_)
  by_cases hξ : ξ ∈ symmCube d R
  · rw [Set.indicator_of_mem hξ]; exact (hbdd ξ).trans (le_max_left B 0)
  · have hex : ∃ i, R ≤ |ξ i| := by
      by_contra hall; push Not at hall
      exact hξ fun i _ ↦ abs_le.mp (hall i).le
    rw [Set.indicator_of_notMem hξ, hsupp ξ hex, norm_zero]

private lemma continuous_contFourierInv_of_integrable {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh : Integrable h volume) : Continuous (contFourierInv h) := by
  refine continuous_of_dominated (bound := fun ξ ↦ ‖h ξ‖) ?_ ?_ hh.norm ?_
  · intro x
    refine hh.aestronglyMeasurable.mul ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))))
      ).aestronglyMeasurable
  · intro x
    refine ae_of_all _ fun ξ ↦ ?_
    rw [norm_mul]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
        norm_exp_phase_band (2 * Real.pi) x ξ
    rw [h1, mul_one]
  · refine ae_of_all _ fun ξ ↦ Continuous.mul continuous_const ?_
    exact Complex.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const))

private lemma norm_contFourierInv_le_band {d : ℕ} {R B : ℝ} (hR : 0 < R)
    {h : (Fin d → ℝ) → ℂ} (hbdd : ∀ ξ, ‖h ξ‖ ≤ B)
    (hsupp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0) (x : Fin d → ℝ) :
    ‖contFourierInv h x‖ ≤ (2 * R) ^ d * B := by
  have hdom : Integrable (Set.indicator (symmCube d R) (fun _ : Fin d → ℝ ↦ B)) volume :=
    (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
      (integrableOn_const (volume_symmCube_ne_top_band d R))
  calc ‖contFourierInv h x‖
      ≤ ∫ ξ : Fin d → ℝ, ‖h ξ * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Fin d → ℝ, Set.indicator (symmCube d R) (fun _ ↦ B) ξ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
          (ae_of_all _ fun ξ ↦ by
            dsimp only
            by_cases hξ : ξ ∈ symmCube d R
            · rw [Set.indicator_of_mem hξ, norm_mul]
              have h1 : ‖Complex.exp (2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 := by
                simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
                  norm_exp_phase_band (2 * Real.pi) x ξ
              rw [h1, mul_one]; exact hbdd ξ
            · have hex : ∃ i, R ≤ |ξ i| := by
                by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
              rw [Set.indicator_of_notMem hξ, hsupp ξ hex, zero_mul, norm_zero])
    _ = (2 * R) ^ d * B := by
        rw [integral_indicator (show MeasurableSet (symmCube d R) from
              MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
          setIntegral_const, smul_eq_mul, Measure.real_def, volume_symmCube_band,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]

private lemma conv2D_properties {d : ℕ} {R₁ R₂ B₁ B₂ : ℝ}
    (hR₁ : 0 < R₁) (hB₁ : 0 ≤ B₁)
    {f g : (Fin d → ℝ) → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_bdd : ∀ ξ, ‖f ξ‖ ≤ B₁) (hg_bdd : ∀ ξ, ‖g ξ‖ ≤ B₂)
    (hf_supp : ∀ ξ, (∃ i : Fin d, R₁ ≤ |ξ i|) → f ξ = 0)
    (hg_supp : ∀ ξ, (∃ i : Fin d, R₂ ≤ |ξ i|) → g ξ = 0) :
    Continuous (conv2D f g) ∧
    (∀ ξ, ‖conv2D f g ξ‖ ≤ (2 * R₁) ^ d * B₁ * B₂) ∧
    (∀ ξ, (∃ i : Fin d, R₁ + R₂ ≤ |ξ i|) → conv2D f g ξ = 0) ∧
    (∀ x : Fin d → ℝ, contFourierInv (conv2D f g) x = contFourierInv f x * contFourierInv g x) := by
  have hf_int : Integrable f volume := integrable_of_bdd_supp_band hf_meas hf_bdd hf_supp
  have hg_int : Integrable g volume := integrable_of_bdd_supp_band hg_meas hg_bdd hg_supp
  have hcont : Continuous (conv2D f g) := by
    rw [Metric.continuous_iff]
    intro ξ₀ ε hε
    let δ : ℝ := ε / (3 * (B₁ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨gc, hgc_supp, hgc_dist, hgc_cont, hgc_int⟩ :=
      hg_int.exists_hasCompactSupport_integral_sub_le hδ
    obtain ⟨M₀, hM₀⟩ := hgc_supp.exists_bound_of_continuous hgc_cont
    let M : ℝ := max M₀ 0
    have hM : ∀ u : Fin d → ℝ, ‖gc u‖ ≤ M := fun u ↦ (hM₀ u).trans (le_max_left _ _)
    have hconv_gc_cont : Continuous (conv2D f gc) := by
      refine continuous_of_dominated (bound := fun η ↦ ‖f η‖ * M) ?_ ?_ (hf_int.norm.mul_const M) ?_
      · intro ξ
        exact hf_meas.mul (hgc_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · intro ξ
        exact ae_of_all _ fun η ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
      · exact ae_of_all _ fun η ↦ continuous_const.mul
          (hgc_cont.comp (continuous_id.sub continuous_const))
    have hunif : ∀ ξ : Fin d → ℝ, ‖conv2D f g ξ - conv2D f gc ξ‖ ≤ ε / 3 := by
      intro ξ
      have hmp_sub : MeasurePreserving (fun η : Fin d → ℝ ↦ ξ - η) volume volume :=
        Measure.measurePreserving_sub_left volume ξ
      have hint1 : Integrable (fun η : Fin d → ℝ ↦ f η * g (ξ - η)) volume :=
        (hf_int.norm.mul_const B₂).mono'
          (hf_meas.mul (hg_meas.comp_measurePreserving hmp_sub))
          (ae_of_all _ fun η ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg_bdd _) (norm_nonneg _))
      have hint2 : Integrable (fun η : Fin d → ℝ ↦ f η * gc (ξ - η)) volume :=
        (hf_int.norm.mul_const M).mono'
          (hf_meas.mul (hgc_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun η ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
      have hsub : conv2D f g ξ - conv2D f gc ξ =
          ∫ η : Fin d → ℝ, f η * (g (ξ - η) - gc (ξ - η)) := by
        dsimp only [conv2D]; rw [← integral_sub hint1 hint2]
        exact integral_congr_ae (ae_of_all _ fun η ↦ by ring)
      rw [hsub]
      have hint_diff : Integrable (fun η : Fin d → ℝ ↦ ‖g (ξ - η) - gc (ξ - η)‖) volume :=
        memLp_one_iff_integrable.mp
          ((memLp_one_iff_integrable.mpr (hg_int.sub hgc_int).norm).comp_measurePreserving hmp_sub)
      calc ‖∫ η : Fin d → ℝ, f η * (g (ξ - η) - gc (ξ - η))‖
          ≤ ∫ η : Fin d → ℝ, ‖f η * (g (ξ - η) - gc (ξ - η))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ η : Fin d → ℝ, B₁ * ‖g (ξ - η) - gc (ξ - η)‖ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hint_diff.const_mul B₁) (ae_of_all _ fun η ↦ by
                dsimp only; rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hf_bdd η) (norm_nonneg _))
        _ = B₁ * ∫ u : Fin d → ℝ, ‖g u - gc u‖ := by
            rw [integral_const_mul, integral_sub_left_eq_self (fun u ↦ ‖g u - gc u‖) volume ξ]
        _ ≤ B₁ * δ := mul_le_mul_of_nonneg_left hgc_dist hB₁
        _ ≤ ε / 3 := by
            dsimp only [δ]
            have h1 : B₁ * (ε / (3 * (B₁ + 1))) ≤ (B₁ + 1) * (ε / (3 * (B₁ + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have h2 : (B₁ + 1) * (ε / (3 * (B₁ + 1))) = ε / 3 := by
              have hne : B₁ + 1 ≠ 0 := by linarith
              field_simp [hne]
            linarith
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuous_iff.mp hconv_gc_cont ξ₀ (ε / 3) (by positivity)
    refine ⟨r, hr_pos, fun ξ hξ ↦ ?_⟩
    rw [dist_eq_norm]
    have htri : ‖conv2D f g ξ - conv2D f g ξ₀‖ ≤
        ‖conv2D f g ξ - conv2D f gc ξ‖ + ‖conv2D f gc ξ - conv2D f gc ξ₀‖ +
          ‖conv2D f gc ξ₀ - conv2D f g ξ₀‖ := by
      have heq : conv2D f g ξ - conv2D f g ξ₀ =
          (conv2D f g ξ - conv2D f gc ξ) + (conv2D f gc ξ - conv2D f gc ξ₀) +
            (conv2D f gc ξ₀ - conv2D f g ξ₀) := by ring
      rw [heq]
      linarith [norm_add_le (conv2D f g ξ - conv2D f gc ξ) (conv2D f gc ξ - conv2D f gc ξ₀),
        norm_add_le ((conv2D f g ξ - conv2D f gc ξ) + (conv2D f gc ξ - conv2D f gc ξ₀))
          (conv2D f gc ξ₀ - conv2D f g ξ₀)]
    have hmid : ‖conv2D f gc ξ - conv2D f gc ξ₀‖ < ε / 3 := by
      simpa [dist_eq_norm] using hr ξ hξ
    have hlast : ‖conv2D f gc ξ₀ - conv2D f g ξ₀‖ ≤ ε / 3 := by
      rw [norm_sub_rev]; exact hunif ξ₀
    linarith [hunif ξ]
  have hbdd : ∀ ξ, ‖conv2D f g ξ‖ ≤ (2 * R₁) ^ d * B₁ * B₂ := by
    intro ξ
    have hdom : Integrable (Set.indicator (symmCube d R₁) (fun _ : Fin d → ℝ ↦ B₁ * B₂)) volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top_band d R₁))
    calc ‖∫ η : Fin d → ℝ, f η * g (ξ - η)‖
        ≤ ∫ η : Fin d → ℝ, ‖f η * g (ξ - η)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η : Fin d → ℝ, Set.indicator (symmCube d R₁) (fun _ ↦ B₁ * B₂) η := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
            (ae_of_all _ fun η ↦ ?_)
          dsimp only
          by_cases hη : η ∈ symmCube d R₁
          · rw [Set.indicator_of_mem hη, norm_mul]
            exact mul_le_mul (hf_bdd η) (hg_bdd _) (norm_nonneg _) hB₁
          · have hex : ∃ i, R₁ ≤ |η i| := by
              by_contra hall; push Not at hall; exact hη fun i _ ↦ abs_le.mp (hall i).le
            rw [Set.indicator_of_notMem hη, hf_supp η hex, zero_mul, norm_zero]
      _ = (2 * R₁) ^ d * B₁ * B₂ := by
          rw [integral_indicator (show MeasurableSet (symmCube d R₁) from
                MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
            setIntegral_const, smul_eq_mul, Measure.real_def, volume_symmCube_band,
            ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
          ring
  have hsupp : ∀ ξ, (∃ i : Fin d, R₁ + R₂ ≤ |ξ i|) → conv2D f g ξ = 0 := by
    intro ξ ⟨i, hi⟩
    refine integral_eq_zero_of_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    by_cases hη : R₁ ≤ |η i|
    · simp [hf_supp η ⟨i, hη⟩]
    · push Not at hη
      have hdiff : R₂ ≤ |(ξ - η) i| := by
        have htri := abs_sub_abs_le_abs_sub (ξ i) (η i)
        rw [Pi.sub_apply]; linarith
      simp [hg_supp (ξ - η) ⟨i, hdiff⟩]
  have hcf : ∀ x : Fin d → ℝ,
      contFourierInv (conv2D f g) x = contFourierInv f x * contFourierInv g x := by
    intro x
    let E : (Fin d → ℝ) → ℂ :=
      fun u ↦ Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (u i : ℂ))
    have hE_norm : ∀ u, ‖E u‖ = 1 := fun u ↦ by
      simpa [E, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        norm_exp_phase_band (2 * Real.pi) x u
    have hE_add : ∀ u v, E (u + v) = E u * E v := fun u v ↦ by
      dsimp only [E]; rw [← Complex.exp_add]; congr 1
      simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
    have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        f p.2 * g (p.1 - p.2)) (volume.prod volume) := by
      have h1 : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ f p.2 * g p.1)
          (volume.prod volume) :=
        (hg_int.mul_prod hf_int).congr (ae_of_all _ fun ⟨_, _⟩ ↦ mul_comm _ _)
      let eSub : (Fin d → ℝ) × (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ) :=
        { toEquiv :=
            { toFun := fun p ↦ (p.1 - p.2, p.2)
              invFun := fun p ↦ (p.1 + p.2, p.2)
              left_inv := fun ⟨_, _⟩ ↦ by simp
              right_inv := fun ⟨_, _⟩ ↦ by simp }
          measurable_toFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd
          measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
      have hmp : MeasurePreserving eSub (volume.prod volume) (volume.prod volume) :=
        MeasureTheory.measurePreserving_sub_prod volume volume
      exact (hmp.integrable_comp_emb eSub.measurableEmbedding).mpr h1
    have hprodE : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (f p.2 * g (p.1 - p.2)) * E p.1) (volume.prod volume) := by
      refine hprod_int.norm.mono' ?_ (ae_of_all _ fun p ↦ by rw [norm_mul, hE_norm, mul_one])
      have hEc : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ E p.1 := by
        dsimp only [E]; fun_prop
      exact hprod_int.aestronglyMeasurable.mul hEc.aestronglyMeasurable
    have hL : contFourierInv (conv2D f g) x =
        ∫ ξ : Fin d → ℝ, ∫ η : Fin d → ℝ, (f η * g (ξ - η)) * E ξ :=
      integral_congr_ae (ae_of_all _ fun ξ ↦ by
        change (∫ η : Fin d → ℝ, f η * g (ξ - η)) * E ξ = _; rw [← integral_mul_const])
    rw [hL, integral_integral_swap hprodE]
    have hinner : ∀ η : Fin d → ℝ,
        (∫ ξ : Fin d → ℝ, (f η * g (ξ - η)) * E ξ) = (f η * E η) * contFourierInv g x := by
      intro η
      rw [← integral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
        (fun ζ : Fin d → ℝ ↦ (f η * g (ζ - η)) * E ζ) η]
      have hrew : ∀ ζ : Fin d → ℝ,
          (f η * g ((ζ + η) - η)) * E (ζ + η) = (f η * E η) * (g ζ * E ζ) := fun ζ ↦ by
        rw [add_sub_cancel_right, hE_add]; ring
      simp_rw [hrew, integral_const_mul]; rfl
    simp_rw [hinner, integral_mul_const]; rfl
  exact ⟨hcont, hbdd, hsupp, hcf⟩

private lemma exists_convProd_band {d : ℕ} :
    ∀ {r : ℕ}, 1 ≤ r → ∀ {R B : ℝ}, 0 < R → 0 ≤ B →
      ∀ {g : Fin r → (Fin d → ℝ) → ℂ},
        (∀ j, AEStronglyMeasurable (g j) volume) →
        (∀ j ξ, ‖g j ξ‖ ≤ B) →
        (∀ j ξ, (∃ i : Fin d, R ≤ |ξ i|) → g j ξ = 0) →
        ∃ (h : (Fin d → ℝ) → ℂ) (Bh : ℝ), 0 ≤ Bh ∧
          AEStronglyMeasurable h volume ∧
          (2 ≤ r → Continuous h) ∧
          (∀ ξ, ‖h ξ‖ ≤ Bh) ∧
          (∀ ξ, (∃ i : Fin d, (r : ℝ) * R ≤ |ξ i|) → h ξ = 0) ∧
          (∀ x : Fin d → ℝ, contFourierInv h x = ∏ j : Fin r, contFourierInv (g j) x) := by
  intro r
  induction r with
  | zero => intro hr; omega
  | succ r ih =>
    intro _ R B hR hB g hmeas hbdd hsupp
    cases r with
    | zero =>
      refine ⟨g 0, B, hB, hmeas 0, fun h2 ↦ absurd h2 (by omega), hbdd 0, ?_, fun x ↦ by simp⟩
      intro ξ ⟨i, hi⟩; exact hsupp 0 ξ ⟨i, by simpa using hi⟩
    | succ m =>
      obtain ⟨h', Bh', hBh'_nn, hh'_meas, _, hh'_bdd, hh'_supp, hh'_eq⟩ :=
        ih (by omega) hR hB (g := fun j : Fin (m + 1) ↦ g j.succ)
          (fun j ↦ hmeas j.succ) (fun j ↦ hbdd j.succ) (fun j ↦ hsupp j.succ)
      obtain ⟨hcont, hcb, hcs, hcf⟩ := conv2D_properties hR hB
        (hmeas 0) hh'_meas (hbdd 0) hh'_bdd (hsupp 0) hh'_supp
      refine ⟨conv2D (g 0) h', (2 * R) ^ d * B * Bh', by positivity,
        hcont.aestronglyMeasurable, fun _ ↦ hcont, hcb, ?_, fun x ↦ ?_⟩
      · intro ξ ⟨i, hi⟩
        refine hcs ξ ⟨i, ?_⟩
        have hcast : (((m + 1 + 1 : ℕ) : ℝ) * R) = R + ((m + 1 : ℕ) : ℝ) * R := by
          push_cast; ring
        linarith
      · rw [hcf x, hh'_eq x]; exact (Fin.prod_univ_succ fun j ↦ contFourierInv (g j) x).symm

private lemma contFourier_contFourierInv_eq_of_continuous {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hcont : Continuous h) (hint : Integrable h volume)
    (hinv_int : Integrable (contFourierInv h) volume) :
    contFourier (contFourierInv h) = h := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hmp_of : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ))
      volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hinner : ∀ u v : Fin d → ℝ,
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) =
        ∑ i : Fin d, u i * v i := fun u v ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hfE : ∀ (F : (Fin d → ℝ) → ℂ) (ξ : EuclideanSpace ℝ (Fin d)),
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ F (WithLp.ofLp x)) ξ =
        contFourier F (WithLp.ofLp ξ) := fun F ξ ↦ by
    rw [Real.fourier_eq', ← hmp.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑(-2 * Real.pi * @inner ℝ _ _ x ξ) * Complex.I) • F (WithLp.ofLp x))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [MeasurableEquiv.coe_toLp]
    have hξ : WithLp.toLp 2 (WithLp.ofLp ξ) = ξ := rfl
    rw [← hξ, hinner, smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  have hfInvE : ∀ (G : (Fin d → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin d)),
      𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ G (WithLp.ofLp ξ)) x =
        contFourierInv G (WithLp.ofLp x) := fun G x ↦ by
    rw [Real.fourierInv_eq', ← hmp.integral_comp' (g := fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑(2 * Real.pi * @inner ℝ _ _ ξ x) * Complex.I) • G (WithLp.ofLp ξ))]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [MeasurableEquiv.coe_toLp]
    have hx : WithLp.toLp 2 (WithLp.ofLp x) = x := rfl
    rw [← hx, hinner, smul_eq_mul, mul_comm]; congr 2
    have hsum : (∑ i : Fin d, ξ i * (WithLp.ofLp x) i) = ∑ i : Fin d, (WithLp.ofLp x) i * ξ i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum]; push_cast; ring
  let hE : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ h (WithLp.ofLp ξ)
  have hhE_cont : Continuous hE := hcont.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hhE_int : Integrable hE volume :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hint).comp_measurePreserving hmp_of)
  have hinv_eq : 𝓕⁻ hE = fun x ↦ contFourierInv h (WithLp.ofLp x) := by
    ext x; exact hfInvE h x
  have hfour_eq : 𝓕 hE = fun x ↦ contFourier h (WithLp.ofLp x) := by
    ext x; exact hfE h x
  have hhE_four_int : Integrable (𝓕 hE) volume := by
    have hneg : contFourier h = fun x ↦ contFourierInv h (-x) := funext fun x ↦ by
      change ∫ ξ : Fin d → ℝ, h ξ *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (ξ i : ℂ) * (x i : ℂ)) =
        ∫ ξ : Fin d → ℝ, h ξ *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((-x) i : ℂ) * (ξ i : ℂ))
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only; congr 2
      have hsum : (∑ i : Fin d, ((-x) i : ℂ) * (ξ i : ℂ)) =
          -(∑ i : Fin d, (ξ i : ℂ) * (x i : ℂ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Pi.neg_apply, Complex.ofReal_neg]; ring
      rw [hsum]; ring
    have hcf_int : Integrable (contFourier h) volume := by
      rw [hneg]; exact hinv_int.comp_neg
    rw [hfour_eq]
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hcf_int).comp_measurePreserving hmp_of)
  have heq := hhE_cont.fourier_fourierInv_eq hhE_int hhE_four_int
  funext ξ
  have hpt := congrFun heq (WithLp.toLp 2 ξ)
  rw [hinv_eq, hfE (contFourierInv h)] at hpt
  exact hpt

private lemma complex_polarize (a b : ℂ) :
    a * starRingEnd ℂ b =
      (1 / 4 : ℂ) * (((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ)) := by
  have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnsq, hnsq, hnsq, hnsq]
  simp only [map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma contFourierInv_linear_comb {d : ℕ} {R B : ℝ}
    {h₁ h₂ : (Fin d → ℝ) → ℂ}
    (hm₁ : AEStronglyMeasurable h₁ volume) (hm₂ : AEStronglyMeasurable h₂ volume)
    (hb₁ : ∀ ξ, ‖h₁ ξ‖ ≤ B) (hb₂ : ∀ ξ, ‖h₂ ξ‖ ≤ B)
    (hs₁ : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h₁ ξ = 0)
    (hs₂ : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h₂ ξ = 0) (c : ℂ) (x : Fin d → ℝ) :
    contFourierInv (fun ξ ↦ h₁ ξ + c * h₂ ξ) x =
      contFourierInv h₁ x + c * contFourierInv h₂ x := by
  have hi₁ := integrable_of_bdd_supp_band hm₁ hb₁ hs₁
  have hi₂ := integrable_of_bdd_supp_band hm₂ hb₂ hs₂
  let E : (Fin d → ℝ) → ℂ :=
    fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
  have hE1 : ∀ ξ, ‖E ξ‖ = 1 := fun ξ ↦ by
    simpa [E, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      norm_exp_phase_band (2 * Real.pi) x ξ
  have hEc : Continuous E := by dsimp only [E]; fun_prop
  have hiE₁ : Integrable (fun ξ ↦ h₁ ξ * E ξ) volume :=
    hi₁.norm.mono' (hm₁.mul hEc.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by rw [norm_mul, hE1, mul_one])
  have hiE₂ : Integrable (fun ξ ↦ h₂ ξ * E ξ) volume :=
    hi₂.norm.mono' (hm₂.mul hEc.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by rw [norm_mul, hE1, mul_one])
  change ∫ ξ : Fin d → ℝ, (h₁ ξ + c * h₂ ξ) * E ξ =
    (∫ ξ : Fin d → ℝ, h₁ ξ * E ξ) + c * ∫ ξ : Fin d → ℝ, h₂ ξ * E ξ
  have hrew : ∀ ξ, (h₁ ξ + c * h₂ ξ) * E ξ = h₁ ξ * E ξ + c * (h₂ ξ * E ξ) := fun _ ↦ by ring
  simp_rw [hrew]
  rw [integral_add hiE₁ (hiE₂.const_mul c), integral_const_mul]

public section

/-- **Polarized bandlimited Plancherel theorem** on `ℝ^d`. -/
public theorem integral_mul_conj_contFourierInv {d : ℕ} {R B : ℝ} (hR : 0 < R)
    {h₁ h₂ : (Fin d → ℝ) → ℂ}
    (hm₁ : AEStronglyMeasurable h₁ volume) (hm₂ : AEStronglyMeasurable h₂ volume)
    (hb₁ : ∀ ξ, ‖h₁ ξ‖ ≤ B) (hb₂ : ∀ ξ, ‖h₂ ξ‖ ≤ B)
    (hs₁ : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h₁ ξ = 0)
    (hs₂ : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h₂ ξ = 0) :
    Integrable (fun x : Fin d → ℝ ↦
      contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x)) volume ∧
    ∫ x : Fin d → ℝ, contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x) =
      ∫ ξ : Fin d → ℝ, h₁ ξ * starRingEnd ℂ (h₂ ξ) := by
  have hcomb : ∀ c : ℂ, ‖c‖ = 1 →
      Integrable (fun x : Fin d → ℝ ↦ ‖contFourierInv h₁ x + c * contFourierInv h₂ x‖ ^ 2) volume ∧
      ∫ x : Fin d → ℝ, ‖contFourierInv h₁ x + c * contFourierInv h₂ x‖ ^ 2 =
        ∫ ξ : Fin d → ℝ, ‖h₁ ξ + c * h₂ ξ‖ ^ 2 := by
    intro c hc
    have hpl := integral_sq_norm_contFourierInv hR (B := 2 * max B 0)
      (h := fun ξ ↦ h₁ ξ + c * h₂ ξ) (hm₁.add (hm₂.const_mul c))
      (fun ξ ↦ (norm_add_le _ _).trans (by
        rw [norm_mul, hc, one_mul]
        linarith [(hb₁ ξ).trans (le_max_left B 0), (hb₂ ξ).trans (le_max_left B 0)]))
      (fun ξ hξ ↦ by rw [hs₁ ξ hξ, hs₂ ξ hξ, mul_zero, add_zero])
    have heq := contFourierInv_linear_comb hm₁ hm₂ hb₁ hb₂ hs₁ hs₂ c
    simpa only [heq] using hpl
  obtain ⟨hi1, he1⟩ := hcomb 1 (by simp)
  obtain ⟨hi2, he2⟩ := hcomb (-1) (by simp)
  obtain ⟨hi3, he3⟩ := hcomb Complex.I (by simp)
  obtain ⟨hi4, he4⟩ := hcomb (-Complex.I) (by simp)
  have hofC : ∀ {g : (Fin d → ℝ) → ℝ}, Integrable g volume →
      Integrable (fun x ↦ (g x : ℂ)) volume := fun hg ↦ Complex.ofRealCLM.integrable_comp hg
  have hpol_x : ∀ x : Fin d → ℝ,
      contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x) =
        (1 / 4 : ℂ) * (((‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
          ((‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((‖contFourierInv h₁ x + Complex.I * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
          Complex.I *
            ((‖contFourierInv h₁ x + (-Complex.I) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) :=
    fun x ↦ by
      simpa only [one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using
        complex_polarize (contFourierInv h₁ x) (contFourierInv h₂ x)
  have hpol_ξ : ∀ ξ : Fin d → ℝ,
      h₁ ξ * starRingEnd ℂ (h₂ ξ) =
        (1 / 4 : ℂ) * (((‖h₁ ξ + 1 * h₂ ξ‖ ^ 2 : ℝ) : ℂ) -
          ((‖h₁ ξ + (-1) * h₂ ξ‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((‖h₁ ξ + Complex.I * h₂ ξ‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * ((‖h₁ ξ + (-Complex.I) * h₂ ξ‖ ^ 2 : ℝ) : ℂ)) := fun ξ ↦ by
    simpa only [one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using
      complex_polarize (h₁ ξ) (h₂ ξ)
  have hdom_ξ : ∀ c : ℂ, ‖c‖ = 1 →
      Integrable (fun ξ : Fin d → ℝ ↦ ((‖h₁ ξ + c * h₂ ξ‖ ^ 2 : ℝ) : ℂ)) volume := fun c hc ↦
    integrable_of_bdd_supp_band (R := R) (B := (2 * max B 0) ^ 2)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((hm₁.add (hm₂.const_mul c)).norm.pow 2))
      (fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_add_le _ _).trans (by
            rw [norm_mul, hc, one_mul]
            linarith [(hb₁ ξ).trans (le_max_left B 0), (hb₂ ξ).trans (le_max_left B 0)])) 2)
      (fun ξ hξ ↦ by rw [hs₁ ξ hξ, hs₂ ξ hξ, mul_zero, add_zero, norm_zero]; simp)
  have hint_x : Integrable (fun x : Fin d → ℝ ↦
      contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x)) volume := by
    simp_rw [hpol_x]
    exact ((((hofC hi1).sub (hofC hi2)).add ((hofC hi3).const_mul _)).sub
      ((hofC hi4).const_mul _)).const_mul _
  have hint_pol : ∀ {f₁ f₂ f₃ f₄ : (Fin d → ℝ) → ℝ},
      Integrable f₁ volume → Integrable f₂ volume → Integrable f₃ volume → Integrable f₄ volume →
      ∫ x : Fin d → ℝ, (1 / 4 : ℂ) *
        ((((f₁ x : ℂ) - (f₂ x : ℂ)) + Complex.I * (f₃ x : ℂ)) - Complex.I * (f₄ x : ℂ)) =
      (1 / 4 : ℂ) *
        (((((∫ x, f₁ x : ℝ) : ℂ) - ((∫ x, f₂ x : ℝ) : ℂ)) +
          Complex.I * ((∫ x, f₃ x : ℝ) : ℂ)) - Complex.I * ((∫ x, f₄ x : ℝ) : ℂ)) := by
    intro f₁ f₂ f₃ f₄ h1 h2 h3 h4
    have hc1 : Integrable (fun x ↦ (f₁ x : ℂ)) volume := hofC h1
    have hc2 : Integrable (fun x ↦ (f₂ x : ℂ)) volume := hofC h2
    have hc3 : Integrable (fun x ↦ Complex.I * (f₃ x : ℂ)) volume := (hofC h3).const_mul Complex.I
    have hc4 : Integrable (fun x ↦ Complex.I * (f₄ x : ℂ)) volume := (hofC h4).const_mul Complex.I
    have hc12 : Integrable (fun x ↦ (f₁ x : ℂ) - (f₂ x : ℂ)) volume := hc1.sub hc2
    have hc123 : Integrable (fun x ↦ (f₁ x : ℂ) - (f₂ x : ℂ) + Complex.I * (f₃ x : ℂ)) volume :=
      hc12.add hc3
    have hintC : ∀ {φ : (Fin d → ℝ) → ℝ}, Integrable φ volume →
        ∫ x : Fin d → ℝ, (φ x : ℂ) = ((∫ x : Fin d → ℝ, φ x : ℝ) : ℂ) := fun hφ ↦ by
      simpa using Complex.ofRealCLM.integral_comp_comm hφ
    rw [integral_const_mul, integral_sub hc123 hc4, integral_add hc12 hc3, integral_sub hc1 hc2,
      integral_const_mul, integral_const_mul, hintC h1, hintC h2, hintC h3, hintC h4]
  have hdom_r : ∀ c : ℂ, ‖c‖ = 1 →
      Integrable (fun ξ : Fin d → ℝ ↦ ‖h₁ ξ + c * h₂ ξ‖ ^ 2) volume := fun c hc ↦
    (hdom_ξ c hc).re
  refine ⟨hint_x, ?_⟩
  simp_rw [hpol_x, hpol_ξ]
  rw [hint_pol hi1 hi2 hi3 hi4,
    hint_pol (hdom_r 1 (by simp)) (hdom_r (-1) (by simp))
      (hdom_r Complex.I (by simp)) (hdom_r (-Complex.I) (by simp)),
    he1, he2, he3, he4]

/-- **Polarized multi-factor lattice-to-integral identity**: for `2r` bandlimited functions
supported in `[-R, R]^d` with `r * R ≤ 1 / (2 * L)`, the lattice sum of
`∏ j : Fin r, (contFourierInv (g (2j)) * conj (contFourierInv (g (2j+1))))` on `L * ℤ^d + c`
equals `L⁻¹^d` times its `ℝ^d` integral. -/
public theorem hasSum_prod_conj_contFourierInv_lattice {d r L : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L)
    {R B : ℝ} (hR : 0 < R) (hRL : (r : ℝ) * R ≤ 1 / (2 * (L : ℝ)))
    {g : Fin (2 * r) → (Fin d → ℝ) → ℂ}
    (hmeas : ∀ t, AEStronglyMeasurable (g t) volume)
    (hbdd : ∀ t ξ, ‖g t ξ‖ ≤ B)
    (hsupp : ∀ t ξ, (∃ i : Fin d, R ≤ |ξ i|) → g t ξ = 0)
    (c : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ ↦
      ∏ j : Fin r, (contFourierInv (g ⟨2 * j.1, by omega⟩) x *
        starRingEnd ℂ (contFourierInv (g ⟨2 * j.1 + 1, by omega⟩) x))) volume ∧
    HasSum (fun b : Fin d → ℤ ↦
        ∏ j : Fin r,
          (contFourierInv (g ⟨2 * j.1, by omega⟩) (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) *
            starRingEnd ℂ (contFourierInv (g ⟨2 * j.1 + 1, by omega⟩)
              (fun i ↦ (L : ℝ) * (b i : ℝ) + c i))))
      (((L : ℂ)⁻¹ ^ d) * ∫ x : Fin d → ℝ,
        ∏ j : Fin r, (contFourierInv (g ⟨2 * j.1, by omega⟩) x *
          starRingEnd ℂ (contFourierInv (g ⟨2 * j.1 + 1, by omega⟩) x))) := by
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  obtain ⟨h₁, B₁, hB₁, hm₁, _, hb₁, hs₁, heq₁⟩ :=
    exists_convProd_band hr hR hB0 (g := fun j : Fin r ↦ g ⟨2 * j.1, by omega⟩)
      (fun j ↦ hmeas _) (fun j ξ ↦ (hbdd _ ξ).trans (le_max_left B 0)) (fun j ↦ hsupp _)
  obtain ⟨h₂, B₂, _, hm₂, _, hb₂, hs₂, heq₂⟩ :=
    exists_convProd_band hr hR hB0 (g := fun j : Fin r ↦ g ⟨2 * j.1 + 1, by omega⟩)
      (fun j ↦ hmeas _) (fun j ξ ↦ (hbdd _ ξ).trans (le_max_left B 0)) (fun j ↦ hsupp _)
  let Bm : ℝ := max B₁ B₂
  have hb₁' : ∀ ξ, ‖h₁ ξ‖ ≤ Bm := fun ξ ↦ (hb₁ ξ).trans (le_max_left _ _)
  have hb₂' : ∀ ξ, ‖h₂ ξ‖ ≤ Bm := fun ξ ↦ (hb₂ ξ).trans (le_max_right _ _)
  have hrR : 0 < (r : ℝ) * R := by positivity
  have hprod_eq : ∀ x : Fin d → ℝ,
      (∏ j : Fin r, (contFourierInv (g ⟨2 * j.1, by omega⟩) x *
        starRingEnd ℂ (contFourierInv (g ⟨2 * j.1 + 1, by omega⟩) x))) =
      contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x) := fun x ↦ by
    rw [heq₁ x, heq₂ x, map_prod, Finset.prod_mul_distrib]
  have hcomb : ∀ α : ℂ, ‖α‖ = 1 →
      Integrable (fun x : Fin d → ℝ ↦ ‖contFourierInv h₁ x + α * contFourierInv h₂ x‖ ^ 2) volume ∧
      HasSum (fun b : Fin d → ℤ ↦
          ‖contFourierInv h₁ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) +
            α * contFourierInv h₂ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2)
        ((L : ℝ)⁻¹ ^ d * ∫ x : Fin d → ℝ,
          ‖contFourierInv h₁ x + α * contFourierInv h₂ x‖ ^ 2) := by
    intro α hα
    have hlat := hasSum_sq_contFourierInv_lattice hL hrR hRL (B := 2 * Bm)
      (h := fun ξ ↦ h₁ ξ + α * h₂ ξ) (hm₁.add (hm₂.const_mul α))
      (fun ξ ↦ (norm_add_le _ _).trans (by
        rw [norm_mul, hα, one_mul]; linarith [hb₁' ξ, hb₂' ξ]))
      (fun ξ hξ ↦ by rw [hs₁ ξ hξ, hs₂ ξ hξ, mul_zero, add_zero]) c
    have heq := contFourierInv_linear_comb hm₁ hm₂ hb₁' hb₂' hs₁ hs₂ α
    simpa only [heq] using hlat
  obtain ⟨hi1, hs1⟩ := hcomb 1 (by simp)
  obtain ⟨hi2, hs2⟩ := hcomb (-1) (by simp)
  obtain ⟨hi3, hs3⟩ := hcomb Complex.I (by simp)
  obtain ⟨hi4, hs4⟩ := hcomb (-Complex.I) (by simp)
  have hofC : ∀ {φ : (Fin d → ℝ) → ℝ}, Integrable φ volume →
      Integrable (fun x ↦ (φ x : ℂ)) volume := fun hφ ↦ Complex.ofRealCLM.integrable_comp hφ
  have hpol : ∀ x : Fin d → ℝ,
      contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x) =
        (1 / 4 : ℂ) * (((‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
          ((‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((‖contFourierInv h₁ x + Complex.I * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
          Complex.I *
            ((‖contFourierInv h₁ x + (-Complex.I) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) :=
    fun x ↦ by
      simpa only [one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg] using
        complex_polarize (contFourierInv h₁ x) (contFourierInv h₂ x)
  simp_rw [hprod_eq]
  have hint : Integrable (fun x ↦ contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x))
      volume := by
    simp_rw [hpol]
    exact ((((hofC hi1).sub (hofC hi2)).add ((hofC hi3).const_mul _)).sub
      ((hofC hi4).const_mul _)).const_mul _
  refine ⟨hint, ?_⟩
  have hc1 := Complex.ofRealCLM.hasSum hs1
  have hc2 := Complex.ofRealCLM.hasSum hs2
  have hc3 := (Complex.ofRealCLM.hasSum hs3).mul_left Complex.I
  have hc4 := (Complex.ofRealCLM.hasSum hs4).mul_left Complex.I
  have hhs := (((hc1.sub hc2).add hc3).sub hc4).mul_left (1 / 4 : ℂ)
  have hfun : (fun b : Fin d → ℤ ↦
      contFourierInv h₁ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) *
        starRingEnd ℂ (contFourierInv h₂ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i))) =
      fun b ↦ (1 / 4 : ℂ) *
        ((((‖contFourierInv h₁ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) +
            1 * contFourierInv h₂ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2 : ℝ) : ℂ) -
          ((‖contFourierInv h₁ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) +
            (-1) * contFourierInv h₂ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((‖contFourierInv h₁ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) +
            Complex.I * contFourierInv h₂ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * ((‖contFourierInv h₁ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i) +
            (-Complex.I) * contFourierInv h₂ (fun i ↦ (L : ℝ) * (b i : ℝ) + c i)‖ ^ 2 : ℝ) : ℂ)) :=
    funext fun b ↦ hpol _
  have hval : (1 / 4 : ℂ) *
      ((((((L : ℝ)⁻¹ ^ d * ∫ x, ‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
        (((L : ℝ)⁻¹ ^ d * ∫ x, ‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) +
        Complex.I * (((L : ℝ)⁻¹ ^ d *
          ∫ x, ‖contFourierInv h₁ x + Complex.I * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((L : ℝ)⁻¹ ^ d *
          ∫ x, ‖contFourierInv h₁ x + (-Complex.I) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) =
      ((L : ℂ)⁻¹ ^ d) * ∫ x : Fin d → ℝ,
        contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x) := by
    have hrhs_int : ∫ x : Fin d → ℝ, contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x) =
        (1 / 4 : ℂ) *
          ((((∫ x : Fin d → ℝ, ‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
            ((∫ x : Fin d → ℝ, ‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((∫ x : Fin d → ℝ,
              ‖contFourierInv h₁ x + Complex.I * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) -
            Complex.I * ((∫ x : Fin d → ℝ,
              ‖contFourierInv h₁ x + (-Complex.I) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) := by
      have hfn : (fun x : Fin d → ℝ ↦ contFourierInv h₁ x * starRingEnd ℂ (contFourierInv h₂ x)) =
          fun x ↦ (1 / 4 : ℂ) *
            ((((‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
              ((‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) +
              Complex.I *
                ((‖contFourierInv h₁ x + Complex.I * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) -
              Complex.I *
                ((‖contFourierInv h₁ x + (-Complex.I) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) :=
        funext hpol
      rw [hfn]
      have hc1' : Integrable (fun x ↦
          ((‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) volume := hofC hi1
      have hc2' : Integrable (fun x ↦
          ((‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) volume := hofC hi2
      have hc3' : Integrable (fun x ↦ Complex.I *
          ((‖contFourierInv h₁ x + Complex.I * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) volume :=
        (hofC hi3).const_mul Complex.I
      have hc4' : Integrable (fun x ↦ Complex.I *
          ((‖contFourierInv h₁ x + (-Complex.I) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) volume :=
        (hofC hi4).const_mul Complex.I
      have hc12' : Integrable (fun x ↦
          ((‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
          ((‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ)) volume :=
        hc1'.sub hc2'
      have hc123' : Integrable (fun x ↦
          ((‖contFourierInv h₁ x + 1 * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) -
          ((‖contFourierInv h₁ x + (-1) * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((‖contFourierInv h₁ x + Complex.I * contFourierInv h₂ x‖ ^ 2 : ℝ) : ℂ))
          volume := hc12'.add hc3'
      have hintC : ∀ {φ : (Fin d → ℝ) → ℝ}, Integrable φ volume →
          ∫ x : Fin d → ℝ, (φ x : ℂ) = ((∫ x : Fin d → ℝ, φ x : ℝ) : ℂ) := fun hφ ↦ by
        simpa using Complex.ofRealCLM.integral_comp_comm hφ
      rw [integral_const_mul, integral_sub hc123' hc4', integral_add hc12' hc3',
        integral_sub hc1' hc2', integral_const_mul, integral_const_mul,
        hintC hi1, hintC hi2, hintC hi3, hintC hi4]
    rw [hrhs_int]; push_cast; ring
  rw [hfun, ← hval]
  exact hhs

/-- **Exact bandlimited continuous duality** at even exponent `2r ≥ 4` (`r ≥ 2`):
from the continuous `L^q` bound (`q = 2r / (2r - 1) ∈ (1, 2)`) for `m : Fin M → (Fin d → ℝ) → ℂ`,
deduce the dual `L^{2r}` bound for `∑ k, contFourierInv ((conj ∘ m k) * gHat k)` on any
bandlimited `gHat k`. -/
public theorem contMult_dual_even_le {d r M : ℕ} (hr : 2 ≤ r)
    {R B Bg : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hBg : 0 ≤ Bg)
    {m : Fin M → (Fin d → ℝ) → ℂ} {A : ℝ≥0}
    (hm_meas : ∀ k, AEStronglyMeasurable (m k) volume)
    (hm_bdd : ∀ k ξ, ‖m k ξ‖ ≤ B)
    (hm_supp : ∀ k ξ, (∃ i : Fin d, R ≤ |ξ i|) → m k ξ = 0)
    (hcont_q : ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
      Integrable (contFourier F) volume →
      eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin M, ‖contMult (m k) F x‖ ^ 2))
        (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume ≤
      (A : ℝ≥0∞) * eLpNorm F (ENNReal.ofReal ((2 * (r : ℝ)) / (2 * (r : ℝ) - 1))) volume)
    {gHat : Fin M → (Fin d → ℝ) → ℂ}
    (hg_meas : ∀ k, AEStronglyMeasurable (gHat k) volume)
    (hg_bdd : ∀ k ξ, ‖gHat k ξ‖ ≤ Bg)
    (hg_supp : ∀ k ξ, (∃ i : Fin d, 2 * R ≤ |ξ i|) → gHat k ξ = 0) :
    ∫ x : Fin d → ℝ,
        ‖∑ k : Fin M, contFourierInv (fun ξ ↦ starRingEnd ℂ (m k ξ) * gHat k ξ) x‖ ^ (2 * r) ≤
      (A : ℝ) ^ (2 * r) * ∫ x : Fin d → ℝ,
        (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) ^ r := by
  let p : ℝ := 2 * (r : ℝ)
  let q : ℝ := p / (p - 1)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp_gt2 : (2 : ℝ) < p := by dsimp only [p]; linarith
  have hp_gt1 : (1 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < p - 1 := by linarith
  have hq_pos : 0 < q := div_pos (by linarith) hp1_pos
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    dsimp only [q]
    field_simp [show p ≠ 0 by linarith, hp1_pos.ne']
    ring
  let h : (Fin d → ℝ) → ℂ := fun ξ ↦ ∑ k : Fin M, starRingEnd ℂ (m k ξ) * gHat k ξ
  have hh_meas : AEStronglyMeasurable h volume :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (Complex.continuous_conj.comp_aestronglyMeasurable (hm_meas k)).mul (hg_meas k)
  let Bh : ℝ := (M : ℝ) * B * Bg
  have hBh0 : 0 ≤ Bh := by positivity
  have hh_bdd : ∀ ξ, ‖h ξ‖ ≤ Bh := fun ξ ↦ by
    calc ‖∑ k : Fin M, starRingEnd ℂ (m k ξ) * gHat k ξ‖
        ≤ ∑ k : Fin M, ‖starRingEnd ℂ (m k ξ) * gHat k ξ‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin M, (B * Bg) := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul (hm_bdd k ξ) (hg_bdd k ξ) (norm_nonneg _) hB
      _ = Bh := by simp [Bh, mul_assoc]
  have hh_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → h ξ = 0 := fun ξ hξ ↦
    Finset.sum_eq_zero fun k _ ↦ by rw [hm_supp k ξ hξ, map_zero, zero_mul]
  let H : (Fin d → ℝ) → ℂ := contFourierInv h
  have hH_eq : ∀ x : Fin d → ℝ,
      H x = ∑ k : Fin M, contFourierInv (fun ξ ↦ starRingEnd ℂ (m k ξ) * gHat k ξ) x := fun x ↦ by
    change ∫ ξ : Fin d → ℝ, (∑ k : Fin M, starRingEnd ℂ (m k ξ) * gHat k ξ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
      ∑ k : Fin M, ∫ ξ : Fin d → ℝ, (starRingEnd ℂ (m k ξ) * gHat k ξ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    have hint_k : ∀ k : Fin M, Integrable (fun ξ : Fin d → ℝ ↦
        (starRingEnd ℂ (m k ξ) * gHat k ξ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume := by
      intro k
      have hEc : Continuous fun ξ : Fin d → ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
        fun_prop
      have hE1 : ∀ ξ : Fin d → ℝ, ‖Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ = 1 := fun ξ ↦ by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_band (2 * Real.pi) x ξ
      exact integrable_of_bdd_supp_band (R := R) (B := B * Bg)
        (((Complex.continuous_conj.comp_aestronglyMeasurable (hm_meas k)).mul
          (hg_meas k)).mul hEc.aestronglyMeasurable)
        (fun ξ ↦ by
          rw [norm_mul, hE1, mul_one, norm_mul, Complex.norm_conj]
          exact mul_le_mul (hm_bdd k ξ) (hg_bdd k ξ) (norm_nonneg _) hB)
        (fun ξ hξ ↦ by rw [hm_supp k ξ hξ, map_zero, zero_mul, zero_mul])
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum Finset.univ fun k _ ↦ hint_k k
  simp_rw [← hH_eq]
  have hh_int : Integrable h volume := integrable_of_bdd_supp_band hh_meas hh_bdd hh_supp
  have hH_cont : Continuous H := continuous_contFourierInv_of_integrable hh_int
  have hH_bdd : ∀ x : Fin d → ℝ, ‖H x‖ ≤ (2 * R) ^ d * Bh :=
    norm_contFourierInv_le_band hR hh_bdd hh_supp
  have hH_L2 : Integrable (fun x : Fin d → ℝ ↦ ‖H x‖ ^ 2) volume :=
    (integral_sq_norm_contFourierInv hR hh_meas hh_bdd hh_supp).1
  have hH_pow_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun x : Fin d → ℝ ↦ ‖H x‖ ^ m) volume := by
    intro m hm
    refine (hH_L2.const_mul (((2 * R) ^ d * Bh) ^ (m - 2))).mono'
      (hH_cont.norm.pow m).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    calc ‖H x‖ ^ m = ‖H x‖ ^ (m - 2) * ‖H x‖ ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hm]
      _ ≤ ((2 * R) ^ d * Bh) ^ (m - 2) * ‖H x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hH_bdd x) _) (sq_nonneg _)
  let hTilde : (Fin d → ℝ) → ℂ := fun ξ ↦ starRingEnd ℂ (h (-ξ))
  have hhT_meas : AEStronglyMeasurable hTilde volume :=
    Complex.continuous_conj.comp_aestronglyMeasurable
      (hh_meas.comp_measurePreserving (Measure.measurePreserving_neg volume))
  have hhT_bdd : ∀ ξ, ‖hTilde ξ‖ ≤ Bh := fun ξ ↦ by
    dsimp only [hTilde]; rw [Complex.norm_conj]; exact hh_bdd (-ξ)
  have hhT_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → hTilde ξ = 0 := fun ξ ⟨i, hi⟩ ↦ by
    dsimp only [hTilde]; rw [hh_supp (-ξ) ⟨i, by simpa using hi⟩, map_zero]
  have hH_conj : ∀ x : Fin d → ℝ, contFourierInv hTilde x = starRingEnd ℂ (H x) := fun x ↦ by
    change ∫ ξ : Fin d → ℝ, starRingEnd ℂ (h (-ξ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
      starRingEnd ℂ (∫ ξ : Fin d → ℝ, h ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))
    rw [← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [neg_neg, map_mul, ← Complex.exp_conj]
    congr 2
    simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib,
      map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_sum]; ring
  let nF : ℕ := 2 * r - 1
  let gF : Fin nF → (Fin d → ℝ) → ℂ := fun j ↦ if j.1 < r then h else hTilde
  obtain ⟨Φ, BΦ, hBΦ0, hΦ_meas, hΦ_cont_of, hΦ_bdd, hΦ_supp, hΦ_eq⟩ :=
    exists_convProd_band (by omega : 1 ≤ nF) hR hBh0 (g := gF)
      (fun j ↦ by dsimp only [gF]; split_ifs <;> assumption)
      (fun j ξ ↦ by dsimp only [gF]; split_ifs <;> [exact hh_bdd ξ; exact hhT_bdd ξ])
      (fun j ξ hξ ↦ by dsimp only [gF]; split_ifs <;> [exact hh_supp ξ hξ; exact hhT_supp ξ hξ])
  have hΦ_cont : Continuous Φ := hΦ_cont_of (by omega)
  have hΦ_int : Integrable Φ volume := integrable_of_bdd_supp_band hΦ_meas hΦ_bdd hΦ_supp
  let F₀ : (Fin d → ℝ) → ℂ := contFourierInv Φ
  have hF0_eq : ∀ x : Fin d → ℝ, F₀ x = H x ^ r * (starRingEnd ℂ (H x)) ^ (r - 1) := fun x ↦ by
    dsimp only [F₀]; rw [hΦ_eq x]
    have hsplit : (Finset.univ : Finset (Fin nF)) =
        (Finset.univ.filter fun j : Fin nF ↦ j.1 < r) ∪
        (Finset.univ.filter fun j : Fin nF ↦ ¬ j.1 < r) :=
      (Finset.filter_union_filter_not_eq _ _).symm
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
    have hc1 : (Finset.univ.filter fun j : Fin nF ↦ j.1 < r).card = r := by
      have hbij : (Finset.univ.filter fun j : Fin nF ↦ j.1 < r).card =
          (Finset.univ : Finset (Fin r)).card :=
        Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq))
          (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      simpa using hbij
    have hc2 : (Finset.univ.filter fun j : Fin nF ↦ ¬ j.1 < r).card = r - 1 := by
      have hbij : (Finset.univ.filter fun j : Fin nF ↦ ¬ j.1 < r).card =
          (Finset.univ : Finset (Fin (r - 1))).card :=
        Finset.card_bij
          (fun j hj ↦ ⟨j.1 - r, by
            have h1 := (Finset.mem_filter.mp hj).2; have h2 := j.2; dsimp only [nF] at h2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb hEq ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp ha).2
            have h2 := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val hEq
            dsimp only at hv; omega))
          (fun j _ ↦ ⟨⟨j.1 + r, by dsimp only [nF]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
      simpa using hbij
    congr 1
    · calc ∏ j ∈ Finset.univ.filter (fun j : Fin nF ↦ j.1 < r), contFourierInv (gF j) x
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin nF ↦ j.1 < r), H x :=
            Finset.prod_congr rfl fun j hj ↦ by simp [gF, (Finset.mem_filter.mp hj).2, H]
        _ = H x ^ r := by rw [Finset.prod_const, hc1]
    · calc ∏ j ∈ Finset.univ.filter (fun j : Fin nF ↦ ¬ j.1 < r), contFourierInv (gF j) x
          = ∏ _j ∈ Finset.univ.filter (fun j : Fin nF ↦ ¬ j.1 < r), starRingEnd ℂ (H x) :=
            Finset.prod_congr rfl fun j hj ↦ by
              simp [gF, (Finset.mem_filter.mp hj).2, hH_conj]
        _ = (starRingEnd ℂ (H x)) ^ (r - 1) := by rw [Finset.prod_const, hc2]
  have hF0_norm : ∀ x : Fin d → ℝ, ‖F₀ x‖ = ‖H x‖ ^ (2 * r - 1) := fun x ↦ by
    rw [hF0_eq x, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add]
    congr 1; omega
  have hF0_cont : Continuous F₀ := continuous_contFourierInv_of_integrable hΦ_int
  have hF0_int : Integrable F₀ volume :=
    (hH_pow_int (2 * r - 1) (by omega)).mono' hF0_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [hF0_norm x])
  have hF0_hat : contFourier F₀ = Φ :=
    contFourier_contFourierInv_eq_of_continuous hΦ_cont hΦ_int hF0_int
  have hF0_hat_int : Integrable (contFourier F₀) volume := hF0_hat ▸ hΦ_int
  have hH_mul_F0 : ∀ x : Fin d → ℝ,
      H x * starRingEnd ℂ (F₀ x) = ((‖H x‖ ^ (2 * r) : ℝ) : ℂ) := fun x ↦ by
    rw [hF0_eq x, map_mul, map_pow, map_pow, Complex.conj_conj]
    have hnsq : ((‖H x‖ ^ 2 : ℝ) : ℂ) = H x * starRingEnd ℂ (H x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [pow_mul, Complex.ofReal_pow, hnsq, mul_pow]
    have hpow : H x * ((starRingEnd ℂ (H x)) ^ r * H x ^ (r - 1)) =
        (H x ^ (r - 1) * H x) * (starRingEnd ℂ (H x)) ^ r := by ring
    rw [hpow, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  let Rbig : ℝ := max (2 * R) ((nF : ℝ) * R)
  have hRbig : 0 < Rbig := by positivity
  let Bbig : ℝ := max (max Bh BΦ) (max Bg (B * BΦ))
  have hpl_HF := integral_mul_conj_contFourierInv hRbig (B := Bbig) hh_meas hΦ_meas
    (fun ξ ↦ (hh_bdd ξ).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun ξ ↦ (hΦ_bdd ξ).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun ξ ⟨i, hi⟩ ↦ hh_supp ξ ⟨i, (le_trans (by linarith) (le_max_left (2 * R) _)).trans hi⟩)
    (fun ξ ⟨i, hi⟩ ↦ hΦ_supp ξ ⟨i, (le_max_right (2 * R) _).trans hi⟩)
  have hpl_k : ∀ k : Fin M,
      Integrable (fun x : Fin d → ℝ ↦
        contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x)) volume ∧
      ∫ x : Fin d → ℝ, contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x) =
        ∫ ξ : Fin d → ℝ, gHat k ξ * starRingEnd ℂ (m k ξ * Φ ξ) := by
    intro k
    have hcm : contMult (m k) F₀ = contFourierInv (fun ξ ↦ m k ξ * Φ ξ) := by
      funext x
      change contFourierInv (fun ξ ↦ m k ξ * contFourier F₀ ξ) x = _
      rw [hF0_hat]
    rw [hcm]
    exact integral_mul_conj_contFourierInv hRbig (B := Bbig) (hg_meas k) ((hm_meas k).mul hΦ_meas)
      (fun ξ ↦ (hg_bdd k ξ).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun ξ ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hm_bdd k ξ) (hΦ_bdd ξ) (norm_nonneg _) hB).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      (fun ξ ⟨i, hi⟩ ↦ hg_supp k ξ ⟨i, (le_max_left _ _).trans hi⟩)
      (fun ξ ⟨i, hi⟩ ↦ by
        rw [hm_supp k ξ ⟨i, (le_trans (by linarith) (le_max_left (2 * R) _)).trans hi⟩, zero_mul])
  have hduality_eq : (((∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r) : ℝ) : ℂ)) =
      ∑ k : Fin M, ∫ x : Fin d → ℝ,
        contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x) := by
    have hof : (((∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r) : ℝ) : ℂ)) =
        ∫ x : Fin d → ℝ, ((‖H x‖ ^ (2 * r) : ℝ) : ℂ) :=
      (integral_ofReal (f := fun x : Fin d → ℝ ↦ ‖H x‖ ^ (2 * r))).symm
    rw [hof]
    simp_rw [← hH_mul_F0]
    rw [hpl_HF.2]
    have hξ_eq : (∫ ξ : Fin d → ℝ, h ξ * starRingEnd ℂ (Φ ξ)) =
        ∑ k : Fin M, ∫ ξ : Fin d → ℝ, gHat k ξ * starRingEnd ℂ (m k ξ * Φ ξ) := by
      have hint_ξ : ∀ k : Fin M,
          Integrable (fun ξ : Fin d → ℝ ↦ gHat k ξ * starRingEnd ℂ (m k ξ * Φ ξ)) volume :=
        fun k ↦ integrable_of_bdd_supp_band (R := R) (B := Bg * (B * BΦ))
          ((hg_meas k).mul (Complex.continuous_conj.comp_aestronglyMeasurable
            ((hm_meas k).mul hΦ_meas)))
          (fun ξ ↦ by
            rw [norm_mul, Complex.norm_conj, norm_mul]
            exact mul_le_mul (hg_bdd k ξ)
              (mul_le_mul (hm_bdd k ξ) (hΦ_bdd ξ) (norm_nonneg _) hB) (by positivity) hBg)
          (fun ξ hξ ↦ by rw [hm_supp k ξ hξ, zero_mul, map_zero, mul_zero])
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_ξ k]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [h]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    rw [hξ_eq]
    exact Finset.sum_congr rfl fun k _ ↦ (hpl_k k).2.symm
  have hlhs_le : ENNReal.ofReal (∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r)) ≤
      ∫⁻ x : Fin d → ℝ,
        ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2)) *
        ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2)) := by
    have hreal_le : ∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r) ≤
        ∫ x : Fin d → ℝ, ‖∑ k : Fin M,
          contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x)‖ := by
      have h1 : ∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r) =
          ‖(((∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r) : ℝ) : ℂ))‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
      rw [h1, hduality_eq, ← integral_finsetSum Finset.univ fun k _ ↦ (hpl_k k).1]
      exact norm_integral_le_integral_norm _
    have hint_norm : Integrable (fun x : Fin d → ℝ ↦
        ‖∑ k : Fin M, contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x)‖) volume :=
      (integrable_finsetSum Finset.univ fun k _ ↦ (hpl_k k).1).norm
    calc ENNReal.ofReal (∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r))
        ≤ ENNReal.ofReal (∫ x : Fin d → ℝ, ‖∑ k : Fin M,
            contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x)‖) :=
          ENNReal.ofReal_le_ofReal hreal_le
      _ = ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (‖∑ k : Fin M,
            contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x)‖) :=
          ofReal_integral_eq_lintegral_ofReal hint_norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ ≤ ∫⁻ x : Fin d → ℝ,
            ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2)) *
            ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2)) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖∑ k : Fin M, contFourierInv (gHat k) x * starRingEnd ℂ (contMult (m k) F₀ x)‖
              ≤ ∑ k : Fin M, ‖contFourierInv (gHat k) x‖ * ‖contMult (m k) F₀ x‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                  rw [norm_mul, Complex.norm_conj])
            _ ≤ Real.sqrt (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) *
                Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2) :=
                Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  have hcont_V : Continuous fun x : Fin d → ℝ ↦
      Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2) := by
    have hcont_k : ∀ k : Fin M, Continuous (contMult (m k) F₀) := fun k ↦ by
      have : contMult (m k) F₀ = contFourierInv (fun ξ ↦ m k ξ * Φ ξ) := by
        funext x
        change contFourierInv (fun ξ ↦ m k ξ * contFourier F₀ ξ) x = _
        rw [hF0_hat]
      rw [this]
      exact continuous_contFourierInv_of_integrable (integrable_of_bdd_supp_band
        (R := R) (B := B * BΦ) ((hm_meas k).mul hΦ_meas)
        (fun ξ ↦ by rw [norm_mul]; exact mul_le_mul (hm_bdd k ξ) (hΦ_bdd ξ) (norm_nonneg _) hB)
        (fun ξ hξ ↦ by rw [hm_supp k ξ hξ, zero_mul]))
    exact Continuous.sqrt (continuous_finsetSum Finset.univ fun k _ ↦ (hcont_k k).norm.pow 2)
  have hmeas_G : AEMeasurable (fun x : Fin d → ℝ ↦
      ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2))) volume :=
    (ENNReal.continuous_ofReal.comp (Continuous.sqrt (continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_contFourierInv_of_integrable
        (integrable_of_bdd_supp_band (hg_meas k) (hg_bdd k) (hg_supp k))).norm.pow 2))
    ).measurable.aemeasurable
  have hmeas_V : AEMeasurable (fun x : Fin d → ℝ ↦
      ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2))) volume :=
    (ENNReal.continuous_ofReal.comp hcont_V).measurable.aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hmeas_G hmeas_V
  have hV_eq : (∫⁻ x : Fin d → ℝ,
      ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2)) ^ q) ^ (1 / q) =
      eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2))
        (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
        hcont_V.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq_pos.le]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hF0_eq_eLp : eLpNorm F₀ (ENNReal.ofReal q) volume =
      ENNReal.ofReal (∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r)) ^ (1 / q) := by
    rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
        hF0_cont.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq_pos.le,
      ofReal_integral_eq_lintegral_ofReal (hH_pow_int (2 * r) (by omega))
        (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) _)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, hF0_norm x,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (norm_nonneg _) _) hq_pos.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
    congr 1
    dsimp only [q, p]
    have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
    rw [hcast]
    have hne : 2 * (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne]; push_cast; ring
  have hG_int : Integrable (fun x : Fin d → ℝ ↦
      (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) ^ r) volume := by
    have h2R : 0 < 2 * R := by positivity
    have hsq_k : ∀ k : Fin M, Integrable (fun x : Fin d → ℝ ↦ ‖contFourierInv (gHat k) x‖ ^ 2)
        volume := fun k ↦ (integral_sq_norm_contFourierInv h2R (hg_meas k) (hg_bdd k) (hg_supp k)).1
    have hbdd_k : ∀ k : Fin M, ∀ x : Fin d → ℝ, ‖contFourierInv (gHat k) x‖ ≤ (4 * R) ^ d * Bg :=
      fun k x ↦ by
        simpa [show 2 * (2 * R) = 4 * R by ring] using
          norm_contFourierInv_le_band h2R (hg_bdd k) (hg_supp k) x
    let Mtot : ℝ := (M : ℝ) * ((4 * R) ^ d * Bg) ^ 2
    have hcont_G : Continuous fun x : Fin d → ℝ ↦
        (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) ^ r :=
      (continuous_finsetSum Finset.univ fun k _ ↦
        (continuous_contFourierInv_of_integrable
          (integrable_of_bdd_supp_band (hg_meas k) (hg_bdd k) (hg_supp k))).norm.pow 2).pow r
    refine ((integrable_finsetSum Finset.univ fun k _ ↦ hsq_k k).const_mul (Mtot ^ (r - 1))).mono'
      hcont_G.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hsum_nn : 0 ≤ ∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_le : ∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2 ≤ Mtot :=
      (Finset.sum_le_sum fun k _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hbdd_k k x) 2).trans (by simp [Mtot])
    rw [Real.norm_of_nonneg (pow_nonneg hsum_nn r)]
    calc (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) ^ r
        = (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) ^ (r - 1) *
            (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      _ ≤ Mtot ^ (r - 1) * (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsum_nn hsum_le _) hsum_nn
  have hG_eq : (∫⁻ x : Fin d → ℝ,
      ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2)) ^ p) ^ (1 / p) =
      ENNReal.ofReal (∫ x : Fin d → ℝ,
        (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) ^ r) ^ (1 / p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hG_int
      (ae_of_all _ fun _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ p)]
    congr 1
    have hcast : p = ((2 * r : ℕ) : ℝ) := by dsimp only [p]; push_cast; ring
    rw [hcast, Real.rpow_natCast, pow_mul,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  set I_H : ℝ := ∫ x : Fin d → ℝ, ‖H x‖ ^ (2 * r)
  set I_G : ℝ := ∫ x : Fin d → ℝ, (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2) ^ r
  have hIH_nn : 0 ≤ I_H := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ ↦
    pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  have hcomb_enn : ENNReal.ofReal I_H ≤
      ENNReal.ofReal I_G ^ (1 / p) * ((A : ℝ≥0∞) * ENNReal.ofReal I_H ^ (1 / q)) := by
    calc ENNReal.ofReal I_H
        ≤ (∫⁻ x : Fin d → ℝ,
            ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contFourierInv (gHat k) x‖ ^ 2)) ^ p) ^
              (1 / p) *
          (∫⁻ x : Fin d → ℝ,
            ENNReal.ofReal (Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2)) ^ q) ^
              (1 / q) := hlhs_le.trans hholder
      _ = ENNReal.ofReal I_G ^ (1 / p) *
            eLpNorm (fun x : Fin d → ℝ ↦ Real.sqrt (∑ k : Fin M, ‖contMult (m k) F₀ x‖ ^ 2))
              (ENNReal.ofReal q) volume := by rw [hG_eq, hV_eq]
      _ ≤ ENNReal.ofReal I_G ^ (1 / p) * ((A : ℝ≥0∞) * eLpNorm F₀ (ENNReal.ofReal q) volume) := by
          gcongr; exact hcont_q F₀ hF0_cont hF0_int hF0_hat_int
      _ = ENNReal.ofReal I_G ^ (1 / p) * ((A : ℝ≥0∞) * ENNReal.ofReal I_H ^ (1 / q)) := by
          rw [hF0_eq_eLp]
  have hcomb_real : I_H ≤ (A : ℝ) * I_G ^ (1 / p) * I_H ^ (1 / q) := by
    have hR : ENNReal.ofReal I_G ^ (1 / p) * ((A : ℝ≥0∞) * ENNReal.ofReal I_H ^ (1 / q)) =
        ENNReal.ofReal ((A : ℝ) * I_G ^ (1 / p) * I_H ^ (1 / q)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hIG_nn (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hIH_nn (by positivity),
        ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg A),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hR] at hcomb_enn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb_enn
  by_cases hIH0 : I_H = 0
  · rw [hIH0]; positivity
  · have hIH_pos : 0 < I_H := lt_of_le_of_ne hIH_nn (Ne.symm hIH0)
    have h1pq : 1 / p + 1 / q = 1 := by
      dsimp only [q]
      field_simp [show p ≠ 0 by linarith, hp1_pos.ne']
      ring
    have hIH_split : I_H = I_H ^ (1 / p) * I_H ^ (1 / q) := by
      rw [← Real.rpow_add hIH_pos, h1pq, Real.rpow_one]
    have hpow_le : I_H ^ (1 / p) ≤ (A : ℝ) * I_G ^ (1 / p) := by
      have h1 : I_H ^ (1 / p) * I_H ^ (1 / q) ≤ ((A : ℝ) * I_G ^ (1 / p)) * I_H ^ (1 / q) :=
        hIH_split ▸ hcomb_real
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hIH_pos _)
    have hp_cast : p = ((2 * r : ℕ) : ℝ) := by dsimp only [p]; push_cast; ring
    have hraised := Real.rpow_le_rpow (Real.rpow_nonneg hIH_nn _) hpow_le (by positivity : 0 ≤ p)
    rw [← Real.rpow_mul hIH_nn, one_div_mul_cancel (by linarith), Real.rpow_one,
      Real.mul_rpow (NNReal.coe_nonneg A) (Real.rpow_nonneg hIG_nn _),
      ← Real.rpow_mul hIG_nn, one_div_mul_cancel (by linarith), Real.rpow_one,
      hp_cast, Real.rpow_natCast] at hraised
    exact hraised

end

end

end MeasureTheory.IonescuWainger
